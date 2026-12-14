import RootsC
import TypeAgreement
import RustAdmission
import Commitments
import Witness

/-! Identity and annotation on the same typed terms as the resource analysis. -/

open Simplicity
open ReferenceC.Resources (Ranked)

namespace ReferenceC.Roots

theorem hidden_eq (cmr : Hash256) : hidden cmr = Merkle.hiddenIdentityHash cmr := by
  rw [hidden, block_eq]
  rfl

theorem finalize_eq (imr a b : Hash256) : finalize imr a b = Merkle.ihrFinalize imr a b := by
  rw [finalize, block_eq, block_eq]
  rfl

variable {J : Ty → Ty → Type}

private def leaf (cmr : Hash256) : Digests := (cmr, cmr)
private def unused : Digests := leaf .zero

/-- Run the two first passes together. The input supplies jet and word commitments.
Compute compact witness hashes from the values. Hidden siblings contribute their CMR in both passes.
FAIL has no row in C and is excluded by Ranked. -/
def fold (jr : Merkle.JetRoot J) : {A B : Ty} → Term J A B → Digests
  | A, _, .iden => combine .IDEN (Types.root A) .zero .zero .zero unused unused .zero
  | A, _, .unit => combine .UNIT (Types.root A) .zero .zero .zero unused unused .zero
  | A, B, .witness w =>
    combine .WITNESS (Types.root A) (Types.root B) .zero .zero unused unused (Witness.compactHash w)
  | A, C, .comp (B := B) s t =>
    combine .COMP (Types.root A) (Types.root B) (Types.root C) .zero (fold jr s) (fold jr t) .zero
  | A, .prod B C, .pair s t =>
    combine .PAIR (Types.root A) (Types.root B) (Types.root C) .zero (fold jr s) (fold jr t) .zero
  | A, .sum B C, .injl t =>
    combine .INJL (Types.root A) (Types.root B) (Types.root C) .zero (fold jr t) unused .zero
  | A, .sum B C, .injr t =>
    combine .INJR (Types.root A) (Types.root B) (Types.root C) .zero (fold jr t) unused .zero
  | .prod A B, C, .take t =>
    combine .TAKE (Types.root A) (Types.root B) (Types.root C) .zero (fold jr t) unused .zero
  | .prod A B, C, .drop t =>
    combine .DROP (Types.root A) (Types.root B) (Types.root C) .zero (fold jr t) unused .zero
  | .prod (.sum A B) C, D, .case s t =>
    combine .CASE (Types.root A) (Types.root B) (Types.root C) (Types.root D) (fold jr s) (fold jr t) .zero
  | .prod (.sum A B) C, D, .assertl s r =>
    combine .ASSERTL (Types.root A) (Types.root B) (Types.root C) (Types.root D) (fold jr s) (leaf r) .zero
  | .prod (.sum A B) C, D, .assertr l t =>
    combine .ASSERTR (Types.root A) (Types.root B) (Types.root C) (Types.root D) (leaf l) (fold jr t) .zero
  | A, .prod B D, .disconnect (C := C) s t =>
    combine .DISCONNECT (Types.root A) (Types.root B) (Types.root C) (Types.root D) (fold jr s) (fold jr t) .zero
  | _, _, .word n w => leaf (Merkle.wordCmr n w)
  | _, _, .jet j => leaf (jr.cmr j)
  | _, _, .fail _ _ => unused

theorem fold_eq (jr : Merkle.JetRoot J) {A B : Ty} (t : Term J A B) {n : Nat} (rank : Ranked t n) :
    fold jr t = (Merkle.imr jr t, Merkle.amr jr t) := by
  induction t generalizing n
  case fail => exact False.elim rank
  case' injl ih | injr ih | take ih | drop ih | assertl ih | assertr ih =>
    obtain ⟨_, _, child⟩ := rank
    rw [fold, ih child]
  case' comp lhs rhs | case lhs rhs | pair lhs rhs | disconnect lhs rhs =>
    obtain ⟨⟨_, _, left⟩, ⟨_, _, right⟩⟩ := rank
    rw [fold, lhs left, rhs right]
  all_goals simp only [fold, combine, Types.root_eq, block_eq, leaf, Witness.compact_hash_eq, Merkle.imr, Merkle.amr] <;> rfl

private theorem supported_of_rank {A B : Ty} (t : Term J A B) {n : Nat} (rank : Ranked t n) :
    supported t := by
  induction t generalizing n with
  | fail => exact False.elim rank
  | iden | unit | word | witness | jet => trivial
  | injl _ ih | injr _ ih | take _ ih | drop _ ih | assertl _ _ ih | assertr _ _ ih =>
    obtain ⟨_, _, child⟩ := rank
    exact ih child
  | comp _ _ lhs rhs | case _ _ lhs rhs | pair _ _ lhs rhs =>
    obtain ⟨⟨_, _, left⟩, ⟨_, _, right⟩⟩ := rank
    exact ⟨lhs left, rhs right⟩
  | disconnect _ _ lhs _ =>
    obtain ⟨⟨_, _, left⟩, _⟩ := rank
    exact lhs left

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open simplicity_core SimplicityCore.Verification.Node SimplicityCore.Verification.Sha256

/-- Every live row in a well-formed Rust arena has the four digests of the lifted C folds.
The type and term interpretation, leaf commitments and witness values are shared inputs. -/
theorem arena_roots_eq {jr : Merkle.JetRoot J} {jetId : ∀ {A B}, J A B → Std.U32}
    {len : Nat} {τ : Fin len → Ty} {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ns : Slice node.Node} {roots : Slice node.NodeRoots} {si ti : Fin ns.length → Fin len}
    {terms : ∀ i, Term J (τ (si i)) (τ (ti i))}
    (arena : WfNodeArena jr jetId tys tmrs len τ ns roots ns.length si ti terms)
    (live : ∀ i : Fin ns.length, ns.val[i.val].op ≠ node.OP_FAIL) (i : Fin ns.length) :
    let rt := roots.val[i.val]'(i.isLt.trans_le arena.len_le_roots)
    let pair := fold jr (terms i)
    (ReferenceC.fold jr Merkle.wordCmr (terms i)).map Hash256.toBytes = some (toBytesList rt.cmr) ∧
      pair.1.toBytes = toBytesList rt.imr ∧
      (finalize pair.1 (Types.root (τ (si i))) (Types.root (τ (ti i)))).toBytes = toBytesList rt.ihr ∧
      pair.2.toBytes = toBytesList rt.amr := by
  have rank := Resources.ranked arena live i
  obtain ⟨_, _, _, _, _, cmr, imr, ihr, amr⟩ := arena.entry_wf i
  simp only [ReferenceC.fold_eq jr _ (supported_of_rank _ rank), Option.map_some, fold_eq jr _ rank,
    finalize_eq, Types.root_eq, cmr, imr, ihr, amr, Merkle.ihr, and_self]

end ReferenceC.Roots
