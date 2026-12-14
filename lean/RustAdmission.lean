import AdmissionRows
import Bounds
import SimplicityCore.Verification.AdmissionFold

/-! Agreement with the extracted Rust arena traversal and consensus admission decision. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM simplicity_core
open Simplicity (Term Ty)
open SimplicityCore.Verification.Admission
open SimplicityCore.Verification.Analysis
open SimplicityCore.Verification.Node

namespace ReferenceC.Resources

theorem capped_eq (x y : SimplicityCBounds.ubounded) :
    capped x.toNat y.toNat = (SimplicityCBounds.bounded_add x y).toNat := by
  rw [SimplicityCBounds.Proof.bounded_add_toNat, SimplicityCore.Verification.Common.u32_max_eq]
  rfl

variable {J : Ty → Ty → Type} {jetId : ∀ {A B}, J A B → Std.U32}
  {len : Nat} {τ : Fin len → Ty}

private theorem cast_rank {A B C D : Ty} (p : A = C) (q : B = D) (t : Term J A B) (i : Nat) :
    Ranked (castTerm p q t) i = Ranked t i := by
  subst p q
  rfl

private theorem rank_step {i : Nat} {s t : Fin len}
    {src tgt : (k : Nat) → k < i → Fin len}
    {child : (k : Nat) → (h : k < i) → Term J (τ (src k h)) (τ (tgt k h))}
    {nd : node.Node} {term : Term J (τ s) (τ t)}
    (op : NodeOpWf jetId τ i src tgt child nd s t term) (live : nd.op ≠ node.OP_FAIL)
    (prev : ∀ k (h : k < i), Ranked (child k h) k) : Ranked term i := by
  have earlier (k : Nat) (h : k < i) : ∃ m < i, Ranked (child k h) m := ⟨k, h, prev k h⟩
  cases op
  case fail eq _ _ _ => exact (live eq).elim
  all_goals simp only [cast_rank, Ranked, earlier, and_self]

variable {jr : Simplicity.Merkle.JetRoot J} {jc : Simplicity.StaticAnalysis.JetCost J}
  {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
  {ns : Slice node.Node} {roots : Slice node.NodeRoots}
  {si ti : Fin ns.length → Fin len} {terms : ∀ i, Term J (τ (si i)) (τ (ti i))}
  {costs : Slice Std.U32} {rows : Slice admission.Bounds} {bits : Std.U32}

/-- The Rust arena invariant supplies the ranking. No depth or frame hypothesis is needed. -/
theorem ranked (arena : WfNodeArena jr jetId tys tmrs len τ ns roots ns.length si ti terms)
    (live : ∀ i : Fin ns.length, ns.val[i.val].op ≠ node.OP_FAIL)
    (i : Fin ns.length) : Ranked (terms i) i.val := by
  induction i using WellFounded.induction (measure (fun i : Fin ns.length => i.val)).wf with
  | h i ih =>
    obtain ⟨_, _, _, _, op, _⟩ := arena.entry_wf i
    exact rank_step op (live i) fun k h => ih ⟨k, h.trans i.isLt⟩ h

/-- The C comparison applies after the Rust decoder and type checker have supplied a live arena.
The Elements entry point supplies a budget. Its C precondition is 0 ≤ lo ≤ hi ≤ INT64_MAX.
After lifting to naturals the equality of the two decisions needs no budget bounds. -/
theorem rust_admission_eq
    (arena : WfNodeArena jr jetId tys tmrs len τ ns roots ns.length si ti terms)
    (prices : JetCostsWf jetId jc costs)
    (live : ∀ i : Fin ns.length, ns.val[i.val].op ≠ node.OP_FAIL)
    (root : Fin ns.length) (last : root.val + 1 = ns.length)
    (limit : ns.length ≤ maxNodes) (width : bits ≠ 0#u32) (room : ns.length ≤ rows.length)
    (lo hi : Std.U64) :
    ∃ total out row,
      admission.consensus_bounds_into tys ns costs bits rows = ok (.Ok total, out) ∧
      scan bits.val jc (terms root) = some row ∧
      summary total = finish bits.val (τ (si root)).bitSize (τ (ti root)).bitSize row ∧
      admission.check_consensus_admission total lo hi =
        ok (decision (elementsCheck (finish bits.val (τ (si root)).bitSize (τ (ti root)).bitSize row)
          lo.val hi.val)) ∧
      ∃ h : ns.length ≤ out.length, ∀ i : Fin ns.length,
        scan bits.val jc (terms i) = some (bounds (out.val[i.val]'(i.isLt.trans_le h))) := by
  obtain ⟨total, out, run, totals, length, entries⟩ :=
    consensus_bounds_into_refines arena prices live root last limit width room
  have positive : 0 < bits.val :=
    Nat.pos_of_ne_zero fun zero => width (UScalar.eq_of_val_eq zero)
  have rowsAgree (i : Fin ns.length) :=
    scan_eq jc (terms i) positive (ranked arena live i) (i.isLt.le.trans limit)

  refine ⟨total, out, _, run, rowsAgree root, ?_, ?_, length, ?_⟩
  · rw [finish_eq positive (root.isLt.le.trans limit) _ _
      (frames_fit bits.val jc _ (ranked arena live root))]
    exact totals
  · rw [check_consensus_admission_refines, elements_eq, totals,
      finish_eq positive (root.isLt.le.trans limit) _ _ (frames_fit bits.val jc _ (ranked arena live root))]
  · intro i
    rw [entries i]
    exact rowsAgree i

end ReferenceC.Resources
