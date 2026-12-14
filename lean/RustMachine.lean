import Workspace
import SimplicityCore.Verification.BitMachine

/-! Compare C's lifted tail-call schedule and the extracted Rust interpreter on one input. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM simplicity_core Simplicity
open SimplicityCore.Verification.Node SimplicityCore.Verification.Analysis
open SimplicityCore.Verification.Jets SimplicityCore.Verification.BitMachine
open Simplicity.BitMachine

namespace ReferenceC.Machine

variable {J : Ty → Ty → Type} {Env : Type} {js : JetSem J Env} {env : Env}
  {jetId : ∀ {A B : Ty}, J A B → Std.U32} {profile : bit_machine.Environment}
  {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
  {tl nl : Std.Usize} {τ : Fin tl.val → Ty}
  {nodes : Slice node.Node} {roots : Slice node.NodeRoots}
  {si ti : Fin nl.val → Fin tl.val} {terms : ∀ i, Term J (τ (si i)) (τ (ti i))}
  {witness words cells : Slice Std.U8} {reads writes : Slice bit_machine.Frame}
  {calls : Slice bit_machine.CallStep} {fuel : Std.U32}

/-- Equal output values under different schedules. The lifted C root starts in
non-tail mode and may make tail calls. The extracted Rust core interpreter uses
its own non-tail workspace. The public spend adapter has a separate traversal. -/
theorem rust_output_eq
    (compatible : JetCompatible profile js env jetId)
    (arena : WfNodeArena js.toJetRoot jetId tys tmrs tl.val τ nodes roots nl.val si ti terms)
    (payload : PayloadsWf τ nodes nl.val si ti terms witness words)
    (index : Std.U32) (live : index.val < nl.val)
    (t : Term J (τ (si ⟨index.val, live⟩)) (τ (ti ⟨index.val, live⟩)))
    (root : terms ⟨index.val, live⟩ = t) (coreTerm : t.IsCore)
    (a : (τ (si ⟨index.val, live⟩)).Sem) (input : CellsMatch cells 0 (encode a))
    (space : StaticAnalysis.totalCells t ≤ min (8 * cells.length) U32.max)
    (frames : StaticAnalysis.totalFrames t ≤ min (min reads.length writes.length) U32.max)
    (stack : maxStack t ≤ min calls.length U32.max) (steps : execSteps t ≤ fuel.val) :
    ∃ b : (τ (ti ⟨index.val, live⟩)).Sem,
      exec (dispatch cLayout false t) (fillContext emptyCtx (localBegin (τ (ti ⟨index.val, live⟩)) a)) =
        .running (fillContext emptyCtx (localEnd a b)) ∧
      ∃ frame out rf wf cs,
        bit_machine.run profile tys tl nodes roots nl index witness words cells reads writes calls fuel =
          ok (.Ok frame, out, rf, wf, cs) ∧
        frame.start.val = (τ (si ⟨index.val, live⟩)).bitSize ∧
        CellsMatch out frame.start.val (encode b) := by
  have fits : StaticAnalysis.totalCells t ≤ U32.max := le_trans space (Nat.min_le_right _ _)
  rw [SimplicityCore.Verification.Common.u32_max_eq] at fits
  rw [layout_eq false t (Nat.lt_succ_of_le fits)]
  subst t
  obtain ⟨_, out, rf, wf, cs, executed, result⟩ :=
    exec_into_refines_eval compatible arena payload index live cells reads writes calls fuel a input
      space frames stack steps
  rw [eval_core_eq js env _ coreTerm a] at result
  obtain ⟨frame, rfl, start, _, _, _, _, _, _, _, output, _⟩ := result
  exact ⟨_, off _ coreTerm a emptyCtx, frame, out, rf, wf, cs, executed, start, start ▸ output⟩

end ReferenceC.Machine
