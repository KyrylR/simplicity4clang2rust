import Jets
import SimplicityCore.Verification.Jets

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM simplicity_core
open Simplicity (CoreJet Ty)
open SimplicityCore.Verification.Jets

namespace ReferenceC

/-- Given an encoded input and sufficient space, the extracted Rust dispatcher returns the C value.
A rejected check leaves every cell unchanged. A successful check preserves all cells outside its output. -/
theorem rust_exec_eq {A B : Ty} {j : CoreJet A B} {a : A.Sem} {b : Option B.Sem}
    (run : Execution j a b) (cells : Slice Std.U8) (r w : Std.U32)
    (hr : r.val + A.bitSize ≤ min (8 * cells.length) U32.max)
    (hw : w.val + B.bitSize ≤ min (8 * cells.length) U32.max)
    (hin : CellsMatch cells r.val (Simplicity.BitMachine.encode a)) :
    ∃ res cells',
      jets.core.exec_core_jet (coreJetId j) cells r w = ok (res, cells') ∧
      match (generalizing := false) b with
      | none => res = core.result.Result.Err jets.JetError.Failed ∧ cells' = cells
      | some value =>
          res = core.result.Result.Ok (UScalar.ofNat B.bitSize (coreJet_outBits_cMax j)) ∧
          cells'.length = cells.length ∧
          CellsMatch cells' w.val (Simplicity.BitMachine.encode value) ∧
          ∀ q, (q < w.val ∨ w.val + B.bitSize ≤ q) → bitAt cells' q = bitAt cells q := by
  have agreement := exec_core_jet_refines j cells r w a hr hw hin
  rw [run.eval_eq] at agreement
  exact agreement

end ReferenceC
