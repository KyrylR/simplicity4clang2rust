import MachineC
import AdmissionRows
import SimplicityCore.Spec.Paper.TailBounds

/-! Interpret the lifted Core dispatch at the abstract Bit Machine instruction boundary. -/

namespace ReferenceC.Machine

open Simplicity Simplicity.BitMachine Simplicity.Paper

variable {J : Ty → Ty → Type} {A B : Ty}

def exactLayout : Layout := ⟨Ty.bitSize, fun right a b => if right then Ty.padR a b else Ty.padL a b⟩

def run (tail : Bool) (t : Term J A B) : Program := dispatch exactLayout tail t

private theorem shift_eq (tail : Bool) (n : Nat) (p : Program) :
    shift tail n p = tcoShift tail n p := by cases tail <;> rfl

theorem schedule (tail : Bool) (t : Term J A B) :
    run tail t = tcoTranslate tail t := by
  unfold run
  induction t generalizing tail <;> cases tail <;>
    simp_all [dispatch, tcoTranslate, shift_eq, exactLayout, Ty.padL, Ty.padR]

theorem off (t : Term J A B) (core : t.IsCore) (a : A.Sem) (ctx : Context) :
    exec (run false t) (fillContext ctx (localBegin B a)) =
      .running (fillContext ctx (localEnd a (t.evalCore core a))) := by
  rw [schedule false t]
  exact translateOff_correct t core a ctx

theorem on (t : Term J A B) (core : t.IsCore) (a : A.Sem) (ctx : Context) :
    exec (run true t) (fillContext ctx (localBegin B a)) =
      exec .dropFrame (fillContext ctx (localEnd a (t.evalCore core a))) := by
  rw [schedule true t]
  exact translateOn_correct t core a ctx

/-- Successful admission rules out clipping. The C cell count then bounds every abstract state. -/
theorem cells (bits : Nat) (price : StaticAnalysis.JetCost J) (t : Term J A B) (core : t.IsCore)
    {n : Nat} (rank : Resources.Ranked t n) (limit : n ≤ Resources.maxNodes) (positive : 0 < bits)
    (lo hi : Nat) {row : Admission.Bounds} (scanned : Resources.scan bits price t = some row)
    (accepted : Resources.elementsCheck (Resources.finish bits A.bitSize B.bitSize row) lo hi = none)
    (a : A.Sem) {state : RunState}
    (visited : Visited (run false t) (fillContext emptyCtx (localBegin B a)) state) :
    runStateCells state ≤ (Resources.finish bits A.bitSize B.bitSize row).cells := by
  rw [Resources.scan_eq price t positive rank limit] at scanned
  cases scanned
  rw [Resources.finish_eq positive limit _ _ (Resources.frames_fit bits price t rank)] at accepted ⊢
  rw [Resources.elements_eq, Admission.check] at accepted
  split at accepted
  · contradiction
  · rename_i fits
    rw [schedule false t] at visited
    have bound := tco_cellBound_correct t core a visited
    rw [tcoTotalCells_admission bits price t core] at fits ⊢
    unfold Admission.clip at fits ⊢
    omega

end ReferenceC.Machine
