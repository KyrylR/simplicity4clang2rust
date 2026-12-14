import Machine
import TypeAgreement
import SimplicityCore.Verification.BitMachine

/-! Size the extracted non-tail interpreter from the admitted program's cost.
The public Elements spend API uses a separate tail-call traversal. -/

namespace ReferenceC.Machine

open Simplicity Simplicity.StaticAnalysis
open SimplicityCore.Verification.Analysis (maxStack)
open SimplicityCore.Verification.BitMachine (execSteps execSteps_le_costBound_div_20_add_one)

variable {J : Ty → Ty → Type} {A B : Ty}

/-- The comp charge pays for the intermediate value. The overhead covers the
additional frames and continuation entries at each constructor. -/
theorem scratch (price : JetCost J) (t : Term J A B) :
    extraCells t ≤ costBound price t ∧ 50 * extraFrames t ≤ costBound price t ∧
    20 * maxStack t ≤ costBound price t + 20 := by
  induction t <;>
    simp only [extraCells, extraFrames, maxStack, costBound, costOverhead] <;> omega

/-- The cell budget covers both end types. A successful cost check rules out
clipping at the 32-bit ceiling, even at the largest Elements budget. -/
theorem admitted (bits : Nat) (price : JetCost J) (t : Term J A B)
    {n : Nat} (rank : Resources.Ranked t n) (limit : n ≤ Resources.maxNodes) (positive : 0 < bits)
    (lo hi : Nat) {row : Admission.Bounds} (scanned : Resources.scan bits price t = some row)
    (accepted : Resources.elementsCheck (Resources.finish bits A.bitSize B.bitSize row) lo hi = none) :
    A.bitSize + B.bitSize ≤ 5242880 ∧ costBound price t ≤ 4000050000 := by
  rw [Resources.scan_eq price t positive rank limit] at scanned
  cases scanned
  rw [Resources.finish_eq positive limit _ _ (Resources.frames_fit bits price t rank),
    Resources.elements_eq, Admission.check] at accepted
  simp only [Admission.totals, Admission.sat, Admission.fold_cost, Admission.clip,
    Admission.milliweight] at accepted
  split at accepted <;> first | contradiction | skip
  split at accepted <;> first | contradiction | omega

/-- Each required capacity fits an unsigned 32-bit index. This bounds the requested
allocation. It does not assert that the host can supply it. -/
theorem workspace (price : JetCost J) (t : Term J A B)
    (io : A.bitSize + B.bitSize ≤ 5242880) (cost : costBound price t ≤ 4000050000) :
    totalCells t < 2^32 ∧ totalFrames t < 2^32 ∧ maxStack t < 2^32 ∧ execSteps t < 2^32 := by
  have memory := scratch price t
  have steps := execSteps_le_costBound_div_20_add_one price t
  unfold totalCells totalFrames ioExtraFrames
  omega

def cLayout : Layout where
  width a := (Types.width a).toNat
  pad right a b := (SimplicityCBounds.pad right (Types.width a) (Types.width b)).toNat

private theorem width_exact (a : Ty) (small : a.bitSize < 2^32) :
    cLayout.width a = exactLayout.width a := by
  change (Types.width a).toNat = a.bitSize
  rw [Types.width_eq]
  omega

private theorem pad_exact (right : Bool) (a b : Ty) (ha : a.bitSize < 2^32) (hb : b.bitSize < 2^32) :
    cLayout.pad right a b = exactLayout.pad right a b := by
  have repr (x : Ty) (h : x.bitSize < 2^32) : Types.width x = BitVec.ofNat 32 x.bitSize := by
    apply BitVec.eq_of_toNat_eq
    rw [Types.width_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
    omega
  simp only [cLayout, exactLayout, repr a ha, repr b hb, SimplicityCBounds.Proof.pad_eq_ty_pad right a b ha hb]

/-- Every intermediate type that controls a frame operation fits in the parent's
non-tail cell bound. Thus the C width and padding operations are exact here. -/
theorem layout_eq (tail : Bool) (t : Term J A B) (space : totalCells t < 2^32) :
    dispatch cLayout tail t = run tail t := by
  unfold run
  unfold totalCells at space
  induction t generalizing tail <;> simp only [dispatch] <;> try rfl
  all_goals simp only [Ty.bitSize, extraCells] at *
  all_goals simp (disch := omega) only [width_exact, pad_exact, *]

/-- Admission is enough for every size calculation, even on the non-tail machine. -/
theorem admitted_layout (bits : Nat) (price : JetCost J) (t : Term J A B)
    {n : Nat} (rank : Resources.Ranked t n) (limit : n ≤ Resources.maxNodes) (positive : 0 < bits)
    (lo hi : Nat) {row : Admission.Bounds} (scanned : Resources.scan bits price t = some row)
    (accepted : Resources.elementsCheck (Resources.finish bits A.bitSize B.bitSize row) lo hi = none) :
    (∀ tail, dispatch cLayout tail t = run tail t) ∧
    totalCells t < 2^32 ∧ totalFrames t < 2^32 ∧ maxStack t < 2^32 ∧ execSteps t < 2^32 := by
  obtain ⟨io, cost⟩ := admitted bits price t rank limit positive lo hi scanned accepted
  have sizes := workspace price t io cost
  exact ⟨fun tail => layout_eq tail t sizes.1, sizes⟩

end ReferenceC.Machine
