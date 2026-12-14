import AdmissionC

/-! The C row formulas agree with the two tail-call modes of the consensus analysis. -/

open Simplicity Simplicity.Admission

namespace ReferenceC.Resources

theorem words_eq (x bits : Nat) (positive : 0 < bits) : words x bits = round x bits := by
  have decomposition := Nat.div_add_mod x bits
  have small := Nat.mod_lt x positive
  rw [Nat.mul_comm] at decomposition
  unfold words round
  symm
  apply Nat.div_eq_of_lt_le
  · split <;> simp only [Nat.add_mul, Nat.one_mul, Nat.zero_mul] <;> omega
  · split <;> simp only [Nat.add_mul, Nat.one_mul, Nat.zero_mul] <;> omega

/-- C performs unsigned frame arithmetic. Inside this bound neither wrapping nor clipping occurs. -/
private theorem frame_add (a b : Nat) (fits : a + b < 4294967296) :
    unsigned a b = sat a b := by
  unfold unsigned sat clip
  rw [Nat.mod_eq_of_lt fits, Nat.min_eq_left (by omega)]

private theorem cost_swap (a b : Nat) : capped a b = sat b a := by
  unfold capped sat clip
  rw [Nat.add_comm]

def Fits (n : Nat) (row : Bounds) : Prop :=
  row.frames.off ≤ 2 * n ∧ row.frames.on ≤ 2 * n

theorem comp_eq {bits n : Nat} (positive : 0 < bits) (limit : n ≤ maxNodes)
    {l r : Bounds} (left : Fits n l) (right : Fits n r) (y : Nat) :
    step bits .COMP l r 0 y 0 = combine bits .comp l r 0 y 0 := by
  unfold Fits at left right
  unfold maxNodes at limit
  simp only [step, combine, space, words_eq _ _ positive]
  rw [frame_add (max l.frames.off r.frames.on) 1 (by omega), frame_add l.frames.on 1 (by omega)]
  rw [cost_swap SimplicityCBounds.overhead.toNat, cost_swap y (capped l.cost r.cost)]
  rfl

/-- Each side charges for two copies of x. The order of the other charges differs. -/
private theorem disconnect_cost (x y b sum : Nat) :
    capped x (capped x (capped y (capped b sum))) =
      sat (sat (sat (sat sum x) x) y) b := by
  have left (a b : Nat) : min (min a 4294967295 + b) 4294967295 = min (a + b) 4294967295 := by omega
  have right (a b : Nat) : min (a + min b 4294967295) 4294967295 = min (a + b) 4294967295 := by omega
  simp only [capped, sat, clip, left, right]
  omega

theorem disconnect_eq {bits n : Nat} (positive : 0 < bits) (limit : n ≤ maxNodes)
    {l r : Bounds} (left : Fits n l) (right : Fits n r) (x y b : Nat) :
    step bits .DISCONNECT l r x y b = combine bits .disconnect l r x y b := by
  unfold Fits at left right
  unfold maxNodes at limit
  have tail : max (sat l.frames.on 1) r.frames.on + 1 < 4294967296 := by
    unfold sat clip
    omega

  simp only [step, combine, space, words_eq _ _ positive]
  rw [frame_add l.frames.on 1 (by omega), frame_add _ _ tail]
  rw [cost_swap SimplicityCBounds.overhead.toNat, disconnect_cost]
  rfl

theorem finish_eq {bits n : Nat} (positive : 0 < bits) (limit : n ≤ maxNodes)
    (src tgt : Nat) {root : Bounds} (h : Fits n root) :
    finish bits src tgt root = totals bits src tgt root := by
  unfold Fits at h
  unfold maxNodes at limit
  simp only [finish, totals, words_eq _ _ positive, Simplicity.StaticAnalysis.ioExtraFrames]
  rw [frame_add root.frames.off 2 (by omega), show sat root.frames.off 2 = sat 2 root.frames.off from cost_swap _ _]
  rfl

/-- A supplied budget and minimum in the C caller's domain need no clipping by Rust. -/
theorem decision_eq (t : Totals) {lo hi : Nat} (order : lo ≤ hi) (limit : hi ≤ maxBudget) :
    check t lo hi = Admission.check t lo hi := by
  unfold maxBudget at limit
  simp only [check, Admission.check, milliweight, Nat.min_eq_left limit,
    Nat.min_eq_left (Nat.le_trans order limit), Nat.mul_comm 1000, gt_iff_lt]

/-- The Elements caller clips both endpoints, even above the protocol ceiling. -/
theorem elements_eq (t : Totals) (lo hi : Nat) :
    elementsCheck t lo hi = Admission.check t lo hi := by
  simp only [elementsCheck, clipBudget, maxBudget, check, Admission.check, milliweight,
    Nat.min_def, Nat.mul_comm 1000, gt_iff_lt]

/-- The lower bound is strict even when both endpoints coincide. -/
theorem lower_exclusive : check ⟨0, 0, 0, 1000⟩ 1 1 = some .overweight := rfl

end ReferenceC.Resources
