import AdmissionRules

/-! Interpret the extracted row update on the typed DAG unfolded along its edges. -/

open Simplicity Simplicity.Admission

namespace ReferenceC.Resources

variable {J : Ty → Ty → Type}

/-- Each child comes from an earlier row. FAIL has no executable C row. -/
def Ranked : {A B : Ty} → Term J A B → Nat → Prop
  | _, _, .fail _ _, _ => False
  | _, _, .comp l r, n | _, _, .case l r, n | _, _, .pair l r, n | _, _, .disconnect l r, n =>
    (∃ i < n, Ranked l i) ∧ (∃ j < n, Ranked r j)
  | _, _, .injl t, n | _, _, .injr t, n | _, _, .take t, n | _, _, .drop t, n
  | _, _, .assertl t _, n | _, _, .assertr _ t, n => ∃ i < n, Ranked t i
  | _, _, .iden, _ | _, _, .unit, _ | _, _, .word _ _, _ | _, _, .witness _, _ | _, _, .jet _, _ => True

/-- A hidden sibling consumes no resources. Irrelevant arguments of each C tag use zero. -/
def scan (bits : Nat) (jc : StaticAnalysis.JetCost J) : {A B : Ty} → Term J A B → Option Bounds
  | A, _, .iden => some (step bits .IDEN hidden hidden A.bitSize 0 0)
  | _, _, .unit => some (step bits .UNIT hidden hidden 0 0 0)
  | _, _, .injl t => do return step bits .INJL (← scan bits jc t) hidden 0 0 0
  | _, _, .injr t => do return step bits .INJR (← scan bits jc t) hidden 0 0 0
  | _, _, .take t => do return step bits .TAKE (← scan bits jc t) hidden 0 0 0
  | _, _, .drop t => do return step bits .DROP (← scan bits jc t) hidden 0 0 0
  | _, _, .assertl t _ => do return step bits .ASSERTL (← scan bits jc t) hidden 0 0 0
  | _, _, .assertr _ t => do return step bits .ASSERTR hidden (← scan bits jc t) 0 0 0
  | _, _, .case l r => do return step bits .CASE (← scan bits jc l) (← scan bits jc r) 0 0 0
  | _, _, .pair l r => do return step bits .PAIR (← scan bits jc l) (← scan bits jc r) 0 0 0
  | _, _, .comp (B := B) l r => do
    return step bits .COMP (← scan bits jc l) (← scan bits jc r) 0 B.bitSize 0
  | A, .prod B _, .disconnect (C := C) l r => do
    return step bits .DISCONNECT (← scan bits jc l) (← scan bits jc r)
      (Ty.prod (.word 8) A).bitSize (Ty.prod B C).bitSize B.bitSize
  | _, B, .witness _ => some (step bits .WITNESS hidden hidden B.bitSize 0 0)
  | _, _, .word n _ => some (step bits .WORD hidden hidden (Ty.word n).bitSize 0 0)
  | _, _, .jet j => some (step bits .JET hidden hidden (jc.cost j) 0 0)
  | _, _, .fail _ _ => none

theorem hidden_eq (bits : Nat) : step bits .HIDDEN hidden hidden 0 0 0 = hidden := rfl

private theorem earlier {i n : Nat} {row : Bounds} (h : Fits i row) (lt : i < n) :
    Fits (n - 1) row := by
  unfold Fits at *
  omega

private theorem combine_fits {n bits x y b : Nat} {l r : Bounds} {op : Shape}
    (positive : 0 < n) (left : Fits (n - 1) l) (right : Fits (n - 1) r) :
    Fits n (combine bits op l r x y b) := by
  cases op <;> simp only [Fits, combine, peak, sat, clip] at * <;> omega

/-- Both frame modes use at most two extra frames per preceding row. -/
theorem frames_fit {A B : Ty} (bits : Nat) (jc : StaticAnalysis.JetCost J)
    (t : Term J A B) {n : Nat} (rank : Ranked t n) : Fits n (fold bits jc t) := by
  induction t generalizing n with
  | fail => exact False.elim rank
  | iden | unit | word | witness | jet =>
    simp [fold, Fits, combine, peak, hidden]
  | injl _ ih | injr _ ih | take _ ih | drop _ ih | assertl _ _ ih | assertr _ _ ih =>
    obtain ⟨i, lt, child⟩ := rank
    have fits := ih child
    simp only [fold, Fits, combine, peak, hidden] at fits ⊢
    omega
  | comp _ _ lhs rhs | case _ _ lhs rhs | pair _ _ lhs rhs | disconnect _ _ lhs rhs =>
    obtain ⟨⟨i, ilt, l⟩, ⟨j, jlt, r⟩⟩ := rank
    rw [fold]
    exact combine_fits (by omega) (earlier (lhs l) ilt) (earlier (rhs r) jlt)

/-- The caller's frame allocation assertion includes the initial read and write frames. -/
theorem frame_bound {A B : Ty} (bits : Nat) (jc : StaticAnalysis.JetCost J)
    (t : Term J A B) {n : Nat} (rank : Ranked t n) :
    (finish bits A.bitSize B.bitSize (fold bits jc t)).frames ≤ 2 * (n + 1) := by
  have off := (frames_fit bits jc t rank).1
  simp only [finish, unsigned]
  exact Nat.le_trans (Nat.mod_le _ _) (by omega)

private theorem charge (a : Nat) :
    capped SimplicityCBounds.overhead.toNat a = sat a StaticAnalysis.costOverhead := by
  unfold capped sat clip
  rw [Nat.add_comm]
  rfl

/-- All C rows, including both tail-call modes and unsigned word counts, agree. -/
theorem scan_eq {A B : Ty} {bits n : Nat} (jc : StaticAnalysis.JetCost J)
    (t : Term J A B) (positive : 0 < bits) (rank : Ranked t n) (limit : n ≤ maxNodes) :
    scan bits jc t = some (fold bits jc t) := by
  induction t generalizing n with
  | fail => exact False.elim rank
  | iden | unit | word | witness | jet =>
    simp only [scan, fold, step, combine, space, peak, hidden, Nat.max_zero, charge] <;> rfl
  | injl _ ih | injr _ ih | take _ ih | drop _ ih | assertl _ _ ih | assertr _ _ ih =>
    obtain ⟨i, lt, child⟩ := rank
    rw [scan, ih child (by omega), fold]
    simp only [Option.bind_eq_bind, Option.bind_some, pure, step, combine, space, peak, hidden,
      Nat.max_zero, Nat.zero_max, charge]
  | comp l r lhs rhs | case l r lhs rhs | pair l r lhs rhs | disconnect l r lhs rhs =>
    obtain ⟨⟨i, ilt, left⟩, ⟨j, jlt, right⟩⟩ := rank
    have hl := earlier (frames_fit bits jc l left) ilt
    have hr := earlier (frames_fit bits jc r right) jlt
    have bounded : n - 1 ≤ maxNodes := by omega

    rw [scan, lhs left (by omega), rhs right (by omega), fold]
    simp only [Option.bind_eq_bind, Option.bind_some, pure, comp_eq positive bounded hl hr,
      disconnect_eq positive bounded hl hr]
    all_goals simp only [step, combine, space, peak, Nat.max_assoc, charge] <;> rfl

end ReferenceC.Resources
