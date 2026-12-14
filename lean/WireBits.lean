import WireC
import SimplicityCore.Spec.Codec

/-! The C cursor is the unread byte suffix and an offset into its first byte.
We observe the remaining bits on success and collapse negative returns to `none`. -/

open Simplicity.Codec Simplicity.Merkle

namespace ReferenceC.Wire

def unread (s : Stream) := (s.1.flatMap byteToBits).drop s.2.val

def observe (r : Option (Nat × Stream)) := r.map fun (v, t) => (v, unread t)

private theorem unread_cons (b : BitVec 8) (bs : List (BitVec 8)) (o : Fin 8) :
    unread (b :: bs, o) = field b.toNat (8 - o.val) ++ unread (bs, 0) := by
  match o with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl

private theorem field_split (x k n : Nat) :
    field x (k + n) = field (x >>> n) k ++ field x n := by
  induction k with
  | zero => simp [field]
  | succ k ih =>
    rw [Nat.succ_add, field, field, Nat.testBit_shiftRight, Nat.add_comm n, ih]
    rfl

theorem low_bits (v k : Nat) : field (2^k + v) k = field v k := by
  suffices ∀ j ≤ k, field (2^k + v) j = field v j from this k (Nat.le_refl _)
  intro j h
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [field, field, Nat.testBit_two_pow_add_gt (by omega), ih (by omega)]

theorem field_consumed {k v : Nat} {bs tail : List Bool} (h : readField k bs = some (v, tail)) :
    v < 2^k ∧ bs = field v k ++ tail := by
  induction k generalizing v bs with
  | zero => cases h; exact ⟨by decide, rfl⟩
  | succ k ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      rw [readField] at h
      cases e : readField k bs with
      | none => simp [e] at h
      | some pair =>
        obtain ⟨w, rest⟩ := pair
        simp only [e, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hw, rfl⟩ := ih e
        cases b
        · simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero, Nat.pow_succ, field,
            Nat.testBit_lt_two_pow hw, List.cons_append, and_true]
          omega
        · simp only [Bool.toNat_true, Nat.mul_one, Nat.add_comm w, Nat.pow_succ, field,
            Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hw, low_bits, Bool.not_false,
            List.cons_append, and_true]
          omega

private theorem read_split (k n : Nat) (bs : List Bool) :
    readField (k+n) bs = (do
      let (high, t) ← readField k bs
      let (low, u) ← readField n t
      return (2^n * high + low, u)) := by
  induction k generalizing bs with
  | zero => simp [readField]; cases readField n bs <;> rfl
  | succ k ih =>
    rw [Nat.succ_add]
    cases bs with
    | nil => rfl
    | cons b bs =>
      rw [readField, readField, ih]
      cases readField k bs with
      | none => rfl
      | some pair =>
        obtain ⟨v, rest⟩ := pair
        simp only [Option.map_some, Bind.bind, Option.bind]
        cases readField n rest with
        | none => rfl
        | some pair =>
          obtain ⟨w, tail⟩ := pair
          simp only [Option.map_some, Pure.pure,
            Option.some.injEq, Prod.mk.injEq, and_true, Nat.pow_add]
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2^n) (2^k)]
          omega

/-- The byte mask UCHAR_MAX has nine possible low-bit widths, from zero through eight. -/
private theorem mask (x n : Nat) (h : n ≤ 8) :
    x &&& (255 >>> (8 - n)) = x % 2^n := by
  have widths : ∀ k : Fin 9, 255 >>> (8 - k.val) = 2^k.val - 1 := by decide
  rw [widths ⟨n, by omega⟩, Nat.and_two_pow_sub_one_eq_mod]

/-- The low part never overlaps the shifted byte, including when it is empty. -/
private theorem combine {n low : Nat} {bs tail : List Bool}
    (h : readField n bs = some (low, tail)) (high : Nat) :
    (high <<< n) ||| low = 2^n * high + low := by
  rw [Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (field_consumed h).1]

/-- Equality includes EOF and the exact suffix. The C entry contract restricts n to 0..31.
The mathematical recurrence also works with wider accumulators. -/
theorem readNBits_eq (n : Nat) (s : Stream) :
    observe (readNBits n s) = readField n (unread s) := by
  obtain ⟨bs, o⟩ := s
  induction bs generalizing o n with
  | nil => cases n <;> simp [readNBits, unread, observe, readField]
  | cons b bs ih =>
    rw [readNBits, unread_cons]
    split
    · rename_i h
      dsimp only
      let k := 8 - o.val
      let r := n - k
      have hn : k + r = n := by unfold r k; omega
      rw [← hn, read_split, readField_field, hn]
      have hm : b.toNat &&& (255 >>> o.val) = b.toNat % 2^k := by
        simpa only [show 8 - k = o.val by unfold k; omega] using mask b.toNat k (by unfold k; omega)
      rw [hm]
      simp only [Bind.bind, Option.bind]
      have lower := ih r 0
      cases e : readNBits r (bs, 0) with
      | none => rw [e] at lower; rw [← lower]; rfl
      | some pair =>
        obtain ⟨low, t⟩ := pair
        rw [e] at lower
        have run : readField r (unread (bs, 0)) = some (low, unread t) := lower.symm
        rw [run]
        exact congrArg (fun v => some (v, unread t)) (combine run _)
    · rename_i h
      dsimp only
      let r := 8 - (o.val + n)
      rw [show 8 - o.val = n + r by unfold r; omega, field_split, List.append_assoc,
        readField_field, mask _ n (by omega)]
      exact congrArg (fun t => some (((b.toNat >>> r) % 2^n), t))
        (unread_cons b bs ⟨o.val + n, by omega⟩)

/-- At most seven zero bits may remain. A whole extra byte takes precedence. -/
theorem close_eq (s : Stream) :
    closeBitstream s =
      if 8 ≤ (unread s).length then .trailing
      else if readField (unread s).length (unread s) = some (0, []) then .done else .padding := by
  obtain ⟨bs, o⟩ := s
  match bs with
  | [] => simp [closeBitstream, unread, readField]
  | [b] =>
    have hm : b.toNat &&& (255 >>> o.val) = b.toNat % 2^(8 - o.val) := by
      simpa only [show 8 - (8 - o.val) = o.val by omega] using mask b.toNat (8 - o.val) (by omega)
    rw [closeBitstream, unread_cons, List.length_append, field_length, hm]
    rw [show unread ([], 0) = [] from rfl, List.length_nil, Nat.add_zero, readField_field]
    by_cases h : o.val = 0
    · simp [h]
    · rw [if_neg h, if_neg (show ¬ 8 ≤ 8 - o.val by omega)]
      by_cases z : b.toNat % 2^(8 - o.val) = 0
      · simp [z]
      · simp [z, Ne.symm z]
  | b :: c :: bs =>
    rw [closeBitstream, unread_cons, unread_cons, List.length_append, List.length_append,
      field_length, field_length, if_pos (by simp; omega)]

end ReferenceC.Wire
