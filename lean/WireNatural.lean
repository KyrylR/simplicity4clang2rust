import WireBits

/-! Positive integers in DAG lengths, child distances, word depths and jet selectors. -/

open Simplicity.Codec

namespace ReferenceC.Wire

/-- A successful parse determines its entire prefix. The value also fits the
signed result of every C helper, since the largest suffix has 30 bits. -/
theorem levels_consumed {limits : List Nat} {v : Nat} {bs tail : List Bool}
    (h : decodeLevels limits bs = some (v, tail)) :
    0 < v ∧ v < 2^(limits.headD 0 + 1) ∧ bs = encodeLevels limits.length v ++ tail := by
  induction limits generalizing bs v tail with
  | nil =>
    match bs with
    | [] | true :: _ => contradiction
    | false :: _ => cases h; exact ⟨by decide, by decide, rfl⟩
  | cons cap more ih =>
    match bs with
    | [] => contradiction
    | false :: _ =>
      cases h
      exact ⟨by decide, Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.zero_lt_succ cap), rfl⟩
    | true :: xs =>
      rw [decodeLevels] at h
      obtain ⟨⟨n, rest⟩, width, result⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at result
      split at result
      · contradiction
      rename_i bound
      obtain ⟨⟨x, t⟩, payload, value⟩ := Option.bind_eq_some_iff.mp result
      cases value
      obtain ⟨hn, _, rfl⟩ := ih width
      obtain ⟨hx, rfl⟩ := field_consumed payload
      have lo : 2 ≤ 2^n := Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) hn
      have hi : 2^n + x < 2^(n+1) := by rw [Nat.pow_succ]; omega
      have lg : (2^n + x).log2 = n := (Nat.log2_eq_iff (by omega)).2 ⟨by omega, hi⟩
      refine ⟨by omega, Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) ?_), ?_⟩
      · exact Nat.succ_le_succ (Nat.le_of_not_gt bound)
      · rw [List.length_cons, encodeLevels, if_neg (by omega), lg, low_bits,
          List.cons_append, List.append_assoc]

private theorem leading (s : Stream) (f : Nat × Stream → Option (Nat × Stream))
    (g : List Bool → Option (Nat × List Bool)) (empty : g [] = none)
    (step : ∀ b : Bool, ∀ t, observe (f (b.toNat, t)) = g (b :: unread t)) :
    observe ((readNBits 1 s).bind f) = g (unread s) := by
  have h := readNBits_eq 1 s
  cases e : readNBits 1 s with
  | none =>
    rw [e] at h
    cases u : unread s with
    | nil => exact empty.symm
    | cons b bs => rw [u] at h; contradiction
  | some pair =>
    obtain ⟨v, t⟩ := pair
    rw [e] at h
    obtain ⟨hv, eq⟩ := field_consumed (show readField 1 (unread s) = some (v, unread t) from h.symm)
    rw [eq]
    rcases show v = 0 ∨ v = 1 by omega with rfl | rfl
    · exact step false t
    · exact step true t

private theorem suffix (r : Option (Nat × Stream)) :
    observe (do
      let (n, t) ← r
      let (v, u) ← readNBits n t
      return ((1 <<< n) ||| v, u)) = (do
        let (n, t) ← observe r
        let (v, u) ← readField n t
        some (2^n + v, u)) := by
  cases r with
  | none => rfl
  | some pair =>
    obtain ⟨n, t⟩ := pair
    simp only [observe, Option.map_some, Bind.bind, Option.bind]
    rw [← readNBits_eq]
    cases e : readNBits n t with
    | none => rfl
    | some pair =>
      obtain ⟨v, u⟩ := pair
      have h := readNBits_eq n t
      rw [e] at h
      have hv := (field_consumed (show readField n (unread t) = some (v, unread u) from h.symm)).1
      have eq : (1 <<< n) ||| v = 2^n + v := by
        rw [Nat.shiftLeft_eq, Nat.one_mul, ← Nat.mul_one (2^n), ← Nat.two_pow_add_eq_or_of_lt hv]
      exact congrArg (fun z => some (z, unread u)) eq

private def Matches (p : Parser) (limits : List Nat) :=
  ∀ s, observe (p s) = decodeLevels limits (unread s)

/-- The two intermediate width checks in the spec are implicit in C. -/
private theorem positive_eq {p : Parser} {cap : Nat} {limits : List Nat} (h : Matches p limits)
    (fits : 2^(limits.headD 0 + 1) = cap + 1) : Matches (positive p) (cap :: limits) := by
  intro s
  unfold positive
  apply leading _ _ (decodeLevels (cap :: limits)) rfl
  rintro (_ | _) t
  · rfl
  · refine (suffix (p t)).trans ?_
    rw [h, decodeLevels]
    cases e : decodeLevels limits (unread t) with
    | none => rfl
    | some pair =>
      obtain ⟨v, tail⟩ := pair
      have hv := (levels_consumed e).2.1
      simp only [Bind.bind, Option.bind, show ¬ v > cap by omega, ↓reduceIte]

private theorem small : Matches decodeUpto65535 [15, 3, 1] := by
  apply positive_eq (cap := 15) _ rfl
  apply positive_eq (cap := 3) _ rfl
  apply positive_eq (cap := 1) _ rfl
  intro s
  unfold oneBitWidth
  apply leading _ _ (decodeLevels []) rfl
  rintro (_ | _) t <;> rfl

/-- Byte cursor to shared specification, including truncated and out-of-range inputs. -/
theorem decodeUptoMaxInt_eq (s : Stream) :
    observe (decodeUptoMaxInt s) = decodeNatural (unread s) := by
  unfold decodeUptoMaxInt positive decodeNatural
  apply leading _ _ (decodeLevels [30, 15, 3, 1]) rfl
  rintro (_ | _) t
  · rfl
  · refine (suffix (maxWidth t)).trans ?_
    rw [decodeLevels, ← small t, maxWidth]
    cases decodeUpto65535 t with
    | none => rfl
    | some pair =>
      obtain ⟨n, u⟩ := pair
      by_cases h : 30 < n <;> simp [observe, h]

end ReferenceC.Wire
