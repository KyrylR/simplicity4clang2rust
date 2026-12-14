import WireNatural
import SimplicityCore.Verification.CodecSpan

/-! Compare the C and extracted Rust decoders at any bit position in the same bytes. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM simplicity_core Simplicity.Codec Simplicity.Merkle
open SimplicityCore.Verification.Codec SimplicityCore.Verification.Jets

namespace ReferenceC.Wire

/-- Same backing bytes and cursor, expressed as the unconsumed suffix of C's array. -/
def streamAt (d : Bytes) (p : Nat) : Stream :=
  ((d.val.map (·.bv)).drop (p / 8), ⟨p % 8, by omega⟩)

private theorem remaining (d : Bytes) (p : Nat) (hp : p ≤ 8 * d.length)
    (fit : 8 * d.length < 2^64) :
    Reads d p (unread (streamAt d p)) ∧ p + (unread (streamAt d p)).length = 8 * d.length := by
  have length : p + (unread (streamAt d p)).length = 8 * d.length := by
    have bytes (xs : List (BitVec 8)) : (xs.flatMap byteToBits).length = 8 * xs.length := by
      induction xs with
      | nil => rfl
      | cons b bs ih =>
        rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
        change 8 + _ = _
        omega
    simp only [unread, streamAt, List.length_drop, bytes, List.length_map]
    change p + (8 * (d.length - p / 8) - p % 8) = _
    omega
  refine ⟨⟨⟨length.le, length.trans_lt fit⟩, ?_⟩, length⟩
  intro j hj
  have addr : (p + j) / 8 < d.length := by omega
  have get := List.getElem?_eq_getElem hj
  simp only [unread, streamAt, List.getElem?_drop, unpack_get, List.getElem?_map,
    show p / 8 + (p % 8 + j) / 8 = (p+j) / 8 by omega,
    show (p % 8 + j) % 8 = (p+j) % 8 by omega] at get
  rw [List.getElem?_eq_getElem (show (p+j) / 8 < d.val.length from addr)] at get
  simpa only [unread, streamAt, bitAt, addr, ↓reduceDIte, Option.map_some, Option.some.injEq] using get

private theorem prefix_of_reads {d : Bytes} {p : Nat} {xs bs : List Bool}
    (allBits : Reads d p bs) (endPos : p + bs.length = 8 * d.length) (read : Reads d p xs) :
    ∃ tail, bs = xs ++ tail := by
  have le : xs.length ≤ bs.length := by have := read.room.1; omega
  have eq : bs.take xs.length = xs := by
    refine List.ext_getElem (by simp [le]) ?_
    intro j hj hk
    rw [List.getElem_take, ← read.bits j hk, allBits.bits j (by omega)]
  exact ⟨bs.drop xs.length, by rw [← eq, List.length_take, min_eq_left le, List.take_append_drop]⟩

/-- All field widths permitted by C, from empty reads through 31 bits.
The Rust loop must return an error if C runs out of input. -/
theorem rust_read_eq (d : Bytes) (p n : Nat) (hp : p ≤ 8 * d.length)
    (fit : 8 * d.length < 2^64) (hn : n < 32) :
    match readNBits n (streamAt d p) with
    | none => ∃ e t, codec.BitReader.read (reader p) d (u32 n) = ok (.Err e, t)
    | some (v, t) =>
      v < 2^n ∧ unread (streamAt d p) = field v n ++ unread t ∧
      codec.BitReader.read (reader p) d (u32 n) = ok (.Ok (u32 v), reader (p+n)) := by
  obtain ⟨allBits, endPos⟩ := remaining d p hp fit
  have agree := readNBits_eq n (streamAt d p)
  cases c : readNBits n (streamAt d p) with
  | none =>
    rw [c] at agree
    obtain ⟨⟨answer, t⟩, run, _⟩ := WP.spec_imp_exists (BitReader.read_total (reader p) d (u32 n))
    cases answer with
    | Err e => exact ⟨e, t, run⟩
    | Ok x =>
      have hx : codec.BitReader.bits (reader p) d (u32 n) = ok (x, t) := by
        rw [codec.BitReader.bits, run]; rfl
      have clean : t.error = .None := by
        unfold codec.BitReader.read at run
        obtain ⟨_, _, run⟩ := bind_success run
        split at run
        · obtain ⟨⟨_, _⟩, _, run⟩ := bind_success run
          dsimp only [Std.uncurry] at run
          split at run <;> cases run
          assumption
        · cases run
      have pos : (reader p).pos.val = p := val64 (by omega)
      obtain ⟨_, h⟩ := bits_consumed hx clean (by omega)
      have read := h.reads
      have width : (u32 n).val = n := val32 (by omega)
      rw [pos, width] at read
      obtain ⟨tail, eq⟩ := prefix_of_reads allBits endPos read
      rw [eq, readField_field] at agree
      contradiction
  | some pair =>
    obtain ⟨v, t⟩ := pair
    rw [c] at agree
    have decoded : readField n (unread (streamAt d p)) = some (v, unread t) := agree.symm
    obtain ⟨hv, eq⟩ := field_consumed decoded
    rw [eq] at allBits
    exact ⟨hv, eq, read_field (by omega) hv allBits.split.1⟩

/-- The comparison covers every clean, in-bounds Rust cursor with a representable
end position. On success both decoders consume exactly the same prefix. On failure
Rust actually returns an error. Neither error identity nor failed cursors are compared. -/
theorem rust_natural_eq (d : Bytes) (p : Nat) (hp : p ≤ 8 * d.length)
    (fit : 8 * d.length < 2^64) :
    match decodeUptoMaxInt (streamAt d p) with
    | none => ∃ e t, codec.decode_natural (reader p) d = ok (.Err e, t)
    | some (v, t) =>
      0 < v ∧ v < 2^31 ∧ unread (streamAt d p) = encodeNatural v ++ unread t ∧
      codec.decode_natural (reader p) d = ok (.Ok (u32 v), reader (p + (encodeNatural v).length)) := by
  obtain ⟨allBits, endPos⟩ := remaining d p hp fit
  have agree := decodeUptoMaxInt_eq (streamAt d p)
  cases c : decodeUptoMaxInt (streamAt d p) with
  | none =>
    rw [c] at agree
    obtain ⟨⟨answer, t⟩, run, _⟩ := WP.spec_imp_exists (decode_natural_total (reader p) d)
    cases answer with
    | Err e => exact ⟨e, t, run⟩
    | Ok x =>
      obtain ⟨lo, hi, h⟩ := decode_natural_sound run
      have pos : (reader p).pos.val = p := val64 (by omega)
      have read := h.reads
      rw [pos] at read
      obtain ⟨tail, eq⟩ := prefix_of_reads allBits endPos read
      rw [eq, decodeNatural_encodeNatural _ lo (by omega)] at agree
      contradiction
  | some pair =>
    obtain ⟨v, t⟩ := pair
    rw [c] at agree
    have decoded : decodeLevels [30, 15, 3, 1] (unread (streamAt d p)) = some (v, unread t) := agree.symm
    obtain ⟨lo, hi, eq⟩ := levels_consumed decoded
    change v < 2^31 at hi
    rw [eq] at allBits
    exact ⟨lo, hi, eq, decode_natural_refines lo (by omega) allBits.split.1⟩

open SimplicityCore.Verification.Common

/-- Rust computes alignment by wrapping negation followed by a three-bit mask. -/
private def pad (p : Nat) : Std.U32 :=
  (⟨(0#u32).bv - (UScalar.cast .U32 (u64 p)).bv⟩ : Std.U32) &&& 7#u32

private theorem read_padding {d : Bytes} {p : Nat} {bs : List Bool}
    (h : Reads d p bs) (endPos : p + bs.length = 8 * d.length) (short : bs.length < 8) :
    ∃ v, readField bs.length bs = some (v, []) ∧ (u32 v = 0#u32 ↔ v = 0) ∧
      codec.BitReader.read (reader p) d (pad p) = ok (.Ok (u32 v), reader (p + bs.length)) := by
  have width : pad p = u32 bs.length := by
    apply UScalar.eq_of_val_eq
    rw [pad, UScalar.val_and, val32 (by omega)]
    change (0#32 - (UScalar.cast .U32 (u64 p)).bv).toNat &&& (2^3-1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_sub, UScalar.bv_toNat, UScalar.cast_val_eq]
    have := h.room.2
    rw [val64 (by omega)]
    change (2^32 - p % 2^32 + 0) % 2^32 % 8 = _
    omega
  obtain ⟨v, hv, fieldRead⟩ := field_exists h.room
  have eq : bs = field v bs.length := by
    refine List.ext_getElem (field_length _ _).symm ?_
    intro j hj hk
    rw [← h.bits j hj, fieldRead.bits j hk]
  refine ⟨v, ?_, ?_, width.symm ▸ read_field (by omega) hv fieldRead⟩
  · have run := readField_field v bs.length []
    rwa [List.append_nil, ← eq, Nat.mod_eq_of_lt hv] at run
  · rw [u32_eq_iff, val32 (hv.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
    rfl

def closeResult : Close → core.result.Result Unit codec.CodecError
  | .done => .Ok ()
  | .trailing => .Err .TrailingBytes
  | .padding => .Err .Padding

/-- Closing preserves both rejection categories, including their priority. -/
theorem rust_close_eq (d : Bytes) (p : Nat) (hp : p ≤ 8 * d.length)
    (fit : 8 * d.length < 2^64) :
    codec.BitReader.close (reader p) d = ok (closeResult (closeBitstream (streamAt d p))) := by
  obtain ⟨allBits, endPos⟩ := remaining d p hp fit
  have pos : (u64 p).val = p := val64 (by omega)
  have fits : codec.fits (Slice.len d) (u64 p) = ok true := fits_ok (by rw [pos, Slice.len_val]; omega)
  -- Rust looks ahead one byte only at positions ≤ u64::MAX - 8.
  have max : (core.num.U64.MAX - 8#u64) = ok (u64 (2^64 - 9)) := rfl
  have extra (h : u64 p ≤ u64 (2^64 - 9)) :
      codec.fits (Slice.len d) ⟨(u64 p).bv + (8#u64).bv⟩ =
        ok (decide (8 ≤ (unread (streamAt d p)).length)) := by
    rw [UScalar.le_equiv, val64 (by decide : 2^64 - 9 < 2^64), pos] at h
    have add : (⟨(u64 p).bv + (8#u64).bv⟩ : Std.U64).val = p + 8 := by
      change ((u64 p).bv + 8#64).toNat = _
      rw [BitVec.toNat_add, UScalar.bv_toNat, pos]
      exact Nat.mod_eq_of_lt (show p + 8 < 2^64 by omega)
    obtain ⟨b, run, _⟩ := WP.spec_imp_exists (fits_total (Slice.len d) ⟨(u64 p).bv + (8#u64).bv⟩)
    have iff := fits_iff (n := Slice.len d) (p := ⟨(u64 p).bv + (8#u64).bv⟩)
    rw [run, add, Slice.len_val, ok.injEq] at iff
    rw [run]
    exact congrArg RustM.ok (Bool.eq_iff_iff.mpr (by rw [iff, decide_eq_true_eq]; omega))
  rw [close_eq]
  simp only [codec.BitReader.close, reader, slice_len_ok, bind_tc_ok, fits, max, u64_wrap_add,
    lift, u32_wrap_sub]
  by_cases long : 8 ≤ (unread (streamAt d p)).length
  · have h : u64 p ≤ u64 (2^64 - 9) := by rw [UScalar.le_equiv, pos, val64 (by decide)]; omega
    simp only [h, ↓reduceIte, extra h, long, decide_true, bind_tc_ok, closeResult]
  · obtain ⟨v, bits, zero, run⟩ := read_padding allBits endPos (Nat.lt_of_not_ge long)
    unfold reader pad at run
    by_cases h : u64 p ≤ u64 (2^64 - 9)
    on_goal 1 => simp only [h, ↓reduceIte, extra h, long, decide_false, bind_tc_ok, Bool.false_eq_true]
    on_goal 2 => simp only [h, ↓reduceIte, long]
    all_goals
      simp only [run, bind_tc_ok, Std.uncurry, bits, Option.some.injEq, Prod.mk.injEq, and_true, zero]
      split <;> rfl

end ReferenceC.Wire
