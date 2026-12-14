import WitnessC
import Compression
import SimplicityCore.Spec.MerkleRoot

/-! The C compressor consumes 16 big-endian words per 512-bit block. The final two
words (8 bytes) store the bit length. This leaves 14 words (56 bytes, 448 bits) for
the message, delimiter and zeros in the last block. Merkle.padBits counts zeros
after the byte containing the delimiter using 119 = 64 + 56 - 1 modulo 64. -/

open Simplicity Simplicity.Merkle
open Simplicity.SHA256 (absorb)

namespace ReferenceC.Witness

def bytes (ws : List (BitVec 32)) := ws.flatMap Hash256.wordToBytes

private theorem bytes_length (ws : List (BitVec 32)) : (bytes ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [bytes, List.flatMap_cons, List.length_append, List.length_cons,
      show (Hash256.wordToBytes w).length = 4 from rfl] at ih ⊢
    omega

private theorem words_roundtrip (ws : List (BitVec 32)) : SHA256.bytesToWords (bytes ws) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [bytes, List.flatMap_cons, Hash256.wordToBytes, List.cons_append, List.nil_append,
      SHA256.bytesToWords, Hash256.wordToBytes_roundtrip] at ih ⊢
    rw [ih]

private theorem absorb_words (h : Hash256) (ws : List (BitVec 32)) (rest : List (BitVec 8))
    (size : ws.length = 16) : absorb h (bytes ws ++ rest) = absorb (compress h ws) rest := by
  rw [SHA256.absorb_block _ _ _ (by rw [bytes_length, size]), SHA256.compressBytes,
    words_roundtrip, compress_eq h ws size]

private theorem absorb_last (h : Hash256) (ws : List (BitVec 32)) (len : Nat)
    (size : ws.length = 14) :
    absorb h (bytes ws ++ bytes (trailer len)) = compress h (ws ++ trailer len) := by
  have full : (ws ++ trailer len).length = 16 := by rw [List.length_append, size]; rfl
  rw [show bytes ws ++ bytes (trailer len) = bytes (ws ++ trailer len) from List.flatMap_append.symm,
    ← List.append_nil (bytes _), absorb_words _ _ _ full]
  rfl

private theorem unpack_word (w : BitVec 32) : (Hash256.wordToBytes w).flatMap byteToBits =
    (List.range 32).map (fun i => w.getLsbD (31 - i)) := by
  simp only [Hash256.wordToBytes, byteToBits, List.flatMap_cons, List.flatMap_nil,
    BitVec.getLsbD_extractLsb', Nat.reduceLT, decide_true, Bool.true_and]
  rfl

def bit (b : Block) (i : Nat) := (b (i / 32)).getLsbD (31 - i % 32)

private theorem unpack (b : Block) (n : Nat) : (bytes (words n b)).flatMap byteToBits =
    (List.range (32 * n)).map (bit b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [words, List.range_succ, List.map_append, bytes, List.flatMap_append, List.flatMap_append]
    rw [words, bytes] at ih
    rw [ih, List.map_singleton, List.flatMap_singleton, unpack_word, Nat.mul_succ,
      List.range_add, List.map_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp only [Function.comp_apply, bit, show (32 * n + i) / 32 = n by omega, show (32 * n + i) % 32 = i by omega]

/-- The residual block before finalization contains just the uncompressed suffix and zeros. -/
def Holds (b : Block) (xs : List Bool) : Prop :=
  ∀ i, i < 512 → bit b i = xs[i]?.getD false

private theorem mark_bit (b : Block) (len i : Nat) :
    bit (mark b len) i = (bit b i || decide (i = len % 512)) := by
  unfold bit mark
  split
  · rename_i h
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  · rw [decide_eq_false (show i ≠ len % 512 by omega), Bool.or_false]

private theorem mark_bits {b : Block} {xs : List Bool} {len n : Nat}
    (hb : Holds b xs) (hx : xs.length = len % 512) (fit : xs.length < 32 * n) (bound : n ≤ 16) :
    (bytes (words n (mark b len))).flatMap byteToBits =
      xs ++ [true] ++ List.replicate (32 * n - (xs.length + 1)) false := by
  rw [unpack, List.append_assoc]
  apply List.ext_getElem (by simp; omega)
  intro i hi _
  rw [List.length_map, List.length_range] at hi
  rw [List.getElem_map, List.getElem_range, mark_bit, hb i (by omega), ← hx]
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h, List.getElem?_eq_getElem h, decide_eq_false (by omega)]
    simp
  rw [List.getElem_append_right (by omega), List.getElem?_eq_none (by omega)]
  by_cases e : i = xs.length
  · subst i
    simp
  rw [decide_eq_false e, List.getElem_append_right (by simp; omega), List.getElem_replicate]
  rfl

private theorem trailer_bytes (len : Nat) :
    bytes (trailer len) = SHA256.u64ToBeBytes (BitVec.ofNat 64 len) := by
  have byte (start offset : Nat) (h : start ≤ 32) (k : offset ≤ 24) :
      (BitVec.ofNat 32 (len >>> start)).extractLsb' offset 8 =
        (BitVec.ofNat 64 len).extractLsb' (start + offset) 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, Nat.testBit_shiftRight,
      decide_eq_true (show offset + i < 32 by omega), decide_eq_true (show start + (offset + i) < 64 by omega),
      Nat.add_assoc]
  unfold bytes trailer
  rw [show BitVec.ofNat 32 len = BitVec.ofNat 32 (len >>> 0) from rfl]
  simp (disch := decide) only [List.flatMap_cons, Hash256.wordToBytes, byte]
  rfl

private theorem pack_append (xs ys : List Bool) (aligned : xs.length % 8 = 0) :
    bitsToBytes (xs ++ ys) = bitsToBytes xs ++ bitsToBytes ys := by
  induction xs using bitsToBytes.induct with
  | case1 _ _ _ _ _ _ _ _ _ ih =>
    simp only [List.length_cons] at aligned
    simp only [List.cons_append, bitsToBytes, ih (by omega)]
  | case2 xs hn =>
    match xs with
    | [] => rfl
    | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
    | [_, _, _, _, _, _, _] => simp at aligned
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => exact absurd rfl (hn _ _ _ _ _ _ _ _ _)

private theorem pack_zeros (n : Nat) :
    bitsToBytes (List.replicate (8 * n) false) = List.replicate n 0#8 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm, ← List.replicate_append_replicate, List.replicate_succ]
    exact congrArg (List.cons 0#8) ih

private theorem mark_bytes {b : Block} {xs : List Bool} {len n : Nat}
    (hb : Holds b xs) (hx : xs.length = len % 512) (fit : xs.length < 32 * n) (bound : n ≤ 16) :
    bytes (words n (mark b len)) =
      bitsToBytes (xs ++ [true] ++ List.replicate (7 - len % 8) false) ++
        List.replicate (4 * n - (xs.length / 8 + 1)) 0#8 := by
  have roundtrip := bitsToBytes_flatMap_append (bytes (words n (mark b len))) []
  rw [List.append_nil, show bitsToBytes [] = [] from rfl, List.append_nil, mark_bits hb hx fit bound,
    show 32 * n - (xs.length + 1) = (7 - len % 8) + 8 * (4 * n - (xs.length / 8 + 1)) by omega,
    ← List.replicate_append_replicate, ← List.append_assoc, pack_append _ _ (by simp; omega), pack_zeros] at roundtrip
  exact roundtrip.symm

/-- Both paths of sha256_end, with an arbitrary incoming midstate. -/
theorem finish_eq {b : Block} {xs : List Bool} {len : Nat} (h : Hash256)
    (hb : Holds b xs) (hx : xs.length = len % 512) :
    finish h b len = absorb h (bitsToBytes (xs ++ [true] ++ List.replicate (7 - len % 8) false) ++
      List.replicate ((119 - len / 8 % 64) % 64) 0#8 ++ SHA256.u64ToBeBytes (BitVec.ofNat 64 len)) := by
  rw [finish, ← trailer_bytes]
  split
  · -- Compress the marked block before the 56 zero bytes and length.
    have hp := mark_bytes (n := 16) hb hx (by omega) (by decide)
    rw [show (119 - len / 8 % 64) % 64 = (4 * 16 - (xs.length / 8 + 1)) + 56 by omega,
      ← List.replicate_append_replicate, ← List.append_assoc, ← hp, List.append_assoc, absorb_words _ _ _ rfl,
      show List.replicate 56 0#8 = bytes (List.replicate 14 0#32) from rfl,
      absorb_last _ _ _ rfl]
  · -- Delimiter, zeros and length all fit in the pending block.
    have hp := mark_bytes (n := 14) hb hx (by omega) (by decide)
    rw [show (119 - len / 8 % 64) % 64 = 4 * 14 - (xs.length / 8 + 1) by omega,
      ← hp, absorb_last _ _ _ rfl]

/-- The complete blocks passed to the compressor, in order, and the last zero-filled buffer.
Only words 0 through 15 of a block are read. -/
structure Blocks where
  full : List Block
  pending : Block

def Blocks.prefix (s : Blocks) := s.full.flatMap fun b => bytes (words 16 b)

/-- Input traversal contract. This concerns only input bits, never a digest or a midstate. -/
def Blocks.represents (s : Blocks) (bits : List Bool) : Prop :=
  ∃ xs : List Bool, xs.length < 512 ∧ bits = s.prefix.flatMap byteToBits ++ xs ∧ Holds s.pending xs

private def firstBlock (xs : List Bool) : Block := fun i =>
  (BitVec.ofBoolListBE ((List.range 32).map fun j => xs[32 * i + j]?.getD false)).cast (by simp)

private theorem firstBlock_bit (xs : List Bool) (i : Nat) :
    bit (firstBlock xs) i = xs[i]?.getD false := by
  simp only [bit, firstBlock, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListBE,
    List.length_map, List.length_range, decide_eq_true (show 31 - i % 32 < 32 by omega), Bool.true_and]
  rw [show 32 - 1 - (31 - i % 32) = i % 32 by omega, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp; omega),
    List.getElem_map, List.getElem_range, Nat.div_add_mod]
  rfl

/-- Canonical buffers for the abstract bit stream. The C byte traversal must
produce these contents in its 16 live words, including an empty residual block
after an exact multiple of 512 bits. -/
def buffers (xs : List Bool) : Blocks :=
  if xs.length < 512 then ⟨[], firstBlock xs⟩
  else
    let rest := buffers (xs.drop 512)
    ⟨firstBlock xs :: rest.full, rest.pending⟩
termination_by xs.length
decreasing_by simp; omega

theorem buffers_represent (xs : List Bool) : (buffers xs).represents xs := by
  rw [buffers]
  split
  · exact ⟨xs, by assumption, rfl, fun i _ => firstBlock_bit xs i⟩
  have head : (bytes (words 16 (firstBlock xs))).flatMap byteToBits = xs.take 512 := by
    rw [unpack]
    apply List.ext_getElem (by simp; omega)
    intro i _ hi
    rw [List.getElem_map, List.getElem_range, firstBlock_bit, List.getElem_take,
      List.getElem?_eq_getElem (by simp at hi; omega)]
    rfl
  obtain ⟨tail, bound, splitBits, hb⟩ := buffers_represent (xs.drop 512)
  refine ⟨tail, bound, ?_, hb⟩
  simp only [Blocks.prefix, List.flatMap_cons, List.flatMap_append, List.append_assoc, head]
  unfold Blocks.prefix at splitBits
  rw [← splitBits, List.take_append_drop]
termination_by xs.length
decreasing_by simp; omega

def Blocks.hash (s : Blocks) (len : Nat) : Hash256 :=
  finish (s.full.foldl (fun h b => compress h (words 16 b)) initial) s.pending len

private theorem absorb_prefix (bs : List Block) (h : Hash256) (rest : List (BitVec 8)) :
    absorb h ((bs.flatMap fun b => bytes (words 16 b)) ++ rest) =
      absorb (bs.foldl (fun a b => compress a (words 16 b)) h) rest := by
  induction bs generalizing h with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons, List.append_assoc, absorb_words _ _ _ rfl, List.foldl_cons, ih]

private theorem prefix_length (s : Blocks) : (s.prefix.flatMap byteToBits).length = 512 * s.full.length := by
  unfold Blocks.prefix
  induction s.full with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons, List.flatMap_append, List.length_append, unpack,
      List.length_map, List.length_range, List.length_cons, ih]
    omega

theorem hash_eq {s : Blocks} {bits : List Bool} (input : s.represents bits) :
    s.hash bits.length = hashBits bits := by
  obtain ⟨xs, size, splitBits, hb⟩ := input
  have hx : xs.length = bits.length % 512 := by
    rw [splitBits, List.length_append, prefix_length]
    omega
  rw [Blocks.hash, finish_eq _ hb hx]
  change _ = absorb SHA256.iv (padBits bits)
  unfold padBits
  generalize bits.length = n
  simp only [splitBits, List.append_assoc, bitsToBytes_flatMap_append, Blocks.prefix, absorb_prefix]
  rfl

theorem valueHash_eq {s : Blocks} {B : Ty} {v : B.Sem} (input : s.represents (compactBits v)) :
    s.hash (compactBits v).length = valueHash v :=
  hash_eq input

/-- Feed compact bits to the lifted compressor using the abstract input traversal. -/
def compactHash {B : Ty} (v : B.Sem) : Hash256 :=
  let bits := compactBits v
  (buffers bits).hash bits.length

theorem compact_hash_eq {B : Ty} (v : B.Sem) : compactHash v = valueHash v :=
  valueHash_eq (buffers_represent _)

end ReferenceC.Witness
