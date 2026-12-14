import Witness
import SimplicityCore.Verification.CodecValue

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM simplicity_core Simplicity
open SimplicityCore.Verification.Codec SimplicityCore.Verification.Types
open SimplicityCore.Verification.Sha256

namespace ReferenceC.Witness

/-- The C buffers contain exactly the input span consumed by a successful Rust decode.
The caller need not supply its type interpretation as a value, its padding, or its digest. -/
theorem rust_hash_eq {len : Nat} {τ : Fin len → Ty} {tys : Slice types.TyEntry} {tmrs : Slice Digest}
    {r : codec.BitReader} {w : codec.BitWriter} {s s' : Slice Std.U32} {out d b : Bytes}
    {p q : Nat} {ty : Std.U32} {digest : Digest} {blocks : Blocks} {bits : List Bool}
    (hwf : WfTyArena tys tmrs len τ) (ht : ty.val < len) (hq : q < 2^32)
    (run : codec.hash_compact_value_and_materialize (reader p) d tys ty s (writer q) b =
      ok (.Ok digest, r, s', w, out))
    (span : Reads d p bits) (stop : r.pos.val = p + bits.length) (input : blocks.represents bits) :
    (blocks.hash bits.length).toBytes = toBytesList digest := by
  have hr : Room d p 0 := by
    obtain ⟨fit, bound⟩ := span.room
    constructor <;> omega
  obtain ⟨v, reads, next, _, _, _, _, hashed⟩ :=
    hash_compact_value_and_materialize_refines hwf ht hr hq run
  rw [next, reader, val64 reads.room.2] at stop
  have same : bits = Codec.compactEncode v := by
    apply List.ext_getElem (Nat.add_left_cancel stop.symm)
    intro j hj hj'
    exact (span.bits j hj).symm.trans (reads.bits j hj')
  rw [hash_eq input, same, hashed, Codec.valueHash_eq]

end ReferenceC.Witness
