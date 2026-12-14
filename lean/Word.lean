import RootsC
import TypeAgreement
import SimplicityCore.Verification.CodecWord

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM simplicity_core Simplicity
open SimplicityCore.Verification.Codec SimplicityCore.Verification.Jets
open SimplicityCore.Verification.Merkle SimplicityCore.Verification.Sha256

namespace ReferenceC.Roots

theorem jet_eq (weight : BitVec 64) (identity : Hash256) :
    jet weight identity = Merkle.cmrJet weight identity := by
  rw [jet, block_eq]
  rfl

theorem rust_jet_eq (weight : Std.U64) (identity : Array Std.U8 32#usize) :
    ∃ out, merkle.cmr_jet weight identity = ok out ∧
      toBytesList out = (jet weight.bv (bytesToHash256 identity)).toBytes := by
  rw [jet_eq]
  exact cmr_jet_refines weight identity

/-- C pass one must supply the scribe commitment. Its lookup table and stack traversal are
outside this theorem. Passes two and three use the unit and word entries of the type table. -/
theorem word_eq (n : Nat) (w : BitVec (2 ^ n)) :
    word n (Merkle.scribeWordCmr n w) (Types.root .unit) (Types.root (.word n)) =
      Merkle.wordCmr n w := by
  rw [word, jet_eq, block_eq, block_eq, Types.root_eq, Types.root_eq]
  rfl

theorem rust_word_eq (data : Bytes) (n pos : Std.U32) (w : BitVec (2 ^ n.val))
    (exponent : n.val < 32) (room : pos.val + 2 ^ n.val ≤ 8 * data.length)
    (encoding : CellsMatch data pos.val (BitMachine.encode ((Ty.wordEquiv n.val).invFun w))) :
    ∃ out, codec.word_cmr n data pos = ok (.Ok out) ∧ toBytesList out =
      (word n.val (Merkle.scribeWordCmr n.val w) (Types.root .unit) (Types.root (.word n.val))).toBytes := by
  rw [word_eq]
  exact word_cmr_refines n pos w exponent room encoding

end ReferenceC.Roots
