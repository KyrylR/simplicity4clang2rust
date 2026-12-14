import Commitments
import SimplicityCore.Verification.Merkle

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM simplicity_core
open SimplicityCore.Verification.Merkle SimplicityCore.Verification.Sha256

namespace ReferenceC

local notation "Digest" => Array Std.U8 32#usize

/-- Rust represents both pruned assertions by the case commitment. -/
def rustNode (tag : Tag) (l r : Digest) : RustM Digest :=
  match tag with
  | .COMP => merkle.cmr_comp l r
  | .PAIR => merkle.cmr_pair l r
  | .CASE | .ASSERTL | .ASSERTR => merkle.cmr_case l r
  | .DISCONNECT => merkle.cmr_disconnect l
  | .INJL => merkle.cmr_injl l
  | .INJR => merkle.cmr_injr l
  | .TAKE => merkle.cmr_take l
  | .DROP => merkle.cmr_drop l
  | .IDEN => merkle.cmr_iden
  | .UNIT => merkle.cmr_unit
  | .WITNESS => merkle.cmr_witness

/-- Both extracted functions produce the same bytes for arbitrary child commitments. -/
theorem rust_node_eq (tag : Tag) (l r : Digest) :
    ∃ out, rustNode tag l r = ok out ∧
      toBytesList out = (node tag (bytesToHash256 l) (bytesToHash256 r)).toBytes := by
  rw [node_eq]
  cases tag with
  | COMP => exact cmr_comp_refines l r
  | PAIR => exact cmr_pair_refines l r
  | CASE | ASSERTL | ASSERTR => exact cmr_case_refines l r
  | DISCONNECT => exact cmr_disconnect_refines l
  | INJL => exact cmr_injl_refines l
  | INJR => exact cmr_injr_refines l
  | TAKE => exact cmr_take_refines l
  | DROP => exact cmr_drop_refines l
  | IDEN => exact cmr_iden_refines
  | UNIT => exact cmr_unit_refines
  | WITNESS => exact cmr_witness_refines

theorem rust_block_eq (s : Array Std.U32 8#usize) (l r : Digest) :
    ∃ out, sha256.compress_2x32 s l r = ok out ∧
      toHash256 out = block (toHash256 s) (bytesToHash256 l) (bytesToHash256 r) := by
  rw [block_eq]
  exact compress_2x32_refines s l r _ _ (bytesToHash256_toBytes l).symm (bytesToHash256_toBytes r).symm

end ReferenceC
