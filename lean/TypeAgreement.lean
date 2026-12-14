import TypeC
import Compression
import Bounds

/-! Type analysis after both decoders have produced the same type. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open simplicity_core Simplicity
open SimplicityCore.Verification.Types SimplicityCore.Verification.Sha256
open SimplicityCBounds.Proof SimplicityCore.Verification.Common

namespace ReferenceC.Types

theorem root_eq (t : Ty) : root t = Merkle.typeRoot t := by
  induction t with
  | unit => rfl
  | sum a b l r | prod a b l r =>
    rw [root, l, r, block_eq, Merkle.typeRoot]
    rfl

/-- The C width saturates, even when no Rust row can be built. -/
theorem width_eq (t : Ty) : (width t).toNat = min t.bitSize 4294967295 := by
  induction t with
  | unit => rfl
  | sum a b l r =>
    rw [width, bounded_inc_toNat, bounded_max_toNat, l, r, u32_max_eq, Ty.bitSize]
    omega
  | prod a b l r =>
    rw [width, bounded_add_toNat, l, r, u32_max_eq, Ty.bitSize]
    omega

private theorem trivial_width (t : Ty) (h : width t = 0) : t.bitSize = 0 := by
  have zero := width_eq t
  rw [h] at zero
  change 0 = _ at zero
  omega

/-- Following C skip pointers through products with a trivial side preserves the exact width. -/
theorem skip_width (t : Ty) : (skip t).bitSize = t.bitSize := by
  induction t with
  | unit | sum => rfl
  | prod a b l r =>
    rw [skip, Ty.bitSize]
    split
    · rename_i h
      rw [r, trivial_width a h, Nat.zero_add]
    · split
      · rename_i h
        rw [l, trivial_width b h, Nat.add_zero]
      · rfl

theorem arena_eq {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {len : Nat} {denote : Fin len → Ty} (arena : WfTyArena tys tmrs len denote) (i : Fin len) :
    (width (denote i)).toNat = (tys.val[i.val]'(i.isLt.trans_le arena.len_le_tys)).bit_width.val ∧
    (root (denote i)).toBytes = toBytesList (tmrs.val[i.val]'(i.isLt.trans_le arena.len_le_tmrs)) := by
  obtain ⟨size, fits, digest, _⟩ := arena.entry_wf i
  rw [root_eq, digest, width_eq, ← size]
  rw [show types.MAX_CELLS.val = 2147483647 by decide +kernel] at fits
  exact ⟨Nat.min_eq_left (by omega), rfl⟩

/-- An explicit gap between computing a C width and being representable in a Rust type arena. -/
theorem width_boundary :
    (width (Ty.word 31)).toNat = 2147483648 ∧ types.MAX_CELLS.val < (Ty.word 31).bitSize := by
  rw [width_eq, Ty.word_bitSize]
  decide +kernel

end ReferenceC.Types
