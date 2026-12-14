import BoundedC
import SimplicityCore.Verification.Analysis

/-! Bounded arithmetic and its correspondence with Rust's saturating and checked operations. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Analysis
open SimplicityCBounds

namespace SimplicityCBounds.Proof

open simplicity_core

private theorem cost_overhead_val_eq :
    analysis.COST_OVERHEAD.val = Simplicity.StaticAnalysis.costOverhead := by
  unfold analysis.COST_OVERHEAD Simplicity.StaticAnalysis.costOverhead
  decide

private theorem limit_val : limit.toNat = 4294967295 := rfl

theorem bounded_max_toNat (x y : ubounded) :
    (bounded_max x y).toNat = max x.toNat y.toNat := by
  unfold bounded_max
  split <;> omega

theorem bounded_add_toNat (x y : ubounded) :
    (bounded_add x y).toNat = min (x.toNat + y.toNat) U32.max := by
  unfold bounded_add
  have hx : x.toNat < 2 ^ 32 := x.isLt
  have hy : y.toNat < 2 ^ 32 := y.isLt
  have remaining : (limit - x).toNat = 4294967295 - x.toNat := by
    rw [BitVec.toNat_sub, limit_val]
    omega

  rw [limit_val, if_neg (by omega), remaining, u32_max_eq]
  split
  · rw [limit_val]
    omega
  · rw [BitVec.toNat_add]
    omega

theorem bounded_inc_toNat (x : ubounded) :
    (bounded_inc x).toNat = min (x.toNat + 1) U32.max := by
  have hx := x.isLt
  rw [bounded_inc, limit_val, u32_max_eq]
  split
  · rw [BitVec.toNat_add, show (1 : ubounded).toNat = 1 from rfl]
    omega
  · omega

theorem bounded_inc_eq_bounded_add_one (x : ubounded) :
    bounded_inc x = bounded_add x (BitVec.ofNat 32 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [bounded_inc_toNat, bounded_add_toNat]
  simp

theorem pad_toNat (right : Bool) (a b : ubounded) :
    (pad right a b).toNat = max a.toNat b.toNat - (if right then b.toNat else a.toNat) := by
  have ha := a.isLt
  have hb := b.isLt
  cases right <;> simp only [pad, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_sub, bounded_max_toNat] <;> omega

theorem pad_false_toNat (a b : ubounded) :
    (pad false a b).toNat = max a.toNat b.toNat - a.toNat := pad_toNat false a b

theorem pad_true_toNat (a b : ubounded) :
    (pad true a b).toNat = max a.toNat b.toNat - b.toNat := pad_toNat true a b

theorem overhead_toNat : overhead.toNat = Simplicity.StaticAnalysis.costOverhead := by
  rfl

theorem overhead_eq_rust_cost_overhead :
    overhead = analysis.COST_OVERHEAD.bv := by
  apply BitVec.eq_of_toNat_eq
  rw [overhead_toNat]
  exact cost_overhead_val_eq.symm

/-! ### Padding of a sum type -/

theorem pad_eq_ty_pad (right : Bool) (A B : Simplicity.Ty)
    (hA : A.bitSize < 2 ^ 32) (hB : B.bitSize < 2 ^ 32) :
    (pad right (BitVec.ofNat 32 A.bitSize) (BitVec.ofNat 32 B.bitSize)).toNat =
      if right then Simplicity.Ty.padR A B else Simplicity.Ty.padL A B := by
  rw [pad_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB]
  cases right <;> rfl

theorem pad_false_eq_ty_padL (A B : Simplicity.Ty)
    (hA : A.bitSize < 2 ^ 32) (hB : B.bitSize < 2 ^ 32) :
    (pad false (BitVec.ofNat 32 A.bitSize) (BitVec.ofNat 32 B.bitSize)).toNat =
      Simplicity.Ty.padL A B :=
  pad_eq_ty_pad false A B hA hB

theorem pad_true_eq_ty_padR (A B : Simplicity.Ty)
    (hA : A.bitSize < 2 ^ 32) (hB : B.bitSize < 2 ^ 32) :
    (pad true (BitVec.ofNat 32 A.bitSize) (BitVec.ofNat 32 B.bitSize)).toNat =
      Simplicity.Ty.padR A B :=
  pad_eq_ty_pad true A B hA hB

/-! ### Extracted Rust arithmetic -/

private theorem rust_gt_max_eq_c_bounded_max (x y : Std.U32) :
    (if x > y then ok x else ok y) = ok (⟨bounded_max x.bv y.bv⟩ : Std.U32) := by
  change (if y.val < x.val then ok x else ok y) = _
  unfold bounded_max
  rw [UScalar.bv_toNat, UScalar.bv_toNat]
  split
  · next h => rw [if_neg (Nat.not_le_of_lt h)]
  · next h => rw [if_pos (Nat.le_of_not_gt h)]

theorem bounded_max_eq_analysis_max (x y : Std.U32) :
    analysis.max x y = ok ⟨bounded_max x.bv y.bv⟩ :=
  rust_gt_max_eq_c_bounded_max x y

theorem bounded_max_eq_types_max (x y : Std.U32) :
    types.max x y = ok ⟨bounded_max x.bv y.bv⟩ :=
  rust_gt_max_eq_c_bounded_max x y

theorem bounded_max_eq_admission_max (x y : Std.U32) :
    admission.max x y = ok ⟨bounded_max x.bv y.bv⟩ :=
  rust_gt_max_eq_c_bounded_max x y

theorem bounded_max_eq_bit_machine_max (x y : Std.U32) :
    bit_machine.max x y = ok ⟨bounded_max x.bv y.bv⟩ :=
  rust_gt_max_eq_c_bounded_max x y

theorem bounded_add_eq_u32_saturating_add (x y : Std.U32) :
    core.num.U32.saturating_add x y = ok ⟨bounded_add x.bv y.bv⟩ := by
  rw [saturating_add_u32_eq]
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  rw [saturating_add_u32_val]
  exact (bounded_add_toNat x.bv y.bv).symm

theorem bounded_add_eq_admission_add_saturating (x y : Std.U32) :
    admission.add x y false = ok ⟨bounded_add x.bv y.bv⟩ := by
  unfold admission.add
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact bounded_add_eq_u32_saturating_add x y

theorem bounded_add_overhead_eq_analysis_cost1 (a : Std.U32) :
    analysis.cost1 a = ok ⟨bounded_add overhead a.bv⟩ := by
  unfold analysis.cost1
  rw [bounded_add_eq_u32_saturating_add, overhead_eq_rust_cost_overhead]

theorem bounded_add_overhead_eq_analysis_cost2 (a b : Std.U32) :
    analysis.cost2 a b = ok ⟨bounded_add (bounded_add overhead a.bv) b.bv⟩ := by
  unfold analysis.cost2
  rw [bounded_add_overhead_eq_analysis_cost1, bind_tc_ok, bounded_add_eq_u32_saturating_add]

theorem bounded_add_overhead_eq_analysis_cost3 (a b c : Std.U32) :
    analysis.cost3 a b c =
      ok ⟨bounded_add (bounded_add (bounded_add overhead a.bv) b.bv) c.bv⟩ := by
  unfold analysis.cost3
  rw [bounded_add_overhead_eq_analysis_cost2, bind_tc_ok, bounded_add_eq_u32_saturating_add]

/-- A checked sum returns the C value exactly when no saturation is needed. -/
private theorem checked_sum (x y : Std.U32) :
    if x.val + y.val ≤ U32.max then
      core.num.U32.checked_add x y = ok (.Some ⟨bounded_add x.bv y.bv⟩)
    else
      core.num.U32.checked_add x y = ok .None ∧
      bounded_add x.bv y.bv = BitVec.ofNat 32 U32.max := by
  obtain ⟨result, run, spec⟩ := u32_checked_add_spec x y
  rw [run]

  split at spec
  · next fits =>
    obtain ⟨value, rfl, sum⟩ := spec
    rw [if_pos fits]
    have exactSum : value = ⟨bounded_add x.bv y.bv⟩ := by
      apply UScalar.eq_of_val_eq
      change value.val = (bounded_add x.bv y.bv).toNat
      rw [sum, bounded_add_toNat, UScalar.bv_toNat, UScalar.bv_toNat, Nat.min_eq_left fits]
    rw [exactSum]
  · next overflow =>
    rw [if_neg overflow, spec]
    refine ⟨rfl, BitVec.eq_of_toNat_eq ?_⟩
    rw [bounded_add_toNat, UScalar.bv_toNat, UScalar.bv_toNat, Nat.min_eq_right (by omega)]
    rw [u32_max_eq]
    rfl

/-- C saturates when Rust analysis.add reports overflow. -/
theorem bounded_add_vs_analysis_add (x y : Std.U32) :
    if x.val + y.val ≤ U32.max then
      analysis.add x y = ok (core.result.Result.Ok ⟨bounded_add x.bv y.bv⟩)
    else
      analysis.add x y = ok (core.result.Result.Err analysis.AnalysisError.Overflow) ∧
      bounded_add x.bv y.bv = BitVec.ofNat 32 U32.max := by
  have sum := checked_sum x y
  unfold analysis.add
  split at sum
  · next fits => rw [if_pos fits, sum, bind_tc_ok]
  · next overflow =>
    rw [if_neg overflow, sum.1, bind_tc_ok]
    exact ⟨rfl, sum.2⟩

theorem bounded_inc_eq_u32_saturating_add_one (x : Std.U32) :
    core.num.U32.saturating_add x 1#u32 = ok ⟨bounded_inc x.bv⟩ := by
  rw [bounded_add_eq_u32_saturating_add, bounded_inc_eq_bounded_add_one]
  rfl

theorem bounded_inc_eq_admission_add_one (x : Std.U32) :
    admission.add x 1#u32 false = ok ⟨bounded_inc x.bv⟩ := by
  rw [bounded_add_eq_admission_add_saturating, bounded_inc_eq_bounded_add_one]
  rfl

/-- C saturates when the Rust frame increment reports overflow. -/
theorem bounded_inc_vs_bit_machine_inc (x : Std.U32) :
    if x.val < U32.max then
      bit_machine.inc x = ok (core.result.Result.Ok ⟨bounded_inc x.bv⟩)
    else
      bit_machine.inc x = ok (core.result.Result.Err bit_machine.ExecError.OutOfBounds) ∧
      bounded_inc x.bv = BitVec.ofNat 32 U32.max := by
  have sum := checked_sum x 1#u32
  have one : (1#u32).val = 1 := rfl
  simp only [one, Nat.add_one_le_iff] at sum

  unfold bit_machine.inc
  rw [bounded_inc_eq_bounded_add_one]
  split at sum
  · next fits =>
    rw [if_pos fits, sum, bind_tc_ok]
    rfl
  · next overflow =>
    rw [if_neg overflow, sum.1, bind_tc_ok]
    exact ⟨rfl, sum.2⟩

end SimplicityCBounds.Proof
