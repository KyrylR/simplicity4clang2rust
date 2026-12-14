import Bounds

/-! C arithmetic for type widths, padding, resource totals and costs in the extracted Rust implementation. -/

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common
open SimplicityCore.Verification.Types
open SimplicityCore.Verification.Node
open SimplicityCore.Verification.Analysis
open SimplicityCBounds

namespace SimplicityCBounds.Proof

open simplicity_core

private theorem max_cells_le_u32_max : types.MAX_CELLS.val ≤ U32.max := by
  have h1 : types.MAX_CELLS.val = 2147483647 := by decide +kernel
  rw [h1, u32_max_eq]
  omega

private theorem pad_result {value : Std.U32} {expected : ubounded}
    (agree : value.val = expected.toNat) :
    ok (core.result.Result.Ok value : core.result.Result Std.U32 types.TyError) =
      ok (core.result.Result.Ok ⟨expected⟩) := by
  have same : value = ⟨expected⟩ := UScalar.eq_of_val_eq agree
  rw [same]

/-- Padding from the two child widths agrees with Rust for every valid sum entry. -/
theorem ty_pad_left_right_eq_c_pad_refines
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (len : Std.Usize) (denote : Fin len.val → Simplicity.Ty)
    (hwf : WfTyArena tys tmrs len.val denote)
    (sum_idx : Std.U32) (hidx : sum_idx.val < len.val)
    (htag : (tys.val[sum_idx.val]'(hidx.trans_le hwf.len_le_tys)).tag = types.TY_SUM) :
    let e := tys.val[sum_idx.val]'(hidx.trans_le hwf.len_le_tys)
    ∃ (hl : e.left.val < len.val) (hr : e.right.val < len.val),
      let leftBw := (tys.val[e.left.val]'(hl.trans_le hwf.len_le_tys)).bit_width
      let rightBw := (tys.val[e.right.val]'(hr.trans_le hwf.len_le_tys)).bit_width
      types.ty_pad_left tys len sum_idx = ok (core.result.Result.Ok ⟨pad false leftBw.bv rightBw.bv⟩) ∧
      types.ty_pad_right tys len sum_idx = ok (core.result.Result.Ok ⟨pad true leftBw.bv rightBw.bv⟩) := by
  obtain ⟨leftBefore, rightBefore, sum⟩ := wfTy_sum_of_tag hwf ⟨sum_idx.val, hidx⟩ htag
  have hl := Nat.lt_trans leftBefore hidx
  have hr := Nat.lt_trans rightBefore hidx
  have leftWidth := (hwf.entry_wf ⟨_, hl⟩).1
  have rightWidth := (hwf.entry_wf ⟨_, hr⟩).1

  have leftPad := ty_pad_left_refines tys tmrs len denote hwf sum_idx
  have rightPad := ty_pad_right_refines tys tmrs len denote hwf sum_idx
  rw [dif_pos hidx, sum] at leftPad rightPad
  obtain ⟨_, runLeft, padLeft⟩ := leftPad
  obtain ⟨_, runRight, padRight⟩ := rightPad

  refine ⟨hl, hr, ?_, ?_⟩
  · rw [runLeft]
    apply pad_result
    rw [pad_false_toNat, padLeft, Simplicity.Ty.padL, ← leftWidth, ← rightWidth]
    rfl
  · rw [runRight]
    apply pad_result
    rw [pad_true_toNat, padRight, Simplicity.Ty.padR, ← leftWidth, ← rightWidth]
    rfl

/-- The arena records the denoted width at the new index. Only the width formula differs by type. -/
private theorem binary_width
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {len : Std.Usize} {denote : Fin len.val → Simplicity.Ty}
    {hwf : WfTyArena tys tmrs len.val denote} {left right tag : Std.U32}
    {mk : Simplicity.Ty → Simplicity.Ty → Simplicity.Ty} {push}
    (spec : BinaryPushSpec hwf left right tag mk push)
    (width : ubounded → ubounded → ubounded)
    (formula : ∀ (a b : Simplicity.Ty) (x y : Std.U32),
      x.val = a.bitSize → y.val = b.bitSize →
      (width x.bv y.bv).toNat = min (mk a b).bitSize U32.max) :
    ∃ res tys' tmrs' len', push = ok (res, tys', tmrs', len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (hl : left.val < len.val) (hr : right.val < len.val)
          (hidx : idx.val < tys'.length),
          let leftBw := (tys.val[left.val]'(hl.trans_le hwf.len_le_tys)).bit_width
          let rightBw := (tys.val[right.val]'(hr.trans_le hwf.len_le_tys)).bit_width
          (tys'.val[idx.val]'hidx).bit_width = ⟨width leftBw.bv rightBw.bv⟩
      | core.result.Result.Err _ => True := by
  obtain ⟨res, tys', tmrs', len', run, _, _, post⟩ := spec
  refine ⟨res, tys', tmrs', len', run, ?_⟩
  cases res with
  | Err _ => trivial
  | Ok idx =>
    obtain ⟨hl, hr, grew, index, fits, _, _, _, _, _, arena⟩ := post
    have valid : idx.val < len'.val := by omega
    have stored := (arena.entry_wf ⟨idx.val, valid⟩).1
    have newest : ¬ idx.val < len.val := by omega
    simp only [extendDenote, dif_neg newest] at stored

    refine ⟨hl, hr, valid.trans_le arena.len_le_tys, ?_⟩
    apply UScalar.eq_of_val_eq
    change _ = (width _ _).toNat
    rw [formula _ _ _ _ (hwf.entry_wf ⟨_, hl⟩).1 (hwf.entry_wf ⟨_, hr⟩).1,
      Nat.min_eq_left (fits.trans max_cells_le_u32_max)]
    exact stored

/-- Successful Rust sum construction agrees with the C increment of the larger width. -/
theorem ty_push_sum_bit_width_eq_c_bounded_inc_max
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (len : Std.Usize) (denote : Fin len.val → Simplicity.Ty)
    (hwf : WfTyArena tys tmrs len.val denote) (left right : Std.U32) :
    ∃ res tys' tmrs' len',
      types.ty_push_sum tys tmrs len left right = ok (res, tys', tmrs', len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (hl : left.val < len.val) (hr : right.val < len.val)
          (hidx : idx.val < tys'.length),
          let leftBw := (tys.val[left.val]'(hl.trans_le hwf.len_le_tys)).bit_width
          let rightBw := (tys.val[right.val]'(hr.trans_le hwf.len_le_tys)).bit_width
          (tys'.val[idx.val]'hidx).bit_width = ⟨bounded_inc (bounded_max leftBw.bv rightBw.bv)⟩
      | core.result.Result.Err _ => True := by
  refine binary_width (ty_push_sum_refines tys tmrs len denote hwf left right)
    (fun x y => bounded_inc (bounded_max x y)) ?_
  intro a b x y leftWidth rightWidth
  rw [bounded_inc_toNat, bounded_max_toNat, UScalar.bv_toNat, UScalar.bv_toNat,
    leftWidth, rightWidth, Simplicity.Ty.bitSize, Nat.add_comm]

/-- Successful Rust product construction agrees with the C sum of the two widths. -/
theorem ty_push_prod_bit_width_eq_c_bounded_add
    (tys : Slice types.TyEntry) (tmrs : Slice (Array Std.U8 32#usize))
    (len : Std.Usize) (denote : Fin len.val → Simplicity.Ty)
    (hwf : WfTyArena tys tmrs len.val denote) (left right : Std.U32) :
    ∃ res tys' tmrs' len',
      types.ty_push_prod tys tmrs len left right = ok (res, tys', tmrs', len') ∧
      match res with
      | core.result.Result.Ok idx =>
        ∃ (hl : left.val < len.val) (hr : right.val < len.val)
          (hidx : idx.val < tys'.length),
          let leftBw := (tys.val[left.val]'(hl.trans_le hwf.len_le_tys)).bit_width
          let rightBw := (tys.val[right.val]'(hr.trans_le hwf.len_le_tys)).bit_width
          (tys'.val[idx.val]'hidx).bit_width = ⟨bounded_add leftBw.bv rightBw.bv⟩
      | core.result.Result.Err _ => True := by
  refine binary_width (ty_push_prod_refines tys tmrs len denote hwf left right) bounded_add ?_
  intro a b x y leftWidth rightWidth
  rw [bounded_add_toNat, UScalar.bv_toNat, UScalar.bv_toNat, leftWidth, rightWidth, Simplicity.Ty.bitSize]

/-! ### Checked totals and saturation -/

/-- A checked total either equals the C value or reports overflow while C returns its limit. -/
private theorem checked_total {n : Nat} {value : ubounded}
    {res : core.result.Result Std.U32 analysis.AnalysisError}
    (spec : match res with
      | .Ok count => count.val = n ∧ n ≤ U32.max
      | .Err e => e = analysis.AnalysisError.Overflow ∧ n > U32.max)
    (saturation : value.toNat = min n U32.max) :
    match (generalizing := false) res with
    | .Ok count => count = ⟨value⟩
    | .Err e => e = analysis.AnalysisError.Overflow ∧ value = BitVec.ofNat 32 U32.max := by
  cases res with
  | Ok count =>
    obtain ⟨exactCount, fits⟩ := spec
    apply UScalar.eq_of_val_eq
    change count.val = value.toNat
    rw [saturation, Nat.min_eq_left fits, exactCount]
  | Err e =>
    obtain ⟨error, overflow⟩ := spec
    refine ⟨error, BitVec.eq_of_toNat_eq ?_⟩
    rw [saturation, Nat.min_eq_right overflow.le, u32_max_eq]
    rfl

/-- Compare the Rust frame total with the saturated result in both success and overflow cases. -/
theorem total_frames_eq_c_bounded_add_refines
    {J : Simplicity.Ty → Simplicity.Ty → Type}
    {jc : Simplicity.StaticAnalysis.JetCost J}
    {A B : Simplicity.Ty} {t : Simplicity.Term J A B}
    {b : analysis.NodeBounds} (hb : BoundsRefines jc t b) :
    ∃ res, analysis.total_frames b = ok res ∧
      match res with
      | core.result.Result.Ok tf =>
          tf = ⟨bounded_add analysis.IO_EXTRA_FRAMES.bv b.extra_frames.bv⟩
      | core.result.Result.Err e =>
          e = analysis.AnalysisError.Overflow ∧
          bounded_add analysis.IO_EXTRA_FRAMES.bv b.extra_frames.bv = BitVec.ofNat 32 U32.max := by
  obtain ⟨res, run, total⟩ := total_frames_refines hb
  have io : analysis.IO_EXTRA_FRAMES.val = Simplicity.StaticAnalysis.ioExtraFrames := by
    unfold analysis.IO_EXTRA_FRAMES Simplicity.StaticAnalysis.ioExtraFrames
    decide

  refine ⟨res, run, checked_total (n := Simplicity.StaticAnalysis.totalFrames t) total ?_⟩
  rw [bounded_add_toNat, UScalar.bv_toNat, UScalar.bv_toNat, io, hb.extra_frames]
  rfl

/-- Compare the Rust cell total with the saturated result in both success and overflow cases. -/
theorem total_cells_eq_c_bounded_add_refines
    {J : Simplicity.Ty → Simplicity.Ty → Type}
    {jr : Simplicity.Merkle.JetRoot J}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {jc : Simplicity.StaticAnalysis.JetCost J}
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots}
    {nodeLen : Nat} {srcIdx tgtIdx : Fin nodeLen → Fin ty_len.val}
    {denote : (i : Fin nodeLen) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots nodeLen srcIdx tgtIdx denote)
    (i : Fin nodeLen) {b : analysis.NodeBounds} (hb : BoundsRefines jc (denote i) b) :
    let nd := nodes.val[i.val]'(i.isLt.trans_le hwf.len_le_nodes)
    let srcBw := (tys.val[(srcIdx i).val]'((srcIdx i).isLt.trans_le hwf.wf_ty.len_le_tys)).bit_width
    let tgtBw := (tys.val[(tgtIdx i).val]'((tgtIdx i).isLt.trans_le hwf.wf_ty.len_le_tys)).bit_width
    ∃ res,
      analysis.total_cells tys ty_len nd b = ok res ∧
      match res with
      | core.result.Result.Ok tc =>
          tc = ⟨bounded_add (bounded_add srcBw.bv tgtBw.bv) b.extra_cells.bv⟩
      | core.result.Result.Err e =>
          e = analysis.AnalysisError.Overflow ∧
          bounded_add (bounded_add srcBw.bv tgtBw.bv) b.extra_cells.bv = BitVec.ofNat 32 U32.max := by
  obtain ⟨res, run, total⟩ := total_cells_refines hwf i hb
  have source := (hwf.wf_ty.entry_wf (srcIdx i)).1
  have target := (hwf.wf_ty.entry_wf (tgtIdx i)).1

  refine ⟨res, run, checked_total (n := Simplicity.StaticAnalysis.totalCells (denote i)) total ?_⟩
  simp only [bounded_add_toNat, UScalar.bv_toNat, source, target, hb.extra_cells,
    Simplicity.StaticAnalysis.totalCells]
  omega

/-! ### Saturated cost -/

/-- Clip a natural number to a 32-bit word. -/
def clipUbounded (n : Nat) : ubounded :=
  BitVec.ofNat 32 (min n U32.max)

private theorem clipUbounded_toNat (n : Nat) :
    (clipUbounded n).toNat = min n U32.max := by
  unfold clipUbounded
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  rw [u32_max_eq]
  omega

/-- Handwritten cost recurrence over the lifted primitives. The C traversal in eval.c remains outside this proof. -/
def cCostBound {J : Simplicity.Ty → Simplicity.Ty → Type}
    (jc : Simplicity.StaticAnalysis.JetCost J) :
    {A B : Simplicity.Ty} → Simplicity.Term J A B → ubounded
  | A, _, .iden => bounded_add overhead (clipUbounded A.bitSize)
  | _, _, .unit => overhead
  | _, _, .injl t | _, _, .injr t | _, _, .take t | _, _, .drop t =>
      bounded_add overhead (cCostBound jc t)
  | _, _, .comp (B := B) s t =>
      bounded_add (bounded_add (bounded_add overhead (clipUbounded B.bitSize))
        (cCostBound jc s)) (cCostBound jc t)
  | _, _, .case s t =>
      bounded_add overhead (bounded_max (cCostBound jc s) (cCostBound jc t))
  | _, _, .assertl t _ | _, _, .assertr _ t =>
      bounded_add overhead (cCostBound jc t)
  | _, _, .pair s t =>
      bounded_add (bounded_add overhead (cCostBound jc s)) (cCostBound jc t)
  | A, .prod B _, .disconnect (C := C) s t =>
      let leftSrc := clipUbounded (Simplicity.Ty.prod (.word 8) A).bitSize
      let leftTgt := clipUbounded (Simplicity.Ty.prod B C).bitSize
      let inputs := bounded_add (bounded_add overhead leftSrc) leftSrc
      let frames := bounded_add (bounded_add inputs leftTgt) (clipUbounded B.bitSize)
      bounded_add (bounded_add frames (cCostBound jc s)) (cCostBound jc t)
  | _, B, .witness _ => bounded_add overhead (clipUbounded B.bitSize)
  | _, _, .fail _ _ => BitVec.ofNat 32 0
  | _, _, .word n _ => bounded_add overhead (clipUbounded (Simplicity.Ty.word n).bitSize)
  | _, _, .jet j => bounded_add overhead (clipUbounded (jc.cost j))

private theorem min_add_left_u32 (a b : Nat) :
    min (min a U32.max + b) U32.max = min (a + b) U32.max := by omega

private theorem min_add_right_u32 (a b : Nat) :
    min (a + min b U32.max) U32.max = min (a + b) U32.max := by omega

theorem cCostBound_toNat {J : Simplicity.Ty → Simplicity.Ty → Type}
    (jc : Simplicity.StaticAnalysis.JetCost J) {A B : Simplicity.Ty}
    (t : Simplicity.Term J A B) :
    (cCostBound jc t).toNat = min (Simplicity.StaticAnalysis.costBound jc t) U32.max := by
  induction t with
  | iden | unit | witness _ | fail _ _ | word _ _ | jet _ =>
    simp only [cCostBound, Simplicity.StaticAnalysis.costBound, bounded_add_toNat,
      overhead_toNat, clipUbounded_toNat, BitVec.toNat_ofNat]
    have hov : Simplicity.StaticAnalysis.costOverhead = 100 := rfl
    rw [u32_max_eq]
    omega
  | injl _ ih | injr _ ih | take _ ih | drop _ ih | assertl _ _ ih | assertr _ _ ih =>
    simp only [cCostBound, Simplicity.StaticAnalysis.costBound, bounded_add_toNat,
      overhead_toNat, ih, min_add_right_u32]
  | case _ _ ihs iht =>
    simp only [cCostBound, Simplicity.StaticAnalysis.costBound, bounded_add_toNat,
      bounded_max_toNat, overhead_toNat, ihs, iht]
    omega
  | comp _ _ ihs iht | pair _ _ ihs iht | disconnect _ _ ihs iht =>
    simp only [cCostBound, Simplicity.StaticAnalysis.costBound, bounded_add_toNat,
      overhead_toNat, clipUbounded_toNat, ihs, iht,
      min_add_left_u32, min_add_right_u32]

/-- Identify the stored cost of each node when the Rust bounds traversal succeeds. -/
theorem compute_bounds_into_cost_eq_c_refines
    {J : Simplicity.Ty → Simplicity.Ty → Type}
    {jr : Simplicity.Merkle.JetRoot J}
    {jetId : ∀ {A B : Simplicity.Ty}, J A B → Std.U32}
    {jc : Simplicity.StaticAnalysis.JetCost J}
    {tys : Slice types.TyEntry} {tmrs : Slice (Array Std.U8 32#usize)}
    {ty_len : Std.Usize} {tyDenote : Fin ty_len.val → Simplicity.Ty}
    {nodes : Slice node.Node} {roots : Slice node.NodeRoots}
    {node_len : Std.Usize} {srcIdx tgtIdx : Fin node_len.val → Fin ty_len.val}
    {denote : (i : Fin node_len.val) → Simplicity.Term J (tyDenote (srcIdx i)) (tyDenote (tgtIdx i))}
    (hwf : WfNodeArena jr jetId tys tmrs ty_len.val tyDenote nodes roots node_len.val srcIdx tgtIdx denote)
    {jet_costs : Slice Std.U32} (hjc : JetCostsWf jetId jc jet_costs)
    (bounds : Slice analysis.NodeBounds) (hbounds : node_len.val ≤ bounds.length) :
    ∃ res bounds',
      analysis.compute_bounds_into tys ty_len nodes node_len jet_costs bounds = ok (res, bounds') ∧
      ∃ (hlen' : bounds'.length = bounds.length),
      match res with
      | core.result.Result.Ok () =>
          ∀ (i : Fin node_len.val),
            (bounds'.val[i.val]'((i.isLt.trans_le hbounds).trans_eq hlen'.symm)).cost =
              ⟨cCostBound jc (denote i)⟩
      | core.result.Result.Err _ => True := by
  obtain ⟨res, bounds', hrun, hlen', hpost⟩ :=
    compute_bounds_into_refines hwf hjc bounds hbounds
  refine ⟨res, bounds', hrun, hlen', ?_⟩

  cases res with
  | Err _ => trivial
  | Ok u =>
    cases u
    intro i
    have hbr := hpost i
    apply UScalar.eq_of_val_eq
    change (bounds'.val[i.val]'_).cost.val = (cCostBound jc (denote i)).toNat
    rw [hbr.cost, cCostBound_toNat]

end SimplicityCBounds.Proof
