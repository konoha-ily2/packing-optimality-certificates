import PackLean.NS5L.Valley
import PackLean.NS5L.TreeTSound
import PackLean.NS5L.Pr5l3Side.Run
import PackLean.NS5L.Pr5l3Cap.Run
import PackLean.NS5L.Pr3Lower
import PackLean.NS5L.PtOk

/-!
# NS5Lp5：pr5l3incub_n02 の下界（五角柱 辺 1・高さ 3 を 2 個、辺 `s < 3` の立方体に入らない、2026-12-07）

設計 `plan/NS5L_design.md` 31・33 節。最小の配置が円の上に並ぶ件（駒の軸が立方体の軸にそろい、軸のまわりに自由に回る）。
近傍の木・像の検査・根の箱は無い：連続族の近傍は幅の谷の補題（`Valley.prism_axis_tube`、駒の軸が立方体の軸から
`|R i 2| ≥ 3/4` なら入らない）が受け持ち、大域の木の葉 `T`（`TreeT`）がその領域を捨てる。

* 側面：`side0_of_treeT` に側面の木（`Pr5l3Side.run_ok`、8,119 字句・区切り 6 本）・点（`ptOk 5`、表は `trig5`）・
  立方体の回転・葉 T の補題（`pr5l3s_hT`）を渡す。鏡映込みへ（`side0_of_proper`）、全部の側面へ（`side_of_side0`）。
* ふた：駒を y 軸のまわりに回した `capKm 5 3` の木（`Pr5l3Cap.run_ok`、1,851 字句・区切り 2 本、これも `TreeT`）
  → 上のふた（`prism_cap_frame`）、鏡映で両方のふた（`prism_cap_all`）。葉 T は谷の仮定を回した座標へ移して
  （`valleyH_cap`）`axis0_tube`。
* 全部の面が中心を狭義の内側に置くので、2 個は内部が交わる。

**下界だけ**。主張 `SpecCd.pr5l3incub_n02`（`IsMinEdge`）には上界（辺 3 で入る配置）が要る（別の課題）。
-/

namespace PackLean.NS5L

open Real PackLean.Formal
open PackLean.NS5L.Core
open PackLean.Formal.PolyLP (M3 mv mv_apply mv_mul mv_one)
open scoped Matrix Pointwise

noncomputable section

/-! ## 0. ふたの枠（`m`・`L` について一般） -/

/-- ふたの法線を x 軸に向けた角柱。 -/
def capKm (m : ℕ) (L : ℝ) : Set E3 := {p | mv capQ p ∈ prism m L}

theorem capQt_0 (y : E3) : (mv capQᵀ y) 0 = y 2 := by
  simp [capQ, Fin.sum_univ_three, Matrix.transpose_apply]

theorem capQt_1 (y : E3) : (mv capQᵀ y) 1 = y 1 := by
  simp [capQ, Fin.sum_univ_three, Matrix.transpose_apply]

theorem capQt_2 (y : E3) : (mv capQᵀ y) 2 = -y 0 := by
  simp [capQ, Fin.sum_univ_three, Matrix.transpose_apply]

theorem capQt_mem {m : ℕ} {L : ℝ} {y : E3} (hy : y ∈ prism m L) : mv capQᵀ y ∈ capKm m L := by
  show mv capQ (mv capQᵀ y) ∈ prism m L
  rw [← mv_mul, capQ_orth', mv_one]
  exact hy

/-- **枠の回転。** `capKm` の回転の置き方で `(g⁻¹ 0)₀ < L/2` なら、角柱の回転の置き方で上のふたが中心を内側に置く。 -/
theorem prism_cap_frame {m : ℕ} {L s : ℝ}
    (h0 : ∀ g : Motion, IsProper g → g '' capKm m L ⊆ s • cube → g.symm 0 0 < L / 2) :
    ∀ g : Motion, IsProper g → g '' prism m L ⊆ s • cube → g.symm 0 2 < L / 2 := by
  intro g hg hin
  have hA : rotMat g * capQ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    mul_mem (PolyLP.rotMat_mem_SO hg) capQ_SO
  let g' : Motion := UpperG.place (rotMat g * capQ) (UpperG.orth_of_SO hA) (g 0)
  have hx : ∀ x, g' x = g (mv capQ x) := fun x => by
    rw [UpperG.place_apply, PolyLP.motion_eq_mv g (mv capQ x), mv_mul]
  have hin' : g' '' capKm m L ⊆ s • cube := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hx]
    exact hin ⟨_, hp, rfl⟩
  have hsy : g'.symm 0 = mv capQᵀ (g.symm 0) := by
    rw [AffineIsometryEquiv.symm_apply_eq, hx, ← mv_mul, capQ_orth', mv_one,
      AffineIsometryEquiv.apply_symm_apply]
  have h := h0 g' (UpperG.place_proper hA _) hin'
  rw [hsy, capQt_0] at h
  exact h

/-- **両方のふた（鏡映込み）。** 回転の置き方で上のふたが中心を内側に置けば、どの置き方でも `|(g⁻¹ 0)₂| < L/2`。 -/
theorem prism_cap_all {m : ℕ} (hm : 3 ≤ m) {L s : ℝ}
    (hP : ∀ g : Motion, IsProper g → g '' prism m L ⊆ s • cube → g.symm 0 2 < L / 2) :
    ∀ g : Motion, g '' prism m L ⊆ s • cube → |g.symm 0 2| < L / 2 := by
  have up : ∀ g : Motion, g '' prism m L ⊆ s • cube → g.symm 0 2 < L / 2 := by
    intro g hin
    rcases det_motion g with hd | hd
    · exact hP g hd hin
    · let g' : Motion := flipLI.toAffineIsometryEquiv.trans g
      have hp : IsProper g' := by
        have hlin : (g'.linearIsometryEquiv.toLinearEquiv : E3 →ₗ[ℝ] E3)
            = (g.linearIsometryEquiv.toLinearEquiv : E3 →ₗ[ℝ] E3) ∘ₗ
              (flipLI.toLinearEquiv : E3 →ₗ[ℝ] E3) := by
          refine LinearMap.ext fun x => ?_
          rfl
        rw [IsProper, hlin, LinearMap.det_comp, hd, det_flipLI]
        norm_num
      have hin' : g' '' prism m L ⊆ s • cube := by
        rintro _ ⟨y, hy, rfl⟩
        exact hin ⟨flipLI y, flip_mem_prism hm hy, rfl⟩
      have hsymm : g'.symm 0 = flipLI.symm (g.symm 0) := by
        rw [AffineIsometryEquiv.symm_apply_eq]
        change (0 : E3) = g (flipLI (flipLI.symm (g.symm 0)))
        rw [LinearIsometryEquiv.apply_symm_apply, AffineIsometryEquiv.apply_symm_apply]
      have h := hP g' hp hin'
      rw [hsymm, flipLI_symm_apply] at h
      simpa [flipY, Fin.sum_univ_three, Matrix.transpose_apply] using h
  intro g hin
  rw [abs_lt]
  refine ⟨?_, up g hin⟩
  let g' : Motion := flipZLI.toAffineIsometryEquiv.trans g
  have hin' : g' '' prism m L ⊆ s • cube := by
    rintro _ ⟨y, hy, rfl⟩
    exact hin ⟨flipZLI y, flipZ_mem_prism hy, rfl⟩
  have hsymm : g'.symm 0 = flipZLI.symm (g.symm 0) := by
    rw [AffineIsometryEquiv.symm_apply_eq]
    change (0 : E3) = g (flipZLI (flipZLI.symm (g.symm 0)))
    rw [LinearIsometryEquiv.apply_symm_apply, AffineIsometryEquiv.apply_symm_apply]
  have h := up g' hin'
  rw [hsymm, flipZLI_symm_apply] at h
  have e : (mv flipZᵀ (g.symm 0)) 2 = -(g.symm 0 2) := by
    simp [flipZ, Fin.sum_univ_three, Matrix.transpose_apply]
  rw [e] at h
  linarith

/-! ## 1. 数と表 -/

/-- 管の条件（`c = 3/4`）：`L²(1 − c) ≤ 4ρ²(1 + c)`、すなわち `9/4 ≤ 7ρ²`。 -/
theorem tube5 : (3 : ℝ) ^ 2 * (1 - 3 / 4) ≤ (2 * inr 5) ^ 2 * (1 + 3 / 4) := by
  nlinarith [inr5_ge, mul_self_nonneg (inr 5 - 68808 / 100000)]

theorem trigTab5 : TrigTab 5 cl5 cu5 sl5 su5 := trig5

theorem inr5_r4 : ((6880 : ℤ) : ℝ) / 10000 ≤ inr 5 := by
  push_cast; linarith [inr5_ge]

/-! ## 2. 側面 -/

set_option maxRecDepth 100000 in
theorem pr5l3s_pts_ok :
    Pr5l3Side.cfg.base.pts.all (ptOk 5 cl5 cu5 sl5 su5 6880 3 1 Pr5l3Side.cfg.base.D) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem pr5l3s_nil_ok : ptOk 5 cl5 cu5 sl5 su5 6880 3 1 Pr5l3Side.cfg.base.D [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem pr5l3s_syms_ok : Pr5l3Side.cfg.base.syms.all symOk = true := by decide +kernel

theorem pr5l3s_D : Pr5l3Side.cfg.base.D = 16777216 := rfl
theorem pr5l3s_c : Pr5l3Side.cfg.base.c = 25165824 := rfl
theorem pr5l3s_h : Pr5l3Side.cfg.base.h = 11543928 := rfl
theorem pr5l3s_den : Pr5l3Side.cfg.base.den = 1048576 := rfl
theorem pr5l3s_lins : Pr5l3Side.cfg.lins = [[[0, 0, 4, 3]], [[0, 0, -4, 3]]] := rfl

/-- **側面の木の葉 T。** `R i 2 > 3/4` か `R i 2 < −3/4` の置き方は入らない（軸の管）。 -/
theorem pr5l3s_hT {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 3) :
    ∀ (k : ℕ) (g : Motion) (i : Fin 3), g '' prism 5 3 ⊆ s • cube →
      Pr5l3Side.cfg.lins.getD k [] ≠ [] →
      (∀ row ∈ Pr5l3Side.cfg.lins.getD k [], RowGt g i row) → False := by
  intro k g i hin hne hrows
  have ht := abs_lt.1 (prism_axis_tube (m := 5) (by norm_num) hs0 hs tube5 g hin i)
  rw [pr5l3s_lins] at hne hrows
  rcases k with _ | _ | k
  · have h := hrows [0, 0, 4, 3] (by simp)
    simp only [RowGt, List.getD_cons_zero, List.getD_cons_succ] at h
    push_cast at h
    linarith [ht.2]
  · have h := hrows [0, 0, -4, 3] (by simp)
    simp only [RowGt, List.getD_cons_zero, List.getD_cons_succ] at h
    push_cast at h
    linarith [ht.1]
  · exact hne (by simp)

/-- **側面 0（回転の置き方）。** -/
theorem pr5l3_side0_proper {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 3) :
    ∀ g : Motion, IsProper g → g '' prism 5 3 ⊆ s • cube → g.symm 0 0 < inr 5 := by
  have hD : 0 < Pr5l3Side.cfg.base.D := by rw [pr5l3s_D]; norm_num
  have hr := inr5_ge
  refine side0_of_treeT hs0 Pr5l3Side.cfg Pr5l3Side.toks Pr5l3Side.run_ok
    (by rw [pr5l3s_den]; norm_num) hD ?_ ?_ ?_ ?_ (pr5l3s_hT hs0 hs)
  · rw [pr5l3s_D, pr5l3s_c]; push_cast; linarith
  · rw [pr5l3s_D, pr5l3s_h]; push_cast; linarith
  · intro k
    obtain ⟨x, hx, hxj⟩ := ptOk_sound trigTab5 (r4 := 6880) (Lnum := 3) (Lden := 1)
      inr5_r4 (by norm_num) hD (all_getD (d := []) pr5l3s_pts_ok pr5l3s_nil_ok k)
    have e : ((3 : ℤ) : ℝ) / ((1 : ℤ) : ℝ) = 3 := by norm_num
    rw [e] at hx
    exact ⟨x, hx, fun j => hxj j⟩
  · intro k
    exact symOk_sound (all_getD (d := idL) pr5l3s_syms_ok (by decide +kernel) k)

/-! ## 3. ふた -/

set_option maxRecDepth 100000 in
theorem pr5l3c_pts_ok : Pr5l3Cap.cfg.base.pts.all
    (fun p => ptOk 5 cl5 cu5 sl5 su5 6880 3 1 Pr5l3Cap.cfg.base.D
      [-(p.getD 2 0), p.getD 1 0, p.getD 0 0]) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem pr5l3c_nil_ok :
    (fun p : List ℤ => ptOk 5 cl5 cu5 sl5 su5 6880 3 1 Pr5l3Cap.cfg.base.D
      [-(p.getD 2 0), p.getD 1 0, p.getD 0 0]) [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem pr5l3c_syms_ok : Pr5l3Cap.cfg.base.syms.all symOk = true := by decide +kernel

theorem pr5l3c_D : Pr5l3Cap.cfg.base.D = 16777216 := rfl
theorem pr5l3c_c : Pr5l3Cap.cfg.base.c = 25165824 := rfl
theorem pr5l3c_h : Pr5l3Cap.cfg.base.h = 25163824 := rfl
theorem pr5l3c_den : Pr5l3Cap.cfg.base.den = 1048576 := rfl
theorem pr5l3c_lins : Pr5l3Cap.cfg.lins = [[[4, 0, 0, 3]], [[-4, 0, 0, 3]]] := rfl

/-- 回した駒の谷の仮定（軸は `e₀`）。 -/
theorem capK53_valleyH : ValleyH (capKm 5 3) ![1, 0, 0] 3 (2 * inr 5) :=
  valleyH_cap (prism_valleyH (m := 5) (by norm_num) (by norm_num)) fun y hy =>
    ⟨mv capQᵀ y, capQt_mem hy, capQt_0 y, capQt_1 y, capQt_2 y⟩

/-- **ふたの木の葉 T。** `R i 0 > 3/4` か `R i 0 < −3/4` の置き方は入らない。 -/
theorem pr5l3c_hT {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 3) :
    ∀ (k : ℕ) (g : Motion) (i : Fin 3), g '' capKm 5 3 ⊆ s • cube →
      Pr5l3Cap.cfg.lins.getD k [] ≠ [] →
      (∀ row ∈ Pr5l3Cap.cfg.lins.getD k [], RowGt g i row) → False := by
  intro k g i hin hne hrows
  have ht := abs_lt.1 (axis0_tube capK53_valleyH (by linarith [inr5_ge]) tube5 hs0 hs g hin i)
  rw [pr5l3c_lins] at hne hrows
  rcases k with _ | _ | k
  · have h := hrows [4, 0, 0, 3] (by simp)
    simp only [RowGt, List.getD_cons_zero, List.getD_cons_succ] at h
    push_cast at h
    linarith [ht.2]
  · have h := hrows [-4, 0, 0, 3] (by simp)
    simp only [RowGt, List.getD_cons_zero, List.getD_cons_succ] at h
    push_cast at h
    linarith [ht.1]
  · exact hne (by simp)

/-- **ふた（`capKm 5 3` の回転の置き方で面 0）。** -/
theorem pr5l3_cap0 {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 3) :
    ∀ g : Motion, IsProper g → g '' capKm 5 3 ⊆ s • cube → g.symm 0 0 < 3 / 2 := by
  have hD : 0 < Pr5l3Cap.cfg.base.D := by rw [pr5l3c_D]; norm_num
  refine side0_of_treeT hs0 Pr5l3Cap.cfg Pr5l3Cap.toks Pr5l3Cap.run_ok
    (by rw [pr5l3c_den]; norm_num) hD ?_ ?_ ?_ ?_ (pr5l3c_hT hs0 hs)
  · rw [pr5l3c_D, pr5l3c_c]; push_cast; linarith
  · rw [pr5l3c_D, pr5l3c_h]; norm_num
  · intro k
    have hk := all_getD (d := []) pr5l3c_pts_ok pr5l3c_nil_ok k
    obtain ⟨y, hy, hyj⟩ := ptOk_sound trigTab5 (r4 := 6880) (Lnum := 3) (Lden := 1)
      inr5_r4 (by norm_num) hD hk
    have e : ((3 : ℤ) : ℝ) / ((1 : ℤ) : ℝ) = 3 := by norm_num
    rw [e] at hy
    refine ⟨mv capQᵀ y, capQt_mem hy, fun j => ?_⟩
    have h0 := hyj 0
    have h1 := hyj 1
    have h2 := hyj 2
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, List.getD_cons_zero,
      List.getD_cons_succ] at h0 h1 h2
    push_cast at h0
    fin_cases j
    · show (Pr5l3Cap.cfg.base.D : ℝ) * (mv capQᵀ y) 0
        = (((Pr5l3Cap.cfg.base.pts.getD k []).getD 0 0 : ℤ) : ℝ)
      rw [capQt_0]; exact h2
    · show (Pr5l3Cap.cfg.base.D : ℝ) * (mv capQᵀ y) 1
        = (((Pr5l3Cap.cfg.base.pts.getD k []).getD 1 0 : ℤ) : ℝ)
      rw [capQt_1]; exact h1
    · show (Pr5l3Cap.cfg.base.D : ℝ) * (mv capQᵀ y) 2
        = (((Pr5l3Cap.cfg.base.pts.getD k []).getD 2 0 : ℤ) : ℝ)
      rw [capQt_2]; linarith
  · intro k
    exact symOk_sound (all_getD (d := idL) pr5l3c_syms_ok (by decide +kernel) k)

/-! ## 4. 組み立て -/

/-- **中心の補題（pr5l3）。** 辺 `s < 3` の立方体に入るどの置き方（鏡映込み）でも、中心は置いた駒の内部。 -/
theorem pr5l3_centre {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 3) (g : Motion)
    (hin : g '' prism 5 3 ⊆ s • cube) : (0 : E3) ∈ interior (g '' prism 5 3) := by
  have hside := side_of_side0 (m := 5) (L := 3) (by norm_num)
    (side0_of_proper (by norm_num) (pr5l3_side0_proper hs0 hs))
  have hcap := prism_cap_all (m := 5) (L := 3) (by norm_num)
    (prism_cap_frame (pr5l3_cap0 hs0 hs))
  exact zero_mem_interior_image g (mem_interior_prism (hside g hin) (hcap g hin))

/-- **pr5l3incub_n02 の下界（鏡映込み）。** 五角柱（辺 1・高さ 3）2 個は、辺 `s < 3` の立方体に入らない。 -/
theorem pr5l3_not_fitsRefl {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 3) :
    ¬ FitsRefl (prism 5 3) cube 2 s :=
  not_fitsWith_two_of_centre fun g _ hin => pr5l3_centre hs0 hs g hin

theorem pr5l3_not_fits {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 3) : ¬ Fits (prism 5 3) cube 2 s :=
  not_fits_of_not_fitsRefl (pr5l3_not_fitsRefl hs0 hs)

/-- **下界の形。** 五角柱（辺 1・高さ 3）2 個が入る立方体の辺は 3 以上。 -/
theorem pr5l3incub_n02_lower {s : ℝ} (hs0 : 0 ≤ s) (hfit : Fits (prism 5 3) cube 2 s) : 3 ≤ s := by
  by_contra h
  exact pr5l3_not_fits hs0 (lt_of_not_ge h) hfit

end

end PackLean.NS5L
