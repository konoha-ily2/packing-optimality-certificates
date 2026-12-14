import PackLean.NS5L.Pr6l2Img
import PackLean.NS5L.Hex
import PackLean.NS5L.Pr6l2Side.Run
import PackLean.NS5L.Pr6l2Cap.Run
import PackLean.NS5L.Pr3Lower

/-!
# NS5L 段 4：pr6l2incub_n02 の下界（六角柱 辺 1・高さ 2 を 2 個、辺 `s < (√2 + 2√6)/2` の立方体に入らない、2026-12-06）

設計 `plan/NS5L_design.md` 30 節（29 節の pr6l3 の写し）。`Pr8l3Lower` の写し。

* 側面：`side0_of_treeW` に側面の木（`Pr6l2Side.run_ok`、区切り 19 本）・点（`ptOk 6`、表は `trig6`）・立方体の回転・
  近傍の葉の定理（`T62.pr6l2_hnear`）を渡す。鏡映込みへ（`side0_of_proper`）、全部の側面へ（`side_of_side0`）。
* ふた：駒を y 軸のまわりに回した `capK62` の木（`Pr6l2Cap.run_ok`、`side0_of_tree_gen`）→ 上のふた、
  鏡映で両方のふた。
* 全部の面が中心を狭義の内側に置くので、2 個は内部が交わる。
-/

namespace PackLean.NS5L

open Real PackLean.Formal
open PackLean.NS5L.Core
open PackLean.Formal.PolyLP (M3 mv mv_apply mv_mul mv_one)
open scoped Matrix Pointwise

noncomputable section

/-! ## 1. 側面 -/

set_option maxRecDepth 100000 in
theorem pr6l2s_pts_ok :
    Pr6l2Side.cfg.base.pts.all (ptOk 6 cl6 cu6 sl6 su6 8660 2 1 Pr6l2Side.cfg.base.D) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem pr6l2s_nil_ok : ptOk 6 cl6 cu6 sl6 su6 8660 2 1 Pr6l2Side.cfg.base.D [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem pr6l2s_syms_ok : Pr6l2Side.cfg.base.syms.all symOk = true := by decide +kernel

theorem pr6l2s_D : Pr6l2Side.cfg.base.D = 16777216 := rfl
theorem pr6l2s_c : Pr6l2Side.cfg.base.c = 26479481 := rfl
theorem pr6l2s_h : Pr6l2Side.cfg.base.h = 14527495 := rfl
theorem pr6l2s_den : Pr6l2Side.cfg.base.den = 1048576 := rfl

/-- `s* = (√2 + 2√6)/2 ≤ 3.15660`。 -/
theorem S62_le : T62.S6 ≤ 315660 / 100000 := by
  obtain ⟨-, u⟩ := T62.sqrt2_40
  obtain ⟨-, v⟩ := T62.sqrt6_40
  unfold T62.S6; linarith

/-- **側面 0（回転の置き方）。** -/
theorem pr6l2_side0_proper {s : ℝ} (hs0 : 0 ≤ s) (hs : s < T62.S6) :
    ∀ g : Motion, IsProper g → g '' prism 6 2 ⊆ s • cube → g.symm 0 0 < inr 6 := by
  have hD : 0 < Pr6l2Side.cfg.base.D := by rw [pr6l2s_D]; norm_num
  have hsb := S62_le
  have hr := inr6_ge
  refine side0_of_treeW hs0 Pr6l2Side.cfg Pr6l2Side.toks Pr6l2Side.run_ok
    (by rw [pr6l2s_den]; norm_num) hD ?_ ?_ ?_ ?_ (T62.pr6l2_hnear hs0 hs)
  · rw [pr6l2s_D, pr6l2s_c]; push_cast; linarith
  · rw [pr6l2s_D, pr6l2s_h]; push_cast; nlinarith
  · intro k
    obtain ⟨x, hx, hxj⟩ := ptOk_sound trig6 (r4 := 8660) (Lnum := 2) (Lden := 1)
      (by push_cast; linarith) (by norm_num) hD (all_getD (d := []) pr6l2s_pts_ok pr6l2s_nil_ok k)
    have e : ((2 : ℤ) : ℝ) / ((1 : ℤ) : ℝ) = 2 := by norm_num
    rw [e] at hx
    exact ⟨x, hx, fun j => hxj j⟩
  · intro k
    exact symOk_sound (all_getD (d := idL) pr6l2s_syms_ok (by decide +kernel) k)

/-! ## 2. ふた -/

/-- ふたの法線を x 軸に向けた六角柱（高さ 2）。 -/
def capK62 : Set E3 := {p | mv capQ p ∈ prism 6 2}

/-- **枠の回転。** -/
theorem pr6l2_cap_frame {s : ℝ}
    (h0 : ∀ g : Motion, IsProper g → g '' capK62 ⊆ s • cube → g.symm 0 0 < 2 / 2) :
    ∀ g : Motion, IsProper g → g '' prism 6 2 ⊆ s • cube → g.symm 0 2 < 2 / 2 := by
  intro g hg hin
  have hA : rotMat g * capQ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    mul_mem (PolyLP.rotMat_mem_SO hg) capQ_SO
  let g' : Motion := UpperG.place (rotMat g * capQ) (UpperG.orth_of_SO hA) (g 0)
  have hx : ∀ x, g' x = g (mv capQ x) := fun x => by
    rw [UpperG.place_apply, PolyLP.motion_eq_mv g (mv capQ x), mv_mul]
  have hin' : g' '' capK62 ⊆ s • cube := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hx]
    exact hin ⟨_, hp, rfl⟩
  have hsy : g'.symm 0 = mv capQᵀ (g.symm 0) := by
    rw [AffineIsometryEquiv.symm_apply_eq, hx, ← mv_mul, capQ_orth', mv_one,
      AffineIsometryEquiv.apply_symm_apply]
  have h := h0 g' (UpperG.place_proper hA _) hin'
  rw [hsy] at h
  have e : (mv capQᵀ (g.symm 0)) 0 = g.symm 0 2 := by
    simp [capQ, Fin.sum_univ_three, Matrix.transpose_apply]
  rwa [e] at h

set_option maxRecDepth 100000 in
theorem pr6l2c_pts_ok : Pr6l2Cap.cfg.pts.all
    (fun p => ptOk 6 cl6 cu6 sl6 su6 8660 2 1 Pr6l2Cap.cfg.D [-(p.getD 2 0), p.getD 1 0, p.getD 0 0]) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem pr6l2c_nil_ok :
    (fun p : List ℤ => ptOk 6 cl6 cu6 sl6 su6 8660 2 1 Pr6l2Cap.cfg.D [-(p.getD 2 0), p.getD 1 0, p.getD 0 0])
      [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem pr6l2c_syms_ok : Pr6l2Cap.cfg.syms.all symOk = true := by decide +kernel

theorem pr6l2c_D : Pr6l2Cap.cfg.D = 16777216 := rfl
theorem pr6l2c_c : Pr6l2Cap.cfg.c = 26479481 := rfl
theorem pr6l2c_h : Pr6l2Cap.cfg.h = 16775216 := rfl
theorem pr6l2c_den : Pr6l2Cap.cfg.den = 1048576 := rfl

/-- **ふた（`capK62` の回転の置き方で面 0）。** -/
theorem pr6l2_cap0 {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 315660 / 100000) :
    ∀ g : Motion, IsProper g → g '' capK62 ⊆ s • cube → g.symm 0 0 < 2 / 2 := by
  have hD : 0 < Pr6l2Cap.cfg.D := by rw [pr6l2c_D]; norm_num
  refine side0_of_tree_gen hs0 Pr6l2Cap.cfg Pr6l2Cap.toks Pr6l2Cap.run_ok
    (by rw [pr6l2c_den]; norm_num) hD ?_ ?_ ?_ ?_
  · rw [pr6l2c_D, pr6l2c_c]; push_cast; linarith
  · rw [pr6l2c_D, pr6l2c_h]; norm_num
  · intro k
    have hk := all_getD (d := []) pr6l2c_pts_ok pr6l2c_nil_ok k
    obtain ⟨y, hy, hyj⟩ := ptOk_sound trig6 (r4 := 8660) (Lnum := 2) (Lden := 1)
      (by push_cast; linarith [inr6_ge]) (by norm_num) hD hk
    have e : ((2 : ℤ) : ℝ) / ((1 : ℤ) : ℝ) = 2 := by norm_num
    rw [e] at hy
    refine ⟨mv capQᵀ y, ?_, fun j => ?_⟩
    · show mv capQ (mv capQᵀ y) ∈ prism 6 2
      rw [← mv_mul, capQ_orth', mv_one]
      exact hy
    · have h0 := hyj 0
      have h1 := hyj 1
      have h2 := hyj 2
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, List.getD_cons_zero,
        List.getD_cons_succ] at h0 h1 h2
      push_cast at h0
      have c0 : (mv capQᵀ y) 0 = y 2 := by simp [capQ, Fin.sum_univ_three, Matrix.transpose_apply]
      have c1 : (mv capQᵀ y) 1 = y 1 := by simp [capQ, Fin.sum_univ_three, Matrix.transpose_apply]
      have c2 : (mv capQᵀ y) 2 = -y 0 := by simp [capQ, Fin.sum_univ_three, Matrix.transpose_apply]
      fin_cases j
      · show (Pr6l2Cap.cfg.D : ℝ) * (mv capQᵀ y) 0 = (((Pr6l2Cap.cfg.pts.getD k []).getD 0 0 : ℤ) : ℝ)
        rw [c0]; exact h2
      · show (Pr6l2Cap.cfg.D : ℝ) * (mv capQᵀ y) 1 = (((Pr6l2Cap.cfg.pts.getD k []).getD 1 0 : ℤ) : ℝ)
        rw [c1]; exact h1
      · show (Pr6l2Cap.cfg.D : ℝ) * (mv capQᵀ y) 2 = (((Pr6l2Cap.cfg.pts.getD k []).getD 2 0 : ℤ) : ℝ)
        rw [c2]; linarith
  · intro k
    exact symOk_sound (all_getD (d := idL) pr6l2c_syms_ok (by decide +kernel) k)

/-- **両方のふた（鏡映込み）。** -/
theorem pr6l2_cap_all {s : ℝ}
    (hP : ∀ g : Motion, IsProper g → g '' prism 6 2 ⊆ s • cube → g.symm 0 2 < 2 / 2) :
    ∀ g : Motion, g '' prism 6 2 ⊆ s • cube → |g.symm 0 2| < 2 / 2 := by
  have up : ∀ g : Motion, g '' prism 6 2 ⊆ s • cube → g.symm 0 2 < 2 / 2 := by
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
      have hin' : g' '' prism 6 2 ⊆ s • cube := by
        rintro _ ⟨y, hy, rfl⟩
        exact hin ⟨flipLI y, flip_mem_prism (by norm_num) hy, rfl⟩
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
  have hin' : g' '' prism 6 2 ⊆ s • cube := by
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

/-! ## 3. 組み立て -/

/-- **pr6l2incub_n02 の下界（鏡映込み）。** 六角柱（辺 1・高さ 2）2 個は、辺 `s < (√2 + 2√6)/2` の立方体に
入らない。 -/
theorem pr6l2_not_fitsRefl {s : ℝ} (hs0 : 0 ≤ s) (hs : s < T62.S6) : ¬ FitsRefl (prism 6 2) cube 2 s := by
  have hsb := S62_le
  have hside := side_of_side0 (m := 6) (L := 2) (by norm_num)
    (side0_of_proper (by norm_num) (pr6l2_side0_proper hs0 hs))
  have hcap := pr6l2_cap_all (pr6l2_cap_frame (pr6l2_cap0 hs0 (by linarith)))
  refine not_fitsWith_two_of_centre fun g _ hin => zero_mem_interior_image g ?_
  exact mem_interior_prism (hside g hin) (hcap g hin)

theorem pr6l2_not_fits {s : ℝ} (hs0 : 0 ≤ s) (hs : s < T62.S6) : ¬ Fits (prism 6 2) cube 2 s :=
  not_fits_of_not_fitsRefl (pr6l2_not_fitsRefl hs0 hs)

end

end PackLean.NS5L
