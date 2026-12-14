import PackLean.NS5L.Pr5l2Img
import PackLean.NS5L.Pr5l2Side.Run
import PackLean.NS5L.Pr5l2Cap.Run
import PackLean.NS5L.Pr5l3Lower

/-!
# NS5L 段 5：pr5l2incub_n02 の下界（五角柱 辺 1・高さ 2 を 2 個、辺 `s < s*` の立方体に入らない、2026-12-07）

設計 `plan/NS5L_design.md` 37 節。`Pr6l2Lower` の写し。五角形の表（`trigTab5`・`inr5_r4`）とふたの枠
（`capKm`・`prism_cap_frame`・`prism_cap_all`）は `Pr5l3Lower` のものを使う。

* 側面：`side0_of_treeW` に側面の木（`Pr5l2Side.run_ok`、11,431 字句・区切り 8 本）・点（`ptOk 5`）・立方体の回転・
  近傍の葉の定理（`T5.pr5l2_hnear`）を渡す。鏡映込みへ（`side0_of_proper`）、全部の側面へ（`side_of_side0`）。
* ふた：駒を y 軸のまわりに回した `capKm 5 2` の木（`Pr5l2Cap.run_ok`、2,615 字句、`side0_of_tree_gen`）→ 上のふた、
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
theorem pr5l2s_pts_ok :
    Pr5l2Side.cfg.base.pts.all (ptOk 5 cl5 cu5 sl5 su5 6880 2 1 Pr5l2Side.cfg.base.D) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem pr5l2s_nil_ok : ptOk 5 cl5 cu5 sl5 su5 6880 2 1 Pr5l2Side.cfg.base.D [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem pr5l2s_syms_ok : Pr5l2Side.cfg.base.syms.all symOk = true := by decide +kernel

theorem pr5l2s_D : Pr5l2Side.cfg.base.D = 16777216 := rfl
theorem pr5l2s_c : Pr5l2Side.cfg.base.c = 20665001 := rfl
theorem pr5l2s_h : Pr5l2Side.cfg.base.h = 11543928 := rfl
theorem pr5l2s_den : Pr5l2Side.cfg.base.den = 1048576 := rfl

/-- `s* ≤ 2.46346`。 -/
theorem S52_le : P5.S5 ≤ 246346 / 100000 := by
  obtain ⟨a1, a2⟩ := P5.sqrt5_40
  obtain ⟨b1, b2⟩ := P5.Wc_40
  obtain ⟨c1, c2⟩ := P5.Pc_40
  unfold P5.S5; linarith

/-- **側面 0（回転の置き方）。** -/
theorem pr5l2_side0_proper {s : ℝ} (hs0 : 0 ≤ s) (hs : s < P5.S5) :
    ∀ g : Motion, IsProper g → g '' prism 5 2 ⊆ s • cube → g.symm 0 0 < inr 5 := by
  have hD : 0 < Pr5l2Side.cfg.base.D := by rw [pr5l2s_D]; norm_num
  have hsb := S52_le
  have hr := inr5_ge
  refine side0_of_treeW hs0 Pr5l2Side.cfg Pr5l2Side.toks Pr5l2Side.run_ok
    (by rw [pr5l2s_den]; norm_num) hD ?_ ?_ ?_ ?_ (T5.pr5l2_hnear hs0 hs)
  · rw [pr5l2s_D, pr5l2s_c]; push_cast; linarith
  · rw [pr5l2s_D, pr5l2s_h]; push_cast; linarith
  · intro k
    obtain ⟨x, hx, hxj⟩ := ptOk_sound trigTab5 (r4 := 6880) (Lnum := 2) (Lden := 1)
      inr5_r4 (by norm_num) hD (all_getD (d := []) pr5l2s_pts_ok pr5l2s_nil_ok k)
    have e : ((2 : ℤ) : ℝ) / ((1 : ℤ) : ℝ) = 2 := by norm_num
    rw [e] at hx
    exact ⟨x, hx, fun j => hxj j⟩
  · intro k
    exact symOk_sound (all_getD (d := idL) pr5l2s_syms_ok (by decide +kernel) k)

/-! ## 2. ふた -/

set_option maxRecDepth 100000 in
theorem pr5l2c_pts_ok : Pr5l2Cap.cfg.pts.all
    (fun p => ptOk 5 cl5 cu5 sl5 su5 6880 2 1 Pr5l2Cap.cfg.D [-(p.getD 2 0), p.getD 1 0, p.getD 0 0]) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem pr5l2c_nil_ok :
    (fun p : List ℤ => ptOk 5 cl5 cu5 sl5 su5 6880 2 1 Pr5l2Cap.cfg.D [-(p.getD 2 0), p.getD 1 0, p.getD 0 0])
      [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem pr5l2c_syms_ok : Pr5l2Cap.cfg.syms.all symOk = true := by decide +kernel

theorem pr5l2c_D : Pr5l2Cap.cfg.D = 16777216 := rfl
theorem pr5l2c_c : Pr5l2Cap.cfg.c = 20665001 := rfl
theorem pr5l2c_h : Pr5l2Cap.cfg.h = 16775216 := rfl
theorem pr5l2c_den : Pr5l2Cap.cfg.den = 1048576 := rfl

/-- **ふた（`capKm 5 2` の回転の置き方で面 0）。** -/
theorem pr5l2_cap0 {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 246346 / 100000) :
    ∀ g : Motion, IsProper g → g '' capKm 5 2 ⊆ s • cube → g.symm 0 0 < 2 / 2 := by
  have hD : 0 < Pr5l2Cap.cfg.D := by rw [pr5l2c_D]; norm_num
  refine side0_of_tree_gen hs0 Pr5l2Cap.cfg Pr5l2Cap.toks Pr5l2Cap.run_ok
    (by rw [pr5l2c_den]; norm_num) hD ?_ ?_ ?_ ?_
  · rw [pr5l2c_D, pr5l2c_c]; push_cast; linarith
  · rw [pr5l2c_D, pr5l2c_h]; norm_num
  · intro k
    have hk := all_getD (d := []) pr5l2c_pts_ok pr5l2c_nil_ok k
    obtain ⟨y, hy, hyj⟩ := ptOk_sound trigTab5 (r4 := 6880) (Lnum := 2) (Lden := 1)
      inr5_r4 (by norm_num) hD hk
    have e : ((2 : ℤ) : ℝ) / ((1 : ℤ) : ℝ) = 2 := by norm_num
    rw [e] at hy
    refine ⟨mv capQᵀ y, ?_, fun j => ?_⟩
    · exact capQt_mem hy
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
      · show (Pr5l2Cap.cfg.D : ℝ) * (mv capQᵀ y) 0 = (((Pr5l2Cap.cfg.pts.getD k []).getD 0 0 : ℤ) : ℝ)
        rw [c0]; exact h2
      · show (Pr5l2Cap.cfg.D : ℝ) * (mv capQᵀ y) 1 = (((Pr5l2Cap.cfg.pts.getD k []).getD 1 0 : ℤ) : ℝ)
        rw [c1]; exact h1
      · show (Pr5l2Cap.cfg.D : ℝ) * (mv capQᵀ y) 2 = (((Pr5l2Cap.cfg.pts.getD k []).getD 2 0 : ℤ) : ℝ)
        rw [c2]; linarith
  · intro k
    exact symOk_sound (all_getD (d := idL) pr5l2c_syms_ok (by decide +kernel) k)

/-! ## 3. 組み立て -/

/-- **pr5l2incub_n02 の下界（鏡映込み）。** 五角柱（辺 1・高さ 2）2 個は、辺 `s < s*` の立方体に入らない。 -/
theorem pr5l2_not_fitsRefl {s : ℝ} (hs0 : 0 ≤ s) (hs : s < P5.S5) : ¬ FitsRefl (prism 5 2) cube 2 s := by
  have hsb := S52_le
  have hside := side_of_side0 (m := 5) (L := 2) (by norm_num)
    (side0_of_proper (by norm_num) (pr5l2_side0_proper hs0 hs))
  have hcap := prism_cap_all (m := 5) (L := 2) (by norm_num)
    (prism_cap_frame (pr5l2_cap0 hs0 (by linarith)))
  refine not_fitsWith_two_of_centre fun g _ hin => zero_mem_interior_image g ?_
  exact mem_interior_prism (hside g hin) (hcap g hin)

theorem pr5l2_not_fits {s : ℝ} (hs0 : 0 ≤ s) (hs : s < P5.S5) : ¬ Fits (prism 5 2) cube 2 s :=
  not_fits_of_not_fitsRefl (pr5l2_not_fitsRefl hs0 hs)

end

end PackLean.NS5L
