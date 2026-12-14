import PackLean.NS5L.Ap12Side.Run
import PackLean.NS5L.Ap12Cap.Run
import PackLean.NS5L.Ap12Num
import PackLean.NS5L.ApCapTree

/-!
# NS5La12：ap12incub_n02 の下界（正十二角反角柱 2 個は辺 `s < 2 R cos(π/24)` の立方体に入らない、2026-12-07）

設計 `plan/NS5L_design.md` 31.3〜31.6・35 節。最小の配置が連続に動く件（駒の軸を立方体の軸にそろえ、軸のまわりは
24 通りの向きの近くで幅がちょうど `s*`）。近傍の木・像の検査・根の箱は無い：等号の近くは帯の補題
（`Ap12.width`、ある軸 `i` で駒の軸の成分が `|R i 2| ≤ 19/50` なら、その軸の幅が `s*` 以上）が受け持つ。

* 三角形の面：面 0 を x 軸に向けた `apK 12` の木（`Ap12Side.run_ok`、今の `Tree`、2,087 字句、葉は D・F だけ。
  三角形の面は等号にならない）→ `ap_face0_of_frame` → 鏡映込み → 全部の三角形（`apF_of_face0`）。
* ふた：駒を y 軸のまわりに 1/4 回した `ApCap.capKa 12` の木（`Ap12Cap.run_ok`、`TreeT`、151,071 字句・区切り 95 本、
  葉 T が帯）→ `ApCap.cap_frame` → `ApCap.cap_all`。
* 全部の面が中心を狭義の内側に置くので（`ap12_centre`、鏡映込み）、2 個は内部が交わる。

点は頂点 24 個を縮めたもの（側面 10⁻³・ふた 10⁻⁴）、検査は `apPtOk`・`apPtOk0`（表 `Ap12.ap12_tabK`・`ap12_tab`、10⁶ 倍）。
-/

namespace PackLean.NS5L

open Real PackLean.Formal
open PackLean.NS5L.Core
open PackLean.Formal.PolyLP (M3 mv mv_apply mv_mul mv_one)
open scoped Matrix Pointwise

noncomputable section

/-! ## 1. 三角形の面 -/

set_option maxRecDepth 100000 in
/-- 側面の木の点 24 個はみな `apK 12` の中（整数の検査）。 -/
theorem ap12s_pts_ok : Ap12Side.cfg.pts.all (apPtOk 1000000 Ap12Side.cfg.D ⟨997105, 997109⟩
    ⟨76007, 76011⟩ ⟨863519, 863521⟩ ⟨65825, 65827⟩ 1639765 Ap12.cs12 (2 * 12)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ap12s_nil_ok : apPtOk 1000000 Ap12Side.cfg.D ⟨997105, 997109⟩ ⟨76007, 76011⟩
    ⟨863519, 863521⟩ ⟨65825, 65827⟩ 1639765 Ap12.cs12 (2 * 12) [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ap12s_syms_ok : Ap12Side.cfg.syms.all symOk = true := by decide +kernel

theorem ap12s_D : Ap12Side.cfg.D = 16777216 := rfl
theorem ap12s_c : Ap12Side.cfg.c = 32133979 := rfl
theorem ap12s_h : Ap12Side.cfg.h = 31764736 := rfl
theorem ap12s_den : Ap12Side.cfg.den = 1048576 := rfl

/-- **三角形の面 0（`apK 12` の回転の置き方）。** -/
theorem ap12_face0 {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 2 * circR 12 * cos (π / (12 : ℕ) / 2)) :
    ∀ g : Motion, IsProper g → g '' apK 12 ⊆ s • cube → g.symm 0 0 < apD 12 := by
  have hD : 0 < Ap12Side.cfg.D := by rw [ap12s_D]; norm_num
  refine side0_of_tree_gen hs0 Ap12Side.cfg Ap12Side.toks Ap12Side.run_ok
    (by rw [ap12s_den]; norm_num) hD ?_ ?_ ?_ ?_
  · rw [ap12s_D, ap12s_c]
    push_cast
    have := Ap12.RC_le
    linarith
  · rw [ap12s_D, ap12s_h]
    push_cast
    have := Ap12.apD_ge
    linarith
  · intro k
    exact apPtOk_sound (m := 12) (by norm_num) hD Ap12.ap12_tabK
      (all_getD (d := []) ap12s_pts_ok ap12s_nil_ok k)
  · intro k
    exact symOk_sound (all_getD (d := idL) ap12s_syms_ok (by decide +kernel) k)

/-! ## 2. ふた -/

set_option maxRecDepth 100000 in
/-- ふたの木の点 24 個は、座標を戻すとみな `antiprism 12` の中（整数の検査）。 -/
theorem ap12c_pts_ok : Ap12Cap.cfg.base.pts.all
    (fun p => apPtOk0 1000000 Ap12Cap.cfg.base.D ⟨863519, 863521⟩ ⟨65825, 65827⟩ 1639765
      Ap12.cs12 (2 * 12) [-(p.getD 2 0), p.getD 1 0, p.getD 0 0]) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem ap12c_nil_ok :
    (fun p : List ℤ => apPtOk0 1000000 Ap12Cap.cfg.base.D ⟨863519, 863521⟩ ⟨65825, 65827⟩ 1639765
      Ap12.cs12 (2 * 12) [-(p.getD 2 0), p.getD 1 0, p.getD 0 0]) [] = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ap12c_syms_ok : Ap12Cap.cfg.base.syms.all symOk = true := by decide +kernel

theorem ap12c_D : Ap12Cap.cfg.base.D = 16777216 := rfl
theorem ap12c_c : Ap12Cap.cfg.base.c = 32133979 := rfl
theorem ap12c_h : Ap12Cap.cfg.base.h = 7241731 := rfl
theorem ap12c_den : Ap12Cap.cfg.base.den = 1048576 := rfl
theorem ap12c_lins : Ap12Cap.cfg.lins = [[[50, 0, 0, -19], [-50, 0, 0, -19]]] := rfl

/-- **ふた（`capKa 12` の回転の置き方で面 0）。** -/
theorem ap12_cap0 {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 2 * circR 12 * cos (π / (12 : ℕ) / 2)) :
    ∀ g : Motion, IsProper g → g '' ApCap.capKa 12 ⊆ s • cube → g.symm 0 0 < antiH 12 / 2 := by
  have hD : 0 < Ap12Cap.cfg.base.D := by rw [ap12c_D]; norm_num
  refine side0_of_treeT hs0 Ap12Cap.cfg Ap12Cap.toks Ap12Cap.run_ok
    (by rw [ap12c_den]; norm_num) hD ?_ ?_ ?_ ?_ ?_
  · rw [ap12c_D, ap12c_c]
    push_cast
    have := Ap12.RC_le
    linarith
  · rw [ap12c_D, ap12c_h]
    push_cast
    have := Ap12.H_b.1
    linarith
  · intro k
    have hk := all_getD (d := []) ap12c_pts_ok ap12c_nil_ok k
    obtain ⟨y, hy, hyj⟩ := apPtOk0_sound (m := 12) (by norm_num) hD Ap12.ap12_tab hk
    refine ⟨mv ApCap.cqᵀ y, ApCap.cqt_mem hy, fun j => ?_⟩
    have h0 := hyj 0
    have h1 := hyj 1
    have h2 := hyj 2
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, List.getD_cons_zero,
      List.getD_cons_succ] at h0 h1 h2
    push_cast at h0
    fin_cases j
    · show (Ap12Cap.cfg.base.D : ℝ) * (mv ApCap.cqᵀ y) 0
        = (((Ap12Cap.cfg.base.pts.getD k []).getD 0 0 : ℤ) : ℝ)
      rw [ApCap.cqt_0]; exact h2
    · show (Ap12Cap.cfg.base.D : ℝ) * (mv ApCap.cqᵀ y) 1
        = (((Ap12Cap.cfg.base.pts.getD k []).getD 1 0 : ℤ) : ℝ)
      rw [ApCap.cqt_1]; exact h1
    · show (Ap12Cap.cfg.base.D : ℝ) * (mv ApCap.cqᵀ y) 2
        = (((Ap12Cap.cfg.base.pts.getD k []).getD 2 0 : ℤ) : ℝ)
      rw [ApCap.cqt_2]; linarith
  · intro k
    exact symOk_sound (all_getD (d := idL) ap12c_syms_ok (by decide +kernel) k)
  · exact ApCap.band_hT_cap (m := 12) (by norm_num) hs0 hs (bn := 19) (bd := 50) (by norm_num)
      (fun x y S h1 hS => Ap12.width x y S h1 (by push_cast at hS; exact hS)) ap12c_lins

/-! ## 3. 組み立て -/

/-- **中心の補題（ap12）。** 辺 `s < 2 R cos(π/24)` の立方体に入るどの置き方（鏡映込み）でも、中心は置いた駒の内部。 -/
theorem ap12_centre {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 2 * circR 12 * cos (π / 24)) (g : Motion)
    (hin : g '' antiprism 12 ⊆ s • cube) : (0 : E3) ∈ interior (g '' antiprism 12) := by
  rw [← Ap12.wS_eq] at hs
  have hface := apF_of_face0 (m := 12) (by norm_num)
    (ap_face0_of_proper (by norm_num) (ap_face0_of_frame (by norm_num) (ap12_face0 hs0 hs)))
  have hcap := ApCap.cap_all (m := 12) (by norm_num) (ApCap.cap_frame (ap12_cap0 hs0 hs))
  exact zero_mem_interior_image g
    (mem_interior_antiprism (fun j => hface g hin j) (hcap g hin))

/-- **ap12incub_n02 の下界（鏡映込み）。** 正十二角反角柱 2 個は、辺 `s < 2 R cos(π/24)` の立方体に入らない。 -/
theorem ap12_not_fitsRefl {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 2 * circR 12 * cos (π / 24)) :
    ¬ FitsRefl (antiprism 12) cube 2 s :=
  not_fitsWith_two_of_centre fun g _ hin => ap12_centre hs0 hs g hin

theorem ap12_not_fits {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 2 * circR 12 * cos (π / 24)) :
    ¬ Fits (antiprism 12) cube 2 s :=
  not_fits_of_not_fitsRefl (ap12_not_fitsRefl hs0 hs)

/-- **下界の形。** 正十二角反角柱 2 個が入る立方体の辺は `2 R cos(π/24)` 以上。 -/
theorem ap12incub_n02_lower {s : ℝ} (hs0 : 0 ≤ s) (hfit : Fits (antiprism 12) cube 2 s) :
    2 * circR 12 * cos (π / 24) ≤ s := by
  by_contra h
  exact ap12_not_fits hs0 (lt_of_not_ge h) hfit

end

end PackLean.NS5L
