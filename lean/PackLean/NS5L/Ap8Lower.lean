import PackLean.NS5L.Ap8G.Run
import PackLean.NS5L.Ap8Num
import PackLean.NS5L.ApBandTree

/-!
# NS5L：ap8incub_n02 の下界（正八角反角柱は辺 `s < 2 R cos(π/16)` の立方体に 1 個も入らない、2026-12-07）

設計 `plan/NS5L_design.md` 34 節。幅の型：`s*` は上から見た正 16 角形の最小の幅で、駒 1 個の
最小の立方体の辺でもある。

* 帯：駒の軸の成分が `|R i 2| ≤ 14/25` の軸 `i` があれば、その軸の幅が `s*` 以上（`Ap8.width`、解析だけ）。
* 残り（3 軸とも `|R i 2| > 14/25`、駒の軸が立方体の対角から数度の内）は箱の木 `Ap8G`（字句 78,823、
  葉は D・T・W だけ、`decide +kernel`）：葉 T が帯、葉 W が頂点の組の幅 `> s0 ≥ s*`。
* 点（頂点を `10⁻⁴` 縮めた 16 個）は `apPtOk0`（表 `Ap8.ap8_tab`、`10⁶` 倍）。

木は回転の置き方（`ap8_no_proper`）。鏡映込み（`ap8_no_place`）は反角柱の鏡映の対称から。
-/

namespace PackLean.NS5L

open Real PackLean.Formal
open PackLean.NS5L.Core
open scoped Pointwise

noncomputable section

set_option maxRecDepth 100000 in
/-- 木の点 16 個はみな `antiprism 8` の中（整数の検査）。 -/
theorem ap8_pts_ok : Ap8G.cfg.base.pts.all (apPtOk0 1000000 Ap8G.cfg.base.D ⟨860294, 860297⟩
    ⟨99455, 99459⟩ 1081246 Ap8.cs8 (2 * 8)) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ap8_nil_ok : apPtOk0 1000000 Ap8G.cfg.base.D ⟨860294, 860297⟩ ⟨99455, 99459⟩ 1081246
    Ap8.cs8 (2 * 8) [] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- 木の立方体の回転 23 個はみな `Gc`（整数の検査）。 -/
theorem ap8_syms_ok : Ap8G.cfg.base.syms.all symOk = true := by decide +kernel

theorem ap8_D : Ap8G.cfg.base.D = 16777216 := rfl
theorem ap8_c : Ap8G.cfg.base.c = 21499295 := rfl
theorem ap8_h : Ap8G.cfg.base.h = 0 := rfl
theorem ap8_den : Ap8G.cfg.base.den = 1048576 := rfl
theorem ap8_lins : Ap8G.cfg.lins = [[[0, 0, 25, -14], [0, 0, -25, -14]]] := rfl

/-- **下界（駒 1 個、回転の置き方）。** -/
theorem ap8_no_proper {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 2 * circR 8 * cos (π / (8 : ℕ) / 2)) :
    ∀ g : Motion, IsProper g → ¬ g '' antiprism 8 ⊆ s • cube := by
  have hD : 0 < Ap8G.cfg.base.D := by rw [ap8_D]; norm_num
  refine ApW.no_proper_of_treeT (m := 8) (by norm_num) ⟨4, rfl⟩ hs0 Ap8G.cfg Ap8G.toks
    Ap8G.run_ok (by rw [ap8_den]; norm_num) hD ?_ ap8_h ?_ ?_ ?_
  · rw [ap8_D, ap8_c]
    push_cast
    have := Ap8.RC_le
    linarith
  · intro k
    obtain ⟨x, hx, hxj⟩ := apPtOk0_sound (m := 8) (by norm_num) hD Ap8.ap8_tab
      (all_getD (d := []) ap8_pts_ok ap8_nil_ok k)
    exact ⟨x, hx, fun j => hxj j⟩
  · intro k
    exact symOk_sound (all_getD (d := idL) ap8_syms_ok (by decide +kernel) k)
  · exact ApW.band_hT (m := 8) (by norm_num) hs0 hs (bn := 14) (bd := 25) (by norm_num)
      (fun x y S h1 hS => Ap8.width x y S h1 (by push_cast at hS; exact hS)) ap8_lins

/-- 回転の置き方で入らなければ、鏡映込みでも入らない（反角柱は鏡映 `flipY` で自分に重なる）。 -/
theorem ap_no_place_of_no_proper {m : ℕ} (hm : 0 < m) {s : ℝ}
    (h0 : ∀ g : Motion, IsProper g → ¬ g '' antiprism m ⊆ s • cube) :
    ∀ g : Motion, ¬ g '' antiprism m ⊆ s • cube := by
  intro g hin
  rcases det_motion g with hd | hd
  · exact h0 g hd hin
  · let g' : Motion := flipLI.toAffineIsometryEquiv.trans g
    have hp : IsProper g' := by
      have hlin : (g'.linearIsometryEquiv.toLinearEquiv : E3 →ₗ[ℝ] E3)
          = (g.linearIsometryEquiv.toLinearEquiv : E3 →ₗ[ℝ] E3) ∘ₗ
            (flipLI.toLinearEquiv : E3 →ₗ[ℝ] E3) := by
        refine LinearMap.ext fun x => ?_
        rfl
      rw [IsProper, hlin, LinearMap.det_comp, hd, det_flipLI]
      norm_num
    have hin' : g' '' antiprism m ⊆ s • cube := by
      rintro _ ⟨y, hy, rfl⟩
      exact hin ⟨flipLI y, flip_mem_antiprism hm hy, rfl⟩
    exact h0 g' hp hin'

/-- **下界（駒 1 個、鏡映込み）：** 辺 `s < 2 R cos(π/16)` の立方体に、正八角反角柱はどう置いても入らない。 -/
theorem ap8_no_place {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 2 * circR 8 * cos (π / 16)) (g : Motion) :
    ¬ g '' antiprism 8 ⊆ s • cube := by
  rw [← Ap8.wS_eq] at hs
  exact ap_no_place_of_no_proper (by norm_num) (ap8_no_proper hs0 hs) g

/-- 下界：2 個は入らない（鏡映込み）。 -/
theorem ap8_not_fits {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 2 * circR 8 * cos (π / 16)) :
    ¬ FitsRefl (antiprism 8) cube 2 s := by
  rintro ⟨g, -, hin, -⟩
  exact ap8_no_place hs0 hs (g 0) (hin 0)

end

end PackLean.NS5L
