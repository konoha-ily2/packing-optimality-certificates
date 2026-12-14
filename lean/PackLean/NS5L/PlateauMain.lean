import PackLean.NS5L.Pr5l3Lower
import PackLean.NS5L.Pr5l3PlateauUpper
import PackLean.NS5L.Ap12Lower
import PackLean.NS5L.CentreN
import PackLean.NS5L.SpecPlateau

/-!
# NS5L：台地の 3 件 pr5l3incub_n03・ap12incub_n03・ap12incub_n04（2026-12-08）

設計 `plan/NS5L_design.md` 27.5 節・39 節。

* 下界：n = 2 の件の中心の補題（`pr5l3_centre`・`ap12_centre`：辺 `s < s*` の立方体に入るどの置き方でも、
  立方体の中心が置いた駒の内部）と、共通点の補題を n 個にした `not_fitsWith_of_centre`（`CentreN.lean`）。
  木・近傍の検査は足していない。
* 上界：`pr5l3incub_n03_upper`（`Pr5l3PlateauUpper.lean`）、`ap12incub_n03_upper`・`ap12incub_n04_upper`
  （`Ap12PlateauUpper.lean`）。
-/

namespace PackLean.NS5L

open Real PackLean.Formal
open scoped Pointwise

/-! ## 1. 下界（`2 ≤ n` 個、鏡映込み） -/

/-- 五角柱（辺 1・高さ 3）`2 ≤ n` 個は、辺 `s < 3` の立方体に入らない（鏡映込み）。 -/
theorem pr5l3_not_fitsRefl_n {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 3) {n : ℕ} (hn : 2 ≤ n) :
    ¬ FitsRefl (prism 5 3) cube n s :=
  not_fitsWith_of_centre (G := Set.univ) (fun g _ hin => pr5l3_centre hs0 hs g hin) hn

/-- 正十二角反角柱 `2 ≤ n` 個は、辺 `s < 2 R cos(π/24)` の立方体に入らない（鏡映込み）。 -/
theorem ap12_not_fitsRefl_n {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 2 * circR 12 * cos (π / 24))
    {n : ℕ} (hn : 2 ≤ n) : ¬ FitsRefl (antiprism 12) cube n s :=
  not_fitsWith_of_centre (G := Set.univ) (fun g _ hin => ap12_centre hs0 hs g hin) hn

/-- 値 `2 R cos(π/24)` は 0 以上。 -/
theorem ap12_edge_nonneg : 0 ≤ 2 * circR 12 * cos (π / 24) := by
  have h1 := Ap12.R_pos
  have h2 := Ap12.C_pos
  rw [← Ap12.wS_eq]
  positivity

/-! ## 2. 主定理 -/

/-- **pr5l3incub_n03**：`IsMinEdge (prism 5 3) cube 3 3`。 -/
theorem pr5l3incub_n03_holds : pr5l3incub_n03 := by
  refine ⟨⟨by norm_num, pr5l3incub_n03_upper⟩, fun s hs => ?_⟩
  obtain ⟨hs0, hfit⟩ := hs
  by_contra h
  exact pr5l3_not_fitsRefl_n hs0 (lt_of_not_ge h) (show 2 ≤ 3 by norm_num) (Fits.fitsRefl hfit)

/-- 鏡映込み。 -/
theorem pr5l3incub_n03_refl : IsMinEdgeRefl (prism 5 3) cube 3 3 :=
  ⟨⟨pr5l3incub_n03_holds.1.1, Fits.fitsRefl pr5l3incub_n03_holds.1.2⟩,
    fun _ hs => le_of_not_gt fun hlt =>
      pr5l3_not_fitsRefl_n hs.1 hlt (show 2 ≤ 3 by norm_num) hs.2⟩

/-- **ap12incub_n03**：`IsMinEdge (antiprism 12) cube 3 (2 * circR 12 * cos (π / 24))`。 -/
theorem ap12incub_n03_holds : ap12incub_n03 := by
  refine ⟨⟨ap12_edge_nonneg, ap12incub_n03_upper⟩, fun s hs => ?_⟩
  obtain ⟨hs0, hfit⟩ := hs
  by_contra h
  exact ap12_not_fitsRefl_n hs0 (lt_of_not_ge h) (show 2 ≤ 3 by norm_num) (Fits.fitsRefl hfit)

/-- 鏡映込み。 -/
theorem ap12incub_n03_refl :
    IsMinEdgeRefl (antiprism 12) cube 3 (2 * circR 12 * cos (π / 24)) :=
  ⟨⟨ap12_edge_nonneg, Fits.fitsRefl ap12incub_n03_upper⟩,
    fun _ hs => le_of_not_gt fun hlt =>
      ap12_not_fitsRefl_n hs.1 hlt (show 2 ≤ 3 by norm_num) hs.2⟩

/-- **ap12incub_n04**：`IsMinEdge (antiprism 12) cube 4 (2 * circR 12 * cos (π / 24))`。 -/
theorem ap12incub_n04_holds : ap12incub_n04 := by
  refine ⟨⟨ap12_edge_nonneg, ap12incub_n04_upper⟩, fun s hs => ?_⟩
  obtain ⟨hs0, hfit⟩ := hs
  by_contra h
  exact ap12_not_fitsRefl_n hs0 (lt_of_not_ge h) (show 2 ≤ 4 by norm_num) (Fits.fitsRefl hfit)

/-- 鏡映込み。 -/
theorem ap12incub_n04_refl :
    IsMinEdgeRefl (antiprism 12) cube 4 (2 * circR 12 * cos (π / 24)) :=
  ⟨⟨ap12_edge_nonneg, Fits.fitsRefl ap12incub_n04_upper⟩,
    fun _ hs => le_of_not_gt fun hlt =>
      ap12_not_fitsRefl_n hs.1 hlt (show 2 ≤ 4 by norm_num) hs.2⟩

end PackLean.NS5L

/-! ## 公理（どれも `propext`・`Classical.choice`・`Quot.sound` だけであること） -/

#print axioms PackLean.NS5L.pr5l3incub_n03_holds
#print axioms PackLean.NS5L.pr5l3incub_n03_refl
#print axioms PackLean.NS5L.ap12incub_n03_holds
#print axioms PackLean.NS5L.ap12incub_n03_refl
#print axioms PackLean.NS5L.ap12incub_n04_holds
#print axioms PackLean.NS5L.ap12incub_n04_refl
