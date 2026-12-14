import PackLean.NS5L.Pr5l3Lower
import PackLean.NS5L.Pr5l3PlateauUpper
import PackLean.NS5L.SpecCd

/-!
# NS5Lp5：pr5l3incub_n02（五角柱 辺 1・高さ 3 を 2 個、立方体の容器の辺の最小値は 3、2026-12-07）

設計 `plan/NS5L_design.md` 31・33 節。下界 `pr5l3_not_fits`（`Pr5l3Lower.lean`、幅の谷の補題と葉 T の木）と、
上界（台地の配置 `Pr5l3PlateauUpper` の 3 個のうち 2 個）から、`SpecCd.lean` の主張 `pr5l3incub_n02`。
-/

namespace PackLean.NS5L

open PackLean.Formal

open Pr5l3Plateau in
/-- **上界：** 高さ 3 の正五角柱 2 個が辺 3 の立方体に入る（台地の配置の駒 1・2）。 -/
theorem pr5l3_fits : Fits (prism 5 3) cube 2 3 := by
  refine ⟨![g0, g1], fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact UpperG.place_proper (rz_SO c0) _
    · exact UpperG.place_proper (rz_SO c1) _
  · fin_cases i
    · exact g0_image
    · exact g1_image
  · fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact d01
      | exact d01.symm

/-- **pr5l3incub_n02**：`IsMinEdge (prism 5 3) cube 2 3`。 -/
theorem pr5l3incub_n02_holds : pr5l3incub_n02 := by
  refine ⟨⟨by norm_num, pr5l3_fits⟩, fun s hs => ?_⟩
  obtain ⟨hs0, hfit⟩ := hs
  exact pr5l3incub_n02_lower hs0 hfit

/-- 鏡映込み。 -/
theorem pr5l3incub_n02_refl : IsMinEdgeRefl (prism 5 3) cube 2 3 :=
  ⟨⟨pr5l3incub_n02_holds.1.1, pr5l3incub_n02_holds.1.2.fitsRefl⟩,
    fun _ hs => le_of_not_gt fun hlt => pr5l3_not_fitsRefl hs.1 hlt hs.2⟩

end PackLean.NS5L
