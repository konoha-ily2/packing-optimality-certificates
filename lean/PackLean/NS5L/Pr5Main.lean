import PackLean.NS5L.Pr5Lower
import PackLean.NS5L.Pr5Upper

/-!
# NS5L 段 1：pr5incub_n02（正五角柱・辺 1・高さ 1 を 2 個、立方体の容器の辺の最小値は 2、2026-12-02）

設計 `plan/NS5L_design.md` 11 節。下界 `pr5_not_fits`（`Pr5Lower.lean`、箱の木はカーネルだけの
`decide +kernel`）と上界 `pr5_fits_two`（`Pr5Upper.lean`）から、`Spec.lean` の主張 `pr5incub_n02`。
-/

namespace PackLean.NS5L

open PackLean.Formal

/-- **pr5incub_n02**：`IsMinEdge (prism 5 1) cube 2 2`。 -/
theorem pr5incub_n02_holds : pr5incub_n02 := by
  refine ⟨⟨by norm_num, pr5_fits_two⟩, fun s hs => ?_⟩
  obtain ⟨hs0, hfit⟩ := hs
  by_contra h
  exact pr5_not_fits hs0 (lt_of_not_ge h) hfit

end PackLean.NS5L
