import PackLean.NS5L.Pr3l1Lower
import PackLean.NS5L.Pr3l1Upper
import PackLean.NS5L.SpecS4

/-!
# NS5L 段 4：pr3incub_n02（三角柱 辺 1・高さ 1 を 2 個、立方体の容器の辺の最小値は `√6/2`、2026-12-06）

設計 `plan/NS5L_design.md` 25・26 節。下界 `pr3l1_not_fits`（`Pr3l1Lower.lean`）と上界 `Pr3l1Upper.pr3l1_fits`
から、`SpecS4.lean` の主張 `pr3incub_n02`。
-/

namespace PackLean.NS5L

open PackLean.Formal

/-- **pr3incub_n02**：`IsMinEdge (prism 3 1) cube 2 (√6/2)`。 -/
theorem pr3incub_n02_holds : pr3incub_n02 := by
  refine ⟨⟨by positivity, Pr3l1Upper.pr3l1_fits⟩, fun s hs => ?_⟩
  obtain ⟨hs0, hfit⟩ := hs
  by_contra h
  exact pr3l1_not_fits hs0 (lt_of_not_ge h) hfit

/-- 鏡映込み。 -/
theorem pr3incub_n02_refl : IsMinEdgeRefl (prism 3 1) cube 2 (√6 / 2) :=
  ⟨⟨pr3incub_n02_holds.1.1, pr3incub_n02_holds.1.2.fitsRefl⟩,
    fun _ hs => le_of_not_gt fun hlt => pr3l1_not_fitsRefl hs.1 hlt hs.2⟩

end PackLean.NS5L
