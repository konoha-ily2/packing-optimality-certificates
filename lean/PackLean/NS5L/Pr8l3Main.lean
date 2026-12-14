import PackLean.NS5L.Pr8l3Lower
import PackLean.NS5L.Pr8l3Upper
import PackLean.NS5L.SpecS4

/-!
# NS5L 段 4：pr8l3incub_n02（八角柱 辺 1・高さ 3 を 2 個、立方体の容器の辺の最小値は `(4 + 3√2)/2`、2026-12-06）

設計 `plan/NS5L_design.md` 28 節。下界 `pr8l3_not_fits`（`Pr8l3Lower.lean`）と上界 `Pr8l3Upper.pr8l3_fits`
から、`SpecS4.lean` の主張 `pr8l3incub_n02`。
-/

namespace PackLean.NS5L

open PackLean.Formal

/-- **pr8l3incub_n02**：`IsMinEdge (prism 8 3) cube 2 ((4 + 3√2)/2)`。 -/
theorem pr8l3incub_n02_holds : pr8l3incub_n02 := by
  refine ⟨⟨by positivity, Pr8l3Upper.pr8l3_fits⟩, fun s hs => ?_⟩
  obtain ⟨hs0, hfit⟩ := hs
  by_contra h
  exact pr8l3_not_fits hs0 (by simpa [T8.S8] using lt_of_not_ge h) hfit

/-- 鏡映込み。 -/
theorem pr8l3incub_n02_refl : IsMinEdgeRefl (prism 8 3) cube 2 ((4 + 3 * √2) / 2) :=
  ⟨⟨pr8l3incub_n02_holds.1.1, pr8l3incub_n02_holds.1.2.fitsRefl⟩,
    fun _ hs => le_of_not_gt fun hlt => pr8l3_not_fitsRefl hs.1 (by simpa [T8.S8] using hlt) hs.2⟩

end PackLean.NS5L
