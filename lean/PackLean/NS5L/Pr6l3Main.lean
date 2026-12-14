import PackLean.NS5L.Pr6l3Lower
import PackLean.NS5L.Pr6l3Upper
import PackLean.NS5L.SpecS4p6

/-!
# NS5L 段 4：pr6l3incub_n02（六角柱 辺 1・高さ 3 を 2 個、立方体の容器の辺の最小値は `(√2 + 2√6)/2`、2026-12-06）

設計 `plan/NS5L_design.md` 29 節。下界 `pr6l3_not_fits`（`Pr6l3Lower.lean`）と上界 `Pr6l3Upper.pr6l3_fits`
から、`SpecS4p6.lean` の主張 `pr6l3incub_n02`。
-/

namespace PackLean.NS5L

open PackLean.Formal

/-- **pr6l3incub_n02**：`IsMinEdge (prism 6 3) cube 2 ((√2 + 2√6)/2)`。 -/
theorem pr6l3incub_n02_holds : pr6l3incub_n02 := by
  refine ⟨⟨by positivity, Pr6l3Upper.pr6l3_fits⟩, fun s hs => ?_⟩
  obtain ⟨hs0, hfit⟩ := hs
  by_contra h
  exact pr6l3_not_fits hs0 (by simpa [T6.S6] using lt_of_not_ge h) hfit

/-- 鏡映込み。 -/
theorem pr6l3incub_n02_refl : IsMinEdgeRefl (prism 6 3) cube 2 ((√2 + 2 * √6) / 2) :=
  ⟨⟨pr6l3incub_n02_holds.1.1, pr6l3incub_n02_holds.1.2.fitsRefl⟩,
    fun _ hs => le_of_not_gt fun hlt => pr6l3_not_fitsRefl hs.1 (by simpa [T6.S6] using hlt) hs.2⟩

end PackLean.NS5L
