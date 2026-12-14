import PackLean.NS5L.Pr6l2Lower
import PackLean.NS5L.Pr6l2Upper
import PackLean.NS5L.Pr6l2Spec

/-!
# NS5L 段 4：pr6l2incub_n02（六角柱 辺 1・高さ 2 を 2 個、立方体の容器の辺の最小値は `(√2 + 2√6)/2`、2026-12-06）

設計 `plan/NS5L_design.md` 30 節（29 節の pr6l3 の写し）。下界 `pr6l2_not_fits`（`Pr6l2Lower.lean`）と上界 `Pr6l2Upper.pr6l2_fits`
から、`Pr6l2Spec.lean` の主張 `pr6l2incub_n02`。
-/

namespace PackLean.NS5L

open PackLean.Formal

/-- **pr6l2incub_n02**：`IsMinEdge (prism 6 2) cube 2 ((√2 + 2√6)/2)`。 -/
theorem pr6l2incub_n02_holds : pr6l2incub_n02 := by
  refine ⟨⟨by positivity, Pr6l2Upper.pr6l2_fits⟩, fun s hs => ?_⟩
  obtain ⟨hs0, hfit⟩ := hs
  by_contra h
  exact pr6l2_not_fits hs0 (by simpa [T62.S6] using lt_of_not_ge h) hfit

/-- 鏡映込み。 -/
theorem pr6l2incub_n02_refl : IsMinEdgeRefl (prism 6 2) cube 2 ((√2 + 2 * √6) / 2) :=
  ⟨⟨pr6l2incub_n02_holds.1.1, pr6l2incub_n02_holds.1.2.fitsRefl⟩,
    fun _ hs => le_of_not_gt fun hlt => pr6l2_not_fitsRefl hs.1 (by simpa [T62.S6] using hlt) hs.2⟩

end PackLean.NS5L
