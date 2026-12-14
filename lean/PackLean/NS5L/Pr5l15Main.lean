import PackLean.NS5L.Pr5l15Lower
import PackLean.NS5L.Pr5l15Upper
import PackLean.NS5L.Pr5l15Spec

/-!
# NS5L 段 5：pr5l15incub_n02（五角柱 辺 1・高さ 3/2 を 2 個、立方体の容器の辺の最小値は `(√(650 + 290√5) − 15 − 5√5)/4`、2026-12-07 夜、pr5l2 からの写し）

設計 `plan/NS5L_design.md` 38 節（37 節の pr5l2 の写し）。下界 `pr5l15_not_fits`（`Pr5l15Lower.lean`）と上界 `Pr5l15Upper.pr5l15_fits` から、
`Pr5l15Spec.lean` の主張 `pr5l15incub_n02`。証明の中の `s*` は `P5.S5 = (55w + 25√5·w)/4 − (15 + 5√5)/4`（`w = tan 18°`）で、
主張の閉じた式とは `P5.S5_closed` でつなぐ。
-/

namespace PackLean.NS5L

open PackLean.Formal

/-- **pr5l15incub_n02**：`IsMinEdge (prism 5 (3 / 2)) cube 2 ((√(650 + 290√5) − 15 − 5√5)/4)`。 -/
theorem pr5l15incub_n02_holds : pr5l15incub_n02 := by
  unfold pr5l15incub_n02
  rw [← P5.S5_closed]
  refine ⟨⟨Pr5l15Upper.S5_pos.le, Pr5l15Upper.pr5l15_fits⟩, fun s hs => ?_⟩
  obtain ⟨hs0, hfit⟩ := hs
  by_contra h
  exact pr5l15_not_fits hs0 (lt_of_not_ge h) hfit

/-- 鏡映込み。 -/
theorem pr5l15incub_n02_refl :
    IsMinEdgeRefl (prism 5 (3 / 2)) cube 2 ((√(650 + 290 * √5) - 15 - 5 * √5) / 4) := by
  rw [← P5.S5_closed]
  have hh : IsMinEdge (prism 5 (3 / 2)) cube 2 P5.S5 := by
    have := pr5l15incub_n02_holds
    unfold pr5l15incub_n02 at this
    rwa [← P5.S5_closed] at this
  exact ⟨⟨hh.1.1, hh.1.2.fitsRefl⟩,
    fun _ hs => le_of_not_gt fun hlt => pr5l15_not_fitsRefl hs.1 hlt hs.2⟩

end PackLean.NS5L
