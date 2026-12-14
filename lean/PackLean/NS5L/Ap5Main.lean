import PackLean.NS5L.Ap5Lower
import PackLean.NS5L.SpecAp

/-!
# NS5L 段 3：ap5incub_n02（正五角反角柱・辺 1 を 2 個、立方体の容器の辺の最小値は `2·antiH 5`、2026-12-04）

設計 `plan/NS5L_design.md` 16 節。下界 `ap5_not_fits`（箱の木はカーネルだけの `decide +kernel`）と
上界 `ap5_fits`（軸に沿って 2 個重ねる）から、`SpecAp.lean` の主張 `ap5incub_n02`。
-/

namespace PackLean.NS5L

open PackLean.Formal

/-- **ap5incub_n02**：`IsMinEdge (antiprism 5) cube 2 (2 * antiH 5)`。 -/
theorem ap5incub_n02_holds : ap5incub_n02 := by
  refine ⟨⟨by linarith [antiH_pos (m := 5) (by norm_num)], ap5_fits⟩, fun s hs => ?_⟩
  obtain ⟨hs0, hfit⟩ := hs
  by_contra h
  exact ap5_not_fits hs0 (lt_of_not_ge h) hfit

end PackLean.NS5L
