import PackLean.NS5L.Ap4Lower
import PackLean.NS5L.SpecAp

/-!
# NS5L 段 3：ap4incub_n02（正四角反角柱・辺 1 を 2 個、立方体の容器の辺の最小値は `2·antiH 4 = 2^(3/4)`、2026-12-04）

設計 `plan/NS5L_design.md` 16 節。下界 `ap4_not_fits`（箱の木はカーネルだけの `decide +kernel`）と
上界 `ap4_fits`（軸に沿って 2 個重ねる）から、`SpecAp.lean` の主張 `ap4incub_n02`。
-/

namespace PackLean.NS5L

open PackLean.Formal

/-- **ap4incub_n02**：`IsMinEdge (antiprism 4) cube 2 (2 * antiH 4)`。 -/
theorem ap4incub_n02_holds : ap4incub_n02 := by
  refine ⟨⟨by linarith [antiH_pos (m := 4) (by norm_num)], ap4_fits⟩, fun s hs => ?_⟩
  obtain ⟨hs0, hfit⟩ := hs
  by_contra h
  exact ap4_not_fits hs0 (lt_of_not_ge h) hfit

end PackLean.NS5L
