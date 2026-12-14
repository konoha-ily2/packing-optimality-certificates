import PackLean.NS5L.Ap12Lower
import PackLean.NS5L.SpecAp12

/-!
# NS5L：ap12incub_n02（正十二角反角柱・辺 1 を 2 個、立方体の容器の辺の最小値は `2 · circR 12 · cos(π/24)`、2026-12-07）

設計 `plan/NS5L_design.md` 35 節。下界 `ap12_not_fits`（帯の補題＋箱の木 2 本、木はカーネルだけの
`decide +kernel`）と上界 `Ap12.ap12_fits`（軸に沿って 2 個重ねる、`Ap12PlateauUpper`）から、`SpecAp12.lean` の主張。
-/

namespace PackLean.NS5L

open Real PackLean.Formal

/-- **ap12incub_n02**：`IsMinEdge (antiprism 12) cube 2 (2 * circR 12 * cos (π / 24))`。 -/
theorem ap12incub_n02_holds : ap12incub_n02 := by
  have hpos : 0 ≤ 2 * circR 12 * cos (π / 24) := by
    have h1 := Ap12.R_pos
    have h2 := Ap12.C_pos
    rw [← Ap12.wS_eq]
    positivity
  refine ⟨⟨hpos, Ap12.ap12_fits⟩, fun s hs => ?_⟩
  obtain ⟨hs0, hfit⟩ := hs
  by_contra h
  exact ap12_not_fits hs0 (lt_of_not_ge h) hfit

end PackLean.NS5L
