import PackLean.NS5L.Ap8Lower

/-!
# NS5L：ap8incub_n02（正八角反角柱・辺 1 を 2 個、立方体の容器の辺の最小値は `2 · circR 8 · cos(π/16)`、2026-12-07）

設計 `plan/NS5L_design.md` 34 節。下界 `ap8_not_fits`（帯の補題＋箱の木、木はカーネルだけの
`decide +kernel`）と上界 `Ap8.ap8_fits`（軸のまわりに `π/16` 回した 2 個を重ねる）から、`SpecApW.lean` の主張。
-/

namespace PackLean.NS5L

open Real PackLean.Formal

/-- **ap8incub_n02**：`IsMinEdge (antiprism 8) cube 2 (2 * circR 8 * cos (π / 16))`。 -/
theorem ap8incub_n02_holds : ap8incub_n02 := by
  have hpos : 0 ≤ 2 * circR 8 * cos (π / 16) := by
    have h1 := Ap8.R_pos
    have h2 := Ap8.C_pos
    rw [← Ap8.wS_eq]
    positivity
  refine ⟨⟨hpos, Ap8.ap8_fits⟩, fun s hs => ?_⟩
  obtain ⟨hs0, hfit⟩ := hs
  by_contra h
  exact ap8_not_fits hs0 (lt_of_not_ge h) hfit.fitsRefl

end PackLean.NS5L
