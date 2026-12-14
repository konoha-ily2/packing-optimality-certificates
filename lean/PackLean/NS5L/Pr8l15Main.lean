import PackLean.NS5L.Pr8l15Lower
import PackLean.NS5L.StackUpper

/-!
# NS5L 段 2：pr8l15incub_n02（正八角柱・辺 1・高さ 3/2 を 2 個、立方体の容器の辺の最小値は 3、2026-12-02）

設計 `plan/NS5L_design.md` 14.2 節。下界 `pr8l15_not_fits`（箱の木はカーネルだけの `decide +kernel`）と
上界 `prism_fits_two_stack`（`m = 4·2`、`inr 8 ≤ 3/2`）から、`Spec.lean` の主張 `pr8l15incub_n02`。
-/

namespace PackLean.NS5L

open PackLean.Formal

/-- 上界：辺 3 の立方体に 2 個入る。 -/
theorem pr8l15_fits_three : Fits (prism 8 (3 / 2)) cube 2 3 := by
  have h := prism_fits_two_stack (j := 2) (by norm_num) (L := 3 / 2)
    (by have := inr8_le; norm_num at this ⊢; linarith)
  norm_num at h
  exact h

/-- **pr8l15incub_n02**：`IsMinEdge (prism 8 (3/2)) cube 2 3`。 -/
theorem pr8l15incub_n02_holds : pr8l15incub_n02 := by
  refine ⟨⟨by norm_num, pr8l15_fits_three⟩, fun s hs => ?_⟩
  obtain ⟨hs0, hfit⟩ := hs
  by_contra h
  exact pr8l15_not_fits hs0 (lt_of_not_ge h) hfit

end PackLean.NS5L
