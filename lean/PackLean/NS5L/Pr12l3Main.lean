import PackLean.NS5L.Pr12l3Lower
import PackLean.NS5L.StackUpper

/-!
# NS5L 段 2：pr12l3incub_n02（正十二角柱・辺 1・高さ 3 を 2 個、立方体の容器の辺の最小値は 6、2026-12-02）

設計 `plan/NS5L_design.md` 14.2 節。下界 `pr12l3_not_fits`（箱の木はカーネルだけの `decide +kernel`）と
上界 `prism_fits_two_stack`（`m = 4·3`、`inr 12 ≤ 3`）から、`Spec.lean` の主張 `pr12l3incub_n02`。
-/

namespace PackLean.NS5L

open PackLean.Formal

/-- 上界：辺 6 の立方体に 2 個入る。 -/
theorem pr12l3_fits_two_stack : Fits (prism 12 3) cube 2 6 := by
  have h := prism_fits_two_stack (j := 3) (by norm_num) (L := 3)
    (by have := inr12_le; norm_num at this ⊢; linarith)
  norm_num at h
  exact h

/-- **pr12l3incub_n02**：`IsMinEdge (prism 12 3) cube 2 6`。 -/
theorem pr12l3incub_n02_holds : pr12l3incub_n02 := by
  refine ⟨⟨by norm_num, pr12l3_fits_two_stack⟩, fun s hs => ?_⟩
  obtain ⟨hs0, hfit⟩ := hs
  by_contra h
  exact pr12l3_not_fits hs0 (lt_of_not_ge h) hfit

end PackLean.NS5L
