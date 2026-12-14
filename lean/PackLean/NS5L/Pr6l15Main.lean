import PackLean.NS5L.Pr6l15Lower

/-!
# NS5L 段 3：pr6l15incub_n02（正六角柱・辺 1・高さ 3/2 を 2 個、立方体の容器の辺の最小値は 3、2026-12-04）

設計 `plan/NS5L_design.md` 17 節。下界 `pr6l15_not_fits`（箱の木はカーネルだけの `decide +kernel`、ふたは
`cap_face_hex`）と上界 `prism6_fits_two_stack`（`1 ≤ 3/2`）から、`Spec.lean` の主張 `pr6l15incub_n02`。
-/

namespace PackLean.NS5L

open PackLean.Formal

/-- 上界：辺 3 の立方体に 2 個入る。 -/
theorem pr6l15_fits_three : Fits (prism 6 (3 / 2)) cube 2 3 := by
  have h := prism6_fits_two_stack (L := 3 / 2) (by norm_num)
  norm_num at h
  exact h

/-- **pr6l15incub_n02**：`IsMinEdge (prism 6 (3/2)) cube 2 3`。 -/
theorem pr6l15incub_n02_holds : pr6l15incub_n02 := by
  refine ⟨⟨by norm_num, pr6l15_fits_three⟩, fun s hs => ?_⟩
  obtain ⟨hs0, hfit⟩ := hs
  by_contra h
  exact pr6l15_not_fits hs0 (lt_of_not_ge h) hfit

end PackLean.NS5L
