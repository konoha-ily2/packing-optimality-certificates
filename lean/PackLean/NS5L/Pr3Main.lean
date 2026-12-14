import PackLean.NS5L.Pr3Lower
import PackLean.NS5L.Pr3Upper
import PackLean.NS5L.SpecPr3

/-!
# NS5L 段 5：pr3l3incub_n02（三角柱 辺 1・高さ 3 を 2 個、立方体の容器の辺の最小値は `p3l3Poly` の根、2026-12-05）

設計 `plan/NS5L_design.md` 22 節（下界）・23 節（上界）。`z` を `f1 √3` の `[zl, zu]` の根（`Pr3Root.pr3_root`）として
`s* = Ŝ(√3, z)`：`p3l3Poly s* = 0`・`s* ∈ [2.67509, 2.67510]`（`pr3_root`）、辺 `s*` に入る（`Pr3Upper.pr3l3_fits`）、
`s < s*` では入らない（`pr3l3_not_fits`）。これで `SpecPr3.lean` の主張 `pr3l3incub_n02`。
-/

namespace PackLean.NS5L

open PackLean.Formal PackLean.NS5L.Pr3Root

/-- **pr3l3incub_n02**：`p3l3Poly` の `[267509/100000, 267510/100000]` の根 `s` で
`IsMinEdge (prism 3 3) cube 2 s`。 -/
theorem pr3l3incub_n02_holds : pr3l3incub_n02 := by
  obtain ⟨z, hl, hu, hf, a, b, hp, -⟩ := pr3_root
  refine ⟨Sh √3 z, a, b, hp, ⟨by linarith, Pr3Upper.pr3l3_fits hl hu hf⟩, fun s hs => ?_⟩
  obtain ⟨hs0, hfit⟩ := hs
  by_contra h
  exact pr3l3_not_fits hl hu hf hs0 (lt_of_not_ge h) hfit

end PackLean.NS5L
