import PackLean.NS5L.Spec

/-!
# NS5L 段 2：pr3l3incub_n02 の主張の形（P16 の区間の根で s* を述べる、2026-12-02）

設計 `plan/NS5L_design.md` 14.1 節の案 1（L1）。ここは **主張を書くだけ**（証明は段 5）。
`Spec.lean` に足さないのは、足すと pr5・pr8l15 の木まで作り直しになるため。

* `p3l3Poly s`：`pp/newsolids/opt2/README.md` 5.10 の次数 16 の整数の式（`s` の偶の式、
  `pr3l3_cert_ns5g.py` の `POLY16`、係数は次数の高い順）。
* 主張：`[267509/100000, 267510/100000]` にある `p3l3Poly` の根 `s` で、三角柱（辺 1・高さ 3）2 個の
  立方体の容器の最小の辺が `s`。その区間に `p3l3Poly` の実根はただ 1 つ（sympy の count_roots【数字】、
  Lean での唯一性は 14.1 節の L6、まだ）。
* 定義の確かめ：区間の両端で符号が変わる（`p3l3Poly_lo_neg`・`p3l3Poly_hi_pos`、`norm_num`）。
-/

namespace PackLean.NS5L

open PackLean.Formal

/-- pr3l3 の s* の式（次数 16、整数の係数）。 -/
def p3l3Poly (s : ℝ) : ℝ :=
  36922775409 * s ^ 16 - 1469419328832 * s ^ 14 + 24279313097620 * s ^ 12
    - 216509009778208 * s ^ 10 + 1134014707688278 * s ^ 8 - 3540332536407936 * s ^ 6
    + 6309122517499572 * s ^ 4 - 5684741710289568 * s ^ 2 + 1853020188851841

/-- 三角柱（辺 1・高さ 3）2 個の立方体の容器の最小の辺は、`p3l3Poly` の
`[2.67509, 2.67510]` の根（≈ 2.6750939）。 -/
def pr3l3incub_n02 : Prop :=
  ∃ s : ℝ, 267509 / 100000 ≤ s ∧ s ≤ 267510 / 100000 ∧ p3l3Poly s = 0 ∧
    IsMinEdge (prism 3 3) cube 2 s

theorem p3l3Poly_lo_neg : p3l3Poly (267509 / 100000) < 0 := by norm_num [p3l3Poly]

theorem p3l3Poly_hi_pos : 0 < p3l3Poly (267510 / 100000) := by norm_num [p3l3Poly]

end PackLean.NS5L
