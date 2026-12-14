import PackLean.NS5L.Pr3Root

/-! 書き出し `pp/newsolids/ns5l/export_pr3l3_near.py`（2026-12-05 19:43）。手で直さない。 -/

/-! # pr3l3 の近傍の式の定数項（`u = 0` での値）と根の 4 式

`q* = (1, x, y, z)` の回転の行列 `M`・`N = |q*|²` で書いた定数項 `cW0`…`cG1` が、`Pr3Root` の `pr3G1`〜`pr3G4` の
組み合わせに等しい（`cG0`・`cG1` は `r ^ 2 = 3` を法に。余因子は sympy）。 -/

namespace PackLean.NS5L.Pr3NearD

open PackLean.NS5L.Pr3Root

noncomputable section

def k00 (x y z : ℝ) : ℝ := 1 + x ^ 2 - y ^ 2 - z ^ 2
def k01 (x y z : ℝ) : ℝ := 2 * (x * y - z)
def k02 (x y z : ℝ) : ℝ := 2 * (x * z + y)
def k10 (x y z : ℝ) : ℝ := 2 * (x * y + z)
def k11 (x y z : ℝ) : ℝ := 1 + y ^ 2 - x ^ 2 - z ^ 2
def k12 (x y z : ℝ) : ℝ := 2 * (y * z - x)
def k20 (x y z : ℝ) : ℝ := 2 * (x * z - y)
def k21 (x y z : ℝ) : ℝ := 2 * (y * z + x)
def k22 (x y z : ℝ) : ℝ := 1 + z ^ 2 - x ^ 2 - y ^ 2
def kN (x y z : ℝ) : ℝ := 1 + x ^ 2 + y ^ 2 + z ^ 2

def cW0 (x y z s r : ℝ) : ℝ := -3 * k00 x y z - r * k01 x y z + 6 * (r * k02 x y z) - 2 * (r * s * kN x y z)
def cW1 (x y z s r : ℝ) : ℝ := 3 * k20 x y z - r * k21 x y z + 6 * (r * k22 x y z) - 2 * (r * s * kN x y z)
def cW2 (x y z s r : ℝ) : ℝ := 3 * k20 x y z + r * k21 x y z + 6 * (r * k22 x y z) - 2 * (r * s * kN x y z)
def cA0 (x y z r : ℝ) : ℝ := k00 x y z - r * k01 x y z
def cA1 (x y z r : ℝ) : ℝ := k10 x y z - r * k11 x y z
def cA2 (x y z r : ℝ) : ℝ := k20 x y z - r * k21 x y z
def cT0 (x y z s r : ℝ) : ℝ := r * s * kN x y z + (2 * k00 x y z - 3 * (r * k02 x y z))
def cT1 (x y z s r : ℝ) : ℝ := r * s * kN x y z + (r * k11 x y z - k10 x y z + 3 * (r * k12 x y z))
def cT2a (x y z s r : ℝ) : ℝ := r * s * kN x y z + (r * k21 x y z - k20 x y z - 3 * (r * k22 x y z))
def cT2b (x y z s r : ℝ) : ℝ := r * s * kN x y z + (-(r * k21 x y z + k20 x y z) - 3 * (r * k22 x y z))
def cG0 (x y z s r : ℝ) : ℝ :=
  cA0 x y z r * cT0 x y z s r + cA1 x y z r * cT1 x y z s r + cA2 x y z r * cT2a x y z s r - 2 * (kN x y z * kN x y z)
def cG1 (x y z s r : ℝ) : ℝ :=
  cA0 x y z r * cT0 x y z s r + cA1 x y z r * cT1 x y z s r + cA2 x y z r * cT2b x y z s r - 2 * (kN x y z * kN x y z)

theorem cW0_eq (x y z s r : ℝ) : cW0 x y z s r = 2 * pr3G2 x y z s r := by
  simp only [cW0, k00, k01, k02, kN, pr3G2]; ring

theorem cW1_eq (x y z s r : ℝ) : cW1 x y z s r = 2 * pr3G3 x y z s r := by
  simp only [cW1, k20, k21, k22, kN, pr3G3]; ring

theorem cW2_eq (x y z s r : ℝ) : cW2 x y z s r = 2 * pr3G3 x y z s r + 2 * r * pr3G1 x y z s r := by
  simp only [cW2, k20, k21, k22, kN, pr3G3, pr3G1]; ring

set_option maxHeartbeats 0 in
theorem cG0_eq (x y z s r : ℝ) (hr : r ^ 2 = 3) :
    cG0 x y z s r = 2 * pr3G4 x y z s r - cA0 x y z r * pr3G2 x y z s r - cA2 x y z r * pr3G3 x y z s r := by
  simp only [cG0, cA0, cA1, cA2, cT0, cT1, cT2a, k00, k01, k02, k10, k11, k12, k20, k21, k22, kN, pr3G2, pr3G3, pr3G4]
  linear_combination ((1:ℝ)*x^4*s + (-1:ℝ)*x^4 + (-6:ℝ)*x^3 + (4:ℝ)*x^2*y^2 + (6:ℝ)*x^2*y*z + (2:ℝ)*x^2*z^2*s + (-2:ℝ)*x^2*z^2 + (6:ℝ)*x*y^2 + (-8:ℝ)*x*y*z + (-6:ℝ)*x*z^2 + (6:ℝ)*x + (-1:ℝ)*y^4*s + (-1:ℝ)*y^4 + (-6:ℝ)*y^3*z + (-2:ℝ)*y^2*s + (-2:ℝ)*y^2 + (6:ℝ)*y*z^3 + (-6:ℝ)*y*z + (1:ℝ)*z^4*s + (-1:ℝ)*z^4 + (4:ℝ)*z^2 + (-1:ℝ)*s + (-1:ℝ)) * hr

set_option maxHeartbeats 0 in
theorem cG1_eq (x y z s r : ℝ) (hr : r ^ 2 = 3) :
    cG1 x y z s r = 2 * pr3G4 x y z s r - cA0 x y z r * pr3G2 x y z s r
      - cA2 x y z r * (pr3G3 x y z s r + 2 * r * pr3G1 x y z s r) := by
  simp only [cG1, cA0, cA1, cA2, cT0, cT1, cT2b, k00, k01, k02, k10, k11, k12, k20, k21, k22, kN, pr3G1, pr3G2, pr3G3,
    pr3G4]
  linear_combination ((1:ℝ)*x^4*s + (-1:ℝ)*x^4 + (-6:ℝ)*x^3 + (4:ℝ)*x^2*y^2 + (6:ℝ)*x^2*y*z + (2:ℝ)*x^2*z^2*s + (-2:ℝ)*x^2*z^2 + (6:ℝ)*x*y^2 + (-8:ℝ)*x*y*z + (-6:ℝ)*x*z^2 + (6:ℝ)*x + (-1:ℝ)*y^4*s + (-1:ℝ)*y^4 + (-6:ℝ)*y^3*z + (-2:ℝ)*y^2*s + (-2:ℝ)*y^2 + (6:ℝ)*y*z^3 + (-6:ℝ)*y*z + (1:ℝ)*z^4*s + (-1:ℝ)*z^4 + (4:ℝ)*z^2 + (-1:ℝ)*s + (-1:ℝ)) * hr

end

end PackLean.NS5L.Pr3NearD
