import Mathlib
import PackLean.Formal.Spec

/-!
# NS5L: regular prisms and antiprisms in a cube, two pieces (definitions and claims)

This file **only states claims**. `… : Prop` is not a proof; the proofs are in the files listed in `All.lean`. The theorems here only check the definitions.

* The pieces are given as intersections of half-spaces. The form follows `pprism` of lean-optimality (in the archive
  platonic-packing); no code was copied.
* Prism `prism m L`: the base is the regular `m`-gon of side 1 (inradius `inr m = 1/(2 tan(π/m))`, circumradius
  `circR m = 1/(2 sin(π/m))`), the height is `L`, the centre is the origin, the axis is `z`. The outward unit normal of the lateral facet `k` is
  `(cos(2πk/m), sin(2πk/m), 0)`. The vertices are at angle `(2j+1)π/m`, radius `circR m`, height `±L/2` (`prism_vertex_mem`).
* Antiprism `antiprism m`: edge 1. The vertices of the upper `m`-gon are at angle `2πk/m` and height `+h/2`, those of the lower one at angle `(2k+1)π/m` and
  height `−h/2`, with `h = antiH m = √(1 − 2R²(1 − cos(π/m)))` (`R = circR m`). The facets are the upper and lower ones and `2m` triangles:
  the triangle `j` has the normal `(h cos, h sin, ±(R − ρ))`, in the vertical plane of direction `jπ/m` (`ρ = inr m`);
  for odd `j` it contains an edge of the upper polygon (`+`), for even `j` one of the lower polygon (`−`). Its offset is `h (R + ρ)/2`.
* The container is `Formal.cube` (edge 1, centre at the origin). The claims have the form `Formal.IsMinEdge` (rotations and translations only).

Design notes of the authors: `plan/NS5L_design.md`, section 1 (not in this repository).
-/

namespace PackLean.NS5L

open Real PackLean.Formal

noncomputable section

/-- Inradius `1/(2 tan(π/m))` of the regular `m`-gon of side 1. -/
def inr (m : ℕ) : ℝ := 1 / (2 * tan (π / m))

/-- Circumradius `1/(2 sin(π/m))` of the regular `m`-gon of side 1. -/
def circR (m : ℕ) : ℝ := 1 / (2 * sin (π / m))

/-- The regular `m`-prism (base edge 1, height `L`, centre at the origin, axis `z`). The outward normal of the lateral facet `k` is
`(cos(2πk/m), sin(2πk/m), 0)`, its offset is `inr m`. The upper and lower facets are `|y₂| ≤ L/2`. -/
def prism (m : ℕ) (L : ℝ) : Set E3 :=
  {y | (∀ k : Fin m, cos (2 * π * (k : ℕ) / m) * y 0 + sin (2 * π * (k : ℕ) / m) * y 1 ≤ inr m) ∧
       |y 2| ≤ L / 2}

/-- Height `√(1 − 2R²(1 − cos(π/m)))` of the regular `m`-antiprism with edge 1 (`R = circR m`). -/
def antiH (m : ℕ) : ℝ := √(1 - 2 * circR m ^ 2 * (1 - cos (π / m)))

/-- The regular `m`-antiprism (edge 1, centre at the origin, axis `z`): the upper and lower facets `|y₂| ≤ h/2` and, for the triangles `j : Fin (2m)`,
`h (cos(jπ/m) y₀ + sin(jπ/m) y₁) + (−1)^(j+1) (R − ρ) y₂ ≤ h (R + ρ)/2`. -/
def antiprism (m : ℕ) : Set E3 :=
  {y | |y 2| ≤ antiH m / 2 ∧
       ∀ j : Fin (2 * m),
         antiH m * (cos (π * (j : ℕ) / m) * y 0 + sin (π * (j : ℕ) / m) * y 1)
           + (-1) ^ ((j : ℕ) + 1) * (circR m - inr m) * y 2
           ≤ antiH m * (circR m + inr m) / 2}

/-! ## Claims (not proofs)

The 5 cases of type M (`s* = 2L`: the two pieces are stacked along the axis). The names are `pr{m}l{L}incub` of the catalogue's records
(`l15` is `L = 3/2`). -/

/-- Two regular pentagonal prisms (height 1): the minimal edge of the cube is 2. -/
def pr5incub_n02 : Prop := IsMinEdge (prism 5 1) cube 2 2

/-- Two regular octagonal prisms (height 3/2): 3. -/
def pr8l15incub_n02 : Prop := IsMinEdge (prism 8 (3 / 2)) cube 2 3

/-- Two regular octagonal prisms (height 2): 4. -/
def pr8l2incub_n02 : Prop := IsMinEdge (prism 8 2) cube 2 4

/-- Two regular 12-gonal prisms (height 3): 6. -/
def pr12l3incub_n02 : Prop := IsMinEdge (prism 12 3) cube 2 6

/-- Two regular hexagonal prisms (height 3/2): 3 (not covered by the lemma `cap_ineq`; proved with `cap_face_hex`, `CapHex.lean`). -/
def pr6l15incub_n02 : Prop := IsMinEdge (prism 6 (3 / 2)) cube 2 3

/-! ## Checks of the definitions (not claims) -/

theorem pi_div_pos {m : ℕ} (hm : 3 ≤ m) : 0 < π / m := by
  have : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  positivity

theorem pi_div_le {m : ℕ} (hm : 3 ≤ m) : π / m ≤ π / 3 := by
  have : (3 : ℝ) ≤ m := by exact_mod_cast hm
  exact div_le_div_of_nonneg_left pi_pos.le (by norm_num) this

theorem sin_pi_div_pos {m : ℕ} (hm : 3 ≤ m) : 0 < sin (π / m) :=
  sin_pos_of_pos_of_lt_pi (pi_div_pos hm) (by linarith [pi_div_le hm, pi_pos])

theorem cos_pi_div_pos {m : ℕ} (hm : 3 ≤ m) : 0 < cos (π / m) :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_div_pos hm, pi_pos], by linarith [pi_div_le hm, pi_pos]⟩

/-- `R cos(π/m) = ρ` (circumradius and inradius). -/
theorem circR_mul_cos {m : ℕ} (hm : 3 ≤ m) : circR m * cos (π / m) = inr m := by
  have hs := (sin_pi_div_pos hm).ne'
  have hc := (cos_pi_div_pos hm).ne'
  rw [circR, inr, tan_eq_sin_div_cos]
  field_simp

theorem inr_pos {m : ℕ} (hm : 3 ≤ m) : 0 < inr m := by
  rw [← circR_mul_cos hm, circR]
  have := sin_pi_div_pos hm
  have := cos_pi_div_pos hm
  positivity

/-- The squared distance of two neighbouring vertices (angles differing by `2π/m`, radius `R`) is 1 (the base edge is 1). -/
theorem circR_chord {m : ℕ} (hm : 3 ≤ m) :
    2 * circR m ^ 2 * (1 - cos (2 * (π / m))) = 1 := by
  have hs := (sin_pi_div_pos hm).ne'
  rw [cos_two_mul, circR, cos_sq']
  field_simp
  ring

/-- The centre lies in the prism. -/
theorem zero_mem_prism {m : ℕ} (hm : 3 ≤ m) {L : ℝ} (hL : 0 ≤ L) : (0 : E3) ∈ prism m L := by
  refine ⟨fun k => ?_, ?_⟩
  · simp only [PiLp.zero_apply, mul_zero, add_zero]
    exact (inr_pos hm).le
  · simp only [PiLp.zero_apply, abs_zero]
    linarith

/-- `cos((2n+1)π/m) ≤ cos(π/m)` for an integer `n`: the vertex at angle `(2j+1)π/m` satisfies the inequality of every lateral facet. -/
theorem cos_odd_le {m : ℕ} (hm : 3 ≤ m) (n : ℤ) :
    cos ((2 * n + 1) * (π / m)) ≤ cos (π / m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set a := π / m with ha
  have ha0 : 0 < a := pi_div_pos hm
  have hma : (m : ℝ) * a = π := by rw [ha]; field_simp
  -- reduce n modulo m to 0 ≤ r < m: (2n+1)a = (2r+1)a + 2π q
  set q := n / m
  set r := n % m
  have hn : n = r + m * q := by have := Int.emod_add_mul_ediv n m; linarith
  have hr0 : 0 ≤ r := Int.emod_nonneg n (by exact_mod_cast (by omega : m ≠ 0))
  have hrm : r < m := Int.emod_lt_of_pos n (by exact_mod_cast (by omega : 0 < m))
  have hcos : cos ((2 * n + 1) * a) = cos ((2 * r + 1) * a) := by
    have : (2 * (n : ℝ) + 1) * a = (2 * r + 1) * a + (q : ℤ) * (2 * π) := by
      rw [hn]; push_cast; rw [← hma]; ring
    rw [this, cos_add_int_mul_two_pi]
  rw [hcos]
  have hr0' : (0 : ℝ) ≤ r := by exact_mod_cast hr0
  have hrm' : (r : ℝ) + 1 ≤ m := by exact_mod_cast (show r + 1 ≤ (m : ℤ) by omega)
  set x := (2 * (r : ℝ) + 1) * a
  have hx1 : a ≤ x := by nlinarith
  have hx2 : x ≤ 2 * π - a := by nlinarith
  rcases le_total x π with h | h
  · exact cos_le_cos_of_nonneg_of_le_pi ha0.le h hx1
  · have : cos x = cos (2 * π - x) := by rw [cos_two_pi_sub]
    rw [this]
    exact cos_le_cos_of_nonneg_of_le_pi ha0.le (by linarith) (by linarith)

/-- The vertices of the prism (the points `(R cos((2j+1)π/m), R sin((2j+1)π/m), ±L/2)`) lie in the prism. -/
theorem prism_vertex_mem {m : ℕ} (hm : 3 ≤ m) {L : ℝ} (j : ℕ) (y : E3)
    (h0 : y 0 = circR m * cos ((2 * j + 1) * (π / m)))
    (h1 : y 1 = circR m * sin ((2 * j + 1) * (π / m))) (h2 : |y 2| = L / 2) :
    y ∈ prism m L := by
  have hR : 0 ≤ circR m := by
    have := sin_pi_div_pos hm; rw [circR]; positivity
  refine ⟨fun k => ?_, h2.le⟩
  set A : ℝ := 2 * π * (k : ℕ) / m
  set B : ℝ := (2 * j + 1) * (π / m)
  have h := cos_odd_le hm ((j : ℤ) - ((k : ℕ) : ℤ))
  have hang : (2 * (((j : ℤ) - ((k : ℕ) : ℤ) : ℤ) : ℝ) + 1) * (π / m) = B - A := by
    simp only [A, B]; push_cast; ring
  rw [hang, cos_sub] at h
  rw [h0, h1, ← circR_mul_cos hm]
  have : cos A * (circR m * cos B) + sin A * (circR m * sin B)
      = circR m * (cos B * cos A + sin B * sin A) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left h hR

end

end PackLean.NS5L
