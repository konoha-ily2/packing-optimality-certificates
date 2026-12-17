import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Real Euclidean bridge for the P4/LB1 Hadamard proof. The sign rows and
integer dot hypotheses are those supplied by the standalone Hadamard core.
No assertion about the simplex centre partition or full packing is made here. -/

namespace P4HadamardGeometry

open scoped BigOperators InnerProductSpace

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

def raw {d : ℕ} (a : Fin d → ℤ) : Vec d :=
  WithLp.toLp 2 (fun j => (a j : ℝ))

noncomputable def signed {d : ℕ} (a : Fin d → ℤ) : Vec d :=
  (Real.sqrt (d : ℝ))⁻¹ • raw a

theorem raw_inner {d : ℕ} (a b : Fin d → ℤ) :
    ⟪raw a, raw b⟫_ℝ = ((∑ j : Fin d, a j * b j : ℤ) : ℝ) := by
  simp [raw, EuclideanSpace.inner_toLp_toLp, dotProduct, mul_comm]

theorem signed_inner {d : ℕ} (hd : 0 < d) (a b : Fin d → ℤ) :
    ⟪signed a, signed b⟫_ℝ = ((∑ j : Fin d, a j * b j : ℤ) : ℝ) / d := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs0 : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hdR)
  unfold signed
  rw [real_inner_smul_left, real_inner_smul_right, raw_inner]
  calc
    _ = ((∑ j : Fin d, a j * b j : ℤ) : ℝ) / (Real.sqrt (d : ℝ)) ^ 2 := by
      field_simp
    _ = _ := by rw [Real.sq_sqrt hdR.le]

private theorem sign_square {z : ℤ} (h : z = 1 ∨ z = -1) : z * z = 1 := by
  rcases h with h | h <;> rw [h] <;> norm_num

theorem signed_unit {d : ℕ} (hd : 0 < d) {a : Fin d → ℤ}
    (ha : ∀ j, a j = 1 ∨ a j = -1) : ‖signed a‖ = 1 := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hi := signed_inner hd a a
  simp [fun j => sign_square (ha j), ne_of_gt hdR] at hi
  rcases hi with h | h
  · exact h
  · linarith [norm_nonneg (signed a)]

theorem signed_dist_sq {d : ℕ} (hd : 0 < d) {a b : Fin d → ℤ}
    (ha : ∀ j, a j = 1 ∨ a j = -1) (hb : ∀ j, b j = 1 ∨ b j = -1)
    (hD : ∑ j, a j * b j = -1) :
    ‖signed a - signed b‖ ^ 2 = 2 + 2 / (d : ℝ) := by
  rw [norm_sub_sq_real, signed_unit hd ha, signed_unit hd hb, signed_inner hd, hD]
  push_cast
  ring

noncomputable def direction {d : ℕ} (w : Vec d) : Vec d :=
  ‖w‖⁻¹ • w

theorem unit_direction {d : ℕ} {w : Vec d} (hw : w ≠ 0) :
    ‖direction w‖ = 1 := by
  simp [direction, norm_smul, norm_ne_zero_iff.2 hw]

theorem doubled_projection {d : ℕ} {w : Vec d} (hw : w ≠ 0) :
    ⟪direction w, (2 : ℝ) • w⟫_ℝ = 2 * ‖w‖ := by
  unfold direction
  rw [real_inner_smul_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
  field_simp [norm_ne_zero_iff.2 hw]

private theorem signed_direction_coord {d : ℕ} (a b : Fin d → ℤ) (j : Fin d) :
    (direction (signed a - signed b)).ofLp j =
      ‖signed a - signed b‖⁻¹ * (Real.sqrt (d : ℝ))⁻¹ * ((a j : ℝ) - (b j : ℝ)) := by
  change ‖signed a - signed b‖⁻¹ *
      ((Real.sqrt (d : ℝ))⁻¹ * (a j : ℝ) -
        (Real.sqrt (d : ℝ))⁻¹ * (b j : ℝ)) = _
  ring

theorem signed_support_coordinate_bound {d : ℕ} (hd : 0 < d) {a b : Fin d → ℤ}
    (ha : ∀ j, a j = 1 ∨ a j = -1) (hb : ∀ j, b j = 1 ∨ b j = -1)
    (hw : signed a - signed b ≠ 0) (j : Fin d) :
    Real.sqrt (d : ℝ) * |(direction (signed a - signed b)).ofLp j| ≤
      2 / ‖signed a - signed b‖ := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 hdR
  have hp : 0 < ‖signed a - signed b‖ := norm_pos_iff.2 hw
  have hdiff : |(a j : ℝ) - (b j : ℝ)| ≤ 2 := by
    rcases ha j with h | h <;> rcases hb j with k | k <;> rw [h, k] <;> norm_num
  calc
    _ = |(a j : ℝ) - (b j : ℝ)| / ‖signed a - signed b‖ := by
      rw [signed_direction_coord, abs_mul, abs_mul, abs_inv, abs_inv,
        abs_of_pos hp, abs_of_pos hs]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hdiff hp.le

/-- A finite-dimensional "L∞ times L1" bound stated without any geometric
support-function API. -/
theorem inner_abs_of_coordinate_bound {d : ℕ} {u x : Vec d} {c : ℝ}
    (hc : ∀ j, |u.ofLp j| ≤ c) :
    |⟪u, x⟫_ℝ| ≤ c * ∑ j : Fin d, |x.ofLp j| := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  calc
    _ ≤ ∑ j : Fin d, |x.ofLp j * u.ofLp j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left (hc j) (abs_nonneg (x.ofLp j))

/-- Every point of the inradius-one cross-polytope satisfies the support
bound in the separating direction, including for the opposite support
since the estimate is on the absolute inner product. -/
theorem signed_outer_support {d : ℕ} (hd : 0 < d) {a b : Fin d → ℤ}
    (ha : ∀ j, a j = 1 ∨ a j = -1) (hb : ∀ j, b j = 1 ∨ b j = -1)
    (hw : signed a - signed b ≠ 0) {x : Vec d}
    (hx : ∑ j : Fin d, |x.ofLp j| ≤ Real.sqrt (d : ℝ)) :
    |⟪direction (signed a - signed b), x⟫_ℝ| ≤ 2 / ‖signed a - signed b‖ := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 hdR
  have hp : 0 < ‖signed a - signed b‖ := norm_pos_iff.2 hw
  have hpos : 0 ≤ (2 / ‖signed a - signed b‖) / Real.sqrt (d : ℝ) := by positivity
  have hc (j : Fin d) : |(direction (signed a - signed b)).ofLp j| ≤
      (2 / ‖signed a - signed b‖) / Real.sqrt (d : ℝ) := by
    apply (le_div_iff₀ hs).2
    simpa [mul_comm] using signed_support_coordinate_bound hd ha hb hw j
  calc
    _ ≤ ((2 / ‖signed a - signed b‖) / Real.sqrt (d : ℝ)) *
        ∑ j : Fin d, |x.ofLp j| := inner_abs_of_coordinate_bound hc
    _ ≤ ((2 / ‖signed a - signed b‖) / Real.sqrt (d : ℝ)) *
        Real.sqrt (d : ℝ) := mul_le_mul_of_nonneg_left hx hpos
    _ = _ := div_mul_cancel₀ _ (ne_of_gt hs)

/-- Algebraic strict separation of the two outer copies. The displayed
4/‖w‖ is the sum of the two support upper bounds above. -/
theorem signed_outer_gap {d : ℕ} (hd : 0 < d) {a b : Fin d → ℤ}
    (ha : ∀ j, a j = 1 ∨ a j = -1) (hb : ∀ j, b j = 1 ∨ b j = -1)
    (hD : ∑ j : Fin d, a j * b j = -1) :
    4 / ‖signed a - signed b‖ <
      ⟪direction (signed a - signed b), (2 : ℝ) • (signed a - signed b)⟫_ℝ := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hsq := signed_dist_sq hd ha hb hD
  have hgt : 2 < ‖signed a - signed b‖ ^ 2 := by linarith [show 0 < (2 : ℝ) / d by positivity]
  have hw : signed a - signed b ≠ 0 := by
    intro he
    norm_num [he] at hgt
  rw [doubled_projection hw]
  apply (div_lt_iff₀ (norm_pos_iff.2 hw)).2
  nlinarith

/-- All points of the two outer translates lie strictly on opposite sides
of a separating level. Here x belongs to the copy at 2b and y to the one
at 2a. This is stronger than disjoint interiors for this outer pair. -/
theorem signed_outer_points_separated {d : ℕ} (hd : 0 < d) {a b : Fin d → ℤ}
    (ha : ∀ j, a j = 1 ∨ a j = -1) (hb : ∀ j, b j = 1 ∨ b j = -1)
    (hD : ∑ j : Fin d, a j * b j = -1) {x y : Vec d}
    (hx : ∑ j : Fin d, |x.ofLp j| ≤ Real.sqrt (d : ℝ))
    (hy : ∑ j : Fin d, |y.ofLp j| ≤ Real.sqrt (d : ℝ)) :
    ⟪direction (signed a - signed b), (2 : ℝ) • signed b + x⟫_ℝ <
      ⟪direction (signed a - signed b), (2 : ℝ) • signed a + y⟫_ℝ := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hsq := signed_dist_sq hd ha hb hD
  have hw : signed a - signed b ≠ 0 := by
    intro he
    norm_num [he] at hsq
    linarith [show 0 < (2 : ℝ) / d by positivity]
  have hgap := signed_outer_gap hd ha hb hD
  have hupper := (abs_le.mp (signed_outer_support hd ha hb hw hx)).2
  have hlower := (abs_le.mp (signed_outer_support hd ha hb hw hy)).1
  rw [smul_sub, inner_sub_right] at hgap
  rw [inner_add_right, inner_add_right]
  have hdbl : 4 / ‖signed a - signed b‖ = 2 / ‖signed a - signed b‖ +
      2 / ‖signed a - signed b‖ := by ring
  linarith

#print axioms raw_inner
#print axioms signed_inner
#print axioms signed_unit
#print axioms signed_dist_sq
#print axioms unit_direction
#print axioms doubled_projection
#print axioms signed_support_coordinate_bound
#print axioms inner_abs_of_coordinate_bound
#print axioms signed_outer_support
#print axioms signed_outer_gap
#print axioms signed_outer_points_separated

end P4HadamardGeometry
