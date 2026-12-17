import p4_simplex_walls_1217_astra
import p4_crosspoly_body_1217_astra

namespace P4EdgeUnits
open scoped InnerProductSpace
open P4SimplexWalls
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem simplex_edge_sq {d : ℕ} (hd : 0 < d) {v : Fin (d+1) → Vec d}
    (hv : Gram d v) {i j : Fin (d+1)} (hij : i ≠ j) (a : ℝ) :
    dist (((d:ℝ)*a) • v i) (((d:ℝ)*a) • v j)^2 = 2*(d:ℝ)*(d+1)*a^2 := by
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hi := hv.1 i
  have hj := hv.1 j
  rw [real_inner_self_eq_norm_sq] at hi hj
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    norm_sub_sq_real, hi, hj, hv.2 i j hij]
  field_simp; ring

theorem crosspoly_edge_sq {d : ℕ} {i j : Fin d} (hij : i ≠ j) (r : ℝ) :
    dist (r • P4CrosspolyBody.axis i (Real.sqrt (d:ℝ)))
      (r • P4CrosspolyBody.axis j (Real.sqrt (d:ℝ)))^2 = 2*(d:ℝ)*r^2 := by
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_sq_real]
  unfold P4CrosspolyBody.axis
  rw [EuclideanSpace.inner_single_right]
  simp [EuclideanSpace.single, Ne.symm hij, Real.sq_sqrt]; ring

theorem edge_ratio {d : ℕ} (hd : 0 < d) {v : Fin (d+1) → Vec d} (hv : Gram d v)
    {i j : Fin (d+1)} (hij : i ≠ j) {k l : Fin d} (hkl : k ≠ l) {a r : ℝ}
    (ha : 0 ≤ a) (hr : 0 < r) :
    dist (((d:ℝ)*a) • v i) (((d:ℝ)*a) • v j) /
      dist (r • P4CrosspolyBody.axis k (Real.sqrt (d:ℝ)))
        (r • P4CrosspolyBody.axis l (Real.sqrt (d:ℝ))) =
    Real.sqrt ((d:ℝ)+1)*(a/r) := by
  let A := dist (((d:ℝ)*a) • v i) (((d:ℝ)*a) • v j)
  let B := dist (r • P4CrosspolyBody.axis k (Real.sqrt (d:ℝ)))
        (r • P4CrosspolyBody.axis l (Real.sqrt (d:ℝ)))
  have hA : A^2 = 2*(d:ℝ)*(d+1)*a^2 := simplex_edge_sq hd hv hij a
  have hB : B^2 = 2*(d:ℝ)*r^2 := crosspoly_edge_sq hkl r
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hBp : 0 < B := by
    by_contra! hn
    have hzero : B = 0 := le_antisymm hn dist_nonneg
    have hp : 0 < 2*(d:ℝ)*r^2 := by positivity
    rw [hzero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hB
    linarith
  change A/B = _
  apply (div_eq_iff (ne_of_gt hBp)).2
  apply (sq_eq_sq₀ (show 0 ≤ A from dist_nonneg) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (d:ℝ)+1), hB, hA]
  field_simp

#print axioms P4EdgeUnits.edge_ratio
end P4EdgeUnits



