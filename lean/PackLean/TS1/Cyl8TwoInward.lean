import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Algebraic local obstruction for two cylinders tangent at the origin. -/
namespace PackLean.TS1

/-- Nonopposite normals of equal length admit a direction strictly into
both tangent halfspaces. No coordinate-axis assumption is needed. -/
theorem cyl8_two_inward {x y z u v w : ℝ}
    (he : x^2+y^2+z^2 = u^2+v^2+w^2)
    (hne : x+u ≠ 0 ∨ y+v ≠ 0 ∨ z+w ≠ 0) :
    ∃ a b c : ℝ, x*a+y*b+z*c < 0 ∧ u*a+v*b+w*c < 0 := by
  have hp : 0 < (x+u)^2+(y+v)^2+(z+w)^2 := by
    rcases hne with hx | hy | hz
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)) (sq_nonneg _)
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos
        (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_pos_of_ne_zero hz)
  refine ⟨-(x+u),-(y+v),-(z+w),?_,?_⟩ <;> nlinarith only [hp,he]

/-- For any prescribed small radius, a ray whose linear term is strictly
inward stays on the inward side of a quadratic boundary for some step. -/
theorem cyl8_inward_quadratic {A B ε : ℝ} (hA : A < 0) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < ε ∧ A*t+B*t^2 < 0 := by
  let d := min ε (-A/(|B|+1))
  have hdiv : 0 < -A/(|B|+1) := div_pos (neg_pos.mpr hA) (by positivity)
  have hd : 0 < d := lt_min hε hdiv
  let t := d/2
  have ht : 0 < t := by positivity
  have hte : t < ε := (by dsimp [t]; linarith : t < d).trans_le (min_le_left _ _)
  have htt : t < -A/(|B|+1) := (by dsimp [t]; linarith : t < d).trans_le (min_le_right _ _)
  have htB := (lt_div_iff₀ (by positivity : 0 < |B|+1)).mp htt
  have hBt := mul_le_mul_of_nonneg_right (le_abs_self B) ht.le
  have hneg : A+B*t < 0 := by nlinarith only [htB,hBt,ht]
  exact ⟨t,ht,hte,by nlinarith only [mul_neg_of_pos_of_neg ht hneg]⟩

/-- Equality of the radial distance for a coordinate-axis cylinder forces
both transverse center coordinates to be nonzero. -/
theorem cyl8_radial_corner_nonzero {ρ x y : ℝ} (hρ : 0 < ρ)
    (hx : |x| ≤ ρ/√2) (hy : |y| ≤ ρ/√2) (he : x^2+y^2=ρ^2) :
    x ≠ 0 ∧ y ≠ 0 := by
  have ha : x^2 ≤ (ρ/√2)^2 :=
    sq_le_sq.mpr (by simpa only [abs_of_nonneg (by positivity : 0 ≤ ρ/√2)] using hx)
  have hb : y^2 ≤ (ρ/√2)^2 :=
    sq_le_sq.mpr (by simpa only [abs_of_nonneg (by positivity : 0 ≤ ρ/√2)] using hy)
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at ha hb
  constructor
  · intro h
    rw [h] at he
    nlinarith only [ha,hb,he,sq_pos_of_ne_zero hρ.ne']
  · intro h
    rw [h] at he
    nlinarith only [ha,hb,he,sq_pos_of_ne_zero hρ.ne']

theorem cyl8_coincident_axes {i j : Fin 3} {u v : Fin 3 → ℝ}
    (hu : ∀ k, u k = 0 ↔ k = i) (hv : ∀ k, v k = 0 ↔ k = j)
    (hopp : ∀ k, u k = -(v k)) : i = j := by
  apply (hv i).mp
  have h := (hu i).mpr rfl
  linarith [hopp i]

#print axioms cyl8_radial_corner_nonzero
#print axioms cyl8_coincident_axes
#print axioms cyl8_two_inward
#print axioms cyl8_inward_quadratic

end PackLean.TS1
