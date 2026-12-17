import PackLean.TS1.Cyl8Main

/-! Proper one-copy witnesses for the full-height circular-cylinder formula.
The lower bound is independent of this file. -/

namespace PackLean.TS1

open Real PackLean.Formal PackLean.NS5L
open scoped Matrix Pointwise

noncomputable section

theorem cyl8_cylinder_fits_one_upright {ρ L : ℝ} (hρ : 0 < ρ) :
    Fits (cyl8Cylinder ρ L) cube 1 (max (2*ρ) L) := by
  let g : Motion := AffineIsometryEquiv.refl ℝ E3
  have hs : 0 < max (2*ρ) L := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨fun _ => g, fun _ => isProper_refl, fun _ => ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    have ⟨h0, h1, h2⟩ := cyl8_cyl_box hρ.le hp
    change p ∈ (max (2*ρ) L) • cube
    apply mem_smul_cube hs
    intro i
    fin_cases i
    · exact h0.trans (by linarith [le_max_left (2*ρ) L])
    · exact h1.trans (by linarith [le_max_left (2*ρ) L])
    · exact h2.trans (by linarith [le_max_right (2*ρ) L])
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij

private def uA : ℝ := √(1/2)
private def uC : ℝ := √(1/3)

private theorem uA_sq : uA^2 = 1/2 := by
  unfold uA
  rw [Real.sq_sqrt (by norm_num)]

private theorem uC_sq : uC^2 = 1/3 := by
  unfold uC
  rw [Real.sq_sqrt (by norm_num)]

private theorem uC_nonneg : 0 ≤ uC := Real.sqrt_nonneg _

private theorem uC_div : uC = 1/√3 := by
  unfold uC
  rw [Real.sqrt_div (by norm_num : 0 ≤ (1 : ℝ)), Real.sqrt_one]

/-- An explicit oriented orthonormal frame whose third column is
the unit space diagonal. The second column is the cross product
of the third and first columns. -/
def cyl8OneDiagonalRot : Matrix (Fin 3) (Fin 3) ℝ :=
  !![uA, uA*uC, uC; -uA, uA*uC, uC; 0, -2*(uA*uC), uC]

private theorem uAC_sq : uA^2*uC^2 = 1/6 := by
  rw [uA_sq, uC_sq]
  norm_num

theorem cyl8OneDiagonalRot_SO :
    cyl8OneDiagonalRot ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cyl8OneDiagonalRot, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith only [uA_sq, uC_sq, uAC_sq]
  · rw [Matrix.det_fin_three]
    simp [cyl8OneDiagonalRot]
    nlinarith only [uAC_sq]

theorem cyl8OneDiagonalRot_axis (i : Fin 3) : cyl8OneDiagonalRot i 2 = uC := by
  fin_cases i <;> rfl

theorem cyl8OneDiagonalRot_row_sq (i : Fin 3) :
    cyl8OneDiagonalRot i 0 ^ 2 + cyl8OneDiagonalRot i 1 ^ 2 = 2/3 := by
  fin_cases i <;> simp [cyl8OneDiagonalRot] <;> nlinarith only [uA_sq, uAC_sq]

private theorem disc_proj {x y a b ρ : ℝ} (hρ : 0 ≤ ρ)
    (hxy : x^2+y^2 ≤ ρ^2) (hab : a^2+b^2 = 2/3) :
    |a*x+b*y| ≤ ρ*√(2/3) := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2/3)]
  calc
    (a*x+b*y)^2 ≤ (a^2+b^2)*(x^2+y^2) := by nlinarith only [sq_nonneg (a*y-b*x)]
    _ ≤ _ := by
      rw [hab, mul_comm (ρ^2)]
      exact mul_le_mul_of_nonneg_left hxy (by norm_num)

theorem cyl8_cylinder_fits_one_diagonal {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 ≤ L) :
    Fits (cyl8Cylinder ρ L) cube 1 (2*ρ*√(2/3)+L/√3) := by
  let g := UpperG.place cyl8OneDiagonalRot (UpperG.orth_of_SO cyl8OneDiagonalRot_SO) 0
  have hs : 0 < 2*ρ*√(2/3)+L/√3 := by positivity
  refine ⟨fun _ => g, fun _ => UpperG.place_proper cyl8OneDiagonalRot_SO 0, fun _ => ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    have ⟨hxy,hz⟩ := hp
    apply mem_smul_cube hs
    intro i
    have hg : g p i =
        cyl8OneDiagonalRot i 0*p 0+cyl8OneDiagonalRot i 1*p 1+uC*p 2 := by
      dsimp only [g]
      rw [UpperG.place_apply, add_zero, PolyLP.mv_apply, Fin.sum_univ_three,
        cyl8OneDiagonalRot_axis]
    rw [hg]
    calc
      _ ≤ |cyl8OneDiagonalRot i 0*p 0+cyl8OneDiagonalRot i 1*p 1| + |uC*p 2| := abs_add_le _ _
      _ ≤ ρ*√(2/3)+uC*(L/2) := by
        rw [abs_mul, abs_of_nonneg uC_nonneg]
        exact add_le_add (disc_proj hρ.le hxy (cyl8OneDiagonalRot_row_sq i))
          (mul_le_mul_of_nonneg_left hz uC_nonneg)
      _ = _ := by rw [uC_div]; ring
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij

theorem cyl8_cylinder_fits_one_min {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 ≤ L) :
    Fits (cyl8Cylinder ρ L) cube 1 (min (max (2*ρ) L) (2*ρ*√(2/3)+L/√3)) := by
  rcases le_total (max (2*ρ) L) (2*ρ*√(2/3)+L/√3) with h | h
  · rw [min_eq_left h]
    exact cyl8_cylinder_fits_one_upright hρ
  · rw [min_eq_right h]
    exact cyl8_cylinder_fits_one_diagonal hρ hL

#print axioms cyl8OneDiagonalRot_SO
#print axioms cyl8_cylinder_fits_one_upright
#print axioms cyl8_cylinder_fits_one_diagonal
#print axioms cyl8_cylinder_fits_one_min

end
end PackLean.TS1
