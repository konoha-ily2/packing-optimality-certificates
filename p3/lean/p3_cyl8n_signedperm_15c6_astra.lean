import p3_cyl8n_chart_15c4_astra

/-! Cube-preserving signed coordinate permutations and normalized axis
parameters, independent of the CAP/SIDE inequalities. -/

open Set P3Cyl8NSupport15c P3Cyl8NChart15c

namespace P3Cyl8NNormalize15c

noncomputable def cubeLinEquiv (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ)
    (hs : ∀ i, (s i)^2=1) : E3 ≃ₗ[ℝ] E3 where
  toFun v := WithLp.toLp 2 (fun i : Fin 3 => s i*v (σ i))
  invFun v := WithLp.toLp 2 (fun i : Fin 3 => s (σ.symm i)*v (σ.symm i))
  left_inv := by
    intro v
    ext i
    change s (σ.symm i)*(s (σ.symm i)*v (σ (σ.symm i)))=v i
    rw [Equiv.apply_symm_apply,←mul_assoc,←pow_two,hs,one_mul]
  right_inv := by
    intro v
    ext i
    change s i*(s (σ.symm (σ i))*v (σ.symm (σ i)))=v i
    rw [Equiv.symm_apply_apply,←mul_assoc,←pow_two,hs,one_mul]
  map_add' := by
    intro u v
    ext i
    change s i*(u (σ i)+v (σ i))=s i*u (σ i)+s i*v (σ i)
    ring
  map_smul' := by
    intro r v
    ext i
    change s i*(r*v (σ i))=r*(s i*v (σ i))
    ring

noncomputable def cubeIsometry (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ)
    (hs : ∀ i, (s i)^2=1) : E3 ≃ₗᵢ[ℝ] E3 where
  toLinearEquiv := cubeLinEquiv σ s hs
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    change (∑i : Fin 3, (s i*v (σ i))^2) = ∑i : Fin 3, (v i)^2
    simp only [mul_pow,hs,one_mul]
    exact Equiv.sum_comp σ (fun i : Fin 3 => (v i)^2)

theorem cubeIsometry_apply (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ)
    (hs : ∀ i, (s i)^2=1) (v : E3) (i : Fin 3) :
    cubeIsometry σ s hs v i=s i*v (σ i) := rfl

theorem cubeIsometry_abs (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ)
    (hs : ∀ i, (s i)^2=1) (v : E3) (i : Fin 3) :
    |cubeIsometry σ s hs v i|=|v (σ i)| := by
  have h : |s i|=1 :=
    (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa [sq_abs] using hs i)
  rw [cubeIsometry_apply,abs_mul,h,one_mul]

theorem cube_mem_iff (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → ℝ)
    (hs : ∀ i, (s i)^2=1) (v : E3) (R : ℝ) :
    (∀i, |cubeIsometry σ s hs v i| ≤ R) ↔ ∀i, |v i| ≤ R := by
  simp only [cubeIsometry_abs]
  constructor
  · intro h i
    simpa only [Equiv.apply_symm_apply] using h (σ.symm i)
  · intro h i
    exact h (σ i)

noncomputable def correctingSign (u : ℝ) : ℝ := if 0 ≤ u then 1 else -1

lemma correctingSign_sq (u : ℝ) : (correctingSign u)^2=1 := by
  unfold correctingSign
  split <;> norm_num

lemma correctingSign_mul (u : ℝ) : correctingSign u*u=|u| := by
  by_cases h : 0 ≤ u
  · simp [correctingSign,h,abs_of_nonneg h]
  · simp [correctingSign,h,abs_of_neg (lt_of_not_ge h)]

/-- For any axis there is a linear isometry of the cube taking its
coordinates to their descending absolute values. It acts simultaneously
on all points, not separately on each coordinate of each point. -/
theorem exists_sorted_cube_isometry (a : E3) :
    ∃ T : E3 ≃ₗᵢ[ℝ] E3,
      (∀ v : E3, ∀ R : ℝ, (∀i, |T v i| ≤ R) ↔ ∀i, |v i| ≤ R) ∧
      (∀i, 0 ≤ T a i) ∧ Antitone (fun i => T a i) ∧
      ((∀i, |a i|<1) → T a 0<1) := by
  let σ : Equiv.Perm (Fin 3) := Tuple.sortDesc (fun i : Fin 3 => |a i|)
  let s : Fin 3 → ℝ := fun i => correctingSign (a (σ i))
  have hs (i : Fin 3) : (s i)^2=1 := correctingSign_sq _
  let T := cubeIsometry σ s hs
  have hApp (i : Fin 3) : T a i=|a (σ i)| := correctingSign_mul _
  refine ⟨T,?_,?_,?_,?_⟩
  · exact cube_mem_iff σ s hs
  · intro i
    rw [hApp]
    exact abs_nonneg _
  · intro i j hij
    change T a j ≤ T a i
    rw [hApp,hApp]
    exact Tuple.antitone_sortDesc (fun i : Fin 3 => |a i|) hij
  · intro h
    rw [hApp]
    exact h _

/-- Reparametrizes a sorted nonnegative unit axis by x,p,e. At p=0 the
chosen unit e is arbitrary; the witness chooses its first coordinate. -/
theorem sorted_axis_parameters (a : E3) (ha : ‖a‖=1)
    (hpos : ∀ i, 0 ≤ a i) (hor : Antitone (fun i => a i)) :
    ∃ (x p : ℝ) (e : E2), a=axis x p e ∧ x=a 0 ∧ 0 ≤ p ∧ x ≤ 1 ∧ x^2+p^2=1 ∧
      ‖e‖=1 ∧ 0 ≤ e 1 ∧ e 1 ≤ e 0 ∧ p*e 0 ≤ x := by
  have hx : 0 ≤ a 0 := hpos 0
  have hy : 0 ≤ a 1 := hpos 1
  have hz : 0 ≤ a 2 := hpos 2
  have hxy : a 1≤a 0 := hor (by decide : (0:Fin 3)≤1)
  have hyz : a 2≤a 1 := hor (by decide : (1:Fin 3)≤2)
  have hsum : (a 0)^2+(a 1)^2+(a 2)^2=1 := by
    have h := congrArg (fun u : ℝ => u^2) ha
    simpa only [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,one_pow] using h
  have hxle : a 0≤1 := by
    by_contra! h
    have t := mul_pos (sub_pos.mpr h) (show 0 < a 0+1 by linarith)
    nlinarith only [t,hsum,sq_nonneg (a 1),sq_nonneg (a 2)]
  let p := Real.sqrt ((a 1)^2+(a 2)^2)
  have hp : 0 ≤ p := Real.sqrt_nonneg _
  have hpsq : p^2=(a 1)^2+(a 2)^2 := Real.sq_sqrt (by positivity)
  have hxpsq : (a 0)^2+p^2=1 := by linarith only [hsum,hpsq]
  rcases eq_or_lt_of_le hp with hp0|hpp
  · have hp0' : p=0 := hp0.symm
    have hy0 : a 1=0 := by
      have h : (a 1)^2=0 := by nlinarith only [hpsq,hp0',sq_nonneg (a 2),sq_nonneg (a 1)]
      by_contra hn
      nlinarith only [h,sq_pos_of_ne_zero hn]
    have hz0 : a 2=0 := by
      have h : (a 2)^2=0 := by nlinarith only [hpsq,hp0',sq_nonneg (a 2),sq_nonneg (a 1)]
      by_contra hn
      nlinarith only [h,sq_pos_of_ne_zero hn]
    let e : E2 := !₂[1,0]
    have he : ‖e‖=1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
      change (1:ℝ)^2+0^2=1^2
      norm_num
    refine ⟨a 0,p,e,?_,rfl,hp,hxle,hxpsq,he,?_,?_,?_⟩
    · ext i
      fin_cases i
      · rfl
      · change a 1 = p*1
        rw [hy0,hp0',zero_mul]
      · change a 2=p*0
        rw [hz0,mul_zero]
    · change (0:ℝ)≤0
      norm_num
    · change (0:ℝ)≤1
      norm_num
    · simpa only [hp0',zero_mul] using hx
  · let e : E2 := !₂[a 1/p,a 2/p]
    have e0 : e 0=a 1/p := rfl
    have e1 : e 1=a 2/p := rfl
    have hey : p*e 0=a 1 := by rw [e0,mul_div_cancel₀]; exact hpp.ne'
    have hez : p*e 1=a 2 := by rw [e1,mul_div_cancel₀]; exact hpp.ne'
    have he : ‖e‖=1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,e0,e1]
      rw [div_pow,div_pow,←add_div,←hpsq,div_self]
      · norm_num
      · exact pow_ne_zero 2 hpp.ne'
    refine ⟨a 0,p,e,?_,rfl,hp,hxle,hxpsq,he,?_,?_,?_⟩
    · ext i
      fin_cases i
      · rfl
      · exact hey.symm
      · exact hez.symm
    · rw [e1]
      exact div_nonneg hz hp
    · rw [e0,e1]
      exact div_le_div_of_nonneg_right hyz hp
    · rwa [hey]

#print axioms cube_mem_iff
#print axioms exists_sorted_cube_isometry
#print axioms sorted_axis_parameters

end P3Cyl8NNormalize15c

