import PackLean.TS1.Cyl8CapContact
import PackLean.TS1.Cyl8CriticalClosed
import PackLean.TS1.Cyl8FreePolygon

namespace PackLean.TS1
open Real PackLean.Formal PackLean.NS5L
open scoped Pointwise
noncomputable section

private theorem cyl8_critical_wall_corner_coord {ρ L : ℝ} (hρ : 0 < ρ)
    (a c : Fin 3 → ℝ) (ha : a 0^2+a 1^2+a 2^2=1)
    (haxis : cyl8IsAxis a) (hr : cyl8Radial a c=ρ)
    (hbox : ∀ i, |c i|+cyl8Width ρ L (a i) ≤ (1+1/√2)*ρ) :
    ∃ i : Fin 3, a i=0 ∧ |c i|=ρ/√2 := by
  let t := ρ/√2
  have ht : 0 ≤ t := by positivity
  have ht₂ : 2*t^2=ρ^2 := by
    dsimp only [t]
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    ring
  have hbound (i : Fin 3) (hi : a i=0) : |c i| ≤ t := by
    have h := hbox i
    rw [hi] at h
    simp [cyl8Width] at h
    have e : (1+(√(2:ℝ))⁻¹)*ρ=ρ+t := by rw [← one_div]; dsimp [t]; ring
    rw [e] at h
    linarith
  have he := cyl8_project_sq a c
  rw [hr] at he
  rcases haxis with ⟨a1,a2⟩ | ⟨a0,a2⟩ | ⟨a0,a1⟩
  · have hu : a 0^2=1 := by simpa [a1,a2] using ha
    have q0 : cyl8Project a c 0=0 := by
      simp only [cyl8Project,cyl8Axial,a1,a2,zero_mul,add_zero,zero_add]
      linear_combination -(c 0)*hu
    have q1 : cyl8Project a c 1=c 1 := by simp [cyl8Project,a1]
    have q2 : cyl8Project a c 2=c 2 := by simp [cyl8Project,a2]
    rw [q0,q1,q2] at he
    have hj : c 2^2 ≤ t^2 := sq_le_sq.mpr (by simpa only [abs_of_nonneg ht] using hbound 2 a2)
    have hi : t^2 ≤ c 1^2 := by nlinarith only [he,ht₂,hj]
    have hi' : t ≤ |c 1| := by
      simpa only [abs_of_nonneg ht] using sq_le_sq.mp hi
    exact ⟨1,a1,le_antisymm (hbound 1 a1) hi'⟩
  · have hu : a 1^2=1 := by simpa [a0,a2] using ha
    have q1 : cyl8Project a c 1=0 := by
      simp only [cyl8Project,cyl8Axial,a0,a2,zero_mul,add_zero,zero_add]
      linear_combination -(c 1)*hu
    have q0 : cyl8Project a c 0=c 0 := by simp [cyl8Project,a0]
    have q2 : cyl8Project a c 2=c 2 := by simp [cyl8Project,a2]
    rw [q1,q0,q2] at he
    have hj : c 2^2 ≤ t^2 := sq_le_sq.mpr (by simpa only [abs_of_nonneg ht] using hbound 2 a2)
    have hi : t^2 ≤ c 0^2 := by nlinarith only [he,ht₂,hj]
    have hi' : t ≤ |c 0| := by
      simpa only [abs_of_nonneg ht] using sq_le_sq.mp hi
    exact ⟨0,a0,le_antisymm (hbound 0 a0) hi'⟩
  · have hu : a 2^2=1 := by simpa [a0,a1] using ha
    have q2 : cyl8Project a c 2=0 := by
      simp only [cyl8Project,cyl8Axial,a0,a1,zero_mul,add_zero,zero_add]
      linear_combination -(c 2)*hu
    have q0 : cyl8Project a c 0=c 0 := by simp [cyl8Project,a0]
    have q1 : cyl8Project a c 1=c 1 := by simp [cyl8Project,a1]
    rw [q2,q0,q1] at he
    have hj : c 1^2 ≤ t^2 := sq_le_sq.mpr (by simpa only [abs_of_nonneg ht] using hbound 1 a1)
    have hi : t^2 ≤ c 0^2 := by nlinarith only [he,ht₂,hj]
    have hi' : t ≤ |c 0| := by
      simpa only [abs_of_nonneg ht] using sq_le_sq.mp hi
    exact ⟨0,a0,le_antisymm (hbound 0 a0) hi'⟩

/-- A regular prism touching the cube centre simultaneously on a cap and a side
at the critical height must have eightfold divisibility. No evenness assumption. -/
theorem cyl8_critical_rim_dvd {m : ℕ} (hm : 3 ≤ m)
    (g : Motion)
    (hg : g '' prism m ((1+1/√2)*inr m) ⊆ (2*((1+1/√2)*inr m)) • cube)
    (hcap : |g.symm 0 2| = ((1+1/√2)*inr m)/2)
    (hside : ∃ j : Fin m, cos (2*π*(j:ℕ)/m)*(g.symm 0) 0 +
        sin (2*π*(j:ℕ)/m)*(g.symm 0) 1 = inr m) : 8 ∣ m := by
  let ρ := inr m
  let H := (1+1/√2)*ρ
  let L := H
  have hρ : 0 < ρ := inr_pos hm
  have hH : 0 < H := by positivity
  have hLp : 0 < L := hH
  let a := fun i => rotMat g i 2
  let c := fun i => g 0 i
  let y := g.symm 0
  have ag : cyl8IsAxis a := cyl8_motion_critical_cap_axis hρ (prism_cyl hm) g hg hcap
  have hxy : y 0^2+y 1^2 ≤ ρ^2 := (cyl8_critical_local hρ le_rfl (prism_cyl hm) g hg).1
  obtain ⟨j,hj⟩ := hside
  let U := cos (2*π*(j:ℕ)/m)
  let V := sin (2*π*(j:ℕ)/m)
  have hUV : U^2+V^2=1 := cos_sq_add_sin_sq _
  change U*y 0+V*y 1=ρ at hj
  have h1 := congrArg (fun q : ℝ => ρ^2*q) hUV
  have h2 := congrArg (fun q : ℝ => ρ*q) hj
  have hn : (y 0-ρ*U)^2+(y 1-ρ*V)^2≤0 := by nlinarith only [hxy,h1,h2]
  have j₀ : y 0=ρ*U := by nlinarith [sq_nonneg (y 1-ρ*V)]
  have j₁ : y 1=ρ*V := by nlinarith [sq_nonneg (y 0-ρ*U)]
  have hxy' : y 0^2+y 1^2=ρ^2 := by
    rw [j₀,j₁,mul_pow,mul_pow,← mul_add,hUV,mul_one]
  have er := (cyl8_inverse_origin_measure g).2
  change cyl8Radial a c ^ 2 = y 0^2+y 1^2 at er
  have rg : cyl8Radial a c = ρ := by
    rw [hxy'] at er
    have h0 : 0 ≤ cyl8Radial a c := Real.sqrt_nonneg _
    nlinarith only [er,h0,hρ]

  have hb (i : Fin 3) : |c i|+cyl8Width ρ L (a i) ≤ H := by
    exact (cyl8_free_box hLp.le (by positivity) (prism_cyl hm) g hg i).trans (le_of_eq (by ring))
  obtain ⟨i,hi,hic⟩ := cyl8_critical_wall_corner_coord hρ a c (rotMat_col_sq g 2) ag rg hb
  change rotMat g i 2 = 0 at hi
  have hsign : ∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧ c i=σ*(ρ/√2) := by
    rcases le_total 0 (c i) with h | h
    · rw [abs_of_nonneg h] at hic
      exact ⟨1,Or.inl rfl,by simpa using hic⟩
    · rw [abs_of_nonpos h] at hic
      exact ⟨-1,Or.inr rfl,by linarith⟩
  obtain ⟨σ,hσ,hci⟩ := hsign
  let A := σ*rotMat g i 0
  let B := σ*rotMat g i 1
  have hσ₂ : σ^2=1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hunit : A^2+B^2=1 := by
    have z := rotMat_row_sq g i
    change rotMat g i 2=0 at hi
    rw [hi] at z
    dsimp only [A,B]
    rw [mul_pow,mul_pow,hσ₂,one_mul,one_mul]
    linarith
  have hsupport : ∀ p ∈ prism m L, A*p 0+B*p 1≤ρ := by
    intro p hp
    have q := abs_le_of_mem_smul_cube (by positivity : 0≤2*H) (hg ⟨p,hp,rfl⟩) i
    rw [motion_apply_coord,Fin.sum_univ_three,hi,zero_mul,add_zero,abs_le] at q
    change _ ≤ ρ
    dsimp only [A,B]
    have e : H=ρ+ρ/√2 := by dsimp [H]; ring
    rcases hσ with eσ | eσ
    · rw [eσ] at hci ⊢
      change g 0 i = 1*(ρ/√2) at hci
      nlinarith only [q.2,e,hci]
    · rw [eσ] at hci ⊢
      change g 0 i = -1*(ρ/√2) at hci
      nlinarith only [q.1,e,hci]
  obtain ⟨k,k₀,k₁⟩ := cyl8_support_direction hm hLp hunit hsupport
  have ey : g y=0 := by simp [y]
  have ep := congrArg (fun p : E3 => p i) ey
  change g y i=0 at ep
  rw [motion_apply_coord,Fin.sum_univ_three,hi,zero_mul,add_zero] at ep
  have hdot : ρ * cos ((2*π*(k:ℕ)/m)-(2*π*(j:ℕ)/m)) = -(ρ/√2) := by
    rw [cos_sub,k₀,k₁]
    change y 0=ρ*cos (2*π*(j:ℕ)/m) at j₀
    change y 1=ρ*sin (2*π*(j:ℕ)/m) at j₁
    change g 0 i=σ*(ρ/√2) at hci
    dsimp only [A,B]
    linear_combination σ*ep+ (σ*rotMat g i 0)*(-j₀) +
      (σ*rotMat g i 1)*(-j₁) -σ*hci - (ρ/√2)*hσ₂
  have hcos : cos ((2*π*(k:ℕ)/m)-(2*π*(j:ℕ)/m)) = -(1/√2) := by
    apply (mul_left_cancel₀ hρ.ne')
    rw [hdot]
    ring
  apply cyl8_dvd_of_face_angles (m := m) (by omega) 0 k j
  simp only [zero_add]
  rw [hcos,neg_sq,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),one_pow]

#print axioms cyl8_critical_rim_dvd

end
end PackLean.TS1
