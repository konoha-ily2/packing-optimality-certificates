import PackLean.NS5L.AntiVert
import PackLean.TS1.Cyl8Main
import PackLean.TS1.Cyl8EqualityClass
import PackLean.TS1.Cyl8Support
import PackLean.TS1.Cyl8AngleIndex

/-! The eightfold condition does not require imposing upright placement. -/
namespace PackLean.TS1
open Real PackLean.Formal PackLean.NS5L
open scoped Pointwise
noncomputable section

private theorem cyl8_wall_corner_coord {ρ L : ℝ} (hρ : 0 < ρ)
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

private theorem cyl8_local_radial_face {m : ℕ} (hm : 3 ≤ m) {L : ℝ} {y : E3}
    (hxy : y 0^2+y 1^2=inr m^2) (hz : |y 2|<L/2)
    (hnot : y ∉ interior (prism m L)) :
    ∃ j : Fin m, y 0=inr m*cos (2*π*(j:ℕ)/m) ∧
      y 1=inr m*sin (2*π*(j:ℕ)/m) := by
  have hb := (prism_cyl hm y hxy.le hz.le).1
  have hact : ∃ j : Fin m, cos (2*π*(j:ℕ)/m)*y 0+sin (2*π*(j:ℕ)/m)*y 1=inr m := by
    by_contra! h
    exact hnot (mem_interior_prism (fun j => lt_of_le_of_ne (hb j) (h j)) hz)
  obtain ⟨j,hj⟩ := hact
  let c := cos (2*π*(j:ℕ)/m)
  let s := sin (2*π*(j:ℕ)/m)
  have hunit : c^2+s^2=1 := cos_sq_add_sin_sq _
  have h₁ := congrArg (fun q : ℝ => inr m^2*q) hunit
  have h₂ := congrArg (fun q : ℝ => inr m*q) hj
  change inr m*(c*y 0+s*y 1)=inr m*inr m at h₂
  have h : (y 0-inr m*c)^2+(y 1-inr m*s)^2=0 := by
    nlinarith only [hxy,h₁,h₂]
  exact ⟨j,by nlinarith [sq_nonneg (y 1-inr m*s)],by nlinarith [sq_nonneg (y 0-inr m*c)]⟩

theorem cyl8_free_prism_dvd {m : ℕ} (hm : 3 ≤ m) {L : ℝ}
    (hL : (1+1/√2)*inr m < L)
    (hf : FitsRefl (prism m L) cube 2 (2*((1+1/√2)*inr m))) : 8 ∣ m := by
  let ρ := inr m
  let H := (1+1/√2)*ρ
  have hρ : 0<ρ := inr_pos hm
  have hH : 0<H := by positivity
  have hLp : 0<L := hH.trans hL
  obtain ⟨f,_,hfit,hdis⟩ := hf
  let g := f 0
  let h := f 1
  have hg : g '' prism m L ⊆ (2*H) • cube := hfit 0
  have hh : h '' prism m L ⊆ (2*H) • cube := hfit 1
  have hdis' : Disjoint (interior (g '' prism m L)) (interior (h '' prism m L)) :=
    hdis 0 1 (by decide)
  obtain ⟨rg,_,_⟩ := cyl8_pair_normals hρ hL (convex_prism m L) (prism_cyl hm) g h hg hh hdis'
  obtain ⟨ag,_⟩ := cyl8_two_axes hρ hL (convex_prism m L) (prism_cyl hm) g h hg hh hdis'
  let a := fun i => rotMat g i 2
  let c := fun i => g 0 i
  let y := g.symm 0
  have hnot : y ∉ interior (prism m L) := by
    intro hi
    have hi' := zero_mem_interior_image g hi
    have hz := (cyl8_origin_or_interior hρ hL (prism_cyl hm) h hh).1
    have hc := cyl8_origin_closure_interior hρ hLp (convex_prism m L) (prism_cyl hm) h hz
    obtain ⟨p,hp,hq⟩ := mem_closure_iff.mp hc _ isOpen_interior hi'
    exact (Set.disjoint_left.mp hdis') hp hq
  obtain ⟨ec,er⟩ := cyl8_inverse_origin_measure g
  have hcap := (cyl8_motion_endpoint_rigid hρ hL (prism_cyl hm) g hg).1
  dsimp only at hcap ec er rg
  have hxy : y 0^2+y 1^2=ρ^2 := by rw [← er,rg]
  have hyz : |y 2|<L/2 := by rwa [ec,abs_neg] at hcap
  obtain ⟨j,j₀,j₁⟩ := cyl8_local_radial_face hm hxy hyz hnot
  have hb (i : Fin 3) : |c i|+cyl8Width ρ L (a i) ≤ H := by
    exact (cyl8_free_box hLp.le (by positivity) (prism_cyl hm) g hg i).trans (le_of_eq (by ring))
  obtain ⟨i,hi,hic⟩ := cyl8_wall_corner_coord hρ a c (rotMat_col_sq g 2) ag rg hb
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

/-- Equality at the first plateau side for two regular prisms with free motions. -/
theorem cyl8_free_prism_iff {m : ℕ} (hm : 3 ≤ m) {L : ℝ}
    (hL : (1+1/√2)*inr m < L) (hu : L ≤ 2*((1+1/√2)*inr m)) :
    FitsRefl (prism m L) cube 2 (2*((1+1/√2)*inr m)) ↔ 8 ∣ m := by
  constructor
  · exact cyl8_free_prism_dvd hm hL
  · rintro ⟨j,rfl⟩
    have hj : 0 < j := by omega
    exact (cyl8_columns (inr_pos hm) hu (fun _ => cyl8_prism_box hj)
      (fun _ => cyl8_prism_diag hj)).fitsRefl

#print axioms cyl8_free_prism_iff
#print axioms cyl8_free_prism_dvd
end
end PackLean.TS1
