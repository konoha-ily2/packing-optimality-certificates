import PackLean.TS1.Cyl8FreeRay
import PackLean.TS1.Cyl8TwoInward

/-! The contact normal of an axis-parallel cylinder at the equality side
has precisely one zero coordinate: its own axis direction. -/
namespace PackLean.TS1
open Real
noncomputable section

theorem cyl8_contact_support {ρ L : ℝ} (hρ : 0 < ρ) (a c : Fin 3 → ℝ)
    (ha : a 0^2+a 1^2+a 2^2=1) (haxis : cyl8IsAxis a)
    (hr : cyl8Radial a c=ρ)
    (hbox : ∀ i, |c i|+cyl8Width ρ L (a i) ≤ (1+1/√2)*ρ) :
    ∃ i : Fin 3, (∀ j ≠ i, a j=0) ∧ (∀ j, cyl8Project a c j=0 ↔ j=i) := by
  have hbound (i : Fin 3) (hi : a i=0) : |c i| ≤ ρ/√2 := by
    have h := hbox i
    rw [hi] at h
    simp [cyl8Width] at h
    have e : (1+(√(2:ℝ))⁻¹)*ρ=ρ+ρ/√2 := by rw [← one_div]; ring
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
    have ⟨n1,n2⟩ := cyl8_radial_corner_nonzero hρ (hbound 1 a1) (hbound 2 a2)
      (by nlinarith only [he] : c 1^2+c 2^2=ρ^2)
    refine ⟨0,?_,?_⟩
    · intro l hl
      fin_cases l
      · exact (hl rfl).elim
      · exact a1
      · exact a2
    · intro l
      fin_cases l
      · change cyl8Project a c 0=0 ↔ (0:Fin 3)=0
        simp [q0]
      · change cyl8Project a c 1=0 ↔ (1:Fin 3)=0
        simp [q1,n1]
      · change cyl8Project a c 2=0 ↔ (2:Fin 3)=0
        simp [q2,n2]
  · have hu : a 1^2=1 := by simpa [a0,a2] using ha
    have q1 : cyl8Project a c 1=0 := by
      simp only [cyl8Project,cyl8Axial,a0,a2,zero_mul,add_zero,zero_add]
      linear_combination -(c 1)*hu
    have q0 : cyl8Project a c 0=c 0 := by simp [cyl8Project,a0]
    have q2 : cyl8Project a c 2=c 2 := by simp [cyl8Project,a2]
    rw [q1,q0,q2] at he
    have ⟨n0,n2⟩ := cyl8_radial_corner_nonzero hρ (hbound 0 a0) (hbound 2 a2)
      (by nlinarith only [he] : c 0^2+c 2^2=ρ^2)
    refine ⟨1,?_,?_⟩
    · intro l hl
      fin_cases l
      · exact a0
      · exact (hl rfl).elim
      · exact a2
    · intro l
      fin_cases l
      · change cyl8Project a c 0=0 ↔ (0:Fin 3)=1
        simp [q0,n0]
      · change cyl8Project a c 1=0 ↔ (1:Fin 3)=1
        simp [q1]
      · change cyl8Project a c 2=0 ↔ (2:Fin 3)=1
        simp [q2,n2]
  · have hu : a 2^2=1 := by simpa [a0,a1] using ha
    have q2 : cyl8Project a c 2=0 := by
      simp only [cyl8Project,cyl8Axial,a0,a1,zero_mul,add_zero,zero_add]
      linear_combination -(c 2)*hu
    have q0 : cyl8Project a c 0=c 0 := by simp [cyl8Project,a0]
    have q1 : cyl8Project a c 1=c 1 := by simp [cyl8Project,a1]
    rw [q2,q0,q1] at he
    have ⟨n0,n1⟩ := cyl8_radial_corner_nonzero hρ (hbound 0 a0) (hbound 1 a1)
      (by nlinarith only [he] : c 0^2+c 1^2=ρ^2)
    refine ⟨2,?_,?_⟩
    · intro l hl
      fin_cases l
      · exact a0
      · exact a1
      · exact (hl rfl).elim
    · intro l
      fin_cases l
      · change cyl8Project a c 0=0 ↔ (0:Fin 3)=2
        simp [q0,n0]
      · change cyl8Project a c 1=0 ↔ (1:Fin 3)=2
        simp [q1,n1]
      · change cyl8Project a c 2=0 ↔ (2:Fin 3)=2
        simp [q2]

#print axioms cyl8_contact_support
end
end PackLean.TS1
