import PackLean.TS1.Cyl8UprightContact
import PackLean.TS1.Cyl8AngleIndex

/-! CYL8 Proposition C (necessity): two upright regular prisms of height
greater than κρ fit at the CYL8 bound only when the side count is divisible by eight. -/
namespace PackLean.TS1

open Real PackLean.Formal PackLean.NS5L
open scoped Pointwise

noncomputable section

/-- Explicit inverse yaw/translation, identifying the upright parametrization
with the pre-existing regular prism definition in local coordinates. -/
theorem cyl8_upright_iff_local {m : ℕ} {L θ x y z : ℝ} {p : E3} :
    p ∈ cyl8Upright m L θ x y z ↔
      (WithLp.toLp 2 ![cos θ*(p 0-x)+sin θ*(p 1-y),
        -sin θ*(p 0-x)+cos θ*(p 1-y),p 2-z] : E3) ∈ prism m L := by
  let q : E3 := WithLp.toLp 2 ![cos θ*(p 0-x)+sin θ*(p 1-y),
        -sin θ*(p 0-x)+cos θ*(p 1-y),p 2-z]
  change p ∈ cyl8Upright m L θ x y z ↔ q ∈ prism m L
  have he (i : Fin m) : cos (cyl8Angle m θ i)*(p 0-x)+sin (cyl8Angle m θ i)*(p 1-y) =
      cos (2*π*(i : ℕ)/m)*q 0 + sin (2*π*(i : ℕ)/m)*q 1 := by
    change (cos (θ+2*π*(i : ℕ)/m))*(p 0-x)+
      (sin (θ+2*π*(i : ℕ)/m))*(p 1-y) = _
    rw [cos_add,sin_add]
    change _ = cos (2*π*(i : ℕ)/m)*(cos θ*(p 0-x)+sin θ*(p 1-y)) +
      sin (2*π*(i : ℕ)/m)*(-sin θ*(p 0-x)+cos θ*(p 1-y))
    ring
  constructor
  · intro h
    refine ⟨fun i => ?_,h.2⟩
    rw [← he]
    exact h.1 i
  · intro h
    refine ⟨fun i => ?_,h.2⟩
    rw [he]
    exact h.1 i

private theorem cyl8_upright_wall_diag_dvd {m : ℕ} (hm : 3 ≤ m) {L θ x y z w : ℝ}
    (hx : x = inr m/√2 ∨ x = -(inr m/√2))
    (hy : y = inr m/√2 ∨ y = -(inr m/√2))
    (hz : |w-z| < L/2)
    (hbox : cyl8Upright m L θ x y z ⊆ (2*((1+1/√2)*inr m)) • cube)
    (hnot : (WithLp.toLp 2 ![0,0,w] : E3) ∉ interior (cyl8Upright m L θ x y z)) :
    8 ∣ m := by
  have hx2 : x^2 = (inr m/√2)^2 := by rcases hx with h | h <;> rw [h] <;> ring
  have hy2 : y^2 = (inr m/√2)^2 := by rcases hy with h | h <;> rw [h] <;> ring
  obtain ⟨j,hj⟩ := cyl8_diagonal_face hm hx2 hy2 hz hnot
  have hsign : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ x = σ*(inr m/√2) := by
    rcases hx with h | h
    · exact ⟨1,Or.inl rfl,by simpa using h⟩
    · exact ⟨-1,Or.inr rfl,by simpa using h⟩
  obtain ⟨σ,hσ,hx⟩ := hsign
  obtain ⟨i,hi₁,hi₂⟩ := cyl8_wall_face hm hσ hx hz hbox
  have hσ2 : σ^2 = 1 := by rcases hσ with hσ | hσ <;> rw [hσ] <;> norm_num
  apply cyl8_dvd_of_face_angles (by omega : 0 < m) θ i j
  change cos (cyl8Angle m θ i-cyl8Angle m θ j)^2 = 1/2
  rw [cos_sub,hi₁,hi₂,zero_mul,add_zero,mul_pow,hσ2,one_mul,hj]

theorem cyl8_upright_two_dvd {m : ℕ} (hm : 3 ≤ m)
    {L θ φ x y z X Y Z : ℝ} (hL : (1+1/√2)*inr m < L)
    (ha : cyl8Upright m L θ x y z ⊆ (2*((1+1/√2)*inr m)) • cube)
    (hb : cyl8Upright m L φ X Y Z ⊆ (2*((1+1/√2)*inr m)) • cube)
    (hd : Disjoint (interior (cyl8Upright m L θ x y z))
      (interior (cyl8Upright m L φ X Y Z))) : 8 ∣ m := by
  obtain ⟨w,⟨hw,hW⟩,hx,hy⟩ := cyl8_upright_corner_of_pack hm hL ha hb hd
  let p : E3 := WithLp.toLp 2 ![0,0,w]
  by_cases h : p ∈ interior (cyl8Upright m L θ x y z)
  · have hnot : p ∉ interior (cyl8Upright m L φ X Y Z) := fun h' => Set.disjoint_left.mp hd h h'
    exact cyl8_upright_wall_diag_dvd hm
      (hx.elim (fun a => Or.inr a.2) (fun a => Or.inl a.2))
      (hy.elim (fun a => Or.inr a.2) (fun a => Or.inl a.2)) hW hb hnot
  · exact cyl8_upright_wall_diag_dvd hm
      (hx.elim (fun a => Or.inl a.1) (fun a => Or.inr a.1))
      (hy.elim (fun a => Or.inl a.1) (fun a => Or.inr a.1)) hw ha h

#print axioms cyl8_upright_iff_local
#print axioms cyl8_upright_two_dvd

end
end PackLean.TS1
