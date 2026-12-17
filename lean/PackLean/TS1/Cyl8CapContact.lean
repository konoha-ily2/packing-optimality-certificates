import PackLean.TS1.Cyl8CapEquality
import PackLean.TS1.Cyl8FreePair

namespace PackLean.TS1

open Real PackLean.Formal PackLean.NS5L
open scoped Pointwise

noncomputable section

/-- Contact with a cap in the critical cube forces a coordinate axis. -/
theorem cyl8_cap_contact_axis_box {ρ : ℝ} (hρ : 0 < ρ) (a c : Fin 3 → ℝ)
    (ha : a 0^2+a 1^2+a 2^2=1)
    (hbox : ∀ i, |c i| + cyl8Width ρ ((1+1/√2)*ρ) (a i) ≤ (1+1/√2)*ρ)
    (hcontact : |cyl8Axial a c| = ((1+1/√2)*ρ)/2) : cyl8IsAxis a := by
  let H := (1+1/√2)*ρ
  let U := |a 0| + |a 1| + |a 2|
  let T := |a 0| * √(1-a 0^2) + |a 1| * √(1-a 1^2) + |a 2| * √(1-a 2^2)
  have h := cyl8_dot_box (H := H) a a c hbox
  change |cyl8Axial a c| ≤ _ at h
  rw [hcontact] at h
  have e : |a 0|^2 + |a 1|^2 + |a 2|^2 = 1 := by simpa only [sq_abs] using ha
  have hs := congrArg (fun t : ℝ => t*(H/2)) e
  unfold cyl8Width at h
  have hlo : ρ*T ≤ ρ*((1+1/√2)*(U-1)) := by
    change ((1+1/√2)*ρ)/2 ≤ _ at h
    dsimp only [H, U, T] at *
    nlinarith only [h,hs]
  have hc : (1+1/√2)*(U-1) = T :=
    le_antisymm (capK_ineq (a 0) (a 1) (a 2) ha) (le_of_mul_le_mul_left hlo hρ)
  rcases cyl8_capK_equality_axis (a 0) (a 1) (a 2) ha hc with h0 | h1 | h2
  · have hz : |a 1| = 0 ∧ |a 2| = 0 :=
      ⟨by nlinarith only [e,h0,sq_nonneg (|a 2|)], by nlinarith only [e,h0,sq_nonneg (|a 1|)]⟩
    exact Or.inl ⟨abs_eq_zero.mp hz.1,abs_eq_zero.mp hz.2⟩
  · have hz : |a 0| = 0 ∧ |a 2| = 0 :=
      ⟨by nlinarith only [e,h1,sq_nonneg (|a 2|)], by nlinarith only [e,h1,sq_nonneg (|a 0|)]⟩
    exact Or.inr (Or.inl ⟨abs_eq_zero.mp hz.1,abs_eq_zero.mp hz.2⟩)
  · have hz : |a 0| = 0 ∧ |a 1| = 0 :=
      ⟨by nlinarith only [e,h2,sq_nonneg (|a 1|)], by nlinarith only [e,h2,sq_nonneg (|a 0|)]⟩
    exact Or.inr (Or.inr ⟨abs_eq_zero.mp hz.1,abs_eq_zero.mp hz.2⟩)

/-- Geometric cap contact, tested on the inverse image of the actual cube origin.
The fitting motion includes reflections. -/
theorem cyl8_motion_critical_cap_axis {K : Set E3} {ρ : ℝ} (hρ : 0 < ρ)
    (hcyl : ∀ x : E3, x 0^2+x 1^2 ≤ ρ^2 →
      |x 2| ≤ ((1+1/√2)*ρ)/2 → x ∈ K)
    (g : Motion) (hin : g '' K ⊆ (2*((1+1/√2)*ρ)) • cube)
    (hcap : |g.symm 0 2| = ((1+1/√2)*ρ)/2) :
    cyl8IsAxis (fun i => rotMat g i 2) := by
  apply cyl8_cap_contact_axis_box hρ _ (fun i => g 0 i) (rotMat_col_sq g 2)
  · intro i
    have h := cyl8_free_box (by positivity) (by positivity) hcyl g hin i
    exact h.trans (le_of_eq (by ring))
  · change |cyl8Axial (fun i => rotMat g i 2) (fun i => g 0 i)| = _
    rw [(cyl8_inverse_origin_measure g).1,abs_neg]
    exact hcap

#print axioms cyl8_motion_critical_cap_axis

end
end PackLean.TS1

