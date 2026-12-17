import PackLean.TS1.Cyl8Upper

namespace PackLean.TS1

open Real PackLean.Formal PackLean.NS5L

noncomputable section

def cyl8Cylinder (ρ L : ℝ) : Set E3 :=
  {p | p 0 ^ 2 + p 1 ^ 2 ≤ ρ ^ 2 ∧ |p 2| ≤ L / 2}

theorem cyl8_cyl_box {ρ L : ℝ} (hρ : 0 ≤ ρ) {p : E3} (hp : p ∈ cyl8Cylinder ρ L) :
    |p 0| ≤ ρ ∧ |p 1| ≤ ρ ∧ |p 2| ≤ L / 2 := by
  obtain ⟨hp,hz⟩ := hp
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p 1)]) hρ,
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p 0)]) hρ, hz⟩

theorem cyl8_cyl_diag {ρ L : ℝ} (hρ : 0 ≤ ρ) {p : E3} (hp : p ∈ cyl8Cylinder ρ L) :
    |p 0 + p 1| ≤ √2 * ρ := by
  obtain ⟨hp,_⟩ := hp
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [sq_nonneg (p 0 - p 1)]

theorem cyl8_cylinder_min {ρ L : ℝ} (hρ : 0 < ρ) (hL0 : 0 ≤ L)
    (hshort : 2 * (√3 - √2) * ρ ≤ L) (hL : L ≤ 2 * ((1 + 1 / √2) * ρ)) :
    let s := max (2 * ρ) (2 * min L ((1 + 1 / √2) * ρ))
    IsMinEdge (cyl8Cylinder ρ L) cube 2 s ∧ IsMinEdgeRefl (cyl8Cylinder ρ L) cube 2 s :=
  cyl8_min_two hρ hL0 hshort hL (fun _ hxy hz => ⟨hxy,hz⟩)
    (fun _ => cyl8_cyl_box hρ.le) (fun _ => cyl8_cyl_diag hρ.le)

theorem cyl8_prism_box {j : ℕ} (hj : 0 < j) {L : ℝ} {p : E3} (hp : p ∈ prism (8 * j) L) :
    |p 0| ≤ inr (8 * j) ∧ |p 1| ≤ inr (8 * j) ∧ |p 2| ≤ L / 2 := by
  obtain ⟨h0,h1⟩ := prism4_abs (j := 2 * j) (by omega)
    (show p ∈ prism (4 * (2 * j)) L by convert hp using 2 <;> omega)
  rw [show 4 * (2 * j) = 8 * j by omega] at h0 h1
  exact ⟨h0,h1,hp.2⟩

theorem cyl8_prism_face {j : ℕ} (hj : 0 < j) {L : ℝ} {p : E3}
    (hp : p ∈ prism (8 * j) L) (i : ℕ) (hi : i < 8) :
    cos (i * (π / 4)) * p 0 + sin (i * (π / 4)) * p 1 ≤ inr (8 * j) := by
  have h := hp.1 ⟨i * j, by nlinarith⟩
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have ha : 2 * π * ((i * j : ℕ) : ℝ) / ((8 * j : ℕ) : ℝ) = i * (π / 4) := by
    push_cast
    field_simp
    ring
  simpa only [Fin.val_mk, ha] using h

theorem cyl8_prism_diag {j : ℕ} (hj : 0 < j) {L : ℝ} {p : E3} (hp : p ∈ prism (8 * j) L) :
    |p 0 + p 1| ≤ √2 * inr (8 * j) := by
  have h1 := cyl8_prism_face hj hp 1 (by decide)
  have h5 := cyl8_prism_face hj hp 5 (by decide)
  norm_num only [Nat.cast_one, one_mul, Nat.cast_ofNat] at h1 h5
  rw [show (5 : ℝ) * (π / 4) = π / 4 + π by ring, cos_add_pi, sin_add_pi] at h5
  rw [cos_pi_div_four, sin_pi_div_four] at h1 h5
  have hs2 : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : (0 : ℝ) ≤ √2 := by positivity
  have h1' := mul_le_mul_of_nonneg_left h1 hs
  have h5' := mul_le_mul_of_nonneg_left h5 hs
  have hsq0 := congrArg (fun x : ℝ => x * p 0) hs2
  have hsq1 := congrArg (fun x : ℝ => x * p 1) hs2
  exact abs_le.2 ⟨by nlinarith only [h5', hsq0, hsq1],
    by nlinarith only [h1', hsq0, hsq1]⟩

theorem cyl8_prism_min {j : ℕ} (hj : 0 < j) {L : ℝ} (hL0 : 0 ≤ L)
    (hshort : 2 * (√3 - √2) * inr (8 * j) ≤ L)
    (hL : L ≤ 2 * ((1 + 1 / √2) * inr (8 * j))) :
    let ρ := inr (8 * j)
    let s := max (2 * ρ) (2 * min L ((1 + 1 / √2) * ρ))
    IsMinEdge (prism (8 * j) L) cube 2 s ∧ IsMinEdgeRefl (prism (8 * j) L) cube 2 s :=
  cyl8_min_two (inr_pos (by omega)) hL0 hshort hL (prism_cyl (by omega))
    (fun _ => cyl8_prism_box hj) (fun _ => cyl8_prism_diag hj)

#print axioms cyl8_cylinder_min
#print axioms cyl8_prism_min

end
end PackLean.TS1
