import PackLean.TS1.Cyl8Main

namespace PackLean.TS1

open Real PackLean.Formal PackLean.NS5L
open PackLean.Formal.Polytope (dot)
open scoped Pointwise

noncomputable section

theorem cyl8_plane_at {u : E3} (hu : u ≠ 0) (A B : Set E3) (c : ℝ)
    (hA : ∀ p ∈ A, dot u p ≤ c) (hB : ∀ p ∈ B, c ≤ dot u p) :
    Disjoint (interior A) (interior B) := by
  rw [Set.disjoint_left]
  intro z hzA hzB
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hzA)
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hnn : 0 < dot u u := by rw [UpperG.dot_self_eq]; positivity
  let a := ε / (2 * ‖u‖)
  have ha : 0 < a := by positivity
  have he : a * ‖u‖ = ε / 2 := by dsimp [a]; field_simp
  have hnear : z + a • u ∈ Metric.ball z ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ha, he]
    linarith
  have h1 := hA _ (hball hnear)
  have h2 := hB z (interior_subset hzB)
  rw [PolyLP.dot_add, PolyLP.dot_smul] at h1
  linarith [mul_pos ha hnn]

theorem cyl8_three_short {K : Set E3} {ρ L : ℝ} (hρ : 0 < ρ)
    (hL0 : 0 ≤ L) (hL : 3 * L ≤ 2 * ρ)
    (hbox : ∀ p ∈ K, |p 0| ≤ ρ ∧ |p 1| ≤ ρ ∧ |p 2| ≤ L / 2) :
    Fits K cube 3 (2 * ρ) := by
  have hwall (c : ℝ) (hc : |c| ≤ L) : gz c '' K ⊆ (2*ρ) • cube := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨h0,h1,hz⟩ := hbox p hp
    apply mem_smul_cube (by positivity)
    intro i
    rw [gz_apply]
    refine (abs_add_le _ _).trans ?_
    fin_cases i
    · change |p 0| + |(0:ℝ)| ≤ _
      simpa using h0
    · change |p 1| + |(0:ℝ)| ≤ _
      simpa using h1
    · change |p 2| + |c| ≤ _
      linarith
  have hpair (a b : ℝ) (hab : a + L ≤ b) :
      Disjoint (interior (gz a '' K)) (interior (gz b '' K)) := by
    apply cyl8_plane_at e2_ne _ _ (a + L/2)
    · rintro _ ⟨p,hp,rfl⟩
      rw [dot_e2, gz_apply]
      change p 2 + a ≤ _
      linarith [(abs_le.mp (hbox p hp).2.2).2]
    · rintro _ ⟨p,hp,rfl⟩
      rw [dot_e2, gz_apply]
      change _ ≤ p 2 + b
      linarith [(abs_le.mp (hbox p hp).2.2).1]
  refine ⟨![gz (-L),gz 0,gz L],fun i => ?_,fun i => ?_,fun i j hij => ?_⟩
  · fin_cases i <;> exact UpperG.place_proper (one_mem _) _
  · fin_cases i <;> apply hwall <;> simp [abs_of_nonneg hL0, hL0]
  · fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact hpair _ _ (by linarith) |
        exact (hpair _ _ (by linarith)).symm

theorem cyl8_short_plateau {K : Set E3} {ρ L : ℝ} {n : ℕ} (hρ : 0 < ρ)
    (hL0 : 0 ≤ L) (hL : 3 * L ≤ 2 * ρ)
    (hr : 2 * (√3 - √2) * ρ ≤ L) (hn1 : 1 ≤ n) (hn3 : n ≤ 3)
    (hcyl : ∀ x : E3, x 0 ^ 2 + x 1 ^ 2 ≤ ρ ^ 2 → |x 2| ≤ L / 2 → x ∈ K)
    (hbox : ∀ p ∈ K, |p 0| ≤ ρ ∧ |p 1| ≤ ρ ∧ |p 2| ≤ L / 2) :
    IsMinEdge K cube n (2*ρ) ∧ IsMinEdgeRefl K cube n (2*ρ) := by
  have f : Fits K cube n (2*ρ) := FitsWith.of_le hn3 (cyl8_three_short hρ hL0 hL hbox)
  have hp : 0 ≤ 2 * ρ := by positivity
  have low (s : ℝ) (hs : 0 ≤ s) (hf : FitsRefl K cube n s) : 2 * ρ ≤ s := by
    obtain ⟨g, _, hinc, _⟩ := hf
    have hn0 : 0 < n := by omega
    exact cyl8_one_lower_short hρ hr hs hcyl (g ⟨0, hn0⟩) (hinc ⟨0, hn0⟩)
  exact ⟨⟨⟨hp,f⟩,fun _ h => low _ h.1 h.2.fitsRefl⟩,
    ⟨⟨hp,f.fitsRefl⟩,fun _ h => low _ h.1 h.2⟩⟩

theorem cyl8_cylinder_short_plateau {ρ L : ℝ} {n : ℕ} (hρ : 0 < ρ)
    (hL0 : 0 ≤ L) (hL : 3 * L ≤ 2 * ρ)
    (hr : 2 * (√3 - √2) * ρ ≤ L) (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    IsMinEdge (cyl8Cylinder ρ L) cube n (2*ρ) ∧
      IsMinEdgeRefl (cyl8Cylinder ρ L) cube n (2*ρ) :=
  cyl8_short_plateau hρ hL0 hL hr hn1 hn3 (fun _ a b => ⟨a,b⟩)
    (fun _ => cyl8_cyl_box hρ.le)

theorem cyl8_prism_short_plateau {j n : ℕ} (hj : 0 < j) {L : ℝ}
    (hL0 : 0 ≤ L) (hL : 3 * L ≤ 2 * inr (4*j))
    (hr : 2 * (√3 - √2) * inr (4*j) ≤ L) (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    IsMinEdge (prism (4*j) L) cube n (2*inr (4*j)) ∧
      IsMinEdgeRefl (prism (4*j) L) cube n (2*inr (4*j)) :=
  cyl8_short_plateau (inr_pos (by omega)) hL0 hL hr hn1 hn3 (prism_cyl (by omega))
    (fun p hp => ⟨(prism4_abs hj hp).1,(prism4_abs hj hp).2,hp.2⟩)

/-- The first two branches need only fourfold horizontal face normals. -/
theorem cyl8_prism4_low_min {j : ℕ} (hj : 0 < j) {L : ℝ} (hL0 : 0 ≤ L)
    (hr : 2 * (√3 - √2) * inr (4*j) ≤ L)
    (hL : L ≤ (1 + 1 / √2) * inr (4*j)) :
    let s := max (2 * inr (4*j)) (2 * L)
    IsMinEdge (prism (4*j) L) cube 2 s ∧ IsMinEdgeRefl (prism (4*j) L) cube 2 s := by
  dsimp
  have hp : 0 < inr (4*j) := inr_pos (by omega)
  have hnonneg : 0 ≤ max (2 * inr (4*j)) (2 * L) :=
    (by positivity : 0 ≤ 2 * inr (4*j)).trans (le_max_left _ _)
  have hf := cyl8_stack hp hL0 (le_max_left (2 * inr (4*j)) (2 * L))
    (le_max_right _ _) (K := prism (4*j) L)
    (fun p h => ⟨(prism4_abs hj h).1,(prism4_abs hj h).2,h.2⟩)
  have hlow (s : ℝ) (hs : 0 ≤ s) (f : FitsRefl (prism (4*j) L) cube 2 s) :
      max (2 * inr (4*j)) (2 * L) ≤ s := by
    simpa only [min_eq_left hL] using cyl8_lower hp hr (by decide) hs (prism_cyl (by omega)) f
  exact ⟨⟨⟨hnonneg,hf⟩,fun _ h => hlow _ h.1 h.2.fitsRefl⟩,
    ⟨⟨hnonneg,hf.fitsRefl⟩,fun _ h => hlow _ h.1 h.2⟩⟩

#print axioms cyl8_prism4_low_min
#print axioms cyl8_cylinder_short_plateau
#print axioms cyl8_prism_short_plateau

end
end PackLean.TS1
