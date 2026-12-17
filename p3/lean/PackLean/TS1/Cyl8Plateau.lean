import PackLean.TS1.Cyl8Main

namespace PackLean.TS1

open Real PackLean.Formal PackLean.NS5L
open PackLean.Formal.Polytope (dot)
open scoped Pointwise

noncomputable section

/-- Two parallel columns with two levels each at the critical height. -/
theorem cyl8_four {K : Set E3} {ρ : ℝ} (hρ : 0 < ρ)
    (hbox : ∀ p ∈ K, |p 0| ≤ ρ ∧ |p 1| ≤ ρ ∧ |p 2| ≤ ((1 + 1 / √2) * ρ) / 2)
    (hdiag : ∀ p ∈ K, |p 0 + p 1| ≤ √2 * ρ) :
    Fits K cube 4 (2 * ((1 + 1 / √2) * ρ)) := by
  let t := ρ / √2
  let k := (1 + 1 / √2) * ρ
  have ht : 0 ≤ t := by positivity
  have hk : 0 < k := by positivity
  have he : k = ρ + t := by dsimp [k,t]; ring
  have ht2 : t + t = √2 * ρ := by
    dsimp [t]
    have hh : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    nlinarith
  let g (x z : ℝ) := cyl8Shift (WithLp.toLp 2 ![x,x,z])
  have hwall (x z : ℝ) (hx : |x| = t) (hz : |z| = k/2) :
      g x z '' K ⊆ (2*k) • cube := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨h0,h1,h2⟩ := hbox p hp
    apply mem_smul_cube (by positivity)
    intro i
    change |cyl8Shift _ p i| ≤ _
    rw [cyl8Shift_apply, PiLp.add_apply]
    refine (abs_add_le _ _).trans ?_
    fin_cases i
    · change |p 0| + |x| ≤ _
      rw [hx]
      linarith
    · change |p 1| + |x| ≤ _
      rw [hx]
      linarith
    · change |p 2| + |z| ≤ _
      rw [hz]
      change |p 2| ≤ k / 2 at h2
      linarith
  have hcol (z z' : ℝ) :
      Disjoint (interior (g (-t) z '' K)) (interior (g t z' '' K)) := by
    apply UpperG.disjoint_of_plane cyl8Diag_ne
    · rintro _ ⟨p,hp,rfl⟩
      change dot cyl8Diag (cyl8Shift _ p) ≤ 0
      rw [cyl8Shift_apply, PolyLP.dot_add, cyl8Diag_dot p, cyl8Diag_dot]
      change p 0 + p 1 + (-t + -t) ≤ 0
      linarith [(abs_le.mp (hdiag p hp)).2]
    · rintro _ ⟨p,hp,rfl⟩
      change 0 ≤ dot cyl8Diag (cyl8Shift _ p)
      rw [cyl8Shift_apply, PolyLP.dot_add, cyl8Diag_dot p, cyl8Diag_dot]
      change 0 ≤ p 0 + p 1 + (t + t)
      linarith [(abs_le.mp (hdiag p hp)).1]
  have hlevel (x x' : ℝ) :
      Disjoint (interior (g x (-(k/2)) '' K)) (interior (g x' (k/2) '' K)) := by
    apply UpperG.disjoint_of_plane e2_ne
    · rintro _ ⟨p,hp,rfl⟩
      change dot e2 (cyl8Shift _ p) ≤ 0
      rw [cyl8Shift_apply, PolyLP.dot_add, dot_e2, dot_e2]
      change p 2 + -(k/2) ≤ 0
      have he' : |p 2| ≤ k/2 := (hbox p hp).2.2
      linarith [(abs_le.mp he').2]
    · rintro _ ⟨p,hp,rfl⟩
      change 0 ≤ dot e2 (cyl8Shift _ p)
      rw [cyl8Shift_apply, PolyLP.dot_add, dot_e2, dot_e2]
      change 0 ≤ p 2 + k/2
      have he' : |p 2| ≤ k/2 := (hbox p hp).2.2
      linarith [(abs_le.mp he').1]
  refine ⟨![g (-t) (-(k/2)),g (-t) (k/2),g t (-(k/2)),g t (k/2)],
    fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> exact cyl8Shift_proper _
  · have hpos : 0 ≤ k/2 := by positivity
    fin_cases i <;> apply hwall <;> simp [abs_of_nonneg ht, abs_of_nonneg hpos]
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hlevel (-t) (-t)
    · exact hcol (-(k/2)) (-(k/2))
    · exact hcol (-(k/2)) (k/2)
    · exact (hlevel (-t) (-t)).symm
    · exact absurd rfl hij
    · exact hcol (k/2) (-(k/2))
    · exact hcol (k/2) (k/2)
    · exact (hcol (-(k/2)) (-(k/2))).symm
    · exact (hcol (k/2) (-(k/2))).symm
    · exact absurd rfl hij
    · exact hlevel t t
    · exact (hcol (-(k/2)) (k/2)).symm
    · exact (hcol (k/2) (k/2)).symm
    · exact (hlevel t t).symm
    · exact absurd rfl hij

theorem cyl8_plateau {K : Set E3} {ρ : ℝ} {n : ℕ} (hρ : 0 < ρ)
    (hn₂ : 2 ≤ n) (hn₄ : n ≤ 4)
    (hcyl : let L := (1 + 1 / √2) * ρ
      ∀ x : E3, x 0 ^ 2 + x 1 ^ 2 ≤ ρ ^ 2 → |x 2| ≤ L / 2 → x ∈ K)
    (hbox : ∀ p ∈ K, |p 0| ≤ ρ ∧ |p 1| ≤ ρ ∧ |p 2| ≤ ((1 + 1 / √2) * ρ) / 2)
    (hdiag : ∀ p ∈ K, |p 0 + p 1| ≤ √2 * ρ) :
    let s := 2 * ((1 + 1 / √2) * ρ)
    IsMinEdge K cube n s ∧ IsMinEdgeRefl K cube n s := by
  dsimp
  let k := (1 + 1 / √2) * ρ
  have hkρ : ρ ≤ k := by
    calc
      ρ = 1 * ρ := by simp
      _ ≤ k := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity : 0 ≤ (1 : ℝ)/√2)) hρ.le
  have hlow (s : ℝ) (hs : 0 ≤ s) (hf : FitsRefl K cube n s) : 2 * k ≤ s :=
    cyl_two_lower hρ hkρ le_rfl hcyl hs (FitsWith.of_le hn₂ hf)
  have hf : Fits K cube n (2*k) := FitsWith.of_le hn₄ (cyl8_four hρ hbox hdiag)
  have hs : 0 ≤ 2*k := by positivity
  exact ⟨⟨⟨hs,hf⟩, fun _ h => hlow _ h.1 h.2.fitsRefl⟩,
    ⟨⟨hs,hf.fitsRefl⟩, fun _ h => hlow _ h.1 h.2⟩⟩

theorem cyl8_cylinder_plateau {ρ : ℝ} {n : ℕ} (hρ : 0 < ρ) (h₂ : 2 ≤ n) (h₄ : n ≤ 4) :
    let L := (1 + 1 / √2) * ρ
    IsMinEdge (cyl8Cylinder ρ L) cube n (2*L) ∧
      IsMinEdgeRefl (cyl8Cylinder ρ L) cube n (2*L) :=
  cyl8_plateau hρ h₂ h₄ (fun _ hxy hz => ⟨hxy,hz⟩)
    (fun _ => cyl8_cyl_box hρ.le) (fun _ => cyl8_cyl_diag hρ.le)

theorem cyl8_prism_plateau {j n : ℕ} (hj : 0 < j) (h₂ : 2 ≤ n) (h₄ : n ≤ 4) :
    let L := (1 + 1 / √2) * inr (8 * j)
    IsMinEdge (prism (8 * j) L) cube n (2*L) ∧
      IsMinEdgeRefl (prism (8 * j) L) cube n (2*L) :=
  cyl8_plateau (inr_pos (by omega)) h₂ h₄ (prism_cyl (by omega))
    (fun _ => cyl8_prism_box hj) (fun _ => cyl8_prism_diag hj)

#print axioms cyl8_cylinder_plateau
#print axioms cyl8_prism_plateau

end
end PackLean.TS1
