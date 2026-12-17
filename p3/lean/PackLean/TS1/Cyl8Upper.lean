import PackLean.TS1.Cyl8Lower

namespace PackLean.TS1

open Real PackLean.Formal PackLean.NS5L
open PackLean.Formal.Polytope (dot)
open scoped Pointwise

noncomputable section

def cyl8Shift (d : E3) : Motion :=
  UpperG.place 1 (UpperG.orth_of_SO (one_mem _)) d

theorem cyl8Shift_apply (d p : E3) : cyl8Shift d p = p + d := by
  rw [cyl8Shift, UpperG.place_apply, PolyLP.mv_one]

theorem cyl8Shift_proper (d : E3) : IsProper (cyl8Shift d) :=
  UpperG.place_proper (one_mem _) _

/-- Uniform two-copy upper lemma for opposite translations. -/
theorem cyl8_fits_two_shift {K : Set E3} {s : ℝ} (hs : 0 < s)
    (d u : E3) (hu : u ≠ 0)
    (hbox : ∀ p ∈ K, ∀ i : Fin 3, |p i| + |d i| ≤ s / 2)
    (hsep : ∀ p ∈ K, |dot u p| ≤ dot u d) : Fits K cube 2 s := by
  let gm := cyl8Shift (-d)
  let gp := cyl8Shift d
  have hwall (e : E3) (he : ∀ i, |e i| = |d i|) :
      cyl8Shift e '' K ⊆ s • cube := by
    rintro _ ⟨p, hp, rfl⟩
    apply mem_smul_cube hs
    intro i
    rw [cyl8Shift_apply, PiLp.add_apply]
    exact (abs_add_le _ _).trans (by rw [he i]; exact hbox p hp i)
  have hm : gm '' K ⊆ s • cube :=
    hwall (-d) (fun i => by rw [PiLp.neg_apply, abs_neg])
  have hp : gp '' K ⊆ s • cube := hwall d (fun _ => rfl)
  have hlo : ∀ p ∈ gm '' K, dot u p ≤ 0 := by
    rintro _ ⟨p, hp, rfl⟩
    change dot u (cyl8Shift (-d) p) ≤ 0
    rw [cyl8Shift_apply, PolyLP.dot_add, UpperG.dot_neg_right]
    have h := (abs_le.mp (hsep p hp)).2
    linarith
  have hhi : ∀ p ∈ gp '' K, 0 ≤ dot u p := by
    rintro _ ⟨p, hp, rfl⟩
    change 0 ≤ dot u (cyl8Shift d p)
    rw [cyl8Shift_apply, PolyLP.dot_add]
    have h := (abs_le.mp (hsep p hp)).1
    linarith
  have hd := UpperG.disjoint_of_plane hu _ _ hlo hhi
  refine ⟨![gm,gp], fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> exact cyl8Shift_proper _
  · fin_cases i
    · exact hm
    · exact hp
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hd
    · exact hd.symm
    · exact absurd rfl hij

theorem cyl8_stack {K : Set E3} {ρ L s : ℝ} (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hsρ : 2 * ρ ≤ s) (hsL : 2 * L ≤ s)
    (hbox : ∀ p ∈ K, |p 0| ≤ ρ ∧ |p 1| ≤ ρ ∧ |p 2| ≤ L / 2) :
    Fits K cube 2 s := by
  apply cyl8_fits_two_shift (by linarith) (tz (L / 2)) e2 e2_ne
  · intro p hp i
    obtain ⟨h0,h1,h2⟩ := hbox p hp
    fin_cases i
    · change |p 0| + |(0 : ℝ)| ≤ s / 2
      simpa using (show |p 0| ≤ s / 2 by linarith)
    · change |p 1| + |(0 : ℝ)| ≤ s / 2
      simpa using (show |p 1| ≤ s / 2 by linarith)
    · change |p 2| + |L / 2| ≤ s / 2
      rw [abs_of_nonneg (by positivity : 0 ≤ L / 2)]
      linarith
  · intro p hp
    rw [dot_e2, dot_e2]
    exact (hbox p hp).2.2

def cyl8Diag : E3 := WithLp.toLp 2 ![1, 1, 0]

theorem cyl8Diag_ne : cyl8Diag ≠ 0 := by
  intro h
  have he := congrArg (fun z : E3 => z 0) h
  simp [cyl8Diag] at he

theorem cyl8Diag_dot (x : E3) : dot cyl8Diag x = x 0 + x 1 := by
  simp [dot, cyl8Diag, Fin.sum_univ_three]

theorem cyl8_columns {K : Set E3} {ρ L : ℝ} (hρ : 0 < ρ)
    (hL : L ≤ 2 * ((1 + 1 / √2) * ρ))
    (hbox : ∀ p ∈ K, |p 0| ≤ ρ ∧ |p 1| ≤ ρ ∧ |p 2| ≤ L / 2)
    (hdiag : ∀ p ∈ K, |p 0 + p 1| ≤ √2 * ρ) :
    Fits K cube 2 (2 * ((1 + 1 / √2) * ρ)) := by
  let t := ρ / √2
  have ht : 0 ≤ t := by positivity
  have ht2 : t + t = √2 * ρ := by
    dsimp [t]
    have hs2 : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    nlinarith
  have hk : (1 + 1 / √2) * ρ = ρ + t := by dsimp [t]; ring
  apply cyl8_fits_two_shift (by positivity)
      (WithLp.toLp 2 ![t,t,0]) cyl8Diag cyl8Diag_ne
  · intro p hp i
    obtain ⟨h0,h1,h2⟩ := hbox p hp
    rw [hk]
    fin_cases i
    · change |p 0| + |t| ≤ _
      rw [abs_of_nonneg ht]
      linarith
    · change |p 1| + |t| ≤ _
      rw [abs_of_nonneg ht]
      linarith
    · change |p 2| + |(0 : ℝ)| ≤ _
      rw [hk] at hL
      simp only [abs_zero, add_zero]
      linarith
  · intro p hp
    rw [cyl8Diag_dot, cyl8Diag_dot]
    change |p 0 + p 1| ≤ t + t
    rw [ht2]
    exact hdiag p hp

/-- The common upper and lower theorems give equality in all three branches. -/
theorem cyl8_min_two {K : Set E3} {ρ L : ℝ} (hρ : 0 < ρ)
    (hL0 : 0 ≤ L) (hshort : 2 * (√3 - √2) * ρ ≤ L)
    (hL : L ≤ 2 * ((1 + 1 / √2) * ρ))
    (hcyl : ∀ x : E3, x 0 ^ 2 + x 1 ^ 2 ≤ ρ ^ 2 → |x 2| ≤ L / 2 → x ∈ K)
    (hbox : ∀ p ∈ K, |p 0| ≤ ρ ∧ |p 1| ≤ ρ ∧ |p 2| ≤ L / 2)
    (hdiag : ∀ p ∈ K, |p 0 + p 1| ≤ √2 * ρ) :
    let s := max (2 * ρ) (2 * min L ((1 + 1 / √2) * ρ))
    IsMinEdge K cube 2 s ∧ IsMinEdgeRefl K cube 2 s := by
  dsimp
  set k := (1 + 1 / √2) * ρ
  have hkρ : ρ ≤ k := by
    calc
      ρ = 1 * ρ := by simp
      _ ≤ k := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity : 0 ≤ (1 : ℝ)/√2)) hρ.le
  have p : 0 ≤ max (2 * ρ) (2 * min L k) :=
    (by positivity : 0 ≤ 2 * ρ).trans (le_max_left _ _)
  have f : Fits K cube 2 (max (2 * ρ) (2 * min L k)) := by
    rcases le_total L k with h | h
    · rw [min_eq_left h]
      exact cyl8_stack hρ hL0 (le_max_left _ _) (le_max_right _ _) hbox
    · rw [min_eq_right h, max_eq_right (by linarith)]
      exact cyl8_columns hρ hL hbox hdiag
  exact ⟨⟨⟨p,f⟩, fun _ hs => cyl8_lower hρ hshort (by decide) hs.1 hcyl hs.2.fitsRefl⟩,
    ⟨⟨p,f.fitsRefl⟩, fun _ hs => cyl8_lower hρ hshort (by decide) hs.1 hcyl hs.2⟩⟩

#print axioms cyl8_min_two

end
end PackLean.TS1
