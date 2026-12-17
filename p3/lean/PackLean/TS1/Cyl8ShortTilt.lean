import PackLean.TS1.Cyl8FourthGeometry

/-! A short tilted core contains the cube centre in its open inscribed ball.
We use one rational chord for both short height ranges; no differentiability
or equality-case classification is needed. -/
namespace PackLean.TS1

open Real PackLean.Formal PackLean.NS5L
open scoped Pointwise

noncomputable section

private theorem short_ratio {ρ L : ℝ} (hρ : 0 < ρ)
    (hr : 2 * (√3 - √2) * ρ ≤ L) : 63/100 * ρ ≤ L := by
  have three : (173:ℝ)/100 ≤ √3 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have two : √2 ≤ (283:ℝ)/200 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [three,two]) hρ.le) hr

theorem cyl8_short_pos {ρ L : ℝ} (hρ : 0 < ρ)
    (hr : 2 * (√3 - √2) * ρ ≤ L) : 0 < L := by
  linarith only [hρ, short_ratio hρ hr]

/-- A nonzero absolute axis component is at least 0.57. -/
private theorem short_gap {ρ L a c : ℝ} (hρ : 0 < ρ) (hl : 63/100 * ρ ≤ L)
    (hw : |c| + cyl8Width ρ L a ≤ ρ) : a = 0 ∨ 57/100 ≤ |a| := by
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  have ht := abs_pos.mpr ha
  have hs : √(1-a^2) ≤ 1 - 63/200 * |a| := by
    apply le_of_mul_le_mul_left _ hρ
    unfold cyl8Width at hw
    linarith only [hw, abs_nonneg c, mul_le_mul_of_nonneg_right hl ht.le]
  by_contra! h
  have hs2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  rw [Real.sq_sqrt'] at hs2
  have hsq : 1-a^2 ≤ (1 - 63/200 * |a|)^2 := (le_max_left _ _).trans hs2
  rw [← sq_abs a] at hsq
  linarith only [hsq, ht, mul_lt_mul_of_pos_left h ht]

private theorem short_component {x y z : ℝ} (hu : x^2+y^2+z^2=1)
    (hx : |x| ≠ 1) (hy : y = 0 ∨ 57/100 ≤ |y|) (hz : z = 0 ∨ 57/100 ≤ |z|) :
    |x| ≤ 823/1000 := by
  by_contra! ht
  have ht2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 823/1000) ht.le 2
  rw [sq_abs] at ht2
  have zero (v w : ℝ) (h : x^2+v^2+w^2=1) (hv : v = 0 ∨ 57/100 ≤ |v|) : v = 0 := by
    rcases hv with he | he
    · exact he
    have hv2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 57/100) he 2
    rw [sq_abs] at hv2
    linarith only [hv2, ht2, h, sq_nonneg w]
  have h1 := zero y z hu hy
  have h2 := zero z y (by linarith only [hu]) hz
  rw [h1,h2,← sq_abs x] at hu
  apply hx
  nlinarith only [hu, abs_nonneg x]

private theorem short_chord {ρ L a c : ℝ} (hρ : 0 < ρ) (hl : 63/100 * ρ ≤ L)
    (hL : 0 < L) (hw : |c| + cyl8Width ρ L a ≤ ρ)
    (ht : |a| ≤ 823/1000) : c^2 ≤ (7/25 * L)^2 := by
  have h0 := abs_nonneg a
  have hs : 1 - 21/40 * |a| ≤ √(1-a^2) := by
    apply Real.le_sqrt_of_sq_le
    rw [← sq_abs a]
    linarith only [h0, mul_le_mul_of_nonneg_left ht h0]
  have hc : |c| ≤ 7/25 * L := by
    unfold cyl8Width at hw
    linarith only [hw, mul_le_mul_of_nonneg_left hs hρ.le,
      mul_le_mul_of_nonneg_right hl h0, mul_le_mul_of_nonneg_left ht hL.le, hL]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg c) hc 2

theorem cyl8_short_tilt {K : Set E3} {ρ L : ℝ} (hρ : 0 < ρ)
    (hr : 2 * (√3 - √2) * ρ ≤ L) (hL : L ≤ ρ)
    (hcyl : FourthCore K ρ L) (g : Motion) (hin : g '' K ⊆ (2 * ρ) • cube)
    (htilt : ¬ ∃ i : Fin 3, |rotMat g i 2| = 1) :
    (∑ j : Fin 3, (g 0 j)^2) < (L/2)^2 ∧
      ∀ i : Fin 3, (∑ j : Fin 3, if j=i then 0 else (g 0 j)^2) < ρ^2 := by
  let a := fun i => rotMat g i 2
  have hu : a 0^2 + a 1^2 + a 2^2 = 1 := rotMat_col_sq g 2
  have hl := short_ratio hρ hr
  have hp := cyl8_short_pos hρ hr
  have hw (i : Fin 3) : |g 0 i| + cyl8Width ρ L (a i) ≤ ρ := by
    have h := cyl8_free_box hp.le (by positivity) hcyl g hin i
    exact h.trans (by linarith)
  have gap := fun i => short_gap hρ hl (hw i)
  have hn (i : Fin 3) : |a i| ≠ 1 := fun e => htilt ⟨i, e⟩
  have bound : (∑ j : Fin 3, (g 0 j)^2) < (L/2)^2 := by
    have h0 := short_chord hρ hl hp (hw 0) (short_component hu (hn 0) (gap 1) (gap 2))
    have h1 := short_chord hρ hl hp (hw 1)
      (short_component (by linarith only [hu]) (hn 1) (gap 0) (gap 2))
    have h2 := short_chord hρ hl hp (hw 2)
      (short_component (by linarith only [hu]) (hn 2) (gap 0) (gap 1))
    rw [Fin.sum_univ_three]
    linarith only [h0,h1,h2,sq_pos_of_pos hp]
  refine ⟨bound, fun i => ?_⟩
  refine lt_of_le_of_lt ?_ (bound.trans_le (pow_le_pow_left₀ (by positivity)
    (by linarith only [hp,hL] : L/2 ≤ ρ) 2))
  apply Finset.sum_le_sum
  intro j _
  split
  · exact sq_nonneg _
  · exact le_rfl

#print axioms cyl8_short_pos
#print axioms cyl8_short_tilt

end
end PackLean.TS1
