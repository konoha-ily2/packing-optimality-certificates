import PackLean.TS1.Cyl8FourthGeometry

/-! Short cylinders at cube side 2ρ. A coordinate core has no transverse
translation. Once non-coordinate centres lie in the open ball of radius L/2,
one line witnesses a disjoint family of intervals, even for mixed orientations. -/
namespace PackLean.TS1
open Real PackLean.Formal PackLean.NS5L Set
open scoped Pointwise
noncomputable section

theorem cyl8_short_axis_box {K : Set E3} {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 < L)
    (hcyl : FourthCore K ρ L) (g : Motion) (hg : g '' K ⊆ (2*ρ) • cube)
    (i : Fin 3) (hi : |rotMat g i 2| = 1) :
    |g 0 i| + L/2 ≤ ρ ∧ ∀ j, j ≠ i → g 0 j = 0 := by
  let a := fun k => rotMat g k 2
  have hn : a 0^2+a 1^2+a 2^2=1 := rotMat_col_sq g 2
  change |a i|=1 at hi
  have hw (j : Fin 3) : |g 0 j|+cyl8Width ρ L (a j)≤2*ρ/2 :=
    cyl8_free_box hL.le (by positivity) hcyl g hg j
  constructor
  · have hi2 := congrArg (fun x : ℝ => x^2) hi
    rw [sq_abs,one_pow] at hi2
    have e := hw i
    unfold cyl8Width at e
    rw [hi,hi2,sub_self,sqrt_zero,mul_zero,zero_add,mul_one] at e
    linarith
  · intro j hj
    have e := hw j
    unfold cyl8Width at e
    rw [cyl8_fourth_axis_zero hn hi hj] at e
    norm_num at e
    exact e

private theorem short_axis_interior {K : Set E3} {ρ L : ℝ}
    (hcyl : FourthCore K ρ L) (g : Motion) (p q : E3) (i : Fin 3)
    (hi : |rotMat g i 2|=1) (hz : ∀ j, j ≠ i → g 0 j = 0)
    (ha : |g 0 i-p i|<L/2) (hp : ∀ j, j ≠ i → p j = q j)
    (hq : (∑ j : Fin 3, (q j)^2) < ρ^2) :
    p ∈ interior (g '' K) := by
  apply cyl8_fourth_axis_interior hcyl g p i hi ha
  refine lt_of_le_of_lt (Finset.sum_le_sum ?_) hq
  intro j _
  by_cases he : j = i
  · rw [ite_eq_left he]; exact sq_nonneg _
  · rw [ite_eq_right he, hz j he, hp j he, zero_sub, neg_sq]

/-- The sum of the two centres lies strictly inside both perpendicular cores. -/
theorem cyl8_short_perpendicular_overlap {K : Set E3} {ρ L : ℝ}
    (hρ : 0 < ρ) (hL : 0 < L) (hcyl : FourthCore K ρ L)
    (g h : Motion) (hg : g '' K ⊆ (2*ρ) • cube) (hh : h '' K ⊆ (2*ρ) • cube)
    {i j : Fin 3} (hn : i ≠ j) (hi : |rotMat g i 2|=1) (hj : |rotMat h j 2|=1) :
    ¬ Disjoint (interior (g '' K)) (interior (h '' K)) := by
  obtain ⟨gi,gz⟩ := cyl8_short_axis_box hρ hL hcyl g hg i hi
  obtain ⟨hj',hz⟩ := cyl8_short_axis_box hρ hL hcyl h hh j hj
  have hb (q : E3) (a : Fin 3) (ha : |q a|+L/2 ≤ ρ) (hq : ∀ k, k ≠ a → q k = 0) :
      (∑ k : Fin 3, (q k)^2) < ρ^2 := by
    rw [Finset.sum_eq_single a]
    · rw [← sq_abs]
      exact pow_lt_pow_left₀ (by linarith : |q a| < ρ) (abs_nonneg _) (by decide)
    · intro k _ hk; simp [hq k hk]
    · simp
  let p := g 0 + h 0
  have half : 0 < L/2 := by positivity
  have ga : |g 0 i-p i| < L/2 := by simpa [p,PiLp.add_apply,hz i hn] using half
  have ha : |h 0 j-p j| < L/2 := by simpa [p,PiLp.add_apply,gz j hn.symm] using half
  intro hd
  exact Set.disjoint_left.mp hd
    (short_axis_interior hcyl g p (h 0) i hi gz ga
      (fun k hk => by simp [p,PiLp.add_apply,gz k hk]) (hb _ j hj' hz))
    (short_axis_interior hcyl h p (g 0) j hj hz ha
      (fun k hk => by simp [p,PiLp.add_apply,hz k hk]) (hb _ i gi gz))

private theorem short_ball_interior {K : Set E3} {ρ L : ℝ}
    (hL : 0 < L) (hmax : L ≤ ρ) (hcyl : FourthCore K ρ L)
    (g : Motion) (p : E3) (hp : (∑ j : Fin 3, (g 0 j-p j)^2) < (L/2)^2) :
    p ∈ interior (g '' K) := by
  have hr : (L/2)^2 ≤ ρ^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hsmall : FourthCore K (L/2) L := fun x hx hz => hcyl x (hx.trans hr) hz
  exact cyl8_fourth_ball_interior (by positivity) le_rfl hsmall g p hp

/-- Assume the strict ball estimate for non-coordinate centres. Choosing
the common coordinate direction (arbitrary if none), and the exceptional
centre (or zero), gives a common testing line for all pieces. -/
theorem cyl8_short_common_line {K : Set E3} {ρ L : ℝ} {n : ℕ}
    (hρ : 0 < ρ) (hL : 0 < L) (hmax : L ≤ ρ) (hcyl : FourthCore K ρ L)
    (g : Fin n → Motion) (hf : ∀ i, g i '' K ⊆ (2*ρ) • cube)
    (hd : ∀ i j, i ≠ j → Disjoint (interior (g i '' K)) (interior (g j '' K)))
    (htilt : ∀ i, (¬ ∃ j, |rotMat (g i) j 2| = 1) → (∑ j : Fin 3, (g i 0 j)^2) < (L/2)^2) :
    ∃ x : Fin n → ℝ, (∀ i, -ρ ≤ x i) ∧ (∀ i, x i + L ≤ ρ) ∧
      ∀ i j, i ≠ j → Disjoint (Set.Ioo (x i) (x i + L)) (Set.Ioo (x j) (x j + L)) := by
  classical
  let coord (i : Fin n) := ∃ j, |rotMat (g i) j 2| = 1
  obtain ⟨a, haxis⟩ : ∃ a : Fin 3, ∀ i, coord i → |rotMat (g i) a 2| = 1 := by
    by_cases hb : ∃ i, coord i
    · obtain ⟨b,a,ha⟩ := hb
      refine ⟨a, ?_⟩
      intro i hi
      by_cases he : b = i
      · subst i; exact ha
      obtain ⟨k,hk⟩ := hi
      by_cases hak : a = k
      · subst k; exact hk
      exact (cyl8_short_perpendicular_overlap hρ hL hcyl _ _ (hf b) (hf i)
        hak ha hk (hd b i he)).elim
    · exact ⟨0, fun i hi => (hb ⟨i,hi⟩).elim⟩
  have horigin (i : Fin n) (hi : ¬ coord i) : (0 : E3) ∈ interior (g i '' K) := by
    apply short_ball_interior hL hmax hcyl
    simpa only [PiLp.zero_apply, sub_zero] using htilt i hi
  obtain ⟨q, hq, hqeq⟩ : ∃ q : E3, (∑ j : Fin 3, (q j)^2) < (L/2)^2 ∧
      ∀ i, ¬ coord i → g i 0 = q := by
    by_cases hb : ∃ i, ¬ coord i
    · obtain ⟨b,hb⟩ := hb
      refine ⟨g b 0,htilt b hb,?_⟩
      intro i hi
      by_cases he : b = i
      · subst i; rfl
      exact (Set.disjoint_left.mp (hd b i he) (horigin b hb) (horigin i hi)).elim
    · refine ⟨0, ?_, fun i hi => (hb ⟨i,hi⟩).elim⟩
      simpa using (show 0 < (L/2)^2 by positivity)
  have hqρ : (∑ j : Fin 3, (q j)^2) < ρ^2 :=
    hq.trans_le (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have bound (i : Fin n) : |g i 0 a| + L/2 ≤ ρ := by
    by_cases hi : coord i
    · exact (cyl8_short_axis_box hρ hL hcyl _ (hf i) a (haxis i hi)).1
    rw [hqeq i hi]
    have hs : (q a)^2 ≤ ∑ j : Fin 3, (q j)^2 :=
      Finset.single_le_sum (f := fun j => (q j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ a)
    have ha : |q a| < L/2 := by
      apply lt_of_pow_lt_pow_left₀ (n := 2) (by positivity)
      rw [sq_abs]
      exact hs.trans_lt hq
    linarith
  let x (i : Fin n) := g i 0 a - L/2
  let p (t : ℝ) : E3 := WithLp.toLp 2 (fun j : Fin 3 => if j=a then t else q j)
  have pa (t : ℝ) : p t a = t := by simp [p]
  have pj (t : ℝ) (j : Fin 3) (hj : j ≠ a) : p t j = q j := by simp [p,hj]
  have inside (i : Fin n) (t : ℝ) (ht : t ∈ Set.Ioo (x i) (x i+L)) :
      p t ∈ interior (g i '' K) := by
    have ha : |g i 0 a-p t a| < L/2 := by
      rw [pa]
      obtain ⟨hl, hu⟩ := ht
      dsimp only [x] at hl hu
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    by_cases hi : coord i
    · have hz := (cyl8_short_axis_box hρ hL hcyl _ (hf i) a (haxis i hi)).2
      exact short_axis_interior hcyl _ (p t) q a (haxis i hi) hz ha (pj t) hqρ
    apply short_ball_interior hL hmax hcyl
    rw [Finset.sum_eq_single a]
    · rw [← sq_abs]
      exact pow_lt_pow_left₀ ha (abs_nonneg _) (by decide)
    · intro j _ hj; simp [hqeq i hi,pj t j hj]
    · simp
  refine ⟨x, ?_, ?_, ?_⟩
  · intro i; dsimp only [x]; linarith [bound i,neg_le_abs (g i 0 a)]
  · intro i; dsimp only [x]; linarith [bound i,le_abs_self (g i 0 a)]
  · intro i j hij
    exact Set.disjoint_left.mpr fun {t} hi hj =>
      Set.disjoint_left.mp (hd i j hij) (inside i t hi) (inside j t hj)

#print axioms cyl8_short_axis_box
#print axioms cyl8_short_perpendicular_overlap
#print axioms cyl8_short_common_line

end
end PackLean.TS1
