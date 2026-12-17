import p3_cyl8n_stage15e_side_1217_astra

/-! SIDE follow-on CYL8N 15g, importing 15e. All inputs are scalars; the geometric projection
and actual norm/support inequalities remain hypotheses, named separately. -/
namespace PackLean.TS1.WkSide

noncomputable def wallSum (K x y z u v w H₁ H₂ H₃ : ℝ) : ℝ :=
  u*(K*(1-x/2)-H₁)+v*(K*(1-y/2)-H₂)+w*(K*(1-z/2)-H₃)

/-- The exact reduction from lower wall supports supplied by the inscribed
disc to the three scalar radical terms. -/
theorem side_disc_wall_upper {K x y z u v w H₁ H₂ H₃ : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h₁ : Real.sqrt (1-x^2) ≤ H₁) (h₂ : Real.sqrt (1-y^2) ≤ H₂)
    (h₃ : Real.sqrt (1-z^2) ≤ H₃) :
    wallSum K x y z u v w H₁ H₂ H₃ ≤ u*f K x+v*f K y+w*f K z := by
  have h₁' := mul_le_mul_of_nonneg_left h₁ hu
  have h₂' := mul_le_mul_of_nonneg_left h₂ hv
  have h₃' := mul_le_mul_of_nonneg_left h₃ hw
  unfold wallSum f
  nlinarith only [h₁',h₂',h₃']

theorem nonagon_side_large_wall {K x y z u v w H₁ H₂ H₃ h : ℝ} (hK : K ≤ 1763/1000)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x)
    (ha : x^2+y^2+z^2=1) (hp : (566/1000:ℝ)^2 ≤ y^2+z^2)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hunit : u^2+v^2+w^2=1)
    (h₁ : Real.sqrt (1-x^2) ≤ H₁) (h₂ : Real.sqrt (1-y^2) ≤ H₂)
    (h₃ : Real.sqrt (1-z^2) ≤ H₃) (hh : 1 ≤ h) :
    wallSum K x y z u v w H₁ H₂ H₃ < h :=
  (side_disc_wall_upper hu hv hw h₁ h₂ h₃).trans_lt
    ((nonagon_side_large hK hz hzy hyx ha hp hu hv hw hunit).trans_le hh)

theorem nonagon_side_small_thin_wall {K x y z p u v w H₁ H₂ H₃ h : ℝ}
    (hKlo : 17/10 ≤ K) (hKhi : K ≤ 1763/1000)
    (hx : 0 < x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hp : 0 ≤ p) (hps : p ≤ 566/1000)
    (hn : x^2+p^2=1) (hp2 : p^2=y^2+z^2)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (ho : x*u ≤ y*v+z*w) (hunit : u^2+v^2+w^2=1)
    (hthin : v ≤ 1/3 ∨ w ≤ 1/3)
    (h₁ : Real.sqrt (1-x^2) ≤ H₁) (h₂ : Real.sqrt (1-y^2) ≤ H₂)
    (h₃ : Real.sqrt (1-z^2) ≤ H₃) (hh : 1 ≤ h) :
    wallSum K x y z u v w H₁ H₂ H₃ < h :=
  (side_disc_wall_upper hu hv hw h₁ h₂ h₃).trans_lt
    ((nonagon_side_small_thin hKlo hKhi hx hy hz hp hps hn hp2 hv hw ho hunit hthin).trans_le hh)

/-- Take the wall whose normal has the sign opposite to the signed coordinate.
At zero its contribution to the quotient is zero; the choice is immaterial. -/
noncomputable def chosenWall (Wplus Wminus b : ℝ) : ℝ :=
  if b<0 then Wplus else Wminus

noncomputable def signChoice (b : ℝ) : ℝ := if b<0 then -1 else 1

private theorem signChoice_mul_self (b : ℝ) : signChoice b*b = |b| := by
  unfold signChoice
  by_cases h : b<0
  · simp [h,abs_of_neg h]
  · simp [h,abs_of_nonneg (le_of_not_gt h)]

/-- A wrong sign contributes a nonpositive term. The sign-correct coefficient
gives a nonnegative term even if the base has no central symmetry. -/
theorem chosen_wall_comparison {K Wplus Wminus b a : ℝ}
    (hplus : 0 ≤ K-Wplus) (hminus : 0 ≤ K-Wminus) :
    (K-chosenWall Wplus Wminus b)*signChoice b*a ≤
      (K-chosenWall Wplus Wminus a)*|a| := by
  unfold chosenWall signChoice
  by_cases hb : b<0 <;> by_cases ha : a<0
  · simp only [ite_eq_left hb,ite_eq_left ha,abs_of_neg ha]
    nlinarith only
  · simp only [ite_eq_left hb,ite_eq_right ha,abs_of_nonneg (le_of_not_gt ha)]
    have hs := mul_nonneg hplus (le_of_not_gt ha)
    have ht := mul_nonneg hminus (le_of_not_gt ha)
    nlinarith only [hs,ht]
  · simp only [ite_eq_right hb,ite_eq_left ha,abs_of_neg ha]
    have hs := mul_nonpos_of_nonneg_of_nonpos hplus ha.le
    have ht := mul_nonpos_of_nonneg_of_nonpos hminus ha.le
    nlinarith only [hs,ht]
  · simp only [ite_eq_right hb,ite_eq_right ha,abs_of_nonneg (le_of_not_gt ha),mul_one,le_refl]

theorem chosen_wall_interval {K Wplus Wminus b : ℝ}
    (hKlo : 17/10 ≤ K) (hKhi : K ≤ 1763/1000)
    (hplus : 1 ≤ Wplus ∧ Wplus ≤ 109/100)
    (hminus : 1 ≤ Wminus ∧ Wminus ≤ 109/100) :
    61/100 ≤ K-chosenWall Wplus Wminus b ∧ K-chosenWall Wplus Wminus b ≤ 763/1000 := by
  unfold chosenWall
  split
  · constructor <;> linarith only [hKlo,hKhi,hplus.1,hplus.2]
  · constructor <;> linarith only [hKlo,hKhi,hminus.1,hminus.2]

/-- The sign loss in the transverse planar quotient is paid only on the
negative entries. -/
theorem sign_choice_lower_bound {k e b : ℝ} (hlo : 61/100 ≤ k) (hhi : k ≤ 763/1000)
    (he : 0 ≤ e) :
    (61/100)*e-(1526/1000)*negativeWeight e b ≤ k*signChoice b*e := by
  unfold negativeWeight signChoice
  by_cases hb : b<0
  · simp only [ite_eq_left hb]
    nlinarith only [mul_le_mul_of_nonneg_right hhi he,he]
  · simp only [ite_eq_right hb]
    simpa only [mul_zero,sub_zero,mul_one] using mul_le_mul_of_nonneg_right hlo he

/-- Recover the entire raw signed upper bound in the manuscript from the
base-plane wall supports, their projected-wall lower bounds, and the
planar quotient in the actual direction a. -/
theorem signed_side_wall_to_raw
    {K p x δ d e₁ e₂ a₁ a₂ b₁ b₂ H₁ H₂ H₃ W₁p W₁m W₂p W₂m h : ℝ}
    (hKlo : 17/10 ≤ K) (hKhi : K ≤ 1763/1000)
    (hp : 0 ≤ p) (hδ : 0 ≤ δ) (hd : 0 ≤ d)
    (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (hes : 1 ≤ e₁+e₂)
    (hb₁ : b₁=a₁-δ*d*e₁) (hb₂ : b₂=a₂-δ*d*e₂)
    (hW₁p : 1 ≤ W₁p ∧ W₁p ≤ 109/100) (hW₁m : 1 ≤ W₁m ∧ W₁m ≤ 109/100)
    (hW₂p : 1 ≤ W₂p ∧ W₂p ≤ 109/100) (hW₂m : 1 ≤ W₂m ∧ W₂m ≤ 109/100)
    (hWall₁ : 0<d → p ≤ H₁)
    (hWall₂ : chosenWall W₁p W₁m b₁-(109/100)*δ*e₁ ≤ H₂)
    (hWall₃ : chosenWall W₂p W₂m b₂-(109/100)*δ*e₂ ≤ H₃)
    (hquot : (K-chosenWall W₁p W₁m a₁)*|a₁|+(K-chosenWall W₂p W₂m a₂)*|a₂| ≤ h) :
    let Q := negativeWeight e₁ b₁+negativeWeight e₂ b₂
    let E := e₁*|b₁|+e₂*|b₂|
    wallSum K x (p*e₁) (p*e₂) (p*d) |b₁| |b₂| H₁ H₂ H₃-h ≤
      p*d*(K*(1-x/2)-p)+δ*d*(-61/100+(1526/1000)*Q)+((109/100)*δ-K*p/2)*E := by
  let Q := negativeWeight e₁ b₁+negativeWeight e₂ b₂
  let E := e₁*|b₁|+e₂*|b₂|
  let k₁ := K-chosenWall W₁p W₁m b₁
  let k₂ := K-chosenWall W₂p W₂m b₂
  let j₁ := signChoice b₁
  let j₂ := signChoice b₂
  have ha₁ : k₁*j₁*a₁ ≤ (K-chosenWall W₁p W₁m a₁)*|a₁| :=
    chosen_wall_comparison (by linarith only [hKlo,hW₁p.2]) (by linarith only [hKlo,hW₁m.2])
  have ha₂ : k₂*j₂*a₂ ≤ (K-chosenWall W₂p W₂m a₂)*|a₂| :=
    chosen_wall_comparison (by linarith only [hKlo,hW₂p.2]) (by linarith only [hKlo,hW₂m.2])
  obtain ⟨hk₁lo,hk₁hi⟩ := chosen_wall_interval (b := b₁) hKlo hKhi hW₁p hW₁m
  obtain ⟨hk₂lo,hk₂hi⟩ := chosen_wall_interval (b := b₂) hKlo hKhi hW₂p hW₂m
  have hs₁ : (61/100)*e₁-(1526/1000)*negativeWeight e₁ b₁ ≤ k₁*j₁*e₁ :=
    sign_choice_lower_bound hk₁lo hk₁hi he₁
  have hs₂ : (61/100)*e₂-(1526/1000)*negativeWeight e₂ b₂ ≤ k₂*j₂*e₂ :=
    sign_choice_lower_bound hk₂lo hk₂hi he₂
  have hs : (61/100)-(1526/1000)*Q ≤ k₁*j₁*e₁+k₂*j₂*e₂ := by
    dsimp only [Q]
    linarith only [hs₁,hs₂,hes]
  have heq : k₁*|b₁|+k₂*|b₂| = k₁*j₁*a₁+k₂*j₂*a₂-δ*d*(k₁*j₁*e₁+k₂*j₂*e₂) := by
    rw [← signChoice_mul_self b₁,← signChoice_mul_self b₂]
    change k₁*(j₁*b₁)+k₂*(j₂*b₂)=_
    rw [hb₁,hb₂]
    ring
  have hdδ : 0 ≤ δ*d := mul_nonneg hδ hd
  have htrans : k₁*|b₁|+k₂*|b₂| ≤ h+δ*d*(-61/100+(1526/1000)*Q) := by
    have hh := mul_le_mul_of_nonneg_left hs hdδ
    nlinarith only [ha₁,ha₂,hquot,hh,heq]
  have hpd : (p*d)*p ≤ (p*d)*H₁ := by
    by_cases hdp : 0<d
    · exact mul_le_mul_of_nonneg_left (hWall₁ hdp) (mul_nonneg hp hd)
    · have hdz := le_antisymm (le_of_not_gt hdp) hd
      simp [hdz]
  have htw₁ := mul_le_mul_of_nonneg_left hWall₂ (abs_nonneg b₁)
  have htw₂ := mul_le_mul_of_nonneg_left hWall₃ (abs_nonneg b₂)
  have hwall : wallSum K x (p*e₁) (p*e₂) (p*d) |b₁| |b₂| H₁ H₂ H₃ ≤
      p*d*(K*(1-x/2)-p)+k₁*|b₁|+k₂*|b₂|+((109/100)*δ-K*p/2)*E := by
    unfold wallSum
    dsimp only [k₁,k₂,E]
    nlinarith only [hpd,htw₁,htw₂]
  change wallSum K x (p*e₁) (p*e₂) (p*d) |b₁| |b₂| H₁ H₂ H₃-h ≤
      p*d*(K*(1-x/2)-p)+δ*d*(-61/100+(1526/1000)*Q)+((109/100)*δ-K*p/2)*E
  linarith only [hwall,htrans]

/-- Complete thick small-p branch, subject to explicitly supplied wall
support and planar quotient inequalities. No sign case of b is assumed. -/
theorem nonagon_side_small_thick_wall
    {K p x δ d e₁ e₂ a₁ a₂ b₁ b₂ H₁ H₂ H₃ W₁p W₁m W₂p W₂m h : ℝ}
    (hKlo : 17/10 ≤ K) (hKhi : K ≤ 1763/1000)
    (hp : 0 < p) (hps : p ≤ 566/1000) (hx : 0 < x)
    (hn : x^2+p^2=1) (hδ : δ=1-x) (hd : 0 ≤ d)
    (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (he : e₁^2+e₂^2=1)
    (ha : a₁^2+a₂^2=1) (hdot : d=e₁*a₁+e₂*a₂)
    (hb₁ : b₁=a₁-δ*d*e₁) (hb₂ : b₂=a₂-δ*d*e₂)
    (hthick₁ : 1/3 ≤ |b₁|) (hthick₂ : 1/3 ≤ |b₂|)
    (hW₁p : 1 ≤ W₁p ∧ W₁p ≤ 109/100) (hW₁m : 1 ≤ W₁m ∧ W₁m ≤ 109/100)
    (hW₂p : 1 ≤ W₂p ∧ W₂p ≤ 109/100) (hW₂m : 1 ≤ W₂m ∧ W₂m ≤ 109/100)
    (hWall₁ : 0<d → p ≤ H₁)
    (hWall₂ : chosenWall W₁p W₁m b₁-(109/100)*δ*e₁ ≤ H₂)
    (hWall₃ : chosenWall W₂p W₂m b₂-(109/100)*δ*e₂ ≤ H₃)
    (hquot : (K-chosenWall W₁p W₁m a₁)*|a₁|+(K-chosenWall W₂p W₂m a₂)*|a₂| ≤ h) :
    wallSum K x (p*e₁) (p*e₂) (p*d) |b₁| |b₂| H₁ H₂ H₃ < h := by
  have hx1 : x ≤ 1 := by
    apply (sq_le_sq₀ hx.le zero_le_one).1
    nlinarith only [hn,sq_nonneg p]
  have hδ0 : 0 ≤ δ := by linarith only [hδ,hx1]
  have hKp : K*p ≤ 1 := by
    have hh := mul_le_mul hKhi hps hp.le (by norm_num : (0:ℝ) ≤ 1763/1000)
    linarith only [hh]
  have hes : 1 ≤ e₁+e₂ := by
    apply (sq_le_sq₀ zero_le_one (add_nonneg he₁ he₂)).1
    nlinarith only [he,mul_nonneg he₁ he₂]
  have hd1 : d ≤ 1 := by
    nlinarith only [he,ha,hdot,sq_nonneg (e₁-a₁),sq_nonneg (e₂-a₂)]
  have hproj : e₁*b₁+e₂*b₂=x*d := calc
    _ = (e₁*a₁+e₂*a₂)-δ*d*(e₁^2+e₂^2) := by rw [hb₁,hb₂]; ring
    _ = _ := by rw [←hdot,he,hδ]; ring
  exact nonagon_side_small_thick hKlo hKp hx hx1 hp hps hδ hn hd hd1 he₁ he₂ he
    hthick₁ hthick₂ hproj
    (signed_side_wall_to_raw hKlo hKhi hp.le hδ0 hd he₁ he₂ hes hb₁ hb₂
      hW₁p hW₁m hW₂p hW₂m hWall₁ hWall₂ hWall₃ hquot)

/-- All three tilted SIDE branches, on the scalar entries of Jv.
The wall supports are provided through the disc, the projected-wall
Lipschitz estimates, and the planar quotient. -/
theorem nonagon_side_wall_strict
    {K p x δ d e₁ e₂ a₁ a₂ b₁ b₂ H₁ H₂ H₃ W₁p W₁m W₂p W₂m h : ℝ}
    (hKlo : 17/10 ≤ K) (hKhi : K ≤ 1763/1000)
    (hp : 0 < p) (hx : 0 < x) (hn : x^2+p^2=1) (hδ : δ=1-x)
    (he₂ : 0 ≤ e₂) (hee : e₂ ≤ e₁) (he : e₁^2+e₂^2=1) (hxe : p*e₁ ≤ x)
    (ha : a₁^2+a₂^2=1) (hdot : d=e₁*a₁+e₂*a₂) (hd : 0 ≤ d)
    (hb₁ : b₁=a₁-δ*d*e₁) (hb₂ : b₂=a₂-δ*d*e₂)
    (hdisc₁ : Real.sqrt (1-x^2) ≤ H₁) (hdisc₂ : Real.sqrt (1-(p*e₁)^2) ≤ H₂)
    (hdisc₃ : Real.sqrt (1-(p*e₂)^2) ≤ H₃) (hh : 1 ≤ h)
    (hW₁p : 1 ≤ W₁p ∧ W₁p ≤ 109/100) (hW₁m : 1 ≤ W₁m ∧ W₁m ≤ 109/100)
    (hW₂p : 1 ≤ W₂p ∧ W₂p ≤ 109/100) (hW₂m : 1 ≤ W₂m ∧ W₂m ≤ 109/100)
    (hWall₂ : chosenWall W₁p W₁m b₁-(109/100)*δ*e₁ ≤ H₂)
    (hWall₃ : chosenWall W₂p W₂m b₂-(109/100)*δ*e₂ ≤ H₃)
    (hquot : (K-chosenWall W₁p W₁m a₁)*|a₁|+(K-chosenWall W₂p W₂m a₂)*|a₂| ≤ h) :
    wallSum K x (p*e₁) (p*e₂) (p*d) |b₁| |b₂| H₁ H₂ H₃ < h := by
  have he₁ := he₂.trans hee
  have hN : (p*e₁)^2+(p*e₂)^2=p^2 := by linear_combination p^2*he
  have hunit : (p*d)^2+|b₁|^2+|b₂|^2=1 := by
    rw [sq_abs,sq_abs,hb₁,hb₂]
    calc
      _ = p^2*d^2+(a₁^2+a₂^2)-2*δ*d*(e₁*a₁+e₂*a₂)+(δ*d)^2*(e₁^2+e₂^2) := by ring
      _ = _ := by rw [ha,←hdot,he,hδ]; linear_combination d^2*hn
  have hproj : e₁*b₁+e₂*b₂=x*d := calc
    _ = (e₁*a₁+e₂*a₂)-δ*d*(e₁^2+e₂^2) := by rw [hb₁,hb₂]; ring
    _ = _ := by rw [←hdot,he,hδ]; ring
  have hortho : x*(p*d) ≤ (p*e₁)*|b₁|+(p*e₂)*|b₂| := by
    have hm₁ := mul_le_mul_of_nonneg_left (le_abs_self b₁) (mul_nonneg hp.le he₁)
    have hm₂ := mul_le_mul_of_nonneg_left (le_abs_self b₂) (mul_nonneg hp.le he₂)
    have hh' := congrArg (fun s => p*s) hproj
    nlinarith only [hm₁,hm₂,hh']
  have hu := mul_nonneg hp.le hd
  have hWall₁ (_ : 0<d) : p ≤ H₁ := by
    rwa [show 1-x^2=p^2 by linarith only [hn],Real.sqrt_sq hp.le] at hdisc₁
  by_cases hlarge : (566/1000:ℝ) ≤ p
  · have haxis : x^2+(p*e₁)^2+(p*e₂)^2=1 := by linarith only [hN,hn]
    have hp2 : (566/1000:ℝ)^2 ≤ (p*e₁)^2+(p*e₂)^2 := by
      rw [hN]
      exact pow_le_pow_left₀ (by norm_num) hlarge 2
    exact nonagon_side_large_wall hKhi (mul_nonneg hp.le he₂)
      (mul_le_mul_of_nonneg_left hee hp.le) hxe haxis hp2 hu (abs_nonneg _) (abs_nonneg _)
      hunit hdisc₁ hdisc₂ hdisc₃ hh
  · have hps := le_of_not_ge hlarge
    by_cases hthin : |b₁| ≤ 1/3 ∨ |b₂| ≤ 1/3
    · exact nonagon_side_small_thin_wall hKlo hKhi hx (mul_nonneg hp.le he₁)
        (mul_nonneg hp.le he₂) hp.le hps hn hN.symm hu (abs_nonneg _) (abs_nonneg _)
        hortho hunit hthin hdisc₁ hdisc₂ hdisc₃ hh
    · have hthick₁ : 1/3 ≤ |b₁| := (lt_of_not_ge (fun h => hthin (Or.inl h))).le
      have hthick₂ : 1/3 ≤ |b₂| := (lt_of_not_ge (fun h => hthin (Or.inr h))).le
      exact nonagon_side_small_thick_wall hKlo hKhi hp hps hx hn hδ hd he₁ he₂ he ha hdot hb₁ hb₂
        hthick₁ hthick₂ hW₁p hW₁m hW₂p hW₂m hWall₁ hWall₂ hWall₃ hquot

/-- Degenerate un-tilted case. The first wall has zero weight, and the
quotient alone bounds the two transverse walls. -/
theorem nonagon_side_axis_wall {K a₁ a₂ H₁ H₂ H₃ W₁p W₁m W₂p W₂m h : ℝ}
    (hWall₂ : chosenWall W₁p W₁m a₁ ≤ H₂)
    (hWall₃ : chosenWall W₂p W₂m a₂ ≤ H₃)
    (hquot : (K-chosenWall W₁p W₁m a₁)*|a₁|+(K-chosenWall W₂p W₂m a₂)*|a₂| ≤ h) :
    wallSum K 1 0 0 0 |a₁| |a₂| H₁ H₂ H₃ ≤ h := by
  have hm₂ := mul_le_mul_of_nonneg_left hWall₂ (abs_nonneg a₁)
  have hm₃ := mul_le_mul_of_nonneg_left hWall₃ (abs_nonneg a₂)
  unfold wallSum
  nlinarith only [hm₂,hm₃,hquot]

#print axioms side_disc_wall_upper
#print axioms nonagon_side_large_wall
#print axioms nonagon_side_small_thin_wall
#print axioms chosen_wall_comparison
#print axioms chosen_wall_interval
#print axioms sign_choice_lower_bound
#print axioms signed_side_wall_to_raw
#print axioms nonagon_side_small_thick_wall
#print axioms nonagon_side_wall_strict
#print axioms nonagon_side_axis_wall

end PackLean.TS1.WkSide

