import PackLean.TS1.Cyl8Fourth

namespace PackLean.TS1

open Real
noncomputable section

private theorem cyl8_fourth_component {ρ L t : ℝ} (hρ : 0 < ρ)
    (hL : L ≤ cyl8LongThreshold ρ) (ht0 : 0 ≤ t) (ht : t < 1)
    (hw : ρ*√(1-t^2)+L/2*t ≤ L/2) : √3*t ≤ 1 := by
  have hb : 0 < 1-t := sub_pos.mpr ht
  have h1 : ρ*√(1-t^2) ≤ (L/2)*(1-t) := by nlinarith only [hw]
  unfold cyl8LongThreshold at hL
  have h2 := mul_le_mul_of_nonneg_right hL hb.le
  have h3 : √(1-t^2) ≤ √(2+√3)*(1-t) := by
    by_contra! hh
    have hh' := mul_lt_mul_of_pos_left hh hρ
    nlinarith only [h1,h2,hh']
  have h4 := pow_le_pow_left₀ (sqrt_nonneg _) h3 2
  have hnn : 0 ≤ 1-t^2 := by
    nlinarith only [mul_nonneg hb.le (show 0 ≤ 1+t by linarith)]
  rw [Real.sq_sqrt hnn,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (2+√3:ℝ))] at h4
  have h5 : 1+t ≤ (2+√3)*(1-t) := by
    by_contra! hh
    have hh' := mul_lt_mul_of_pos_left hh hb
    nlinarith only [h4,hh']
  have hsq : (√(3:ℝ))^2=3 := Real.sq_sqrt (by norm_num)
  have he := congrArg (fun z : ℝ => z*t) hsq
  by_contra! hbad
  have hpos := mul_pos (show (0:ℝ) < 1+√3 by positivity) (sub_pos.mpr hbad)
  nlinarith only [h5,he,hpos]

/-- Scalar fourth-branch rigidity at side s=L. A unit axis fitting
all three coordinate width tests is a coordinate direction, or
at the threshold alone its three absolute components are 1/sqrt(3). -/
theorem cyl8_fourth_orientation {ρ L : ℝ} (hρ : 0 < ρ)
    (hL : L ≤ cyl8LongThreshold ρ) (a : Fin 3 → ℝ)
    (ha : a 0^2+a 1^2+a 2^2=1)
    (hw : ∀ i, cyl8Width ρ L (a i) ≤ L/2) :
    (∃ i, |a i|=1) ∨
      (L=cyl8LongThreshold ρ ∧ ∀ i, |a i|=1/√3) := by
  by_cases haxis : ∃ i, |a i|=1
  · exact Or.inl haxis
  · right
    have h3 : (√(3:ℝ))^2=3 := Real.sq_sqrt (by norm_num)
    have h3p : 0 < √(3:ℝ) := by positivity
    have hs (i : Fin 3) : a i^2 ≤ 1 := by
      fin_cases i
      · change a 0^2 ≤ 1; nlinarith only [ha,sq_nonneg (a 1),sq_nonneg (a 2)]
      · change a 1^2 ≤ 1; nlinarith only [ha,sq_nonneg (a 0),sq_nonneg (a 2)]
      · change a 2^2 ≤ 1; nlinarith only [ha,sq_nonneg (a 0),sq_nonneg (a 1)]
    have hlt (i : Fin 3) : |a i| < 1 := by
      exact lt_of_le_of_ne (abs_le_of_sq_le_sq (by simpa using hs i) (by norm_num))
        (fun e => haxis ⟨i,e⟩)
    have hcomp (i : Fin 3) : √3*|a i| ≤ 1 := by
      apply cyl8_fourth_component hρ hL (abs_nonneg _) (hlt i)
      simpa only [sq_abs,cyl8Width] using hw i
    have hsq (i : Fin 3) : 3*(a i)^2 ≤ 1 := by
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ √3*|a i|) (hcomp i) 2
      rwa [mul_pow,h3,sq_abs,one_pow] at h
    have heq (i : Fin 3) : (a i)^2 = 1/3 := by
      fin_cases i
      · change a 0^2 = (1:ℝ)/3; linarith only [ha,hsq 0,hsq 1,hsq 2]
      · change a 1^2 = (1:ℝ)/3; linarith only [ha,hsq 0,hsq 1,hsq 2]
      · change a 2^2 = (1:ℝ)/3; linarith only [ha,hsq 0,hsq 1,hsq 2]
    have hprod (i : Fin 3) : √3*|a i|=1 := by
      apply le_antisymm (hcomp i)
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,h3,sq_abs,heq i]
      norm_num
    refine ⟨?_,fun i => ?_⟩
    · let t := |a 0|
      have ht : t<1 := hlt 0
      have hb : 0<1-t := sub_pos.mpr ht
      have hch := cyl8_chord_long ht.le (le_of_eq (hprod 0).symm)
      have hch' := mul_le_mul_of_nonneg_left hch hρ.le
      have hwa : ρ*√(1-t^2)+L/2*t ≤ L/2 := by
        dsimp only [t]
        simpa only [sq_abs,cyl8Width] using hw 0
      apply le_antisymm hL
      by_contra! hn
      have hn' := mul_lt_mul_of_pos_right hn hb
      unfold cyl8LongThreshold at hn'
      nlinarith only [hwa,hch',hn']
    · apply (eq_div_iff h3p.ne').2
      simpa only [mul_comm] using hprod i

#print axioms cyl8_fourth_orientation
end
end PackLean.TS1

