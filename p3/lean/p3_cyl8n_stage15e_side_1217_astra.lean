import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! CYL8N 15e: scalar nonagon SIDE estimates with exact rational constants.
The support-function geometry giving F ≤ ∑ uᵢf(aᵢ) is not imported. -/
namespace PackLean.TS1.WkSide

noncomputable def f (K t : ℝ) : ℝ := K*(1-t/2)-Real.sqrt (1-t^2)

private noncomputable def G (K C t : ℝ) : ℝ :=
  1-t^2-(K*(1-t/2)-C)^2

/-- Squaring the desired radical inequality produces a concave quadratic.
Endpoint positivity propagates by an explicit chord identity. -/
private theorem radical_square_on_interval {K C a b t : ℝ}
    (hab : a < b) (hat : a ≤ t) (htb : t ≤ b)
    (ha : 0 ≤ G K C a) (hb : 0 ≤ G K C b) : 0 ≤ G K C t := by
  have h0 := mul_nonneg (sub_nonneg.mpr htb) ha
  have h1 := mul_nonneg (sub_nonneg.mpr hat) hb
  have h2 := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 1+(K/2)^2) (sub_nonneg.mpr hab.le))
    (mul_nonneg (sub_nonneg.mpr hat) (sub_nonneg.mpr htb))
  have he : (b-a)*G K C t = (b-t)*G K C a + (t-a)*G K C b +
      (1+(K/2)^2)*(b-a)*((t-a)*(b-t)) := by unfold G; ring
  have hprod : 0 ≤ (b-a)*G K C t := by linarith only [h0,h1,h2,he]
  exact nonneg_of_mul_nonneg_right hprod (sub_pos.mpr hab)

private theorem radical_sq_to_f {K K₀ C a b t : ℝ}
    (hK : K ≤ K₀) (hab : a < b) (hat : a ≤ t) (htb : t ≤ b) (hb1 : b ≤ 1)
    (ha : 0 ≤ G K₀ C a) (hb : 0 ≤ G K₀ C b) : f K t ≤ C := by
  have hs := radical_square_on_interval hab hat htb ha hb
  unfold G at hs
  have hr : K₀*(1-t/2)-C ≤ Real.sqrt (1-t^2) :=
    Real.le_sqrt_of_sq_le (by linarith only [hs])
  have hmul := mul_le_mul_of_nonneg_right hK (show 0 ≤ 1-t/2 by linarith)
  unfold f
  linarith only [hr,hmul]

theorem nonagon_fx {K x : ℝ} (hK : K ≤ 1763/1000) (ha : 577/1000 ≤ x)
    (hb : x ≤ 825/1000) : f K x ≤ 471/1000 :=
  radical_sq_to_f hK (by norm_num) ha hb (by norm_num) (by norm_num [G]) (by norm_num [G])

theorem nonagon_fy {K y : ℝ} (hK : K ≤ 1763/1000) (ha : 4/10 ≤ y)
    (hb : y ≤ 708/1000) : f K y ≤ 494/1000 :=
  radical_sq_to_f hK (by norm_num) ha hb (by norm_num) (by norm_num [G]) (by norm_num [G])

theorem nonagon_fy_tiny_z {K y : ℝ} (hK : K ≤ 1763/1000) (ha : 56/100 ≤ y)
    (hb : y ≤ 708/1000) : f K y ≤ 441/1000 :=
  radical_sq_to_f hK (by norm_num) ha hb (by norm_num) (by norm_num [G]) (by norm_num [G])

theorem nonagon_fz {K z : ℝ} (hK : K ≤ 1763/1000) (ha : 5/100 ≤ z)
    (hb : z ≤ 708/1000) : f K z ≤ 721/1000 :=
  radical_sq_to_f hK (by norm_num) ha hb (by norm_num) (by norm_num [G]) (by norm_num [G])

theorem nonagon_fz_tiny {K z : ℝ} (hK : K ≤ 1763/1000) (ha : 0 ≤ z)
    (hb : z ≤ 708/1000) : f K z ≤ 763/1000 :=
  radical_sq_to_f hK (by norm_num) ha hb (by norm_num) (by norm_num [G]) (by norm_num [G])

/-- Young's inequality applied coordinatewise suffices here instead of
introducing another square root in the Cauchy--Schwarz constant. -/
theorem dot_lt_one {u v w A B C : ℝ} (hu : u^2+v^2+w^2=1)
    (hABC : A^2+B^2+C^2<1) : u*A+v*B+w*C < 1 := by
  nlinarith only [hu,hABC,sq_nonneg (u-A),sq_nonneg (v-B),sq_nonneg (w-C)]

/-- Complete large-p scalar branch of §8.3. Takes only the unit axis and the
unit absolute wall-weight vector, not the endpoint estimates as hypotheses. -/
theorem nonagon_side_large {K x y z u v w : ℝ} (hK : K ≤ 1763/1000)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x)
    (ha : x^2+y^2+z^2=1) (hp : (566/1000:ℝ)^2 ≤ y^2+z^2)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hunit : u^2+v^2+w^2=1) :
    u*f K x+v*f K y+w*f K z < 1 := by
  have hy := hz.trans hzy
  have hx := hy.trans hyx
  have hsxy := pow_le_pow_left₀ hy hyx 2
  have hsyz := pow_le_pow_left₀ hz hzy 2
  have hxl : (577/1000:ℝ) ≤ x := by
    by_contra! hn
    have hsq := pow_le_pow_left₀ hx hn.le 2
    nlinarith only [hsq,hsxy,hsyz,ha]
  have hxh : x ≤ 825/1000 := by
    by_contra! hn
    have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 825/1000) hn.le 2
    nlinarith only [hsq,hp,ha]
  have hyl : (4/10:ℝ) ≤ y := by
    by_contra! hn
    have hsq := pow_le_pow_left₀ hy hn.le 2
    nlinarith only [hsq,hsyz,hp]
  have hyh : y ≤ 708/1000 := by
    by_contra! hn
    have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 708/1000) hn.le 2
    nlinarith only [hsq,hsxy,ha,sq_nonneg z]
  have h1 := mul_le_mul_of_nonneg_left (nonagon_fx hK hxl hxh) hu
  by_cases hsmall : z ≤ 5/100
  · have hy56 : (56/100:ℝ) ≤ y := by
      by_contra! hn
      have hs := pow_le_pow_left₀ hy hn.le 2
      have hsz := pow_le_pow_left₀ hz hsmall 2
      nlinarith only [hs,hsz,hp]
    have h2 := mul_le_mul_of_nonneg_left (nonagon_fy_tiny_z hK hy56 hyh) hv
    have h3 := mul_le_mul_of_nonneg_left (nonagon_fz_tiny hK hz (hzy.trans hyh)) hw
    have he := dot_lt_one hunit
      (by norm_num : (471/1000:ℝ)^2+(441/1000)^2+(763/1000)^2<1)
    linarith only [h1,h2,h3,he]
  · have h2 := mul_le_mul_of_nonneg_left (nonagon_fy hK hyl hyh) hv
    have h3 := mul_le_mul_of_nonneg_left (nonagon_fz hK (le_of_not_ge hsmall) (hzy.trans hyh)) hw
    have he := dot_lt_one hunit
      (by norm_num : (471/1000:ℝ)^2+(494/1000)^2+(721/1000)^2<1)
    linarith only [h1,h2,h3,he]

/-- The small-p radical estimate in §8.3, before applying orthogonality.
The proof rationalizes only once and covers t=0 without a division by t. -/
theorem side_small_pair {K x p t : ℝ} (hx : 0 < x) (ht : 0 ≤ t)
    (htp : t ≤ p) (hn : x^2+p^2=1) (hKp : K*p ≤ 1) :
    f K t + (t/x)*f K x ≤ K-1 := by
  let s := Real.sqrt (1-t^2)
  have hp := ht.trans htp
  have hsq := pow_le_pow_left₀ ht htp 2
  have hxs : x ≤ s := Real.le_sqrt_of_sq_le (by linarith only [hsq,hn])
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s^2=1-t^2 := Real.sq_sqrt (by nlinarith only [hsq,hn,sq_nonneg x])
  have hrad : Real.sqrt (1-x^2)=p := by
    rw [show 1-x^2=p^2 by linarith only [hn],Real.sqrt_sq hp]
  have hsDen : 0 < 1+s := by linarith
  have hxDen : 0 < 1+x := by linarith
  have hrat : 1-s = t^2/(1+s) := (eq_div_iff hsDen.ne').2 (by nlinarith only [hs2])
  have hrat' : 1-s ≤ t*p/(1+x) := by
    rw [hrat]
    have htp' : t^2 ≤ t*p := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left htp ht
    exact (div_le_div_of_nonneg_left (sq_nonneg t) hxDen (by linarith only [hxs])).trans
      ((div_le_div_iff_of_pos_right hxDen).2 htp')
  have hcoef : p/(1+x)+(K-p)/x-K = p*(K*p-1)/(x*(1+x)) := by
    apply (eq_div_iff (mul_ne_zero hx.ne' hxDen.ne')).2
    calc
      _ = K-K*x^2-p := by field_simp [hx.ne',hxDen.ne']; ring
      _ = _ := by linear_combination -K*hn
  calc
    _ = K-1+(1-s)+t*((K-p)/x-K) := by
      unfold f
      rw [hrad]
      change K*(1-t/2)-s+t/x*(K*(1-x/2)-p)=_
      field_simp [hx.ne']
      ring
    _ ≤ K-1+t*(p/(1+x)+(K-p)/x-K) := by
      rw [show K-1+t*(p/(1+x)+(K-p)/x-K)=K-1+t*p/(1+x)+t*((K-p)/x-K) by ring]
      linarith only [hrat']
    _ ≤ K-1 := by
      rw [hcoef]
      have hn0 : p*(K*p-1)/(x*(1+x)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr hKp))
          (mul_nonneg hx.le hxDen.le)
      linarith only [mul_nonpos_of_nonneg_of_nonpos ht hn0]

theorem nonagon_side_small_thin {K x y z p u v w : ℝ}
    (hKlo : 17/10 ≤ K) (hKhi : K ≤ 1763/1000)
    (hx : 0 < x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hp : 0 ≤ p) (hps : p ≤ 566/1000)
    (hn : x^2+p^2=1) (hp2 : p^2=y^2+z^2)
    (hv : 0 ≤ v) (hw : 0 ≤ w)
    (ho : x*u ≤ y*v+z*w) (hunit : u^2+v^2+w^2=1)
    (hthin : v ≤ 1/3 ∨ w ≤ 1/3) :
    u*f K x+v*f K y+w*f K z < 1 := by
  have hK0 : 0 ≤ K := by linarith only [hKlo]
  have hKp : K*p ≤ 1 := by
    have hh := mul_le_mul hKhi hps hp (by norm_num : (0:ℝ) ≤ 1763/1000)
    linarith only [hh]
  have hyp : y ≤ p := by
    apply (sq_le_sq₀ hy hp).1
    nlinarith only [hp2,sq_nonneg z]
  have hzp : z ≤ p := by
    apply (sq_le_sq₀ hz hp).1
    nlinarith only [hp2,sq_nonneg y]
  have hx1 : x ≤ 1 := by
    apply (sq_le_sq₀ hx.le zero_le_one).1
    nlinarith only [hn,sq_nonneg p]
  have hfx : 0 ≤ f K x := by
    unfold f
    rw [show 1-x^2=p^2 by linarith only [hn],Real.sqrt_sq hp]
    have h := mul_nonneg hK0 (show 0 ≤ (1-x)/2 by linarith only [hx1])
    nlinarith only [h,hKlo,hps]
  have ho' : u ≤ (y*v+z*w)/x := (le_div_iff₀ hx).2 (by simpa only [mul_comm] using ho)
  have hmix : u*f K x+v*f K y+w*f K z ≤ (K-1)*(v+w) := by
    calc
      _ ≤ ((y*v+z*w)/x)*f K x + v*f K y + w*f K z := by
        linarith only [mul_le_mul_of_nonneg_right ho' hfx]
      _ = v*(f K y+(y/x)*f K x)+w*(f K z+(z/x)*f K x) := by ring
      _ ≤ v*(K-1)+w*(K-1) := add_le_add
        (mul_le_mul_of_nonneg_left (side_small_pair hx hy hyp hn hKp) hv)
        (mul_le_mul_of_nonneg_left (side_small_pair hx hz hzp hn hKp) hw)
      _ = _ := by ring
  have hsum : v+w ≤ 23/18 := by
    rcases hthin with h | h
    · nlinarith only [hunit,h,sq_nonneg u,sq_nonneg (v-1/3),sq_nonneg (w-1)]
    · nlinarith only [hunit,h,sq_nonneg u,sq_nonneg (w-1/3),sq_nonneg (v-1)]
  have hmain : (K-1)*(v+w) ≤ (763/1000)*(23/18) :=
    mul_le_mul (by linarith only [hKhi]) hsum (add_nonneg hv hw) (by norm_num)
  exact hmix.trans_lt (hmain.trans_lt (by norm_num))

/-- Small-p quantitative bound used to discard the adverse signed entries. -/
theorem nonagon_delta_le {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p)
    (hps : p ≤ 566/1000) (hn : x^2+p^2=1) : 1-x ≤ (32/100)*p := by
  have hx80 : (8/10:ℝ) ≤ x := by
    by_contra! hh
    have hqx := pow_le_pow_left₀ hx hh.le 2
    have hqp := pow_le_pow_left₀ hp hps 2
    nlinarith only [hqx,hqp,hn]
  have hden : 0 < 1+x := by positivity
  rw [show 1-x=p^2/(1+x) by apply (eq_div_iff hden.ne').2; nlinarith only [hn]]
  apply (div_le_iff₀ hden).2
  have hm := mul_nonneg hp (show 0 ≤ (32/100)*(1+x)-p by linarith only [hx80,hps])
  nlinarith only [hm]

/-- Algebraic identity relating the two displayed lines of the signed
small-p calculation with the updated nonagon constants. -/
theorem nonagon_side_remainder_identity {K p x δ d E Q : ℝ}
    (hδ : δ=1-x) (hn : x^2+p^2=1) :
    p*d*(K*(1-x/2)-p)+δ*d*(-61/100+(1526/1000)*Q)+((109/100)*δ-K*p/2)*E =
      δ*d*(K*p-1+(9/100)*x-61/100+(1526/1000)*Q) +
        ((109/100)*δ-K*p/2)*(E-x*d) := by
  subst δ
  linear_combination -d*hn

/-- Final strict sign of the nonagon signed coefficient. The geometric
premises about nonnegative e and the signed entries are made explicit as
Q ≤ 1, d ≤ 1, gap ≥ 2Q/3, and Q>0 or d>0. -/
theorem nonagon_side_signed_remainder {K p x δ d gap Q : ℝ}
    (hK : 17/10 ≤ K) (hKp : K*p ≤ 1) (hx : x ≤ 1)
    (hp : 0 < p) (hδ : 0 < δ) (hδp : δ ≤ (32/100)*p)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1)
    (hgap : (2/3)*Q ≤ gap) (hstrict : 0 < Q ∨ 0 < d) :
    δ*d*(K*p-1+(9/100)*x-61/100+(1526/1000)*Q) +
        ((109/100)*δ-K*p/2)*gap < 0 := by
  let B := K*p-1+(9/100)*x-61/100+(1526/1000)*Q
  let C := (109/100)*δ-K*p/2
  let t : ℝ := 85/100-(109/100)*(32/100)
  have ht : 0 < t := by norm_num [t]
  have hC : C ≤ -t*p := by
    have hKplo := mul_le_mul_of_nonneg_right hK hp.le
    dsimp only [C,t]
    linarith only [hKplo,hδp]
  have hgap0 : 0 ≤ gap := by linarith only [hgap,hQ0]
  change δ*d*B+C*gap<0
  by_cases hQ : Q=0
  · have hd : 0 < d := hstrict.resolve_left (by simp [hQ])
    have hB : B < 0 := by dsimp only [B]; rw [hQ]; linarith only [hKp,hx]
    have hneg : δ*d*B<0 := mul_neg_of_pos_of_neg (mul_pos hδ hd) hB
    have hnon : C*gap≤0 := mul_nonpos_of_nonpos_of_nonneg
      (hC.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith only [ht]) hp.le)) hgap0
    linarith only [hneg,hnon]
  · have hQp : 0 < Q := lt_of_le_of_ne hQ0 (Ne.symm hQ)
    have hB : B ≤ (1006/1000)*Q := by dsimp only [B]; linarith only [hKp,hx,hQ1]
    have hδd : δ*d ≤ (32/100)*p :=
      (mul_le_mul_of_nonneg_left hd1 hδ.le).trans (by simpa only [mul_one] using hδp)
    have hpos1 : 0 ≤ δ*d := mul_nonneg hδ.le hd0
    have hpos2 : 0 ≤ (1006/1000)*Q := by positivity
    have h1 := mul_le_mul_of_nonneg_left hB hpos1
    have h2 := mul_le_mul_of_nonneg_right hδd hpos2
    have h3 := mul_le_mul_of_nonneg_right hC hgap0
    have h4 : (-t*p)*gap ≤ (-t*p)*((2/3)*Q) :=
      mul_le_mul_of_nonpos_left hgap (mul_nonpos_of_nonpos_of_nonneg (by linarith only [ht]) hp.le)
    have hprod : 0 < p*Q := mul_pos hp hQp
    have h12 := h1.trans h2
    have h34 := h3.trans h4
    dsimp only [t] at h34
    nlinarith only [h12,h34,hprod]

noncomputable def negativeWeight (e b : ℝ) : ℝ := if b<0 then e else 0

private theorem signed_single (e b : ℝ) :
    e*|b| = e*b+2*negativeWeight e b*|b| := by
  unfold negativeWeight
  by_cases h : b<0
  · rw [ite_eq_left h,abs_of_neg h]; ring
  · rw [ite_eq_right h,abs_of_nonneg (le_of_not_gt h)]; ring

/-- The signed branch premises are consequences of the two planar entries,
not independent sign guesses. The perpendicular projection identity
e⋅b=xd and the minimum component size 1/3 are the only inputs on b. -/
theorem signed_planar_data {e₁ e₂ b₁ b₂ x d : ℝ}
    (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (hunit : e₁^2+e₂^2=1)
    (hb₁ : 1/3 ≤ |b₁|) (hb₂ : 1/3 ≤ |b₂|)
    (hx : 0 < x) (hd : 0 ≤ d) (hproj : e₁*b₁+e₂*b₂=x*d) :
    let Q := negativeWeight e₁ b₁+negativeWeight e₂ b₂
    let E := e₁*|b₁|+e₂*|b₂|
    0 ≤ Q ∧ Q ≤ 1 ∧ (2/3)*Q ≤ E-x*d ∧ (0 < Q ∨ 0 < d) := by
  let q₁ := negativeWeight e₁ b₁
  let q₂ := negativeWeight e₂ b₂
  let E := e₁*|b₁|+e₂*|b₂|
  have hsum : 0 < e₁+e₂ := by
    by_contra! h
    have h₁ : e₁=0 := by linarith only [he₁,he₂,h]
    have h₂ : e₂=0 := by linarith only [he₁,he₂,h]
    norm_num [h₁,h₂] at hunit
  have hle₁ : e₁ ≤ 1 := by
    apply (sq_le_sq₀ he₁ zero_le_one).1
    nlinarith only [hunit,sq_nonneg e₂]
  have hle₂ : e₂ ≤ 1 := by
    apply (sq_le_sq₀ he₂ zero_le_one).1
    nlinarith only [hunit,sq_nonneg e₁]
  have hnon₁ : 0 ≤ q₁ := by dsimp only [q₁,negativeWeight]; split <;> linarith
  have hnon₂ : 0 ≤ q₂ := by dsimp only [q₂,negativeWeight]; split <;> linarith
  have hnd : 0 ≤ x*d := mul_nonneg hx.le hd
  have hq : q₁+q₂ ≤ 1 := by
    dsimp only [q₁,q₂,negativeWeight]
    by_cases h₁ : b₁<0 <;> by_cases h₂ : b₂<0
    · have he : 0 < e₁ ∨ 0 < e₂ := by
        by_contra! hn
        linarith only [hsum,hn.1,hn.2]
      rcases he with he | he
      · linarith only [hproj,hnd,mul_neg_of_pos_of_neg he h₁,
          mul_nonpos_of_nonneg_of_nonpos he₂ h₂.le]
      · linarith only [hproj,hnd,mul_nonpos_of_nonneg_of_nonpos he₁ h₁.le,
          mul_neg_of_pos_of_neg he h₂]
    · simpa only [ite_eq_left h₁,ite_eq_right h₂,add_zero] using hle₁
    · simpa only [ite_eq_right h₁,ite_eq_left h₂,zero_add] using hle₂
    · simp only [ite_eq_right h₁,ite_eq_right h₂,add_zero,zero_le_one]
  have hid : E-x*d=2*q₁*|b₁|+2*q₂*|b₂| := by
    have h₁ := signed_single e₁ b₁
    have h₂ := signed_single e₂ b₂
    change e₁*|b₁|=e₁*b₁+2*q₁*|b₁| at h₁
    change e₂*|b₂|=e₂*b₂+2*q₂*|b₂| at h₂
    dsimp only [E]
    linarith only [h₁,h₂,hproj]
  have hg : (2/3)*(q₁+q₂) ≤ E-x*d := by
    linarith only [hid,mul_le_mul_of_nonneg_left hb₁ hnon₁,mul_le_mul_of_nonneg_left hb₂ hnon₂]
  refine ⟨add_nonneg hnon₁ hnon₂,hq,hg,?_⟩
  by_cases H : 0 < q₁+q₂
  · exact Or.inl H
  · right
    have hq₁ : q₁=0 := by linarith only [le_of_not_gt H,hnon₁,hnon₂]
    have hq₂ : q₂=0 := by linarith only [le_of_not_gt H,hnon₁,hnon₂]
    have he : 0 < E := by
      have hm₁ := mul_le_mul_of_nonneg_left hb₁ he₁
      have hm₂ := mul_le_mul_of_nonneg_left hb₂ he₂
      dsimp only [E]
      linarith only [hm₁,hm₂,hsum]
    rw [hq₁,hq₂] at hid
    by_contra! h
    linarith only [he,hid,mul_nonpos_of_nonneg_of_nonpos hx.le h]

/-- The signed remainder bound applied with explicit (e,b) components. -/
theorem nonagon_side_small_thick {K p x δ d e₁ e₂ b₁ b₂ F h : ℝ}
    (hK : 17/10 ≤ K) (hKp : K*p ≤ 1) (hx : 0 < x) (hx1 : x ≤ 1)
    (hp : 0 < p) (hps : p ≤ 566/1000)
    (hδ : δ=1-x) (hn : x^2+p^2=1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (hunit : e₁^2+e₂^2=1)
    (hb₁ : 1/3 ≤ |b₁|) (hb₂ : 1/3 ≤ |b₂|)
    (hproj : e₁*b₁+e₂*b₂=x*d)
    (hF : let Q := negativeWeight e₁ b₁+negativeWeight e₂ b₂
          let E := e₁*|b₁|+e₂*|b₂|
          F-h ≤ p*d*(K*(1-x/2)-p)+δ*d*(-61/100+(1526/1000)*Q)+((109/100)*δ-K*p/2)*E) :
    F < h := by
  let Q := negativeWeight e₁ b₁+negativeWeight e₂ b₂
  let E := e₁*|b₁|+e₂*|b₂|
  have hδ0 : 0 < δ := by
    by_contra! h
    have h₁ : x=1 := by linarith only [hδ,hx1,h]
    rw [h₁] at hn
    nlinarith only [hn,sq_pos_of_pos hp]
  have hδp : δ ≤ (32/100)*p := by rw [hδ]; exact nonagon_delta_le hx.le hp.le hps hn
  obtain ⟨hQ0,hQ1,hG,hstrict⟩ := signed_planar_data he₁ he₂ hunit hb₁ hb₂ hx hd0 hproj
  have hs := nonagon_side_signed_remainder hK hKp hx1 hp hδ0 hδp hd0 hd1 hQ0 hQ1 hG hstrict
  change F-h ≤ p*d*(K*(1-x/2)-p)+δ*d*(-61/100+(1526/1000)*Q)+((109/100)*δ-K*p/2)*E at hF
  rw [nonagon_side_remainder_identity hδ hn] at hF
  exact sub_neg.mp (hF.trans_lt hs)

#print axioms nonagon_side_large
#print axioms side_small_pair
#print axioms nonagon_side_small_thin
#print axioms nonagon_delta_le
#print axioms nonagon_side_remainder_identity
#print axioms nonagon_side_signed_remainder
#print axioms signed_planar_data
#print axioms nonagon_side_small_thick

end PackLean.TS1.WkSide

