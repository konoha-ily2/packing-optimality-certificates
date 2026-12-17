import Mathlib

/-! Independent scalar cap proof for P3/CYL8N §8.3.
Small tilt assumes the planar support and Lipschitz bounds. Large tilt needs
only the inscribed-disc support. No side inequality or full placement theorem. -/

namespace P3Cyl8NCap15c

noncomputable def eta : ℝ := 1 / Real.sqrt 2

lemma eta_nonneg : 0 ≤ eta := by unfold eta; positivity

lemma eta_sq : eta ^ 2 = 1 / 2 := by
  unfold eta
  rw [one_div, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma eta_ge : (707 / 1000 : ℝ) ≤ eta := by
  by_contra! hc
  have h := mul_pos (sub_pos.mpr hc)
    (show 0 < (707 / 1000 : ℝ) + eta by linarith [eta_nonneg])
  nlinarith only [h, eta_sq]

/-- Small-tilt support surplus. U is h(-e); V1,V2 are the supports along
the two planar coordinate directions, W1,W2 along their images under M. -/
theorem low_tilt_surplus {K p x e1 e2 U V1 V2 W1 W2 : ℝ}
    (hp : 0 ≤ p) (he1 : 0 ≤ e1) (he2 : 0 ≤ e2)
    (he : e1 ^ 2 + e2 ^ 2 = 1)
    (hPlan : K * (e1 + e2) ≤ U + e1 * V1 + e2 * V2)
    (hW1 : V1 - (109 / 100 : ℝ) * (1 - x) * e1 ≤ W1)
    (hW2 : V2 - (109 / 100 : ℝ) * (1 - x) * e2 ≤ W2) :
    K * (x + p * e1 + p * e2 - 1) + (1 - x) * (K - p * (U + 109 / 100)) ≤
      x * (p * U) + (p * e1) * W1 + (p * e2) * W2 := by
  have h1 := mul_le_mul_of_nonneg_left hW1 (mul_nonneg hp he1)
  have h2 := mul_le_mul_of_nonneg_left hW2 (mul_nonneg hp he2)
  have h3 := mul_le_mul_of_nonneg_left hPlan hp
  have h4 := congrArg (fun t : ℝ => (109 / 100 : ℝ) * (1 - x) * p * t) he
  nlinarith only [h1, h2, h3, h4]

theorem low_tilt_coefficient_pos {K p U : ℝ}
    (hK : 17 / 10 ≤ K) (hp0 : 0 ≤ p) (hp : p ≤ 57 / 100) (hU : U ≤ 109 / 100) :
    0 < K - p * (U + 109 / 100) := by
  have h1 : p * (U + 109 / 100) ≤ p * (218 / 100) :=
    mul_le_mul_of_nonneg_left (by linarith) hp0
  have h2 : p * (218 / 100) ≤ (57 / 100 : ℝ) * (218 / 100) :=
    mul_le_mul_of_nonneg_right hp (by norm_num)
  linarith

/-- Weak low-tilt cap support bound, strict for x < 1. -/
theorem low_tilt_bound {K p x e1 e2 U V1 V2 W1 W2 : ℝ}
    (hK : 17 / 10 ≤ K) (hp0 : 0 ≤ p) (hp : p ≤ 57 / 100)
    (hx : x ≤ 1) (hU : U ≤ 109 / 100)
    (he1 : 0 ≤ e1) (he2 : 0 ≤ e2) (he : e1 ^ 2 + e2 ^ 2 = 1)
    (hPlan : K * (e1 + e2) ≤ U + e1 * V1 + e2 * V2)
    (hW1 : V1 - (109 / 100 : ℝ) * (1 - x) * e1 ≤ W1)
    (hW2 : V2 - (109 / 100 : ℝ) * (1 - x) * e2 ≤ W2) :
    K * (x + p * e1 + p * e2 - 1) ≤ x * (p * U) + (p * e1) * W1 + (p * e2) * W2 ∧
      (x < 1 → K * (x + p * e1 + p * e2 - 1) <
        x * (p * U) + (p * e1) * W1 + (p * e2) * W2) := by
  have hB := low_tilt_surplus hp0 he1 he2 he hPlan hW1 hW2
  have hC := low_tilt_coefficient_pos hK hp0 hp hU
  constructor
  · linarith only [hB, mul_nonneg (sub_nonneg.mpr hx) (le_of_lt hC)]
  · intro h
    linarith only [hB, mul_pos (sub_pos.mpr h) hC]

lemma sqrt_disc_support (u v : ℝ) :
    u ≤ Real.sqrt (u ^ 2 + v ^ 2) ∧ v ≤ Real.sqrt (u ^ 2 + v ^ 2) ∧
      eta * (u + v) ≤ Real.sqrt (u ^ 2 + v ^ 2) := by
  refine ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.le_sqrt_of_sq_le (by nlinarith),
    Real.le_sqrt_of_sq_le ?_⟩
  rw [mul_pow, eta_sq]
  nlinarith [sq_nonneg (u-v)]

/-- High-tilt cap inequality from the inscribed-disc bounds alone. -/
theorem high_tilt_cap_strict {K x y z U V W : ℝ} (hK : K ≤ 174 / 100)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x)
    (hunit : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hp : (57 / 100 : ℝ) ^ 2 ≤ y ^ 2 + z ^ 2)
    (hU : Real.sqrt (1 - x ^ 2) ≤ U)
    (hV : Real.sqrt (1 - y ^ 2) ≤ V)
    (hW : Real.sqrt (1 - z ^ 2) ≤ W) :
    K * (x + y + z - 1) < x * U + y * V + z * W := by
  have hy : 0 ≤ y := le_trans hz hzy
  have hx : 0 ≤ x := le_trans hy hyx
  have hzx : z ≤ x := le_trans hzy hyx
  have hx_lo : 57 / 100 < x := by
    by_contra! hc
    have hx2 := mul_nonneg (sub_nonneg.mpr hc) (by positivity : 0 ≤ (57 / 100 : ℝ) + x)
    have hy2 := mul_nonneg (sub_nonneg.mpr hyx) (add_nonneg hx hy)
    have hz2 := mul_nonneg (sub_nonneg.mpr hzx) (add_nonneg hx hz)
    nlinarith only [hx2, hy2, hz2, hunit]
  have hx_hi : x < 83 / 100 := by
    by_contra! hc
    have hx2 := mul_nonneg (sub_nonneg.mpr hc) (by positivity : 0 ≤ x + (83 / 100 : ℝ))
    nlinarith only [hx2, hp, hunit]
  have hyz_pos : 0 < y + z := by
    by_contra! hc
    have hy0 : y = 0 := by linarith
    have hz0 : z = 0 := by linarith
    norm_num [hy0, hz0] at hp
  let A : ℝ := x+y+z
  have hA_pos : 1 < A := by
    have hA0 : 0 ≤ A := by dsimp [A]; positivity
    have hAA : 1 < A^2 := by
      dsimp [A]
      have hP := mul_pos (show 0 < x by linarith) hyz_pos
      nlinarith only [hunit, hP, mul_nonneg hy hz]
    by_contra! hc
    nlinarith only [hAA, mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ 1 + A by linarith)]
  have hU' : eta * (y+z) ≤ U := by
    have hc := (sqrt_disc_support y z).2.2
    rw [show y^2 + z^2 = 1 - x^2 by linarith] at hc
    exact le_trans hc hU
  have hv' : x ≤ V ∧ eta * (x+z) ≤ V := by
    obtain ⟨h1, _, h2⟩ := sqrt_disc_support x z
    have hc : x^2 + z^2 = 1 - y^2 := by linarith
    rw [hc] at h1 h2
    exact ⟨le_trans h1 hV, le_trans h2 hV⟩
  have hw' : x ≤ W ∧ eta * (x+y) ≤ W := by
    obtain ⟨h1, _, h2⟩ := sqrt_disc_support x y
    have hc : x^2 + y^2 = 1 - z^2 := by linarith
    rw [hc] at h1 h2
    exact ⟨le_trans h1 hW, le_trans h2 hW⟩
  have sU := mul_le_mul_of_nonneg_left hU' hx
  by_cases hA : 147 / 100 ≤ A
  · have hC1 : K < eta * (A+1) := calc
      K ≤ 174 / 100 := hK
      _ < (707 / 1000 : ℝ) * (147 / 100 + 1) := by norm_num
      _ ≤ eta * (A+1) := mul_le_mul eta_ge (by linarith) (by norm_num) eta_nonneg
    have hC2 := mul_lt_mul_of_pos_right hC1 (sub_pos.mpr hA_pos)
    have hAA : A^2-1 = x*(y+z)+y*(x+z)+z*(x+y) := by
      dsimp [A]; nlinarith only [hunit]
    have hD : eta*(A^2-1) ≤ x*U + y*V + z*W := calc
      _ = x*(eta*(y+z))+y*(eta*(x+z))+z*(eta*(x+y)) := by rw [hAA]; ring
      _ ≤ _ := add_le_add (add_le_add sU (mul_le_mul_of_nonneg_left hv'.2 hy))
        (mul_le_mul_of_nonneg_left hw'.2 hz)
    have hC3 : K*(A-1) < eta*(A^2-1) := by nlinarith only [hC2]
    exact lt_of_lt_of_le hC3 hD
  · have hS : (1 / 10 : ℝ) < 1-(y+z) := by
      have hA' : A < 147 / 100 := lt_of_not_ge hA
      dsimp [A] at hA'
      linarith
    have hDx : (17 / 100 : ℝ) ≤ 1-x := by linarith
    have hDprod : (17 / 10 : ℝ)*(17 / 100)*(1 / 10) ≤ (1+eta)*(1-x)*(1-(y+z)) := by
      apply mul_le_mul
      · exact mul_le_mul (by linarith [eta_ge]) hDx (by norm_num) (by linarith [eta_nonneg])
      · exact le_of_lt hS
      · norm_num
      · exact mul_nonneg (by linarith [eta_nonneg]) (by linarith)
    have hB : (K-(1+eta))*(A-1) ≤ (33 / 1000 : ℝ)*(47 / 100) := calc
      _ ≤ (33 / 1000 : ℝ)*(A-1) :=
        mul_le_mul_of_nonneg_right (by linarith [eta_ge]) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [lt_of_not_ge hA]) (by norm_num)
    have hGap : (K-(1+eta))*(A-1) < (1+eta)*(1-x)*(1-(y+z)) :=
      lt_of_le_of_lt hB (lt_of_lt_of_le (by norm_num) hDprod)
    have hMain : K*(A-1) < (1+eta)*x*(y+z) := by
      dsimp [A] at hGap ⊢
      nlinarith only [hGap]
    have hD : (1+eta)*x*(y+z) ≤ x*U + y*V + z*W := by
      nlinarith only [sU, mul_le_mul_of_nonneg_left hv'.1 hy,
        mul_le_mul_of_nonneg_left hw'.1 hz]
    exact lt_of_lt_of_le hMain hD

/-- Lifts either support bound to the upper cap inequality, strictly from
a smaller cube or stricter support bound. Wall supports are not averaged. -/
theorem cap_from_walls {K R x y z U V W c1 c2 c3 : ℝ}
    (hR : R ≤ K) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hunit : x^2+y^2+z^2=1)
    (h1 : c1 ≤ R - K*x/2 - U) (h2 : c2 ≤ R - K*y/2 - V)
    (h3 : c3 ≤ R - K*z/2 - W)
    (hD : K*(x+y+z-1) ≤ x*U+y*V+z*W) :
    x*c1+y*c2+z*c3 ≤ K/2 ∧
    ((R<K ∨ K*(x+y+z-1) < x*U+y*V+z*W) → x*c1+y*c2+z*c3 < K/2) := by
  have hA : 0 < x+y+z := by
    by_contra! hc
    have x0 : x=0 := by linarith
    have y0 : y=0 := by linarith
    have z0 : z=0 := by linarith
    norm_num [x0,y0,z0] at hunit
  have hh1 := mul_le_mul_of_nonneg_left h1 hx
  have hh2 := mul_le_mul_of_nonneg_left h2 hy
  have hh3 := mul_le_mul_of_nonneg_left h3 hz
  have hSq := congrArg (fun t : ℝ => K*t/2) hunit
  have hMain : x*c1+y*c2+z*c3 ≤ R*(x+y+z) - K/2 - (x*U+y*V+z*W) := by
    nlinarith only [hh1,hh2,hh3,hSq]
  have hRK := mul_le_mul_of_nonneg_right hR (le_of_lt hA)
  constructor
  · nlinarith only [hMain,hRK,hD]
  · intro h
    rcases h with hr | hd
    · have hRK' := mul_lt_mul_of_pos_right hr hA
      nlinarith only [hMain,hRK',hD]
    · nlinarith only [hMain,hRK,hd]


/-- Exactly the scalar projection data required when the tilt is small.
For an actual base, construction of the isometry J and derivation of these
facts from the planar square parameter remain separate geometric steps. -/
def LowTiltSupports (K x y z U V W : ℝ) : Prop :=
  ∃ p e1 e2 hDir h1 h2 : ℝ,
    0 ≤ p ∧ p ≤ 57/100 ∧ 0 ≤ e1 ∧ 0 ≤ e2 ∧ e1^2+e2^2=1 ∧
    y=p*e1 ∧ z=p*e2 ∧ U=p*hDir ∧ hDir ≤ 109/100 ∧
    K*(e1+e2) ≤ hDir+e1*h1+e2*h2 ∧
    h1-(109/100:ℝ)*(1-x)*e1 ≤ V ∧ h2-(109/100:ℝ)*(1-x)*e2 ≤ W

/-- Both tilt branches, for arbitrary one-sided supports satisfying the
disc bounds and the separately specified small-tilt data. -/
theorem all_tilts_cap_support {K x y z U V W : ℝ}
    (hKlo : 17/10 ≤ K) (hKhi : K ≤ 174/100)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (hunit : x^2+y^2+z^2=1)
    (hU : Real.sqrt (1-x^2) ≤ U) (hV : Real.sqrt (1-y^2) ≤ V)
    (hW : Real.sqrt (1-z^2) ≤ W)
    (hSmall : y^2+z^2 ≤ (57/100:ℝ)^2 → LowTiltSupports K x y z U V W) :
    K*(x+y+z-1) ≤ x*U+y*V+z*W ∧
      (x<1 → K*(x+y+z-1) < x*U+y*V+z*W) := by
  have hx1 : x≤1 := by
    by_contra! hc
    have hh := mul_pos (sub_pos.mpr hc) (show 0 < x+1 by linarith)
    nlinarith only [hunit,hh,sq_nonneg y,sq_nonneg z]
  by_cases hs : y^2+z^2 ≤ (57/100:ℝ)^2
  · obtain ⟨p,e1,e2,hDir,h1,h2,hp0,hp,he10,he20,hE,hy,hz',hU',hDir',hP,hW1,hW2⟩ :=
      hSmall hs
    rw [hy,hz',hU']
    exact low_tilt_bound hKlo hp0 hp hx1 hDir' he10 he20 hE hP hW1 hW2
  · have hh := high_tilt_cap_strict hKhi hz hzy hyx hunit (le_of_lt (lt_of_not_ge hs)) hU hV hW
    exact ⟨le_of_lt hh,fun _ => hh⟩

/-- One-sided cap bound for all tilts. A non-coordinate normalized axis
has x < 1 in sorted coordinates, so its bound is strict. -/
theorem one_sided_cap {K R x y z U V W c1 c2 c3 : ℝ}
    (hKlo : 17/10 ≤ K) (hKhi : K ≤ 174/100) (hR : R≤K)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (hunit : x^2+y^2+z^2=1)
    (h1 : c1≤R-K*x/2-U) (h2 : c2≤R-K*y/2-V) (h3 : c3≤R-K*z/2-W)
    (hU : Real.sqrt (1-x^2) ≤ U) (hV : Real.sqrt (1-y^2) ≤ V)
    (hW : Real.sqrt (1-z^2) ≤ W)
    (hSmall : y^2+z^2 ≤ (57/100:ℝ)^2 → LowTiltSupports K x y z U V W) :
    x*c1+y*c2+z*c3 ≤ K/2 ∧ ((R<K ∨ x<1) → x*c1+y*c2+z*c3<K/2) := by
  have hy : 0 ≤ y := le_trans hz hzy
  have hx : 0 ≤ x := le_trans hy hyx
  obtain ⟨hs,hss⟩ := all_tilts_cap_support hKlo hKhi hz hzy hyx hunit hU hV hW hSmall
  obtain ⟨hw,hws⟩ := cap_from_walls hR hx hy hz hunit h1 h2 h3 hs
  exact ⟨hw, fun h => hws (h.imp id hss)⟩

#print axioms low_tilt_surplus
#print axioms low_tilt_coefficient_pos
#print axioms low_tilt_bound
#print axioms high_tilt_cap_strict
#print axioms cap_from_walls
#print axioms all_tilts_cap_support
#print axioms one_sided_cap

end P3Cyl8NCap15c

