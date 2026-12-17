import p3_cyl8n_cap_15c_astra

/-! P3 §8.6: independent nonagon-specific CAP constants. The smaller tilt
threshold and the changed high-tilt split are formalized separately. -/

open P3Cyl8NCap15c

namespace P3Cyl8NNonagonCap15n

theorem high_tilt_nonagon_strict {K x y z U V W : ℝ} (hK : K ≤ 1763 / 1000)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x)
    (hunit : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hp : (283 / 500 : ℝ) ^ 2 ≤ y ^ 2 + z ^ 2)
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
  have hx_hi : x < 33 / 40 := by
    by_contra! hc
    have hx2 := mul_nonneg (sub_nonneg.mpr hc) (by positivity : 0 ≤ x + (33 / 40 : ℝ))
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
  by_cases hA : 3 / 2 ≤ A
  · have hC1 : K < eta * (A+1) := calc
      K ≤ 1763 / 1000 := hK
      _ < (707 / 1000 : ℝ) * (3 / 2 + 1) := by norm_num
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
  · have hA' : A < 3 / 2 := lt_of_not_ge hA
    have h1 : x-1/2 < 1-(y+z) := by dsimp [A] at hA'; linarith
    have h2 : 0 ≤ 1-x := by linarith
    have hpoly : (301/10000:ℝ) ≤ (1-x)*(x-1/2) := by
      have hfact := mul_nonneg (show 0 ≤ x-(57/100:ℝ) by linarith)
        (show 0 ≤ (93/100:ℝ)-x by linarith)
      nlinarith only [hfact]
    have hP : (301/10000:ℝ) ≤ (1-x)*(1-(y+z)) :=
      le_trans hpoly (mul_le_mul_of_nonneg_left (le_of_lt h1) h2)
    have hDprod : (17/10:ℝ)*(301/10000) ≤ (1+eta)*(1-x)*(1-(y+z)) := by
      calc
        _ ≤ (1+eta)*((1-x)*(1-(y+z))) :=
          mul_le_mul (by linarith [eta_ge]) hP (by norm_num) (by linarith [eta_nonneg])
        _ = _ := by ring
    have hB : (K-(1+eta))*(A-1) ≤ (56/1000:ℝ)*(1/2) := calc
      _ ≤ (56/1000:ℝ)*(A-1) :=
        mul_le_mul_of_nonneg_right (by linarith [eta_ge]) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    have hGap : (K-(1+eta))*(A-1) < (1+eta)*(1-x)*(1-(y+z)) :=
      lt_of_le_of_lt hB (lt_of_lt_of_le (by norm_num) hDprod)
    have hMain : K*(A-1) < (1+eta)*x*(y+z) := by
      dsimp [A] at hGap ⊢
      nlinarith only [hGap]
    have hD : (1+eta)*x*(y+z) ≤ x*U + y*V + z*W := by
      nlinarith only [sU, mul_le_mul_of_nonneg_left hv'.1 hy,
        mul_le_mul_of_nonneg_left hw'.1 hz]
    exact lt_of_lt_of_le hMain hD

theorem all_tilts_nonagon_cap_support {K x y z U V W : ℝ}
    (hKlo : 17/10 ≤ K) (hKhi : K ≤ 1763/1000)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (hunit : x^2+y^2+z^2=1)
    (hU : Real.sqrt (1-x^2) ≤ U) (hV : Real.sqrt (1-y^2) ≤ V)
    (hW : Real.sqrt (1-z^2) ≤ W)
    (hSmall : y^2+z^2 ≤ (283/500:ℝ)^2 → LowTiltSupports K x y z U V W) :
    K*(x+y+z-1) ≤ x*U+y*V+z*W ∧
      (x<1 → K*(x+y+z-1) < x*U+y*V+z*W) := by
  have hx1 : x≤1 := by
    by_contra! hc
    have hh := mul_pos (sub_pos.mpr hc) (show 0 < x+1 by linarith)
    nlinarith only [hunit,hh,sq_nonneg y,sq_nonneg z]
  by_cases hs : y^2+z^2 ≤ (283/500:ℝ)^2
  · obtain ⟨p,e1,e2,hDir,h1,h2,hp0,hp,he10,he20,hE,hy,hz',hU',hDir',hP,hW1,hW2⟩ :=
      hSmall hs
    rw [hy,hz',hU']
    exact low_tilt_bound hKlo hp0 hp hx1 hDir' he10 he20 hE hP hW1 hW2
  · have hh := high_tilt_nonagon_strict hKhi hz hzy hyx hunit (le_of_lt (lt_of_not_ge hs)) hU hV hW
    exact ⟨le_of_lt hh,fun _ => hh⟩

/-- One-sided cap bound for all tilts. A non-coordinate normalized axis
has x < 1 in sorted coordinates, so its bound is strict. -/
theorem one_sided_nonagon_cap {K R x y z U V W c1 c2 c3 : ℝ}
    (hKlo : 17/10 ≤ K) (hKhi : K ≤ 1763/1000) (hR : R≤K)
    (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (hunit : x^2+y^2+z^2=1)
    (h1 : c1≤R-K*x/2-U) (h2 : c2≤R-K*y/2-V) (h3 : c3≤R-K*z/2-W)
    (hU : Real.sqrt (1-x^2) ≤ U) (hV : Real.sqrt (1-y^2) ≤ V)
    (hW : Real.sqrt (1-z^2) ≤ W)
    (hSmall : y^2+z^2 ≤ (283/500:ℝ)^2 → LowTiltSupports K x y z U V W) :
    x*c1+y*c2+z*c3 ≤ K/2 ∧ ((R<K ∨ x<1) → x*c1+y*c2+z*c3<K/2) := by
  have hy : 0 ≤ y := le_trans hz hzy
  have hx : 0 ≤ x := le_trans hy hyx
  obtain ⟨hs,hss⟩ := all_tilts_nonagon_cap_support hKlo hKhi hz hzy hyx hunit hU hV hW hSmall
  obtain ⟨hw,hws⟩ := cap_from_walls hR hx hy hz hunit h1 h2 h3 hs
  exact ⟨hw, fun h => hws (h.imp id hss)⟩



/-- Physical radius conversion, retaining both strictness alternatives. -/
theorem cap_from_walls_scaled {ρ K R x y z U V W c1 c2 c3 : ℝ}
    (hρ : 0<ρ) (hR : R≤ρ*K) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (hunit : x^2+y^2+z^2=1)
    (h1 : c1≤R-ρ*K*x/2-ρ*U) (h2 : c2≤R-ρ*K*y/2-ρ*V)
    (h3 : c3≤R-ρ*K*z/2-ρ*W)
    (hD : K*(x+y+z-1)≤x*U+y*V+z*W) :
    x*c1+y*c2+z*c3≤ρ*K/2 ∧
      ((R<ρ*K ∨ K*(x+y+z-1)<x*U+y*V+z*W) → x*c1+y*c2+z*c3<ρ*K/2) := by
  have hh : ρ*K*(x+y+z-1)≤x*(ρ*U)+y*(ρ*V)+z*(ρ*W) := by
    nlinarith only [mul_le_mul_of_nonneg_left hD hρ.le]
  obtain ⟨hweak,hstrict⟩ := cap_from_walls hR hx hy hz hunit h1 h2 h3 hh
  refine ⟨hweak,?_⟩
  intro ht
  apply hstrict
  rcases ht with h | h
  · exact Or.inl h
  · right
    nlinarith only [mul_lt_mul_of_pos_left h hρ]

#print axioms high_tilt_nonagon_strict
#print axioms all_tilts_nonagon_cap_support
#print axioms one_sided_nonagon_cap
#print axioms cap_from_walls_scaled

end P3Cyl8NNonagonCap15n

