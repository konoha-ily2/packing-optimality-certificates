import p3_cyl8n_folded_chambers_stage15t_1217_astra
import p3_cyl8n_folded_attainment_stage15t_1217_astra

/-! CYL8N 15t: exact K formula for every odd regular order at least nine.
The residue-specific table is proved with integer quotient/remainder;
all angular sign tests use certified rational bounds. -/
namespace P3Cyl8NOddExact15t
open Real Set Cyl8Planar P3Cyl8NCap15c P3Cyl8NOddScalar15t P3Cyl8NRegularLarge15z
open P3Cyl8NOddChambers15t P3Cyl8NFoldedAttainment15t P3Cyl8NNonagonAngles15t

noncomputable def oddOffset (m : ℕ) : ℝ :=
  if m%8=1 then beta m/4 else if m%8=3 then 3*beta m/4 else
  if m%8=5 then -3*beta m/4 else -beta m/4

noncomputable def oddBest (m : ℕ) : ℝ :=
  if m=11 then 0 else breakpoint m (oddOffset m)

noncomputable def oddK (m : ℕ) : ℝ :=
  first eta (radius m) (oddOffset m) (oddBest m)

private theorem odd_residue {m : ℕ} (hm : m%2=1) :
    m%8=1 ∨ m%8=3 ∨ m%8=5 ∨ m%8=7 := by omega

theorem odd_offsets {m : ℕ} (hm : 9 ≤ m) (ho : m%2=1) : Offsets m (oddOffset m) := by
  have hb := beta_mul_order (show 0 < m by omega)
  have hs (r : ℕ) (hr : m%8=r) : (m:ℝ)=8*((m/8:ℕ):ℝ)+(r:ℝ) := by
    exact_mod_cast (show m=8*(m/8)+r by omega)
  let q : ℤ := (m/8:ℕ)
  have hq : (q:ℝ)=((m/8:ℕ):ℝ) := by exact Int.cast_natCast _
  rcases odd_residue ho with h|h|h|h
  · have hb' := hb
    rw [hs 1 h] at hb'
    refine ⟨3*q,5*q,?_,?_⟩ <;>
      norm_num [oddOffset,h,Int.cast_mul,Int.cast_add,hq] <;> nlinarith only [hb']
  · have hb' := hb
    rw [hs 3 h] at hb'
    refine ⟨3*q+1,5*q+1,?_,?_⟩ <;>
      norm_num [oddOffset,h,Int.cast_mul,Int.cast_add,hq] <;> nlinarith only [hb']
  · have hb' := hb
    rw [hs 5 h] at hb'
    refine ⟨3*q+1,5*q+3,?_,?_⟩ <;>
      norm_num [oddOffset,h,Int.cast_mul,Int.cast_add,hq] <;> nlinarith only [hb']
  · have hb' := hb
    rw [hs 7 h] at hb'
    refine ⟨3*q+2,5*q+4,?_,?_⟩ <;>
      norm_num [oddOffset,h,Int.cast_mul,Int.cast_add,hq] <;> nlinarith only [hb']

private theorem abs_offset_bounds {m : ℕ} (hm : 9 ≤ m) (ho : m%2=1) :
    beta m/4≤|oddOffset m| ∧ |oddOffset m|≤3*beta m/4 := by
  have hb : 0≤ beta m := (beta_pos (show 0 < m by omega)).le
  have hb1 : 0≤3*beta m/4 := by positivity
  have hb2 : 0≤ beta m/4 := by positivity
  rcases odd_residue ho with h|h|h|h <;>
    norm_num [oddOffset,h,abs_of_nonneg hb1,abs_of_nonneg hb2,abs_div,abs_mul,abs_neg,abs_of_nonneg hb] <;>
    linarith only [hb]

private theorem beta_le_of_order {m n : ℕ} (hm : 0 < m) (h : m ≤ n) :
    beta n≤ beta m := by
  unfold beta
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by exact_mod_cast hm) (by exact_mod_cast h)

private theorem beta_bound {m : ℕ} (hm : 9 ≤ m) : beta m≤(35/100:ℝ) := by
  have h := beta_le_of_order (by norm_num : 0 < 9) hm
  suffices beta 9≤(35/100:ℝ) from h.trans this
  unfold beta; norm_num; linarith only [Real.pi_lt_d2]

private theorem radius_bound {m : ℕ} (hm : 9 ≤ m) : radius m≤(1065/1000:ℝ) := by
  have hc := cos_le_cos_of_nonneg_of_le_pi ((beta_pos (show 0 < m by omega)).le)
    (by unfold beta; norm_num; linarith [Real.pi_pos]) (beta_le_of_order (by norm_num : 0 < 9) hm)
  have H := one_div_le_one_div_of_le (cos_beta_pos (by norm_num : 3 ≤ 9)) hc
  unfold radius
  rw [←one_div]
  exact H.trans P3Cyl8NNonagonK15q.nonagon_radius_upper

private theorem radius_ge_one {m : ℕ} (hm : 3 ≤ m) : 1≤ radius m := by
  rw [radius,←one_div,le_div_iff₀ (cos_beta_pos hm),one_mul]
  exact cos_le_one _

private theorem eta_hi : eta≤(708/1000:ℝ) := by
  apply (sq_le_sq₀ eta_nonneg (by norm_num)).1
  rw [eta_sq]
  norm_num

private theorem cos_lower_of_abs {t a c : ℝ} (ha : 0≤ a) (ht : |t|≤ a) (hc : c≤1-a^2/2) :
    c≤ cos t := by
  have H := (sq_le_sq₀ (abs_nonneg _) ha).2 ht
  rw [sq_abs] at H
  linarith only [H,hc,Real.one_sub_sq_div_two_le_cos (x:=t)]

private theorem first_ready_of_bounds {m : ℕ} (hm : 3 ≤ m) {α a U V D : ℝ}
    (hU : sin α≤ U) (hV : V≤ cos α) (hD : D≤ cos a) (hD0 : 0≤ D) (hDV : 0≤ V-U)
    (hNum : (708/1000:ℝ)+U≤(V-U)*D*D) :
    0≤ radius m*(cos α-sin α) ∧
      eta+radius m*sin α≤ radius m*(cos α-sin α)*cos a*cos a := by
  have hR := (radius_pos hm).le
  have hB : 0≤ cos α-sin α := by linarith only [hU,hV,hDV]
  have hDA : 0≤ cos a := hD0.trans hD
  refine ⟨mul_nonneg hR hB,?_⟩
  have A := mul_le_mul_of_nonneg_left hU hR
  have B := mul_le_mul_of_nonneg_left (radius_ge_one hm) (show 0≤(708/1000:ℝ) by norm_num)
  have C := mul_le_mul_of_nonneg_left hNum hR
  have D₁ := mul_le_mul_of_nonneg_left (show V-U≤ cos α-sin α by linarith only [hU,hV]) hR
  have D₂ := mul_le_mul D₁ hD hD0 (mul_nonneg hR hB)
  have D₃ := mul_le_mul D₂ hD hD0 (mul_nonneg (mul_nonneg hR hB) hDA)
  nlinarith only [eta_hi,A,B,C,D₃]

private theorem first_exception :
    0≤ eta+radius 11*sin (oddOffset 11) ∧
      radius 11*(cos (oddOffset 11)-sin (oddOffset 11))≤ eta+radius 11*sin (oddOffset 11) := by
  let β := beta 11
  let α := oddOffset 11
  have hβ : 0≤β := (beta_pos (by norm_num : 0 < 11)).le
  have hβhi : β≤(29/100:ℝ) := by
    unfold β beta; norm_num; linarith only [Real.pi_lt_d2]
  have hα0 : 0≤α := by unfold α oddOffset; norm_num; unfold β at hβ; linarith only [hβ]
  have hαhi : α≤(22/100:ℝ) := by unfold α oddOffset; norm_num; unfold β at hβhi; linarith only [hβhi]
  have hαlo : (214/1000:ℝ)≤α := by unfold α oddOffset beta; norm_num; linarith only [Real.pi_gt_d2]
  have hCosβ : (95/100:ℝ)≤ cos β :=
    cos_lower_of_abs (by norm_num : (0:ℝ)≤29/100) (by rwa [abs_of_nonneg hβ]) (by norm_num)
  have hSinα : (21/100:ℝ)≤ sin α := by
    have h3 : α^3≤(22/100:ℝ)^3 := pow_le_pow_left₀ hα0 hαhi 3
    linarith only [hαlo,h3,sin_ge_sub_cube hα0]
  have hR := (radius_pos (by norm_num : 3≤11)).le
  refine ⟨add_nonneg eta_nonneg (mul_nonneg hR (by linarith only [hSinα])),?_⟩
  have hEtaCos := mul_le_mul eta_ge hCosβ (by norm_num : (0:ℝ)≤95/100) eta_nonneg
  have H : cos α-sin α ≤ eta*cos β+sin α := by
    linarith only [cos_le_one α,hSinα,hEtaCos]
  have h := mul_le_mul_of_nonneg_left H hR
  change radius 11*(cos α-sin α)≤ eta+radius 11*sin α
  have hI := radius_cos (by norm_num : 3≤11)
  change radius 11*cos β=1 at hI
  have hE : radius 11*(eta*cos β+sin α)=eta+radius 11*sin α := by
    rw [mul_add,show radius 11*(eta*cos β)=eta*(radius 11*cos β) by ring,hI,mul_one]
  exact h.trans_eq hE

private theorem positive_small_angles {m : ℕ} (hm : 9 ≤ m) (ho : m%2=1)
    (h9 : m≠9) (h11 : m≠11) (hA : 0≤ oddOffset m) :
    oddOffset m≤(125/1000:ℝ) ∧ breakpoint m (oddOffset m)≤(14/100:ℝ) := by
  have hb := (beta_pos (show 0 < m by omega))
  rw [breakpoint,abs_of_nonneg hA]
  rcases odd_residue ho with h|h|h|h
  · have hm' : 17≤ m := by omega
    have hb' := beta_le_of_order (by norm_num : 0 < 17) hm'
    have hPi : beta 17≤(315/100:ℝ)/17 := by unfold beta; norm_num; linarith only [Real.pi_lt_d2]
    have HH := hb'.trans hPi
    simp only [oddOffset,ite_eq_left h]
    constructor <;> linarith only [HH]
  · have hm' : 19≤ m := by omega
    have hb' := beta_le_of_order (by norm_num : 0 < 19) hm'
    have hPi : beta 19≤(315/100:ℝ)/19 := by unfold beta; norm_num; linarith only [Real.pi_lt_d2]
    have HH := hb'.trans hPi
    norm_num [oddOffset,h]
    constructor <;> linarith only [HH]
  · exfalso; norm_num [oddOffset,h] at hA; linarith only [hb,hA]
  · exfalso; norm_num [oddOffset,h] at hA; linarith only [hb,hA]

private theorem first_numeric {m : ℕ} (hm : 9 ≤ m) (ho : m%2=1) :
    ∀ t∈Icc 0 (breakpoint m (oddOffset m)),
      first eta (radius m) (oddOffset m) (oddBest m) ≤ first eta (radius m) (oddOffset m) t := by
  intro t ht
  let α := oddOffset m
  let a := breakpoint m α
  have h3 : 3≤ m := by omega
  have hBa := beta_bound hm
  have hB0 := (beta_pos (show 0 < m by omega)).le
  obtain ⟨hAl,hAu⟩ := abs_offset_bounds hm ho
  have hAbs : |α|≤(263/1000:ℝ) := by dsimp [α]; linarith only [hAu,hBa]
  have ha0 : 0≤ a := by unfold a breakpoint; dsimp [α]; linarith only [hAu,hB0]
  have ha : a≤(263/1000:ℝ) := by unfold a breakpoint; dsimp [α]; linarith only [hAl,hBa]
  have htA : t≤a := ht.2
  have htπ : t<π/2 := by linarith only [htA,ha,Real.pi_gt_three]
  have haπ : a<π/2 := by linarith only [ha,Real.pi_gt_three]
  by_cases h11 : m=11
  · subst m
    rw [show oddBest 11=0 by norm_num [oddBest]]
    exact first_min_at_zero ht.1 htπ first_exception.1 first_exception.2
  · rw [oddBest,ite_eq_right h11]
    obtain ⟨hB,hG⟩ : 0≤ radius m*(cos α-sin α) ∧
        eta+radius m*sin α≤ radius m*(cos α-sin α)*cos a*cos a := by
      by_cases hn : α<0
      · have hSin : sin α≤0 := by
          have H := neg_le_abs α
          have hs := sin_nonneg_of_nonneg_of_le_pi (x:=-α) (by linarith only [hn])
            (by linarith only [H,hAbs,Real.pi_gt_three])
          rw [Real.sin_neg] at hs
          linarith only [hs]
        have hCos := cos_lower_of_abs (by norm_num : (0:ℝ)≤263/1000) hAbs
          (by norm_num : (96/100:ℝ)≤1-(263/1000)^2/2)
        have hCosA := cos_lower_of_abs (by norm_num : (0:ℝ)≤263/1000)
          (by rwa [abs_of_nonneg ha0]) (by norm_num : (96/100:ℝ)≤1-(263/1000)^2/2)
        exact first_ready_of_bounds h3 hSin hCos hCosA (by norm_num) (by norm_num) (by norm_num)
      · have hα0 := le_of_not_gt hn
        by_cases h9 : m=9
        · have hα : α≤(9/100:ℝ) := by
            subst m; unfold α oddOffset; norm_num; linarith only [beta_bound (le_rfl : 9≤9)]
          have hSin := (sin_le hα0).trans hα
          have hCos := cos_lower_of_abs (by norm_num : (0:ℝ)≤9/100)
            (by rwa [abs_of_nonneg hα0]) (by norm_num : (99/100:ℝ)≤1-(9/100)^2/2)
          have hCosA := cos_lower_of_abs (by norm_num : (0:ℝ)≤263/1000)
            (by rwa [abs_of_nonneg ha0]) (by norm_num : (96/100:ℝ)≤1-(263/1000)^2/2)
          exact first_ready_of_bounds h3 hSin hCos hCosA (by norm_num) (by norm_num) (by norm_num)
        · obtain ⟨hα,ha'⟩ := positive_small_angles hm ho h9 h11 hα0
          have hSin := (sin_le hα0).trans hα
          have hCos := cos_lower_of_abs (by norm_num : (0:ℝ)≤125/1000)
            (by rwa [abs_of_nonneg hα0]) (by norm_num : (992/1000:ℝ)≤1-(125/1000)^2/2)
          have hCosA := cos_lower_of_abs (by norm_num : (0:ℝ)≤14/100)
            (by rwa [abs_of_nonneg ha0]) (by norm_num : (99/100:ℝ)≤1-(14/100)^2/2)
          exact first_ready_of_bounds h3 hSin hCos hCosA (by norm_num) (by norm_num) (by norm_num)
    exact first_min_at_break ht.1 ht.2 haπ hB hG

private theorem odd_angle_guard {m : ℕ} (hm : 9 ≤ m) (ho : m%2=1) :
    let a := breakpoint m (oddOffset m)
    |oddOffset m|≤ beta m ∧ a≤π/4 ∧ 2*beta m-a≤3/4 ∧
    radius m*beta m≤(9/10:ℝ)*eta ∧ (1+tan a)*radius m*a≤2*eta*beta m ∧
    oddBest m∈Icc 0 a := by
  let a := breakpoint m (oddOffset m)
  have h3 : 3 ≤ m := by omega
  have hb := beta_bound hm
  have hb0 := (beta_pos (show 0 < m by omega)).le
  have hr := radius_bound hm
  have hr0 := (radius_pos h3).le
  obtain ⟨hAl,hAu⟩ := abs_offset_bounds hm ho
  have hα : |oddOffset m|≤ beta m := by linarith only [hb0,hAu]
  have ha0 : 0≤ a := sub_nonneg.mpr hα
  have haB : a≤3*beta m/4 := by unfold a breakpoint; linarith only [hAl]
  have ha : a≤(263/1000:ℝ) := by linarith only [haB,hb]
  have hCa : (96/100:ℝ) ≤ cos a := cos_lower_of_abs (by norm_num : (0:ℝ)≤263/1000)
    (by rwa [abs_of_nonneg ha0]) (by norm_num)
  have ht : tan a≤(28/100:ℝ) := by
    rw [tan_eq_sin_div_cos,div_le_iff₀ (by linarith only [hCa] : 0< cos a)]
    linarith only [sin_le ha0,ha,hCa]
  have ht0 : 0≤ tan a := by
    rw [tan_eq_sin_div_cos]
    exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith [ha,Real.pi_gt_three]))
      (by linarith only [hCa])
  refine ⟨hα,by linarith only [ha,Real.pi_gt_three],by linarith only [hb,ha0],?_,?_,?_⟩
  · have hM := mul_le_mul hr hb hb0 (by norm_num : (0:ℝ)≤1065/1000)
    linarith only [hM,eta_ge]
  · have h₁ := mul_le_mul (show 1+tan a≤(128/100:ℝ) by linarith only [ht]) hr hr0 (by norm_num : (0:ℝ)≤128/100)
    have h₂ := mul_le_mul h₁ haB ha0 (by norm_num : (0:ℝ)≤(128/100:ℝ)*(1065/1000))
    have h₃ := mul_le_mul_of_nonneg_right eta_ge hb0
    nlinarith only [h₂,h₃,hb0]
  · by_cases h : m=11
    · rw [oddBest,ite_eq_left h]
      exact ⟨le_rfl,ha0⟩
    · rw [oddBest,ite_eq_right h]
      exact ⟨ha0,le_rfl⟩

/-- The closed trigonometric formula is the true attained planar optimum
for all regular odd orders ≥9, including the exceptional m=11. -/
theorem regular_odd_K_least {m : ℕ} (hm : 9 ≤ m) (ho : m%2=1) :
    P3Cyl8NLower15r.PlanarLeast (base m) (oddK m) := by
  have h3 : 3 ≤ m := by omega
  have hNe : (regularWallPolygon m).Nonempty := ⟨0,disc_one_subset_regular_wall m (by
    change dot (0:Plane) 0≤1^2; simp [dot])⟩
  obtain ⟨h,hs⟩ := compact_support_exists (regular_wall_compact h3) hNe
  obtain ⟨hα,hA,hRange,hMid,hTail,hBest⟩ := odd_angle_guard hm ho
  have hb : oddBest m∈Icc 0 (π/4) := ⟨hBest.1,hBest.2.trans hA⟩
  have he : foldedScore h (oddBest m)=oddK m :=
    folded_first_of_offsets h3 hs (odd_offsets hm ho) hBest.1 hBest.2
  rw [←he]
  apply least_of_folded_min h3 hs ((radius_bound hm).trans (by norm_num)) hb
  rw [he]
  exact folded_min_of_first_certificate h3 hs (odd_offsets hm ho) hα hA hRange hMid hTail (first_numeric hm ho)

#print axioms odd_offsets
#print axioms regular_odd_K_least
end P3Cyl8NOddExact15t

