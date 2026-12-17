import p3_cyl8n_facet_fold_stage15t_1217_astra

/-! CYL8N 15t odd orders: exact chamber transitions from signed vertex
offsets; all trigonometric arguments are matched to real wall arcs. -/
namespace P3Cyl8NOddChambers15t
open Real Set Cyl8Planar P3Cyl8NCap15c P3Cyl8NOddScalar15t P3Cyl8NRegularFacet15t
open P3Cyl8NNonagonAngles15t

def Offsets (m : ℕ) (α : ℝ) : Prop :=
  ∃ k l : ℤ, 3*π/4+α = 2*beta m*(k:ℝ)+beta m ∧
    5*π/4-α = 2*beta m*(l:ℝ)+beta m

noncomputable def breakpoint (m : ℕ) (α : ℝ) : ℝ := beta m-|α|

private theorem support_at_arc {m : ℕ} (hm : 3 ≤ m) {h : Plane→ℝ}
    (hs : IsSupport (regularWallPolygon m) h) (k : ℤ) (θ : ℝ)
    (hl : 2*beta m*(k:ℝ) ≤ θ) (hr : θ ≤ 2*beta m*(k:ℝ)+2*beta m) :
    h (ray θ)=radius m*cos (θ-(2*beta m*(k:ℝ)+beta m)) := by
  let s := θ-2*beta m*(k:ℝ)
  have H := support_in_wall_arc hm k (s:=s) (by dsimp [s]; linarith)
    (by dsimp [s]; linarith)
  have he : 2*beta m*(k:ℝ)+s=θ := by dsimp [s]; ring
  have hx : s-beta m=θ-(2*beta m*(k:ℝ)+beta m) := by dsimp [s]; ring
  rw [he,hx] at H
  obtain ⟨q,hq,hqe⟩ := (hs (ray θ)).2
  obtain ⟨p,hp,hpe⟩ := H.2
  exact le_antisymm (hqe ▸ H.1 q hq) (hpe ▸ (hs (ray θ)).1 p hp)

theorem folded_first_of_offsets {m : ℕ} (hm : 3 ≤ m) {h : Plane→ℝ}
    (hs : IsSupport (regularWallPolygon m) h) {α t : ℝ} (hOff : Offsets m α)
    (ht : 0 ≤ t) (hT : t ≤ breakpoint m α) :
    foldedScore h t = first eta (radius m) α t := by
  obtain ⟨k,l,hx,hy⟩ := hOff
  have ha := abs_le.mp (show |α| ≤ beta m by unfold breakpoint at hT; linarith)
  have hT0 := le_abs_self α
  have hT1 := neg_le_abs α
  have hX := support_at_arc hm hs k (3*π/4+t) (by linarith only [hx,ht,ha.2])
    (by unfold breakpoint at hT; linarith only [hx,hT,hT1])
  have hY := support_at_arc hm hs l (5*π/4+t) (by linarith only [hy,ht,ha.1])
    (by unfold breakpoint at hT; linarith only [hy,hT,hT0])
  rw [show 3*π/4+t-(2*beta m*(k:ℝ)+beta m)=t-α by linarith only [hx]] at hX
  rw [show 5*π/4+t-(2*beta m*(l:ℝ)+beta m)=t+α by linarith only [hy]] at hY
  dsimp only [foldedScore,first]
  rw [hX,hY,cos_sub,cos_add]
  ring

theorem folded_middle_of_offsets {m : ℕ} (hm : 3 ≤ m) {h : Plane→ℝ}
    (hs : IsSupport (regularWallPolygon m) h) {α t : ℝ} (hOff : Offsets m α)
    (hα : |α| ≤ beta m) (ht : breakpoint m α ≤ t) (hT : t ≤ 2*beta m-breakpoint m α) :
    foldedScore h t = middle eta (radius m) (breakpoint m α) (beta m) (if α<0 then 1 else -1) t := by
  obtain ⟨k,l,hx,hy⟩ := hOff
  rcases lt_or_ge α 0 with h | h
  · simp only [ite_eq_left h,breakpoint,abs_of_neg h] at *
    have hx' : 2*beta m*((k+1:ℤ):ℝ) = 2*beta m*(k:ℝ)+2*beta m := by push_cast; ring
    have hX := support_at_arc hm hs (k+1) (3*π/4+t)
      (by rw [hx']; linarith only [hx,ht])
      (by rw [hx']; linarith only [hx,hT,hα])
    have hY := support_at_arc hm hs l (5*π/4+t)
      (by linarith only [hy,ht,hα]) (by linarith only [hy,hT])
    rw [hx',show 3*π/4+t-(2*beta m*(k:ℝ)+2*beta m+beta m)=
      (t-beta m)-(beta m- -α) by linarith only [hx]] at hX
    rw [show 5*π/4+t-(2*beta m*(l:ℝ)+beta m)=
      (t-beta m)+(beta m- -α) by linarith only [hy]] at hY
    dsimp only [foldedScore,middle,midExtra]
    rw [hX,hY,cos_sub (t-beta m) (beta m- -α),cos_add (t-beta m) (beta m- -α)]
    ring
  · simp only [ite_eq_right (not_lt.mpr h),breakpoint,abs_of_nonneg h] at *
    have hy' : 2*beta m*((l+1:ℤ):ℝ) = 2*beta m*(l:ℝ)+2*beta m := by push_cast; ring
    have hX := support_at_arc hm hs k (3*π/4+t)
      (by linarith only [hx,ht,hα]) (by linarith only [hx,hT])
    have hY := support_at_arc hm hs (l+1) (5*π/4+t)
      (by rw [hy']; linarith only [hy,ht])
      (by rw [hy']; linarith only [hy,hT,hα])
    rw [show 3*π/4+t-(2*beta m*(k:ℝ)+beta m)=
      (t-beta m)+(beta m-α) by linarith only [hx]] at hX
    rw [hy',show 5*π/4+t-(2*beta m*(l:ℝ)+2*beta m+beta m)=
      (t-beta m)-(beta m-α) by linarith only [hy]] at hY
    dsimp only [foldedScore,middle,midExtra]
    rw [hX,hY,cos_add (t-beta m) (beta m-α),cos_sub (t-beta m) (beta m-α)]
    ring

private theorem tan_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ π/4) :
    0≤tan t ∧ tan t≤1 := by
  have hc : 0<cos t := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  rw [tan_eq_sin_div_cos]
  constructor
  · exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos])) hc.le
  · rw [div_le_iff₀ hc,one_mul]
    have H := sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos] : π/4≤π/2) ht1
    have H' := cos_le_cos_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos] : π/4≤π) ht1
    rw [sin_pi_div_four] at H
    rw [cos_pi_div_four] at H'
    exact H.trans H'

private theorem ray_support_ge_one {m : ℕ} {h : Plane→ℝ}
    (hs : IsSupport (regularWallPolygon m) h) (θ : ℝ) : 1≤h (ray θ) := by
  have h0 : dot (ray θ) (ray θ)=1 := ray_mem_circle θ
  have h1 : ray θ∈disc 1 := by
    change dot (ray θ) (ray θ)≤1^2
    simp [h0]
  exact h0 ▸ (hs (ray θ)).1 _ (disc_one_subset_regular_wall m h1)

theorem folded_disc_lower {m : ℕ} {h : Plane→ℝ} (hs : IsSupport (regularWallPolygon m) h)
    {t : ℝ} (ht : t∈Icc 0 (π/4)) : 1+eta/cos t ≤ foldedScore h t := by
  obtain ⟨hTan0,hTan1⟩ := tan_bounds ht.1 ht.2
  have hx := ray_support_ge_one hs (3*π/4+t)
  have hy := ray_support_ge_one hs (5*π/4+t)
  have h1 := mul_nonneg (show 0≤1+tan t by linarith) (sub_nonneg.mpr hx)
  have h2 := mul_nonneg (show 0≤1-tan t by linarith) (sub_nonneg.mpr hy)
  dsimp only [foldedScore]
  nlinarith only [h1,h2]

private theorem break_imbalance {β R a : ℝ} (_hβ : 0≤β) (hβπ : β≤π)
    (hR : 0≤R) (hA : 0≤a) (haB : a≤β) (hRC : R*cos β=1) :
    0 ≤ R*cos (β-2*a)-1 ∧ R*cos (β-2*a)-1 ≤ 2*R*a*(β-a) := by
  have hTrig : cos (β-2*a)-cos β = 2*sin a*sin (β-a) := by
    calc
      cos (β-2*a)-cos β = cos ((β-a)-a)-cos ((β-a)+a) := by
        rw [show β-2*a=(β-a)-a by ring,sub_add_cancel]
      _ = 2*sin a*sin (β-a) := by rw [cos_sub,cos_add]; ring
  have H : R*cos (β-2*a)-1=R*(2*sin a*sin (β-a)) := by
    rw [←hTrig,mul_sub,hRC]
  have hs₁ := sin_nonneg_of_nonneg_of_le_pi hA (haB.trans hβπ)
  have hs₂ := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr haB) (by linarith)
  refine ⟨by rw [H]; positivity,?_⟩
  have h1 := mul_le_mul (sin_le hA) (sin_le (sub_nonneg.mpr haB)) hs₂ hA
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0≤2*R by positivity)
  rw [H]
  nlinarith only [h2]

theorem folded_break_imbalance_bound {m : ℕ} (hm : 3 ≤ m) {h : Plane→ℝ}
    (hs : IsSupport (regularWallPolygon m) h) {α : ℝ} (hOff : Offsets m α)
    (hα : |α|≤beta m) (hA : breakpoint m α ≤ π/4) :
    foldedScore h (breakpoint m α) ≤
      1+eta/cos (breakpoint m α)+(1+tan (breakpoint m α))*radius m*
        breakpoint m α*(beta m-breakpoint m α) := by
  let a := breakpoint m α
  have h0 : 0≤a := sub_nonneg.mpr hα
  have hab : a≤beta m := sub_le_self _ (abs_nonneg _)
  have hb0 := (beta_pos (show 0 < m by omega)).le
  have hbPi : beta m≤π := by
    have H := twice_beta_lt_pi hm
    linarith only [H,hb0]
  have hr0 := (radius_pos hm).le
  obtain ⟨hIm0,hIm⟩ := break_imbalance hb0 hbPi hr0 h0 hab (radius_cos hm)
  obtain ⟨ht0,ht1⟩ := tan_bounds h0 hA
  rw [folded_first_of_offsets hm hs hOff h0 le_rfl]
  change first eta (radius m) α a ≤ _
  have hFirst :
      first eta (radius m) α a = eta/cos a+
        (radius m*cos (a-α)+radius m*cos (a+α))/2+
        tan a*(radius m*cos (a-α)-radius m*cos (a+α))/2 := by
    unfold first
    rw [cos_sub,cos_add]
    ring
  rw [hFirst]
  rcases lt_or_ge α 0 with h|h
  · have ha : a=beta m+α := by unfold a breakpoint; rw [abs_of_neg h]; ring
    have hL : radius m*cos (a-α)=1 := by rw [show a-α=beta m by linarith only [ha],radius_cos hm]
    have hU : radius m*cos (a+α)=radius m*cos (beta m-2*a) := by
      rw [show a+α= -(beta m-2*a) by linarith only [ha],cos_neg]
    rw [hL,hU]
    have he := mul_le_mul_of_nonneg_left hIm (show 0≤1+tan a by linarith)
    have he' := mul_nonneg (show 0≤tan a by exact ht0) hIm0
    nlinarith only [he,he']
  · have ha : a=beta m-α := by unfold a breakpoint; rw [abs_of_nonneg h]
    have hU : radius m*cos (a-α)=radius m*cos (beta m-2*a) := by
      rw [show a-α= -(beta m-2*a) by linarith only [ha],cos_neg]
    have hL : radius m*cos (a+α)=1 := by rw [show a+α=beta m by linarith only [ha],radius_cos hm]
    rw [hL,hU]
    have he := mul_le_mul_of_nonneg_left hIm (show 0≤1+tan a by linarith)
    nlinarith only [he]

/-- Once the first-interval scalar sign tests are supplied, all three
chambers yield the claimed lower optimum at the nominated first point. -/
theorem folded_min_of_first_certificate {m : ℕ} (hm : 3 ≤ m) {h : Plane→ℝ}
    (hs : IsSupport (regularWallPolygon m) h) {α best : ℝ} (hOff : Offsets m α)
    (hα : |α|≤beta m) (hA : breakpoint m α≤π/4) (hmRange : 2*beta m-breakpoint m α≤3/4)
    (hMid : radius m*beta m≤(9/10:ℝ)*eta)
    (hTail : (1+tan (breakpoint m α))*radius m*breakpoint m α≤2*eta*beta m)
    (hFirst : ∀ t∈Icc 0 (breakpoint m α), first eta (radius m) α best≤first eta (radius m) α t) :
    ∀ t∈Icc 0 (π/4), first eta (radius m) α best ≤ foldedScore h t := by
  intro t ht
  let a := breakpoint m α
  let b := beta m
  have ha0 : 0≤a := sub_nonneg.mpr hα
  have haB : a≤b := sub_le_self _ (abs_nonneg _)
  have hr0 := (radius_pos hm).le
  have hFirstA := hFirst a ⟨ha0,le_rfl⟩
  rw [←folded_first_of_offsets hm hs hOff ha0 le_rfl] at hFirstA
  by_cases h₁ : t≤a
  · rw [folded_first_of_offsets hm hs hOff ht.1 h₁]
    exact hFirst t ⟨ht.1,h₁⟩
  · by_cases h₂ : t≤2*b-a
    · apply hFirstA.trans
      rw [folded_middle_of_offsets hm hs hOff hα le_rfl (by linarith only [haB]),
        folded_middle_of_offsets hm hs hOff hα (le_of_not_ge h₁) h₂]
      have hsσ : |if α<0 then (1:ℝ) else -1|≤1 := by split <;> norm_num
      exact middle_min_at_break eta_nonneg hr0 ha0 haB hmRange hsσ hMid ⟨le_of_not_ge h₁,h₂⟩
    · apply hFirstA.trans
      refine (terminal_bound_of_break eta_nonneg ha0 haB (le_of_not_ge h₂) ?_ hTail
        (folded_break_imbalance_bound hm hs hOff hα hA)).trans (folded_disc_lower hs ht)
      linarith only [ht.2,Real.pi_pos]

#print axioms folded_first_of_offsets
#print axioms folded_middle_of_offsets
#print axioms folded_min_of_first_certificate
end P3Cyl8NOddChambers15t

