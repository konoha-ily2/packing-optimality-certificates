import PackLean.TS1.Cyl8FourthOrientation
import PackLean.TS1.Cyl8FreePair
import PackLean.TS1.Cyl8FreeRay
import PackLean.TS1.Cyl8FourthSpan

namespace PackLean.TS1
open Real PackLean.Formal PackLean.NS5L Set
open scoped Pointwise
noncomputable section

abbrev FourthCore (K : Set E3) (ρ L : ℝ) : Prop :=
  ∀ x : E3, x 0^2+x 1^2 ≤ ρ^2 → |x 2| ≤ L/2 → x ∈ K

theorem cyl8_fourth_axis_zero {a : Fin 3 → ℝ} (h : a 0^2+a 1^2+a 2^2=1)
    {i : Fin 3} (hi : |a i|=1) {j : Fin 3} (hj : j ≠ i) : a j=0 := by
  have he := congrArg (fun x : ℝ => x^2) hi
  rw [sq_abs,one_pow] at he
  fin_cases i <;> fin_cases j
  · exact (hj rfl).elim
  · change a 0^2=1 at he
    change a 1=0
    by_contra hd
    nlinarith only [h,he,sq_pos_of_ne_zero hd,sq_nonneg (a 2)]
  · change a 0^2=1 at he
    change a 2=0
    by_contra hd
    nlinarith only [h,he,sq_pos_of_ne_zero hd,sq_nonneg (a 1)]
  · change a 1^2=1 at he
    change a 0=0
    by_contra hd
    nlinarith only [h,he,sq_pos_of_ne_zero hd,sq_nonneg (a 2)]
  · exact (hj rfl).elim
  · change a 1^2=1 at he
    change a 2=0
    by_contra hd
    nlinarith only [h,he,sq_pos_of_ne_zero hd,sq_nonneg (a 0)]
  · change a 2^2=1 at he
    change a 0=0
    by_contra hd
    nlinarith only [h,he,sq_pos_of_ne_zero hd,sq_nonneg (a 1)]
  · change a 2^2=1 at he
    change a 1=0
    by_contra hd
    nlinarith only [h,he,sq_pos_of_ne_zero hd,sq_nonneg (a 0)]
  · exact (hj rfl).elim

theorem cyl8_fourth_axis_measures {a : Fin 3 → ℝ} (h : a 0^2+a 1^2+a 2^2=1)
    {i : Fin 3} (hi : |a i|=1) (d : Fin 3 → ℝ) :
    |cyl8Axial a d|=|d i| ∧
    cyl8Radial a d^2 = ∑ j : Fin 3, if j=i then 0 else (d j)^2 := by
  have hzero := fun j (hj : j≠i) => cyl8_fourth_axis_zero h hi hj
  have hax : cyl8Axial a d=a i*d i := by
    unfold cyl8Axial
    fin_cases i
    · change _ = a 0*d 0
      rw [hzero 1 (by decide),hzero 2 (by decide)]
      ring
    · change _ = a 1*d 1
      rw [hzero 0 (by decide),hzero 2 (by decide)]
      ring
    · change _ = a 2*d 2
      rw [hzero 0 (by decide),hzero 1 (by decide)]
      ring
  constructor
  · rw [hax,abs_mul,hi,one_mul]
  · rw [cyl8_project_sq,Fin.sum_univ_three]
    have hi2 := congrArg (fun x : ℝ => x^2) hi
    rw [sq_abs,one_pow] at hi2
    have he (j : Fin 3) : cyl8Project a d j ^ 2 = if j=i then 0 else (d j)^2 := by
      unfold cyl8Project
      rw [hax]
      by_cases hj : j=i
      · subst j
        rw [ite_eq_left rfl]
        have hq : a i*d i*a i=d i := by nlinarith only [congrArg (fun x : ℝ => x * d i) hi2]
        rw [hq,sub_self,zero_pow (by decide : (2:ℕ)≠0)]
      · rw [ite_eq_right hj,hzero j hj,mul_zero,sub_zero]
    rw [he 0,he 1,he 2]

theorem cyl8_fourth_axis_box {K : Set E3} {ρ L : ℝ} (hL : 0 ≤ L)
    (hcyl : FourthCore K ρ L) (g : Motion) (hg : g '' K ⊆ L • cube)
    (i : Fin 3) (hi : |rotMat g i 2|=1) :
    g 0 i=0 ∧ ∀ j, j≠i → |g 0 j|≤L/2-ρ := by
  let a := fun k => rotMat g k 2
  have hn : a 0^2+a 1^2+a 2^2=1 := rotMat_col_sq g 2
  change |a i|=1 at hi
  have hw (j : Fin 3) : |g 0 j|+cyl8Width ρ L (a j)≤L/2 := cyl8_free_box hL hL hcyl g hg j
  constructor
  · have hi2 := congrArg (fun x : ℝ => x^2) hi
    rw [sq_abs,one_pow] at hi2
    have e := hw i
    unfold cyl8Width at e
    rw [hi,hi2,sub_self,sqrt_zero,mul_zero,zero_add,mul_one] at e
    exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
  · intro j hj
    have e := hw j
    unfold cyl8Width at e
    rw [cyl8_fourth_axis_zero hn hi hj] at e
    norm_num at e
    linarith

theorem cyl8_fourth_motion_orientation {K : Set E3} {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hmax : L ≤ cyl8LongThreshold ρ) (hcyl : FourthCore K ρ L)
    (g : Motion) (hg : g '' K ⊆ L • cube) :
    (∃ i : Fin 3, |rotMat g i 2|=1) ∨ (L=cyl8LongThreshold ρ ∧ g 0=0) := by
  let a := fun i => rotMat g i 2
  have hbox (i : Fin 3) : |g 0 i|+cyl8Width ρ L (a i) ≤ L/2 := cyl8_free_box hL hL hcyl g hg i
  have hwidth (i : Fin 3) : cyl8Width ρ L (a i) ≤ L/2 := by linarith [hbox i,abs_nonneg (g 0 i)]
  rcases cyl8_fourth_orientation hρ hmax a (rotMat_col_sq g 2) hwidth with ha | ⟨he,hd⟩
  · exact Or.inl ha
  · refine Or.inr ⟨he,?_⟩
    ext i
    change g 0 i = 0
    have ht : 1 ≤ √3*|a i| := by rw [hd i]; field_simp; norm_num
    have ht1 : |a i| ≤ 1 := by
      rw [hd i]
      have h3 : (√(3:ℝ))^2=3 := sq_sqrt (by norm_num)
      have h3p : 0 < √(3:ℝ) := by positivity
      apply (div_le_iff₀ h3p).mpr
      nlinarith
    have hch := cyl8_chord_long ht1 ht
    have hh := mul_le_mul_of_nonneg_left hch hρ.le
    rw [sq_abs] at hh
    have hw := hbox i
    unfold cyl8Width at hw
    unfold cyl8LongThreshold at he
    rw [he] at hw
    exact abs_eq_zero.mp (le_antisymm (by nlinarith only [hh,hw]) (abs_nonneg _))

theorem cyl8_fourth_axis_interior {K : Set E3} {ρ L : ℝ}
    (hcyl : FourthCore K ρ L) (g : Motion) (p : E3) (i : Fin 3)
    (hi : |rotMat g i 2|=1) (ha : |g 0 i-p i|<L/2)
    (hr : (∑ j : Fin 3, if j=i then 0 else (g 0 j-p j)^2)<ρ^2) :
    p ∈ interior (g '' K) := by
  obtain ⟨h₁,h₂⟩ := cyl8_fourth_axis_measures (rotMat_col_sq g 2) hi (fun j => g 0 j-p j)
  exact cyl8_point_mem_interior hcyl g p (h₁.symm ▸ ha) (h₂.symm ▸ hr)

theorem cyl8_fourth_ball_interior {K : Set E3} {ρ L : ℝ} (hρ : 0<ρ) (hL : ρ≤L/2)
    (hcyl : FourthCore K ρ L) (g : Motion) (p : E3)
    (hp : (∑ j : Fin 3, (g 0 j-p j)^2)<ρ^2) :
    p ∈ interior (g '' K) := by
  let a := fun j => rotMat g j 2
  let d := fun j => g 0 j-p j
  have hunit : a 0^2+a 1^2+a 2^2=1 := rotMat_col_sq g 2
  have hh : cyl8Radial a d^2 + cyl8Axial a d^2 = ∑ j : Fin 3, d j^2 := by
    rw [cyl8_project_sq,Fin.sum_univ_three]
    unfold cyl8Project cyl8Axial
    linear_combination (a 0*d 0+a 1*d 1+a 2*d 2)^2*hunit
  change (∑ j : Fin 3, d j^2)<ρ^2 at hp
  have ha : |cyl8Axial a d|<ρ := by
    apply (lt_of_pow_lt_pow_left₀ (n := 2) hρ.le)
    rw [sq_abs]
    nlinarith only [hh,hp,sq_nonneg (cyl8Radial a d)]
  exact cyl8_point_mem_interior hcyl g p (ha.trans_le hL)
    (by nlinarith only [hh,hp,sq_nonneg (cyl8Axial a d)])

private theorem fourth_sum_two_zero (f : Fin 3 → ℝ) {i j : Fin 3} (hn : i≠j)
    (hi : f i=0) (hj : f j=0) {B : ℝ} (h : ∀ k, f k≤B) :
    (∑ k, f k)≤B := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j
  · exact (hn rfl).elim
  · change f 0=0 at hi; change f 1=0 at hj; linarith [h 2]
  · change f 0=0 at hi; change f 2=0 at hj; linarith [h 1]
  · change f 1=0 at hi; change f 0=0 at hj; linarith [h 2]
  · exact (hn rfl).elim
  · change f 1=0 at hi; change f 2=0 at hj; linarith [h 0]
  · change f 2=0 at hi; change f 0=0 at hj; linarith [h 1]
  · change f 2=0 at hi; change f 1=0 at hj; linarith [h 0]
  · exact (hn rfl).elim

theorem cyl8_fourth_perpendicular_overlap {K : Set E3} {ρ L : ℝ}
    (hρ : 0<ρ) (hL : ρ≤L/2) (hmax : L≤cyl8LongThreshold ρ)
    (hcyl : FourthCore K ρ L) (g h : Motion) (hg : g '' K ⊆ L • cube)
    (hh : h '' K ⊆ L • cube) {i j : Fin 3} (hn : i≠j)
    (hi : |rotMat g i 2|=1) (hj : |rotMat h j 2|=1) :
    ¬ Disjoint (interior (g '' K)) (interior (h '' K)) := by
  let B := L/2-ρ
  have hb : 0≤B := by dsimp [B]; linarith
  have hBρ : B<ρ := by dsimp [B]; linarith [cyl8_fourth_centre_span hρ hmax]
  have hL0 : 0≤L := by linarith
  obtain ⟨gi,gbox⟩ := cyl8_fourth_axis_box hL0 hcyl g hg i hi
  obtain ⟨hj0,hbox⟩ := cyl8_fourth_axis_box hL0 hcyl h hh j hj
  let p : E3 := WithLp.toLp 2 (fun k : Fin 3 =>
    if k=i then h 0 i else if k=j then g 0 j else (g 0 k+h 0 k)/2)
  have pi : p i=h 0 i := by simp [p]
  have pj : p j=g 0 j := by simp [p,Ne.symm hn]
  have pk (k : Fin 3) (ha : k≠i) (hc : k≠j) : p k=(g 0 k+h 0 k)/2 := by simp [p,ha,hc]
  have hmid (k : Fin 3) (ha : k≠i) (hc : k≠j) : |(g 0 k-h 0 k)/2|≤B := by
    apply abs_le.mpr
    have u := abs_le.mp (gbox k ha)
    have v := abs_le.mp (hbox k hc)
    dsimp only [B]
    constructor <;> linarith only [u.1,u.2,v.1,v.2]
  have hr (v : Motion) (k : Fin 3) (hk : k=i ∨ k=j)
      (he : ∀ q, q≠i → q≠j → |v 0 q-p q|≤B)
      (hother : ∀ q, q≠k → (q=i ∨ q=j) → v 0 q=p q) :
      (∑ q : Fin 3, if q=k then 0 else (v 0 q-p q)^2)<ρ^2 := by
    let f (q : Fin 3) := if q=k then 0 else (v 0 q-p q)^2
    have hzero (q : Fin 3) (hq : q=i ∨ q=j) : f q=0 := by
      by_cases hqk : q=k
      · simp [f,hqk]
      · simp [f,hqk,hother q hqk hq]
    have hs (q : Fin 3) : f q≤B^2 := by
      by_cases hq : q=i ∨ q=j
      · rw [hzero q hq]; positivity
      · have ha : q≠i := fun e => hq (Or.inl e)
        have hc : q≠j := fun e => hq (Or.inr e)
        have hqk : q≠k := by intro e; subst q; exact hq hk
        rw [show f q=(v 0 q-p q)^2 by simp [f,hqk]]
        exact sq_le_sq.mpr (by simpa only [abs_of_nonneg hb] using he q ha hc)
    exact (fourth_sum_two_zero f hn (hzero i (Or.inl rfl)) (hzero j (Or.inr rfl)) hs).trans_lt
      (pow_lt_pow_left₀ hBρ hb (by decide : (2:ℕ)≠0))
  have axg : |g 0 i-p i|<L/2 := by
    rw [gi,pi,zero_sub,abs_neg]
    exact (hbox i hn).trans_lt (by dsimp [B]; linarith)
  have axh : |h 0 j-p j|<L/2 := by
    rw [hj0,pj,zero_sub,abs_neg]
    exact (gbox j (Ne.symm hn)).trans_lt (by dsimp [B]; linarith)
  have rg := hr g i (Or.inl rfl) (fun q ha hc => by
    rw [pk q ha hc,show g 0 q-(g 0 q+h 0 q)/2=(g 0 q-h 0 q)/2 by ring]
    exact hmid q ha hc)
    (fun q hq he => by
      rcases he with e | e
      · exact (hq e).elim
      · subst q; exact pj.symm)
  have rh := hr h j (Or.inr rfl) (fun q ha hc => by
    rw [pk q ha hc,show h 0 q-(g 0 q+h 0 q)/2= -((g 0 q-h 0 q)/2) by ring,abs_neg]
    exact hmid q ha hc)
    (fun q hq he => by
      rcases he with e | e
      · subst q; exact pi.symm
      · exact (hq e).elim)
  intro hd
  exact (Set.disjoint_left.mp hd) (cyl8_fourth_axis_interior hcyl g p i hi axg rg)
    (cyl8_fourth_axis_interior hcyl h p j hj axh rh)

/-- Two permissible placed bodies at s=L share a coordinate axis. -/
theorem cyl8_fourth_common_axis {K : Set E3} {ρ L : ℝ}
    (hρ : 0<ρ) (hL : ρ≤L/2) (hmax : L≤cyl8LongThreshold ρ)
    (hcyl : FourthCore K ρ L) (g h : Motion) (hg : g '' K ⊆ L • cube)
    (hh : h '' K ⊆ L • cube) (hd : Disjoint (interior (g '' K)) (interior (h '' K))) :
    ∃ i : Fin 3, |rotMat g i 2|=1 ∧ |rotMat h i 2|=1 := by
  have hL0 : 0≤L := by linarith
  have hg' := cyl8_fourth_motion_orientation hρ hL0 hmax hcyl g hg
  have hh' := cyl8_fourth_motion_orientation hρ hL0 hmax hcyl h hh
  let B := L/2-ρ
  have hb : 0≤B := by dsimp [B]; linarith
  have hBρ : B<ρ := by dsimp [B]; linarith [cyl8_fourth_centre_span hρ hmax]
  have allcoord (v : Motion) (hv : v '' K ⊆ L • cube)
      (hv' : (∃ i : Fin 3, |rotMat v i 2|=1) ∨ (L=cyl8LongThreshold ρ ∧ v 0=0))
      (j : Fin 3) : |v 0 j|≤B := by
    rcases hv' with ⟨i,hi⟩ | ⟨_,hz⟩
    · obtain ⟨e,h⟩ := cyl8_fourth_axis_box hL0 hcyl v hv i hi
      by_cases hji : j=i
      · subst j; rw [e,abs_zero]; exact hb
      · exact h j hji
    · simpa [hz] using hb
  have overlap (v w : Motion) (hz : v 0=0) (hw : ∀ j : Fin 3, |w 0 j|≤B) :
      ¬ Disjoint (interior (v '' K)) (interior (w '' K)) := by
    let p : E3 := (1/2:ℝ) • w 0
    have hp (j : Fin 3) : p j=w 0 j/2 := by simp [p,PiLp.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
    have hh (j : Fin 3) : (w 0 j)^2 ≤ B^2 :=
      sq_le_sq.mpr (by simpa only [abs_of_nonneg hb] using hw j)
    have hb2 : B^2<ρ^2 := pow_lt_pow_left₀ hBρ hb (by decide : (2:ℕ)≠0)
    have hv : (∑ j : Fin 3, (v 0 j-p j)^2)<ρ^2 := by
      rw [Fin.sum_univ_three,hz,hp 0,hp 1,hp 2]
      simp only [PiLp.zero_apply]
      nlinarith only [hh 0,hh 1,hh 2,hb2,sq_nonneg ρ]
    have hw' : (∑ j : Fin 3, (w 0 j-p j)^2)<ρ^2 := by
      rw [Fin.sum_univ_three,hp 0,hp 1,hp 2]
      nlinarith only [hh 0,hh 1,hh 2,hb2,sq_nonneg ρ]
    intro hdis
    exact (Set.disjoint_left.mp hdis) (cyl8_fourth_ball_interior hρ hL hcyl v p hv)
      (cyl8_fourth_ball_interior hρ hL hcyl w p hw')
  rcases hg' with ⟨i,hi⟩ | ⟨_,hz⟩
  · rcases hh' with ⟨j,hj⟩ | ⟨_,hz⟩
    · by_cases he : i=j
      · subst j; exact ⟨i,hi,hj⟩
      · exact (cyl8_fourth_perpendicular_overlap hρ hL hmax hcyl g h hg hh he hi hj hd).elim
    · exact (overlap h g hz (allcoord g hg (Or.inl ⟨i,hi⟩)) hd.symm).elim
  · exact (overlap g h hz (allcoord h hh hh') hd).elim

theorem cyl8_fourth_project_separated {K : Set E3} {ρ L : ℝ}
    (hρ : 0<ρ) (hL : 0<L) (hcyl : FourthCore K ρ L)
    (g h : Motion) (hg : g '' K ⊆ L • cube) (hh : h '' K ⊆ L • cube)
    (hd : Disjoint (interior (g '' K)) (interior (h '' K))) (i : Fin 3)
    (hi : |rotMat g i 2|=1) (hj : |rotMat h i 2|=1) :
    4*ρ^2 ≤ ∑ j : Fin 3, if j=i then 0 else (g 0 j-h 0 j)^2 := by
  by_contra! hn
  let p : E3 := (1/2:ℝ) • (g 0+h 0)
  have hp (j : Fin 3) : p j=(g 0 j+h 0 j)/2 := by
    simp [p,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul,div_eq_mul_inv,mul_comm] <;> ring
  have gc := (cyl8_fourth_axis_box hL.le hcyl g hg i hi).1
  have hc := (cyl8_fourth_axis_box hL.le hcyl h hh i hj).1
  have a₁ : |g 0 i-p i|<L/2 := by rw [hp i,gc,hc]; simpa using (show 0<L/2 by positivity)
  have a₂ : |h 0 i-p i|<L/2 := by rw [hp i,gc,hc]; simpa using (show 0<L/2 by positivity)
  have hr (w : Motion) (hw : w=g ∨ w=h) :
      (∑ j : Fin 3, if j=i then 0 else (w 0 j-p j)^2)<ρ^2 := by
    have e : 4*(∑ j : Fin 3, if j=i then 0 else (w 0 j-p j)^2) =
        ∑ j : Fin 3, if j=i then 0 else (g 0 j-h 0 j)^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hjj : j=i
      · simp [hjj]
      · rw [ite_eq_right hjj,ite_eq_right hjj,hp j]
        rcases hw with rfl | rfl <;> ring
    linarith
  exact (Set.disjoint_left.mp hd) (cyl8_fourth_axis_interior hcyl g p i hi a₁ (hr g (Or.inl rfl)))
    (cyl8_fourth_axis_interior hcyl h p i hj a₂ (hr h (Or.inr rfl)))

#print axioms cyl8_fourth_common_axis
#print axioms cyl8_fourth_project_separated

#print axioms cyl8_fourth_motion_orientation
#print axioms cyl8_fourth_axis_interior
end
end PackLean.TS1

