import p4_sharp_extra_gap_stage5z_1217_astra

/-! The strong coefficient dominates the earlier paper-only radical,
including its exact denominator as it appears in the earlier manuscript. -/
namespace P4SharpExtra
open scoped InnerProductSpace Pointwise

noncomputable def paperU (d : ℕ) : ℝ := Real.sqrt (((d:ℝ)-1)/(2*(d:ℝ)))
noncomputable def paperD (d : ℕ) : ℝ := Real.sqrt (1-1/(d:ℝ)^2)

noncomputable def paperRadical (d : ℕ) : ℝ :=
  2*(1-paperU d)/((d:ℝ)*(1+1/(1-paperD d)))

theorem paperRadical_scaled_le {d : ℕ} (hd : 2 ≤ d) :
    paperRadical d*(d:ℝ) ≤ 1/(2*(d:ℝ)^2) := by
  let D := paperD d
  let U := paperU d
  have hdR : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ)<d := by linarith
  have hp2 : (0:ℝ)<(d:ℝ)^2 := by positivity
  have hp4 : (4:ℝ) ≤ (d:ℝ)^2 := by
    have H := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hdR 2
    norm_num at H
    exact H
  have uha : 0 ≤ ((d:ℝ)-1)/(2*(d:ℝ)) := div_nonneg (by linarith) (by positivity)
  have hu : (1/2:ℝ) ≤ U := by
    apply (Real.le_sqrt (by norm_num : (0:ℝ) ≤ 1/2) uha).2
    exact (le_div_iff₀ (by positivity : 0<2*(d:ℝ))).2 (by linarith)
  have hsq : 0 ≤ 1-1/(d:ℝ)^2 := by
    have h : 1/(d:ℝ)^2 ≤ 1 := (div_le_iff₀ hp2).2 (by linarith)
    linarith only [h]
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hD2 : D^2=1-1/(d:ℝ)^2 := Real.sq_sqrt hsq
  have hdivp : 0<1/(d:ℝ)^2 := by positivity
  have hD1 : D<1 := by
    by_contra! h
    have hp' := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ D+1 by linarith)
    nlinarith only [hp',hD2,hdivp]
  have hP : (1-D)*(1+D)=1/(d:ℝ)^2 := by nlinarith only [hD2]
  have hM : (2:ℝ) ≤ (2-D)*(1+D) := by
    nlinarith only [mul_nonneg hD0 (show 0 ≤ 1-D by linarith)]
  have h1 : 0<1-D := sub_pos.mpr hD1
  have h2 : 0<2-D := by linarith
  have h3 : 0<1+D := by linarith
  have hden : 0<1+1/(1-D) := by positivity
  calc
    paperRadical d*(d:ℝ) = 2*(1-U)/(1+1/(1-D)) := by
      change (2*(1-U)/((d:ℝ)*(1+1/(1-D))))*(d:ℝ)=_
      rw [div_mul_eq_div_div_swap,div_mul_cancel₀ _ hp.ne']
    _  ≤  1/(1+1/(1-D)) := div_le_div_of_nonneg_right (by linarith) hden.le
    _ = (1-D)/(2-D) := by
      apply (div_eq_div_iff hden.ne' h2.ne').2
      field_simp; ring
    _ = ((1-D)*(1+D))/((2-D)*(1+D)) := by
      apply (div_eq_div_iff h2.ne' (mul_pos h2 h3).ne').2
      ring
    _ = (1/(d:ℝ)^2)/((2-D)*(1+D)) := by rw [hP]
    _  ≤  (1/(d:ℝ)^2)/2 := div_le_div_of_nonneg_left hdivp.le (by norm_num) hM
    _ = 1/(2*(d:ℝ)^2) := by rw [div_div,mul_comm ((d:ℝ)^2) (2:ℝ)]

private theorem lt_gapB_of_negative {k t : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 3/4) (_ht0 : 0 ≤ t)
    (hneg : (1-k^2)*t^2+(4-2*k^2)*t<k^2) : t<gapB k := by
  have hSq := pow_le_pow_left₀ hk0 hk1 2
  by_contra! h
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gapB_nonneg hk0 hk1) h 2)
    (show 0 ≤ 1-k^2 by linarith)
  have h2 := mul_le_mul_of_nonneg_left h (show 0 ≤ 4-2*k^2 by linarith)
  linarith only [h1,h2,hneg,gapB_polynomial hk0 hk1]

private theorem eighth_lt_gap_root {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 3/4) :
    (1/8:ℝ)<Real.sqrt (8/(1+k))-2 := by
  have hp : 0<1+k := by linarith
  have hh : (17/8:ℝ)^2<8/(1+k) := (lt_div_iff₀ hp).2 (by linarith only [hk1])
  have hr := Real.sq_sqrt (show 0 ≤ 8/(1+k) from div_nonneg (by norm_num) hp.le)
  have hs : 0 ≤ Real.sqrt (8/(1+k)) := Real.sqrt_nonneg _
  by_contra! h
  have h' : Real.sqrt (8/(1+k)) ≤ 17/8 := by linarith
  have ht := pow_le_pow_left₀ hs h' 2
  linarith only [hr,hh,ht]

theorem paperRadical_lt_sharp {d : ℕ} (hd : 2 ≤ d) :
    paperRadical d<sharpGap d/(d:ℝ) := by
  let k := gapK d
  have hkL : (1/2:ℝ) ≤ k := (gapK_bounds hd).1
  have hk0 : 0 ≤ k := by linarith
  have hkU : k ≤ 3/4 := (gapK_bounds hd).2
  have hkSq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hkL 2
  have hr := eighth_lt_gap_root hk0 hkU
  have hdp : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  apply (lt_div_iff₀ hdp).2
  have hOld := paperRadical_scaled_le hd
  by_cases he : d=2
  · subst d
    have hke : k=3/4 := by norm_num [k,gapK]
    have hnew : (1/8:ℝ)<gapB k := lt_gapB_of_negative hk0 hkU (by norm_num) (by rw [hke]; norm_num)
    have hNew : (1/8:ℝ)<sharpGap 2 := lt_min_iff.mpr ⟨hnew,hr⟩
    norm_num at hOld
    exact hOld.trans_lt hNew
  · have hd3 : (3:ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
    have hds := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hd3 2
    have hsmall : 1/(2*(d:ℝ)^2) ≤ 1/18 := by
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (by linarith only [hds])
    have hnew : (1/16:ℝ)<gapB k := lt_gapB_of_negative hk0 hkU (by norm_num)
      (by nlinarith only [hkSq])
    have hNew : (1/16:ℝ)<sharpGap d := lt_min_iff.mpr ⟨hnew,by linarith only [hr]⟩
    exact (hOld.trans hsmall).trans_lt (lt_trans (by norm_num) hNew)

theorem regular_simplex_paper_radical_inball_packing {d n : ℕ} {a r : ℝ}
    (hd : 2 ≤ d) (hn : d+2<n) (hr : 0<r)
    (v : Fin (d+1)→EuclideanSpace ℝ (Fin d))
    (hv : P4SimplexWalls.Gram d v)
    (K : Fin n→Set (EuclideanSpace ℝ (Fin d))) (p : Fin n→EuclideanSpace ℝ (Fin d))
    (hin : ∀ i, Metric.closedBall (p i) r⊆K i)
    (hfit : ∀ i, K i⊆{z | ∀ j, ⟪-v j,z⟫_ℝ ≤ a})
    (hdis : ∀ i j, i≠j → Disjoint (interior (K i)) (interior (K j))) :
    1+2/(d:ℝ)+paperRadical d<a/r := by
  have H := paperRadical_lt_sharp hd
  have G := regular_simplex_sharp_gap_inball_packing hd hn hr v hv K p hin hfit hdis
  linarith only [H,G]

#print axioms paperRadical_scaled_le
#print axioms paperRadical_lt_sharp
#print axioms regular_simplex_paper_radical_inball_packing
end P4SharpExtra
