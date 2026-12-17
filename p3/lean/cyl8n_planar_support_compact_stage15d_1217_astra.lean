import cyl8n_planar_support_stage15d_1217_astra

/-! Continuity of the planar score, including directions with a zero coordinate. -/
namespace Cyl8Planar
open scoped BigOperators Topology
open Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem weighted_positive_parts (h : Point ι→ℝ) (v : Point ι) :
    weighted v h =
      ∑ j, (max (v j) 0*h (axis j (-1))+max (-v j) 0*h (axis j 1)) := by
  unfold weighted
  apply Finset.sum_congr rfl
  intro j _
  by_cases H : v j < 0
  · simp [polarity,ite_eq_left H,abs_of_neg H,max_eq_right H.le,max_eq_left (by linarith : 0  ≤  -v j)]
  · have HP := le_of_not_gt H
    simp [polarity,ite_eq_right H,abs_of_nonneg HP,max_eq_left HP,max_eq_right (by linarith : -v j  ≤  0)]

omit [DecidableEq ι] in
theorem continuous_mass : Continuous (mass : Point ι→ℝ) := by
  unfold mass
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).abs

omit [DecidableEq ι] in
theorem continuous_support_of_coordinate_bound {P : Set (Point ι)} {h : Point ι→ℝ}
    (hs : IsSupport P h) {C : ℝ} (hc : 0  ≤  C) (hB : ∀ q∈P, ∀ j, |q j|  ≤  C) :
    Continuous h := by
  let K : NNReal := ⟨(Fintype.card ι:ℝ)*C,by positivity⟩
  have hl (v w : Point ι) : h v-h w  ≤  (K:ℝ)*‖v-w‖ := by
    obtain ⟨q,hq,hm⟩ := (hs v).2
    have hq' := (hs w).1 q hq
    have H (j : ι) : (v j-w j)*q j  ≤  C*‖v-w‖ := by
      have hprod := le_abs_self ((v j-w j)*q j)
      rw [abs_mul] at hprod
      have hnorm : |v j-w j|  ≤  ‖v-w‖ := by
        simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (v-w) j
      exact hprod.trans ((mul_le_mul hnorm (hB q hq j) (abs_nonneg _) (norm_nonneg _)).trans_eq (by ring))
    calc
      h v-h w  ≤  dot v q-dot w q := by linarith only [hm,hq']
      _ = ∑ j, (v j-w j)*q j := by simp only [dot,sub_mul,Finset.sum_sub_distrib]
      _  ≤  ∑ _ : ι, C*‖v-w‖ := Finset.sum_le_sum fun i _=>H i
      _ = (K:ℝ)*‖v-w‖ := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        change (Fintype.card ι:ℝ)*(C*‖v-w‖)=((Fintype.card ι:ℝ)*C)*‖v-w‖
        ring
  apply (LipschitzWith.of_dist_le_mul (K := K) (f := h) ?_).continuous
  intro v w
  rw [Real.dist_eq,dist_eq_norm]
  apply abs_le.mpr
  constructor
  · have H := neg_le_neg (hl w v)
    simpa only [neg_sub,norm_sub_rev w v] using H
  · exact hl v w

section Param
variable {A : Type*} [TopologicalSpace A]

theorem continuousOn_family_score {h : A→Point ι→ℝ}
    (hc : Continuous (fun p : A×Point ι=>h p.1 p.2))
    {T : Set (A×Point ι)} (hT : ∀ p∈T, p.2≠0) :
    ContinuousOn (fun p : A×Point ι=>score (h p.1) p.2) T := by
  have hrow (j : ι) (r : ℝ) : Continuous (fun p : A×Point ι=>h p.1 (axis j r)) :=
    hc.comp (continuous_fst.prodMk continuous_const)
  have hweight : Continuous (fun p : A×Point ι=>weighted p.2 (h p.1)) := by
    simp_rw [weighted_positive_parts]
    apply continuous_finsetSum
    intro j _
    have hj : Continuous (fun p : A×Point ι=>p.2 j) := (continuous_apply j).comp continuous_snd
    exact ((hj.max continuous_const).mul (hrow j (-1))).add
      ((hj.neg.max continuous_const).mul (hrow j 1))
  unfold score
  exact (hc.add hweight).continuousOn.div (continuous_mass.comp continuous_snd).continuousOn
    (fun p hp => (mass_pos (hT p hp)).ne')

end Param

omit [DecidableEq ι] in
theorem support_smul_pos {P : Set (Point ι)} {h : Point ι→ℝ} (hs : IsSupport P h)
    (v : Point ι) {t : ℝ} (ht : 0 < t) : h (t • v)=t*h v := by
  obtain ⟨x,hx,ha⟩ := (hs (t • v)).2
  obtain ⟨y,hy,hb⟩ := (hs v).2
  have Hx := (hs v).1 x hx
  have Hy := (hs (t • v)).1 y hy
  rw [dot_smul_left] at ha Hy
  rw [hb] at Hy
  exact le_antisymm (ha ▸ mul_le_mul_of_nonneg_left Hx ht.le) Hy

theorem score_pos_smul {P : Set (Point ι)} {h : Point ι→ℝ} (hs : IsSupport P h)
    (v : Point ι) {t : ℝ} (ht : 0 < t) : score h (t • v)=score h v := by
  have hm : mass (t • v)=t*mass v := by
    simp only [mass,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos ht,Finset.mul_sum]
  have hw : weighted (t • v) h=t*weighted v h := by
    simp only [weighted,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos ht,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hsg : polarity (t*v j)=polarity (v j) := by
      by_cases h0 : v j<0
      · have hp := mul_neg_of_pos_of_neg ht h0
        simp [polarity,hp,h0]
      · have hp := not_lt_of_ge (mul_nonneg ht.le (le_of_not_gt h0))
        simp [polarity,hp,h0]
    rw [hsg]; ring
  unfold score
  rw [support_smul_pos hs v ht,hw,hm,←mul_add,mul_div_mul_left _ _ ht.ne']

def circle : Set Plane := {v | dot v v=1}

theorem circle_nonzero {v : Plane} (hv : v∈circle) : v≠0 := by
  intro H
  change dot v v=1 at hv
  simp [H,dot] at hv

theorem normalized_direction_same_score {P : Set Plane} {h : Plane→ℝ}
    (hs : IsSupport P h) {v : Plane} (hv : v≠0) :
    ∃ w∈circle, score h w=score h v := by
  let R := Real.sqrt (dot v v)
  have hR0 : 0 < R := Real.sqrt_pos.2 (dot_self_pos hv)
  have hR2 : R^2=dot v v := Real.sq_sqrt (dot_self_pos hv).le
  refine ⟨R⁻¹ • v,?_,score_pos_smul hs v (inv_pos.mpr hR0)⟩
  change dot (R⁻¹ • v) (R⁻¹ • v)=1
  rw [dot_smul_left,dot_smul_right,←hR2,pow_two,←mul_assoc R⁻¹ R R,
    inv_mul_cancel₀ hR0.ne',one_mul,inv_mul_cancel₀ hR0.ne']

theorem circle_compact : IsCompact circle := by
  have hh : Continuous (fun x : Plane => dot x x) := by
    unfold dot
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i)
  have hc : IsClosed circle := isClosed_eq hh continuous_const
  apply (isCompact_closedBall (0:Plane) 1).of_isClosed_subset hc
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)  ≤  1)).2
  intro i
  rw [Real.norm_eq_abs]
  apply coordinate_abs_le_of_disc (by norm_num)
  change dot x x  ≤  (1:ℝ)^2
  norm_num
  exact hx.le

theorem circle_nonempty : circle.Nonempty :=
  ⟨axis 0 1,by change dot (axis 0 1) (axis 0 1)=1; rw [dot_axis]; simp [axis]⟩

section Param
variable {A : Type*} [TopologicalSpace A]

/-- A compact orientation-parameter set and jointly continuous support
give an actually attained score minimum, not just an infimum. -/
theorem exists_score_minimizer_on_compact_family {T : Set A} {P : A→Set Plane} {h : A→Plane→ℝ}
    (hc : IsCompact T) (hT : T.Nonempty) (hs : ∀ a∈T, IsSupport (P a) (h a))
    (hcont : Continuous (fun p : A×Plane=>h p.1 p.2)) :
    ∃ a∈T, ∃ v∈circle, ∀ b∈T, ∀ w, w≠0 → score (h a) v  ≤  score (h b) w := by
  let s := T ×ˢ circle
  have hs' : ContinuousOn (fun p : A×Plane=>score (h p.1) p.2) s :=
    continuousOn_family_score hcont (fun p hp=>circle_nonzero hp.2)
  obtain ⟨⟨a,v⟩,ha,hm⟩ := (hc.prod circle_compact).exists_isMinOn
    (hT.prod circle_nonempty) hs'
  refine ⟨a,ha.1,v,ha.2,?_⟩
  intro b hb w hw
  obtain ⟨u,hu,huEq⟩ := normalized_direction_same_score (hs b hb) hw
  have H := hm (show (b,u)∈s from ⟨hb,hu⟩)
  change score (h a) v ≤ score (h b) u at H
  rwa [huEq] at H

end Param

#print axioms continuous_support_of_coordinate_bound
#print axioms continuousOn_family_score
#print axioms score_pos_smul
#print axioms circle_compact
#print axioms exists_score_minimizer_on_compact_family
end Cyl8Planar
