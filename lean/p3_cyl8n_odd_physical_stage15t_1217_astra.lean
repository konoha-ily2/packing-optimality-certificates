import p3_cyl8n_odd_exact_stage15t_1217_astra
import p3_cyl8n_all_order_stage15z_1217_astra

/-! Absolute-unit geometry for the closed odd-order formula; no
new packing assumptions relative to the normalized 15y theorem. -/
namespace P3Cyl8NOddPhysical15t
open Real Set Cyl8Planar P3Cyl8NCap15c P3Cyl8NRegularLarge15z P3Cyl8NOddExact15t
open PackLean.Formal PackLean.NS5L P3Cyl8NRegularTransfer15z

private theorem radius_guard {m : ℕ} (hm : 9 ≤ m) : radius m≤(109/100:ℝ) := by
  have hB : beta m≤beta 9 := by
    unfold beta
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hm)
  have hCos := cos_le_cos_of_nonneg_of_le_pi (beta_pos (show 0 < m by omega)).le
    (by unfold beta; norm_num; linarith [Real.pi_pos]) hB
  have H := one_div_le_one_div_of_le (cos_beta_pos (by norm_num : 3 ≤ 9)) hCos
  unfold radius
  rw [←one_div]
  exact H.trans (P3Cyl8NNonagonK15q.nonagon_radius_upper.trans (by norm_num : (1065/1000:ℝ)≤109/100))

theorem oddK_11_upper : oddK 11 < (1763/1000:ℝ) := by
  have hb : 0≤beta 11 := (beta_pos (by norm_num : 0 < 11)).le
  have hβ : beta 11≤(29/100:ℝ) := by unfold beta; norm_num; linarith only [Real.pi_lt_d2]
  have hCos : (95/100:ℝ)≤cos (beta 11) := by
    have h := (sq_le_sq₀ hb (by norm_num : (0:ℝ)≤29/100)).2 hβ
    linarith only [h,Real.one_sub_sq_div_two_le_cos (x:=beta 11)]
  have hR := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<95/100) hCos
  have heta : eta≤(708/1000:ℝ) := by
    apply (sq_le_sq₀ eta_nonneg (by norm_num)).1
    rw [eta_sq]
    norm_num
  have h₁ := mul_le_mul_of_nonneg_left (cos_le_one (oddOffset 11))
    (radius_pos (by norm_num : 3≤11)).le
  rw [oddK,show oddBest 11=0 by norm_num [oddBest]]
  simp [P3Cyl8NOddScalar15t.first]
  have hR' : radius 11 ≤ 1/(95/100:ℝ) := by simpa only [radius,one_div] using hR
  linarith only [heta,h₁,hR']

theorem oddK_upper {m : ℕ} (hm : 9 ≤ m) (ho : m%2=1) :
    oddK m < (1763/1000:ℝ) := by
  have hK := regular_odd_K_least hm ho
  by_cases hM : 13 ≤ m
  · obtain ⟨K,hK',_,_,hHi⟩ := exists_regular_K_relaxed hM
    exact (hK.2 hK'.1).trans_lt hHi
  · have H : m=9 ∨ m=11 := by omega
    rcases H with h|h <;> subst m
    · have h9 := P3Cyl8NFacetFold15t.nonagon_planar_minimum_closed
      change P3Cyl8NLower15r.PlanarLeast (base 9) _ at h9
      exact (hK.2 h9.1).trans_lt P3Cyl8NNonagonK15q.paperK_strict_upper
    · exact oddK_11_upper

theorem physical_regular_odd_closed_minimum_and_capacity {m : ℕ} (hm : 9 ≤ m) (ho : m%2=1)
    {L : ℝ} (hW : regularWallW m≤L/inr m) (hT : L/inr m≤PackLean.TS1.cyl8LongThreshold 1) :
    let s := inr m * P3Cyl8NExact15u.edge (L / inr m) (oddK m)
    (IsMinEdge (prism m L) cube 2 s ∧ IsMinEdgeRefl (prism m L) cube 2 s) ∧
    (∀ n : ℕ, (Fits (prism m L) cube n s ↔ n ≤ if L=inr m*oddK m then 4 else 2) ∧
      (FitsRefl (prism m L) cube n s ↔ n ≤ if L=inr m*oddK m then 4 else 2)) :=
  physical_regular_minimum_and_capacity_of_planar_bound (by omega)
    (radius_guard hm) (regular_odd_K_least hm ho) (oddK_upper hm ho).le hW hT

#print axioms oddK_11_upper
#print axioms oddK_upper
#print axioms physical_regular_odd_closed_minimum_and_capacity
end P3Cyl8NOddPhysical15t

