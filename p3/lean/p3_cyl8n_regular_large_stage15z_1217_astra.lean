import p3_cyl8n_nonagon_capacity_stage15v_1217_astra
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! CYL8N 15z-large: applicability for every regular order m ≥ 17,
independent of a closed-form identification of its two-copy planar K. -/
namespace P3Cyl8NRegularLarge15z

open Set Real Cyl8Planar
open P3Cyl8NSupport15c P3Cyl8NPlanar15l P3Cyl8NNonagonSpec15v
open P3Cyl8NPlacement15p PackLean.Formal

noncomputable def base (m : ℕ) : Set E2 := encode ⁻¹' regularWallPolygon m

theorem encode_base (m : ℕ) : encode '' base m = regularWallPolygon m :=
  Set.image_preimage_eq _ encode.surjective

theorem base_convex {m : ℕ} (hm : 3 ≤ m) : Convex ℝ (base m) := by
  let T : E2 ≃ₗ[ℝ] Plane := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
  have H : Convex ℝ (regularWallPolygon m) := by
    rw [←cornerHull_eq_regularWallPolygon hm]
    exact convex_convexHull ℝ _
  exact H.linear_preimage T.toLinearMap

theorem base_closed {m : ℕ} (hm : 3 ≤ m) : IsClosed (base m) :=
  (regular_wall_compact hm).isClosed.preimage encode.continuous

theorem base_inner_disc (m : ℕ) (q : E2) (hq : ‖q‖ ≤ 1) : q∈base m := by
  apply disc_one_subset_regular_wall m
  change dot (encode q) (encode q) ≤ (1:ℝ)^2
  rw [encode_norm_sq]
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).2 hq

theorem base_outer_radius {m : ℕ} (hm : 3 ≤ m) (q : E2) (hq : q∈base m) :
    ‖q‖ ≤ radius m := by
  by_cases hq0 : q=0
  · rw [hq0,norm_zero]; exact (radius_pos hm).le
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  let q' := ‖q‖⁻¹ • q
  have hUc : encode q' ∈ circle := by
    change dot (encode q') (encode q')=1
    rw [encode_norm_sq]
    have h : ‖q'‖=1 := by
      rw [show q'=‖q‖⁻¹ • q from rfl,norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hqpos),inv_mul_cancel₀ hqpos.ne']
    rw [h,one_pow]
  obtain ⟨θ,hθ⟩ := circle_parameter_exists hUc
  have hBound := (regular_wall_directional_support hm θ).1 (encode q) hq
  have hmcos : radius m * cos (wallRemainder m θ - beta m) ≤ radius m := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (cos_le_one _) (radius_pos hm).le
  have h := hBound.trans hmcos
  rw [hθ] at h
  change dot (‖q‖⁻¹ • encode q) (encode q) ≤ radius m at h
  rwa [dot_smul_left,encode_norm_sq,pow_two,←mul_assoc,inv_mul_cancel₀ hqpos.ne',one_mul] at h

theorem wall_outer_radius {m : ℕ} (hm : 3 ≤ m) : regularWallPolygon m ⊆ disc (radius m) := by
  intro q hq
  obtain ⟨u,rfl⟩ := encode.surjective q
  change dot (encode u) (encode u) ≤ (radius m)^2
  rw [encode_norm_sq]
  exact (sq_le_sq₀ (norm_nonneg _) (radius_pos hm).le).2 (base_outer_radius hm u hq)

theorem bounds_radius_and_kappa {m : ℕ} (hm : 17 ≤ m) :
    radius m ≤ (109/100:ℝ) ∧ kappa * radius m < (174/100:ℝ) := by
  have h3 : 3 ≤ m := by omega
  have hβ0 : 0 < beta m := beta_pos (by omega)
  have hmc : (17:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith only [hmc]
  have hβhi : beta m < (315/100:ℝ)/17 := by
    unfold beta
    exact (div_lt_iff₀ hm0).2
      ((show π < (315/100:ℝ) by linarith only [Real.pi_lt_d2]).trans_le (by linarith only [hmc]))
  have hβsq := (sq_lt_sq₀ hβ0.le (by norm_num : 0 ≤ (315/100:ℝ)/17)).2 hβhi
  have hc := Real.one_sub_sq_div_two_lt_cos hβ0.ne'
  have hcos : (4914/5000:ℝ) < cos (beta m) := by linarith only [hβsq,hc]
  have hcos0 := cos_beta_pos h3
  have hr : radius m < (5000/4914:ℝ) := by
    unfold radius
    rw [←one_div]
    exact (div_lt_iff₀ hcos0).2 (by linarith only [hcos])
  have hs0 : 0 < √(2:ℝ) := by positivity
  have hsLo : (707/500:ℝ) < √2 := by
    apply (sq_lt_sq₀ (by norm_num) hs0.le).1
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hInv : 1/√(2:ℝ) < (708/1000:ℝ) :=
    (div_lt_iff₀ hs0).2 (by linarith only [hsLo])
  have hk : kappa < (427/250:ℝ) := by unfold kappa; linarith only [hInv]
  refine ⟨hr.le.trans (by norm_num),?_⟩
  calc
    kappa*radius m ≤ (427/250:ℝ)*radius m :=
      mul_le_mul_of_nonneg_right hk.le (radius_pos h3).le
    _ < (427/250:ℝ)*(5000/4914) := mul_lt_mul_of_pos_left hr (by norm_num)
    _ < (174/100:ℝ) := by norm_num

private theorem support_unit_le_radius {P : Set Plane} {h : Plane → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hout : P ⊆ disc R) (hs : IsSupport P h) {v : Plane} (hv : v∈circle) :
    h v ≤ R := by
  obtain ⟨q,hq,hEq⟩ := (hs v).2
  rw [←hEq]
  have hsq : dot q q ≤ R^2 := hout hq
  have hg : (dot v q)^2+(v 0*q 1-v 1*q 0)^2=dot v v*dot q q := by
    simp only [dot,Fin.sum_univ_two]
    ring
  change dot v v=1 at hv
  rw [hv,one_mul] at hg
  refine (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) hR).1 ?_)
  rw [sq_abs]
  nlinarith only [hg,hsq,sq_nonneg (v 0*q 1-v 1*q 0)]

private theorem exists_diagonal_upper {P : Set Plane} {h : Plane → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hout : P ⊆ disc R) (hs : IsSupport P h) :
    ∃ u∈circle, score h u ≤ kappa*R := by
  let t : ℝ := (√2)⁻¹
  let u : Plane := fun _=>t
  have hs0 : 0 < √(2:ℝ) := by positivity
  have ht : 0 < t := inv_pos.mpr hs0
  have ht2 : t*t+t*t=1 := by
    dsimp only [t]
    have H := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    field_simp
    nlinarith only [H]
  have hu : u∈circle := by
    change dot u u=1
    simpa only [dot,Fin.sum_univ_two,u] using ht2
  refine ⟨u,hu,?_⟩
  have hU := support_unit_le_radius hR hout hs hu
  have hA (i : Fin 2) : h (axis i (-1)) ≤ R := by
    apply support_unit_le_radius hR hout hs
    change dot (axis i (-1)) (axis i (-1))=1
    simp [dot_axis,axis]
  have hscore : score h u=(h u+(t*h (axis 0 (-1))+t*h (axis 1 (-1))))/(t+t) := by
    simp [score,weighted,mass,Fin.sum_univ_two,u,abs_of_pos ht,polarity,not_lt.mpr ht.le,two_mul]
  rw [hscore]
  apply (div_le_iff₀ (add_pos ht ht)).2
  have hident : kappa*R*(t+t) = R+(t*R+t*R) := by
    have hInv : 1/√(2:ℝ)=t := by exact one_div _
    rw [kappa,hInv]
    linear_combination R*ht2
  rw [hident]
  linarith only [hU,mul_le_mul_of_nonneg_left (hA 0) ht.le,mul_le_mul_of_nonneg_left (hA 1) ht.le]

/-- The actual planar minimum exists for every regular order ≥17, and
its rigorous upper bound is independent of the exact-angle formula. -/
theorem exists_regular_K {m : ℕ} (hm : 17 ≤ m) :
    ∃ K, P3Cyl8NLower15r.PlanarLeast (base m) K ∧ kappa ≤ K ∧
      K ≤ kappa*radius m ∧ K < 174/100 := by
  have h3 : 3 ≤ m := by omega
  obtain ⟨hR,hk⟩ := bounds_radius_and_kappa hm
  let P := regularWallPolygon m
  have hC : Convex ℝ P := by
    rw [show P=regularWallPolygon m from rfl,←cornerHull_eq_regularWallPolygon h3]
    exact convex_convexHull ℝ _
  have hCpt : IsCompact P := regular_wall_compact h3
  have hin : disc 1⊆P := disc_one_subset_regular_wall m
  have houtR : P⊆disc (radius m) := wall_outer_radius h3
  have hout : P⊆disc (109/100) := by
    intro x hx
    have hh : dot x x≤(radius m)^2 := houtR hx
    exact hh.trans ((sq_le_sq₀ (radius_pos h3).le (by norm_num)).2 hR)
  obtain ⟨h,hs,f,hf,v,hv,hmin,hK⟩ := orthogonal_image_score_attained hCpt hC hin hout
  have hLo := kappa_le_score (imageBase_support hs f) (imageBase_inner_disc hin hf) (circle_nonzero hv)
  obtain ⟨u,hu,hU⟩ := exists_diagonal_upper (radius_pos h3).le
    (imageBase_outer_disc houtR hf) (imageBase_support hs f)
  have hHi := (hmin f hf u hu).trans hU
  refine ⟨_,?_,hLo,hHi,hHi.trans_lt hk⟩
  unfold P3Cyl8NLower15r.PlanarLeast
  rw [encode_base]
  exact hK

/-- Explicit applicability of the full 15y theorem, for all regular
m ≥ 17. Only K's exact angular closed form is deliberately omitted. -/
theorem regular_large_minimum_and_capacity {m : ℕ} (hm : 17 ≤ m) :
    ∃ K, P3Cyl8NLower15r.PlanarLeast (base m) K ∧ kappa ≤ K ∧
      K ≤ kappa * radius m ∧ K < 174/100 ∧
      ∀ L : ℝ, regularWallW m ≤ L → L ≤ PackLean.TS1.cyl8LongThreshold 1 →
      let s := P3Cyl8NExact15u.edge L K
      (IsMinEdge (UprightPrism L (base m)) cube 2 s ∧
        IsMinEdgeRefl (UprightPrism L (base m)) cube 2 s) ∧
      (∀ n : ℕ, (Fits (UprightPrism L (base m)) cube n s ↔ n ≤ P3Cyl8NProfile15y.count L K) ∧
        (FitsRefl (UprightPrism L (base m)) cube n s ↔ n ≤ P3Cyl8NProfile15y.count L K)) := by
  have h3 : 3 ≤ m := by omega
  obtain ⟨K,hK,hlo,hi,hKhi⟩ := exists_regular_K hm
  refine ⟨K,hK,hlo,hi,hKhi,?_⟩
  intro L hWL hT
  have hP : ∀ q∈base m, ‖q‖≤(109/100:ℝ) := fun q hq =>
    (base_outer_radius h3 q hq).trans (bounds_radius_and_kappa hm).1
  have hW : IsLeast {w | SingleFits frames (encode '' base m) w} (regularWallW m) := by
    rw [encode_base]
    exact (regular_wall_W_all_orders h3).1
  exact P3Cyl8NProfile15y.transfer_minimum_and_capacity hP (base_inner_disc m)
    (base_convex h3) (base_closed h3) hW hK (hKhi.le.trans (by norm_num)) hWL hT

#print axioms regular_large_minimum_and_capacity
#print axioms base_inner_disc
#print axioms base_outer_radius
#print axioms bounds_radius_and_kappa
#print axioms exists_regular_K

/-- Same elementary outer-circle proof with the relaxed numerical ceiling
actually accepted by 15y. This does not weaken the m≥17 result above. -/
theorem bounds_radius_and_kappa_relaxed {m : ℕ} (hm : 13 ≤ m) :
    radius m ≤ (109/100:ℝ) ∧ kappa * radius m < (1763/1000:ℝ) := by
  have h3 : 3 ≤ m := by omega
  have hβ0 : 0 < beta m := beta_pos (by omega)
  have hmc : (13:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith only [hmc]
  have hβhi : beta m < (315/100:ℝ)/13 := by
    unfold beta
    exact (div_lt_iff₀ hm0).2
      ((show π < (315/100:ℝ) by linarith only [Real.pi_lt_d2]).trans_le (by linarith only [hmc]))
  have hβsq := (sq_lt_sq₀ hβ0.le (by norm_num : 0 ≤ (315/100:ℝ)/13)).2 hβhi
  have hc := Real.one_sub_sq_div_two_lt_cos hβ0.ne'
  have hcos : (4853/5000:ℝ) < cos (beta m) := by linarith only [hβsq,hc]
  have hcos0 := cos_beta_pos h3
  have hr : radius m < (5000/4853:ℝ) := by
    unfold radius
    rw [←one_div]
    exact (div_lt_iff₀ hcos0).2 (by linarith only [hcos])
  have hs0 : 0 < √(2:ℝ) := by positivity
  have hsLo : (707/500:ℝ) < √2 := by
    apply (sq_lt_sq₀ (by norm_num) hs0.le).1
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hInv : 1/√(2:ℝ) < (708/1000:ℝ) :=
    (div_lt_iff₀ hs0).2 (by linarith only [hsLo])
  have hk : kappa < (427/250:ℝ) := by unfold kappa; linarith only [hInv]
  refine ⟨hr.le.trans (by norm_num),?_⟩
  calc
    kappa*radius m ≤ (427/250:ℝ)*radius m :=
      mul_le_mul_of_nonneg_right hk.le (radius_pos h3).le
    _ < (427/250:ℝ)*(5000/4853) := mul_lt_mul_of_pos_left hr (by norm_num)
    _ < (1763/1000:ℝ) := by norm_num

theorem exists_regular_K_relaxed {m : ℕ} (hm : 13 ≤ m) :
    ∃ K, P3Cyl8NLower15r.PlanarLeast (base m) K ∧ kappa ≤ K ∧
      K ≤ kappa*radius m ∧ K < 1763/1000 := by
  have h3 : 3 ≤ m := by omega
  obtain ⟨hR,hk⟩ := bounds_radius_and_kappa_relaxed hm
  let P := regularWallPolygon m
  have hC : Convex ℝ P := by
    rw [show P=regularWallPolygon m from rfl,←cornerHull_eq_regularWallPolygon h3]
    exact convex_convexHull ℝ _
  have hCpt : IsCompact P := regular_wall_compact h3
  have hin : disc 1⊆P := disc_one_subset_regular_wall m
  have houtR : P⊆disc (radius m) := wall_outer_radius h3
  have hout : P⊆disc (109/100) := by
    intro x hx
    have hh : dot x x≤(radius m)^2 := houtR hx
    exact hh.trans ((sq_le_sq₀ (radius_pos h3).le (by norm_num)).2 hR)
  obtain ⟨h,hs,f,hf,v,hv,hmin,hK⟩ := orthogonal_image_score_attained hCpt hC hin hout
  have hLo := kappa_le_score (imageBase_support hs f) (imageBase_inner_disc hin hf) (circle_nonzero hv)
  obtain ⟨u,hu,hU⟩ := exists_diagonal_upper (radius_pos h3).le
    (imageBase_outer_disc houtR hf) (imageBase_support hs f)
  have hHi := (hmin f hf u hu).trans hU
  refine ⟨_,?_,hLo,hHi,hHi.trans_lt hk⟩
  unfold P3Cyl8NLower15r.PlanarLeast
  rw [encode_base]
  exact hK

theorem regular_relaxed_minimum_and_capacity {m : ℕ} (hm : 13 ≤ m) :
    ∃ K, P3Cyl8NLower15r.PlanarLeast (base m) K ∧ kappa ≤ K ∧
      K ≤ kappa * radius m ∧ K < 1763/1000 ∧
      ∀ L : ℝ, regularWallW m ≤ L → L ≤ PackLean.TS1.cyl8LongThreshold 1 →
      let s := P3Cyl8NExact15u.edge L K
      (IsMinEdge (UprightPrism L (base m)) cube 2 s ∧
        IsMinEdgeRefl (UprightPrism L (base m)) cube 2 s) ∧
      (∀ n : ℕ, (Fits (UprightPrism L (base m)) cube n s ↔ n ≤ P3Cyl8NProfile15y.count L K) ∧
        (FitsRefl (UprightPrism L (base m)) cube n s ↔ n ≤ P3Cyl8NProfile15y.count L K)) := by
  have h3 : 3 ≤ m := by omega
  obtain ⟨K,hK,hlo,hi,hKhi⟩ := exists_regular_K_relaxed hm
  refine ⟨K,hK,hlo,hi,hKhi,?_⟩
  intro L hWL hT
  have hP : ∀ q∈base m, ‖q‖≤(109/100:ℝ) := fun q hq =>
    (base_outer_radius h3 q hq).trans (bounds_radius_and_kappa_relaxed hm).1
  have hW : IsLeast {w | SingleFits frames (encode '' base m) w} (regularWallW m) := by
    rw [encode_base]
    exact (regular_wall_W_all_orders h3).1
  exact P3Cyl8NProfile15y.transfer_minimum_and_capacity hP (base_inner_disc m)
    (base_convex h3) (base_closed h3) hW hK hKhi.le hWL hT

#print axioms bounds_radius_and_kappa_relaxed
#print axioms exists_regular_K_relaxed
#print axioms regular_relaxed_minimum_and_capacity

end P3Cyl8NRegularLarge15z

