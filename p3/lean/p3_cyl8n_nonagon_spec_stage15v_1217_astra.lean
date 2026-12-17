import p3_cyl8n_nonagon_wall_model_stage15v_1217_astra
import p3_cyl8n_stage15u_minima_1217_astra

/-! CYL8N 15v second adapter: concrete disk/closure assumptions and the
exact positive dilation to the existing unit-edge PackLean definition. -/

namespace P3Cyl8NNonagonSpec15v

open Set Real
open P3Cyl8NSupport15c P3Cyl8NPlanar15l P3Cyl8NNonagonModel15v
open P3Cyl8NPlacement15p P3Cyl8NUpper15m
open PackLean.NS5L

theorem encode_norm_sq (w : E2) :
    Cyl8Planar.dot (encode w) (encode w) = ‖w‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl (fun i _ => by change w i*w i = (w i)^2; ring)

theorem wallBase_convex : Convex ℝ wallBase := by
  let T : E2 ≃ₗ[ℝ] Cyl8Planar.Plane := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
  have H : Convex ℝ (Cyl8Planar.regularWallPolygon 9) := by
    rw [←Cyl8Planar.cornerHull_eq_regularWallPolygon (by norm_num : 3 ≤ 9)]
    exact convex_convexHull ℝ _
  exact H.linear_preimage T.toLinearMap

theorem wallBase_closed : IsClosed wallBase :=
  (Cyl8Planar.regular_wall_compact (by norm_num : 3 ≤ 9)).isClosed.preimage encode.continuous

theorem wallBase_inner_disc (q : E2) (hq : ‖q‖ ≤ 1) : q∈wallBase := by
  apply Cyl8Planar.disc_one_subset_regular_wall 9
  change Cyl8Planar.dot (encode q) (encode q) ≤ (1:ℝ)^2
  rw [encode_norm_sq]
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hq

theorem wallBase_outer_disc (q : E2) (hq : q∈wallBase) : ‖q‖ ≤ (1065/1000:ℝ) := by
  have H : Cyl8Planar.orient turnFrame (encode q) ∈ encode '' P3Cyl8NNonagonPlacement15q.nonagonBase := by
    rw [nonagonBase_eq_rotated_wall]
    exact ⟨encode q,hq,rfl⟩
  obtain ⟨u,hu,huq⟩ := H
  have hh : ‖u‖^2 = ‖q‖^2 := by
    rw [←encode_norm_sq,←encode_norm_sq,huq,
      Cyl8Planar.orient_dot turnFrame turnFrame_mem]
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hh).symm.le.trans
    (nonagonBase_outer_disc hu)

/-- Unit-inradius prism, scaled by the actual inradius of the repository's
unit-edge regular prism. The axis height changes by the same factor. -/
theorem prism_eq_smul_regularWall {m : ℕ} (hm : 3 ≤ m) (L : ℝ) :
    prism m L =
      (fun x : PackLean.Formal.E3 => inr m • x) '' uprightPrism (Cyl8Planar.regularWallPolygon m) (L / inr m) := by
  let r : ℝ := inr m
  have hr : 0 < r := inr_pos hm
  have hi : 0 < r⁻¹ := inv_pos.mpr hr
  have hside (S : ℝ) : r⁻¹*S ≤ 1 ↔ S ≤ r := by
    rw [←inv_mul_cancel₀ hr.ne',mul_le_mul_iff_right₀ hi]
  have hnorm (x : PackLean.Formal.E3) : x∈prism m L ↔
      r⁻¹ • x∈uprightPrism (Cyl8Planar.regularWallPolygon m) (L/r) := by
    change ((∀ j : Fin m, cos (Cyl8Planar.normalAngle m j)*x 0+
      sin (Cyl8Planar.normalAngle m j)*x 1 ≤ r) ∧ |x 2| ≤ L/2) ↔
      ((∀ j : Fin m, cos (Cyl8Planar.normalAngle m j)*(r⁻¹*x 0)+
      sin (Cyl8Planar.normalAngle m j)*(r⁻¹*x 1) ≤ 1) ∧ |r⁻¹*x 2| ≤ (L/r)/2)
    have hs (j : Fin m) :
        cos (Cyl8Planar.normalAngle m j)*(r⁻¹*x 0)+
        sin (Cyl8Planar.normalAngle m j)*(r⁻¹*x 1) =
        r⁻¹*(cos (Cyl8Planar.normalAngle m j)*x 0+sin (Cyl8Planar.normalAngle m j)*x 1) := by ring
    simp_rw [hs,hside,abs_mul,abs_of_pos hi,
      show (L/r)/2=r⁻¹*(L/2) by rw [div_eq_mul_inv]; ring,
      mul_le_mul_iff_right₀ hi]
  ext x
  change x∈prism m L ↔ x∈(fun y : PackLean.Formal.E3 => r • y) '' uprightPrism (Cyl8Planar.regularWallPolygon m) (L/r)
  constructor
  · intro hx
    refine ⟨r⁻¹ • x,(hnorm x).1 hx,?_⟩
    change r • (r⁻¹ • x) = x
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  · rintro ⟨y,hy,rfl⟩
    apply (hnorm _).2
    rwa [smul_smul,inv_mul_cancel₀ hr.ne',one_smul]

/-- The normalized nonagon solid used directly by the 15u theorem
is the same solid as PackLean's `prism 9 L` after positive dilation. -/
theorem prism9_eq_smul_wallBase (L : ℝ) :
    prism 9 L = (fun x : PackLean.Formal.E3 => inr 9 • x) '' UprightPrism (L / inr 9) wallBase := by
  rw [P3Cyl8NExact15u.upright_eq,encode_wallBase]
  exact prism_eq_smul_regularWall (by norm_num) L

/-- Both observed planar extrema exist for the actual normalized nonagon.
K is not claimed in closed form, only the exact uniform interval needed
by the 3D proof; W is the explicit regular-polygon expression. -/
theorem exists_wallBase_K :
    ∃ K, P3Cyl8NLower15r.PlanarLeast wallBase K ∧
      Cyl8Planar.kappa ≤ K ∧ K < 1763/1000 := by
  let P := Cyl8Planar.regularWallPolygon 9
  have hp : Convex ℝ P := by
    rw [show P=Cyl8Planar.regularWallPolygon 9 from rfl,
      ←Cyl8Planar.cornerHull_eq_regularWallPolygon (by norm_num : 3 ≤ 9)]
    exact convex_convexHull ℝ _
  have hc : IsCompact P := Cyl8Planar.regular_wall_compact (by norm_num)
  have hin : Cyl8Planar.disc 1 ⊆ P := Cyl8Planar.disc_one_subset_regular_wall 9
  have hout : P ⊆ Cyl8Planar.disc (109/100) := by
    intro x hx
    obtain ⟨q,rfl⟩ := encode.surjective x
    change Cyl8Planar.dot (encode q) (encode q) ≤ (109/100:ℝ)^2
    rw [encode_norm_sq]
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).2
      ((wallBase_outer_disc q hx).trans (by norm_num))
  obtain ⟨h,hs,f,hf,v,hv,_,hK⟩ := Cyl8Planar.orthogonal_image_score_attained hc hp hin hout
  have hlo := Cyl8Planar.kappa_le_score (Cyl8Planar.imageBase_support hs f)
    (Cyl8Planar.imageBase_inner_disc hin hf) (Cyl8Planar.circle_nonzero hv)
  refine ⟨_,?_,hlo,regular_wall_nonagon_K_upper hK⟩
  unfold P3Cyl8NLower15r.PlanarLeast
  rw [encode_wallBase]
  exact hK

theorem kappa_lower_170 : (17/10:ℝ) ≤ Cyl8Planar.kappa := by
  have hr : 0 < √(2:ℝ) := by positivity
  have hR : √(2:ℝ) ≤ 10/7 := by
    apply (sq_le_sq₀ hr.le (by norm_num)).1
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hInv : (7/10:ℝ) ≤ 1/√2 := (le_div_iff₀ hr).2 (by linarith only [hR])
  unfold Cyl8Planar.kappa
  linarith only [hInv]

/-- Exact normalized two-copy edge for the actual regular nonagon,
parametrized by its well-defined planar optimum K. -/
theorem normalized_nonagon_minima :
    ∃ K, P3Cyl8NLower15r.PlanarLeast wallBase K ∧
      Cyl8Planar.kappa ≤ K ∧ K < 1763/1000 ∧
      ∀ L : ℝ, 0 < L → Cyl8Planar.regularWallW 9 ≤ L →
        L ≤ PackLean.TS1.cyl8LongThreshold 1 →
      PackLean.Formal.IsMinEdge (UprightPrism L wallBase) PackLean.Formal.cube 2
        (P3Cyl8NExact15u.edge L K) ∧
      PackLean.Formal.IsMinEdgeRefl (UprightPrism L wallBase) PackLean.Formal.cube 2
        (P3Cyl8NExact15u.edge L K) := by
  obtain ⟨K,hK,hKlo,hKhi⟩ := exists_wallBase_K
  refine ⟨K,hK,hKlo,hKhi,?_⟩
  intro L hL hWL hT
  have hW : IsLeast {w | Cyl8Planar.SingleFits Cyl8Planar.frames (encode '' wallBase) w}
      (Cyl8Planar.regularWallW 9) := by
    rw [encode_wallBase]
    exact (Cyl8Planar.regular_wall_W_all_orders (by norm_num)).1
  exact P3Cyl8NExact15u.two_copy_exact_minima
    (fun q hq => (wallBase_outer_disc q hq).trans (by norm_num))
    wallBase_inner_disc wallBase_convex wallBase_closed hW hK
    (kappa_lower_170.trans hKlo) hKhi.le hL hWL hT

#print axioms exists_wallBase_K
#print axioms normalized_nonagon_minima
#print axioms wallBase_convex
#print axioms wallBase_closed
#print axioms wallBase_inner_disc
#print axioms wallBase_outer_disc
#print axioms prism_eq_smul_regularWall
#print axioms prism9_eq_smul_wallBase

end P3Cyl8NNonagonSpec15v

