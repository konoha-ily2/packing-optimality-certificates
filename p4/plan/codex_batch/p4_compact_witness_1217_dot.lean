import p4_crosspoly_body_1217_astra
import p4_weak_separation_1217_astra
import p4_quantitative_packing_1217_dot

namespace P4CompactWitness
open scoped InnerProductSpace
variable {E P I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace P]

/-- Compact finite-dimensional witness formulation of the attainment step.
The parser accepts any continuous parametrization: matrix columns or operators.
The scalar inequalities are weak, including all contacts. -/
theorem least_of_compact_parameters (D : Set P) (hD : IsCompact D)
    (height : P → ℝ) (hh : Continuous height) (K : Set E)
    (place : I → E → P → E) (hp : ∀ i x, Continuous (place i x))
    (walls : J → E) (normal : I → I → P → E)
    (hn : ∀ i j, Continuous (normal i j))
    (F : Set P) (hF : IsClosed F)
    (hne : (D ∩ F ∩ {p | (∀ i j x, x ∈ K → ⟪walls j, place i x p⟫_ℝ ≤ height p) ∧
        (∀ i j, i ≠ j → ∀ x ∈ K, ∀ y ∈ K,
          ⟪normal i j p, place i x p - place j y p⟫_ℝ ≤ 0)}).Nonempty) :
    ∃ p ∈ D ∩ F ∩ {p | (∀ i j x, x ∈ K → ⟪walls j, place i x p⟫_ℝ ≤ height p) ∧
        (∀ i j, i ≠ j → ∀ x ∈ K, ∀ y ∈ K,
          ⟪normal i j p, place i x p - place j y p⟫_ℝ ≤ 0)},
      IsLeast (height '' (D ∩ F ∩ {q | (∀ i j x, x ∈ K → ⟪walls j, place i x q⟫_ℝ ≤ height q) ∧
        (∀ i j, i ≠ j → ∀ x ∈ K, ∀ y ∈ K,
          ⟪normal i j q, place i x q - place j y q⟫_ℝ ≤ 0)})) (height p) := by
  let W := {p | ∀ i j x, x ∈ K → ⟪walls j, place i x p⟫_ℝ ≤ height p}
  let S := {p | ∀ i j, i ≠ j → ∀ x ∈ K, ∀ y ∈ K,
    ⟪normal i j p, place i x p - place j y p⟫_ℝ ≤ 0}
  have hW : IsClosed W := by
    change IsClosed {p | ∀ i j x (_ : x ∈ K), ⟪walls j, place i x p⟫_ℝ ≤ height p}
    simp only [Set.ofPred_forall]
    apply isClosed_iInter; intro i
    apply isClosed_iInter; intro j
    apply isClosed_iInter; intro x
    apply isClosed_iInter; intro _
    exact isClosed_le (continuous_const.inner (hp i x)) hh
  have hS : IsClosed S := by
    change IsClosed {p | ∀ i j (_ : i ≠ j) x (_ : x ∈ K) y (_ : y ∈ K),
        ⟪normal i j p, place i x p - place j y p⟫_ℝ ≤ 0}
    simp only [Set.ofPred_forall]
    apply isClosed_iInter; intro i
    apply isClosed_iInter; intro j
    apply isClosed_iInter; intro _
    apply isClosed_iInter; intro x
    apply isClosed_iInter; intro _
    apply isClosed_iInter; intro y
    apply isClosed_iInter; intro _
    exact isClosed_le ((hn i j).inner ((hp i x).sub (hp j y))) continuous_const
  have hC : IsCompact (D ∩ F ∩ (W ∩ S)) := (hD.inter_right hF).inter_right (hW.inter hS)
  obtain ⟨p,hp,hmin⟩ := hC.exists_isMinOn hne hh.continuousOn
  refine ⟨p,hp,Set.mem_image_of_mem _ hp,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  exact hmin hq

#print axioms P4CompactWitness.least_of_compact_parameters
end P4CompactWitness

namespace P4CompactWitness
open scoped InnerProductSpace
variable {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem separates_disjoint {A B : Set E} (u : E) (hu : ‖u‖ = 1)
    (h : ∀ x ∈ A, ∀ y ∈ B, ⟪u,x-y⟫_ℝ ≤ 0) :
    Disjoint (interior A) (interior B) := by
  apply Set.disjoint_left.mpr
  intro z hzA hzB
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp isOpen_interior z hzA
  have hx : z + (ε/2) • u ∈ Metric.ball z ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by positivity), hu, mul_one]
    linarith
  have hh := h _ (interior_subset (hb hx)) _ (interior_subset hzB)
  rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hu] at hh
  linarith

/-- A rigid-motion packing predicate with wall constraints, in physical units. -/
def rigidFeasible (I : Type*) (K : Set E) (w : J → E) : Set ℝ :=
  {a | ∃ g : I → E ≃ᵃⁱ[ℝ] E,
    (∀ i, g i '' K ⊆ {x | ∀ j, ⟪w j,x⟫_ℝ ≤ a}) ∧
    ∀ i j, i ≠ j → Disjoint (interior (g i '' K)) (interior (g j '' K))}

private noncomputable def toRigid (L : E →L[ℝ] E) (hL : ∀ x, ‖L x‖ = ‖x‖)
    (t : E) : E ≃ᵃⁱ[ℝ] E :=
  let f : E →ₗᵢ[ℝ] E := ⟨L.toLinearMap,hL⟩
  let e := LinearIsometryEquiv.ofSurjective f
    (LinearMap.injective_iff_surjective.mp f.injective)
  e.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ t)

private theorem toRigid_apply (L : E →L[ℝ] E) (hL : ∀ x, ‖L x‖ = ‖x‖) (t x : E) :
    toRigid L hL t x = L x + t := rfl

set_option maxHeartbeats 1000000 in
theorem rigid_attains {K : Set E} (hK : Convex ℝ K) (hKin : (interior K).Nonempty)
    (hK0 : 0 ∈ K) (w : J → E) {lo a0 : ℝ}
    (loBound : ∀ a ∈ rigidFeasible I K w, lo ≤ a)
    (ha0 : a0 ∈ rigidFeasible I K w) (T : Set E) (hT : IsCompact T)
    (hTcover : ∀ x, (∀ j, ⟪w j,x⟫_ℝ ≤ a0) → x ∈ T) :
    ∃ a, IsLeast (rigidFeasible I K w) a := by
  classical
  let L := E →L[ℝ] E
  let P := ℝ × ((I → L) × ((I → E) × (I → I → E)))
  let height : P → ℝ := Prod.fst
  let lin : P → I → L := fun p => p.2.1
  let shift : P → I → E := fun p => p.2.2.1
  let u : P → I → I → E := fun p => p.2.2.2
  let place : I → E → P → E := fun i x p => lin p i x + shift p i
  let D : Set P := Set.Icc lo a0 ×ˢ
    (Set.pi Set.univ (fun _ => Metric.closedBall (0 : L) 1) ×ˢ
      (Set.pi Set.univ (fun _ => T) ×ˢ
        Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Metric.closedBall (0 : E) 1))))
  let F : Set P := {p | (∀ i x, ‖lin p i x‖ = ‖x‖) ∧
    (∀ i j, i ≠ j → ‖u p i j‖ = 1)}
  have hD : IsCompact D := isCompact_Icc.prod
    ((isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod
      ((isCompact_univ_pi fun _ => hT).prod
        (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _)))
  have hl (i : I) (x : E) : Continuous (fun p : P => lin p i x) :=
    (ContinuousLinearMap.apply ℝ E x).continuous.comp
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
  have ht (i : I) : Continuous (fun p : P => shift p i) :=
    (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hu (i j : I) : Continuous (fun p : P => u p i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hF : IsClosed F := by
    change IsClosed ({p | ∀ i x, ‖lin p i x‖ = ‖x‖} ∩
      {p | ∀ i j (_ : i ≠ j), ‖u p i j‖ = 1})
    apply IsClosed.inter
    · simp only [Set.ofPred_forall]
      apply isClosed_iInter; intro i
      apply isClosed_iInter; intro x
      exact isClosed_eq (hl i x).norm continuous_const
    · simp only [Set.ofPred_forall]
      apply isClosed_iInter; intro i
      apply isClosed_iInter; intro j
      apply isClosed_iInter; intro _
      exact isClosed_eq (hu i j).norm continuous_const
  let C : Set P := D ∩ F ∩ {p | (∀ i j x, x ∈ K → ⟪w j, place i x p⟫_ℝ ≤ height p) ∧
      (∀ i j, i ≠ j → ∀ x ∈ K, ∀ y ∈ K,
        ⟪u p i j, place i x p - place j y p⟫_ℝ ≤ 0)}
  have toParams (a : ℝ) (hle : a ≤ a0) (ha : a ∈ rigidFeasible I K w) :
      a ∈ height '' C := by
    obtain ⟨g,hfit,hdis⟩ := ha
    have sep (i j : I) : ∃ n : E, ‖n‖ ≤ 1 ∧ (i ≠ j → ‖n‖ = 1 ∧
        ∀ x ∈ K, ∀ y ∈ K, ⟪n,g i x - g j y⟫_ℝ ≤ 0) := by
      by_cases h : i = j
      · exact ⟨0, by simp, fun hh => (hh h).elim⟩
      have hc (k : I) : Convex ℝ (g k '' K) := hK.affine_image (g k).toAffineMap
      have hi (k : I) : (interior (g k '' K)).Nonempty := by
        rw [← show (g k) '' interior K = interior ((g k) '' K) from (g k).toHomeomorph.image_interior K]
        exact hKin.image _
      obtain ⟨n,b,hn,h1,h2,_,_⟩ :=
        PackLean.P4.weak_separator_unit_inner (hc i) (hc j) (hi i) (hi j) (hdis i j h)
      refine ⟨n,hn.le,fun _ => ⟨hn,?_⟩⟩
      intro x hx y hy
      rw [inner_sub_right]
      linarith [h1 _ ⟨x,hx,rfl⟩,h2 _ ⟨y,hy,rfl⟩]
    choose normal hnorm using sep
    let p : P := (a, (fun i => (g i).linearIsometryEquiv.toLinearIsometry.toContinuousLinearMap),
      (fun i => g i 0), normal)
    have hplace (i : I) (x : E) : place i x p = g i x := by
      change (g i).linearIsometryEquiv x + g i 0 = g i x
      simpa using ((g i).map_vadd 0 x).symm
    refine ⟨p, ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,rfl⟩
    · exact ⟨loBound a ⟨g,hfit,hdis⟩,hle⟩
    · refine ⟨?_,?_,?_⟩
      · intro i _
        rw [Metric.mem_closedBall, dist_zero_right]
        exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun x => by rw [one_mul]; exact ((g i).linearIsometryEquiv.norm_map x).le)
      · intro i _
        exact hTcover _ (fun j => (hfit i ⟨0,hK0,rfl⟩ j).trans hle)
      · intro i _ j _
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hnorm i j).1
    · exact ⟨fun i x => (g i).linearIsometryEquiv.norm_map x, fun i j hij => ((hnorm i j).2 hij).1⟩
    · constructor
      · intro i j x hx
        rw [hplace]
        exact hfit i ⟨x,hx,rfl⟩ j
      · intro i j hij x hx y hy
        rw [hplace,hplace]
        exact ((hnorm i j).2 hij).2 x hx y hy
  have fromParams (p : P) (hp : p ∈ C) : height p ∈ rigidFeasible I K w := by
    have hm (i : I) (x : E) := hp.1.2.1 i x
    let g := fun i => toRigid (lin p i) (hm i) (shift p i)
    have hplace (i : I) (x : E) : g i x = place i x p := toRigid_apply _ _ _ _
    refine ⟨g, ?_, ?_⟩
    · rintro i _ ⟨x,hx,rfl⟩ j
      rw [hplace]
      exact hp.2.1 i j x hx
    · intro i j hij
      apply separates_disjoint (u p i j) (hp.1.2.2 i j hij)
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      rw [hplace,hplace]
      exact hp.2.2 i j hij x hx y hy
  obtain ⟨p0,hp0,_⟩ := toParams a0 le_rfl ha0
  obtain ⟨p,hp,hmin⟩ := least_of_compact_parameters D hD height continuous_fst K
    place (fun i x => (hl i x).add (ht i)) w (fun i j p => u p i j) hu F hF ⟨p0,hp0⟩
  refine ⟨height p, fromParams p hp, ?_⟩
  intro a ha
  by_cases hle : a ≤ a0
  · exact hmin.2 (toParams a hle ha)
  · exact ((hp.1.1.1 : height p ∈ Set.Icc lo a0).2).trans (le_of_not_ge hle)

#print axioms P4CompactWitness.rigid_attains
end P4CompactWitness



namespace P4CompactWitness
open scoped InnerProductSpace

theorem simplex_crosspoly_attains {d n : ℕ} (hd : 2 ≤ d) (hn : d+1 < n)
    (v : Fin (d+1) → P4CrosspolyBody.Vec d) (hv : P4SimplexWalls.Gram d v) :
    ∃ a, IsLeast {a : ℝ | ∃ g : Fin n → P4CrosspolyBody.Vec d ≃ᵃⁱ[ℝ] P4CrosspolyBody.Vec d,
        P4QuantitativePacking.PackAt v a g} a := by
  let E := P4CrosspolyBody.Vec d
  let K := P4CrosspolyBody.body d
  let w := fun j => -v j
  have hd0 : 0 < d := by omega
  have hvn (i : Fin (d+1)) : ‖v i‖ = 1 := by
    have h := hv.1 i
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (v i)]
  obtain ⟨a,ha,g,hF,hD⟩ :=
    P4CrosspolyFeasible.exists_crosspoly_placement (n := n) hd0 v hvn
  have ha' : 0 ≤ a := by linarith
  let T := Metric.closedBall (0 : E) ((d:ℝ)*a)
  have hz : (0 : E) ∈ K := P4CrosspolyBody.closedBall_subset d (by simp)
  change ∃ b, IsLeast (rigidFeasible (Fin n) K w) b
  apply rigid_attains (P4CrosspolyBody.convex_body d) (P4CrosspolyBody.interior_nonempty d) hz w
    (lo := 1+2/(d:ℝ)) (a0 := a) ?_ ⟨g,hF,hD⟩ T (isCompact_closedBall _ _) ?_
  · rintro b ⟨g', hf', hd'⟩
    exact (P4CriticalSigns.simplex_crosspoly_lower_and_critical_hadamard hd hn v hv g' hf' hd').1
  · intro x hx
    have hdR : 0 < (d:ℝ) := by exact_mod_cast hd0
    have hda : 0 ≤ (d:ℝ)*a := by positivity
    have hmem := (P4SimplexWalls.euclidean_mem_nonneg_scaled_convexHull_iff_walls hd0 hv hda x).mpr
      (fun i => by
        rw [mul_div_cancel_left₀ _ (ne_of_gt hdR), ← inner_neg_left]
        exact hx i)
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hmem
    obtain ⟨c,hc,hc1,rfl⟩ := P4SimplexCentre.full_hull_weights v hy
    have hnorm := P4SimplexBoundary.norm_barycenter_le_one v c (fun i => (hvn i).le) hc hc1
    change _ ∈ Metric.closedBall (0 : E) _
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hda]
    exact mul_le_of_le_one_right hda hnorm

#print axioms P4CompactWitness.simplex_crosspoly_attains
end P4CompactWitness


