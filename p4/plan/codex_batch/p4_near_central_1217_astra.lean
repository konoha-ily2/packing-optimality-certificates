import p4_simplex_center_theorem_1217_astra

/-! Quantitative concentration at the origin for near-critical simplex centres.
The estimates are finite sums over convex mixture weights. -/
namespace P4NearCentral

open scoped BigOperators InnerProductSpace Pointwise
open P4SimplexCell P4SimplexPigeonhole

section Weighted
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def mass (a : ι → E) (w : ι → ℝ) (u : E) : ℝ := by
  classical
  exact ∑ i, if a i=u then w i else 0

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem mass_nonneg (a : ι → E) (w : ι → ℝ) (u : E)
    (h : ∀ i, 0 ≤ w i) : 0 ≤ mass a w u := by
  classical
  unfold mass
  apply Finset.sum_nonneg
  intro i _
  split <;> simp [h]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem distinct_mass_le_one (a : ι → E) (w : ι → ℝ) {u v : E}
    (hne : u ≠ v) (h : ∀ i, 0 ≤ w i) (h₁ : (∑ i, w i) = 1) :
    mass a w u + mass a w v ≤ 1 := by
  classical
  unfold mass
  rw [← Finset.sum_add_distrib,← h₁]
  apply Finset.sum_le_sum
  intro i _
  by_cases hu : a i=u <;> by_cases hv : a i=v
  · exact (hne (hu.symm.trans hv)).elim
  · simp [hu,hne]
  · simp [hv,hne.symm]
  · simp [hu,hv,h]

theorem norm_mixture_le_one_sub_zero_mass (a : ι → E) (w : ι → ℝ)
    (h : ∀ i, 0 ≤ w i) (h₁ : (∑ i, w i) = 1) (hA : ∀ i, ‖a i‖ ≤ 1) :
    ‖∑ i, w i • a i‖ ≤ 1-mass a w 0 := by
  classical
  apply (mixture_norm_le a w h).trans
  unfold mass
  rw [← h₁,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : a i=0
  · simp [hi]
  · simpa only [ite_eq_right hi,sub_zero,mul_one] using
      mul_le_mul_of_nonneg_left (hA i) (h i)

/-- Only the two ordered pairs (origin, vertex) and (vertex, origin) can
contribute the larger distance bound 1. -/
theorem distance_mixture_le_exceptional_mass (a : ι → E) (w z : ι → ℝ)
    {v : E} (hv : (0:E) ≠ v) {D : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw1 : (∑ i, w i)=1)
    (hz : ∀ i, 0 ≤ z i) (hz1 : (∑ i, z i)=1)
    (hunit : ∀ i j, ‖a i-a j‖ ≤ 1)
    (hgap : ∀ i j, ¬ ((a i=0 ∧ a j=v) ∨ (a i=v ∧ a j=0)) → ‖a i-a j‖ ≤ D) :
    ‖(∑ i, w i • a i)-(∑ j, z j • a j)‖ ≤
      1-(1-D)*(1-(mass a w 0 * mass a z v + mass a w v * mass a z 0)) := by
  classical
  let zv := mass a z v
  let z0 := mass a z 0
  let X (i : ι) := if a i=0 then zv else 0
  let Y (i : ι) := if a i=v then z0 else 0
  have hs (i : ι) :
      (∑ j, if (a i=0 ∧ a j=v) ∨ (a i=v ∧ a j=0) then z j else 0) = X i+Y i := by
    by_cases hi0 : a i=0 <;> by_cases hiv : a i=v
    · exact (hv (hi0.symm.trans hiv)).elim
    · simp [hi0,hv,X,Y,zv,mass]
    · simp [hv.symm,hiv,X,Y,z0,mass]
    · simp [hi0,hiv,X,Y]
  have hrow (i : ι) : (∑ j, z j*‖a i-a j‖) ≤ D+(1-D)*(X i+Y i) := by
    have he := weighted_exception_bound Finset.univ z (fun j => ‖a i-a j‖)
      (fun j => (a i=0 ∧ a j=v) ∨ (a i=v ∧ a j=0))
      (fun j _ => hz j) hz1 (fun j _ => by
        by_cases hj : (a i=0 ∧ a j=v) ∨ (a i=v ∧ a j=0)
        · simpa only [ite_eq_left hj] using hunit i j
        · simpa only [ite_eq_right hj] using hgap i j hj)
    rw [hs i] at he
    linarith only [he]
  have hwX : (∑ i, w i*X i) = mass a w 0 * zv := by
    change (∑ i, w i*X i) = (∑ i, if a i=0 then w i else 0)*zv
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : a i=0 <;> simp [X,hi]
  have hwY : (∑ i, w i*Y i) = mass a w v * z0 := by
    change (∑ i, w i*Y i) = (∑ i, if a i=v then w i else 0)*z0
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : a i=v <;> simp [Y,hi]
  have hrep (i : ι) : w i*(D+(1-D)*(X i+Y i)) =
      w i*D+(1-D)*(w i*X i)+(1-D)*(w i*Y i) := by ring
  apply (mixture_distance_bound a a w z hw hz hw1 hz1).trans
  calc
    _ ≤ ∑ i, w i*(D+(1-D)*(X i+Y i)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hw i)
    _ = _ := by
      simp_rw [hrep]
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,hw1,one_mul,
        ← Finset.mul_sum,← Finset.mul_sum,hwX,hwY]
      change D+(1-D)*(mass a w 0*zv)+(1-D)*(mass a w v*z0) =
        1-(1-D)*(1-(mass a w 0*zv+mass a w v*z0))
      ring

/-- For two centres at distance at least two in a common scaled cell, one of
them has norm ≤ 4d²e.  The necessary generator bounds are explicit. -/
theorem near_central_of_same_cell {d e : ℝ} (hd : 2 ≤ d) (he : 0 ≤ e)
    (a : ι → E) (w z : ι → ℝ) {v : E} (hv : (0:E) ≠ v)
    (hw : ∀ i, 0 ≤ w i) (hw1 : (∑ i, w i)=1)
    (hz : ∀ i, 0 ≤ z i) (hz1 : (∑ i, z i)=1)
    (hA : ∀ i, ‖a i‖ ≤ 1)
    (hunit : ∀ i j, ‖a i-a j‖ ≤ 1)
    (hgap : ∀ i j, ¬ ((a i=0 ∧ a j=v) ∨ (a i=v ∧ a j=0)) → ‖a i-a j‖ ≤ 1-1/(2*d^2))
    (hsep : 2 ≤ (2+e)*‖(∑ i, w i • a i)-(∑ j, z j • a j)‖) :
    ‖(2+e) • (∑ i, w i • a i)‖ ≤ 4*d^2*e ∨
      ‖(2+e) • (∑ j, z j • a j)‖ ≤ 4*d^2*e := by
  let q := 2*d^2*e/(2+e)
  have hp : 0 < 2+e := by linarith
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hlo := (div_le_iff₀ hp).2 (by simpa only [mul_comm (2+e)] using hsep)
  have hhi := distance_mixture_le_exceptional_mass a w z hv hw hw1 hz hz1 hunit hgap
  have heq : 1-(1-1/(2*d^2))=1/(2*d^2) := by ring
  rw [heq] at hhi
  have hm := exceptional_mass_required hd he hlo hhi
  obtain hwlarge | ⟨_,hzlarge⟩ := exceptional_mass
    (mass_nonneg a w 0 hw) (mass_nonneg a w v hw)
    (mass_nonneg a z 0 hz) (mass_nonneg a z v hz)
    (distinct_mass_le_one a w hv hw hw1) (distinct_mass_le_one a z hv hz hz1) hm
  · left
    apply central_weight_to_epsilon he (q := q) rfl
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hp.le,mul_comm (2+e)]
    apply mul_le_mul_of_nonneg_right _ hp.le
    have h := norm_mixture_le_one_sub_zero_mass a w hw hw1 hA
    linarith only [h,hwlarge,hq]
  · right
    apply central_weight_to_epsilon he (q := q) rfl
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hp.le,mul_comm (2+e)]
    apply mul_le_mul_of_nonneg_right _ hp.le
    have h := norm_mixture_le_one_sub_zero_mass a z hz hz1 hA
    linarith only [h,hzlarge]

end Weighted

section Simplex

open P4SimplexCentre
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem regular_cell_distance_gap {d : ℕ} (hd : 2 ≤ d)
    (v : Fin (d+1) → E) (hv1 : ∀ i, ⟪v i,v i⟫_ℝ=1)
    (hv2 : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℝ = -1/(d:ℝ))
    (c : Fin (d+1)) (A B : Finset (Fin (d+1)))
    (h : ¬ ((cellGenerator v c A=0 ∧ cellGenerator v c B=v c) ∨
            (cellGenerator v c A=v c ∧ cellGenerator v c B=0))) :
    ‖cellGenerator v c A-cellGenerator v c B‖ ≤ 1-1/(2*(d:ℝ)^2) := by
  classical
  let TA := insert c A
  let TB := insert c B
  have hA : c ∈ TA := Finset.mem_insert_self _ _
  have hB : c ∈ TB := Finset.mem_insert_self _ _
  have hAn : TA.Nonempty := ⟨c,hA⟩
  have hBn : TB.Nonempty := ⟨c,hB⟩
  have hc : 1 ≤ (TA∩TB).card := Finset.card_pos.mpr ⟨c,Finset.mem_inter.mpr ⟨hA,hB⟩⟩
  have hca : (TA∩TB).card ≤ TA.card := Finset.card_le_card Finset.inter_subset_left
  have hcb : (TA∩TB).card ≤ TB.card := Finset.card_le_card Finset.inter_subset_right
  have ha : TA.card ≤ d+1 := by simpa using TA.card_le_univ
  have hb : TB.card ≤ d+1 := by simpa using TB.card_le_univ
  have hgram := generator_distSq hd v hAn hBn hv1 hv2
  have hne : ¬ Exceptional d TA.card TB.card := by
    intro he
    have heq := distSq_exception hd hca hcb hc he
    have hs : ‖generator v TA-generator v TB‖ = 1 := by
      rw [heq] at hgram
      nlinarith only [hgram,norm_nonneg (generator v TA-generator v TB)]
    exact h ((generator_cell_geometry hd v hv1 hv2 hA hB).2 hs)
  have hh := distSq_nonexception hd hc hca hcb ha hb hne
  rw [← hgram] at hh
  exact dist_nonspecial (by exact_mod_cast hd) (norm_nonneg _) hh

/-- At scale 2+e (with unit inradius of the bodies), a separated family of
at least d+2 centres in a regular simplex has a centre of norm ≤4d²e. -/
theorem regular_simplex_near_central {d n : ℕ} {e : ℝ} (hd : 2 ≤ d) (he : 0 ≤ e)
    (hn : d+1 < n) (v : Fin (d+1) → E) (x : Fin n → E)
    (hv1 : ∀ i, ⟪v i,v i⟫_ℝ=1)
    (hv2 : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℝ = -1/(d:ℝ))
    (hx : ∀ i, x i ∈ convexHull ℝ (Set.range v))
    (hsep : ∀ i j, i ≠ j → 2 ≤ (2+e)*‖x i-x j‖) :
    ∃ c, ‖(2+e) • x c‖ ≤ 4*(d:ℝ)^2*e := by
  classical
  choose cell w h0 h1 hw using fun i => hull_point_has_cell_weights v (hx i)
  obtain ⟨k,l,hkl,hcell⟩ := Fintype.exists_ne_map_eq_of_card_lt cell (by simpa using hn)
  let c := cell k
  let a := cellGenerator v c
  have hvn (j : Fin (d+1)) : ‖v j‖=1 := by
    have h := hv1 j
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith only [h,norm_nonneg (v j)]
  have hv : (0:E) ≠ v c := by
    intro H
    have h := hvn c
    rw [←H,norm_zero] at h
    norm_num at h
  have hk : (∑ i, w k i • a i) = x k := hw k
  have hl : (∑ i, w l i • a i) = x l := by simpa only [a,c,hcell] using hw l
  have hsep' := hsep k l hkl
  rw [←hk,←hl] at hsep'
  have hA (i : Finset (Fin (d+1))) : ‖a i‖ ≤ 1 :=
    (generator_cell_norm hd v hv1 hv2 (show c ∈ insert c i from Finset.mem_insert_self _ _)).1
  have hB (i j : Finset (Fin (d+1))) : ‖a i-a j‖ ≤ 1 :=
    (generator_cell_geometry hd v hv1 hv2
      (show c ∈ insert c i from Finset.mem_insert_self _ _)
      (show c ∈ insert c j from Finset.mem_insert_self _ _)).1
  have hg (i j : Finset (Fin (d+1)))
      (h : ¬ ((a i=0 ∧ a j=v c) ∨ (a i=v c ∧ a j=0))) :
      ‖a i-a j‖ ≤ 1-1/(2*(d:ℝ)^2) := regular_cell_distance_gap hd v hv1 hv2 c i j h
  have H := near_central_of_same_cell (by exact_mod_cast hd) he a (w k) (w l)
    hv (h0 k) (h1 k) (h0 l) (h1 l) hA hB hg hsep'
  rw [hk,hl] at H
  exact H.elim (fun h => ⟨k,h⟩) (fun h => ⟨l,h⟩)

/-- Physical unit-inradius packing form of the concentration result. -/
theorem near_simplex_placement_data {d n : ℕ} {e : ℝ}
    (hd : 2 ≤ d) (he : 0 ≤ e) (hn : d+1 < n)
    (v : Fin (d+1) → EuclideanSpace ℝ (Fin d)) (hv : P4SimplexWalls.Gram d v)
    (K : Set (EuclideanSpace ℝ (Fin d))) (z : EuclideanSpace ℝ (Fin d))
    (g : Fin n → EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (hin : Metric.closedBall z 1 ⊆ K)
    (hfit : ∀ i, g i '' K ⊆ {x | ∀ j, ⟪-v j,x⟫_ℝ ≤ 1+(2+e)/(d:ℝ)})
    (hdis : ∀ i j, i ≠ j → Disjoint (interior (g i '' K)) (interior (g j '' K))) :
    (∀ i, g i z ∈ (2+e) • convexHull ℝ (Set.range v)) ∧
      (∀ i j, i ≠ j → 2 ≤ ‖g i z-g j z‖) ∧
      (∃ c, ‖g c z‖ ≤ 4*(d:ℝ)^2*e) := by
  have hdp : 0 < d := by omega
  have hS : 0 ≤ 2+e := by linarith
  have hvn (j : Fin (d+1)) : ‖-v j‖=1 := by
    rw [norm_neg]
    have h := hv.1 j
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith only [h,norm_nonneg (v j)]
  obtain ⟨hs,hwall⟩ := P4PackingInballs.packing_inball_centers hin (by norm_num) g hfit hdis
    (fun j => -v j) (fun _ => 1+(2+e)/(d:ℝ)) hvn (fun _ hx => hx)
  have hC (i : Fin n) : g i z ∈ (2+e) • convexHull ℝ (Set.range v) := by
    apply (P4SimplexWalls.euclidean_mem_nonneg_scaled_convexHull_iff_walls
      hdp hv hS (g i z)).2
    intro j
    have h := hwall i j
    change ⟪-v j,g i z⟫_ℝ ≤ 1+(2+e)/(d:ℝ)-1 at h
    rw [inner_neg_left] at h
    linarith only [h]
  refine ⟨hC, by simpa only [mul_one,dist_eq_norm] using hs, ?_⟩
  choose x hxin hxe using fun i => Set.mem_smul_set.mp (hC i)
  have hsep (i j : Fin n) (hne : i ≠ j) : 2 ≤ (2+e)*‖x i-x j‖ := by
    have h := hs i j hne
    rw [dist_eq_norm,←hxe i,←hxe j,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hS] at h
    simpa only [mul_one] using h
  obtain ⟨c,h⟩ := regular_simplex_near_central hd he hn v x hv.1 hv.2 hxin hsep
  exact ⟨c,by simpa only [hxe c] using h⟩

end Simplex

#print axioms mass_nonneg
#print axioms distinct_mass_le_one
#print axioms norm_mixture_le_one_sub_zero_mass
#print axioms distance_mixture_le_exceptional_mass
#print axioms near_central_of_same_cell
#print axioms regular_cell_distance_gap
#print axioms regular_simplex_near_central
#print axioms near_simplex_placement_data

end P4NearCentral
