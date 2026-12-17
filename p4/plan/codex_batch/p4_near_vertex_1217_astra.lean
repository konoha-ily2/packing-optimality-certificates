import p4_simplex_center_theorem_1217_astra

/-!
# LB1 stage 5n: proximity to the assigned vertex

Cell generators different from the anchor have norm at most 3/4 and
distance at most 1 from the anchor. This converts a radial loss E
to an anchoring error bounded by 4E. Repeated copies of the anchor in
the generator indexing type are allowed. For regular simplex cells
the bounds are supplied by the already verified Gram and flag lemmas.
The resulting correspondence is bijective for at least d+2 centres,
once the centrally located centre and the small error are supplied.

Run from lean/ with the existing stage 5l cache directories
pp/logs/p4_simplex_gram_1217_astra and pp/logs/p4_simplex_center_1217_astra
on LEAN_PATH: lake env lean -j1 ../plan/codex_batch/p4_near_vertex_1217_astra.lean
-/

open scoped BigOperators InnerProductSpace Pointwise

namespace P4NearVertex

section Mixture

variable {ι V : Type*} [Fintype ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Transport a pointwise distance-vs-norm bound through a convex mixture. -/
theorem mixture_anchor_bound (g : ι → V) (w : ι → ℝ) (v : V) {K : ℝ}
    (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j = 1) (hK : 0 ≤ K)
    (hgen : ∀ j, ‖g j - v‖ ≤ K * (1 - ‖g j‖)) :
    ‖(∑ j, w j • g j) - v‖ ≤ K * (1 - ‖∑ j, w j • g j‖) := by
  have hdiff : (∑ j, w j • (g j - v)) = (∑ j, w j • g j) - v := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
  calc
    _ = ‖∑ j, w j • (g j - v)‖ := by rw [hdiff]
    _ ≤ ∑ j, w j * ‖g j - v‖ :=
      P4SimplexPigeonhole.mixture_norm_le (fun j => g j - v) w hw
    _ ≤ ∑ j, w j * (K * (1 - ‖g j‖)) :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hgen j) (hw j))
    _ = ∑ j, K * (w j - w j * ‖g j‖) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = K * (1 - ∑ j, w j * ‖g j‖) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum]
    _ ≤ K * (1 - ‖∑ j, w j • g j‖) :=
      mul_le_mul_of_nonneg_left
        (sub_le_sub_left (P4SimplexPigeonhole.mixture_norm_le g w hw) _) hK

/-- Four times the radial defect controls the distance from the scaled anchor. -/
theorem scaled_mixture_near_anchor (g : ι → V) (w : ι → ℝ) (v : V)
    {S err : ℝ} (hS : 0 ≤ S)
    (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (hv : ‖v‖ ≤ 1)
    (hgn : ∀ j, g j = v ∨ ‖g j‖ ≤ 3/4) (hd : ∀ j, ‖g j - v‖ ≤ 1)
    (hn : S - err ≤ ‖S • (∑ j, w j • g j)‖) :
    ‖S • (∑ j, w j • g j) - S • v‖ ≤ 4*err := by
  have hp (j : ι) : ‖g j - v‖ ≤ 4 * (1 - ‖g j‖) := by
    rcases hgn j with h | h
    · rw [h, sub_self, norm_zero]
      linarith only [hv]
    · linarith only [h, hd j]
  have hm := mixture_anchor_bound g w v (K := 4) hw hw1 (by norm_num) hp
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hS] at hn
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hS]
  have ha := mul_le_mul_of_nonneg_left hm hS
  -- Expand S·4·(1-‖x‖) using the radial lower bound.
  have hbound : S * (4 * (1 - ‖∑ j, w j • g j‖)) ≤ 4 * err := by
    calc
      _ = 4 * (S - S * ‖∑ j, w j • g j‖) := by ring
      _ ≤ _ := by linarith only [hn]
  exact ha.trans hbound

end Mixture

section Tags

variable {ι κ V : Type*} [NormedAddCommGroup V]

/-- A single anchor cannot serve two centres separated by two if the two
error radii sum to less than two. -/
theorem injective_tags_of_separation (p : ι → V) (anchor : κ → V) (tag : ι → κ)
    {err : ℝ} (hsmall : 8 * err < 2)
    (hnear : ∀ i, ‖p i - anchor (tag i)‖ ≤ 4*err)
    (hsep : ∀ i j, i ≠ j → 2 ≤ ‖p i - p j‖) :
    Function.Injective tag := by
  intro i j hij
  by_contra hne
  have he : (p i - anchor (tag i)) - (p j - anchor (tag j)) = p i - p j := by
    rw [hij]
    abel
  have ht := norm_sub_le (p i - anchor (tag i)) (p j - anchor (tag j))
  rw [he] at ht
  linarith only [ht, hnear i, hnear j, hsep i j hne, hsmall]

end Tags

section Simplex

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Every proper non-anchor generator of a regular simplex vertex cell
has squared norm at most 1/2, hence norm at most 3/4. -/
theorem flag_norm_le_three_quarters_or_anchor
    {d : ℕ} (hd : 2 ≤ d) (v : Fin (d+1) → V)
    (hv1 : ∀ i, ⟪v i,v i⟫_ℝ = 1)
    (hv2 : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℝ = -1/(d : ℝ))
    {A : Finset (Fin (d+1))} {i : Fin (d+1)} (hi : i ∈ A) :
    P4SimplexCell.generator v A = v i ∨ ‖P4SimplexCell.generator v A‖ ≤ 3/4 := by
  classical
  by_cases hA : A = {i}
  · left
    simp [hA, P4SimplexCell.generator]
  · right
    have hs : ({i} : Finset (Fin (d+1))) ⊂ A :=
      Finset.ssubset_iff_subset_ne.2 ⟨Finset.singleton_subset_iff.2 hi, Ne.symm hA⟩
    have hc : 1 < A.card := by simpa using Finset.card_lt_card hs
    have hcR : (2 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast (show 2 ≤ A.card by omega)
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hdp : (0 : ℝ) < d := by linarith only [hdR]
    have hdiv : ((d+1 : ℝ)/(A.card : ℝ)) ≤ (d+1 : ℝ)/2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hcR
    have hsq : ‖P4SimplexCell.generator v A‖ ^ 2 ≤ (1:ℝ)/2 := by
      rw [P4SimplexCell.generator_normsq hd v hv1 hv2 ⟨i,hi⟩]
      apply (div_le_iff₀ hdp).2
      linarith only [hdiv]
    nlinarith only [hsq, norm_nonneg (P4SimplexCell.generator v A)]

/-- If one centre is near zero, every other centre is near a distinct
scaled vertex. There are at most d+2 centres; if there are d+2 the
tagging of the remaining centres is bijective. -/
theorem regular_simplex_outer_tags
    {d n : ℕ} (hd : 2 ≤ d) (v : Fin (d+1) → V)
    (hv1 : ∀ i, ⟪v i,v i⟫_ℝ = 1)
    (hv2 : ∀ i j, i ≠ j → ⟪v i,v j⟫_ℝ = -1/(d : ℝ))
    (p : Fin n → V) (centre : Fin n) {S ε : ℝ} (hS : 0 ≤ S) (hscale : S = 2 + ε)
    (hp : ∀ i, p i ∈ S • convexHull ℝ (Set.range v))
    (hsep : ∀ i j, i ≠ j → 2 ≤ ‖p i-p j‖)
    (hsmall : 8 * (ε + ‖p centre‖) < 2) :
    ∃ tag : {i : Fin n // i ≠ centre} → Fin (d+1),
      (∀ i, ‖p i.1 - S • v (tag i)‖ ≤ 4 * (ε + ‖p centre‖)) ∧
      Function.Injective tag ∧ n ≤ d+2 ∧
      (d+2 ≤ n → Function.Bijective tag) := by
  classical
  have near (i : {i : Fin n // i ≠ centre}) :
      ∃ tag : Fin (d+1), ‖p i.1 - S • v tag‖ ≤ 4 * (ε + ‖p centre‖) := by
    obtain ⟨x, hx, he⟩ := Set.mem_smul_set.mp (hp i.1)
    obtain ⟨j, w, hw, hw1, hmix⟩ := P4SimplexCentre.hull_point_has_cell_weights v hx
    let g := P4SimplexCentre.cellGenerator v j
    have hv : ‖v j‖ ≤ 1 := by
      have sq := hv1 j
      rw [real_inner_self_eq_norm_sq] at sq
      nlinarith only [sq, norm_nonneg (v j)]
    have hgen (A : Finset (Fin (d+1))) : g A = v j ∨ ‖g A‖ ≤ 3/4 :=
      flag_norm_le_three_quarters_or_anchor hd v hv1 hv2 (Finset.mem_insert_self _ _)
    have hdgen (A : Finset (Fin (d+1))) : ‖g A - v j‖ ≤ 1 := by
      have hh := (P4SimplexCell.generator_cell_geometry hd v hv1 hv2
        (Finset.mem_insert_self j A) (show j ∈ ({j} : Finset (Fin (d+1))) by simp)).1
      simpa only [g, P4SimplexCentre.cellGenerator, P4SimplexCell.generator, Finset.card_singleton,
        Nat.cast_one, inv_one, Finset.sum_singleton, one_smul] using hh
    have hnorm : S - (ε + ‖p centre‖) ≤ ‖p i.1‖ := by
      have h := (hsep i.1 centre i.2).trans (norm_sub_le _ _)
      linarith only [h, hscale]
    refine ⟨j, ?_⟩
    have hmix' : (∑ A, w A • g A) = x := hmix
    rw [← he, ← hmix'] at hnorm ⊢
    exact scaled_mixture_near_anchor g w (v j) hS hw hw1 hv hgen hdgen hnorm
  choose tag hnear using near
  have hinj : Function.Injective tag :=
    injective_tags_of_separation (fun i => p i.1) (fun j => S • v j) tag hsmall hnear
      (fun i j hij => hsep i.1 j.1 (fun h => hij (Subtype.ext h)))
  have hsize : Fintype.card {i : Fin n // i ≠ centre} = n-1 := by
    rw [Fintype.card_subtype_compl (fun i : Fin n => i = centre),
      Fintype.card_subtype_eq, Fintype.card_fin]
  have hle : n-1 ≤ d+1 := by
    simpa only [hsize, Fintype.card_fin] using Fintype.card_le_of_injective tag hinj
  refine ⟨tag, hnear, hinj, by omega, ?_⟩
  intro hge
  exact (Fintype.bijective_iff_injective_and_card tag).2 ⟨hinj, by
    rw [hsize, Fintype.card_fin]
    omega⟩

end Simplex

end P4NearVertex

#print axioms P4NearVertex.mixture_anchor_bound
#print axioms P4NearVertex.scaled_mixture_near_anchor
#print axioms P4NearVertex.injective_tags_of_separation
#print axioms P4NearVertex.flag_norm_le_three_quarters_or_anchor
#print axioms P4NearVertex.regular_simplex_outer_tags
