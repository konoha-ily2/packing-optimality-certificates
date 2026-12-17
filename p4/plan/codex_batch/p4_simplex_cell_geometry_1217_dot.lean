import p4_simplex_gram_distance_1217_astra

/-! From a regular Gram matrix to each flag cell's generator geometry. -/
namespace P4SimplexCell
open scoped BigOperators InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gram_regular_form {d : ℕ} (v : Fin (d+1) → E)
    (hv1 : ∀ i, ⟪v i, v i⟫_ℝ = 1)
    (hv2 : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = -1/(d : ℝ)) :
    ∀ i j, ⟪v i, v j⟫_ℝ = (if i = j then 1+1/(d : ℝ) else 0)-1/(d : ℝ) := by
  intro i j
  by_cases e : i = j
  · subst j
    simpa using hv1 i
  · simpa [e, div_eq_mul_inv] using hv2 i j e

theorem generator_univ_zero {d : ℕ} (hd : 2 ≤ d) (v : Fin (d+1) → E)
    (hv1 : ∀ i, ⟪v i, v i⟫_ℝ = 1)
    (hv2 : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = -1/(d : ℝ)) :
    generator v Finset.univ = 0 := by
  classical
  have hdp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hq : ‖∑ j, v j‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, sum_gram v _ _ (gram_regular_form v hv1 hv2)]
    simp only [Finset.inter_self, Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    field_simp
    <;> ring
  have hz : (∑ j, v j) = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (∑ j, v j)])
  simp [generator, hz]

theorem generator_normsq {d : ℕ} (hd : 2 ≤ d) (v : Fin (d+1) → E)
    (hv1 : ∀ i, ⟪v i, v i⟫_ℝ = 1)
    (hv2 : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = -1/(d : ℝ))
    {A : Finset (Fin (d+1))} (hA : A.Nonempty) :
    ‖generator v A‖ ^ 2 = ((d+1 : ℝ)/A.card - 1) / d := by
  classical
  have hdp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hAp : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  rw [← real_inner_self_eq_norm_sq]
  simp only [generator, real_inner_smul_left, real_inner_smul_right,
    sum_gram v _ _ (gram_regular_form v hv1 hv2), Finset.inter_self]
  field_simp
  <;> ring

theorem generator_cell_geometry {d : ℕ} (hd : 2 ≤ d) (v : Fin (d+1) → E)
    (hv1 : ∀ i, ⟪v i, v i⟫_ℝ = 1)
    (hv2 : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = -1/(d : ℝ))
    {A B : Finset (Fin (d+1))} {i : Fin (d+1)} (hiA : i ∈ A) (hiB : i ∈ B) :
    ‖generator v A - generator v B‖ ≤ 1 ∧
      (‖generator v A - generator v B‖ = 1 →
        (generator v A = 0 ∧ generator v B = v i) ∨
        (generator v A = v i ∧ generator v B = 0)) := by
  classical
  have h1 : 1 ≤ (A∩B).card :=
    Finset.card_pos.mpr ⟨i,Finset.mem_inter.mpr ⟨hiA,hiB⟩⟩
  have h2 : (A∩B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
  have h3 : (A∩B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  have h4 : A.card ≤ d+1 := by simpa using A.card_le_univ
  have h5 : B.card ≤ d+1 := by simpa using B.card_le_univ
  have hs := distSq_diameter hd h1 h2 h3 h4 h5
  rw [← generator_distSq hd v ⟨i,hiA⟩ ⟨i,hiB⟩ hv1 hv2] at hs
  constructor
  · nlinarith [norm_nonneg (generator v A - generator v B)]
  intro he
  have he' : ‖generator v A - generator v B‖ ^ 2 = 1 := by rw [he]; norm_num
  rcases (generator_distSq_one_iff hd v hiA hiB hv1 hv2).mp he' with h | h
  · rcases h with ⟨rfl,rfl⟩
    exact Or.inr ⟨by simp [generator],generator_univ_zero hd v hv1 hv2⟩
  · rcases h with ⟨rfl,rfl⟩
    exact Or.inl ⟨generator_univ_zero hd v hv1 hv2,by simp [generator]⟩

theorem generator_cell_norm {d : ℕ} (hd : 2 ≤ d) (v : Fin (d+1) → E)
    (hv1 : ∀ i, ⟪v i, v i⟫_ℝ = 1)
    (hv2 : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = -1/(d : ℝ))
    {A : Finset (Fin (d+1))} {i : Fin (d+1)} (hi : i ∈ A) :
    ‖generator v A‖ ≤ 1 ∧ (‖generator v A‖ = 1 → generator v A = v i) := by
  classical
  have hdp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hAp : (0 : ℝ) < A.card := by exact_mod_cast (show A.Nonempty from ⟨i,hi⟩).card_pos
  have hA1 : (1 : ℝ) ≤ A.card := by exact_mod_cast (show 1 ≤ A.card from Finset.card_pos.mpr ⟨i,hi⟩)
  have hSq := generator_normsq hd v hv1 hv2 ⟨i,hi⟩
  have hR : ((d+1 : ℝ) / A.card) ≤ d+1 :=
    (div_le_iff₀ hAp).2 (by nlinarith)
  constructor
  · have hU : ((d+1 : ℝ) / A.card - 1) / d ≤ 1 :=
      (div_le_iff₀ hdp).2 (by linarith)
    nlinarith [norm_nonneg (generator v A)]
  intro he
  rw [he] at hSq
  have H : ((d+1 : ℝ) / A.card - 1) / d = 1 := by linarith
  have hEq := (div_eq_iff (ne_of_gt hdp)).1 H
  have hEq' : ((d+1 : ℝ) / A.card) = d+1 := by linarith
  have hEq'' := (div_eq_iff (ne_of_gt hAp)).1 hEq'
  have hA : A.card = 1 := by
    have hh : (A.card : ℝ) = 1 := by nlinarith
    exact_mod_cast hh
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hA
  have hij : i = j := by simpa [hj] using hi
  subst j
  simp [hj, generator]

#print axioms gram_regular_form
#print axioms generator_univ_zero
#print axioms generator_normsq
#print axioms generator_cell_geometry
#print axioms generator_cell_norm
end P4SimplexCell
