
import Mathlib
import p4_simplex_cell_1217_astra

namespace P4SimplexCell
section Geometry

variable {ι V : Type*} [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def generator (v : ι → V) (A : Finset ι) : V :=
  (A.card : ℝ)⁻¹ • ∑ i ∈ A, v i

theorem sum_gram {d : ℝ} (v : ι → V) (A B : Finset ι)
    (hv : ∀ i j, inner ℝ (v i) (v j) = (if i = j then 1+1/d else 0)-1/d) :
    inner ℝ (∑ i ∈ A, v i) (∑ j ∈ B, v j) =
      ((A∩B).card : ℝ)*(1+1/d) - (A.card : ℝ)*(B.card : ℝ)/d := by
  have hsingle (i : ι) :
      (∑ j ∈ B, ((if i = j then 1+1/d else 0)-1/d)) =
      (if i ∈ B then 1+1/d else 0) - (B.card : ℝ)/d := by
    rw [Finset.sum_sub_distrib]
    simp [Finset.sum_ite_eq, nsmul_eq_mul, div_eq_mul_inv]
  simp_rw [sum_inner, inner_sum, hv, hsingle]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
  have hab : A.filter (fun i => i ∈ B) = A∩B := by
    ext i
    simp
  rw [hab]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

theorem generator_distSq {d : ℕ} (hd : 2 ≤ d) (v : ι → V) {A B : Finset ι}
    (ha : A.Nonempty) (hb : B.Nonempty)
    (hv1 : ∀ i, inner ℝ (v i) (v i) = 1)
    (hv2 : ∀ i j, i ≠ j → inner ℝ (v i) (v j) = -1/(d : ℝ)) :
    ‖generator v A - generator v B‖^2 = distSq d A.card B.card (A∩B).card := by
  have hp : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hA : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ha
  have hB : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hb
  have hh (i j : ι) :
      inner ℝ (v i) (v j) = (if i = j then 1+1/(d : ℝ) else 0)-1/(d : ℝ) := by
    by_cases he : i = j
    · subst j
      simpa using hv1 i
    · simpa [he, div_eq_mul_inv] using hv2 i j he
  rw [← real_inner_self_eq_norm_sq]
  simp only [generator, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, sum_gram v _ _ hh, Finset.inter_self, Finset.inter_comm B A]
  unfold distSq
  field_simp
  ring

theorem generator_distSq_one_iff {d : ℕ} (hd : 2 ≤ d)
    (v : Fin (d+1) → V) {A B : Finset (Fin (d+1))} {i : Fin (d+1)}
    (hiA : i ∈ A) (hiB : i ∈ B)
    (hv1 : ∀ i, inner ℝ (v i) (v i) = 1)
    (hv2 : ∀ i j, i ≠ j → inner ℝ (v i) (v j) = -1/(d : ℝ)) :
    ‖generator v A - generator v B‖^2 = 1 ↔
      (A = {i} ∧ B = Finset.univ) ∨ (B = {i} ∧ A = Finset.univ) := by
  let g := (A∩B).card
  have h1 : 1 ≤ g := Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr ⟨hiA,hiB⟩⟩
  have h2 : g ≤ A.card := Finset.card_le_card Finset.inter_subset_left
  have h3 : g ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  have h4 : A.card ≤ d+1 := by simpa using A.card_le_univ
  have h5 : B.card ≤ d+1 := by simpa using B.card_le_univ
  have hs (S : Finset (Fin (d+1))) (hi : i ∈ S) :
      S.card = 1 ↔ S = {i} := by
    constructor
    · intro h
      obtain ⟨j,hj⟩ := Finset.card_eq_one.mp h
      have hij : i = j := by simpa [hj] using hi
      simpa [hij] using hj
    · intro h
      simp [h]
  have ha : A.Nonempty := ⟨i,hiA⟩
  have hb : B.Nonempty := ⟨i,hiB⟩
  rw [generator_distSq hd v ha hb hv1 hv2, distSq_one_iff hd h1 h2 h3 h4 h5, Exceptional]
  have hu (S : Finset (Fin (d+1))) : S.card = d+1 ↔ S = Finset.univ := by
    simpa only [Fintype.card_fin] using S.card_eq_iff_eq_univ
  simp only [hs A hiA, hs B hiB, hu A, hu B]

#print axioms sum_gram
#print axioms generator_distSq
#print axioms generator_distSq_one_iff

end Geometry

end P4SimplexCell
