import Mathlib

/-! Finite convex-mixture equality and the simplex centre pigeonhole argument
(P4 / LB1 stage 5l). The cover and descriptions of the generators are hypotheses;
this file does not assert the packing-to-centre reduction. -/

namespace P4SimplexPigeonhole

open scoped BigOperators

section Mixtures

variable {ι κ V : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A weighted scalar average can saturate its upper bound only if each
positively weighted term saturates its own bound. -/
theorem weighted_saturation (w r : ι → ℝ) {B : ℝ}
    (hn : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (hr : ∀ i, r i ≤ B)
    (h : B ≤ ∑ i, w i*r i) :
    ∀ i, 0 < w i → r i = B := by
  have hterms (i : ι) : 0 ≤ w i*(B-r i) := mul_nonneg (hn i) (sub_nonneg.mpr (hr i))
  have hs : ∑ i, w i*(B-r i) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul,ht,one_mul]
    have hle := Finset.sum_le_sum (s := Finset.univ) (g := fun i => w i*B)
      (fun i _ => mul_le_mul_of_nonneg_left (hr i) (hn i))
    rw [← Finset.sum_mul,ht,one_mul] at hle
    linarith
  intro i hi
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterms j)).mp hs i
    (Finset.mem_univ i)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left hi.ne') |>.symm

private theorem exists_positive (w : ι → ℝ) (hn : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) :
    ∃ i, 0 < w i := by
  by_contra! h
  have hz (i : ι) : w i = 0 := le_antisymm (h i) (hn i)
  simp [hz] at ht

private theorem mixture_const_on_positive (a : ι → V) (w : ι → ℝ)
    (hn : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    {u : V} (he : ∀ i, 0 < w i → a i = u) :
    (∑ i, w i • a i) = u := by
  calc
    _ = ∑ i, w i • u := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hp : 0 < w i
      · rw [he i hp]
      · rw [le_antisymm (le_of_not_gt hp) (hn i), zero_smul,zero_smul]
    _ = _ := by rw [← Finset.sum_smul, ht,one_smul]

theorem mixture_norm_le (a : ι → V) (w : ι → ℝ) (hn : ∀ i, 0 ≤ w i) :
    ‖∑ i, w i • a i‖ ≤ ∑ i, w i*‖a i‖ := by
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hn _)] using
    (norm_sum_le Finset.univ (fun i => w i • a i))

theorem mixture_distance_bound (a : ι → V) (b : κ → V) (w : ι → ℝ) (z : κ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ j, 0 ≤ z j)
    (hw1 : ∑ i, w i = 1) (hz1 : ∑ j, z j = 1) :
    ‖(∑ i, w i • a i)-(∑ j, z j • b j)‖ ≤
      ∑ i, w i * (∑ j, z j * ‖a i-b j‖) := by
  have hrow (i : ι) : (∑ j, z j • (a i-b j)) = a i-(∑ j, z j • b j) := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul,hz1,one_smul]
  have hid :
      (∑ i, w i • (∑ j, z j • (a i-b j))) =
        (∑ i, w i • a i)-(∑ j, z j • b j) := by
    simp_rw [hrow,smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul,hw1,one_smul]
  rw [← hid]
  apply (mixture_norm_le _ _ hw).trans
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (mixture_norm_le _ _ hz) (hw i)

theorem mixture_distance_le_one (a : ι → V) (b : κ → V) (w : ι → ℝ) (z : κ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ j, 0 ≤ z j)
    (hw1 : ∑ i, w i = 1) (hz1 : ∑ j, z j = 1)
    (hd : ∀ i j, ‖a i-b j‖ ≤ 1) :
    ‖(∑ i, w i • a i)-(∑ j, z j • b j)‖ ≤ 1 := by
  apply (mixture_distance_bound a b w z hw hz hw1 hz1).trans
  have hrow (i : ι) : (∑ j, z j * ‖a i-b j‖) ≤ 1 := calc
    _ ≤ ∑ j, z j * 1 := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hd i j) (hz j)
    _ = 1 := by simpa only [mul_one] using hz1
  calc
    _ ≤ ∑ i, w i * 1 := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hw i)
    _ = 1 := by simpa only [mul_one] using hw1

/-- Transfer uniqueness of a generator diameter pair to all points of the cell,
represented as finite convex combinations. -/
theorem mixture_unique_diameter (a : ι → V) (b : κ → V) (w : ι → ℝ) (z : κ → ℝ) {u v : V}
    (hne : u ≠ v) (hw : ∀ i, 0 ≤ w i) (hz : ∀ j, 0 ≤ z j)
    (hw1 : ∑ i, w i = 1) (hz1 : ∑ j, z j = 1)
    (hd : ∀ i j, ‖a i-b j‖ ≤ 1)
    (he : ∀ i j, ‖a i-b j‖ = 1 → (a i=u ∧ b j=v) ∨ (a i=v ∧ b j=u))
    (hdiam : 1 ≤ ‖(∑ i, w i • a i)-(∑ j, z j • b j)‖) :
    ((∑ i, w i • a i)=u ∧ (∑ j, z j • b j)=v) ∨
      ((∑ i, w i • a i)=v ∧ (∑ j, z j • b j)=u) := by
  let row (i : ι) := ∑ j, z j*‖a i-b j‖
  have hrow (i : ι) : row i ≤ 1 := calc
    _ ≤ ∑ j, z j*1 := Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hd i j) (hz j))
    _ = 1 := by simpa only [mul_one] using hz1
  have hall (i : ι) (j : κ) (hi : 0 < w i) (hj : 0 < z j) : ‖a i-b j‖=1 := by
    have htot := hdiam.trans (mixture_distance_bound a b w z hw hz hw1 hz1)
    have hr := weighted_saturation w row hw hw1 hrow htot i hi
    exact weighted_saturation z (fun j => ‖a i-b j‖) hz hz1 (hd i) hr.ge j hj
  obtain ⟨i₀,hi₀⟩ := exists_positive w hw hw1
  obtain ⟨j₀,hj₀⟩ := exists_positive z hz hz1
  rcases he i₀ j₀ (hall i₀ j₀ hi₀ hj₀) with ⟨hu,hv⟩ | ⟨hv,hu⟩
  · left
    constructor
    · apply mixture_const_on_positive a w hw hw1
      intro i hi
      rcases he i j₀ (hall i j₀ hi hj₀) with h | h
      · exact h.1
      · exact (hne (h.2.symm.trans hv)).elim
    · apply mixture_const_on_positive b z hz hz1
      intro j hj
      rcases he i₀ j (hall i₀ j hi₀ hj) with h | h
      · exact h.2
      · exact (hne (hu.symm.trans h.1)).elim
  · right
    constructor
    · apply mixture_const_on_positive a w hw hw1
      intro i hi
      rcases he i j₀ (hall i j₀ hi hj₀) with h | h
      · exact (hne (hu.symm.trans h.2)).elim
      · exact h.1
    · apply mixture_const_on_positive b z hz hz1
      intro j hj
      rcases he i₀ j (hall i₀ j hi₀ hj) with h | h
      · exact (hne (h.1.symm.trans hv)).elim
      · exact h.2

/-- In a cell where the only unit-norm generator is its designated vertex,
the same holds after taking convex combinations. -/
theorem mixture_unique_unit (a : ι → V) (w : ι → ℝ) {v : V}
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (ha : ∀ i, ‖a i‖ ≤ 1) (he : ∀ i, ‖a i‖ = 1 → a i=v)
    (h : 1 ≤ ‖∑ i, w i • a i‖) :
    (∑ i, w i • a i)=v := by
  apply mixture_const_on_positive a w hw hw1
  intro i hi
  apply he i
  exact weighted_saturation w (fun j => ‖a j‖) hw hw1 ha (h.trans (mixture_norm_le a w hw)) i hi

end Mixtures

section Global

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- From normalised cell assignments, barycentric weights, and the generator
geometry, get the sharp lower bound and the entire equality centre set. -/
theorem simplex_centres {d n : ℕ} {S : ℝ} (hS : 0 ≤ S) (hn : d+1 < n)
    (x : Fin n → V) (cell : Fin n → Fin (d+1))
    (a : Fin (d+1) → ι → V) (v : Fin (d+1) → V)
    (w : Fin n → ι → ℝ)
    (hv : ∀ c, ‖v c‖=1)
    (hw : ∀ k i, 0 ≤ w k i) (hw1 : ∀ k, ∑ i, w k i = 1)
    (hx : ∀ k, x k = ∑ i, w k i • a (cell k) i)
    (hgd : ∀ c i j, ‖a c i-a c j‖ ≤ 1)
    (hge : ∀ c i j, ‖a c i-a c j‖ = 1 →
      (a c i=0 ∧ a c j=v c) ∨ (a c i=v c ∧ a c j=0))
    (hgn : ∀ c i, ‖a c i‖ ≤ 1) (hgu : ∀ c i, ‖a c i‖=1 → a c i=v c)
    (hsep : ∀ k l, k ≠ l → 2 ≤ S*‖x k-x l‖) :
    2 ≤ S ∧ (S=2 → n=d+2 ∧
      Set.range (fun k => S • x k) = insert 0 (Set.range (fun c => S • v c))) := by
  classical
  obtain ⟨k,l,hkl,hc⟩ := Fintype.exists_ne_map_eq_of_card_lt cell (by simpa using hn)
  have hcell := hgd (cell k)
  have hdkl : ‖x k-x l‖ ≤ 1 := by
    rw [hx k,hx l,← hc]
    exact mixture_distance_le_one _ _ _ _ (hw k) (hw l) (hw1 k) (hw1 l) hcell
  have hs := hsep k l hkl
  refine ⟨?_,?_⟩
  · have hm := mul_le_mul_of_nonneg_left hdkl hS
    linarith
  intro hS2
  have hd1 : 1 ≤ ‖x k-x l‖ := by rw [hS2] at hs; linarith
  have h0v : (0:V) ≠ v (cell k) := by
    intro e
    have hh := hv (cell k)
    rw [← e,norm_zero] at hh
    norm_num at hh
  rw [hx k,hx l,←hc] at hd1
  obtain ⟨o,ho⟩ : ∃ o, x o = 0 := by
    rcases mixture_unique_diameter _ _ _ _ h0v (hw k) (hw l) (hw1 k) (hw1 l)
        hcell (hge (cell k)) hd1 with h | h
    · exact ⟨k, (hx k).trans h.1⟩
    · exact ⟨l, (hx l).trans (by simpa only [hc] using h.2)⟩
  have every (i : Fin n) (hi : i ≠ o) : x i = v (cell i) := by
    have hh := hsep i o hi
    rw [ho,sub_zero,hS2] at hh
    have hnorm : 1 ≤ ‖x i‖ := by linarith
    rw [hx i] at hnorm ⊢
    exact mixture_unique_unit _ _ (hw i) (hw1 i) (hgn _) (hgu _) hnorm
  let tag (i : Fin n) : Option (Fin (d+1)) := if i=o then none else some (cell i)
  have htag (i : Fin n) :
      x i = ((tag i).elim 0 v) := by
    unfold tag
    by_cases hi : i=o
    · simp [hi,ho]
    · simp [hi,every i hi]
  have hinj : Function.Injective tag := by
    intro i j e
    by_contra hne
    have hh := hsep i j hne
    have hsame : x i=x j := by rw [htag i,htag j,e]
    rw [hsame,sub_self,norm_zero,mul_zero] at hh
    norm_num at hh
  have hsize : n=d+2 := by
    have hle := Fintype.card_le_of_injective tag hinj
    simp at hle
    omega
  have hsurj : Function.Surjective tag :=
    ((Fintype.bijective_iff_injective_and_card tag).2 ⟨hinj,by simp [hsize,Nat.add_assoc]⟩).2
  refine ⟨hsize,?_⟩
  ext p
  constructor
  · rintro ⟨i,rfl⟩
    by_cases hi : i=o
    · simp [hi,ho]
    · change S • x i ∈ _
      rw [every i hi]
      exact Set.mem_insert_of_mem _ ⟨cell i,rfl⟩
  · intro hp
    rcases (Set.mem_insert_iff.mp hp) with rfl | ⟨c,rfl⟩
    · exact ⟨o,by simp [ho]⟩
    · obtain ⟨i,hi⟩ := hsurj (some c)
      exact ⟨i,show S • x i = S • v c from by rw [htag i,hi]; rfl⟩

end Global

#print axioms weighted_saturation
#print axioms mixture_distance_bound
#print axioms mixture_distance_le_one
#print axioms mixture_unique_diameter
#print axioms mixture_unique_unit
#print axioms simplex_centres

end P4SimplexPigeonhole
