import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Regular simplex walls and explicit barycentric coordinates for LB1/P4.
The abstract reconstruction requires only membership in the linear span.
The Euclidean specialization proves the span premise from the Gram data. -/

namespace P4SimplexWalls
open scoped BigOperators InnerProductSpace Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Gram {I : Type*} (d : ℕ) (v : I → E) : Prop :=
  (∀ i, ⟪v i,v i⟫_ℝ = 1) ∧
  (∀ i j, i ≠ j → ⟪v i,v j⟫_ℝ = -1/(d : ℝ))

private theorem dot_sum {d : ℕ} {I : Type*} [Fintype I] {v : I → E}
    (hv : Gram d v) (w : I → ℝ) (i : I) :
    ⟪v i,∑ j, w j • v j⟫_ℝ =
      w i*(1+1/(d : ℝ)) - (∑ j, w j)/(d : ℝ) := by
  classical
  have hgram (j : I) : ⟪v i,v j⟫_ℝ =
      (if i=j then 1+1/(d : ℝ) else 0)-1/(d : ℝ) := by
    by_cases hj : i=j
    · subst j; rw [hv.1]; simp
    · rw [hv.2 i j hj]; simp [hj,div_eq_mul_inv]
  simp_rw [inner_sum,real_inner_smul_right,hgram,mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp_rw [mul_ite,mul_zero]
  simp [Finset.sum_ite_eq]
  ring

theorem sum_vertices_zero {d : ℕ} (hd : 0 < d) {v : Fin (d+1) → E}
    (hv : Gram d v) : ∑ i, v i = 0 := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  have hzero (i : Fin (d+1)) : ⟪v i,∑ j, v j⟫_ℝ = 0 := by
    have h := dot_sum hv (fun _ => 1) i
    simp only [one_smul,one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_one] at h
    rw [h]
    field_simp
    ring
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [sum_inner]
  simp [hzero]

noncomputable def weight {d : ℕ} (v : Fin (d+1) → E) (x : E) (i : Fin (d+1)) : ℝ :=
  (1+(d : ℝ)*⟪v i,x⟫_ℝ)/((d : ℝ)+1)

theorem weight_sum {d : ℕ} (hd : 0 < d) {v : Fin (d+1) → E} (hv : Gram d v) (x : E) :
    ∑ i, weight v x i = 1 := by
  have hd1 : (d : ℝ)+1 ≠ 0 := by positivity
  unfold weight
  rw [← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,← sum_inner,
    sum_vertices_zero hd hv,inner_zero_left,mul_zero,add_zero]
  simp [nsmul_eq_mul,hd1]

theorem weight_nonneg_iff_wall {d : ℕ} (hd : 0 < d) (v : Fin (d+1) → E)
    (x : E) (i : Fin (d+1)) : 0 ≤ weight v x i ↔ -⟪v i,x⟫_ℝ ≤ 1/(d : ℝ) := by
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast hd
  have hd1 : 0 < (d : ℝ)+1 := by positivity
  unfold weight
  rw [le_div_iff₀ hd1,zero_mul,le_div_iff₀ hdpos]
  constructor <;> intro h <;> linarith only [h]

private theorem eq_of_inner_eq_on_span {I : Type*} (v : I → E) {x y : E}
    (hx : x ∈ Submodule.span ℝ (Set.range v))
    (hy : y ∈ Submodule.span ℝ (Set.range v))
    (h : ∀ i, ⟪v i,x⟫_ℝ = ⟪v i,y⟫_ℝ) : x = y := by
  have hz (z : E) (hz : z ∈ Submodule.span ℝ (Set.range v)) : ⟪z,x-y⟫_ℝ = 0 := by
    refine Submodule.span_induction (p := fun z _ => ⟪z,x-y⟫_ℝ = 0) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨i,rfl⟩
      rw [inner_sub_right,h,sub_self]
    · exact inner_zero_left _
    · intro a b _ _ ha hb
      simp [inner_add_left,ha,hb]
    · intro a b _ hb
      simp [real_inner_smul_left,hb]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hz _ (Submodule.sub_mem _ hx hy)))

/-- Reconstruction on the span. Thus no hidden hypothesis of an ambient
basis is needed if the input is already known to lie in the vertex span. -/
theorem weight_reconstruct_on_span {d : ℕ} (hd : 0 < d)
    {v : Fin (d+1) → E} (hv : Gram d v) {x : E}
    (hx : x ∈ Submodule.span ℝ (Set.range v)) :
    ∑ i, weight v x i • v i = x := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  have hd1 : (d : ℝ)+1 ≠ 0 := by positivity
  have hcomb : (∑ i, weight v x i • v i) ∈ Submodule.span ℝ (Set.range v) := by
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  refine eq_of_inner_eq_on_span v hcomb hx fun i => ?_
  rw [dot_sum hv,weight_sum hd hv,weight]
  field_simp
  ring

/-- Closed simplex walls in the vertex span. -/
theorem mem_convexHull_iff_walls_on_span {d : ℕ} (hd : 0 < d)
    {v : Fin (d+1) → E} (hv : Gram d v) {x : E}
    (hx : x ∈ Submodule.span ℝ (Set.range v)) :
    x ∈ convexHull ℝ (Set.range v) ↔ ∀ i, -⟪v i,x⟫_ℝ ≤ 1/(d : ℝ) := by
  constructor
  · intro h
    change x ∈ {y | ∀ i, -⟪v i,y⟫_ℝ ≤ 1/(d : ℝ)}
    refine convexHull_min ?_ ?_ h
    · rintro _ ⟨i,rfl⟩ j
      by_cases hij : j=i
      · subst j
        rw [hv.1]
        have hpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
        have h1 : (0 : ℝ) ≤ 1/(d : ℝ) := by positivity
        linarith
      · rw [hv.2 j i hij]
        ring_nf
        exact le_rfl
    · intro p hp q hq a b ha hb hab i
      change -⟪v i,a • p+b • q⟫_ℝ ≤ 1/(d : ℝ)
      rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
      have h₁ := mul_le_mul_of_nonneg_left (hp i) ha
      have h₂ := mul_le_mul_of_nonneg_left (hq i) hb
      have h₃ := congrArg (fun t : ℝ => t*(1/(d : ℝ))) hab
      nlinarith only [h₁,h₂,h₃]
  · intro hw
    rw [← weight_reconstruct_on_span hd hv hx]
    exact (convex_convexHull ℝ (Set.range v)).sum_mem
      (fun i _ => (weight_nonneg_iff_wall hd v x i).2 (hw i))
      (weight_sum hd hv x) (fun i _ => subset_convexHull ℝ _ ⟨i,rfl⟩)

/-- Deleting vertex zero leaves d linearly independent vertices. -/
theorem tail_independent {d : ℕ} (hd : 0 < d) {v : Fin (d+1) → E}
    (hv : Gram d v) : LinearIndependent ℝ (fun i : Fin d => v i.succ) := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  apply Fintype.linearIndependent_iff.mpr
  intro w hw
  have ht : Gram d (fun i : Fin d => v i.succ) := by
    refine ⟨fun i => hv.1 i.succ, fun i j hij => hv.2 i.succ j.succ ?_⟩
    exact fun e => hij (Fin.succ_injective _ e)
  have hi (i : Fin d) : w i*((d : ℝ)+1) = ∑ j, w j := by
    have h := dot_sum ht w i
    rw [hw,inner_zero_right] at h
    field_simp at h
    linarith
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun (i : Fin d) _ => hi i)
  rw [← Finset.sum_mul] at hs
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have hsum : ∑ j, w j = 0 := by nlinarith only [hs]
  intro i
  have hc : (d : ℝ)+1 ≠ 0 := by positivity
  exact (mul_eq_zero.mp ((hi i).trans hsum)).resolve_right hc

/-- There is no auxiliary spanning assumption in the intended d-dimensional space. -/
theorem euclidean_span_top {d : ℕ} (hd : 0 < d)
    {v : Fin (d+1) → EuclideanSpace ℝ (Fin d)} (hv : Gram d v) :
    Submodule.span ℝ (Set.range v) = ⊤ := by
  have ht := (tail_independent hd hv).span_eq_top_of_card_eq_finrank' (by simp)
  have hm : Submodule.span ℝ (Set.range (fun i : Fin d => v i.succ)) ≤
      Submodule.span ℝ (Set.range v) := Submodule.span_mono (by
        rintro _ ⟨i,rfl⟩
        exact ⟨i.succ,rfl⟩)
  rw [ht] at hm
  exact top_le_iff.mp hm

theorem euclidean_mem_convexHull_iff_walls {d : ℕ} (hd : 0 < d)
    {v : Fin (d+1) → EuclideanSpace ℝ (Fin d)} (hv : Gram d v)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ convexHull ℝ (Set.range v) ↔ ∀ i, -⟪v i,x⟫_ℝ ≤ 1/(d : ℝ) :=
  mem_convexHull_iff_walls_on_span hd hv (by rw [euclidean_span_top hd hv]; trivial)

/-- The displayed weights are the unique normalized coefficients of a
vertex combination, with no positivity needed for uniqueness. -/
theorem weight_unique {d : ℕ} (hd : 0 < d) {v : Fin (d+1) → E} (hv : Gram d v)
    (x : E) (w : Fin (d+1) → ℝ) (hs : ∑ i, w i = 1) (hx : ∑ i, w i • v i = x) :
    ∀ i, w i = weight v x i := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  have hd1 : (d : ℝ)+1 ≠ 0 := by positivity
  intro i
  have h := dot_sum hv w i
  rw [hx,hs] at h
  unfold weight
  apply (eq_div_iff hd1).2
  field_simp at h
  linarith

theorem euclidean_coordinates_of_walls {d : ℕ} (hd : 0 < d)
    {v : Fin (d+1) → EuclideanSpace ℝ (Fin d)} (hv : Gram d v)
    (x : EuclideanSpace ℝ (Fin d)) (hw : ∀ i, -⟪v i,x⟫_ℝ ≤ 1/(d : ℝ)) :
    (∀ i, 0 ≤ weight v x i) ∧ (∑ i, weight v x i = 1) ∧
    (∑ i, weight v x i • v i = x) :=
  ⟨fun i => (weight_nonneg_iff_wall hd v x i).2 (hw i),weight_sum hd hv x,
    weight_reconstruct_on_span hd hv (by rw [euclidean_span_top hd hv]; trivial)⟩

/-- Scaling a regular simplex by a positive factor scales all its wall
offsets by that factor. Useful with the inball-eroded offset b-r > 0. -/
theorem euclidean_mem_scaled_convexHull_iff_walls {d : ℕ} (hd : 0 < d)
    {v : Fin (d+1) → EuclideanSpace ℝ (Fin d)} (hv : Gram d v) {s : ℝ} (hs : 0 < s)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ s • convexHull ℝ (Set.range v) ↔ ∀ i, -⟪v i,x⟫_ℝ ≤ s/(d : ℝ) := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  constructor
  · rintro ⟨z,hz,rfl⟩ i
    have h := (euclidean_mem_convexHull_iff_walls hd hv z).1 hz i
    rw [real_inner_smul_right, ← mul_neg, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left h hs.le
  · intro hw
    let z := s⁻¹ • x
    have hsz : s • z = x := by simp [z,smul_smul,hs0]
    refine ⟨z,(euclidean_mem_convexHull_iff_walls hd hv z).2 ?_,hsz⟩
    intro i
    dsimp only [z]
    rw [real_inner_smul_right,← mul_neg]
    calc
      _ ≤ s⁻¹ * (s/(d : ℝ)) := mul_le_mul_of_nonneg_left (hw i) (inv_nonneg.mpr hs.le)
      _ = _ := by rw [← mul_div_assoc,inv_mul_cancel₀ hs0]

/-- The walls with a common negative signed scale are infeasible. -/
theorem wall_scale_nonneg {d : ℕ} (hd : 0 < d)
    {v : Fin (d+1) → E} (hv : Gram d v) {s : ℝ} (x : E)
    (hw : ∀ i, -⟪v i,x⟫_ℝ ≤ s/(d : ℝ)) : 0 ≤ s := by
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast hd
  have hn : 0 < (d : ℝ)+1 := by positivity
  have hs : (∑ i : Fin (d+1), -⟪v i,x⟫_ℝ) ≤ ∑ _ : Fin (d+1), s/(d : ℝ) :=
    Finset.sum_le_sum (fun i _ => hw i)
  rw [Finset.sum_neg_distrib,← sum_inner,sum_vertices_zero hd hv,
    inner_zero_left,neg_zero] at hs
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one] at hs
  have hdiv := (le_div_iff₀ hdpos).mp (nonneg_of_mul_nonneg_right hs hn)
  simpa only [zero_mul] using hdiv

/-- The zero-scale endpoint has exactly the origin as its feasible center. -/
theorem euclidean_mem_nonneg_scaled_convexHull_iff_walls {d : ℕ} (hd : 0 < d)
    {v : Fin (d+1) → EuclideanSpace ℝ (Fin d)} (hv : Gram d v) {s : ℝ} (hs : 0 ≤ s)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ s • convexHull ℝ (Set.range v) ↔ ∀ i, -⟪v i,x⟫_ℝ ≤ s/(d : ℝ) := by
  rcases hs.eq_or_lt with hzero | hpos
  · subst s
    constructor
    · rintro ⟨z,_,rfl⟩ i
      simp
    · intro hw
      have hn (i : Fin (d+1)) : 0 ≤ ⟪v i,x⟫_ℝ := by simpa using hw i
      have hs : ∑ i, ⟪v i,x⟫_ℝ = 0 := by
        rw [← sum_inner,sum_vertices_zero hd hv,inner_zero_left]
      have he (i : Fin (d+1)) : ⟪v i,x⟫_ℝ = 0 := by
        have hu : ⟪v i,x⟫_ℝ ≤ ∑ j, ⟪v j,x⟫_ℝ :=
          Finset.single_le_sum (f := fun j => ⟪v j,x⟫_ℝ) (fun j _ => hn j) (Finset.mem_univ i)
        exact (hu.trans_eq hs).antisymm (hn i)
      have hx : x = 0 := by
        refine eq_of_inner_eq_on_span v ?_ (Submodule.zero_mem _) (fun i => by rw [he,inner_zero_right])
        rw [euclidean_span_top hd hv]
        trivial
      exact ⟨v 0,subset_convexHull ℝ _ ⟨0,rfl⟩,by simp [hx]⟩
  · exact euclidean_mem_scaled_convexHull_iff_walls hd hv hpos x

#print axioms sum_vertices_zero
#print axioms weight_sum
#print axioms weight_nonneg_iff_wall
#print axioms weight_reconstruct_on_span
#print axioms mem_convexHull_iff_walls_on_span
#print axioms tail_independent
#print axioms euclidean_span_top
#print axioms euclidean_mem_convexHull_iff_walls

#print axioms weight_unique
#print axioms euclidean_coordinates_of_walls
#print axioms euclidean_mem_scaled_convexHull_iff_walls

#print axioms wall_scale_nonneg
#print axioms euclidean_mem_nonneg_scaled_convexHull_iff_walls

end P4SimplexWalls
