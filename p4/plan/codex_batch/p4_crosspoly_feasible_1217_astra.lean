import p4_crosspoly_body_1217_astra
import Mathlib.Analysis.Normed.Affine.Isometry

/-! Finite packings always exist at a sufficiently large common wall offset.
The explicit construction is by pure translations of a bounded body. -/
namespace P4CrosspolyFeasible

open scoped InnerProductSpace

/-- Pack a bounded set by equally spaced translations along a unit axis.
This even separates the closed placed sets themselves. -/
theorem bounded_body_wall_packing
    {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) {R : ℝ} (hR : 0 ≤ R) (u : E) (hu : ‖u‖=1)
    (K : Set E) (hK : ∀ x ∈ K, ‖x‖ ≤ R)
    (v : I → E) (hv : ∀ j, ‖v j‖=1) :
    ∃ g : Fin n → E ≃ᵃⁱ[ℝ] E,
      (∀ i, g i '' K ⊆ {x | ∀ j, ⟪-v j,x⟫_ℝ ≤ (2*R+1)*(n:ℝ)+R}) ∧
      (∀ i j, i ≠ j → Disjoint (g i '' K) (g j '' K)) := by
  let t : ℝ := 2*R+1
  have ht : 0 < t := by dsimp only [t]; linarith
  let c (i : Fin n) : E := (t*(i.val:ℝ)) • u
  let g (i : Fin n) : E ≃ᵃⁱ[ℝ] E := AffineIsometryEquiv.constVAdd ℝ E (c i)
  have hc (i : Fin n) : ‖c i‖ ≤ t*(n:ℝ) := by
    dsimp only [c]
    rw [norm_smul,hu,mul_one,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast i.isLt.le) ht.le
  have hcent (i j : Fin n) (hne : i ≠ j) : 2*R < ‖c i-c j‖ := by
    have hval : i.val ≠ j.val := fun e => hne (Fin.ext e)
    have hab : 1 ≤ |(i.val:ℝ)-(j.val:ℝ)| := by
      rcases lt_or_gt_of_ne hval with hij | hij
      · have h : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast (show i.val+1 ≤ j.val by omega)
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have h : (j.val:ℝ)+1 ≤ (i.val:ℝ) := by exact_mod_cast (show j.val+1 ≤ i.val by omega)
        rw [abs_of_nonneg (by linarith)]
        linarith
    have hmul := mul_le_mul_of_nonneg_left hab ht.le
    dsimp only [c]
    rw [← sub_smul,← mul_sub,norm_smul,hu,mul_one,Real.norm_eq_abs,abs_mul,abs_of_pos ht]
    dsimp only [t] at hmul
    linarith
  refine ⟨g,?_,?_⟩
  · intro i
    rintro _ ⟨x,hx,rfl⟩ j
    change ⟪-v j,c i+x⟫_ℝ ≤ t*(n:ℝ)+R
    have hb := real_inner_le_norm (-v j) (c i+x)
    rw [norm_neg,hv j,one_mul] at hb
    exact hb.trans ((norm_add_le _ _).trans (add_le_add (hc i) (hK x hx)))
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro p ⟨x,hx,hex⟩ ⟨y,hy,hey⟩
    change c i+x=p at hex
    change c j+y=p at hey
    have hdiff : c i-c j=y-x := calc
      _ = (c i+x)-(c j+y)+(y-x) := by abel
      _ = _ := by rw [hex,hey,sub_self,zero_add]
    have hupper := (norm_sub_le y x).trans (add_le_add (hK y hy) (hK x hx))
    have hlow := hcent i j hij
    rw [hdiff] at hlow
    linarith

abbrev Vec (d : ℕ) := P4CrosspolyBody.Vec d

/-- Actual affine-isometric placements for the normalized crosspolytope
exist in the wall simplex with a sufficiently large positive inradius.
The displayed conditions are definitionally the two clauses of PackAt. -/
theorem exists_crosspoly_placement {d n : ℕ} (hd : 0 < d)
    (v : Fin (d+1) → Vec d) (hv : ∀ j, ‖v j‖=1) :
    ∃ a : ℝ, 0 < a ∧ ∃ g : Fin n → Vec d ≃ᵃⁱ[ℝ] Vec d,
      (∀ i, g i '' P4CrosspolyBody.body d ⊆ {x | ∀ j, ⟪-v j,x⟫_ℝ ≤ a}) ∧
      (∀ i j, i ≠ j → Disjoint (interior (g i '' P4CrosspolyBody.body d))
        (interior (g j '' P4CrosspolyBody.body d))) := by
  let R := Real.sqrt (d:ℝ)
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hR : 0 < R := Real.sqrt_pos.2 hdR
  let k : Fin d := ⟨0,hd⟩
  let u := EuclideanSpace.single k (1:ℝ)
  have hU : ‖u‖=1 := by
    have hs : ‖u‖^2=1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [u, EuclideanSpace.single, PiLp.single_apply, apply_ite (fun x : ℝ => x^2)]
    nlinarith only [hs,norm_nonneg u]
  obtain ⟨g,hfit,hsep⟩ := bounded_body_wall_packing n hR.le u hU (P4CrosspolyBody.body d)
    (fun x hx => (P4CrosspolyBody.norm_le_l1 x).trans hx) v hv
  exact ⟨(2*R+1)*(n:ℝ)+R, by positivity, g, hfit,
    fun i j h => (hsep i j h).mono interior_subset interior_subset⟩

#print axioms bounded_body_wall_packing
#print axioms exists_crosspoly_placement

end P4CrosspolyFeasible
