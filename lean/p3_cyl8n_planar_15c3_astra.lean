import p3_cyl8n_support_15c2_astra

/-! Planar half-turn-pair certificate for the small-tilt cap support premise.
No central symmetry is imposed on the planar base. -/

open scoped RealInnerProductSpace
open Set
open P3Cyl8NSupport15c

namespace P3Cyl8NPlanar15c

section Halfspaces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Opposite closed halfspaces of a nonzero real normal have disjoint
interiors, as do arbitrary sets contained in them. -/
theorem disjoint_interiors_of_opposite_halfspaces {A B : Set E} {v : E} (hv : v≠0)
    (hA : ∀ q∈A, inner ℝ v q ≤ 0) (hB : ∀ q∈B, 0 ≤ inner ℝ v q) :
    Disjoint (interior A) (interior B) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hx0 : inner ℝ v x=0 :=
    le_antisymm (hA x (interior_subset hx)) (hB x (interior_subset hy))
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t : ℝ := r/(2*‖v‖)
  have ht : 0 < t := div_pos hr (by positivity)
  have hn : ‖t•v‖ = r/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    dsimp [t]
    field_simp [ne_of_gt hvp]
  have hh : x+t•v ∈ Metric.ball x r := by
    rw [Metric.mem_ball,dist_eq_norm,show x+t•v-x=t•v by abel,hn]
    linarith
  have hneg := hA _ (interior_subset (hball hh))
  rw [inner_add_right,hx0,zero_add,real_inner_smul_right,real_inner_self_eq_norm_mul_norm] at hneg
  exact (not_le_of_gt (mul_pos ht (mul_pos hvp hvp))) hneg

end Halfspaces

def square (k : ℝ) : Set E2 := {q | ∀ i : Fin 2, |q i| ≤ k}

def translate (P : Set E2) (c : E2) : Set E2 := (fun q => c+q) '' P

def halfTurn (P : Set E2) : Set E2 := (fun q => -q) '' P

/-- The only minimality property needed for the cap application: K is
a lower bound for any square admitting a translated copy and its half-turn.
A least side for all two-copy packings in particular has this property at
half-side scale for each allowed orthogonal image P. -/
def MirrorLowerBound (P : Set E2) (K : ℝ) : Prop :=
  ∀ (k : ℝ) (c : E2), translate P c ⊆ square k →
    halfTurn (translate P c) ⊆ square k →
    Disjoint (interior (translate P c)) (interior (halfTurn (translate P c))) →
    K ≤ k

lemma coord_norm_eq (i : Fin 2) : ‖coord i‖=1 := by
  exact (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one i

lemma inner_coord (i : Fin 2) (q : E2) : inner ℝ (coord i) q=q i :=
  EuclideanSpace.basisFun_inner _ _ q i

/-- Planar support lower bound in the nonpositive normal -e, derived by
constructing the optimal wall placement for that fixed normal and its
half-turn. This is the sign case used in the cap estimate. -/
theorem planar_premise_from_mirror_lower_bound {P : Set E2} {K : ℝ}
    (hP : ∀ q∈P, ‖q‖ ≤ (109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖ ≤ 1 → q∈P)
    (hK : MirrorLowerBound P K) (e : E2) (he : ‖e‖=1)
    (he0 : 0≤ e 0) (he1 : 0≤ e 1) :
    K*(e 0+e 1) ≤ support P (-e)+e 0*support P (coord 0)+e 1*support P (coord 1) := by
  let s : ℝ := e 0+e 1
  let h : Fin 2 → ℝ := fun i => support P (coord i)
  let a := support P (-e)+e 0*h 0+e 1*h 1
  let k := a/s
  have heSq : (e 0)^2+(e 1)^2=1 := by
    have h' := congrArg (fun w : ℝ => w^2) he
    simpa only [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,one_pow] using h'
  have hs : 0<s := by
    by_contra! h'
    dsimp [s] at h'
    have h0 : e 0=0 := by linarith
    have h1 : e 1=0 := by linarith
    norm_num [h0,h1] at heSq
  have hsHi : s ≤ 3/2 := by
    have hs2 : s^2 ≤ 2 := by dsimp [s]; nlinarith only [heSq,sq_nonneg (e 0-e 1)]
    by_contra! hi
    have hh := mul_pos (sub_pos.mpr hi) (show 0 < s+(3/2:ℝ) by linarith)
    nlinarith only [hs2,hh]
  have hne : P.Nonempty := ⟨0,hBall 0 (by simp)⟩
  have hHi (i : Fin 2) : h i ≤ 109/100 := by
    have h' := support_le_radius hne hP (coord i)
    simpa only [h,coord_norm_eq,one_mul] using h'
  have hNegHi (i : Fin 2) : support P (-coord i) ≤ 109/100 := by
    have h' := support_le_radius hne hP (-coord i)
    simpa only [norm_neg,coord_norm_eq,one_mul] using h'
  have hLo (i : Fin 2) : 1 ≤ h i := by
    have h' := norm_le_support_unit_ball hP hBall (coord i)
    simpa only [h,coord_norm_eq] using h'
  have hNegLo : 1 ≤ support P (-e) := by
    have h' := norm_le_support_unit_ball hP hBall (-e)
    simpa only [norm_neg,he] using h'
  have hkLo : (109/100:ℝ) ≤ k := by
    apply (le_div_iff₀ hs).mpr
    dsimp [a,s]
    dsimp [s] at hsHi
    nlinarith only [hNegLo,mul_le_mul_of_nonneg_left (hLo 0) he0,
      mul_le_mul_of_nonneg_left (hLo 1) he1,hsHi]
  let c : E2 := WithLp.toLp 2 (fun i : Fin 2 => k-h i)
  have hc (i : Fin 2) : c i=k-h i := rfl
  have hFit : translate P c ⊆ square k := by
    rintro _ ⟨q,hq,rfl⟩ i
    have hIpos : q i ≤ h i := by
      simpa only [inner_coord,h] using inner_le_support hP hq (coord i)
    have hIneg : -q i ≤ support P (-coord i) := by
      simpa only [inner_neg_left,inner_coord] using inner_le_support hP hq (-coord i)
    change |c i+q i| ≤ k
    rw [hc]
    apply abs_le.mpr
    constructor
    · linarith only [hkLo,hHi i,hNegHi i,hIneg]
    · linarith only [hIpos]
  have hFitOpp : halfTurn (translate P c) ⊆ square k := by
    rintro _ ⟨u,hu,rfl⟩ i
    change |-(u i)| ≤ k
    simpa only [abs_neg] using hFit hu i
  have hkEq : k*s=a := div_mul_cancel₀ _ (ne_of_gt hs)
  have hCenter : inner ℝ e c=support P (-e) := by
    rw [PiLp.inner_apply,Fin.sum_univ_two]
    simp only [Real.inner_apply,hc]
    dsimp [s,a] at hkEq
    nlinarith only [hkEq]
  have hNegSide : ∀ w∈translate P c, inner ℝ (-e) w ≤ 0 := by
    rintro _ ⟨q,hq,rfl⟩
    rw [inner_add_right,inner_neg_left e c,hCenter]
    linarith only [inner_le_support hP hq (-e)]
  have hPosSide : ∀ w∈halfTurn (translate P c), 0 ≤ inner ℝ (-e) w := by
    rintro _ ⟨u,hu,rfl⟩
    rw [inner_neg_right]
    linarith only [hNegSide u hu]
  have he' : -e≠0 := by
    intro hz
    have hh : ‖-e‖=0 := by rw [hz,norm_zero]
    simp only [norm_neg,he,one_ne_zero] at hh
  have hDis := disjoint_interiors_of_opposite_halfspaces he' hNegSide hPosSide
  have h' := mul_le_mul_of_nonneg_right (hK k c hFit hFitOpp hDis) (le_of_lt hs)
  rw [hkEq] at h'
  exact h'


/-- Generate the low-tilt scalar datum without assuming the support
inequality as an extra premise. A geometric mirror-pair lower bound suffices. -/
theorem low_tilt_supports_from_mirror {P : Set E2}
    (hP : ∀ q∈P, ‖q‖ ≤ (109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖ ≤ 1 → q∈P)
    {K p x : ℝ} (hK : MirrorLowerBound P K)
    (hp0 : 0 ≤ p) (hp : p ≤ 57/100) (hx : x ≤ 1)
    (e : E2) (he : ‖e‖=1) (he0 : 0 ≤ e 0) (he1 : 0 ≤ e 1) :
    P3Cyl8NCap15c.LowTiltSupports K x (p*e 0) (p*e 1)
      (support P (p • (-e))) (support P (transverseRow x e 0))
      (support P (transverseRow x e 1)) :=
  low_tilt_supports_from_planar ⟨0,hBall 0 (by simp)⟩ hP hp0 hp hx e he he0 he1
    (planar_premise_from_mirror_lower_bound hP hBall hK e he he0 he1)

#print axioms disjoint_interiors_of_opposite_halfspaces
#print axioms planar_premise_from_mirror_lower_bound
#print axioms low_tilt_supports_from_mirror

end P3Cyl8NPlanar15c

