import p3_cyl8n_stage15k_chart_origin_1217_astra
import p3_cyl8n_motion_15c7_astra

/-! P3 CYL8N 15p: transport of the chart centre theorem to actual affine
placements, including independently reflected placements. -/
namespace P3Cyl8NPlacement15p

open Set
open P3Cyl8NSupport15c P3Cyl8NSide15i P3Cyl8NOrigin15k
open P3Cyl8NNormalize15c P3Cyl8NMotion15c P3Cyl8NPlanar15c
open scoped InnerProductSpace

noncomputable def PlacedPrism (K : ℝ) (P : Set E2) (a c : E3) (B : E2 →ₗᵢ[ℝ] E3) : Set E3 :=
  (fun z : E2×ℝ => c+(B z.1+z.2 • a)) '' (P ×ˢ Icc (-(K/2)) (K/2))

noncomputable def UprightPrism (K : ℝ) (P : Set E2) : Set E3 :=
  (fun z : E2×ℝ => horizontal z.1+z.2 • vertical) '' (P ×ˢ Icc (-(K/2)) (K/2))

/-- Everything needed to work in the normalised chart: both the genuine
containment hypothesis and the identity of the entire placed set,
rather than just a one-sided support inequality. -/
structure NormalizedChart (K R : ℝ) (P : Set E2) (a c : E3) (B : E2 →ₗᵢ[ℝ] E3) where
  T : E3 ≃ₗᵢ[ℝ] E3
  Q : E2 ≃ₗᵢ[ℝ] E2
  x : ℝ
  p : ℝ
  e : E2
  hp : 0≤p
  hx : 0<x
  hunit : x^2+p^2=1
  he : ‖e‖=1
  heNonneg : 0≤e 1
  heOrder : e 1≤e 0
  hAxisOrder : p*e 0≤x
  hTilt : (∀ i, |a i|<1) → 0<p
  hImage : T '' PlacedPrism K P a c B = ChartPrism K p x e (Q '' P) (T c)
  hFit : ∀ q∈Q '' P, ∀ t : ℝ, |t|≤K/2 →
    ∀ i, |(T c+chart p x e q+t • axis p x e) i|≤R

theorem normalize_placement {P : Set E2} {K R : ℝ} {a c : E3}
    (ha : ‖a‖=1) (B : E2 →ₗᵢ[ℝ] E3) (hOrth : ∀ w, inner ℝ a (B w)=0)
    (hFit : ∀ w∈P, ∀ t : ℝ, |t|≤K/2 → ∀ i : Fin 3, |(c+B w+t • a) i|≤R) :
    Nonempty (NormalizedChart K R P a c B) := by
  obtain ⟨T,hCube,hPos,hAnti,hStrict⟩ := exists_sorted_cube_isometry a
  have haT : ‖T a‖=1 := by rwa [T.norm_map]
  obtain ⟨x,p,e,hAxis,hx0,hp,_,hunit,he,hePos,heOrd,hAxisOrd⟩ :=
    sorted_axis_parameters (T a) haT hPos hAnti
  have hx : 0<x := by
    by_contra! hh
    have h0 : T a 0=0 := by linarith only [hx0,hh,hPos 0]
    have hh' : T a=0 := by
      ext i
      have hi := hAnti (Fin.zero_le i)
      change T a i≤T a 0 at hi
      rw [h0] at hi
      exact le_antisymm hi (hPos i)
    rw [hh',norm_zero] at haT
    norm_num at haT
  have hTilt (h : ∀ i : Fin 3, |a i|<1) : 0<p := by
    have hx1 : x<1 := hx0.trans_lt (hStrict h)
    by_contra! hh
    have hp0 : p=0 := le_antisymm hh hp
    have hxSq := pow_lt_pow_left₀ hx1 hx.le (by decide : (2:ℕ)≠0)
    rw [hp0] at hunit
    nlinarith only [hunit,hxSq]
  let B' := T.toLinearIsometry.comp B
  have hOrth' (q : E2) : inner ℝ (P3Cyl8NChart15c.axis x p e) (B' q)=0 := by
    change inner ℝ (P3Cyl8NChart15c.axis x p e) (T (B q))=0
    rw [←hAxis,T.inner_map_map]
    exact hOrth q
  let Q := baseChangeEquiv hunit he B' hOrth'
  have hJ (w : E2) : chart p x e (Q w)=T (B w) := by
    rw [← chart_cap_eq]
    exact chart_baseChangeEquiv hunit he B' hOrth' w
  have hA : T a=axis p x e := hAxis.trans (axis_cap_eq p x e)
  have hPnt (q : E2) (t : ℝ) :
      T (c+(B q+t • a))=T c+(chart p x e (Q q)+t • axis p x e) := by
    rw [map_add,map_add,map_smul,hA,hJ]
  have hSet : T '' PlacedPrism K P a c B=ChartPrism K p x e (Q '' P) (T c) := by
    ext q
    constructor
    · rintro ⟨_,⟨⟨w,t⟩,⟨hw,ht⟩,rfl⟩,rfl⟩
      refine ⟨(Q w,t),⟨⟨w,hw,rfl⟩,ht⟩,?_⟩
      exact (hPnt w t).symm
    · rintro ⟨⟨_,t⟩,⟨⟨w,hw,rfl⟩,ht⟩,rfl⟩
      refine ⟨c+(B w+t • a),⟨(w,t),⟨hw,ht⟩,rfl⟩,?_⟩
      exact hPnt w t
  refine ⟨⟨T,Q,x,p,e,hp,hx,hunit,he,hePos,heOrd,hAxisOrd,hTilt,hSet,?_⟩⟩
  rintro _ ⟨w,hw,rfl⟩ t ht i
  have h := (hCube _ R).mpr (hFit w hw t ht)
  have hI := h i
  have hPnt' : T (c+B w+t • a)=T c+chart p x e (Q w)+t • axis p x e := by
    simpa only [add_assoc] using hPnt w t
  rwa [hPnt'] at hI

private theorem zero_from_linear_image {T : E3 ≃ₗᵢ[ℝ] E3} {A : Set E3}
    (h : (0:E3)∈T '' A) : 0∈A := by
  obtain ⟨q,hq,hz⟩ := h
  have he : q=0 := T.injective (hz.trans (map_zero T).symm)
  simpa only [he] using hq

/-- The origin belongs to the actual placed prism whenever it fits at
half-side at most K. It is interior for tilted axes or a strictly smaller
cube. All planar minimality/support hypotheses are on the full family
of orthogonal images. -/
theorem origin_orthogonal_placement_174 {P : Set E2} {K R : ℝ}
    (hP : ∀ q∈P, ‖q‖≤(109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖≤1 → q∈P)
    (hC : Convex ℝ P) (hClosed : IsClosed P)
    (hMirror : ∀ Q : E2 ≃ₗᵢ[ℝ] E2, MirrorLowerBound (Q '' P) K)
    (hQ : ∀ Q : E2 ≃ₗᵢ[ℝ] E2, ∀ v : E2, ‖v‖=1 → PlanarQuotientAt K (Q '' P) v)
    (hKlo : 17/10≤K) (hKhi : K≤174/100) (hR : R≤K)
    (a c : E3) (ha : ‖a‖=1) (B : E2 →ₗᵢ[ℝ] E3)
    (hOrth : ∀ w, inner ℝ a (B w)=0)
    (hFit : ∀ w∈P, ∀ t : ℝ, |t|≤K/2 → ∀ i : Fin 3, |(c+B w+t • a) i|≤R) :
    0∈PlacedPrism K P a c B ∧
      ((R<K ∨ ∀ i, |a i|<1) → 0∈interior (PlacedPrism K P a c B)) := by
  obtain ⟨N⟩ := normalize_placement ha B hOrth hFit
  have hP' : ∀ q∈N.Q '' P, ‖q‖≤(109/100:ℝ) := by
    rintro _ ⟨q,hq,rfl⟩
    rw [N.Q.norm_map]
    exact hP q hq
  have hBall' (q : E2) (hq : ‖q‖≤1) : q∈N.Q '' P := by
    refine ⟨N.Q.symm q,hBall _ ?_,N.Q.apply_symm_apply q⟩
    rwa [N.Q.symm.norm_map]
  have hC' : Convex ℝ (N.Q '' P) := hC.linear_image N.Q.toLinearEquiv.toLinearMap
  have hClosed' : IsClosed (N.Q '' P) := N.Q.toHomeomorph.isClosedMap _ hClosed
  have hfitK : ChartFits K N.p N.x N.e (N.Q '' P) (N.T c) :=
    fun w hw t ht i => (N.hFit w hw t ht i).trans hR
  obtain ⟨h0,hi⟩ := chart_origin_174 hP' hBall' hC' hClosed' (hMirror N.Q) (hQ N.Q)
    hKlo hKhi N.hp N.hx N.hunit N.he N.heNonneg N.heOrder N.hAxisOrder hfitK
  rw [←N.hImage] at h0
  refine ⟨zero_from_linear_image h0,fun h => ?_⟩
  have hp0 : 0∈interior (ChartPrism K N.p N.x N.e (N.Q '' P) (N.T c)) := by
    rcases h with h | h
    · exact chart_origin_174_smaller hP' hBall' hC' hClosed' (hMirror N.Q) (hQ N.Q)
        hKlo hKhi h N.hp N.hx N.hunit N.he N.heNonneg N.heOrder N.hAxisOrder N.hFit
    · exact hi (N.hTilt h)
  have hInt : N.T '' interior (PlacedPrism K P a c B) = interior (N.T '' PlacedPrism K P a c B) :=
    N.T.toHomeomorph.image_interior _
  rw [← N.hImage, ←hInt] at hp0
  exact zero_from_linear_image hp0

/-- Pointwise affine formula, with the translation equal to g(0). -/
theorem affine_upright_apply (g : E3 ≃ᵃⁱ[ℝ] E3) (q : E2) (t : ℝ) :
    g (horizontal q+t • vertical)=g 0+(g.linearIsometryEquiv (horizontal q)+t • g.linearIsometryEquiv vertical) := by
  let U := g.linearIsometryEquiv
  have h := g.toAffineIsometry.map_vadd (0:E3) (horizontal q+t • vertical)
  change g ((horizontal q+t • vertical)+0)=U (horizontal q+t • vertical)+g 0 at h
  rw [add_zero,U.map_add,U.map_smul,add_comm _ (g 0)] at h
  exact h

theorem affine_upright_image (g : E3 ≃ᵃⁱ[ℝ] E3) (K : ℝ) (P : Set E2) :
    g '' UprightPrism K P =
      PlacedPrism K P (g.linearIsometryEquiv vertical) (g 0)
        (g.linearIsometryEquiv.toLinearIsometry.comp horizontal) := by
  unfold UprightPrism PlacedPrism
  rw [Set.image_image]
  apply congrArg (fun f : E2×ℝ → E3 => f '' (P ×ˢ Icc (-(K/2)) (K/2)))
  funext z
  exact affine_upright_apply g z.1 z.2

private theorem vertical_norm : ‖vertical‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  change (0:ℝ)^2+0^2+1^2=1^2
  norm_num

private theorem vertical_orthogonal (q : E2) : inner ℝ vertical (horizontal q)=0 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp only [Real.inner_apply]
  change (0:ℝ)*q 0+0*q 1+1*0=0
  norm_num

/-- Fully ambient affine-motion form, with no normalised frame required in
the caller. The notion of fit is pointwise containment in a centred cube. -/
theorem origin_affine_placement_174 {P : Set E2} {K R : ℝ}
    (hP : ∀ q∈P, ‖q‖≤(109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖≤1 → q∈P)
    (hC : Convex ℝ P) (hClosed : IsClosed P)
    (hMirror : ∀ Q : E2 ≃ₗᵢ[ℝ] E2, MirrorLowerBound (Q '' P) K)
    (hQ : ∀ Q : E2 ≃ₗᵢ[ℝ] E2, ∀ v : E2, ‖v‖=1 → PlanarQuotientAt K (Q '' P) v)
    (hKlo : 17/10≤K) (hKhi : K≤174/100) (hR : R≤K)
    (g : E3 ≃ᵃⁱ[ℝ] E3)
    (hFit : ∀ w∈P, ∀ t : ℝ, |t|≤K/2 → ∀ i : Fin 3, |g (horizontal w+t • vertical) i|≤R) :
    0∈g '' UprightPrism K P ∧
      ((R<K ∨ ∀ i, |g.linearIsometryEquiv vertical i|<1) →
        0∈interior (g '' UprightPrism K P)) := by
  let U := g.linearIsometryEquiv
  let B := U.toLinearIsometry.comp horizontal
  let a := U vertical
  have ha : ‖a‖=1 := by dsimp only [a]; rw [U.norm_map,vertical_norm]
  have hOrth (w : E2) : inner ℝ a (B w)=0 := by
    change inner ℝ (U vertical) (U (horizontal w))=0
    rw [U.inner_map_map,vertical_orthogonal]
  have hF (w : E2) (hw : w∈P) (t : ℝ) (ht : |t|≤K/2) (i : Fin 3) :
      |(g 0+B w+t • a) i|≤R := by
    have hh := hFit w hw t ht i
    rw [affine_upright_apply,←add_assoc] at hh
    exact hh
  rw [affine_upright_image]
  exact origin_orthogonal_placement_174 hP hBall hC hClosed hMirror hQ hKlo hKhi hR
    a (g 0) ha B hOrth hF

#print axioms normalize_placement
#print axioms origin_orthogonal_placement_174
#print axioms affine_upright_image
#print axioms origin_affine_placement_174

end P3Cyl8NPlacement15p

