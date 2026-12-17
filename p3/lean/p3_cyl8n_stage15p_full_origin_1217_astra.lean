import p3_cyl8n_stage15p_affine_origin_1217_astra
import p3_cyl8n_nonagon_chart_stage15n_1217_astra
import p3_cyl8n_stage15l_planar_bridge_1217_astra

/-! Arbitrary-motion centre theorem up to the complete nonagon allowance.
Planar geometric minimality is discharged by the actual all-frame IsLeast
formula via stage 15l. Existing chart, CAP, SIDE and transport files remain
unchanged. The interval 1.7 ≤ K ≤ 1.763, the unit-disc sandwich and height
exactly K are part of the statement. -/
namespace P3Cyl8NPlacementFull

open Set
open P3Cyl8NSupport15c P3Cyl8NSide15i P3Cyl8NOrigin15k P3Cyl8NPlacement15p
open P3Cyl8NMotion15c P3Cyl8NPlanar15c

theorem cap_one_chart_1763 {P : Set E2}
    (hP : ∀ q∈P, ‖q‖≤(109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖≤1 → q∈P)
    {K p x : ℝ} {e : E2} {c : E3}
    (hMirror : MirrorLowerBound P K) (hKlo : 17/10≤K) (hKhi : K≤1763/1000)
    (hp : 0≤p) (hx : x≤1) (hn : x^2+p^2=1) (he : ‖e‖=1)
    (he₁ : 0≤e 1) (heOrd : e 1≤e 0) (hxOrd : p*e 0≤x)
    (hfit : ChartFits K p x e P c) :
    inner ℝ (axis p x e) c ≤ K/2 ∧ (x<1 → inner ℝ (axis p x e) c<K/2) := by
  have hf (q : E2) (hq : q∈P) (i : Fin 3) :
      c i+(K/2)*(P3Cyl8NChart15c.axis x p e) i+(P3Cyl8NChart15c.chart x p e q) i ≤ K := by
    rw [axis_cap_eq,chart_cap_eq]
    have h := hfit q hq (K/2) (by rw [abs_of_nonneg (by linarith only [hKlo])]) i
    change |c i+chart p x e q i+(K/2)*axis p x e i|≤K at h
    linarith only [(abs_le.mp h).2]
  obtain ⟨hl,hs⟩ := P3Cyl8NNonagonCap15n.cap_in_nonagon_axis_chart
    hP hBall hMirror hKlo hKhi le_rfl hp hx hn e he he₁ heOrd hxOrd c hf
  rw [axis_cap_eq] at hl hs
  exact ⟨hl,fun hh => hs (Or.inr hh)⟩

theorem cap_two_chart_1763 {P : Set E2}
    (hP : ∀ q∈P, ‖q‖≤(109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖≤1 → q∈P)
    {K p x : ℝ} {e : E2} {c : E3}
    (hMirror : MirrorLowerBound P K) (hKlo : 17/10≤K) (hKhi : K≤1763/1000)
    (hp : 0≤p) (hx : x≤1) (hn : x^2+p^2=1) (he : ‖e‖=1)
    (he₁ : 0≤e 1) (heOrd : e 1≤e 0) (hxOrd : p*e 0≤x)
    (hfit : ChartFits K p x e P c) :
    |inner ℝ (axis p x e) c| ≤ K/2 ∧ (x<1 → |inner ℝ (axis p x e) c|<K/2) := by
  have hP' : ∀ q∈((fun q : E2 => -q) '' P), ‖q‖≤(109/100:ℝ) := by
    rintro _ ⟨q,hq,rfl⟩
    rw [norm_neg]
    exact hP q hq
  have hBall' (q : E2) (hq : ‖q‖≤1) : q∈(fun z : E2 => -z) '' P :=
    ⟨-q,hBall (-q) (by simpa only [norm_neg] using hq),neg_neg _⟩
  obtain ⟨hu,hu'⟩ := cap_one_chart_1763 hP hBall hMirror hKlo hKhi hp hx hn he he₁ heOrd hxOrd hfit
  obtain ⟨hl,hl'⟩ := cap_one_chart_1763 hP' hBall' (mirrorLowerBound_flip hMirror) hKlo hKhi hp hx hn
    he he₁ heOrd hxOrd (chartFits_neg hfit)
  rw [inner_neg_right] at hl hl'
  exact ⟨abs_le.mpr ⟨by linarith only [hl],hu⟩,
    fun hs => abs_lt.mpr ⟨by linarith only [hl' hs],hu' hs⟩⟩

theorem chart_origin_1763 {P : Set E2}
    (hP : ∀ q∈P, ‖q‖≤(109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖≤1 → q∈P)
    (hC : Convex ℝ P) (hClosed : IsClosed P)
    {K p x : ℝ} {e : E2} {c : E3}
    (hMirror : MirrorLowerBound P K) (hQ : ∀ v : E2, ‖v‖=1 → PlanarQuotientAt K P v)
    (hKlo : 17/10≤K) (hKhi : K≤1763/1000)
    (hp : 0≤p) (hx : 0<x) (hn : x^2+p^2=1) (he : ‖e‖=1)
    (he₁ : 0≤e 1) (heOrd : e 1≤e 0) (hxOrd : p*e 0≤x)
    (hfit : ChartFits K p x e P c) :
    0∈ChartPrism K p x e P c ∧ (0<p → 0∈interior (ChartPrism K p x e P c)) := by
  have hx1 : x≤1 := by
    apply (sq_le_sq₀ hx.le zero_le_one).1
    nlinarith only [hn,sq_nonneg p]
  obtain ⟨hc,hc'⟩ := cap_two_chart_1763 hP hBall hMirror hKlo hKhi hp hx1 hn he he₁ heOrd hxOrd hfit
  have hs (h : 0<p) : |inner ℝ (axis p x e) c|<K/2 := by
    apply hc'
    apply (sq_lt_sq₀ hx.le zero_le_one).1
    nlinarith only [hn,sq_pos_of_pos h]
  exact chart_origin_of_cap_bounds hP hBall hC hClosed hQ hKlo hKhi
    hp hx hn he he₁ heOrd hxOrd hfit hc hs

/-- Only weak critical-cube membership is needed to gain ambient interior
in a strictly smaller cube; translates over an open ball still fit. -/
theorem interior_of_translation_slack {P : Set E2} {K R p x : ℝ} {e : E2} {c : E3}
    (hR : R<K) (hWeak : ∀ c', ChartFits K p x e P c' → (0:E3)∈ChartPrism K p x e P c')
    (hFit : ∀ q∈P, ∀ t : ℝ, |t|≤K/2 →
      ∀ i, |(c+chart p x e q+t • axis p x e) i|≤R) :
    0∈interior (ChartPrism K p x e P c) := by
  have hb : Metric.ball (0:E3) (K-R) ⊆ ChartPrism K p x e P c := by
    intro z hz
    have hz' : ‖z‖<K-R := by simpa only [Metric.mem_ball,dist_zero_right] using hz
    have hci (i : Fin 3) : |z i|≤‖z‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i
    have hFit' : ChartFits K p x e P (c-z) := by
      intro q hq t ht i
      have h0 := hFit q hq t ht i
      change |c i+chart p x e q i+t*axis p x e i|≤R at h0
      change |c i-z i+chart p x e q i+t*axis p x e i|≤K
      rw [show c i-z i+chart p x e q i+t*axis p x e i =
        (c i+chart p x e q i+t*axis p x e i)+(-z i) by ring]
      have hh := abs_add_le (c i+chart p x e q i+t*axis p x e i) (-z i)
      rw [abs_neg] at hh
      exact hh.trans (by linarith only [h0,hci i,hz'])
    obtain ⟨q,hq,hqz⟩ := hWeak (c-z) hFit'
    refine ⟨q,hq,?_⟩
    change c-z+chartProduct p x e q=0 at hqz
    change c+chartProduct p x e q=z
    apply sub_eq_zero.mp
    calc
      _ = c-z+chartProduct p x e q := by abel
      _ = _ := hqz
  exact interior_maximal hb Metric.isOpen_ball (Metric.mem_ball_self (by linarith only [hR]))

private theorem zero_from_image {T : E3 ≃ₗᵢ[ℝ] E3} {A : Set E3} (h : (0:E3)∈T '' A) :
    0∈A := by
  obtain ⟨q,hq,hz⟩ := h
  have he : q=0 := T.injective (hz.trans (map_zero T).symm)
  simpa only [he] using hq

theorem origin_orthogonal_placement_1763 {P : Set E2} {K R : ℝ}
    (hP : ∀ q∈P, ‖q‖≤(109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖≤1 → q∈P)
    (hC : Convex ℝ P) (hClosed : IsClosed P)
    (hMirror : ∀ Q : E2 ≃ₗᵢ[ℝ] E2, MirrorLowerBound (Q '' P) K)
    (hQ : ∀ Q : E2 ≃ₗᵢ[ℝ] E2, ∀ v : E2, ‖v‖=1 → PlanarQuotientAt K (Q '' P) v)
    (hKlo : 17/10≤K) (hKhi : K≤1763/1000) (hR : R≤K)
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
  have hAt (c' : E3) (hFitK : ChartFits K N.p N.x N.e (N.Q '' P) c') :
      0∈ChartPrism K N.p N.x N.e (N.Q '' P) c' ∧
        (0<N.p → 0∈interior (ChartPrism K N.p N.x N.e (N.Q '' P) c')) :=
    chart_origin_1763 hP' hBall' hC' hClosed' (hMirror N.Q) (hQ N.Q)
      hKlo hKhi N.hp N.hx N.hunit N.he N.heNonneg N.heOrder N.hAxisOrder hFitK
  have hfitK : ChartFits K N.p N.x N.e (N.Q '' P) (N.T c) :=
    fun w hw t ht i => (N.hFit w hw t ht i).trans hR
  obtain ⟨h0,hi⟩ := hAt (N.T c) hfitK
  rw [←N.hImage] at h0
  refine ⟨zero_from_image h0,fun h => ?_⟩
  have hp0 : 0∈interior (ChartPrism K N.p N.x N.e (N.Q '' P) (N.T c)) := by
    rcases h with h | h
    · exact interior_of_translation_slack h (fun c' hf => (hAt c' hf).1) N.hFit
    · exact hi (N.hTilt h)
  have hInt : N.T '' interior (PlacedPrism K P a c B) = interior (N.T '' PlacedPrism K P a c B) :=
    N.T.toHomeomorph.image_interior _
  rw [←N.hImage,←hInt] at hp0
  exact zero_from_image hp0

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

theorem origin_affine_placement_1763 {P : Set E2} {K R : ℝ}
    (hP : ∀ q∈P, ‖q‖≤(109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖≤1 → q∈P)
    (hC : Convex ℝ P) (hClosed : IsClosed P)
    (hMirror : ∀ Q : E2 ≃ₗᵢ[ℝ] E2, MirrorLowerBound (Q '' P) K)
    (hQ : ∀ Q : E2 ≃ₗᵢ[ℝ] E2, ∀ v : E2, ‖v‖=1 → PlanarQuotientAt K (Q '' P) v)
    (hKlo : 17/10≤K) (hKhi : K≤1763/1000) (hR : R≤K)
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
  exact origin_orthogonal_placement_1763 hP hBall hC hClosed hMirror hQ hKlo hKhi hR
    a (g 0) ha B hOrth hF

/-- The genuine planar K variant. The only input concerning the planar
problem is that K is its least feasible half-side over all frames. -/
theorem origin_affine_of_least_fitsFamily {P : Set E2} {K R : ℝ}
    (hP : ∀ q∈P, ‖q‖≤(109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖≤1 → q∈P)
    (hC : Convex ℝ P) (hClosed : IsClosed P)
    (hK : IsLeast {k | Cyl8Planar.FitsFamily (fun f : Cyl8Planar.frames =>
      Cyl8Planar.imageBase (P3Cyl8NPlanar15l.encode '' P) f.val) k} K)
    (hKlo : 17/10≤K) (hKhi : K≤1763/1000) (hR : R≤K)
    (g : E3 ≃ᵃⁱ[ℝ] E3)
    (hFit : ∀ w∈P, ∀ t : ℝ, |t|≤K/2 → ∀ i : Fin 3, |g (horizontal w+t • vertical) i|≤R) :
    0∈g '' UprightPrism K P ∧
      ((R<K ∨ ∀ i, |g.linearIsometryEquiv vertical i|<1) →
        0∈interior (g '' UprightPrism K P)) := by
  have h := P3Cyl8NPlanar15l.all_frames_of_least_fitsFamily hP hBall hK
  exact origin_affine_placement_1763 hP hBall hC hClosed (fun Q => (h Q).1)
    (fun Q => (h Q).2) hKlo hKhi hR g hFit

#print axioms cap_two_chart_1763
#print axioms chart_origin_1763
#print axioms interior_of_translation_slack
#print axioms origin_orthogonal_placement_1763
#print axioms origin_affine_placement_1763
#print axioms origin_affine_of_least_fitsFamily

end P3Cyl8NPlacementFull

