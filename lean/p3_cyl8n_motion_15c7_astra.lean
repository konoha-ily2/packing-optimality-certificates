import p3_cyl8n_axis_range_15c5_astra
import p3_cyl8n_signedperm_15c6_astra

/-! CAP transport from an actual affine isometry of the standard upright
prism. The only planar minimality premise is a lower bound for mirror pairs
in every orthogonal image of the base. -/

open Set P3Cyl8NSupport15c P3Cyl8NPlanar15c P3Cyl8NChart15c
open P3Cyl8NRange15c P3Cyl8NNormalize15c

namespace P3Cyl8NMotion15c

lemma chartBack_apply' (x p : ℝ) (e : E2) (u : E3) (i : Fin 2) :
    chartBack x p e u i =
      -p*u 0*e i+u i.succ-(1-x)*e i*(e 0*u 1+e 1*u 2) := by
  fin_cases i <;> rfl

noncomputable def chartBackLinear (x p : ℝ) (e : E2) : E3 →ₗ[ℝ] E2 where
  toFun := chartBack x p e
  map_add' := by
    intro u v
    ext i
    simp only [chartBack_apply',PiLp.add_apply] <;> ring
  map_smul' := by
    intro t u
    ext i
    simp only [chartBack_apply',PiLp.smul_apply,RingHom.id_apply,smul_eq_mul] <;> ring

/-- Put any orthogonal chart for the axis plane into the fixed explicit
chart. This is a Euclidean isometry on the base coordinates. -/
noncomputable def baseChange {x p : ℝ} (hxp : x^2+p^2=1)
    {e : E2} (he : ‖e‖=1) (B : E2 →ₗᵢ[ℝ] E3)
    (hOrth : ∀ w, inner ℝ (axis x p e) (B w)=0) : E2 →ₗᵢ[ℝ] E2 where
  toLinearMap := (chartBackLinear x p e).comp B.toLinearMap
  norm_map' w := by
    change ‖chartBack x p e (B w)‖=‖w‖
    rw [←chart_norm_eq hxp he (chartBack x p e (B w)),chart_apply_back hxp he (hOrth w),B.norm_map]

noncomputable def baseChangeEquiv {x p : ℝ} (hxp : x^2+p^2=1)
    {e : E2} (he : ‖e‖=1) (B : E2 →ₗᵢ[ℝ] E3)
    (hOrth : ∀ w, inner ℝ (axis x p e) (B w)=0) : E2 ≃ₗᵢ[ℝ] E2 :=
  let Q := baseChange hxp he B hOrth
  LinearIsometryEquiv.ofSurjective Q
    (LinearMap.surjective_of_injective (f := Q.toLinearMap) Q.injective)

theorem chart_baseChangeEquiv {x p : ℝ} (hxp : x^2+p^2=1)
    {e : E2} (he : ‖e‖=1) (B : E2 →ₗᵢ[ℝ] E3)
    (hOrth : ∀ w, inner ℝ (axis x p e) (B w)=0) (w : E2) :
    chart x p e (baseChangeEquiv hxp he B hOrth w)=B w :=
  chart_apply_back hxp he (hOrth w)

/-- One cap bound for arbitrary orthogonal installation of the base and
axis in a cube. The scalar x<1 strict alternative is available if no
original axis coordinate has absolute value one. -/
theorem cap_of_orthogonal_placement {P : Set E2} {K R : ℝ}
    (hP : ∀ q∈P, ‖q‖ ≤ (109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖ ≤ 1 → q∈P)
    (hK : ∀ Q : E2 ≃ₗᵢ[ℝ] E2, MirrorLowerBound (Q '' P) K)
    (hKlo : 17/10 ≤ K) (hKhi : K ≤ 174/100) (hR : R≤K)
    (a c : E3) (ha : ‖a‖=1) (B : E2 →ₗᵢ[ℝ] E3)
    (hOrth : ∀ w, inner ℝ a (B w)=0)
    (hFit : ∀ w∈P, ∀ t : ℝ, |t| ≤ K/2 → ∀ i : Fin 3, |(c+B w+t•a) i| ≤ R) :
    inner ℝ a c ≤ K/2 ∧
      ((R<K ∨ (∀i, |a i|<1)) → inner ℝ a c<K/2) := by
  obtain ⟨T,hCube,hPos,hAnti,hStrict⟩ := exists_sorted_cube_isometry a
  have ha' : ‖T a‖=1 := by rwa [T.norm_map]
  obtain ⟨x,p,e,hAxis,hxEq,hp,hx,hxp,he,he1,he10,hx0⟩ :=
    sorted_axis_parameters (T a) ha' hPos hAnti
  let B' := T.toLinearIsometry.comp B
  have hOrth' (w : E2) : inner ℝ (axis x p e) (B' w)=0 := by
    change inner ℝ (axis x p e) (T (B w))=0
    rw [←hAxis,T.inner_map_map]
    exact hOrth w
  let Q := baseChangeEquiv hxp he B' hOrth'
  have hPB : ∀ w∈Q '' P, ‖w‖ ≤ (109/100:ℝ) := by
    rintro _ ⟨w,hw,rfl⟩
    rw [Q.norm_map]
    exact hP w hw
  have hBallB : ∀ w : E2, ‖w‖≤1 → w∈Q '' P := by
    intro w hw
    refine ⟨Q.symm w,hBall _ ?_,Q.apply_symm_apply w⟩
    rwa [Q.symm.norm_map]
  have hNewFit : ∀ u∈Q '' P, ∀ i : Fin 3,
      T c i+(K/2)*(axis x p e) i+(chart x p e u) i ≤ R := by
    rintro _ ⟨w,hw,rfl⟩ i
    have hT : ∀ j : Fin 3, |T (c+B w+(K/2)•a) j| ≤ R :=
      (hCube _ R).mpr (hFit w hw (K/2) (by rw [abs_of_nonneg (by linarith)]))
    have hEq : T (c+B w+(K/2)•a)=T c+(K/2)•axis x p e+chart x p e (Q w) := by
      rw [map_add,map_add,map_smul,hAxis]
      have hQ := chart_baseChangeEquiv hxp he B' hOrth' w
      change chart x p e (Q w)=T (B w) at hQ
      rw [hQ]
      abel
    have hHi := (abs_le.mp (hT i)).2
    rw [hEq] at hHi
    exact hHi
  have hChart := cap_in_axis_chart hPB hBallB (hK Q) hKlo hKhi hR hp hx hxp
    e he he1 he10 hx0 (T c) hNewFit
  rw [←hAxis,T.inner_map_map] at hChart
  exact ⟨hChart.1,fun h => hChart.2 (h.imp id (by rw [hxEq]; exact hStrict))⟩

theorem caps_of_orthogonal_placement {P : Set E2} {K R : ℝ}
    (hP : ∀ q∈P, ‖q‖ ≤ (109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖ ≤ 1 → q∈P)
    (hK : ∀ Q : E2 ≃ₗᵢ[ℝ] E2, MirrorLowerBound (Q '' P) K)
    (hKlo : 17/10 ≤ K) (hKhi : K ≤ 174/100) (hR : R≤K)
    (a c : E3) (ha : ‖a‖=1) (B : E2 →ₗᵢ[ℝ] E3)
    (hOrth : ∀ w, inner ℝ a (B w)=0)
    (hFit : ∀ w∈P, ∀ t : ℝ, |t| ≤ K/2 → ∀ i : Fin 3, |(c+B w+t•a) i| ≤ R) :
    |inner ℝ a c| ≤ K/2 ∧
      ((R<K ∨ (∀i, |a i|<1)) → |inner ℝ a c|<K/2) := by
  have hi := cap_of_orthogonal_placement hP hBall hK hKlo hKhi hR a c ha B hOrth hFit
  have hO (w : E2) : inner ℝ (-a) (B w)=0 := by rw [inner_neg_left,hOrth,neg_zero]
  have hF (w : E2) (hw : w∈P) (t : ℝ) (ht : |t|≤K/2) (i : Fin 3) :
      |(c+B w+t•(-a)) i|≤R := by
    simpa only [smul_neg,neg_smul] using hFit w hw (-t) (by rwa [abs_neg]) i
  have hlo := cap_of_orthogonal_placement hP hBall hK hKlo hKhi hR (-a) c
    (by rwa [norm_neg]) B hO hF
  rw [inner_neg_left] at hlo
  constructor
  · exact abs_le.mpr ⟨by linarith only [hlo.1],hi.1⟩
  · intro h
    have h' : R<K ∨ ∀i : Fin 3, |(-a) i|<1 := by simpa only [PiLp.neg_apply,abs_neg] using h
    exact abs_lt.mpr ⟨by linarith only [hlo.2 h'],hi.2 h⟩

noncomputable def vertical : E3 := !₂[0,0,1]

noncomputable def horizontal : E2 →ₗᵢ[ℝ] E3 where
  toLinearMap :=
    { toFun := fun q => !₂[q 0,q 1,0]
      map_add' := by intro u v; ext i; fin_cases i <;> simp
      map_smul' := by intro t u; ext i; fin_cases i <;> simp }
  norm_map' w := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,Fin.sum_univ_two]
    change (w 0)^2+(w 1)^2+(0:ℝ)^2=(w 0)^2+(w 1)^2
    norm_num

/-- The two cap inequalities for an arbitrary affine isometry, given
pointwise containment of the moved standard upright prism in the cube. -/
theorem affine_motion_caps {P : Set E2} {K R : ℝ}
    (hP : ∀ q∈P, ‖q‖ ≤ (109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖ ≤ 1 → q∈P)
    (hK : ∀ Q : E2 ≃ₗᵢ[ℝ] E2, MirrorLowerBound (Q '' P) K)
    (hKlo : 17/10 ≤ K) (hKhi : K ≤ 174/100) (hR : R≤K)
    (g : E3 ≃ᵃⁱ[ℝ] E3)
    (hFit : ∀ w∈P, ∀ t : ℝ, |t|≤K/2 → ∀ i : Fin 3, |g (horizontal w+t•vertical) i|≤R) :
    let a := g.linearIsometryEquiv vertical
    |inner ℝ a (g 0)| ≤ K/2 ∧
      ((R<K ∨ (∀i, |a i|<1)) → |inner ℝ a (g 0)|<K/2) := by
  let U := g.linearIsometryEquiv
  let a := U vertical
  let B := U.toLinearIsometry.comp horizontal
  have hAxis : ‖a‖=1 := by
    change ‖U vertical‖=1
    rw [U.norm_map]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    change (0:ℝ)^2+0^2+1^2=1^2
    norm_num
  have hOrth (w : E2) : inner ℝ a (B w)=0 := by
    change inner ℝ (U vertical) (U (horizontal w))=0
    rw [U.inner_map_map,PiLp.inner_apply,Fin.sum_univ_three]
    simp only [Real.inner_apply]
    change (0:ℝ)*w 0+0*w 1+1*0=0
    norm_num
  apply caps_of_orthogonal_placement hP hBall hK hKlo hKhi hR a (g 0) hAxis B hOrth
  intro w hw t ht i
  have hMove := g.toAffineIsometry.map_vadd (0:E3) (horizontal w+t•vertical)
  change g ((horizontal w+t•vertical)+0)=U (horizontal w+t•vertical)+g 0 at hMove
  rw [add_zero] at hMove
  have hh : g (horizontal w+t•vertical)=g 0+B w+t•a := calc
    _ = U (horizontal w+t•vertical)+g 0 := hMove
    _ = U (horizontal w)+t•U vertical+g 0 := by rw [U.map_add,U.map_smul]
    _ = _ := by change U (horizontal w)+t•U vertical+g 0=g 0+U (horizontal w)+t•U vertical; abel
  simpa only [hh] using hFit w hw t ht i

#print axioms chart_baseChangeEquiv
#print axioms cap_of_orthogonal_placement
#print axioms caps_of_orthogonal_placement
#print axioms affine_motion_caps

end P3Cyl8NMotion15c

