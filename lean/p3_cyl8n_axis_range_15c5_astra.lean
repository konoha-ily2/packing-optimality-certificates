import p3_cyl8n_chart_15c4_astra

/-! Range and reconstruction of the normalized axis chart, shared by CAP
and SIDE. The inverse here is the explicit transpose action on the
axis-perpendicular plane. -/

open Set
open P3Cyl8NSupport15c P3Cyl8NPlanar15c P3Cyl8NChart15c

namespace P3Cyl8NRange15c

noncomputable def chartBack (x p : ℝ) (e : E2) (u : E3) : E2 :=
  let d := e 0*u 1+e 1*u 2
  !₂[-p*u 0*e 0+u 1-(1-x)*e 0*d, -p*u 0*e 1+u 2-(1-x)*e 1*d]

theorem chart_apply_back {x p : ℝ} (hxp : x^2+p^2=1) {e : E2}
    (he : ‖e‖=1) {u : E3} (hu : inner ℝ (axis x p e) u=0) :
    chart x p e (chartBack x p e u)=u := by
  let d := e 0*u 1+e 1*u 2
  let w := chartBack x p e u
  have hE := unit_coord_sum he
  have hperp : x*u 0+p*d=0 := by
    simp only [PiLp.inner_apply,Fin.sum_univ_three,Real.inner_apply] at hu
    change x*u 0+(p*e 0)*u 1+(p*e 1)*u 2=0 at hu
    dsimp [d]
    linear_combination hu
  have hw0 : w 0=-p*u 0*e 0+u 1-(1-x)*e 0*d := rfl
  have hw1 : w 1=-p*u 0*e 1+u 2-(1-x)*e 1*d := rfl
  have hd : inner ℝ e w = -p*u 0+x*d := by
    rw [dot_two,hw0,hw1]
    have hd0 : d=e 0*u 1+e 1*u 2 := rfl
    linear_combination (-p*u 0-(1-x)*d)*hE-hd0
  change chart x p e w=u
  ext i
  fin_cases i
  · change inner ℝ (p • (-e)) w=u 0
    rw [inner_front,hd]
    linear_combination u 0*hxp-x*hperp
  · change inner ℝ (transverseRow x e 0) w=u 1
    rw [inner_transverse,hw0,hd]
    linear_combination (-p*e 0)*hperp+(e 0*d)*hxp
  · change inner ℝ (transverseRow x e 1) w=u 2
    rw [inner_transverse,hw1,hd]
    linear_combination (-p*e 1)*hperp+(e 1*d)*hxp

theorem chart_range_eq {x p : ℝ} (hxp : x^2+p^2=1) {e : E2} (he : ‖e‖=1) :
    Set.range (chart x p e) = {u | inner ℝ (axis x p e) u=0} := by
  ext u
  constructor
  · rintro ⟨w,rfl⟩
    exact chart_perpendicular he w
  · intro hu
    exact ⟨chartBack x p e u,chart_apply_back hxp he hu⟩

theorem chart_norm_eq {x p : ℝ} (hxp : x^2+p^2=1) {e : E2} (he : ‖e‖=1)
    (w : E2) : ‖chart x p e w‖=‖w‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (chart_norm_sq hxp he w)

theorem chart_recovers_perpendicular_base {x p : ℝ} (hxp : x^2+p^2=1)
    {e : E2} (he : ‖e‖=1) {S : Set E3} {B : ℝ}
    (hS : ∀u∈S, inner ℝ (axis x p e) u=0)
    (hB : ∀u∈S, ‖u‖ ≤ B)
    (hBall : ∀ u : E3, inner ℝ (axis x p e) u=0 → ‖u‖ ≤ 1 → u∈S) :
    let P := chart x p e ⁻¹' S
    (chart x p e '' P = S) ∧
      (∀ w∈P, ‖w‖ ≤ B) ∧ (∀ w : E2, ‖w‖ ≤ 1 → w∈P) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨w,hw,rfl⟩
      exact hw
    · intro u hu
      have hEq := chart_apply_back hxp he (hS u hu)
      exact ⟨chartBack x p e u, by change chart x p e _ ∈ S; rwa [hEq],hEq⟩
  · intro w hw
    rw [←chart_norm_eq hxp he w]
    exact hB _ hw
  · intro w hw
    apply hBall
    · exact chart_perpendicular he w
    · rwa [chart_norm_eq hxp he w]

/-- Direct cap bound for an installed base in the sorted-axis plane.
The remaining planar minimality condition is on the pulled-back base. -/
theorem cap_for_perpendicular_base {S : Set E3} {K R x p : ℝ}
    (hKlo : 17/10 ≤ K) (hKhi : K ≤ 174/100) (hR : R ≤ K)
    (hp : 0 ≤ p) (hx : x ≤ 1) (hxp : x^2+p^2=1)
    (e : E2) (he : ‖e‖=1) (he1 : 0 ≤ e 1) (he10 : e 1 ≤ e 0)
    (hx0 : p*e 0 ≤ x) (c : E3)
    (hS : ∀u∈S, inner ℝ (axis x p e) u=0)
    (hB : ∀u∈S, ‖u‖ ≤ (109/100:ℝ))
    (hBall : ∀ u : E3, inner ℝ (axis x p e) u=0 → ‖u‖ ≤ 1 → u∈S)
    (hK : MirrorLowerBound (chart x p e ⁻¹' S) K)
    (hFit : ∀ u∈S, ∀ i : Fin 3, c i+(K/2)*(axis x p e) i+u i ≤ R) :
    inner ℝ (axis x p e) c ≤ K/2 ∧
      ((R<K ∨ x<1) → inner ℝ (axis x p e) c<K/2) := by
  obtain ⟨_,hP,hPBall⟩ := chart_recovers_perpendicular_base hxp he hS hB hBall
  refine cap_in_axis_chart hP hPBall hK hKlo hKhi hR hp hx hxp e he he1 he10 hx0 c ?_
  intro w hw i
  exact hFit _ hw i

#print axioms chart_apply_back
#print axioms chart_range_eq
#print axioms chart_recovers_perpendicular_base
#print axioms cap_for_perpendicular_base

end P3Cyl8NRange15c

