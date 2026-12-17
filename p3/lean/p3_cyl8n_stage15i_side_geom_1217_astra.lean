import p3_cyl8n_support_15c2_astra
import p3_cyl8n_stage15f_side_wall_1217_astra

/-! CYL8N 15i: geometric SIDE bridge for the explicit chart J.
The base is arbitrary between the unit disc and radius 1.09; no symmetry.
The planar two-copy quotient is handled separately from the placement walls. -/
namespace P3Cyl8NSide15i

open P3Cyl8NSupport15c PackLean.TS1.WkSide
open scoped InnerProductSpace

abbrev E3 := EuclideanSpace ℝ (Fin 3)

noncomputable def axis (p x : ℝ) (e : E2) : E3 :=
  WithLp.toLp 2 ![x,p*e 0,p*e 1]

noncomputable def row (p x : ℝ) (e : E2) (i : Fin 3) : E2 :=
  ![p • (-e),transverseRow x e 0,transverseRow x e 1] i

/-- The map J in row form, with first row -pe and lower block
I-(1-x)eeᵀ. -/
noncomputable def chart (p x : ℝ) (e q : E2) : E3 :=
  WithLp.toLp 2 (fun i => inner ℝ (row p x e i) q)

theorem chart_apply (p x : ℝ) (e q : E2) (i : Fin 3) :
    chart p x e q i = inner ℝ (row p x e i) q := rfl

noncomputable def chartLinear (p x : ℝ) (e : E2) : E2 →ₗ[ℝ] E3 where
  toFun := chart p x e
  map_add' := by
    intro a b
    ext i
    change inner ℝ (row p x e i) (a+b) =
      inner ℝ (row p x e i) a+inner ℝ (row p x e i) b
    exact inner_add_right _ _ _
  map_smul' := by
    intro r q
    ext i
    change inner ℝ (row p x e i) (r • q) = r*inner ℝ (row p x e i) q
    rw [real_inner_smul_right]

private theorem inner_two (a b : E2) : inner ℝ a b=a 0*b 0+a 1*b 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two,mul_comm]

private theorem inner_three (a b : E3) : inner ℝ a b=a 0*b 0+a 1*b 1+a 2*b 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three,mul_comm,add_assoc]

private theorem unit_entries (v : E2) (hv : ‖v‖=1) : (v 0)^2+(v 1)^2=1 := by
  have hs := EuclideanSpace.real_norm_sq_eq v
  rw [Fin.sum_univ_two,hv,one_pow] at hs
  exact hs.symm

theorem coord_norm (i : Fin 2) : ‖coord i‖=1 :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one i

theorem axis_entries (p x : ℝ) (e : E2) :
    axis p x e 0=x ∧ axis p x e 1=p*e 0 ∧ axis p x e 2=p*e 1 :=
  ⟨rfl,rfl,rfl⟩

theorem chart_entries (p x : ℝ) (e q : E2) :
    chart p x e q 0= -p*inner ℝ e q ∧
      chart p x e q 1=q 0-(1-x)*inner ℝ e q*e 0 ∧
      chart p x e q 2=q 1-(1-x)*inner ℝ e q*e 1 := by
  have h (i : Fin 2) : inner ℝ (transverseRow x e i) q =
      q i-(1-x)*inner ℝ e q*e i := by
    unfold transverseRow coord
    rw [inner_sub_left,EuclideanSpace.basisFun_inner,real_inner_smul_left]
    ring
  refine ⟨?_,h 0,h 1⟩
  change inner ℝ (p • (-e)) q = _
  rw [real_inner_smul_left,inner_neg_left]
  ring

theorem axis_unit {p x : ℝ} (e : E2) (he : ‖e‖=1) (hunit : x^2+p^2=1) :
    ‖axis p x e‖=1 := by
  have hE : (e 0)^2+(e 1)^2=1 := unit_entries e he
  have hn : ‖axis p x e‖^2=1 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,(axis_entries p x e).1,
      (axis_entries p x e).2.1,(axis_entries p x e).2.2]
    linear_combination hunit+p^2*hE
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa only [one_pow] using hn)

theorem chart_orthogonal (p x : ℝ) (e q : E2) (he : ‖e‖=1) :
    inner ℝ (axis p x e) (chart p x e q)=0 := by
  have he2 : (e 0)^2+(e 1)^2=1 := unit_entries e he
  let d := inner ℝ e q
  have hdot : d = e 0*q 0+e 1*q 1 := inner_two _ _
  rw [inner_three,(axis_entries p x e).1,(axis_entries p x e).2.1,(axis_entries p x e).2.2,
    (chart_entries p x e q).1,(chart_entries p x e q).2.1,(chart_entries p x e q).2.2]
  change x*(-p*d)+(p*e 0)*(q 0-(1-x)*d*e 0)+(p*e 1)*(q 1-(1-x)*d*e 1)=0
  linear_combination -p*hdot-p*(1-x)*d*he2

theorem chart_norm (p x : ℝ) (e q : E2) (he : ‖e‖=1) (hunit : x^2+p^2=1) :
    ‖chart p x e q‖=‖q‖ := by
  have he2 : (e 0)^2+(e 1)^2=1 := unit_entries e he
  let d := inner ℝ e q
  have hdot : d=e 0*q 0+e 1*q 1 := inner_two _ _
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,Fin.sum_univ_two,
    (chart_entries p x e q).1,(chart_entries p x e q).2.1,(chart_entries p x e q).2.2]
  change (-p*d)^2+(q 0-(1-x)*d*e 0)^2+(q 1-(1-x)*d*e 1)^2=(q 0)^2+(q 1)^2
  linear_combination d^2*hunit+(1-x)^2*d^2*he2+2*(1-x)*d*hdot

/-- In the tilted case the chart is still isometric at both endpoints
of its algebraic parameters. -/
noncomputable def chartIsometry (p x : ℝ) (e : E2) (he : ‖e‖=1) (hunit : x^2+p^2=1) :
    E2 →ₗᵢ[ℝ] E3 where
  toLinearMap := chartLinear p x e
  norm_map' := fun q => chart_norm p x e q he hunit

theorem transverse_row_norm_sq (p x : ℝ) (e : E2) (he : ‖e‖=1) (hunit : x^2+p^2=1)
    (i : Fin 2) : ‖transverseRow x e i‖^2=1-(p*e i)^2 := by
  unfold transverseRow
  rw [norm_sub_sq_real,coord_norm,norm_smul,he,mul_one,Real.norm_eq_abs,sq_abs,
    real_inner_smul_right]
  have hil : inner ℝ (coord i) e = e i := by unfold coord; rw [EuclideanSpace.basisFun_inner]
  rw [hil]
  linear_combination (e i)^2*hunit

theorem row_norm (p x : ℝ) (e : E2) (he : ‖e‖=1) (hunit : x^2+p^2=1) (i : Fin 3) :
    ‖row p x e i‖=Real.sqrt (1-(axis p x e i)^2) := by
  have hn : ‖row p x e i‖^2=1-(axis p x e i)^2 := by
    fin_cases i
    · change ‖p • (-e)‖^2=1-x^2
      rw [norm_smul, norm_neg,he,mul_one,Real.norm_eq_abs,sq_abs]
      linarith only [hunit]
    · exact transverse_row_norm_sq p x e he hunit 0
    · exact transverse_row_norm_sq p x e he hunit 1
  rw [←hn,Real.sqrt_sq (norm_nonneg _)]

theorem abs_signChoice (b : ℝ) : |signChoice b|=1 := by
  unfold signChoice
  split <;> norm_num

theorem chosenWall_eq_support (P : Set E2) (i : Fin 2) (b : ℝ) :
    chosenWall (support P (coord i)) (support P (-coord i)) b =
      support P ((-signChoice b) • coord i) := by
  unfold chosenWall signChoice
  split <;> simp

/-- The geometric wall Lipschitz inequality for either sign, with the exact
displacement length (1-x)eᵢ. -/
theorem transverse_signed_support_lower {P : Set E2} (hne : P.Nonempty)
    (hP : ∀ q∈P, ‖q‖ ≤ (109/100:ℝ)) {x : ℝ} (hx : x≤1)
    {e : E2} (he : ‖e‖=1) (i : Fin 2) (hei : 0 ≤ e i) (b : ℝ) :
    chosenWall (support P (coord i)) (support P (-coord i)) b-(109/100)*(1-x)*e i ≤
      support P ((-signChoice b) • transverseRow x e i) := by
  rw [chosenWall_eq_support]
  have h := support_le_add_dist hne hP ((-signChoice b) • coord i)
    ((-signChoice b) • transverseRow x e i)
  have hn : ‖(-signChoice b) • coord i-(-signChoice b) • transverseRow x e i‖=(1-x)*e i := by
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_neg,abs_signChoice,one_mul]
    unfold transverseRow
    rw [sub_sub_cancel,norm_smul,he,mul_one,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hx) hei)]
  rw [hn] at h
  nlinarith only [h]

theorem signed_row_disc_lower {P : Set E2} (hP : ∀ q∈P, ‖q‖ ≤ (109/100:ℝ))
    (hBall : ∀ q : E2, ‖q‖ ≤ 1 → q∈P)
    {p x : ℝ} {e : E2} (he : ‖e‖=1) (hunit : x^2+p^2=1) (i : Fin 3)
    {σ : ℝ} (hs : |σ|=1) :
    Real.sqrt (1-(axis p x e i)^2) ≤ support P (σ • row p x e i) := by
  have h := norm_le_support_unit_ball hP hBall (σ • row p x e i)
  rw [norm_smul,Real.norm_eq_abs,hs,one_mul,row_norm p x e he hunit i] at h
  exact h

/-- Membership of the oriented chart product in the cube of half-side K.
This does not presuppose any support-function condition. -/
def ChartFits (K p x : ℝ) (e : E2) (P : Set E2) (c : E3) : Prop :=
  ∀ q ∈ P, ∀ t : ℝ, |t| ≤ K/2 →
    ∀ i, |(c+chart p x e q+t • axis p x e) i| ≤ K

/-- Vary the base point over P and choose the axial endpoint facing this
wall; containment in the cube gives the true signed support inequality. -/
theorem support_from_chart_wall {P : Set E2} (hne : P.Nonempty)
    {K p x : ℝ} {e : E2} {c : E3} (hK : 0 ≤ K) (hfit : ChartFits K p x e P c)
    (i : Fin 3) {σ : ℝ} (hs : |σ|=1) :
    σ*c i+(K/2)*axis p x e i+support P (σ • row p x e i) ≤ K := by
  rw [add_comm (σ*c i+(K/2)*axis p x e i), ← le_sub_iff_add_le]
  apply support_le hne
  intro q hq
  let t : ℝ := σ*(K/2)
  have ht : |t| ≤ K/2 := by dsimp only [t]; rw [abs_mul,hs,abs_of_nonneg (by positivity),one_mul]
  have hwall := hfit q hq t ht i
  change |c i+chart p x e q i+t*axis p x e i| ≤ K at hwall
  have hh := le_abs_self (σ*(c i+chart p x e q i+t*axis p x e i))
  rw [abs_mul,hs,one_mul] at hh
  have hs2 : σ^2=1 := by rw [←sq_abs,hs,one_pow]
  rw [chart_apply] at hh hwall
  rw [real_inner_smul_left]
  dsimp only [t] at hh
  have hmul := congrArg (fun v : ℝ => v*(K/2)*axis p x e i) hs2
  nlinarith only [hh,hwall,hmul]

noncomputable def signedWallSupport (P : Set E2) (p x : ℝ) (e v : E2) (i : Fin 3) : ℝ :=
  support P ((-signChoice (chart p x e v i)) • row p x e i)

private theorem abs_mul_negative_sign (u : ℝ) : |u| *(-signChoice u) = -u := by
  unfold signChoice
  by_cases h : u<0
  · simp [h,abs_of_neg h]
  · simp [h,abs_of_nonneg (le_of_not_gt h)]

/-- Projection of the centre along -Jv bounded by the exact three-wall sum. -/
theorem chart_wall_projection_upper {P : Set E2} (hne : P.Nonempty)
    {K p x : ℝ} {e : E2} {c : E3} (hK : 0 ≤ K) (hfit : ChartFits K p x e P c)
    (v : E2) :
    -inner ℝ (chart p x e v) c ≤
      wallSum K x (p*e 0) (p*e 1) |chart p x e v 0| |chart p x e v 1| |chart p x e v 2|
        (signedWallSupport P p x e v 0) (signedWallSupport P p x e v 1) (signedWallSupport P p x e v 2) := by
  let w := chart p x e v
  have hh (i : Fin 3) : -(w i)*c i ≤
      |w i| *(K*(1-axis p x e i/2)-signedWallSupport P p x e v i) := by
    let s := -signChoice (w i)
    have hs : |s|=1 := by simp only [s,abs_neg,abs_signChoice]
    have hw := support_from_chart_wall hne hK hfit i hs
    change s*c i+(K/2)*axis p x e i+signedWallSupport P p x e v i ≤ K at hw
    have h : s*c i ≤ K*(1-axis p x e i/2)-signedWallSupport P p x e v i := by
      linarith only [hw]
    have hm := mul_le_mul_of_nonneg_left h (abs_nonneg (w i))
    rw [←mul_assoc,show |w i| *s= -(w i) from abs_mul_negative_sign _] at hm
    exact hm
  rw [inner_three]
  change -(w 0*c 0+w 1*c 1+w 2*c 2) ≤ _
  have h₁ := hh 0
  have h₂ := hh 1
  have h₃ := hh 2
  rw [(axis_entries p x e).1] at h₁
  rw [(axis_entries p x e).2.1] at h₂
  rw [(axis_entries p x e).2.2] at h₃
  unfold wallSum
  change -(w 0*c 0+w 1*c 1+w 2*c 2) ≤ |w 0| *(K*(1-x/2)-_) + |w 1| *(K*(1-(p*e 0)/2)-_) + |w 2| *(K*(1-(p*e 1)/2)-_)
  nlinarith only [h₁,h₂,h₃]

/-- Planar quotient in one arbitrary unit direction, supplied by the
two-copy planar parameter. -/
def PlanarQuotientAt (K : ℝ) (P : Set E2) (v : E2) : Prop :=
  (K-chosenWall (support P (coord 0)) (support P (-coord 0)) (v 0))*|v 0|+
  (K-chosenWall (support P (coord 1)) (support P (-coord 1)) (v 1))*|v 1| ≤ support P v

private theorem support_unit_interval {P : Set E2} (hne : P.Nonempty)
    (hP : ∀ q∈P, ‖q‖ ≤ (109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖ ≤ 1 → q∈P)
    {u : E2} (hu : ‖u‖=1) : 1 ≤ support P u ∧ support P u ≤ 109/100 := by
  exact ⟨by simpa only [hu] using norm_le_support_unit_ball hP hBall u,by
    simpa only [hu,one_mul] using support_le_radius hne hP u⟩

/-- At positive tilt, genuine containment of the chart product yields the
strict SIDE inequality for every unit direction with nonnegative e⋅v.
The chart and the one-direction planar quotient are explicit hypotheses. -/
theorem tilted_chart_side_nonnegative
    {P : Set E2} (hP : ∀ q∈P, ‖q‖ ≤ (109/100:ℝ))
    (hBall : ∀ q : E2, ‖q‖ ≤ 1 → q∈P)
    {K p x : ℝ} {e v : E2} {c : E3}
    (hKlo : 17/10 ≤ K) (hKhi : K ≤ 1763/1000)
    (hp : 0<p) (hx : 0<x) (hunit : x^2+p^2=1)
    (he : ‖e‖=1) (he₂ : 0 ≤ e 1) (hee : e 1 ≤ e 0) (hxe : p*e 0 ≤ x)
    (hv : ‖v‖=1) (hd : 0 ≤ inner ℝ e v)
    (hfit : ChartFits K p x e P c) (hq : PlanarQuotientAt K P v) :
    -inner ℝ (chart p x e v) c < support P v := by
  have hne : P.Nonempty := ⟨0,hBall 0 (by simp)⟩
  have hK0 : 0 ≤ K := by linarith only [hKlo]
  have hx1 : x ≤ 1 := by
    apply (sq_le_sq₀ hx.le zero_le_one).1
    nlinarith only [hunit,sq_nonneg p]
  have he0 := he₂.trans hee
  have heSq : (e 0)^2+(e 1)^2=1 := unit_entries e he
  have hvSq : (v 0)^2+(v 1)^2=1 := unit_entries v hv
  let d := inner ℝ e v
  let b₁ := chart p x e v 1
  let b₂ := chart p x e v 2
  let H (i : Fin 3) := signedWallSupport P p x e v i
  have hD (i : Fin 3) : Real.sqrt (1-(axis p x e i)^2) ≤ H i := by
    apply signed_row_disc_lower hP hBall he hunit i
    rw [abs_neg,abs_signChoice]
  have hw₂ : chosenWall (support P (coord 0)) (support P (-coord 0)) b₁-(109/100)*(1-x)*e 0 ≤ H 1 :=
    transverse_signed_support_lower hne hP hx1 he 0 he0 _
  have hw₃ : chosenWall (support P (coord 1)) (support P (-coord 1)) b₂-(109/100)*(1-x)*e 1 ≤ H 2 :=
    transverse_signed_support_lower hne hP hx1 he 1 he₂ _
  have hW₁p := support_unit_interval hne hP hBall (coord_norm 0)
  have hW₁m := support_unit_interval hne hP hBall (by rw [norm_neg,coord_norm] : ‖-coord (0:Fin 2)‖=1)
  have hW₂p := support_unit_interval hne hP hBall (coord_norm 1)
  have hW₂m := support_unit_interval hne hP hBall (by rw [norm_neg,coord_norm] : ‖-coord (1:Fin 2)‖=1)
  have hFirst : |chart p x e v 0|=p*d := by
    rw [(chart_entries p x e v).1]
    change |(-p)*d|=p*d
    rw [abs_mul,abs_neg,abs_of_nonneg hp.le,abs_of_nonneg hd]
  have hupper := chart_wall_projection_upper hne hK0 hfit v
  rw [hFirst] at hupper
  apply hupper.trans_lt
  exact nonagon_side_wall_strict hKlo hKhi hp hx hunit rfl he₂ hee heSq hxe hvSq
    (inner_two e v) hd (chart_entries p x e v).2.1 (chart_entries p x e v).2.2
    (hD 0) (hD 1) (hD 2) (support_unit_interval hne hP hBall hv).1
    hW₁p hW₁m hW₂p hW₂m hw₂ hw₃ hq

theorem chart_neg (p x : ℝ) (e v : E2) : chart p x e (-v) = -chart p x e v :=
  map_neg (chartLinear p x e) v

theorem support_neg_image (P : Set E2) (w : E2) :
    support ((fun q : E2 => -q) '' P) w = support P (-w) := by
  unfold support
  rw [Set.image_image]
  have hfun : (fun q : E2 => inner ℝ w (-q))=(fun q : E2 => inner ℝ (-w) q) := by
    funext q
    simp [inner_neg_left,inner_neg_right]
  rw [hfun]

private theorem chosenWall_neg_mul (K b Wp Wm : ℝ) :
    (K-chosenWall Wm Wp (-b))*|-b| = (K-chosenWall Wp Wm b)*|b| := by
  rw [abs_neg]
  unfold chosenWall
  by_cases h₀ : b=0
  · simp [h₀]
  by_cases hn : b<0
  · have hnp : ¬ -b<0 := by linarith
    simp [hn,hnp]
  · have hp : -b<0 := by
      have hh : 0 < b := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm h₀)
      linarith
    simp [hn,hp]

theorem planarQuotientAt_neg {K : ℝ} {P : Set E2} {v : E2} (h : PlanarQuotientAt K P v) :
    PlanarQuotientAt K ((fun q : E2 => -q) '' P) (-v) := by
  unfold PlanarQuotientAt at *
  simp only [support_neg_image,neg_neg,show (-v) (0:Fin 2)= -(v 0) from rfl,
    show (-v) (1:Fin 2)= -(v 1) from rfl,chosenWall_neg_mul]
  exact h

theorem chartFits_neg {K p x : ℝ} {e : E2} {P : Set E2} {c : E3}
    (hfit : ChartFits K p x e P c) :
    ChartFits K p x e ((fun q : E2 => -q) '' P) (-c) := by
  rintro _ ⟨q,hq,rfl⟩ t ht i
  have ht' : |-t| ≤ K/2 := by rwa [abs_neg]
  have h := hfit q hq (-t) ht' i
  rw [chart_neg,show -c+-chart p x e q+t • axis p x e =
      -(c+chart p x e q+(-t) • axis p x e) by rw [neg_smul]; abel]
  change |-(c+chart p x e q+(-t) • axis p x e) i|≤K
  simpa only [abs_neg] using h

/-- Full strictly tilted SIDE inequality in a genuinely contained chart
product. Opposite base images handle the sign of e⋅v without assuming
central symmetry. The planar quotient, not a numerical wall bound, is
the only remaining support premise. -/
theorem tilted_chart_side
    {P : Set E2} (hP : ∀ q∈P, ‖q‖ ≤ (109/100:ℝ))
    (hBall : ∀ q : E2, ‖q‖ ≤ 1 → q∈P)
    {K p x : ℝ} {e v : E2} {c : E3}
    (hKlo : 17/10 ≤ K) (hKhi : K ≤ 1763/1000)
    (hp : 0<p) (hx : 0<x) (hunit : x^2+p^2=1)
    (he : ‖e‖=1) (he₂ : 0 ≤ e 1) (hee : e 1 ≤ e 0) (hxe : p*e 0 ≤ x)
    (hv : ‖v‖=1) (hfit : ChartFits K p x e P c) (hq : PlanarQuotientAt K P v) :
    -inner ℝ (chart p x e v) c < support P v := by
  by_cases hd : 0 ≤ inner ℝ e v
  · exact tilted_chart_side_nonnegative hP hBall hKlo hKhi hp hx hunit he he₂ hee hxe hv hd hfit hq
  · have hb : ∀ q∈(fun q : E2 => -q) '' P, ‖q‖≤(109/100:ℝ) := by
      rintro _ ⟨q,hq,rfl⟩
      rw [norm_neg]
      exact hP q hq
    have hBall' (q : E2) (hq : ‖q‖≤1) : q∈(fun z : E2 => -z) '' P := by
      refine ⟨-q,hBall (-q) (by simpa only [norm_neg] using hq),neg_neg _⟩
    have hd' : 0 ≤ inner ℝ e (-v) := by rw [inner_neg_right]; linarith only [le_of_not_ge hd]
    have hh := tilted_chart_side_nonnegative hb hBall' hKlo hKhi hp hx hunit he he₂ hee hxe
      (by rw [norm_neg,hv]) hd' (chartFits_neg hfit) (planarQuotientAt_neg hq)
    rwa [support_neg_image,neg_neg,chart_neg,inner_neg_left,inner_neg_right,neg_neg] at hh

/-- At zero tilt (p=0, x=1) the true walls give the weak SIDE inequality
directly; the axial wall is unweighted. -/
theorem untilted_chart_side {P : Set E2} (hne : P.Nonempty) {K : ℝ}
    {e v : E2} {c : E3} (hK : 0≤K) (hfit : ChartFits K 0 1 e P c)
    (hq : PlanarQuotientAt K P v) :
    -inner ℝ (chart 0 1 e v) c ≤ support P v := by
  have h₀ : chart 0 1 e v 0=0 := by simp only [(chart_entries 0 1 e v).1,neg_zero,zero_mul]
  have h₁ : chart 0 1 e v 1=v 0 := by
    simp only [(chart_entries 0 1 e v).2.1,sub_self,zero_mul,sub_zero]
  have h₂ : chart 0 1 e v 2=v 1 := by
    simp only [(chart_entries 0 1 e v).2.2,sub_self,zero_mul,sub_zero]
  have hW₁ : signedWallSupport P 0 1 e v 1 =
      chosenWall (support P (coord 0)) (support P (-coord 0)) (v 0) := by
    unfold signedWallSupport
    rw [h₁,chosenWall_eq_support]
    change support P ((-signChoice (v 0)) • transverseRow 1 e 0)=_
    simp [transverseRow]
  have hW₂ : signedWallSupport P 0 1 e v 2 =
      chosenWall (support P (coord 1)) (support P (-coord 1)) (v 1) := by
    unfold signedWallSupport
    rw [h₂,chosenWall_eq_support]
    change support P ((-signChoice (v 1)) • transverseRow 1 e 1)=_
    simp [transverseRow]
  have hwall := chart_wall_projection_upper hne hK hfit v
  simp only [h₀,h₁,h₂,hW₁,hW₂,zero_mul,abs_zero] at hwall
  exact hwall.trans (nonagon_side_axis_wall le_rfl le_rfl hq)

#print axioms chartLinear
#print axioms chart_orthogonal
#print axioms chart_norm
#print axioms chartIsometry
#print axioms row_norm
#print axioms transverse_signed_support_lower
#print axioms signed_row_disc_lower
#print axioms support_from_chart_wall
#print axioms chart_wall_projection_upper
#print axioms tilted_chart_side_nonnegative
#print axioms support_neg_image
#print axioms planarQuotientAt_neg
#print axioms chartFits_neg
#print axioms tilted_chart_side
#print axioms untilted_chart_side

end P3Cyl8NSide15i

