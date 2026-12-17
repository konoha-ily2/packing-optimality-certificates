import p3_cyl8n_stage15i_side_geom_1217_astra
import p3_cyl8n_axis_range_15c5_astra
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual

/-! P3 CYL8N 15k: translate CAP and SIDE support bounds into membership and
interior in an already normalised chart prism. The theorem on arbitrary
rigid positions is separate. -/
namespace P3Cyl8NOrigin15k

open Set P3Cyl8NSupport15c P3Cyl8NSide15i P3Cyl8NPlanar15c
open scoped InnerProductSpace

/-- The CAP chart is the SIDE chart with its first two arguments swapped. -/
theorem chart_cap_eq (p x : ℝ) (e q : E2) :
    P3Cyl8NChart15c.chart x p e q = chart p x e q := by
  ext i
  fin_cases i <;> rfl

theorem axis_cap_eq (p x : ℝ) (e : E2) :
    P3Cyl8NChart15c.axis x p e = axis p x e := rfl

private theorem unit_normal_rep {g : StrongDual ℝ E2} (hg : g ≠ 0) :
    ∃ v : E2, ‖v‖ = 1 ∧ ∃ s : ℝ, 0 < s ∧
      ∀ y : E2, inner ℝ v y=s*g y := by
  let w := (InnerProductSpace.toDual ℝ E2).symm g
  have hw (y : E2) : inner ℝ w y=g y := InnerProductSpace.toDual_symm_apply
  have hw0 : w≠0 := by
    intro hz
    apply hg
    ext y
    rw [←hw y,hz]
    simp
  have hn := norm_pos_iff.mpr hw0
  have hs : 0 < ‖w‖⁻¹ := inv_pos.mpr hn
  refine ⟨‖w‖⁻¹ • w,?_,‖w‖⁻¹,hs,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs,inv_mul_cancel₀ hn.ne']
  · intro y
    rw [real_inner_smul_left,hw]

theorem mem_of_unit_support_bounds {P : Set E2} (hne : P.Nonempty)
    (hConvex : Convex ℝ P) (hClosed : IsClosed P) {q : E2}
    (hside : ∀ v : E2, ‖v‖=1 → inner ℝ v q ≤ support P v) : q∈P := by
  by_contra hn
  obtain ⟨g,b,hP,hq⟩ := geometric_hahn_banach_closed_point hConvex hClosed hn
  have hg : g≠0 := by
    intro hz
    obtain ⟨w,hw⟩ := hne
    have hh := hP w hw
    rw [hz] at hh hq
    simp only [zero_apply] at hh hq
    linarith
  obtain ⟨v,hv,s,hs,hr⟩ := unit_normal_rep hg
  have hsup : support P v ≤ s*b := by
    apply support_le hne
    intro w hw
    rw [hr]
    exact (mul_lt_mul_of_pos_left (hP w hw) hs).le
  have hlt : s*b < inner ℝ v q := by rw [hr]; exact mul_lt_mul_of_pos_left hq hs
  exact (not_le_of_gt (hsup.trans_lt hlt)) (hside v hv)

theorem interior_of_strict_unit_support_bounds {P : Set E2} (hNe : (interior P).Nonempty)
    (hConvex : Convex ℝ P) {q : E2}
    (hside : ∀ v : E2, ‖v‖=1 → inner ℝ v q < support P v) : q∈interior P := by
  by_contra hn
  obtain ⟨g,hg,hgP⟩ := geometric_hahn_banach_of_nonempty_interior_point hConvex hn hNe
  obtain ⟨v,hv,s,hs,hr⟩ := unit_normal_rep hg
  have hsup : support P v ≤ inner ℝ v q := by
    apply support_le (hNe.mono interior_subset)
    intro w hw
    rw [hr,hr]
    exact mul_le_mul_of_nonneg_left (hgP w hw) hs.le
  exact (not_lt_of_ge hsup) (hside v hv)

theorem chart_resolve {p x : ℝ} {e : E2} (hn : x^2+p^2=1) (he : ‖e‖=1) (u : E3) :
    ∃ q : E2, u=chart p x e q+(inner ℝ (axis p x e) u) • axis p x e := by
  let a := axis p x e
  let t := inner ℝ a u
  let w := u-t • a
  have ha : ‖a‖=1 := axis_unit e he hn
  have horth : inner ℝ a w=0 := by
    change inner ℝ a (u-t • a)=0
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,ha,one_pow,mul_one]
    exact sub_self _
  have horth' : w∈{w : E3 | inner ℝ (P3Cyl8NChart15c.axis x p e) w=0} := horth
  rw [← P3Cyl8NRange15c.chart_range_eq hn he] at horth'
  obtain ⟨q,hq⟩ := horth'
  refine ⟨q,?_⟩
  change u=chart p x e q+t • a
  rw [←chart_cap_eq,hq]
  exact (sub_add_cancel _ _).symm

noncomputable def chartProduct (p x : ℝ) (e : E2) : (E2×ℝ) →ₗ[ℝ] E3 where
  toFun z := chart p x e z.1+z.2 • axis p x e
  map_add' := by
    intro z w
    change chartLinear p x e (z.1+w.1)+(z.2+w.2) • axis p x e =
      (chartLinear p x e z.1+z.2 • axis p x e)+(chartLinear p x e w.1+w.2 • axis p x e)
    rw [map_add,add_smul]
    abel
  map_smul' := by
    intro r z
    change chartLinear p x e (r • z.1)+(r*z.2) • axis p x e =
      r • (chartLinear p x e z.1+z.2 • axis p x e)
    rw [map_smul,smul_add,smul_smul]

private theorem axial_coord_chartProduct {p x : ℝ} {e : E2} (hn : x^2+p^2=1)
    (he : ‖e‖=1) (z : E2×ℝ) : inner ℝ (axis p x e) (chartProduct p x e z)=z.2 := by
  change inner ℝ (axis p x e) (chart p x e z.1+z.2 • axis p x e)=z.2
  rw [inner_add_right,chart_orthogonal p x e z.1 he,real_inner_smul_right,
    real_inner_self_eq_norm_sq,axis_unit e he hn,one_pow,mul_one,zero_add]

theorem chartProduct_bijective {p x : ℝ} {e : E2} (hn : x^2+p^2=1)
    (he : ‖e‖=1) : Function.Bijective (chartProduct p x e) := by
  refine ⟨?_,?_⟩
  · intro z w h
    have h₂ : z.2=w.2 := by
      rw [←axial_coord_chartProduct hn he z,←axial_coord_chartProduct hn he w,h]
    change chart p x e z.1+z.2 • axis p x e=chart p x e w.1+w.2 • axis p x e at h
    rw [h₂] at h
    have h₁ : z.1=w.1 := (chartIsometry p x e he hn).injective (add_right_cancel h)
    exact Prod.ext h₁ h₂
  · intro y
    obtain ⟨q,hq⟩ := chart_resolve hn he y
    exact ⟨(q,inner ℝ (axis p x e) y),hq.symm⟩

noncomputable def ChartPrism (K p x : ℝ) (e : E2) (P : Set E2) (c : E3) : Set E3 :=
  (fun z : E2×ℝ => c+chartProduct p x e z) '' (P ×ˢ Icc (-(K/2)) (K/2))

/-- The chart product followed by translation is a homeomorphism of the
full three-dimensional ambient space, not merely of the transverse plane. -/
noncomputable def chartPose {p x : ℝ} {e : E2} (hn : x^2+p^2=1)
    (he : ‖e‖=1) (c : E3) : (E2×ℝ) ≃ₜ E3 :=
  ((LinearEquiv.ofBijective (chartProduct p x e) (chartProduct_bijective hn he)).toContinuousLinearEquiv.toHomeomorph).trans
    (Homeomorph.addLeft c)

theorem chartPose_apply {p x : ℝ} {e : E2} (hn : x^2+p^2=1)
    (he : ‖e‖=1) (c : E3) (z : E2×ℝ) : chartPose hn he c z=c+chartProduct p x e z := rfl

/-- Separate CAP and SIDE inequalities imply membership. If both families
are strict, the very same decomposition yields ambient interior. -/
theorem origin_of_cap_side {P : Set E2}
    (hBall : ∀ w : E2, ‖w‖≤1 → w∈P) (hConvex : Convex ℝ P) (hClosed : IsClosed P)
    {K p x : ℝ} {e : E2} {c : E3} (hn : x^2+p^2=1) (he : ‖e‖=1)
    (hcap : |inner ℝ (axis p x e) c| ≤ K/2)
    (hside : ∀ v : E2, ‖v‖=1 → -inner ℝ (chart p x e v) c ≤ support P v) :
    0∈ChartPrism K p x e P c ∧
      ((|inner ℝ (axis p x e) c| < K/2 ∧
        (∀ v : E2, ‖v‖=1 → -inner ℝ (chart p x e v) c < support P v)) →
        0∈interior (ChartPrism K p x e P c)) := by
  let t := inner ℝ (axis p x e) (-c)
  obtain ⟨q,hq⟩ := chart_resolve hn he (-c)
  change -c=chart p x e q+t • axis p x e at hq
  have ht : |t|=|inner ℝ (axis p x e) c| := by
    dsimp only [t]
    rw [inner_neg_right,abs_neg]
  have htwo (v : E2) : inner ℝ v q = -inner ℝ (chart p x e v) c := by
    have h := (chartIsometry p x e he hn).inner_map_map v q
    change inner ℝ (chart p x e v) (chart p x e q)=inner ℝ v q at h
    rw [←h]
    have hq' : chart p x e q = -c-t • axis p x e := (eq_sub_iff_add_eq).2 hq.symm
    have ho : inner ℝ (chart p x e v) (axis p x e)=0 := by
      rw [real_inner_comm]
      exact chart_orthogonal p x e v he
    rw [hq',inner_sub_right,inner_neg_right,real_inner_smul_right,ho,mul_zero,sub_zero]
  have hne : P.Nonempty := ⟨0,hBall _ (by simp)⟩
  have hqi : q∈P := mem_of_unit_support_bounds hne hConvex hClosed
    (fun v hv => by rw [htwo]; exact hside v hv)
  have hz : c+chartProduct p x e (q,t)=0 := by
    change c+(chart p x e q+t • axis p x e)=0
    rw [←hq,add_neg_cancel]
  refine ⟨⟨(q,t),⟨hqi,?_⟩,hz⟩,?_⟩
  · exact abs_le.mp (ht.trans_le hcap)
  · rintro ⟨hcap',hside'⟩
    have hbsub : Metric.ball (0:E2) 1 ⊆ P := by
      intro z hz
      apply hBall
      have hh : ‖z‖<1 := by simpa only [Metric.mem_ball,dist_zero_right] using hz
      exact hh.le
    have hNe : (interior P).Nonempty :=
      ⟨0,interior_maximal hbsub Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)⟩
    have hqi' : q∈interior P := interior_of_strict_unit_support_bounds hNe hConvex
      (fun v hv => by rw [htwo]; exact hside' v hv)
    let W : Set (E2×ℝ) := interior P ×ˢ Ioo (-(K/2)) (K/2)
    have hW : IsOpen W := isOpen_interior.prod isOpen_Ioo
    have hsub : chartPose hn he c '' W ⊆ ChartPrism K p x e P c := by
      rintro _ ⟨z,hz',rfl⟩
      exact ⟨z,⟨interior_subset hz'.1,Ioo_subset_Icc_self hz'.2⟩,(chartPose_apply hn he c z).symm⟩
    have hpOpen : IsOpen (chartPose hn he c '' W) := (chartPose hn he c).isOpenMap _ hW
    apply interior_maximal hsub hpOpen
    exact ⟨(q,t),⟨hqi',abs_lt.mp (ht.trans_lt hcap')⟩,(chartPose_apply hn he c _).trans hz⟩

/-- Mirroring the base preserves the half-turn-pair lower bound. -/
theorem mirrorLowerBound_flip {P : Set E2} {K : ℝ} (hM : MirrorLowerBound P K) :
    MirrorLowerBound ((fun q : E2 => -q) '' P) K := by
  intro k c hp hq hd
  have ht : translate ((fun q : E2 => -q) '' P) c = halfTurn (translate P (-c)) := by
    ext z
    constructor
    · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
      exact ⟨-c+v,⟨v,hv,rfl⟩,by change -(-c+v)=c+-v; rw [neg_add,neg_neg]⟩
    · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
      exact ⟨-v,⟨v,hv,rfl⟩,by change c+-v=-(-c+v); rw [neg_add,neg_neg]⟩
  have htt : halfTurn (halfTurn (translate P (-c))) = translate P (-c) := by
    ext z
    constructor
    · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
      simpa only [neg_neg] using hv
    · intro hz
      exact ⟨-z,⟨z,hz,rfl⟩,neg_neg z⟩
  rw [ht] at hp
  rw [ht,htt] at hq hd
  exact hM k (-c) hq hp hd.symm

/-- A direct one-wall upper endpoint hypothesis extracted from the actual
chart placement. It lets the pre-existing CAP module share this chart. -/
theorem cap_one_chart_174 {P : Set E2}
    (hP : ∀ q∈P, ‖q‖≤(109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖≤1 → q∈P)
    {K p x : ℝ} {e : E2} {c : E3}
    (hMirror : MirrorLowerBound P K) (hKlo : 17/10≤K) (hKhi : K≤174/100)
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
  obtain ⟨hl,hs⟩ := P3Cyl8NChart15c.cap_in_axis_chart hP hBall hMirror hKlo hKhi le_rfl hp hx hn
    e he he₁ heOrd hxOrd c hf
  rw [axis_cap_eq] at hl hs
  exact ⟨hl,fun hh => hs (Or.inr hh)⟩

theorem cap_two_chart_174 {P : Set E2}
    (hP : ∀ q∈P, ‖q‖≤(109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖≤1 → q∈P)
    {K p x : ℝ} {e : E2} {c : E3}
    (hMirror : MirrorLowerBound P K) (hKlo : 17/10≤K) (hKhi : K≤174/100)
    (hp : 0≤p) (hx : x≤1) (hn : x^2+p^2=1) (he : ‖e‖=1)
    (he₁ : 0≤e 1) (heOrd : e 1≤e 0) (hxOrd : p*e 0≤x)
    (hfit : ChartFits K p x e P c) :
    |inner ℝ (axis p x e) c| ≤ K/2 ∧ (x<1 → |inner ℝ (axis p x e) c|<K/2) := by
  have hP' : ∀ q∈((fun q : E2 => -q) '' P), ‖q‖≤(109/100:ℝ) := by
    rintro _ ⟨q,hq,rfl⟩
    rw [norm_neg]
    exact hP q hq
  have hBall' (q : E2) (hq : ‖q‖≤1) : q∈(fun z : E2 => -z) '' P := by
    exact ⟨-q,hBall (-q) (by simpa only [norm_neg] using hq),neg_neg _⟩
  obtain ⟨hu,hu'⟩ := cap_one_chart_174 hP hBall hMirror hKlo hKhi hp hx hn he he₁ heOrd hxOrd hfit
  obtain ⟨hl,hl'⟩ := cap_one_chart_174 hP' hBall' (mirrorLowerBound_flip hMirror) hKlo hKhi hp hx hn
    he he₁ heOrd hxOrd (chartFits_neg hfit)
  rw [inner_neg_right] at hl hl'
  exact ⟨abs_le.mpr ⟨by linarith only [hl],hu⟩,
    fun hs => abs_lt.mpr ⟨by linarith only [hl' hs],hu' hs⟩⟩

/-- SIDE is available up to the nonagon constant; combine with any CAP
certificate, so that a nonagon CAP extension is a clean drop-in. -/
theorem chart_origin_of_cap_bounds {P : Set E2}
    (hP : ∀ q∈P, ‖q‖≤(109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖≤1 → q∈P)
    (hC : Convex ℝ P) (hClosed : IsClosed P)
    {K p x : ℝ} {e : E2} {c : E3}
    (hQ : ∀ v : E2, ‖v‖=1 → PlanarQuotientAt K P v)
    (hKlo : 17/10≤K) (hKhi : K≤1763/1000)
    (hp : 0≤p) (hx : 0<x) (hn : x^2+p^2=1) (he : ‖e‖=1)
    (he₁ : 0≤e 1) (heOrd : e 1≤e 0) (hxOrd : p*e 0≤x)
    (hfit : ChartFits K p x e P c)
    (hcap : |inner ℝ (axis p x e) c|≤K/2)
    (hcapStrict : 0<p → |inner ℝ (axis p x e) c|<K/2) :
    0∈ChartPrism K p x e P c ∧ (0<p → 0∈interior (ChartPrism K p x e P c)) := by
  by_cases hp' : 0<p
  · have hs (v : E2) (hv : ‖v‖=1) : -inner ℝ (chart p x e v) c<support P v :=
      tilted_chart_side hP hBall hKlo hKhi hp' hx hn he he₁ heOrd hxOrd hv hfit (hQ v hv)
    obtain ⟨h0,hi⟩ := origin_of_cap_side hBall hC hClosed hn he hcap (fun v hv => (hs v hv).le)
    exact ⟨h0,fun h => hi ⟨hcapStrict h,hs⟩⟩
  · have hp0 : p=0 := le_antisymm (le_of_not_gt hp') hp
    have hx0 : x=1 := by
      apply (sq_eq_sq₀ hx.le zero_le_one).1
      simpa only [hp0,zero_pow (by decide : (2:ℕ)≠0),add_zero,one_pow] using hn
    subst p x
    have hne : P.Nonempty := ⟨0,hBall _ (by simp)⟩
    have h0 := (origin_of_cap_side hBall hC hClosed hn he hcap
      (fun v hv => untilted_chart_side hne (by linarith only [hKlo]) hfit (hQ v hv))).1
    exact ⟨h0,fun h => (hp' h).elim⟩

/-- The CAP and SIDE results now give the centre theorem for an already
normalised placement in the cube of half-side K, with K≤1.74. -/
theorem chart_origin_174 {P : Set E2}
    (hP : ∀ q∈P, ‖q‖≤(109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖≤1 → q∈P)
    (hC : Convex ℝ P) (hClosed : IsClosed P)
    {K p x : ℝ} {e : E2} {c : E3}
    (hMirror : MirrorLowerBound P K) (hQ : ∀ v : E2, ‖v‖=1 → PlanarQuotientAt K P v)
    (hKlo : 17/10≤K) (hKhi : K≤174/100)
    (hp : 0≤p) (hx : 0<x) (hn : x^2+p^2=1) (he : ‖e‖=1)
    (he₁ : 0≤e 1) (heOrd : e 1≤e 0) (hxOrd : p*e 0≤x)
    (hfit : ChartFits K p x e P c) :
    0∈ChartPrism K p x e P c ∧ (0<p → 0∈interior (ChartPrism K p x e P c)) := by
  have hx1 : x≤1 := by
    apply (sq_le_sq₀ hx.le zero_le_one).1
    nlinarith only [hn,sq_nonneg p]
  obtain ⟨hc,hc'⟩ := cap_two_chart_174 hP hBall hMirror hKlo hKhi hp hx1 hn he he₁ heOrd hxOrd hfit
  have hcs (h : 0<p) : |inner ℝ (axis p x e) c|<K/2 := by
    apply hc'
    apply (sq_lt_sq₀ hx.le zero_le_one).1
    nlinarith only [hn,sq_pos_of_pos h]
  exact chart_origin_of_cap_bounds hP hBall hC hClosed hQ hKlo (by linarith only [hKhi])
    hp hx hn he he₁ heOrd hxOrd hfit hc hcs

/-- Exact ambient interior in chart coordinates. In particular, a point
on either cap is not mistakenly counted as an interior point. -/
theorem chartPose_mem_prism_interior_iff {P : Set E2} {K p x : ℝ}
    {e : E2} {c : E3} (hn : x^2+p^2=1) (he : ‖e‖=1) (z : E2×ℝ) :
    chartPose hn he c z ∈ interior (ChartPrism K p x e P c) ↔
      z.1∈interior P ∧ |z.2|<K/2 := by
  change chartPose hn he c z ∈ interior
    (chartPose hn he c '' (P ×ˢ Icc (-(K/2)) (K/2))) ↔ _
  rw [← (chartPose hn he c).image_interior,interior_prod_eq,interior_Icc]
  constructor
  · rintro ⟨w,hw,h⟩
    have heq := (chartPose hn he c).injective h
    subst w
    exact ⟨hw.1,abs_lt.mpr hw.2⟩
  · intro h
    exact ⟨z,⟨h.1,abs_lt.mp h.2⟩,rfl⟩

/-- Strictly smaller cube, including the untilted case. A small translation
preserves containment at radius K, so the weak critical-cube theorem
gives an entire open ball in the original prism. -/
theorem chart_origin_174_smaller {P : Set E2}
    (hP : ∀ q∈P, ‖q‖≤(109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖≤1 → q∈P)
    (hC : Convex ℝ P) (hClosed : IsClosed P)
    {K R p x : ℝ} {e : E2} {c : E3}
    (hMirror : MirrorLowerBound P K) (hQ : ∀ v : E2, ‖v‖=1 → PlanarQuotientAt K P v)
    (hKlo : 17/10≤K) (hKhi : K≤174/100) (hR : R<K)
    (hp : 0≤p) (hx : 0<x) (hn : x^2+p^2=1) (he : ‖e‖=1)
    (he₁ : 0≤e 1) (heOrd : e 1≤e 0) (hxOrd : p*e 0≤x)
    (hfit : ∀ q∈P, ∀ t : ℝ, |t|≤K/2 →
      ∀ i, |(c+chart p x e q+t • axis p x e) i|≤R) :
    0∈interior (ChartPrism K p x e P c) := by
  have hb : Metric.ball (0:E3) (K-R) ⊆ ChartPrism K p x e P c := by
    intro z hz
    have hz' : ‖z‖<K-R := by simpa only [Metric.mem_ball,dist_zero_right] using hz
    have hci (i : Fin 3) : |z i|≤‖z‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i
    have hfit' : ChartFits K p x e P (c-z) := by
      intro q hq t ht i
      have h0 := hfit q hq t ht i
      change |c i+chart p x e q i+t*axis p x e i|≤R at h0
      change |c i-z i+chart p x e q i+t*axis p x e i|≤K
      rw [show c i-z i+chart p x e q i+t*axis p x e i =
        (c i+chart p x e q i+t*axis p x e i)+(-z i) by ring]
      have hh := abs_add_le (c i+chart p x e q i+t*axis p x e i) (-z i)
      rw [abs_neg] at hh
      exact hh.trans (by linarith only [h0,hci i,hz'])
    have hm := (chart_origin_174 hP hBall hC hClosed hMirror hQ hKlo hKhi hp hx hn he he₁ heOrd hxOrd hfit').1
    obtain ⟨q,hq,hqz⟩ := hm
    refine ⟨q,hq,?_⟩
    change c-z+chartProduct p x e q=0 at hqz
    change c+chartProduct p x e q=z
    apply sub_eq_zero.mp
    calc
      _ = c-z+chartProduct p x e q := by abel
      _ = _ := hqz
  exact interior_maximal hb Metric.isOpen_ball (Metric.mem_ball_self (by linarith only [hR]))

#print axioms mem_of_unit_support_bounds
#print axioms interior_of_strict_unit_support_bounds
#print axioms chart_resolve
#print axioms chartProduct_bijective
#print axioms origin_of_cap_side
#print axioms mirrorLowerBound_flip
#print axioms cap_two_chart_174
#print axioms chart_origin_of_cap_bounds
#print axioms chart_origin_174
#print axioms chartPose_mem_prism_interior_iff
#print axioms chart_origin_174_smaller

end P3Cyl8NOrigin15k

