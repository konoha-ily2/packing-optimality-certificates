import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic

/-! CYL8N 15d, planar support parameter: walls and the opposite translations.
No symmetry, convexity or attainment of the global direction minimum is
needed for these finite-coordinate statements. -/
namespace Cyl8Planar

open scoped BigOperators
open Set
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Point (ι : Type*) := ι → ℝ

def dot (v x : Point ι) : ℝ := ∑ j, v j*x j
def axis (j : ι) (r : ℝ) : Point ι := fun i => if i=j then r else 0

theorem dot_axis (j : ι) (r : ℝ) (x : Point ι) : dot (axis j r) x = r*x j := by
  simp [dot,axis,ite_mul,Finset.sum_ite_eq']

omit [DecidableEq ι] in
theorem dot_add_right (v x y : Point ι) : dot v (x+y)=dot v x+dot v y := by
  simp only [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]

omit [DecidableEq ι] in
theorem dot_smul_right (v x : Point ι) (s : ℝ) : dot v (s • x)=s*dot v x := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [DecidableEq ι] in
theorem dot_neg_right (v x : Point ι) : dot v (-x)= -dot v x := by
  simp only [dot,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]

noncomputable def polarity (t : ℝ) : ℝ := if t<0 then -1 else 1

def mass (v : Point ι) : ℝ := ∑ j, |v j|

omit [DecidableEq ι] in
theorem mass_pos {v : Point ι} (hv : v≠0) : 0<mass v := by
  have he : ∃ j, v j≠0 := by
    by_contra! h
    apply hv
    funext j
    exact h j
  obtain ⟨j,hj⟩ := he
  exact (abs_pos.mpr hj).trans_le (Finset.single_le_sum (f := fun i => |v i|)
    (fun i _ => abs_nonneg _) (Finset.mem_univ j))

def IsSupport (P : Set (Point ι)) (h : Point ι→ℝ) : Prop :=
  ∀ v, (∀ x∈P, dot v x ≤ h v) ∧ ∃ x∈P, dot v x=h v

def box (k : ℝ) : Set (Point ι) := {x | ∀ j, -k ≤ x j ∧ x j ≤ k}
def placed (c : Point ι) (P : Set (Point ι)) : Set (Point ι) := (fun x=>c+x) '' P
def opposite (c : Point ι) (P : Set (Point ι)) : Set (Point ι) := (fun x=> -(c+x)) '' P

noncomputable def weighted (v : Point ι) (h : Point ι→ℝ) : ℝ :=
  ∑ j, |v j| *h (axis j (-polarity (v j)))

noncomputable def score (h : Point ι→ℝ) (v : Point ι) : ℝ :=
  (h v+weighted v h)/mass v

theorem walls_iff {P : Set (Point ι)} {h : Point ι→ℝ} (hs : IsSupport P h)
    (c : Point ι) (k : ℝ) :
    placed c P⊆box k ↔ ∀ j, c j+h (axis j 1) ≤ k ∧ -c j+h (axis j (-1)) ≤ k := by
  constructor
  · intro H j
    obtain ⟨p,hp,hpv⟩ := (hs (axis j 1)).2
    obtain ⟨m,hm,hmv⟩ := (hs (axis j (-1))).2
    have Hp := H (show c+p∈placed c P from ⟨p,hp,rfl⟩) j
    have Hm := H (show c+m∈placed c P from ⟨m,hm,rfl⟩) j
    rw [dot_axis] at hpv hmv
    simp only [Pi.add_apply] at Hp Hm
    exact ⟨by linarith only [hpv,Hp.2],by linarith only [hmv,Hm.1]⟩
  · intro H y hy
    obtain ⟨x,hx,rfl⟩ := hy
    intro j
    have hp := (hs (axis j 1)).1 x hx
    have hm := (hs (axis j (-1))).1 x hx
    rw [dot_axis] at hp hm
    simp only [Pi.add_apply]
    exact ⟨by linarith only [hm,(H j).2],by linarith only [hp,(H j).1]⟩

/-- If a copy is supported on the side of a line not containing the
square centre in its interior, its direction's score is a lower bound. -/
theorem score_le_of_separating_direction {P : Set (Point ι)} {h : Point ι→ℝ}
    (hs : IsSupport P h) {v c : Point ι} {k : ℝ}
    (hv : v≠0) (hfit : placed c P⊆box k) (hsep : dot v c+h v ≤ 0) :
    score h v ≤ k := by
  have H := (walls_iff hs c k).1 hfit
  have step (j : ι) : -(v j*c j) ≤ |v j| *(k-h (axis j (-polarity (v j)))) := by
    by_cases hj : v j<0
    · simp only [polarity,ite_eq_left hj,neg_neg,abs_of_neg hj]
      have ht : c j ≤ k-h (axis j 1) := by linarith only [(H j).1]
      nlinarith only [mul_le_mul_of_nonneg_left ht (neg_nonneg.mpr hj.le)]
    · have hj' := le_of_not_gt hj
      simp only [polarity,ite_eq_right hj,abs_of_nonneg hj']
      have ht : -c j ≤ k-h (axis j (-1)) := by linarith only [(H j).2]
      nlinarith only [mul_le_mul_of_nonneg_left ht hj']
  have hh := Finset.sum_le_sum fun j (_ : j∈Finset.univ) => step j
  rw [Finset.sum_neg_distrib] at hh
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul] at hh
  unfold score
  apply (div_le_iff₀ (mass_pos hv)).2
  change -dot v c ≤ mass v*k-weighted v h at hh
  linarith only [hh,hsep]

noncomputable def wallTranslation (h : Point ι→ℝ) (v : Point ι) (k : ℝ) : Point ι :=
  fun j=> -polarity (v j)*(k-h (axis j (-polarity (v j))))

theorem wallTranslation_fits {P : Set (Point ι)} {h : Point ι→ℝ} (hs : IsSupport P h)
    (v : Point ι) (k : ℝ) (hw : ∀ j, h (axis j 1)+h (axis j (-1)) ≤ 2*k) :
    placed (wallTranslation h v k) P⊆box k := by
  apply (walls_iff hs _ _).2
  intro j
  by_cases hj : v j<0
  · simp only [wallTranslation,polarity,ite_eq_left hj,neg_neg,one_mul]
    exact ⟨by linarith,by linarith only [hw j]⟩
  · simp only [wallTranslation,polarity,ite_eq_right hj,neg_one_mul]
    exact ⟨by linarith only [hw j],by linarith⟩

theorem wallTranslation_dot (h : Point ι→ℝ) (v : Point ι) (k : ℝ) :
    dot v (wallTranslation h v k)=weighted v h-mass v*k := by
  have step (j : ι) : v j*wallTranslation h v k j=
      |v j| *h (axis j (-polarity (v j)))-|v j| *k := by
    by_cases hj : v j<0
    · simp only [wallTranslation,polarity,ite_eq_left hj,neg_neg,one_mul,abs_of_neg hj]
      ring
    · have H := le_of_not_gt hj
      simp only [wallTranslation,polarity,ite_eq_right hj,neg_one_mul,abs_of_nonneg H]
      ring
  unfold dot weighted mass
  rw [Finset.sum_mul,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => step j)

theorem wallTranslation_support_zero (h : Point ι→ℝ) {v : Point ι} (hv : v≠0) :
    dot v (wallTranslation h v (score h v))+h v=0 := by
  rw [wallTranslation_dot,mul_comm (mass v), score, div_mul_cancel₀ _ (mass_pos hv).ne']
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem opposite_fits {P : Set (Point ι)} {c : Point ι} {k : ℝ}
    (h : placed c P⊆box k) : opposite c P⊆box k := by
  rintro _ ⟨x,hx,rfl⟩ j
  have hj := h (show c+x∈placed c P from ⟨x,hx,rfl⟩) j
  simp only [Pi.neg_apply]
  exact ⟨by linarith only [hj.2],by linarith only [hj.1]⟩

theorem exact_opposite_translation_halfspace {P : Set (Point ι)} {h : Point ι→ℝ}
    (hs : IsSupport P h) {v : Point ι} (hv : v≠0)
    (hw : ∀ j, h (axis j 1)+h (axis j (-1)) ≤ 2*score h v) :
    ∃ c, placed c P⊆box (score h v) ∧ opposite c P⊆box (score h v) ∧
      placed c P⊆{x | dot v x ≤ 0} ∧ opposite c P⊆{x | 0 ≤ dot v x} := by
  let c := wallTranslation h v (score h v)
  have hf : placed c P⊆box (score h v) := wallTranslation_fits hs v _ hw
  have hz : dot v c+h v=0 := wallTranslation_support_zero h hv
  have hsep : placed c P⊆{x | dot v x ≤ 0} := by
    rintro _ ⟨x,hx,rfl⟩
    change dot v (c+x) ≤ 0
    rw [dot_add_right]
    linarith only [hz,(hs v).1 x hx]
  refine ⟨c,hf,opposite_fits hf,hsep,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have H : dot v (c+x) ≤ 0 := hsep (show c+x∈placed c P from ⟨x,hx,rfl⟩)
  change 0 ≤ dot v (-(c+x))
  rw [dot_neg_right]
  linarith only [H]

#print axioms score_le_of_separating_direction
#print axioms exact_opposite_translation_halfspace


open scoped Topology

omit [DecidableEq ι] in
theorem continuous_dot (v : Point ι) : Continuous (dot v) := by
  unfold dot
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

omit [DecidableEq ι] in
theorem compact_support_exists {P : Set (Point ι)} (hc : IsCompact P) (hn : P.Nonempty) :
    ∃ h : Point ι→ℝ, IsSupport P h := by
  classical
  have H (v : Point ι) : ∃ x ∈ P, IsMaxOn (dot v) P x :=
    hc.exists_isMaxOn hn (continuous_dot v).continuousOn
  choose x hx hm using H
  exact ⟨fun v => dot v (x v),fun v=>⟨fun z hz=>hm v hz,x v,hx v,rfl⟩⟩

theorem strongDual_as_dot (f : StrongDual ℝ (Point ι)) (x : Point ι) :
    f x=dot (fun j=>f (axis j 1)) x := by
  have hx : (∑ j, x j • axis j (1:ℝ)) = x := by
    ext i
    simp [axis,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite,Finset.sum_ite_eq]
  calc
    f x = f (∑ j,x j • axis j 1) := congrArg f hx.symm
    _ = dot (fun j=>f (axis j 1)) x := by
      simp only [dot,map_sum,map_smul,smul_eq_mul,mul_comm]

/-- The planar separating direction exists also for boundary (contact)
cases. This is weak separation from a convex body of nonempty interior. -/
theorem separating_direction_of_origin_excluded {P : Set (Point ι)} {h : Point ι→ℝ}
    (hp : Convex ℝ P) (hint : (interior P).Nonempty) (hs : IsSupport P h)
    {c : Point ι} (he : (0:Point ι)∉interior (placed c P)) :
    ∃ v : Point ι, v≠0 ∧ dot v c+h v ≤ 0 := by
  have he' : -c∉interior P := by
    intro hc
    apply he
    have H : (0:Point ι)∈(Homeomorph.addLeft c) '' interior P := ⟨-c,hc,by simp⟩
    rw [(Homeomorph.addLeft c).image_interior] at H
    exact H
  obtain ⟨f,hfn,hf⟩ := geometric_hahn_banach_of_nonempty_interior_point hp he' hint
  let v : Point ι := fun j => f (axis j 1)
  have hv : v≠0 := by
    intro hv0
    apply hfn
    ext x
    rw [strongDual_as_dot]
    change dot v x=0
    simp [hv0,dot]
  obtain ⟨x,hx,hm⟩ := (hs v).2
  have ht := hf x hx
  rw [strongDual_as_dot f x,strongDual_as_dot f (-c)] at ht
  change dot v x ≤ dot v (-c) at ht
  rw [hm,dot_neg_right] at ht
  exact ⟨v,hv,by linarith only [ht]⟩

theorem centre_exclusion_score_lower {P : Set (Point ι)} {h : Point ι→ℝ}
    (hp : Convex ℝ P) (hint : (interior P).Nonempty) (hs : IsSupport P h)
    {c : Point ι} {k : ℝ} (he : (0:Point ι)∉interior (placed c P))
    (hf : placed c P⊆box k) :
    ∃ v : Point ι, v≠0 ∧ score h v ≤ k := by
  obtain ⟨v,hv,hsep⟩ := separating_direction_of_origin_excluded hp hint hs he
  exact ⟨v,hv,score_le_of_separating_direction hs hv hf hsep⟩

omit [DecidableEq ι] in
theorem dot_self_pos {v : Point ι} (hv : v≠0) : 0<dot v v := by
  have he : ∃ j, v j≠0 := by
    by_contra! h
    apply hv
    funext j
    exact h j
  obtain ⟨j,hj⟩ := he
  have ht : 0<v j*v j := mul_self_pos.mpr hj
  exact ht.trans_le (Finset.single_le_sum (f := fun i=>v i*v i)
    (fun i _=>mul_self_nonneg _) (Finset.mem_univ j))

omit [DecidableEq ι] in
theorem dot_lt_zero_of_interior {v x : Point ι} (hv : v≠0)
    (hx : x∈interior {z : Point ι | dot v z ≤ 0}) : dot v x<0 := by
  have hz : dot v x ≤ 0 := interior_subset hx
  by_contra! H
  have he : dot v x=0 := le_antisymm hz H
  have hn := isOpen_interior.mem_nhds hx
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hn
  let t := ε/(‖v‖+1)
  have ht : 0<t := div_pos hε (by positivity)
  have hh : t*‖v‖<ε := by
    dsimp [t]
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ (by positivity : 0<‖v‖+1)).2 (by nlinarith only [hε])
  have hp : x+t • v∈Metric.ball x ε := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos ht]
    exact hh
  have hp' : dot v (x+t • v) ≤ 0 := interior_subset (hball hp)
  rw [dot_add_right,dot_smul_right,he,zero_add] at hp'
  exact (not_le_of_gt (mul_pos ht (dot_self_pos hv))) hp'

theorem exact_opposite_translation {P : Set (Point ι)} {h : Point ι→ℝ}
    (hs : IsSupport P h) {v : Point ι} (hv : v≠0)
    (hw : ∀ j, h (axis j 1)+h (axis j (-1)) ≤ 2*score h v) :
    ∃ c, placed c P⊆box (score h v) ∧ opposite c P⊆box (score h v) ∧
      Disjoint (interior (placed c P)) (interior (opposite c P)) := by
  obtain ⟨c,hp,ho,hle,hge⟩ := exact_opposite_translation_halfspace hs hv hw
  refine ⟨c,hp,ho,Set.disjoint_left.mpr ?_⟩
  intro x hx hy
  have hneg := dot_lt_zero_of_interior hv (interior_mono hle hx)
  have hpos : 0 ≤ dot v x := hge (interior_subset hy)
  exact (not_lt_of_ge hpos) hneg

#print axioms compact_support_exists
#print axioms separating_direction_of_origin_excluded
#print axioms centre_exclusion_score_lower
#print axioms exact_opposite_translation


section Family
variable {A : Type*}

def FitsFamily (P : A→Set (Point ι)) (k : ℝ) : Prop :=
  ∃ a b c d, placed c (P a)⊆box k ∧ placed d (P b)⊆box k ∧
    Disjoint (interior (placed c (P a))) (interior (placed d (P b)))

theorem pair_score_lower {P : A→Set (Point ι)} {h : A→Point ι→ℝ}
    (hp : ∀ a, Convex ℝ (P a)) (hint : ∀ a, (interior (P a)).Nonempty)
    (hs : ∀ a, IsSupport (P a) (h a)) {k : ℝ} (hf : FitsFamily P k) :
    ∃ a v, v≠0 ∧ score (h a) v ≤ k := by
  obtain ⟨a,b,c,d,hc,hd,hab⟩ := hf
  by_cases H : (0:Point ι)∈interior (placed c (P a))
  · have H' : (0:Point ι)∉interior (placed d (P b)) :=
      fun h0 => Set.disjoint_left.mp hab H h0
    obtain ⟨v,hv,hk⟩ := centre_exclusion_score_lower (hp b) (hint b) (hs b) H' hd
    exact ⟨b,v,hv,hk⟩
  · obtain ⟨v,hv,hk⟩ := centre_exclusion_score_lower (hp a) (hint a) (hs a) H hc
    exact ⟨a,v,hv,hk⟩

omit [Fintype ι] [DecidableEq ι] in
theorem placed_neg_eq_opposite (P : Set (Point ι)) (c : Point ι) :
    placed (-c) ((fun x : Point ι=> -x) '' P)=opposite c P := by
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,by simp [add_comm]⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨-x,⟨x,hx,rfl⟩,by simp [add_comm]⟩

/-- A family of orientations that is closed under the half-turn.
Any actual score minimizer whose base meets the two width bounds
gives the least enclosing half-side. Attainment is an input here. -/
theorem least_family_halfside_of_score_minimizer {P : A→Set (Point ι)} {h : A→Point ι→ℝ}
    (hp : ∀ a, Convex ℝ (P a)) (hint : ∀ a, (interior (P a)).Nonempty)
    (hs : ∀ a, IsSupport (P a) (h a))
    (hhalf : ∀ a, ∃ b, P b=(fun x : Point ι=> -x) '' (P a))
    (a : A) {v : Point ι} (hv : v≠0)
    (hmin : ∀ b w, w≠0 → score (h a) v ≤ score (h b) w)
    (hw : ∀ j, h a (axis j 1)+h a (axis j (-1)) ≤ 2*score (h a) v) :
    IsLeast {k | FitsFamily P k} (score (h a) v) := by
  constructor
  · obtain ⟨b,hb⟩ := hhalf a
    obtain ⟨c,hc,hd,hcd⟩ := exact_opposite_translation (hs a) hv hw
    have H : placed (-c) (P b)=opposite c (P a) := by rw [hb,placed_neg_eq_opposite]
    exact ⟨a,b,c,-c,hc,by rwa [H],by rwa [H]⟩
  · intro k hk
    obtain ⟨b,w,hw',hl⟩ := pair_score_lower hp hint hs hk
    exact (hmin b w hw').trans hl

end Family

#print axioms pair_score_lower
#print axioms least_family_halfside_of_score_minimizer


section Plane
abbrev Plane := Point (Fin 2)

def disc (r : ℝ) : Set Plane := {x | dot x x ≤ r^2}

noncomputable def kappa : ℝ := 1+1/Real.sqrt 2

omit [DecidableEq ι] in
theorem dot_comm (x y : Point ι) : dot x y=dot y x := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [DecidableEq ι] in
theorem dot_smul_left (v x : Point ι) (s : ℝ) : dot (s • v) x=s*dot v x := by
  rw [dot_comm (s • v),dot_smul_right,dot_comm x v]

theorem disc_one_interior_zero : (0:Plane)∈interior (disc 1) := by
  apply mem_interior_iff_mem_nhds.mpr
  apply Metric.mem_nhds_iff.mpr
  refine ⟨1/2,by norm_num,?_⟩
  intro v hv
  rw [Metric.mem_ball,dist_zero_right] at hv
  have H (j : Fin 2) : |v j| ≤ (1:ℝ)/2 := by
    rw [←Real.norm_eq_abs]
    exact (norm_le_pi_norm v j).trans hv.le
  change dot v v ≤ (1:ℝ)^2
  unfold dot
  rw [Fin.sum_univ_two]
  have h₀ := pow_le_pow_left₀ (abs_nonneg (v 0)) (H 0) 2
  have h₁ := pow_le_pow_left₀ (abs_nonneg (v 1)) (H 1) 2
  rw [sq_abs] at h₀ h₁
  nlinarith only [h₀,h₁]

theorem support_ge_direction_euclidean_norm {P : Set Plane} {h : Plane→ℝ}
    (hs : IsSupport P h) (hb : disc 1⊆P) {v : Plane} (hv : v≠0) :
    Real.sqrt (dot v v) ≤ h v := by
  let R := Real.sqrt (dot v v)
  have hR0 : 0<R := Real.sqrt_pos.2 (dot_self_pos hv)
  have hR2 : R^2=dot v v := Real.sq_sqrt (dot_self_pos hv).le
  let x : Plane := R⁻¹ • v
  have H1 : dot v x=R := by
    dsimp only [x]
    rw [dot_smul_right,←hR2,pow_two,←mul_assoc,inv_mul_cancel₀ hR0.ne',one_mul]
  have H2 : dot x x=1 := by
    change dot (R⁻¹ • v) x=1
    rw [dot_smul_left,H1,inv_mul_cancel₀ hR0.ne']
  have hx : x∈P := hb (show x∈disc 1 from by unfold disc; simp [H2])
  change R ≤ h v
  rw [← H1]
  exact (hs v).1 x hx

theorem support_ge_one_on_signed_axis {P : Set Plane} {h : Plane→ℝ}
    (hs : IsSupport P h) (hb : disc 1⊆P) (j : Fin 2) :
    1 ≤ h (axis j 1) ∧ 1 ≤ h (axis j (-1)) := by
  have hgen (a : ℝ) (ha : a*a=1) : 1 ≤ h (axis j a) := by
    have hdot : dot (axis j a) (axis j a)=1 := by rw [dot_axis]; simp [axis,ha]
    have hx : axis j a∈disc 1 := by change dot (axis j a) (axis j a) ≤ (1:ℝ)^2; simp [hdot]
    simpa only [hdot] using (hs (axis j a)).1 _ (hb hx)
  exact ⟨hgen 1 (by norm_num),hgen (-1) (by norm_num)⟩

theorem kappa_le_score {P : Set Plane} {h : Plane→ℝ}
    (hs : IsSupport P h) (hb : disc 1⊆P) {v : Plane} (hv : v≠0) :
    kappa ≤ score h v := by
  have hw : mass v ≤ weighted v h := by
    unfold mass weighted
    apply Finset.sum_le_sum
    intro j _
    have hAxis := support_ge_one_on_signed_axis hs hb j
    have hwall : 1 ≤ h (axis j (-polarity (v j))) := by
      by_cases hneg : v j<0
      · simpa only [polarity,ite_eq_left hneg,neg_neg] using hAxis.1
      · simpa only [polarity,ite_eq_right hneg] using hAxis.2
    exact (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hwall (abs_nonneg (v j)))
  let R := Real.sqrt (dot v v)
  have hR0 : 0<R := Real.sqrt_pos.2 (dot_self_pos hv)
  have hR2 : R^2=dot v v := Real.sq_sqrt (dot_self_pos hv).le
  have h2s : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have h2p : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsq : mass v^2 ≤ (Real.sqrt 2*R)^2 := by
    rw [mul_pow,h2s,hR2]
    unfold mass dot
    simp only [Fin.sum_univ_two]
    nlinarith only [sq_nonneg (|v 0|-|v 1|),sq_abs (v 0),sq_abs (v 1)]
  have hm : mass v ≤ Real.sqrt 2*R := by
    by_contra! H
    have HH := mul_pos (sub_pos.mpr H)
      (show 0<mass v+Real.sqrt 2*R from add_pos (mass_pos hv) (mul_pos h2p hR0))
    nlinarith only [hsq,HH]
  have hdv : (1/Real.sqrt 2)*mass v ≤ R := by
    rw [show (1/Real.sqrt 2)*mass v=mass v/Real.sqrt 2 by ring]
    exact (div_le_iff₀ h2p).2 (by simpa only [mul_comm] using hm)
  unfold score kappa
  apply (le_div_iff₀ (mass_pos hv)).2
  have hnorm : R ≤ h v := support_ge_direction_euclidean_norm hs hb hv
  nlinarith only [hw,hdv,hnorm]

theorem coordinate_abs_le_of_disc {r : ℝ} (hr : 0 ≤ r) {x : Plane} (hx : x∈disc r)
    (i : Fin 2) : |x i| ≤ r := by
  have hh : dot x x ≤ r^2 := hx
  have h1 : x i*x i ≤ dot x x := Finset.single_le_sum (f := fun j=>x j*x j)
    (fun j _=>mul_self_nonneg (x j)) (Finset.mem_univ i)
  by_contra! H
  have hp := mul_pos (sub_pos.mpr H) (show 0 < |x i|+r by linarith)
  nlinarith only [hp,sq_abs (x i),h1,hh]

theorem width_le_of_disc {P : Set Plane} {h : Plane→ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hs : IsSupport P h) (hb : P⊆disc r) (j : Fin 2) :
    h (axis j 1)+h (axis j (-1)) ≤ 2*r := by
  obtain ⟨p,hp,hpv⟩ := (hs (axis j 1)).2
  obtain ⟨m,hm,hmv⟩ := (hs (axis j (-1))).2
  rw [dot_axis] at hpv hmv
  have hpB := coordinate_abs_le_of_disc hr (hb hp) j
  have hmB := coordinate_abs_le_of_disc hr (hb hm) j
  linarith only [hpv,hmv,hpB,hmB,le_abs_self (p j),neg_le_abs (m j)]

theorem kappa_ge_three_halves : (3/2:ℝ) ≤ kappa := by
  have h : Real.sqrt 2 ≤ 2 := by exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have h' : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hp : (1/2:ℝ) ≤ 1/Real.sqrt 2 := (le_div_iff₀ h').2 (by linarith)
  unfold kappa
  linarith only [hp]

theorem narrow_disc_width_condition {P : Set Plane} {h : Plane→ℝ}
    (hs : IsSupport P h) (hb : disc 1⊆P) (hR : P⊆disc (109/100))
    {v : Plane} (hv : v≠0) :
    ∀ j, h (axis j 1)+h (axis j (-1)) ≤ 2*score h v := by
  intro j
  have hh := kappa_ge_three_halves.trans (kappa_le_score hs hb hv)
  exact (width_le_of_disc (by norm_num) hs hR j).trans (by linarith only [hh])

theorem least_narrow_disc_family_halfside {A : Type*} {P : A→Set Plane} {h : A→Plane→ℝ}
    (hp : ∀ a, Convex ℝ (P a)) (hs : ∀ a, IsSupport (P a) (h a))
    (hin : ∀ a, disc 1⊆P a) (hout : ∀ a, P a⊆disc (109/100))
    (hhalf : ∀ a, ∃ b, P b=(fun x : Plane=> -x) '' (P a))
    (a : A) {v : Plane} (hv : v≠0)
    (hmin : ∀ b w, w≠0 → score (h a) v ≤ score (h b) w) :
    IsLeast {k | FitsFamily P k} (score (h a) v) := by
  exact least_family_halfside_of_score_minimizer hp
    (fun b => ⟨0,interior_mono (hin b) disc_one_interior_zero⟩) hs hhalf a hv hmin
    (narrow_disc_width_condition (hs a) (hin a) (hout a) hv)

end Plane

#print axioms kappa_le_score
#print axioms narrow_disc_width_condition
#print axioms least_narrow_disc_family_halfside

end Cyl8Planar
