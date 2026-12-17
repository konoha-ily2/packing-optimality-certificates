import cyl8n_planar_support_compact_stage15d_1217_astra

/-! Parametrizing all planar orthogonal images by a unit first column
and a sign; this also makes the true attained minimum compact. -/
namespace Cyl8Planar
open scoped BigOperators Topology
open Set

abbrev Frame := Plane×ℝ

def frames : Set Frame := circle ×ˢ ({1,-1} : Set ℝ)

def orient (f : Frame) (x : Plane) : Plane := fun j=>
  if j=0 then f.1 0*x 0-f.2*f.1 1*x 1 else f.1 1*x 0+f.2*f.1 0*x 1

def pull (f : Frame) (x : Plane) : Plane := fun j=>
  if j=0 then f.1 0*x 0+f.1 1*x 1 else f.2*(-f.1 1*x 0+f.1 0*x 1)

def orientLinear (f : Frame) : Plane→ₗ[ℝ]Plane where
  toFun := orient f
  map_add' := by
    intro x y
    ext j
    fin_cases j <;> simp [orient,Pi.add_apply] <;> ring
  map_smul' := by
    intro t x
    ext j
    fin_cases j <;> simp [orient,Pi.smul_apply,smul_eq_mul] <;> ring

theorem frames_compact : IsCompact frames := circle_compact.prod ((isCompact_singleton (x := (-1:ℝ))).insert 1)

theorem frames_nonempty : frames.Nonempty := circle_nonempty.prod ⟨1,Set.mem_insert _ _⟩

theorem frame_sq (f : Frame) (hf : f∈frames) : f.2^2=1 := by
  have h : f.2=1 ∨ f.2= -1 := by
    have hh : f.2∈({1,-1} : Set ℝ) := hf.2
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hh
  rcases h with h|h <;> rw [h] <;> norm_num

theorem orient_dot (f : Frame) (hf : f∈frames) (x y : Plane) :
    dot (orient f x) (orient f y)=dot x y := by
  have hx : f.1 0*f.1 0+f.1 1*f.1 1=1 := by
    have H : dot f.1 f.1=1 := hf.1
    simpa only [dot,Fin.sum_univ_two] using H
  calc
    dot (orient f x) (orient f y) =
        (f.1 0*f.1 0+f.1 1*f.1 1)*(x 0*y 0+f.2^2*(x 1*y 1)) := by
      simp [dot,orient,Fin.sum_univ_two]; ring
    _=dot x y := by rw [hx,frame_sq f hf]; simp [dot,Fin.sum_univ_two]

theorem orient_pull_adjoint (f : Frame) (v x : Plane) :
    dot v (orient f x)=dot (pull f v) x := by
  simp [dot,orient,pull,Fin.sum_univ_two]
  ring

theorem orient_pull (f : Frame) (hf : f∈frames) (x : Plane) : orient f (pull f x)=x := by
  have hx : f.1 0*f.1 0+f.1 1*f.1 1=1 := by
    have H : dot f.1 f.1=1 := hf.1
    simpa only [dot,Fin.sum_univ_two] using H
  have hη := frame_sq f hf
  funext j
  fin_cases j
  · calc
      orient f (pull f x) 0 =
        (f.1 0*f.1 0+f.2^2*(f.1 1*f.1 1))*x 0+
          (1-f.2^2)*(f.1 0*f.1 1*x 1) := by simp [orient,pull]; ring
      _ = x 0 := by simp [hη,hx]
  · calc
      orient f (pull f x) 1 =
        (f.1 1*f.1 1+f.2^2*(f.1 0*f.1 0))*x 1+
          (1-f.2^2)*(f.1 0*f.1 1*x 0) := by simp [orient,pull]; ring
      _ = x 1 := by rw [hη,one_mul,add_comm (f.1 1*f.1 1),hx]; ring

theorem frame_represents_dot_preserving_linear (g : Plane→ₗ[ℝ]Plane)
    (hg : ∀ x y, dot (g x) (g y)=dot x y) :
    ∃ f∈frames, ∀ x, g x=orient f x := by
  let a := g (axis 0 1)
  let b := g (axis 1 1)
  let η := a 0*b 1-a 1*b 0
  have Ha : dot a a=1 := by dsimp only [a]; rw [hg,dot_axis]; simp [axis]
  have Hb : dot b b=1 := by dsimp only [b]; rw [hg,dot_axis]; simp [axis]
  have Hab : dot a b=0 := by dsimp only [a,b]; rw [hg,dot_axis]; simp [axis]
  have ha : (a 0)^2+(a 1)^2=1 := by simpa only [dot,Fin.sum_univ_two,pow_two] using Ha
  have hab : a 0*b 0+a 1*b 1=0 := by simpa only [dot,Fin.sum_univ_two] using Hab
  have hη : η^2=1 := by
    calc
      η^2=dot a a*dot b b-(dot a b)^2 := by simp [η,dot,Fin.sum_univ_two]; ring
      _=1 := by rw [Ha,Hb,Hab]; norm_num
  have hηs : η=1 ∨ η= -1 := by
    have h := mul_eq_zero.mp (show (η-1)*(η+1)=0 by nlinarith only [hη])
    exact h.elim (fun h' => Or.inl (by linarith)) (fun h' => Or.inr (by linarith))
  have h0 : b 0= -η*a 1 := by
    dsimp only [η]
    nlinarith only [congrArg (fun t : ℝ=>t*b 0) ha,congrArg (fun t : ℝ=>t*a 0) hab]
  have h1 : b 1=η*a 0 := by
    dsimp only [η]
    nlinarith only [congrArg (fun t : ℝ=>t*b 1) ha,congrArg (fun t : ℝ=>t*a 1) hab]
  refine ⟨(a,η),⟨Ha,by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hηs⟩,?_⟩
  intro x
  have hx : x=x 0 • axis 0 1+x 1 • axis 1 1 := by
    ext j
    fin_cases j <;> simp [axis,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have he : g x=x 0 • a+x 1 • b := by
    calc
      g x=g (x 0 • axis 0 1+x 1 • axis 1 1) := congrArg g hx
      _=_ := by simp only [map_add,map_smul,a,b]
  rw [he]
  ext j
  fin_cases j <;> simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,orient,h0,h1] <;> ring

theorem continuous_pull : Continuous (fun p : Frame×Plane=>pull p.1 p.2) := by
  apply continuous_pi
  intro j
  fin_cases j <;> simp [pull] <;> fun_prop

def imageBase (P : Set Plane) (f : Frame) : Set Plane := orient f '' P

theorem imageBase_support {P : Set Plane} {h : Plane→ℝ} (hs : IsSupport P h) (f : Frame) :
    IsSupport (imageBase P f) (fun v=>h (pull f v)) := by
  intro v
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    rw [orient_pull_adjoint]
    exact (hs (pull f v)).1 x hx
  · obtain ⟨x,hx,hv⟩ := (hs (pull f v)).2
    exact ⟨orient f x,⟨x,hx,rfl⟩,(orient_pull_adjoint f v x).trans hv⟩

theorem imageBase_convex {P : Set Plane} (hc : Convex ℝ P) (f : Frame) :
    Convex ℝ (imageBase P f) := hc.linear_image (orientLinear f)

theorem imageBase_outer_disc {P : Set Plane} {R : ℝ} (hP : P⊆disc R)
    {f : Frame} (hf : f∈frames) : imageBase P f⊆disc R := by
  rintro _ ⟨x,hx,rfl⟩
  change dot (orient f x) (orient f x) ≤ R^2
  rw [orient_dot f hf]
  exact hP hx

theorem imageBase_inner_disc {P : Set Plane} {R : ℝ} (hP : disc R⊆P)
    {f : Frame} (hf : f∈frames) : disc R⊆imageBase P f := by
  intro x hx
  have h : pull f x∈disc R := by
    change dot (pull f x) (pull f x) ≤ R^2
    rw [←orient_dot f hf,orient_pull f hf]
    exact hx
  exact ⟨pull f x,hP h,orient_pull f hf x⟩

theorem imageBase_halfturn (P : Set Plane) (f : Frame) (hf : f∈frames) :
    ∃ f'∈frames, imageBase P f'=(fun x : Plane=> -x) '' imageBase P f := by
  let f' : Frame := (-f.1,f.2)
  have hf' : f'∈frames := by
    refine ⟨?_,hf.2⟩
    have hh : dot f.1 f.1=1 := hf.1
    simpa only [f',circle,Set.mem_ofPred_eq,dot,Pi.neg_apply,neg_mul_neg] using hh
  have H (x : Plane) : orient f' x= -orient f x := by
    ext j
    fin_cases j <;> simp [f',orient,Pi.neg_apply] <;> ring
  refine ⟨f',hf',?_⟩
  simp only [imageBase,Set.image_image,H]

/-- Formula of §8.2 on the full family of rotating/reflected planar copies.
The optimizer itself is realized; support data are obtained by compactness. -/
theorem orthogonal_image_score_attained {P : Set Plane}
    (hP : IsCompact P) (hp : Convex ℝ P)
    (hin : disc 1⊆P) (hout : P⊆disc (109/100)) :
    ∃ h : Plane→ℝ, IsSupport P h ∧
    ∃ f∈frames, ∃ v∈circle,
      (∀ b∈frames, ∀ w∈circle, score (fun u=>h (pull f u)) v ≤ score (fun u=>h (pull b u)) w) ∧
      IsLeast {k | FitsFamily (fun a : frames => imageBase P a.val) k}
        (score (fun u=>h (pull f u)) v) := by
  have hn : P.Nonempty := ⟨0,hin (interior_subset disc_one_interior_zero)⟩
  obtain ⟨h,hs⟩ := compact_support_exists hP hn
  let h' : Frame→Plane→ℝ := fun f u=>h (pull f u)
  have hs' (f : Frame) : IsSupport (imageBase P f) (h' f) := imageBase_support hs f
  have hh : Continuous h := continuous_support_of_coordinate_bound hs
    (by norm_num : (0:ℝ) ≤ 109/100)
    (fun q hq j=>coordinate_abs_le_of_disc (by norm_num) (hout hq) j)
  have hhc : Continuous (fun x : Frame×Plane=>h' x.1 x.2) := hh.comp continuous_pull
  obtain ⟨f,hf,v,hv,hmin⟩ := exists_score_minimizer_on_compact_family
    (P:=imageBase P) frames_compact frames_nonempty (fun f _=>hs' f) hhc
  refine ⟨h,hs,f,hf,v,hv,?_,?_⟩
  · exact fun b hb w hw=>hmin b hb w (circle_nonzero hw)
  · have hHalf (a : frames) : ∃ b : frames, imageBase P b.val=(fun x : Plane=> -x) '' imageBase P a.val := by
      obtain ⟨b,hb,he⟩ := imageBase_halfturn P a.val a.property
      exact ⟨⟨b,hb⟩,he⟩
    exact least_narrow_disc_family_halfside
      (P := fun a : frames=>imageBase P a.val) (h := fun a u=>h' a.val u)
      (fun a=>imageBase_convex hp a.val) (fun a=>hs' a.val)
      (fun a=>imageBase_inner_disc hin a.property)
      (fun a=>imageBase_outer_disc hout a.property) hHalf
      ⟨f,hf⟩ (circle_nonzero hv) (fun b w hw=>hmin b.val b.property w hw)

#print axioms frame_represents_dot_preserving_linear
#print axioms imageBase_halfturn
#print axioms orthogonal_image_score_attained

def properFrames : Set Frame := circle ×ˢ ({1} : Set ℝ)

def mirror (x : Plane) : Plane := fun j=> if j=0 then x j else -x j

theorem mirror_involutive : Function.Involutive mirror := by
  intro x
  ext j
  by_cases H : j=0 <;> simp [mirror,H]

def mirrorHomeo : Plane≃ₜPlane where
  toFun := mirror
  invFun := mirror
  left_inv := mirror_involutive
  right_inv := mirror_involutive
  continuous_toFun := by
    apply continuous_pi
    intro j
    by_cases H : j=0
    · simpa [mirror,H] using (continuous_apply j : Continuous fun x : Plane=>x j)
    · simpa [mirror,H] using (continuous_apply j : Continuous fun x : Plane=>x j).neg
  continuous_invFun := by
    apply continuous_pi
    intro j
    by_cases H : j=0
    · simpa [mirror,H] using (continuous_apply j : Continuous fun x : Plane=>x j)
    · simpa [mirror,H] using (continuous_apply j : Continuous fun x : Plane=>x j).neg

theorem mirror_add (x y : Plane) : mirror (x+y)=mirror x+mirror y := by
  ext j
  by_cases H : j=0 <;> simp [mirror,H,Pi.add_apply,add_comm]

theorem mirror_neg (x : Plane) : mirror (-x)= -mirror x := by
  ext j
  by_cases H : j=0 <;> simp [mirror,H,Pi.neg_apply]

theorem mirror_box {x : Plane} {k : ℝ} (h : x∈box k) : mirror x∈box k := by
  intro j
  have hj := h j
  by_cases H : j=0
  · simpa only [mirror,ite_eq_left H] using hj
  · simp only [mirror,ite_eq_right H]
    exact ⟨by linarith only [hj.2],by linarith only [hj.1]⟩

theorem dot_mirror_self (x : Plane) : dot (mirror x) (mirror x)=dot x x := by
  simp [dot,Fin.sum_univ_two,mirror]

def mirrorFrame (f : Frame) : Frame := (mirror f.1,-f.2)

theorem mirrorFrame_proper (f : Frame) (hf : f∈frames) (hη : f.2= -1) :
    mirrorFrame f∈properFrames := by
  refine ⟨?_,?_⟩
  · have h : dot f.1 f.1=1 := hf.1
    change dot (mirror f.1) (mirror f.1)=1
    rwa [dot_mirror_self]
  · change -f.2∈({1} : Set ℝ); simp [hη]

theorem mirror_orient (f : Frame) (x : Plane) :
    mirror (orient f x)=orient (mirrorFrame f) x := by
  ext j
  fin_cases j <;> simp [mirror,mirrorFrame,orient]
  all_goals ring

theorem mirror_image_placed (P : Set Plane) (f : Frame) (c : Plane) :
    mirror '' placed c (imageBase P f)=
      placed (mirror c) (imageBase P (mirrorFrame f)) := by
  simp only [placed,imageBase,Set.image_image,mirror_add,mirror_orient]

theorem mirror_image_opposite (P : Set Plane) (f : Frame) (c : Plane) :
    mirror '' opposite c (imageBase P f)=
      opposite (mirror c) (imageBase P (mirrorFrame f)) := by
  simp only [opposite,imageBase,Set.image_image,mirror_neg,mirror_add,mirror_orient]

theorem mirror_pair_fits {P : Set Plane} {f : Frame} {c : Plane} {k : ℝ}
    (hc : placed c (imageBase P f)⊆box k) (hd : opposite c (imageBase P f)⊆box k)
    (hdis : Disjoint (interior (placed c (imageBase P f))) (interior (opposite c (imageBase P f)))) :
    placed (mirror c) (imageBase P (mirrorFrame f))⊆box k ∧
    opposite (mirror c) (imageBase P (mirrorFrame f))⊆box k ∧
    Disjoint (interior (placed (mirror c) (imageBase P (mirrorFrame f))))
      (interior (opposite (mirror c) (imageBase P (mirrorFrame f)))) := by
  rw [←mirror_image_placed,←mirror_image_opposite]
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact mirror_box (hc hx)
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact mirror_box (hd hx)
  change Disjoint (interior (mirrorHomeo '' placed c (imageBase P f)))
    (interior (mirrorHomeo '' opposite c (imageBase P f)))
  rw [←mirrorHomeo.image_interior,←mirrorHomeo.image_interior]
  exact Disjoint.image hdis mirrorHomeo.injective.injOn (Set.subset_univ _) (Set.subset_univ _)

theorem proper_halfturn (f : Frame) (hf : f∈properFrames) (P : Set Plane) :
    ∃ b∈properFrames, imageBase P b=(fun x : Plane=> -x) '' imageBase P f := by
  let b : Frame := (-f.1,f.2)
  have hb : b∈properFrames := by
    refine ⟨?_,hf.2⟩
    have H : dot f.1 f.1=1 := hf.1
    simpa only [b,circle,Set.mem_ofPred_eq,dot,Pi.neg_apply,neg_mul_neg] using H
  have H (x : Plane) : orient b x= -orient f x := by
    ext j
    fin_cases j <;> simp [b,orient,Pi.neg_apply] <;> ring
  refine ⟨b,hb,?_⟩
  simp only [imageBase,Set.image_image,H]

theorem proper_pair_of_opposites {P : Set Plane} {f : Frame} (hf : f∈properFrames)
    {c : Plane} {k : ℝ}
    (hc : placed c (imageBase P f)⊆box k) (hd : opposite c (imageBase P f)⊆box k)
    (hdis : Disjoint (interior (placed c (imageBase P f))) (interior (opposite c (imageBase P f)))) :
    FitsFamily (fun a : properFrames=>imageBase P a.val) k := by
  obtain ⟨b,hb,H⟩ := proper_halfturn f hf P
  have H' : placed (-c) (imageBase P b)=opposite c (imageBase P f) := by
    rw [H,placed_neg_eq_opposite]
  exact ⟨⟨f,hf⟩,⟨b,hb⟩,c,-c,hc,by rwa [H'],by rwa [H']⟩

/-- An exact optimizer always gives a proper pair, even if the minimizing
support frame initially contains a reflection. -/
theorem proper_fit_at_frame_score {P : Set Plane} {h : Plane→ℝ}
    (hs : IsSupport P h) (hin : disc 1⊆P) (hout : P⊆disc (109/100))
    {f : Frame} (hf : f∈frames) {v : Plane} (hv : v≠0) :
    FitsFamily (fun a : properFrames=>imageBase P a.val) (score (fun u=>h (pull f u)) v) := by
  obtain ⟨c,hc,hd,hdis⟩ := exact_opposite_translation (imageBase_support hs f) hv
    (narrow_disc_width_condition (imageBase_support hs f)
      (imageBase_inner_disc hin hf) (imageBase_outer_disc hout hf) hv)
  have h : f.2=1 ∨ f.2= -1 := by
    have hh : f.2∈({1,-1} : Set ℝ) := hf.2
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hh
  rcases h with h | h
  · have hp : f∈properFrames := ⟨hf.1,Set.mem_singleton_iff.mpr h⟩
    exact proper_pair_of_opposites hp hc hd hdis
  · obtain ⟨hmc,hmd,hmdis⟩ := mirror_pair_fits hc hd hdis
    exact proper_pair_of_opposites (mirrorFrame_proper f hf h) hmc hmd hmdis

#print axioms proper_fit_at_frame_score


theorem properFrames_subset_frames : properFrames⊆frames := by
  intro f hf
  have h : f.2∈({1} : Set ℝ) := hf.2
  exact ⟨hf.1,Set.mem_insert_iff.mpr (Or.inl (Set.mem_singleton_iff.mp h))⟩

theorem fit_proper_to_all {P : Set Plane} {k : ℝ}
    (hp : FitsFamily (fun a : properFrames=>imageBase P a.val) k) :
    FitsFamily (fun a : frames=>imageBase P a.val) k := by
  obtain ⟨a,b,c,d,hc,hd,hab⟩ := hp
  exact ⟨⟨a.val,properFrames_subset_frames a.property⟩,
    ⟨b.val,properFrames_subset_frames b.property⟩,c,d,hc,hd,hab⟩

/-- The half-side minimization over all orthogonal images is attained,
and the same half-side is attained with proper planar rotations only. -/
theorem planar_support_formula_proper_and_all {P : Set Plane}
    (hP : IsCompact P) (hp : Convex ℝ P)
    (hin : disc 1⊆P) (hout : P⊆disc (109/100)) :
    ∃ h : Plane→ℝ, IsSupport P h ∧ ∃ f∈frames, ∃ v∈circle,
      (∀ b∈frames, ∀ w∈circle,
        score (fun u=>h (pull f u)) v ≤ score (fun u=>h (pull b u)) w) ∧
      IsLeast {k | FitsFamily (fun a : frames=>imageBase P a.val) k}
        (score (fun u=>h (pull f u)) v) ∧
      IsLeast {k | FitsFamily (fun a : properFrames=>imageBase P a.val) k}
        (score (fun u=>h (pull f u)) v) := by
  obtain ⟨h,hs,f,hf,v,hv,hm,hAll⟩ := orthogonal_image_score_attained hP hp hin hout
  refine ⟨h,hs,f,hf,v,hv,hm,hAll,?_,?_⟩
  · exact proper_fit_at_frame_score hs hin hout hf (circle_nonzero hv)
  · intro k hk
    exact hAll.2 (fit_proper_to_all hk)

#print axioms planar_support_formula_proper_and_all

end Cyl8Planar
