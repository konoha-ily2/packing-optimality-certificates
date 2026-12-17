import p3_cyl8n_planar_15c3_astra
import p3_cyl8n_stage15i_side_geom_1217_astra
import cyl8n_planar_support_frames_stage15d_1217_astra

/-! CYL8N stage 15l: the actual planar two-copy half-side supplies both
the half-turn lower bound and the mixed-sign directional quotient used in
the spatial CAP/SIDE chart. No central symmetry assumption. -/

namespace P3Cyl8NPlanar15l

open P3Cyl8NSupport15c P3Cyl8NPlanar15c P3Cyl8NSide15i
open PackLean.TS1.WkSide
open Set
open scoped InnerProductSpace

/-- The mixed-sign planar lower bound, including directions having a
zero component. The witness is constructed on the two signed walls and
paired with its half-turn; no support attainment is needed. -/
theorem planarQuotientAt_of_mirror_lower_bound {P : Set E2} {K : ℝ}
    (hP : ∀ q∈P, ‖q‖ ≤ (109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖ ≤ 1 → q∈P)
    (hK : MirrorLowerBound P K) (v : E2) (hv : ‖v‖=1) :
    PlanarQuotientAt K P v := by
  let h (i : Fin 2) := chosenWall (support P (coord i)) (support P (-coord i)) (v i)
  let m : ℝ := |v 0|+|v 1|
  let a := support P v + |v 0| *h 0+|v 1| *h 1
  let k := a/m
  have hv2 : (v 0)^2+(v 1)^2=1 := by
    have hh := congrArg (fun w : ℝ => w^2) hv
    simpa only [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,one_pow] using hh
  have hm : 0 < m := by
    by_contra! hn
    dsimp [m] at hn
    have h0 : |v 0|=0 := by linarith only [hn,abs_nonneg (v 0),abs_nonneg (v 1)]
    have h1 : |v 1|=0 := by linarith only [hn,abs_nonneg (v 0),abs_nonneg (v 1)]
    simp only [abs_eq_zero] at h0 h1
    norm_num [h0,h1] at hv2
  have hmHi : m ≤ 3/2 := by
    have hm2 : m^2 ≤ 2 := by
      dsimp [m]
      nlinarith only [hv2,sq_abs (v 0),sq_abs (v 1),sq_nonneg (|v 0|-|v 1|)]
    by_contra! hn
    have hp := mul_pos (sub_pos.mpr hn) (show 0< m+(3/2:ℝ) by positivity)
    nlinarith only [hm2,hp]
  have hne : P.Nonempty := ⟨0,hBall 0 (by simp)⟩
  have hW (i : Fin 2) :
      (1 ≤ support P (coord i) ∧ support P (coord i) ≤ 109/100) ∧
      (1 ≤ support P (-coord i) ∧ support P (-coord i) ≤ 109/100) := by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · simpa only [coord_norm_eq] using norm_le_support_unit_ball hP hBall (coord i)
    · simpa only [coord_norm_eq,one_mul] using support_le_radius hne hP (coord i)
    · simpa only [norm_neg,coord_norm_eq] using norm_le_support_unit_ball hP hBall (-coord i)
    · simpa only [norm_neg,coord_norm_eq,one_mul] using support_le_radius hne hP (-coord i)
  have hlo (i : Fin 2) : 1 ≤ h i := by
    change 1 ≤ ite (v i<0) _ _
    split
    · exact (hW i).1.1
    · exact (hW i).2.1
  have hvlo : 1 ≤ support P v := by
    simpa only [hv] using norm_le_support_unit_ball hP hBall v
  have hklo : (109/100:ℝ) ≤ k := by
    apply (le_div_iff₀ hm).mpr
    dsimp [a,m]
    dsimp [m] at hmHi
    nlinarith only [hvlo,hmHi,mul_le_mul_of_nonneg_left (hlo 0) (abs_nonneg (v 0)),
      mul_le_mul_of_nonneg_left (hlo 1) (abs_nonneg (v 1))]
  let c : E2 := WithLp.toLp 2 (fun i : Fin 2 => -signChoice (v i)*(k-h i))
  have hc (i : Fin 2) : c i = -signChoice (v i)*(k-h i) := rfl
  have hfit : translate P c ⊆ square k := by
    rintro _ ⟨q,hq,rfl⟩ i
    have hpos : q i ≤ support P (coord i) := by
      simpa only [inner_coord] using inner_le_support hP hq (coord i)
    have hneg : -q i ≤ support P (-coord i) := by
      simpa only [inner_neg_left,inner_coord] using inner_le_support hP hq (-coord i)
    change |c i+q i| ≤ k
    rw [hc]
    apply abs_le.mpr
    by_cases hi : v i<0
    · simp only [h,chosenWall,signChoice,ite_eq_left hi,neg_neg,one_mul]
      constructor <;> linarith only [hpos,hneg,hklo,(hW i).1.2,(hW i).2.2]
    · simp only [h,chosenWall,signChoice,ite_eq_right hi,neg_one_mul]
      constructor <;> linarith only [hpos,hneg,hklo,(hW i).1.2,(hW i).2.2]
  have hfit' : halfTurn (translate P c) ⊆ square k := by
    rintro _ ⟨q,hq,rfl⟩ i
    change |-(q i)| ≤ k
    simpa only [abs_neg] using hfit hq i
  have hprod : k*m=a := div_mul_cancel₀ _ hm.ne'
  have hcoord (i : Fin 2) : (c i)*(v i)= -|v i| *(k-h i) := by
    rw [hc]
    by_cases hi : v i<0
    · simp only [signChoice,ite_eq_left hi,neg_neg,one_mul,abs_of_neg hi]
      ring
    · simp only [signChoice,ite_eq_right hi,abs_of_nonneg (le_of_not_gt hi)]
      ring
  have hcenter : inner ℝ v c= -support P v := by
    rw [PiLp.inner_apply,Fin.sum_univ_two]
    simp only [Real.inner_apply,mul_comm (v 0) (c 0),mul_comm (v 1) (c 1),hcoord]
    dsimp [m,a] at hprod
    nlinarith only [hprod]
  have hsep : ∀ q∈translate P c, inner ℝ v q ≤ 0 := by
    rintro _ ⟨q,hq,rfl⟩
    rw [inner_add_right,hcenter]
    linarith only [inner_le_support hP hq v]
  have hsep' : ∀ q∈halfTurn (translate P c), 0 ≤ inner ℝ v q := by
    rintro _ ⟨q,hq,rfl⟩
    rw [inner_neg_right]
    exact neg_nonneg.mpr (hsep q hq)
  have hvne : v≠0 := by intro hz; simp [hz] at hv
  have hk := hK k c hfit hfit' (disjoint_interiors_of_opposite_halfspaces hvne hsep hsep')
  have hk' := mul_le_mul_of_nonneg_right hk hm.le
  rw [hprod] at hk'
  dsimp [m,a] at hk'
  change (K-h 0)*|v 0|+(K-h 1)*|v 1| ≤ support P v
  nlinarith only [hk']

/-- Euclidean-coordinate and raw-coordinate spaces have the same topology. -/
def encode : E2 ≃ₜ Cyl8Planar.Plane := PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)

private theorem encode_translate (P : Set E2) (c : E2) :
    encode '' (translate P c) = Cyl8Planar.placed (encode c) (encode '' P) := by
  simp only [P3Cyl8NPlanar15c.translate,Cyl8Planar.placed,Set.image_image]
  rfl

private theorem encode_halfTurn (A : Set E2) :
    encode '' (halfTurn A) = (fun x : Cyl8Planar.Plane => -x) '' (encode '' A) := by
  simp only [halfTurn,Set.image_image]
  rfl

private theorem encode_square_subset {A : Set E2} {k : ℝ} (h : A ⊆ square k) :
    encode '' A ⊆ Cyl8Planar.box k := by
  rintro _ ⟨x,hx,rfl⟩ j
  exact abs_le.mp (h hx j)

/-- Apply the stage-15d planar optimum to an E2 representation of one
of its orthogonal images. The second image is the verified half-turn. -/
theorem mirrorLowerBound_of_least_fitsFamily {P : Set E2}
    {B : Set Cyl8Planar.Plane} {K : ℝ}
    (hK : IsLeast {k | Cyl8Planar.FitsFamily
      (fun f : Cyl8Planar.frames => Cyl8Planar.imageBase B f.val) k} K)
    (f : Cyl8Planar.Frame) (hf : f∈Cyl8Planar.frames)
    (hP : encode '' P=Cyl8Planar.imageBase B f) :
    MirrorLowerBound P K := by
  intro k c hc ho hdis
  have hcc := encode_square_subset hc
  have hoo := encode_square_subset ho
  have hdd := Set.disjoint_image_of_injective encode.injective hdis
  rw [encode.image_interior,encode.image_interior] at hdd
  have hA : encode '' (translate P c) = Cyl8Planar.placed (encode c)
      (Cyl8Planar.imageBase B f) := by rw [encode_translate,hP]
  obtain ⟨g,hg,hG⟩ := Cyl8Planar.imageBase_halfturn B f hf
  have hO : encode '' (halfTurn (translate P c)) = Cyl8Planar.placed (-encode c)
      (Cyl8Planar.imageBase B g) := by
    rw [encode_halfTurn,encode_translate,hP,hG,Cyl8Planar.placed_neg_eq_opposite]
    simp only [Cyl8Planar.placed,Cyl8Planar.opposite,Set.image_image]
  rw [hA] at hcc
  rw [hO] at hoo
  rw [hA,hO] at hdd
  apply hK.2
  exact ⟨⟨f,hf⟩,⟨g,hg⟩,encode c,-encode c,hcc,hoo,hdd⟩

/-- End-to-end link from the real two-copy planar optimum to the mixed-sign
quotient at every Euclidean unit normal. -/
theorem planarQuotientAt_of_least_fitsFamily {P : Set E2}
    {B : Set Cyl8Planar.Plane} {K : ℝ}
    (hP : ∀ q∈P, ‖q‖ ≤ (109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖ ≤ 1 → q∈P)
    (hK : IsLeast {k | Cyl8Planar.FitsFamily
      (fun f : Cyl8Planar.frames => Cyl8Planar.imageBase B f.val) k} K)
    (f : Cyl8Planar.Frame) (hf : f∈Cyl8Planar.frames)
    (hE : encode '' P=Cyl8Planar.imageBase B f) (v : E2) (hv : ‖v‖=1) :
    PlanarQuotientAt K P v :=
  planarQuotientAt_of_mirror_lower_bound hP hBall
    (mirrorLowerBound_of_least_fitsFamily hK f hf hE) v hv

/-- Every Euclidean orthogonal image is represented by one of the stage-15d
frames after transporting along the coordinate homeomorphism. -/
theorem image_representation (P : Set E2) (Q : E2 ≃ₗᵢ[ℝ] E2) :
    ∃ f∈Cyl8Planar.frames,
      encode '' (Q '' P)=Cyl8Planar.imageBase (encode '' P) f := by
  let T : E2 ≃ₗ[ℝ] Cyl8Planar.Plane := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
  let g : Cyl8Planar.Plane →ₗ[ℝ] Cyl8Planar.Plane :=
    T.toLinearMap.comp (Q.toLinearMap.comp T.symm.toLinearMap)
  have hdot (u w : E2) : Cyl8Planar.dot (T u) (T w)=inner ℝ u w := by
    rw [PiLp.inner_apply]
    simp only [Cyl8Planar.dot,Real.inner_apply]
    exact Finset.sum_congr rfl (fun _ _ => rfl)
  have hg (x y : Cyl8Planar.Plane) : Cyl8Planar.dot (g x) (g y)=Cyl8Planar.dot x y := by
    change Cyl8Planar.dot (T (Q (T.symm x))) (T (Q (T.symm y)))=_
    rw [hdot,Q.inner_map_map,←hdot,T.apply_symm_apply,T.apply_symm_apply]
  obtain ⟨f,hf,hf'⟩ := Cyl8Planar.frame_represents_dot_preserving_linear g hg
  have hh (q : E2) : encode (Q q)=Cyl8Planar.orient f (encode q) := by
    have hh' := hf' (T q)
    change T (Q (T.symm (T q)))=Cyl8Planar.orient f (T q) at hh'
    rwa [T.symm_apply_apply] at hh'
  refine ⟨f,hf,?_⟩
  simp only [Cyl8Planar.imageBase,Set.image_image,hh]

/-- Both chart premises follow from the same actual planar optimum, for
every orthogonal image used by normalising the spatial cylinder axis. -/
theorem all_frames_of_least_fitsFamily {P : Set E2} {K : ℝ}
    (hP : ∀ q∈P, ‖q‖ ≤ (109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖ ≤ 1 → q∈P)
    (hK : IsLeast {k | Cyl8Planar.FitsFamily (fun f : Cyl8Planar.frames =>
      Cyl8Planar.imageBase (encode '' P) f.val) k} K)
    (Q : E2 ≃ₗᵢ[ℝ] E2) :
    MirrorLowerBound (Q '' P) K ∧
      ∀ v : E2, ‖v‖=1 → PlanarQuotientAt K (Q '' P) v := by
  obtain ⟨f,hf,hE⟩ := image_representation P Q
  have hM := mirrorLowerBound_of_least_fitsFamily hK f hf hE
  refine ⟨hM,fun v hv => planarQuotientAt_of_mirror_lower_bound ?_ ?_ hM v hv⟩
  · rintro _ ⟨w,hw,rfl⟩
    rw [Q.norm_map]
    exact hP w hw
  · intro w hw
    refine ⟨Q.symm w,hBall _ ?_,Q.apply_symm_apply w⟩
    simpa only [Q.symm.norm_map] using hw

#print axioms image_representation
#print axioms all_frames_of_least_fitsFamily

#print axioms planarQuotientAt_of_mirror_lower_bound
#print axioms mirrorLowerBound_of_least_fitsFamily
#print axioms planarQuotientAt_of_least_fitsFamily
end P3Cyl8NPlanar15l
