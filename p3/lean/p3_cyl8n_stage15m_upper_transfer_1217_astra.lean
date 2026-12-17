import PackLean.TS1.Cyl8Upper
import cyl8n_planar_onecopy_stage15j_1217_astra

/-! P3 §8.4 / CYL8N 15m, construction direction only.
Parameters are the manuscript's W and K (planar half-sides).  There is no
assertion of a spatial minimum or of a maximum capacity. -/

namespace P3Cyl8NUpper15m
open Set PackLean.Formal PackLean.TS1 PackLean.NS5L Cyl8Planar
open scoped Matrix Pointwise

abbrev Plane := Cyl8Planar.Plane

noncomputable def xy (p : E3) : Plane := ![p 0,p 1]
noncomputable def xyz (p : Plane) (z : ℝ) : E3 := !₂[p 0,p 1,z]

@[simp] theorem xy_xyz (p : Plane) (z : ℝ) : xy (xyz p z) = p := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem xyz_xy (p : E3) : xyz (xy p) (p 2) = p := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem xyz_z (p : Plane) (z : ℝ) : xyz p z 2 = z := rfl

/-- The original solid, with all images represented by proper 3D motions. -/
def uprightPrism (P : Set Plane) (L : ℝ) : Set E3 :=
  {p | xy p ∈ P ∧ |p 2| ≤ L / 2}

/-- A reflected planar frame is lifted with the axial sign reversed, so the
three-dimensional motion is still proper. -/
noncomputable def frameMatrix (f : Frame) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![f.1 0, -f.2*f.1 1, 0; f.1 1, f.2*f.1 0, 0; 0, 0, f.2]

theorem frameMatrix_SO (f : Frame) (hf : f ∈ frames) :
    frameMatrix f ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have h : f.1 0 * f.1 0 + f.1 1 * f.1 1 = 1 := by
    have hh : Cyl8Planar.dot f.1 f.1 = 1 := hf.1
    simpa only [Cyl8Planar.dot,Fin.sum_univ_two] using hh
  have hs := frame_sq f hf
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).2 ?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [frameMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith only [h, hs, congrArg (fun b : ℝ => b * f.2^2) h,
        congrArg (fun b : ℝ => b * (f.1 0 * f.1 0 + f.1 1 * f.1 1)) hs]
  · rw [Matrix.det_fin_three]
    simp [frameMatrix]
    nlinarith only [h, hs, congrArg (fun b : ℝ => b * f.2^2) h,
      congrArg (fun b : ℝ => b * (f.1 0 * f.1 0 + f.1 1 * f.1 1)) hs]

noncomputable def liftMotion (f : Frame) (hf : f ∈ frames) (c : Plane) (z : ℝ) : Motion :=
  UpperG.place (frameMatrix f) (UpperG.orth_of_SO (frameMatrix_SO f hf)) (xyz c z)

theorem liftMotion_proper (f : Frame) (hf : f∈frames) (c : Plane) (z : ℝ) :
    IsProper (liftMotion f hf c z) :=
  UpperG.place_proper (frameMatrix_SO f hf) _

theorem liftMotion_xy (f : Frame) (hf : f∈frames) (c : Plane) (z : ℝ) (p : E3) :
    xy (liftMotion f hf c z p) = c + orient f (xy p) := by
  ext i
  unfold liftMotion
  rw [UpperG.place_apply]
  fin_cases i <;> simp [xy,xyz,orient,PolyLP.mv_apply,frameMatrix,Fin.sum_univ_three] <;> ring

theorem liftMotion_z (f : Frame) (hf : f∈frames) (c : Plane) (z : ℝ) (p : E3) :
    liftMotion f hf c z p 2 = f.2 * p 2 + z := by
  unfold liftMotion
  rw [UpperG.place_apply]
  simp [xyz,PolyLP.mv_apply,frameMatrix,Fin.sum_univ_three]

private theorem frame_abs (f : Frame) (hf : f∈frames) : |f.2|=1 := by
  have hs := frame_sq f hf
  exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,hs,one_pow])

def footprint (P : Set Plane) (f : Frame) (c : Plane) : Set Plane :=
  placed c (imageBase P f)

private theorem footprint_mem {P : Set Plane} {f : Frame} {c q : Plane} :
    q ∈ footprint P f c ↔ ∃ p ∈ P, q = c + orient f p := by
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨p,hp,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨_,⟨p,hp,rfl⟩,rfl⟩

/-- The lifted image is exactly the given footprint times the translated
closed vertical interval. This includes both planar orientation signs. -/
theorem liftMotion_mem_iff {P : Set Plane} {L : ℝ} (f : Frame) (hf : f∈frames)
    (c : Plane) (z : ℝ) {q : E3} :
    q ∈ liftMotion f hf c z '' uprightPrism P L ↔
      xy q ∈ footprint P f c ∧ |q 2 - z| ≤ L/2 := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨hp₁,hp₂⟩ := hp
    rw [liftMotion_xy,liftMotion_z,add_sub_cancel_right,abs_mul,frame_abs f hf,one_mul]
    exact ⟨footprint_mem.2 ⟨xy p,hp₁,rfl⟩,hp₂⟩
  · rintro ⟨hp,hz⟩
    obtain ⟨p,hp,hpEq⟩ := footprint_mem.1 hp
    refine ⟨xyz p (f.2*(q 2-z)),⟨by simpa using hp,?_⟩,?_⟩
    · rw [xyz_z,abs_mul,frame_abs f hf,one_mul]
      exact hz
    · have hxy := liftMotion_xy f hf c z (xyz p (f.2*(q 2-z)))
      have hz' := liftMotion_z f hf c z (xyz p (f.2*(q 2-z)))
      rw [xy_xyz,←hpEq] at hxy
      rw [xyz_z,←mul_assoc,←pow_two,frame_sq f hf,one_mul,sub_add_cancel] at hz'
      exact (congrArg₂ xyz hxy hz') |> fun h => by simpa using h

private theorem continuous_xyz {p : ℝ → Plane} {z : ℝ → ℝ}
    (hp : Continuous p) (hz : Continuous z) : Continuous (fun t => xyz (p t) (z t)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun t => p t 0)
    exact (continuous_apply 0).comp hp
  · change Continuous (fun t => p t 1)
    exact (continuous_apply 1).comp hp
  · exact hz

private theorem continuous_hslice (z : ℝ) : Continuous (fun p : Plane => xyz p z) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact continuous_const

/-- Membership in the interior of a placed prism implies membership in the
interiors of the entire footprint and of its vertical interval, even for
nonconvex bases. The proof restricts an open neighbourhood to two slices. -/
theorem planar_axial_of_mem_interior {P : Set Plane} {L : ℝ} (f : Frame) (hf : f∈frames)
    (c : Plane) (z : ℝ) {q : E3}
    (hq : q ∈ interior (liftMotion f hf c z '' uprightPrism P L)) :
    xy q ∈ interior (footprint P f c) ∧ |q 2 - z| < L/2 := by
  let A := liftMotion f hf c z '' uprightPrism P L
  have hs : ∀ y ∈ A, xy y ∈ footprint P f c ∧ |y 2-z| ≤ L/2 :=
    fun _ hy => (liftMotion_mem_iff f hf c z).1 hy
  constructor
  · let H := (fun p : Plane => xyz p (q 2)) ⁻¹' interior A
    have hopen : IsOpen H := isOpen_interior.preimage (continuous_hslice _)
    apply mem_interior_iff_mem_nhds.mpr
    refine Filter.mem_of_superset (hopen.mem_nhds ?_) ?_
    · change xyz (xy q) (q 2) ∈ interior A
      rwa [xyz_xy]
    · intro y hy
      change xyz y (q 2) ∈ interior A at hy
      simpa only [xy_xyz] using (hs _ (interior_subset hy)).1
  · let V := (fun t : ℝ => xyz (xy q) t) ⁻¹' interior A
    have hopen : IsOpen V := isOpen_interior.preimage (continuous_xyz continuous_const continuous_id)
    have him : q 2 ∈ interior (Icc (z-L/2) (z+L/2)) := by
      apply mem_interior_iff_mem_nhds.mpr
      refine Filter.mem_of_superset (hopen.mem_nhds ?_) ?_
      · change xyz (xy q) (q 2) ∈ interior A
        rwa [xyz_xy]
      · intro y hy
        change xyz (xy q) y ∈ interior A at hy
        have h := (hs _ (interior_subset hy)).2
        rw [xyz_z] at h
        exact ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩
    rw [interior_Icc] at him
    exact abs_lt.mpr ⟨by linarith [him.1],by linarith [him.2]⟩

/-- Product packing: each footprint can be copied at all the levels. Closed
wall contact and closed level contact are allowed. The index injection picks
any distinct collection of slots. -/
theorem upright_product_fits {ι β : Type*} {P : Set Plane} {L R : ℝ} (hR : 0<R)
    (f : ι → Frame) (c : ι → Plane) (z : β → ℝ) (hf : ∀ i, f i∈frames)
    (hw : ∀ i, footprint P (f i) (c i) ⊆ box R)
    (hd : ∀ i j, i≠j → Disjoint (interior (footprint P (f i) (c i)))
      (interior (footprint P (f j) (c j))))
    (hz : ∀ a, |z a| + L/2 ≤ R)
    (hs : ∀ a b, a≠b → L ≤ |z a - z b|)
    {n : ℕ} (idx : Fin n → ι × β) (hidx : Function.Injective idx) :
    Fits (uprightPrism P L) cube n (2*R) := by
  let g (a : Fin n) := liftMotion (f (idx a).1) (hf (idx a).1) (c (idx a).1) (z (idx a).2)
  refine ⟨g, fun i => liftMotion_proper (f (idx i).1) (hf (idx i).1) (c (idx i).1) (z (idx i).2), ?_,?_⟩
  · intro i q hq
    obtain ⟨hxy,hvert⟩ := (liftMotion_mem_iff (f (idx i).1) (hf (idx i).1) (c (idx i).1)
      (z (idx i).2)).1 hq
    have hw' := hw (idx i).1 hxy
    have ha : |q 2| ≤ R := calc
      |q 2| = |q 2-z (idx i).2 + z (idx i).2| := by rw [sub_add_cancel]
      _ ≤ |q 2-z (idx i).2|+|z (idx i).2| := abs_add_le _ _
      _ ≤ R := by linarith only [hvert,hz (idx i).2]
    apply mem_smul_cube (by positivity)
    intro j
    rw [show (2:ℝ)*R/2=R by ring]
    fin_cases j
    · exact abs_le.mpr (hw' 0)
    · exact abs_le.mpr (hw' 1)
    · exact ha
  · intro i j hij
    rw [Set.disjoint_left]
    intro q hqi hqj
    obtain ⟨hi,hzi⟩ := planar_axial_of_mem_interior _ _ _ _ hqi
    obtain ⟨hj,hzj⟩ := planar_axial_of_mem_interior _ _ _ _ hqj
    by_cases he : (idx i).1 = (idx j).1
    · have he' : (idx i).2 ≠ (idx j).2 := fun hh => hij (hidx (Prod.ext he hh))
      have hZ : |z (idx i).2-z (idx j).2| ≤ |q 2-z (idx i).2|+|q 2-z (idx j).2| := by
        calc
          _ = |-(q 2-z (idx i).2)+(q 2-z (idx j).2)| := by congr 1; ring
          _ ≤ _ := by simpa only [abs_neg] using
            abs_add_le (-(q 2-z (idx i).2)) (q 2-z (idx j).2)
      linarith only [hZ,hzi,hzj,hs _ _ he']
    · exact (Set.disjoint_left.mp (hd _ _ he)) hi hj

/-- The two-copy planar assumption records actual positions, not just an
infimum or a numerical support estimate. It permits any orthogonal frames. -/
def PairFits (P : Set Plane) (K : ℝ) : Prop :=
  ∃ f : Fin 2 → Frame, ∃ c : Fin 2 → Plane, (∀ i, f i ∈ frames) ∧
    (∀ i, footprint P (f i) (c i) ⊆ box K) ∧
    (∀ i j, i ≠ j → Disjoint (interior (footprint P (f i) (c i)))
      (interior (footprint P (f j) (c j))))

/-- Compatibility with the audited planar optimal-square formalism of 15d. -/
theorem pairFits_iff_fitsFamily {P : Set Plane} {K : ℝ} :
    PairFits P K ↔ FitsFamily (fun f : frames => imageBase P f.val) K := by
  constructor
  · rintro ⟨f,c,hf,hw,hd⟩
    exact ⟨⟨f 0,hf 0⟩,⟨f 1,hf 1⟩,c 0,c 1,hw 0,hw 1,hd 0 1 (by decide)⟩
  · rintro ⟨a,b,c,d,ha,hb,hd⟩
    refine ⟨![a.val,b.val],![c,d],fun i => ?_,fun i => ?_,fun i j hij => ?_⟩
    · fin_cases i
      · exact a.property
      · exact b.property
    · fin_cases i
      · exact ha
      · exact hb
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hd
      · exact hd.symm
      · exact absurd rfl hij

private noncomputable def twoLevels (L : ℝ) : Fin 2 → ℝ := ![-(L/2),L/2]

private theorem twoLevels_abs {L : ℝ} (hL : 0 ≤ L) (a : Fin 2) :
    |twoLevels L a| = L/2 := by
  have hh : 0 ≤ L/2 := by positivity
  fin_cases a <;> simp [twoLevels,abs_of_nonneg hh]

private theorem twoLevels_gap {L : ℝ} (a b : Fin 2) (h : a≠b) :
    L ≤ |twoLevels L a-twoLevels L b| := by
  fin_cases a <;> fin_cases b
  · exact absurd rfl h
  · have h₁ := neg_le_abs (-(L/2)-(L/2))
    change L ≤ |-(L/2)-(L/2)|
    linarith only [h₁]
  · have h₁ := le_abs_self (L/2- -(L/2))
    change L ≤ |L/2- -(L/2)|
    linarith only [h₁]
  · exact absurd rfl h

/-- First regime attainment at edge 2L, from a one-copy planar witness. -/
theorem stack_fits_at_two_L {P : Set Plane} {W L : ℝ} (hL : 0<L) (hWL : W≤L)
    (hP : SingleFits frames P W) : Fits (uprightPrism P L) cube 2 (2*L) := by
  obtain ⟨f,hf,c,hc⟩ := hP
  refine upright_product_fits hL (fun _ : Unit => f) (fun _ => c) (twoLevels L) (fun _ => hf)
    ?_ ?_ ?_ twoLevels_gap (fun i => ((),i)) ?_
  · intro i p hp a
    exact ⟨(neg_le_neg hWL).trans (hc hp a).1,(hc hp a).2.trans hWL⟩
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  · intro a
    rw [twoLevels_abs hL.le]
    linarith
  · intro i j hij
    exact congrArg Prod.snd hij

/-- Middle and final attainments in one statement, valid for every positive
cube half-side R with R≥K and 2R≥L. -/
theorem columns_fit {P : Set Plane} {K L R : ℝ} (hR : 0<R) (hKR : K≤R) (hLR : L≤2*R)
    (hP : PairFits P K) : Fits (uprightPrism P L) cube 2 (2*R) := by
  obtain ⟨f,c,hf,hw,hd⟩ := hP
  refine upright_product_fits hR f c (fun _ : Unit => 0) hf ?_ hd ?_ ?_ (fun i => (i,())) ?_
  · intro i p hp a
    exact ⟨(neg_le_neg hKR).trans (hw i hp a).1,(hw i hp a).2.trans hKR⟩
  · intro a
    simp only [abs_zero,zero_add]
    linarith
  · intro a b hab
    exact absurd (Subsingleton.elim a b) hab
  · intro i j hij
    exact congrArg Prod.fst hij

theorem columns_fit_at_two_K {P : Set Plane} {K L : ℝ} (hK : 0<K) (hL : L≤2*K)
    (hP : PairFits P K) : Fits (uprightPrism P L) cube 2 (2*K) :=
  columns_fit hK le_rfl hL hP

theorem columns_fit_at_L {P : Set Plane} {K L : ℝ} (hL : 0<L) (hKL : 2*K≤L)
    (hP : PairFits P K) : Fits (uprightPrism P L) cube 2 L := by
  have h : Fits (uprightPrism P L) cube 2 (2*(L/2)) :=
    columns_fit (by positivity) (by linarith) (by linarith) hP
  rwa [show (2:ℝ)*(L/2)=L by ring] at h

private def fourSlots : Fin 4 → Fin 2 × Fin 2 := ![(0,0),(0,1),(1,0),(1,1)]

private theorem fourSlots_injective : Function.Injective fourSlots := by decide

/-- At L=K there are at least four at edge 2K, by duplicating both
footprints at the two axial levels. No capacity upper bound is claimed. -/
theorem four_fit_at_K {P : Set Plane} {K : ℝ} (hK : 0<K) (hP : PairFits P K) :
    Fits (uprightPrism P K) cube 4 (2*K) := by
  obtain ⟨f,c,hf,hw,hd⟩ := hP
  refine upright_product_fits hK f c (twoLevels K) hf hw hd ?_ twoLevels_gap fourSlots fourSlots_injective
  intro a
  rw [twoLevels_abs hK.le]
  linarith

/-- The original 15d and 15j definitions of the planar minima can be passed
directly. Actual attainment is the only part of their minimality used. -/
theorem upper_transfer_from_planar_minima {P : Set Plane} {W K : ℝ} (hK : 0<K)
    (hW : IsLeast {w | SingleFits frames P w} W)
    (hPair : IsLeast {k | FitsFamily (fun f : frames => imageBase P f.val) k} K) :
    (∀ L : ℝ, 0<L → W≤L → Fits (uprightPrism P L) cube 2 (2*L)) ∧
    (∀ L : ℝ, L≤2*K → Fits (uprightPrism P L) cube 2 (2*K)) ∧
    (∀ L : ℝ, 2*K≤L → Fits (uprightPrism P L) cube 2 L) ∧
    Fits (uprightPrism P K) cube 4 (2*K) := by
  have hp : PairFits P K := pairFits_iff_fitsFamily.mpr hPair.1
  exact ⟨fun L hL hWL => stack_fits_at_two_L hL hWL hW.1,fun _ h => columns_fit_at_two_K hK h hp,
    fun _ h => columns_fit_at_L (by linarith) h hp,four_fit_at_K hK hp⟩

/-- The same upright prism when the input base is represented in the
Euclidean-space coordinates of the CAP/SIDE modules. -/
theorem uprightPrism_euclidean {P : Set (EuclideanSpace ℝ (Fin 2))} {L : ℝ} {p : E3} :
    p ∈ uprightPrism ((fun q => WithLp.ofLp q) '' P) L ↔
      ∃ q∈P, ∃ t : ℝ, |t| ≤ L/2 ∧ xyz (WithLp.ofLp q) t = p := by
  constructor
  · rintro ⟨⟨q,hq,hxy⟩,hz⟩
    refine ⟨q,hq,p 2,hz,?_⟩
    change WithLp.ofLp q = xy p at hxy
    rw [hxy,xyz_xy]
  · rintro ⟨q,hq,t,ht,rfl⟩
    refine ⟨?_,by simpa only [xyz_z] using ht⟩
    change xy (xyz (WithLp.ofLp q) t)∈ (fun r => WithLp.ofLp r) '' P
    rw [xy_xyz]
    exact ⟨q,hq,rfl⟩

#print axioms frameMatrix_SO
#print axioms liftMotion_mem_iff
#print axioms planar_axial_of_mem_interior
#print axioms upright_product_fits
#print axioms pairFits_iff_fitsFamily
#print axioms stack_fits_at_two_L
#print axioms columns_fit_at_two_K
#print axioms columns_fit_at_L
#print axioms four_fit_at_K
#print axioms upper_transfer_from_planar_minima
#print axioms uprightPrism_euclidean

end P3Cyl8NUpper15m