import PackLean.TS1.Cyl8FourthCapacity
import p3_cyl8n_stage15p_full_origin_1217_astra

/-! CYL8N 15s: upper bounds on capacity in the two tall ranges of §8.4.
The middle-range proof uses a finite set of twelve directions in place of a
spherical-area argument.  Five distinct directions per fitted copy enter
its interior, so pairwise-disjoint interiors rule out three copies. -/

namespace P3Cyl8NCapacity15s

open Set PackLean.Formal PackLean.TS1 PackLean.NS5L
open P3Cyl8NSupport15c P3Cyl8NMotion15c P3Cyl8NPlacement15p P3Cyl8NPlacementFull
open scoped Pointwise

noncomputable def baseOf (p : E3) : E2 := !₂[p 0,p 1]

private theorem upright_rebuild (p : E3) : horizontal (baseOf p) + p 2 • vertical = p := by
  ext i
  fin_cases i <;> simp [horizontal,baseOf,vertical]

private theorem upright_mem_iff {P : Set E2} {L : ℝ} {p : E3} :
    p∈UprightPrism L P ↔ baseOf p∈P ∧ |p 2|≤L/2 := by
  constructor
  · rintro ⟨⟨u,t⟩,⟨hu,ht⟩,rfl⟩
    have hq : baseOf (horizontal u+t • vertical)=u := by
      ext i
      fin_cases i <;> simp [horizontal,baseOf,vertical]
    have hz : (horizontal u+t • vertical) 2=t := by simp [horizontal,vertical]
    rw [hq,hz]
    exact ⟨hu,abs_le.mpr ht⟩
  · rintro ⟨hu,ht⟩
    exact ⟨(baseOf p,p 2),⟨hu,abs_le.mp ht⟩,upright_rebuild p⟩

private theorem baseOf_continuous : Continuous baseOf := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0)
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1)

private theorem upright_interior {P : Set E2} {L : ℝ} {p : E3}
    (hp : baseOf p∈interior P) (hz : |p 2|<L/2) : p∈interior (UprightPrism L P) := by
  let A := baseOf ⁻¹' interior P
  let B := (fun q : E3 => |q 2|) ⁻¹' Iio (L/2)
  have ha : IsOpen A := isOpen_interior.preimage baseOf_continuous
  have hb : IsOpen B := isOpen_Iio.preimage
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).abs)
  have hSub : A ∩ B ⊆ UprightPrism L P := by
    rintro q ⟨hq₁,hq₂⟩
    exact upright_mem_iff.2 ⟨interior_subset hq₁,le_of_lt hq₂⟩
  exact interior_maximal hSub (ha.inter hb) ⟨hp,hz⟩

theorem upright_unit_core {P : Set E2} {L : ℝ}
    (hBall : ∀ q : E2, ‖q‖≤1 → q∈P) : FourthCore (UprightPrism L P) 1 L := by
  intro x hxy hz
  apply upright_mem_iff.2
  refine ⟨hBall _ ((sq_le_sq₀ (norm_nonneg _) zero_le_one).1 ?_),hz⟩
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  exact hxy

theorem final_capacity_upper {P : Set E2} {L : ℝ} {n : ℕ}
    (hBall : ∀ q : E2, ‖q‖≤1 → q∈P) (hL : 1≤L/2) (hT : L≤cyl8LongThreshold 1)
    (hFit : FitsRefl (UprightPrism L P) cube n L) : n≤2 :=
  cyl8_fourth_capacity_upper (by norm_num) hL hT (upright_unit_core hBall) hFit

/-- Index the twelve vectors with one zero coordinate and two signed unit
coordinates. Cyclic order assigns the two signs unambiguously. -/
abbrev Direction := Fin 3 × Bool × Bool

def dirComponent (d : Direction) (i : Fin 3) : Option Bool :=
  if i=d.1 then none else if i=d.1+1 then some d.2.1 else some d.2.2

noncomputable def realSign (b : Bool) : ℝ := if b then 1 else -1

noncomputable def dirVec (d : Direction) : E3 :=
  WithLp.toLp 2 (fun i => (dirComponent d i).elim 0 realSign)

/-- With axial coordinate a, radial coordinates b=a+1, c=a+2, choose
±ea+sb eb, ±ea+sc ec, and sb eb+sc ec. -/
def fiveDirs (a : Fin 3) (sb sc : Bool) : Fin 5 → Direction :=
  ![(a+2,true,sb),(a+2,false,sb),(a+1,sc,true),(a+1,sc,false),(a,sb,sc)]

private theorem fiveDirs_inj : ∀ a sb sc, Function.Injective (fiveDirs a sb sc) := by
  decide

private theorem dir_transverse : ∀ (a : Fin 3) (sb sc : Bool) (k : Fin 5) (j : Fin 3), j≠a →
    dirComponent (fiveDirs a sb sc k) j=none ∨
      dirComponent (fiveDirs a sb sc k) j=some (if j=a+1 then sb else sc) := by
  decide

def Inward (A : Set E3) (d : Direction) : Prop :=
  ∃ ε : ℝ, 0<ε ∧ ∀ t : ℝ, 0<t → t<ε → t • dirVec d ∈ interior A

/-- Three interior-disjoint pieces cannot each claim five of twelve
directions. Equality of codes suffices; injectivity of their map to E3 is
not needed for the argument. -/
theorem capacity_of_five_dirs {n : ℕ} (A : Fin n → Set E3)
    (hd : ∀ i j, i≠j → Disjoint (interior (A i)) (interior (A j)))
    (hw : ∀ i, ∃ (a : Fin 3) (sb sc : Bool), ∀ k, Inward (A i) (fiveDirs a sb sc k)) : n≤2 := by
  classical
  by_contra! hn
  let inc : Fin 3 → Fin n := Fin.castLE (by omega)
  have hinj : Function.Injective inc := Fin.castLE_injective _
  choose a sb sc h using hw
  let D : Fin 3 × Fin 5 → Direction := fun ij => fiveDirs (a (inc ij.1)) (sb (inc ij.1)) (sc (inc ij.1)) ij.2
  have hD : Function.Injective D := by
    rintro ⟨i,k⟩ ⟨j,l⟩ (he : D (i,k)=D (j,l))
    have heq : i=j := by
      by_contra hn
      obtain ⟨ε,hε,hk⟩ := h (inc i) k
      obtain ⟨δ,hδ,hl⟩ := h (inc j) l
      let t := min ε δ/2
      have hp : 0<t := half_pos (lt_min hε hδ)
      have hmin : t < min ε δ := half_lt_self (lt_min hε hδ)
      have hti := hk t hp (hmin.trans_le (min_le_left _ _))
      have htj := hl t hp (hmin.trans_le (min_le_right _ _))
      change fiveDirs (a (inc i)) (sb (inc i)) (sc (inc i)) k=
        fiveDirs (a (inc j)) (sb (inc j)) (sc (inc j)) l at he
      rw [he] at hti
      exact Set.disjoint_left.mp (hd _ _ (fun h' => hn (hinj h'))) hti htj
    subst j
    exact Prod.ext rfl (fiveDirs_inj _ _ _ he)
  have hcard := Fintype.card_le_of_injective D hD
  norm_num [Fintype.card_prod] at hcard

private theorem transverse_delta {c : ℝ} (hc : |c|≤(77/100:ℝ)) (d : Option Bool)
    (hd : d=none ∨ d=some (decide (0≤c))) :
    |c-(1/2:ℝ)*d.elim 0 realSign|≤(77/100:ℝ) := by
  rcases hd with rfl | rfl
  · simpa using hc
  · by_cases hz : 0≤c
    · simp [realSign,hz]
      exact abs_le.mpr ⟨by linarith,by linarith [(abs_le.mp hc).2]⟩
    · simp [realSign,hz]
      exact abs_le.mpr ⟨by linarith [(abs_le.mp hc).1],by linarith⟩

private theorem transverse_delta_strong {c : ℝ} (hc : |c|≤(77/100:ℝ)) :
    |c-(1/2:ℝ)*realSign (decide (0≤c))|≤(1/2:ℝ) := by
  by_cases hz : 0≤c
  · simp [realSign,hz]
    exact abs_le.mpr ⟨by linarith,by linarith [(abs_le.mp hc).2]⟩
  · simp [realSign,hz]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hc).1],by linarith⟩

private theorem nonzero_transverse_of_five : ∀ (a : Fin 3) (sb sc : Bool) (k : Fin 5),
    dirComponent (fiveDirs a sb sc k) (a+1)≠none ∨
      dirComponent (fiveDirs a sb sc k) (a+2)≠none := by
  decide

private theorem two_coords_sum (a : Fin 3) (f : Fin 3 → ℝ) :
    (∑ j : Fin 3, if j=a then 0 else f j^2) = (f (a+1))^2+(f (a+2))^2 := by
  fin_cases a <;> simp [Fin.sum_univ_three,add_comm]

private theorem sq_bound {x b : ℝ} (h : |x|≤b) : x^2≤b^2 := by
  have h' := pow_le_pow_left₀ (abs_nonneg x) h 2
  rwa [sq_abs] at h'

/-- At the transverse projection of 1/2 of each direction, at least one
coordinate offset is ≤1/2, and the other is at most .77. -/
theorem fiveDirs_radial {c : E3} (a : Fin 3) (hc : ∀ j, j≠a → |c j|≤(77/100:ℝ))
    (k : Fin 5) :
    let d := fiveDirs a (decide (0≤c (a+1))) (decide (0≤c (a+2))) k
    (∑ j : Fin 3, if j=a then 0 else (c j-((1/2:ℝ) • dirVec d) j)^2) < 1 := by
  let d := fiveDirs a (decide (0≤c (a+1))) (decide (0≤c (a+2))) k
  change (∑ j : Fin 3, if j=a then 0 else (c j-((1/2:ℝ) • dirVec d) j)^2)<1
  have ne₁ : ∀ a : Fin 3, a+1≠a := by decide
  have ne₂ : ∀ a : Fin 3, a+2≠a := by decide
  have ne₂₁ : ∀ a : Fin 3, a+2≠a+1 := by decide
  have hh₁ := dir_transverse a (decide (0≤c (a+1))) (decide (0≤c (a+2))) k (a+1) (ne₁ a)
  have hh₂ := dir_transverse a (decide (0≤c (a+1))) (decide (0≤c (a+2))) k (a+2) (ne₂ a)
  rw [ite_eq_left rfl] at hh₁
  rw [ite_eq_right (ne₂₁ a)] at hh₂
  have bb₁ := transverse_delta (hc _ (ne₁ a)) _ hh₁
  have bb₂ := transverse_delta (hc _ (ne₂ a)) _ hh₂
  have has := nonzero_transverse_of_five a (decide (0≤c (a+1))) (decide (0≤c (a+2))) k
  change dirComponent d (a+1)≠none ∨ dirComponent d (a+2)≠none at has
  rw [two_coords_sum]
  change (c (a+1)-(1/2:ℝ)*(dirComponent d (a+1)).elim 0 realSign)^2+
    (c (a+2)-(1/2:ℝ)*(dirComponent d (a+2)).elim 0 realSign)^2<1
  rcases has with he | he
  · rw [hh₁.resolve_left he]
    have hs := transverse_delta_strong (hc _ (ne₁ a))
    calc
      _ ≤ (1/2:ℝ)^2+(77/100:ℝ)^2 := add_le_add (sq_bound hs) (sq_bound bb₂)
      _ < 1 := by norm_num
  · rw [hh₂.resolve_left he]
    have hs := transverse_delta_strong (hc _ (ne₂ a))
    calc
      _ ≤ (77/100:ℝ)^2+(1/2:ℝ)^2 := add_le_add (sq_bound bb₁) (sq_bound hs)
      _ < 1 := by norm_num

/-- A direction whose half-step projects into the interior of the unit disk
enters the full prism for all sufficiently small positive steps, if the
origin is in the full prism and strictly between its caps.  The origin need
not itself be in the inscribed disk. -/
theorem inward_of_radial_test {P : Set E2} {L : ℝ}
    (hC : Convex ℝ P) (hBall : ∀ q : E2, ‖q‖≤1 → q∈P)
    (g : Motion) (a : Fin 3) (hAx : |rotMat g a 2|=1)
    (h0 : (0:E3)∈g '' UprightPrism L P) (h0ax : |(g.symm 0) 2|<L/2)
    (d : Direction)
    (hRad : (∑ j : Fin 3, if j=a then 0 else (g 0 j-((1/2:ℝ) • dirVec d) j)^2)<1) :
    Inward (g '' UprightPrism L P) d := by
  let p (t : ℝ) := g.symm (t • dirVec d)
  let q (t : ℝ) := baseOf (p t)
  have hq0 : q 0∈P := by
    obtain ⟨w,hw,hwg⟩ := h0
    have hw' : g.symm 0=w := by rw [←hwg,g.symm_apply_apply]
    simpa only [q,p,zero_smul,hw'] using (upright_mem_iff.1 hw).1
  have hq1 : q (1/2)∈interior P := by
    obtain ⟨_,h₁⟩ := cyl8_inverse_point_measure g ((1/2:ℝ) • dirVec d)
    have h₂ := (cyl8_fourth_axis_measures (a := fun j => rotMat g j 2)
      (rotMat_col_sq g 2) hAx (fun j => g 0 j-((1/2:ℝ) • dirVec d) j)).2
    rw [h₁] at h₂
    change (p (1/2) 0)^2+(p (1/2) 1)^2 = _ at h₂
    have hr : ‖q (1/2)‖<1 := by
      apply (sq_lt_sq₀ (norm_nonneg _) zero_le_one).1
      rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,one_pow]
      change (p (1/2) 0)^2+(p (1/2) 1)^2<1
      rwa [h₂]
    have hb : {w : E2 | ‖w‖<1} ⊆ P := fun w hw => hBall w (le_of_lt hw)
    exact interior_maximal hb (isOpen_lt continuous_norm continuous_const) hr
  have hp (t : ℝ) : p t = t • g.symm.linearIsometryEquiv (dirVec d) + g.symm 0 := by
    change g.symm (t • dirVec d) = _
    rw [motion_apply]
    change g.symm.linearIsometryEquiv (t • dirVec d) + g.symm 0 = _
    rw [map_smul]
  have hq (t : ℝ) : q t = (1-2*t) • q 0+(2*t) • q (1/2) := by
    ext j
    fin_cases j <;>
      change p t _ = (1-2*t)*p 0 _+ (2*t)*p (1/2) _ <;>
      rw [hp t,hp 0,hp (1/2)] <;> simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] <;> ring
  have hcont : Continuous (fun t : ℝ => |p t 2|) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp
      (g.symm.continuous.comp (continuous_id.smul continuous_const))).abs
  let Z := {t : ℝ | |p t 2|<L/2}
  have hZ : IsOpen Z := isOpen_lt hcont continuous_const
  have h0Z : (0:ℝ)∈Z := by simpa only [Z,mem_ofPred_eq,p,zero_smul] using h0ax
  obtain ⟨ε,hε,hn⟩ := Metric.mem_nhds_iff.1 (hZ.mem_nhds h0Z)
  refine ⟨min ε (1/2),lt_min hε (by norm_num),fun t ht hte => ?_⟩
  have hh : t∈Z := hn (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
    exact hte.trans_le (min_le_left _ _))
  have hq' : q t∈interior P := by
    rw [hq]
    apply hC.combo_self_interior_mem_interior hq0 hq1
    · have ht' := hte.trans_le (min_le_right ε (1/2))
      linarith
    · positivity
    · ring
  have hi := upright_interior hq' hh
  exact interior_maximal (Set.image_mono interior_subset)
    (g.toHomeomorph.isOpenMap _ isOpen_interior) ⟨p t,hi,g.apply_symm_apply _⟩

/-- The conditional geometric part: axes need not be the same across pieces. -/
theorem middle_capacity_given_axes {P : Set E2} {K L : ℝ} {n : ℕ}
    (hC : Convex ℝ P) (hBall : ∀ q : E2, ‖q‖≤1 → q∈P) (hK : 0<K)
    (hKL : K<L) (hKhi : K≤(177/100:ℝ))
    (g : Fin n → Motion) (hf : ∀ i, g i '' UprightPrism L P ⊆ (2*K) • cube)
    (hd : ∀ i j, i≠j → Disjoint (interior (g i '' UprightPrism L P))
      (interior (g j '' UprightPrism L P)))
    (hz : ∀ i, (0:E3)∈g i '' UprightPrism L P)
    (ha : ∀ i, ∃ a : Fin 3, |rotMat (g i) a 2|=1) : n≤2 := by
  have hL : 0<L := hK.trans hKL
  apply capacity_of_five_dirs _ hd
  intro i
  let m := g i
  obtain ⟨a,ha⟩ := ha i
  change |rotMat m a 2|=1 at ha
  have hn := rotMat_col_sq m 2
  have hwall (j : Fin 3) : |m 0 j|+cyl8Width 1 L (rotMat m j 2)≤K := by
    have := cyl8_free_box hL.le (show 0≤2*K by positivity) (upright_unit_core hBall) m (hf i) j
    linarith
  have hcentre (j) (hj : j≠a) : |m 0 j|≤(77/100:ℝ) := by
    have h := hwall j
    have e := cyl8_fourth_axis_zero (a := fun k => rotMat m k 2) hn ha hj
    rw [cyl8Width,e] at h
    norm_num at h
    linarith
  have hcentre_ax : |m 0 a|<L/2 := by
    have h := hwall a
    have ee := congrArg (fun v : ℝ => v^2) ha
    rw [sq_abs,one_pow] at ee
    rw [cyl8Width,ha,ee] at h
    norm_num at h
    linarith
  have h0ax : |(m.symm 0) 2|<L/2 := by
    obtain ⟨e,_⟩ := cyl8_inverse_origin_measure m
    obtain ⟨e',_⟩ := cyl8_fourth_axis_measures (a := fun j => rotMat m j 2) hn ha (fun j => m 0 j)
    rw [e,abs_neg] at e'
    rwa [e']
  refine ⟨a,decide (0 ≤ m 0 (a+1)),decide (0 ≤ m 0 (a+2)),fun k => ?_⟩
  exact inward_of_radial_test hC hBall m a ha (hz i) h0ax _ (fiveDirs_radial a hcentre k)

/-- The full middle-regime upper bound, with the actual planar minimum K.
No use of the lower minimization theorem of stage 15r. -/
theorem middle_capacity_upper {P : Set E2} {K L : ℝ} {n : ℕ}
    (hP : ∀ q∈P, ‖q‖≤(109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖≤1 → q∈P)
    (hC : Convex ℝ P) (hClosed : IsClosed P)
    (hK : IsLeast {k | Cyl8Planar.FitsFamily (fun f : Cyl8Planar.frames =>
      Cyl8Planar.imageBase (P3Cyl8NPlanar15l.encode '' P) f.val) k} K)
    (hKlo : 17/10≤K) (hKhi : K≤1763/1000) (hKL : K<L)
    (hp : FitsRefl (UprightPrism L P) cube n (2*K)) : n≤2 := by
  have hpK : 0<K := by linarith
  obtain ⟨g,_,hg,hd⟩ := hp
  by_cases hn : n≤1
  · omega
  have hmono : UprightPrism K P ⊆ UprightPrism L P := fun _ hz =>
    upright_mem_iff.2 ⟨(upright_mem_iff.1 hz).1, (upright_mem_iff.1 hz).2.trans (by linarith)⟩
  have hh (i : Fin n) : (0:E3)∈g i '' UprightPrism K P ∧
      ((∀ j : Fin 3, |rotMat (g i) j 2|<1) → (0:E3)∈interior (g i '' UprightPrism K P)) := by
    have H (w : E2) (hw : w∈P) (t : ℝ) (ht : |t|≤K/2) (j : Fin 3) :
        |g i (horizontal w+t • vertical) j|≤K := by
      have hM : horizontal w+t • vertical∈UprightPrism K P :=
        ⟨(w,t),⟨hw,abs_le.mp ht⟩,rfl⟩
      have hF := hg i ⟨_,hmono hM,rfl⟩
      have h := abs_le_of_mem_smul_cube (by positivity : 0≤2*K) hF j
      linarith
    obtain ⟨h0,hi⟩ := origin_affine_of_least_fitsFamily hP hBall hC hClosed hK hKlo hKhi le_rfl (g i) H
    refine ⟨h0,fun hA => hi (Or.inr (fun j => ?_))⟩
    have e : rotMat (g i) j 2 = (g i).linearIsometryEquiv vertical j := by
      have hm := linMap_apply_coord (linPart (g i)) vertical j
      simpa [rotMat,vertical,Fin.sum_univ_three] using hm.symm
    rw [←e]
    exact hA j
  have h0 (i : Fin n) := (image_mono hmono) (hh i).1
  have hAxis (i : Fin n) : ∃ j : Fin 3, |rotMat (g i) j 2|=1 := by
    by_contra! he
    have hLe (j : Fin 3) : |rotMat (g i) j 2|≤1 := by
      apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).1
      rw [sq_abs,one_pow]
      calc
        _ ≤ ∑ k : Fin 3, rotMat (g i) k 2 ^ 2 :=
          Finset.single_le_sum (fun k _ => sq_nonneg (rotMat (g i) k 2)) (Finset.mem_univ j)
        _ = _ := by simpa only [Fin.sum_univ_three] using rotMat_col_sq (g i) 2
    have hLt (j : Fin 3) : |rotMat (g i) j 2|<1 := lt_of_le_of_ne (hLe j) (he j)
    have hi := interior_mono (image_mono hmono) ((hh i).2 hLt)
    let j0 : Fin n := ⟨0,by omega⟩
    let j1 : Fin n := ⟨1,by omega⟩
    let j : Fin n := if i=j0 then j1 else j0
    have hij : i≠j := by
      have nz : j0≠j1 := by
        intro h
        have h' := congrArg Fin.val h
        change (0:ℕ)=1 at h'
        omega
      by_cases hi0 : i=j0
      · simpa [j,hi0] using nz
      · simp [j,hi0]
    have hj : (0:E3)∈closure (interior (g j '' UprightPrism L P)) := by
      -- Translate the elementary fact that a convex prism with nonempty
      -- interior is the closure of its interior.
      have hsolid : Convex ℝ (UprightPrism L P) := by
        rw [show UprightPrism L P = {p : E3 | baseOf p∈P ∧ |p 2|≤L/2} by
          ext x; exact upright_mem_iff]
        intro x hx y hy b c hb hc hbc
        obtain ⟨hx₁,hx₂⟩ := hx
        obtain ⟨hy₁,hy₂⟩ := hy
        refine ⟨?_,?_⟩
        · have e : baseOf (b • x+c • y)=b • baseOf x+c • baseOf y := by
            ext k
            fin_cases k <;> rfl
          rw [e]
          exact hC hx₁ hy₁ hb hc hbc
        · change |b*x 2+c*y 2|≤L/2
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul,abs_mul,abs_of_nonneg hb,abs_of_nonneg hc]
          calc
            _ ≤ b*(L/2)+c*(L/2) := add_le_add (mul_le_mul_of_nonneg_left hx₂ hb)
              (mul_le_mul_of_nonneg_left hy₂ hc)
            _ = L/2 := by rw [←add_mul,hbc,one_mul]
      have hInt : (interior (UprightPrism L P)).Nonempty := by
        have hb : {w : E2 | ‖w‖<1} ⊆ P := fun w hw => hBall w (le_of_lt hw)
        have hz' : baseOf (0:E3)∈interior P := by
          apply interior_maximal hb (isOpen_lt continuous_norm continuous_const)
          have hh : baseOf (0:E3)=0 := by ext k; fin_cases k <;> rfl
          simp [hh]
        refine ⟨0,upright_interior hz' ?_⟩
        simp only [PiLp.zero_apply,abs_zero]
        linarith
      obtain ⟨x,hx,hxg⟩ := h0 j
      have hcl : x∈closure (interior (UprightPrism L P)) := by
        rw [hsolid.closure_interior_eq_closure_of_nonempty_interior hInt]
        exact subset_closure hx
      rw [←hxg]
      let H := (g j).toHomeomorph
      change H x ∈ closure (interior (H '' UprightPrism L P))
      rw [←H.image_interior,←H.image_closure]
      exact ⟨x,hcl,rfl⟩
    obtain ⟨w,hwI,hwJ⟩ := (mem_closure_iff.1 hj) _ isOpen_interior hi
    exact Set.disjoint_left.mp (hd i j hij) hwI hwJ
  exact middle_capacity_given_axes hC hBall hpK hKL (by linarith) g hg hd h0 hAxis

#print axioms upright_unit_core
#print axioms final_capacity_upper
#print axioms capacity_of_five_dirs
#print axioms fiveDirs_radial
#print axioms inward_of_radial_test
#print axioms middle_capacity_given_axes
#print axioms middle_capacity_upper

end P3Cyl8NCapacity15s