import p3_cyl8n_stage15w_critical_dirs_1217_astra
import p3_cyl8n_stage15s_capacity_upper_1217_astra

/-! CYL8N 15w: the critical-height capacity upper bound uses eight rational
rays, not spherical area. This includes K≤1.763 and does not depend on
where the one-copy width W lies. -/
namespace P3Cyl8NCritical15w

open Set PackLean.Formal PackLean.TS1 PackLean.NS5L
open P3Cyl8NSupport15c P3Cyl8NMotion15c P3Cyl8NPlacement15p P3Cyl8NPlacementFull
open P3Cyl8NCriticalDirs15w
open P3Cyl8NCapacity15s (baseOf upright_unit_core)
open scoped Pointwise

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

private theorem base_cont : Continuous baseOf := by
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
  have ha : IsOpen A := isOpen_interior.preimage base_cont
  have hb : IsOpen B := isOpen_Iio.preimage
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).abs)
  have hSub : A ∩ B ⊆ UprightPrism L P := by
    rintro q ⟨hq₁,hq₂⟩
    exact upright_mem_iff.2 ⟨interior_subset hq₁,le_of_lt hq₂⟩
  exact interior_maximal hSub (ha.inter hb) ⟨hp,hz⟩

theorem inward_of_hit {P : Set E2} {K : ℝ}
    (hC : Convex ℝ P) (hBall : ∀ q : E2, ‖q‖≤1 → q∈P)
    (g : Motion) (a : Fin 3) (hAx : |rotMat g a 2|=1)
    (h0 : (0:E3)∈g '' UprightPrism K P)
    (d : Code) {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε)
    (hRad : (∑ j : Fin 3, if j=a then 0 else (g 0 j-(τ • dirVec d) j)^2)<1)
    (hCap : ∀ t : ℝ, 0 < t → t < ε → |g 0 a-(t • dirVec d) a| < K/2) :
    Inward (g '' UprightPrism K P) d := by
  let p (t : ℝ) := g.symm (t • dirVec d)
  let q (t : ℝ) := baseOf (p t)
  have hq0 : q 0∈P := by
    obtain ⟨w,hw,hwg⟩ := h0
    have hw' : g.symm 0=w := by rw [←hwg,g.symm_apply_apply]
    simpa only [q,p,zero_smul,hw'] using (upright_mem_iff.1 hw).1
  have hqτ : q τ∈interior P := by
    obtain ⟨_,h₁⟩ := cyl8_inverse_point_measure g (τ • dirVec d)
    have h₂ := (cyl8_fourth_axis_measures (a := fun j => rotMat g j 2)
      (rotMat_col_sq g 2) hAx (fun j => g 0 j-(τ • dirVec d) j)).2
    rw [h₁] at h₂
    change (p τ 0)^2+(p τ 1)^2 = _ at h₂
    have hr : ‖q τ‖<1 := by
      apply (sq_lt_sq₀ (norm_nonneg _) zero_le_one).1
      rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,one_pow]
      change (p τ 0)^2+(p τ 1)^2<1
      rwa [h₂]
    have hb : {w : E2 | ‖w‖<1} ⊆ P := fun w hw => hBall w (le_of_lt hw)
    exact interior_maximal hb (isOpen_lt continuous_norm continuous_const) hr
  have hp (t : ℝ) : p t = t • g.symm.linearIsometryEquiv (dirVec d) + g.symm 0 := by
    change g.symm (t • dirVec d) = _
    rw [motion_apply]
    change g.symm.linearIsometryEquiv (t • dirVec d) + g.symm 0 = _
    rw [map_smul]
  have hq (t : ℝ) : q t = (1-t/τ) • q 0+(t/τ) • q τ := by
    ext j
    fin_cases j <;>
      change p t _ = (1-t/τ)*p 0 _+ (t/τ)*p τ _ <;>
      rw [hp t,hp 0,hp τ] <;> simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] <;>
      field_simp [hτ.ne'] <;> ring
  refine ⟨min ε τ,lt_min hε hτ,fun t ht hte => ?_⟩
  have htτ : t<τ := hte.trans_le (min_le_right _ _)
  have hi : q t∈interior P := by
    rw [hq]
    apply hC.combo_self_interior_mem_interior hq0 hqτ
    · exact sub_nonneg.mpr ((div_le_one hτ).2 htτ.le)
    · exact div_pos ht hτ
    · ring
  have hx : |p t 2|<K/2 := by
    obtain ⟨e,_⟩ := cyl8_inverse_point_measure g (t • dirVec d)
    have f := (cyl8_fourth_axis_measures (a := fun j => rotMat g j 2)
      (rotMat_col_sq g 2) hAx (fun j => g 0 j-(t • dirVec d) j)).1
    rw [e,abs_neg] at f
    rw [show |p t 2| = |g 0 a-(t • dirVec d) a| from f]
    exact hCap t ht (hte.trans_le (min_le_left _ _))
  have hj := upright_interior hi hx
  exact interior_maximal (Set.image_mono interior_subset)
    (g.toHomeomorph.isOpenMap _ isOpen_interior) ⟨p t,hj,g.apply_symm_apply _⟩

theorem critical_capacity_given_axes {P : Set E2} {K : ℝ} {n : ℕ}
    (hC : Convex ℝ P) (hBall : ∀ q : E2, ‖q‖≤1 → q∈P)
    (hK : 0<K) (hKhi : K≤(177/100:ℝ))
    (g : Fin n → Motion) (hf : ∀ i, g i '' UprightPrism K P ⊆ (2*K) • cube)
    (hd : ∀ i j, i≠j → Disjoint (interior (g i '' UprightPrism K P))
      (interior (g j '' UprightPrism K P)))
    (hz : ∀ i, (0:E3)∈g i '' UprightPrism K P)
    (ha : ∀ i, ∃ a : Fin 3, |rotMat (g i) a 2|=1) : n≤4 := by
  classical
  apply capacity_of_two_codes _ hd
  intro i
  let m := g i
  obtain ⟨a,ha⟩ := ha i
  change |rotMat m a 2|=1 at ha
  have hn := rotMat_col_sq m 2
  have hwall (j : Fin 3) : |m 0 j|+cyl8Width 1 K (rotMat m j 2)≤K := by
    have F := cyl8_free_box hK.le (show 0≤2*K by positivity) (upright_unit_core hBall) m (hf i) j
    linarith only [F]
  have hcentre (j) (hj : j≠a) : |m 0 j|≤(77/100:ℝ) := by
    have h := hwall j
    have e := cyl8_fourth_axis_zero (a := fun k => rotMat m k 2) hn ha hj
    rw [cyl8Width,e] at h
    norm_num at h
    linarith only [h,hKhi]
  have hcax : |m 0 a|≤K/2 := by
    have h := hwall a
    have e := congrArg (fun v : ℝ => v^2) ha
    rw [sq_abs,one_pow] at e
    rw [cyl8Width,ha,e] at h
    norm_num at h
    linarith only [h]
  let ax := decide (0 ≤ m 0 a)
  let la := decide (0 ≤ m 0 (large a))
  refine ⟨a,ax,la,fun sm => ?_⟩
  obtain ⟨τ,hτ,hR⟩ := radial_hit a hcentre ax sm
  let ε := K/(2*mag a)
  have hn' := mag_pos a
  have hε : 0<ε := by dsimp only [ε]; positivity
  apply inward_of_hit hC hBall m a ha (hz i) _ hτ hε hR
  intro t ht hte
  have B := (lt_div_iff₀ (show 0 < 2*mag a by positivity)).1 hte
  exact inward_axial hK hcax a la sm ht (by linarith only [B])

private theorem upright_convex {P : Set E2} {K : ℝ} (hC : Convex ℝ P) :
    Convex ℝ (UprightPrism K P) := by
  rw [show UprightPrism K P = {p : E3 | baseOf p∈P ∧ |p 2|≤K/2} by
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
  · change |b*x 2+c*y 2|≤K/2
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hb,abs_of_nonneg hc]
    calc
      _ ≤ b*(K/2)+c*(K/2) := add_le_add (mul_le_mul_of_nonneg_left hx₂ hb)
        (mul_le_mul_of_nonneg_left hy₂ hc)
      _ = K/2 := by rw [←add_mul,hbc,one_mul]

private theorem upright_int_nonempty {P : Set E2} {K : ℝ} (hK : 0<K)
    (hBall : ∀ q : E2, ‖q‖≤1 → q∈P) :
    (interior (UprightPrism K P)).Nonempty := by
  have hb : {w : E2 | ‖w‖<1} ⊆ P := fun w hw => hBall w (le_of_lt hw)
  have hz : baseOf (0:E3)∈interior P := by
    apply interior_maximal hb (isOpen_lt continuous_norm continuous_const)
    have e : baseOf (0:E3)=0 := by ext k; fin_cases k <;> rfl
    simp [e]
  exact ⟨0,upright_interior hz (by change |(0:ℝ)|<K/2; simpa using (half_pos hK))⟩

/-- The critical-height upper bound at the planar two-copy threshold. -/
theorem critical_capacity_upper {P : Set E2} {K : ℝ} {n : ℕ}
    (hP : ∀ q∈P, ‖q‖≤(109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖≤1 → q∈P)
    (hC : Convex ℝ P) (hClosed : IsClosed P)
    (hK : IsLeast {k | Cyl8Planar.FitsFamily (fun f : Cyl8Planar.frames =>
      Cyl8Planar.imageBase (P3Cyl8NPlanar15l.encode '' P) f.val) k} K)
    (hKlo : 17/10≤K) (hKhi : K≤1763/1000)
    (hp : FitsRefl (UprightPrism K P) cube n (2*K)) : n≤4 := by
  have hpK : 0<K := by linarith only [hKlo]
  obtain ⟨g,_,hg,hd⟩ := hp
  by_cases hn : n≤1
  · omega
  have hh (i : Fin n) : (0:E3)∈g i '' UprightPrism K P ∧
      ((∀ j : Fin 3, |rotMat (g i) j 2|<1) → (0:E3)∈interior (g i '' UprightPrism K P)) := by
    have H (w : E2) (hw : w∈P) (t : ℝ) (ht : |t|≤K/2) (j : Fin 3) :
        |g i (horizontal w+t • vertical) j|≤K := by
      have hM : horizontal w+t • vertical∈UprightPrism K P :=
        ⟨(w,t),⟨hw,abs_le.mp ht⟩,rfl⟩
      have hF := hg i ⟨_,hM,rfl⟩
      have h := abs_le_of_mem_smul_cube (by positivity : 0≤2*K) hF j
      linarith only [h]
    obtain ⟨h0,hi⟩ := origin_affine_of_least_fitsFamily hP hBall hC hClosed hK hKlo hKhi le_rfl (g i) H
    refine ⟨h0,fun hA => hi (Or.inr (fun j => ?_))⟩
    have e : rotMat (g i) j 2 = (g i).linearIsometryEquiv vertical j := by
      have hm := linMap_apply_coord (linPart (g i)) vertical j
      simpa [rotMat,vertical,Fin.sum_univ_three] using hm.symm
    rw [←e]
    exact hA j
  have h0 (i : Fin n) := (hh i).1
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
    have hi := (hh i).2 hLt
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
    have hj : (0:E3)∈closure (interior (g j '' UprightPrism K P)) := by
      obtain ⟨x,hx,hxg⟩ := h0 j
      have hcl : x∈closure (interior (UprightPrism K P)) := by
        rw [(upright_convex hC).closure_interior_eq_closure_of_nonempty_interior (upright_int_nonempty hpK hBall)]
        exact subset_closure hx
      rw [←hxg]
      let H := (g j).toHomeomorph
      change H x ∈ closure (interior (H '' UprightPrism K P))
      rw [←H.image_interior,←H.image_closure]
      exact ⟨x,hcl,rfl⟩
    obtain ⟨w,hwI,hwJ⟩ := (mem_closure_iff.1 hj) _ isOpen_interior hi
    exact Set.disjoint_left.mp (hd i j hij) hwI hwJ
  exact critical_capacity_given_axes hC hBall hpK (by linarith only [hKhi]) g hg hd h0 hAxis

#print axioms inward_of_hit
#print axioms critical_capacity_given_axes
#print axioms critical_capacity_upper
end P3Cyl8NCritical15w
