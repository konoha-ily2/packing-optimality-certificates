import p3_cyl8n_stage15r_lower_transfer_1217_astra
import PackLean.TS1.Cyl8InwardQuarter

/-! The short interval of the general planar transfer: at side 2L with
    L<K the inverse image of the cube origin has a strict base component
    and a weak cap component. The hemispheres of inward directions then
    exclude three pieces without an axis restriction. -/
namespace P3Cyl8NShortCapacity15x

open Set PackLean.TS1
open PackLean.Formal (Motion Fits FitsRefl FitsWith cube)
open P3Cyl8NSupport15c P3Cyl8NSide15i P3Cyl8NMotion15c
open P3Cyl8NPlacement15p P3Cyl8NPlacementFull P3Cyl8NLower15r
open scoped Pointwise RealInnerProductSpace

noncomputable def baseOf (p : E3) : E2 := !₂[p 0,p 1]

private theorem base_step (q : E2) (t : ℝ) : baseOf (horizontal q+t • vertical)=q := by
  ext i
  fin_cases i <;> simp [horizontal,baseOf,vertical]

private theorem z_step (q : E2) (t : ℝ) : (horizontal q+t • vertical) 2=t := by
  simp [horizontal,vertical]

private theorem upright_rebuild (p : E3) : horizontal (baseOf p) + p 2 • vertical = p := by
  ext i
  fin_cases i <;> simp [horizontal,baseOf,vertical]

private theorem vertical_norm : ‖vertical‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  change (0:ℝ)^2+0^2+1^2=1^2
  norm_num

private theorem vertical_orthogonal (q : E2) : inner ℝ vertical (horizontal q)=0 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp only [Real.inner_apply]
  change (0:ℝ)*q 0+0*q 1+1*0=0
  norm_num

private theorem interior_zero_of_unit_disk {P : Set E2}
    (hBall : ∀ q : E2, ‖q‖≤1 → q∈P) : (0:E2)∈interior P := by
  apply interior_maximal (t := {q : E2 | ‖q‖<1}) (fun q h => hBall q (le_of_lt h))
    (isOpen_lt continuous_norm continuous_const)
  simp

/-- At half-side L<K the preimage of the cube origin is interior in the
    base directions, allowing equality in one of the caps. -/
theorem short_origin_strict_base {P : Set E2} {K L : ℝ}
    (hP : ∀ q∈P, ‖q‖≤(109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖≤1 → q∈P)
    (hC : Convex ℝ P) (hClosed : IsClosed P) (hK : PlanarLeast P K)
    (hKlo : 17/10≤K) (hKhi : K≤1763/1000) (hL : 0<L) (hLK : L<K)
    (g : Motion) (hFit : FitsAt L L P g) :
    baseOf (g.symm 0)∈interior P ∧ |(g.symm 0) 2|≤L/2 := by
  have hKpos : 0<K := hL.trans hLK
  let scl : ℝ := K/L
  let β : ℝ := L/K
  have hsc : 0<scl := div_pos hKpos hL
  have hβ : 0<β := div_pos hL hKpos
  have hβlt : β<1 := (div_lt_one hKpos).2 hLK
  have hscL : scl*L=K := div_mul_cancel₀ _ hL.ne'
  have hβK : β*K=L := div_mul_cancel₀ _ hKpos.ne'
  have hscβ : scl*β=1 := by dsimp only [scl,β]; field_simp
  let U := g.linearIsometryEquiv
  let B := U.toLinearIsometry.comp horizontal
  let a := U vertical
  let c := scl • g 0
  have ha : ‖a‖=1 := by dsimp only [a]; rw [U.norm_map,vertical_norm]
  have hO (q : E2) : inner ℝ a (B q)=0 := by
    change inner ℝ (U vertical) (U (horizontal q))=0
    rw [U.inner_map_map,vertical_orthogonal]
  have hZero := interior_zero_of_unit_disk hBall
  have hBase (q : E2) (hq : q∈P) : β • q∈interior P := by
    have hi := hC.combo_interior_self_mem_interior hZero hq
      (sub_pos.mpr hβlt) hβ.le (sub_add_cancel 1 β)
    simpa only [smul_zero,zero_add] using hi
  have hAX (t : ℝ) (ht : |t|≤K/2) : |β*t|≤L/2 := by
    rw [abs_mul,abs_of_pos hβ,←hβK]
    nlinarith only [mul_le_mul_of_nonneg_left ht hβ.le]
  have hpt (q : E2) (t : ℝ) :
      scl • g (horizontal (β • q)+(β*t) • vertical)=c+(B q+t • a) := by
    rw [affine_upright_apply,smul_add,smul_add,map_smul,U.map_smul,smul_smul,smul_smul,
      hscβ,one_smul,←mul_assoc,hscβ,one_mul]
    rfl
  have hfitK (q : E2) (hq : q∈P) (t : ℝ) (ht : |t|≤K/2) (i : Fin 3) :
      |(c+B q+t • a) i| ≤ K := by
    rw [add_assoc,←hpt,←hscL]
    change |scl*g (horizontal (β • q)+(β*t) • vertical) i| ≤ scl*L
    rw [abs_mul,abs_of_pos hsc]
    exact mul_le_mul_of_nonneg_left
      (hFit _ (upright_mem (interior_subset (hBase q hq)) (hAX t ht)) i) hsc.le
  have hh := P3Cyl8NPlanar15l.all_frames_of_least_fitsFamily hP hBall hK
  have hCore := (origin_orthogonal_placement_1763 hP hBall hC hClosed
    (fun Q => (hh Q).1) (fun Q => (hh Q).2) hKlo hKhi le_rfl a c ha B hO hfitK).1
  obtain ⟨⟨q,t⟩,⟨hq,ht⟩,he⟩ := hCore
  have hgz : g (horizontal (β • q)+(β*t) • vertical) = 0 := by
    have hp : scl • g (horizontal (β • q)+(β*t) • vertical) = 0 := (hpt q t).trans he
    exact (smul_eq_zero.mp hp).resolve_left hsc.ne'
  have heq : g.symm 0 = horizontal (β • q)+(β*t) • vertical := by
    rw [← hgz, g.symm_apply_apply]
  rw [heq,base_step,z_step]
  exact ⟨hBase q hq,hAX t (abs_le.mpr ht)⟩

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
    exact ⟨(baseOf q,q 2),⟨interior_subset hq₁,abs_le.mp (le_of_lt hq₂)⟩,upright_rebuild q⟩
  exact interior_maximal hSub (ha.inter hb) ⟨hp,hz⟩

private theorem local_half {P : Set E2} {L : ℝ} (hL : 0<L)
    (y : E3) (hxy : baseOf y∈interior P) (hz : |y 2|≤L/2) :
    ∃ u : E3, ⟪u,u⟫=1 ∧ ∀ v : E3, ⟪u,v⟫ < 0 →
      ∃ ε : ℝ, 0<ε ∧ ∀ t : ℝ, 0<t → t<ε → y+t • v∈interior (UprightPrism L P) := by
  have hzy : (y 2)^2 ≤ (L/2)^2 :=
    sq_le_sq.mpr (by simpa only [abs_of_nonneg (by positivity : 0≤L/2)] using hz)
  let S : ℝ := if 0 ≤ y 2 then 1 else -1
  let u : E3 := WithLp.toLp 2 ![0,0,S]
  have hS : S=1 ∨ S= -1 := by dsimp only [S]; split_ifs <;> simp
  have hu : ⟪u,u⟫=1 := by
    simp only [PiLp.inner_apply,Fin.sum_univ_three,Real.inner_apply]
    change (0:ℝ)*0+0*0+S*S=1
    rcases hS with h | h <;> rw [h] <;> norm_num
  refine ⟨u,hu,?_⟩
  intro v hv
  have hvs : S*v 2 < 0 := by
    simpa [u,PiLp.inner_apply,Fin.sum_univ_three,mul_comm] using hv
  have hiz : (y 2)^2=(L/2)^2 → 2*y 2*v 2<0 := by
    intro h
    by_cases hy : 0 ≤ y 2
    · have hp : 0<y 2 := by nlinarith only [h,hy,sq_pos_of_ne_zero hL.ne']
      dsimp only [S] at hvs
      rw [ite_eq_left hy,one_mul] at hvs
      linarith [mul_neg_of_pos_of_neg hp hvs]
    · have hn : y 2<0 := lt_of_not_ge hy
      dsimp only [S] at hvs
      rw [ite_eq_right hy] at hvs
      have hp : 0<v 2 := by linarith
      linarith [mul_neg_of_neg_of_pos hn hp]
  obtain ⟨εz,hεz,hzstep⟩ := cyl8_strict_after (B := v 2^2) hzy hiz
  let f (t : ℝ) := baseOf (y+t • v)
  have cf : Continuous f := baseOf_continuous.comp
    (continuous_const.add (continuous_id.smul continuous_const))
  have h0 : (0:ℝ)∈f ⁻¹' interior P := by simpa [f] using hxy
  obtain ⟨εb,hεb,hb⟩ := Metric.mem_nhds_iff.1 ((isOpen_interior.preimage cf).mem_nhds h0)
  refine ⟨min εb εz,lt_min hεb hεz,?_⟩
  intro t ht htt
  have tz := hzstep t ht (htt.trans_le (min_le_right _ _))
  have htball : t∈Metric.ball (0:ℝ) εb := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos ht]
    exact htt.trans_le (min_le_left _ _)
  apply upright_interior (hb htball)
  apply (lt_of_pow_lt_pow_left₀ (n := 2) (by positivity : 0 ≤ L/2))
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,sq_abs]
  nlinarith only [tz]

/-- Abstract local certificate: all directions in an open hemisphere
    enter the interior near the common origin. -/
def OffersHalf (A : Set E3) : Prop :=
  ∃ u : E3, ⟪u,u⟫=1 ∧ ∀ w : E3, ⟪u,w⟫<0 →
    ∃ ε : ℝ, 0<ε ∧ ∀ t : ℝ, 0<t → t<ε → t • w∈interior A

theorem affine_offers_half {P : Set E2} {L : ℝ} (hL : 0<L) (g : Motion)
    (hxy : baseOf (g.symm 0)∈interior P) (hz : |(g.symm 0) 2|≤L/2) :
    OffersHalf (g '' UprightPrism L P) := by
  let y := g.symm 0
  let r := g.linearIsometryEquiv
  obtain ⟨u,hu,hinside⟩ := local_half hL y hxy hz
  refine ⟨r u,by rwa [r.inner_map_map],?_⟩
  intro w hw
  let x := r.symm w
  have he : r x=w := r.apply_symm_apply w
  rw [← he,r.inner_map_map] at hw
  obtain ⟨ε,hε,hy⟩ := hinside x hw
  refine ⟨ε,hε,?_⟩
  intro t ht hte
  have hmap : g (y+t • x) = t • w := by
    have h := g.map_vadd y (t • x)
    change g (t • x+y) = r (t • x)+g y at h
    rw [map_smul,he,show g y=0 by simp [y],add_zero] at h
    rwa [add_comm] at h
  exact mem_interior.2 ⟨g '' interior _,Set.image_mono interior_subset,
    g.toHomeomorph.isOpenMap _ isOpen_interior,⟨_,hy t ht hte,hmap⟩⟩

private theorem half_opposite (u v : E3) (hu : ⟪u,u⟫=1) (hv : ⟪v,v⟫=1)
    (h : ∀ w : E3, ⟪u,w⟫<0 → ⟪v,w⟫<0 → False) : v = -u := by
  have e := real_inner_comm u v
  have hp : 0 ≤ ⟪u+v,u+v⟫ := real_inner_self_nonneg
  simp only [inner_add_left,inner_add_right,hu,hv,← e] at hp
  have hc : ⟪u,v⟫ ≤ -1 := by
    by_contra! hc
    apply h (-(u+v))
    · rw [inner_neg_right,inner_add_right,hu]
      linarith
    · rw [inner_neg_right,inner_add_right,e,hv]
      linarith
  have hz : ⟪u+v,u+v⟫=0 := by
    simp only [inner_add_left,inner_add_right,hu,hv,← e]
    linarith
  have hsum : u+v=0 := inner_self_eq_zero.mp hz
  calc v = (u+v)-u := by abel
    _ = -u := by rw [hsum,zero_sub]

/-- At most two interior-disjoint sets may each offer a hemisphere at the
    same point, irrespective of the positions of their other boundaries. -/
theorem capacity_of_hemispheres {n : ℕ} (A : Fin n → Set E3)
    (hA : ∀ i, OffersHalf (A i))
    (hdis : ∀ i j, i≠j → Disjoint (interior (A i)) (interior (A j))) : n≤2 := by
  classical
  choose u hu hin using hA
  have hd {i j : Fin n} (hij : i≠j) (w : E3) (hi : ⟪u i,w⟫<0) (hj : ⟪u j,w⟫<0) : False := by
    obtain ⟨ε,hε,h₁⟩ := hin i w hi
    obtain ⟨δ,hδ,h₂⟩ := hin j w hj
    let t := min ε δ/2
    have hs : 0 < min ε δ := lt_min hε hδ
    have ht : 0<t := by positivity
    have hx : t < min ε δ := by dsimp [t]; linarith
    exact Set.disjoint_left.mp (hdis i j hij)
      (h₁ t ht (hx.trans_le (min_le_left _ _))) (h₂ t ht (hx.trans_le (min_le_right _ _)))
  by_contra! hn
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let k : Fin n := ⟨2,by omega⟩
  have hij : i ≠ j := by intro h; have e := congrArg Fin.val h; norm_num [i,j] at e
  have hik : i ≠ k := by intro h; have e := congrArg Fin.val h; norm_num [i,k] at e
  have hjk : j ≠ k := by intro h; have e := congrArg Fin.val h; norm_num [j,k] at e
  have hp := half_opposite _ _ (hu i) (hu j) (hd hij)
  have hq := half_opposite _ _ (hu i) (hu k) (hd hik)
  have he : u k = u j := hq.trans hp.symm
  have ht : ⟪u j,-u j⟫ < 0 := by rw [inner_neg_right,hu]; norm_num
  exact hd hjk (-u j) ht (by rwa [he])

/-- Short-branch upper capacity, including independently reflected
    placements. W is only needed for attaining two, not for this bound. -/
theorem short_capacity_upper {P : Set E2} {K L : ℝ} {n : ℕ}
    (hP : ∀ q∈P, ‖q‖≤(109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖≤1 → q∈P)
    (hC : Convex ℝ P) (hClosed : IsClosed P) (hK : PlanarLeast P K)
    (hKlo : 17/10≤K) (hKhi : K≤1763/1000) (hL : 0<L) (hLK : L<K)
    (hpack : FitsRefl (UprightPrism L P) cube n (2*L)) : n≤2 := by
  obtain ⟨g,_,hfit,hdis⟩ := hpack
  apply capacity_of_hemispheres (fun i => g i '' UprightPrism L P) _ hdis
  intro i
  have hF : FitsAt L L P (g i) := by
    intro q hq j
    have h := PackLean.NS5L.abs_le_of_mem_smul_cube (show 0≤2*L by positivity)
      (hfit i ⟨q,hq,rfl⟩) j
    convert h using 1; ring
  obtain ⟨hxy,hz⟩ := short_origin_strict_base hP hBall hC hClosed hK hKlo hKhi hL hLK (g i) hF
  exact affine_offers_half hL (g i) hxy hz

/-- Together with the two-piece stack, the upper bound gives exact
    capacity in both placement conventions. The stack comes from W≤L. -/
theorem short_capacity_exact {P : Set E2} {K L : ℝ} {n : ℕ}
    (hP : ∀ q∈P, ‖q‖≤(109/100:ℝ)) (hBall : ∀ q : E2, ‖q‖≤1 → q∈P)
    (hC : Convex ℝ P) (hClosed : IsClosed P) (hK : PlanarLeast P K)
    (hKlo : 17/10≤K) (hKhi : K≤1763/1000) (hL : 0<L) (hLK : L<K)
    (htwo : Fits (UprightPrism L P) cube 2 (2*L)) :
    (Fits (UprightPrism L P) cube n (2*L) ↔ n≤2) ∧
    (FitsRefl (UprightPrism L P) cube n (2*L) ↔ n≤2) := by
  have hUpper := short_capacity_upper hP hBall hC hClosed hK hKlo hKhi hL hLK (n := n)
  exact ⟨⟨fun h => hUpper h.fitsRefl, fun h => FitsWith.of_le h htwo⟩,
    ⟨hUpper, fun h => Fits.fitsRefl (FitsWith.of_le h htwo)⟩⟩

#print axioms short_origin_strict_base
#print axioms affine_offers_half
#print axioms capacity_of_hemispheres
#print axioms short_capacity_upper
#print axioms short_capacity_exact

end P3Cyl8NShortCapacity15x
