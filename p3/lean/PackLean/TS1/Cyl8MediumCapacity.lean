import PackLean.TS1.Cyl8CriticalClosed
import PackLean.TS1.Cyl8InwardQuarter
import PackLean.TS1.Cyl8ShortPlateau

namespace PackLean.TS1
open Real PackLean.Formal PackLean.NS5L Set
open scoped Pointwise RealInnerProductSpace
noncomputable section

/-- Scale the coordinate box by H/L and retain the cylinder of original
radius. At s=2L the inverse origin is radially strict below H. -/
theorem cyl8_medium_local {K : Set E3} {ρ L : ℝ} (hρ : 0 < ρ)
    (hL : 0 < L) (hshort : L < (1+1/√2)*ρ)
    (hcyl : ∀ x : E3, x 0^2+x 1^2 ≤ ρ^2 → |x 2| ≤ L/2 → x ∈ K)
    (g : Motion) (hg : g '' K ⊆ (2*L) • cube) :
    let y := g.symm 0
    y 0^2+y 1^2 < ρ^2 ∧ |y 2| ≤ L/2 := by
  let H := (1+1/√2)*ρ
  let k := H/L
  let a := fun i => rotMat g i 2
  let c := fun i => g 0 i
  let y := g.symm 0
  have hk : 1 < k := (lt_div_iff₀ hL).2 (by simpa only [one_mul] using hshort)
  have hk0 : 0 < k := by linarith
  have hkL : k*L=H := div_mul_cancel₀ _ hL.ne'
  have hb (i : Fin 3) : |c i|+cyl8Width ρ L (a i) ≤ L := by
    have h := cyl8_free_box hL.le (show 0 ≤ 2*L by positivity) hcyl g hg i
    change |c i|+cyl8Width ρ L (a i) ≤ (2*L)/2 at h
    linarith
  have hbox (i : Fin 3) : |k*c i|+cyl8Width ρ H (a i) ≤ H := by
    rw [abs_mul,abs_of_pos hk0]
    have h := mul_le_mul_of_nonneg_left (hb i) hk0.le
    rw [hkL] at h
    unfold cyl8Width at h ⊢
    have ha : ρ*√(1-(a i)^2) ≤ k*(ρ*√(1-(a i)^2)) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hk.le
        (mul_nonneg hρ.le (sqrt_nonneg _))
    have e := congrArg (fun x : ℝ => x*|a i|/2) hkL
    nlinarith only [h,ha,e]
  obtain ⟨hax,hrad⟩ := cyl8_weak_center_box hρ (show (1+1/√2)*ρ ≤ H from le_rfl)
    a (fun i => k*c i) (rotMat_col_sq g 2) hbox
  obtain ⟨eu,er⟩ := cyl8_inverse_origin_measure g
  change cyl8Axial a c = -y 2 at eu
  change cyl8Radial a c ^ 2 = y 0^2+y 1^2 at er
  have eax : cyl8Axial a (fun i => k*c i) = k*cyl8Axial a c := by
    unfold cyl8Axial; ring
  have erad : cyl8Radial a (fun i => k*c i)^2 = k^2 * cyl8Radial a c^2 := by
    unfold cyl8Radial
    rw [sq_sqrt (by positivity),sq_sqrt (by positivity)]
    unfold cyl8Axial
    ring
  rw [eax,eu,abs_mul,abs_of_pos hk0,abs_neg] at hax
  have hz : |y 2| ≤ L/2 := by
    by_contra! hn
    have ht := mul_lt_mul_of_pos_left hn hk0
    nlinarith only [hax,ht,hkL]
  have hr := pow_le_pow_left₀ (sqrt_nonneg _) hrad 2
  change cyl8Radial a (fun i => k*c i)^2 ≤ ρ^2 at hr
  rw [erad,er] at hr
  have hxy : y 0^2+y 1^2 < ρ^2 := by
    by_contra! hn
    have hkk : 1 < k^2 := by nlinarith
    have hrr : 0 < ρ^2 := by positivity
    have hgt := mul_lt_mul_of_pos_right hkk hrr
    have hge := mul_le_mul_of_nonneg_left hn (sq_nonneg k)
    nlinarith only [hr,hgt,hge]
  exact ⟨hxy,hz⟩

private theorem cyl8_medium_local_half {K : Set E3} {ρ L : ℝ} (hρ : 0 < ρ)
    (hL : 0 < L) (hs : L < (1+1/√2)*ρ)
    (hcyl : ∀ x : E3, x 0^2+x 1^2 ≤ ρ^2 → |x 2| ≤ L/2 → x ∈ K)
    (g : Motion) (hg : g '' K ⊆ (2*L) • cube) :
    ∃ u : E3, u ≠ 0 ∧ ∀ v : E3, ⟪u,v⟫ < 0 →
      ∃ ε : ℝ, 0<ε ∧ ∀ t : ℝ, 0<t → t<ε → g.symm 0+t • v ∈ interior K := by
  let y := g.symm 0
  obtain ⟨hxy,hz⟩ := cyl8_medium_local hρ hL hs hcyl g hg
  change y 0^2+y 1^2 < ρ^2 at hxy
  change |y 2|≤L/2 at hz
  have hzy : (y 2)^2 ≤ (L/2)^2 :=
    sq_le_sq.mpr (by simpa only [abs_of_nonneg (by positivity : 0≤L/2)] using hz)
  let S : ℝ := if 0 ≤ y 2 then 1 else -1
  let u : E3 := WithLp.toLp 2 ![0,0,S]
  have hS : S=1 ∨ S= -1 := by dsimp only [S]; split_ifs <;> simp
  have hu : u≠0 := by
    intro h
    have e : S=0 := by simpa [u] using congrArg (fun z : E3 => z 2) h
    rcases hS with p | p <;> linarith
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
  obtain ⟨εr,hεr,hrstep⟩ := cyl8_strict_after (A := 2*(y 0*v 0+y 1*v 1)) (B := v 0^2+v 1^2) hxy.le
    (fun h => (ne_of_lt hxy h).elim)
  refine ⟨min εr εz,lt_min hεr hεz,?_⟩
  intro t ht htt
  have tr := hrstep t ht (htt.trans_le (min_le_left _ _))
  have tz := hzstep t ht (htt.trans_le (min_le_right _ _))
  apply mem_interior_of_cyl hcyl
  · simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    change (y 0+t*v 0)^2+(y 1+t*v 1)^2 < ρ^2
    nlinarith only [tr]
  · apply (lt_of_pow_lt_pow_left₀ (n := 2) (by positivity : 0 ≤ L/2))
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,sq_abs]
    nlinarith only [tz]


private theorem cyl8_medium_global_half {K : Set E3} {ρ L : ℝ} (hρ : 0 < ρ)
    (hL : 0 < L) (hs : L < (1+1/√2)*ρ)
    (hcyl : ∀ x : E3, x 0^2+x 1^2 ≤ ρ^2 → |x 2| ≤ L/2 → x ∈ K)
    (g : Motion) (hg : g '' K ⊆ (2*L) • cube) :
    ∃ u : E3, u ≠ 0 ∧ ∀ w : E3, ⟪u,w⟫ < 0 →
      ∃ ε : ℝ, 0<ε ∧ ∀ t : ℝ, 0<t → t<ε → t • w ∈ interior (g '' K) := by
  let y := g.symm 0
  let r := g.linearIsometryEquiv
  obtain ⟨u,hu,hinside⟩ := cyl8_medium_local_half hρ hL hs hcyl g hg
  refine ⟨r u,?_,?_⟩
  · intro h
    exact hu (r.injective (by simpa using h))
  · intro w hw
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

private theorem cyl8_medium_half_opposite (u v : E3)
    (hu : ⟪u,u⟫=1) (hv : ⟪v,v⟫=1)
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

/-- Below the critical height, at s=2L at most two pieces fit, even
allowing arbitrary isometries and larger pieces containing the same core. -/
theorem cyl8_medium_count {K : Set E3} {ρ L : ℝ} {n : ℕ} (hρ : 0 < ρ)
    (hL : 0 < L) (hs : L < (1+1/√2)*ρ)
    (hcyl : ∀ x : E3, x 0^2+x 1^2 ≤ ρ^2 → |x 2| ≤ L/2 → x ∈ K)
    (hf : FitsRefl K cube n (2*L)) : n ≤ 2 := by
  classical
  obtain ⟨g,_,hfit,hdis⟩ := hf
  have hh (i : Fin n) := cyl8_medium_global_half hρ hL hs hcyl (g i) (hfit i)
  choose u hu hin using hh
  let U (i : Fin n) := ‖u i‖⁻¹ • u i
  have hpos (i : Fin n) : 0 < ‖u i‖ := norm_pos_iff.mpr (hu i)
  have hunit (i : Fin n) : ⟪U i,U i⟫=1 := by
    rw [real_inner_self_eq_norm_sq]
    have e : ‖U i‖=1 := by
      dsimp only [U]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hpos i)),inv_mul_cancel₀ (hpos i).ne']
    rw [e,one_pow]
  have hraw (i : Fin n) (w : E3) (hw : ⟪U i,w⟫<0) : ⟪u i,w⟫<0 := by
    dsimp only [U] at hw
    rw [real_inner_smul_left] at hw
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg (inv_pos.mpr (hpos i)).le hn)) hw
  have hd {i j : Fin n} (hij : i≠j) (w : E3) (hi : ⟪U i,w⟫<0) (hj : ⟪U j,w⟫<0) : False := by
    obtain ⟨ε,hε,h₁⟩ := hin i w (hraw i w hi)
    obtain ⟨δ,hδ,h₂⟩ := hin j w (hraw j w hj)
    let t := min ε δ/2
    have hs : 0 < min ε δ := lt_min hε hδ
    have ht : 0<t := by positivity
    have hx : t < min ε δ := by dsimp [t]; linarith
    exact Set.disjoint_left.mp (hdis i j hij)
      (h₁ t ht (hx.trans_le (min_le_left _ _)))
      (h₂ t ht (hx.trans_le (min_le_right _ _)))
  by_contra! hn
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let k : Fin n := ⟨2,by omega⟩
  have hij : i ≠ j := by intro h; have e := congrArg Fin.val h; norm_num [i,j] at e
  have hik : i ≠ k := by intro h; have e := congrArg Fin.val h; norm_num [i,k] at e
  have hjk : j ≠ k := by intro h; have e := congrArg Fin.val h; norm_num [j,k] at e
  have hp := cyl8_medium_half_opposite _ _ (hunit i) (hunit j) (hd hij)
  have hq := cyl8_medium_half_opposite _ _ (hunit i) (hunit k) (hd hik)
  have he : U k = U j := hq.trans hp.symm
  have ht : ⟪U j,-U j⟫ < 0 := by rw [inner_neg_right,hunit]; norm_num
  exact hd hjk (-U j) ht (by rwa [he])

/-- Exactly two upright circular cylinders fit at s=2L in the middle branch,
and arbitrary isometries do not permit a third. -/
theorem cyl8_medium_cylinder_count {ρ L : ℝ} {n : ℕ} (hρ : 0 < ρ)
    (hge : ρ ≤ L) (hs : L < (1+1/√2)*ρ) :
    FitsRefl (cyl8Cylinder ρ L) cube n (2*L) ↔ n ≤ 2 := by
  have hL := hρ.trans_le hge
  refine ⟨cyl8_medium_count hρ hL hs (fun _ hxy hz => ⟨hxy,hz⟩),?_⟩
  intro hn
  exact FitsWith.of_le hn (cyl8_stack hρ hL.le (by linarith) le_rfl
    (fun _ => cyl8_cyl_box hρ.le)).fitsRefl

/-- The same middle-branch capacity holds for regular 4j-gonal prisms. -/
theorem cyl8_medium_prism4_count {j n : ℕ} (hj : 0 < j) {L : ℝ}
    (hge : inr (4*j) ≤ L) (hs : L < (1+1/√2)*inr (4*j)) :
    FitsRefl (prism (4*j) L) cube n (2*L) ↔ n ≤ 2 := by
  have hm : 3 ≤ 4*j := by omega
  have hρ := inr_pos hm
  have hL := hρ.trans_le hge
  refine ⟨cyl8_medium_count hρ hL hs (prism_cyl hm),?_⟩
  intro hn
  exact FitsWith.of_le hn (cyl8_stack hρ hL.le (by linarith) le_rfl
    (fun p h => ⟨(prism4_abs hj h).1,(prism4_abs hj h).2,h.2⟩)).fitsRefl

#print axioms cyl8_medium_count
#print axioms cyl8_medium_cylinder_count
#print axioms cyl8_medium_prism4_count
end
end PackLean.TS1
