import PackLean.TS1.Cyl8CriticalRim
import PackLean.TS1.Cyl8InwardQuarter

namespace PackLean.TS1

open Real PackLean.Formal PackLean.NS5L Set
open scoped Pointwise RealInnerProductSpace
noncomputable section

private theorem cyl8_critical_local_half {m : ℕ} (hm : 3 ≤ m) (hnd : ¬ 8 ∣ m)
    (g : Motion) (hg : g '' prism m ((1+1/√2)*inr m) ⊆ (2*((1+1/√2)*inr m)) • cube) :
    ∃ u : E3, u ≠ 0 ∧ ∀ v : E3, ⟪u,v⟫ < 0 →
      ∃ ε : ℝ, 0<ε ∧ ∀ t : ℝ, 0<t → t<ε →
        g.symm 0+t • v ∈ interior (prism m ((1+1/√2)*inr m)) := by
  let ρ := inr m
  let L := (1+1/√2)*ρ
  let y := g.symm 0
  have hρ : 0<ρ := inr_pos hm
  have hL : 0<L := by positivity
  obtain ⟨hxy,hz⟩ := cyl8_critical_local hρ le_rfl (prism_cyl hm) g hg
  change y 0^2+y 1^2≤ρ^2 at hxy
  change |y 2|≤L/2 at hz
  have hzy : (y 2)^2 ≤ (L/2)^2 :=
    sq_le_sq.mpr (by simpa only [abs_of_nonneg (by positivity : 0≤L/2)] using hz)
  rcases lt_or_eq_of_le hz with hz' | hz'
  · let A := if y 0^2+y 1^2=ρ^2 then y 0 else 1
    let B := if y 0^2+y 1^2=ρ^2 then y 1 else 0
    let u : E3 := WithLp.toLp 2 ![A,B,0]
    have hAB : 0 < A^2+B^2 := by
      by_cases h : y 0^2+y 1^2=ρ^2
      · dsimp only [A,B]; rw [ite_eq_left h,ite_eq_left h,h]; positivity
      · dsimp only [A,B]; rw [ite_eq_right h,ite_eq_right h]; norm_num
    have hu : u ≠ 0 := by
      intro h
      have ea : A=0 := by simpa [u] using congrArg (fun z : E3 => z 0) h
      have eb : B=0 := by simpa [u] using congrArg (fun z : E3 => z 1) h
      simp [ea,eb] at hAB
    refine ⟨u,hu,?_⟩
    intro v hv
    have hs : y 0^2+y 1^2=ρ^2 → 2*(y 0*v 0+y 1*v 1)<0 := by
      intro h
      have hh : A*v 0+B*v 1 < 0 := by
        simpa [u,PiLp.inner_apply,Fin.sum_univ_three,mul_comm] using hv
      dsimp only [A,B] at hh
      rw [ite_eq_left h,ite_eq_left h] at hh
      linarith
    have hsz : (y 2)^2=(L/2)^2 → 2*y 2*v 2<0 := by
      intro h
      have hh : |y 2| < |L/2| := by
        rw [abs_of_pos (show 0 < L/2 by positivity)]
        exact hz'
      exact (ne_of_lt ((sq_lt_sq).mpr hh) h).elim
    obtain ⟨εr,hεr,hr⟩ := cyl8_strict_after (B := v 0^2+v 1^2) hxy hs
    obtain ⟨εz,hεz,hz⟩ := cyl8_strict_after (B := v 2^2) hzy hsz
    refine ⟨min εr εz,lt_min hεr hεz,?_⟩
    intro t ht htt
    have tr := hr t ht (htt.trans_le (min_le_left _ _))
    have tz := hz t ht (htt.trans_le (min_le_right _ _))
    apply mem_interior_of_cyl (prism_cyl hm)
    · simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      nlinarith only [tr]
    · apply (lt_of_pow_lt_pow_left₀ (n := 2) (by positivity : 0 ≤ L/2))
      simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,sq_abs]
      nlinarith only [tz]
  · have hless (j : Fin m) : cos (2*π*(j:ℕ)/m)*y 0 + sin (2*π*(j:ℕ)/m)*y 1 < ρ := by
      have he := ((prism_cyl hm) y hxy hz).1 j
      exact lt_of_le_of_ne he (fun h => hnd (cyl8_critical_rim_dvd hm g hg hz' ⟨j,h⟩))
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
    let T (j : Fin m) : Set ℝ := {t | cos (2*π*(j:ℕ)/m)*(y 0+t*v 0) +
        sin (2*π*(j:ℕ)/m)*(y 1+t*v 1) < ρ}
    have hOpen : IsOpen (⋂ j, T j) := isOpen_iInter_of_finite
      (fun _ => isOpen_lt (by dsimp only [T]; fun_prop) continuous_const)
    have hmem : (0 : ℝ) ∈ ⋂ j, T j := by
      apply mem_iInter.mpr
      intro j
      simpa [T] using hless j
    obtain ⟨εs,hεs,hside⟩ := Metric.isOpen_iff.mp hOpen 0 hmem
    refine ⟨min εs εz,lt_min hεs hεz,?_⟩
    intro t ht htt
    have ts : t ∈ Metric.ball (0:ℝ) εs := by
      rw [Metric.mem_ball, Real.dist_eq,sub_zero,abs_of_pos ht]
      exact htt.trans_le (min_le_left _ _)
    have tz := hzstep t ht (htt.trans_le (min_le_right _ _))
    apply mem_interior_prism
    · intro j
      have hs := mem_iInter.mp (hside ts) j
      simpa [T,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] using hs
    · apply (lt_of_pow_lt_pow_left₀ (n := 2) (by positivity : 0 ≤ L/2))
      simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,sq_abs]
      nlinarith only [tz]

private theorem cyl8_critical_global_half {m : ℕ} (hm : 3 ≤ m) (hnd : ¬ 8 ∣ m)
    (g : Motion) (hg : g '' prism m ((1+1/√2)*inr m) ⊆ (2*((1+1/√2)*inr m)) • cube) :
    ∃ u : E3, u ≠ 0 ∧ ∀ w : E3, ⟪u,w⟫ < 0 →
      ∃ ε : ℝ, 0<ε ∧ ∀ t : ℝ, 0<t → t<ε →
        t • w ∈ interior (g '' prism m ((1+1/√2)*inr m)) := by
  let y := g.symm 0
  let r := g.linearIsometryEquiv
  obtain ⟨u,hu,hinside⟩ := cyl8_critical_local_half hm hnd g hg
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

private theorem cyl8_disjoint_half_opposite (u v : E3)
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

/-- At the critical height, non-eightfold prisms have capacity at most two,
for arbitrary rotations, reflections and translations. -/
theorem cyl8_critical_non8_count {m n : ℕ} (hm : 3 ≤ m) (hnd : ¬ 8 ∣ m)
    (hf : FitsRefl (prism m ((1+1/√2)*inr m)) cube n (2*((1+1/√2)*inr m))) :
    n ≤ 2 := by
  classical
  obtain ⟨g,_,hfit,hdis⟩ := hf
  have hh (i : Fin n) := cyl8_critical_global_half hm hnd (g i) (hfit i)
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
  have hp := cyl8_disjoint_half_opposite _ _ (hunit i) (hunit j) (hd hij)
  have hq := cyl8_disjoint_half_opposite _ _ (hunit i) (hunit k) (hd hik)
  have he : U k = U j := hq.trans hp.symm
  have ht : ⟪U j,-U j⟫ < 0 := by rw [inner_neg_right,hunit]; norm_num
  exact hd hjk (-U j) ht (by rwa [he])

#print axioms cyl8_critical_non8_count

end
end PackLean.TS1

