import PackLean.TS1.CylSide

/-! A horizontal support of a regular prism equal to the inscribed radius
has to occur at the direction of a side face. -/
namespace PackLean.TS1

open Real PackLean.Formal PackLean.NS5L

theorem cyl8_support_direction {m : ℕ} (hm : 3 ≤ m) {L a b : ℝ} (hL : 0 < L)
    (hu : a^2+b^2 = 1) (hbound : ∀ p ∈ prism m L, a*p 0+b*p 1 ≤ inr m) :
    ∃ k : Fin m, cos (2*π*(k : ℕ)/m) = a ∧ sin (2*π*(k : ℕ)/m) = b := by
  let d : E3 := WithLp.toLp 2 ![a,b,0]
  let p : E3 := WithLp.toLp 2 ![inr m*a,inr m*b,0]
  have hρ := inr_pos hm
  by_contra! hnone
  have hpi : p ∈ interior (prism m L) := by
    apply mem_interior_prism
    · intro k
      let c := cos (2*π*(k : ℕ)/m)
      let s := sin (2*π*(k : ℕ)/m)
      have hunit : c^2+s^2 = 1 := cos_sq_add_sin_sq _
      have hle : c*a+s*b ≤ 1 := by nlinarith [sq_nonneg (c-a), sq_nonneg (s-b)]
      have hlt : c*a+s*b < 1 := by
        by_contra! h
        have hc : c = a := by nlinarith [sq_nonneg (s-b)]
        have hs : s = b := by nlinarith [sq_nonneg (c-a)]
        exact hnone k hc hs
      change c*(inr m*a)+s*(inr m*b) < inr m
      have h := mul_lt_mul_of_pos_left hlt hρ
      linarith
    · change |(0:ℝ)| < L/2
      simpa using (show 0 < L/2 by positivity)
  have hd : d ≠ 0 := by
    intro hh
    have e0 : a = 0 := by simpa [d] using congrArg (fun x : E3 => x 0) hh
    have e1 : b = 0 := by simpa [d] using congrArg (fun x : E3 => x 1) hh
    simp [e0,e1] at hu
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hpi)
  have hdpos : 0 < ‖d‖ := norm_pos_iff.2 hd
  let t := ε/(2*‖d‖)
  have ht : 0 < t := by positivity
  have hnear : p+t • d ∈ Metric.ball p ε := by
    have he : t*‖d‖ = ε/2 := by dsimp [t]; field_simp
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht, he]
    linarith
  have hh := hbound _ (hball hnear)
  rw [PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul] at hh
  change a*(inr m*a+t*a)+b*(inr m*b+t*b) ≤ inr m at hh
  have hval : a*(inr m*a+t*a)+b*(inr m*b+t*b) = inr m + t := by
    linear_combination (inr m+t)*hu
  rw [hval] at hh
  linarith

#print axioms cyl8_support_direction

end PackLean.TS1
