import PackLean.NS5L.HullEq
import PackLean.TS1.Cyl8Upper

namespace PackLean.TS1

open Real PackLean.Formal PackLean.NS5L Set
noncomputable section

theorem cyl8_prism_abs_le_circR {m : ℕ} (hm : 3 ≤ m) {L : ℝ}
    {p : E3} (hp : p ∈ prism m L) (i : Fin 3) (hi : i = 0 ∨ i = 1) : |p i| ≤ circR m := by
  have hR : 0 ≤ circR m := by
    unfold circR
    exact (one_div_pos.mpr (mul_pos (by norm_num) (sin_pi_div_pos hm))).le
  rw [prism_eq_convexHull hm] at hp
  have hv {v : E3} (h : v ∈ prismV m L) : |v i| ≤ circR m := by
    obtain ⟨j,h0,h1,-⟩ := h
    rcases hi with e | e
    · rw [e,h0,abs_mul,abs_of_nonneg hR]
      exact mul_le_of_le_one_right hR (abs_cos_le_one _)
    · rw [e,h1,abs_mul,abs_of_nonneg hR]
      exact mul_le_of_le_one_right hR (abs_sin_le_one _)
  have hh (σ : ℝ) (hσ : |σ| = 1) : σ*p i ≤ circR m := by
    have hlin : IsLinearMap ℝ (fun y : E3 => σ*y i) :=
      ⟨fun x y => by simp only [PiLp.add_apply]; ring,
        fun a x => by simp only [PiLp.smul_apply,smul_eq_mul]; ring⟩
    exact convexHull_min
      (fun v h => (le_abs_self (σ * v i)).trans (by rw [abs_mul,hσ,one_mul]; exact hv h))
      (convex_halfSpace_le hlin _) hp
  exact abs_le.mpr ⟨by linarith [hh (-1) (by norm_num)], by simpa using hh 1 (by norm_num)⟩

theorem cyl8_critical_prism_two_ge_four {m : ℕ} (hm : 4 ≤ m) :
    let L := (1+1/√2)*inr m
    Fits (prism m L) cube 2 (2*L) := by
  dsimp only
  let L := (1+1/√2)*inr m
  have hm3 : 3 ≤ m := by omega
  have hρ : 0 < inr m := inr_pos hm3
  have hL : 0 < L := by positivity
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have ha : π / (m:ℝ)  ≤  π/4 := by
    apply (div_le_iff₀ (by linarith)).2
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hm')]
  have hb : √2/2  ≤  cos (π/m) := by
    rw [← cos_pi_div_four]
    exact cos_le_cos_of_nonneg_of_le_pi (pi_div_pos hm3).le (by linarith [Real.pi_pos]) ha
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √(2:ℝ) := by positivity
  have hR : 0 ≤ circR m := by
    unfold circR
    exact (one_div_pos.mpr (mul_pos (by norm_num) (sin_pi_div_pos hm3))).le
  have he := circR_mul_cos hm3
  have hr := mul_le_mul_of_nonneg_left hb hR
  rw [he] at hr
  have hr' := mul_le_mul_of_nonneg_right hr hs0.le
  have hsub := congrArg (fun x : ℝ => circR m*x) hs
  have h1 : circR m  ≤  √2*inr m := by nlinarith only [hr',hsub]
  have hinv : 1/√(2:ℝ)=√2/2 := by
    field_simp
    nlinarith only [hs]
  have h2 : √(2:ℝ)  ≤  1+1/√2 := by rw [hinv]; nlinarith only [hs,hs0]
  have hRL : circR m  ≤  L := h1.trans (mul_le_mul_of_nonneg_right h2 hρ.le)
  exact cyl8_stack hL hL.le le_rfl le_rfl (fun p hp =>
    ⟨(cyl8_prism_abs_le_circR hm3 hp 0 (Or.inl rfl)).trans hRL,
     (cyl8_prism_abs_le_circR hm3 hp 1 (Or.inr rfl)).trans hRL,hp.2⟩)

#print axioms cyl8_critical_prism_two_ge_four

end
end PackLean.TS1

