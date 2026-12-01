import Mathlib
import PackLean.A9q.TowerCore

/-!
# A9q stage 1: the field K = ℚ(√5)(√c₁)(√c₃) of dodintet as an integer tower

Design: `plan/A9q_dodintet_eq_design.md` §1.  K = ℚ(γ) (degree 8, way X of `pp/global_opt/NOTES_dodintet.md` §10)
is the tower ℚ ⊂ ℚ(√5) ⊂ ℚ(√5, √c₁) ⊂ ℚ(√5, √c₁, √c₃) with `c₁ = 3(13 + √5)/2 = 18 + 3φ`,
`c₃ = (15 + 3√5)/2 = 6 + 3φ` (φ = (1 + √5)/2), checked exactly in `scratch/a9q/tower_check.py`.
Elements are integers of `ℤ[φ][√c₁][√c₃]` (a common denominator is carried outside, by the user of this file).

* `Zp` (`a + bφ`), `L1` (`a + b√c₁`, `a b : Zp`), `T` (`a + b√c₃`, `a b : L1`), with `add`, `neg`, `sub`, `mul`.
* `toR`: the real embedding with `√5, √c₁, √c₃ > 0`; it is additive and multiplicative (`toR_add`, `toR_mul`, …).
* `sgn`: the exact sign, by the rule for `a + b√d` (`d ≥ 0`): the sign of `a` if `b = 0`, of `b` if `a = 0`,
  the common sign if they agree, else the sign of `a` times the sign of `a² − b²d`.
  **`sgn_spec`**: `SignOk (sgn x) (toR x)` at each level.
-/

namespace PackLean.A9q.Tower

/-- `s` is the sign of `x` -/
def SignOk (s : Int) (x : ℝ) : Prop := (s = 1 ∧ 0 < x) ∨ (s = 0 ∧ x = 0) ∨ (s = -1 ∧ x < 0)


theorem signOk_int (n : Int) : SignOk (Int.sign n) (n : ℝ) := by
  rcases lt_trichotomy n 0 with h | h | h
  · right; right; exact ⟨Int.sign_eq_neg_one_of_neg h, by exact_mod_cast h⟩
  · right; left; subst h; simp
  · left; exact ⟨Int.sign_eq_one_of_pos h, by exact_mod_cast h⟩

theorem comb_spec {sa sb sD : Int} {A B s : ℝ} (hs : 0 < s) (ha : SignOk sa A) (hb : SignOk sb B)
    (hD : SignOk sD (A ^ 2 - B ^ 2 * s ^ 2)) : SignOk (comb sa sb sD) (A + B * s) := by
  have key : (A + B * s) * (A - B * s) = A ^ 2 - B ^ 2 * s ^ 2 := by ring
  unfold SignOk at ha hb
  rcases ha with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩ <;>
  rcases hb with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> simp only [comb] <;> norm_num
  · left; exact ⟨rfl, by positivity⟩
  · left; exact ⟨rfl, by rw [hb]; simpa using ha⟩
  · have hp : 0 < A - B * s := by nlinarith
    unfold SignOk at hD
    rcases hD with ⟨rfl, hD⟩ | ⟨rfl, hD⟩ | ⟨rfl, hD⟩
    · left; exact ⟨rfl, by nlinarith⟩
    · right; left; refine ⟨rfl, ?_⟩
      rw [hD] at key; rcases mul_eq_zero.1 key with h | h
      · exact h
      · linarith
    · right; right; exact ⟨by norm_num, by nlinarith⟩
  · left; exact ⟨rfl, by rw [ha]; positivity⟩
  · right; left; exact ⟨rfl, by rw [ha, hb]; ring⟩
  · right; right; exact ⟨rfl, by rw [ha]; nlinarith⟩
  · have hp : A - B * s < 0 := by nlinarith
    unfold SignOk at hD
    rcases hD with ⟨rfl, hD⟩ | ⟨rfl, hD⟩ | ⟨rfl, hD⟩
    · right; right; exact ⟨by norm_num, by nlinarith⟩
    · right; left; refine ⟨by norm_num, ?_⟩
      rw [hD] at key; rcases mul_eq_zero.1 key with h | h
      · exact h
      · linarith
    · left; exact ⟨by norm_num, by nlinarith⟩
  · right; right; exact ⟨rfl, by rw [hb]; simpa using ha⟩
  · right; right; exact ⟨rfl, by nlinarith⟩

/-! ## Level 1: `ℤ[φ]`, `φ = (1 + √5)/2`, `φ² = φ + 1` -/

noncomputable def phi : ℝ := (1 + √5) / 2

theorem phi_sq : phi ^ 2 = phi + 1 := by
  have h : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold phi; nlinarith

theorem phi_pos : 0 < phi := by unfold phi; positivity

namespace Zp
noncomputable def toR (x : Zp) : ℝ := x.a + x.b * phi

theorem toR_add (x y : Zp) : (add x y).toR = x.toR + y.toR := by simp [add, toR]; ring
theorem toR_neg (x : Zp) : (neg x).toR = -x.toR := by simp [neg, toR]; ring
theorem toR_sub (x y : Zp) : (sub x y).toR = x.toR - y.toR := by simp [sub, toR]; ring
theorem toR_mul (x y : Zp) : (mul x y).toR = x.toR * y.toR := by
  have h := phi_sq
  simp [mul, toR]; linear_combination (-(↑x.b * ↑y.b : ℝ)) * h
theorem toR_ofInt (n : Int) : (ofInt n).toR = n := by simp [ofInt, toR]

theorem sgn_spec (x : Zp) : SignOk x.sgn x.toR := by
  have h5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hc := comb_spec (s := √5) (by positivity) (signOk_int (2 * x.a + x.b)) (signOk_int x.b)
    (by have := signOk_int ((2 * x.a + x.b) ^ 2 - 5 * x.b ^ 2); push_cast at this ⊢; rw [h5]; convert this using 2; ring)
  have he : x.toR = ((2 * x.a + x.b : Int) + (x.b : ℝ) * √5) / 2 := by simp [toR, phi]; ring
  rw [he]; unfold sgn
  unfold SignOk at hc ⊢
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨h1, by positivity⟩
  · right; left; exact ⟨h1, by rw [h2]; simp⟩
  · right; right; exact ⟨h1, by linarith⟩
end Zp


theorem C1_pos : 0 < C1.toR := by simp [C1, Zp.toR]; have := phi_pos; positivity
theorem C3_pos : 0 < C3.toR := by simp [C3, Zp.toR]; have := phi_pos; positivity

/-! ## Level 2: `a + b√c₁` -/

namespace L1
noncomputable def toR (x : L1) : ℝ := x.a.toR + x.b.toR * √C1.toR

theorem toR_add (x y : L1) : (add x y).toR = x.toR + y.toR := by simp [add, toR, Zp.toR_add]; ring
theorem toR_neg (x : L1) : (neg x).toR = -x.toR := by simp [neg, toR, Zp.toR_neg]; ring
theorem toR_sub (x y : L1) : (sub x y).toR = x.toR - y.toR := by simp [sub, toR, Zp.toR_sub]; ring
theorem toR_mul (x y : L1) : (mul x y).toR = x.toR * y.toR := by
  have h : (√C1.toR) ^ 2 = C1.toR := Real.sq_sqrt C1_pos.le
  simp [mul, toR, Zp.toR_add, Zp.toR_mul]; linear_combination (-(x.b.toR * y.b.toR)) * h
theorem toR_ofZp (x : Zp) : (ofZp x).toR = x.toR := by simp [ofZp, toR, Zp.toR]

theorem sgn_spec (x : L1) : SignOk x.sgn x.toR := by
  have h : (√C1.toR) ^ 2 = C1.toR := Real.sq_sqrt C1_pos.le
  unfold sgn toR
  refine comb_spec (Real.sqrt_pos.2 C1_pos) (Zp.sgn_spec _) (Zp.sgn_spec _) ?_
  have := Zp.sgn_spec ((x.a.mul x.a).sub (C1.mul (x.b.mul x.b)))
  rw [Zp.toR_sub, Zp.toR_mul, Zp.toR_mul, Zp.toR_mul] at this
  rw [h]; convert this using 2 <;> ring
end L1

/-! ## Level 3: `a + b√c₃` -/


namespace T
noncomputable def toR (x : T) : ℝ := x.a.toR + x.b.toR * √C3.toR

theorem C3L_toR : C3L.toR = C3.toR := L1.toR_ofZp C3

theorem toR_add (x y : T) : (add x y).toR = x.toR + y.toR := by simp [add, toR, L1.toR_add]; ring
theorem toR_neg (x : T) : (neg x).toR = -x.toR := by simp [neg, toR, L1.toR_neg]; ring
theorem toR_sub (x y : T) : (sub x y).toR = x.toR - y.toR := by simp [sub, toR, L1.toR_sub]; ring
theorem toR_mul (x y : T) : (mul x y).toR = x.toR * y.toR := by
  have h : (√C3.toR) ^ 2 = C3.toR := Real.sq_sqrt C3_pos.le
  simp [mul, toR, L1.toR_add, L1.toR_mul, C3L_toR]; linear_combination (-(x.b.toR * y.b.toR)) * h
theorem toR_ofInt (n : Int) : (ofInt n).toR = n := by
  simp [ofInt, toR, L1.toR_ofZp, Zp.toR_ofInt]

theorem sgn_spec (x : T) : SignOk x.sgn x.toR := by
  have h : (√C3.toR) ^ 2 = C3.toR := Real.sq_sqrt C3_pos.le
  unfold sgn toR
  refine comb_spec (Real.sqrt_pos.2 C3_pos) (L1.sgn_spec _) (L1.sgn_spec _) ?_
  have := L1.sgn_spec ((x.a.mul x.a).sub (C3L.mul (x.b.mul x.b)))
  rw [L1.toR_sub, L1.toR_mul, L1.toR_mul, L1.toR_mul, C3L_toR] at this
  rw [h]; convert this using 2 <;> ring

theorem pos_of_sgn {x : T} (h : x.sgn = 1) : 0 < x.toR := by
  rcases sgn_spec x with ⟨_, h'⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact h'
  · rw [h] at h1; exact absurd h1 (by norm_num)
  · rw [h] at h1; exact absurd h1 (by norm_num)

theorem zero_of_sgn {x : T} (h : x.sgn = 0) : x.toR = 0 := by
  rcases sgn_spec x with ⟨h1, _⟩ | ⟨_, h'⟩ | ⟨h1, _⟩
  · rw [h] at h1; exact absurd h1 (by norm_num)
  · exact h'
  · rw [h] at h1; exact absurd h1 (by norm_num)

theorem nonneg_of_sgn {x : T} (h : x.sgn ≠ -1) : 0 ≤ x.toR := by
  rcases sgn_spec x with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨h1, _⟩
  · exact h'.le
  · exact h'.ge
  · exact absurd h1 h
end T

end PackLean.A9q.Tower
