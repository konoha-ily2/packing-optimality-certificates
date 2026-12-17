import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import PackLean.TS1.Cyl8Corner

/-! A side normal at 45 degrees modulo 90 degrees from another side normal
is possible only if eight divides the polygon order. -/
namespace PackLean.TS1
open Real

theorem cyl8_dvd_of_cos_twice {m : ℕ} (hm : 0 < m) (d : ℕ)
    (h : cos (4 * π * (d : ℝ) / m) = 0) : 8 ∣ m := by
  obtain ⟨k,hk⟩ := Real.cos_eq_zero_iff.mp h
  have hπ := Real.pi_pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hp : 0 ≤ 4 * π * (d : ℝ) / m := by positivity
  have hk0 : (0 : ℤ) ≤ k := by
    by_contra! hn
    have hkn : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have hh : (2 * (k : ℝ) + 1) * π / 2 < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hπ) (by norm_num)
    linarith
  have hc : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk0
  have hr : (m : ℝ) * (2 * (k.toNat : ℝ) + 1) = 8 * (d : ℝ) := by
    rw [hc]
    field_simp at hk
    linear_combination -hk
  exact cyl8_dvd_of_angle_index (by exact_mod_cast hr)

theorem cyl8_dvd_of_face_angles {m : ℕ} (hm : 0 < m) (θ : ℝ) (i j : Fin m)
    (h : cos ((θ+2*π*(i : ℕ)/m)-(θ+2*π*(j : ℕ)/m)) ^ 2 = 1/2) : 8 ∣ m := by
  let a := (θ+2*π*(i : ℕ)/m)-(θ+2*π*(j : ℕ)/m)
  have hcos : cos (2*a) = 0 := by rw [cos_two_mul]; linarith
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rcases le_total (i : ℕ) (j : ℕ) with hle | hle
  · have he : -(2*a) = 4*π*(((j : ℕ)-(i : ℕ) : ℕ) : ℝ)/m := by
      dsimp [a]
      rw [Nat.cast_sub hle]
      ring
    have hn := hcos
    rw [← cos_neg (2*a), he] at hn
    exact cyl8_dvd_of_cos_twice hm _ hn
  · have he : 2*a = 4*π*(((i : ℕ)-(j : ℕ) : ℕ) : ℝ)/m := by
      dsimp [a]
      rw [Nat.cast_sub hle]
      ring
    rw [he] at hcos
    exact cyl8_dvd_of_cos_twice hm _ hcos

#print axioms cyl8_dvd_of_face_angles
end PackLean.TS1
