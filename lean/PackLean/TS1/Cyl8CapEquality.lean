import PackLean.TS1.CapKappa

namespace PackLean.TS1

/-- The cap estimate is strict when the largest absolute component is less than one. -/
theorem cyl8_capK_core_strict {c x y z U V W : ℝ} (hc0 : 0 ≤ c) (hc2 : 2 * c ^ 2 = 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxy : y ≤ x) (hxz : z ≤ x) (hx1 : x < 1) (h1 : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hU : c * (y + z) ≤ U) (hV : x ≤ V) (hW : x ≤ W)
    (hV2 : c * (x + z) ≤ V) (hW2 : c * (x + y) ≤ W) :
    (1 + c) * (x + y + z - 1) < x * U + y * V + z * W := by
  have aU := mul_le_mul_of_nonneg_left hU hx
  rcases lt_or_ge (y + z) 1 with hs | hs
  · have aV := mul_le_mul_of_nonneg_left hV hy
    have aW := mul_le_mul_of_nonneg_left hW hz
    have k := mul_pos (mul_pos (show 0 < 1 + c by linarith) (sub_pos.mpr hx1))
      (sub_pos.mpr hs)
    nlinarith only [aU, aV, aW, k]
  · have aV := mul_le_mul_of_nonneg_left hV2 hy
    have aW := mul_le_mul_of_nonneg_left hW2 hz
    have hS : 3 / 2 ≤ x + y + z := by linarith
    have hc7 : 7 / 10 ≤ c := by nlinarith
    have hprod := mul_nonneg (show 0 ≤ c by exact hc0) (sub_nonneg.mpr hS)
    have hcS : 1 < c * (x + y + z) := by nlinarith only [hprod, hc7]
    have hS2 : (x + y + z) ^ 2 = 1 + 2 * (x * y + y * z + z * x) := by nlinarith
    have k := mul_pos (show 0 < x + y + z - 1 by linarith) (sub_pos.mpr hcS)
    have hh := congrArg (fun t : ℝ => c * t) hS2
    nlinarith only [aU, aV, aW, k, hh]

theorem cyl8_capK_strict_c {c : ℝ} (hc0 : 0 ≤ c) (hc2 : 2 * c ^ 2 = 1) (a0 a1 a2 : ℝ)
    (h : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 1) (h0 : |a0| < 1)
    (h1 : |a1| < 1) (h2 : |a2| < 1) :
    (1 + c) * (|a0| + |a1| + |a2| - 1) <
      |a0| * Real.sqrt (1 - a0 ^ 2) + |a1| * Real.sqrt (1 - a1 ^ 2) +
        |a2| * Real.sqrt (1 - a2 ^ 2) := by
  set x := |a0| with hxd
  set y := |a1| with hyd
  set z := |a2| with hzd
  have hx : 0 ≤ x := abs_nonneg _
  have hy : 0 ≤ y := abs_nonneg _
  have hz : 0 ≤ z := abs_nonneg _
  have h' : x ^ 2 + y ^ 2 + z ^ 2 = 1 := by simp only [hxd, hyd, hzd, sq_abs]; exact h
  have e0 : a0 ^ 2 = x ^ 2 := (sq_abs a0).symm
  have e1 : a1 ^ 2 = y ^ 2 := (sq_abs a1).symm
  have e2 : a2 ^ 2 = z ^ 2 := (sq_abs a2).symm
  rw [e0, e1, e2]
  obtain ⟨u1, u2, u3⟩ := sqrtK_facts (a := x) hc0 hc2 hy hz h'
  obtain ⟨v1, v2, v3⟩ := sqrtK_facts (a := y) hc0 hc2 hx hz (by linarith)
  obtain ⟨w1, w2, w3⟩ := sqrtK_facts (a := z) hc0 hc2 hx hy (by linarith)
  rcases le_total y x with hxy | hxy <;> rcases le_total z x with hxz | hxz <;>
    rcases le_total z y with hyz | hyz
  all_goals first
    | exact cyl8_capK_core_strict hc0 hc2 hx hy hz hxy hxz h0 h' u3 v1 w1 (by linarith) (by linarith)
    | (have := cyl8_capK_core_strict hc0 hc2 hy hx hz (by linarith) (by linarith) h1
          (by linarith) v3 u1 w2 (by linarith) (by linarith)
       linarith)
    | (have := cyl8_capK_core_strict hc0 hc2 hz hx hy (by linarith) (by linarith) h2
          (by linarith) w3 u2 v2 (by linarith) (by linarith)
       linarith)

/-- At equality in the sharp cap bound, the unit axis is a signed coordinate axis. -/
theorem cyl8_capK_equality_axis (a0 a1 a2 : ℝ) (h : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 1)
    (he : (1 + 1 / Real.sqrt 2) * (|a0| + |a1| + |a2| - 1) =
      |a0| * Real.sqrt (1 - a0 ^ 2) + |a1| * Real.sqrt (1 - a1 ^ 2) +
        |a2| * Real.sqrt (1 - a2 ^ 2)) : |a0| = 1 ∨ |a1| = 1 ∨ |a2| = 1 := by
  by_contra! hn
  have h0 : |a0| < 1 := lt_of_le_of_ne (abs_le.mpr (by constructor <;> nlinarith [sq_nonneg a1, sq_nonneg a2])) hn.1
  have h1 : |a1| < 1 := lt_of_le_of_ne (abs_le.mpr (by constructor <;> nlinarith [sq_nonneg a0, sq_nonneg a2])) hn.2.1
  have h2 : |a2| < 1 := lt_of_le_of_ne (abs_le.mpr (by constructor <;> nlinarith [sq_nonneg a0, sq_nonneg a1])) hn.2.2
  exact (ne_of_lt (cyl8_capK_strict_c (by positivity) inv_sqrt_two_sq a0 a1 a2 h h0 h1 h2)) he

#print axioms cyl8_capK_equality_axis

end PackLean.TS1

