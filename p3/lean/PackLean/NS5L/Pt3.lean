import PackLean.NS5L.Spec

/-!
# NS5L 段 5：三角柱（m = 3）の点の検査を √3 で正確に（2026-12-05）

設計 `plan/NS5L_design.md` 18.1・18.5 節の 1。pr3l3 の大域の木は縮め 10⁻⁵ で作るので、`PtOk.ptOk`（10⁴ 倍の
三角関数の表、誤差 6×10⁻⁵ 前後）では足りない。m = 3 の法線は `(1, 0)`・`(−1/2, ±√3/2)`、`inr 3 = √3/6` なので、
「整数 `a ≤ b√3`」の正確な検査 `leS3`（2 乗で比べる）だけで書ける。

* `leS3 a b`：`a ≤ b√3` の整数の検査。`leS3_sound`。
* `pt3Ok Lnum Lden D p`：点 `p / D` が `prism 3 (Lnum/Lden)` に入ることの整数の検査。`pt3Ok_sound`。
* `inr3`：`inr 3 = √3/6`。
-/

namespace PackLean.NS5L

open Real PackLean.Formal

/-- 整数 `a ≤ b√3` の正確な検査（`b ≥ 0` なら `a ≤ 0` か `a² ≤ 3b²`、`b < 0` なら `a < 0` かつ `3b² ≤ a²`）。 -/
def leS3 (a b : ℤ) : Bool :=
  if 0 ≤ b then (decide (a ≤ 0) || decide (a * a ≤ 3 * (b * b)))
  else (decide (a < 0) && decide (3 * (b * b) ≤ a * a))

/-- 点 `p / D`（分母 `D` の整数 3 個）が `prism 3 (Lnum/Lden)` に入ることの整数の検査。
側面 0：`6 p₀ ≤ √3 D`、側面 1・2：`−3 p₀ ≤ √3 (D ∓ 3 p₁)`、ふた：`2 Lden |p₂| ≤ D Lnum`。 -/
def pt3Ok (Lnum Lden D : ℤ) (p : List ℤ) : Bool :=
  leS3 (6 * p.getD 0 0) D && leS3 (-3 * p.getD 0 0) (D - 3 * p.getD 1 0) &&
    leS3 (-3 * p.getD 0 0) (D + 3 * p.getD 1 0) &&
    decide (2 * Lden * p.getD 2 0 ≤ D * Lnum) && decide (-(D * Lnum) ≤ 2 * Lden * p.getD 2 0)

noncomputable section

theorem sqrt3_sq' : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- **`leS3` の健全性。** -/
theorem leS3_sound {a b : ℤ} (h : leS3 a b = true) : (a : ℝ) ≤ b * √3 := by
  have h3 := sqrt3_sq'
  have h0 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have e : ((b : ℝ) * √3) * ((b : ℝ) * √3) = 3 * ((b : ℝ) * b) := by
    rw [show ((b : ℝ) * √3) * ((b : ℝ) * √3) = (b : ℝ) * b * √3 ^ 2 by ring, h3]; ring
  unfold leS3 at h
  split_ifs at h with hb
  · rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
    have hx : 0 ≤ (b : ℝ) * √3 := mul_nonneg hb' h0
    rcases h with ha | ha
    · have : (a : ℝ) ≤ 0 := by exact_mod_cast ha
      linarith
    · have ha' : (a : ℝ) * a ≤ 3 * ((b : ℝ) * b) := by exact_mod_cast ha
      by_contra hc
      push_neg at hc
      have := mul_lt_mul'' hc hc hx hx
      linarith
  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    obtain ⟨ha, hab⟩ := h
    have hb' : (b : ℝ) < 0 := by exact_mod_cast (not_le.1 hb)
    have ha' : (a : ℝ) < 0 := by exact_mod_cast ha
    have hab' : 3 * ((b : ℝ) * b) ≤ (a : ℝ) * a := by exact_mod_cast hab
    by_contra hc
    push_neg at hc
    -- b√3 < a < 0 なので 0 < −a < −b√3
    have h1 : 0 < -(a : ℝ) := by linarith
    have h2 : -(a : ℝ) < -((b : ℝ) * √3) := by linarith
    have := mul_lt_mul'' h2 h2 h1.le h1.le
    nlinarith

/-- `inr 3 = √3/6`。 -/
theorem inr3 : inr 3 = √3 / 6 := by
  have h3 := sqrt3_sq'
  have hp : (0 : ℝ) < √3 := by positivity
  rw [inr, show ((3 : ℕ) : ℝ) = 3 by norm_num, tan_pi_div_three]
  field_simp
  nlinarith

/-- 三角柱の側面の法線：`k = 0, 1, 2` で `(1, 0)`・`(−1/2, √3/2)`・`(−1/2, −√3/2)`。 -/
theorem trig3 (k : Fin 3) :
    (cos (2 * π * (k : ℕ) / (3 : ℕ)), sin (2 * π * (k : ℕ) / (3 : ℕ))) =
      ![((1 : ℝ), (0 : ℝ)), (-1 / 2, √3 / 2), (-1 / 2, -(√3 / 2))] k := by
  fin_cases k
  · simp
  · have e : 2 * π * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = π - π / 3 := by push_cast; ring
    simp only [Fin.mk_one, Fin.isValue, Fin.val_one] at e ⊢
    rw [e, cos_pi_sub, sin_pi_sub, cos_pi_div_three, sin_pi_div_three]
    simp; norm_num
  · have e : 2 * π * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = π / 3 + π := by push_cast; ring
    simp only [Fin.reduceFinMk, Fin.isValue, Fin.val_two] at e ⊢
    rw [e, cos_add_pi, sin_add_pi, cos_pi_div_three, sin_pi_div_three]
    simp; norm_num

/-- **点の検査の健全性。** -/
theorem pt3Ok_sound {Lnum Lden D : ℤ} (hLd : 0 < Lden) (hD : 0 < D) {p : List ℤ}
    (h : pt3Ok Lnum Lden D p = true) :
    ∃ x ∈ prism 3 ((Lnum : ℝ) / Lden), ∀ j : Fin 3, (D : ℝ) * x j = ((p.getD j.val 0 : ℤ) : ℝ) := by
  simp only [pt3Ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, hz1⟩, hz2⟩ := h
  have s0 := leS3_sound h0
  have s1 := leS3_sound h1
  have s2 := leS3_sound h2
  push_cast at s0 s1 s2
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hLd' : (0 : ℝ) < Lden := by exact_mod_cast hLd
  set x0 : ℝ := ((p.getD 0 0 : ℤ) : ℝ)
  set x1 : ℝ := ((p.getD 1 0 : ℤ) : ℝ)
  refine ⟨WithLp.toLp 2 (fun j => ((p.getD j.val 0 : ℤ) : ℝ) / D), ⟨fun k => ?_, ?_⟩, fun j => ?_⟩
  · have hk := trig3 k
    rw [Prod.ext_iff] at hk
    obtain ⟨hc, hs⟩ := hk
    simp only [Nat.cast_ofNat] at hc hs
    show cos (2 * π * (k : ℕ) / (3 : ℕ)) * (x0 / D) + sin (2 * π * (k : ℕ) / (3 : ℕ)) * (x1 / D)
      ≤ inr 3
    rw [inr3]
    simp only [Nat.cast_ofNat] at hc hs ⊢
    rw [hc, hs]
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_le_iff₀ hD']
    fin_cases k <;> simp <;> nlinarith
  · show |((p.getD 2 0 : ℤ) : ℝ) / D| ≤ (Lnum : ℝ) / Lden / 2
    have a1 : ((2 * Lden * p.getD 2 0 : ℤ) : ℝ) ≤ ((D * Lnum : ℤ) : ℝ) := by exact_mod_cast hz1
    have a2 : ((-(D * Lnum) : ℤ) : ℝ) ≤ ((2 * Lden * p.getD 2 0 : ℤ) : ℝ) := by exact_mod_cast hz2
    push_cast at a1 a2
    set z : ℝ := ((p.getD 2 0 : ℤ) : ℝ)
    rw [abs_le, div_div]
    have hp := mul_pos hD' hLd'
    have e1 : z / D ≤ Lnum / (Lden * 2) := by
      rw [div_le_div_iff₀ hD' (by positivity)]; nlinarith
    have e2 : -((Lnum : ℝ) / (Lden * 2)) ≤ z / D := by
      rw [← neg_div, div_le_div_iff₀ (by positivity) hD']; nlinarith
    exact ⟨e2, e1⟩
  · show (D : ℝ) * (((p.getD j.val 0 : ℤ) : ℝ) / D) = _
    field_simp

end

-- 試し：点 (0, 0, 0) と、頂点の近く。
example : pt3Ok 3 1 16 [0, 0, 0] = true := by decide +kernel
example : leS3 1 1 = true := by decide +kernel
example : leS3 2 1 = false := by decide +kernel
example : leS3 (-2) (-1) = true := by decide +kernel

end PackLean.NS5L
