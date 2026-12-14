import PackLean.NS5L.Pent

/-!
# NS5L 段 2：一般の角柱の点の検査と、内接円の半径の倍角の式（2026-12-02）

設計 `plan/NS5L_design.md` 14.2 節。`Pent.lean` の `pt5Ok`・`pt5Ok_sound` を `m`・`L` について一般にしたもの
（`Pent.lean` は直さない：直すと pr5 の木を作り直すことになる）。

* `TrigTab m cl cu sl su`：表が `10⁴ cos(2πk/m)`・`10⁴ sin(2πk/m)` を挟む、という仮定。
* `ptOk`：点 `p / D`（分母 `D` の整数 3 個）が `prism m (Lnum/Lden)` に入ることの整数の検査
  （側面は表で、`ρ` は `r4/10⁴` で下から）。`ptOk_sound` がその健全性。
* `inr_eq_half`：`inr m = (1 + cos(2π/m)) / (2 sin(2π/m))`（`π/m` の値が Mathlib に無い `m = 8, 12` で使う）。
-/

namespace PackLean.NS5L

open Real PackLean.Formal

noncomputable section

/-- 表が側面の法線の `10⁴` 倍を挟む。 -/
def TrigTab (m : ℕ) (cl cu sl su : Fin m → ℤ) : Prop :=
  ∀ k : Fin m,
    ((cl k : ℝ) ≤ 10000 * cos (2 * π * (k : ℕ) / m) ∧ 10000 * cos (2 * π * (k : ℕ) / m) ≤ cu k) ∧
    ((sl k : ℝ) ≤ 10000 * sin (2 * π * (k : ℕ) / m) ∧ 10000 * sin (2 * π * (k : ℕ) / m) ≤ su k)

/-- 点 `p / D` が `prism m (Lnum/Lden)` に入ることの整数の検査。 -/
def ptOk (m : ℕ) (cl cu sl su : Fin m → ℤ) (r4 Lnum Lden D : ℤ) (p : List ℤ) : Bool :=
  decide (∀ k : Fin m, max (cl k * p.getD 0 0) (cu k * p.getD 0 0) +
      max (sl k * p.getD 1 0) (su k * p.getD 1 0) ≤ D * r4) &&
    decide (2 * Lden * p.getD 2 0 ≤ D * Lnum) && decide (-(D * Lnum) ≤ 2 * Lden * p.getD 2 0)

/-- **点の検査の健全性。** -/
theorem ptOk_sound {m : ℕ} {cl cu sl su : Fin m → ℤ} (ht : TrigTab m cl cu sl su)
    {r4 Lnum Lden D : ℤ} (hρ : (r4 : ℝ) / 10000 ≤ inr m) (hLd : 0 < Lden) (hD : 0 < D)
    {p : List ℤ} (h : ptOk m cl cu sl su r4 Lnum Lden D p = true) :
    ∃ x ∈ prism m ((Lnum : ℝ) / Lden), ∀ j : Fin 3, (D : ℝ) * x j = ((p.getD j.val 0 : ℤ) : ℝ) := by
  simp only [ptOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hk, hz1⟩, hz2⟩ := h
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hLd' : (0 : ℝ) < Lden := by exact_mod_cast hLd
  refine ⟨WithLp.toLp 2 (fun j => ((p.getD j.val 0 : ℤ) : ℝ) / D), ⟨fun k => ?_, ?_⟩, fun j => ?_⟩
  · obtain ⟨⟨c1, c2⟩, ⟨s1, s2⟩⟩ := ht k
    have hk' := hk k
    have hkR : ((max (cl k * p.getD 0 0) (cu k * p.getD 0 0) +
        max (sl k * p.getD 1 0) (su k * p.getD 1 0) : ℤ) : ℝ) ≤ ((D * r4 : ℤ) : ℝ) := by
      exact_mod_cast hk'
    push_cast at hkR
    have m1 := mul_le_max_of (x := ((p.getD 0 0 : ℤ) : ℝ)) c1 c2
    have m2 := mul_le_max_of (x := ((p.getD 1 0 : ℤ) : ℝ)) s1 s2
    have hr : (r4 : ℝ) ≤ 10000 * inr m := by linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 10000)).1 hρ]
    have hDr : (D : ℝ) * r4 ≤ D * (10000 * inr m) := mul_le_mul_of_nonneg_left hr hD'.le
    show cos (2 * π * (k : ℕ) / m) * (((p.getD 0 0 : ℤ) : ℝ) / D) +
      sin (2 * π * (k : ℕ) / m) * (((p.getD 1 0 : ℤ) : ℝ) / D) ≤ inr m
    rw [mul_div_assoc', mul_div_assoc', ← add_div, div_le_iff₀ hD']
    nlinarith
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

/-- 内接円の半径の倍角の式：`inr m = (1 + cos(2π/m)) / (2 sin(2π/m))`。 -/
theorem inr_eq_half {m : ℕ} (hm : 3 ≤ m) :
    inr m = (1 + cos (2 * π / m)) / (2 * sin (2 * π / m)) := by
  have hs := (sin_pi_div_pos hm).ne'
  have hc := (cos_pi_div_pos hm).ne'
  rw [inr, tan_eq_sin_div_cos, show 2 * π / (m : ℝ) = 2 * (π / m) by ring, cos_two_mul, sin_two_mul]
  field_simp
  ring

end

end PackLean.NS5L
