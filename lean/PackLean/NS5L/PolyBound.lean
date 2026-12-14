import Mathlib

/-!
# NS5L 段 5：有理数の係数の多項式の区間の評価（2026-12-05、設計 `plan/NS5L_design.md` 14.1 節の L0）

pr3l3 の根（z* は幅 10⁻³⁵ の区間、√3 は幅 10⁻⁴⁵ の区間）での `A(z) + r·B(z)` の上下限を、有理数の
Horner の区間で求める。ほかの件の区間の評価にも使える一般の部品。

* `peval l z`：`l = [c₀, c₁, …]` の多項式 `Σ cₖ zᵏ` を Horner で（実数）。`peval_continuous`。
* `ivp zl zu l`：`0 ≤ zl ≤ z ≤ zu` での `peval l z` の下限・上限（有理数）。`ivp_sound`。
* `linLo`・`linHi`：`A(z) + r·B(z)`（`0 ≤ rl ≤ r ≤ ru`）の下限・上限。`lin_sound`。
* `lin_neg`・`lin_pos`：`0 ≤ B` のとき `A + ru·B < 0 ⇒ A + r·B < 0`・`0 < A + rl·B ⇒ 0 < A + r·B`。
-/

namespace PackLean.NS5L.PolyBound

/-- `l = [c₀, c₁, …]` の多項式の値（Horner）。 -/
noncomputable def peval (l : List ℚ) (z : ℝ) : ℝ := l.foldr (fun c acc => (c : ℝ) + z * acc) 0

theorem peval_nil (z : ℝ) : peval [] z = 0 := rfl

theorem peval_cons (c : ℚ) (t : List ℚ) (z : ℝ) : peval (c :: t) z = (c : ℝ) + z * peval t z := rfl

theorem peval_continuous (l : List ℚ) : Continuous (peval l) := by
  induction l with
  | nil => exact (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
  | cons c t ih =>
    have : peval (c :: t) = fun z => (c : ℝ) + z * peval t z := by
      funext z; simp [peval, List.foldr]
    rw [this]; exact continuous_const.add (continuous_id.mul ih)

/-- 1 段：`acc ∈ [lo, hi]`、`0 ≤ zl ≤ z ≤ zu` のとき `z·acc ∈ [min (zl lo) (zu lo), max (zl hi) (zu hi)]`。 -/
theorem mul_step {zl zu lo hi z a : ℝ} (h0 : 0 ≤ zl) (hl : zl ≤ z) (hu : z ≤ zu) (hlo : lo ≤ a) (hhi : a ≤ hi) :
    min (zl * lo) (zu * lo) ≤ z * a ∧ z * a ≤ max (zl * hi) (zu * hi) := by
  have hz : 0 ≤ z := le_trans h0 hl
  have h1 : z * lo ≤ z * a := mul_le_mul_of_nonneg_left hlo hz
  have h2 : z * a ≤ z * hi := mul_le_mul_of_nonneg_left hhi hz
  constructor
  · rcases le_total 0 lo with h | h
    · exact le_trans (min_le_left _ _) (le_trans (mul_le_mul_of_nonneg_right hl h) h1)
    · exact le_trans (min_le_right _ _) (le_trans (mul_le_mul_of_nonpos_right hu h) h1)
  · rcases le_total 0 hi with h | h
    · exact le_trans h2 (le_trans (mul_le_mul_of_nonneg_right hu h) (le_max_right _ _))
    · exact le_trans h2 (le_trans (mul_le_mul_of_nonpos_right hl h) (le_max_left _ _))

/-- Horner の区間（有理数）。 -/
def ivp (zl zu : ℚ) : List ℚ → ℚ × ℚ
  | [] => (0, 0)
  | c :: t => (c + min (zl * (ivp zl zu t).1) (zu * (ivp zl zu t).1),
               c + max (zl * (ivp zl zu t).2) (zu * (ivp zl zu t).2))

theorem ivp_sound (zl zu : ℚ) (l : List ℚ) {z : ℝ} (h0 : 0 ≤ zl) (hl : (zl : ℝ) ≤ z) (hu : z ≤ zu) :
    ((ivp zl zu l).1 : ℝ) ≤ peval l z ∧ peval l z ≤ ((ivp zl zu l).2 : ℝ) := by
  have h0' : (0 : ℝ) ≤ zl := by exact_mod_cast h0
  induction l with
  | nil => simp [ivp, peval]
  | cons c t ih =>
    have hp : peval (c :: t) z = (c : ℝ) + z * peval t z := by simp [peval, List.foldr]
    obtain ⟨a, b⟩ := mul_step h0' hl hu ih.1 ih.2
    rw [hp]; simp only [ivp]; push_cast
    constructor <;> linarith

/-- `A(z) + r·B(z)` の下限。 -/
def linLo (zl zu rl ru : ℚ) (A B : List ℚ) : ℚ :=
  (ivp zl zu A).1 + min (rl * (ivp zl zu B).1) (ru * (ivp zl zu B).1)

/-- `A(z) + r·B(z)` の上限。 -/
def linHi (zl zu rl ru : ℚ) (A B : List ℚ) : ℚ :=
  (ivp zl zu A).2 + max (rl * (ivp zl zu B).2) (ru * (ivp zl zu B).2)

theorem lin_sound (zl zu rl ru : ℚ) (A B : List ℚ) {z r : ℝ} (h0 : 0 ≤ zl) (hl : (zl : ℝ) ≤ z) (hu : z ≤ zu)
    (hr0 : 0 ≤ rl) (hrl : (rl : ℝ) ≤ r) (hru : r ≤ ru) :
    (linLo zl zu rl ru A B : ℝ) ≤ peval A z + r * peval B z ∧
      peval A z + r * peval B z ≤ (linHi zl zu rl ru A B : ℝ) := by
  have hA := ivp_sound zl zu A h0 hl hu
  have hB := ivp_sound zl zu B h0 hl hu
  have hr0' : (0 : ℝ) ≤ rl := by exact_mod_cast hr0
  obtain ⟨a, b⟩ := mul_step hr0' hrl hru hB.1 hB.2
  simp only [linLo, linHi]; push_cast
  constructor <;> linarith [hA.1, hA.2]

theorem lin_neg {A B r ru : ℝ} (hB : 0 ≤ B) (hr : r ≤ ru) (h : A + ru * B < 0) : A + r * B < 0 := by
  nlinarith [mul_le_mul_of_nonneg_right hr hB]

theorem lin_pos {A B r rl : ℝ} (hB : 0 ≤ B) (hr : rl ≤ r) (h : 0 < A + rl * B) : 0 < A + r * B := by
  nlinarith [mul_le_mul_of_nonneg_right hr hB]

end PackLean.NS5L.PolyBound
