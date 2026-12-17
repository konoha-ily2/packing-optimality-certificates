import PackLean.NS5L.LocSound
import PackLean.NS5L.Pr3Root
import PackLean.NS5L.Pr3LocD.Run

/-!
# NS5L 段 5：pr3l3 の R* の近傍（代数の形、2026-12-05）

設計 `plan/NS5L_design.md` 18.3 節の部品 3・5、21 節。近傍の式（`Pr3LocD.Poly` の `dW0`…`dG1`、u の多項式で
係数は `(x, y, z, s, r)` の整数係数の多項式）の値 `uP d X u` について、根の箱 `B5` に入る `X` と
`‖u‖∞ ≤ 1/20` のどの `u` でも

  `0 ≤ W0 ∨ 0 ≤ W1 ∨ 0 ≤ W2 ∨ ((0 < A0 ∧ 0 < A1 ∧ 0 < A2) ∧ (G0 ≤ 0 ∨ G1 ≤ 0))`（`pr3_loc_alg`）。

W・G の定数項（根で 0）は除いてあるので、全体の式はこの値に定数項（G1〜G4 の組み合わせ）を足したもの。
根 `(−Ŷz, Ŷ, z, Ŝ, √3)` が `B5` に入ること（`root_mem`）。幾何の式とのつなぎ（L8・L9）は 18.5 の手順 5。
-/

namespace PackLean.NS5L

open PackLean.NS5L.Core PackLean.NS5L.Pr3LocD
open PackLean.NS5L.PolyBound PackLean.NS5L.Pr3Root

noncomputable section

/-! ## 1. 近傍の式の値と葉の項 -/

/-- 近傍の式の値：`Σ_α c_α(X)·u^α`。 -/
def uP (d : List (List ℕ × List (List ℕ × ℤ))) (X u : List ℝ) : ℝ :=
  polyR u (d.map fun t => (t.1, polyR X (castP t.2)))

/-- 葉の項（`(ρ, θ)` の指数）の実数の係数。 -/
def leafR (dv : Bool) (d : List (List ℕ × List (List ℕ × ℤ))) (X : List ℝ) : List (List ℕ × ℝ) :=
  d.map fun t => ((if dv then t.1.sum - 1 else t.1.sum) :: t.1, polyR X (castP t.2))

theorem relOk_sound {X : List ℝ} (hX : BoxMem (D5 : ℝ) X B5) {dv : Bool} :
    ∀ (d : List (List ℕ × List (List ℕ × ℤ))) (l : List (List ℕ × Iv)), relOk B5 D5 CC dv d l = true →
      CoefRel (CC : ℝ) (leafR dv d X) l ∧ ∀ t ∈ d, t.1.length = 3 ∧ (dv = true → 1 ≤ t.1.sum)
  | [], [], _ => ⟨List.Forall₂.nil, by simp⟩
  | t :: ts, l :: ls, h => by
    simp only [relOk, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨he, hl⟩, hs⟩, hc⟩, hr⟩ := h
    obtain ⟨ih1, ih2⟩ := relOk_sound hX ts ls hr
    have hcm := coefOk_sound (D := (D5 : ℝ)) rfl (by norm_num [D5]) (by norm_num [CC]) hX hc
    refine ⟨List.Forall₂.cons ⟨he.symm, hcm⟩ ih1, ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · refine ⟨hl, fun hd => ?_⟩
      rcases hs with hs | hs
      · rw [hd] at hs; exact absurd hs (by decide)
      · exact hs
    · exact ih2 x hx
  | [], _ :: _, h => by simp [relOk] at h
  | _ :: _, [], h => by simp [relOk] at h

theorem monoR3 (ρ a b c : ℝ) {α : List ℕ} (h : α.length = 3) :
    monoR [ρ * a, ρ * b, ρ * c] α = ρ ^ α.sum * monoR [a, b, c] α := by
  match α, h with
  | [e0, e1, e2], _ => simp only [monoR, List.sum_cons, List.sum_nil, pow_add, mul_pow]; ring

theorem leafR_full {X : List ℝ} (ρ a b c : ℝ) :
    ∀ d : List (List ℕ × List (List ℕ × ℤ)), (∀ t ∈ d, t.1.length = 3) →
      polyR [ρ, a, b, c] (leafR false d X) = uP d X [ρ * a, ρ * b, ρ * c]
  | [], _ => by simp [leafR, uP, polyR]
  | t :: ts, h => by
    have ih := leafR_full (X := X) ρ a b c ts (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [leafR, uP, List.map_cons, polyR] at ih ⊢
    rw [ih, monoR3 ρ a b c (h t (List.mem_cons_self ..))]
    simp only [Bool.false_eq_true, ↓reduceIte, monoR]

theorem leafR_div {X : List ℝ} (ρ a b c : ℝ) :
    ∀ d : List (List ℕ × List (List ℕ × ℤ)), (∀ t ∈ d, t.1.length = 3 ∧ (true = true → 1 ≤ t.1.sum)) →
      ρ * polyR [ρ, a, b, c] (leafR true d X) = uP d X [ρ * a, ρ * b, ρ * c]
  | [], _ => by simp [leafR, uP, polyR]
  | t :: ts, h => by
    have ih := leafR_div (X := X) ρ a b c ts (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [leafR, uP, List.map_cons, polyR] at ih ⊢
    obtain ⟨hl, hs⟩ := h t (List.mem_cons_self ..)
    rw [← ih, monoR3 ρ a b c hl]
    simp only [↓reduceIte, monoR]
    have e : ρ ^ t.1.sum = ρ * ρ ^ (t.1.sum - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (hs rfl)]
    rw [e]; ring

/-! ## 2. 近傍を根の箱 6 つで覆う -/

theorem inL4 {D : ℝ} {a0 a1 a2 a3 b0 b1 b2 b3 : ℤ} {v : Fin 4 → ℝ}
    (h0 : (a0 : ℝ) ≤ D * v 0 ∧ D * v 0 ≤ b0) (h1 : (a1 : ℝ) ≤ D * v 1 ∧ D * v 1 ≤ b1)
    (h2 : (a2 : ℝ) ≤ D * v 2 ∧ D * v 2 ≤ b2) (h3 : (a3 : ℝ) ≤ D * v 3 ∧ D * v 3 ≤ b3) :
    InL D ([a0, a1, a2, a3], [b0, b1, b2, b3]) v := by
  refine ⟨rfl, rfl, fun k => ?_⟩
  fin_cases k <;> simpa

/-- 箱の分母（実数）。 -/
theorem cfgD : ((cfg.D : ℤ) : ℝ) = 20971520 := by simp [cfg]

theorem loc_cover (u : Fin 3 → ℝ) (hu : ∀ i, |u i| ≤ 1 / 20) :
    ∃ v : Fin 4 → ℝ, (∃ b ∈ roots, InL 20971520 b v) ∧ 0 ≤ v 0 ∧
      u 0 = v 0 * v 1 ∧ u 1 = v 0 * v 2 ∧ u 2 = v 0 * v 3 := by
  set m := max |u 0| (max |u 1| |u 2|) with hm
  have m0 : |u 0| ≤ m := le_max_left _ _
  have m1 : |u 1| ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have m2 : |u 2| ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have mle : m ≤ 1 / 20 := max_le (hu 0) (max_le (hu 1) (hu 2))
  have mnn : 0 ≤ m := le_trans (abs_nonneg _) m0
  rcases eq_or_lt_of_le mnn with h0 | hpos
  · -- u = 0
    have z0 : u 0 = 0 := abs_eq_zero.1 (le_antisymm (h0 ▸ m0) (abs_nonneg _))
    have z1 : u 1 = 0 := abs_eq_zero.1 (le_antisymm (h0 ▸ m1) (abs_nonneg _))
    have z2 : u 2 = 0 := abs_eq_zero.1 (le_antisymm (h0 ▸ m2) (abs_nonneg _))
    refine ⟨![0, 1, 0, 0], ⟨_, by simp [roots], inL4 (a0 := 0) (b0 := 1048576) (a1 := 20971520)
      (b1 := 20971520) (a2 := -20971520) (b2 := 20971520) (a3 := -20971520) (b3 := 20971520)
      ?_ ?_ ?_ ?_⟩, ?_, ?_, ?_, ?_⟩ <;> simp [z0, z1, z2] <;> norm_num
  · have th : ∀ i, -1 ≤ u i / m ∧ u i / m ≤ 1 := by
      intro i
      have hi : |u i| ≤ m := by fin_cases i <;> assumption
      rw [abs_le] at hi
      exact ⟨by rw [le_div_iff₀ hpos]; linarith, by rw [div_le_iff₀ hpos]; linarith⟩
    have hρ : ((0 : ℤ) : ℝ) ≤ 20971520 * m ∧ 20971520 * m ≤ ((1048576 : ℤ) : ℝ) := by
      constructor <;> push_cast <;> nlinarith
    have hT : ∀ i, ((-20971520 : ℤ) : ℝ) ≤ 20971520 * (u i / m) ∧
        20971520 * (u i / m) ≤ ((20971520 : ℤ) : ℝ) := by
      intro i; obtain ⟨a, b⟩ := th i; push_cast; constructor <;> nlinarith
    have hfix : ∀ i, u i = m ∨ u i = -m → (u i = m → ((20971520 : ℤ) : ℝ) ≤ 20971520 * (u i / m) ∧
        20971520 * (u i / m) ≤ ((20971520 : ℤ) : ℝ)) ∧ (u i = -m → ((-20971520 : ℤ) : ℝ) ≤
        20971520 * (u i / m) ∧ 20971520 * (u i / m) ≤ ((-20971520 : ℤ) : ℝ)) := by
      intro i _
      refine ⟨fun e => ?_, fun e => ?_⟩
      · rw [e, div_self hpos.ne']; push_cast; norm_num
      · rw [e, neg_div, div_self hpos.ne']; push_cast; norm_num
    have mul_eq : ∀ i, u i = m * (u i / m) := fun i => by field_simp
    have sel : (|u 0| = m) ∨ (|u 1| = m) ∨ (|u 2| = m) := by
      rcases le_total |u 1| |u 2| with h12 | h12
      · rcases le_total |u 0| |u 2| with h02 | h02
        · right; right; rw [hm, max_eq_right h12, max_eq_right h02]
        · left; rw [hm, max_eq_right h12, max_eq_left h02]
      · rcases le_total |u 0| |u 1| with h01 | h01
        · right; left; rw [hm, max_eq_left h12, max_eq_right h01]
        · left; rw [hm, max_eq_left h12, max_eq_left h01]
    refine ⟨![m, u 0 / m, u 1 / m, u 2 / m], ?_, mnn, mul_eq 0, mul_eq 1, mul_eq 2⟩
    rcases sel with e | e | e <;> rcases abs_eq mnn |>.1 e with s | s
    · exact ⟨_, by simp [roots], (inL4 hρ ((hfix 0 (Or.inl s)).1 s) (hT 1) (hT 2) : InL 20971520 (_, _) ![m, u 0 / m, u 1 / m, u 2 / m])⟩
    · exact ⟨_, by simp [roots], (inL4 hρ ((hfix 0 (Or.inr s)).2 s) (hT 1) (hT 2) : InL 20971520 (_, _) ![m, u 0 / m, u 1 / m, u 2 / m])⟩
    · exact ⟨_, by simp [roots], (inL4 hρ (hT 0) ((hfix 1 (Or.inl s)).1 s) (hT 2) : InL 20971520 (_, _) ![m, u 0 / m, u 1 / m, u 2 / m])⟩
    · exact ⟨_, by simp [roots], (inL4 hρ (hT 0) ((hfix 1 (Or.inr s)).2 s) (hT 2) : InL 20971520 (_, _) ![m, u 0 / m, u 1 / m, u 2 / m])⟩
    · exact ⟨_, by simp [roots], (inL4 hρ (hT 0) (hT 1) ((hfix 2 (Or.inl s)).1 s) : InL 20971520 (_, _) ![m, u 0 / m, u 1 / m, u 2 / m])⟩
    · exact ⟨_, by simp [roots], (inL4 hρ (hT 0) (hT 1) ((hfix 2 (Or.inr s)).2 s) : InL 20971520 (_, _) ![m, u 0 / m, u 1 / m, u 2 / m])⟩

/-! ## 3. 主な補題（代数の形） -/

/-- **近傍の補題（代数の形）。** 根の箱の `X` と `‖u‖∞ ≤ 1/20` で、幅の式のどれかが 0 以上、または
面 4 の法線の符号がどれも正で、面 4 の値の式のどちらかの枝が 0 以下。 -/
theorem pr3_loc_alg {X : List ℝ} (hX : BoxMem (D5 : ℝ) X B5) (u : Fin 3 → ℝ)
    (hu : ∀ i, |u i| ≤ 1 / 20) :
    0 ≤ uP dW0 X [u 0, u 1, u 2] ∨ 0 ≤ uP dW1 X [u 0, u 1, u 2] ∨ 0 ≤ uP dW2 X [u 0, u 1, u 2] ∨
      ((0 < uP dA0 X [u 0, u 1, u 2] ∧ 0 < uP dA1 X [u 0, u 1, u 2] ∧ 0 < uP dA2 X [u 0, u 1, u 2]) ∧
        (uP dG0 X [u 0, u 1, u 2] ≤ 0 ∨ uP dG1 X [u 0, u 1, u 2] ≤ 0)) := by
  obtain ⟨rW0, sW0⟩ := relOk_sound hX _ _ relW0
  obtain ⟨rW1, sW1⟩ := relOk_sound hX _ _ relW1
  obtain ⟨rW2, sW2⟩ := relOk_sound hX _ _ relW2
  obtain ⟨rA0, sA0⟩ := relOk_sound hX _ _ relA0
  obtain ⟨rA1, sA1⟩ := relOk_sound hX _ _ relA1
  obtain ⟨rA2, sA2⟩ := relOk_sound hX _ _ relA2
  obtain ⟨rG0, sG0⟩ := relOk_sound hX _ _ relG0
  obtain ⟨rG1, sG1⟩ := relOk_sound hX _ _ relG1
  have hrel : LocRel (CC : ℝ) cfg [leafR true dW0 X, leafR true dW1 X, leafR true dW2 X]
      [(true, leafR false dA0 X), (true, leafR false dA1 X), (true, leafR false dA2 X)]
      [leafR true dG0 X, leafR true dG1 X] := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [cfg]
    · exact .cons rW0 (.cons rW1 (.cons rW2 .nil))
    · exact .cons ⟨rfl, rA0⟩ (.cons ⟨rfl, rA1⟩ (.cons ⟨rfl, rA2⟩ .nil))
    · exact .cons rG0 (.cons rG1 .nil)
  obtain ⟨v, hv, hv0, e0, e1, e2⟩ := loc_cover u hu
  have hg := runL_sound cfgD (by norm_num [CC]) (by norm_num) hrel roots toks run v hv
  have eu : [u 0, u 1, u 2] = [v 0 * v 1, v 0 * v 2, v 0 * v 3] := by rw [e0, e1, e2]
  rw [eu]
  have dv : ∀ {d}, (∀ t ∈ d, t.1.length = 3 ∧ (true = true → 1 ≤ t.1.sum)) →
      uP d X [v 0 * v 1, v 0 * v 2, v 0 * v 3] = v 0 * polyR (vl v) (leafR true d X) :=
    fun h => (leafR_div (v 0) (v 1) (v 2) (v 3) _ h).symm
  have fl : ∀ {d}, (∀ t ∈ d, t.1.length = 3 ∧ (false = true → 1 ≤ t.1.sum)) →
      uP d X [v 0 * v 1, v 0 * v 2, v 0 * v 3] = polyR (vl v) (leafR false d X) :=
    fun h => (leafR_full (v 0) (v 1) (v 2) (v 3) _ (fun t ht => (h t ht).1)).symm
  rw [dv sW0, dv sW1, dv sW2, fl sA0, fl sA1, fl sA2, dv sG0, dv sG1]
  rcases hg with ⟨r, hr, hp⟩ | ⟨ha, r, hr, hn⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · left; exact mul_nonneg hv0 hp.le
    · right; left; exact mul_nonneg hv0 hp.le
    · right; right; left; exact mul_nonneg hv0 hp.le
  · right; right; right
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simpa using ha _ (List.mem_cons_self ..)
    · simpa using ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · simpa using ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · left; exact mul_nonpos_of_nonneg_of_nonpos hv0 hn.le
      · right; exact mul_nonpos_of_nonneg_of_nonpos hv0 hn.le

/-! ## 4. 根は根の箱に入る -/

theorem ivmem_of_rat {v : ℝ} {ql qu : ℚ} {lo hi : ℤ} (h1 : (ql : ℝ) ≤ v) (h2 : v ≤ qu)
    (a : (lo : ℚ) ≤ (D5 : ℚ) * ql) (b : (D5 : ℚ) * qu ≤ hi) : IvMem ((D5 : ℝ) * v) ⟨lo, hi⟩ := by
  have hD : (0 : ℝ) ≤ (D5 : ℝ) := by norm_num [D5]
  have a' : (lo : ℝ) ≤ (D5 : ℝ) * ql := by exact_mod_cast a
  have b' : (D5 : ℝ) * qu ≤ hi := by exact_mod_cast b
  exact ⟨le_trans a' (mul_le_mul_of_nonneg_left h1 hD), le_trans (mul_le_mul_of_nonneg_left h2 hD) b'⟩

/-- 根 `(−Ŷz, Ŷ, z, Ŝ, √3)`（`z ∈ [zl, zu]`）は根の箱 `B5` に入る。 -/
theorem root_mem {z : ℝ} (hl : (zl : ℝ) ≤ z) (hu : z ≤ zu) :
    BoxMem (D5 : ℝ) [-(Yh √3 z * z), Yh √3 z, z, Sh √3 z, √3] B5 := by
  obtain ⟨y1, y2⟩ := Yh_iv hl hu
  obtain ⟨s1, s2⟩ := Sh_iv hl hu
  obtain ⟨r1, r2⟩ := sqrt3_mem
  have yu0 : linHi zl zu rl ru YA YB < (0 : ℚ) := by norm_num [linHi, ivp, YA, YB, zl, zu, rl, ru]
  have zl0 : (0 : ℚ) < zl := by norm_num [zl]
  have yu0' : (linHi zl zu rl ru YA YB : ℝ) < 0 := by exact_mod_cast yu0
  have zl0' : (0 : ℝ) < zl := by exact_mod_cast zl0
  have x1 : (((-linHi zl zu rl ru YA YB) * zl : ℚ) : ℝ) ≤ -(Yh √3 z * z) := by
    push_cast; nlinarith
  have x2 : -(Yh √3 z * z) ≤ (((-linLo zl zu rl ru YA YB) * zu : ℚ) : ℝ) := by
    push_cast; nlinarith
  simp only [B5]
  refine .cons (ivmem_of_rat x1 x2 ?_ ?_) (.cons (ivmem_of_rat y1 y2 ?_ ?_)
    (.cons (ivmem_of_rat hl hu ?_ ?_) (.cons (ivmem_of_rat s1 s2 ?_ ?_) (.cons (ivmem_of_rat r1 r2 ?_ ?_) .nil))))
    <;> norm_num [D5, linLo, linHi, ivp, YA, YB, SA, SB, zl, zu, rl, ru]

end

end PackLean.NS5L
