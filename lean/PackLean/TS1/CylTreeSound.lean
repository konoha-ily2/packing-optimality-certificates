import PackLean.TS1.CylTreeK
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# TS1A2：円柱の側面の木の意味づけ（2026-12-06）

`TS1/CylTree.lean` の整数の区間の演算が実数の値を挟むこと（`Mem`）、木 `chk` が箱を覆うこと、
したがって `chk_root` から **並べた向きの主張** `side_sorted` が出ること。

`side_sorted`：`0 ≤ a₁ ≤ a₂ ≤ a₃`、`a₁² + a₂² + a₃² = 1`、`1 ≤ r ≤ 17/10`、`σ₁, σ₂ = ±1` なら
`B₁² + B₂² + B₃² − (σ₁a₁B₁ + σ₂a₂B₂ + a₃B₃)² < 1`（`Bᵢ = max(r − (√(1−aᵢ²) + r aᵢ/2), 0)`）。
-/

namespace PackLean.TS1

open Real

noncomputable section

/-- 実数 `x` が区間 `I` に入る（`I.1 ≤ D x ≤ I.2`）。 -/
def Mem (x : ℝ) (I : Iv) : Prop := (I.1 : ℝ) ≤ (D : ℝ) * x ∧ (D : ℝ) * x ≤ I.2

theorem D_pos : (0 : ℝ) < (D : ℝ) := by norm_num [D]

theorem D_ne : D ≠ 0 := by norm_num [D]

/-! ## 1. 演算ごとの挟み -/

theorem lo_div {m : ℤ} {z : ℝ} (h : (m : ℝ) ≤ D * z) : ((m / D : ℤ) : ℝ) ≤ z := by
  have h1 : m / D * D ≤ m := Int.ediv_mul_le m D_ne
  have h2 : ((m / D : ℤ) : ℝ) * D ≤ m := by exact_mod_cast h1
  have := D_pos
  nlinarith

theorem hi_div {M : ℤ} {z : ℝ} (h : (D : ℝ) * z ≤ M) : z ≤ (cdiv M : ℝ) := by
  have h1 : (-M) / D * D ≤ -M := Int.ediv_mul_le (-M) D_ne
  have h2 : (((-M) / D : ℤ) : ℝ) * D ≤ -(M : ℝ) := by exact_mod_cast h1
  have := D_pos
  unfold cdiv
  push_cast
  nlinarith

theorem iadd_mem {x y : ℝ} {X Y : Iv} (hx : Mem x X) (hy : Mem y Y) : Mem (x + y) (iadd X Y) := by
  unfold Mem iadd at *; push_cast; constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]

theorem isub_mem {x y : ℝ} {X Y : Iv} (hx : Mem x X) (hy : Mem y Y) : Mem (x - y) (isub X Y) := by
  unfold Mem isub at *; push_cast; constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]

theorem ineg_mem {x : ℝ} {X : Iv} (hx : Mem x X) : Mem (-x) (ineg X) := by
  unfold Mem ineg at *; push_cast; constructor <;> nlinarith [hx.1, hx.2]

theorem const_mem : Mem 1 (D, D) := by unfold Mem; simp

/-- 2 つの区間の積は端の積の最小と最大の間。 -/
theorem mul_bounds {a b c d u v : ℝ} (hu : a ≤ u ∧ u ≤ b) (hv : c ≤ v ∧ v ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ u * v ∧
      u * v ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  obtain ⟨h1, h2⟩ := hu
  obtain ⟨h3, h4⟩ := hv
  constructor
  · have e1 : min (a * v) (b * v) ≤ u * v := by
      rcases le_total 0 v with h | h
      · exact min_le_of_left_le (by nlinarith)
      · exact min_le_of_right_le (by nlinarith)
    have e2 : min (a * c) (a * d) ≤ a * v := by
      rcases le_total 0 a with h | h
      · exact min_le_of_left_le (by nlinarith)
      · exact min_le_of_right_le (by nlinarith)
    have e3 : min (b * c) (b * d) ≤ b * v := by
      rcases le_total 0 b with h | h
      · exact min_le_of_left_le (by nlinarith)
      · exact min_le_of_right_le (by nlinarith)
    exact le_trans (le_min (min_le_of_left_le e2) (min_le_of_right_le e3)) e1
  · have e1 : u * v ≤ max (a * v) (b * v) := by
      rcases le_total 0 v with h | h
      · exact le_max_of_le_right (by nlinarith)
      · exact le_max_of_le_left (by nlinarith)
    have e2 : a * v ≤ max (a * c) (a * d) := by
      rcases le_total 0 a with h | h
      · exact le_max_of_le_right (by nlinarith)
      · exact le_max_of_le_left (by nlinarith)
    have e3 : b * v ≤ max (b * c) (b * d) := by
      rcases le_total 0 b with h | h
      · exact le_max_of_le_right (by nlinarith)
      · exact le_max_of_le_left (by nlinarith)
    exact le_trans e1 (max_le (le_max_of_le_left e2) (le_max_of_le_right e3))

theorem imul_mem {x y : ℝ} {X Y : Iv} (hx : Mem x X) (hy : Mem y Y) : Mem (x * y) (imul X Y) := by
  have hb := mul_bounds hx hy
  have e : (D : ℝ) * x * ((D : ℝ) * y) = D * (D * (x * y)) := by ring
  rw [e] at hb
  unfold imul
  constructor
  · apply lo_div; push_cast; exact hb.1
  · apply hi_div; push_cast; exact hb.2

theorem isq2_mem {x : ℝ} {X : Iv} (hx : Mem x X) : Mem (x ^ 2) (isq2 X) := by
  obtain ⟨h1, h2⟩ := hx
  have e : (D : ℝ) * x * ((D : ℝ) * x) = D * (D * x ^ 2) := by ring
  have hD := D_pos
  unfold isq2
  split_ifs with ha hb
  · have ha' : (0 : ℝ) ≤ X.1 := by exact_mod_cast ha
    constructor
    · apply lo_div; push_cast; rw [← e]; nlinarith
    · apply hi_div; push_cast; rw [← e]; nlinarith
  · have hb' : (X.2 : ℝ) ≤ 0 := by exact_mod_cast hb
    constructor
    · apply lo_div; push_cast; rw [← e]; nlinarith
    · apply hi_div; push_cast; rw [← e]; nlinarith
  · constructor
    · simp only [Int.cast_zero]; positivity
    · apply hi_div; push_cast; rw [← e]
      rcases le_total 0 ((D : ℝ) * x) with h | h
      · exact le_max_of_le_right (by nlinarith)
      · exact le_max_of_le_left (by nlinarith)

theorem iclip_mem {x : ℝ} {X : Iv} (hx : Mem x X) : Mem (max x 0) (iclip X) := by
  obtain ⟨h1, h2⟩ := hx
  have hD := D_pos
  unfold iclip Mem
  dsimp only
  push_cast
  rcases le_total 0 x with h | h
  · rw [max_eq_left h]
    exact ⟨max_le h1 (by positivity), le_trans h2 (le_max_left _ _)⟩
  · rw [max_eq_right h, mul_zero]
    exact ⟨max_le (by nlinarith) le_rfl, le_max_right _ _⟩

theorem ihalf_mem {x : ℝ} {X : Iv} (hx : Mem x X) : Mem (x / 2) (ihalf X) := by
  obtain ⟨h1, h2⟩ := hx
  have a1 : X.1 / 2 * 2 ≤ X.1 := Int.ediv_mul_le _ (by norm_num)
  have a2 : (-X.2) / 2 * 2 ≤ -X.2 := Int.ediv_mul_le _ (by norm_num)
  have b1 : ((X.1 / 2 : ℤ) : ℝ) * 2 ≤ X.1 := by exact_mod_cast a1
  have b2 : (((-X.2) / 2 : ℤ) : ℝ) * 2 ≤ -(X.2 : ℝ) := by exact_mod_cast a2
  unfold ihalf
  constructor
  · nlinarith
  · push_cast; nlinarith

theorem isqrt_mem {y : ℝ} {Y : Iv} (hy : Mem y Y) (h0 : 0 ≤ y) (hok : isqrtOk Y = true) :
    Mem (√y) (isqrt Y) := by
  obtain ⟨h1, h2⟩ := hy
  have hD := D_pos
  have hs := Real.sqrt_nonneg y
  have hss : √y * √y = y := Real.mul_self_sqrt h0
  have eq : ((D : ℝ) * √y) ^ 2 = D * (D * y) := by rw [mul_pow, sq, sq, hss]; ring
  unfold isqrt
  constructor
  · unfold sqLo
    split_ifs with h
    · have hn : (((D * Y.1).toNat : ℤ) : ℝ) = max ((D * Y.1 : ℤ) : ℝ) 0 := by
        rw [Int.toNat_eq_max]; push_cast; rfl
      have hc : ((isq (D * Y.1).toNat : ℕ) : ℝ) * (isq (D * Y.1).toNat : ℕ)
          ≤ (((D * Y.1).toNat : ℕ) : ℝ) := by exact_mod_cast h
      have hc' : ((isq (D * Y.1).toNat : ℕ) : ℝ) * (isq (D * Y.1).toNat : ℕ)
          ≤ max ((D * Y.1 : ℤ) : ℝ) 0 := by
        rw [← hn]; exact_mod_cast hc
      have hm : max ((D * Y.1 : ℤ) : ℝ) 0 ≤ ((D : ℝ) * √y) ^ 2 := by
        rw [eq]; push_cast
        exact max_le (by nlinarith) (by positivity)
      have hp : (0 : ℝ) ≤ (isq (D * Y.1).toNat : ℕ) := Nat.cast_nonneg _
      have hq : (0 : ℝ) ≤ (D : ℝ) * √y := by positivity
      push_cast
      nlinarith
    · simp only [Int.cast_zero]; positivity
  · unfold isqrtOk sqHiOk at hok
    rw [decide_eq_true_eq] at hok
    unfold sqHi
    have hN : (0 : ℤ) ≤ D * Y.2 := by
      have : (0 : ℝ) ≤ ((D * Y.2 : ℤ) : ℝ) := by push_cast; nlinarith
      exact_mod_cast this
    have hn : (((D * Y.2).toNat : ℕ) : ℝ) = ((D * Y.2 : ℤ) : ℝ) := by
      have := Int.toNat_of_nonneg hN
      exact_mod_cast this
    have hc : (((D * Y.2).toNat : ℕ) : ℝ) < ((isq (D * Y.2).toNat : ℕ) + 1 : ℝ) *
        ((isq (D * Y.2).toNat : ℕ) + 1 : ℝ) := by exact_mod_cast hok
    rw [hn] at hc
    have hm : ((D : ℝ) * √y) ^ 2 ≤ ((D * Y.2 : ℤ) : ℝ) := by
      rw [eq]; push_cast; nlinarith
    have hp : (0 : ℝ) ≤ (isq (D * Y.2).toNat : ℕ) := Nat.cast_nonneg _
    have hq : (0 : ℝ) ≤ (D : ℝ) * √y := by positivity
    push_cast
    nlinarith

/-! ## 2. 葉の判定の意味 -/

/-- `Bᵢ` の実の値。 -/
def bR (r u a : ℝ) : ℝ := max (r - (u + r * a / 2)) 0

theorem bI_mem {r u a : ℝ} {R U A : Iv} (hr : Mem r R) (hu : Mem u U) (ha : Mem a A) :
    Mem (bR r u a) (bI R U A) :=
  iclip_mem (isub_mem hr (iadd_mem hu (ihalf_mem (imul_mem hr ha))))

/-- 側面の量 `F`（並べた向き、符号 `σ₁, σ₂`）。 -/
def fR (a1 a2 a3 r σ1 σ2 : ℝ) : ℝ :=
  bR r (√(1 - a1 ^ 2)) a1 ^ 2 + bR r (√(1 - a2 ^ 2)) a2 ^ 2 + bR r (√(a1 ^ 2 + a2 ^ 2)) a3 ^ 2
    - (σ1 * (a1 * bR r (√(1 - a1 ^ 2)) a1) + σ2 * (a2 * bR r (√(1 - a2 ^ 2)) a2)
      + a3 * bR r (√(a1 ^ 2 + a2 ^ 2)) a3) ^ 2

/-- 点 `(a₁, a₂, r)` で主張が成り立つ。 -/
def Good (a1 a2 r : ℝ) : Prop :=
  ∀ a3 σ1 σ2 : ℝ, 0 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1 →
    (σ1 = 1 ∨ σ1 = -1) → (σ2 = 1 ∨ σ2 = -1) → fR a1 a2 a3 r σ1 σ2 < 1

theorem fSig_sound {nb t : ℝ} {NB T : Iv} (hn : Mem nb NB) (ht : Mem t T) (h : fSig NB T = true) :
    nb - t ^ 2 < 1 := by
  unfold fSig at h
  rw [decide_eq_true_eq] at h
  have h1 := (isub_mem hn (isq2_mem ht)).2
  have h2 : ((isub NB (isq2 T)).2 : ℝ) < D := by exact_mod_cast h
  have := D_pos
  nlinarith

theorem fOk_sound {a1 a2 a3 r σ1 σ2 : ℝ} {A1 A2 R : Iv} (h1 : Mem a1 A1) (h2 : Mem a2 A2)
    (hr : Mem r R) (h0 : 0 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3)
    (hu : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1) (hσ1 : σ1 = 1 ∨ σ1 = -1) (hσ2 : σ2 = 1 ∨ σ2 = -1)
    (h : fOk A1 A2 R = true) : fR a1 a2 a3 r σ1 σ2 < 1 := by
  have hD := D_pos
  have ha3 : 0 ≤ a3 := by linarith
  have s1 := isq2_mem h1
  have s2 := isq2_mem h2
  have s12 := iadd_mem s1 s2
  have e3 : √(1 - (a1 ^ 2 + a2 ^ 2)) = a3 := by
    rw [show 1 - (a1 ^ 2 + a2 ^ 2) = a3 ^ 2 by linarith]; exact Real.sqrt_sq ha3
  unfold fOk at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨k0, h⟩ := h
  have m3r := isqrt_mem (isub_mem const_mem s12) (by nlinarith) k0
  rw [e3] at m3r
  rcases h with h | ⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, f1⟩, f2⟩, f3⟩, f4⟩
  · exfalso
    have := m3r.2
    have : (A2.1 : ℝ) ≤ D * a2 := h2.1
    have : ((isqrt (isub (D, D) (iadd (isq2 A1) (isq2 A2)))).2 : ℝ) < A2.1 := by exact_mod_cast h
    nlinarith
  · have m3 : Mem a3 ((max (isqrt (isub (D, D) (iadd (isq2 A1) (isq2 A2)))).1 A2.1),
        (max (isqrt (isub (D, D) (iadd (isq2 A1) (isq2 A2)))).2 A2.1)) := by
      constructor
      · push_cast; exact max_le m3r.1 (by nlinarith [h2.1])
      · push_cast; exact le_max_of_le_left m3r.2
    have u1 := isqrt_mem (isub_mem const_mem s1) (by nlinarith) k1
    have u2 := isqrt_mem (isub_mem const_mem s2) (by nlinarith) k2
    have u3 := isqrt_mem s12 (by positivity) k3
    have b1 := bI_mem hr u1 h1
    have b2 := bI_mem hr u2 h2
    have b3 := bI_mem hr u3 m3
    have nb := iadd_mem (iadd_mem (isq2_mem b1) (isq2_mem b2)) (isq2_mem b3)
    have p1 := imul_mem h1 b1
    have p2 := imul_mem h2 b2
    have p3 := imul_mem m3 b3
    unfold fR
    rcases hσ1 with rfl | rfl <;> rcases hσ2 with rfl | rfl
    · have := fSig_sound nb (iadd_mem (iadd_mem p1 p2) p3) f1
      simpa only [one_mul] using this
    · have := fSig_sound nb (iadd_mem (iadd_mem p1 (ineg_mem p2)) p3) f3
      simpa only [one_mul, neg_one_mul] using this
    · have := fSig_sound nb (iadd_mem (iadd_mem (ineg_mem p1) p2) p3) f2
      simpa only [one_mul, neg_one_mul] using this
    · have := fSig_sound nb (iadd_mem (iadd_mem (ineg_mem p1) (ineg_mem p2)) p3) f4
      simpa only [neg_one_mul] using this

/-- 点が箱に入る。 -/
def InBox (b : Box) (a1 a2 r : ℝ) : Prop := Mem a1 b.1 ∧ Mem a2 b.2.1 ∧ Mem r b.2.2

theorem leafOk_sound {b : Box} (h : leafOk b = true) {a1 a2 r : ℝ} (hb : InBox b a1 a2 r) :
    Good a1 a2 r := by
  intro a3 σ1 σ2 h0 h12 h23 hu hσ1 hσ2
  obtain ⟨m1, m2, mr⟩ := hb
  have hD := D_pos
  unfold leafOk at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exfalso
    have : (b.2.1.2 : ℝ) < b.1.1 := by exact_mod_cast h
    nlinarith [m1.1, m2.2]
  · exfalso
    have q1 := (isq2_mem m1).1
    have q2 := (isq2_mem m2).1
    have : (D : ℝ) < (isq2 b.1).1 + 2 * (isq2 b.2.1).1 := by exact_mod_cast h
    have : a2 ^ 2 ≤ a3 ^ 2 := by nlinarith
    nlinarith
  · refine fOk_sound ?_ ?_ mr h0 h12 h23 hu hσ1 hσ2 h
    · refine ⟨m1.1, ?_⟩
      push_cast
      exact le_min m1.2 (by nlinarith [m2.2])
    · refine ⟨?_, m2.2⟩
      push_cast
      exact max_le m2.1 (by nlinarith [m1.1])

/-- 2 分した箱のどちらかに入る。 -/
theorem split_cover {b : Box} {a1 a2 r : ℝ} (hb : InBox b a1 a2 r) :
    InBox (split b).1 a1 a2 r ∨ InBox (split b).2 a1 a2 r := by
  obtain ⟨m1, m2, mr⟩ := hb
  unfold split
  split_ifs
  · rcases le_total ((D : ℝ) * a1) (((b.1.1 + b.1.2) / 2 : ℤ) : ℝ) with h | h
    · exact Or.inl ⟨⟨m1.1, h⟩, m2, mr⟩
    · exact Or.inr ⟨⟨h, m1.2⟩, m2, mr⟩
  · rcases le_total ((D : ℝ) * a2) (((b.2.1.1 + b.2.1.2) / 2 : ℤ) : ℝ) with h | h
    · exact Or.inl ⟨m1, ⟨m2.1, h⟩, mr⟩
    · exact Or.inr ⟨m1, ⟨h, m2.2⟩, mr⟩
  · rcases le_total ((D : ℝ) * r) (((b.2.2.1 + b.2.2.2) / 2 : ℤ) : ℝ) with h | h
    · exact Or.inl ⟨m1, m2, ⟨mr.1, h⟩⟩
    · exact Or.inr ⟨m1, m2, ⟨h, mr.2⟩⟩

/-- **木の意味。** -/
theorem chk_sound : ∀ (n : ℕ) (b : Box), chk n b = true → ∀ a1 a2 r, InBox b a1 a2 r → Good a1 a2 r
  | 0, b, h, _, _, _, hb => leafOk_sound h hb
  | n + 1, b, h, a1, a2, r, hb => by
    unfold chk at h
    rw [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hl, hr⟩
    · exact leafOk_sound h hb
    · rcases split_cover hb with h' | h'
      · exact chk_sound n _ hl _ _ _ h'
      · exact chk_sound n _ hr _ _ _ h'

/-! ## 3. 並べた向きの主張 -/

/-- **並べた向きの側面の主張**（区間演算の木 1 本、`chk_root`）。 -/
theorem side_sorted {a1 a2 a3 r σ1 σ2 : ℝ} (h0 : 0 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3)
    (hu : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1) (hr1 : 1 ≤ r) (hr2 : r ≤ 17 / 10)
    (hσ1 : σ1 = 1 ∨ σ1 = -1) (hσ2 : σ2 = 1 ∨ σ2 = -1) : fR a1 a2 a3 r σ1 σ2 < 1 := by
  refine chk_sound 24 root chk_root a1 a2 r ?_ a3 σ1 σ2 h0 h12 h23 hu hσ1 hσ2
  have hD : (D : ℝ) = 1099511627776 := by norm_num [D]
  have q1 : a1 ^ 2 ≤ 1 / 3 := by nlinarith
  have q2 : a2 ^ 2 ≤ 1 / 2 := by nlinarith
  have h2 : 0 ≤ a2 := by linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [root, hD] <;> push_cast
  · positivity
  · nlinarith
  · positivity
  · nlinarith
  · linarith
  · linarith

end

end PackLean.TS1
