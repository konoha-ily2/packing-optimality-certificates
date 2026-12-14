import PackLean.NS5L.IvArith
import PackLean.NS5L.IvPolySound
import PackLean.NS5L.Quat

/-!
# NS5L 段 5：`IvArith` の健全性（2026-12-05）

設計 `plan/NS5L_design.md` 22 節。区間の係数の多項式 `p : IP` が 3 変数の実数の関数 `f` を **表す**
（`Enc C p f`）：実数の係数の並び `rp` があって、項ごとに指数が同じで `C·係数 ∈ 区間`、どの点でも
`f a b c = Σ 係数·aᵉ⁰bᵉ¹cᵉ²`。`Enc` は和・差・整数倍・区間の定数倍・積で保たれる（`enc_add` …
`enc_mul`）。関数の側は同じ形の組み立て `fadd`…`fmul` で書く。

葉の形へ：`enc_leaf_full`（`u = ρθ` を入れた 4 変数の式）、`enc_leaf_div`（`f 0 0 0 = 0` のとき定数項を除いて
`ρ` で割った式）。書き出した区間へ広げる `coefRel_sub`。区間の四元数 `iqMul_mem`・`rowDot_mem`。
-/

namespace PackLean.NS5L

open PackLean.NS5L.Core

noncomputable section

/-! ## 1. 区間の演算 -/

theorem ivMulC_mem {C x y : ℝ} {Cz : ℤ} (hC : (Cz : ℝ) = C) (hC0 : 0 < Cz) {I J : Iv}
    (hx : IvMem (C * x) I) (hy : IvMem (C * y) J) : IvMem (C * (x * y)) (ivMulC Cz I J) := by
  obtain ⟨h1, h2⟩ := ivM_mem hx hy
  have hC' : (0 : ℝ) < C := by rw [← hC]; exact_mod_cast hC0
  have e1 := Int.ediv_mul_le (mulLo I J) hC0.ne'
  have e2 := Int.ediv_mul_le (-(mulHi I J)) hC0.ne'
  have e1' : ((mulLo I J / Cz : ℤ) : ℝ) * C ≤ (mulLo I J : ℝ) := by
    rw [← hC]; exact_mod_cast e1
  have e2' : ((-(mulHi I J) / Cz : ℤ) : ℝ) * C ≤ -(mulHi I J : ℝ) := by
    rw [← hC]; exact_mod_cast e2
  simp only [ivM] at h1 h2
  constructor
  · show ((mulLo I J / Cz : ℤ) : ℝ) ≤ C * (x * y)
    refine le_of_mul_le_mul_right ?_ hC'
    calc ((mulLo I J / Cz : ℤ) : ℝ) * C ≤ (mulLo I J : ℝ) := e1'
      _ ≤ C * x * (C * y) := h1
      _ = C * (x * y) * C := by ring
  · show C * (x * y) ≤ ((-(-(mulHi I J) / Cz) : ℤ) : ℝ)
    rw [Int.cast_neg]
    refine le_of_mul_le_mul_right ?_ hC'
    calc C * (x * y) * C = C * x * (C * y) := by ring
      _ ≤ (mulHi I J : ℝ) := h2
      _ ≤ -((-(mulHi I J) / Cz : ℤ) : ℝ) * C := by linarith

theorem ivNeg_mem {x : ℝ} {I : Iv} (h : IvMem x I) : IvMem (-x) (ivNeg I) := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · show ((-I.hi : ℤ) : ℝ) ≤ -x
    push_cast; linarith
  · show -x ≤ ((-I.lo : ℤ) : ℝ)
    push_cast; linarith

theorem exEq_iff {a b : Ex} : exEq a b = true ↔ a = b := by
  obtain ⟨a0, a1, a2⟩ := a
  obtain ⟨b0, b1, b2⟩ := b
  simp [exEq, and_assoc]

/-! ## 2. 実数の係数の多項式と対応 -/

/-- 単項式の値 `aᵉ⁰ bᵉ¹ cᵉ²`。 -/
def exR (a b c : ℝ) (e : Ex) : ℝ := a ^ e.1 * b ^ e.2.1 * c ^ e.2.2

/-- 多項式の値。 -/
def evP (a b c : ℝ) : List (Ex × ℝ) → ℝ
  | [] => 0
  | t :: ts => t.2 * exR a b c t.1 + evP a b c ts

/-- 実数の係数と区間の係数の対応。 -/
def RelP (C : ℝ) (rp : List (Ex × ℝ)) (p : IP) : Prop :=
  List.Forall₂ (fun x t => x.1 = t.1 ∧ IvMem (C * x.2) t.2) rp p

theorem evP_cons (a b c : ℝ) (t : Ex × ℝ) (ts : List (Ex × ℝ)) :
    evP a b c (t :: ts) = t.2 * exR a b c t.1 + evP a b c ts := rfl

theorem exR_add (a b c : ℝ) (e f : Ex) : exR a b c (exAdd e f) = exR a b c e * exR a b c f := by
  simp only [exR, exAdd, pow_add]; ring

theorem exR_zero {e : Ex} (h : e ≠ (0, 0, 0)) : exR 0 0 0 e = 0 := by
  obtain ⟨e0, e1, e2⟩ := e
  simp only [exR]
  by_cases h0 : e0 = 0
  · by_cases h1 : e1 = 0
    · have h2 : e2 ≠ 0 := by
        intro h2; exact h (by rw [h0, h1, h2])
      rw [zero_pow h2, mul_zero]
    · rw [zero_pow h1, mul_zero, zero_mul]
  · rw [zero_pow h0, zero_mul, zero_mul]

theorem relP_ins {C : ℝ} {rp : List (Ex × ℝ)} {p : IP} (h : RelP C rp p) (e : Ex) {x : ℝ} {c : Iv}
    (hx : IvMem (C * x) c) :
    ∃ rp', RelP C rp' (pIns e c p) ∧
      ∀ a b c', evP a b c' rp' = evP a b c' rp + x * exR a b c' e := by
  induction h with
  | nil => exact ⟨[(e, x)], .cons ⟨rfl, hx⟩ .nil, fun a b c' => by simp [evP]⟩
  | @cons r t rs ts hrt hrest ih =>
    by_cases he : exEq t.1 e = true
    · have e1 : r.1 = e := hrt.1.trans (exEq_iff.1 he)
      refine ⟨(r.1, r.2 + x) :: rs, ?_, fun a b c' => ?_⟩
      · simp only [pIns, he, ↓reduceIte]
        refine .cons ⟨hrt.1, ?_⟩ hrest
        have := ivMem_add hrt.2 hx
        rw [← mul_add] at this
        exact this
      · rw [evP_cons, evP_cons]
        show (r.2 + x) * exR a b c' r.1 + evP a b c' rs = _
        rw [e1]; ring
    · obtain ⟨rp', h1, h2⟩ := ih
      refine ⟨r :: rp', ?_, fun a b c' => ?_⟩
      · simp only [pIns, he, ↓reduceIte]
        exact .cons hrt h1
      · rw [evP_cons, evP_cons, h2]; ring

theorem relP_add {C : ℝ} {rq : List (Ex × ℝ)} {q : IP} (hq : RelP C rq q) :
    ∀ {rp : List (Ex × ℝ)} {p : IP}, RelP C rp p →
      ∃ rp', RelP C rp' (pAdd p q) ∧ ∀ a b c, evP a b c rp' = evP a b c rp + evP a b c rq := by
  induction hq with
  | nil => intro rp p hp; exact ⟨rp, hp, fun a b c => by simp [evP]⟩
  | @cons r t rs ts hrt hrest ih =>
    intro rp p hp
    obtain ⟨rp1, h1, e1⟩ := relP_ins hp t.1 hrt.2
    obtain ⟨rp2, h2, e2⟩ := ih h1
    refine ⟨rp2, h2, fun a b c => ?_⟩
    rw [e2, e1, evP_cons, hrt.1]; ring

theorem relP_scale {C : ℝ} {rp : List (Ex × ℝ)} {p : IP} (h : RelP C rp p) (k : ℤ) :
    RelP C (rp.map fun t => (t.1, t.2 * k)) (pScale k p) := by
  induction h with
  | nil => exact .nil
  | @cons r t rs ts hrt hrest ih =>
    refine .cons ⟨hrt.1, ?_⟩ ih
    have := ivMem_scale k hrt.2
    rw [mul_assoc] at this
    exact this

theorem evP_scale (a b c : ℝ) (k : ℝ) (rp : List (Ex × ℝ)) :
    evP a b c (rp.map fun t => (t.1, t.2 * k)) = evP a b c rp * k := by
  induction rp with
  | nil => simp [evP]
  | cons t ts ih => rw [List.map_cons, evP_cons, evP_cons, ih]; ring

theorem relP_mulT {C : ℝ} {Cz : ℤ} (hC : (Cz : ℝ) = C) (hC0 : 0 < Cz) {rq : List (Ex × ℝ)} {q : IP}
    (h : RelP C rq q) (e : Ex) {y : ℝ} {c : Iv} (hy : IvMem (C * y) c) :
    RelP C (rq.map fun t => (exAdd e t.1, y * t.2)) (pMulT Cz e c q) := by
  induction h with
  | nil => exact .nil
  | @cons r t rs ts hrt hrest ih =>
    exact .cons ⟨congrArg (exAdd e) hrt.1, ivMulC_mem hC hC0 hy hrt.2⟩ ih

theorem evP_mulT (a b c : ℝ) (e : Ex) (y : ℝ) (rq : List (Ex × ℝ)) :
    evP a b c (rq.map fun t => (exAdd e t.1, y * t.2)) = y * exR a b c e * evP a b c rq := by
  induction rq with
  | nil => simp [evP]
  | cons t ts ih =>
    rw [List.map_cons, evP_cons, evP_cons, ih]
    show y * t.2 * exR a b c (exAdd e t.1) + _ = _
    rw [exR_add]; ring

theorem relP_cmul {C : ℝ} {Cz : ℤ} (hC : (Cz : ℝ) = C) (hC0 : 0 < Cz) {rp : List (Ex × ℝ)} {p : IP}
    (h : RelP C rp p) {y : ℝ} {c : Iv} (hy : IvMem (C * y) c) :
    RelP C (rp.map fun t => (t.1, y * t.2)) (pCmul Cz c p) := by
  induction h with
  | nil => exact .nil
  | @cons r t rs ts hrt hrest ih =>
    exact .cons ⟨hrt.1, ivMulC_mem hC hC0 hy hrt.2⟩ ih

theorem evP_cmul (a b c : ℝ) (y : ℝ) (rp : List (Ex × ℝ)) :
    evP a b c (rp.map fun t => (t.1, y * t.2)) = y * evP a b c rp := by
  induction rp with
  | nil => simp [evP]
  | cons t ts ih => rw [List.map_cons, evP_cons, evP_cons, ih]; ring

theorem relP_mul_aux {C : ℝ} {Cz : ℤ} (hC : (Cz : ℝ) = C) (hC0 : 0 < Cz) {rq : List (Ex × ℝ)} {q : IP}
    (hq : RelP C rq q) {rp : List (Ex × ℝ)} {p : IP} (hp : RelP C rp p) :
    ∀ {racc : List (Ex × ℝ)} {acc : IP}, RelP C racc acc →
      ∃ r', RelP C r' (p.foldl (fun acc t => pAdd acc (pMulT Cz t.1 t.2 q)) acc) ∧
        ∀ a b c, evP a b c r' = evP a b c racc + evP a b c rp * evP a b c rq := by
  induction hp with
  | nil => intro racc acc ha; exact ⟨racc, ha, fun a b c => by simp [evP]⟩
  | @cons r t rs ts hrt hrest ih =>
    intro racc acc ha
    obtain ⟨r1, h1, e1⟩ := relP_add (relP_mulT hC hC0 hq t.1 hrt.2) ha
    obtain ⟨r2, h2, e2⟩ := ih h1
    refine ⟨r2, h2, fun a b c => ?_⟩
    rw [e2, e1, evP_mulT, evP_cons, hrt.1]; ring

/-! ## 3. 表す（`Enc`）と、その組み立て -/

/-- 区間の係数の多項式 `p` が関数 `f` を表す。 -/
def Enc (C : ℝ) (p : IP) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ rp, RelP C rp p ∧ ∀ a b c, f a b c = evP a b c rp

/-- 関数の和・差・積・整数倍・定数倍・1 次式（`Core` の `pAdd`…`pLin` と同じ形）。 -/
def fadd (f g : ℝ → ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ := fun a b c => f a b c + g a b c
def fsub (f g : ℝ → ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ := fun a b c => f a b c - g a b c
def fmul (f g : ℝ → ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ := fun a b c => f a b c * g a b c
def fsc (k : ℤ) (f : ℝ → ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ := fun a b c => f a b c * k
def fcm (y : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ := fun a b c => y * f a b c
def flin (x0 x1 x2 x3 : ℝ) : ℝ → ℝ → ℝ → ℝ := fun a b c => x0 + x1 * a + x2 * b + x3 * c

theorem enc_add {C : ℝ} {p q : IP} {f g : ℝ → ℝ → ℝ → ℝ} (hp : Enc C p f) (hq : Enc C q g) :
    Enc C (pAdd p q) (fadd f g) := by
  obtain ⟨rp, h1, e1⟩ := hp
  obtain ⟨rq, h2, e2⟩ := hq
  obtain ⟨r, h3, e3⟩ := relP_add h2 h1
  exact ⟨r, h3, fun a b c => by rw [e3, ← e1, ← e2]; rfl⟩

theorem enc_scale {C : ℝ} {p : IP} {f : ℝ → ℝ → ℝ → ℝ} (hp : Enc C p f) (k : ℤ) :
    Enc C (pScale k p) (fsc k f) := by
  obtain ⟨rp, h1, e1⟩ := hp
  exact ⟨_, relP_scale h1 k, fun a b c => by rw [evP_scale, ← e1]; rfl⟩

theorem enc_sub {C : ℝ} {p q : IP} {f g : ℝ → ℝ → ℝ → ℝ} (hp : Enc C p f) (hq : Enc C q g) :
    Enc C (pSub p q) (fsub f g) := by
  obtain ⟨r, h, e⟩ := enc_add hp (enc_scale hq (-1))
  refine ⟨r, h, fun a b c => ?_⟩
  rw [← e]
  simp only [fsub, fadd, fsc]
  push_cast; ring

theorem enc_cmul {C : ℝ} {Cz : ℤ} (hC : (Cz : ℝ) = C) (hC0 : 0 < Cz) {y : ℝ} {c : Iv}
    (hy : IvMem (C * y) c) {p : IP} {f : ℝ → ℝ → ℝ → ℝ} (hp : Enc C p f) :
    Enc C (pCmul Cz c p) (fcm y f) := by
  obtain ⟨rp, h1, e1⟩ := hp
  exact ⟨_, relP_cmul hC hC0 h1 hy, fun a b c => by rw [evP_cmul, ← e1]; rfl⟩

theorem enc_mul {C : ℝ} {Cz : ℤ} (hC : (Cz : ℝ) = C) (hC0 : 0 < Cz) {p q : IP}
    {f g : ℝ → ℝ → ℝ → ℝ} (hp : Enc C p f) (hq : Enc C q g) : Enc C (pMul Cz p q) (fmul f g) := by
  obtain ⟨rp, h1, e1⟩ := hp
  obtain ⟨rq, h2, e2⟩ := hq
  obtain ⟨r, h3, e3⟩ := relP_mul_aux hC hC0 h2 h1 (racc := []) (acc := []) .nil
  refine ⟨r, h3, fun a b c => ?_⟩
  rw [e3, ← e1, ← e2]
  simp [evP, fmul]

theorem enc_lin {C : ℝ} {x0 x1 x2 x3 : ℝ} {c0 c1 c2 c3 : Iv} (h0 : IvMem (C * x0) c0)
    (h1 : IvMem (C * x1) c1) (h2 : IvMem (C * x2) c2) (h3 : IvMem (C * x3) c3) :
    Enc C (pLin c0 c1 c2 c3) (flin x0 x1 x2 x3) := by
  refine ⟨[((0, 0, 0), x0), ((1, 0, 0), x1), ((0, 1, 0), x2), ((0, 0, 1), x3)],
    .cons ⟨rfl, h0⟩ (.cons ⟨rfl, h1⟩ (.cons ⟨rfl, h2⟩ (.cons ⟨rfl, h3⟩ .nil))), fun a b c => ?_⟩
  simp only [flin, evP, exR]
  ring

/-! ## 4. 定数項を除く -/

theorem relP_rest {C : ℝ} {rp : List (Ex × ℝ)} {p : IP} (h : RelP C rp p) :
    RelP C (rp.filter fun t => !(exEq t.1 (0, 0, 0))) (pRest p) := by
  induction h with
  | nil => exact .nil
  | @cons r t rs ts hrt hrest ih =>
    have hk : exEq r.1 (0, 0, 0) = exEq t.1 (0, 0, 0) := by rw [hrt.1]
    cases he : exEq t.1 (0, 0, 0) with
    | true =>
      have e1 : (r :: rs).filter (fun t => !(exEq t.1 (0, 0, 0)))
          = rs.filter (fun t => !(exEq t.1 (0, 0, 0))) := by
        rw [List.filter_cons, hk, he]; rfl
      have e2 : pRest (t :: ts) = pRest ts := by
        unfold pRest; rw [List.filter_cons, he]; rfl
      rw [e1, e2]; exact ih
    | false =>
      have e1 : (r :: rs).filter (fun t => !(exEq t.1 (0, 0, 0)))
          = r :: rs.filter (fun t => !(exEq t.1 (0, 0, 0))) := by
        rw [List.filter_cons, hk, he]; rfl
      have e2 : pRest (t :: ts) = t :: pRest ts := by
        unfold pRest; rw [List.filter_cons, he]; rfl
      rw [e1, e2]; exact .cons hrt ih

theorem evP_rest (a b c : ℝ) (rp : List (Ex × ℝ)) :
    evP a b c rp = evP a b c (rp.filter fun t => !(exEq t.1 (0, 0, 0))) + evP 0 0 0 rp := by
  induction rp with
  | nil => simp [evP]
  | cons t ts ih =>
    cases he : exEq t.1 (0, 0, 0) with
    | true =>
      have e0 : t.1 = (0, 0, 0) := exEq_iff.1 he
      have e1 : (t :: ts).filter (fun t => !(exEq t.1 (0, 0, 0)))
          = ts.filter (fun t => !(exEq t.1 (0, 0, 0))) := by
        rw [List.filter_cons, he]; rfl
      rw [e1, evP_cons, evP_cons, ih, e0]
      simp only [exR, pow_zero]; ring
    | false =>
      have e0 : t.1 ≠ (0, 0, 0) := by
        intro h; rw [exEq_iff.2 h] at he; exact absurd he (by decide)
      have e1 : (t :: ts).filter (fun t => !(exEq t.1 (0, 0, 0)))
          = t :: ts.filter (fun t => !(exEq t.1 (0, 0, 0))) := by
        rw [List.filter_cons, he]; rfl
      rw [e1, evP_cons, evP_cons, evP_cons, ih, exR_zero e0]; ring

theorem rest_deg (rp : List (Ex × ℝ)) :
    ∀ t ∈ rp.filter (fun t => !(exEq t.1 (0, 0, 0))), 1 ≤ t.1.1 + t.1.2.1 + t.1.2.2 := by
  intro t ht
  have h2 := (List.mem_filter.1 ht).2
  by_contra hc
  have hz : t.1 = (0, 0, 0) := by
    obtain ⟨⟨e0, e1, e2⟩, x⟩ := t
    simp only [not_le, Nat.lt_one_iff] at hc
    have a0 : e0 = 0 := by omega
    have a1 : e1 = 0 := by omega
    have a2 : e2 = 0 := by omega
    simp [a0, a1, a2]
  rw [exEq_iff.2 hz] at h2
  exact absurd h2 (by decide)

/-! ## 5. 葉の項の形 -/

/-- 実数の係数の葉の項（`pLeaf` と同じ形）。 -/
def leafRP (dv : Bool) (rp : List (Ex × ℝ)) : List (List ℕ × ℝ) :=
  rp.map fun t =>
    ([(if dv then t.1.1 + t.1.2.1 + t.1.2.2 - 1 else t.1.1 + t.1.2.1 + t.1.2.2), t.1.1, t.1.2.1, t.1.2.2],
      t.2)

theorem coefRel_leaf {C : ℝ} {rp : List (Ex × ℝ)} {p : IP} (h : RelP C rp p) (dv : Bool) :
    CoefRel C (leafRP dv rp) (pLeaf dv p) := by
  induction h with
  | nil => exact .nil
  | @cons r t rs ts hrt hrest ih =>
    refine .cons ⟨?_, hrt.2⟩ ih
    show [(if dv then r.1.1 + r.1.2.1 + r.1.2.2 - 1 else r.1.1 + r.1.2.1 + r.1.2.2), r.1.1, r.1.2.1,
      r.1.2.2] = [(if dv then t.1.1 + t.1.2.1 + t.1.2.2 - 1 else t.1.1 + t.1.2.1 + t.1.2.2), t.1.1,
      t.1.2.1, t.1.2.2]
    rw [hrt.1]

theorem mono4 (ρ a b c : ℝ) (n e0 e1 e2 : ℕ) :
    monoR [ρ, a, b, c] [n, e0, e1, e2] = ρ ^ n * (a ^ e0 * (b ^ e1 * c ^ e2)) := by
  simp [monoR]

theorem leafRP_full (ρ a b c : ℝ) (rp : List (Ex × ℝ)) :
    polyR [ρ, a, b, c] (leafRP false rp) = evP (ρ * a) (ρ * b) (ρ * c) rp := by
  induction rp with
  | nil => rfl
  | cons t ts ih =>
    have e : leafRP false (t :: ts)
        = ([t.1.1 + t.1.2.1 + t.1.2.2, t.1.1, t.1.2.1, t.1.2.2], t.2) :: leafRP false ts := rfl
    rw [e, polyR_cons, evP_cons, ih]
    show t.2 * monoR [ρ, a, b, c] [t.1.1 + t.1.2.1 + t.1.2.2, t.1.1, t.1.2.1, t.1.2.2] + _ = _
    rw [mono4]
    simp only [exR, pow_add, mul_pow]
    ring

theorem leafRP_div (ρ a b c : ℝ) (rp : List (Ex × ℝ))
    (h : ∀ t ∈ rp, 1 ≤ t.1.1 + t.1.2.1 + t.1.2.2) :
    ρ * polyR [ρ, a, b, c] (leafRP true rp) = evP (ρ * a) (ρ * b) (ρ * c) rp := by
  induction rp with
  | nil => simp [leafRP, polyR, evP]
  | cons t ts ih =>
    have e : leafRP true (t :: ts)
        = ([t.1.1 + t.1.2.1 + t.1.2.2 - 1, t.1.1, t.1.2.1, t.1.2.2], t.2) :: leafRP true ts := rfl
    have hs := h t (List.mem_cons_self ..)
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [e, polyR_cons, evP_cons, mul_add, ih']
    show ρ * (t.2 * monoR [ρ, a, b, c] [t.1.1 + t.1.2.1 + t.1.2.2 - 1, t.1.1, t.1.2.1, t.1.2.2]) + _ = _
    rw [mono4]
    have key : ρ * ρ ^ (t.1.1 + t.1.2.1 + t.1.2.2 - 1) = ρ ^ (t.1.1 + t.1.2.1 + t.1.2.2) := by
      rw [← pow_succ', Nat.sub_add_cancel hs]
    have e2 : ρ * (t.2 * (ρ ^ (t.1.1 + t.1.2.1 + t.1.2.2 - 1) * (a ^ t.1.1 * (b ^ t.1.2.1 * c ^ t.1.2.2))))
        = t.2 * (ρ * ρ ^ (t.1.1 + t.1.2.1 + t.1.2.2 - 1)) * (a ^ t.1.1 * (b ^ t.1.2.1 * c ^ t.1.2.2)) := by
      ring
    rw [e2, key]
    simp only [exR, pow_add, mul_pow]
    ring

/-- **葉の項（割らない形）。** -/
theorem enc_leaf_full {C : ℝ} {p : IP} {f : ℝ → ℝ → ℝ → ℝ} (hp : Enc C p f) :
    ∃ cs : List (List ℕ × ℝ), CoefRel C cs (pLeaf false p) ∧
      ∀ ρ a b c, polyR [ρ, a, b, c] cs = f (ρ * a) (ρ * b) (ρ * c) := by
  obtain ⟨rp, h1, e1⟩ := hp
  exact ⟨leafRP false rp, coefRel_leaf h1 false, fun ρ a b c => by rw [leafRP_full, e1]⟩

/-- **葉の項（`ρ` で割る形）。** `f 0 0 0 = 0` なら、定数項を除いた式を `ρ` で割ったものの `ρ` 倍が `f`。 -/
theorem enc_leaf_div {C : ℝ} {p : IP} {f : ℝ → ℝ → ℝ → ℝ} (hp : Enc C p f) (h0 : f 0 0 0 = 0) :
    ∃ cs : List (List ℕ × ℝ), CoefRel C cs (pLeaf true (pRest p)) ∧
      ∀ ρ a b c, ρ * polyR [ρ, a, b, c] cs = f (ρ * a) (ρ * b) (ρ * c) := by
  obtain ⟨rp, h1, e1⟩ := hp
  refine ⟨leafRP true (rp.filter fun t => !(exEq t.1 (0, 0, 0))), coefRel_leaf (relP_rest h1) true,
    fun ρ a b c => ?_⟩
  rw [leafRP_div _ _ _ _ _ (rest_deg rp), e1, evP_rest (ρ * a) (ρ * b) (ρ * c) rp, ← e1 0 0 0, h0,
    add_zero]

/-- 書き出した区間へ広げる。 -/
theorem coefRel_sub {C : ℝ} {cs : List (List ℕ × ℝ)} {l : List (List ℕ × Iv)} (h : CoefRel C cs l) :
    ∀ {l' : List (List ℕ × Iv)}, subOk l l' = true → CoefRel C cs l' := by
  induction h with
  | nil =>
    intro l' hs
    cases l' with
    | nil => exact .nil
    | cons b bs => simp [subOk] at hs
  | @cons a t cs ts hat hrest ih =>
    intro l' hs
    cases l' with
    | nil => simp [subOk] at hs
    | cons b bs =>
      simp only [subOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hs
      have h2' : (b.2.lo : ℝ) ≤ t.2.lo := by exact_mod_cast h2
      have h3' : (t.2.hi : ℝ) ≤ b.2.hi := by exact_mod_cast h3
      exact .cons ⟨hat.1.trans h1, le_trans h2' hat.2.1, le_trans hat.2.2 h3'⟩ (ih h4)

/-! ## 6. 区間の四元数 -/

/-- 実数の四元数が区間の四元数に入る（分母 `C`）。 -/
def QMem (C : ℝ) (p : Fin 4 → ℝ) (P : IQ) : Prop :=
  IvMem (C * p 0) P.a ∧ IvMem (C * p 1) P.b ∧ IvMem (C * p 2) P.c ∧ IvMem (C * p 3) P.d

theorem iqInt_mem {C : ℝ} {Cz : ℤ} (hC : (Cz : ℝ) = C) (g0 g1 g2 g3 : ℤ) :
    QMem C ![(g0 : ℝ), g1, g2, g3] (iqInt Cz g0 g1 g2 g3) := by
  have key : ∀ g : ℤ, IvMem (C * (g : ℝ)) ⟨Cz * g, Cz * g⟩ := fun g => by
    have e : ((Cz * g : ℤ) : ℝ) = C * g := by push_cast; rw [hC]
    exact ⟨le_of_eq e, le_of_eq e.symm⟩
  exact ⟨key g0, key g1, key g2, key g3⟩

theorem iqConj_mem {C : ℝ} {p : Fin 4 → ℝ} {P : IQ} (h : QMem C p P) : QMem C (qc p) (iqConj P) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨h0, ?_, ?_, ?_⟩
  · have := ivNeg_mem h1; rw [qc_1, mul_neg]; exact this
  · have := ivNeg_mem h2; rw [qc_2, mul_neg]; exact this
  · have := ivNeg_mem h3; rw [qc_3, mul_neg]; exact this

theorem iqMul_mem {C : ℝ} {Cz : ℤ} (hC : (Cz : ℝ) = C) (hC0 : 0 < Cz) {p q : Fin 4 → ℝ} {P Q : IQ}
    (hp : QMem C p P) (hq : QMem C q Q) : QMem C (qm p q) (iqMul Cz P Q) := by
  obtain ⟨p0, p1, p2, p3⟩ := hp
  obtain ⟨q0, q1, q2, q3⟩ := hq
  have m := fun {x y : ℝ} {I J : Iv} (hx : IvMem (C * x) I) (hy : IvMem (C * y) J) =>
    ivMulC_mem hC hC0 hx hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := ivMem_add (m p0 q0) (ivMem_add (ivNeg_mem (m p1 q1)) (ivMem_add (ivNeg_mem (m p2 q2))
      (ivNeg_mem (m p3 q3))))
    rw [qm_0]; convert this using 1 <;> first | ring | rfl
  · have := ivMem_add (m p0 q1) (ivMem_add (m p1 q0) (ivMem_add (m p2 q3) (ivNeg_mem (m p3 q2))))
    rw [qm_1]; convert this using 1 <;> first | ring | rfl
  · have := ivMem_add (m p0 q2) (ivMem_add (ivNeg_mem (m p1 q3)) (ivMem_add (m p2 q0) (m p3 q1)))
    rw [qm_2]; convert this using 1 <;> first | ring | rfl
  · have := ivMem_add (m p0 q3) (ivMem_add (m p1 q2) (ivMem_add (ivNeg_mem (m p2 q1)) (m p3 q0)))
    rw [qm_3]; convert this using 1 <;> first | ring | rfl

theorem rowDot_mem {C : ℝ} {q : Fin 4 → ℝ} {Q : IQ} (hq : QMem C q Q) (l0 l1 l2 l3 : ℤ) :
    IvMem (C * (l0 * q 0 + l1 * q 1 + l2 * q 2 + l3 * q 3)) (rowDot l0 l1 l2 l3 Q) := by
  obtain ⟨q0, q1, q2, q3⟩ := hq
  have := ivMem_add (ivMem_scale l0 q0) (ivMem_add (ivMem_scale l1 q1) (ivMem_add (ivMem_scale l2 q2)
    (ivMem_scale l3 q3)))
  convert this using 1 <;> first | ring | rfl

theorem allBelow_sound {f : ℕ → Bool} : ∀ {n : ℕ}, allBelow n f = true → ∀ k < n, f k = true
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, h, k, hk => by
    simp only [allBelow, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h1 | rfl
    · exact allBelow_sound h.2 k h1
    · exact h.1

end

end PackLean.NS5L
