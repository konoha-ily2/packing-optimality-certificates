import PackLean.A12.NearS
import PackLean.A12.NearQxSound

/-!
# A12f stage 1: soundness of the near region with a surrogate polynomial (`nearS_main`)

Design: `plan/A12f_design.md` §5.1, §7, §10 (6).

* **Lf1** (`prod_shift2`, `prod_shiftA`, `prod_lin`; at the polynomial level `pdiff2`, `pdiffA`, `pdiff1`):
  for a product of `n` factors with `|q_s| ≤ ε ≤ 1`, `|v_s| ≤ ρ ≤ 1`,
  `|Π(q+v) − Π q − Π v + Π 0| ≤ ρ ε 2ⁿ`, `|Π(q+v) − Π v| ≤ ε 2ⁿ`, `|Π v − Π 0| ≤ ρ`.
  (A direct form of the coefficient bound of §5.1: it gives `Σ_j R_j ≤ ε N₂` at once.)
* **Lf3** (`uB_spec`, `phi_lf3`, `A_lf3`): the integer thresholds of `NearS` bound the error terms
  (`Kb · |a| ≤ uB a` from `loHi`, all rounding upward).
* **Lf2** (inside `nearS_main`): an accepted leaf gives `A_j(p* + v) ≥ 0` (one `> 0`) and `Σ w_k Φ_k(p* + v; S₀) ≥ 0`.
* `nearS_main`: the hypotheses and the conclusion of `NearX.nearX_main`, with `nearRunS` for `nearRunX`.
-/

namespace PackLean.A12.NearS

open PackLean.D28 (FE Mono Poly padd psmulZ nth fzero fone loHi)
open PackLean.D16 (Prob Cand LBox lsplit faceList candPolys rotPoly candOk faceSub shiftLb3)
open PackLean.Formal.PolySemG (BracketG maskOf pEval lift)
open PackLean.Formal.LocalG (InL lsplit_cover)

noncomputable section

/-! ## Lf1: products of shifted factors -/

section Lf1

variable {α : Type*} (q v : α → ℝ) {ε ρ : ℝ}

theorem prod_shift2_aux (hq : ∀ k, |q k| ≤ ε) (hv : ∀ k, |v k| ≤ ρ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1)
    (hr0 : 0 ≤ ρ) (hr1 : ρ ≤ 1) :
    ∀ (L : List α) (i : α),
      |((i :: L).map (fun k => q k + v k)).prod - ((i :: L).map q).prod - ((i :: L).map v).prod| ≤
          ρ * ε * (2 ^ (L.length + 1) - 2) ∧
        |((i :: L).map q).prod| ≤ ε ∧ |((i :: L).map v).prod| ≤ ρ := by
  intro L
  induction L with
  | nil =>
    intro i
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.length_nil]
    refine ⟨?_, hq i, hv i⟩
    norm_num
  | cons j L ih =>
    intro i
    obtain ⟨h1, h2, h3⟩ := ih j
    set P' := ((j :: L).map (fun k => q k + v k)).prod
    set Q' := ((j :: L).map q).prod
    set R' := ((j :: L).map v).prod
    have eP : ((i :: j :: L).map (fun k => q k + v k)).prod = (q i + v i) * P' := by
      simp [P', List.map_cons, List.prod_cons]
    have eQ : ((i :: j :: L).map q).prod = q i * Q' := by simp [Q', List.map_cons, List.prod_cons]
    have eR : ((i :: j :: L).map v).prod = v i * R' := by simp [R', List.map_cons, List.prod_cons]
    rw [eP, eQ, eR]
    have hqi := hq i
    have hvi := hv i
    have hsum : |q i + v i| ≤ 2 := by
      have := abs_add_le (q i) (v i); linarith
    have hn : (0 : ℝ) ≤ 2 ^ (L.length + 1) - 2 := by
      have : (2 : ℝ) ≤ 2 ^ (L.length + 1) := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (L.length + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    refine ⟨?_, ?_, ?_⟩
    · have e : (q i + v i) * P' - q i * Q' - v i * R' = (q i + v i) * (P' - Q' - R') + v i * Q' + q i * R' := by
        ring
      rw [e]
      have t1 : |(q i + v i) * (P' - Q' - R')| ≤ 2 * (ρ * ε * (2 ^ (L.length + 1) - 2)) := by
        rw [abs_mul]
        exact mul_le_mul hsum h1 (abs_nonneg _) (by norm_num)
      have t2 : |v i * Q'| ≤ ρ * ε := by
        rw [abs_mul]; exact mul_le_mul hvi h2 (abs_nonneg _) hr0
      have t3 : |q i * R'| ≤ ε * ρ := by
        rw [abs_mul]; exact mul_le_mul hqi h3 (abs_nonneg _) he0
      have t := abs_add_three ((q i + v i) * (P' - Q' - R')) (v i * Q') (q i * R')
      have hp : (2 : ℝ) ^ ((j :: L).length + 1) = 2 * 2 ^ (L.length + 1) := by
        simp only [List.length_cons]; ring
      rw [hp]
      nlinarith
    · rw [abs_mul]
      calc |q i| * |Q'| ≤ ε * ε := mul_le_mul hqi h2 (abs_nonneg _) he0
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left he1 he0
        _ = ε := mul_one ε
    · rw [abs_mul]
      calc |v i| * |R'| ≤ ρ * ρ := mul_le_mul hvi h3 (abs_nonneg _) hr0
        _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left hr1 hr0
        _ = ρ := mul_one ρ

/-- **Lf1 (a)**: `|Π(q+v) − Π q − Π v + Π 0| ≤ ρ ε 2ⁿ`. -/
theorem prod_shift2 (hq : ∀ k, |q k| ≤ ε) (hv : ∀ k, |v k| ≤ ρ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1)
    (hr0 : 0 ≤ ρ) (hr1 : ρ ≤ 1) (L : List α) :
    |(L.map (fun k => q k + v k)).prod - (L.map q).prod - (L.map v).prod + (L.map (fun _ => (0 : ℝ))).prod| ≤
      ρ * ε * 2 ^ L.length := by
  cases L with
  | nil => simp; positivity
  | cons i L =>
    obtain ⟨h1, _, _⟩ := prod_shift2_aux q v hq hv he0 he1 hr0 hr1 L i
    have h0 : ((i :: L).map (fun _ => (0 : ℝ))).prod = 0 := by simp
    rw [h0, add_zero]
    have : ρ * ε * (2 ^ (L.length + 1) - 2) ≤ ρ * ε * 2 ^ (i :: L).length := by
      simp only [List.length_cons]
      have : 0 ≤ ρ * ε := mul_nonneg hr0 he0
      nlinarith
    linarith

/-- **Lf1 (b)**: `|Π(q+v) − Π v| ≤ ε 2ⁿ` (with `|v_s| ≤ 1`). -/
theorem prod_shiftA (hq : ∀ k, |q k| ≤ ε) (hv : ∀ k, |v k| ≤ 1) (he0 : 0 ≤ ε) (he1 : ε ≤ 1) :
    ∀ L : List α, |(L.map (fun k => q k + v k)).prod - (L.map v).prod| ≤ ε * 2 ^ L.length ∧
      |(L.map (fun k => q k + v k)).prod| ≤ 2 ^ L.length := by
  intro L
  induction L with
  | nil => simp; exact he0
  | cons i L ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    set P := (L.map (fun k => q k + v k)).prod
    set R := (L.map v).prod
    have hqi := hq i
    have hvi := hv i
    have hsum : |q i + v i| ≤ 2 := by
      have := abs_add_le (q i) (v i); linarith
    have hpow : (0 : ℝ) ≤ 2 ^ L.length := by positivity
    refine ⟨?_, ?_⟩
    · have e : (q i + v i) * P - v i * R = v i * (P - R) + q i * P := by ring
      rw [e]
      have t1 : |v i * (P - R)| ≤ 1 * (ε * 2 ^ L.length) := by
        rw [abs_mul]; exact mul_le_mul hvi h1 (abs_nonneg _) (by norm_num)
      have t2 : |q i * P| ≤ ε * 2 ^ L.length := by
        rw [abs_mul]; exact mul_le_mul hqi h2 (abs_nonneg _) he0
      have t := abs_add_le (v i * (P - R)) (q i * P)
      rw [pow_succ]
      nlinarith
    · rw [abs_mul, pow_succ]
      calc |q i + v i| * |P| ≤ 2 * 2 ^ L.length := mul_le_mul hsum h2 (abs_nonneg _) (by norm_num)
        _ = 2 ^ L.length * 2 := by ring

theorem prod_abs_le_one (hv : ∀ k, |v k| ≤ 1) : ∀ L : List α, |(L.map v).prod| ≤ 1 := by
  intro L
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons, abs_mul]
    calc |v i| * |(L.map v).prod| ≤ 1 * 1 := mul_le_mul (hv i) ih (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num

/-- **Lf1 (c)**: `|Π v − Π 0| ≤ ρ`. -/
theorem prod_lin (hv : ∀ k, |v k| ≤ ρ) (hr0 : 0 ≤ ρ) (hr1 : ρ ≤ 1) (L : List α) :
    |(L.map v).prod - (L.map (fun _ => (0 : ℝ))).prod| ≤ ρ := by
  cases L with
  | nil => simp; exact hr0
  | cons i L =>
    have h1 := prod_abs_le_one v (fun k => (hv k).trans hr1) L
    simp only [List.map_cons, List.prod_cons, zero_mul, sub_zero, abs_mul]
    calc |v i| * |(L.map v).prod| ≤ ρ * 1 := mul_le_mul (hv i) h1 (abs_nonneg _) hr0
      _ = ρ := mul_one ρ

end Lf1

/-! ## Lf1 for monomials and polynomials -/

open PackLean.Formal.PolySem (monoEval monoEval_three)
open PackLean.Formal.FieldSem (fval Len)

def idx3 (a b c : ℕ) : List (Fin 3) := List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 2

theorem monoEval_idx (a b c : ℕ) (x : Fin 3 → ℝ) : monoEval [a, b, c] x = ((idx3 a b c).map x).prod := by
  rw [monoEval_three]
  simp [idx3, List.map_append, List.map_replicate, List.prod_append, List.prod_replicate]
  ring

theorem idx3_length (a b c : ℕ) : (idx3 a b c).length = mdeg [a, b, c] := by
  simp [idx3, mdeg]
  omega

theorem mono_shift2 {m : Mono} (hm : m.length = 3) {q v : Fin 3 → ℝ} {ε ρ : ℝ} (hq : ∀ k, |q k| ≤ ε)
    (hv : ∀ k, |v k| ≤ ρ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1) (hr0 : 0 ≤ ρ) (hr1 : ρ ≤ 1) :
    |monoEval m (fun k => q k + v k) - monoEval m q - monoEval m v + monoEval m 0| ≤ ρ * ε * 2 ^ mdeg m := by
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hm
  rw [monoEval_idx, monoEval_idx, monoEval_idx, monoEval_idx, ← idx3_length]
  exact prod_shift2 q v hq hv he0 he1 hr0 hr1 _

theorem mono_shiftA {m : Mono} (hm : m.length = 3) {q v : Fin 3 → ℝ} {ε : ℝ} (hq : ∀ k, |q k| ≤ ε)
    (hv : ∀ k, |v k| ≤ 1) (he0 : 0 ≤ ε) (he1 : ε ≤ 1) :
    |monoEval m (fun k => q k + v k) - monoEval m v| ≤ ε * 2 ^ mdeg m := by
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hm
  rw [monoEval_idx, monoEval_idx, ← idx3_length]
  exact (prod_shiftA q v hq hv he0 he1 _).1

theorem mono_lin {m : Mono} (hm : m.length = 3) {v : Fin 3 → ℝ} {ρ : ℝ}
    (hv : ∀ k, |v k| ≤ ρ) (hr0 : 0 ≤ ρ) (hr1 : ρ ≤ 1) :
    |monoEval m v - monoEval m 0| ≤ ρ := by
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hm
  rw [monoEval_idx, monoEval_idx]
  exact prod_lin v hv hr0 hr1 _

/-- **Lf3 (a)**: `Kb · |a| ≤ uB a`. -/
theorem uB_spec {ps : List ℕ} {sqb : List (ℤ × ℤ)} {K : ℝ} (hb : BracketG sqb (maskOf ps) K) (hK : 0 < K)
    {a : FE} (ha : Len ps a) : K * |fval ps a| ≤ ((uB sqb a : ℤ) : ℝ) := by
  obtain ⟨h1, h2⟩ := PackLean.Formal.PolySemG.loHi_spec hb ha
  rw [← abs_of_pos hK, ← abs_mul]
  unfold uB
  push_cast
  exact abs_le_max_abs_abs h1 h2

theorem uB_nonneg (sqb : List (ℤ × ℤ)) (a : FE) : (0 : ℝ) ≤ ((uB sqb a : ℤ) : ℝ) := by
  unfold uB; push_cast; positivity

section Poly

variable {ps : List ℕ} {sqb : List (ℤ × ℤ)} {K : ℝ} (hb : BracketG sqb (maskOf ps) K) (hK : 0 < K)
include hb hK

/-- **Lf1 + Lf3 for a polynomial (a)**. -/
theorem pdiff2 {q v : Fin 3 → ℝ} {ε ρ : ℝ} (hq : ∀ k, |q k| ≤ ε) (hv : ∀ k, |v k| ≤ ρ) (he0 : 0 ≤ ε)
    (he1 : ε ≤ 1) (hr0 : 0 ≤ ρ) (hr1 : ρ ≤ 1) :
    ∀ p : Poly, PackLean.Formal.PolySemG.WF ps p →
      K * |pEval ps p (fun k => q k + v k) - pEval ps p q - pEval ps p v + pEval ps p 0| ≤
        ρ * ε * ((n2U sqb p : ℤ) : ℝ) := by
  intro p
  induction p with
  | nil => intro _; simp [n2U]
  | cons e p ih =>
    intro hp
    rw [PackLean.Formal.PolySemG.WF_cons] at hp
    have ih' := ih hp.2
    simp only [PackLean.Formal.PolySemG.pEval_cons]
    have hn : ((n2U sqb (e :: p) : ℤ) : ℝ) = 2 ^ mdeg e.1 * ((uB sqb e.2 : ℤ) : ℝ) + ((n2U sqb p : ℤ) : ℝ) := by
      simp [n2U, List.map_cons, List.sum_cons]
    rw [hn]
    have hm := mono_shift2 hp.1.1 hq hv he0 he1 hr0 hr1
    have hu := uB_spec hb hK hp.1.2
    set d := monoEval e.1 (fun k => q k + v k) - monoEval e.1 q - monoEval e.1 v + monoEval e.1 0
    have e1 : fval ps e.2 * monoEval e.1 (fun k => q k + v k) + pEval ps p (fun k => q k + v k) -
        (fval ps e.2 * monoEval e.1 q + pEval ps p q) - (fval ps e.2 * monoEval e.1 v + pEval ps p v) +
        (fval ps e.2 * monoEval e.1 0 + pEval ps p 0) =
        fval ps e.2 * d + (pEval ps p (fun k => q k + v k) - pEval ps p q - pEval ps p v + pEval ps p 0) := by
      simp only [d]; ring
    rw [e1]
    have t1 : K * |fval ps e.2 * d| ≤ ((uB sqb e.2 : ℤ) : ℝ) * (ρ * ε * 2 ^ mdeg e.1) := by
      rw [abs_mul, ← mul_assoc]
      exact mul_le_mul hu hm (abs_nonneg _) (uB_nonneg _ _)
    have t := abs_add_le (fval ps e.2 * d)
      (pEval ps p (fun k => q k + v k) - pEval ps p q - pEval ps p v + pEval ps p 0)
    have := mul_le_mul_of_nonneg_left t hK.le
    nlinarith

/-- **Lf1 + Lf3 for a polynomial (b)**. -/
theorem pdiffA {q v : Fin 3 → ℝ} {ε : ℝ} (hq : ∀ k, |q k| ≤ ε) (hv : ∀ k, |v k| ≤ 1) (he0 : 0 ≤ ε)
    (he1 : ε ≤ 1) :
    ∀ p : Poly, PackLean.Formal.PolySemG.WF ps p →
      K * |pEval ps p (fun k => q k + v k) - pEval ps p v| ≤ ε * ((n2U sqb p : ℤ) : ℝ) := by
  intro p
  induction p with
  | nil => intro _; simp [n2U]
  | cons e p ih =>
    intro hp
    rw [PackLean.Formal.PolySemG.WF_cons] at hp
    have ih' := ih hp.2
    simp only [PackLean.Formal.PolySemG.pEval_cons]
    have hn : ((n2U sqb (e :: p) : ℤ) : ℝ) = 2 ^ mdeg e.1 * ((uB sqb e.2 : ℤ) : ℝ) + ((n2U sqb p : ℤ) : ℝ) := by
      simp [n2U, List.map_cons, List.sum_cons]
    rw [hn]
    have hm := mono_shiftA hp.1.1 hq hv he0 he1
    have hu := uB_spec hb hK hp.1.2
    set d := monoEval e.1 (fun k => q k + v k) - monoEval e.1 v
    have e1 : fval ps e.2 * monoEval e.1 (fun k => q k + v k) + pEval ps p (fun k => q k + v k) -
        (fval ps e.2 * monoEval e.1 v + pEval ps p v) =
        fval ps e.2 * d + (pEval ps p (fun k => q k + v k) - pEval ps p v) := by
      simp only [d]; ring
    rw [e1]
    have t1 : K * |fval ps e.2 * d| ≤ ((uB sqb e.2 : ℤ) : ℝ) * (ε * 2 ^ mdeg e.1) := by
      rw [abs_mul, ← mul_assoc]
      exact mul_le_mul hu hm (abs_nonneg _) (uB_nonneg _ _)
    have t := abs_add_le (fval ps e.2 * d) (pEval ps p (fun k => q k + v k) - pEval ps p v)
    have := mul_le_mul_of_nonneg_left t hK.le
    nlinarith

/-- **Lf1 + Lf3 for a polynomial (c)**. -/
theorem pdiff1 {v : Fin 3 → ℝ} {ρ : ℝ} (hv : ∀ k, |v k| ≤ ρ) (hr0 : 0 ≤ ρ) (hr1 : ρ ≤ 1) :
    ∀ p : Poly, PackLean.Formal.PolySemG.WF ps p →
      K * |pEval ps p v - pEval ps p 0| ≤ ρ * ((n1U sqb p : ℤ) : ℝ) := by
  intro p
  induction p with
  | nil => intro _; simp [n1U]
  | cons e p ih =>
    intro hp
    rw [PackLean.Formal.PolySemG.WF_cons] at hp
    have ih' := ih hp.2
    simp only [PackLean.Formal.PolySemG.pEval_cons]
    have hn : ((n1U sqb (e :: p) : ℤ) : ℝ) = ((uB sqb e.2 : ℤ) : ℝ) + ((n1U sqb p : ℤ) : ℝ) := by
      simp [n1U, List.map_cons, List.sum_cons]
    rw [hn]
    have hm := mono_lin hp.1.1 hv hr0 hr1
    have hu := uB_spec hb hK hp.1.2
    set d := monoEval e.1 v - monoEval e.1 0
    have e1 : fval ps e.2 * monoEval e.1 v + pEval ps p v - (fval ps e.2 * monoEval e.1 0 + pEval ps p 0) =
        fval ps e.2 * d + (pEval ps p v - pEval ps p 0) := by
      simp only [d]; ring
    rw [e1]
    have t1 : K * |fval ps e.2 * d| ≤ ((uB sqb e.2 : ℤ) : ℝ) * ρ := by
      rw [abs_mul, ← mul_assoc]
      exact mul_le_mul hu hm (abs_nonneg _) (uB_nonneg _ _)
    have t := abs_add_le (fval ps e.2 * d) (pEval ps p v - pEval ps p 0)
    have := mul_le_mul_of_nonneg_left t hK.le
    nlinarith

end Poly

/-! ## Lf3: the integer thresholds bound the error terms -/

theorem thrPhi_cast (sqb : List (ℤ × ℤ)) (X : SC) (F G : Poly) :
    ((thrPhi sqb X F G : ℤ) : ℝ) = (X.D : ℝ) ^ 8 * (epsN X : ℝ) * (n2U sqb F : ℝ) +
      (X.D : ℝ) ^ 7 * (epsN X : ℝ) * (smaxN X : ℝ) * (n2U sqb G : ℝ) + (X.D : ℝ) ^ 8 * (dlN X : ℝ) * (n1U sqb G : ℝ) := by
  unfold thrPhi; push_cast; ring

theorem thrA_cast (sqb : List (ℤ × ℤ)) (X : SC) (A : Poly) :
    ((thrA sqb X A : ℤ) : ℝ) = (X.D : ℝ) ^ 7 * (epsN X : ℝ) * (n2U sqb A : ℝ) := by
  unfold thrA; push_cast; ring

section Lf3

variable {ps : List ℕ} {sqb : List (ℤ × ℤ)} {K : ℝ} (hb : BracketG sqb (maskOf ps) K) (hK : 0 < K)
include hb hK

/-- **Lf3 (Φ)**: with `ρ · H = D·Φ̂(v) − D·Φ̂(0)` (`D·Φ̂ = D·F − sh·G`), `|q| ≤ E/D`, `|v| ≤ ρ`,
`|D S₀| ≤ Sm`, `|sh − D S₀| ≤ dl`:
`ρ · (K D⁸ H − T^Φ) ≤ K D⁹ (Φ(q + v; S₀) − Φ(q; S₀))`. -/
theorem phi_lf3 {F G : Poly} (hF : PackLean.Formal.PolySemG.WF ps F) (hG : PackLean.Formal.PolySemG.WF ps G)
    {q v : Fin 3 → ℝ} {D E Sm dl sh S0 ρ H : ℝ} (hD : 0 < D) (hq : ∀ k, |q k| ≤ E / D)
    (hv : ∀ k, |v k| ≤ ρ) (hE0 : 0 ≤ E) (hE1 : E ≤ D) (hr0 : 0 ≤ ρ) (hr1 : ρ ≤ 1)
    (hS : |D * S0| ≤ Sm) (hsh : |sh - D * S0| ≤ dl)
    (hH : ρ * H = (D * pEval ps F v - sh * pEval ps G v) - (D * pEval ps F 0 - sh * pEval ps G 0)) :
    ρ * (K * D ^ 8 * H - (D ^ 8 * E * (n2U sqb F : ℝ) + D ^ 7 * E * Sm * (n2U sqb G : ℝ) +
        D ^ 8 * dl * (n1U sqb G : ℝ))) ≤
      K * D ^ 9 * ((pEval ps F (fun k => q k + v k) - S0 * pEval ps G (fun k => q k + v k)) -
        (pEval ps F q - S0 * pEval ps G q)) := by
  have he0 : 0 ≤ E / D := div_nonneg hE0 hD.le
  have he1 : E / D ≤ 1 := (div_le_one hD).2 hE1
  have ha := pdiff2 hb hK hq hv he0 he1 hr0 hr1 F hF
  have hb2 := pdiff2 hb hK hq hv he0 he1 hr0 hr1 G hG
  have hc := pdiff1 hb hK hv hr0 hr1 G hG
  set a := pEval ps F (fun k => q k + v k) - pEval ps F q - pEval ps F v + pEval ps F 0 with ha_def
  set b := pEval ps G (fun k => q k + v k) - pEval ps G q - pEval ps G v + pEval ps G 0 with hb_def
  set c := pEval ps G v - pEval ps G 0 with hc_def
  set N2F := ((n2U sqb F : ℤ) : ℝ)
  set N2G := ((n2U sqb G : ℤ) : ℝ)
  set N1G := ((n1U sqb G : ℤ) : ℝ)
  set dPhi := (pEval ps F (fun k => q k + v k) - S0 * pEval ps G (fun k => q k + v k)) -
    (pEval ps F q - S0 * pEval ps G q) with hdPhi
  have hid : K * (D * dPhi - ρ * H) = D * (K * a) - (D * S0) * (K * b) + (sh - D * S0) * (K * c) := by
    rw [hH, hdPhi, ha_def, hb_def, hc_def]; ring
  have u1 : -(ρ * (E / D) * N2F) ≤ K * a := by
    have := neg_abs_le (K * a); rw [abs_mul, abs_of_pos hK] at this; linarith
  have t1 := mul_le_mul_of_nonneg_left u1 hD.le
  rw [mul_neg] at t1
  have hSm : 0 ≤ Sm := (abs_nonneg _).trans hS
  have t2 : (D * S0) * (K * b) ≤ Sm * (ρ * (E / D) * N2G) := by
    have h1 := le_abs_self ((D * S0) * (K * b))
    rw [abs_mul (D * S0) (K * b), abs_mul K b, abs_of_pos hK] at h1
    have h0 : 0 ≤ ρ * (E / D) * N2G := (mul_nonneg hK.le (abs_nonneg b)).trans hb2
    have := mul_le_mul hS hb2 (mul_nonneg hK.le (abs_nonneg b)) hSm
    linarith
  have t3 : -(dl * (ρ * N1G)) ≤ (sh - D * S0) * (K * c) := by
    have h1 := neg_abs_le ((sh - D * S0) * (K * c))
    rw [abs_mul, abs_mul, abs_of_pos hK] at h1
    have hdl : 0 ≤ dl := (abs_nonneg _).trans hsh
    have := mul_le_mul hsh hc (mul_nonneg hK.le (abs_nonneg c)) hdl
    linarith
  have main : 0 ≤ K * (D * dPhi - ρ * H) + (D * (ρ * (E / D) * N2F) + Sm * (ρ * (E / D) * N2G) +
      dl * (ρ * N1G)) := by
    rw [hid]; linarith
  have hDne : D ≠ 0 := hD.ne'
  have e : K * D ^ 9 * dPhi - ρ * (K * D ^ 8 * H - (D ^ 8 * E * N2F + D ^ 7 * E * Sm * N2G + D ^ 8 * dl * N1G)) =
      D ^ 8 * (K * (D * dPhi - ρ * H) + (D * (ρ * (E / D) * N2F) + Sm * (ρ * (E / D) * N2G) +
        dl * (ρ * N1G))) := by
    field_simp; ring
  have : 0 ≤ K * D ^ 9 * dPhi - ρ * (K * D ^ 8 * H - (D ^ 8 * E * N2F + D ^ 7 * E * Sm * N2G +
      D ^ 8 * dl * N1G)) := by
    rw [e]; positivity
  linarith

/-- **Lf3 (A)**: `K D⁸ A(v) − T^A ≤ K D⁸ A(q + v)` (`|q| ≤ E/D`, `|v| ≤ 1`). -/
theorem A_lf3 {A : Poly} (hA : PackLean.Formal.PolySemG.WF ps A) {q v : Fin 3 → ℝ} {D E : ℝ} (hD : 0 < D)
    (hq : ∀ k, |q k| ≤ E / D) (hv : ∀ k, |v k| ≤ 1) (hE0 : 0 ≤ E) (hE1 : E ≤ D) :
    K * D ^ 8 * pEval ps A v - D ^ 7 * E * (n2U sqb A : ℝ) ≤ K * D ^ 8 * pEval ps A (fun k => q k + v k) := by
  have he0 : 0 ≤ E / D := div_nonneg hE0 hD.le
  have he1 : E / D ≤ 1 := (div_le_one hD).2 hE1
  have h := pdiffA hb hK hq hv he0 he1 A hA
  have u : K * pEval ps A v - E / D * (n2U sqb A : ℝ) ≤ K * pEval ps A (fun k => q k + v k) := by
    have := neg_abs_le (K * (pEval ps A (fun k => q k + v k) - pEval ps A v))
    rw [abs_mul, abs_of_pos hK] at this
    nlinarith
  have hDne : D ≠ 0 := hD.ne'
  have e : K * D ^ 8 * pEval ps A (fun k => q k + v k) - (K * D ^ 8 * pEval ps A v - D ^ 7 * E * (n2U sqb A : ℝ)) =
      D ^ 8 * (K * pEval ps A (fun k => q k + v k) - (K * pEval ps A v - E / D * (n2U sqb A : ℝ))) := by
    field_simp
  have : 0 ≤ D ^ 8 * (K * pEval ps A (fun k => q k + v k) - (K * pEval ps A v - E / D * (n2U sqb A : ℝ))) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

end Lf3

/-! ## The box tests and the face polynomials -/

theorem boxS_facts {B : LBox} (hb : boxWfS B = true) :
    B.lo.length = 3 ∧ B.hi.length = 3 ∧
      (List.zipWith (fun l h => decide (l < h) && (h - l) % 2 == 0) B.lo B.hi).all id = true := by
  simp only [boxWfS, Bool.and_eq_true, beq_iff_eq] at hb
  exact ⟨hb.1.1, hb.1.2, hb.2⟩

theorem lbGe_spec {P : Prob} {Kb : ℝ} (hb : BracketG P.sqb (maskOf P.ps) Kb) {X : SC} (hD : 0 < X.D)
    {H : Poly} (hH : PackLean.Formal.PolySemG.WF P.ps H) {B : LBox} (hB : boxWfS B = true) {t : ℤ}
    (h : lbGe P X H B t = true) {y : Fin 3 → ℝ} (hz : InL B (fun k => (X.D : ℝ) * y k)) :
    (t : ℝ) ≤ Kb * ((X.D : ℝ) ^ 8 * pEval P.ps H y) := by
  obtain ⟨hl, hh, hw⟩ := boxS_facts hB
  unfold lbGe at h
  rcases hv : shiftLb3 P X.D H B.lo B.hi with _ | v
  · rw [hv] at h; simp at h
  · rw [hv] at h
    have hv0 : (t : ℝ) ≤ v := by exact_mod_cast (of_decide_eq_true h)
    have h1 := PackLean.Formal.PolySemG.shiftLb3_spec hb hD hH hl hh hw hv _ hz
    have hDr : (X.D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    have hy : (fun k => (X.D : ℝ) * y k / X.D) = y := by funext k; field_simp
    rw [hy] at h1
    exact hv0.trans h1

theorem lbGt_spec {P : Prob} {Kb : ℝ} (hb : BracketG P.sqb (maskOf P.ps) Kb) {X : SC} (hD : 0 < X.D)
    {H : Poly} (hH : PackLean.Formal.PolySemG.WF P.ps H) {B : LBox} (hB : boxWfS B = true) {t : ℤ}
    (h : lbGt P X H B t = true) {y : Fin 3 → ℝ} (hz : InL B (fun k => (X.D : ℝ) * y k)) :
    (t : ℝ) < Kb * ((X.D : ℝ) ^ 8 * pEval P.ps H y) := by
  obtain ⟨hl, hh, hw⟩ := boxS_facts hB
  unfold lbGt at h
  rcases hv : shiftLb3 P X.D H B.lo B.hi with _ | v
  · rw [hv] at h; simp at h
  · rw [hv] at h
    have hv0 : (t : ℝ) < v := by exact_mod_cast (of_decide_eq_true h)
    have h1 := PackLean.Formal.PolySemG.shiftLb3_spec hb hD hH hl hh hw hv _ hz
    have hDr : (X.D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    have hy : (fun k => (X.D : ℝ) * y k / X.D) = y := by funext k; field_simp
    rw [hy] at h1
    exact hv0.trans_le h1

theorem faceSub0_val {ps : List ℕ} (i : ℕ) (hi : i < 3) (sg : ℤ) (y : Fin 3 → ℝ) {A : Poly}
    (hA : PackLean.Formal.PolySemG.WF ps A) :
    PackLean.Formal.PolySemG.WF ps (faceSub i sg 0 A) ∧
      pEval ps (faceSub i sg 0 A) y = pEval ps A (lift i sg y) := by
  obtain ⟨h1, h2⟩ := PackLean.Formal.PolySemG.faceSub_spec i hi sg 0 y A hA
  refine ⟨h1, ?_⟩
  simpa using h2

theorem zip_map_same {α β γ : Type*} (l : List α) (f : α → β) (g : α → γ) :
    List.zip (l.map f) (l.map g) = l.map (fun a => (f a, g a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem sum_lin {ι : Type*} (l : List ι) (w h t : ι → ℝ) (a b : ℝ) :
    (l.map (fun i => w i * (a * (b * h i - t i)))).sum =
      a * (b * (l.map (fun i => w i * h i)).sum - (l.map (fun i => w i * t i)).sum) := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sum_scale {ι : Type*} (l : List ι) (w f : ι → ℝ) (c : ℝ) :
    (l.map (fun i => w i * (c * f i))).sum = c * (l.map (fun i => w i * f i)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-! ## The tree of one face -/

def SGood (P : Prob) (X : SC) (ez : List Bool) (cf : List Item) (b : LBox) : Prop :=
  boxWfS b = true ∧ ∃ ws, leafOkS P X ez cf b ws = true

theorem sstep_ok_false (P : Prob) (X : SC) (ez : List Bool) (cf : List Item) (s : SState)
    (t : STok) (h : s.ok = false) : (sstep P X ez cf s t).ok = false := by
  rcases hst : s.stack with _ | ⟨b, rest⟩ <;> cases t <;> simp [sstep, hst, h]

theorem sfoldl_ok_false (P : Prob) (X : SC) (ez : List Bool) (cf : List Item) :
    ∀ (toks : List STok) (s : SState), s.ok = false → (toks.foldl (sstep P X ez cf) s).ok = false := by
  intro toks
  induction toks with
  | nil => intro s h; simpa using h
  | cons t toks ih => intro s h; exact ih _ (sstep_ok_false P X ez cf s t h)

theorem srun_cover (P : Prob) (X : SC) (ez : List Bool) (cf : List Item) :
    ∀ (toks : List STok) (s : SState), (toks.foldl (sstep P X ez cf) s).ok = true →
      (toks.foldl (sstep P X ez cf) s).stack = [] →
      ∀ z, (∃ B ∈ s.stack, InL B z) → ∃ B, SGood P X ez cf B ∧ InL B z := by
  intro toks
  induction toks with
  | nil =>
    intro s _ hst z ⟨B, hB, _⟩
    simp only [List.foldl_nil] at hst
    rw [hst] at hB; simp at hB
  | cons t toks ih =>
    intro s hok hst z ⟨B, hB, hz⟩
    rw [List.foldl_cons] at hok hst
    have hok' : (sstep P X ez cf s t).ok = true := by
      by_contra hc
      rw [Bool.not_eq_true] at hc
      rw [sfoldl_ok_false P X ez cf toks _ hc] at hok
      exact Bool.false_ne_true hok
    rcases hs : s.stack with _ | ⟨b, rest⟩
    · rw [hs] at hB; simp at hB
    · rw [hs] at hB
      rcases List.mem_cons.1 hB with rfl | hBr
      · cases t with
        | split =>
          have hs' : (sstep P X ez cf s .split).stack = (lsplit B).1 :: (lsplit B).2 :: rest := by
            simp [sstep, hs]
          refine ih _ hok hst z ?_
          rw [hs']
          rcases lsplit_cover B z hz with h | h
          · exact ⟨_, by simp, h⟩
          · exact ⟨_, by simp, h⟩
        | leaf ws =>
          simp only [sstep, hs, Bool.and_eq_true] at hok'
          obtain ⟨⟨_, hw⟩, hl⟩ := hok'
          exact ⟨B, ⟨hw, ws, hl⟩, hz⟩
      · have hsub : ∀ C ∈ rest, C ∈ (sstep P X ez cf s t).stack := by
          intro C hC; cases t <;> simp [sstep, hs, hC]
        exact ih _ hok hst z ⟨B, hsub B hBr, hz⟩

/-! ## The head and the constants -/

theorem nearRunS_unpack {P : Prob} {X : SC} {cands : List Cand} {ez : List Bool} {faces : List (List STok)}
    (h : nearRunS P X cands ez faces = true) :
    0 < X.D ∧ 0 < X.r1 ∧ X.r1 ≤ X.D ∧ epsN X ≤ X.D ∧ qboxOkS X = true ∧ (∀ c ∈ cands, candOk P c = true) ∧
      faces.length = 6 ∧ ∀ x ∈ List.zip faceList faces, faceOkS P X ez (cfS P X cands x.1.1 x.1.2) x.2 = true := by
  simp only [nearRunS, headS, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hD, hr⟩, hr1⟩, he⟩, hq⟩, hc⟩, hf⟩, hall⟩ := h
  exact ⟨hD, hr, hr1, he, hq, hc, hf, hall⟩

theorem qboxS_facts {X : SC} (hq : qboxOkS X = true) :
    X.qlo.length = 4 ∧ X.qhi.length = 4 ∧
      ∀ k : Fin 4, nth X.qlo k 0 ≤ nth X.qhi k 0 ∧ (nth X.qhi k 0 - nth X.qlo k 0) % 2 = 0 := by
  simp only [qboxOkS, Bool.and_eq_true, beq_iff_eq] at hq
  obtain ⟨⟨hl, hh⟩, hz⟩ := hq
  refine ⟨hl, hh, fun k => ?_⟩
  have := PackLean.Formal.PolySemN.all_zipWith (n := 4) hl hh hz k
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact this

theorem aM_bd (X : SC) (k : ℕ) {t : ℝ} (h1 : ((nth X.qlo k 0 : ℤ) : ℝ) ≤ t) (h2 : t ≤ ((nth X.qhi k 0 : ℤ) : ℝ)) :
    |t| ≤ ((aM X k : ℤ) : ℝ) := by
  unfold aM; push_cast
  exact abs_le_max_abs_abs h1 h2

theorem aM_le_epsN (X : SC) (k : Fin 3) : ((aM X k : ℤ) : ℝ) ≤ ((epsN X : ℤ) : ℝ) := by
  have : aM X k ≤ epsN X := by
    unfold epsN
    fin_cases k
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_max_right _ _
  exact_mod_cast this

theorem shat_bd {X : SC} (hq : qboxOkS X = true) {s : ℝ} (h1 : ((nth X.qlo 3 0 : ℤ) : ℝ) ≤ s)
    (h2 : s ≤ ((nth X.qhi 3 0 : ℤ) : ℝ)) : |((shatN X : ℤ) : ℝ) - s| ≤ ((dlN X : ℤ) : ℝ) := by
  obtain ⟨_, _, hk⟩ := qboxS_facts hq
  obtain ⟨_, he'⟩ := hk 3
  have he : (nth X.qhi 3 0 - nth X.qlo 3 0) % 2 = 0 := he'
  have i1 : 2 * dlN X = nth X.qhi 3 0 - nth X.qlo 3 0 := by unfold dlN; omega
  have i2 : 2 * shatN X = nth X.qlo 3 0 + nth X.qhi 3 0 := by unfold shatN; omega
  have r1 : (2 : ℝ) * ((dlN X : ℤ) : ℝ) = ((nth X.qhi 3 0 : ℤ) : ℝ) - ((nth X.qlo 3 0 : ℤ) : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) i1; push_cast at this; linarith
  have r2 : (2 : ℝ) * ((shatN X : ℤ) : ℝ) = ((nth X.qlo 3 0 : ℤ) : ℝ) + ((nth X.qhi 3 0 : ℤ) : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) i2; push_cast at this; linarith
  rw [abs_le]; constructor <;> linarith

theorem lift_bd {i : ℕ} {sg : ℤ} (hm : (i, sg) ∈ faceList) {y : Fin 3 → ℝ} (h0 : 0 ≤ y 0) (h1 : |y 1| ≤ 1)
    (h2 : |y 2| ≤ 1) : ∀ k, |lift i sg y k| ≤ y 0 := by
  have a1 : |y 0 * y 1| ≤ y 0 := by
    rw [abs_mul, abs_of_nonneg h0]; exact mul_le_of_le_one_right h0 h1
  have a2 : |y 0 * y 2| ≤ y 0 := by
    rw [abs_mul, abs_of_nonneg h0]; exact mul_le_of_le_one_right h0 h2
  have hs : |(sg : ℝ) * y 0| ≤ y 0 := by
    have : sg = 1 ∨ sg = -1 := by
      simp only [faceList, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      omega
    rcases this with rfl | rfl <;> simp [abs_of_nonneg h0]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
    simp only [faceList, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    omega
  intro k
  rcases hi with rfl | rfl | rfl <;> fin_cases k <;> first | exact hs | exact a1 | exact a2

/-! ## The near region -/

open PackLean.Formal PackLean.Formal.FieldSem PackLean.Formal.PolyLP PackLean.Formal.FarAccept
  PackLean.Formal.LocalG PackLean.Formal.LocalW
open PackLean.A12.NearX (F0P GP AP cd0 cand_vals eX NX GV_facts sum_map_pos)

theorem all_zip_mem {P : Prob} {X : SC} {B : LBox} {As : List Poly} {tA : List ℤ} {Hj : Poly} {tj : ℤ}
    (h : (List.zip As tA).all (fun (y : Poly × Int) => lbGe P X y.1 B y.2) = true)
    (hm : (Hj, tj) ∈ List.zip As tA) : lbGe P X Hj B tj = true :=
  List.all_eq_true.1 h _ hm

theorem any_zip_mem {P : Prob} {X : SC} {B : LBox} {As : List Poly} {tA : List ℤ} {fH : ℕ → Poly}
    {ft : ℕ → ℤ} (h : (List.zip As tA).any (fun (y : Poly × Int) => lbGt P X y.1 B y.2) = true)
    (hz : List.zip As tA = (List.range 3).map (fun j => (fH j, ft j))) :
    ∃ j < 3, lbGt P X (fH j) B (ft j) = true := by
  rw [hz] at h
  obtain ⟨a, ha, h2⟩ := List.any_eq_true.1 h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
  exact ⟨j, List.mem_range.1 hj, h2⟩

theorem F0S_eq (P : Prob) (c : Cand) : F0S P c = F0P P c := rfl
theorem GS_eq (P : Prob) (c : Cand) : GS P c = GP P c := rfl
theorem AS_eq (P : Prob) (c : Cand) : AS P c = AP P c := rfl

theorem itemOf_zip (P : Prob) (X : SC) (i : ℕ) (sg : ℤ) (c : Cand) {f : ℕ → Poly}
    (hA : AS P c = (List.range 3).map f) :
    List.zip (itemOf P X i sg c).As (itemOf P X i sg c).tA =
      (List.range 3).map (fun j => (faceSub i sg 0 (f j), thrA P.sqb X (f j))) := by
  show List.zip ((AS P c).map (faceSub i sg 0)) ((AS P c).map (thrA P.sqb X)) = _
  rw [hA, List.map_map, List.map_map, zip_map_same]
  rfl

set_option maxHeartbeats 2000000 in
/-- **The near region around the exact centre, with the surrogate polynomial (A12f).**  The hypotheses and the
conclusion of `NearX.nearX_main`, with `nearRunS` for `nearRunX`: if `nearRunS` passes, `(p*, S₀)` lies in the
`(q, s)` box, every flagged candidate has `F⁰_k(p*) − S₀ G_k(p*) = 0`, and the cube of radius `ρ₁` around `p*`
contains the chart cube `|u i| ≤ r0`, then every feasible `(R, t, S)` with `R` a point of chart 0 in that cube has
`S₀ ≤ S`. -/
theorem nearS_main {P : Prob} {Kb : ℝ} (hb : BracketG P.sqb (maskOf P.ps) Kb) (hKb : 0 < Kb)
    (hwf : WF P) (hd : Dens P) (hrden : 0 < P.rden)
    {X : SC} {cands : List Cand} {ez : List Bool} {faces : List (List STok)}
    (hrun : nearRunS P X cands ez faces = true)
    (hcw : ∀ c ∈ cands, ∀ v ∈ c.minv, LenV P.ps v)
    {pst : Fin 3 → ℝ} {S0 : ℝ}
    (hq : ∀ k : Fin 3, ((nth X.qlo k 0 : ℤ) : ℝ) ≤ X.D * pst k ∧ X.D * pst k ≤ ((nth X.qhi k 0 : ℤ) : ℝ))
    (hs : ((nth X.qlo 3 0 : ℤ) : ℝ) ≤ X.D * S0 ∧ X.D * S0 ≤ ((nth X.qhi 3 0 : ℤ) : ℝ))
    (hez : ∀ k < cands.length, nth ez k false = true →
      pEval P.ps (F0P P (nth cands k cd0)) pst - S0 * pEval P.ps (GP P (nth cands k cd0)) pst = 0)
    (hcov : ∀ i, |pst i| + (P.r0 : ℝ) / P.rden ≤ (X.r1 : ℝ) / X.D)
    {R : M3} {u : Fin 3 → ℝ} (hc : Charts.ChartPt R P.rden 0 u) (hu : ∀ i, |u i| ≤ P.r0)
    {t : E3} {S : ℝ}
    (hLP : polyLP (Vv P) P.verts.length (NCv P) P.normals.length (N0v P) (D0r P) R t S) :
    S0 ≤ S := by
  obtain ⟨hD, _, hr1D, heD, hqb, hcand, hlen, hruns⟩ := nearRunS_unpack hrun
  have hDr : (0 : ℝ) < X.D := by exact_mod_cast hD
  have hden : (0 : ℝ) < P.rden := by exact_mod_cast hrden
  set x : Fin 3 → ℝ := fun i => u i / P.rden with hxdef
  -- the rotation at `x`
  have hrq := chart_local hden hc (fun i => rfl : ∀ i, x i = u i / P.rden)
  obtain ⟨_, _, hmap, hNv⟩ := rotPoly_spec P.ps x
  rw [← hwf.nb] at hmap hNv
  have hlenRq : (rotPoly P.ps P.nb).1.length = 9 := by
    have := congrArg List.length hmap; simpa [QuadSem.rqList] using this
  have hNX : NX P x = 1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := hNv
  have hN0 : 0 < NX P x := by rw [hNX]; positivity
  have he : ∀ a b : Fin 3, eX P x (3 * a.val + b.val) = NX P x * R a b := by
    intro a b
    have hab : 3 * a.val + b.val < (rotPoly P.ps P.nb).1.length := by rw [hlenRq]; omega
    have := map_getD hmap hab
    rw [hrq] at this
    simp only [eX]
    rw [this, hNX]
    fin_cases a <;> fin_cases b <;> rfl
  -- the constants `ε = E / D`, `S_max`, `δ`
  set E : ℝ := ((epsN X : ℤ) : ℝ) with hEdef
  have hpst : ∀ k, |pst k| ≤ E / X.D := by
    intro k
    have h1 := (aM_bd X k (hq k).1 (hq k).2).trans (aM_le_epsN X k)
    rw [abs_mul, abs_of_pos hDr] at h1
    rw [le_div_iff₀ hDr]; linarith
  have hE0 : 0 ≤ E := by
    have h1 := (aM_bd X 0 (hq 0).1 (hq 0).2).trans (aM_le_epsN X 0)
    exact (abs_nonneg _).trans h1
  have hE1 : E ≤ X.D := by simp only [hEdef]; exact_mod_cast heD
  have hS : |(X.D : ℝ) * S0| ≤ ((smaxN X : ℤ) : ℝ) := aM_bd X 3 hs.1 hs.2
  have hsh : |((shatN X : ℤ) : ℝ) - X.D * S0| ≤ ((dlN X : ℤ) : ℝ) := shat_bd hqb hs.1 hs.2
  -- the face of the cube around `p*`
  set v : Fin 3 → ℝ := fun i => x i - pst i with hv
  have hvb : ∀ i, |v i| ≤ (X.r1 : ℝ) / X.D := by
    intro i
    have h1 : |x i| ≤ (P.r0 : ℝ) / P.rden := by
      simp only [hxdef]; rw [abs_div, abs_of_pos hden]; exact div_le_div_of_nonneg_right (hu i) hden.le
    have h2 : |v i| ≤ |x i| + |pst i| := by simp only [hv]; exact abs_sub _ _
    linarith [hcov i]
  obtain ⟨i, sg, hmem, hi, y, hy0, hy0', hy1, hy2, hlift⟩ := face_point v hvb
  obtain ⟨toks, htm⟩ := zip_mem (by rw [hlen]; rfl) hmem
  have hface := hruns _ htm
  simp only [faceOkS, Bool.and_eq_true] at hface
  obtain ⟨hok, hst⟩ := hface
  set z : Fin 3 → ℝ := fun k => (X.D : ℝ) * y k with hz
  have hroot : InL (rootS X) z := by
    have hy0'' : (X.D : ℝ) * y 0 ≤ X.r1 := by rw [le_div_iff₀ hDr] at hy0'; linarith
    have a1 := abs_le.1 hy1
    have a2 := abs_le.1 hy2
    intro k
    fin_cases k <;> simp [rootS, nth, z] <;> constructor <;> nlinarith
  obtain ⟨B, ⟨hbw, ws, hleaf⟩, hzB⟩ := srun_cover P X ez (cfS P X cands i sg) toks _ hok
    (List.isEmpty_iff.1 hst) z ⟨rootS X, List.mem_singleton_self _, hroot⟩
  -- `ρ = y 0 ≤ 1`, `|v| ≤ ρ`, `x = p* + v`
  have hr1 : y 0 ≤ 1 := by
    have : (X.r1 : ℝ) / X.D ≤ 1 := (div_le_one hDr).2 (by exact_mod_cast hr1D)
    linarith
  have hvρ : ∀ k, |v k| ≤ y 0 := by
    intro k; rw [← hlift]; exact lift_bd hmem hy0 hy1 hy2 k
  have hv1 : ∀ k, |v k| ≤ 1 := fun k => (hvρ k).trans hr1
  have hxv : x = fun k => pst k + v k := by funext k; simp [hv]
  have hD8 : 0 < Kb * (X.D : ℝ) ^ 8 := by positivity
  -- the leaf
  set cf := cfS P X cands i sg with hcf
  have hcflen : cf.length = cands.length := by simp [hcf, cfS]
  have hcfn : ∀ k < cands.length, nth cf k item0 = itemOf P X i sg (nth cands k cd0) := by
    intro k hk; rw [hcf, cfS, LocalQMain.nth_map_of_lt _ hk _ cd0]
  unfold leafOkS at hleaf
  simp only [Bool.and_eq_true] at hleaf
  obtain ⟨⟨⟨⟨_, hidx⟩, hA⟩, hany⟩, hphi⟩ := hleaf
  have hidx' : ∀ q ∈ ws, q.1 < cands.length ∧ 0 < q.2 ∧ nth ez q.1 false = true := by
    intro q hq'
    have := List.all_eq_true.1 hidx q hq'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨hcflen ▸ this.1.1, this.1.2, this.2⟩
  have hcm : ∀ q ∈ ws, (nth cands q.1 cd0) ∈ cands := fun q hq' => LocalQMain.nth_mem (hidx' q hq').1 _
  have hmq : ∀ q ∈ ws, ∀ v ∈ (nth cands q.1 cd0).minv, LenV P.ps v := fun q hq' => hcw _ (hcm q hq')
  -- the `A_j` of a candidate
  have hAitem : ∀ (c : Cand) (hm : ∀ v ∈ c.minv, LenV P.ps v),
      List.zip (itemOf P X i sg c).As (itemOf P X i sg c).tA =
        (List.range 3).map (fun j => (faceSub i sg 0 (AIP P c (rotPoly P.ps P.nb).1 j),
          thrA P.sqb X (AIP P c (rotPoly P.ps P.nb).1 j))) := by
    intro c hm
    exact itemOf_zip P X i sg c ((AS_eq P c).trans (cand_vals hwf hd hm x).2.2.1)
  have hAx : ∀ (c : Cand) (hm : ∀ v ∈ c.minv, LenV P.ps v) (j : ℕ),
      PackLean.Formal.PolySemG.WF P.ps (faceSub i sg 0 (AIP P c (rotPoly P.ps P.nb).1 j)) ∧
      Kb * (X.D : ℝ) ^ 8 * pEval P.ps (faceSub i sg 0 (AIP P c (rotPoly P.ps P.nb).1 j)) y -
          ((thrA P.sqb X (AIP P c (rotPoly P.ps P.nb).1 j) : ℤ) : ℝ) ≤
        Kb * (X.D : ℝ) ^ 8 * AV P c (eX P x) j := by
    intro c hm j
    obtain ⟨_, _, _, hA'⟩ := cand_vals hwf hd hm x
    obtain ⟨w0, wv⟩ := faceSub0_val (ps := P.ps) i hi sg y (hA' j).1
    refine ⟨w0, ?_⟩
    rw [wv, hlift, thrA_cast, ← (hA' j).2]
    have := A_lf3 hb hKb (hA' j).1 hDr hpst hv1 hE0 hE1
    rw [← hxv] at this
    exact this
  have hAnn : ∀ q ∈ ws, ∀ j < 3, 0 ≤ AV P (nth cands q.1 cd0) (eX P x) j := by
    intro q hq' j hj
    have h1 := List.all_eq_true.1 hA q hq'
    simp only [Bool.and_eq_true] at h1
    have hmemj : (faceSub i sg 0 (AIP P (nth cands q.1 cd0) (rotPoly P.ps P.nb).1 j),
        thrA P.sqb X (AIP P (nth cands q.1 cd0) (rotPoly P.ps P.nb).1 j)) ∈
        List.zip (nth cf q.1 item0).As (nth cf q.1 item0).tA := by
      rw [hcfn _ (hidx' q hq').1, hAitem _ (hmq q hq')]
      exact List.mem_map_of_mem (List.mem_range.2 hj)
    have h2 := all_zip_mem h1.2 hmemj
    obtain ⟨w0, hle⟩ := hAx _ (hmq q hq') j
    have h3 : ((thrA P.sqb X (AIP P (nth cands q.1 cd0) (rotPoly P.ps P.nb).1 j) : ℤ) : ℝ) ≤
        Kb * ((X.D : ℝ) ^ 8 * pEval P.ps (faceSub i sg 0 (AIP P (nth cands q.1 cd0) (rotPoly P.ps P.nb).1 j)) y) :=
      lbGe_spec (y := y) hb hD w0 hbw h2 hzB
    have : 0 ≤ Kb * (X.D : ℝ) ^ 8 * AV P (nth cands q.1 cd0) (eX P x) j := by
      rw [← mul_assoc] at h3; linarith
    exact (mul_nonneg_iff_of_pos_left hD8).1 this
  -- `Σ w_k G_k > 0`
  have hGpos : 0 < (ws.map (fun q => (q.2 : ℝ) * GV P (nth cands q.1 cd0) (eX P x) (NX P x))).sum := by
    obtain ⟨q, hq', hq2⟩ := List.any_eq_true.1 hany
    have hq3 : (List.zip (nth cf q.1 item0).As (nth cf q.1 item0).tA).any
        (fun (y : Poly × Int) => lbGt P X y.1 B y.2) = true := hq2
    have hzq : List.zip (nth cf q.1 item0).As (nth cf q.1 item0).tA =
        (List.range 3).map (fun j => (faceSub i sg 0 (AIP P (nth cands q.1 cd0) (rotPoly P.ps P.nb).1 j),
          thrA P.sqb X (AIP P (nth cands q.1 cd0) (rotPoly P.ps P.nb).1 j))) := by
      rw [hcfn _ (hidx' q hq').1, hAitem _ (hmq q hq')]
    obtain ⟨j, hj, ha2'⟩ := any_zip_mem hq3 hzq
    obtain ⟨w0, hle⟩ := hAx _ (hmq q hq') j
    have h3 : ((thrA P.sqb X (AIP P (nth cands q.1 cd0) (rotPoly P.ps P.nb).1 j) : ℤ) : ℝ) <
        Kb * ((X.D : ℝ) ^ 8 * pEval P.ps (faceSub i sg 0 (AIP P (nth cands q.1 cd0) (rotPoly P.ps P.nb).1 j)) y) :=
      lbGt_spec (y := y) hb hD w0 hbw ha2' hzB
    have hpos : 0 < AV P (nth cands q.1 cd0) (eX P x) j := by
      have : 0 < Kb * (X.D : ℝ) ^ 8 * AV P (nth cands q.1 cd0) (eX P x) j := by
        rw [← mul_assoc] at h3; linarith
      exact (mul_pos_iff_of_pos_left hD8).1 this
    have hG := fun r (hr : r ∈ ws) => GV_facts hd (c := nth cands r.1 cd0) (e := eX P x) hN0 (hAnn r hr)
    have hterm : ∀ r ∈ ws, 0 ≤ (r.2 : ℝ) * GV P (nth cands r.1 cd0) (eX P x) (NX P x) :=
      fun r hr => mul_nonneg (Nat.cast_nonneg _) (hG r hr).1
    have hw0 : (0 : ℝ) < (q.2 : ℝ) := by exact_mod_cast (hidx' q hq').2.1
    exact sum_map_pos ws (fun r => (r.2 : ℝ) * GV P (nth cands r.1 cd0) (eX P x) (NX P x)) hterm hq'
      (mul_pos hw0 ((hG q hq').2 ⟨j, hj, hpos⟩))
  -- the face polynomial `H` of a candidate
  have hHc : ∀ (c : Cand) (hm : ∀ v ∈ c.minv, LenV P.ps v),
      PackLean.Formal.PolySemG.WF P.ps (faceSub i sg 1 (phiHat P X c)) ∧
      y 0 * pEval P.ps (faceSub i sg 1 (phiHat P X c)) y =
        ((X.D : ℝ) * pEval P.ps (F0P P c) v - ((shatN X : ℤ) : ℝ) * pEval P.ps (GP P c) v) -
        ((X.D : ℝ) * pEval P.ps (F0P P c) 0 - ((shatN X : ℤ) : ℝ) * pEval P.ps (GP P c) 0) := by
    intro c hm
    obtain ⟨⟨fw, _⟩, ⟨gw, _⟩, _, _⟩ := cand_vals hwf hd hm x
    have s1 := PackLean.Formal.PolySemG.psmulZ_WF X.D fw
    have s2 := PackLean.Formal.PolySemG.psmulZ_WF (-(shatN X)) gw
    have pw : PackLean.Formal.PolySemG.WF P.ps (phiHat P X c) := PackLean.Formal.PolySemG.padd_WF s1 s2
    obtain ⟨w1, v1⟩ := PackLean.Formal.PolySemG.faceSub1 i hi sg y pw
    refine ⟨w1, ?_⟩
    rw [v1, ← PackLean.Formal.PolySemG.pEval_zero pw, hlift]
    simp only [phiHat, F0S_eq, GS_eq]
    rw [PackLean.Formal.PolySemG.pEval_padd _ s1 s2, PackLean.Formal.PolySemG.pEval_padd _ s1 s2,
      PackLean.Formal.PolySemG.pEval_psmulZ, PackLean.Formal.PolySemG.pEval_psmulZ,
      PackLean.Formal.PolySemG.pEval_psmulZ, PackLean.Formal.PolySemG.pEval_psmulZ]
    push_cast; ring
  -- per candidate: Lf3 (Φ)
  have hPq : ∀ q ∈ ws,
      (q.2 : ℝ) * (y 0 * (Kb * (X.D : ℝ) ^ 8 * pEval P.ps (nth cf q.1 item0).H y - ((nth cf q.1 item0).tP : ℝ))) ≤
        (q.2 : ℝ) * (Kb * (X.D : ℝ) ^ 9 * (F0V P (nth cands q.1 cd0) (eX P x) (NX P x) -
          S0 * GV P (nth cands q.1 cd0) (eX P x) (NX P x))) := by
    intro q hq'
    have hk := (hidx' q hq').1
    rw [hcfn _ hk]
    simp only [itemOf]
    rw [thrPhi_cast, F0S_eq, GS_eq]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    obtain ⟨⟨fw, fv⟩, ⟨gw, gv⟩, _, _⟩ := cand_vals hwf hd (hmq q hq') x
    have := phi_lf3 hb hKb fw gw hDr hpst hvρ hE0 hE1 hy0 hr1 hS hsh (hHc _ (hmq q hq')).2
    rw [← hxv, fv, gv, hez _ hk (hidx' q hq').2.2, sub_zero] at this
    exact this
  -- `Σ w_k (F⁰_k − S₀ G_k) ≥ 0`
  have hHw : ∀ p ∈ ws.map (fun (q : ℕ × ℕ) => psmulZ (q.2 : ℤ) (nth cf q.1 item0).H),
      PackLean.Formal.PolySemG.WF P.ps p := by
    intro p hp
    obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hp
    rw [hcfn _ (hidx' q hq').1]
    simp only [itemOf]
    exact PackLean.Formal.PolySemG.psmulZ_WF _ (hHc _ (hmq q hq')).1
  have hwsum : pEval P.ps (wsumS ws cf) y = (ws.map (fun q => (q.2 : ℝ) * pEval P.ps (nth cf q.1 item0).H y)).sum := by
    unfold wsumS
    rw [PackLean.Formal.PolySemG.pEval_psum _ hHw, List.map_map]
    congr 1
    apply List.map_congr_left
    intro q _
    simp [PackLean.Formal.PolySemG.pEval_psmulZ]
  have hwthr : ((wthr ws cf : ℤ) : ℝ) = (ws.map (fun q => (q.2 : ℝ) * ((nth cf q.1 item0).tP : ℝ))).sum := by
    unfold wthr
    rw [Int.cast_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro q _
    simp
  have hwf' : PackLean.Formal.PolySemG.WF P.ps (wsumS ws cf) := PackLean.Formal.PolySemG.psum_WF hHw
  have hlb := lbGe_spec hb hD hwf' hbw hphi hzB
  rw [hwsum, hwthr] at hlb
  have hsum := List.sum_le_sum hPq
  rw [sum_lin ws (fun q => (q.2 : ℝ)) (fun q => pEval P.ps (nth cf q.1 item0).H y)
      (fun q => ((nth cf q.1 item0).tP : ℝ)) (y 0) (Kb * (X.D : ℝ) ^ 8),
    sum_scale ws (fun q => (q.2 : ℝ)) (fun q => F0V P (nth cands q.1 cd0) (eX P x) (NX P x) -
      S0 * GV P (nth cands q.1 cd0) (eX P x) (NX P x)) (Kb * (X.D : ℝ) ^ 9)] at hsum
  have hFsum : 0 ≤ (ws.map (fun q => (q.2 : ℝ) *
      (F0V P (nth cands q.1 cd0) (eX P x) (NX P x) - S0 * GV P (nth cands q.1 cd0) (eX P x) (NX P x)))).sum := by
    have h0 : 0 ≤ y 0 * (Kb * (X.D : ℝ) ^ 8 *
        (ws.map (fun q => (q.2 : ℝ) * pEval P.ps (nth cf q.1 item0).H y)).sum -
        (ws.map (fun q => (q.2 : ℝ) * ((nth cf q.1 item0).tP : ℝ))).sum) := by
      apply mul_nonneg hy0
      have : Kb * ((X.D : ℝ) ^ 8 * (ws.map (fun q => (q.2 : ℝ) * pEval P.ps (nth cf q.1 item0).H y)).sum) =
          Kb * (X.D : ℝ) ^ 8 * (ws.map (fun q => (q.2 : ℝ) * pEval P.ps (nth cf q.1 item0).H y)).sum := by ring
      linarith
    have h9 : 0 < Kb * (X.D : ℝ) ^ 9 := by positivity
    exact (mul_nonneg_iff_of_pos_left h9).1 (h0.trans hsum)
  -- weak duality with the weights
  exact LocalW.wdual_list' ws (fun q => (q.2 : ℝ))
    (fun q => F0V P (nth cands q.1 cd0) (eX P x) (NX P x) - S0 * GV P (nth cands q.1 cd0) (eX P x) (NX P x))
    (fun q => GV P (nth cands q.1 cd0) (eX P x) (NX P x)) (fun q _ => by positivity)
    (fun q hq' => cand_le_at hwf hd (hcand _ (hcm q hq')) (hmq q hq') hN0 he hLP (hAnn q hq') S0)
    hFsum hGpos

end

#assert_std_axioms PackLean.A12.NearS.nearS_main

end PackLean.A12.NearS
