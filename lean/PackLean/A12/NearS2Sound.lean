import PackLean.A12.NearS2
import PackLean.A12.NearSSound

/-!
# A12f stage 4: soundness of the near region with second-order leaves (`nearS2_main`)

Design: `plan/A12f_design.md` §15.4, §15.6, §15.9, with the review §16.4 (remarks 2, 3, 5) and §17 (Lf6 (d)).

* **Lf6** (`prod_shift3`, `prod_lin2`; at the polynomial level `pdiff3`, `pdiff1b`): with
  `linL q v (i :: L) = v i · Π_L q + q i · linL q v L` (the first-order part of `Π(q + v)` at `q`),
  `|Π(q+v) − Πq − linL q v − (Πv − Π0 − linL 0 v)| ≤ ρ² ε (2ⁿ − 1)` and `|Πv − Π0 − linL 0 v| ≤ ρ²`
  (`|q_s| ≤ ε ≤ 1`, `|v_s| ≤ ρ ≤ 1`).  The induction runs over all lists (remark 5: the bound of Lf1 (a) is
  carried as `ρ ε (2ⁿ − 1)`, which is `0` on the empty list).
* **Lf5** (`linL_idx3`, `pEval_pder_cons`, `pLin_cons`, `low2_sum`, `faceSub2_val`): `linL` on `0ᵃ1ᵇ2ᶜ` is the
  first-order part `Σ_i v_i ∂_i m(q)` with `∂_i` the Bool `pder i`; `faceSub i sg 2 p` is `(p(v) − p(0) − lin₀p(v)) / ρ²`.
* **`phi_lf3_2`**: `ρ² (K D⁸ H2 − T^Φ) ≤ K D⁹ (Φ(q+v) − Φ(q) − lin_q Φ(v))` with the same `T^Φ = thrPhi`.
* `nearS2_main`: the hypotheses and conclusion of `nearS_main`, plus the W groups `Wl` and **gradZero** `hgz`
  (`Σ_{(k, c) ∈ Wl[j]} c (∂_i F⁰_k(p*) − S₀ ∂_i G_k(p*)) = 0` for `i < 3`, in the words of `hez`: `nth cands k cd0`).
-/

namespace PackLean.A12.NearS

open PackLean.D28 (FE Mono Poly padd psmulZ nth fzero fone loHi fsmul)
open PackLean.D16 (Prob Cand LBox faceList candPolys rotPoly candOk faceSub shiftLb3)
open PackLean.Formal.PolySemG (BracketG maskOf pEval lift)
open PackLean.Formal.LocalG (InL)
open PackLean.Formal.PolySem (monoEval monoEval_three)
open PackLean.Formal.FieldSem (fval Len)

noncomputable section

/-! ## Lf6: the second-order remainder of a product -/

section Lf6

variable {α : Type*} (q v : α → ℝ) {ε ρ : ℝ}

/-- The first-order part of `Π (q + v)` at `q`, position by position. -/
def linL : List α → ℝ
  | [] => 0
  | i :: L => v i * (L.map q).prod + q i * linL L

theorem linL_nil : linL q v ([] : List α) = 0 := rfl

theorem linL_cons (i : α) (L : List α) : linL q v (i :: L) = v i * (L.map q).prod + q i * linL q v L := rfl

/-- Lf1 (a) in the form carried by the induction of Lf6: `ρ ε (2ⁿ − 1)` (also for the empty list). -/
theorem prod_shift2' (hq : ∀ k, |q k| ≤ ε) (hv : ∀ k, |v k| ≤ ρ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1)
    (hr0 : 0 ≤ ρ) (hr1 : ρ ≤ 1) (L : List α) :
    |(L.map (fun k => q k + v k)).prod - (L.map q).prod - (L.map v).prod + (L.map (fun _ => (0 : ℝ))).prod| ≤
      ρ * ε * (2 ^ L.length - 1) := by
  cases L with
  | nil => norm_num
  | cons i L =>
    obtain ⟨h1, _, _⟩ := prod_shift2_aux q v hq hv he0 he1 hr0 hr1 L i
    have h0 : ((i :: L).map (fun _ => (0 : ℝ))).prod = 0 := by simp
    rw [h0, add_zero]
    have : ρ * ε * (2 ^ (L.length + 1) - 2) ≤ ρ * ε * (2 ^ (i :: L).length - 1) := by
      simp only [List.length_cons]
      have : 0 ≤ ρ * ε := mul_nonneg hr0 he0
      nlinarith
    linarith

/-- **Lf6 (c)**: `|Π v − Π 0 − linL 0 v| ≤ ρ²`. -/
theorem prod_lin2 (hv : ∀ k, |v k| ≤ ρ) (hr0 : 0 ≤ ρ) (hr1 : ρ ≤ 1) (L : List α) :
    |(L.map v).prod - (L.map (fun _ => (0 : ℝ))).prod - linL (fun _ => (0 : ℝ)) v L| ≤ ρ ^ 2 := by
  cases L with
  | nil => simp [linL]; positivity
  | cons i L =>
    have h1 := prod_lin v hv hr0 hr1 L
    have e : ((i :: L).map v).prod - ((i :: L).map (fun _ => (0 : ℝ))).prod -
        linL (fun _ => (0 : ℝ)) v (i :: L) = v i * ((L.map v).prod - (L.map (fun _ => (0 : ℝ))).prod) := by
      simp only [List.map_cons, List.prod_cons, linL_cons]; ring
    rw [e, abs_mul, sq]
    exact mul_le_mul (hv i) h1 (abs_nonneg _) hr0

/-- **Lf6 (a)**: `|Π(q+v) − Π q − linL q v − (Π v − Π 0 − linL 0 v)| ≤ ρ² ε (2ⁿ − 1)`. -/
theorem prod_shift3 (hq : ∀ k, |q k| ≤ ε) (hv : ∀ k, |v k| ≤ ρ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1)
    (hr0 : 0 ≤ ρ) (hr1 : ρ ≤ 1) : ∀ L : List α,
    |(L.map (fun k => q k + v k)).prod - (L.map q).prod - linL q v L -
        ((L.map v).prod - (L.map (fun _ => (0 : ℝ))).prod - linL (fun _ => (0 : ℝ)) v L)| ≤
      ρ ^ 2 * ε * (2 ^ L.length - 1) := by
  intro L
  induction L with
  | nil => norm_num [linL]
  | cons i L ih =>
    have hc := prod_lin2 v hv hr0 hr1 L
    have hA := prod_shift2' q v hq hv he0 he1 hr0 hr1 L
    set P := (L.map (fun k => q k + v k)).prod
    set Q := (L.map q).prod
    set R := (L.map v).prod
    set Z := (L.map (fun _ => (0 : ℝ))).prod
    set l := linL q v L
    set l0 := linL (fun _ => (0 : ℝ)) v L
    have e : ((i :: L).map (fun k => q k + v k)).prod - ((i :: L).map q).prod - linL q v (i :: L) -
        (((i :: L).map v).prod - ((i :: L).map (fun _ => (0 : ℝ))).prod - linL (fun _ => (0 : ℝ)) v (i :: L)) =
        q i * ((P - Q - l - (R - Z - l0)) + (R - Z - l0)) + v i * (P - Q - R + Z) := by
      simp only [List.map_cons, List.prod_cons, linL_cons, P, Q, R, Z, l, l0]; ring
    rw [e]
    have hn : (1 : ℝ) ≤ 2 ^ L.length := one_le_pow₀ (by norm_num)
    set B := ρ ^ 2 * ε * (2 ^ L.length - 1) with hBdef
    have hB0 : 0 ≤ B := by
      have : 0 ≤ ρ ^ 2 * ε := mul_nonneg (sq_nonneg _) he0
      exact mul_nonneg this (by linarith)
    have t1 : |q i * ((P - Q - l - (R - Z - l0)) + (R - Z - l0))| ≤ ε * (B + ρ ^ 2) := by
      rw [abs_mul]
      exact mul_le_mul (hq i) ((abs_add_le _ _).trans (add_le_add ih hc)) (abs_nonneg _) he0
    have t2 : |v i * (P - Q - R + Z)| ≤ ρ * (ρ * ε * (2 ^ L.length - 1)) := by
      rw [abs_mul]
      exact mul_le_mul (hv i) hA (abs_nonneg _) hr0
    have t3 : ε * B ≤ B := mul_le_of_le_one_left hB0 he1
    have t := abs_add_le (q i * ((P - Q - l - (R - Z - l0)) + (R - Z - l0))) (v i * (P - Q - R + Z))
    have hp : (2 : ℝ) ^ (i :: L).length = 2 * 2 ^ L.length := by
      simp only [List.length_cons]; ring
    rw [hp]
    have e2 : ρ * (ρ * ε * (2 ^ L.length - 1)) = B := by rw [hBdef]; ring
    have e3 : ρ ^ 2 * ε * (2 * 2 ^ L.length - 1) = B + ε * ρ ^ 2 + B := by rw [hBdef]; ring
    rw [e3]
    have e4 : ε * (B + ρ ^ 2) = ε * B + ε * ρ ^ 2 := by ring
    linarith

end Lf6

/-! ## Lf5: `linL` is the first-order part, `pder` and `faceSub … 2` -/

section Lf5

variable {α : Type*} (q v : α → ℝ)

theorem linL_append : ∀ L1 L2 : List α,
    linL q v (L1 ++ L2) = linL q v L1 * (L2.map q).prod + (L1.map q).prod * linL q v L2 := by
  intro L1 L2
  induction L1 with
  | nil => simp [linL]
  | cons i L1 ih =>
    simp only [List.cons_append, linL_cons, ih, List.map_append, List.prod_append, List.map_cons, List.prod_cons]
    ring

theorem linL_rep (i : α) : ∀ a : ℕ, linL q v (List.replicate a i) = a * v i * q i ^ (a - 1) := by
  intro a
  induction a with
  | zero => simp [linL]
  | succ a ih =>
    rw [List.replicate_succ, linL_cons, ih, List.map_replicate, List.prod_replicate]
    cases a with
    | zero => simp
    | succ b =>
      simp only [Nat.add_sub_cancel]
      push_cast
      ring

end Lf5

/-- The first-order part of a monomial `m = [a, b, c]` at `q` in the direction `v`, in the words of `pder`. -/
def mlin (m : Mono) (q v : Fin 3 → ℝ) : ℝ :=
  v 0 * (((nth m 0 0 : ℕ) : ℝ) * monoEval (m.set 0 (nth m 0 0 - 1)) q) +
  v 1 * (((nth m 1 0 : ℕ) : ℝ) * monoEval (m.set 1 (nth m 1 0 - 1)) q) +
  v 2 * (((nth m 2 0 : ℕ) : ℝ) * monoEval (m.set 2 (nth m 2 0 - 1)) q)

/-- **Lf5 (a)**: on the index list `0ᵃ1ᵇ2ᶜ`, `linL` is the first-order part of the monomial. -/
theorem mlin_idx (a b c : ℕ) (q v : Fin 3 → ℝ) : mlin [a, b, c] q v = linL q v (idx3 a b c) := by
  have s0 : ([a, b, c] : Mono).set 0 (a - 1) = [a - 1, b, c] := rfl
  have s1 : ([a, b, c] : Mono).set 1 (b - 1) = [a, b - 1, c] := rfl
  have s2 : ([a, b, c] : Mono).set 2 (c - 1) = [a, b, c - 1] := rfl
  have n0 : nth ([a, b, c] : Mono) 0 0 = a := rfl
  have n1 : nth ([a, b, c] : Mono) 1 0 = b := rfl
  have n2 : nth ([a, b, c] : Mono) 2 0 = c := rfl
  simp only [mlin, n0, n1, n2, s0, s1, s2, monoEval_three]
  simp only [idx3, linL_append, linL_rep, List.map_append, List.prod_append, List.map_replicate,
    List.prod_replicate]
  ring

section Pder

variable {ps : List ℕ}

theorem pEval_pder_cons (i : ℕ) (e : Mono × FE) (p : Poly) (q : Fin 3 → ℝ) :
    pEval ps (pder i (e :: p)) q =
      fval ps e.2 * (((nth e.1 i 0 : ℕ) : ℝ) * monoEval (e.1.set i (nth e.1 i 0 - 1)) q) + pEval ps (pder i p) q := by
  unfold pder
  rw [List.filterMap_cons]
  by_cases h : nth e.1 i 0 = 0
  · simp [h]
  · have hb : (nth e.1 i 0 == 0) = false := by simpa using h
    rw [hb]
    simp only [Bool.false_eq_true, ↓reduceIte, PackLean.Formal.PolySemG.pEval_cons,
      PackLean.Formal.FieldSem.fval_fsmul]
    push_cast
    ring

theorem pEval_pder_nil (i : ℕ) (q : Fin 3 → ℝ) : pEval ps (pder i []) q = 0 := rfl

/-- `lin_q p (v) = Σ_i v_i ∂_i p(q)` with the Bool partial derivative `pder`. -/
def pLin (ps : List ℕ) (p : Poly) (q v : Fin 3 → ℝ) : ℝ :=
  v 0 * pEval ps (pder 0 p) q + v 1 * pEval ps (pder 1 p) q + v 2 * pEval ps (pder 2 p) q

theorem pLin_nil (q v : Fin 3 → ℝ) : pLin ps [] q v = 0 := by simp [pLin, pEval_pder_nil]

theorem pLin_cons (e : Mono × FE) (p : Poly) (q v : Fin 3 → ℝ) :
    pLin ps (e :: p) q v = fval ps e.2 * mlin e.1 q v + pLin ps p q v := by
  simp only [pLin, pEval_pder_cons, mlin]; ring

end Pder

/-! ## Lf6 for monomials and polynomials -/

theorem mono_shift3 {m : Mono} (hm : m.length = 3) {q v : Fin 3 → ℝ} {ε ρ : ℝ} (hq : ∀ k, |q k| ≤ ε)
    (hv : ∀ k, |v k| ≤ ρ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1) (hr0 : 0 ≤ ρ) (hr1 : ρ ≤ 1) :
    |monoEval m (fun k => q k + v k) - monoEval m q - mlin m q v - (monoEval m v - monoEval m 0 - mlin m 0 v)| ≤
      ρ ^ 2 * ε * 2 ^ mdeg m := by
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hm
  rw [monoEval_idx, monoEval_idx, monoEval_idx, monoEval_idx, mlin_idx, mlin_idx, ← idx3_length]
  have h := prod_shift3 q v hq hv he0 he1 hr0 hr1 (idx3 a b c)
  have : ρ ^ 2 * ε * (2 ^ (idx3 a b c).length - 1) ≤ ρ ^ 2 * ε * 2 ^ (idx3 a b c).length := by
    have : 0 ≤ ρ ^ 2 * ε := mul_nonneg (sq_nonneg _) he0
    nlinarith
  exact h.trans this

theorem mono_lin2 {m : Mono} (hm : m.length = 3) {v : Fin 3 → ℝ} {ρ : ℝ}
    (hv : ∀ k, |v k| ≤ ρ) (hr0 : 0 ≤ ρ) (hr1 : ρ ≤ 1) :
    |monoEval m v - monoEval m 0 - mlin m 0 v| ≤ ρ ^ 2 := by
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hm
  rw [monoEval_idx, monoEval_idx, mlin_idx]
  exact prod_lin2 v hv hr0 hr1 _

/-- The terms of degree `< 2` of a list product: `Π w` on a list of length `< 2` is `Π 0 + linL 0 w`, and
`Π 0 + linL 0 w = 0` on a longer list. -/
theorem low2_list {α : Type*} (w : α → ℝ) : ∀ L : List α,
    (if L.length < 2 then (L.map w).prod else 0) = (L.map (fun _ => (0 : ℝ))).prod + linL (fun _ => (0 : ℝ)) w L
  | [] => by simp [linL]
  | [i] => by simp [linL]
  | i :: j :: L => by simp [linL]

theorem mono_low2 {m : Mono} (hm : m.length = 3) (w : Fin 3 → ℝ) :
    (if mdeg m < 2 then monoEval m w else 0) = monoEval m 0 + mlin m 0 w := by
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hm
  rw [monoEval_idx, monoEval_idx, mlin_idx, ← idx3_length]
  exact low2_list w _

section Poly2

variable {ps : List ℕ} {sqb : List (ℤ × ℤ)} {K : ℝ} (hb : BracketG sqb (maskOf ps) K) (hK : 0 < K)
include hb hK

/-- **Lf6 + Lf3 for a polynomial (a)**. -/
theorem pdiff3 {q v : Fin 3 → ℝ} {ε ρ : ℝ} (hq : ∀ k, |q k| ≤ ε) (hv : ∀ k, |v k| ≤ ρ) (he0 : 0 ≤ ε)
    (he1 : ε ≤ 1) (hr0 : 0 ≤ ρ) (hr1 : ρ ≤ 1) :
    ∀ p : Poly, PackLean.Formal.PolySemG.WF ps p →
      K * |pEval ps p (fun k => q k + v k) - pEval ps p q - pLin ps p q v -
          (pEval ps p v - pEval ps p 0 - pLin ps p 0 v)| ≤ ρ ^ 2 * ε * ((n2U sqb p : ℤ) : ℝ) := by
  intro p
  induction p with
  | nil => intro _; simp [n2U, pLin_nil]
  | cons e p ih =>
    intro hp
    rw [PackLean.Formal.PolySemG.WF_cons] at hp
    have ih' := ih hp.2
    simp only [PackLean.Formal.PolySemG.pEval_cons, pLin_cons]
    have hn : ((n2U sqb (e :: p) : ℤ) : ℝ) = 2 ^ mdeg e.1 * ((uB sqb e.2 : ℤ) : ℝ) + ((n2U sqb p : ℤ) : ℝ) := by
      simp [n2U, List.map_cons, List.sum_cons]
    rw [hn]
    have hm := mono_shift3 hp.1.1 hq hv he0 he1 hr0 hr1
    have hu := uB_spec hb hK hp.1.2
    set d := monoEval e.1 (fun k => q k + v k) - monoEval e.1 q - mlin e.1 q v -
      (monoEval e.1 v - monoEval e.1 0 - mlin e.1 0 v)
    set r := pEval ps p (fun k => q k + v k) - pEval ps p q - pLin ps p q v -
      (pEval ps p v - pEval ps p 0 - pLin ps p 0 v)
    have e1 : fval ps e.2 * monoEval e.1 (fun k => q k + v k) + pEval ps p (fun k => q k + v k) -
        (fval ps e.2 * monoEval e.1 q + pEval ps p q) - (fval ps e.2 * mlin e.1 q v + pLin ps p q v) -
        ((fval ps e.2 * monoEval e.1 v + pEval ps p v) - (fval ps e.2 * monoEval e.1 0 + pEval ps p 0) -
          (fval ps e.2 * mlin e.1 0 v + pLin ps p 0 v)) = fval ps e.2 * d + r := by
      simp only [d, r]; ring
    rw [e1]
    have t1 : K * |fval ps e.2 * d| ≤ ((uB sqb e.2 : ℤ) : ℝ) * (ρ ^ 2 * ε * 2 ^ mdeg e.1) := by
      rw [abs_mul, ← mul_assoc]
      exact mul_le_mul hu hm (abs_nonneg _) (uB_nonneg _ _)
    have t := abs_add_le (fval ps e.2 * d) r
    have := mul_le_mul_of_nonneg_left t hK.le
    nlinarith

/-- **Lf6 + Lf3 for a polynomial (c)**. -/
theorem pdiff1b {v : Fin 3 → ℝ} {ρ : ℝ} (hv : ∀ k, |v k| ≤ ρ) (hr0 : 0 ≤ ρ) (hr1 : ρ ≤ 1) :
    ∀ p : Poly, PackLean.Formal.PolySemG.WF ps p →
      K * |pEval ps p v - pEval ps p 0 - pLin ps p 0 v| ≤ ρ ^ 2 * ((n1U sqb p : ℤ) : ℝ) := by
  intro p
  induction p with
  | nil => intro _; simp [n1U, pLin_nil]
  | cons e p ih =>
    intro hp
    rw [PackLean.Formal.PolySemG.WF_cons] at hp
    have ih' := ih hp.2
    simp only [PackLean.Formal.PolySemG.pEval_cons, pLin_cons]
    have hn : ((n1U sqb (e :: p) : ℤ) : ℝ) = ((uB sqb e.2 : ℤ) : ℝ) + ((n1U sqb p : ℤ) : ℝ) := by
      simp [n1U, List.map_cons, List.sum_cons]
    rw [hn]
    have hm := mono_lin2 hp.1.1 hv hr0 hr1
    have hu := uB_spec hb hK hp.1.2
    set d := monoEval e.1 v - monoEval e.1 0 - mlin e.1 0 v
    set r := pEval ps p v - pEval ps p 0 - pLin ps p 0 v
    have e1 : fval ps e.2 * monoEval e.1 v + pEval ps p v - (fval ps e.2 * monoEval e.1 0 + pEval ps p 0) -
        (fval ps e.2 * mlin e.1 0 v + pLin ps p 0 v) = fval ps e.2 * d + r := by
      simp only [d, r]; ring
    rw [e1]
    have t1 : K * |fval ps e.2 * d| ≤ ((uB sqb e.2 : ℤ) : ℝ) * ρ ^ 2 := by
      rw [abs_mul, ← mul_assoc]
      exact mul_le_mul hu hm (abs_nonneg _) (uB_nonneg _ _)
    have t := abs_add_le (fval ps e.2 * d) r
    have := mul_le_mul_of_nonneg_left t hK.le
    nlinarith

/-- **Lf6 + Lf3 (Φ, second order)**: with `ρ² · H = (D·F − sh·G)(v) − (D·F − sh·G)(0) − (D·lin₀F − sh·lin₀G)(v)`,
`|q| ≤ E/D`, `|v| ≤ ρ`, `|D S₀| ≤ Sm`, `|sh − D S₀| ≤ dl`:
`ρ² · (K D⁸ H − T^Φ) ≤ K D⁹ (Φ(q + v; S₀) − Φ(q; S₀) − lin_q Φ(v; S₀))` with the same `T^Φ` as `phi_lf3`. -/
theorem phi_lf3_2 {F G : Poly} (hF : PackLean.Formal.PolySemG.WF ps F) (hG : PackLean.Formal.PolySemG.WF ps G)
    {q v : Fin 3 → ℝ} {D E Sm dl sh S0 ρ H : ℝ} (hD : 0 < D) (hq : ∀ k, |q k| ≤ E / D)
    (hv : ∀ k, |v k| ≤ ρ) (hE0 : 0 ≤ E) (hE1 : E ≤ D) (hr0 : 0 ≤ ρ) (hr1 : ρ ≤ 1)
    (hS : |D * S0| ≤ Sm) (hsh : |sh - D * S0| ≤ dl)
    (hH : ρ ^ 2 * H = (D * pEval ps F v - sh * pEval ps G v) - (D * pEval ps F 0 - sh * pEval ps G 0) -
      (D * pLin ps F 0 v - sh * pLin ps G 0 v)) :
    ρ ^ 2 * (K * D ^ 8 * H - (D ^ 8 * E * (n2U sqb F : ℝ) + D ^ 7 * E * Sm * (n2U sqb G : ℝ) +
        D ^ 8 * dl * (n1U sqb G : ℝ))) ≤
      K * D ^ 9 * ((pEval ps F (fun k => q k + v k) - S0 * pEval ps G (fun k => q k + v k)) -
        (pEval ps F q - S0 * pEval ps G q) - (pLin ps F q v - S0 * pLin ps G q v)) := by
  have he0 : 0 ≤ E / D := div_nonneg hE0 hD.le
  have he1 : E / D ≤ 1 := (div_le_one hD).2 hE1
  have ha := pdiff3 hb hK hq hv he0 he1 hr0 hr1 F hF
  have hb2 := pdiff3 hb hK hq hv he0 he1 hr0 hr1 G hG
  have hc := pdiff1b hb hK hv hr0 hr1 G hG
  set a := pEval ps F (fun k => q k + v k) - pEval ps F q - pLin ps F q v -
    (pEval ps F v - pEval ps F 0 - pLin ps F 0 v) with ha_def
  set b := pEval ps G (fun k => q k + v k) - pEval ps G q - pLin ps G q v -
    (pEval ps G v - pEval ps G 0 - pLin ps G 0 v) with hb_def
  set c := pEval ps G v - pEval ps G 0 - pLin ps G 0 v with hc_def
  set N2F := ((n2U sqb F : ℤ) : ℝ)
  set N2G := ((n2U sqb G : ℤ) : ℝ)
  set N1G := ((n1U sqb G : ℤ) : ℝ)
  set r2 := ρ ^ 2 with hr2
  have hr20 : 0 ≤ r2 := sq_nonneg _
  set dPhi := (pEval ps F (fun k => q k + v k) - S0 * pEval ps G (fun k => q k + v k)) -
    (pEval ps F q - S0 * pEval ps G q) - (pLin ps F q v - S0 * pLin ps G q v) with hdPhi
  have hid : K * (D * dPhi - r2 * H) = D * (K * a) - (D * S0) * (K * b) + (sh - D * S0) * (K * c) := by
    rw [hH, hdPhi, ha_def, hb_def, hc_def]; ring
  have u1 : -(r2 * (E / D) * N2F) ≤ K * a := by
    have := neg_abs_le (K * a); rw [abs_mul, abs_of_pos hK] at this; linarith
  have t1 := mul_le_mul_of_nonneg_left u1 hD.le
  rw [mul_neg] at t1
  have hSm : 0 ≤ Sm := (abs_nonneg _).trans hS
  have t2 : (D * S0) * (K * b) ≤ Sm * (r2 * (E / D) * N2G) := by
    have h1 := le_abs_self ((D * S0) * (K * b))
    rw [abs_mul (D * S0) (K * b), abs_mul K b, abs_of_pos hK] at h1
    have := mul_le_mul hS hb2 (mul_nonneg hK.le (abs_nonneg b)) hSm
    linarith
  have t3 : -(dl * (r2 * N1G)) ≤ (sh - D * S0) * (K * c) := by
    have h1 := neg_abs_le ((sh - D * S0) * (K * c))
    rw [abs_mul, abs_mul, abs_of_pos hK] at h1
    have hdl : 0 ≤ dl := (abs_nonneg _).trans hsh
    have := mul_le_mul hsh hc (mul_nonneg hK.le (abs_nonneg c)) hdl
    linarith
  have main : 0 ≤ K * (D * dPhi - r2 * H) + (D * (r2 * (E / D) * N2F) + Sm * (r2 * (E / D) * N2G) +
      dl * (r2 * N1G)) := by
    rw [hid]; linarith
  have hDne : D ≠ 0 := hD.ne'
  have e : K * D ^ 9 * dPhi - r2 * (K * D ^ 8 * H - (D ^ 8 * E * N2F + D ^ 7 * E * Sm * N2G + D ^ 8 * dl * N1G)) =
      D ^ 8 * (K * (D * dPhi - r2 * H) + (D * (r2 * (E / D) * N2F) + Sm * (r2 * (E / D) * N2G) +
        dl * (r2 * N1G))) := by
    field_simp; ring
  have : 0 ≤ K * D ^ 9 * dPhi - r2 * (K * D ^ 8 * H - (D ^ 8 * E * N2F + D ^ 7 * E * Sm * N2G +
      D ^ 8 * dl * N1G)) := by
    rw [e]; positivity
  linarith

end Poly2

/-- **Lf5 (b′)**: the terms of degree `< 2` are `p(0) + lin₀ p`. -/
theorem low2_sum {ps : List ℕ} (w : Fin 3 → ℝ) :
    ∀ p : Poly, PackLean.Formal.PolySemG.WF ps p →
      ((p.filter (fun e => e.1.foldl (· + ·) 0 < 2)).map (fun e => fval ps e.2 * monoEval e.1 w)).sum =
        pEval ps p 0 + pLin ps p 0 w := by
  intro p
  induction p with
  | nil => intro _; simp [pLin_nil]
  | cons e p ih =>
    intro hp
    rw [PackLean.Formal.PolySemG.WF_cons] at hp
    have hl := mono_low2 hp.1.1 w
    have hmd : mdeg e.1 = e.1.foldl (· + ·) 0 := rfl
    rw [PackLean.Formal.PolySemG.pEval_cons, pLin_cons, List.filter_cons]
    by_cases h : e.1.foldl (· + ·) 0 < 2
    · have h' : mdeg e.1 < 2 := by rw [hmd]; exact h
      rw [ite_cond_eq_true _ _ (eq_true h')] at hl
      simp only [h, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, ih hp.2]
      rw [hl]; ring
    · have h' : ¬ mdeg e.1 < 2 := by rw [hmd]; exact h
      rw [ite_cond_eq_false _ _ (eq_false h')] at hl
      simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, ih hp.2]
      have : fval ps e.2 * monoEval e.1 0 + fval ps e.2 * mlin e.1 0 w = 0 := by
        rw [← mul_add, ← hl, mul_zero]
      linarith

/-- **Lf5 (b′)**: `ρ² · faceSub i sg 2 p (y) = p(v) − p(0) − lin₀ p (v)` with `v = lift i sg y`. -/
theorem faceSub2_val {ps : List ℕ} (i : ℕ) (hi : i < 3) (sg : ℤ) (y : Fin 3 → ℝ) {p : Poly}
    (hp : PackLean.Formal.PolySemG.WF ps p) :
    PackLean.Formal.PolySemG.WF ps (faceSub i sg 2 p) ∧
      y 0 ^ 2 * pEval ps (faceSub i sg 2 p) y =
        pEval ps p (lift i sg y) - pEval ps p 0 - pLin ps p 0 (lift i sg y) := by
  obtain ⟨h1, h2⟩ := PackLean.Formal.PolySemG.faceSub_spec i hi sg 2 y p hp
  refine ⟨h1, ?_⟩
  rw [h2, low2_sum _ p hp]
  ring

/-! ## The tree of one face with axis splits -/

theorem lsplitAx_cover (ax : ℕ) (b : LBox) (z : Fin 3 → ℝ) (h : InL b z) :
    InL (lsplitAx ax b).1 z ∨ InL (lsplitAx ax b).2 z := by
  unfold lsplitAx
  simp only
  generalize (nth b.lo ax 0 + nth b.hi ax 0) / 2 = mid
  rcases le_total (z ⟨ax % 3, Nat.mod_lt _ (by norm_num)⟩) (mid : ℝ) with hz | hz
  · left
    intro k
    refine ⟨(h k).1, ?_⟩
    unfold nth
    rcases PackLean.Formal.LocalG.getD_set b.hi ax k.val mid 0 with e | ⟨e1, e2⟩
    · rw [e]; exact (h k).2
    · rw [e2]
      have : k = ⟨ax % 3, Nat.mod_lt _ (by norm_num)⟩ := by
        ext; simp only; rw [← e1, Nat.mod_eq_of_lt k.isLt]
      rw [this]; exact hz
  · right
    intro k
    refine ⟨?_, (h k).2⟩
    unfold nth
    rcases PackLean.Formal.LocalG.getD_set b.lo ax k.val mid 0 with e | ⟨e1, e2⟩
    · rw [e]; exact (h k).1
    · rw [e2]
      have : k = ⟨ax % 3, Nat.mod_lt _ (by norm_num)⟩ := by
        ext; simp only; rw [← e1, Nat.mod_eq_of_lt k.isLt]
      rw [this]; exact hz

/-- What a leaf of `sstep2` certifies: a first-order leaf, or a second-order leaf with the weights of a W group. -/
def SGood2 (P : Prob) (X : SC) (ez : List Bool) (cf : List Item) (cw : List Poly) (Wl : List (List (Nat × Nat)))
    (b : LBox) : Prop :=
  boxWfS b = true ∧
    ((∃ ws, leafOkS P X ez cf b ws = true) ∨ ∃ j < Wl.length, leafOkW P X ez cf cw b (nth Wl j []) = true)

theorem sstep2_ok_false (P : Prob) (X : SC) (ez : List Bool) (cf : List Item) (cw : List Poly)
    (Wl : List (List (Nat × Nat))) (s : SState) (t : STok2) (h : s.ok = false) :
    (sstep2 P X ez cf cw Wl s t).ok = false := by
  rcases hst : s.stack with _ | ⟨b, rest⟩ <;> cases t <;> simp [sstep2, hst, h]

theorem sfoldl2_ok_false (P : Prob) (X : SC) (ez : List Bool) (cf : List Item) (cw : List Poly)
    (Wl : List (List (Nat × Nat))) :
    ∀ (toks : List STok2) (s : SState), s.ok = false → (toks.foldl (sstep2 P X ez cf cw Wl) s).ok = false := by
  intro toks
  induction toks with
  | nil => intro s h; simpa using h
  | cons t toks ih => intro s h; exact ih _ (sstep2_ok_false P X ez cf cw Wl s t h)

theorem srun2_cover (P : Prob) (X : SC) (ez : List Bool) (cf : List Item) (cw : List Poly)
    (Wl : List (List (Nat × Nat))) :
    ∀ (toks : List STok2) (s : SState), (toks.foldl (sstep2 P X ez cf cw Wl) s).ok = true →
      (toks.foldl (sstep2 P X ez cf cw Wl) s).stack = [] →
      ∀ z, (∃ B ∈ s.stack, InL B z) → ∃ B, SGood2 P X ez cf cw Wl B ∧ InL B z := by
  intro toks
  induction toks with
  | nil =>
    intro s _ hst z ⟨B, hB, _⟩
    simp only [List.foldl_nil] at hst
    rw [hst] at hB; simp at hB
  | cons t toks ih =>
    intro s hok hst z ⟨B, hB, hz⟩
    rw [List.foldl_cons] at hok hst
    have hok' : (sstep2 P X ez cf cw Wl s t).ok = true := by
      by_contra hc
      rw [Bool.not_eq_true] at hc
      rw [sfoldl2_ok_false P X ez cf cw Wl toks _ hc] at hok
      exact Bool.false_ne_true hok
    rcases hs : s.stack with _ | ⟨b, rest⟩
    · rw [hs] at hB; simp at hB
    · rw [hs] at hB
      rcases List.mem_cons.1 hB with rfl | hBr
      · cases t with
        | split ax =>
          have hs' : (sstep2 P X ez cf cw Wl s (.split ax)).stack =
              (lsplitAx ax B).1 :: (lsplitAx ax B).2 :: rest := by
            simp [sstep2, hs]
          refine ih _ hok hst z ?_
          rw [hs']
          rcases lsplitAx_cover ax B z hz with h | h
          · exact ⟨_, by simp, h⟩
          · exact ⟨_, by simp, h⟩
        | leaf ws =>
          simp only [sstep2, hs, Bool.and_eq_true] at hok'
          obtain ⟨⟨_, hw⟩, hl⟩ := hok'
          exact ⟨B, ⟨hw, Or.inl ⟨ws, hl⟩⟩, hz⟩
        | leafW j =>
          simp only [sstep2, hs, Bool.and_eq_true, decide_eq_true_eq] at hok'
          obtain ⟨⟨⟨_, hj⟩, hw⟩, hl⟩ := hok'
          exact ⟨B, ⟨hw, Or.inr ⟨j, hj, hl⟩⟩, hz⟩
      · have hsub : ∀ C ∈ rest, C ∈ (sstep2 P X ez cf cw Wl s t).stack := by
          intro C hC; cases t <;> simp [sstep2, hs, hC]
        exact ih _ hok hst z ⟨B, hsub B hBr, hz⟩

/-! ## The head -/

theorem nearRunS2_unpack {P : Prob} {X : SC} {cands : List Cand} {ez : List Bool} {Wl : List (List (Nat × Nat))}
    {faces : List (List STok2)} (h : nearRunS2 P X cands ez Wl faces = true) :
    0 < X.D ∧ 0 < X.r1 ∧ X.r1 ≤ X.D ∧ epsN X ≤ X.D ∧ qboxOkS X = true ∧ (∀ c ∈ cands, candOk P c = true) ∧
      faces.length = 6 ∧ ∀ x ∈ List.zip faceList faces,
        faceOkS2 P X ez (cfS P X cands x.1.1 x.1.2) (cfS2 P X cands x.1.1 x.1.2) Wl x.2 = true := by
  simp only [nearRunS2, headS2, headS, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hD, hr⟩, hr1⟩, he⟩, hq⟩, hc⟩, _⟩, hf⟩, hall⟩ := h
  exact ⟨hD, hr, hr1, he, hq, hc, hf, hall⟩

/-! ## The near region -/

open PackLean.Formal PackLean.Formal.FieldSem PackLean.Formal.PolyLP PackLean.Formal.FarAccept
  PackLean.Formal.LocalG PackLean.Formal.LocalW
open PackLean.A12.NearX (F0P GP AP cd0 cand_vals eX NX GV_facts sum_map_pos)

/-- `Σ_k c_k (u_k + w_k) − …`: sums over a weight list. -/
theorem sum_split3 {ι : Type*} (l : List ι) (c a b d : ι → ℝ) :
    (l.map (fun i => c i * (a i + b i + d i))).sum =
      (l.map (fun i => c i * a i)).sum + (l.map (fun i => c i * b i)).sum + (l.map (fun i => c i * d i)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sum_lin3 {ι : Type*} (l : List ι) (c : ι → ℝ) (f g h : ι → ℝ) (v0 v1 v2 : ℝ) :
    (l.map (fun i => c i * (v0 * f i + v1 * g i + v2 * h i))).sum =
      v0 * (l.map (fun i => c i * f i)).sum + v1 * (l.map (fun i => c i * g i)).sum +
        v2 * (l.map (fun i => c i * h i)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem sum_map_sub' {ι : Type*} (l : List ι) (f g : ι → ℝ) :
    (l.map (fun i => f i - g i)).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

set_option maxHeartbeats 4000000 in
/-- **The near region with second-order leaves (A12f stage 4).**  The hypotheses and the conclusion of
`nearS_main`, with `nearRunS2` for `nearRunS`, plus gradZero `hgz` for the W groups `Wl` (same `p*`, `S₀`). -/
theorem nearS2_main {P : Prob} {Kb : ℝ} (hb : BracketG P.sqb (maskOf P.ps) Kb) (hKb : 0 < Kb)
    (hwf : WF P) (hd : Dens P) (hrden : 0 < P.rden)
    {X : SC} {cands : List Cand} {ez : List Bool} {Wl : List (List (Nat × Nat))} {faces : List (List STok2)}
    (hrun : nearRunS2 P X cands ez Wl faces = true)
    (hcw : ∀ c ∈ cands, ∀ v ∈ c.minv, LenV P.ps v)
    {pst : Fin 3 → ℝ} {S0 : ℝ}
    (hq : ∀ k : Fin 3, ((nth X.qlo k 0 : ℤ) : ℝ) ≤ X.D * pst k ∧ X.D * pst k ≤ ((nth X.qhi k 0 : ℤ) : ℝ))
    (hs : ((nth X.qlo 3 0 : ℤ) : ℝ) ≤ X.D * S0 ∧ X.D * S0 ≤ ((nth X.qhi 3 0 : ℤ) : ℝ))
    (hez : ∀ k < cands.length, nth ez k false = true →
      pEval P.ps (F0P P (nth cands k cd0)) pst - S0 * pEval P.ps (GP P (nth cands k cd0)) pst = 0)
    (hgz : ∀ j < Wl.length, ∀ i < 3, ((nth Wl j []).map (fun x : ℕ × ℕ => (x.2 : ℝ) *
      (pEval P.ps (pder i (F0P P (nth cands x.1 cd0))) pst -
        S0 * pEval P.ps (pder i (GP P (nth cands x.1 cd0))) pst))).sum = 0)
    (hcov : ∀ i, |pst i| + (P.r0 : ℝ) / P.rden ≤ (X.r1 : ℝ) / X.D)
    {R : M3} {u : Fin 3 → ℝ} (hc : Charts.ChartPt R P.rden 0 u) (hu : ∀ i, |u i| ≤ P.r0)
    {t : E3} {S : ℝ}
    (hLP : polyLP (Vv P) P.verts.length (NCv P) P.normals.length (N0v P) (D0r P) R t S) :
    S0 ≤ S := by
  obtain ⟨hD, _, hr1D, heD, hqb, hcand, hlen, hruns⟩ := nearRunS2_unpack hrun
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
  simp only [faceOkS2, Bool.and_eq_true] at hface
  obtain ⟨hok, hst⟩ := hface
  set z : Fin 3 → ℝ := fun k => (X.D : ℝ) * y k with hz
  have hroot : InL (rootS X) z := by
    have hy0'' : (X.D : ℝ) * y 0 ≤ X.r1 := by rw [le_div_iff₀ hDr] at hy0'; linarith
    have a1 := abs_le.1 hy1
    have a2 := abs_le.1 hy2
    intro k
    fin_cases k <;> simp [rootS, nth, z] <;> constructor <;> nlinarith
  obtain ⟨B, ⟨hbw, hleafc⟩, hzB⟩ := srun2_cover P X ez (cfS P X cands i sg) (cfS2 P X cands i sg) Wl toks _ hok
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
  -- the leaf: the A-side and the `Φ` side, first or second order
  set cf := cfS P X cands i sg with hcf
  set cw := cfS2 P X cands i sg with hcw'
  have hcflen : cf.length = cands.length := by simp [hcf, cfS]
  have hcfn : ∀ k < cands.length, nth cf k item0 = itemOf P X i sg (nth cands k cd0) := by
    intro k hk; rw [hcf, cfS, LocalQMain.nth_map_of_lt _ hk _ cd0]
  have hcwn : ∀ k < cands.length, nth cw k [] = H2Of P X i sg (nth cands k cd0) := by
    intro k hk; rw [hcw', cfS2, LocalQMain.nth_map_of_lt _ hk _ cd0]
  obtain ⟨ws, hA4, hphic⟩ : ∃ ws, leafOkA P X ez cf B ws = true ∧
      (lbGe P X (wsumS ws cf) B (wthr ws cf) = true ∨
        ((∃ j < Wl.length, ws = nth Wl j []) ∧ lbGe P X (wsum2 ws cw) B (wthr ws cf) = true)) := by
    rcases hleafc with ⟨ws, hl⟩ | ⟨j, hj, hl⟩
    · rw [leafOkS_eq, Bool.and_eq_true] at hl
      exact ⟨ws, hl.1, Or.inl hl.2⟩
    · unfold leafOkW at hl
      simp only [Bool.and_eq_true] at hl
      exact ⟨_, hl.1.1, Or.inr ⟨⟨j, hj, rfl⟩, hl.2⟩⟩
  unfold leafOkA at hA4
  simp only [Bool.and_eq_true] at hA4
  obtain ⟨⟨⟨_, hidx⟩, hA⟩, hany⟩ := hA4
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
  -- the thresholds
  have hwthr : ((wthr ws cf : ℤ) : ℝ) = (ws.map (fun q => (q.2 : ℝ) * ((nth cf q.1 item0).tP : ℝ))).sum := by
    unfold wthr
    rw [Int.cast_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro q _
    simp
  have h9 : 0 < Kb * (X.D : ℝ) ^ 9 := by positivity
  -- `Σ w_k (F⁰_k − S₀ G_k) ≥ 0`
  have hFsum : 0 ≤ (ws.map (fun q => (q.2 : ℝ) *
      (F0V P (nth cands q.1 cd0) (eX P x) (NX P x) - S0 * GV P (nth cands q.1 cd0) (eX P x) (NX P x)))).sum := by
    rcases hphic with hphi | ⟨⟨j, hj, hwsj⟩, hphi⟩
    · -- first order: as `nearS_main`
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
      have hHw : ∀ p ∈ ws.map (fun (q : ℕ × ℕ) => psmulZ (q.2 : ℤ) (nth cf q.1 item0).H),
          PackLean.Formal.PolySemG.WF P.ps p := by
        intro p hp
        obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hp
        rw [hcfn _ (hidx' q hq').1]
        simp only [itemOf]
        exact PackLean.Formal.PolySemG.psmulZ_WF _ (hHc _ (hmq q hq')).1
      have hwsum : pEval P.ps (wsumS ws cf) y =
          (ws.map (fun q => (q.2 : ℝ) * pEval P.ps (nth cf q.1 item0).H y)).sum := by
        unfold wsumS
        rw [PackLean.Formal.PolySemG.pEval_psum _ hHw, List.map_map]
        congr 1
        apply List.map_congr_left
        intro q _
        simp [PackLean.Formal.PolySemG.pEval_psmulZ]
      have hwf' : PackLean.Formal.PolySemG.WF P.ps (wsumS ws cf) := PackLean.Formal.PolySemG.psum_WF hHw
      have hlb := lbGe_spec hb hD hwf' hbw hphi hzB
      rw [hwsum, hwthr] at hlb
      have hsum := List.sum_le_sum hPq
      rw [sum_lin ws (fun q => (q.2 : ℝ)) (fun q => pEval P.ps (nth cf q.1 item0).H y)
          (fun q => ((nth cf q.1 item0).tP : ℝ)) (y 0) (Kb * (X.D : ℝ) ^ 8),
        sum_scale ws (fun q => (q.2 : ℝ)) (fun q => F0V P (nth cands q.1 cd0) (eX P x) (NX P x) -
          S0 * GV P (nth cands q.1 cd0) (eX P x) (NX P x)) (Kb * (X.D : ℝ) ^ 9)] at hsum
      have h0 : 0 ≤ y 0 * (Kb * (X.D : ℝ) ^ 8 *
          (ws.map (fun q => (q.2 : ℝ) * pEval P.ps (nth cf q.1 item0).H y)).sum -
          (ws.map (fun q => (q.2 : ℝ) * ((nth cf q.1 item0).tP : ℝ))).sum) := by
        apply mul_nonneg hy0
        have : Kb * ((X.D : ℝ) ^ 8 * (ws.map (fun q => (q.2 : ℝ) * pEval P.ps (nth cf q.1 item0).H y)).sum) =
            Kb * (X.D : ℝ) ^ 8 * (ws.map (fun q => (q.2 : ℝ) * pEval P.ps (nth cf q.1 item0).H y)).sum := by ring
        linarith
      exact (mul_nonneg_iff_of_pos_left h9).1 (h0.trans hsum)
    · -- second order: Lf6 with the W group, gradZero and eZero
      have hH2 : ∀ (c : Cand) (hm : ∀ v ∈ c.minv, LenV P.ps v),
          PackLean.Formal.PolySemG.WF P.ps (H2Of P X i sg c) ∧
          y 0 ^ 2 * pEval P.ps (H2Of P X i sg c) y =
            ((X.D : ℝ) * pEval P.ps (F0P P c) v - ((shatN X : ℤ) : ℝ) * pEval P.ps (GP P c) v) -
            ((X.D : ℝ) * pEval P.ps (F0P P c) 0 - ((shatN X : ℤ) : ℝ) * pEval P.ps (GP P c) 0) -
            ((X.D : ℝ) * pLin P.ps (F0P P c) 0 v - ((shatN X : ℤ) : ℝ) * pLin P.ps (GP P c) 0 v) := by
        intro c hm
        obtain ⟨⟨fw, _⟩, ⟨gw, _⟩, _, _⟩ := cand_vals hwf hd hm x
        obtain ⟨w1, v1⟩ := faceSub2_val (ps := P.ps) i hi sg y fw
        obtain ⟨w2, v2⟩ := faceSub2_val (ps := P.ps) i hi sg y gw
        have s1 := PackLean.Formal.PolySemG.psmulZ_WF X.D w1
        have s2 := PackLean.Formal.PolySemG.psmulZ_WF (-(shatN X)) w2
        refine ⟨PackLean.Formal.PolySemG.padd_WF s1 s2, ?_⟩
        simp only [H2Of, F0S_eq, GS_eq]
        rw [PackLean.Formal.PolySemG.pEval_padd _ s1 s2, PackLean.Formal.PolySemG.pEval_psmulZ,
          PackLean.Formal.PolySemG.pEval_psmulZ]
        have e1 : y 0 ^ 2 * (((X.D : ℤ) : ℝ) * pEval P.ps (faceSub i sg 2 (F0P P c)) y +
            ((-(shatN X) : ℤ) : ℝ) * pEval P.ps (faceSub i sg 2 (GP P c)) y) =
            (X.D : ℝ) * (y 0 ^ 2 * pEval P.ps (faceSub i sg 2 (F0P P c)) y) -
              ((shatN X : ℤ) : ℝ) * (y 0 ^ 2 * pEval P.ps (faceSub i sg 2 (GP P c)) y) := by
          push_cast; ring
        rw [e1, v1, v2, hlift]
        ring
      have hPq : ∀ q ∈ ws,
          (q.2 : ℝ) * (y 0 ^ 2 * (Kb * (X.D : ℝ) ^ 8 * pEval P.ps (nth cw q.1 []) y - ((nth cf q.1 item0).tP : ℝ))) ≤
            (q.2 : ℝ) * (Kb * (X.D : ℝ) ^ 9 * ((F0V P (nth cands q.1 cd0) (eX P x) (NX P x) -
              S0 * GV P (nth cands q.1 cd0) (eX P x) (NX P x)) -
              (pLin P.ps (F0P P (nth cands q.1 cd0)) pst v - S0 * pLin P.ps (GP P (nth cands q.1 cd0)) pst v))) := by
        intro q hq'
        have hk := (hidx' q hq').1
        rw [hcfn _ hk, hcwn _ hk]
        simp only [itemOf]
        rw [thrPhi_cast, F0S_eq, GS_eq]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        obtain ⟨⟨fw, fv⟩, ⟨gw, gv⟩, _, _⟩ := cand_vals hwf hd (hmq q hq') x
        have := phi_lf3_2 hb hKb fw gw hDr hpst hvρ hE0 hE1 hy0 hr1 hS hsh (hH2 _ (hmq q hq')).2
        rw [← hxv, fv, gv, hez _ hk (hidx' q hq').2.2, sub_zero] at this
        exact this
      have hHw : ∀ p ∈ ws.map (fun (q : ℕ × ℕ) => psmulZ (q.2 : ℤ) (nth cw q.1 [])),
          PackLean.Formal.PolySemG.WF P.ps p := by
        intro p hp
        obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hp
        rw [hcwn _ (hidx' q hq').1]
        exact PackLean.Formal.PolySemG.psmulZ_WF _ (hH2 _ (hmq q hq')).1
      have hwsum : pEval P.ps (wsum2 ws cw) y = (ws.map (fun q => (q.2 : ℝ) * pEval P.ps (nth cw q.1 []) y)).sum := by
        unfold wsum2
        rw [PackLean.Formal.PolySemG.pEval_psum _ hHw, List.map_map]
        congr 1
        apply List.map_congr_left
        intro q _
        simp [PackLean.Formal.PolySemG.pEval_psmulZ]
      have hwf' : PackLean.Formal.PolySemG.WF P.ps (wsum2 ws cw) := PackLean.Formal.PolySemG.psum_WF hHw
      have hlb := lbGe_spec hb hD hwf' hbw hphi hzB
      rw [hwsum, hwthr] at hlb
      have hsum := List.sum_le_sum hPq
      rw [sum_lin ws (fun q => (q.2 : ℝ)) (fun q => pEval P.ps (nth cw q.1 []) y)
          (fun q => ((nth cf q.1 item0).tP : ℝ)) (y 0 ^ 2) (Kb * (X.D : ℝ) ^ 8),
        sum_scale ws (fun q => (q.2 : ℝ)) (fun q => (F0V P (nth cands q.1 cd0) (eX P x) (NX P x) -
          S0 * GV P (nth cands q.1 cd0) (eX P x) (NX P x)) -
          (pLin P.ps (F0P P (nth cands q.1 cd0)) pst v - S0 * pLin P.ps (GP P (nth cands q.1 cd0)) pst v))
          (Kb * (X.D : ℝ) ^ 9)] at hsum
      have h0 : 0 ≤ y 0 ^ 2 * (Kb * (X.D : ℝ) ^ 8 *
          (ws.map (fun q => (q.2 : ℝ) * pEval P.ps (nth cw q.1 []) y)).sum -
          (ws.map (fun q => (q.2 : ℝ) * ((nth cf q.1 item0).tP : ℝ))).sum) := by
        apply mul_nonneg (sq_nonneg _)
        have : Kb * ((X.D : ℝ) ^ 8 * (ws.map (fun q => (q.2 : ℝ) * pEval P.ps (nth cw q.1 []) y)).sum) =
            Kb * (X.D : ℝ) ^ 8 * (ws.map (fun q => (q.2 : ℝ) * pEval P.ps (nth cw q.1 []) y)).sum := by ring
        linarith
      have h2 := (mul_nonneg_iff_of_pos_left h9).1 (h0.trans hsum)
      -- the first-order part vanishes: gradZero
      have hlin0 : (ws.map (fun q : ℕ × ℕ => (q.2 : ℝ) *
          (pLin P.ps (F0P P (nth cands q.1 cd0)) pst v - S0 * pLin P.ps (GP P (nth cands q.1 cd0)) pst v))).sum = 0 := by
        have e : ∀ q : ℕ × ℕ, (q.2 : ℝ) *
            (pLin P.ps (F0P P (nth cands q.1 cd0)) pst v - S0 * pLin P.ps (GP P (nth cands q.1 cd0)) pst v) =
            (q.2 : ℝ) * (v 0 * (pEval P.ps (pder 0 (F0P P (nth cands q.1 cd0))) pst -
                S0 * pEval P.ps (pder 0 (GP P (nth cands q.1 cd0))) pst) +
              v 1 * (pEval P.ps (pder 1 (F0P P (nth cands q.1 cd0))) pst -
                S0 * pEval P.ps (pder 1 (GP P (nth cands q.1 cd0))) pst) +
              v 2 * (pEval P.ps (pder 2 (F0P P (nth cands q.1 cd0))) pst -
                S0 * pEval P.ps (pder 2 (GP P (nth cands q.1 cd0))) pst)) := by
          intro q; simp only [pLin]; ring
        simp only [e]
        rw [sum_lin3, hwsj, hgz j hj 0 (by norm_num), hgz j hj 1 (by norm_num), hgz j hj 2 (by norm_num)]
        ring
      have esplit : (ws.map (fun q : ℕ × ℕ => (q.2 : ℝ) * ((F0V P (nth cands q.1 cd0) (eX P x) (NX P x) -
          S0 * GV P (nth cands q.1 cd0) (eX P x) (NX P x)) -
          (pLin P.ps (F0P P (nth cands q.1 cd0)) pst v - S0 * pLin P.ps (GP P (nth cands q.1 cd0)) pst v)))).sum =
          (ws.map (fun q : ℕ × ℕ => (q.2 : ℝ) * (F0V P (nth cands q.1 cd0) (eX P x) (NX P x) -
            S0 * GV P (nth cands q.1 cd0) (eX P x) (NX P x)))).sum -
          (ws.map (fun q : ℕ × ℕ => (q.2 : ℝ) *
            (pLin P.ps (F0P P (nth cands q.1 cd0)) pst v - S0 * pLin P.ps (GP P (nth cands q.1 cd0)) pst v))).sum := by
        rw [← sum_map_sub']
        congr 1
        apply List.map_congr_left
        intro q _
        ring
      rw [esplit, hlin0, sub_zero] at h2
      exact h2
  -- weak duality with the weights
  exact LocalW.wdual_list' ws (fun q => (q.2 : ℝ))
    (fun q => F0V P (nth cands q.1 cd0) (eX P x) (NX P x) - S0 * GV P (nth cands q.1 cd0) (eX P x) (NX P x))
    (fun q => GV P (nth cands q.1 cd0) (eX P x) (NX P x)) (fun q _ => by positivity)
    (fun q hq' => cand_le_at hwf hd (hcand _ (hcm q hq')) (hmq q hq') hN0 he hLP (hAnn q hq') S0)
    hFsum hGpos

end

#assert_std_axioms PackLean.A12.NearS.nearS2_main

end PackLean.A12.NearS
