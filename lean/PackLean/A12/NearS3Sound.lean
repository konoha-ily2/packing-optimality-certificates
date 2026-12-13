import PackLean.A12.NearS3
import PackLean.A12.NearS2Sound

/-!
# A12g: soundness of the near region with second-order leaves and real weights (`nearS3_main`)

Written by hand (Claude, Opus 5.5); no third-party review.  Design: `plan/A12f_design.md` §15.4.4 (Lf5 (c)),
§17 (Lf6 (d), reviewed), §20 (this file).  `NearS2Sound.lean` is not changed.

* **Lf6 (d)** (`prod_shiftD`; `mono_shiftD`, `pdiffD`, `phi_d2`): `|Π(q+v) − Πq − linL q v| ≤ ρ² (2ⁿ − 1)`
  (`|q_s| ≤ ε ≤ 1`, `|v_s| ≤ ρ ≤ 1`, any list), by `d′ = q_i d + v_i (Π(q+v) − Πq)` and
  `|Π(q+v) − Πq| ≤ ρ (2ⁿ − 1)` (`prod_shift1`).  For `Φ = F − S₀ G`:
  `Kb D⁹ |Φ(q+v) − Φ(q) − lin_q Φ(v)| ≤ ρ² · (D⁹ N₂U(F) + D⁸ Sm N₂U(G))` (= `ρ² · thr2Phi`).
* **Lf5 (c)** (`approx_w`, `sum_approx`, **`nearS3_main`**): a second-order leaf of the W group `j` is checked by
  the Bool with natural numbers `c̄_k` and the threshold `Σ c̄_k T^Φ_k + η Σ_k T2_k`; weak duality uses real
  weights `wR j k > 0` with `|wR j k − c̄_k| ≤ η` and gradZero `Σ_k wR j k (∂_i F⁰_k(p*) − S₀ ∂_i G_k(p*)) = 0`.
  The first-order part vanishes exactly (gradZero with the real weights), the second-order part of
  `Σ (wR − c̄) Φ_k` is at most `η ρ² Σ T2_k / (Kb D⁹)` (Lf6 (d)).
  First-order leaves keep their natural-number weights (weak duality holds for any positive weights).
  With `η = 0` and `wR j k = c̄_k` this is `nearS2_main`.
-/

namespace PackLean.A12.NearS

open PackLean.D28 (FE Mono Poly padd psmulZ nth fzero fone loHi fsmul)
open PackLean.D16 (Prob Cand LBox faceList candPolys rotPoly candOk faceSub shiftLb3)
open PackLean.Formal.PolySemG (BracketG maskOf pEval lift)
open PackLean.Formal.LocalG (InL)
open PackLean.Formal.PolySem (monoEval monoEval_three)
open PackLean.Formal.FieldSem (fval Len)

noncomputable section

/-! ## Lf6 (d): the second-order remainder of a product at `q` -/

section Lf6d

variable {α : Type*} (q v : α → ℝ) {ε ρ : ℝ}

/-- `|Π(q+v) − Πq| ≤ ρ (2ⁿ − 1)`. -/
theorem prod_shift1 (hq : ∀ k, |q k| ≤ ε) (hv : ∀ k, |v k| ≤ ρ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1)
    (hr0 : 0 ≤ ρ) (hr1 : ρ ≤ 1) : ∀ L : List α,
    |(L.map (fun k => q k + v k)).prod - (L.map q).prod| ≤ ρ * (2 ^ L.length - 1) := by
  intro L
  induction L with
  | nil => simp
  | cons i L ih =>
    have hP := (prod_shiftA q v hq (fun k => (hv k).trans hr1) he0 he1 L).2
    set P := (L.map (fun k => q k + v k)).prod
    set Q := (L.map q).prod
    have e : ((i :: L).map (fun k => q k + v k)).prod - ((i :: L).map q).prod = q i * (P - Q) + v i * P := by
      simp only [List.map_cons, List.prod_cons, P, Q]; ring
    rw [e]
    have hn : (1 : ℝ) ≤ 2 ^ L.length := one_le_pow₀ (by norm_num)
    set B := ρ * (2 ^ L.length - 1) with hBdef
    have hB0 : 0 ≤ B := mul_nonneg hr0 (by linarith)
    have t1 : |q i * (P - Q)| ≤ ε * B := by
      rw [abs_mul]; exact mul_le_mul (hq i) ih (abs_nonneg _) he0
    have t2 : |v i * P| ≤ ρ * 2 ^ L.length := by
      rw [abs_mul]; exact mul_le_mul (hv i) hP (abs_nonneg _) hr0
    have t3 : ε * B ≤ B := mul_le_of_le_one_left hB0 he1
    have t := abs_add_le (q i * (P - Q)) (v i * P)
    have hp : (2 : ℝ) ^ (i :: L).length = 2 * 2 ^ L.length := by
      simp only [List.length_cons]; ring
    rw [hp]
    have e3 : ρ * (2 * 2 ^ L.length - 1) = B + ρ * 2 ^ L.length := by rw [hBdef]; ring
    rw [e3]
    linarith

/-- **Lf6 (d)**: `|Π(q+v) − Πq − linL q v| ≤ ρ² (2ⁿ − 1)`. -/
theorem prod_shiftD (hq : ∀ k, |q k| ≤ ε) (hv : ∀ k, |v k| ≤ ρ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1)
    (hr0 : 0 ≤ ρ) (hr1 : ρ ≤ 1) : ∀ L : List α,
    |(L.map (fun k => q k + v k)).prod - (L.map q).prod - linL q v L| ≤ ρ ^ 2 * (2 ^ L.length - 1) := by
  intro L
  induction L with
  | nil => simp [linL]
  | cons i L ih =>
    have hA := prod_shift1 q v hq hv he0 he1 hr0 hr1 L
    set P := (L.map (fun k => q k + v k)).prod
    set Q := (L.map q).prod
    set l := linL q v L
    have e : ((i :: L).map (fun k => q k + v k)).prod - ((i :: L).map q).prod - linL q v (i :: L) =
        q i * (P - Q - l) + v i * (P - Q) := by
      simp only [List.map_cons, List.prod_cons, linL_cons, P, Q, l]; ring
    rw [e]
    have hn : (1 : ℝ) ≤ 2 ^ L.length := one_le_pow₀ (by norm_num)
    set B := ρ ^ 2 * (2 ^ L.length - 1) with hBdef
    have hB0 : 0 ≤ B := mul_nonneg (sq_nonneg _) (by linarith)
    have t1 : |q i * (P - Q - l)| ≤ ε * B := by
      rw [abs_mul]; exact mul_le_mul (hq i) ih (abs_nonneg _) he0
    have t2 : |v i * (P - Q)| ≤ ρ * (ρ * (2 ^ L.length - 1)) := by
      rw [abs_mul]; exact mul_le_mul (hv i) hA (abs_nonneg _) hr0
    have t3 : ε * B ≤ B := mul_le_of_le_one_left hB0 he1
    have t := abs_add_le (q i * (P - Q - l)) (v i * (P - Q))
    have hp : (2 : ℝ) ^ (i :: L).length = 2 * 2 ^ L.length := by
      simp only [List.length_cons]; ring
    rw [hp]
    have e2 : ρ * (ρ * (2 ^ L.length - 1)) = B := by rw [hBdef]; ring
    have e3 : ρ ^ 2 * (2 * 2 ^ L.length - 1) = B + B + ρ ^ 2 := by rw [hBdef]; ring
    rw [e3]
    have := sq_nonneg ρ
    linarith

end Lf6d

theorem mono_shiftD {m : Mono} (hm : m.length = 3) {q v : Fin 3 → ℝ} {ε ρ : ℝ} (hq : ∀ k, |q k| ≤ ε)
    (hv : ∀ k, |v k| ≤ ρ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1) (hr0 : 0 ≤ ρ) (hr1 : ρ ≤ 1) :
    |monoEval m (fun k => q k + v k) - monoEval m q - mlin m q v| ≤ ρ ^ 2 * 2 ^ mdeg m := by
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hm
  rw [monoEval_idx, monoEval_idx, mlin_idx, ← idx3_length]
  have h := prod_shiftD q v hq hv he0 he1 hr0 hr1 (idx3 a b c)
  have : ρ ^ 2 * (2 ^ (idx3 a b c).length - 1) ≤ ρ ^ 2 * 2 ^ (idx3 a b c).length := by
    have := sq_nonneg ρ
    nlinarith
  exact h.trans this

section PolyD

variable {ps : List ℕ} {sqb : List (ℤ × ℤ)} {K : ℝ} (hb : BracketG sqb (maskOf ps) K) (hK : 0 < K)
include hb hK

/-- **Lf6 (d) + Lf3 for a polynomial**. -/
theorem pdiffD {q v : Fin 3 → ℝ} {ε ρ : ℝ} (hq : ∀ k, |q k| ≤ ε) (hv : ∀ k, |v k| ≤ ρ) (he0 : 0 ≤ ε)
    (he1 : ε ≤ 1) (hr0 : 0 ≤ ρ) (hr1 : ρ ≤ 1) :
    ∀ p : Poly, PackLean.Formal.PolySemG.WF ps p →
      K * |pEval ps p (fun k => q k + v k) - pEval ps p q - pLin ps p q v| ≤ ρ ^ 2 * ((n2U sqb p : ℤ) : ℝ) := by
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
    have hm := mono_shiftD hp.1.1 hq hv he0 he1 hr0 hr1
    have hu := uB_spec hb hK hp.1.2
    set d := monoEval e.1 (fun k => q k + v k) - monoEval e.1 q - mlin e.1 q v
    set r := pEval ps p (fun k => q k + v k) - pEval ps p q - pLin ps p q v
    have e1 : fval ps e.2 * monoEval e.1 (fun k => q k + v k) + pEval ps p (fun k => q k + v k) -
        (fval ps e.2 * monoEval e.1 q + pEval ps p q) - (fval ps e.2 * mlin e.1 q v + pLin ps p q v) =
        fval ps e.2 * d + r := by
      simp only [d, r]; ring
    rw [e1]
    have t1 : K * |fval ps e.2 * d| ≤ ((uB sqb e.2 : ℤ) : ℝ) * (ρ ^ 2 * 2 ^ mdeg e.1) := by
      rw [abs_mul, ← mul_assoc]
      exact mul_le_mul hu hm (abs_nonneg _) (uB_nonneg _ _)
    have t := abs_add_le (fval ps e.2 * d) r
    have := mul_le_mul_of_nonneg_left t hK.le
    nlinarith

/-- **Lf6 (d) for `Φ = F − S₀ G`**: `K D⁹ |Φ(q+v) − Φ(q) − lin_q Φ(v)| ≤ ρ² (D⁹ N₂U(F) + D⁸ Sm N₂U(G))`
(`|q| ≤ E/D ≤ 1`, `|v| ≤ ρ ≤ 1`, `|D S₀| ≤ Sm`).  No `sh`, no `dl`: `S₀` is used exactly. -/
theorem phi_d2 {F G : Poly} (hF : PackLean.Formal.PolySemG.WF ps F) (hG : PackLean.Formal.PolySemG.WF ps G)
    {q v : Fin 3 → ℝ} {D E Sm S0 ρ : ℝ} (hD : 0 < D) (hq : ∀ k, |q k| ≤ E / D)
    (hv : ∀ k, |v k| ≤ ρ) (hE0 : 0 ≤ E) (hE1 : E ≤ D) (hr0 : 0 ≤ ρ) (hr1 : ρ ≤ 1)
    (hS : |D * S0| ≤ Sm) :
    K * D ^ 9 * |(pEval ps F (fun k => q k + v k) - S0 * pEval ps G (fun k => q k + v k)) -
        (pEval ps F q - S0 * pEval ps G q) - (pLin ps F q v - S0 * pLin ps G q v)| ≤
      ρ ^ 2 * (D ^ 9 * (n2U sqb F : ℝ) + D ^ 8 * Sm * (n2U sqb G : ℝ)) := by
  have he0 : 0 ≤ E / D := div_nonneg hE0 hD.le
  have he1 : E / D ≤ 1 := (div_le_one hD).2 hE1
  have ha := pdiffD hb hK hq hv he0 he1 hr0 hr1 F hF
  have hb2 := pdiffD hb hK hq hv he0 he1 hr0 hr1 G hG
  have e : (pEval ps F (fun k => q k + v k) - S0 * pEval ps G (fun k => q k + v k)) -
      (pEval ps F q - S0 * pEval ps G q) - (pLin ps F q v - S0 * pLin ps G q v) =
      (pEval ps F (fun k => q k + v k) - pEval ps F q - pLin ps F q v) -
        S0 * (pEval ps G (fun k => q k + v k) - pEval ps G q - pLin ps G q v) := by ring
  rw [e]
  generalize pEval ps F (fun k => q k + v k) - pEval ps F q - pLin ps F q v = a at ha ⊢
  generalize pEval ps G (fun k => q k + v k) - pEval ps G q - pLin ps G q v = b at hb2 ⊢
  generalize ((n2U sqb F : ℤ) : ℝ) = N2F at ha ⊢
  generalize ((n2U sqb G : ℤ) : ℝ) = N2G at hb2 ⊢
  have hSm : 0 ≤ Sm := (abs_nonneg _).trans hS
  have hD8 : (0 : ℝ) ≤ D ^ 8 := by positivity
  have hD9 : (0 : ℝ) ≤ D ^ 9 := by positivity
  have hKD : 0 ≤ K * D ^ 9 := mul_nonneg hK.le hD9
  have t0 : |a - S0 * b| ≤ |a| + |S0 * b| := abs_sub _ _
  have t2 : |D * S0| * (K * |b|) ≤ Sm * (ρ ^ 2 * N2G) :=
    mul_le_mul hS hb2 (mul_nonneg hK.le (abs_nonneg b)) hSm
  have e2 : K * D ^ 9 * (|a| + |S0 * b|) = D ^ 9 * (K * |a|) + D ^ 8 * (|D * S0| * (K * |b|)) := by
    rw [abs_mul, abs_mul, abs_of_pos hD]; ring
  have t3 : K * D ^ 9 * |a - S0 * b| ≤ K * D ^ 9 * (|a| + |S0 * b|) := mul_le_mul_of_nonneg_left t0 hKD
  have t4 : D ^ 9 * (K * |a|) ≤ D ^ 9 * (ρ ^ 2 * N2F) := mul_le_mul_of_nonneg_left ha hD9
  have t5 : D ^ 8 * (|D * S0| * (K * |b|)) ≤ D ^ 8 * (Sm * (ρ ^ 2 * N2G)) := mul_le_mul_of_nonneg_left t2 hD8
  rw [e2] at t3
  have e3 : ρ ^ 2 * (D ^ 9 * N2F + D ^ 8 * Sm * N2G) = D ^ 9 * (ρ ^ 2 * N2F) + D ^ 8 * (Sm * (ρ ^ 2 * N2G)) := by
    ring
  rw [e3]
  linarith

end PolyD

theorem thr2Phi_cast (sqb : List (ℤ × ℤ)) (X : SC) (F G : Poly) :
    ((thr2Phi sqb X F G : ℤ) : ℝ) = (X.D : ℝ) ^ 9 * (n2U sqb F : ℝ) +
      (X.D : ℝ) ^ 8 * (smaxN X : ℝ) * (n2U sqb G : ℝ) := by
  unfold thr2Phi; push_cast; ring

/-! ## Lf5 (c): the approximate weights -/

/-- One candidate: from the Bool weight `c` to the real weight `w`, `|w − c| ≤ η`. -/
theorem approx_w {c w η a t dl M : ℝ} (hc : c * a ≤ c * (M * dl)) (hd : M * |dl| ≤ t) (hw : |w - c| ≤ η)
    (hM : 0 ≤ M) : c * a - η * t ≤ M * (w * dl) := by
  have h0 : 0 ≤ η := (abs_nonneg _).trans hw
  have h1 : |(w - c) * (M * dl)| ≤ η * t := by
    rw [abs_mul, abs_mul, abs_of_nonneg hM]
    exact mul_le_mul hw hd (mul_nonneg hM (abs_nonneg _)) h0
  have h2 := neg_abs_le ((w - c) * (M * dl))
  have e : M * (w * dl) = c * (M * dl) + (w - c) * (M * dl) := by ring
  rw [e]
  linarith

/-- The sum over a weight list: the Bool's bound with the `η` term gives `0 ≤ M Σ w_i Δ_i`. -/
theorem sum_approx {ι : Type*} (l : List ι) (c h tP T w dl : ι → ℝ) {a K D8 M η : ℝ} (ha : 0 ≤ a)
    (hQ : ∀ i ∈ l, c i * (a * (K * D8 * h i - tP i)) - η * (a * T i) ≤ M * (w i * dl i))
    (hlb : (l.map (fun i => c i * tP i)).sum + η * (l.map T).sum ≤ K * (D8 * (l.map (fun i => c i * h i)).sum)) :
    0 ≤ M * (l.map (fun i => w i * dl i)).sum := by
  have e1 : ∀ l : List ι, (l.map (fun i => c i * (a * (K * D8 * h i - tP i)) - η * (a * T i))).sum =
      a * (K * D8 * (l.map (fun i => c i * h i)).sum - (l.map (fun i => c i * tP i)).sum) -
        η * (a * (l.map T).sum) := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have e2 : ∀ l : List ι, (l.map (fun i => M * (w i * dl i))).sum = M * (l.map (fun i => w i * dl i)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have h1 := List.sum_le_sum hQ
  rw [e1 l, e2 l] at h1
  have key : ∀ SH ST TT SW : ℝ, ST + η * TT ≤ K * (D8 * SH) →
      a * (K * D8 * SH - ST) - η * (a * TT) ≤ M * SW → 0 ≤ M * SW := by
    intro SH ST TT SW g1 g2
    have g3 : 0 ≤ a * (K * D8 * SH - ST - η * TT) := by
      apply mul_nonneg ha
      have : K * (D8 * SH) = K * D8 * SH := by ring
      linarith
    have e : a * (K * D8 * SH - ST - η * TT) = a * (K * D8 * SH - ST) - η * (a * TT) := by ring
    rw [e] at g3
    linarith
  exact key _ _ _ _ hlb h1

/-! ## The tree -/

/-- What a leaf of `sstep3` certifies. -/
def SGood3 (P : Prob) (X : SC) (ez : List Bool) (cf : List Item) (cw : List Poly) (t2 : List ℤ) (eta : ℤ)
    (Wl : List (List (Nat × Nat))) (b : LBox) : Prop :=
  boxWfS b = true ∧
    ((∃ ws, leafOkS P X ez cf b ws = true) ∨
      ∃ j < Wl.length, leafOkWe P X ez cf cw t2 eta b (nth Wl j []) = true)

theorem sstep3_ok_false (P : Prob) (X : SC) (ez : List Bool) (cf : List Item) (cw : List Poly) (t2 : List ℤ)
    (eta : ℤ) (Wl : List (List (Nat × Nat))) (s : SState) (t : STok2) (h : s.ok = false) :
    (sstep3 P X ez cf cw t2 eta Wl s t).ok = false := by
  rcases hst : s.stack with _ | ⟨b, rest⟩ <;> cases t <;> simp [sstep3, hst, h]

theorem sfoldl3_ok_false (P : Prob) (X : SC) (ez : List Bool) (cf : List Item) (cw : List Poly) (t2 : List ℤ)
    (eta : ℤ) (Wl : List (List (Nat × Nat))) :
    ∀ (toks : List STok2) (s : SState), s.ok = false →
      (toks.foldl (sstep3 P X ez cf cw t2 eta Wl) s).ok = false := by
  intro toks
  induction toks with
  | nil => intro s h; simpa using h
  | cons t toks ih => intro s h; exact ih _ (sstep3_ok_false P X ez cf cw t2 eta Wl s t h)

theorem srun3_cover (P : Prob) (X : SC) (ez : List Bool) (cf : List Item) (cw : List Poly) (t2 : List ℤ)
    (eta : ℤ) (Wl : List (List (Nat × Nat))) :
    ∀ (toks : List STok2) (s : SState), (toks.foldl (sstep3 P X ez cf cw t2 eta Wl) s).ok = true →
      (toks.foldl (sstep3 P X ez cf cw t2 eta Wl) s).stack = [] →
      ∀ z, (∃ B ∈ s.stack, InL B z) → ∃ B, SGood3 P X ez cf cw t2 eta Wl B ∧ InL B z := by
  intro toks
  induction toks with
  | nil =>
    intro s _ hst z ⟨B, hB, _⟩
    simp only [List.foldl_nil] at hst
    rw [hst] at hB; simp at hB
  | cons t toks ih =>
    intro s hok hst z ⟨B, hB, hz⟩
    rw [List.foldl_cons] at hok hst
    have hok' : (sstep3 P X ez cf cw t2 eta Wl s t).ok = true := by
      by_contra hc
      rw [Bool.not_eq_true] at hc
      rw [sfoldl3_ok_false P X ez cf cw t2 eta Wl toks _ hc] at hok
      exact Bool.false_ne_true hok
    rcases hs : s.stack with _ | ⟨b, rest⟩
    · rw [hs] at hB; simp at hB
    · rw [hs] at hB
      rcases List.mem_cons.1 hB with rfl | hBr
      · cases t with
        | split ax =>
          have hs' : (sstep3 P X ez cf cw t2 eta Wl s (.split ax)).stack =
              (lsplitAx ax B).1 :: (lsplitAx ax B).2 :: rest := by
            simp [sstep3, hs]
          refine ih _ hok hst z ?_
          rw [hs']
          rcases lsplitAx_cover ax B z hz with h | h
          · exact ⟨_, by simp, h⟩
          · exact ⟨_, by simp, h⟩
        | leaf ws =>
          simp only [sstep3, hs, Bool.and_eq_true] at hok'
          obtain ⟨⟨_, hw⟩, hl⟩ := hok'
          exact ⟨B, ⟨hw, Or.inl ⟨ws, hl⟩⟩, hz⟩
        | leafW j =>
          simp only [sstep3, hs, Bool.and_eq_true, decide_eq_true_eq] at hok'
          obtain ⟨⟨⟨_, hj⟩, hw⟩, hl⟩ := hok'
          exact ⟨B, ⟨hw, Or.inr ⟨j, hj, hl⟩⟩, hz⟩
      · have hsub : ∀ C ∈ rest, C ∈ (sstep3 P X ez cf cw t2 eta Wl s t).stack := by
          intro C hC; cases t <;> simp [sstep3, hs, hC]
        exact ih _ hok hst z ⟨B, hsub B hBr, hz⟩

theorem nearRunS3_unpack {P : Prob} {X : SC} {cands : List Cand} {ez : List Bool} {Wl : List (List (Nat × Nat))}
    {eta : ℤ} {faces : List (List STok2)} (h : nearRunS3 P X cands ez Wl eta faces = true) :
    0 < X.D ∧ 0 < X.r1 ∧ X.r1 ≤ X.D ∧ epsN X ≤ X.D ∧ qboxOkS X = true ∧ (∀ c ∈ cands, candOk P c = true) ∧
      faces.length = 6 ∧ ∀ x ∈ List.zip faceList faces,
        faceOkS3 P X ez (cfS P X cands x.1.1 x.1.2) (cfS2 P X cands x.1.1 x.1.2) (t2S P X cands) eta Wl x.2 = true := by
  simp only [nearRunS3, headS2, headS, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hD, hr⟩, hr1⟩, he⟩, hq⟩, hc⟩, _⟩, hf⟩, hall⟩ := h
  exact ⟨hD, hr, hr1, he, hq, hc, hf, hall⟩

/-! ## The near region -/

open PackLean.Formal PackLean.Formal.FieldSem PackLean.Formal.PolyLP PackLean.Formal.FarAccept
  PackLean.Formal.LocalG PackLean.Formal.LocalW
open PackLean.A12.NearX (F0P GP AP cd0 cand_vals eX NX GV_facts sum_map_pos)

set_option maxHeartbeats 4000000 in
/-- **The near region with second-order leaves and real weights (A12g, Lf5 (c)).**  The hypotheses and the
conclusion of `nearS2_main`, with `nearRunS3` for `nearRunS2`, and real weights `wR j k` for the W group `j`
(`k` the index of the candidate): positive, within `eta` of the natural number of `Wl`, gradZero exact. -/
theorem nearS3_main {P : Prob} {Kb : ℝ} (hb : BracketG P.sqb (maskOf P.ps) Kb) (hKb : 0 < Kb)
    (hwf : WF P) (hd : Dens P) (hrden : 0 < P.rden)
    {X : SC} {cands : List Cand} {ez : List Bool} {Wl : List (List (Nat × Nat))} {eta : ℤ}
    {faces : List (List STok2)}
    (hrun : nearRunS3 P X cands ez Wl eta faces = true)
    (hcw : ∀ c ∈ cands, ∀ v ∈ c.minv, LenV P.ps v)
    {pst : Fin 3 → ℝ} {S0 : ℝ}
    (hq : ∀ k : Fin 3, ((nth X.qlo k 0 : ℤ) : ℝ) ≤ X.D * pst k ∧ X.D * pst k ≤ ((nth X.qhi k 0 : ℤ) : ℝ))
    (hs : ((nth X.qlo 3 0 : ℤ) : ℝ) ≤ X.D * S0 ∧ X.D * S0 ≤ ((nth X.qhi 3 0 : ℤ) : ℝ))
    (hez : ∀ k < cands.length, nth ez k false = true →
      pEval P.ps (F0P P (nth cands k cd0)) pst - S0 * pEval P.ps (GP P (nth cands k cd0)) pst = 0)
    {wR : ℕ → ℕ → ℝ}
    (hwR : ∀ j < Wl.length, ∀ x ∈ nth Wl j [], 0 < wR j x.1 ∧ |wR j x.1 - (x.2 : ℝ)| ≤ (eta : ℝ))
    (hgz : ∀ j < Wl.length, ∀ i < 3, ((nth Wl j []).map (fun x : ℕ × ℕ => wR j x.1 *
      (pEval P.ps (pder i (F0P P (nth cands x.1 cd0))) pst -
        S0 * pEval P.ps (pder i (GP P (nth cands x.1 cd0))) pst))).sum = 0)
    (hcov : ∀ i, |pst i| + (P.r0 : ℝ) / P.rden ≤ (X.r1 : ℝ) / X.D)
    {R : M3} {u : Fin 3 → ℝ} (hc : Charts.ChartPt R P.rden 0 u) (hu : ∀ i, |u i| ≤ P.r0)
    {t : E3} {S : ℝ}
    (hLP : polyLP (Vv P) P.verts.length (NCv P) P.normals.length (N0v P) (D0r P) R t S) :
    S0 ≤ S := by
  obtain ⟨hD, _, hr1D, heD, hqb, hcand, hlen, hruns⟩ := nearRunS3_unpack hrun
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
  simp only [faceOkS3, Bool.and_eq_true] at hface
  obtain ⟨hok, hst⟩ := hface
  set z : Fin 3 → ℝ := fun k => (X.D : ℝ) * y k with hz
  have hroot : InL (rootS X) z := by
    have hy0'' : (X.D : ℝ) * y 0 ≤ X.r1 := by rw [le_div_iff₀ hDr] at hy0'; linarith
    have a1 := abs_le.1 hy1
    have a2 := abs_le.1 hy2
    intro k
    fin_cases k <;> simp [rootS, nth, z] <;> constructor <;> nlinarith
  obtain ⟨B, ⟨hbw, hleafc⟩, hzB⟩ := srun3_cover P X ez (cfS P X cands i sg) (cfS2 P X cands i sg) (t2S P X cands) eta Wl toks _ hok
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
  set t2 := t2S P X cands with ht2
  have ht2n : ∀ k < cands.length, nth t2 k 0 =
      thr2Phi P.sqb X (F0S P (nth cands k cd0)) (GS P (nth cands k cd0)) := by
    intro k hk; rw [ht2, t2S, LocalQMain.nth_map_of_lt _ hk _ cd0]
  obtain ⟨ws, hA4, hphic⟩ : ∃ ws, leafOkA P X ez cf B ws = true ∧
      (lbGe P X (wsumS ws cf) B (wthr ws cf) = true ∨
        ((∃ j < Wl.length, ws = nth Wl j []) ∧
          lbGe P X (wsum2 ws cw) B (wthr ws cf + eta * wT2 ws t2) = true)) := by
    rcases hleafc with ⟨ws, hl⟩ | ⟨j, hj, hl⟩
    · rw [leafOkS_eq, Bool.and_eq_true] at hl
      exact ⟨ws, hl.1, Or.inl hl.2⟩
    · unfold leafOkWe at hl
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
  -- `Σ w_k G_k > 0` for any positive weights
  have hGposW : ∀ w : ℕ × ℕ → ℝ, (∀ q ∈ ws, 0 < w q) →
      0 < (ws.map (fun q => w q * GV P (nth cands q.1 cd0) (eX P x) (NX P x))).sum := by
    intro w hw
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
    have hterm : ∀ r ∈ ws, 0 ≤ w r * GV P (nth cands r.1 cd0) (eX P x) (NX P x) :=
      fun r hr => mul_nonneg (hw r hr).le (hG r hr).1
    exact sum_map_pos ws (fun r => w r * GV P (nth cands r.1 cd0) (eX P x) (NX P x)) hterm hq'
      (mul_pos (hw q hq') ((hG q hq').2 ⟨j, hj, hpos⟩))
  have hwthr : ((wthr ws cf : ℤ) : ℝ) = (ws.map (fun q => (q.2 : ℝ) * ((nth cf q.1 item0).tP : ℝ))).sum := by
    unfold wthr
    rw [Int.cast_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro q _
    simp
  have h9 : 0 < Kb * (X.D : ℝ) ^ 9 := by positivity
  have hwT2 : ((wT2 ws t2 : ℤ) : ℝ) = (ws.map (fun q : ℕ × ℕ => ((nth t2 q.1 0 : ℤ) : ℝ))).sum := by
    unfold wT2
    rw [Int.cast_list_sum, List.map_map]
    rfl
  rcases hphic with hphi | ⟨⟨j, hj, hwsj⟩, hphi⟩
  · -- first order: as `nearS_main`, with the natural-number weights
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
    have hFsum : 0 ≤ (ws.map (fun q => (q.2 : ℝ) *
        (F0V P (nth cands q.1 cd0) (eX P x) (NX P x) - S0 * GV P (nth cands q.1 cd0) (eX P x) (NX P x)))).sum :=
      (mul_nonneg_iff_of_pos_left h9).1 (h0.trans hsum)
    exact LocalW.wdual_list' ws (fun q => (q.2 : ℝ))
      (fun q => F0V P (nth cands q.1 cd0) (eX P x) (NX P x) - S0 * GV P (nth cands q.1 cd0) (eX P x) (NX P x))
      (fun q => GV P (nth cands q.1 cd0) (eX P x) (NX P x)) (fun q _ => by positivity)
      (fun q hq' => cand_le_at hwf hd (hcand _ (hcm q hq')) (hmq q hq') hN0 he hLP (hAnn q hq') S0)
      hFsum (hGposW (fun q => (q.2 : ℝ)) (fun q hq' => by exact_mod_cast (hidx' q hq').2.1))
  · -- second order: Lf6 with the W group `j`, eZero, gradZero with the real weights, and Lf6 (d) for `η`
    have hwq : ∀ q ∈ ws, 0 < wR j q.1 ∧ |wR j q.1 - (q.2 : ℝ)| ≤ (eta : ℝ) := by
      intro q hq'
      exact hwR j hj q (by rw [← hwsj]; exact hq')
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
    -- Lf6 (d): the second-order remainder of each `Φ_k` at `p*`
    have hDq : ∀ q ∈ ws, Kb * (X.D : ℝ) ^ 9 * |(F0V P (nth cands q.1 cd0) (eX P x) (NX P x) -
          S0 * GV P (nth cands q.1 cd0) (eX P x) (NX P x)) -
          (pLin P.ps (F0P P (nth cands q.1 cd0)) pst v - S0 * pLin P.ps (GP P (nth cands q.1 cd0)) pst v)| ≤
        y 0 ^ 2 * ((nth t2 q.1 0 : ℤ) : ℝ) := by
      intro q hq'
      have hk := (hidx' q hq').1
      rw [ht2n _ hk, thr2Phi_cast, F0S_eq, GS_eq]
      obtain ⟨⟨fw, fv⟩, ⟨gw, gv⟩, _, _⟩ := cand_vals hwf hd (hmq q hq') x
      have := phi_d2 hb hKb fw gw hDr hpst hvρ hE0 hE1 hy0 hr1 hS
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
    rw [Int.cast_add, Int.cast_mul, hwsum, hwthr, hwT2] at hlb
    have h1 := sum_approx ws (fun q => (q.2 : ℝ)) (fun q => pEval P.ps (nth cw q.1 []) y)
      (fun q => ((nth cf q.1 item0).tP : ℝ)) (fun q : ℕ × ℕ => ((nth t2 q.1 0 : ℤ) : ℝ)) (fun q => wR j q.1)
      (fun q => (F0V P (nth cands q.1 cd0) (eX P x) (NX P x) -
        S0 * GV P (nth cands q.1 cd0) (eX P x) (NX P x)) -
        (pLin P.ps (F0P P (nth cands q.1 cd0)) pst v - S0 * pLin P.ps (GP P (nth cands q.1 cd0)) pst v))
      (sq_nonneg (y 0)) (fun q hq' => approx_w (hPq q hq') (hDq q hq') (hwq q hq').2 h9.le) hlb
    have h2 := (mul_nonneg_iff_of_pos_left h9).1 h1
    -- the first-order part vanishes: gradZero with the real weights
    have hlin0 : (ws.map (fun q : ℕ × ℕ => wR j q.1 *
        (pLin P.ps (F0P P (nth cands q.1 cd0)) pst v - S0 * pLin P.ps (GP P (nth cands q.1 cd0)) pst v))).sum = 0 := by
      have e : ∀ q : ℕ × ℕ, wR j q.1 *
          (pLin P.ps (F0P P (nth cands q.1 cd0)) pst v - S0 * pLin P.ps (GP P (nth cands q.1 cd0)) pst v) =
          wR j q.1 * (v 0 * (pEval P.ps (pder 0 (F0P P (nth cands q.1 cd0))) pst -
              S0 * pEval P.ps (pder 0 (GP P (nth cands q.1 cd0))) pst) +
            v 1 * (pEval P.ps (pder 1 (F0P P (nth cands q.1 cd0))) pst -
              S0 * pEval P.ps (pder 1 (GP P (nth cands q.1 cd0))) pst) +
            v 2 * (pEval P.ps (pder 2 (F0P P (nth cands q.1 cd0))) pst -
              S0 * pEval P.ps (pder 2 (GP P (nth cands q.1 cd0))) pst)) := by
        intro q; simp only [pLin]; ring
      simp only [e]
      rw [sum_lin3, hwsj, hgz j hj 0 (by norm_num), hgz j hj 1 (by norm_num), hgz j hj 2 (by norm_num)]
      ring
    have esplit : (ws.map (fun q : ℕ × ℕ => wR j q.1 * ((F0V P (nth cands q.1 cd0) (eX P x) (NX P x) -
        S0 * GV P (nth cands q.1 cd0) (eX P x) (NX P x)) -
        (pLin P.ps (F0P P (nth cands q.1 cd0)) pst v - S0 * pLin P.ps (GP P (nth cands q.1 cd0)) pst v)))).sum =
        (ws.map (fun q : ℕ × ℕ => wR j q.1 * (F0V P (nth cands q.1 cd0) (eX P x) (NX P x) -
          S0 * GV P (nth cands q.1 cd0) (eX P x) (NX P x)))).sum -
        (ws.map (fun q : ℕ × ℕ => wR j q.1 *
          (pLin P.ps (F0P P (nth cands q.1 cd0)) pst v - S0 * pLin P.ps (GP P (nth cands q.1 cd0)) pst v))).sum := by
      rw [← sum_map_sub']
      congr 1
      apply List.map_congr_left
      intro q _
      ring
    rw [esplit, hlin0, sub_zero] at h2
    exact LocalW.wdual_list' ws (fun q => wR j q.1)
      (fun q => F0V P (nth cands q.1 cd0) (eX P x) (NX P x) - S0 * GV P (nth cands q.1 cd0) (eX P x) (NX P x))
      (fun q => GV P (nth cands q.1 cd0) (eX P x) (NX P x)) (fun q hq' => (hwq q hq').1.le)
      (fun q hq' => cand_le_at hwf hd (hcand _ (hcm q hq')) (hmq q hq') hN0 he hLP (hAnn q hq') S0)
      h2 (hGposW (fun q => wR j q.1) (fun q hq' => (hwq q hq').1))

end

#assert_std_axioms PackLean.A12.NearS.prod_shiftD PackLean.A12.NearS.phi_d2 PackLean.A12.NearS.nearS3_main

end PackLean.A12.NearS
