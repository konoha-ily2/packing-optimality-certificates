import PackLean.A9q.LocalXVal
import PackLean.Formal.DTLocalTree
import PackLean.AxiomAudit

/-!
# A9q stage 4: `splitE0X`, the local tree of way X (mid point and radius form) and its leaves

Design: `plan/A9q_dodintet_eq_design.md` §10.  The tower form of `Formal/DTLocalTree.lean` (A9k 7c-3, way Y).

* **`splitE0X_spec`**: as `DTLocalTree.splitE0_spec`, coefficients in the tower (`TS`).
* **`midRad_spec`** (new): the mid point and radius form of `Λ` (`midRad`, `radUb`, `lamLbX [(1, 1)]`) gives
  `Λ(z / D) > 0` on a leaf.
* **`ltreeM_cover`**: the local tree `lcharM` covers the boxes of its start stack with good leaves (`LGoodM`).
* **`leaf_posM`**: at a point `z` (units `1/D`) of a good leaf with `z₁ ≥ 0`, `e00 + e01·u + r·Λ ≥ 0` at `z / D`.

The root boxes and the eight faces (`DTLocalTree.face_point`, `InLB`) are those of way Y, unchanged.
-/

namespace PackLean.A9q.LocalXTree

open PackLean.D28 (FE fadd fsmul Mono Poly psum nth loHi)
open PackLean.D45DT (LB lsplitT LS dval)
open PackLean.A9q.LocalX
open PackLean.A9q.TowerSem (tv G8 TS tv_add g8_add tv_smul g8_smul tv_tz tsg_nonneg)
open PackLean.A9q.PolySemT (pEvalN WFN pEvalN_psum psum_WF WFN_cons pEvalN_cons)
open PackLean.Formal.PolySemN (all_zipWith)
open PackLean.Formal.BoxTree (monoN InList)
open PackLean.Formal.DTLocalTree (X5 Y6 zdeg lamMono mono5 mono6 sum3 InLB)

noncomputable section

/-! ## 1. `splitE0X` -/

/-- The contribution of one term to `Λ`. -/
def lamE (u r : ℝ) (y : Fin 4 → ℝ) (e : Mono × FE) : ℝ :=
  if zdeg e.1 = 0 then 0 else tv e.2 * monoN 6 (lamMono e.1) (Y6 u r y)

theorem g8_tz : G8 tz := rfl

/-- The fold that adds up the coefficient of one monomial `c`. -/
theorem coef_fold (c : Mono) (f : FE → Mono × FE → FE)
    (hf : ∀ acc m a, f acc (m, a) = if (m == c) = true then fadd acc a else acc) :
    ∀ (p : Poly) (acc : FE), WFN 5 TS p → G8 acc →
    G8 (p.foldl f acc) ∧
      tv (p.foldl f acc) = tv acc + (p.map (fun e => if e.1 = c then tv e.2 else 0)).sum
  | [], acc, _, ha => by simp [ha]
  | (m, a) :: p, acc, hp, ha => by
    rw [WFN_cons] at hp
    rw [List.foldl_cons, hf, List.map_cons, List.sum_cons]
    by_cases hc : m = c
    · have hb : (m == c) = true := by simp [hc]
      rw [if_pos hb]
      obtain ⟨h1, h2⟩ := coef_fold c f hf p _ hp.2 (g8_add ha hp.1.2)
      refine ⟨h1, ?_⟩
      rw [h2, tv_add ha hp.1.2]
      simp only [hc, if_true]
      ring
    · have hb : ¬ (m == c) = true := by simpa using hc
      rw [if_neg hb]
      obtain ⟨h1, h2⟩ := coef_fold c f hf p _ hp.2 ha
      refine ⟨h1, ?_⟩
      rw [h2]
      simp [hc]

/-- The filter that makes `Λ`. -/
theorem lam_fold (g : Mono × FE → Option Poly)
    (hg : ∀ m a, g (m, a) = if (zdeg m == 0) = true then none else some [(lamMono m, a)])
    (u r : ℝ) (y : Fin 4 → ℝ) :
    ∀ p : Poly, WFN 5 TS p → (∀ q ∈ p.filterMap g, WFN 6 TS q) ∧
      ((p.filterMap g).map (fun q => pEvalN 6 TS q (Y6 u r y))).sum = (p.map (lamE u r y)).sum
  | [], _ => by simp
  | (m, a) :: p, hp => by
    rw [WFN_cons] at hp
    obtain ⟨ih1, ih2⟩ := lam_fold g hg u r y p hp.2
    rw [List.filterMap_cons, hg, List.map_cons, List.sum_cons]
    by_cases hz : zdeg m = 0
    · have hb : (zdeg m == 0) = true := by simp [hz]
      rw [if_pos hb]
      refine ⟨ih1, ?_⟩
      rw [ih2]
      simp [lamE, hz]
    · have hb : ¬ (zdeg m == 0) = true := by simpa using hz
      rw [if_neg hb]
      refine ⟨?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · intro e he
          simp only [List.mem_singleton] at he
          subst he
          exact ⟨by simp [lamMono], hp.1.2⟩
        · exact ih1 q hq
      · rw [List.map_cons, List.sum_cons, ih2]
        simp [lamE, hz, PolySemT.pEvalN]; left; rfl

/-- One term of `p` at `(u, r·ŷ)`, split into the parts of `e00`, `e01` and `r·Λ`. -/
theorem entry_val (m : Mono) (hm : m.length = 5) (a : FE)
    (hok : (zdeg m != 0 || decide (nth m 0 0 ≤ 1)) = true) (u r : ℝ) (y : Fin 4 → ℝ) :
    tv a * monoN 5 m (X5 u r y) =
      (if m = [0, 0, 0, 0, 0] then tv a else 0) + (if m = [1, 0, 0, 0, 0] then tv a else 0) * u
        + r * lamE u r y (m, a) := by
  obtain ⟨a0, a1, a2, a3, a4, rfl⟩ := PackLean.Formal.PolySem5.len5 hm
  simp only [zdeg, nth, List.getD_cons_succ, List.getD_cons_zero] at hok
  by_cases hz : a1 + a2 + a3 + a4 = 0
  · have e1 : a1 = 0 := by omega
    have e2 : a2 = 0 := by omega
    have e3 : a3 = 0 := by omega
    have e4 : a4 = 0 := by omega
    subst e1 e2 e3 e4
    have ha0 : a0 ≤ 1 := by simpa using hok
    interval_cases a0 <;> simp [lamE, zdeg, nth, mono5, X5]
  · have h1 : ¬ ([a0, a1, a2, a3, a4] : Mono) = [0, 0, 0, 0, 0] := by simp; omega
    have h2 : ¬ ([a0, a1, a2, a3, a4] : Mono) = [1, 0, 0, 0, 0] := by simp; omega
    rw [if_neg h1, if_neg h2]
    obtain ⟨k, hk⟩ : ∃ k, a1 + a2 + a3 + a4 = k + 1 := ⟨a1 + a2 + a3 + a4 - 1, by omega⟩
    have hz' : ¬ (a1 + a2 + a3 + a4 = 0) := hz
    simp only [lamE, zdeg, lamMono, nth, List.getD_cons_succ, List.getD_cons_zero, hz', if_false]
    rw [hk, Nat.add_sub_cancel]
    have hr : r ^ a1 * r ^ a2 * r ^ a3 * r ^ a4 = r * r ^ k := by
      rw [← pow_add, ← pow_add, ← pow_add, hk, pow_succ]; ring
    rw [mono5, mono6]
    simp only [X5, Y6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, Matrix.cons_val_four, mul_pow]
    simp only [Matrix.cons_val, Matrix.cons_val_succ]
    linear_combination (tv a * u ^ a0 * y 0 ^ a1 * y 1 ^ a2 * y 2 ^ a3 * y 3 ^ a4) * hr

/-- **The meaning of `splitE0X`.** -/
theorem splitE0X_spec {p : Poly} (hp : WFN 5 TS p) {e00 e01 : FE} {lam : Poly}
    (h : splitE0X p = some (e00, e01, lam)) :
    G8 e00 ∧ G8 e01 ∧ WFN 6 TS lam ∧ ∀ (u r : ℝ) (y : Fin 4 → ℝ),
      pEvalN 5 TS p (X5 u r y) = tv e00 + tv e01 * u + r * pEvalN 6 TS lam (Y6 u r y) := by
  unfold splitE0X at h
  dsimp only at h
  split_ifs at h with hok
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  have hok' : ∀ e ∈ p, (zdeg e.1 != 0 || decide (nth e.1 0 0 ≤ 1)) = true := by
    intro e he
    obtain ⟨m, a⟩ := e
    have h1 := (by simpa using hok : ∀ (x : Mono) (x_1 : FE), (x, x_1) ∈ p → nth x 1 0 = 0 →
      nth x 2 0 = 0 → nth x 3 0 = 0 → nth x 4 0 = 0 → nth x 0 0 ≤ 1) m a he
    simp only [zdeg, bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq]
    by_cases h : nth m 1 0 + nth m 2 0 + nth m 3 0 + nth m 4 0 = 0
    · right; exact h1 (by omega) (by omega) (by omega) (by omega)
    · left; exact h
  refine ⟨(coef_fold [0, 0, 0, 0, 0] _ ?f0 p tz hp g8_tz).1, (coef_fold [1, 0, 0, 0, 0] _ ?f1 p tz hp g8_tz).1,
    psum_WF (lam_fold _ ?g0 0 0 0 p hp).1, ?_⟩
  case f0 => intro _ _ _; rfl
  case f1 => intro _ _ _; rfl
  case g0 => intro _ _; rfl
  · intro u r y
    rw [(coef_fold [0, 0, 0, 0, 0] _ ?f2 p tz hp g8_tz).2, (coef_fold [1, 0, 0, 0, 0] _ ?f3 p tz hp g8_tz).2,
      pEvalN_psum _ (lam_fold _ ?g1 u r y p hp).1, (lam_fold _ ?g1 u r y p hp).2]
    case f2 => intro _ _ _; rfl
    case f3 => intro _ _ _; rfl
    case g1 => intro _ _; rfl
    rw [tv_tz, zero_add, zero_add]
    have := sum3 (fun e : Mono × FE => if e.1 = [0, 0, 0, 0, 0] then tv e.2 else 0)
      (fun e => if e.1 = [1, 0, 0, 0, 0] then tv e.2 else 0) (lamE u r y)
      (fun e => tv e.2 * monoN 5 e.1 (X5 u r y)) u r p
      (fun e he => entry_val e.1 (hp e he).1 e.2 (hok' e he) u r y)
    exact this

/-! ## 2. The box test `lamLbX` and the mid point and radius form -/

open PackLean.A9q.PolySemT (CSem shiftLbN_spec step_lam)
open PackLean.Formal.PolySemN (deg_of_not_any)

/-- **The box test of `lamLbX`** (any coefficient semantics with a bracket): `v` is a lower bound of
`K · D^dmax · H(z / D)` on the box. -/
theorem lamLbX_spec {S : CSem} {sqb : List (ℤ × ℤ)} {K : ℝ} (hb : S.Brk sqb K)
    {D : ℤ} (hD : 0 < D) {dmax : ℕ} {H : Poly} (hH : WFN 6 S H) {lo hi : List ℤ}
    (hlo : lo.length = 6) (hhi : hi.length = 6)
    (hbox : ∀ k : Fin 6, nth lo k 0 ≤ nth hi k 0 ∧ (nth hi k 0 - nth lo k 0) % 2 = 0)
    {v : ℤ} (hv : lamLbX sqb D dmax H lo hi = some v)
    (z : Fin 6 → ℝ) (hzb : ∀ k : Fin 6, ((nth lo k 0 : ℤ) : ℝ) ≤ z k ∧ z k ≤ ((nth hi k 0 : ℤ) : ℝ)) :
    (v : ℝ) ≤ K * ((D : ℝ) ^ dmax * pEvalN 6 S H (fun k => z k / D)) := by
  unfold lamLbX at hv
  split_ifs at hv with hdeg
  have hdeg' := deg_of_not_any hdeg
  have hspec := shiftLbN_spec hb hD dmax hH hdeg' hlo hhi hbox _
    (fun s => step_lam (n := 6) (S := S) _ _ s) z hzb
  simp only [Option.some.injEq] at hv
  rw [← hv]
  exact hspec

/-- Integer coefficients `[c]` (the mid point polynomial). -/
def ZS : CSem where
  val := fun a => (a.getD 0 0 : ℝ)
  good := fun a => a.length = 1
  mul := fun a b => [a.getD 0 0 * b.getD 0 0]
  zero := [0]
  val_add := by
    intro a b ha hb
    match a, b, ha, hb with
    | [a], [b], _, _ => simp [fadd]
  good_add := by
    intro a b ha hb
    match a, b, ha, hb with
    | [a], [b], _, _ => simp [fadd]
  val_smul := by
    intro c a
    match a with
    | [] => simp [fsmul]
    | a :: _ => simp [fsmul]
  good_smul := by
    intro c a ha
    simp [fsmul, ha]
  val_mul := by intro a b _ _; simp
  good_mul := by intro a b _ _; rfl
  val_zero := by simp
  good_zero := rfl

theorem zs_brk : ZS.Brk [(1, 1)] 1 := by
  intro c hc
  match c, hc with
  | [c], _ =>
    simp only [ZS, PackLean.D28.loHi, List.zip, List.zipWith, List.foldl, one_mul, List.getD_cons_zero]
    split_ifs <;> simp_all <;> push_cast <;> constructor <;> linarith

/-- The value of a list sum by `foldl`. -/
theorem foldl_add_sum {α : Type*} (f : α → ℤ) : ∀ (l : List α) (a : ℤ),
    l.foldl (fun acc e => acc + f e) a = a + (l.map f).sum
  | [], a => by simp
  | e :: l, a => by
    rw [List.foldl_cons, foldl_add_sum f l, List.map_cons, List.sum_cons]; ring

theorem len6 {α : Type*} {m : List α} (h : m.length = 6) : ∃ a b c d e f, m = [a, b, c, d, e, f] := by
  match m, h with
  | [a, b, c, d, e, f], _ => exact ⟨a, b, c, d, e, f, rfl⟩

/-- One radius term at a point of the box. -/
theorem rad_term {D : ℤ} (hD : 0 < D) {dmax : ℕ} {m : Mono} (hm : m.length = 6)
    (hdeg : m.foldl (· + ·) 0 ≤ dmax) {lo hi : List ℤ} (hlo : lo.length = 6) (hhi : hi.length = 6)
    (z : Fin 6 → ℝ) (hzb : ∀ k : Fin 6, ((nth lo k 0 : ℤ) : ℝ) ≤ z k ∧ z k ≤ ((nth hi k 0 : ℤ) : ℝ)) :
    (D : ℝ) ^ dmax * |monoN 6 m (fun k => z k / D)| ≤
      (((D ^ (dmax - m.foldl (· + ·) 0) * (List.zip (List.zipWith (fun l h => (max l.natAbs h.natAbs : Int)) lo hi) m).foldl
        (fun p (x : Int × Nat) => p * x.1 ^ x.2) 1 : ℤ)) : ℝ) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, rfl⟩ := len6 hm
  obtain ⟨l0, l1, l2, l3, l4, l5, rfl⟩ := len6 hlo
  obtain ⟨h0, h1, h2, h3, h4, h5, rfl⟩ := len6 hhi
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hb : ∀ (l h : ℤ) (y : ℝ), (l : ℝ) ≤ y → y ≤ h → |y| ≤ (((max l.natAbs h.natAbs : ℤ)) : ℝ) := by
    intro l h y h1 h2
    have e : (((max l.natAbs h.natAbs : ℤ)) : ℝ) = max |(l : ℝ)| |(h : ℝ)| := by
      push_cast; simp [Int.cast_abs]
    rw [e, abs_le]
    constructor
    · have := neg_abs_le (l : ℝ); have := le_max_left |(l : ℝ)| |(h : ℝ)|; linarith
    · have := le_abs_self (h : ℝ); have := le_max_right |(l : ℝ)| |(h : ℝ)|; linarith
  have z0 := hzb 0; have z1 := hzb 1; have z2 := hzb 2; have z3 := hzb 3; have z4 := hzb 4; have z5 := hzb 5
  simp only [nth, Fin.val_zero, Fin.val_one, Fin.val_two, List.getD_cons_zero, List.getD_cons_succ] at z0 z1 z2
  have e3 : ((3 : Fin 6) : ℕ) = 3 := rfl
  have e4 : ((4 : Fin 6) : ℕ) = 4 := rfl
  have e5 : ((5 : Fin 6) : ℕ) = 5 := rfl
  simp only [nth, e3, e4, e5, List.getD_cons_zero, List.getD_cons_succ] at z3 z4 z5
  have B0 := hb _ _ _ z0.1 z0.2; have B1 := hb _ _ _ z1.1 z1.2; have B2 := hb _ _ _ z2.1 z2.2
  have B3 := hb _ _ _ z3.1 z3.2; have B4 := hb _ _ _ z4.1 z4.2; have B5 := hb _ _ _ z5.1 z5.2
  have hS : ([a0, a1, a2, a3, a4, a5] : List ℕ).foldl (· + ·) 0 = a0 + a1 + a2 + a3 + a4 + a5 := by
    simp [List.foldl]
  rw [hS] at hdeg ⊢
  set S := a0 + a1 + a2 + a3 + a4 + a5 with hSd
  have hpow : (D : ℝ) ^ dmax = (D : ℝ) ^ (dmax - S) * ((D : ℝ) ^ a0 * (D : ℝ) ^ a1 * (D : ℝ) ^ a2 * (D : ℝ) ^ a3 *
      (D : ℝ) ^ a4 * (D : ℝ) ^ a5) := by
    simp only [← pow_add]; congr 1; omega
  have key : (D : ℝ) ^ dmax * |monoN 6 [a0, a1, a2, a3, a4, a5] (fun k => z k / D)|
      = (D : ℝ) ^ (dmax - S) * (|z 0| ^ a0 * |z 1| ^ a1 * |z 2| ^ a2 * |z 3| ^ a3 * |z 4| ^ a4 * |z 5| ^ a5) := by
    rw [hpow]
    simp only [PackLean.Formal.BoxTree.monoN, Fin.prod_univ_six, Fin.val_zero, Fin.val_one, Fin.val_two, e3, e4, e5,
      List.getD_cons_zero, List.getD_cons_succ, div_pow, abs_mul, abs_div, abs_pow, abs_of_pos hDr]
    field_simp
  rw [key]
  simp only [List.zip, List.zipWith, List.foldl, one_mul]
  push_cast
  apply mul_le_mul_of_nonneg_left _ (pow_pos hDr _).le
  have p : ∀ (y Bk : ℝ) (a : ℕ), |y| ≤ Bk → |y| ^ a ≤ Bk ^ a := fun y Bk a h => pow_le_pow_left₀ (abs_nonneg _) h a
  push_cast at B0 B1 B2 B3 B4 B5
  gcongr <;> first | exact B0 | exact B1 | exact B2 | exact B3 | exact B4 | exact B5

/-- The mid point and radius of `Λ`: `2K·Λ = M + E` with `|E| ≤ Σ rᵢ |monoᵢ|`. -/
theorem midRad_val {sqb : List (ℤ × ℤ)} {K : ℝ} (hb : TS.Brk sqb K) :
    ∀ (lam : Poly), WFN 6 TS lam → ∀ y : Fin 6 → ℝ,
      WFN 6 ZS (midRad sqb lam).1 ∧ (∀ e ∈ (midRad sqb lam).2, 0 ≤ e.2) ∧
      |2 * K * pEvalN 6 TS lam y - pEvalN 6 ZS (midRad sqb lam).1 y| ≤
        ((midRad sqb lam).2.map (fun e => (e.2 : ℝ) * |monoN 6 e.1 y|)).sum
  | [], _, y => by simp [midRad, PolySemT.pEvalN]
  | (m, a) :: lam, hl, y => by
    rw [WFN_cons] at hl
    obtain ⟨ih1, ih2, ih3⟩ := midRad_val hb lam hl.2 y
    obtain ⟨hlo, hhi⟩ := hb hl.1.2
    simp only [midRad, List.map_cons] at ih1 ih2 ih3 ⊢
    refine ⟨WFN_cons.2 ⟨⟨hl.1.1, rfl⟩, ih1⟩, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · have : ((loHi sqb a).1 : ℝ) ≤ (loHi sqb a).2 := hlo.trans hhi
        simp only [sub_nonneg]; exact_mod_cast this
      · exact ih2 e he
    · rw [pEvalN_cons, pEvalN_cons, List.sum_cons]
      have hv : ZS.val [(loHi sqb a).1 + (loHi sqb a).2] = ((loHi sqb a).1 : ℝ) + (loHi sqb a).2 := by
        simp [ZS]
      rw [hv]
      have e : 2 * K * (TS.val a * monoN 6 m y + pEvalN 6 TS lam y) -
          ((((loHi sqb a).1 : ℝ) + (loHi sqb a).2) * monoN 6 m y + pEvalN 6 ZS (List.map (fun x => (x.1, [(loHi sqb x.2).1 + (loHi sqb x.2).2])) lam) y)
          = (2 * (K * TS.val a) - ((loHi sqb a).1 + (loHi sqb a).2)) * monoN 6 m y
            + (2 * K * pEvalN 6 TS lam y - pEvalN 6 ZS (List.map (fun x => (x.1, [(loHi sqb x.2).1 + (loHi sqb x.2).2])) lam) y) := by
        ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ih3)
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      push_cast
      rw [abs_le]; constructor <;> linarith

/-- **A leaf in the mid point and radius form**: `Λ(z / D) > 0` on the box. -/
theorem lam_posM {sqb : List (ℤ × ℤ)} {K : ℝ} (hK : 0 < K) (hb : TS.Brk sqb K)
    {D : ℤ} (hD : 0 < D) {lam : Poly} (hlam : WFN 6 TS lam) {lo hi : List ℤ}
    (hlo : lo.length = 6) (hhi : hi.length = 6)
    (hbox : ∀ k : Fin 6, nth lo k 0 ≤ nth hi k 0 ∧ (nth hi k 0 - nth lo k 0) % 2 = 0)
    {v : ℤ} (hv : lamLbX [(1, 1)] D 6 (midRad sqb lam).1 lo hi = some v)
    (hpos : v - radUb D 6 (midRad sqb lam).2 lo hi > 0)
    (z : Fin 6 → ℝ) (hzb : ∀ k : Fin 6, ((nth lo k 0 : ℤ) : ℝ) ≤ z k ∧ z k ≤ ((nth hi k 0 : ℤ) : ℝ)) :
    0 < pEvalN 6 TS lam (fun k => z k / D) := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨hM, hr0, hE⟩ := midRad_val hb lam hlam (fun k => z k / D)
  have ha := lamLbX_spec zs_brk hD hM hlo hhi hbox hv z hzb
  rw [one_mul] at ha
  -- the degrees
  have hdeg : ∀ e ∈ (midRad sqb lam).1, e.1.foldl (· + ·) 0 ≤ 6 := by
    unfold lamLbX at hv
    split_ifs at hv with hd
    exact deg_of_not_any hd
  have hdeg2 : ∀ e ∈ (midRad sqb lam).2, e.1.foldl (· + ·) 0 ≤ 6 ∧ e.1.length = 6 := by
    intro e he
    simp only [midRad, List.mem_map] at he hdeg
    obtain ⟨x, hx, rfl⟩ := he
    exact ⟨hdeg (x.1, _) ⟨x, hx, rfl⟩, (hlam x hx).1⟩
  -- the radius sum
  have hR : (D : ℝ) ^ 6 * ((midRad sqb lam).2.map (fun e => (e.2 : ℝ) * |monoN 6 e.1 (fun k => z k / D)|)).sum
      ≤ (radUb D 6 (midRad sqb lam).2 lo hi : ℝ) := by
    unfold radUb
    rw [foldl_add_sum (fun (e : Mono × Int) => e.2 * D ^ (6 - e.1.foldl (· + ·) 0) *
      (List.zip (List.zipWith (fun l h => (max l.natAbs h.natAbs : Int)) lo hi) e.1).foldl
        (fun p (x : Int × Nat) => p * x.1 ^ x.2) 1)]
    rw [zero_add, Int.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
    apply List.sum_le_sum
    intro e he
    simp only [Function.comp_apply]
    have h1 := rad_term hD (hdeg2 e he).2 (hdeg2 e he).1 hlo hhi z hzb
    have h0 : (0 : ℝ) ≤ e.2 := by exact_mod_cast hr0 e he
    have e1 : (((e.2 * D ^ (6 - e.1.foldl (· + ·) 0) *
        (List.zip (List.zipWith (fun l h => (max l.natAbs h.natAbs : Int)) lo hi) e.1).foldl
          (fun p (x : Int × Nat) => p * x.1 ^ x.2) 1 : ℤ)) : ℝ)
        = (e.2 : ℝ) * (((D ^ (6 - e.1.foldl (· + ·) 0) *
        (List.zip (List.zipWith (fun l h => (max l.natAbs h.natAbs : Int)) lo hi) e.1).foldl
          (fun p (x : Int × Nat) => p * x.1 ^ x.2) 1 : ℤ)) : ℝ) := by
      rw [mul_assoc, Int.cast_mul]
    rw [e1]
    calc (D : ℝ) ^ 6 * ((e.2 : ℝ) * |monoN 6 e.1 (fun k => z k / D)|)
        = (e.2 : ℝ) * ((D : ℝ) ^ 6 * |monoN 6 e.1 (fun k => z k / D)|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 h0
  have hpos' : (0 : ℝ) < (v : ℝ) - (radUb D 6 (midRad sqb lam).2 lo hi : ℝ) := by
    have : (0 : ℤ) < v - radUb D 6 (midRad sqb lam).2 lo hi := hpos
    exact_mod_cast this
  have hD6 : (0 : ℝ) < (D : ℝ) ^ 6 := pow_pos hDr 6
  have hE' := (abs_le.1 hE).1
  have : 0 < (D : ℝ) ^ 6 * (2 * K * pEvalN 6 TS lam (fun k => z k / D)) := by
    nlinarith
  have h2 : 0 < 2 * K * pEvalN 6 TS lam (fun k => z k / D) := pos_of_mul_pos_right this hD6.le
  have h3 : (0 : ℝ) < 2 * K := by positivity
  exact pos_of_mul_pos_right h2 h3.le

/-! ## 3. The local tree (`lcharM`) -/

/-- What a leaf of the local tree certifies (mid point and radius form). -/
def LGoodM (c : LCtxM) (b : LB) : Prop :=
  ∃ ci e00 e01 mid rad, ci < c.cands.length ∧ nth c.cands ci (tz, tz, [], []) = (e00, e01, mid, rad) ∧
    (List.zipWith (fun l h => decide (l ≤ h) && (h - l) % 2 == 0) b.lo b.hi).all id = true ∧
    tsg (fadd (fsmul c.D e00) (fsmul (nth b.lo 0 0) e01)) ≥ 0 ∧
    tsg (fadd (fsmul c.D e00) (fsmul (nth b.hi 0 0) e01)) ≥ 0 ∧
    ∃ v, lamLbX [(1, 1)] c.D 6 mid b.lo b.hi = some v ∧ v - radUb c.D 6 rad b.lo b.hi > 0

theorem lleafM_ok_false (c : LCtxM) (s : LS) (ci : ℕ) (h : s.ok = false) :
    (lleafM c s ci).ok = false := by
  unfold lleafM
  split
  · rfl
  · simp [h]

theorem lcharM_ok_false (c : LCtxM) (s : LS) (ch : Char) (h : s.ok = false) :
    (lcharM c s ch).ok = false := by
  unfold lcharM
  split_ifs
  · split
    · rfl
    · exact lleafM_ok_false c _ _ h
  · split
    · rfl
    · split
      · rfl
      · exact h
  · exact h
  · rfl

theorem lleafM_spec (c : LCtxM) (s : LS) (ci : ℕ) {b : LB} {rest : List LB}
    (hs : s.stack = b :: rest) (hok : (lleafM c s ci).ok = true) :
    (lleafM c s ci).stack = rest ∧ LGoodM c b := by
  unfold lleafM at hok ⊢
  rw [hs] at hok ⊢
  simp only at hok ⊢
  rcases hc : nth c.cands ci (tz, tz, [], []) with ⟨e00, e01, mid, rad⟩
  simp only [hc] at hok ⊢
  refine ⟨by trivial, ?_⟩
  rcases hl : lamLbX [(1, 1)] c.D 6 mid b.lo b.hi with _ | v
  · simp [hl] at hok
  · simp only [hl, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨_, hw⟩, hci⟩, hlo⟩, hhi⟩, hv⟩ := hok
    exact ⟨ci, e00, e01, mid, rad, hci, hc, hw, hlo, hhi, v, hl, hv⟩

theorem lcharM_spec (c : LCtxM) :
    PackLean.Formal.BoxTree.StepSpec (lcharM c) LS.stack (fun s => s.ok = true) InLB (LGoodM c) := by
  intro s ch b rest hs hok
  unfold lcharM at hok ⊢
  split_ifs at hok ⊢ with hp hdot ha
  · rcases hv : dval ch with _ | v
    · simp [hv] at hok
    · rw [hv] at hok
      exact Or.inl (lleafM_spec c _ _ (by simpa using hs) hok)
  · rw [hs] at hok ⊢
    simp only at hok ⊢
    rcases hsp : lsplitT c.U b with _ | ⟨b1, b2⟩ <;> simp only [hsp] at hok ⊢
    · exact absurd hok (by simp)
    · exact PackLean.Formal.BoxTree.spec_split2 rfl
        (fun z hz => PackLean.Formal.DTLocalTree.lsplit_cover hsp z hz)
  · exact Or.inr ⟨[b], by simpa using hs, fun z hz => ⟨b, by simp, hz⟩⟩

/-- **The local tree.** -/
theorem ltreeM_cover (c : LCtxM) (toks : List Char) (s0 : LS)
    (h1 : (toks.foldl (lcharM c) s0).ok = true) (h2 : (toks.foldl (lcharM c) s0).stack = []) :
    ∀ z, (∃ B ∈ s0.stack, InLB B z) → ∃ B, LGoodM c B ∧ InLB B z := by
  have hA := PackLean.Formal.BoxTree.alive_of_ok (lcharM c) LS.ok (fun s t hs => lcharM_ok_false c s t hs)
  exact PackLean.Formal.BoxTree.run_cover (lcharM c) LS.stack (fun s => s.ok = true) InLB (LGoodM c) hA
    (lcharM_spec c) toks s0 h1 h2

/-! ## 4. A good leaf -/

/-- **A good leaf.** At a point `z` of the leaf (units `1/D`) with `z₁ ≥ 0`, the split value
`e00 + e01·u + r·Λ` at `z / D` is nonnegative. -/
theorem leaf_posM {sqb : List (ℤ × ℤ)} {K : ℝ} (hK : 0 < K) (hb : TS.Brk sqb K)
    {c : LCtxM} (hD : 0 < c.D) {b : LB} {e00 e01 : FE} {lam : Poly}
    (hw : (List.zipWith (fun l h => decide (l ≤ h) && (h - l) % 2 == 0) b.lo b.hi).all id = true)
    (hlo0 : tsg (fadd (fsmul c.D e00) (fsmul (nth b.lo 0 0) e01)) ≥ 0)
    (hhi0 : tsg (fadd (fsmul c.D e00) (fsmul (nth b.hi 0 0) e01)) ≥ 0)
    {v : ℤ} (hv : lamLbX [(1, 1)] c.D 6 (midRad sqb lam).1 b.lo b.hi = some v)
    (hvp : v - radUb c.D 6 (midRad sqb lam).2 b.lo b.hi > 0)
    (h00 : G8 e00) (h01 : G8 e01) (hlam : WFN 6 TS lam)
    {z : Fin 6 → ℝ} (hz : InLB b z) (hz1 : 0 ≤ z 1) :
    0 ≤ tv e00 + tv e01 * (z 0 / c.D) + (z 1 / c.D) * pEvalN 6 TS lam (fun k => z k / c.D) := by
  obtain ⟨hl6, hh6, hin⟩ := hz
  have hDr : (0 : ℝ) < c.D := by exact_mod_cast hD
  have hbox : ∀ k : Fin 6, nth b.lo k 0 ≤ nth b.hi k 0 ∧ (nth b.hi k 0 - nth b.lo k 0) % 2 = 0 := by
    intro k
    have := all_zipWith hl6 hh6 hw k
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    exact this
  have hlam_pos := lam_posM hK hb hD hlam hl6 hh6 hbox hv hvp z (fun k => hin k)
  have elo := tsg_nonneg hlo0
  have ehi := tsg_nonneg hhi0
  rw [tv_add (g8_smul _ h00) (g8_smul _ h01), tv_smul, tv_smul] at elo ehi
  have hz0 := hin 0
  simp only [Fin.val_zero] at hz0
  have hl0 : ((nth b.lo 0 0 : ℤ) : ℝ) ≤ z 0 := hz0.1
  have hh0 : z 0 ≤ ((nth b.hi 0 0 : ℤ) : ℝ) := hz0.2
  have he0 : 0 ≤ (c.D : ℝ) * tv e00 + z 0 * tv e01 := by
    rcases le_total 0 (tv e01) with hs | hs
    · nlinarith
    · nlinarith
  have he0' : 0 ≤ tv e00 + tv e01 * (z 0 / c.D) := by
    have : tv e00 + tv e01 * (z 0 / c.D) = ((c.D : ℝ) * tv e00 + z 0 * tv e01) / c.D := by
      field_simp
    rw [this]; exact div_nonneg he0 hDr.le
  have hr : 0 ≤ z 1 / c.D := div_nonneg hz1 hDr.le
  exact add_nonneg he0' (mul_nonneg hr hlam_pos.le)

#assert_std_axioms PackLean.A9q.LocalXTree.splitE0X_spec PackLean.A9q.LocalXTree.ltreeM_cover PackLean.A9q.LocalXTree.leaf_posM PackLean.A9q.LocalXTree.lam_posM

end

end PackLean.A9q.LocalXTree
