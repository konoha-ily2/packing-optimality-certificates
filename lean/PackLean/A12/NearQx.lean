import PackLean.Formal.PolySemN
import PackLean.Formal.PolySemG

/-!
# A12 F8 (part 1): seven-variable polynomials around the exact centre `p*`

Design: `plan/A12_design.md` §5 F8, changed in stage 3 (§16): the leaves of the near region stay in
`ℚ(√ps)` (`fval`).  The exact centre `p*` and the exact value `S₀` (elements of `K`, `L`) enter the leaf
polynomials as **variables** `q₀ q₁ q₂ s` that range over a tiny rational box containing them; only
"`Φ_k(p*) = 0` exactly" and "`p*`, `S₀` lie in that box" are decided in `K`.  The variables of a
seven-variable polynomial are `z = (q₀, q₁, q₂, s, v₀, v₁, v₂)`; after the face substitution the last
three are `(ρ, a₁, a₂)`.

* `shiftQV p`: the three-variable `p(x)` with `x_i := q_i + v_i`.  **`shiftQV_spec`**.
* `faceSubV i sg drop p`: on the face `v = lift i sg (ρ, a₁, a₂)`, the monomials of degree `≥ drop` in `v`
  divided by `ρ^drop`.  **`faceSubV0_spec`** (`drop = 0`: the value at the lifted point) and
  **`faceSubV1_spec`** (`drop = 1`: value = value at `v = 0` + `ρ ·` the substituted polynomial).
* `lb7`: the box lower bound of `D45DT.lamLb` on seven variables.  **`lb7_spec`** (`shiftLbN_spec`).
-/

namespace PackLean.A12.NearX

open PackLean.D28 (FE fsmul fofInt Mono Poly padd psum pmul psmulZ pmulAff incAt monoLb loHi nth)
open PackLean.Formal.FieldSem (fval Len fval_fsmul len_fsmul fval_fofInt len_fofInt)
open PackLean.Formal.PolySemN (pEvalN WFN WFN_cons WFN_nil pEvalN_cons pEvalN_nil pmul_spec padd_WF
  pEvalN_padd StepOk stepFold monoN_replicate monoN_incAt incAt_length step_lam shiftLbN_spec
  deg_of_not_any)
open PackLean.Formal.PolySemG (BracketG maskOf pEval lift)
open PackLean.Formal.BoxTree (monoN)
open PackLean.Formal.PolySem (monoEval monoEval_three)

/-! ## The Bool side -/

def M7 : Mono := List.replicate 7 0

/-- The variable `z_i`. -/
def v7 (nb : Nat) (i : Nat) : Poly := [(incAt M7 i, fofInt nb 1)]

/-- `q_i + v_i`. -/
def qv7 (nb : Nat) (i : Nat) : Poly := padd (v7 nb i) (v7 nb (i + 4))

/-- `p(q + v)` for a polynomial `p` in three variables. -/
def shiftQV (ps : List Nat) (nb : Nat) (p : Poly) : Poly :=
  psum (p.map fun (e : Mono × FE) =>
    (List.zip (List.range 3) e.1).foldl (fun acc (y : Nat × Nat) =>
      (List.range y.2).foldl (fun acc2 _ => pmul ps acc2 (qv7 nb y.1)) acc) [(M7, e.2)])

/-- Degree in `v`. -/
def vdeg (m : Mono) : Nat := nth m 4 0 + nth m 5 0 + nth m 6 0

/-- The face `v = lift i sg (ρ, a₁, a₂)`, monomials of `v`-degree `≥ drop` divided by `ρ^drop`. -/
def faceSubV (i : Nat) (sg : Int) (drop : Nat) (p : Poly) : Poly :=
  p.filterMap fun (e : Mono × FE) =>
    let m := e.1
    let d := vdeg m
    if d < drop then none else
    let vs := [nth m 4 0, nth m 5 0, nth m 6 0]
    let others := (List.zip (List.range 3) vs).filterMap
      (fun (y : Nat × Nat) => if y.1 == i then none else some y.2)
    some ([nth m 0 0, nth m 1 0, nth m 2 0, nth m 3 0, d - drop] ++ others, fsmul (sg ^ (nth vs i 0)) e.2)

/-- The box lower bound (the body of `D45DT.lamLb`, seven variables, any bracket `sqb`). -/
def lb7 (sqb : List (Int × Int)) (D : Int) (dmax : Nat) (H : Poly) (lo hi : List Int) : Option Int :=
  let Cc := List.zipWith (fun l h => (l + h) / 2) lo hi
  let W := List.zipWith (fun l h => (h - l) / 2) lo hi
  if H.any (fun (m, _) => decide (m.foldl (· + ·) 0 > dmax)) then none else
  let S := psum (H.map (fun (m, a) =>
    let tot := m.foldl (· + ·) 0
    let base : Poly := [([0, 0, 0, 0, 0, 0, 0], fsmul (D ^ (dmax - tot)) a)]
    (List.zip (List.range 7) m).foldl (fun acc (x : Nat × Nat) =>
      (List.range x.2).foldl (fun acc2 _ =>
        let c := nth Cc x.1 0; let w := nth W x.1 0
        if w == 0 then psmulZ c acc2
        else if c == 0 then psmulZ w (acc2.map (fun (e : Mono × FE) => (incAt e.1 x.1, e.2)))
        else pmulAff acc2 c w x.1) acc) base))
  some (S.foldl (fun acc (m, a) =>
    let kind := if m.all (· == 0) then 0 else if m.all (· % 2 == 0) then 1 else 2
    acc + monoLb kind (loHi sqb a)) 0)

/-! ## Meaning -/

noncomputable section

variable {ps : List ℕ}

theorem M7_length : M7.length = 7 := rfl

theorem v7_spec (i : ℕ) (hi : i < 7) (z : Fin 7 → ℝ) :
    WFN 7 ps (v7 (2 ^ ps.length) i) ∧ pEvalN 7 ps (v7 (2 ^ ps.length) i) z = z ⟨i, hi⟩ := by
  refine ⟨WFN_cons.2 ⟨⟨by rw [incAt_length]; rfl, len_fofInt ps 1⟩, WFN_nil⟩, ?_⟩
  rw [v7, pEvalN_cons, pEvalN_nil, fval_fofInt, monoN_incAt M7_length i hi, M7, monoN_replicate]
  simp

theorem qv7_spec (i : ℕ) (hi : i < 3) (z : Fin 7 → ℝ) :
    WFN 7 ps (qv7 (2 ^ ps.length) i) ∧
      pEvalN 7 ps (qv7 (2 ^ ps.length) i) z = z ⟨i, by omega⟩ + z ⟨i + 4, by omega⟩ := by
  obtain ⟨a1, a2⟩ := v7_spec (ps := ps) i (by omega) z
  obtain ⟨b1, b2⟩ := v7_spec (ps := ps) (i + 4) (by omega) z
  exact ⟨padd_WF a1 b1, by rw [qv7, pEvalN_padd z a1 b1, a2, b2]⟩

/-- The value of `qv7 i` as a function of `i` (any `i`; only `i < 3` is used). -/
def gq (z : Fin 7 → ℝ) (i : ℕ) : ℝ := pEvalN 7 ps (qv7 (2 ^ ps.length) i) z

theorem step_qv (z : Fin 7 → ℝ) :
    StepOk 7 ps (fun p i => pmul ps p (qv7 (2 ^ ps.length) i)) (gq (ps := ps) z) z := by
  intro p hp i hi
  have hq : WFN 7 ps (qv7 (2 ^ ps.length) i) := by
    refine padd_WF ?_ ?_ <;>
      exact WFN_cons.2 ⟨⟨by rw [incAt_length]; rfl, len_fofInt ps 1⟩, WFN_nil⟩
  obtain ⟨h1, h2⟩ := pmul_spec z hp hq
  exact ⟨h1, by rw [h2]; simp only [gq]; ring⟩

/-- `x ↦ (x₀, x₁, x₂)` read from `q + v`. -/
def qpv (z : Fin 7 → ℝ) : Fin 3 → ℝ := fun i => z ⟨i.val, by omega⟩ + z ⟨i.val + 4, by omega⟩

theorem len3 {m : Mono} (h : m.length = 3) : ∃ a b c, m = [a, b, c] := by
  match m, h with
  | [a, b, c], _ => exact ⟨a, b, c, rfl⟩

/-- **`shiftQV`**: the value at `z` is `p(q + v)`. -/
theorem shiftQV_spec {p : Poly} (hp : PackLean.Formal.PolySemG.WF ps p) (z : Fin 7 → ℝ) :
    WFN 7 ps (shiftQV ps (2 ^ ps.length) p) ∧
      pEvalN 7 ps (shiftQV ps (2 ^ ps.length) p) z = pEval ps p (qpv z) := by
  have hterm : ∀ e ∈ p,
      WFN 7 ps ((List.zip (List.range 3) e.1).foldl (fun acc (y : ℕ × ℕ) =>
        (List.range y.2).foldl (fun acc2 _ => pmul ps acc2 (qv7 (2 ^ ps.length) y.1)) acc) [(M7, e.2)]) ∧
      pEvalN 7 ps ((List.zip (List.range 3) e.1).foldl (fun acc (y : ℕ × ℕ) =>
        (List.range y.2).foldl (fun acc2 _ => pmul ps acc2 (qv7 (2 ^ ps.length) y.1)) acc) [(M7, e.2)]) z
        = fval ps e.2 * monoEval e.1 (qpv z) := by
    intro e he
    obtain ⟨hl, hc⟩ := hp e he
    have hbase : WFN 7 ps ([(M7, e.2)] : Poly) := WFN_cons.2 ⟨⟨rfl, hc⟩, WFN_nil⟩
    have hr : List.range 3 = List.range' 0 e.1.length := by rw [List.range_eq_range', hl]
    obtain ⟨h1, h2⟩ := stepFold (step_qv (ps := ps) z) e.1 0 [(M7, e.2)] (by omega) hbase
    rw [← hr] at h1 h2
    refine ⟨h1, ?_⟩
    rw [h2]
    obtain ⟨a, b, c, hm⟩ := len3 hl
    rw [hm, monoEval_three]
    simp only [pEvalN_cons, pEvalN_nil, add_zero, M7, monoN_replicate, mul_one, List.length_cons,
      List.length_nil, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, zero_add]
    simp only [List.getD_cons_zero, List.getD_cons_succ, gq]
    rw [(qv7_spec (ps := ps) 0 (by norm_num) z).2, (qv7_spec (ps := ps) 1 (by norm_num) z).2,
      (qv7_spec (ps := ps) 2 (by norm_num) z).2]
    simp only [qpv]
    rw [mul_comm]
    rfl
  have hall : ∀ r ∈ p.map (fun (e : Mono × FE) =>
      (List.zip (List.range 3) e.1).foldl (fun acc (y : ℕ × ℕ) =>
        (List.range y.2).foldl (fun acc2 _ => pmul ps acc2 (qv7 (2 ^ ps.length) y.1)) acc) [(M7, e.2)]),
      WFN 7 ps r := by
    intro r hr
    rw [List.mem_map] at hr
    obtain ⟨e, he, rfl⟩ := hr
    exact (hterm e he).1
  refine ⟨PackLean.Formal.PolySemN.psum_WF hall, ?_⟩
  rw [shiftQV, PackLean.Formal.PolySemN.pEvalN_psum z hall, pEval, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e he
  exact (hterm e he).2

/-! ## The face substitution in `v` -/

/-- `z` with `v := lift i sg (ρ, a₁, a₂)` read from `z₄ z₅ z₆`. -/
def liftZ (i : ℕ) (sg : ℤ) (z : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![z 0, z 1, z 2, z 3, lift i sg ![z 4, z 5, z 6] 0, lift i sg ![z 4, z 5, z 6] 1,
    lift i sg ![z 4, z 5, z 6] 2]

/-- `z` with `v := 0`. -/
def zeroV (z : Fin 7 → ℝ) : Fin 7 → ℝ := ![z 0, z 1, z 2, z 3, 0, 0, 0]

theorem len7 {m : Mono} (h : m.length = 7) : ∃ a b c d e f g, m = [a, b, c, d, e, f, g] := by
  match m, h with
  | [a, b, c, d, e, f, g], _ => exact ⟨a, b, c, d, e, f, g, rfl⟩

theorem monoN7 (a b c d e f g : ℕ) (z : Fin 7 → ℝ) :
    monoN 7 [a, b, c, d, e, f, g] z =
      z 0 ^ a * z 1 ^ b * z 2 ^ c * z 3 ^ d * z 4 ^ e * z 5 ^ f * z 6 ^ g := by
  simp [monoN, Fin.prod_univ_succ]
  ring

/-- One monomial on the face. -/
theorem faceV_term (i : ℕ) (hi : i < 3) (sg : ℤ) (drop : ℕ) (m : Mono) (hm : m.length = 7)
    (hd : drop ≤ vdeg m) (z : Fin 7 → ℝ) :
    ([nth m 0 0, nth m 1 0, nth m 2 0, nth m 3 0, vdeg m - drop] ++
      (List.zip (List.range 3) [nth m 4 0, nth m 5 0, nth m 6 0]).filterMap
        (fun (y : ℕ × ℕ) => if y.1 == i then none else some y.2)).length = 7 ∧
    z 4 ^ drop * ((sg : ℝ) ^ (nth [nth m 4 0, nth m 5 0, nth m 6 0] i 0) *
      monoN 7 ([nth m 0 0, nth m 1 0, nth m 2 0, nth m 3 0, vdeg m - drop] ++
        (List.zip (List.range 3) [nth m 4 0, nth m 5 0, nth m 6 0]).filterMap
          (fun (y : ℕ × ℕ) => if y.1 == i then none else some y.2)) z)
      = monoN 7 m (liftZ i sg z) := by
  obtain ⟨a, b, c, d, e, f, g, rfl⟩ := len7 hm
  simp only [vdeg, nth, List.getD_cons_zero, List.getD_cons_succ] at hd ⊢
  have hpow : z 4 ^ drop * z 4 ^ (e + f + g - drop) = z 4 ^ e * z 4 ^ f * z 4 ^ g := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  interval_cases i
  · refine ⟨rfl, ?_⟩
    simp only [List.range_succ, List.range_zero, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
      List.filterMap_cons, beq_self_eq_true, ite_true, List.filterMap_nil, List.cons_append,
      List.nil_append, List.getD_cons_zero]
    norm_num
    rw [monoN7, monoN7]
    simp only [liftZ, lift, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp [Matrix.cons_val]
    rw [mul_pow, mul_pow, mul_pow]
    linear_combination ((sg : ℝ) ^ e * z 0 ^ a * z 1 ^ b * z 2 ^ c * z 3 ^ d * z 5 ^ f * z 6 ^ g) * hpow
  · refine ⟨rfl, ?_⟩
    simp only [List.range_succ, List.range_zero, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
      List.filterMap_cons, List.filterMap_nil, List.cons_append, List.nil_append]
    norm_num
    rw [monoN7, monoN7]
    simp [liftZ, lift, Matrix.cons_val]
    rw [mul_pow, mul_pow, mul_pow]
    linear_combination ((sg : ℝ) ^ f * z 0 ^ a * z 1 ^ b * z 2 ^ c * z 3 ^ d * z 5 ^ e * z 6 ^ g) * hpow
  · refine ⟨rfl, ?_⟩
    simp only [List.range_succ, List.range_zero, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
      List.filterMap_cons, List.filterMap_nil, List.cons_append, List.nil_append]
    norm_num
    rw [monoN7, monoN7]
    simp [liftZ, lift, Matrix.cons_val]
    rw [mul_pow, mul_pow, mul_pow]
    linear_combination ((sg : ℝ) ^ g * z 0 ^ a * z 1 ^ b * z 2 ^ c * z 3 ^ d * z 5 ^ e * z 6 ^ f) * hpow

theorem faceSubV_spec (i : ℕ) (hi : i < 3) (sg : ℤ) (drop : ℕ) (z : Fin 7 → ℝ) :
    ∀ p : Poly, WFN 7 ps p →
    WFN 7 ps (faceSubV i sg drop p) ∧
    z 4 ^ drop * pEvalN 7 ps (faceSubV i sg drop p) z
      = pEvalN 7 ps p (liftZ i sg z) -
        ((p.filter (fun e => vdeg e.1 < drop)).map (fun e => fval ps e.2 * monoN 7 e.1 (liftZ i sg z))).sum := by
  intro p hp
  induction p with
  | nil => simp [faceSubV]
  | cons e p ih =>
    rw [WFN_cons] at hp
    obtain ⟨ih1, ih2⟩ := ih hp.2
    by_cases h : vdeg e.1 < drop
    · have hf : faceSubV i sg drop (e :: p) = faceSubV i sg drop p := by
        simp [faceSubV, h]
      rw [hf]
      refine ⟨ih1, ?_⟩
      rw [ih2, pEvalN_cons, List.filter_cons]
      simp only [h, decide_true, ite_true, List.map_cons, List.sum_cons]
      ring
    · have ht := faceV_term i hi sg drop e.1 hp.1.1 (by omega) z
      have hf : faceSubV i sg drop (e :: p) =
          ([nth e.1 0 0, nth e.1 1 0, nth e.1 2 0, nth e.1 3 0, vdeg e.1 - drop] ++
            (List.zip (List.range 3) [nth e.1 4 0, nth e.1 5 0, nth e.1 6 0]).filterMap
              (fun (y : ℕ × ℕ) => if y.1 == i then none else some y.2),
            fsmul (sg ^ (nth [nth e.1 4 0, nth e.1 5 0, nth e.1 6 0] i 0)) e.2) :: faceSubV i sg drop p := by
        simp [faceSubV, h]
      rw [hf]
      refine ⟨WFN_cons.2 ⟨⟨ht.1, len_fsmul _ hp.1.2⟩, ih1⟩, ?_⟩
      rw [pEvalN_cons, pEvalN_cons, List.filter_cons]
      simp only [h, decide_false, Bool.false_eq_true, ite_false]
      rw [mul_add, ih2, fval_fsmul, ← ht.2]
      push_cast
      ring

/-- **`faceSubV … 0`**: the value at the lifted point. -/
theorem faceSubV0_spec (i : ℕ) (hi : i < 3) (sg : ℤ) (z : Fin 7 → ℝ) {p : Poly} (hp : WFN 7 ps p) :
    WFN 7 ps (faceSubV i sg 0 p) ∧ pEvalN 7 ps (faceSubV i sg 0 p) z = pEvalN 7 ps p (liftZ i sg z) := by
  obtain ⟨h1, h2⟩ := faceSubV_spec i hi sg 0 z p hp
  refine ⟨h1, ?_⟩
  rw [pow_zero, one_mul] at h2
  rw [h2]
  simp

theorem mono_liftZ_zero (i : ℕ) (sg : ℤ) (z : Fin 7 → ℝ) {m : Mono} (hm : m.length = 7) (hv : vdeg m = 0) :
    monoN 7 m (liftZ i sg z) = monoN 7 m (zeroV z) := by
  obtain ⟨a, b, c, d, e, f, g, rfl⟩ := len7 hm
  simp only [vdeg, nth, List.getD_cons_zero, List.getD_cons_succ] at hv
  have he : e = 0 := by omega
  have hf : f = 0 := by omega
  have hg : g = 0 := by omega
  subst he hf hg
  rw [monoN7, monoN7]
  simp [liftZ, zeroV]

theorem mono_zeroV_pos (z : Fin 7 → ℝ) {m : Mono} (hm : m.length = 7) (hv : 0 < vdeg m) :
    monoN 7 m (zeroV z) = 0 := by
  obtain ⟨a, b, c, d, e, f, g, rfl⟩ := len7 hm
  simp only [vdeg, nth, List.getD_cons_zero, List.getD_cons_succ] at hv
  rw [monoN7]
  simp only [zeroV]
  simp
  omega

/-- **`faceSubV … 1`**: value at the lifted point = value at `v = 0` + `ρ ·` the substituted polynomial. -/
theorem faceSubV1_spec (i : ℕ) (hi : i < 3) (sg : ℤ) (z : Fin 7 → ℝ) {p : Poly} (hp : WFN 7 ps p) :
    WFN 7 ps (faceSubV i sg 1 p) ∧
      pEvalN 7 ps p (liftZ i sg z) = pEvalN 7 ps p (zeroV z) + z 4 * pEvalN 7 ps (faceSubV i sg 1 p) z := by
  obtain ⟨h1, h2⟩ := faceSubV_spec i hi sg 1 z p hp
  refine ⟨h1, ?_⟩
  rw [pow_one] at h2
  rw [h2]
  have key : ∀ q : Poly, WFN 7 ps q →
      ((q.filter (fun e => vdeg e.1 < 1)).map (fun e => fval ps e.2 * monoN 7 e.1 (liftZ i sg z))).sum
        = pEvalN 7 ps q (zeroV z) := by
    intro q hq
    induction q with
    | nil => simp
    | cons e q ih =>
      rw [WFN_cons] at hq
      rw [List.filter_cons, pEvalN_cons]
      by_cases hv : vdeg e.1 < 1
      · simp only [hv, decide_true, ite_true, List.map_cons, List.sum_cons]
        rw [ih hq.2, mono_liftZ_zero i sg z hq.1.1 (by omega)]
      · simp only [hv, decide_false, Bool.false_eq_true, ite_false]
        rw [ih hq.2, mono_zeroV_pos z hq.1.1 (by omega)]
        ring
  rw [key p hp]
  ring

/-! ## The box lower bound -/

/-- The step of `lb7`: an axis of width `0` is a constant factor, an axis centred at `0` is a pure scaling
(no binomial expansion). -/
theorem step_lam0 (C W : List ℤ) (s : Fin 7 → ℝ) :
    StepOk 7 ps (fun p i => if nth W i 0 == 0 then psmulZ (nth C i 0) p
      else if nth C i 0 == 0 then psmulZ (nth W i 0) (p.map (fun (e : Mono × FE) => (incAt e.1 i, e.2)))
      else pmulAff p (nth C i 0) (nth W i 0) i) (PackLean.Formal.PolySemN.affAt C W s) s := by
  intro p hp i hi
  by_cases hw : nth W i 0 = 0
  · simp only [hw, beq_self_eq_true, ite_true]
    have := step_lam (n := 7) (ps := ps) C W s p hp i hi
    simpa [hw] using this
  · by_cases hc : nth C i 0 = 0
    · simp only [beq_iff_eq, hw, hc, ite_false, ite_true]
      obtain ⟨h1, h2⟩ := PackLean.Formal.PolySemN.mapInc_spec i hi s p hp
      refine ⟨PackLean.Formal.PolySemN.psmulZ_WF _ h1, ?_⟩
      rw [PackLean.Formal.PolySemN.pEvalN_psmulZ, h2, PackLean.Formal.PolySemN.affAt, hc,
        PackLean.Formal.PolySemN.sAt_fin' s hi]
      push_cast; ring
    · simp only [beq_iff_eq, hw, hc, ite_false]
      exact PackLean.Formal.PolySemN.step_pmulAff C W s p hp i hi

/-- **`lb7`**: `lb7 … = some v` ⇒ `v ≤ K · D^dmax · H(z / D)` on the box (`lo ≤ hi`, even widths). -/
theorem lb7_spec {sqb : List (ℤ × ℤ)} {K : ℝ} (hb : BracketG sqb (maskOf ps) K)
    {D : ℤ} (hD : 0 < D) {dmax : ℕ} {H : Poly} (hH : WFN 7 ps H) {lo hi : List ℤ}
    (hlo : lo.length = 7) (hhi : hi.length = 7)
    (hbox : ∀ k : Fin 7, nth lo k 0 ≤ nth hi k 0 ∧ (nth hi k 0 - nth lo k 0) % 2 = 0)
    {v : ℤ} (hv : lb7 sqb D dmax H lo hi = some v)
    (z : Fin 7 → ℝ) (hzb : ∀ k : Fin 7, ((nth lo k 0 : ℤ) : ℝ) ≤ z k ∧ z k ≤ ((nth hi k 0 : ℤ) : ℝ)) :
    (v : ℝ) ≤ K * ((D : ℝ) ^ dmax * pEvalN 7 ps H (fun k => z k / D)) := by
  unfold lb7 at hv
  split_ifs at hv with hdeg
  have hdeg' := deg_of_not_any hdeg
  have hspec := shiftLbN_spec hb hD dmax hH hdeg' hlo hhi hbox _
    (fun s => step_lam0 (ps := ps) _ _ s) z hzb
  simp only [Option.some.injEq] at hv
  rw [← hv]
  exact hspec

/-! ## Weighted sums -/

/-- `Σ w_k p_k` (integer weights). -/
def wsum7 (ws : List (ℕ × ℕ)) (ps' : List Poly) : Poly :=
  psum (ws.map (fun (x : ℕ × ℕ) => psmulZ (x.2 : ℤ) (nth ps' x.1 [])))

theorem nth_WFN {l : List Poly} (hl : ∀ q ∈ l, WFN 7 ps q) (k : ℕ) : WFN 7 ps (nth l k []) := by
  unfold nth
  rcases lt_or_ge k l.length with hk | hk
  · rw [List.getD_eq_getElem _ _ hk]; exact hl _ (List.getElem_mem hk)
  · rw [List.getD_eq_default _ _ hk]; exact WFN_nil

theorem wsum7_spec (ws : List (ℕ × ℕ)) {l : List Poly} (hl : ∀ q ∈ l, WFN 7 ps q) (z : Fin 7 → ℝ) :
    WFN 7 ps (wsum7 ws l) ∧
      pEvalN 7 ps (wsum7 ws l) z = (ws.map (fun x => (x.2 : ℝ) * pEvalN 7 ps (nth l x.1 []) z)).sum := by
  have hall : ∀ r ∈ ws.map (fun (x : ℕ × ℕ) => psmulZ (x.2 : ℤ) (nth l x.1 [])), WFN 7 ps r := by
    intro r hr
    rw [List.mem_map] at hr
    obtain ⟨x, _, rfl⟩ := hr
    exact PackLean.Formal.PolySemN.psmulZ_WF _ (nth_WFN hl x.1)
  refine ⟨PackLean.Formal.PolySemN.psum_WF hall, ?_⟩
  rw [wsum7, PackLean.Formal.PolySemN.pEvalN_psum z hall, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp [PackLean.Formal.PolySemN.pEvalN_psmulZ]

end

#assert_std_axioms PackLean.A12.NearX.shiftQV_spec PackLean.A12.NearX.faceSubV0_spec
  PackLean.A12.NearX.faceSubV1_spec PackLean.A12.NearX.lb7_spec PackLean.A12.NearX.wsum7_spec

end PackLean.A12.NearX
