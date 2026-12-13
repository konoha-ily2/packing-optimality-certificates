import PackLean.A12.KEval

/-!
# A12 F8 (part 5): `Φ_k(p*) = 0` from a shared table of products (`KTab`)

Design: `plan/A12_design.md` §17 (stage 4).  `KEval.homEval` multiplies four elements of `S` for every
monomial of every candidate; for cubindod (35 monomials of degree 4, 4 candidates, `F⁰` and `G`) that is about
1,400 products in `K` (≈ 1.4 s each in the kernel).  Here the products `Π_g a_g^{v_g}` of the generators
(`U₀ U₁ U₂ W` and `r = k·√p`) are a **table** given as data; each row is one product of an earlier row and
one generator (`rowOk`), so the table costs one product per row and is shared by all candidates.  A
polynomial with coefficients in `ℚ(√p)` is then evaluated with integer multiples only (`tEval`):

  `tEval p = Σ (k·c₀) · T[m, d−|m|, 0] + c₁ · T[m, d−|m|, 1]`,  value `k · W^d · p(U / W)`  (**`tEval_val`**).

**`eZeroT_spec`**: if `s₂ · tEval F − S₀' · tEval G` is zero (`val S₀' = s₂ · S₀`, `s₂ ≠ 0`), then
`F(p*) − S₀ G(p*) = 0` with `p* = U / W`.
-/

namespace PackLean.A12.KTab

open PackLean.D28 (FE fadd fsmul Mono Poly nth)
open PackLean.A9q.PolySemT (CSem)
open PackLean.Formal.FieldSem (fval Len)
open PackLean.Formal.PolySemG (pEval)
open PackLean.Formal.PolySem (monoEval monoEval_three)
open PackLean.A12.KEval (mdeg degOk)

/-- A row: the exponents `v` of the generators, the earlier row `j` and the generator `g` it is made from,
and the element. -/
structure TRow where
  v : List Nat
  j : Nat
  g : Nat
  e : FE

def row0 : TRow := ⟨[], 0, 0, []⟩

/-- `v` with one more of generator `g`. -/
def addUnit (v : List Nat) (g : Nat) : List Nat := v.set g (nth v g 0 + 1)

/-- Row `i` (`i ≥ 1`) is the product of row `j < i` and generator `g`. -/
def rowOk (mul : FE → FE → FE) (gens : List FE) (tab : List TRow) (i : Nat) : Bool :=
  let r := nth tab i row0
  decide (r.j < i) && decide (r.g < gens.length) && decide (i < tab.length) &&
  r.v == addUnit (nth tab r.j row0).v r.g && r.e == mul (nth tab r.j row0).e (nth gens r.g [])

/-- Rows `lo, …, lo + n − 1` (for checking a table in pieces). -/
def rowsOk (mul : FE → FE → FE) (gens : List FE) (tab : List TRow) (lo : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => rowOk mul gens tab lo && rowsOk mul gens tab (lo + 1) n

/-- Row `0` is `one` with no generator. -/
def headOk (one : FE) (gens : List FE) (tab : List TRow) : Bool :=
  match tab with
  | [] => false
  | r :: _ => r.v == List.replicate gens.length 0 && r.e == one

/-- The element of the row with exponents `v` (the first one). -/
def findRow : List TRow → List Nat → Option FE
  | [], _ => none
  | r :: rs, v => if r.v == v then some r.e else findRow rs v

/-- Evaluation of a polynomial over `ℚ(√p)` by the table (generators `U₀ U₁ U₂ W r`, `r = k √p`). -/
def tEval (zero : FE) (tab : List TRow) (k : Int) (d : Nat) : Poly → Option FE
  | [] => some zero
  | e :: p =>
    if mdeg e.1 ≤ d then
      match findRow tab (e.1 ++ [d - mdeg e.1, 0]), findRow tab (e.1 ++ [d - mdeg e.1, 1]), tEval zero tab k d p with
      | some t0, some t1, some z =>
        some (fadd z (fadd (fsmul (k * e.2.headD 0) t0) (fsmul ((e.2.drop 1).headD 0) t1)))
      | _, _, _ => none
    else none

/-- The zero test of `s₂ · F − S₀' · G`. -/
def eZeroT (mul : FE → FE → FE) (zK : FE → Bool) (zero : FE) (tab : List TRow) (k : Int) (d : Nat) (s2 : Int)
    (s0 : FE) (F G : Poly) : Bool :=
  match tEval zero tab k d F, tEval zero tab k d G with
  | some f, some g => zK (fadd (fsmul s2 f) (fsmul (-1) (mul s0 g)))
  | _, _ => false

/-- The shape of a polynomial over `ℚ(√p)`: three exponents, two components. -/
def wfB (q : Poly) : Bool := q.all (fun e => e.1.length == 3 && e.2.length == 2)

theorem wf_of_wfB {p : ℕ} {q : Poly} (h : wfB q = true) : PackLean.Formal.PolySemG.WF [p] q := by
  intro e he
  simp only [wfB, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨(h e he).1, by simp [Len, (h e he).2]⟩

theorem rowsOk_add (mul : FE → FE → FE) (gens : List FE) (tab : List TRow) :
    ∀ (lo m n : Nat), rowsOk mul gens tab lo m = true → rowsOk mul gens tab (lo + m) n = true →
      rowsOk mul gens tab lo (m + n) = true
  | _, 0, _, _, h => by simpa using h
  | lo, m + 1, n, h1, h2 => by
    simp only [rowsOk, Bool.and_eq_true] at h1
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [rowsOk, Bool.and_eq_true]
    exact ⟨h1.1, rowsOk_add mul gens tab (lo + 1) m n h1.2 (by rwa [show lo + 1 + m = lo + (m + 1) by omega])⟩

theorem rowsOk_get {mul : FE → FE → FE} {gens : List FE} {tab : List TRow} :
    ∀ {lo n : Nat}, rowsOk mul gens tab lo n = true → ∀ i, lo ≤ i → i < lo + n → rowOk mul gens tab i = true
  | _, 0, _, i, h1, h2 => by omega
  | lo, n + 1, h, i, h1, h2 => by
    simp only [rowsOk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact h.1
    · exact rowsOk_get h.2 i (by omega) (by omega)

noncomputable section

/-- `Π_g a_{i+g}^{v_g}`. -/
def mvalFrom (a : ℕ → ℝ) : ℕ → List ℕ → ℝ
  | _, [] => 1
  | i, e :: v => a i ^ e * mvalFrom a (i + 1) v

theorem mvalFrom_addUnit (a : ℕ → ℝ) : ∀ (v : List ℕ) (i g : ℕ), g < v.length →
    mvalFrom a i (addUnit v g) = mvalFrom a i v * a (i + g)
  | [], _, _, h => by simp at h
  | e :: v, i, 0, _ => by simp [addUnit, mvalFrom, nth, pow_succ]; ring
  | e :: v, i, g + 1, h => by
    have := mvalFrom_addUnit a v (i + 1) g (by simpa using h)
    simp only [addUnit, nth] at this ⊢
    simp only [List.getD_cons_succ, List.set_cons_succ, mvalFrom, this]
    rw [show i + (g + 1) = i + 1 + g by omega]; ring

theorem length_addUnit (v : List ℕ) (g : ℕ) : (addUnit v g).length = v.length := by simp [addUnit]

theorem mvalFrom_replicate (a : ℕ → ℝ) : ∀ (n i : ℕ), mvalFrom a i (List.replicate n 0) = 1
  | 0, _ => rfl
  | n + 1, i => by simp [List.replicate_succ, mvalFrom, mvalFrom_replicate a n]

variable {S : CSem}

/-- **The table is sound**: every row is good, with value `Π a_g^{v_g}` and as many exponents as generators. -/
theorem tab_val {one : FE} (hone : S.good one) (hone1 : S.val one = 1) {gens : List FE} {a : ℕ → ℝ}
    (hg : ∀ g < gens.length, S.good (nth gens g []) ∧ S.val (nth gens g []) = a g)
    {tab : List TRow} (hh : headOk one gens tab = true)
    (hr : rowsOk S.mul gens tab 1 (tab.length - 1) = true) :
    ∀ r ∈ tab, S.good r.e ∧ S.val r.e = mvalFrom a 0 r.v ∧ r.v.length = gens.length := by
  have hpos : 0 < tab.length := by cases tab <;> simp_all [headOk]
  have key : ∀ i, i < tab.length → S.good (nth tab i row0).e ∧
      S.val (nth tab i row0).e = mvalFrom a 0 (nth tab i row0).v ∧ (nth tab i row0).v.length = gens.length := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · match tab, hh with
        | r :: _, hh =>
          simp only [headOk, Bool.and_eq_true, beq_iff_eq] at hh
          simp only [nth, List.getD_cons_zero, hh.1, hh.2]
          exact ⟨hone, by rw [hone1, mvalFrom_replicate], by simp⟩
      · have h := rowsOk_get hr i hi0 (by omega)
        simp only [rowOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨hj, hgl⟩, _⟩, hv⟩, he⟩ := h
        obtain ⟨g1, v1, l1⟩ := ih _ hj (by omega)
        obtain ⟨g2, v2⟩ := hg _ hgl
        rw [he, hv]
        refine ⟨S.good_mul g1 g2, ?_, by rw [length_addUnit, l1]⟩
        rw [S.val_mul g1 g2, v1, v2, mvalFrom_addUnit a _ 0 _ (by rw [l1]; exact hgl), zero_add]
  intro r hr'
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr'
  have := key i hi
  simp only [nth, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
  exact this

theorem findRow_mem : ∀ {tab : List TRow} {v : List ℕ} {e : FE}, findRow tab v = some e →
    ∃ r ∈ tab, r.v = v ∧ r.e = e
  | [], _, _, h => by simp [findRow] at h
  | r :: rs, v, e, h => by
    unfold findRow at h
    split_ifs at h with h1
    · simp only [Option.some.injEq] at h
      exact ⟨r, by simp, by simpa using h1, h⟩
    · obtain ⟨r', hr', h2⟩ := findRow_mem h
      exact ⟨r', by simp [hr'], h2⟩

theorem fval_two {p : ℕ} {c : FE} (hc : Len [p] c) :
    fval [p] c = (c.headD 0 : ℝ) + √(p : ℝ) * ((c.drop 1).headD 0 : ℝ) := by
  match c, hc with
  | [c0, c1], _ => simp [PackLean.Formal.FieldSem.fval_cons, PackLean.Formal.FieldSem.fval_nil]

/-- **The value of `tEval`**: `k · W^d · p(U / W)`, with generators `a 0, a 1, a 2` (`U`), `a 3` (`W ≠ 0`)
and `a 4 = k √p`. -/
theorem tEval_val {one : FE} (hone : S.good one) (hone1 : S.val one = 1) {gens : List FE} {a : ℕ → ℝ}
    (hg : ∀ g < gens.length, S.good (nth gens g []) ∧ S.val (nth gens g []) = a g) (hlen : gens.length = 5)
    {tab : List TRow} (hh : headOk one gens tab = true)
    (hr : rowsOk S.mul gens tab 1 (tab.length - 1) = true)
    {k : ℤ} {p : ℕ} (ha4 : a 4 = k * √(p : ℝ)) (ha3 : a 3 ≠ 0) {d : ℕ} :
    ∀ (q : Poly), PackLean.Formal.PolySemG.WF [p] q → ∀ {z : FE}, tEval S.zero tab k d q = some z →
      S.good z ∧ S.val z = k * a 3 ^ d * pEval [p] q (fun i => a i.val / a 3) := by
  have ht := tab_val hone hone1 hg hh hr
  intro q
  induction q with
  | nil => intro _ z hz; simp only [tEval, Option.some.injEq] at hz; subst hz; simp [S.good_zero, S.val_zero]
  | cons e q ih =>
    intro hq z hz
    rw [PackLean.Formal.PolySemG.WF_cons] at hq
    simp only [tEval] at hz
    split_ifs at hz with hd
    split at hz
    · rename_i t0 t1 z' h0 h1 h2
      simp only [Option.some.injEq] at hz
      subst hz
      obtain ⟨r0, hr0, rv0, re0⟩ := findRow_mem h0
      obtain ⟨r1, hr1, rv1, re1⟩ := findRow_mem h1
      obtain ⟨g0, v0, _⟩ := ht r0 hr0
      obtain ⟨g1, v1, _⟩ := ht r1 hr1
      rw [re0] at g0 v0
      rw [rv0] at v0
      rw [re1] at g1 v1
      rw [rv1] at v1
      obtain ⟨gz, vz⟩ := ih hq.2 h2
      have gs0 := S.good_smul (k * e.2.headD 0) g0
      have gs1 := S.good_smul ((e.2.drop 1).headD 0) g1
      refine ⟨S.good_add gz (S.good_add gs0 gs1), ?_⟩
      rw [S.val_add gz (S.good_add gs0 gs1), S.val_add gs0 gs1, S.val_smul, S.val_smul, v0, v1, vz,
        PackLean.Formal.PolySemG.pEval_cons, fval_two hq.1.2]
      obtain ⟨m0, m1, m2, hm⟩ : ∃ m0 m1 m2, e.1 = [m0, m1, m2] := by
        match e.1, hq.1.1 with
        | [m0, m1, m2], _ => exact ⟨m0, m1, m2, rfl⟩
      rw [hm, monoEval_three]
      simp only [mdeg, nth, hm, List.getD_cons_zero, List.getD_cons_succ] at hd ⊢
      simp only [List.cons_append, List.nil_append, mvalFrom, pow_zero, pow_one, mul_one, ha4]
      have hdd : a 3 ^ d = a 3 ^ (d - (m0 + m1 + m2)) * a 3 ^ m0 * a 3 ^ m1 * a 3 ^ m2 := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      have f0 : ((0 : Fin 3) : ℕ) = 0 := rfl
      have f1 : ((1 : Fin 3) : ℕ) = 1 := rfl
      have f2 : ((2 : Fin 3) : ℕ) = 2 := rfl
      rw [f0, f1, f2, hdd, div_pow, div_pow, div_pow]
      field_simp
      push_cast
      ring
    · simp at hz

/-- **`F(p*) − S₀ G(p*) = 0` from the zero test of the table.** -/
theorem eZeroT_spec {one : FE} (hone : S.good one) (hone1 : S.val one = 1) {gens : List FE} {a : ℕ → ℝ}
    (hg : ∀ g < gens.length, S.good (nth gens g []) ∧ S.val (nth gens g []) = a g) (hlen : gens.length = 5)
    {tab : List TRow} (hh : headOk one gens tab = true)
    (hr : rowsOk S.mul gens tab 1 (tab.length - 1) = true)
    {k : ℤ} (hk : k ≠ 0) {p : ℕ} (ha4 : a 4 = k * √(p : ℝ)) (ha3 : a 3 ≠ 0) {d : ℕ}
    {zK : FE → Bool} (hz : ∀ {x}, S.good x → zK x = true → S.val x = 0)
    {s2 : ℤ} (hs2 : s2 ≠ 0) {s0 : FE} (hs0 : S.good s0) {S0 : ℝ} (hS0 : S.val s0 = s2 * S0)
    {F G : Poly} (hF : PackLean.Formal.PolySemG.WF [p] F) (hG : PackLean.Formal.PolySemG.WF [p] G)
    (h : eZeroT S.mul zK S.zero tab k d s2 s0 F G = true) :
    pEval [p] F (fun i => a i.val / a 3) - S0 * pEval [p] G (fun i => a i.val / a 3) = 0 := by
  unfold eZeroT at h
  split at h
  · rename_i f g hf hg'
    obtain ⟨gf, vf⟩ := tEval_val hone hone1 hg hlen hh hr ha4 ha3 F hF hf
    obtain ⟨gG, vG⟩ := tEval_val hone hone1 hg hlen hh hr ha4 ha3 G hG hg'
    have g1 := S.good_smul s2 gf
    have g2 := S.good_smul (-1) (S.good_mul hs0 gG)
    have h0 := hz (S.good_add g1 g2) h
    rw [S.val_add g1 g2, S.val_smul, S.val_smul, S.val_mul hs0 gG, vf, vG, hS0] at h0
    have hne : (s2 : ℝ) * k * a 3 ^ d ≠ 0 := by
      apply mul_ne_zero (mul_ne_zero (by exact_mod_cast hs2) (by exact_mod_cast hk)) (pow_ne_zero _ ha3)
    have : (s2 : ℝ) * k * a 3 ^ d * (pEval [p] F (fun i => a i.val / a 3) -
        S0 * pEval [p] G (fun i => a i.val / a 3)) = 0 := by
      push_cast at h0; linear_combination h0
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 hne
    · exact h1
  · simp at h

end

#assert_std_axioms PackLean.A12.KTab.tab_val PackLean.A12.KTab.tEval_val PackLean.A12.KTab.eZeroT_spec

end PackLean.A12.KTab
