import PackLean.A12.KExt
import PackLean.A9q.TowerSem

/-!
# A12 F5: brackets of `K = ℤ[γ]/(f)` and the sign `ksgn : FE → Option Int`

Design: `plan/A12_design.md` §5 F5 and F4 (W2 of the review A12r: a sign is returned only when it is known).

* `brkOkK sqb gl gh D k`: for `γ ∈ [gl/D, gh/D]`, `0 ≤ gl`, entry `i` of `sqb` brackets `2^k γ^i`
  (checked as `lo·Dⁱ ≤ 2^k glⁱ`, `2^k ghⁱ ≤ hi·Dⁱ`; `γ ↦ γⁱ` is monotone on `γ ≥ 0`, design M8).
* `brk_K`: then `loHi sqb` brackets `2^k · value` of every good coefficient of `KS`.
* `sgn_of_brk`: a positive lower end gives a positive value (any `CSem`).
* `ksgn`: `some 0` if all coordinates are `0`, `some 1` / `some (-1)` if the bracket decides, else `none`.
-/

namespace PackLean.A12

open PackLean.D28 (FE loHi)
open PackLean.A9q.PolySemT (CSem)
open PackLean.A9q.Tower (SignOk)
open PackLean.A9q.TowerSem (dotR loFoldB)

/-! ## Brackets for any `CSem` -/

theorem pos_of_brk {S : CSem} {sqb : List (ℤ × ℤ)} {K : ℝ} (hb : S.Brk sqb K) (hK : 0 < K) {c : FE}
    (hc : S.good c) (h : 0 < (loHi sqb c).1) : 0 < S.val c := by
  have h1 := (hb hc).1
  have : (0 : ℝ) < (loHi sqb c).1 := by exact_mod_cast h
  have : 0 < K * S.val c := by linarith
  exact pos_of_mul_pos_right this hK.le

theorem neg_of_brk {S : CSem} {sqb : List (ℤ × ℤ)} {K : ℝ} (hb : S.Brk sqb K) (hK : 0 < K) {c : FE}
    (hc : S.good c) (h : (loHi sqb c).2 < 0) : S.val c < 0 := by
  have h1 := (hb hc).2
  have : ((loHi sqb c).2 : ℝ) < 0 := by exact_mod_cast h
  have : K * S.val c < 0 := by linarith
  exact neg_of_mul_neg_right this hK.le

/-! ## The bracket of `1, γ, γ², …` -/

/-- `[1, γ, …, γ^(n-1)]`. -/
noncomputable def pows (γ : ℝ) (n : Nat) : List ℝ := (List.range n).map (γ ^ ·)

theorem pows_succ (γ : ℝ) (n : Nat) : pows γ (n + 1) = 1 :: (pows γ n).map (γ * ·) := by
  simp only [pows, List.range_succ_eq_map, List.map_cons, List.map_map, pow_zero]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [pow_succ, mul_comm]

theorem dotR_map_mul (γ : ℝ) : ∀ (a : List ℤ) (β : List ℝ), dotR a (β.map (γ * ·)) = γ * dotR a β
  | [], β => by cases β <;> simp [dotR]
  | _ :: _, [] => by simp [dotR]
  | x :: a, b :: β => by
    simp only [List.map_cons, dotR, dotR_map_mul γ a β]; ring

theorem upEval_eq_dotR (γ : ℝ) : ∀ (a : UP), upEval a γ = dotR a (pows γ a.length)
  | [] => by simp [pows, dotR]
  | x :: a => by
    rw [upEval_cons, List.length_cons, pows_succ, dotR, dotR_map_mul, upEval_eq_dotR γ a]; ring

theorem length_pows (γ : ℝ) (n : Nat) : (pows γ n).length = n := by simp [pows]

theorem getD_pows (γ : ℝ) {n i : Nat} (hi : i < n) : (pows γ n).getD i 0 = γ ^ i := by
  simp [pows, hi]

/-- The Bool check of the bracket of the basis values `2^k γⁱ` from `γ ∈ [gl/D, gh/D]`, `0 ≤ gl`. -/
def brkOkK (sqb : List (ℤ × ℤ)) (gl gh D : ℤ) (k : ℕ) : Bool :=
  decide (0 < D) && decide (0 ≤ gl) &&
  (List.range sqb.length).all fun i =>
    decide ((sqb.getD i (0, 0)).1 * D ^ i ≤ 2 ^ k * gl ^ i) &&
    decide (2 ^ k * gh ^ i ≤ (sqb.getD i (0, 0)).2 * D ^ i)

theorem brk_K {f : UP} {γ : ℝ} {hf : upEval f γ = 0} {hm : monicOk f = true}
    {sqb : List (ℤ × ℤ)} {gl gh D : ℤ} {k : ℕ} (hl : sqb.length = f.length - 1)
    (hok : brkOkK sqb gl gh D k = true) (hγ : γ ∈ Set.Icc ((gl : ℝ) / D) ((gh : ℝ) / D)) :
    (KS f γ hf hm).Brk sqb ((2 : ℝ) ^ k) := by
  simp only [brkOkK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨hD, hgl⟩, hall⟩ := hok
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hgl' : (0 : ℝ) ≤ gl := by exact_mod_cast hgl
  have hlo : (gl : ℝ) / D ≤ γ := hγ.1
  have hhi : γ ≤ (gh : ℝ) / D := hγ.2
  have h0 : (0 : ℝ) ≤ (gl : ℝ) / D := by positivity
  intro c hc
  rw [KS_good] at hc
  change ((loHi sqb c).1 : ℝ) ≤ 2 ^ k * upEval c γ ∧ 2 ^ k * upEval c γ ≤ (loHi sqb c).2
  have hb : ∀ i, i < (pows γ c.length).length →
      ((sqb.getD i (0, 0)).1 : ℝ) ≤ 2 ^ k * (pows γ c.length).getD i 0 ∧
        2 ^ k * (pows γ c.length).getD i 0 ≤ (sqb.getD i (0, 0)).2 := by
    intro i hi
    rw [length_pows] at hi
    rw [getD_pows γ hi]
    obtain ⟨a1, a2⟩ := hall i (by omega)
    have a1' : ((sqb.getD i (0, 0)).1 : ℝ) * (D : ℝ) ^ i ≤ 2 ^ k * (gl : ℝ) ^ i := by exact_mod_cast a1
    have a2' : 2 ^ k * (gh : ℝ) ^ i ≤ ((sqb.getD i (0, 0)).2 : ℝ) * (D : ℝ) ^ i := by exact_mod_cast a2
    have hDi : (0 : ℝ) < (D : ℝ) ^ i := by positivity
    have p1 : ((gl : ℝ) / D) ^ i ≤ γ ^ i := pow_le_pow_left₀ h0 hlo i
    have p2 : γ ^ i ≤ ((gh : ℝ) / D) ^ i := pow_le_pow_left₀ (h0.trans hlo) hhi i
    rw [div_pow] at p1 p2
    rw [div_le_iff₀ hDi] at p1
    rw [le_div_iff₀ hDi] at p2
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    constructor
    · have : ((sqb.getD i (0, 0)).1 : ℝ) * (D : ℝ) ^ i ≤ 2 ^ k * γ ^ i * (D : ℝ) ^ i := by nlinarith
      exact le_of_mul_le_mul_right this hDi
    · have : 2 ^ k * γ ^ i * (D : ℝ) ^ i ≤ ((sqb.getD i (0, 0)).2 : ℝ) * (D : ℝ) ^ i := by nlinarith
      exact le_of_mul_le_mul_right this hDi
  have h := loFoldB ((2 : ℝ) ^ k) c sqb (pows γ c.length) (by rw [length_pows])
    (by rw [length_pows, hl, hc]) hb (0, 0) 0 (by simp) (by simp)
  rw [PackLean.Formal.PolySemG.loHi_eq, upEval_eq_dotR]
  simpa using h

/-! ## The sign in `K` -/

/-- The sign of an element of `K`, when it is known (`sqb` brackets `2^k ·` value). -/
def ksgn (sqb : List (ℤ × ℤ)) (a : FE) : Option Int :=
  if upIsZero a then some 0
  else if 0 < (loHi sqb a).1 then some 1
  else if (loHi sqb a).2 < 0 then some (-1)
  else none

/-- **The sign rule of `K`** (any `CSem` whose value of a zero list is `0`). -/
theorem ksgn_spec {S : CSem} {sqb : List (ℤ × ℤ)} {K : ℝ} (hb : S.Brk sqb K) (hK : 0 < K)
    (hz : ∀ a, upIsZero a = true → S.val a = 0)
    {a : FE} (ha : S.good a) {s : Int} (h : ksgn sqb a = some s) : SignOk s (S.val a) := by
  unfold ksgn at h
  split_ifs at h with h1 h2 h3 <;> simp only [Option.some.injEq] at h <;> subst h
  · exact Or.inr (Or.inl ⟨rfl, hz a h1⟩)
  · exact Or.inl ⟨rfl, pos_of_brk hb hK ha h2⟩
  · exact Or.inr (Or.inr ⟨rfl, neg_of_brk hb hK ha h3⟩)

theorem KS_zero {f : UP} {γ : ℝ} {hf : upEval f γ = 0} {hm : monicOk f = true} (a : FE)
    (h : upIsZero a = true) : (KS f γ hf hm).val a = 0 := upEval_of_isZero h γ

#assert_std_axioms PackLean.A12.brk_K PackLean.A12.ksgn_spec

end PackLean.A12
