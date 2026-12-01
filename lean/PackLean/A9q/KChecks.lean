import PackLean.A9q.KData
import PackLean.A9q.Tower
import PackLean.A9q.ConstsX

/-!
# A9q stage 1: the constants of way X in the tower, and their identities

Design: `plan/A9q_dodintet_eq_design.md` §1, §2.4.  Data: `KData.lean` (written by `lean/tools/a9q/export_kdata.py`).
* `s0expr`: s₀ as nested square roots (the form of PR #163, `review/150/dodintet_radicals.py`), and
  **`s0expr_eq`**: `s0expr = 2√2 · c₀` with `c₀` the tower element of `KData.c0`.
* **`c0_pos`**, **`c0_lt_chi`**: `0 < c₀ < c_hi` (`c_hi = PX.cnum / PX.cden`, `ConstsX.lean`).
* **`k_close`**: `|(k − k_r)·p| ≤ 2^−99` at the three corners `p = (0,0,1), (1,1,1), (1,−1,1)` of `D_n`
  (`k_r = PX.kh / PX.kd`).
* **`rot_orth`**: the four rotations `R0, R1, RA, RB` have `RᵀR = I` (exactly, in the tower).
-/

namespace PackLean.A9q.KChecks
open PackLean.A9q.Tower PackLean.A9q.KData

/-! ## Helpers -/

def T.smul (n : Int) (x : T) : T := T.mul (T.ofInt n) x
noncomputable def _root_.PackLean.A9q.KData.KQ.val (x : KQ) : ℝ := x.num.toR / x.den
def nthK (xs : List KQ) (i : Nat) : KQ := xs.getD i ⟨T.ofInt 0, 1⟩

theorem T.toR_smul (n : Int) (x : T) : (T.smul n x).toR = n * x.toR := by
  simp [T.smul, T.toR_mul, T.toR_ofInt]

/-- `b · x < m` from the sign of `m − b·x` -/
theorem lt_of_sgn {x : T} {m b : Int} (h : (T.sub (T.ofInt m) (T.smul b x)).sgn = 1) : (b : ℝ) * x.toR < m := by
  have := T.pos_of_sgn h
  rw [T.toR_sub, T.toR_ofInt, T.toR_smul] at this; linarith

/-! ## `s₀` in square roots and `c₀` -/

noncomputable def s0expr : ℝ :=
  let r5 := √5
  let a := 55247105 / 8961058 + 11907671 / 4480529 * r5
  let t1 := (48351675 + 21592475 * r5) / 17922116
  let t2 := 20942793 / 17922116 + 54619007 / 89610580 * r5
  let t3 := 3949581 / 17922116 - 1345863 / 89610580 * r5
  √2 / 4 * (a + t1 * √(3 * (13 + r5) / 2) - t2 * √((35 + 9 * r5) / 2) - t3 * √((15 + 3 * r5) / 2))

theorem C1_toR : C1.toR = 3 * (13 + √5) / 2 := by simp [C1, Zp.toR, phi]; ring
theorem C3_toR : C3.toR = (15 + 3 * √5) / 2 := by simp [C3, Zp.toR, phi]; ring

theorem c0_den : (nthK c0 0).den = 1075326960 := rfl

theorem s0expr_eq : s0expr = 2 * √2 * (nthK c0 0).val := by
  have h1 : √(3 * (13 + √5) / 2) = √C1.toR := by rw [C1_toR]
  have h3 : √((15 + 3 * √5) / 2) = √C3.toR := by rw [C3_toR]
  have h5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : √((35 + 9 * √5) / 2) = √C1.toR * √C3.toR / 3 := by
    rw [← Real.sqrt_mul C1_pos.le, C1_toR, C3_toR]
    rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [← Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 9)]
    congr 1; linear_combination (-(9 : ℝ) / 36) * h5
  simp only [s0expr, KQ.val, nthK, c0, List.getD_cons_zero, T.toR, L1.toR]
  rw [h1, h2, h3]
  generalize √C1.toR = s1
  generalize √C3.toR = s3
  simp only [Zp.toR, phi]
  push_cast
  ring

/-! ## `0 < c₀ < c_hi` -/

theorem c0_pos : 0 < (nthK c0 0).val := by
  unfold KQ.val
  have : ((nthK c0 0).num).sgn = 1 := by decide +kernel
  have hp := T.pos_of_sgn this
  have : (0 : ℝ) < (nthK c0 0).den := by rw [c0_den]; norm_num
  positivity

theorem c0_lt_chi : (nthK c0 0).val < (PX.cnum : ℝ) / PX.cden := by
  have h : (T.sub (T.ofInt (PX.cnum * 1075326960)) (T.smul PX.cden (nthK c0 0).num)).sgn = 1 := by decide +kernel
  have := lt_of_sgn h
  unfold KQ.val; rw [c0_den]
  have hc : (0 : ℝ) < PX.cden := by norm_num [PX, PackLean.D45DT.P]
  rw [div_lt_div_iff₀ (by norm_num) hc]
  push_cast at this ⊢; linarith

/-! ## `|(k − k_r)·p| ≤ 2^−99` on `D_n` -/

/-- `k_r` as integers over `2^100` (`PX.kh`, `PX.kd = 2^100`) -/
def KR : List Int := [-407020237885884337968703492521, 1269097195048369329157194655351, 228080413816937093573837092263]
theorem KR_eq : KR = PX.kh := rfl
theorem KD_eq : PX.kd = 2 ^ 100 := rfl

/-- `Dk · 2^100 · (k_i − k_{r,i})` in the tower (`Dk = 1075326960`, the denominator of `KData.k`) -/
def kdiff (i : Nat) : T := T.sub (T.smul (2 ^ 100) (nthK k i).num) (T.ofInt (KR.getD i 0 * 1075326960))

def kform (x y : Int) : T := T.add (T.add (T.smul x (kdiff 0)) (T.smul y (kdiff 1))) (kdiff 2)

/-- the bound `2·Dk` (= `Dk·2^100·2^−99`) at a corner -/
def cornerOk (x y : Int) : Bool :=
  (T.sub (T.ofInt (2 * 1075326960)) (kform x y)).sgn != -1 && (T.add (T.ofInt (2 * 1075326960)) (kform x y)).sgn != -1

theorem corners_ok : cornerOk 0 0 = true ∧ cornerOk 1 1 = true ∧ cornerOk 1 (-1) = true := by decide +kernel

noncomputable def kv (i : Nat) : ℝ := (nthK k i).val
noncomputable def krv (i : Nat) : ℝ := (KR.getD i 0 : ℝ) / 2 ^ 100
/-- `(k − k_r)·(x, y, 1)` -/
noncomputable def eform (x y : ℝ) : ℝ := (kv 0 - krv 0) * x + (kv 1 - krv 1) * y + (kv 2 - krv 2)

theorem k_den (i : Nat) (hi : i < 3) : (nthK k i).den = 1075326960 := by
  interval_cases i <;> rfl

theorem kdiff_toR (i : Nat) (hi : i < 3) : (kdiff i).toR = 1075326960 * 2 ^ 100 * (kv i - krv i) := by
  simp only [kdiff, T.toR_sub, T.toR_smul, T.toR_ofInt, kv, krv, KQ.val, k_den i hi]
  push_cast; field_simp; ring

theorem kform_toR (x y : Int) : (kform x y).toR = 1075326960 * 2 ^ 100 * eform x y := by
  simp only [kform, T.toR_add, T.toR_smul, kdiff_toR 0 (by norm_num), kdiff_toR 1 (by norm_num),
    kdiff_toR 2 (by norm_num), eform]
  ring

theorem corner_bound {x y : Int} (h : cornerOk x y = true) : |eform x y| ≤ 1 / 2 ^ 99 := by
  simp only [cornerOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  have h1 := T.nonneg_of_sgn h.1
  have h2 := T.nonneg_of_sgn h.2
  rw [T.toR_sub, T.toR_ofInt, kform_toR] at h1
  rw [T.toR_add, T.toR_ofInt, kform_toR] at h2
  push_cast at h1 h2
  rw [abs_le]; constructor <;> nlinarith [show (0 : ℝ) < 2 ^ 99 by positivity]

/-- **`k_close`**: on `D_n = {|y| ≤ x ≤ 1}`, `|(k − k_r)·(x, y, 1)| ≤ 2^−99` -/
theorem k_close {x y : ℝ} (hy : |y| ≤ x) (hx : x ≤ 1) : |eform x y| ≤ 1 / 2 ^ 99 := by
  obtain ⟨c0, c1, c2⟩ := corners_ok
  have e0 := corner_bound c0; have e1 := corner_bound c1; have e2 := corner_bound c2
  push_cast at e0 e1 e2
  have hyx := abs_le.1 hy
  -- (x, y) = (1 − x)(0, 0) + ((x + y)/2)(1, 1) + ((x − y)/2)(1, −1)
  have hc : eform x y = (1 - x) * eform 0 0 + (x + y) / 2 * eform 1 1 + (x - y) / 2 * eform 1 (-1) := by
    simp only [eform]; ring
  rw [hc]
  have w0 : 0 ≤ 1 - x := by linarith
  have w1 : 0 ≤ (x + y) / 2 := by linarith
  have w2 : 0 ≤ (x - y) / 2 := by linarith
  calc |(1 - x) * eform 0 0 + (x + y) / 2 * eform 1 1 + (x - y) / 2 * eform 1 (-1)|
      ≤ (1 - x) * |eform 0 0| + (x + y) / 2 * |eform 1 1| + (x - y) / 2 * |eform 1 (-1)| := by
        refine (abs_add_le _ _).trans ?_
        refine add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_ <;>
          rw [abs_mul, abs_of_nonneg (by assumption)]
    _ ≤ (1 - x) * (1 / 2 ^ 99) + (x + y) / 2 * (1 / 2 ^ 99) + (x - y) / 2 * (1 / 2 ^ 99) := by
        gcongr
    _ = 1 / 2 ^ 99 := by ring

/-! ## The rotations are orthogonal (Bool, exactly in the tower; the real statement is for stage 2) -/

def entry (R : List KQ) (i j : Nat) : T := (nthK R (3 * i + j)).num
def orthOk (R : List KQ) : Bool :=
  let d := (nthK R 0).den
  (R.all fun x => x.den == d) && R.length == 9 &&
  [0, 1, 2].all fun i => [0, 1, 2].all fun j =>
    decide (T.add (T.add (T.mul (entry R 0 i) (entry R 0 j)) (T.mul (entry R 1 i) (entry R 1 j)))
      (T.mul (entry R 2 i) (entry R 2 j)) = T.ofInt (if i = j then (d : Int) ^ 2 else 0))

theorem rot_orth : orthOk R0 = true ∧ orthOk R1 = true ∧ orthOk RA = true ∧ orthOk RB = true := by decide +kernel

end PackLean.A9q.KChecks
