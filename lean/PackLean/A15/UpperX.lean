import PackLean.A15.UpperData
import PackLean.A15.ConstsX
import PackLean.Formal.TetintCase

/-!
# A15 stage 3: exact upper-bound configuration -- `Fits tet tet 2 s0X`

Design notes §18 (`UpperX` of §7) (`plan/A15_design.md`, authors' working notes). Data in `UpperData` (`lean/tools/a15/export_upper.py`,
built in the same way as S5 of stage 0). Piece 1 has the rotation `qrot q` (q is the quaternion of the centre T_S, an integer polynomial `qW` in g) and the translation
t1 = T1/(dT·|q|²); piece 2 has the identity and the translation t2 = T2/d2; the separating plane has normal (99, 99, 100).

The rows (32 container rows, 16 separating rows) are restated as `row1`, `row2`, `sepU` ≤ 0, polynomials in g multiplied by positive numbers,
and checked by a cofactor (rows equal to 0, `cofOk`) or by the upper end of `gIv` (negative rows), in one `decide +kernel` (`upper_ok`).
Equality with the real rows (`key1`, `key2`, `keyS`) is by `field_simp` and `ring`, with the values of q, T1, T2, Ŝ kept symbolic.
-/

namespace PackLean.A15

open PackLean.Formal PackLean.Formal.PolyLP PackLean.Formal.TetintFar PackLean.Formal.TetintCase
open PackLean.Formal.Polytope (dot)
open PackLean.Formal.TetSep (bT)
open PackLean.D40 (nth bvec vt)
open PackLean.A12 PackLean.A15.ConstsData PackLean.A15.UpperData

/-! ## 1. Bool side -/

def qq (j : Nat) : UP := nth qW j []
def t1U (i : Nat) : UP := nth T1 i []
def t2U (i : Nat) : UP := nth T2 i []

/-- Numerator N of |q|². -/
def NpU : UP := upAdd (upAdd (upMul (qq 0) (qq 0)) (upMul (qq 1) (qq 1)))
  (upAdd (upMul (qq 2) (qq 2)) (upMul (qq 3) (qq 3)))

/-- Components of N·qrot q (numerators of `TetintCase.qrot`). -/
def MpU (i j : Nat) : UP :=
  let w := qq 0; let a := qq 1; let b := qq 2; let c := qq 3
  match i, j with
  | 0, 0 => upAdd (upAdd (upMul w w) (upMul a a)) (upNeg (upAdd (upMul b b) (upMul c c)))
  | 0, 1 => upSmul 2 (upAdd (upMul a b) (upNeg (upMul w c)))
  | 0, 2 => upSmul 2 (upAdd (upMul a c) (upMul w b))
  | 1, 0 => upSmul 2 (upAdd (upMul a b) (upMul w c))
  | 1, 1 => upAdd (upAdd (upMul w w) (upMul b b)) (upNeg (upAdd (upMul a a) (upMul c c)))
  | 1, 2 => upSmul 2 (upAdd (upMul b c) (upNeg (upMul w a)))
  | 2, 0 => upSmul 2 (upAdd (upMul a c) (upNeg (upMul w b)))
  | 2, 1 => upSmul 2 (upAdd (upMul b c) (upMul w a))
  | _, _ => upAdd (upAdd (upMul w w) (upMul c c)) (upNeg (upAdd (upMul a a) (upMul b b)))

def bI (f i : Nat) : Int := nth (nth bvec f []) i 0
def vI (l j : Nat) : Int := nth (nth vt l []) j 0
def nI (i : Nat) : Int := nth [99, 99, 100] i 0

/-- Sum of 3 terms. -/
def sum3 (F : Nat → UP) : UP := upAdd (F 0) (upAdd (F 1) (F 2))

/-- Vertex l of piece 1 and face f (times 2·SD·dT·N). -/
def row1 (l f : Nat) : UP :=
  upAdd (upSmul (SD * dT) (sum3 fun i => sum3 fun j => upSmul (bI f i * vI l j) (MpU i j)))
    (upAdd (upSmul (2 * SD) (sum3 fun i => upSmul (bI f i) (t1U i))) (upSmul (-dT) (upMul SUP NpU)))

/-- Vertex l of piece 2 and face f (times 2·SD·d2). -/
def row2 (l f : Nat) : UP :=
  upAdd [SD * d2 * (bI f 0 * vI l 0 + bI f 1 * vI l 1 + bI f 2 * vI l 2)]
    (upAdd (upSmul (2 * SD) (sum3 fun i => upSmul (bI f i) (t2U i))) (upSmul (-d2) SUP))

/-- Separating plane: vertex i of piece 1 and vertex j of piece 2 (times 2·dT·d2·N). -/
def sepU (i j : Nat) : UP :=
  upAdd (upAdd (upSmul (d2 * dT) (sum3 fun k => sum3 fun m => upSmul (nI k * vI i m) (MpU k m)))
      (upSmul (2 * d2) (sum3 fun k => upSmul (nI k) (t1U k))))
    (upNeg (upMul NpU (upAdd [dT * d2 * (nI 0 * vI j 0 + nI 1 * vI j 1 + nI 2 * vI j 2)]
      (upSmul (2 * dT) (sum3 fun k => upSmul (nI k) (t2U k))))))

/-- Value ≤ 0: zero by a cofactor, or upper end of `gIv` ≤ 0. -/
def npOk (a w : UP) : Bool := cofOk a w || decide ((gIv a).2 ≤ 0)

def upperOk : Bool :=
  decide (0 < (gIv NpU).1) &&
  (List.range 4).all fun x => (List.range 4).all fun y =>
    npOk (row1 x y) (nth (nth W1 x []) y []) && npOk (row2 x y) (nth (nth W2 x []) y []) &&
    npOk (sepU x y) (nth (nth WS x []) y [])

set_option maxRecDepth 100000 in
theorem upper_ok : upperOk = true := by decide +kernel

/-! ## 2. Real side -/

theorem np_spec {a w : UP} (h : npOk a w = true) : upEval a gX ≤ 0 := by
  simp only [npOk, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact (cof_zero h).le
  · have hs := (gIv_spec a).2
    have hD : (0 : ℝ) < (gD : ℝ) ^ a.length := pow_pos gD_pos _
    have : (gD : ℝ) ^ a.length * upEval a gX ≤ 0 := le_trans hs (by exact_mod_cast h)
    nlinarith

noncomputable section

/-- Value of q (kept symbolic). -/
def qv (j : Nat) : ℝ := upEval (qq j) gX
def NX : ℝ := qv 0 ^ 2 + qv 1 ^ 2 + qv 2 ^ 2 + qv 3 ^ 2

theorem NX_eq : upEval NpU gX = NX := by
  simp only [NpU, upEval_add, upEval_mul, NX, qv]; ring

theorem NX_pos : 0 < NX := by
  have h := upper_ok
  simp only [upperOk, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← NX_eq]; exact gIv_pos h.1

def A1 : M3 := qrot (qv 0) (qv 1) (qv 2) (qv 3)
def t1X : E3 := !₂[upEval (t1U 0) gX / (dT * NX), upEval (t1U 1) gX / (dT * NX),
  upEval (t1U 2) gX / (dT * NX)]
def t2X : E3 := !₂[upEval (t2U 0) gX / d2, upEval (t2U 1) gX / d2, upEval (t2U 2) gX / d2]
def nX : E3 := !₂[99, 99, 100]

theorem ok_at {x y : ℕ} (hx : x < 4) (hy : y < 4) :
    npOk (row1 x y) (nth (nth W1 x []) y []) = true ∧ npOk (row2 x y) (nth (nth W2 x []) y []) = true ∧
    npOk (sepU x y) (nth (nth WS x []) y []) = true := by
  have h := upper_ok
  simp only [upperOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact ⟨(h.2 x hx y hy).1.1, (h.2 x hx y hy).1.2, (h.2 x hx y hy).2⟩

theorem MpU_val (i j : Fin 3) : upEval (MpU i j) gX = NX * qrot (qv 0) (qv 1) (qv 2) (qv 3) i j := by
  have hN : upEval (qq 0) gX ^ 2 + upEval (qq 1) gX ^ 2 + upEval (qq 2) gX ^ 2 +
    upEval (qq 3) gX ^ 2 ≠ 0 := NX_pos.ne'
  fin_cases i <;> fin_cases j <;>
    simp [MpU, qrot, upEval_add, upEval_mul, upEval_smul, upEval_neg, NX, qv] <;>
    field_simp <;> ring

set_option maxHeartbeats 4000000 in
theorem rows1 : ∀ l < 4, ∀ f, dot (bT f) (mv A1 (VD l) + t1X) ≤ s0X / 2 := by
  intro l hl f
  have hN := NX_pos
  have hN' := NX_pos.ne'
  have hSD : (SD : ℝ) ≠ 0 := by unfold SD; norm_num
  have hdT : (dT : ℝ) ≠ 0 := by unfold dT; norm_num
  have hU := np_spec (ok_at hl f.isLt).1
  have hm := MpU_val
  have key : upEval (row1 l f) gX = (2 * SD * dT * NX) * (dot (bT f) (mv A1 (VD l) + t1X) - s0X / 2) := by
    have h00 := hm 0 0; have h01 := hm 0 1; have h02 := hm 0 2
    have h10 := hm 1 0; have h11 := hm 1 1; have h12 := hm 1 2
    have h20 := hm 2 0; have h21 := hm 2 1; have h22 := hm 2 2
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at h00 h01 h02 h10 h11 h12 h20 h21 h22
    interval_cases l <;> fin_cases f <;>
      simp [row1, sum3, bI, vI, nth, bvec, vt, upEval_add, upEval_mul, upEval_smul, A1, t1X, VD, vtR,
        dot, bT, mv_apply, Fin.sum_univ_three, s0X, NX_eq, h00, h01, h02, h10, h11, h12, h20, h21, h22] <;>
      field_simp <;> ring
  have hpos : 0 < 2 * (SD : ℝ) * dT * NX := by unfold SD dT; positivity
  by_contra hc
  push_neg at hc
  have := mul_pos hpos (sub_pos.2 hc)
  linarith

set_option maxHeartbeats 4000000 in
theorem rows2 : ∀ l < 4, ∀ f, dot (bT f) (mv (1 : M3) (VD l) + t2X) ≤ s0X / 2 := by
  intro l hl f
  have hSD : (SD : ℝ) ≠ 0 := by unfold SD; norm_num
  have hd2 : (d2 : ℝ) ≠ 0 := by unfold d2; norm_num
  have hU := np_spec (ok_at hl f.isLt).2.1
  have key : upEval (row2 l f) gX = (2 * SD * d2) * (dot (bT f) (mv (1 : M3) (VD l) + t2X) - s0X / 2) := by
    interval_cases l <;> fin_cases f <;>
      simp [row2, sum3, bI, vI, nth, bvec, vt, upEval_add, upEval_smul, t2X, VD, vtR,
        dot, bT, mv_apply, Fin.sum_univ_three, Matrix.one_apply, s0X] <;>
      field_simp <;> ring
  have hpos : 0 < 2 * (SD : ℝ) * d2 := by unfold SD d2; positivity
  by_contra hc
  push_neg at hc
  have := mul_pos hpos (sub_pos.2 hc)
  linarith

set_option maxHeartbeats 4000000 in
theorem sepX : ∀ l < 4, ∀ l' < 4,
    dot nX (mv A1 (VD l) + t1X) ≤ dot nX (mv (1 : M3) (VD l') + t2X) := by
  intro l hl l' hl'
  have hN := NX_pos
  have hN' := NX_pos.ne'
  have hdT : (dT : ℝ) ≠ 0 := by unfold dT; norm_num
  have hd2 : (d2 : ℝ) ≠ 0 := by unfold d2; norm_num
  have hU := np_spec (ok_at hl hl').2.2
  have hm := MpU_val
  have key : upEval (sepU l l') gX =
      (2 * dT * d2 * NX) * (dot nX (mv A1 (VD l) + t1X) - dot nX (mv (1 : M3) (VD l') + t2X)) := by
    have h00 := hm 0 0; have h01 := hm 0 1; have h02 := hm 0 2
    have h10 := hm 1 0; have h11 := hm 1 1; have h12 := hm 1 2
    have h20 := hm 2 0; have h21 := hm 2 1; have h22 := hm 2 2
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at h00 h01 h02 h10 h11 h12 h20 h21 h22
    interval_cases l <;> interval_cases l' <;>
      simp [sepU, sum3, nI, vI, nth, vt, upEval_add, upEval_mul, upEval_smul, upEval_neg, A1, t1X, t2X,
        nX, VD, vtR, dot, mv_apply, Fin.sum_univ_three, Matrix.one_apply, NX_eq,
        h00, h01, h02, h10, h11, h12, h20, h21, h22] <;>
      field_simp <;> ring
  have hpos : 0 < 2 * (dT : ℝ) * d2 * NX := by unfold dT d2; positivity
  by_contra hc
  push_neg at hc
  have := mul_pos hpos (sub_pos.2 hc)
  linarith

theorem nX_ne : nX ≠ 0 := by
  intro h
  have := congrArg (fun v : E3 => v 2) h
  simp [nX] at this

/-- **Upper bound**: 2 unit regular tetrahedra fit in a regular tetrahedron of edge s0X. -/
theorem upperX : Fits tet tet 2 s0X :=
  upper_of_sep (qrot_SO (by have := NX_pos; unfold NX at this; exact this)) (one_mem _) nX_ne
    s0X_pos rows1 rows2 sepX

end

end PackLean.A15
