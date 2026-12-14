import PackLean.NS5L.Pr3l1Near
import PackLean.NS5L.Pr3l1ImgD.Run
import PackLean.NS5L.Pr3Img

/-!
# NS5L 段 4：pr3 の近傍の葉 N を管の座標へ移す（L8・L9、2026-12-06）

設計 `plan/NS5L_design.md` 26 節。`Pr3Img`（pr3l3）の写しで、違いは 3 つ。

* `q* = (1, 0, 0, Zc)` は正確（根の箱なし）。駒の対称は単位の四元数 `eₘ`、`P ≈ p·I`（`Pr3l1ImgCore.nearMatOk1`）。
* L8 は `2000 |Vᵢ| ≤ 99 V₀` まで詰める（管の箱 `‖u‖∞ ≤ 52/1000` に入れるため）。
* L9：`q* ⊗ (1, v) = q* ⊗ (1, 0, 0, z) ⊗ (1, u₁, u₂, 0)`（`z = v₃`、`u = [1 −z; z 1]⁻¹ (v₁, v₂)`）で
  `T1.near_tube` へ。`eₘ` の回転は `diag(dₘ)`（`dₘ = ε·(1, ±1, ±1)`、`ε·diag(dₘ)` は駒の対称）なので、
  並進を `ε` 倍して頂点の像の条件に直す。
-/

namespace PackLean.NS5L.T1

open Real PackLean.Formal PackLean.NS5L
open PackLean.NS5L.Core
open PackLean.Formal.PolyLP (M3 mv mv_apply)
open scoped Pointwise

noncomputable section

/-! ## 1. L8 の算術（符号の組なし、`0.0495` まで） -/

theorem near_exact1 {Pr : ℕ → ℕ → ℝ} {V0 V1 V2 V3 U0 U1 U2 U3 : ℝ}
    (e0 : U0 = Pr 0 0 * V0 + Pr 0 1 * V1 + Pr 0 2 * V2 + Pr 0 3 * V3)
    (e1 : U1 = Pr 1 0 * V0 + Pr 1 1 * V1 + Pr 1 2 * V2 + Pr 1 3 * V3)
    (e2 : U2 = Pr 2 0 * V0 + Pr 2 1 * V1 + Pr 2 2 * V2 + Pr 2 3 * V3)
    (e3 : U3 = Pr 3 0 * V0 + Pr 3 1 * V1 + Pr 3 2 * V2 + Pr 3 3 * V3)
    (hp : 0 < Pr 0 0)
    (hP : ∀ i j, i < 4 → j < 4 → |Pr i j - (if i = j then Pr 0 0 else 0)| ≤ Pr 0 0 / 1000000)
    (h0 : 0 < U0) (h1 : |1000 * U1| < 49 * U0) (h2 : |1000 * U2| < 49 * U0)
    (h3 : |1000 * U3| < 49 * U0) :
    0 < V0 ∧ 2000 * |V1| ≤ 99 * V0 ∧ 2000 * |V2| ≤ 99 * V0 ∧ 2000 * |V3| ≤ 99 * V0 := by
  obtain ⟨p, hpe⟩ : ∃ p, p = Pr 0 0 := ⟨_, rfl⟩
  rw [← hpe] at hp hP e0
  have off : ∀ i j, i < 4 → j < 4 → i ≠ j → ∀ v : ℝ,
      -(p / 1000000 * |v|) ≤ Pr i j * v ∧ Pr i j * v ≤ p / 1000000 * |v| := by
    intro i j hi hj hij v
    have := hP i j hi hj
    rw [if_neg hij, sub_zero] at this
    have h := mul_le_mul_of_nonneg_right this (abs_nonneg v)
    rw [← abs_mul] at h
    exact abs_le.1 h
  have dg : ∀ i, i < 4 → ∀ v : ℝ,
      -(p / 1000000 * |v|) ≤ (Pr i i - p) * v ∧ (Pr i i - p) * v ≤ p / 1000000 * |v| := by
    intro i hi v
    have := hP i i hi hi
    rw [if_pos rfl] at this
    have h := mul_le_mul_of_nonneg_right this (abs_nonneg v)
    rw [← abs_mul] at h
    exact abs_le.1 h
  have B01 := off 0 1 (by norm_num) (by norm_num) (by norm_num) V1
  have B02 := off 0 2 (by norm_num) (by norm_num) (by norm_num) V2
  have B03 := off 0 3 (by norm_num) (by norm_num) (by norm_num) V3
  have B10 := off 1 0 (by norm_num) (by norm_num) (by norm_num) V0
  have B12 := off 1 2 (by norm_num) (by norm_num) (by norm_num) V2
  have B13 := off 1 3 (by norm_num) (by norm_num) (by norm_num) V3
  have B20 := off 2 0 (by norm_num) (by norm_num) (by norm_num) V0
  have B21 := off 2 1 (by norm_num) (by norm_num) (by norm_num) V1
  have B23 := off 2 3 (by norm_num) (by norm_num) (by norm_num) V3
  have B30 := off 3 0 (by norm_num) (by norm_num) (by norm_num) V0
  have B31 := off 3 1 (by norm_num) (by norm_num) (by norm_num) V1
  have B32 := off 3 2 (by norm_num) (by norm_num) (by norm_num) V2
  have D1 := dg 1 (by norm_num) V1
  have D2 := dg 2 (by norm_num) V2
  have D3 := dg 3 (by norm_num) V3
  have n0 : 0 ≤ p * |V0| := mul_nonneg hp.le (abs_nonneg _)
  have n1 : 0 ≤ p * |V1| := mul_nonneg hp.le (abs_nonneg _)
  have n2 : 0 ≤ p * |V2| := mul_nonneg hp.le (abs_nonneg _)
  have n3 : 0 ≤ p * |V3| := mul_nonneg hp.le (abs_nonneg _)
  obtain ⟨l1, u1⟩ := abs_lt.1 h1
  obtain ⟨l2, u2⟩ := abs_lt.1 h2
  obtain ⟨l3, u3⟩ := abs_lt.1 h3
  have c1 : 1000 * (p * |V1|) <
      49 * (p * V0) + 1049 / 1000000 * (p * |V0| + p * |V1| + p * |V2| + p * |V3|) := by
    rcases abs_cases V1 with ⟨e, -⟩ | ⟨e, -⟩
    · have hm : p * |V1| = p * V1 := by rw [e]
      linarith [B01.1, B01.2, B02.1, B02.2, B03.1, B03.2, B10.1, B10.2, D1.1, D1.2, B12.1, B12.2,
        B13.1, B13.2]
    · have hm : p * |V1| = p * -V1 := by rw [e]
      linarith [B01.1, B01.2, B02.1, B02.2, B03.1, B03.2, B10.1, B10.2, D1.1, D1.2, B12.1, B12.2,
        B13.1, B13.2]
  have c2 : 1000 * (p * |V2|) <
      49 * (p * V0) + 1049 / 1000000 * (p * |V0| + p * |V1| + p * |V2| + p * |V3|) := by
    rcases abs_cases V2 with ⟨e, -⟩ | ⟨e, -⟩
    · have hm : p * |V2| = p * V2 := by rw [e]
      linarith [B01.1, B01.2, B02.1, B02.2, B03.1, B03.2, B20.1, B20.2, D2.1, D2.2, B21.1, B21.2,
        B23.1, B23.2]
    · have hm : p * |V2| = p * -V2 := by rw [e]
      linarith [B01.1, B01.2, B02.1, B02.2, B03.1, B03.2, B20.1, B20.2, D2.1, D2.2, B21.1, B21.2,
        B23.1, B23.2]
  have c3 : 1000 * (p * |V3|) <
      49 * (p * V0) + 1049 / 1000000 * (p * |V0| + p * |V1| + p * |V2| + p * |V3|) := by
    rcases abs_cases V3 with ⟨e, -⟩ | ⟨e, -⟩
    · have hm : p * |V3| = p * V3 := by rw [e]
      linarith [B01.1, B01.2, B02.1, B02.2, B03.1, B03.2, B30.1, B30.2, D3.1, D3.2, B31.1, B31.2,
        B32.1, B32.2]
    · have hm : p * |V3| = p * -V3 := by rw [e]
      linarith [B01.1, B01.2, B02.1, B02.2, B03.1, B03.2, B30.1, B30.2, D3.1, D3.2, B31.1, B31.2,
        B32.1, B32.2]
  have x0 : 0 < p * V0 := by
    rcases abs_cases V0 with ⟨e, -⟩ | ⟨e, -⟩
    · have hm : p * |V0| = p * V0 := by rw [e]
      linarith [B01.1, B01.2, B02.1, B02.2, B03.1, B03.2]
    · have hm : p * |V0| = p * -V0 := by rw [e]
      linarith [B01.1, B01.2, B02.1, B02.2, B03.1, B03.2]
  have hV0 : 0 < V0 := (mul_pos_iff_of_pos_left hp).1 x0
  have hm0 : p * |V0| = p * V0 := by rw [abs_of_pos hV0]
  refine ⟨hV0, ?_, ?_, ?_⟩
  · have : p * (2000 * |V1|) ≤ p * (99 * V0) := by linarith
    exact le_of_mul_le_mul_left this hp
  · have : p * (2000 * |V2|) ≤ p * (99 * V0) := by linarith
    exact le_of_mul_le_mul_left this hp
  · have : p * (2000 * |V3|) ≤ p * (99 * V0) := by linarith
    exact le_of_mul_le_mul_left this hp

/-! ## 2. 像の行列の検査の意味 -/


/-- `q* = (1, 0, 0, Zc)`。 -/
def qS : Fin 4 → ℝ := ![1, 0, 0, Zc]

/-- 逆向きの列 `cⱼ = (Ḡ ⊗ (q* ⊗ eⱼ)) ⊗ ēₘ`。 -/
def colR1 (G : List ℤ) (m j : ℕ) : Fin 4 → ℝ := qm (qm (qc (gQ G)) (qm qS (eQ j))) (qc (eQ m))

def pR1 (L G : List ℤ) (m i j : ℕ) : ℝ := linE (nRow L i) (colR1 G m j)

theorem qS_mem : QMem Cr qS tb1.qs := ⟨mem_one, mem_zero, mem_zero, mem_Zc⟩

theorem eu_mem : ∀ j : ℕ, QMem Cr (eQ j) (tb1.eu j)
  | 0 => iqInt_mem rfl 1 0 0 0
  | 1 => iqInt_mem rfl 0 1 0 0
  | 2 => iqInt_mem rfl 0 0 1 0
  | _ + 3 => iqInt_mem rfl 0 0 0 1

theorem col1_mem (G : List ℤ) (m j : ℕ) : QMem Cr (colR1 G m j) (colI1 tb1 G m j) :=
  iqMul_mem rfl tbC_pos
    (iqMul_mem rfl tbC_pos (iqConj_mem (iqInt_mem rfl _ _ _ _)) (iqMul_mem rfl tbC_pos qS_mem (eu_mem j)))
    (iqConj_mem (eu_mem m))

theorem p1_mem (L G : List ℤ) (m i j : ℕ) : IvMem (Cr * pR1 L G m i j) (pI1 tb1 L G m i j) :=
  rowDot_mem (col1_mem G m j) _ _ _ _

theorem pEnt1_sound {C p x : ℝ} (hC : 0 < C) {I00 I : Iv} (h00 : IvMem (C * p) I00)
    (hx : IvMem (C * x) I) (i j : ℕ) (h : pEnt1 I00.lo I00.hi i j I = true) :
    |x - (if i = j then p else 0)| ≤ p / 1000000 := by
  obtain ⟨a1, a2⟩ := h00
  obtain ⟨b1, b2⟩ := hx
  have fin : ∀ y : ℝ, C * y ≤ C * (p / 1000000) → -(C * (p / 1000000)) ≤ C * y →
      |y| ≤ p / 1000000 := fun y u l =>
    abs_le.2 ⟨le_of_mul_le_mul_left (by linarith : C * -(p / 1000000) ≤ C * y) hC,
      le_of_mul_le_mul_left u hC⟩
  unfold pEnt1 at h
  split_ifs at h ⊢ with h1
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨c1, c2⟩ := h
    have c1' : (1000000 : ℝ) * ((I.hi : ℝ) - I00.lo) ≤ I00.lo := by exact_mod_cast c1
    have c2' : (1000000 : ℝ) * ((I00.hi : ℝ) - I.lo) ≤ I00.lo := by exact_mod_cast c2
    apply fin <;> linarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨c1, c2⟩ := h
    have c1' : (1000000 : ℝ) * (I.hi : ℝ) ≤ I00.lo := by exact_mod_cast c1
    have c2' : -(I00.lo : ℝ) ≤ 1000000 * (I.lo : ℝ) := by exact_mod_cast c2
    rw [sub_zero]
    apply fin <;> linarith

theorem nearMatOk1_sound {L G : List ℤ} {m : ℕ} (hok : nearMatOk1 tb1 L G m = true) :
    0 < pR1 L G m 0 0 ∧ ∀ i j, i < 4 → j < 4 →
      |pR1 L G m i j - (if i = j then pR1 L G m 0 0 else 0)| ≤ pR1 L G m 0 0 / 1000000 := by
  have hC := Cr_pos
  simp only [nearMatOk1, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨h1, h2⟩ := hok
  have m00 := p1_mem L G m 0 0
  refine ⟨?_, fun i j hi hj => ?_⟩
  · have : (0 : ℝ) < ((pI1 tb1 L G m 0 0).lo : ℝ) := by exact_mod_cast h1
    exact (mul_pos_iff_of_pos_left hC).1 (lt_of_lt_of_le this m00.1)
  · exact pEnt1_sound hC m00 (p1_mem L G m i j) i j (allBelow_sound (allBelow_sound h2 i hi) j hj)

/-! ## 3. 管の四元数 -/

/-- 管の座標の四元数 `q* ⊗ (1, 0, 0, z) ⊗ (1, u₁, u₂, 0)`。 -/
def tq (a b c : ℝ) : Fin 4 → ℝ := ![qW a b c, qX a b c, qY a b c, qZ a b c]

theorem mM_eq (a b c : ℝ) (i j : Fin 3) : mM a b c i j = qM (tq a b c) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [mM, m00, m01, m02, m10, m11, m12, m20, m21, m22, ww, xx, yy, zz, xy, wz, xz, wy, yz, wx, fsub,
      fadd, fmul, fsc, qM, tq] <;> ring

theorem nn_eq (a b c : ℝ) : nn a b c = qN (tq a b c) := by
  simp only [nn, ww, xx, yy, zz, fadd, fmul, qN, tq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem tq_eq (z u1 u2 : ℝ) : tq z u1 u2 = qm qS ![1, u1 - z * u2, u2 + z * u1, z] := by
  apply q_ext <;>
    simp [tq, qW, qX, qY, qZ, pA, pB, pU1, pU2, flin, fsub, fadd, fmul, qS, qm_0, qm_1, qm_2, qm_3] <;> ring

/-! ## 4. 単位の四元数の回転と、駒の頂点 -/

/-- `eₘ` の回転の対角 `dₘ`。 -/
def dg (m : ℕ) : Fin 3 → ℝ :=
  match m with
  | 0 => ![1, 1, 1]
  | 1 => ![1, -1, -1]
  | 2 => ![-1, 1, -1]
  | _ => ![-1, -1, 1]

theorem qN_eQ (m : ℕ) : qN (eQ m) = 1 := by
  match m with
  | 0 => simp [qN, eQ]
  | 1 => simp [qN, eQ]
  | 2 => simp [qN, eQ]
  | _ + 3 => simp [qN, eQ]

theorem qM_eQ (m : ℕ) (i j : Fin 3) : qM (eQ m) i j = if i = j then dg m i else 0 := by
  match m with
  | 0 => fin_cases i <;> fin_cases j <;> simp [qM, eQ, dg]
  | 1 => fin_cases i <;> fin_cases j <;> simp [qM, eQ, dg]
  | 2 => fin_cases i <;> fin_cases j <;> simp [qM, eQ, dg]
  | _ + 3 => fin_cases i <;> fin_cases j <;> simp [qM, eQ, dg]

theorem dg_pm (m : ℕ) : dg m 0 * dg m 0 = 1 ∧ (dg m 0 * dg m 1 = 1 ∨ dg m 0 * dg m 1 = -1) ∧
    (dg m 0 * dg m 2 = 1 ∨ dg m 0 * dg m 2 = -1) := by
  match m with
  | 0 => simp [dg]
  | 1 => simp [dg]
  | 2 => simp [dg]
  | _ + 3 => simp [dg]

/-- 頂点の座標の符号を変えたものも駒の中。 -/
theorem vert_mem (j : ℕ) {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    (WithLp.toLp 2 ![Vv j 0 / 6, a * (Vv j 1 / 6), b * (Vv j 2 / 6)] : E3) ∈ prism 3 1 := by
  have h3 : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hp : (0 : ℝ) < √3 := by positivity
  apply mem_prism31
  · simp only [Vv]; split_ifs <;> simp <;> linarith
  · simp only [Vv]
    rcases ha with rfl | rfl <;> split_ifs <;> simp <;> nlinarith
  · simp only [Vv]
    rcases ha with rfl | rfl <;> split_ifs <;> simp <;> nlinarith
  · simp only [Vv]
    rcases hb with rfl | rfl <;> split_ifs <;> norm_num [abs_div]

/-! ## 5. 像 1 つ -/

theorem sqrt6_le : √6 / 2 ≤ 122475 / 100000 := by
  have := (sqrt_between (x := 6) (a := 0) (b := 244950 / 100000) (by norm_num) (by norm_num)
    (by norm_num)).2
  linarith

/-- **像 1 つの近傍の定理。** -/
theorem near_image1 {s : ℝ} (hs0 : 0 ≤ s) (hs : s < √6 / 2) {L G P : List ℤ} {m : ℕ}
    (hok : imgOk1 tb1 L G P m = true) (g : Motion) (hg : IsProper g)
    (hin : g '' prism 3 1 ⊆ s • cube) (den : ℝ) (u : Fin 3 → ℝ)
    (hC : Charts.ChartPt (rotMat g) den 0 u) (hn : NearR 49 1000 L (qv den u)) :
    g.symm 0 0 < inr 3 := by
  simp only [imgOk1, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hm, hcube⟩, hmat⟩ := hok
  obtain ⟨hNG, hPGc, hMG⟩ := cubeOk_sound hcube
  obtain ⟨g1, hg1, hin1, hsy, hrot⟩ := transfer hg hin hPGc
  obtain ⟨hN', hrq⟩ := chart_facts hC
  obtain ⟨q', hq'⟩ : ∃ q', q' = qv den u := ⟨_, rfl⟩
  rw [← hq'] at hN' hrq hn
  have hN'q : 0 < qN q' := by rw [qN_eq_quadE]; exact hN'
  have hMq : ∀ i j, qM q' i j = qN q' * rotMat g i j := fun i j => by
    rw [qM_eq_quadE, qN_eq_quadE]; exact hrq i j
  have hNs : 0 < qN qS := by
    show (0 : ℝ) < 1 ^ 2 + 0 ^ 2 + 0 ^ 2 + Zc ^ 2
    positivity
  obtain ⟨Y, hY⟩ : ∃ Y, Y = qm (gQ G) (qm q' (eQ m)) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = qm (qc qS) Y := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = qN qS * qN (gQ G) * qN (eQ m) := ⟨_, rfl⟩
  have hν0 : 0 < ν := by rw [hν, qN_eQ]; exact mul_pos (mul_pos hNs hNG) (by norm_num)
  have hinv : qm (qm (qc (gQ G)) (qm qS V)) (qc (eQ m)) = ν • q' := by
    rw [hV, hY, hν]; exact inv_id _ _ _ _
  have hq : ∀ a : Fin 4, ν * q' a = V 0 * colR1 G m 0 a + V 1 * colR1 G m 1 a
      + V 2 * colR1 G m 2 a + V 3 * colR1 G m 3 a := by
    intro a
    have := congrFun hinv a
    rw [lin_col] at this
    exact this.symm
  have hU : ∀ i, ν * linE (nRow L i) q' = pR1 L G m i 0 * V 0 + pR1 L G m i 1 * V 1
      + pR1 L G m i 2 * V 2 + pR1 L G m i 3 * V 3 := by
    intro i
    simp only [pR1, linE]
    linear_combination ((nRow L i 0 : ℤ) : ℝ) * hq 0 + ((nRow L i 1 : ℤ) : ℝ) * hq 1
      + ((nRow L i 2 : ℤ) : ℝ) * hq 2 + ((nRow L i 3 : ℤ) : ℝ) * hq 3
  -- L8
  obtain ⟨hp0, hP⟩ := nearMatOk1_sound hmat
  obtain ⟨hn0, hni⟩ := hn
  have a1 : |1000 * linE (nRow L 1) q'| < 49 * linE (nRow L 0) q' := by
    have := hni 0; push_cast at this; exact this
  have a2 : |1000 * linE (nRow L 2) q'| < 49 * linE (nRow L 0) q' := by
    have := hni 1; push_cast at this; exact this
  have a3 : |1000 * linE (nRow L 3) q'| < 49 * linE (nRow L 0) q' := by
    have := hni 2; push_cast at this; exact this
  obtain ⟨hV0, hV1, hV2, hV3⟩ := near_exact1 (hU 0) (hU 1) (hU 2) (hU 3) hp0 hP (mul_pos hν0 hn0)
    (scale_abs hν0 a1) (scale_abs hν0 a2) (scale_abs hν0 a3)
  -- 管の座標
  set v1 := V 1 / V 0 with hv1
  set v2 := V 2 / V 0 with hv2
  set z := V 3 / V 0 with hz
  have dv : ∀ w : ℝ, 2000 * |w| ≤ 99 * V 0 → |w / V 0| ≤ 99 / 2000 := by
    intro w hw
    rw [abs_div, abs_of_pos hV0, div_le_div_iff₀ hV0 (by norm_num)]
    linarith
  have b1 := dv _ hV1
  have b2 := dv _ hV2
  have b3 := dv _ hV3
  have hz1 : 0 < 1 + z ^ 2 := by positivity
  set u1 := (v1 + z * v2) / (1 + z ^ 2) with hu1
  set u2 := (v2 - z * v1) / (1 + z ^ 2) with hu2
  have ev1 : u1 - z * u2 = v1 := by rw [hu1, hu2]; field_simp; ring
  have ev2 : u2 + z * u1 = v2 := by rw [hu1, hu2]; field_simp; ring
  have ub : ∀ x y : ℝ, |x| ≤ 99 / 2000 → |y| ≤ 99 / 2000 → |(x + z * y) / (1 + z ^ 2)| ≤ 52 / 1000 := by
    intro x y hx hy
    rw [abs_div, abs_of_pos hz1, div_le_iff₀ hz1]
    have hzy : |z * y| ≤ 99 / 2000 * (99 / 2000) := by
      rw [abs_mul]; exact mul_le_mul b3 hy (abs_nonneg _) (by norm_num)
    have := abs_add_le x (z * y)
    nlinarith [sq_nonneg z]
  have hu1b : |u1| ≤ 52 / 1000 := ub _ _ b1 b2
  have hu2b : |u2| ≤ 52 / 1000 := by
    have := ub v2 (-v1) b2 (by rw [abs_neg]; exact b1)
    rwa [show v2 + z * -v1 = v2 - z * v1 by ring] at this
  have hzb : |z| ≤ 1 / 20 := b3.trans (by norm_num)
  -- 四元数
  have hq1 : (![1, v1, v2, z] : Fin 4 → ℝ) = (1 / V 0) • V := by
    apply q_ext
    · show (1 : ℝ) = 1 / V 0 * V 0
      field_simp
    · show V 1 / V 0 = 1 / V 0 * V 1
      ring
    · show V 2 / V 0 = 1 / V 0 * V 2
      ring
    · show V 3 / V 0 = 1 / V 0 * V 3
      ring
  obtain ⟨cc, hcc⟩ : ∃ cc, cc = qN qS / V 0 := ⟨_, rfl⟩
  have hcc0 : 0 < cc := by rw [hcc]; exact div_pos hNs hV0
  have htq : tq z u1 u2 = cc • Y := by
    rw [tq_eq, ev1, ev2, hq1, qm_smul_right]
    have e := qm_conj_cancel qS Y
    rw [← hV] at e
    rw [e, smul_smul, hcc]
    congr 1
    ring
  -- 回転の行列
  set R1 := rotMat g1 with hR1
  have hMY : ∀ i j, qM Y i j = qN (gQ G) * qN q' * (R1 i j * dg m j) := by
    intro i j
    have e1 : qM (gQ G) = qN (gQ G) • symM P := by
      ext i j; rw [Matrix.smul_apply, smul_eq_mul]; exact hMG i j
    have e2 : qM q' = qN q' • rotMat g := by
      ext i j; rw [Matrix.smul_apply, smul_eq_mul]; exact hMq i j
    have e3 : qM (eQ m) = Matrix.diagonal (dg m) := by
      ext i j; rw [qM_eQ, Matrix.diagonal_apply]
    rw [hY, qM_mul, qM_mul, e1, e2, e3, hrot]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply, smul_eq_mul,
      ← Matrix.mul_assoc, Matrix.mul_diagonal]
    ring
  obtain ⟨N, hNd⟩ : ∃ N, N = cc ^ 2 * (qN (gQ G) * qN q') := ⟨_, rfl⟩
  have hNpos : 0 < N := by rw [hNd]; exact mul_pos (pow_pos hcc0 2) (mul_pos hNG hN'q)
  have hNe : nn z u1 u2 = N := by
    rw [nn_eq, htq, qN_smul, hY, qN_mul, qN_mul, qN_eQ, hNd]; ring
  set Rm : M3 := Matrix.of fun i j => R1 i j * dg m j with hRm
  have hM : ∀ i j, mM z u1 u2 i j = N * Rm i j := by
    intro i j
    rw [mM_eq, htq, qM_smul, hMY, hNd, hRm, Matrix.of_apply]; ring
  -- 並進と頂点の条件
  obtain ⟨e00, e01, e02⟩ := dg_pm m
  set ε := dg m 0 with hε
  set τ : Fin 3 → ℝ := fun i => ε * g1 0 i with hτ
  have hbox : ∀ j : ℕ, ∀ i : Fin 3,
      |Rm i 0 * (Vv j 0 / 6) + Rm i 1 * (Vv j 1 / 6) + Rm i 2 * (Vv j 2 / 6) + τ i| ≤ s / 2 := by
    intro j i
    have hy := vert_mem j e01 e02
    have hb := motion_box hs0 g1 hin1 _ hy i
    have ex : Rm i 0 * (Vv j 0 / 6) + Rm i 1 * (Vv j 1 / 6) + Rm i 2 * (Vv j 2 / 6) + τ i
        = ε * (R1 i 0 * (Vv j 0 / 6) + R1 i 1 * (ε * dg m 1 * (Vv j 1 / 6))
          + R1 i 2 * (ε * dg m 2 * (Vv j 2 / 6)) + g1 0 i) := by
      simp only [hRm, Matrix.of_apply, hτ]
      linear_combination (-(R1 i 1 * dg m 1 * (Vv j 1 / 6) + R1 i 2 * dg m 2 * (Vv j 2 / 6))) * e00
    rw [ex, abs_mul]
    have hε1 : |ε| = 1 := by
      have : ε ^ 2 = 1 := by rw [sq]; exact e00
      rcases sq_eq_one_iff.1 this with h | h <;> simp [h]
    rw [hε1, one_mul]
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] using hb
  have fin := near_tube hzb hu1b hu2b hNpos hNe Rm hM (by simpa [Ss] using hs) τ hbox
  have hcol : ∀ i, Rm i 0 * τ i = R1 i 0 * g1 0 i := by
    intro i
    simp only [hRm, Matrix.of_apply, hτ]
    linear_combination (R1 i 0 * g1 0 i) * e00
  rw [hcol 0, hcol 1, hcol 2] at fin
  rw [← hsy, symm_zero_coord, Fin.sum_univ_three, inr3]
  linarith

/-! ## 6. 近傍の葉の仮定 `hnear` -/

set_option maxRecDepth 100000 in
theorem nearsL_length : Pr3l1Side.nearsL.length = 192 := by decide +kernel

/-- **`side0_of_treeW` の仮定 `hnear`（pr3）。** -/
theorem pr3l1_hnear {s : ℝ} (hs0 : 0 ≤ s) (hs : s < √6 / 2) :
    ∀ (k : ℕ) (g : Motion) (u : Fin 3 → ℝ), IsProper g → g '' prism 3 1 ⊆ s • cube →
      Charts.ChartPt (rotMat g) Pr3l1Side.cfg.base.den 0 u →
      NearR Pr3l1Side.cfg.rn Pr3l1Side.cfg.rd (Pr3l1Side.cfg.nears.getD k [])
        (qv Pr3l1Side.cfg.base.den u) → g.symm 0 0 < inr 3 := by
  intro k g u hg hin hC hn
  by_cases hk : k < 192
  · have hok := allBelow_sound Pr3l1ImgD.imgs_ok k hk
    exact near_image1 hs0 hs hok g hg hin _ u hC hn
  · have e : Pr3l1Side.cfg.nears.getD k [] = [] := by
      show Pr3l1Side.nearsL.getD k [] = []
      rw [List.getD_eq_default]
      rw [nearsL_length]; omega
    rw [e] at hn
    have := hn.1
    simp [linE, nRow] at this

end

end PackLean.NS5L.T1
