import PackLean.NS5L.Pr5l15Near
import PackLean.NS5L.Pr5l15ImgD.Run
import PackLean.NS5L.Pr3l1Img

/-!
# NS5L 段 5：pr5l15 の近傍の葉 N を管の座標へ移す（L8・L9、2026-12-07 夜、pr5l2 からの写し）

設計 `plan/NS5L_design.md` 38 節（37 節の pr5l2 の写し）。`Pr6l2Img` の写し。`q* = (1, 0, 0, Zc)` の `Zc` が `−tan 18°` に替わるので、`Zc` に依る部品
（`qS`・`colR1`・`pR1`・`nearMatOk1_sound`・`tq`・`mM_eq`・`nn_eq`・`tq_eq`）は `Pr3l1Img` から同じ形を写し、依らないもの
（L8 の算術 `T1.near_exact1`・`T1.pEnt1_sound`・`eₘ` の回転 `T1.dg`…）はそのまま使う。

書き出しの像は駒の対称 `h` を `h e₀ = ±e₀` のものに絞ってある（`hfix`）。`R* = Rz(−36°)` で等号の面は面 0 と面 1、
面 0 を面 1 へ移す駒の対称は 36° の水平軸の半回転 `U₃₆` で、`R*·U₃₆ = U₀·R*`（`U₀` は x 軸の半回転、立方体の対称）なので、
像の四元数は整数の `G ⊗ q* ⊗ eₘ` のまま。
-/

namespace PackLean.NS5L.T5h

open Real PackLean.Formal PackLean.NS5L
open PackLean.NS5L.Core
open PackLean.NS5L.T1 (near_exact1 dg qN_eQ qM_eQ dg_pm)
open PackLean.NS5L.P5 (Wc Pc Kc A1c A2c Phc S5 vX vY)
open PackLean.Formal.PolyLP (M3)
open scoped Pointwise

noncomputable section

/-! ## 1. 像の行列の検査の意味 -/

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
  · exact T1.pEnt1_sound hC m00 (p1_mem L G m i j) i j (allBelow_sound (allBelow_sound h2 i hi) j hj)

/-! ## 2. 管の四元数 -/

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

/-- 頂点の座標の符号を変えたものも駒の中。 -/
theorem vert_mem (j : ℕ) {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    (WithLp.toLp 2 ![Vv j 0 / 2, a * (Vv j 1 / 2), b * (Vv j 2 / 2)] : E3) ∈ prism 5 (3 / 2) := by
  have hbb : |b| = 1 := by rcases hb with rfl | rfl <;> simp
  refine P5.vert5_mem (j / 2) ha (WithLp.toLp 2 ![Vv j 0 / 2, a * (Vv j 1 / 2), b * (Vv j 2 / 2)]) rfl rfl ?_
  show |b * (Vv j 2 / 2)| = 3 / 2 / 2
  simp only [Vv, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [abs_mul, hbb, one_mul, abs_div, zcR_abs]; norm_num

/-! ## 3. 像 1 つ -/

/-- **像 1 つの近傍の定理。** -/
theorem near_image {s : ℝ} (hs0 : 0 ≤ s) (hs : s < S5) {L G P : List ℤ} {m : ℕ}
    (hok : imgOk1 tb1 L G P m = true) (g : Motion) (hg : IsProper g)
    (hin : g '' prism 5 (3 / 2) ⊆ s • cube) (den : ℝ) (u : Fin 3 → ℝ)
    (hC : Charts.ChartPt (rotMat g) den 0 u) (hn : NearR 49 1000 L (qv den u)) :
    g.symm 0 0 < inr 5 := by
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
      |Rm i 0 * (Vv j 0 / 2) + Rm i 1 * (Vv j 1 / 2) + Rm i 2 * (Vv j 2 / 2) + τ i| ≤ s / 2 := by
    intro j i
    have hy := vert_mem j e01 e02
    have hb := motion_box hs0 g1 hin1 _ hy i
    have ex : Rm i 0 * (Vv j 0 / 2) + Rm i 1 * (Vv j 1 / 2) + Rm i 2 * (Vv j 2 / 2) + τ i
        = ε * (R1 i 0 * (Vv j 0 / 2) + R1 i 1 * (ε * dg m 1 * (Vv j 1 / 2))
          + R1 i 2 * (ε * dg m 2 * (Vv j 2 / 2)) + g1 0 i) := by
      simp only [hRm, Matrix.of_apply, hτ]
      linear_combination (-(R1 i 1 * dg m 1 * (Vv j 1 / 2) + R1 i 2 * dg m 2 * (Vv j 2 / 2))) * e00
    rw [ex, abs_mul]
    have hε1 : |ε| = 1 := by
      have : ε ^ 2 = 1 := by rw [sq]; exact e00
      rcases sq_eq_one_iff.1 this with h | h <;> simp [h]
    rw [hε1, one_mul]
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] using hb
  have fin := near_tube hzb hu1b hu2b hNpos hNe Rm hM hs τ hbox
  have hcol : ∀ i, Rm i 0 * τ i = R1 i 0 * g1 0 i := by
    intro i
    simp only [hRm, Matrix.of_apply, hτ]
    linear_combination (R1 i 0 * g1 0 i) * e00
  rw [hcol 0, hcol 1, hcol 2] at fin
  rw [← hsy, symm_zero_coord, Fin.sum_univ_three, P5.inr5_eq]
  linarith

/-! ## 4. 近傍の葉の仮定 `hnear` -/

set_option maxRecDepth 100000 in
theorem nearsL_length : Pr5l15Side.nearsL.length = 192 := by decide +kernel

/-- **`side0_of_treeW` の仮定 `hnear`（pr5l15）。** -/
theorem pr5l15_hnear {s : ℝ} (hs0 : 0 ≤ s) (hs : s < S5) :
    ∀ (k : ℕ) (g : Motion) (u : Fin 3 → ℝ), IsProper g → g '' prism 5 (3 / 2) ⊆ s • cube →
      Charts.ChartPt (rotMat g) Pr5l15Side.cfg.base.den 0 u →
      NearR Pr5l15Side.cfg.rn Pr5l15Side.cfg.rd (Pr5l15Side.cfg.nears.getD k [])
        (qv Pr5l15Side.cfg.base.den u) → g.symm 0 0 < inr 5 := by
  intro k g u hg hin hC hn
  by_cases hk : k < 192
  · have hok := allBelow_sound Pr5l15ImgD.imgs_ok k hk
    exact near_image hs0 hs hok g hg hin _ u hC hn
  · have e : Pr5l15Side.cfg.nears.getD k [] = [] := by
      show Pr5l15Side.nearsL.getD k [] = []
      rw [List.getD_eq_default]
      rw [nearsL_length]; omega
    rw [e] at hn
    have := hn.1
    simp [linE, nRow] at this

end

end PackLean.NS5L.T5h
