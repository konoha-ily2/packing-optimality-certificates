import PackLean.NS5L.Pr6l2Near
import PackLean.NS5L.CapHex
import PackLean.NS5L.Pr6l2ImgD.Run
import PackLean.NS5L.Pr3l1Img

/-!
# NS5L 段 4：pr6l2 の近傍の葉 N を管の座標へ移す（L8・L9、2026-12-06）

設計 `plan/NS5L_design.md` 30 節（29 節の pr6l3 の写し）。`Pr8l3Img`（pr8l3）の写しで、`q* = (1, 0, 0, Zc)`・駒の対称 `eₘ`・L8 の算術・
管の四元数は pr3 のもの（`T1.…`）をそのまま使う。替えたのは駒（`prism 6 2`、頂点 `T62.Vv / 2`）と `s*`・`inr 6`。

書き出しの像は駒の対称 `h` を `h e₀ = ±e₀` のものに絞ってある（`stage4_global_probe.near_lin_maps` の `hfix`）。
pr6l2 の `R* = Rz(−45°)` で等号の面は面 0 と向かいの面 3 だけで、面 0 を面 3 へ移す `h = Rz(π)·h₀` の `Rz(π)` は
立方体の対称なので、像の四元数は整数の `G ⊗ q* ⊗ eₘ` のまま（28.4 節の見込み「区間の `hₖ` が要る」は外れた）。
-/

namespace PackLean.NS5L.T62

open Real PackLean.Formal PackLean.NS5L
open PackLean.NS5L.Core
open PackLean.NS5L.T1 (qS colR1 pR1 nearMatOk1_sound near_exact1 tq mM_eq nn_eq tq_eq dg qN_eQ qM_eQ dg_pm)
open PackLean.Formal.PolyLP (M3)
open scoped Pointwise

noncomputable section

/-! ## 1. 六角柱の数 -/

theorem inr6_K : inr 6 = Kc / 2 := by rw [inr6, Kc]

/-- 頂点の表の値は六角形の頂点（`CapHex.IsHexVert`）。 -/
theorem hex_tab (n : ℕ) : IsHexVert (cv (Core62.xa n) (Core62.xb n) / 2) (cv (Core62.ya n) (Core62.yb n) / 2) := by
  rcases n with _ | _ | _ | _ | _ | n <;>
    norm_num [IsHexVert, cv, Core62.xa, Core62.xb, Core62.ya, Core62.yb, Kc] <;>
    first | (right; ring) | (left; ring)

theorem hexv_neg1 {w0 w1 : ℝ} (h : IsHexVert w0 w1) : IsHexVert w0 (-w1) := by
  rcases h with ⟨h0, h1 | h1⟩ | ⟨h0 | h0, h1 | h1⟩ <;> subst h0 <;> subst h1 <;>
    simp [IsHexVert]

/-- 頂点の座標の符号を変えたものも駒の中。 -/
theorem vert_mem (j : ℕ) {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    (WithLp.toLp 2 ![Vv j 0 / 2, a * (Vv j 1 / 2), b * (Vv j 2 / 2)] : E3) ∈ prism 6 2 := by
  have hw : IsHexVert (Vv j 0 / 2) (a * (Vv j 1 / 2)) := by
    have := hex_tab (j / 2)
    rcases ha with rfl | rfl
    · simpa [Vv] using this
    · simpa [Vv] using hexv_neg1 this
  have hbb : |b| = 1 := by rcases hb with rfl | rfl <;> simp
  have ez : |(Core62.zc j : ℝ)| = 2 := by
    unfold Core62.zc; split_ifs <;> norm_num
  refine hexVert_mem hw (WithLp.toLp 2 ![Vv j 0 / 2, a * (Vv j 1 / 2), b * (Vv j 2 / 2)]) rfl rfl ?_
  show |b * (Vv j 2 / 2)| ≤ 2 / 2
  simp only [Vv, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [abs_mul, hbb, one_mul, abs_div, ez]; norm_num

/-! ## 2. 像 1 つ -/

/-- **像 1 つの近傍の定理。** -/
theorem near_image {s : ℝ} (hs0 : 0 ≤ s) (hs : s < S6) {L G P : List ℤ} {m : ℕ}
    (hok : imgOk1 T1.tb1 L G P m = true) (g : Motion) (hg : IsProper g)
    (hin : g '' prism 6 2 ⊆ s • cube) (den : ℝ) (u : Fin 3 → ℝ)
    (hC : Charts.ChartPt (rotMat g) den 0 u) (hn : NearR 49 1000 L (qv den u)) :
    g.symm 0 0 < inr 6 := by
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
    show (0 : ℝ) < 1 ^ 2 + 0 ^ 2 + 0 ^ 2 + T1.Zc ^ 2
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
  have hNe : T1.nn z u1 u2 = N := by
    rw [T1.nn_eq, htq, qN_smul, hY, qN_mul, qN_mul, qN_eQ, hNd]; ring
  set Rm : M3 := Matrix.of fun i j => R1 i j * dg m j with hRm
  have hM : ∀ i j, T1.mM z u1 u2 i j = N * Rm i j := by
    intro i j
    rw [T1.mM_eq, htq, qM_smul, hMY, hNd, hRm, Matrix.of_apply]; ring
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
  rw [← hsy, symm_zero_coord, Fin.sum_univ_three, inr6_K]
  linarith

/-! ## 3. 近傍の葉の仮定 `hnear` -/

set_option maxRecDepth 100000 in
theorem nearsL_length : Pr6l2Side.nearsL.length = 192 := by decide +kernel

/-- **`side0_of_treeW` の仮定 `hnear`（pr6l2）。** -/
theorem pr6l2_hnear {s : ℝ} (hs0 : 0 ≤ s) (hs : s < S6) :
    ∀ (k : ℕ) (g : Motion) (u : Fin 3 → ℝ), IsProper g → g '' prism 6 2 ⊆ s • cube →
      Charts.ChartPt (rotMat g) Pr6l2Side.cfg.base.den 0 u →
      NearR Pr6l2Side.cfg.rn Pr6l2Side.cfg.rd (Pr6l2Side.cfg.nears.getD k [])
        (qv Pr6l2Side.cfg.base.den u) → g.symm 0 0 < inr 6 := by
  intro k g u hg hin hC hn
  by_cases hk : k < 192
  · have hok := allBelow_sound Pr6l2ImgD.imgs_ok k hk
    exact near_image hs0 hs hok g hg hin _ u hC hn
  · have e : Pr6l2Side.cfg.nears.getD k [] = [] := by
      show Pr6l2Side.nearsL.getD k [] = []
      rw [List.getD_eq_default]
      rw [nearsL_length]; omega
    rw [e] at hn
    have := hn.1
    simp [linE, nRow] at this

end

end PackLean.NS5L.T62
