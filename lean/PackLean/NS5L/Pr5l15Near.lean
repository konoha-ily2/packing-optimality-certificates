import PackLean.NS5L.Pr3l1Near
import PackLean.NS5L.Pent5
import PackLean.NS5L.Pr5l15NearD
import PackLean.NS5L.Pr5l15NearSpec

/-!
# NS5L 段 5：pr5l15（五角柱 辺 1・長さ 3/2）の R* の近傍の定理（管の型、実数の側、2026-12-07 夜、pr5l2 からの写し）

設計 `plan/NS5L_design.md` 38 節（37 節の pr5l2 の写し）。`Pr5l15NearCore` の検査（`Pr5l15NearD.regp0`…`regn5`）の意味づけ。`Pr5l2Near`（`T5`）の写しで、違いは頂点の z が実数 `zcR j = ±3/2`（`T5` は整数 `zcI j = ±2`）なことと、領域が 16 なこと。
元は `Pr6l3Near`（`T6`）の写しだが、
`R* = Rz(−36°)` なので四元数の部分（`q* = (1, 0, 0, Zc)`、`Zc = −tan 18°`）は `T1` を使えず、同じ形をここに置く
（`pA`…`nn`・`row`・`fA`・`mM` とその `Enc` は `Pr3l1Near` から写した。`Zc` によらない補題 `T1.enc_full`・`T1.enc_tube`・
`T1.neg_of_hi`・`T1.pos_of_lo`・`T1.axis_bd`・`T1.box4`・`T1.exists_ratio` はそのまま使う）。

* `fP_zero_p`・`fP_zero_n`：`P(z, 0, 0) = z·Q₁(z)`。五角柱では `u = 0` の式が V 字（27.1 の 3）で、`z ≥ 0` では軸 0 の頂点が
  `k = 2`、`z ≤ 0` では `k = 3` のとき 0 以下。体は `ℚ(√5, w)`（`Pent5.lean`）。
* `near_tube`：管の箱 `|z| ≤ 1/20`・`‖u‖∞ ≤ 52/1000` の点の置き方で、面 0 が中心を内側に置く（16 領域）。
-/

namespace PackLean.NS5L.T5h

open Real PackLean.Formal PackLean.NS5L
open PackLean.NS5L.Core
open PackLean.NS5L.P5 (Wc Pc Kc A1c A2c Phc S5 vX vY)
open PackLean.Formal.PolyLP (M3)

noncomputable section

/-! ## 1. 実数の側の式 -/

abbrev F := ℝ → ℝ → ℝ → ℝ

/-- `q* = (1, 0, 0, Zc)`、`Zc = −tan 18°`（`R* = Rz(−36°)`）。 -/
def Zc : ℝ := -Wc

def pA : F := flin 1 (-Zc) 0 0
def pB : F := flin Zc 1 0 0
def pU1 : F := flin 0 0 1 0
def pU2 : F := flin 0 0 0 1
def qW : F := pA
def qX : F := fsub (fmul pA pU1) (fmul pB pU2)
def qY : F := fadd (fmul pA pU2) (fmul pB pU1)
def qZ : F := pB
def ww : F := fmul qW qW
def xx : F := fmul qX qX
def yy : F := fmul qY qY
def zz : F := fmul qZ qZ
def xy : F := fmul qX qY
def wz : F := fmul qW qZ
def xz : F := fmul qX qZ
def wy : F := fmul qW qY
def yz : F := fmul qY qZ
def wx : F := fmul qW qX
def m00 : F := fsub (fsub (fadd ww xx) yy) zz
def m01 : F := fsc 2 (fsub xy wz)
def m02 : F := fsc 2 (fadd xz wy)
def m10 : F := fsc 2 (fadd xy wz)
def m11 : F := fsub (fsub (fadd ww yy) xx) zz
def m12 : F := fsc 2 (fsub yz wx)
def m20 : F := fsc 2 (fsub xz wy)
def m21 : F := fsc 2 (fadd yz wx)
def m22 : F := fsub (fsub (fadd ww zz) xx) yy
def nn : F := fadd (fadd (fadd ww xx) yy) zz
def row : ℕ → F × F × F
  | 0 => (m00, m01, m02)
  | 1 => (m10, m11, m12)
  | _ => (m20, m21, m22)
def fA (i : ℕ) : F := (row i).1
/-- 正規化しない回転の行列 `M(q)`、`q = q* ⊗ (1, 0, 0, z) ⊗ (1, u₁, u₂, 0)`。 -/
def mM (a b c : ℝ) : M3 :=
  !![m00 a b c, m01 a b c, m02 a b c; m10 a b c, m11 a b c, m12 a b c; m20 a b c, m21 a b c, m22 a b c]

/-- `2·(頂点 j)` の `z`（`±L`、`L = 3/2`）。 -/
def zcR (j : ℕ) : ℝ := if j % 2 = 0 then 3 / 2 else -(3 / 2)

def mv (i j : ℕ) : F :=
  let r := row i
  fadd (fadd (fcm (vX (j / 2)) r.1) (fcm (vY (j / 2)) r.2.1)) (fcm (zcR j) r.2.2)

def sn (σ : ℤ) : F := fsc σ (fcm S5 nn)

def fP (σ0 σ1 σ2 : ℤ) (v0 v1 v2 : ℕ) : F :=
  fsub (fadd (fadd (fmul (fA 0) (fadd (sn σ0) (mv 0 v0))) (fmul (fA 1) (fadd (sn σ1) (mv 1 v1))))
      (fmul (fA 2) (fadd (sn σ2) (mv 2 v2)))) (fcm Kc (fmul nn nn))

/-! ## 2. 区間の係数の多項式が実数の式を表す -/

def Cr : ℝ := (Pr5l15NearD.tb.C : ℝ)

theorem tbC : Pr5l15NearD.tb.C = 1000000000000000000000000000000 := rfl

theorem tbC_pos : 0 < Pr5l15NearD.tb.C := by rw [tbC]; norm_num

theorem Cr_pos : 0 < Cr := by
  have : (0 : ℝ) < (Pr5l15NearD.tb.C : ℝ) := by exact_mod_cast tbC_pos
  exact this

theorem mem_Zc : IvMem (Cr * Zc) Pr5l15NearD.tb.Zc := by
  obtain ⟨h1, h2⟩ := P5.Wc_40
  simp only [IvMem, Cr, Zc, tbC, Pr5l15NearD.tb]
  push_cast
  constructor <;> linarith

theorem mem_one : IvMem (Cr * 1) Pr5l15NearD.tb.one := by
  simp [IvMem, Cr, TB.one]

theorem mem_zero : IvMem (Cr * 0) TB.zero := by simp [IvMem, TB.zero]

theorem mem_negZc : IvMem (Cr * -Zc) (ivNeg Pr5l15NearD.tb.Zc) := by
  rw [mul_neg]; exact ivNeg_mem mem_Zc

abbrev tb1 : TB := Pr5l15NearD.tb
abbrev VI : Core5h.VB := Pr5l15NearD.vb

theorem enc_pA : Enc Cr tb1.pA pA := enc_lin mem_one mem_negZc mem_zero mem_zero
theorem enc_pB : Enc Cr tb1.pB pB := enc_lin mem_Zc mem_one mem_zero mem_zero
theorem enc_pU1 : Enc Cr tb1.pU1 pU1 := enc_lin mem_zero mem_zero mem_one mem_zero
theorem enc_pU2 : Enc Cr tb1.pU2 pU2 := enc_lin mem_zero mem_zero mem_zero mem_one
theorem enc_qW : Enc Cr tb1.qW qW := enc_pA
theorem enc_qX : Enc Cr tb1.qX qX :=
  enc_sub (enc_mul rfl tbC_pos enc_pA enc_pU1) (enc_mul rfl tbC_pos enc_pB enc_pU2)
theorem enc_qY : Enc Cr tb1.qY qY :=
  enc_add (enc_mul rfl tbC_pos enc_pA enc_pU2) (enc_mul rfl tbC_pos enc_pB enc_pU1)
theorem enc_qZ : Enc Cr tb1.qZ qZ := enc_pB
theorem enc_ww : Enc Cr tb1.ww ww := enc_mul rfl tbC_pos enc_qW enc_qW
theorem enc_xx : Enc Cr tb1.xx xx := enc_mul rfl tbC_pos enc_qX enc_qX
theorem enc_yy : Enc Cr tb1.yy yy := enc_mul rfl tbC_pos enc_qY enc_qY
theorem enc_zz : Enc Cr tb1.zz zz := enc_mul rfl tbC_pos enc_qZ enc_qZ
theorem enc_xy : Enc Cr tb1.xy xy := enc_mul rfl tbC_pos enc_qX enc_qY
theorem enc_wz : Enc Cr tb1.wz wz := enc_mul rfl tbC_pos enc_qW enc_qZ
theorem enc_xz : Enc Cr tb1.xz xz := enc_mul rfl tbC_pos enc_qX enc_qZ
theorem enc_wy : Enc Cr tb1.wy wy := enc_mul rfl tbC_pos enc_qW enc_qY
theorem enc_yz : Enc Cr tb1.yz yz := enc_mul rfl tbC_pos enc_qY enc_qZ
theorem enc_wx : Enc Cr tb1.wx wx := enc_mul rfl tbC_pos enc_qW enc_qX
theorem enc_m00 : Enc Cr tb1.m00 m00 := enc_sub (enc_sub (enc_add enc_ww enc_xx) enc_yy) enc_zz
theorem enc_m01 : Enc Cr tb1.m01 m01 := enc_scale (enc_sub enc_xy enc_wz) 2
theorem enc_m02 : Enc Cr tb1.m02 m02 := enc_scale (enc_add enc_xz enc_wy) 2
theorem enc_m10 : Enc Cr tb1.m10 m10 := enc_scale (enc_add enc_xy enc_wz) 2
theorem enc_m11 : Enc Cr tb1.m11 m11 := enc_sub (enc_sub (enc_add enc_ww enc_yy) enc_xx) enc_zz
theorem enc_m12 : Enc Cr tb1.m12 m12 := enc_scale (enc_sub enc_yz enc_wx) 2
theorem enc_m20 : Enc Cr tb1.m20 m20 := enc_scale (enc_sub enc_xz enc_wy) 2
theorem enc_m21 : Enc Cr tb1.m21 m21 := enc_scale (enc_add enc_yz enc_wx) 2
theorem enc_m22 : Enc Cr tb1.m22 m22 := enc_sub (enc_sub (enc_add enc_ww enc_zz) enc_xx) enc_yy
theorem enc_nn : Enc Cr tb1.nn nn := enc_add (enc_add (enc_add enc_ww enc_xx) enc_yy) enc_zz
theorem enc_row : ∀ i : ℕ, Enc Cr (tb1.row i).1 (row i).1 ∧ Enc Cr (tb1.row i).2.1 (row i).2.1 ∧
    Enc Cr (tb1.row i).2.2 (row i).2.2
  | 0 => ⟨enc_m00, enc_m01, enc_m02⟩
  | 1 => ⟨enc_m10, enc_m11, enc_m12⟩
  | _ + 2 => ⟨enc_m20, enc_m21, enc_m22⟩
theorem enc_fA (i : ℕ) : Enc Cr (tb1.fA i) (fA i) := (enc_row i).1

theorem mem_S : IvMem (Cr * S5) Pr5l15NearD.S5 := by
  obtain ⟨a1, a2⟩ := P5.sqrt5_40
  obtain ⟨b1, b2⟩ := P5.Wc_40
  obtain ⟨c1, c2⟩ := P5.Pc_40
  simp only [IvMem, Cr, S5, tbC, Pr5l15NearD.S5]
  push_cast
  constructor <;> linarith

theorem mem_K : IvMem (Cr * Kc) Pr5l15NearD.K5 := by
  obtain ⟨b1, b2⟩ := P5.Wc_40
  obtain ⟨c1, c2⟩ := P5.Pc_40
  simp only [IvMem, Cr, Kc, tbC, Pr5l15NearD.K5]
  push_cast
  constructor <;> linarith

theorem mem_A1 : IvMem (Cr * A1c) Pr5l15NearD.A1 := by
  obtain ⟨b1, b2⟩ := P5.Wc_40
  obtain ⟨c1, c2⟩ := P5.Pc_40
  simp only [IvMem, Cr, A1c, tbC, Pr5l15NearD.A1]
  push_cast
  constructor <;> linarith

theorem mem_A2 : IvMem (Cr * A2c) Pr5l15NearD.A2 := by
  obtain ⟨b1, b2⟩ := P5.Wc_40
  obtain ⟨c1, c2⟩ := P5.Pc_40
  simp only [IvMem, Cr, A2c, tbC, Pr5l15NearD.A2]
  push_cast
  constructor <;> linarith

theorem mem_Ph : IvMem (Cr * Phc) Pr5l15NearD.Ph := by
  obtain ⟨a1, a2⟩ := P5.sqrt5_40
  simp only [IvMem, Cr, Phc, tbC, Pr5l15NearD.Ph]
  push_cast
  constructor <;> linarith

theorem mem_1 : IvMem (Cr * 1) Pr5l15NearD.one := by
  simp only [IvMem, Cr, tbC, Pr5l15NearD.one]
  push_cast
  constructor <;> linarith

theorem mem_0 : IvMem (Cr * 0) (⟨0, 0⟩ : Iv) := by simp [IvMem]

theorem mem_neg {x : ℝ} {I : Iv} (h : IvMem (Cr * x) I) : IvMem (Cr * -x) (ivNeg I) := by
  rw [mul_neg]; exact ivNeg_mem h

theorem mem_vX : ∀ k : ℕ, IvMem (Cr * vX k) (Pr5l15NearD.vX k)
  | 0 => mem_K
  | 1 => mem_neg mem_A1
  | 2 => mem_neg mem_A2
  | 3 => mem_neg mem_A1
  | _ + 4 => mem_K

theorem mem_vY : ∀ k : ℕ, IvMem (Cr * vY k) (Pr5l15NearD.vY k)
  | 0 => mem_1
  | 1 => mem_Ph
  | 2 => mem_0
  | 3 => mem_neg mem_Ph
  | _ + 4 => mem_neg mem_1

theorem mem_Lz : IvMem (Cr * (3 / 2)) Pr5l15NearD.Lz := by
  simp only [IvMem, Cr, tbC, Pr5l15NearD.Lz]
  push_cast
  constructor <;> norm_num

theorem mem_zc (j : ℕ) : IvMem (Cr * zcR j) (Core5h.zc VI j) := by
  unfold zcR Core5h.zc
  split_ifs
  · exact mem_Lz
  · exact mem_neg mem_Lz

theorem enc_mv (i j : ℕ) : Enc Cr (Core5h.mv tb1 VI i j) (mv i j) := by
  obtain ⟨h1, h2, h3⟩ := enc_row i
  exact enc_add (enc_add (enc_cmul rfl tbC_pos (mem_vX _) h1) (enc_cmul rfl tbC_pos (mem_vY _) h2))
    (enc_cmul rfl tbC_pos (mem_zc j) h3)

theorem enc_sn (σ : ℤ) : Enc Cr (Core5h.sn tb1 VI σ) (sn σ) :=
  enc_scale (enc_cmul rfl tbC_pos mem_S enc_nn) σ

theorem enc_fP (σ0 σ1 σ2 : ℤ) (v0 v1 v2 : ℕ) :
    Enc Cr (Core5h.fP tb1 VI σ0 σ1 σ2 v0 v1 v2) (fP σ0 σ1 σ2 v0 v1 v2) :=
  enc_sub (enc_add (enc_add (enc_mul rfl tbC_pos (enc_fA 0) (enc_add (enc_sn σ0) (enc_mv 0 v0)))
      (enc_mul rfl tbC_pos (enc_fA 1) (enc_add (enc_sn σ1) (enc_mv 1 v1))))
      (enc_mul rfl tbC_pos (enc_fA 2) (enc_add (enc_sn σ2) (enc_mv 2 v2))))
    (enc_cmul rfl tbC_pos mem_K (enc_mul rfl tbC_pos enc_nn enc_nn))

/-! ## 3. 領域の検査の意味 -/

theorem D_eq : ((Pr5l15NearD.D : ℤ) : ℝ) = 1000 := by norm_num [Pr5l15NearD.D]

set_option maxRecDepth 100000 in
/-- **領域の検査の意味。** -/
theorem region_sound {r : TRegion} (hr : Core5h.regionOk tb1 VI Pr5l15NearD.D r = true) {z ρ a b : ℝ}
    (hb : BoxMem 1000 [z, ρ, a, b] (List.zipWith Iv.mk r.lo r.hi)) (hρ : 0 ≤ ρ) :
    0 < fA 0 z (ρ * a) (ρ * b) ∧ fA 1 z (ρ * a) (ρ * b) < 0 ∧
      fP Core5h.c1 Core5h.cm1 Core5h.c1 r.cp.v0 r.cp.v1 r.cp.v2 z (ρ * a) (ρ * b) ≤ fP Core5h.c1 Core5h.cm1 Core5h.c1 r.cp.v0 r.cp.v1 r.cp.v2 z 0 0 ∧
      fP Core5h.c1 Core5h.cm1 Core5h.cm1 r.cm.v0 r.cm.v1 r.cm.v2 z (ρ * a) (ρ * b)
        ≤ fP Core5h.c1 Core5h.cm1 Core5h.cm1 r.cm.v0 r.cm.v1 r.cm.v2 z 0 0 := by
  obtain ⟨⟨hA0, hA1⟩, hHp, hHm⟩ := Core5h.region_spec hr
  have hD0 : (0 : ℝ) < 1000 := by norm_num
  obtain ⟨c0, r0, e0⟩ := T1.enc_full (enc_fA 0)
  obtain ⟨c1, r1, e1⟩ := T1.enc_full (enc_fA 1)
  obtain ⟨cp, rp, ep⟩ := T1.enc_tube (enc_fP Core5h.c1 Core5h.cm1 Core5h.c1 r.cp.v0 r.cp.v1 r.cp.v2)
  obtain ⟨cm, rm, em⟩ := T1.enc_tube (enc_fP Core5h.c1 Core5h.cm1 Core5h.cm1 r.cm.v0 r.cm.v1 r.cm.v2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← e0]; exact T1.pos_of_lo D_eq Cr_pos hD0 hb r0 hA0
  · rw [← e1]; exact T1.neg_of_hi D_eq Cr_pos hD0 hb r1 hA1
  · have h := T1.neg_of_hi D_eq Cr_pos hD0 hb rp hHp
    have := ep z ρ a b
    have := mul_nonpos_of_nonneg_of_nonpos hρ h.le
    linarith
  · have h := T1.neg_of_hi D_eq Cr_pos hD0 hb rm hHm
    have := em z ρ a b
    have := mul_nonpos_of_nonneg_of_nonpos hρ h.le
    linarith

/-! ## 4. 頂点と、式の形 -/

/-- `2·(頂点 j)`：`j = 2k + t`。 -/
def Vv (j : ℕ) : Fin 3 → ℝ := ![vX (j / 2), vY (j / 2), zcR j]

theorem zcR_abs (j : ℕ) : |zcR j| = 3 / 2 := by
  unfold zcR
  split_ifs
  · rw [abs_of_pos (by norm_num)]
  · rw [abs_neg, abs_of_pos (by norm_num)]

theorem mv_eq (i j : ℕ) (a b c : ℝ) :
    mv i j a b c = (row i).1 a b c * Vv j 0 + (row i).2.1 a b c * Vv j 1
      + (row i).2.2 a b c * Vv j 2 := by
  simp only [mv, Vv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, fadd, fsc, fcm]
  ring

theorem fP_eq (σ0 σ1 σ2 : ℤ) (v0 v1 v2 : ℕ) (a b c : ℝ) :
    fP σ0 σ1 σ2 v0 v1 v2 a b c =
      m00 a b c * (σ0 * S5 * nn a b c + mv 0 v0 a b c)
      + m10 a b c * (σ1 * S5 * nn a b c + mv 1 v1 a b c)
      + m20 a b c * (σ2 * S5 * nn a b c + mv 2 v2 a b c) - Kc * (nn a b c * nn a b c) := by
  simp only [fP, fsub, fadd, fmul, fA, sn, fsc, fcm, row]
  ring

/-! ## 5. 近傍の定理（幾何の形） -/

set_option maxHeartbeats 1000000 in
/-- **近傍の定理（幾何の形）。** `Rm = M(q)/N`、駒の頂点の像が容器の中（`hbox`）で、面 0 の式が 0 以下なら、
`−(Rm e₀)·τ < K/2`（面 0 が中心を内側に置く）。 -/
theorem near_core_t {a b c N s : ℝ} (hN : 0 < N) (hNe : nn a b c = N) (Rm : M3)
    (hM : ∀ i j, mM a b c i j = N * Rm i j) (hs : s < S5) (τ : Fin 3 → ℝ)
    (hbox : ∀ j : ℕ, ∀ i : Fin 3,
      |Rm i 0 * (Vv j 0 / 2) + Rm i 1 * (Vv j 1 / 2) + Rm i 2 * (Vv j 2 / 2) + τ i| ≤ s / 2)
    {v0 v1 v2 : ℕ} {σ2 : ℤ} (hσ : σ2 = 1 ∨ σ2 = -1)
    (hA0 : 0 < fA 0 a b c) (hA1 : fA 1 a b c < 0) (hA2 : 0 ≤ σ2 * fA 2 a b c)
    (hP : fP Core5h.c1 Core5h.cm1 σ2 v0 v1 v2 a b c ≤ 0) :
    -(Rm 0 0 * τ 0 + Rm 1 0 * τ 1 + Rm 2 0 * τ 2) < Kc / 2 := by
  have h00 : m00 a b c = N * Rm 0 0 := by simpa [mM] using hM 0 0
  have h01 : m01 a b c = N * Rm 0 1 := by simpa [mM] using hM 0 1
  have h02 : m02 a b c = N * Rm 0 2 := by simpa [mM] using hM 0 2
  have h10 : m10 a b c = N * Rm 1 0 := by simpa [mM] using hM 1 0
  have h11 : m11 a b c = N * Rm 1 1 := by simpa [mM] using hM 1 1
  have h12 : m12 a b c = N * Rm 1 2 := by simpa [mM] using hM 1 2
  have h20 : m20 a b c = N * Rm 2 0 := by simpa [mM] using hM 2 0
  have h21 : m21 a b c = N * Rm 2 1 := by simpa [mM] using hM 2 1
  have h22 : m22 a b c = N * Rm 2 2 := by simpa [mM] using hM 2 2
  have hσ' : (σ2 : ℝ) = 1 ∨ (σ2 : ℝ) = -1 := by
    rcases hσ with rfl | rfl
    · left; norm_num
    · right; norm_num
  have a0 : 0 < Rm 0 0 := by
    have : fA 0 a b c = N * Rm 0 0 := h00
    rw [this] at hA0; exact (mul_pos_iff_of_pos_left hN).1 hA0
  have a1 : Rm 1 0 < 0 := by
    have : fA 1 a b c = N * Rm 1 0 := h10
    rw [this] at hA1
    by_contra hc; push_neg at hc
    have := mul_nonneg hN.le hc; linarith
  have a2 : 0 ≤ (σ2 : ℝ) * Rm 2 0 := by
    have : fA 2 a b c = N * Rm 2 0 := h20
    rw [this, show (σ2 : ℝ) * (N * Rm 2 0) = N * ((σ2 : ℝ) * Rm 2 0) by ring] at hA2
    exact (mul_nonneg_iff_of_pos_left hN).1 hA2
  set w0 := Rm 0 0 * (Vv v0 0 / 2) + Rm 0 1 * (Vv v0 1 / 2) + Rm 0 2 * (Vv v0 2 / 2) with hw0
  set w1 := Rm 1 0 * (Vv v1 0 / 2) + Rm 1 1 * (Vv v1 1 / 2) + Rm 1 2 * (Vv v1 2 / 2) with hw1
  set w2 := Rm 2 0 * (Vv v2 0 / 2) + Rm 2 1 * (Vv v2 1 / 2) + Rm 2 2 * (Vv v2 2 / 2) with hw2
  have eP : fP Core5h.c1 Core5h.cm1 σ2 v0 v1 v2 a b c = N ^ 2 * (Rm 0 0 * (S5 + 2 * w0)
      + Rm 1 0 * (-S5 + 2 * w1) + Rm 2 0 * (σ2 * S5 + 2 * w2) - Kc) := by
    rw [fP_eq, mv_eq, mv_eq, mv_eq]
    simp only [row, h00, h01, h02, h10, h11, h12, h20, h21, h22, hNe, hw0, hw1, hw2, Core5h.c1, Core5h.cm1]
    push_cast
    ring
  have hN2 : 0 < N ^ 2 := by positivity
  have hPle : Rm 0 0 * (S5 + 2 * w0) + Rm 1 0 * (-S5 + 2 * w1)
      + Rm 2 0 * (σ2 * S5 + 2 * w2) - Kc ≤ 0 := by
    rw [eP] at hP
    by_contra hc; push_neg at hc
    have := mul_pos hN2 hc; linarith
  have b0 : -Rm 0 0 * τ 0 ≤ Rm 0 0 * (1 * s / 2 + w0) :=
    T1.axis_bd (Or.inl rfl) (by linarith : (0 : ℝ) ≤ 1 * Rm 0 0) (hbox v0 0)
  have b1 : -Rm 1 0 * τ 1 ≤ Rm 1 0 * (-1 * s / 2 + w1) :=
    T1.axis_bd (Or.inr rfl) (by linarith : (0 : ℝ) ≤ -1 * Rm 1 0) (hbox v1 1)
  have b2 : -Rm 2 0 * τ 2 ≤ Rm 2 0 * ((σ2 : ℝ) * s / 2 + w2) := T1.axis_bd hσ' a2 (hbox v2 2)
  have s0 : Rm 0 0 * s < Rm 0 0 * S5 := mul_lt_mul_of_pos_left hs a0
  have s1 : -Rm 1 0 * s ≤ -Rm 1 0 * S5 := mul_le_mul_of_nonneg_left hs.le (by linarith)
  have s2 : (σ2 : ℝ) * Rm 2 0 * s ≤ (σ2 : ℝ) * Rm 2 0 * S5 := mul_le_mul_of_nonneg_left hs.le a2
  linarith [b0, b1, b2, s0, s1, s2, hPle]

/-! ## 6. `u = 0` の式：`P(z, 0, 0) = z·Q₁(z)` -/

/-- **`u = 0` の面 0 の式（`z ≥ 0` の側）。** 軸 0 の頂点が `k = 2`、軸 1 の頂点が `k = 1` なら、どの枝でも 0 以下：
`P(z, 0, 0) = z·Q₁(z)` で、`Q₁` は `0 ≤ z ≤ 1/20` で負（係数は作業用の sympy の割り算、設計 37 節）。 -/
theorem fP_zero_p (σ2 : ℤ) {v0 v1 : ℕ} (v2 : ℕ) (h0 : v0 / 2 = 2) (h1 : v1 / 2 = 1) {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 20) :
    fP Core5h.c1 Core5h.cm1 σ2 v0 v1 v2 z 0 0 ≤ 0 := by
  have h5 := P5.h5
  have hW := P5.hW
  obtain ⟨r1, r2, w1, w2, p1, p2⟩ := P5.bnd
  have e : fP Core5h.c1 Core5h.cm1 σ2 v0 v1 v2 z 0 0
      = z * ((-16*Pc + 8*√5/5 - 48*Wc + 104/5) + (24*Pc/5 - 8*Wc) * z + (-16*Pc + 72*√5/5 - 48*Wc - 24/5) * z ^ 2 + (-8*Pc - 8*Wc) * z ^ 3) := by
    rw [fP_eq, mv_eq, mv_eq, mv_eq]
    simp only [row, Vv, h0, h1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Core5h.c1, Core5h.cm1]
    simp only [vX, vY]
    simp only [m00, m01, m02, m10, m11, m12, m20, m21, m22, nn, ww, xx,
      yy, zz, xy, wz, xz, wy, yz, wx, qW, qX, qY, qZ, pA, pB,
      pU1, pU2, fsub, fadd, fmul, fsc, fcm, flin, S5, Kc, A1c, A2c, Phc, Pc, Zc]
    push_cast
    linear_combination (-17*√5^2*Wc*z^4/50 - √5^2*Wc*z^3 + 4*√5^2*Wc*z^2/25 - √5^2*Wc*z + 33*√5^2*Wc/50 + 11*√5^2*z^4/10 - 7*√5^2*z^3/5 - 11*√5^2*z/5 - 11*√5^2/10 + 17*√5*Wc^3*z^4/20 + 5*√5*Wc^3*z^3/2 - 2*√5*Wc^3*z^2/5 + 5*√5*Wc^3*z/2 - 33*√5*Wc^3/20 - 11*√5*Wc^2*z^4/4 + 7*√5*Wc^2*z^3/2 + 11*√5*Wc^2*z/2 + 11*√5*Wc^2/4 + 9*√5*Wc*z^4/20 - 7*√5*Wc*z^3/10 - 24*√5*Wc*z^2/5 - 7*√5*Wc*z/10 - 17*√5*Wc/20 - 11*√5*z^4/4 + 419*√5*z^3/50 + 151*√5*z/50 + 11*√5/4 + 7*Wc^3*z^4/4 + 11*Wc^3*z^3/2 + 11*Wc^3*z/2 - 15*Wc^3/4 - 25*Wc^2*z^4/4 + 53*Wc^2*z^3/10 + 137*Wc^2*z/10 + 25*Wc^2/4 + 69*Wc*z^4/20 + 5*Wc*z^3/2 - 66*Wc*z^2/5 + 5*Wc*z/2 - 101*Wc/20 - 47*z^4/4 + 43*z^3/2 + 39*z/2 + 47/4) * hW
      + (17*√5*Wc*z^4/25 + 2*√5*Wc*z^3 - 8*√5*Wc*z^2/25 + 2*√5*Wc*z - 33*√5*Wc/25 - 11*√5*z^4/5 + 14*√5*z^3/5 + 22*√5*z/5 + 11*√5/5 - 13*Wc*z^4/5 - 18*Wc*z^3/5 + 52*Wc*z^2/5 - 18*Wc*z/5 + 5*Wc + 11*z^4 - 594*z^3/25 - 426*z/25 - 11) * h5
  rw [e]
  have a1 : -16*Pc + 8*√5/5 - 48*Wc + 104/5 ≤ -(28 / 10) := by linarith
  have a2 : 24*Pc/5 - 8*Wc ≤ 9 / 10 := by linarith
  have a3 : -16*Pc + 72*√5/5 - 48*Wc - 24/5 ≤ 1 / 4 := by linarith
  have a4 : -8*Pc - 8*Wc ≤ 0 := by linarith
  have t2 := mul_nonneg (sub_nonneg.2 a2) hz0
  have t3 := mul_nonneg (sub_nonneg.2 a3) (sq_nonneg z)
  have t4 := mul_nonneg (sub_nonneg.2 a4) (pow_nonneg hz0 3)
  have q2 : z ^ 2 ≤ 1 / 20 * z := by nlinarith [mul_nonneg hz0 (by linarith : (0 : ℝ) ≤ 1 / 20 - z)]
  have hin : ((-16*Pc + 8*√5/5 - 48*Wc + 104/5) + (24*Pc/5 - 8*Wc) * z + (-16*Pc + 72*√5/5 - 48*Wc - 24/5) * z ^ 2 + (-8*Pc - 8*Wc) * z ^ 3) ≤ 0 := by linarith
  exact mul_nonpos_of_nonneg_of_nonpos hz0 hin

/-- **`u = 0` の面 0 の式（`z ≤ 0` の側）。** 軸 0 の頂点が `k = 3`、軸 1 の頂点が `k = 1` なら、どの枝でも 0 以下：
`P(z, 0, 0) = z·Q₁(z)` で、`Q₁` は `−1/20 ≤ z ≤ 0` で正（係数は作業用の sympy の割り算、設計 37 節）。 -/
theorem fP_zero_n (σ2 : ℤ) {v0 v1 : ℕ} (v2 : ℕ) (h0 : v0 / 2 = 3) (h1 : v1 / 2 = 1) {z : ℝ}
    (hz0 : z ≤ 0) (hz1 : -(1 / 20) ≤ z) :
    fP Core5h.c1 Core5h.cm1 σ2 v0 v1 v2 z 0 0 ≤ 0 := by
  have h5 := P5.h5
  have hW := P5.hW
  obtain ⟨r1, r2, w1, w2, p1, p2⟩ := P5.bnd
  have e : fP Core5h.c1 Core5h.cm1 σ2 v0 v1 v2 z 0 0
      = z * ((-16*Pc + 24*√5/5 - 48*Wc + 88/5) + (-8*Pc/5 + 24*Wc) * z + (-16*Pc + 56*√5/5 - 48*Wc - 8/5) * z ^ 2 + (-8*Pc - 8*Wc) * z ^ 3) := by
    rw [fP_eq, mv_eq, mv_eq, mv_eq]
    simp only [row, Vv, h0, h1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Core5h.c1, Core5h.cm1]
    simp only [vX, vY]
    simp only [m00, m01, m02, m10, m11, m12, m20, m21, m22, nn, ww, xx,
      yy, zz, xy, wz, xz, wy, yz, wx, qW, qX, qY, qZ, pA, pB,
      pU1, pU2, fsub, fadd, fmul, fsc, fcm, flin, S5, Kc, A1c, A2c, Phc, Pc, Zc]
    push_cast
    linear_combination (-19*√5^2*Wc*z^4/50 - √5^2*Wc*z^3 + 6*√5^2*Wc*z^2/25 - √5^2*Wc*z + 31*√5^2*Wc/50 + 11*√5^2*z^4/10 - 41*√5^2*z^3/25 - 49*√5^2*z/25 - 11*√5^2/10 + 19*√5*Wc^3*z^4/20 + 5*√5*Wc^3*z^3/2 - 3*√5*Wc^3*z^2/5 + 5*√5*Wc^3*z/2 - 31*√5*Wc^3/20 - 11*√5*Wc^2*z^4/4 + 41*√5*Wc^2*z^3/10 + 49*√5*Wc^2*z/10 + 11*√5*Wc^2/4 + 7*√5*Wc*z^4/20 - 7*√5*Wc*z^3/10 - 19*√5*Wc*z^2/5 - 7*√5*Wc*z/10 - 19*√5*Wc/20 - 11*√5*z^4/4 + 393*√5*z^3/50 + 177*√5*z/50 + 11*√5/4 + 9*Wc^3*z^4/4 + 11*Wc^3*z^3/2 - Wc^3*z^2 + 11*Wc^3*z/2 - 13*Wc^3/4 - 25*Wc^2*z^4/4 + 91*Wc^2*z^3/10 + 99*Wc^2*z/10 + 25*Wc^2/4 + 63*Wc*z^4/20 + 5*Wc*z^3/2 - 27*Wc*z^2/5 + 5*Wc*z/2 - 107*Wc/20 - 47*z^4/4 + 45*z^3/2 + 37*z/2 + 47/4) * hW
      + (19*√5*Wc*z^4/25 + 2*√5*Wc*z^3 - 12*√5*Wc*z^2/25 + 2*√5*Wc*z - 31*√5*Wc/25 - 11*√5*z^4/5 + 82*√5*z^3/25 + 98*√5*z/25 + 11*√5/5 - 13*Wc*z^4/5 - 18*Wc*z^3/5 + 44*Wc*z^2/5 - 18*Wc*z/5 + 5*Wc + 11*z^4 - 598*z^3/25 - 422*z/25 - 11) * h5
  rw [e]
  have a1 : 1 ≤ -16*Pc + 24*√5/5 - 48*Wc + 88/5 := by linarith
  have a2 : -8*Pc/5 + 24*Wc ≤ 7 := by linarith
  have a3 : -4 ≤ -16*Pc + 56*√5/5 - 48*Wc - 8/5 := by linarith
  have a4 : -8*Pc - 8*Wc ≤ 0 := by linarith
  have hz' : 0 ≤ -z := by linarith
  have t2 := mul_nonneg (sub_nonneg.2 a2) hz'
  have t3 := mul_nonneg (sub_nonneg.2 a3) (sq_nonneg z)
  have t4 := mul_nonneg (sub_nonneg.2 a4) (pow_nonneg hz' 3)
  have q2 : z ^ 2 ≤ 1 / 20 * -z := by nlinarith [mul_nonneg hz' (by linarith : (0 : ℝ) ≤ 1 / 20 + z)]
  have hin : 0 ≤ ((-16*Pc + 24*√5/5 - 48*Wc + 88/5) + (-8*Pc/5 + 24*Wc) * z + (-16*Pc + 56*√5/5 - 48*Wc - 8/5) * z ^ 2 + (-8*Pc - 8*Wc) * z ^ 3) := by linarith
  exact mul_nonpos_of_nonpos_of_nonneg hz0 hin

/-! ## 7. 管の箱の点で -/

/-- 領域 1 つの点での、近傍の定理（`z ≥ 0` の側、軸 0 の頂点は `k = 2`）。 -/
theorem near_region_p {r : TRegion} (hr : Core5h.regionOk tb1 VI Pr5l15NearD.D r = true)
    (hv : r.cp.v0 / 2 = 2 ∧ r.cp.v1 / 2 = 1 ∧ r.cm.v0 / 2 = 2 ∧ r.cm.v1 / 2 = 1)
    {z ρ a b : ℝ} (hb : BoxMem 1000 [z, ρ, a, b] (List.zipWith Iv.mk r.lo r.hi)) (hρ : 0 ≤ ρ)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 20)
    {N s : ℝ} (hN : 0 < N) (hNe : nn z (ρ * a) (ρ * b) = N) (Rm : M3)
    (hM : ∀ i j, mM z (ρ * a) (ρ * b) i j = N * Rm i j) (hs : s < S5) (τ : Fin 3 → ℝ)
    (hbox : ∀ j : ℕ, ∀ i : Fin 3,
      |Rm i 0 * (Vv j 0 / 2) + Rm i 1 * (Vv j 1 / 2) + Rm i 2 * (Vv j 2 / 2) + τ i| ≤ s / 2) :
    -(Rm 0 0 * τ 0 + Rm 1 0 * τ 1 + Rm 2 0 * τ 2) < Kc / 2 := by
  obtain ⟨hA0, hA1, hPp, hPm⟩ := region_sound hr hb hρ
  rcases le_or_gt 0 (fA 2 z (ρ * a) (ρ * b)) with h2 | h2
  · exact near_core_t hN hNe Rm hM hs τ hbox (Or.inl rfl) hA0 hA1 (by simp [Core5h.c1]; exact h2)
      (hPp.trans (fP_zero_p Core5h.c1 _ hv.1 hv.2.1 hz0 hz1))
  · exact near_core_t hN hNe Rm hM hs τ hbox (Or.inr rfl) hA0 hA1 (by simp [Core5h.cm1]; linarith)
      (hPm.trans (fP_zero_p Core5h.cm1 _ hv.2.2.1 hv.2.2.2 hz0 hz1))

/-- 領域 1 つの点での、近傍の定理（`z ≤ 0` の側、軸 0 の頂点は `k = 3`）。 -/
theorem near_region_n {r : TRegion} (hr : Core5h.regionOk tb1 VI Pr5l15NearD.D r = true)
    (hv : r.cp.v0 / 2 = 3 ∧ r.cp.v1 / 2 = 1 ∧ r.cm.v0 / 2 = 3 ∧ r.cm.v1 / 2 = 1)
    {z ρ a b : ℝ} (hb : BoxMem 1000 [z, ρ, a, b] (List.zipWith Iv.mk r.lo r.hi)) (hρ : 0 ≤ ρ)
    (hz0 : z ≤ 0) (hz1 : -(1 / 20) ≤ z)
    {N s : ℝ} (hN : 0 < N) (hNe : nn z (ρ * a) (ρ * b) = N) (Rm : M3)
    (hM : ∀ i j, mM z (ρ * a) (ρ * b) i j = N * Rm i j) (hs : s < S5) (τ : Fin 3 → ℝ)
    (hbox : ∀ j : ℕ, ∀ i : Fin 3,
      |Rm i 0 * (Vv j 0 / 2) + Rm i 1 * (Vv j 1 / 2) + Rm i 2 * (Vv j 2 / 2) + τ i| ≤ s / 2) :
    -(Rm 0 0 * τ 0 + Rm 1 0 * τ 1 + Rm 2 0 * τ 2) < Kc / 2 := by
  obtain ⟨hA0, hA1, hPp, hPm⟩ := region_sound hr hb hρ
  rcases le_or_gt 0 (fA 2 z (ρ * a) (ρ * b)) with h2 | h2
  · exact near_core_t hN hNe Rm hM hs τ hbox (Or.inl rfl) hA0 hA1 (by simp [Core5h.c1]; exact h2)
      (hPp.trans (fP_zero_n Core5h.c1 _ hv.1 hv.2.1 hz0 hz1))
  · exact near_core_t hN hNe Rm hM hs τ hbox (Or.inr rfl) hA0 hA1 (by simp [Core5h.cm1]; linarith)
      (hPm.trans (fP_zero_n Core5h.cm1 _ hv.2.2.1 hv.2.2.2 hz0 hz1))

/-- `(u₁, u₂)` を `ρ·(a, b)`（`a`・`b` の片方が ±1）に書く。軸 0 の側は `b` の符号でも分ける。 -/
theorem polar {u1 u2 : ℝ} (h1 : |u1| ≤ 52 / 1000) (h2 : |u2| ≤ 52 / 1000) :
    ∃ ρ a b : ℝ, 0 ≤ ρ ∧ ρ ≤ 52 / 1000 ∧ u1 = ρ * a ∧ u2 = ρ * b ∧
      ((a = -1 ∧ -1 ≤ b ∧ b ≤ 0) ∨ (a = -1 ∧ 0 ≤ b ∧ b ≤ 1) ∨ (a = 1 ∧ -1 ≤ b ∧ b ≤ 0) ∨
        (a = 1 ∧ 0 ≤ b ∧ b ≤ 1) ∨ (b = -1 ∧ -1 ≤ a ∧ a ≤ 1) ∨ (b = 1 ∧ -1 ≤ a ∧ a ≤ 1)) := by
  obtain ⟨al, au⟩ := abs_le.1 h1
  obtain ⟨bl, bu⟩ := abs_le.1 h2
  rcases le_total |u2| |u1| with hab | hab
  · rcases le_or_gt 0 u1 with hu | hu
    · obtain ⟨b, hb, hbl, hbu⟩ := T1.exists_ratio (x := u1) (y := u2) (by rwa [abs_of_nonneg hu] at hab)
      rcases le_total b 0 with hb0 | hb0
      · exact ⟨u1, 1, b, hu, au, (mul_one _).symm, hb.symm, Or.inr (Or.inr (Or.inl ⟨rfl, hbl, hb0⟩))⟩
      · exact ⟨u1, 1, b, hu, au, (mul_one _).symm, hb.symm,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb0, hbu⟩)))⟩
    · obtain ⟨b, hb, hbl, hbu⟩ := T1.exists_ratio (x := -u1) (y := u2) (by rwa [abs_of_neg hu] at hab)
      rcases le_total b 0 with hb0 | hb0
      · exact ⟨-u1, -1, b, by linarith, by linarith, by ring, hb.symm, Or.inl ⟨rfl, hbl, hb0⟩⟩
      · exact ⟨-u1, -1, b, by linarith, by linarith, by ring, hb.symm, Or.inr (Or.inl ⟨rfl, hb0, hbu⟩)⟩
  · rcases le_or_gt 0 u2 with hu | hu
    · obtain ⟨a, ha, hal, hau⟩ := T1.exists_ratio (x := u2) (y := u1) (by rwa [abs_of_nonneg hu] at hab)
      exact ⟨u2, a, 1, hu, bu, ha.symm, (mul_one _).symm,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hal, hau⟩))))⟩
    · obtain ⟨a, ha, hal, hau⟩ := T1.exists_ratio (x := -u2) (y := u1) (by rwa [abs_of_neg hu] at hab)
      exact ⟨-u2, a, -1, by linarith, by linarith, ha.symm, by ring,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hal, hau⟩))))⟩

/-- **管の箱の近傍の定理。** `|z| ≤ 1/20`・`|u₁|, |u₂| ≤ 52/1000` の `q = q* ⊗ (1, 0, 0, z) ⊗ (1, u₁, u₂, 0)` の
置き方で、駒の頂点の像が容器の中なら、面 0 が中心を内側に置く。 -/
theorem near_tube {z u1 u2 : ℝ} (hz : |z| ≤ 1 / 20) (h1 : |u1| ≤ 52 / 1000) (h2 : |u2| ≤ 52 / 1000)
    {N s : ℝ} (hN : 0 < N) (hNe : nn z u1 u2 = N) (Rm : M3) (hM : ∀ i j, mM z u1 u2 i j = N * Rm i j)
    (hs : s < S5) (τ : Fin 3 → ℝ)
    (hbox : ∀ j : ℕ, ∀ i : Fin 3,
      |Rm i 0 * (Vv j 0 / 2) + Rm i 1 * (Vv j 1 / 2) + Rm i 2 * (Vv j 2 / 2) + τ i| ≤ s / 2) :
    -(Rm 0 0 * τ 0 + Rm 1 0 * τ 1 + Rm 2 0 * τ 2) < Kc / 2 := by
  obtain ⟨zl, zu⟩ := abs_le.1 hz
  obtain ⟨ρ, a, b, hρ0, hρ1, rfl, rfl, hc⟩ := polar h1 h2
  rcases le_total 0 z with hz0 | hz0
  · rcases hc with ⟨rfl, hl, hu⟩ | ⟨rfl, hl, hu⟩ | ⟨rfl, hl, hu⟩ | ⟨rfl, hl, hu⟩ | ⟨rfl, hl, hu⟩ | ⟨rfl, hl, hu⟩
    · rcases le_total b (-(1 / 2)) with hb | hb
      · exact near_region_p Pr5l15NearD.regp0a (by decide)
          (T1.box4 (l0 := 0) (h0 := 50) (l1 := 0) (h1 := 52) (l2 := -1000) (h2 := -1000) (l3 := -1000) (h3 := -500)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith))
          hρ0 hz0 (by linarith) hN hNe Rm hM hs τ hbox
      · exact near_region_p Pr5l15NearD.regp0b (by decide)
          (T1.box4 (l0 := 0) (h0 := 50) (l1 := 0) (h1 := 52) (l2 := -1000) (h2 := -1000) (l3 := -500) (h3 := 0)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith))
          hρ0 hz0 (by linarith) hN hNe Rm hM hs τ hbox
    · exact near_region_p Pr5l15NearD.regp1 (by decide)
        (T1.box4 (l0 := 0) (h0 := 50) (l1 := 0) (h1 := 52) (l2 := -1000) (h2 := -1000) (l3 := 0) (h3 := 1000)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith))
        hρ0 hz0 (by linarith) hN hNe Rm hM hs τ hbox
    · exact near_region_p Pr5l15NearD.regp2 (by decide)
        (T1.box4 (l0 := 0) (h0 := 50) (l1 := 0) (h1 := 52) (l2 := 1000) (h2 := 1000) (l3 := -1000) (h3 := 0)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith))
        hρ0 hz0 (by linarith) hN hNe Rm hM hs τ hbox
    · rcases le_total b (1 / 2) with hb | hb
      · exact near_region_p Pr5l15NearD.regp3a (by decide)
          (T1.box4 (l0 := 0) (h0 := 50) (l1 := 0) (h1 := 52) (l2 := 1000) (h2 := 1000) (l3 := 0) (h3 := 500)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith))
          hρ0 hz0 (by linarith) hN hNe Rm hM hs τ hbox
      · exact near_region_p Pr5l15NearD.regp3b (by decide)
          (T1.box4 (l0 := 0) (h0 := 50) (l1 := 0) (h1 := 52) (l2 := 1000) (h2 := 1000) (l3 := 500) (h3 := 1000)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith))
          hρ0 hz0 (by linarith) hN hNe Rm hM hs τ hbox
    · exact near_region_p Pr5l15NearD.regp4 (by decide)
        (T1.box4 (l0 := 0) (h0 := 50) (l1 := 0) (h1 := 52) (l2 := -1000) (h2 := 1000) (l3 := -1000) (h3 := -1000)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith))
        hρ0 hz0 (by linarith) hN hNe Rm hM hs τ hbox
    · exact near_region_p Pr5l15NearD.regp5 (by decide)
        (T1.box4 (l0 := 0) (h0 := 50) (l1 := 0) (h1 := 52) (l2 := -1000) (h2 := 1000) (l3 := 1000) (h3 := 1000)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith))
        hρ0 hz0 (by linarith) hN hNe Rm hM hs τ hbox
  · rcases hc with ⟨rfl, hl, hu⟩ | ⟨rfl, hl, hu⟩ | ⟨rfl, hl, hu⟩ | ⟨rfl, hl, hu⟩ | ⟨rfl, hl, hu⟩ | ⟨rfl, hl, hu⟩
    · rcases le_total b (-(1 / 2)) with hb | hb
      · exact near_region_n Pr5l15NearD.regn0a (by decide)
          (T1.box4 (l0 := -50) (h0 := 0) (l1 := 0) (h1 := 52) (l2 := -1000) (h2 := -1000) (l3 := -1000) (h3 := -500)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith))
          hρ0 hz0 (by linarith) hN hNe Rm hM hs τ hbox
      · exact near_region_n Pr5l15NearD.regn0b (by decide)
          (T1.box4 (l0 := -50) (h0 := 0) (l1 := 0) (h1 := 52) (l2 := -1000) (h2 := -1000) (l3 := -500) (h3 := 0)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith))
          hρ0 hz0 (by linarith) hN hNe Rm hM hs τ hbox
    · exact near_region_n Pr5l15NearD.regn1 (by decide)
        (T1.box4 (l0 := -50) (h0 := 0) (l1 := 0) (h1 := 52) (l2 := -1000) (h2 := -1000) (l3 := 0) (h3 := 1000)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith))
        hρ0 hz0 (by linarith) hN hNe Rm hM hs τ hbox
    · exact near_region_n Pr5l15NearD.regn2 (by decide)
        (T1.box4 (l0 := -50) (h0 := 0) (l1 := 0) (h1 := 52) (l2 := 1000) (h2 := 1000) (l3 := -1000) (h3 := 0)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith))
        hρ0 hz0 (by linarith) hN hNe Rm hM hs τ hbox
    · rcases le_total b (1 / 2) with hb | hb
      · exact near_region_n Pr5l15NearD.regn3a (by decide)
          (T1.box4 (l0 := -50) (h0 := 0) (l1 := 0) (h1 := 52) (l2 := 1000) (h2 := 1000) (l3 := 0) (h3 := 500)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith))
          hρ0 hz0 (by linarith) hN hNe Rm hM hs τ hbox
      · exact near_region_n Pr5l15NearD.regn3b (by decide)
          (T1.box4 (l0 := -50) (h0 := 0) (l1 := 0) (h1 := 52) (l2 := 1000) (h2 := 1000) (l3 := 500) (h3 := 1000)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
            (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith))
          hρ0 hz0 (by linarith) hN hNe Rm hM hs τ hbox
    · exact near_region_n Pr5l15NearD.regn4 (by decide)
        (T1.box4 (l0 := -50) (h0 := 0) (l1 := 0) (h1 := 52) (l2 := -1000) (h2 := 1000) (l3 := -1000) (h3 := -1000)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith))
        hρ0 hz0 (by linarith) hN hNe Rm hM hs τ hbox
    · exact near_region_n Pr5l15NearD.regn5 (by decide)
        (T1.box4 (l0 := -50) (h0 := 0) (l1 := 0) (h1 := 52) (l2 := -1000) (h2 := 1000) (l3 := 1000) (h3 := 1000)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith))
        hρ0 hz0 (by linarith) hN hNe Rm hM hs τ hbox

end

end PackLean.NS5L.T5h
