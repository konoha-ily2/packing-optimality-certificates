import PackLean.NS5L.Pr3l1Near
import PackLean.NS5L.Pr6l2NearD
import PackLean.NS5L.Pr6l2NearSpec

/-!
# NS5L 段 4：pr6l2（六角柱 辺 1・長さ 2）の R* の近傍の定理（管の型、実数の側、2026-12-06）

設計 `plan/NS5L_design.md` 30 節（29 節の pr6l3 の写し）。`Pr6l2NearCore` の検査（`Pr6l2NearD.regions_ok`）の意味づけ。pr8l3 の
`Pr8l3Near`（名前空間 `T8`）の写しで、四元数の部分（`T1.pA`…`T1.nn`・`T1.row`・`T1.fA`・`T1.mM` とその `Enc`）は
pr3 のものをそのまま使う（`Zc = 1 − √2` が同じ）。替えたのは頂点 `Vv`・`s* = (√2 + 2√6)/2`・面の定数 `K = √3 = 2·inr 6`。

* `fP_zero`：`P(z, 0, 0) = −16 (3 − 2√2) z² ((2√3 − 3) + (1 + 2√3) z²) ≤ 0`（軸 0・1 の頂点が `k = 3`・`k = 2` のとき、
  `pp/newsolids/ns5l/s4_fpzero.py`）。
* `near_core_t`：面 0 の式が 0 以下なら、容器の中の置き方で面 0 が中心を内側に置く（`< inr 6 = K/2`）。
* `near_tube`：管の箱 `|z| ≤ 1/20`・`‖u‖∞ ≤ 52/1000` の点の置き方で、面 0 が中心を内側に置く。
-/

namespace PackLean.NS5L.T62

open Real PackLean.Formal PackLean.NS5L
open PackLean.NS5L.Core
open PackLean.Formal.PolyLP (M3)

noncomputable section

/-! ## 1. 実数の側の式 -/

abbrev F := ℝ → ℝ → ℝ → ℝ

def Kc : ℝ := √3
def S6 : ℝ := (√2 + 2 * √6) / 2

/-- `Core62.lc` の実数の側：`a = 0` なら `c·p`、そうでなければ `a·K·p`。 -/
def lcF (a c : ℤ) (p : F) : F := if a = 0 then fsc c p else fsc a (fcm Kc p)

def mv (i j : ℕ) : F :=
  let r := T1.row i
  fadd (fadd (lcF (Core62.xa (j / 2)) (Core62.xb (j / 2)) r.1) (lcF (Core62.ya (j / 2)) (Core62.yb (j / 2)) r.2.1))
    (fsc (Core62.zc j) r.2.2)

def sn (σ : ℤ) : F := fsc σ (fcm S6 T1.nn)

def fP (σ0 σ1 σ2 : ℤ) (v0 v1 v2 : ℕ) : F :=
  fsub (fadd (fadd (fmul (T1.fA 0) (fadd (sn σ0) (mv 0 v0))) (fmul (T1.fA 1) (fadd (sn σ1) (mv 1 v1))))
      (fmul (T1.fA 2) (fadd (sn σ2) (mv 2 v2)))) (fcm Kc (fmul T1.nn T1.nn))

/-! ## 2. 区間の係数の多項式が実数の式を表す -/

theorem sqrt2_40 : (14142135623730950488016887242096980785696 : ℝ) / 10 ^ 40 ≤ √2 ∧
    √2 ≤ 14142135623730950488016887242096980785697 / 10 ^ 40 :=
  T1.sqrt_between (by norm_num) (by norm_num) (by norm_num)

theorem sqrt3_40 : (17320508075688772935274463415058723669428 : ℝ) / 10 ^ 40 ≤ √3 ∧
    √3 ≤ 17320508075688772935274463415058723669429 / 10 ^ 40 :=
  T1.sqrt_between (by norm_num) (by norm_num) (by norm_num)

theorem sqrt6_40 : (24494897427831780981972840747058913919659 : ℝ) / 10 ^ 40 ≤ √6 ∧
    √6 ≤ 24494897427831780981972840747058913919660 / 10 ^ 40 :=
  T1.sqrt_between (by norm_num) (by norm_num) (by norm_num)

theorem mem_K : IvMem (T1.Cr * Kc) Pr6l2NearD.K6 := by
  obtain ⟨h1, h2⟩ := sqrt3_40
  simp only [IvMem, T1.Cr, Kc, T1.tbC, Pr6l2NearD.K6]
  push_cast
  constructor <;> linarith

theorem mem_S6 : IvMem (T1.Cr * S6) Pr6l2NearD.S6 := by
  obtain ⟨h1, h2⟩ := sqrt2_40
  obtain ⟨h3, h4⟩ := sqrt6_40
  simp only [IvMem, T1.Cr, S6, T1.tbC, Pr6l2NearD.S6]
  push_cast
  constructor <;> linarith

abbrev tb1 : TB := T1.tb1
abbrev SI : Iv := Pr6l2NearD.S6
abbrev KI : Iv := Pr6l2NearD.K6

theorem enc_lc {a c : ℤ} {p : IP} {f : F} (h : Enc T1.Cr p f) : Enc T1.Cr (Core62.lc tb1 KI a c p) (lcF a c f) := by
  unfold Core62.lc lcF
  split_ifs
  · exact enc_scale h c
  · exact enc_scale (enc_cmul rfl T1.tbC_pos mem_K h) a

theorem enc_mv (i j : ℕ) : Enc T1.Cr (Core62.mv tb1 KI i j) (mv i j) := by
  obtain ⟨h1, h2, h3⟩ := T1.enc_row i
  exact enc_add (enc_add (enc_lc h1) (enc_lc h2)) (enc_scale h3 _)

theorem enc_fA (i : ℕ) : Enc T1.Cr (tb1.fA i) (T1.fA i) := T1.enc_fA i

theorem enc_sn (σ : ℤ) : Enc T1.Cr (Core62.sn tb1 SI σ) (sn σ) :=
  enc_scale (enc_cmul rfl T1.tbC_pos mem_S6 T1.enc_nn) σ

theorem enc_fP (σ0 σ1 σ2 : ℤ) (v0 v1 v2 : ℕ) :
    Enc T1.Cr (Core62.fP tb1 SI KI σ0 σ1 σ2 v0 v1 v2) (fP σ0 σ1 σ2 v0 v1 v2) :=
  enc_sub (enc_add (enc_add (enc_mul rfl T1.tbC_pos (enc_fA 0) (enc_add (enc_sn σ0) (enc_mv 0 v0)))
      (enc_mul rfl T1.tbC_pos (enc_fA 1) (enc_add (enc_sn σ1) (enc_mv 1 v1))))
      (enc_mul rfl T1.tbC_pos (enc_fA 2) (enc_add (enc_sn σ2) (enc_mv 2 v2))))
    (enc_cmul rfl T1.tbC_pos mem_K (enc_mul rfl T1.tbC_pos T1.enc_nn T1.enc_nn))

/-! ## 3. 領域の検査の意味 -/

theorem D_eq : ((Pr6l2NearD.D : ℤ) : ℝ) = 1000 := by norm_num [Pr6l2NearD.D]

set_option maxRecDepth 100000 in
/-- **領域の検査の意味。** -/
theorem region_sound {r : TRegion} (hr : Core62.regionOk tb1 SI KI Pr6l2NearD.D r = true) {z ρ a b : ℝ}
    (hb : BoxMem 1000 [z, ρ, a, b] (List.zipWith Iv.mk r.lo r.hi)) (hρ : 0 ≤ ρ) :
    0 < T1.fA 0 z (ρ * a) (ρ * b) ∧ T1.fA 1 z (ρ * a) (ρ * b) < 0 ∧
      fP Core62.c1 Core62.cm1 Core62.c1 r.cp.v0 r.cp.v1 r.cp.v2 z (ρ * a) (ρ * b) ≤ fP Core62.c1 Core62.cm1 Core62.c1 r.cp.v0 r.cp.v1 r.cp.v2 z 0 0 ∧
      fP Core62.c1 Core62.cm1 Core62.cm1 r.cm.v0 r.cm.v1 r.cm.v2 z (ρ * a) (ρ * b)
        ≤ fP Core62.c1 Core62.cm1 Core62.cm1 r.cm.v0 r.cm.v1 r.cm.v2 z 0 0 := by
  obtain ⟨⟨hA0, hA1⟩, hHp, hHm⟩ := Core62.region_spec hr
  have hD0 : (0 : ℝ) < 1000 := by norm_num
  obtain ⟨c0, r0, e0⟩ := T1.enc_full (enc_fA 0)
  obtain ⟨c1, r1, e1⟩ := T1.enc_full (enc_fA 1)
  obtain ⟨cp, rp, ep⟩ := T1.enc_tube (enc_fP Core62.c1 Core62.cm1 Core62.c1 r.cp.v0 r.cp.v1 r.cp.v2)
  obtain ⟨cm, rm, em⟩ := T1.enc_tube (enc_fP Core62.c1 Core62.cm1 Core62.cm1 r.cm.v0 r.cm.v1 r.cm.v2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← e0]; exact T1.pos_of_lo D_eq T1.Cr_pos hD0 hb r0 hA0
  · rw [← e1]; exact T1.neg_of_hi D_eq T1.Cr_pos hD0 hb r1 hA1
  · have h := T1.neg_of_hi D_eq T1.Cr_pos hD0 hb rp hHp
    have := ep z ρ a b
    have := mul_nonpos_of_nonneg_of_nonpos hρ h.le
    linarith
  · have h := T1.neg_of_hi D_eq T1.Cr_pos hD0 hb rm hHm
    have := em z ρ a b
    have := mul_nonpos_of_nonneg_of_nonpos hρ h.le
    linarith

/-! ## 4. 頂点と、式の形 -/

/-- 頂点の座標の表の値（`2·(頂点)` の `x`・`y`）：`a = 0` なら `c`、そうでなければ `a·K`。 -/
def cv (a c : ℤ) : ℝ := if a = 0 then (c : ℝ) else a * Kc

/-- `2·(頂点 j)`：`j = 2k + t`。 -/
def Vv (j : ℕ) : Fin 3 → ℝ :=
  ![cv (Core62.xa (j / 2)) (Core62.xb (j / 2)), cv (Core62.ya (j / 2)) (Core62.yb (j / 2)), Core62.zc j]

theorem mv_eq (i j : ℕ) (a b c : ℝ) :
    mv i j a b c = (T1.row i).1 a b c * Vv j 0 + (T1.row i).2.1 a b c * Vv j 1
      + (T1.row i).2.2 a b c * Vv j 2 := by
  simp only [mv, lcF, Vv, cv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  split_ifs <;> simp only [fadd, fsc, fcm] <;> ring

theorem fP_eq (σ0 σ1 σ2 : ℤ) (v0 v1 v2 : ℕ) (a b c : ℝ) :
    fP σ0 σ1 σ2 v0 v1 v2 a b c =
      T1.m00 a b c * (σ0 * S6 * T1.nn a b c + mv 0 v0 a b c)
      + T1.m10 a b c * (σ1 * S6 * T1.nn a b c + mv 1 v1 a b c)
      + T1.m20 a b c * (σ2 * S6 * T1.nn a b c + mv 2 v2 a b c) - Kc * (T1.nn a b c * T1.nn a b c) := by
  simp only [fP, fsub, fadd, fmul, T1.fA, sn, fsc, fcm, T1.row]
  ring

/-! ## 5. 近傍の定理（幾何の形） -/

set_option maxHeartbeats 1000000 in
/-- **近傍の定理（幾何の形）。** `Rm = M(q)/N`、駒の頂点の像が容器の中（`hbox`）で、面 0 の式が 0 以下なら、
`−(Rm e₀)·τ < K/2`（面 0 が中心を内側に置く）。 -/
theorem near_core_t {a b c N s : ℝ} (hN : 0 < N) (hNe : T1.nn a b c = N) (Rm : M3)
    (hM : ∀ i j, T1.mM a b c i j = N * Rm i j) (hs : s < S6) (τ : Fin 3 → ℝ)
    (hbox : ∀ j : ℕ, ∀ i : Fin 3,
      |Rm i 0 * (Vv j 0 / 2) + Rm i 1 * (Vv j 1 / 2) + Rm i 2 * (Vv j 2 / 2) + τ i| ≤ s / 2)
    {v0 v1 v2 : ℕ} {σ2 : ℤ} (hσ : σ2 = 1 ∨ σ2 = -1)
    (hA0 : 0 < T1.fA 0 a b c) (hA1 : T1.fA 1 a b c < 0) (hA2 : 0 ≤ σ2 * T1.fA 2 a b c)
    (hP : fP Core62.c1 Core62.cm1 σ2 v0 v1 v2 a b c ≤ 0) :
    -(Rm 0 0 * τ 0 + Rm 1 0 * τ 1 + Rm 2 0 * τ 2) < Kc / 2 := by
  have h00 : T1.m00 a b c = N * Rm 0 0 := by simpa [T1.mM] using hM 0 0
  have h01 : T1.m01 a b c = N * Rm 0 1 := by simpa [T1.mM] using hM 0 1
  have h02 : T1.m02 a b c = N * Rm 0 2 := by simpa [T1.mM] using hM 0 2
  have h10 : T1.m10 a b c = N * Rm 1 0 := by simpa [T1.mM] using hM 1 0
  have h11 : T1.m11 a b c = N * Rm 1 1 := by simpa [T1.mM] using hM 1 1
  have h12 : T1.m12 a b c = N * Rm 1 2 := by simpa [T1.mM] using hM 1 2
  have h20 : T1.m20 a b c = N * Rm 2 0 := by simpa [T1.mM] using hM 2 0
  have h21 : T1.m21 a b c = N * Rm 2 1 := by simpa [T1.mM] using hM 2 1
  have h22 : T1.m22 a b c = N * Rm 2 2 := by simpa [T1.mM] using hM 2 2
  have hσ' : (σ2 : ℝ) = 1 ∨ (σ2 : ℝ) = -1 := by
    rcases hσ with rfl | rfl
    · left; norm_num
    · right; norm_num
  have a0 : 0 < Rm 0 0 := by
    have : T1.fA 0 a b c = N * Rm 0 0 := h00
    rw [this] at hA0; exact (mul_pos_iff_of_pos_left hN).1 hA0
  have a1 : Rm 1 0 < 0 := by
    have : T1.fA 1 a b c = N * Rm 1 0 := h10
    rw [this] at hA1
    by_contra hc; push_neg at hc
    have := mul_nonneg hN.le hc; linarith
  have a2 : 0 ≤ (σ2 : ℝ) * Rm 2 0 := by
    have : T1.fA 2 a b c = N * Rm 2 0 := h20
    rw [this, show (σ2 : ℝ) * (N * Rm 2 0) = N * ((σ2 : ℝ) * Rm 2 0) by ring] at hA2
    exact (mul_nonneg_iff_of_pos_left hN).1 hA2
  set w0 := Rm 0 0 * (Vv v0 0 / 2) + Rm 0 1 * (Vv v0 1 / 2) + Rm 0 2 * (Vv v0 2 / 2) with hw0
  set w1 := Rm 1 0 * (Vv v1 0 / 2) + Rm 1 1 * (Vv v1 1 / 2) + Rm 1 2 * (Vv v1 2 / 2) with hw1
  set w2 := Rm 2 0 * (Vv v2 0 / 2) + Rm 2 1 * (Vv v2 1 / 2) + Rm 2 2 * (Vv v2 2 / 2) with hw2
  have eP : fP Core62.c1 Core62.cm1 σ2 v0 v1 v2 a b c = N ^ 2 * (Rm 0 0 * (S6 + 2 * w0)
      + Rm 1 0 * (-S6 + 2 * w1) + Rm 2 0 * (σ2 * S6 + 2 * w2) - Kc) := by
    rw [fP_eq, mv_eq, mv_eq, mv_eq]
    simp only [T1.row, h00, h01, h02, h10, h11, h12, h20, h21, h22, hNe, hw0, hw1, hw2, Core62.c1, Core62.cm1]
    push_cast
    ring
  have hN2 : 0 < N ^ 2 := by positivity
  have hPle : Rm 0 0 * (S6 + 2 * w0) + Rm 1 0 * (-S6 + 2 * w1)
      + Rm 2 0 * (σ2 * S6 + 2 * w2) - Kc ≤ 0 := by
    rw [eP] at hP
    by_contra hc; push_neg at hc
    have := mul_pos hN2 hc; linarith
  have b0 : -Rm 0 0 * τ 0 ≤ Rm 0 0 * (1 * s / 2 + w0) :=
    T1.axis_bd (Or.inl rfl) (by linarith : (0 : ℝ) ≤ 1 * Rm 0 0) (hbox v0 0)
  have b1 : -Rm 1 0 * τ 1 ≤ Rm 1 0 * (-1 * s / 2 + w1) :=
    T1.axis_bd (Or.inr rfl) (by linarith : (0 : ℝ) ≤ -1 * Rm 1 0) (hbox v1 1)
  have b2 : -Rm 2 0 * τ 2 ≤ Rm 2 0 * ((σ2 : ℝ) * s / 2 + w2) := T1.axis_bd hσ' a2 (hbox v2 2)
  have s0 : Rm 0 0 * s < Rm 0 0 * S6 := mul_lt_mul_of_pos_left hs a0
  have s1 : -Rm 1 0 * s ≤ -Rm 1 0 * S6 := mul_le_mul_of_nonneg_left hs.le (by linarith)
  have s2 : (σ2 : ℝ) * Rm 2 0 * s ≤ (σ2 : ℝ) * Rm 2 0 * S6 := mul_le_mul_of_nonneg_left hs.le a2
  linarith [b0, b1, b2, s0, s1, s2, hPle]

/-! ## 6. `u = 0` の閉じた式 -/

/-- **`u = 0` の面 0 の式。** 軸 0 の頂点が `k = 3`、軸 1 の頂点が `k = 2` なら、どの枝でも 0 以下。
係数は `pp/newsolids/ns5l/s4_fpzero.py`（`√3²` の係数は 0）。 -/
theorem fP_zero (σ2 : ℤ) {v0 v1 : ℕ} (v2 : ℕ) (h0 : v0 / 2 = 3) (h1 : v1 / 2 = 2) (z : ℝ) :
    fP Core62.c1 Core62.cm1 σ2 v0 v1 v2 z 0 0 ≤ 0 := by
  have h2 := T1.sqrt2_sq
  have e : fP Core62.c1 Core62.cm1 σ2 v0 v1 v2 z 0 0
      = -(16 * (3 - 2 * √2) * z ^ 2 * ((2 * √3 - 3) + (1 + 2 * √3) * z ^ 2)) := by
    rw [fP_eq, mv_eq, mv_eq, mv_eq]
    simp only [T1.row, Vv, h0, h1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Core62.c1, Core62.cm1]
    simp only [cv, Core62.xa, Core62.xb, Core62.ya, Core62.yb]
    norm_num
    simp only [T1.m00, T1.m01, T1.m02, T1.m10, T1.m11, T1.m12, T1.m20, T1.m21, T1.m22, T1.nn, T1.ww, T1.xx,
      T1.yy, T1.zz, T1.xy, T1.wz, T1.xz, T1.wy, T1.yz, T1.wx, T1.qW, T1.qX, T1.qY, T1.qZ, T1.pA, T1.pB,
      T1.pU1, T1.pU2, fsub, fadd, fmul, fsc, flin, S6, Kc, T1.Zc, T1.sqrt6_eq]
    push_cast
    linear_combination (√2 ^ 3 * √3 * z ^ 4 + 2 * √2 ^ 3 * √3 * z ^ 3 + 2 * √2 ^ 3 * √3 * z - √2 ^ 3 * √3
      + √2 ^ 3 * z ^ 4 / 2 + √2 ^ 3 * z ^ 3 + √2 ^ 3 * z - √2 ^ 3 / 2 - 8 * √2 ^ 2 * √3 * z ^ 4
      - 4 * √2 ^ 2 * √3 * z ^ 3 - 4 * √2 ^ 2 * √3 * z ^ 2 - 4 * √2 ^ 2 * √3 * z + 4 * √2 ^ 2 * √3
      - 3 * √2 ^ 2 * z ^ 4 - 6 * √2 ^ 2 * z ^ 3 + 2 * √2 ^ 2 * z + 3 * √2 ^ 2 + 22 * √2 * √3 * z ^ 4
      + 4 * √2 * √3 * z ^ 3 + 16 * √2 * √3 * z ^ 2 + 4 * √2 * √3 * z - 6 * √2 * √3 + 11 * √2 * z ^ 4
      + 18 * √2 * z ^ 3 - 24 * √2 * z ^ 2 - 14 * √2 * z - 3 * √2 - 44 * √3 * z ^ 4 - 40 * √3 * z ^ 2
      + 4 * √3 - 24 * z ^ 4 - 8 * z ^ 3 + 72 * z ^ 2 + 8 * z) * h2
  rw [e, neg_nonpos]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have p2 : 0 ≤ 3 - 2 * √2 := by nlinarith [Real.sqrt_nonneg 2]
  have p3 : 0 ≤ (2 * √3 - 3) + (1 + 2 * √3) * z ^ 2 := by
    have : 3 / 2 ≤ √3 := by nlinarith [Real.sqrt_nonneg 3]
    nlinarith [sq_nonneg z]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) p2) (sq_nonneg z)) p3

/-! ## 7. 管の箱の点で -/

theorem reg_ok (r : TRegion) (hr : r ∈ Pr6l2NearD.regions) : Core62.regionOk tb1 SI KI Pr6l2NearD.D r = true :=
  List.all_eq_true.1 Pr6l2NearD.regions_ok r hr

/-- 領域 1 つの点での、近傍の定理。 -/
theorem near_region {r : TRegion} (hr : r ∈ Pr6l2NearD.regions)
    (hv : r.cp.v0 / 2 = 3 ∧ r.cp.v1 / 2 = 2 ∧ r.cm.v0 / 2 = 3 ∧ r.cm.v1 / 2 = 2)
    {z ρ a b : ℝ} (hb : BoxMem 1000 [z, ρ, a, b] (List.zipWith Iv.mk r.lo r.hi)) (hρ : 0 ≤ ρ)
    {N s : ℝ} (hN : 0 < N) (hNe : T1.nn z (ρ * a) (ρ * b) = N) (Rm : M3)
    (hM : ∀ i j, T1.mM z (ρ * a) (ρ * b) i j = N * Rm i j) (hs : s < S6) (τ : Fin 3 → ℝ)
    (hbox : ∀ j : ℕ, ∀ i : Fin 3,
      |Rm i 0 * (Vv j 0 / 2) + Rm i 1 * (Vv j 1 / 2) + Rm i 2 * (Vv j 2 / 2) + τ i| ≤ s / 2) :
    -(Rm 0 0 * τ 0 + Rm 1 0 * τ 1 + Rm 2 0 * τ 2) < Kc / 2 := by
  obtain ⟨hA0, hA1, hPp, hPm⟩ := region_sound (reg_ok r hr) hb hρ
  rcases le_or_gt 0 (T1.fA 2 z (ρ * a) (ρ * b)) with h2 | h2
  · exact near_core_t hN hNe Rm hM hs τ hbox (Or.inl rfl) hA0 hA1 (by simp [Core62.c1]; exact h2)
      (hPp.trans (fP_zero Core62.c1 _ hv.1 hv.2.1 z))
  · exact near_core_t hN hNe Rm hM hs τ hbox (Or.inr rfl) hA0 hA1 (by simp [Core62.cm1]; linarith)
      (hPm.trans (fP_zero Core62.cm1 _ hv.2.2.1 hv.2.2.2 z))

/-- **管の箱の近傍の定理。** `|z| ≤ 1/20`・`|u₁|, |u₂| ≤ 52/1000` の `q = q* ⊗ (1, 0, 0, z) ⊗ (1, u₁, u₂, 0)` の
置き方で、駒の頂点の像が容器の中なら、面 0 が中心を内側に置く。 -/
theorem near_tube {z u1 u2 : ℝ} (hz : |z| ≤ 1 / 20) (h1 : |u1| ≤ 52 / 1000) (h2 : |u2| ≤ 52 / 1000)
    {N s : ℝ} (hN : 0 < N) (hNe : T1.nn z u1 u2 = N) (Rm : M3) (hM : ∀ i j, T1.mM z u1 u2 i j = N * Rm i j)
    (hs : s < S6) (τ : Fin 3 → ℝ)
    (hbox : ∀ j : ℕ, ∀ i : Fin 3,
      |Rm i 0 * (Vv j 0 / 2) + Rm i 1 * (Vv j 1 / 2) + Rm i 2 * (Vv j 2 / 2) + τ i| ≤ s / 2) :
    -(Rm 0 0 * τ 0 + Rm 1 0 * τ 1 + Rm 2 0 * τ 2) < Kc / 2 := by
  obtain ⟨zl, zu⟩ := abs_le.1 hz
  obtain ⟨al, au⟩ := abs_le.1 h1
  obtain ⟨bl, bu⟩ := abs_le.1 h2
  have mem : ∀ (k : ℕ) (hk : k < Pr6l2NearD.regions.length), Pr6l2NearD.regions[k] ∈ Pr6l2NearD.regions :=
    fun k hk => List.getElem_mem hk
  rcases le_total |u2| |u1| with hab | hab
  · rcases le_or_gt 0 u1 with hu | hu
    · obtain ⟨b, rfl, hbl, hbu⟩ := T1.exists_ratio (x := u1) (y := u2) (by rwa [abs_of_nonneg hu] at hab)
      rcases le_total b 0 with hb0 | hb0
      · refine near_region (mem 2 (by decide)) (by decide) (z := z) (ρ := u1) (a := 1) (b := b)
          (T1.box4 (l0 := -50) (h0 := 50) (l1 := 0) (h1 := 52) (l2 := 1000) (h2 := 1000) (l3 := -1000)
            (h3 := 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) hu hN (by rwa [mul_one]) Rm (by rwa [mul_one]) hs τ hbox
          <;> push_cast <;> linarith
      · refine near_region (mem 3 (by decide)) (by decide) (z := z) (ρ := u1) (a := 1) (b := b)
          (T1.box4 (l0 := -50) (h0 := 50) (l1 := 0) (h1 := 52) (l2 := 1000) (h2 := 1000) (l3 := 0)
            (h3 := 1000) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) hu hN (by rwa [mul_one]) Rm (by rwa [mul_one]) hs τ hbox
          <;> push_cast <;> linarith
    · obtain ⟨b, hb, hbl, hbu⟩ := T1.exists_ratio (x := -u1) (y := u2) (by rwa [abs_of_neg hu] at hab)
      subst hb
      rcases le_total b 0 with hb0 | hb0
      · refine near_region (mem 0 (by decide)) (by decide) (z := z) (ρ := -u1) (a := -1) (b := b)
          (T1.box4 (l0 := -50) (h0 := 50) (l1 := 0) (h1 := 52) (l2 := -1000) (h2 := -1000) (l3 := -1000)
            (h3 := 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (by linarith) hN
            (by rwa [show -u1 * -1 = u1 by ring]) Rm (by rwa [show -u1 * -1 = u1 by ring]) hs τ hbox
          <;> push_cast <;> linarith
      · refine near_region (mem 1 (by decide)) (by decide) (z := z) (ρ := -u1) (a := -1) (b := b)
          (T1.box4 (l0 := -50) (h0 := 50) (l1 := 0) (h1 := 52) (l2 := -1000) (h2 := -1000) (l3 := 0)
            (h3 := 1000) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (by linarith) hN
            (by rwa [show -u1 * -1 = u1 by ring]) Rm (by rwa [show -u1 * -1 = u1 by ring]) hs τ hbox
          <;> push_cast <;> linarith
  · rcases le_or_gt 0 u2 with hu | hu
    · obtain ⟨a, rfl, hal, hau⟩ := T1.exists_ratio (x := u2) (y := u1) (by rwa [abs_of_nonneg hu] at hab)
      refine near_region (mem 5 (by decide)) (by decide) (z := z) (ρ := u2) (a := a) (b := 1)
        (T1.box4 (l0 := -50) (h0 := 50) (l1 := 0) (h1 := 52) (l2 := -1000) (h2 := 1000) (l3 := 1000)
          (h3 := 1000) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) hu hN (by rwa [mul_one]) Rm (by rwa [mul_one]) hs τ hbox
        <;> push_cast <;> linarith
    · obtain ⟨a, ha, hal, hau⟩ := T1.exists_ratio (x := -u2) (y := u1) (by rwa [abs_of_neg hu] at hab)
      subst ha
      refine near_region (mem 4 (by decide)) (by decide) (z := z) (ρ := -u2) (a := a) (b := -1)
        (T1.box4 (l0 := -50) (h0 := 50) (l1 := 0) (h1 := 52) (l2 := -1000) (h2 := 1000) (l3 := -1000)
          (h3 := -1000) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (by linarith) hN
          (by rwa [show -u2 * -1 = u2 by ring]) Rm (by rwa [show -u2 * -1 = u2 by ring]) hs τ hbox
        <;> push_cast <;> linarith

end

end PackLean.NS5L.T62
