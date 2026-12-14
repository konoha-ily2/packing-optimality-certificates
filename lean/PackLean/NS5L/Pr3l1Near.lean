import PackLean.NS5L.IvArithSound
import PackLean.NS5L.Pr3l1NearD
import PackLean.NS5L.Pt3

/-!
# NS5L 段 4：pr3（三角柱 辺 1・長さ 1）の R* の近傍の定理（管の型、実数の側、2026-12-06）

設計 `plan/NS5L_design.md` 25.4・26 節。`Pr3l1NearCore` の検査（`Pr3l1NearD.regions_ok`）の意味づけ。

* 実数の式 `T1.fP`…（`Pr3l1NearCore.TB` と同じ形、定数は `Zc = 1 − √2`・`Ss = √6/2`・`Rr = √3`）と、
  区間の係数の多項式がそれを表すこと（`Enc`、組み立てに沿って）。
* `region_sound`：領域の検査に合格した箱の点で、`A₀ > 0`・`A₁ < 0`、枝ごとに `P(z, u) ≤ P(z, 0, 0)`
  （`u` を含む項を `ρ` で割った `H` の上限 < 0）。`Q₀` の検査は使わない。
* `fP_zero`：`P(z, 0, 0) = −3√3 N (1 − √2/2)(A + (1 + √2)B)² ≤ 0`（閉じた式、`A = 1 − Zc z`・`B = Zc + z`）。
* `near_core_t`：面 0 の式が 0 以下なら、容器の中の置き方で面 0 が中心を内側に置く（幾何の形）。
* `near_tube`：管の箱 `|z| ≤ 1/20`・`‖u‖∞ ≤ 52/1000` の点の置き方で、面 0 が中心を内側に置く。
-/

namespace PackLean.NS5L.T1

open Real PackLean.Formal PackLean.NS5L
open PackLean.NS5L.Core
open PackLean.Formal.PolyLP (M3)

noncomputable section

/-! ## 1. 実数の側の式 -/

abbrev F := ℝ → ℝ → ℝ → ℝ

def Zc : ℝ := 1 - √2
def Ss : ℝ := √6 / 2
def Rr : ℝ := √3

def f0 : F := fun _ _ _ => 0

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

def mv (i j : ℕ) : F :=
  let r := row i
  let c0 : F := if j / 2 = 1 then fsc (-2) (fcm Rr r.1) else fcm Rr r.1
  let c1 : F := if j / 2 = 0 then fsc 3 r.2.1 else if j / 2 = 1 then f0 else fsc (-3) r.2.1
  let c2 : F := if j % 2 = 0 then fsc 3 r.2.2 else fsc (-3) r.2.2
  fadd (fadd c0 c1) c2

def fA (i : ℕ) : F := (row i).1

def sn3 (σ : ℤ) : F := fsc (3 * σ) (fcm Ss nn)

def fP (σ0 σ1 σ2 : ℤ) (v0 v1 v2 : ℕ) : F :=
  fsub (fadd (fadd (fmul (fA 0) (fadd (sn3 σ0) (mv 0 v0))) (fmul (fA 1) (fadd (sn3 σ1) (mv 1 v1))))
      (fmul (fA 2) (fadd (sn3 σ2) (mv 2 v2)))) (fcm Rr (fmul nn nn))

/-- 正規化しない回転の行列 `M(q)`、`q = q* ⊗ (1, 0, 0, z) ⊗ (1, u₁, u₂, 0)`。 -/
def mM (a b c : ℝ) : M3 :=
  !![m00 a b c, m01 a b c, m02 a b c; m10 a b c, m11 a b c, m12 a b c; m20 a b c, m21 a b c, m22 a b c]

/-! ## 2. 区間の係数の多項式が実数の式を表す -/

/-- 定数の区間の外向き。 -/
theorem sqrt_between {x a b : ℝ} (hb : 0 ≤ b) (ha : a ^ 2 ≤ x) (hb2 : x ≤ b ^ 2) : a ≤ √x ∧ √x ≤ b :=
  ⟨Real.le_sqrt_of_sq_le ha, (Real.sqrt_le_sqrt hb2).trans_eq (Real.sqrt_sq hb)⟩

def Cr : ℝ := (Pr3l1NearD.tb.C : ℝ)

theorem tbC : Pr3l1NearD.tb.C = 1000000000000000000000000000000 := rfl

theorem tbC_pos : 0 < Pr3l1NearD.tb.C := by rw [tbC]; norm_num

theorem mem_Zc : IvMem (Cr * Zc) Pr3l1NearD.tb.Zc := by
  obtain ⟨h1, h2⟩ := sqrt_between (x := 2) (a := 1414213562373095048801688724209 / 10 ^ 30)
    (b := 1414213562373095048801688724210 / 10 ^ 30) (by norm_num) (by norm_num) (by norm_num)
  simp only [IvMem, Cr, Zc, tbC, Pr3l1NearD.tb]
  push_cast
  constructor <;> linarith

theorem mem_Ss : IvMem (Cr * Ss) Pr3l1NearD.tb.S := by
  obtain ⟨h1, h2⟩ := sqrt_between (x := 6) (a := 2449489742783178098197284074704 / 10 ^ 30)
    (b := 2449489742783178098197284074706 / 10 ^ 30) (by norm_num) (by norm_num) (by norm_num)
  simp only [IvMem, Cr, Ss, tbC, Pr3l1NearD.tb]
  push_cast
  constructor <;> linarith

theorem mem_Rr : IvMem (Cr * Rr) Pr3l1NearD.tb.R := by
  obtain ⟨h1, h2⟩ := sqrt_between (x := 3) (a := 1732050807568877293527446341505 / 10 ^ 30)
    (b := 1732050807568877293527446341506 / 10 ^ 30) (by norm_num) (by norm_num) (by norm_num)
  simp only [IvMem, Cr, Rr, tbC, Pr3l1NearD.tb]
  push_cast
  constructor <;> linarith

theorem mem_one : IvMem (Cr * 1) Pr3l1NearD.tb.one := by
  simp [IvMem, Cr, TB.one]

theorem mem_zero : IvMem (Cr * 0) TB.zero := by simp [IvMem, TB.zero]

theorem mem_negZc : IvMem (Cr * -Zc) (ivNeg Pr3l1NearD.tb.Zc) := by
  rw [mul_neg]; exact ivNeg_mem mem_Zc

theorem enc_nil : Enc Cr [] f0 := ⟨[], .nil, fun _ _ _ => rfl⟩

abbrev tb1 : TB := Pr3l1NearD.tb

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

theorem enc_mv (i j : ℕ) : Enc Cr (tb1.mv i j) (mv i j) := by
  obtain ⟨h1, h2, h3⟩ := enc_row i
  have hR := enc_cmul rfl tbC_pos mem_Rr h1
  simp only [TB.mv, mv]
  split_ifs <;> refine enc_add (enc_add ?_ ?_) ?_ <;>
    first
    | exact enc_scale hR (-2) | exact hR | exact enc_scale h2 3 | exact enc_nil
    | exact enc_scale h2 (-3) | exact enc_scale h3 3 | exact enc_scale h3 (-3)

theorem enc_fA (i : ℕ) : Enc Cr (tb1.fA i) (fA i) := (enc_row i).1

theorem enc_sn3 (σ : ℤ) : Enc Cr (tb1.sn3 σ) (sn3 σ) :=
  enc_scale (enc_cmul rfl tbC_pos mem_Ss enc_nn) (3 * σ)

theorem enc_fP (σ0 σ1 σ2 : ℤ) (v0 v1 v2 : ℕ) : Enc Cr (tb1.fP σ0 σ1 σ2 v0 v1 v2) (fP σ0 σ1 σ2 v0 v1 v2) :=
  enc_sub (enc_add (enc_add (enc_mul rfl tbC_pos (enc_fA 0) (enc_add (enc_sn3 σ0) (enc_mv 0 v0)))
      (enc_mul rfl tbC_pos (enc_fA 1) (enc_add (enc_sn3 σ1) (enc_mv 1 v1))))
      (enc_mul rfl tbC_pos (enc_fA 2) (enc_add (enc_sn3 σ2) (enc_mv 2 v2))))
    (enc_cmul rfl tbC_pos mem_Rr (enc_mul rfl tbC_pos enc_nn enc_nn))

/-! ## 3. 葉の形：割らない形と、`u` を含む項を `ρ` で割る形 -/

def fullRP (rp : List (Ex × ℝ)) : List (List ℕ × ℝ) :=
  rp.map fun t => ([t.1.1, t.1.2.1 + t.1.2.2, t.1.2.1, t.1.2.2], t.2)

def hPred (e : Ex) : Bool := !(e.2.1 == 0 && e.2.2 == 0)

def hRP (rp : List (Ex × ℝ)) : List (List ℕ × ℝ) :=
  (rp.filter fun t => hPred t.1).map fun t => ([t.1.1, t.1.2.1 + t.1.2.2 - 1, t.1.2.1, t.1.2.2], t.2)

theorem pFull_eq (p : IP) :
    pFull p = p.map fun t => ([t.1.1, t.1.2.1 + t.1.2.2, t.1.2.1, t.1.2.2], t.2) := rfl

theorem pH_eq (p : IP) :
    pH p = (p.filter fun t => hPred t.1).map
      fun t => ([t.1.1, t.1.2.1 + t.1.2.2 - 1, t.1.2.1, t.1.2.2], t.2) := rfl

theorem coefRel_full {C : ℝ} {rp : List (Ex × ℝ)} {p : IP} (h : RelP C rp p) :
    CoefRel C (fullRP rp) (pFull p) := by
  induction h with
  | nil => exact .nil
  | @cons r t rs ts hrt _ ih =>
    refine .cons ⟨?_, hrt.2⟩ ih
    show [r.1.1, r.1.2.1 + r.1.2.2, r.1.2.1, r.1.2.2] = [t.1.1, t.1.2.1 + t.1.2.2, t.1.2.1, t.1.2.2]
    rw [hrt.1]

theorem coefRel_h {C : ℝ} {rp : List (Ex × ℝ)} {p : IP} (h : RelP C rp p) :
    CoefRel C (hRP rp) (pH p) := by
  rw [pH_eq]
  induction h with
  | nil => exact .nil
  | @cons r t rs ts hrt _ ih =>
    have e : hPred r.1 = hPred t.1 := by rw [hrt.1]
    cases hp : hPred t.1 with
    | true =>
      have e1 : hRP (r :: rs) = ([r.1.1, r.1.2.1 + r.1.2.2 - 1, r.1.2.1, r.1.2.2], r.2) :: hRP rs := by
        simp only [hRP, List.filter_cons, e, hp, if_true, List.map_cons]
      rw [e1, List.filter_cons, hp, if_pos rfl, List.map_cons]
      refine .cons ⟨?_, hrt.2⟩ ih
      show [r.1.1, r.1.2.1 + r.1.2.2 - 1, r.1.2.1, r.1.2.2] = [t.1.1, t.1.2.1 + t.1.2.2 - 1, t.1.2.1, t.1.2.2]
      rw [hrt.1]
    | false =>
      have e1 : hRP (r :: rs) = hRP rs := by
        simp only [hRP, List.filter_cons, e, hp, Bool.false_eq_true, if_false]
      rw [e1, List.filter_cons, hp]
      exact ih

theorem fullRP_val (z ρ a b : ℝ) (rp : List (Ex × ℝ)) :
    polyR [z, ρ, a, b] (fullRP rp) = evP z (ρ * a) (ρ * b) rp := by
  induction rp with
  | nil => rfl
  | cons t ts ih =>
    have e : fullRP (t :: ts) = ([t.1.1, t.1.2.1 + t.1.2.2, t.1.2.1, t.1.2.2], t.2) :: fullRP ts := rfl
    rw [e, polyR_cons, evP_cons, ih]
    simp only [monoR, exR, pow_add, mul_pow]
    ring

theorem hRP_val (z ρ a b : ℝ) (rp : List (Ex × ℝ)) :
    ρ * polyR [z, ρ, a, b] (hRP rp) = evP z (ρ * a) (ρ * b) rp - evP z 0 0 rp := by
  induction rp with
  | nil => simp [hRP, polyR, evP]
  | cons t ts ih =>
    obtain ⟨⟨e0, e1, e2⟩, c⟩ := t
    by_cases h : e1 = 0 ∧ e2 = 0
    · obtain ⟨rfl, rfl⟩ := h
      have hp : hPred (e0, 0, 0) = false := by simp [hPred]
      have ee : hRP (((e0, 0, 0), c) :: ts) = hRP ts := by
        simp only [hRP, List.filter_cons, hp, Bool.false_eq_true, if_false]
      rw [ee, ih, evP_cons, evP_cons]
      simp only [exR, pow_zero]
      ring
    · have hp : hPred (e0, e1, e2) = true := by
        simp only [hPred, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        by_contra hc
        push_neg at hc
        exact h ⟨by simpa using hc.1, by simpa using hc.2⟩
      have ee : hRP (((e0, e1, e2), c) :: ts) = ([e0, e1 + e2 - 1, e1, e2], c) :: hRP ts := by
        simp only [hRP, List.filter_cons, hp, if_true, List.map_cons]
      have hpos : 1 ≤ e1 + e2 := by
        by_contra hc
        exact h ⟨by omega, by omega⟩
      have hz : (0 : ℝ) ^ e1 * 0 ^ e2 = 0 := by
        rcases Nat.eq_zero_or_pos e1 with h1 | h1
        · have h2 : 0 < e2 := by omega
          rw [zero_pow h2.ne']; ring
        · rw [zero_pow h1.ne']; ring
      rw [ee, polyR_cons, mul_add, ih, evP_cons, evP_cons]
      simp only [monoR, exR]
      have key : ρ * ρ ^ (e1 + e2 - 1) = ρ ^ e1 * ρ ^ e2 := by
        rw [← pow_succ', Nat.sub_add_cancel hpos, pow_add]
      have hz' : z ^ e0 * (0 : ℝ) ^ e1 * 0 ^ e2 = 0 := by rw [mul_assoc, hz, mul_zero]
      rw [hz', mul_pow, mul_pow]
      linear_combination c * z ^ e0 * (a ^ e1 * b ^ e2) * key

theorem enc_full {C : ℝ} {p : IP} {f : F} (hp : Enc C p f) :
    ∃ cs, CoefRel C cs (pFull p) ∧ ∀ z ρ a b, polyR [z, ρ, a, b] cs = f z (ρ * a) (ρ * b) := by
  obtain ⟨rp, h1, e1⟩ := hp
  exact ⟨fullRP rp, coefRel_full h1, fun z ρ a b => by rw [fullRP_val, e1]⟩

theorem enc_tube {C : ℝ} {p : IP} {f : F} (hp : Enc C p f) :
    ∃ cs, CoefRel C cs (pH p) ∧
      ∀ z ρ a b, ρ * polyR [z, ρ, a, b] cs = f z (ρ * a) (ρ * b) - f z 0 0 := by
  obtain ⟨rp, h1, e1⟩ := hp
  exact ⟨hRP rp, coefRel_h h1, fun z ρ a b => by rw [hRP_val, e1, e1]⟩

/-! ## 4. 区間の上限・下限から符号 -/

theorem degOk_dmax (B : List Iv) (ts : List (List ℕ × Iv)) : degOk B (dmax B ts) ts = true := by
  unfold degOk
  rw [List.all_eq_true]
  intro t ht
  simp only [decide_eq_true_eq]
  induction ts with
  | nil => simp at ht
  | cons u us ih =>
    simp only [dmax, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 ht with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem neg_of_hi {C D : ℝ} {Dz : ℤ} (hD : (Dz : ℝ) = D) (hC : 0 < C) (hD0 : 0 < D) {xs : List ℝ}
    {B : List Iv} (h : BoxMem D xs B) {cs : List (List ℕ × ℝ)} {ts : List (List ℕ × Iv)}
    (hr : CoefRel C cs ts) (hhi : ivHi B Dz ts < 0) : polyR xs cs < 0 := by
  have hm := polyIv_mem hD h hr (degOk_dmax B ts)
  have hhi' : ((polyIv B Dz (dmax B ts) ts).hi : ℝ) < 0 := by exact_mod_cast hhi
  have hp : 0 < C * D ^ dmax B ts := mul_pos hC (pow_pos hD0 _)
  by_contra hc
  push_neg at hc
  have := mul_nonneg hp.le hc
  linarith [hm.2]

theorem pos_of_lo {C D : ℝ} {Dz : ℤ} (hD : (Dz : ℝ) = D) (hC : 0 < C) (hD0 : 0 < D) {xs : List ℝ}
    {B : List Iv} (h : BoxMem D xs B) {cs : List (List ℕ × ℝ)} {ts : List (List ℕ × Iv)}
    (hr : CoefRel C cs ts) (hlo : 0 < ivLo B Dz ts) : 0 < polyR xs cs := by
  have hm := polyIv_mem hD h hr (degOk_dmax B ts)
  have hlo' : (0 : ℝ) < ((polyIv B Dz (dmax B ts) ts).lo : ℝ) := by exact_mod_cast hlo
  have hp : 0 < C * D ^ dmax B ts := mul_pos hC (pow_pos hD0 _)
  by_contra hc
  push_neg at hc
  have := mul_nonpos_of_nonneg_of_nonpos hp.le hc
  linarith [hm.1]

/-! ## 5. 領域の検査の意味 -/

theorem Cr_pos : 0 < Cr := by
  have : (0 : ℝ) < (Pr3l1NearD.tb.C : ℝ) := by exact_mod_cast tbC_pos
  exact this

theorem D_eq : ((Pr3l1NearD.D : ℤ) : ℝ) = 1000 := by norm_num [Pr3l1NearD.D]

set_option maxRecDepth 10000 in
/-- **領域の検査の意味。** -/
theorem region_sound {r : TRegion} (hr : regionOk tb1 Pr3l1NearD.D r = true) {z ρ a b : ℝ}
    (hb : BoxMem 1000 [z, ρ, a, b] (List.zipWith Iv.mk r.lo r.hi)) (hρ : 0 ≤ ρ) :
    0 < fA 0 z (ρ * a) (ρ * b) ∧ fA 1 z (ρ * a) (ρ * b) < 0 ∧
      fP 1 (-1) 1 r.cp.v0 r.cp.v1 r.cp.v2 z (ρ * a) (ρ * b) ≤ fP 1 (-1) 1 r.cp.v0 r.cp.v1 r.cp.v2 z 0 0 ∧
      fP 1 (-1) (-1) r.cm.v0 r.cm.v1 r.cm.v2 z (ρ * a) (ρ * b)
        ≤ fP 1 (-1) (-1) r.cm.v0 r.cm.v1 r.cm.v2 z 0 0 := by
  simp only [regionOk, choiceOk, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨hA0, hA1⟩, -, hHp⟩, -, hHm⟩ := hr
  have hD0 : (0 : ℝ) < 1000 := by norm_num
  obtain ⟨c0, r0, e0⟩ := enc_full (enc_fA 0)
  obtain ⟨c1, r1, e1⟩ := enc_full (enc_fA 1)
  obtain ⟨cp, rp, ep⟩ := enc_tube (enc_fP 1 (-1) 1 r.cp.v0 r.cp.v1 r.cp.v2)
  obtain ⟨cm, rm, em⟩ := enc_tube (enc_fP 1 (-1) (-1) r.cm.v0 r.cm.v1 r.cm.v2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← e0]; exact pos_of_lo D_eq Cr_pos hD0 hb r0 hA0
  · rw [← e1]; exact neg_of_hi D_eq Cr_pos hD0 hb r1 hA1
  · have h := neg_of_hi D_eq Cr_pos hD0 hb rp hHp
    have := ep z ρ a b
    have := mul_nonpos_of_nonneg_of_nonpos hρ h.le
    linarith
  · have h := neg_of_hi D_eq Cr_pos hD0 hb rm hHm
    have := em z ρ a b
    have := mul_nonpos_of_nonneg_of_nonpos hρ h.le
    linarith

/-! ## 6. 頂点と、式の形 -/

/-- `6·(頂点 j)`：`j = 2k + t`。 -/
def Vv (j : ℕ) : Fin 3 → ℝ :=
  ![if j / 2 = 1 then -2 * √3 else √3, if j / 2 = 0 then 3 else if j / 2 = 1 then 0 else -3,
    if j % 2 = 0 then 3 else -3]

theorem mv_eq (i j : ℕ) (a b c : ℝ) :
    mv i j a b c = (row i).1 a b c * Vv j 0 + (row i).2.1 a b c * Vv j 1 + (row i).2.2 a b c * Vv j 2 := by
  simp only [mv, Vv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  split_ifs <;> simp only [fadd, fsc, fcm, f0, Rr] <;> push_cast <;> ring

theorem fP_eq (σ0 σ1 σ2 : ℤ) (v0 v1 v2 : ℕ) (a b c : ℝ) :
    fP σ0 σ1 σ2 v0 v1 v2 a b c =
      m00 a b c * (3 * σ0 * Ss * nn a b c + mv 0 v0 a b c)
      + m10 a b c * (3 * σ1 * Ss * nn a b c + mv 1 v1 a b c)
      + m20 a b c * (3 * σ2 * Ss * nn a b c + mv 2 v2 a b c) - Rr * (nn a b c * nn a b c) := by
  simp only [fP, fsub, fadd, fmul, fA, sn3, fsc, fcm, row]
  push_cast
  ring

/-- 頂点はみな駒の中（座標の 6 倍が `Vv j`）。 -/
theorem prism31_ineq {y : E3} (hy : y ∈ prism 3 1) :
    y 0 ≤ √3 / 6 ∧ -1 / 2 * y 0 + √3 / 2 * y 1 ≤ √3 / 6 ∧ -1 / 2 * y 0 + -(√3 / 2) * y 1 ≤ √3 / 6 ∧
      |y 2| ≤ 1 / 2 := by
  obtain ⟨hk, hz⟩ := hy
  have t0 := trig3 0
  have t1 := trig3 1
  have t2 := trig3 2
  simp only [Prod.ext_iff] at t0 t1 t2
  have k0 := hk 0
  have k1 := hk 1
  have k2 := hk 2
  rw [t0.1, t0.2, inr3] at k0
  rw [t1.1, t1.2, inr3] at k1
  rw [t2.1, t2.2, inr3] at k2
  simp at k0 k1 k2
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem mem_prism31 {y : E3} (h0 : y 0 ≤ √3 / 6) (h1 : -1 / 2 * y 0 + √3 / 2 * y 1 ≤ √3 / 6)
    (h2 : -1 / 2 * y 0 + -(√3 / 2) * y 1 ≤ √3 / 6) (h3 : |y 2| ≤ 1 / 2) : y ∈ prism 3 1 := by
  refine ⟨fun k => ?_, by norm_num; exact h3⟩
  have hk := trig3 k
  rw [Prod.ext_iff] at hk
  obtain ⟨hc, hs⟩ := hk
  rw [inr3]
  simp only [Nat.cast_ofNat] at hc hs ⊢
  rw [hc, hs]
  fin_cases k <;> simp <;> linarith

/-! ## 7. 近傍の定理（幾何の形） -/

theorem axis_bd {A t w s σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hA : 0 ≤ σ * A) (hb : |w + t| ≤ s / 2) :
    -A * t ≤ A * (σ * s / 2 + w) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hb
  rcases hσ with rfl | rfl
  · have hA' : 0 ≤ A := by linarith
    nlinarith [mul_nonneg hA' (by linarith : (0 : ℝ) ≤ s / 2 + w + t)]
  · have hA' : 0 ≤ -A := by linarith
    nlinarith [mul_nonneg hA' (by linarith : (0 : ℝ) ≤ s / 2 - w - t)]

set_option maxHeartbeats 1000000 in
/-- **近傍の定理（幾何の形）。** `Rm = M(q)/N`、駒の頂点の像が容器の中（`hbox`）で、面 0 の式が 0 以下なら、
`−(Rm e₀)·τ < √3/6`（面 0 が中心を内側に置く）。 -/
theorem near_core_t {a b c N s : ℝ} (hN : 0 < N) (hNe : nn a b c = N) (Rm : M3)
    (hM : ∀ i j, mM a b c i j = N * Rm i j) (hs : s < Ss) (τ : Fin 3 → ℝ)
    (hbox : ∀ j : ℕ, ∀ i : Fin 3,
      |Rm i 0 * (Vv j 0 / 6) + Rm i 1 * (Vv j 1 / 6) + Rm i 2 * (Vv j 2 / 6) + τ i| ≤ s / 2)
    {v0 v1 v2 : ℕ} {σ2 : ℤ} (hσ : σ2 = 1 ∨ σ2 = -1)
    (hA0 : 0 < fA 0 a b c) (hA1 : fA 1 a b c < 0) (hA2 : 0 ≤ σ2 * fA 2 a b c)
    (hP : fP 1 (-1) σ2 v0 v1 v2 a b c ≤ 0) :
    -(Rm 0 0 * τ 0 + Rm 1 0 * τ 1 + Rm 2 0 * τ 2) < √3 / 6 := by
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
  -- 法線の像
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
  -- 面 0 の式
  set w0 := Rm 0 0 * (Vv v0 0 / 6) + Rm 0 1 * (Vv v0 1 / 6) + Rm 0 2 * (Vv v0 2 / 6) with hw0
  set w1 := Rm 1 0 * (Vv v1 0 / 6) + Rm 1 1 * (Vv v1 1 / 6) + Rm 1 2 * (Vv v1 2 / 6) with hw1
  set w2 := Rm 2 0 * (Vv v2 0 / 6) + Rm 2 1 * (Vv v2 1 / 6) + Rm 2 2 * (Vv v2 2 / 6) with hw2
  have eP : fP 1 (-1) σ2 v0 v1 v2 a b c = N ^ 2 * (Rm 0 0 * (3 * Ss + 6 * w0)
      + Rm 1 0 * (-3 * Ss + 6 * w1) + Rm 2 0 * (3 * σ2 * Ss + 6 * w2) - Rr) := by
    rw [fP_eq, mv_eq, mv_eq, mv_eq]
    simp only [row, h00, h01, h02, h10, h11, h12, h20, h21, h22, hNe, hw0, hw1, hw2]
    push_cast
    ring
  have hN2 : 0 < N ^ 2 := by positivity
  have hPle : Rm 0 0 * (3 * Ss + 6 * w0) + Rm 1 0 * (-3 * Ss + 6 * w1)
      + Rm 2 0 * (3 * σ2 * Ss + 6 * w2) - Rr ≤ 0 := by
    rw [eP] at hP
    by_contra hc; push_neg at hc
    have := mul_pos hN2 hc; linarith
  -- 軸ごと
  have b0 : -Rm 0 0 * τ 0 ≤ Rm 0 0 * (1 * s / 2 + w0) :=
    axis_bd (Or.inl rfl) (by linarith : (0 : ℝ) ≤ 1 * Rm 0 0) (hbox v0 0)
  have b1 : -Rm 1 0 * τ 1 ≤ Rm 1 0 * (-1 * s / 2 + w1) :=
    axis_bd (Or.inr rfl) (by linarith : (0 : ℝ) ≤ -1 * Rm 1 0) (hbox v1 1)
  have b2 : -Rm 2 0 * τ 2 ≤ Rm 2 0 * ((σ2 : ℝ) * s / 2 + w2) := axis_bd hσ' a2 (hbox v2 2)
  have s0 : Rm 0 0 * s < Rm 0 0 * Ss := mul_lt_mul_of_pos_left hs a0
  have s1 : -Rm 1 0 * s ≤ -Rm 1 0 * Ss := mul_le_mul_of_nonneg_left hs.le (by linarith)
  have s2 : (σ2 : ℝ) * Rm 2 0 * s ≤ (σ2 : ℝ) * Rm 2 0 * Ss := mul_le_mul_of_nonneg_left hs.le a2
  simp only [Rr] at hPle
  linarith [b0, b1, b2, s0, s1, s2, hPle]

/-! ## 8. `u = 0` の閉じた式 -/

theorem sqrt2_sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem sqrt6_eq : √6 = √2 * √3 := by
  rw [← Real.sqrt_mul (by norm_num)]; norm_num

/-- **`u = 0` の面 0 の式。** 軸 0・1 の頂点が角 `L1`（`k = 1`）なら、どの枝でも 0 以下。 -/
theorem fP_zero (σ2 : ℤ) {v0 v1 : ℕ} (v2 : ℕ) (h0 : v0 / 2 = 1) (h1 : v1 / 2 = 1) (z : ℝ) :
    fP 1 (-1) σ2 v0 v1 v2 z 0 0 ≤ 0 := by
  have h2 := sqrt2_sq
  set A := 1 - Zc * z with hA
  set B := Zc + z with hB
  have e : fP 1 (-1) σ2 v0 v1 v2 z 0 0
      = -(3 * √3 * (A ^ 2 + B ^ 2) * (1 - √2 / 2) * (A + (1 + √2) * B) ^ 2) := by
    rw [fP_eq, mv_eq, mv_eq, mv_eq]
    simp only [row, Vv, h0, h1, if_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, show (1 : ℕ) ≠ 0 by norm_num, if_false]
    simp only [m00, m01, m02, m10, m11, m12, m20, m21, m22, nn, ww, xx, yy, zz, xy, wz, xz, wy, yz, wx,
      qW, qX, qY, qZ, pA, pB, pU1, pU2, fsub, fadd, fmul, fsc, flin, Ss, Rr, sqrt6_eq]
    rw [hA, hB]
    push_cast
    linear_combination (-3 * √3 * ((1 - Zc * z) ^ 2 + (Zc + z) ^ 2) *
      ((1 - Zc * z) * (Zc + z) + √2 / 2 * (Zc + z) ^ 2)) * h2
  rw [e, neg_nonpos]
  have hs2 : √2 < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have : 0 ≤ 1 - √2 / 2 := by linarith
  positivity

/-! ## 9. 管の箱の点で -/

/-- 4 領域（`Pr3l1NearD.regions` と同じ）。 -/
theorem reg_ok (r : TRegion) (hr : r ∈ Pr3l1NearD.regions) : regionOk tb1 Pr3l1NearD.D r = true :=
  List.all_eq_true.1 Pr3l1NearD.regions_ok r hr

/-- 領域 1 つの点での、近傍の定理。 -/
theorem near_region {r : TRegion} (hr : r ∈ Pr3l1NearD.regions)
    (hv : r.cp.v0 / 2 = 1 ∧ r.cp.v1 / 2 = 1 ∧ r.cm.v0 / 2 = 1 ∧ r.cm.v1 / 2 = 1)
    {z ρ a b : ℝ} (hb : BoxMem 1000 [z, ρ, a, b] (List.zipWith Iv.mk r.lo r.hi)) (hρ : 0 ≤ ρ)
    {N s : ℝ} (hN : 0 < N) (hNe : nn z (ρ * a) (ρ * b) = N) (Rm : M3)
    (hM : ∀ i j, mM z (ρ * a) (ρ * b) i j = N * Rm i j) (hs : s < Ss) (τ : Fin 3 → ℝ)
    (hbox : ∀ j : ℕ, ∀ i : Fin 3,
      |Rm i 0 * (Vv j 0 / 6) + Rm i 1 * (Vv j 1 / 6) + Rm i 2 * (Vv j 2 / 6) + τ i| ≤ s / 2) :
    -(Rm 0 0 * τ 0 + Rm 1 0 * τ 1 + Rm 2 0 * τ 2) < √3 / 6 := by
  obtain ⟨hA0, hA1, hPp, hPm⟩ := region_sound (reg_ok r hr) hb hρ
  rcases le_or_gt 0 (fA 2 z (ρ * a) (ρ * b)) with h2 | h2
  · exact near_core_t hN hNe Rm hM hs τ hbox (Or.inl rfl) hA0 hA1 (by simpa using h2)
      (hPp.trans (fP_zero 1 _ hv.1 hv.2.1 z))
  · exact near_core_t hN hNe Rm hM hs τ hbox (Or.inr rfl) hA0 hA1 (by push_cast; linarith)
      (hPm.trans (fP_zero (-1) _ hv.2.2.1 hv.2.2.2 z))

theorem box4 {z ρ a b : ℝ} {l0 l1 l2 l3 h0 h1 h2 h3 : ℤ} (e0 : (l0 : ℝ) ≤ 1000 * z) (f0 : 1000 * z ≤ h0)
    (e1 : (l1 : ℝ) ≤ 1000 * ρ) (f1 : 1000 * ρ ≤ h1) (e2 : (l2 : ℝ) ≤ 1000 * a) (f2 : 1000 * a ≤ h2)
    (e3 : (l3 : ℝ) ≤ 1000 * b) (f3 : 1000 * b ≤ h3) :
    BoxMem 1000 [z, ρ, a, b] (List.zipWith Iv.mk [l0, l1, l2, l3] [h0, h1, h2, h3]) :=
  .cons ⟨e0, f0⟩ (.cons ⟨e1, f1⟩ (.cons ⟨e2, f2⟩ (.cons ⟨e3, f3⟩ .nil)))

theorem exists_ratio {x y : ℝ} (h : |y| ≤ x) : ∃ θ : ℝ, x * θ = y ∧ -1 ≤ θ ∧ θ ≤ 1 := by
  have hx : 0 ≤ x := (abs_nonneg y).trans h
  rcases hx.lt_or_eq with hp | he
  · refine ⟨y / x, by field_simp, ?_, ?_⟩
    · rw [le_div_iff₀ hp]; linarith [neg_abs_le y]
    · rw [div_le_iff₀ hp]; linarith [le_abs_self y]
  · refine ⟨0, ?_, by norm_num, by norm_num⟩
    rw [← he] at h
    have : y = 0 := abs_eq_zero.1 (le_antisymm h (abs_nonneg y))
    rw [← he, this]; ring

/-- **管の箱の近傍の定理。** `|z| ≤ 1/20`・`|u₁|, |u₂| ≤ 52/1000` の `q = q* ⊗ (1, 0, 0, z) ⊗ (1, u₁, u₂, 0)` の
置き方で、駒の頂点の像が容器の中なら、面 0 が中心を内側に置く。 -/
theorem near_tube {z u1 u2 : ℝ} (hz : |z| ≤ 1 / 20) (h1 : |u1| ≤ 52 / 1000) (h2 : |u2| ≤ 52 / 1000)
    {N s : ℝ} (hN : 0 < N) (hNe : nn z u1 u2 = N) (Rm : M3) (hM : ∀ i j, mM z u1 u2 i j = N * Rm i j)
    (hs : s < Ss) (τ : Fin 3 → ℝ)
    (hbox : ∀ j : ℕ, ∀ i : Fin 3,
      |Rm i 0 * (Vv j 0 / 6) + Rm i 1 * (Vv j 1 / 6) + Rm i 2 * (Vv j 2 / 6) + τ i| ≤ s / 2) :
    -(Rm 0 0 * τ 0 + Rm 1 0 * τ 1 + Rm 2 0 * τ 2) < √3 / 6 := by
  obtain ⟨zl, zu⟩ := abs_le.1 hz
  obtain ⟨al, au⟩ := abs_le.1 h1
  obtain ⟨bl, bu⟩ := abs_le.1 h2
  have mem : ∀ (k : ℕ) (hk : k < Pr3l1NearD.regions.length), Pr3l1NearD.regions[k] ∈ Pr3l1NearD.regions :=
    fun k hk => List.getElem_mem hk
  rcases le_total |u2| |u1| with hab | hab
  · rcases le_or_gt 0 u1 with hu | hu
    · -- 領域 (0, +1)：ρ = u₁、θ = (1, b)
      obtain ⟨b, rfl, hbl, hbu⟩ := exists_ratio (x := u1) (y := u2) (by rwa [abs_of_nonneg hu] at hab)
      refine near_region (mem 1 (by decide)) (by decide) (z := z) (ρ := u1) (a := 1) (b := b)
        (box4 (l0 := -50) (h0 := 50) (l1 := 0) (h1 := 52) (l2 := 1000) (h2 := 1000) (l3 := -1000)
          (h3 := 1000) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) hu hN (by rwa [mul_one]) Rm (by rwa [mul_one]) hs τ hbox
        <;> push_cast <;> linarith
    · -- 領域 (0, −1)：ρ = −u₁、θ = (−1, b)
      obtain ⟨b, hb, hbl, hbu⟩ := exists_ratio (x := -u1) (y := u2) (by rwa [abs_of_neg hu] at hab)
      subst hb
      refine near_region (mem 0 (by decide)) (by decide) (z := z) (ρ := -u1) (a := -1) (b := b)
        (box4 (l0 := -50) (h0 := 50) (l1 := 0) (h1 := 52) (l2 := -1000) (h2 := -1000) (l3 := -1000)
          (h3 := 1000) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (by linarith) hN
          (by rwa [show -u1 * -1 = u1 by ring]) Rm (by rwa [show -u1 * -1 = u1 by ring]) hs τ hbox
        <;> push_cast <;> linarith
  · rcases le_or_gt 0 u2 with hu | hu
    · -- 領域 (1, +1)：ρ = u₂、θ = (a, 1)
      obtain ⟨a, rfl, hal, hau⟩ := exists_ratio (x := u2) (y := u1) (by rwa [abs_of_nonneg hu] at hab)
      refine near_region (mem 3 (by decide)) (by decide) (z := z) (ρ := u2) (a := a) (b := 1)
        (box4 (l0 := -50) (h0 := 50) (l1 := 0) (h1 := 52) (l2 := -1000) (h2 := 1000) (l3 := 1000)
          (h3 := 1000) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) hu hN (by rwa [mul_one]) Rm (by rwa [mul_one]) hs τ hbox
        <;> push_cast <;> linarith
    · -- 領域 (1, −1)：ρ = −u₂、θ = (a, −1)
      obtain ⟨a, ha, hal, hau⟩ := exists_ratio (x := -u2) (y := u1) (by rwa [abs_of_neg hu] at hab)
      subst ha
      refine near_region (mem 2 (by decide)) (by decide) (z := z) (ρ := -u2) (a := a) (b := -1)
        (box4 (l0 := -50) (h0 := 50) (l1 := 0) (h1 := 52) (l2 := -1000) (h2 := 1000) (l3 := -1000)
          (h3 := -1000) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (by linarith) hN
          (by rwa [show -u2 * -1 = u2 by ring]) Rm (by rwa [show -u2 * -1 = u2 by ring]) hs τ hbox
        <;> push_cast <;> linarith

end

end PackLean.NS5L.T1
