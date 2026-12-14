import PackLean.NS5L.IvArithSound
import PackLean.NS5L.Pr3Loc
import PackLean.NS5L.Pr3NearD.Run
import PackLean.NS5L.Pr3NearD.Zero

/-!
# NS5L 段 5：pr3l3 の R* の近傍の定理（幾何の形、2026-12-05）

設計 `plan/NS5L_design.md` 22 節。`Pr3Loc.pr3_loc_alg`（sympy の多項式の値について）の置き換え：
近傍の式を実数の関数として `Pr3NearCore` と同じ形で組み立て（`RX.fW0`…`RX.fG1`）、区間の係数の多項式が
それを表すこと（`Enc`）を組み立てに沿って示す。大きな恒等式は要らない。

* `pr3_near_alg`：根の箱の `X` と `‖u‖∞ ≤ 1/20` で
  `0 ≤ fW0 ∨ 0 ≤ fW1 ∨ 0 ≤ fW2 ∨ ((0 < fA0 ∧ 0 < fA1 ∧ 0 < fA2) ∧ (fG0 ≤ 0 ∨ fG1 ≤ 0))`
  （`u = 0` で `fW`・`fG` が 0 のとき）。
* `near_core`：それから、回転 `Rm = M(q)/N`（`q = q*⊗(1, u)`）の置き方で、NS5 の頂点 `Vₐ = 2r vₐ` が
  `|(Rm Vₐ)ᵢ − τᵢ| ≤ r s`（`s < s*`、使うのは 6 本）を満たせば `(Rm A)·τ < 2`（面 4 が中心を内側に置く）。
* `root_alg`：根 `(−Ŷz, Ŷ, z, Ŝ, √3)` での `pr3_near_alg`（定数項は `Pr3NearD.Zero` と `Pr3Root` の 4 式から 0）。
-/

namespace PackLean.NS5L

open PackLean.NS5L.Core PackLean.NS5L.Pr3Root
open PackLean.Formal.PolyLP (M3)

noncomputable section

/-! ## 1. 実数の側の式（`Pr3NearCore` の `NB` と同じ形） -/

/-- 根 `(x, y, z, s, r)`。 -/
structure RX where
  x : ℝ
  y : ℝ
  z : ℝ
  s : ℝ
  r : ℝ

namespace RX

def qW (X : RX) : ℝ → ℝ → ℝ → ℝ := flin 1 (-X.x) (-X.y) (-X.z)
def qX (X : RX) : ℝ → ℝ → ℝ → ℝ := flin X.x 1 (-X.z) X.y
def qY (X : RX) : ℝ → ℝ → ℝ → ℝ := flin X.y X.z 1 (-X.x)
def qZ (X : RX) : ℝ → ℝ → ℝ → ℝ := flin X.z (-X.y) X.x 1

def ww (X : RX) : ℝ → ℝ → ℝ → ℝ := fmul X.qW X.qW
def xx (X : RX) : ℝ → ℝ → ℝ → ℝ := fmul X.qX X.qX
def yy (X : RX) : ℝ → ℝ → ℝ → ℝ := fmul X.qY X.qY
def zz (X : RX) : ℝ → ℝ → ℝ → ℝ := fmul X.qZ X.qZ
def xy (X : RX) : ℝ → ℝ → ℝ → ℝ := fmul X.qX X.qY
def wz (X : RX) : ℝ → ℝ → ℝ → ℝ := fmul X.qW X.qZ
def xz (X : RX) : ℝ → ℝ → ℝ → ℝ := fmul X.qX X.qZ
def wy (X : RX) : ℝ → ℝ → ℝ → ℝ := fmul X.qW X.qY
def yz (X : RX) : ℝ → ℝ → ℝ → ℝ := fmul X.qY X.qZ
def wx (X : RX) : ℝ → ℝ → ℝ → ℝ := fmul X.qW X.qX

def m00 (X : RX) : ℝ → ℝ → ℝ → ℝ := fsub (fsub (fadd X.ww X.xx) X.yy) X.zz
def m01 (X : RX) : ℝ → ℝ → ℝ → ℝ := fsc 2 (fsub X.xy X.wz)
def m02 (X : RX) : ℝ → ℝ → ℝ → ℝ := fsc 2 (fadd X.xz X.wy)
def m10 (X : RX) : ℝ → ℝ → ℝ → ℝ := fsc 2 (fadd X.xy X.wz)
def m11 (X : RX) : ℝ → ℝ → ℝ → ℝ := fsub (fsub (fadd X.ww X.yy) X.xx) X.zz
def m12 (X : RX) : ℝ → ℝ → ℝ → ℝ := fsc 2 (fsub X.yz X.wx)
def m20 (X : RX) : ℝ → ℝ → ℝ → ℝ := fsc 2 (fsub X.xz X.wy)
def m21 (X : RX) : ℝ → ℝ → ℝ → ℝ := fsc 2 (fadd X.yz X.wx)
def m22 (X : RX) : ℝ → ℝ → ℝ → ℝ := fsub (fsub (fadd X.ww X.zz) X.xx) X.yy
def nn (X : RX) : ℝ → ℝ → ℝ → ℝ := fadd (fadd (fadd X.ww X.xx) X.yy) X.zz

def rsn (X : RX) : ℝ → ℝ → ℝ → ℝ := fcm (X.r * X.s) X.nn
def rm (X : RX) (f : ℝ → ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ := fcm X.r f

def fW0 (X : RX) : ℝ → ℝ → ℝ → ℝ :=
  fsub (fadd (fadd (fsc (-3) X.m00) (fsc (-1) (X.rm X.m01))) (fsc 6 (X.rm X.m02))) (fsc 2 X.rsn)
def fW1 (X : RX) : ℝ → ℝ → ℝ → ℝ :=
  fsub (fadd (fadd (fsc 3 X.m20) (fsc (-1) (X.rm X.m21))) (fsc 6 (X.rm X.m22))) (fsc 2 X.rsn)
def fW2 (X : RX) : ℝ → ℝ → ℝ → ℝ :=
  fsub (fadd (fadd (fsc 3 X.m20) (X.rm X.m21)) (fsc 6 (X.rm X.m22))) (fsc 2 X.rsn)

def fA0 (X : RX) : ℝ → ℝ → ℝ → ℝ := fsub X.m00 (X.rm X.m01)
def fA1 (X : RX) : ℝ → ℝ → ℝ → ℝ := fsub X.m10 (X.rm X.m11)
def fA2 (X : RX) : ℝ → ℝ → ℝ → ℝ := fsub X.m20 (X.rm X.m21)

def t0 (X : RX) : ℝ → ℝ → ℝ → ℝ := fadd X.rsn (fsub (fsc 2 X.m00) (fsc 3 (X.rm X.m02)))
def t1 (X : RX) : ℝ → ℝ → ℝ → ℝ := fadd X.rsn (fadd (fsub (X.rm X.m11) X.m10) (fsc 3 (X.rm X.m12)))
def t2a (X : RX) : ℝ → ℝ → ℝ → ℝ := fadd X.rsn (fsub (fsub (X.rm X.m21) X.m20) (fsc 3 (X.rm X.m22)))
def t2b (X : RX) : ℝ → ℝ → ℝ → ℝ :=
  fadd X.rsn (fsub (fsc (-1) (fadd (X.rm X.m21) X.m20)) (fsc 3 (X.rm X.m22)))

def fG (X : RX) (t2 : ℝ → ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ :=
  fsub (fadd (fadd (fmul X.fA0 X.t0) (fmul X.fA1 X.t1)) (fmul X.fA2 t2)) (fsc 2 (fmul X.nn X.nn))
def fG0 (X : RX) : ℝ → ℝ → ℝ → ℝ := X.fG X.t2a
def fG1 (X : RX) : ℝ → ℝ → ℝ → ℝ := X.fG X.t2b

/-- 正規化しない回転の行列 `M(q*⊗(1, u))`。 -/
def mM (X : RX) (a b c : ℝ) : M3 :=
  !![X.m00 a b c, X.m01 a b c, X.m02 a b c; X.m10 a b c, X.m11 a b c, X.m12 a b c;
     X.m20 a b c, X.m21 a b c, X.m22 a b c]

end RX

/-- 根が根の箱に入る。 -/
structure InNB (b : NB) (X : RX) : Prop where
  x : IvMem ((b.C : ℝ) * X.x) b.X
  y : IvMem ((b.C : ℝ) * X.y) b.Y
  z : IvMem ((b.C : ℝ) * X.z) b.Z
  s : IvMem ((b.C : ℝ) * X.s) b.S
  r : IvMem ((b.C : ℝ) * X.r) b.R

/-! ## 2. 区間の係数の多項式が実数の式を表す -/

section enc

variable {b : NB} {X : RX} (hC0 : 0 < b.C) (h : InNB b X)

theorem one_mem (b : NB) : IvMem ((b.C : ℝ) * 1) b.one :=
  ⟨le_of_eq (mul_one _).symm, le_of_eq (mul_one _)⟩

theorem neg_mem {C x : ℝ} {I : Iv} (h : IvMem (C * x) I) : IvMem (C * -x) (ivNeg I) := by
  rw [mul_neg]; exact ivNeg_mem h

include h in
theorem enc_qW : Enc (b.C : ℝ) b.qW X.qW := enc_lin (one_mem b) (neg_mem h.x) (neg_mem h.y) (neg_mem h.z)
include h in
theorem enc_qX : Enc (b.C : ℝ) b.qX X.qX := enc_lin h.x (one_mem b) (neg_mem h.z) h.y
include h in
theorem enc_qY : Enc (b.C : ℝ) b.qY X.qY := enc_lin h.y h.z (one_mem b) (neg_mem h.x)
include h in
theorem enc_qZ : Enc (b.C : ℝ) b.qZ X.qZ := enc_lin h.z (neg_mem h.y) h.x (one_mem b)

include hC0 h

theorem enc_ww : Enc (b.C : ℝ) b.ww X.ww := enc_mul rfl hC0 (enc_qW h) (enc_qW h)
theorem enc_xx : Enc (b.C : ℝ) b.xx X.xx := enc_mul rfl hC0 (enc_qX h) (enc_qX h)
theorem enc_yy : Enc (b.C : ℝ) b.yy X.yy := enc_mul rfl hC0 (enc_qY h) (enc_qY h)
theorem enc_zz : Enc (b.C : ℝ) b.zz X.zz := enc_mul rfl hC0 (enc_qZ h) (enc_qZ h)
theorem enc_xy : Enc (b.C : ℝ) b.xy X.xy := enc_mul rfl hC0 (enc_qX h) (enc_qY h)
theorem enc_wz : Enc (b.C : ℝ) b.wz X.wz := enc_mul rfl hC0 (enc_qW h) (enc_qZ h)
theorem enc_xz : Enc (b.C : ℝ) b.xz X.xz := enc_mul rfl hC0 (enc_qX h) (enc_qZ h)
theorem enc_wy : Enc (b.C : ℝ) b.wy X.wy := enc_mul rfl hC0 (enc_qW h) (enc_qY h)
theorem enc_yz : Enc (b.C : ℝ) b.yz X.yz := enc_mul rfl hC0 (enc_qY h) (enc_qZ h)
theorem enc_wx : Enc (b.C : ℝ) b.wx X.wx := enc_mul rfl hC0 (enc_qW h) (enc_qX h)

theorem enc_m00 : Enc (b.C : ℝ) b.m00 X.m00 :=
  enc_sub (enc_sub (enc_add (enc_ww hC0 h) (enc_xx hC0 h)) (enc_yy hC0 h)) (enc_zz hC0 h)
theorem enc_m01 : Enc (b.C : ℝ) b.m01 X.m01 := enc_scale (enc_sub (enc_xy hC0 h) (enc_wz hC0 h)) 2
theorem enc_m02 : Enc (b.C : ℝ) b.m02 X.m02 := enc_scale (enc_add (enc_xz hC0 h) (enc_wy hC0 h)) 2
theorem enc_m10 : Enc (b.C : ℝ) b.m10 X.m10 := enc_scale (enc_add (enc_xy hC0 h) (enc_wz hC0 h)) 2
theorem enc_m11 : Enc (b.C : ℝ) b.m11 X.m11 :=
  enc_sub (enc_sub (enc_add (enc_ww hC0 h) (enc_yy hC0 h)) (enc_xx hC0 h)) (enc_zz hC0 h)
theorem enc_m12 : Enc (b.C : ℝ) b.m12 X.m12 := enc_scale (enc_sub (enc_yz hC0 h) (enc_wx hC0 h)) 2
theorem enc_m20 : Enc (b.C : ℝ) b.m20 X.m20 := enc_scale (enc_sub (enc_xz hC0 h) (enc_wy hC0 h)) 2
theorem enc_m21 : Enc (b.C : ℝ) b.m21 X.m21 := enc_scale (enc_add (enc_yz hC0 h) (enc_wx hC0 h)) 2
theorem enc_m22 : Enc (b.C : ℝ) b.m22 X.m22 :=
  enc_sub (enc_sub (enc_add (enc_ww hC0 h) (enc_zz hC0 h)) (enc_xx hC0 h)) (enc_yy hC0 h)
theorem enc_nn : Enc (b.C : ℝ) b.nn X.nn :=
  enc_add (enc_add (enc_add (enc_ww hC0 h) (enc_xx hC0 h)) (enc_yy hC0 h)) (enc_zz hC0 h)

theorem enc_rsn : Enc (b.C : ℝ) b.rsn X.rsn :=
  enc_cmul rfl hC0 (ivMulC_mem rfl hC0 h.r h.s) (enc_nn hC0 h)

theorem enc_rm {p : IP} {f : ℝ → ℝ → ℝ → ℝ} (hp : Enc (b.C : ℝ) p f) : Enc (b.C : ℝ) (b.rm p) (X.rm f) :=
  enc_cmul rfl hC0 h.r hp

theorem enc_fW0 : Enc (b.C : ℝ) b.fW0 X.fW0 :=
  enc_sub (enc_add (enc_add (enc_scale (enc_m00 hC0 h) (-3))
    (enc_scale (enc_rm hC0 h (enc_m01 hC0 h)) (-1))) (enc_scale (enc_rm hC0 h (enc_m02 hC0 h)) 6))
    (enc_scale (enc_rsn hC0 h) 2)
theorem enc_fW1 : Enc (b.C : ℝ) b.fW1 X.fW1 :=
  enc_sub (enc_add (enc_add (enc_scale (enc_m20 hC0 h) 3)
    (enc_scale (enc_rm hC0 h (enc_m21 hC0 h)) (-1))) (enc_scale (enc_rm hC0 h (enc_m22 hC0 h)) 6))
    (enc_scale (enc_rsn hC0 h) 2)
theorem enc_fW2 : Enc (b.C : ℝ) b.fW2 X.fW2 :=
  enc_sub (enc_add (enc_add (enc_scale (enc_m20 hC0 h) 3)
    (enc_rm hC0 h (enc_m21 hC0 h))) (enc_scale (enc_rm hC0 h (enc_m22 hC0 h)) 6))
    (enc_scale (enc_rsn hC0 h) 2)

theorem enc_fA0 : Enc (b.C : ℝ) b.fA0 X.fA0 := enc_sub (enc_m00 hC0 h) (enc_rm hC0 h (enc_m01 hC0 h))
theorem enc_fA1 : Enc (b.C : ℝ) b.fA1 X.fA1 := enc_sub (enc_m10 hC0 h) (enc_rm hC0 h (enc_m11 hC0 h))
theorem enc_fA2 : Enc (b.C : ℝ) b.fA2 X.fA2 := enc_sub (enc_m20 hC0 h) (enc_rm hC0 h (enc_m21 hC0 h))

theorem enc_t0 : Enc (b.C : ℝ) b.t0 X.t0 :=
  enc_add (enc_rsn hC0 h) (enc_sub (enc_scale (enc_m00 hC0 h) 2)
    (enc_scale (enc_rm hC0 h (enc_m02 hC0 h)) 3))
theorem enc_t1 : Enc (b.C : ℝ) b.t1 X.t1 :=
  enc_add (enc_rsn hC0 h) (enc_add (enc_sub (enc_rm hC0 h (enc_m11 hC0 h)) (enc_m10 hC0 h))
    (enc_scale (enc_rm hC0 h (enc_m12 hC0 h)) 3))
theorem enc_t2a : Enc (b.C : ℝ) b.t2a X.t2a :=
  enc_add (enc_rsn hC0 h) (enc_sub (enc_sub (enc_rm hC0 h (enc_m21 hC0 h)) (enc_m20 hC0 h))
    (enc_scale (enc_rm hC0 h (enc_m22 hC0 h)) 3))
theorem enc_t2b : Enc (b.C : ℝ) b.t2b X.t2b :=
  enc_add (enc_rsn hC0 h) (enc_sub (enc_scale (enc_add (enc_rm hC0 h (enc_m21 hC0 h)) (enc_m20 hC0 h))
    (-1)) (enc_scale (enc_rm hC0 h (enc_m22 hC0 h)) 3))

theorem enc_fG {p : IP} {f : ℝ → ℝ → ℝ → ℝ} (hp : Enc (b.C : ℝ) p f) :
    Enc (b.C : ℝ) (b.fG p) (X.fG f) :=
  enc_sub (enc_add (enc_add (enc_mul rfl hC0 (enc_fA0 hC0 h) (enc_t0 hC0 h))
    (enc_mul rfl hC0 (enc_fA1 hC0 h) (enc_t1 hC0 h))) (enc_mul rfl hC0 (enc_fA2 hC0 h) hp))
    (enc_scale (enc_mul rfl hC0 (enc_nn hC0 h) (enc_nn hC0 h)) 2)

theorem enc_fG0 : Enc (b.C : ℝ) b.fG0 X.fG0 := enc_fG hC0 h (enc_t2a hC0 h)
theorem enc_fG1 : Enc (b.C : ℝ) b.fG1 X.fG1 := enc_fG hC0 h (enc_t2b hC0 h)

end enc

/-! ## 3. 近傍の補題（代数の形） -/

theorem nearCfgD : ((Pr3NearD.cfg.D : ℤ) : ℝ) = 20971520 := by simp [Pr3NearD.cfg]

theorem nb_C_pos : 0 < Pr3NearD.nb.C := by
  show (0 : ℤ) < Pr3LocD.D5
  norm_num [Pr3LocD.D5]

/-- **近傍の補題（代数の形）。** 根の箱の `X` と `‖u‖∞ ≤ 1/20` で、幅の式のどれかが 0 以上、または
面 4 の法線の成分がどれも正で、面 4 の値の式のどちらかの枝が 0 以下（`u = 0` で `fW`・`fG` が 0 のとき）。 -/
theorem pr3_near_alg {X : RX} (hX : InNB Pr3NearD.nb X) (z0 : X.fW0 0 0 0 = 0)
    (z1 : X.fW1 0 0 0 = 0) (z2 : X.fW2 0 0 0 = 0) (zg0 : X.fG0 0 0 0 = 0) (zg1 : X.fG1 0 0 0 = 0)
    (u : Fin 3 → ℝ) (hu : ∀ i, |u i| ≤ 1 / 20) :
    0 ≤ X.fW0 (u 0) (u 1) (u 2) ∨ 0 ≤ X.fW1 (u 0) (u 1) (u 2) ∨ 0 ≤ X.fW2 (u 0) (u 1) (u 2) ∨
      ((0 < X.fA0 (u 0) (u 1) (u 2) ∧ 0 < X.fA1 (u 0) (u 1) (u 2) ∧ 0 < X.fA2 (u 0) (u 1) (u 2)) ∧
        (X.fG0 (u 0) (u 1) (u 2) ≤ 0 ∨ X.fG1 (u 0) (u 1) (u 2) ≤ 0)) := by
  have hC0 := nb_C_pos
  have hCr : (0 : ℝ) < (Pr3NearD.nb.C : ℝ) := by exact_mod_cast hC0
  obtain ⟨cW0, rW0, eW0⟩ := enc_leaf_div (enc_fW0 hC0 hX) z0
  obtain ⟨cW1, rW1, eW1⟩ := enc_leaf_div (enc_fW1 hC0 hX) z1
  obtain ⟨cW2, rW2, eW2⟩ := enc_leaf_div (enc_fW2 hC0 hX) z2
  obtain ⟨cA0, rA0, eA0⟩ := enc_leaf_full (enc_fA0 hC0 hX)
  obtain ⟨cA1, rA1, eA1⟩ := enc_leaf_full (enc_fA1 hC0 hX)
  obtain ⟨cA2, rA2, eA2⟩ := enc_leaf_full (enc_fA2 hC0 hX)
  obtain ⟨cG0, rG0, eG0⟩ := enc_leaf_div (enc_fG0 hC0 hX) zg0
  obtain ⟨cG1, rG1, eG1⟩ := enc_leaf_div (enc_fG1 hC0 hX) zg1
  have hrel : LocRel (Pr3NearD.nb.C : ℝ) Pr3NearD.cfg [cW0, cW1, cW2]
      [(true, cA0), (true, cA1), (true, cA2)] [cG0, cG1] := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Pr3NearD.cfg]
    · exact .cons (coefRel_sub rW0 Pr3NearD.subW0) (.cons (coefRel_sub rW1 Pr3NearD.subW1)
        (.cons (coefRel_sub rW2 Pr3NearD.subW2) .nil))
    · exact .cons ⟨rfl, coefRel_sub rA0 Pr3NearD.subA0⟩ (.cons ⟨rfl, coefRel_sub rA1 Pr3NearD.subA1⟩
        (.cons ⟨rfl, coefRel_sub rA2 Pr3NearD.subA2⟩ .nil))
    · exact .cons (coefRel_sub rG0 Pr3NearD.subG0) (.cons (coefRel_sub rG1 Pr3NearD.subG1) .nil)
  obtain ⟨v, hv, hv0, e0, e1, e2⟩ := loc_cover u hu
  have hg := runL_sound nearCfgD hCr (by norm_num) hrel Pr3LocD.roots Pr3NearD.toks Pr3NearD.run v hv
  rw [e0, e1, e2, ← eW0, ← eW1, ← eW2, ← eA0, ← eA1, ← eA2, ← eG0, ← eG1]
  rcases hg with ⟨r, hr, hp⟩ | ⟨ha, r, hr, hn⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · left; exact mul_nonneg hv0 hp.le
    · right; left; exact mul_nonneg hv0 hp.le
    · right; right; left; exact mul_nonneg hv0 hp.le
  · right; right; right
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simpa [vl] using ha _ (List.mem_cons_self ..)
    · simpa [vl] using ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · simpa [vl] using ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · left; exact mul_nonpos_of_nonneg_of_nonpos hv0 hn.le
      · right; exact mul_nonpos_of_nonneg_of_nonpos hv0 hn.le

/-! ## 4. 近傍の定理（幾何の形） -/

/-- **近傍の定理（幾何の形）。** `Rm = M(q)/N`（`q = q*⊗(1, u)`）、NS5 の頂点の `2r` 倍 `Vₐ` について、
`(Rm V₄)₀ − τ₀ ≤ r s`、`τ₀ − (Rm V₁)₀ ≤ r s`、`(Rm V₀)₂ − τ₂ ≤ r s`、`τ₂ − (Rm V₃)₂ ≤ r s`、
`τ₂ − (Rm V₅)₂ ≤ r s`、`τ₁ − (Rm V₂)₁ ≤ r s`（`s < s*`）なら `(Rm A)·τ < 2`（`A = (1, −r, 0)`）。 -/
theorem near_core (X : RX) (hr : 0 < X.r) {a b c : ℝ}
    (halg : 0 ≤ X.fW0 a b c ∨ 0 ≤ X.fW1 a b c ∨ 0 ≤ X.fW2 a b c ∨
      ((0 < X.fA0 a b c ∧ 0 < X.fA1 a b c ∧ 0 < X.fA2 a b c) ∧ (X.fG0 a b c ≤ 0 ∨ X.fG1 a b c ≤ 0)))
    {N : ℝ} (hN : 0 < N) (hNe : X.nn a b c = N) (Rm : M3) (hM : ∀ i j, X.mM a b c i j = N * Rm i j)
    {s : ℝ} (hs : s < X.s) (τ : Fin 3 → ℝ)
    (hx4 : -Rm 0 0 - X.r * Rm 0 1 + 3 * X.r * Rm 0 2 - τ 0 ≤ X.r * s)
    (hx1 : τ 0 - (2 * Rm 0 0 - 3 * X.r * Rm 0 2) ≤ X.r * s)
    (hz0 : 2 * Rm 2 0 + 3 * X.r * Rm 2 2 - τ 2 ≤ X.r * s)
    (hz3 : τ 2 - (-Rm 2 0 + X.r * Rm 2 1 - 3 * X.r * Rm 2 2) ≤ X.r * s)
    (hz5 : τ 2 - (-Rm 2 0 - X.r * Rm 2 1 - 3 * X.r * Rm 2 2) ≤ X.r * s)
    (hy2 : τ 1 - (-Rm 1 0 + X.r * Rm 1 1 + 3 * X.r * Rm 1 2) ≤ X.r * s) :
    (Rm 0 0 - X.r * Rm 0 1) * τ 0 + (Rm 1 0 - X.r * Rm 1 1) * τ 1 + (Rm 2 0 - X.r * Rm 2 1) * τ 2 < 2 := by
  have h00 : X.m00 a b c = N * Rm 0 0 := by simpa [RX.mM] using hM 0 0
  have h01 : X.m01 a b c = N * Rm 0 1 := by simpa [RX.mM] using hM 0 1
  have h02 : X.m02 a b c = N * Rm 0 2 := by simpa [RX.mM] using hM 0 2
  have h10 : X.m10 a b c = N * Rm 1 0 := by simpa [RX.mM] using hM 1 0
  have h11 : X.m11 a b c = N * Rm 1 1 := by simpa [RX.mM] using hM 1 1
  have h12 : X.m12 a b c = N * Rm 1 2 := by simpa [RX.mM] using hM 1 2
  have h20 : X.m20 a b c = N * Rm 2 0 := by simpa [RX.mM] using hM 2 0
  have h21 : X.m21 a b c = N * Rm 2 1 := by simpa [RX.mM] using hM 2 1
  have h22 : X.m22 a b c = N * Rm 2 2 := by simpa [RX.mM] using hM 2 2
  have hrs : X.r * s < X.r * X.s := mul_lt_mul_of_pos_left hs hr
  have eW0 : X.fW0 a b c = N * (-3 * Rm 0 0 - X.r * Rm 0 1 + 6 * X.r * Rm 0 2 - 2 * (X.r * X.s)) := by
    simp only [RX.fW0, RX.rm, RX.rsn, fsub, fadd, fsc, fcm, h00, h01, h02, hNe]
    push_cast; ring
  have eW1 : X.fW1 a b c = N * (3 * Rm 2 0 - X.r * Rm 2 1 + 6 * X.r * Rm 2 2 - 2 * (X.r * X.s)) := by
    simp only [RX.fW1, RX.rm, RX.rsn, fsub, fadd, fsc, fcm, h20, h21, h22, hNe]
    push_cast; ring
  have eW2 : X.fW2 a b c = N * (3 * Rm 2 0 + X.r * Rm 2 1 + 6 * X.r * Rm 2 2 - 2 * (X.r * X.s)) := by
    simp only [RX.fW2, RX.rm, RX.rsn, fsub, fadd, fsc, fcm, h20, h21, h22, hNe]
    push_cast; ring
  have eA0 : X.fA0 a b c = N * (Rm 0 0 - X.r * Rm 0 1) := by
    simp only [RX.fA0, RX.rm, fsub, fcm, h00, h01]; ring
  have eA1 : X.fA1 a b c = N * (Rm 1 0 - X.r * Rm 1 1) := by
    simp only [RX.fA1, RX.rm, fsub, fcm, h10, h11]; ring
  have eA2 : X.fA2 a b c = N * (Rm 2 0 - X.r * Rm 2 1) := by
    simp only [RX.fA2, RX.rm, fsub, fcm, h20, h21]; ring
  set A0 := Rm 0 0 - X.r * Rm 0 1 with hA0
  set A1 := Rm 1 0 - X.r * Rm 1 1 with hA1
  set A2 := Rm 2 0 - X.r * Rm 2 1 with hA2
  have eT0 : X.t0 a b c = N * (X.r * X.s + (2 * Rm 0 0 - 3 * X.r * Rm 0 2)) := by
    simp only [RX.t0, RX.rm, RX.rsn, fsub, fadd, fsc, fcm, h00, h02, hNe]
    push_cast; ring
  have eT1 : X.t1 a b c = N * (X.r * X.s + (-Rm 1 0 + X.r * Rm 1 1 + 3 * X.r * Rm 1 2)) := by
    simp only [RX.t1, RX.rm, RX.rsn, fsub, fadd, fsc, fcm, h10, h11, h12, hNe]
    push_cast; ring
  have eT2a : X.t2a a b c = N * (X.r * X.s + (-Rm 2 0 + X.r * Rm 2 1 - 3 * X.r * Rm 2 2)) := by
    simp only [RX.t2a, RX.rm, RX.rsn, fsub, fadd, fsc, fcm, h20, h21, h22, hNe]
    push_cast; ring
  have eT2b : X.t2b a b c = N * (X.r * X.s + (-Rm 2 0 - X.r * Rm 2 1 - 3 * X.r * Rm 2 2)) := by
    simp only [RX.t2b, RX.rm, RX.rsn, fsub, fadd, fsc, fcm, h20, h21, h22, hNe]
    push_cast; ring
  have eG : ∀ (t2 : ℝ → ℝ → ℝ → ℝ) (w : ℝ), t2 a b c = N * (X.r * X.s + w) →
      X.fG t2 a b c = N ^ 2 * (A0 * (X.r * X.s + (2 * Rm 0 0 - 3 * X.r * Rm 0 2))
        + A1 * (X.r * X.s + (-Rm 1 0 + X.r * Rm 1 1 + 3 * X.r * Rm 1 2))
        + A2 * (X.r * X.s + w) - 2) := by
    intro t2 w ht
    simp only [RX.fG, fsub, fadd, fsc, fmul, eA0, eA1, eA2, eT0, eT1, ht, hNe]
    push_cast; ring
  have hN2 : (0 : ℝ) < N ^ 2 := by positivity
  rcases halg with hw | hw | hw | ⟨⟨a0, a1, a2⟩, hg⟩
  · rw [eW0] at hw
    have := (mul_nonneg_iff_of_pos_left hN).1 hw
    linarith
  · rw [eW1] at hw
    have := (mul_nonneg_iff_of_pos_left hN).1 hw
    linarith
  · rw [eW2] at hw
    have := (mul_nonneg_iff_of_pos_left hN).1 hw
    linarith
  · rw [eA0] at a0
    rw [eA1] at a1
    rw [eA2] at a2
    have p0 : 0 < A0 := (mul_pos_iff_of_pos_left hN).1 a0
    have p1 : 0 < A1 := (mul_pos_iff_of_pos_left hN).1 a1
    have p2 : 0 < A2 := (mul_pos_iff_of_pos_left hN).1 a2
    have b0 : A0 * τ 0 < A0 * (X.r * X.s + (2 * Rm 0 0 - 3 * X.r * Rm 0 2)) :=
      mul_lt_mul_of_pos_left (by linarith) p0
    have b1 : A1 * τ 1 < A1 * (X.r * X.s + (-Rm 1 0 + X.r * Rm 1 1 + 3 * X.r * Rm 1 2)) :=
      mul_lt_mul_of_pos_left (by linarith) p1
    rcases hg with hg | hg
    · have hg' : X.fG X.t2a a b c ≤ 0 := hg
      rw [eG _ _ eT2a] at hg'
      have := le_of_not_gt fun hb => absurd hg' (not_le.2 (mul_pos hN2 hb))
      have b2 : A2 * τ 2 < A2 * (X.r * X.s + (-Rm 2 0 + X.r * Rm 2 1 - 3 * X.r * Rm 2 2)) :=
        mul_lt_mul_of_pos_left (by linarith) p2
      linarith
    · have hg' : X.fG X.t2b a b c ≤ 0 := hg
      rw [eG _ _ eT2b] at hg'
      have := le_of_not_gt fun hb => absurd hg' (not_le.2 (mul_pos hN2 hb))
      have b2 : A2 * τ 2 < A2 * (X.r * X.s + (-Rm 2 0 - X.r * Rm 2 1 - 3 * X.r * Rm 2 2)) :=
        mul_lt_mul_of_pos_left (by linarith) p2
      linarith

/-! ## 5. 四元数の形とのつなぎ、定数項 -/

/-- `q* ⊗ (1, u)`。 -/
def RX.qStar (X : RX) : Fin 4 → ℝ := ![1, X.x, X.y, X.z]

theorem qW_eq (X : RX) (a b c : ℝ) : X.qW a b c = qm X.qStar ![1, a, b, c] 0 := by
  simp [RX.qW, flin, qm_0, RX.qStar]; ring
theorem qX_eq (X : RX) (a b c : ℝ) : X.qX a b c = qm X.qStar ![1, a, b, c] 1 := by
  simp [RX.qX, flin, qm_1, RX.qStar]; ring
theorem qY_eq (X : RX) (a b c : ℝ) : X.qY a b c = qm X.qStar ![1, a, b, c] 2 := by
  simp [RX.qY, flin, qm_2, RX.qStar]; ring
theorem qZ_eq (X : RX) (a b c : ℝ) : X.qZ a b c = qm X.qStar ![1, a, b, c] 3 := by
  simp [RX.qZ, flin, qm_3, RX.qStar]; ring

theorem mM_eq (X : RX) (a b c : ℝ) (i j : Fin 3) :
    X.mM a b c i j = qM (qm X.qStar ![1, a, b, c]) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [RX.mM, RX.m00, RX.m01, RX.m02, RX.m10, RX.m11, RX.m12, RX.m20, RX.m21, RX.m22, RX.ww, RX.xx,
      RX.yy, RX.zz, RX.xy, RX.wz, RX.xz, RX.wy, RX.yz, RX.wx, fsub, fadd, fmul, fsc, qW_eq, qX_eq, qY_eq,
      qZ_eq, qM] <;> ring

theorem nn_eq (X : RX) (a b c : ℝ) : X.nn a b c = qN (qm X.qStar ![1, a, b, c]) := by
  simp only [RX.nn, RX.ww, RX.xx, RX.yy, RX.zz, fadd, fmul, qW_eq, qX_eq, qY_eq, qZ_eq, qN]; ring

open PackLean.NS5L.Pr3NearD in
theorem m_zero (X : RX) :
    X.m00 0 0 0 = k00 X.x X.y X.z ∧ X.m01 0 0 0 = k01 X.x X.y X.z ∧ X.m02 0 0 0 = k02 X.x X.y X.z ∧
    X.m10 0 0 0 = k10 X.x X.y X.z ∧ X.m11 0 0 0 = k11 X.x X.y X.z ∧ X.m12 0 0 0 = k12 X.x X.y X.z ∧
    X.m20 0 0 0 = k20 X.x X.y X.z ∧ X.m21 0 0 0 = k21 X.x X.y X.z ∧ X.m22 0 0 0 = k22 X.x X.y X.z ∧
    X.nn 0 0 0 = kN X.x X.y X.z := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [RX.m00, RX.m01, RX.m02, RX.m10, RX.m11, RX.m12, RX.m20, RX.m21, RX.m22, RX.nn, RX.ww,
      RX.xx, RX.yy, RX.zz, RX.xy, RX.wz, RX.xz, RX.wy, RX.yz, RX.wx, RX.qW, RX.qX, RX.qY, RX.qZ, fsub,
      fadd, fmul, fsc, flin, k00, k01, k02, k10, k11, k12, k20, k21, k22, kN] <;>
    push_cast <;> ring

open PackLean.NS5L.Pr3NearD in
theorem f_zero (X : RX) :
    X.fW0 0 0 0 = cW0 X.x X.y X.z X.s X.r ∧ X.fW1 0 0 0 = cW1 X.x X.y X.z X.s X.r ∧
    X.fW2 0 0 0 = cW2 X.x X.y X.z X.s X.r ∧ X.fG0 0 0 0 = cG0 X.x X.y X.z X.s X.r ∧
    X.fG1 0 0 0 = cG1 X.x X.y X.z X.s X.r := by
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22, hn⟩ := m_zero X
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [RX.fW0, RX.fW1, RX.fW2, RX.fG0, RX.fG1, RX.fG, RX.fA0, RX.fA1, RX.fA2, RX.t0, RX.t1, RX.t2a,
      RX.t2b, RX.rm, RX.rsn, fsub, fadd, fmul, fsc, fcm, h00, h01, h02, h10, h11, h12, h20, h21, h22, hn,
      cW0, cW1, cW2, cG0, cG1, cA0, cA1, cA2, cT0, cT1, cT2a, cT2b] <;>
    push_cast <;> ring

/-! ## 6. 根での近傍の補題 -/

/-- 根 `(−Ŷz, Ŷ, z, Ŝ, √3)`。 -/
def rootX (z : ℝ) : RX := ⟨-(Yh √3 z * z), Yh √3 z, z, Sh √3 z, √3⟩

theorem inNB_of_box {x y z s r : ℝ} (h : BoxMem (Pr3LocD.D5 : ℝ) [x, y, z, s, r] Pr3LocD.B5) :
    InNB Pr3NearD.nb ⟨x, y, z, s, r⟩ := by
  simp only [BoxMem, Pr3LocD.B5, List.forall₂_cons] at h
  obtain ⟨h0, h1, h2, h3, h4, -⟩ := h
  exact ⟨h0, h1, h2, h3, h4⟩

theorem root_inNB {z : ℝ} (hl : (zl : ℝ) ≤ z) (hu : z ≤ zu) : InNB Pr3NearD.nb (rootX z) :=
  inNB_of_box (root_mem hl hu)

/-- **根での近傍の補題。** -/
theorem root_alg {z : ℝ} (hl : (zl : ℝ) ≤ z) (hu : z ≤ zu) (hf : f1 √3 z = 0) (u : Fin 3 → ℝ)
    (hu' : ∀ i, |u i| ≤ 1 / 20) :
    0 ≤ (rootX z).fW0 (u 0) (u 1) (u 2) ∨ 0 ≤ (rootX z).fW1 (u 0) (u 1) (u 2) ∨
      0 ≤ (rootX z).fW2 (u 0) (u 1) (u 2) ∨
      ((0 < (rootX z).fA0 (u 0) (u 1) (u 2) ∧ 0 < (rootX z).fA1 (u 0) (u 1) (u 2) ∧
          0 < (rootX z).fA2 (u 0) (u 1) (u 2)) ∧
        ((rootX z).fG0 (u 0) (u 1) (u 2) ≤ 0 ∨ (rootX z).fG1 (u 0) (u 1) (u 2) ≤ 0)) := by
  have hr : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have g1 := G1_root √3 z
  have g2 := G2_root √3 z hf hr
  have g3 := G3_root √3 z hf hr
  have g4 := G4_root √3 z hf hr
  obtain ⟨w0, w1, w2, e0, e1⟩ := f_zero (rootX z)
  have c0 := Pr3NearD.cG0_eq (rootX z).x (rootX z).y (rootX z).z (rootX z).s (rootX z).r hr
  have c1 := Pr3NearD.cG1_eq (rootX z).x (rootX z).y (rootX z).z (rootX z).s (rootX z).r hr
  have d0 := Pr3NearD.cW0_eq (rootX z).x (rootX z).y (rootX z).z (rootX z).s (rootX z).r
  have d1 := Pr3NearD.cW1_eq (rootX z).x (rootX z).y (rootX z).z (rootX z).s (rootX z).r
  have d2 := Pr3NearD.cW2_eq (rootX z).x (rootX z).y (rootX z).z (rootX z).s (rootX z).r
  have g1' : pr3G1 (rootX z).x (rootX z).y (rootX z).z (rootX z).s (rootX z).r = 0 := g1
  have g2' : pr3G2 (rootX z).x (rootX z).y (rootX z).z (rootX z).s (rootX z).r = 0 := g2
  have g3' : pr3G3 (rootX z).x (rootX z).y (rootX z).z (rootX z).s (rootX z).r = 0 := g3
  have g4' : pr3G4 (rootX z).x (rootX z).y (rootX z).z (rootX z).s (rootX z).r = 0 := g4
  refine pr3_near_alg (root_inNB hl hu) ?_ ?_ ?_ ?_ ?_ u hu'
  · rw [w0, d0, g2']; ring
  · rw [w1, d1, g3']; ring
  · rw [w2, d2, g3', g1']; ring
  · rw [e0, c0, g4', g2', g3']; ring
  · rw [e1, c1, g4', g2', g3', g1']; ring

end

end PackLean.NS5L
