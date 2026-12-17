import PackLean.NS5L.Pr3Loc
import PackLean.NS5L.Pr3NearD.Zero
import PackLean.NS5L.Pr3UpperD
import PackLean.NS5L.StackUpper
import PackLean.NS5L.Pt3

/-!
# NS5L 段 5：pr3l3incub_n02 の上界（三角柱 辺 1・高さ 3 を 2 個、辺 `s*` の立方体に入る、2026-12-05）

設計 `plan/NS5L_design.md` 23 節（18.5 節の 6）。`q* = (1, x, y, z)`（`x = −yz`、`y = Ŷ(z)`、`z` は `f1 √3` の根）、
`M = qM q*`（正規化しない回転の行列、成分は `Pr3NearD.Zero` の `k00`…`k22`）、`N = |q*|²`。

* 駒 1：`p ↦ A p + T`、`A = M·diag(−1, −1, 1)/N`（Lean の角柱と NS5 の駒の向きの差 `Rz(π)` を含めた回転）、
  `Tᵢ = −cTᵢ/(2√3 N)`（`cT0`・`cT1`・`cT2b`、各軸で最小の頂点 `L1b`・`L2t`・`L0b` が壁 `−s/2` に乗る角）。
* 駒 2：`p ↦ A·Rz(60°) p − T`。三角柱は `p ↦ −Rz(60°) p` で自分に移るので、駒 2 は駒 1 の点対称の像。
* 容器：各行 `cᵢ`（`M·diag(−1, −1, 1)` の行）の三角柱の上の最大・最小を、頂点の錐の係数が正であること
  （`Pr3UpperD` の `E1`・`E3`…`E10`、根の箱 `B5` の上で正）で頂点の値で抑える。x・z の幅は `cW0 = 0`・`cW2 = 0`
  （根の 4 式）でちょうど `s`、y の幅は `E11 > 0` で `s` より小さい。
* 分ける平面：法線 `n = A a`（`a = (−1/2, √3/2, 0)` は側面 1 の法線）。`n·T = −√3/6` は `cG1 = 0`（根の 4 式）。
  駒 1 は `n·y ≤ 0`、駒 2 は `n·y ≥ 0`。`n₀ > 0` は `E12`。
-/

namespace PackLean.NS5L.Pr3Upper

open Real PackLean.Formal
open PackLean.NS5L.Core PackLean.NS5L.Pr3Root PackLean.NS5L.Pr3NearD PackLean.NS5L.Pr3LocD
open PackLean.Formal.PolyLP (M3 mv mv_apply mv_mul mv_one dot_add dot_mv_orth)
open PackLean.Formal.Polytope (dot)
open scoped Matrix Pointwise

noncomputable section

/-! ## 1. 三角柱の面 -/

theorem prism3_face (k : Fin 3) {L : ℝ} {p : E3} (hp : p ∈ prism 3 L) :
    (![((1 : ℝ), (0 : ℝ)), (-1 / 2, √3 / 2), (-1 / 2, -(√3 / 2))] k).1 * p 0 +
      (![((1 : ℝ), (0 : ℝ)), (-1 / 2, √3 / 2), (-1 / 2, -(√3 / 2))] k).2 * p 1 ≤ √3 / 6 := by
  have hk := trig3 k
  rw [Prod.ext_iff] at hk
  obtain ⟨hc, hs⟩ := hk
  have h := hp.1 k
  rw [inr3] at h
  simp only at hc hs
  rw [← hc, ← hs]
  exact h

theorem prism3_faces {L : ℝ} {p : E3} (hp : p ∈ prism 3 L) :
    p 0 ≤ √3 / 6 ∧ -p 0 / 2 + √3 / 2 * p 1 ≤ √3 / 6 ∧ -p 0 / 2 - √3 / 2 * p 1 ≤ √3 / 6 ∧
      |p 2| ≤ L / 2 := by
  have h0 := prism3_face 0 hp
  have h1 := prism3_face 1 hp
  have h2 := prism3_face 2 hp
  simp at h0 h1 h2
  exact ⟨by linarith, by linarith, by linarith, hp.2⟩

theorem prism3_mem {L : ℝ} {p : E3} (h0 : p 0 ≤ √3 / 6) (h1 : -p 0 / 2 + √3 / 2 * p 1 ≤ √3 / 6)
    (h2 : -p 0 / 2 - √3 / 2 * p 1 ≤ √3 / 6) (hz : |p 2| ≤ L / 2) : p ∈ prism 3 L := by
  refine ⟨fun k => ?_, hz⟩
  have hk := trig3 k
  rw [Prod.ext_iff] at hk
  obtain ⟨hc, hs⟩ := hk
  simp only at hc hs
  rw [hc, hs, inr3]
  fin_cases k <;> simp <;> linarith

/-! ## 2. 支え：頂点の錐の係数が正なら、三角柱の上の 1 次式は頂点の値で抑えられる

頂点 `L0 = (√3/6, 1/2)`（側面 0・1 の間）、`L1 = (−√3/3, 0)`（側面 1・2）、`L2 = (√3/6, −1/2)`（側面 2・0）。 -/

theorem supp0 {r v0 v1 p0 p1 : ℝ} (hr0 : 0 < r) (a : 0 ≤ v1) (b : 0 ≤ r * v0 + v1)
    (h0 : p0 ≤ r / 6) (h1 : -p0 / 2 + r / 2 * p1 ≤ r / 6) :
    v0 * p0 + v1 * p1 ≤ v0 * (r / 6) + v1 / 2 := by
  have e1 := mul_nonneg b (sub_nonneg.2 h0)
  have e2 := mul_nonneg a (sub_nonneg.2 h1)
  have key : r * (v0 * (r / 6) + v1 / 2 - (v0 * p0 + v1 * p1)) =
      (r * v0 + v1) * (r / 6 - p0) + 2 * (v1 * (r / 6 - (-p0 / 2 + r / 2 * p1))) := by ring
  by_contra hc
  push Not at hc
  have := mul_neg_of_pos_of_neg hr0 (by linarith : v0 * (r / 6) + v1 / 2 - (v0 * p0 + v1 * p1) < 0)
  linarith

theorem supp1 {r v0 v1 p0 p1 : ℝ} (hr0 : 0 < r) (a : 0 ≤ -(r * v0) + v1) (b : 0 ≤ -(r * v0) - v1)
    (h1 : -p0 / 2 + r / 2 * p1 ≤ r / 6) (h2 : -p0 / 2 - r / 2 * p1 ≤ r / 6) :
    v0 * p0 + v1 * p1 ≤ v0 * (-(r / 3)) := by
  have e1 := mul_nonneg a (sub_nonneg.2 h1)
  have e2 := mul_nonneg b (sub_nonneg.2 h2)
  have key : r * (v0 * (-(r / 3)) - (v0 * p0 + v1 * p1)) =
      (-(r * v0) + v1) * (r / 6 - (-p0 / 2 + r / 2 * p1)) +
        (-(r * v0) - v1) * (r / 6 - (-p0 / 2 - r / 2 * p1)) := by ring
  by_contra hc
  push Not at hc
  have := mul_neg_of_pos_of_neg hr0 (by linarith : v0 * (-(r / 3)) - (v0 * p0 + v1 * p1) < 0)
  linarith

theorem supp2 {r v0 v1 p0 p1 : ℝ} (hr0 : 0 < r) (a : 0 ≤ -v1) (b : 0 ≤ r * v0 - v1)
    (h0 : p0 ≤ r / 6) (h2 : -p0 / 2 - r / 2 * p1 ≤ r / 6) :
    v0 * p0 + v1 * p1 ≤ v0 * (r / 6) - v1 / 2 := by
  have e1 := mul_nonneg b (sub_nonneg.2 h0)
  have e2 := mul_nonneg a (sub_nonneg.2 h2)
  have key : r * (v0 * (r / 6) - v1 / 2 - (v0 * p0 + v1 * p1)) =
      (r * v0 - v1) * (r / 6 - p0) + 2 * (-v1 * (r / 6 - (-p0 / 2 - r / 2 * p1))) := by ring
  by_contra hc
  push Not at hc
  have := mul_neg_of_pos_of_neg hr0 (by linarith : v0 * (r / 6) - v1 / 2 - (v0 * p0 + v1 * p1) < 0)
  linarith

theorem suppZ_pos {v p : ℝ} (hv : 0 ≤ v) (hp : |p| ≤ 3 / 2) : v * p ≤ v * (3 / 2) :=
  mul_le_mul_of_nonneg_left (abs_le.1 hp).2 hv

theorem suppZ_neg {v p : ℝ} (hv : v ≤ 0) (hp : |p| ≤ 3 / 2) : v * p ≤ -v * (3 / 2) := by
  have := (abs_le.1 hp).1
  nlinarith

/-! ## 3. 回転と並進 -/

/-- `M·diag(−1, −1, 1)`（正規化しない）。 -/
def uA (x y z : ℝ) : M3 :=
  !![-k00 x y z, -k01 x y z, k02 x y z; -k10 x y z, -k11 x y z, k12 x y z;
     -k20 x y z, -k21 x y z, k22 x y z]

/-- 駒 1 の回転 `A = M·diag(−1, −1, 1)/N`。 -/
def uRot (x y z : ℝ) : M3 := (kN x y z)⁻¹ • uA x y z

/-- 駒 1 の並進。 -/
def uT (x y z s : ℝ) : E3 :=
  WithLp.toLp 2 ![-cT0 x y z s √3 / (2 * √3 * kN x y z), -cT1 x y z s √3 / (2 * √3 * kN x y z),
    -cT2b x y z s √3 / (2 * √3 * kN x y z)]

/-- `z` 軸のまわりの 60° の回転。 -/
def Rz : M3 := !![1 / 2, -(√3 / 2), 0; √3 / 2, 1 / 2, 0; 0, 0, 1]

/-- 側面 1 の法線。 -/
def aL : E3 := WithLp.toLp 2 ![-1 / 2, √3 / 2, 0]

theorem kN_pos (x y z : ℝ) : 0 < kN x y z := by unfold kN; positivity

theorem uRot_orth (x y z : ℝ) : (uRot x y z)ᵀ * uRot x y z = 1 := by
  have hN := (kN_pos x y z).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [uRot, uA, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply] <;>
    field_simp <;> simp only [k00, k01, k02, k10, k11, k12, k20, k21, k22, kN] <;> ring

theorem uRot_SO (x y z : ℝ) : uRot x y z ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hN := (kN_pos x y z).ne'
  refine Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).2 (uRot_orth x y z), ?_⟩
  rw [Matrix.det_fin_three]
  simp [uRot, uA]
  field_simp
  simp only [k00, k01, k02, k10, k11, k12, k20, k21, k22, kN]
  ring

theorem Rz_orth : Rzᵀ * Rz = 1 := by
  have hr := sqrt3_sq'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Rz, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply] <;> nlinarith

theorem Rz_SO : Rz ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hr := sqrt3_sq'
  refine Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).2 Rz_orth, ?_⟩
  rw [Matrix.det_fin_three]
  simp [Rz]
  nlinarith

/-- `p ↦ −Rz(60°) p` は三角柱を自分に移す。 -/
theorem neg_Rz_mem {L : ℝ} {p : E3} (hp : p ∈ prism 3 L) : -mv Rz p ∈ prism 3 L := by
  have hr := sqrt3_sq'
  obtain ⟨h0, h1, h2, hz⟩ := prism3_faces hp
  have e0 : (-mv Rz p) 0 = -p 0 / 2 + √3 / 2 * p 1 := by
    simp [Rz, mv_apply, Fin.sum_univ_three]; ring
  have e1 : (-mv Rz p) 1 = -(√3 / 2) * p 0 - p 1 / 2 := by
    simp [Rz, mv_apply, Fin.sum_univ_three]; ring
  have e2 : (-mv Rz p) 2 = -p 2 := by
    simp [Rz, mv_apply, Fin.sum_univ_three]
  apply prism3_mem
  · rw [e0]; exact h1
  · rw [e0, e1]; linear_combination h2 + (-(p 0) / 4) * hr
  · rw [e0, e1]; linear_combination h0 + (p 0 / 4) * hr
  · rw [e2, abs_neg]; exact hz

theorem mv_neg' (g : M3) (v : E3) : mv g (-v) = -mv g v := by
  ext i
  simp [mv_apply, Fin.sum_univ_three]

/-! ## 4. 駒 1 の座標と容器 -/

section Fit

variable {x y z s : ℝ}

theorem g1_coord0 (p : E3) :
    (mv (uRot x y z) p + uT x y z s) 0 =
      (2 * √3 * (-k00 x y z * p 0 - k01 x y z * p 1 + k02 x y z * p 2) - cT0 x y z s √3) /
        (2 * √3 * kN x y z) := by
  have hN := (kN_pos x y z).ne'
  have hr : (0 : ℝ) < √3 := by positivity
  simp [uRot, uA, uT, mv_apply, Fin.sum_univ_three]
  field_simp
  ring

theorem g1_coord1 (p : E3) :
    (mv (uRot x y z) p + uT x y z s) 1 =
      (2 * √3 * (-k10 x y z * p 0 - k11 x y z * p 1 + k12 x y z * p 2) - cT1 x y z s √3) /
        (2 * √3 * kN x y z) := by
  have hN := (kN_pos x y z).ne'
  have hr : (0 : ℝ) < √3 := by positivity
  simp [uRot, uA, uT, mv_apply, Fin.sum_univ_three]
  field_simp
  ring

theorem g1_coord2 (p : E3) :
    (mv (uRot x y z) p + uT x y z s) 2 =
      (2 * √3 * (-k20 x y z * p 0 - k21 x y z * p 1 + k22 x y z * p 2) - cT2b x y z s √3) /
        (2 * √3 * kN x y z) := by
  have hN := (kN_pos x y z).ne'
  have hr : (0 : ℝ) < √3 := by positivity
  simp [uRot, uA, uT, mv_apply, Fin.sum_univ_three]
  field_simp
  ring

/-- `|u/(2√3 N)| ≤ s/2` を `−√3 s N ≤ u ≤ √3 s N` から。 -/
theorem abs_div_le {u : ℝ} (hlo : -(√3 * s * kN x y z) ≤ u) (hhi : u ≤ √3 * s * kN x y z) :
    |u / (2 * √3 * kN x y z)| ≤ s / 2 := by
  have hN := kN_pos x y z
  have hr : (0 : ℝ) < √3 := by positivity
  have hd : 0 < 2 * √3 * kN x y z := by positivity
  rw [abs_le, le_div_iff₀ hd, div_le_iff₀ hd]
  constructor <;> nlinarith

/-- **容器。** 根の符号と等式の下で、駒 1 の点の座標はどれも `|·| ≤ s/2`。 -/
theorem g1_bound (hx : k21 x y z = 0)
    (e1 : 0 < -k01 x y z)
    (e3 : 0 < -(√3 * k00 x y z) + k01 x y z) (e4 : 0 < k02 x y z) (e5 : 0 < -k11 x y z)
    (e6 : 0 < -(√3 * k10 x y z) - k11 x y z) (e7 : 0 < √3 * k10 x y z - k11 x y z)
    (e8 : 0 < -k12 x y z) (e9 : 0 < √3 * k20 x y z) (e10 : 0 < k22 x y z)
    (e11 : 0 < s * kN x y z + k11 x y z + 3 * k12 x y z)
    (hW0 : cW0 x y z s √3 = 0) (hW2 : cW2 x y z s √3 = 0)
    {p : E3} (hp : p ∈ prism 3 3) (i : Fin 3) :
    |(mv (uRot x y z) p + uT x y z s) i| ≤ s / 2 := by
  have hr := sqrt3_sq'
  have hr0 : (0 : ℝ) < √3 := by positivity
  have h2r : (0 : ℝ) ≤ 2 * √3 := by positivity
  obtain ⟨h0, h1, h2, hz⟩ := prism3_faces hp
  have hz' : |p 2| ≤ 3 / 2 := by linarith
  fin_cases i
  · -- 行 0：最大は L0 の上、最小は L1 の下。x の幅は cW0 = 0。
    change |(mv (uRot x y z) p + uT x y z s) 0| ≤ s / 2
    rw [g1_coord0]
    apply abs_div_le
    · have a := supp1 hr0 (v0 := k00 x y z) (v1 := k01 x y z) (by linarith) (by linarith) h1 h2
      have b := suppZ_neg (v := -k02 x y z) (by linarith) hz'
      have F : 2 * √3 * (k00 x y z * (√3 / 3) - 3 / 2 * k02 x y z) - cT0 x y z s √3
          + √3 * s * kN x y z = 0 := by
        simp only [cT0]; linear_combination (2 * k00 x y z / 3) * hr
      have m := mul_le_mul_of_nonneg_left (show k00 x y z * p 0 + k01 x y z * p 1 + -k02 x y z * p 2
        ≤ k00 x y z * (-(√3 / 3)) + -(-k02 x y z) * (3 / 2) by linarith) h2r
      nlinarith
    · have a := supp0 hr0 (v0 := -k00 x y z) (v1 := -k01 x y z) (by linarith) (by linarith) h0 h1
      have b := suppZ_pos (v := k02 x y z) (by linarith) hz'
      have F : 2 * √3 * (-k00 x y z * (√3 / 6) - k01 x y z / 2 + 3 / 2 * k02 x y z)
          - cT0 x y z s √3 - √3 * s * kN x y z = cW0 x y z s √3 := by
        simp only [cT0, cW0]; linear_combination (-k00 x y z / 3) * hr
      have m := mul_le_mul_of_nonneg_left (show -k00 x y z * p 0 + -k01 x y z * p 1 + k02 x y z * p 2
        ≤ -k00 x y z * (√3 / 6) + -k01 x y z / 2 + k02 x y z * (3 / 2) by linarith) h2r
      nlinarith
  · -- 行 1：最大は L0 の下、最小は L2 の上。y の幅は E11 で s より小さい。
    change |(mv (uRot x y z) p + uT x y z s) 1| ≤ s / 2
    rw [g1_coord1]
    apply abs_div_le
    · have a := supp2 hr0 (v0 := k10 x y z) (v1 := k11 x y z) (by linarith) (by linarith) h0 h2
      have b := suppZ_pos (v := -k12 x y z) (by linarith) hz'
      have F : 2 * √3 * (-k10 x y z * (√3 / 6) + k11 x y z / 2 + 3 / 2 * k12 x y z)
          - cT1 x y z s √3 + √3 * s * kN x y z = 0 := by
        simp only [cT1]; linear_combination (-k10 x y z / 3) * hr
      have m := mul_le_mul_of_nonneg_left (show k10 x y z * p 0 + k11 x y z * p 1 + -k12 x y z * p 2
        ≤ k10 x y z * (√3 / 6) - k11 x y z / 2 + -k12 x y z * (3 / 2) by linarith) h2r
      nlinarith
    · have a := supp0 hr0 (v0 := -k10 x y z) (v1 := -k11 x y z) (by linarith) (by linarith) h0 h1
      have b := suppZ_neg (v := k12 x y z) (by linarith) hz'
      have F : 2 * √3 * (-k10 x y z * (√3 / 6) - k11 x y z / 2 - 3 / 2 * k12 x y z)
          - cT1 x y z s √3 - √3 * s * kN x y z
          = -(2 * √3 * (s * kN x y z + k11 x y z + 3 * k12 x y z)) := by
        simp only [cT1]; linear_combination (-k10 x y z / 3) * hr
      have m := mul_le_mul_of_nonneg_left (show -k10 x y z * p 0 + -k11 x y z * p 1 + k12 x y z * p 2
        ≤ -k10 x y z * (√3 / 6) + -k11 x y z / 2 + -k12 x y z * (3 / 2) by linarith) h2r
      have := mul_pos (by positivity : (0 : ℝ) < 2 * √3) e11
      nlinarith
  · -- 行 2：最大は L1 の上、最小は L0 の下（L2 の下と並ぶ、k21 = 0）。z の幅は cW2 = 0。
    change |(mv (uRot x y z) p + uT x y z s) 2| ≤ s / 2
    rw [g1_coord2]
    apply abs_div_le
    · have a := supp0 hr0 (v0 := k20 x y z) (v1 := k21 x y z) (by linarith) (by linarith) h0 h1
      have b := suppZ_neg (v := -k22 x y z) (by linarith) hz'
      have F : 2 * √3 * (-k20 x y z * (√3 / 6) - k21 x y z / 2 - 3 / 2 * k22 x y z)
          - cT2b x y z s √3 + √3 * s * kN x y z = 0 := by
        simp only [cT2b]; linear_combination (-k20 x y z / 3) * hr
      have m := mul_le_mul_of_nonneg_left (show k20 x y z * p 0 + k21 x y z * p 1 + -k22 x y z * p 2
        ≤ k20 x y z * (√3 / 6) + k21 x y z / 2 + -(-k22 x y z) * (3 / 2) by linarith) h2r
      nlinarith
    · have a := supp1 hr0 (v0 := -k20 x y z) (v1 := -k21 x y z) (by linarith) (by linarith) h1 h2
      have b := suppZ_pos (v := k22 x y z) (by linarith) hz'
      have F : 2 * √3 * (k20 x y z * (√3 / 3) + 3 / 2 * k22 x y z)
          - cT2b x y z s √3 - √3 * s * kN x y z = cW2 x y z s √3 := by
        simp only [cT2b, cW2]; linear_combination (2 * k20 x y z / 3) * hr
      have m := mul_le_mul_of_nonneg_left (show -k20 x y z * p 0 + -k21 x y z * p 1 + k22 x y z * p 2
        ≤ -k20 x y z * (-(√3 / 3)) + k22 x y z * (3 / 2) by linarith) h2r
      nlinarith

/-! ## 5. 分ける平面 -/

theorem n_coord (i : Fin 3) :
    mv (uRot x y z) aL i = (![cA0 x y z √3, cA1 x y z √3, cA2 x y z √3] i) / (2 * kN x y z) := by
  have hN := (kN_pos x y z).ne'
  fin_cases i <;> simp [uRot, uA, aL, mv_apply, Fin.sum_univ_three, cA0, cA1, cA2] <;> field_simp <;> ring

theorem n_dot_T (hG : cG1 x y z s √3 = 0) :
    dot (mv (uRot x y z) aL) (uT x y z s) = -(√3 / 6) := by
  have hN := (kN_pos x y z).ne'
  have hr := sqrt3_sq'
  have hr0 : (0 : ℝ) < √3 := by positivity
  have hsum : cA0 x y z √3 * cT0 x y z s √3 + cA1 x y z √3 * cT1 x y z s √3
      + cA2 x y z √3 * cT2b x y z s √3 = 2 * (kN x y z * kN x y z) := by
    unfold cG1 at hG; linarith
  have e : dot (mv (uRot x y z) aL) (uT x y z s) =
      -(cA0 x y z √3 * cT0 x y z s √3 + cA1 x y z √3 * cT1 x y z s √3
        + cA2 x y z √3 * cT2b x y z s √3) / (4 * √3 * (kN x y z * kN x y z)) := by
    simp only [dot, Fin.sum_univ_three, n_coord]
    simp [uT]
    field_simp
    ring
  rw [e, hsum]
  field_simp
  linear_combination 4 * hr

theorem g1_plane (hG : cG1 x y z s √3 = 0) {p : E3} (hp : p ∈ prism 3 3) :
    dot (mv (uRot x y z) aL) (mv (uRot x y z) p + uT x y z s) ≤ 0 := by
  obtain ⟨-, h1, -, -⟩ := prism3_faces hp
  rw [dot_add, dot_mv_orth (uRot_orth x y z), n_dot_T hG]
  have : dot aL p = -p 0 / 2 + √3 / 2 * p 1 := by
    simp [dot, aL, Fin.sum_univ_three]; ring
  rw [this]
  linarith

theorem n_ne (e12 : 0 < k00 x y z - √3 * k01 x y z) : mv (uRot x y z) aL ≠ 0 := by
  intro h
  have := congrArg (fun v : E3 => v 0) h
  simp only at this
  rw [n_coord] at this
  have hN := kN_pos x y z
  simp [cA0] at this
  have : k00 x y z - √3 * k01 x y z = 0 := by
    rcases this with h | h
    · linarith
    · linarith
  linarith

/-! ## 6. 2 個の配置 -/

/-- **上界（一般の形）。** 根の符号（`E1`・`E3`…`E12` の 11 本）と等式（`k21 = 0`、`cW0 = cW2 = cG1 = 0`）があれば、
三角柱 2 個は辺 `s` の立方体に入る。 -/
theorem fits_of (hx : k21 x y z = 0)
    (e1 : 0 < -k01 x y z)
    (e3 : 0 < -(√3 * k00 x y z) + k01 x y z) (e4 : 0 < k02 x y z) (e5 : 0 < -k11 x y z)
    (e6 : 0 < -(√3 * k10 x y z) - k11 x y z) (e7 : 0 < √3 * k10 x y z - k11 x y z)
    (e8 : 0 < -k12 x y z) (e9 : 0 < √3 * k20 x y z) (e10 : 0 < k22 x y z)
    (e11 : 0 < s * kN x y z + k11 x y z + 3 * k12 x y z) (e12 : 0 < k00 x y z - √3 * k01 x y z)
    (hW0 : cW0 x y z s √3 = 0) (hW2 : cW2 x y z s √3 = 0) (hG : cG1 x y z s √3 = 0) (hs : 0 < s) :
    Fits (prism 3 3) cube 2 s := by
  have hA := uRot_SO x y z
  have hA2 : uRot x y z * Rz ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := mul_mem hA Rz_SO
  let g1 : Motion := UpperG.place (uRot x y z) (UpperG.orth_of_SO hA) (uT x y z s)
  let g2 : Motion := UpperG.place (uRot x y z * Rz) (UpperG.orth_of_SO hA2) (-uT x y z s)
  have hg1 : ∀ p, g1 p = mv (uRot x y z) p + uT x y z s := fun p => UpperG.place_apply _ _ _ _
  have hg2 : ∀ p, g2 p = -(mv (uRot x y z) (-mv Rz p) + uT x y z s) := fun p => by
    rw [UpperG.place_apply, mv_mul, mv_neg', neg_add, neg_neg]
  have hb : ∀ {p : E3}, p ∈ prism 3 3 → ∀ i, |(mv (uRot x y z) p + uT x y z s) i| ≤ s / 2 :=
    fun hp i => g1_bound hx e1 e3 e4 e5 e6 e7 e8 e9 e10 e11 hW0 hW2 hp i
  refine ⟨![g1, g2], fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact UpperG.place_proper hA _
    · exact UpperG.place_proper hA2 _
  · fin_cases i
    · rintro _ ⟨p, hp, rfl⟩
      apply mem_smul_cube hs
      intro j
      change |(g1 p) j| ≤ s / 2
      rw [hg1]
      exact hb hp j
    · rintro _ ⟨p, hp, rfl⟩
      apply mem_smul_cube hs
      intro j
      change |(g2 p) j| ≤ s / 2
      rw [hg2, PiLp.neg_apply, abs_neg]
      exact hb (neg_Rz_mem hp) j
  · have hlo : ∀ q ∈ g1 '' prism 3 3, dot (mv (uRot x y z) aL) q ≤ 0 := by
      rintro _ ⟨p, hp, rfl⟩
      rw [hg1]
      exact g1_plane hG hp
    have hhi : ∀ q ∈ g2 '' prism 3 3, 0 ≤ dot (mv (uRot x y z) aL) q := by
      rintro _ ⟨p, hp, rfl⟩
      rw [hg2, UpperG.dot_neg_right]
      have := g1_plane (x := x) (y := y) (z := z) (s := s) hG (neg_Rz_mem hp)
      linarith
    have hd := UpperG.disjoint_of_plane (n_ne e12) _ _ hlo hhi
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hd
    · exact hd.symm
    · exact absurd rfl hij

end Fit

/-! ## 7. 根で -/

theorem pos_of_ok {xs : List ℝ} (h : BoxMem (D5 : ℝ) xs B5) {p : List (List ℕ × ℤ)}
    (hok : coefOk B5 D5 1000000 p ⟨1, 1000000000000⟩ = true) : 0 < polyR xs (castP p) := by
  have m := coefOk_sound (D := (D5 : ℝ)) rfl (by norm_num [D5]) (by norm_num) h hok
  simp only [IvMem] at m
  norm_num at m
  linarith [m.1]

/-- **pr3l3incub_n02 の上界。** `z` が `f1 √3` の `[zl, zu]` の根なら、三角柱（辺 1・高さ 3）2 個は
辺 `Ŝ(√3, z)` の立方体に入る（回転と並進だけ）。 -/
theorem pr3l3_fits {z : ℝ} (hl : (zl : ℝ) ≤ z) (hu : z ≤ zu) (hf : f1 √3 z = 0) :
    Fits (prism 3 3) cube 2 (Sh √3 z) := by
  have hr := sqrt3_sq'
  have hB := root_mem hl hu
  set x := -(Yh √3 z * z) with hxdef
  set y := Yh √3 z
  set s := Sh √3 z
  have g1 : pr3G1 x y z s √3 = 0 := G1_root _ _
  have g2 : pr3G2 x y z s √3 = 0 := G2_root _ _ hf hr
  have g3 : pr3G3 x y z s √3 = 0 := G3_root _ _ hf hr
  have g4 : pr3G4 x y z s √3 = 0 := G4_root _ _ hf hr
  have P : ∀ {p : List (List ℕ × ℤ)}, coefOk B5 D5 1000000 p ⟨1, 1000000000000⟩ = true →
      0 < polyR [x, y, z, s, √3] (castP p) := fun hok => pos_of_ok hB hok
  have e1 := P Pr3UpperD.E1_ok
  have e3 := P Pr3UpperD.E3_ok
  have e4 := P Pr3UpperD.E4_ok
  have e5 := P Pr3UpperD.E5_ok
  have e6 := P Pr3UpperD.E6_ok
  have e7 := P Pr3UpperD.E7_ok
  have e8 := P Pr3UpperD.E8_ok
  have e9 := P Pr3UpperD.E9_ok
  have e10 := P Pr3UpperD.E10_ok
  have e11 := P Pr3UpperD.E11_ok
  have e12 := P Pr3UpperD.E12_ok
  have hs : 0 < s := by have := (Sh_mem hl hu).1; linarith
  refine fits_of (x := x) (y := y) (z := z) (s := s) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hs
  · simp only [k21, hxdef]; ring
  · convert e1 using 1; simp only [Pr3UpperD.E1, castP, List.map, polyR, monoR, k01]; push_cast; ring
  · convert e3 using 1; simp only [Pr3UpperD.E3, castP, List.map, polyR, monoR, k00, k01]; push_cast; ring
  · convert e4 using 1; simp only [Pr3UpperD.E4, castP, List.map, polyR, monoR, k02]; push_cast; ring
  · convert e5 using 1; simp only [Pr3UpperD.E5, castP, List.map, polyR, monoR, k11]; push_cast; ring
  · convert e6 using 1; simp only [Pr3UpperD.E6, castP, List.map, polyR, monoR, k10, k11]; push_cast; ring
  · convert e7 using 1; simp only [Pr3UpperD.E7, castP, List.map, polyR, monoR, k10, k11]; push_cast; ring
  · convert e8 using 1; simp only [Pr3UpperD.E8, castP, List.map, polyR, monoR, k12]; push_cast; ring
  · convert e9 using 1; simp only [Pr3UpperD.E9, castP, List.map, polyR, monoR, k20]; push_cast; ring
  · convert e10 using 1; simp only [Pr3UpperD.E10, castP, List.map, polyR, monoR, k22]; push_cast; ring
  · convert e11 using 1; simp only [Pr3UpperD.E11, castP, List.map, polyR, monoR, kN, k11, k12]; push_cast; ring
  · convert e12 using 1; simp only [Pr3UpperD.E12, castP, List.map, polyR, monoR, k00, k01]; push_cast; ring
  · rw [cW0_eq, g2]; ring
  · rw [cW2_eq, g3, g1]; ring
  · rw [cG1_eq _ _ _ _ _ hr, g1, g2, g3, g4]; ring

end

end PackLean.NS5L.Pr3Upper
