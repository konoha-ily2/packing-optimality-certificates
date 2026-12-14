import PackLean.NS5L.Pr3Upper

/-!
# NS5L 段 4：pr3incub_n02 の上界（三角柱 辺 1・高さ 1 を 2 個、辺 `√6/2` の立方体に入る、2026-12-06）

設計 `plan/NS5L_design.md` 25 節。23 節（pr3l3）の作りを、軸のそろった `R* = Rz(−45°)`（Lean の向き。NS5 の
`θ* = 15°` から `π/3` を引いたもの）に移した。成分は `√2/2` だけなので、根の箱も `coefOk` も要らない。

* 駒 1：`p ↦ A p + T`、`A = Rz(−45°)`、`T = (−√6/12, √6/12, 0)`（x の最小の頂点 `L1` が壁 `−s/2`、
  y の最大の頂点 `L1` が壁 `s/2` に乗る角）。
* 駒 2：`p ↦ A·Rz(60°) p − T`（三角柱は `p ↦ −Rz(60°) p` で自分に移るので、駒 1 の点対称の像）。
* 容器：`(Ap + T)₀ = (√2/2)(p₀ + p₁ − √3/6)`・`(Ap + T)₁ = (√2/2)(p₁ − p₀ + √3/6)`。三角柱の上で
  `p₀ + p₁ ∈ [−√3/3, √3/6 + 1/2]`・`p₁ − p₀ ∈ [−√3/6 − 1/2, √3/3]`（23 節の `supp0`〜`supp2`）、
  `√3/6 + 1/2 ≤ 2√3/3` なので `|·| ≤ (√2/2)(√3/2) = √6/4`。z は `|p₂| ≤ 1/2 ≤ √6/4`。
* 分ける平面：法線 `n = A (1, 0, 0) = (√2/2, −√2/2, 0)`。`n·(Ap + T) = p₀ − √3/6 ≤ 0`（側面 0）。
-/

namespace PackLean.NS5L.Pr3l1Upper

open Real PackLean.Formal
open PackLean.NS5L.Core PackLean.NS5L.Pr3Upper
open PackLean.Formal.PolyLP (M3 mv mv_apply mv_mul mv_one dot_add)
open PackLean.Formal.Polytope (dot)
open scoped Matrix Pointwise

noncomputable section

theorem sqrt2_sq' : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem sqrt6_eq : √6 = √2 * √3 := by
  rw [← Real.sqrt_mul (by norm_num)]; norm_num

/-- 駒 1 の回転 `Rz(−45°)`。 -/
def A45 : M3 := !![√2 / 2, √2 / 2, 0; -(√2 / 2), √2 / 2, 0; 0, 0, 1]

/-- 駒 1 の並進。 -/
def T45 : E3 := WithLp.toLp 2 ![-(√2 * √3 / 12), √2 * √3 / 12, 0]

/-- 分ける平面の法線 `A (1, 0, 0)`。 -/
def n45 : E3 := WithLp.toLp 2 ![√2 / 2, -(√2 / 2), 0]

theorem A45_orth : A45ᵀ * A45 = 1 := by
  have h := sqrt2_sq'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A45, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply] <;> nlinarith

theorem A45_SO : A45 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have h := sqrt2_sq'
  refine Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).2 A45_orth, ?_⟩
  rw [Matrix.det_fin_three]
  simp [A45]
  nlinarith

theorem g1_c0 (p : E3) : (mv A45 p + T45) 0 = √2 / 2 * (p 0 + p 1 - √3 / 6) := by
  simp [A45, T45, mv_apply, Fin.sum_univ_three]; ring

theorem g1_c1 (p : E3) : (mv A45 p + T45) 1 = √2 / 2 * (p 1 - p 0 + √3 / 6) := by
  simp [A45, T45, mv_apply, Fin.sum_univ_three]; ring

theorem g1_c2 (p : E3) : (mv A45 p + T45) 2 = p 2 := by
  simp [A45, T45, mv_apply, Fin.sum_univ_three]

/-- `|(√2/2)·X| ≤ √6/4` を `|X| ≤ √3/2` から。 -/
theorem half_sqrt2_mul_le {X : ℝ} (h : |X| ≤ √3 / 2) : |√2 / 2 * X| ≤ √6 / 2 / 2 := by
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < √2 / 2), sqrt6_eq]
  have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ √2 / 2)
  linarith

/-- **容器。** 駒 1 の点の座標はどれも `|·| ≤ √6/4`。 -/
theorem g1_bound {p : E3} (hp : p ∈ prism 3 1) (i : Fin 3) :
    |(mv A45 p + T45) i| ≤ √6 / 2 / 2 := by
  have hr := sqrt3_sq'
  have hr0 : (0 : ℝ) < √3 := by positivity
  have h1r : (1 : ℝ) ≤ √3 := by nlinarith
  obtain ⟨h0, h1, h2, hz⟩ := prism3_faces hp
  fin_cases i
  · change |(mv A45 p + T45) 0| ≤ √6 / 2 / 2
    rw [g1_c0]
    apply half_sqrt2_mul_le
    have a := supp0 hr0 (v0 := 1) (v1 := 1) (by norm_num) (by linarith) h0 h1
    have b := supp1 hr0 (v0 := -1) (v1 := -1) (by linarith) (by linarith) h1 h2
    rw [abs_le]; constructor <;> nlinarith
  · change |(mv A45 p + T45) 1| ≤ √6 / 2 / 2
    rw [g1_c1]
    apply half_sqrt2_mul_le
    have a := supp1 hr0 (v0 := -1) (v1 := 1) (by linarith) (by linarith) h1 h2
    have b := supp2 hr0 (v0 := 1) (v1 := -1) (by norm_num) (by linarith) h0 h2
    rw [abs_le]; constructor <;> nlinarith
  · change |(mv A45 p + T45) 2| ≤ √6 / 2 / 2
    rw [g1_c2]
    have h6 : (2 : ℝ) ≤ √6 := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith

theorem g1_plane {p : E3} (hp : p ∈ prism 3 1) : dot n45 (mv A45 p + T45) ≤ 0 := by
  have h := sqrt2_sq'
  obtain ⟨h0, -, -, -⟩ := prism3_faces hp
  have e : dot n45 (mv A45 p + T45) = p 0 - √3 / 6 * (√2 ^ 2 / 2) := by
    simp [dot, n45, A45, T45, mv_apply, Fin.sum_univ_three]; ring_nf; rw [h]; ring
  rw [e, h]
  linarith

theorem n45_ne : n45 ≠ 0 := by
  intro h
  have := congrArg (fun v : E3 => v 0) h
  simp [n45] at this

/-- **pr3incub_n02 の上界。** 三角柱（辺 1・高さ 1）2 個は辺 `√6/2` の立方体に入る（回転と並進だけ）。 -/
theorem pr3l1_fits : Fits (prism 3 1) cube 2 (√6 / 2) := by
  have hs : (0 : ℝ) < √6 / 2 := by positivity
  have hA2 : A45 * Rz ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := mul_mem A45_SO Rz_SO
  let g1 : Motion := UpperG.place A45 (UpperG.orth_of_SO A45_SO) T45
  let g2 : Motion := UpperG.place (A45 * Rz) (UpperG.orth_of_SO hA2) (-T45)
  have hg1 : ∀ p, g1 p = mv A45 p + T45 := fun p => UpperG.place_apply _ _ _ _
  have hg2 : ∀ p, g2 p = -(mv A45 (-mv Rz p) + T45) := fun p => by
    rw [UpperG.place_apply, mv_mul, mv_neg', neg_add, neg_neg]
  refine ⟨![g1, g2], fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact UpperG.place_proper A45_SO _
    · exact UpperG.place_proper hA2 _
  · fin_cases i
    · rintro _ ⟨p, hp, rfl⟩
      apply mem_smul_cube hs
      intro j
      change |(g1 p) j| ≤ √6 / 2 / 2
      rw [hg1]
      exact g1_bound hp j
    · rintro _ ⟨p, hp, rfl⟩
      apply mem_smul_cube hs
      intro j
      change |(g2 p) j| ≤ √6 / 2 / 2
      rw [hg2, PiLp.neg_apply, abs_neg]
      exact g1_bound (neg_Rz_mem hp) j
  · have hlo : ∀ q ∈ g1 '' prism 3 1, dot n45 q ≤ 0 := by
      rintro _ ⟨p, hp, rfl⟩
      rw [hg1]
      exact g1_plane hp
    have hhi : ∀ q ∈ g2 '' prism 3 1, 0 ≤ dot n45 q := by
      rintro _ ⟨p, hp, rfl⟩
      rw [hg2, UpperG.dot_neg_right]
      have := g1_plane (neg_Rz_mem hp)
      linarith
    have hd := UpperG.disjoint_of_plane n45_ne _ _ hlo hhi
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hd
    · exact hd.symm
    · exact absurd rfl hij

end

end PackLean.NS5L.Pr3l1Upper
