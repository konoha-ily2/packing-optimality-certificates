import PackLean.NS5L.TreeSound
import PackLean.Formal.Orbit
import PackLean.Formal.UpperG

/-!
# NS5L 段 1：立方体の回転で割る（最大のトレースの代表）と、箱の木から面 0 へ（2026-12-02）

設計 `plan/NS5L_design.md` 2 節 6・11 節。`Formal/Orbit` と同じ論法（コンパクトな軌道の上でトレースの最大）を、
立方体の回転だけの集合 `Gc`（`Pᵀ P = 1`・`det P = 1`・行ごとに `Σⱼ |P i j| ≤ 1`）で書き直したもの。
駒の側の対称（`Formal/Orbit` の `Kset`）は使わない。

1. `transfer`：回転の置き方 `g` が入れば、`P ∈ Gc` について `x ↦ P (g x)` も回転の置き方で入り、
   `g⁻¹ 0` は同じ、行列は `P · rotMat g`。
2. `exists_max_trace_Gc`：`{P R | P ∈ Gc}` の上でトレースの最大がある。
3. 最大の代表 `Q` は `tr(P Q) ≤ tr Q`（`P ∈ Gc`）。`P = diag(1,−1,−1)` などで `Charts.chart0_pt` の仮定
   が出るので、`Q` はチャート 0 の点 `u ∈ [-den, den]³` を持つ。
4. `side0_of_tree`：箱の木の検査が受理されれば、回転の置き方で面 0 が中心を内側に置く
   （葉 `D` は最大と矛盾、葉 `F` は `leafF_sound`）。
-/

namespace PackLean.NS5L

open Real PackLean.Formal Finset
open PackLean.NS5L.Core
open PackLean.Formal.PolyLP (M3 mv mv_apply mv_mul)
open scoped Matrix Pointwise

noncomputable section

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-! ## 1. 立方体の回転の集合 -/

/-- 立方体の回転：直交・行列式 1・行ごとに `Σⱼ |P i j| ≤ 1`（立方体を自分に移す）。 -/
def Gc : Set M3 := {P | Pᵀ * P = 1 ∧ P.det = 1 ∧ ∀ i, ∑ j, |P i j| ≤ 1}

theorem one_mem_Gc : (1 : M3) ∈ Gc := by
  refine ⟨by simp, by simp, fun i => ?_⟩
  fin_cases i <;> simp [Fin.sum_univ_three, Matrix.one_apply]

theorem mul_mem_Gc {P Q : M3} (hP : P ∈ Gc) (hQ : Q ∈ Gc) : P * Q ∈ Gc := by
  refine ⟨?_, ?_, fun i => ?_⟩
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ, hP.1, Matrix.one_mul, hQ.1]
  · rw [Matrix.det_mul, hP.2.1, hQ.2.1, one_mul]
  · calc ∑ j, |(P * Q) i j| ≤ ∑ j, ∑ k, |P i k| * |Q k j| := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Matrix.mul_apply]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          simp [abs_mul]
      _ = ∑ k, |P i k| * ∑ j, |Q k j| := by
          rw [Finset.sum_comm]; simp [Finset.mul_sum]
      _ ≤ ∑ k, |P i k| * 1 :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hQ.2.2 k) (abs_nonneg _)
      _ ≤ 1 := by simpa using hP.2.2 i

theorem isClosed_Gc : IsClosed Gc := by
  have h3 : IsClosed {P : M3 | ∀ i, ∑ j, |P i j| ≤ 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le
      (continuous_finsetSum _ fun j _ => (Orbit.continuous_entry i j).abs) continuous_const
  exact Orbit.isClosed_orth.inter ((isClosed_eq continuous_id.matrix_det continuous_const).inter h3)

theorem isCompact_Gc : IsCompact Gc :=
  Orbit.isCompact_Box.of_isClosed_subset isClosed_Gc fun _ hP => Orbit.orth_mem_Box hP.1

/-- トレースの最大。 -/
theorem exists_max_trace_Gc (R : M3) :
    ∃ P0 ∈ Gc, ∀ P ∈ Gc, (P * R).trace ≤ (P0 * R).trace := by
  obtain ⟨P0, hP0, hmax⟩ := isCompact_Gc.exists_isMaxOn ⟨1, one_mem_Gc⟩
    ((continuous_id.matrix_mul continuous_const).matrix_trace).continuousOn
  exact ⟨P0, hP0, fun P hP => hmax hP⟩

/-- 9 個の整数の検査 `symOk` が受理されれば `symM P ∈ Gc`。 -/
theorem symOk_sound {P : List ℤ} (h : symOk P = true) : symM P ∈ Gc := by
  simp only [symOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨o00, o01⟩, o02⟩, o10⟩, o11⟩, o12⟩, o20⟩, o21⟩, o22⟩, hdet⟩, r0⟩, r1⟩, r2⟩ := h
  have c00 := congrArg (Int.cast : ℤ → ℝ) o00
  have c01 := congrArg (Int.cast : ℤ → ℝ) o01
  have c02 := congrArg (Int.cast : ℤ → ℝ) o02
  have c10 := congrArg (Int.cast : ℤ → ℝ) o10
  have c11 := congrArg (Int.cast : ℤ → ℝ) o11
  have c12 := congrArg (Int.cast : ℤ → ℝ) o12
  have c20 := congrArg (Int.cast : ℤ → ℝ) o20
  have c21 := congrArg (Int.cast : ℤ → ℝ) o21
  have c22 := congrArg (Int.cast : ℤ → ℝ) o22
  have cd := congrArg (Int.cast : ℤ → ℝ) hdet
  have s0 := (Nat.cast_le (α := ℝ)).2 r0
  have s1 := (Nat.cast_le (α := ℝ)).2 r1
  have s2 := (Nat.cast_le (α := ℝ)).2 r2
  push_cast at c00 c01 c02 c10 c11 c12 c20 c21 c22 cd s0 s1 s2
  have key : ∀ x : ℤ, ((x.natAbs : ℕ) : ℝ) = |(x : ℝ)| := fun x => by
    rw [Nat.cast_natAbs, Int.cast_abs]
  simp only [key] at s0 s1 s2
  simp only [List.getD_eq_getElem?_getD] at c00 c01 c02 c10 c11 c12 c20 c21 c22 cd s0 s1 s2
  refine ⟨?_, ?_, fun i => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, symM] <;>
      first
        | linear_combination c00 | linear_combination c01 | linear_combination c02
        | linear_combination c10 | linear_combination c11 | linear_combination c12
        | linear_combination c20 | linear_combination c21 | linear_combination c22
  · rw [Matrix.det_fin_three]
    simp [symM]
    linear_combination cd
  · fin_cases i <;> simp [Fin.sum_univ_three, symM] <;> linarith

/-! ## 2. 置き方を立方体の回転で移す -/

theorem mv_smul' (A : M3) (c : ℝ) (x : E3) : mv A (c • x) = c • mv A x := by
  ext i
  simp only [mv_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem mv_zero' (A : M3) : mv A 0 = 0 := by
  ext i; simp [mv_apply]

theorem mv_add' (A : M3) (x y : E3) : mv A (x + y) = mv A x + mv A y := by
  ext i; simp [mv_apply, mul_add, Finset.sum_add_distrib]

/-- 行列は `mv` で定まる。 -/
theorem mat_eq_of_mv {A B : M3} (h : ∀ x, mv A x = mv B x) : A = B := by
  ext i j
  have := congrArg (fun v : E3 => v i) (h (EuclideanSpace.single j 1))
  simpa [mv_apply, PiLp.single_apply] using this

/-- `Gc` の行列は辺 `s` の容器を自分に移す。 -/
theorem Gc_cube {P : M3} (hP : P ∈ Gc) {s : ℝ} {y : E3} (hy : y ∈ s • cube) : mv P y ∈ s • cube := by
  obtain ⟨c, hc, rfl⟩ := hy
  refine ⟨mv P c, ?_, (mv_smul' P s c).symm⟩
  rw [cube_eq] at hc ⊢
  intro i
  rw [mv_apply]
  calc |∑ j, P i j * c j| ≤ ∑ j, |P i j| * |c j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (by simp [abs_mul]))
    _ ≤ ∑ j, |P i j| * (1 / 2) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc j) (abs_nonneg _)
    _ = (∑ j, |P i j|) * (1 / 2) := by rw [Finset.sum_mul]
    _ ≤ 1 * (1 / 2) := mul_le_mul_of_nonneg_right (hP.2.2 i) (by norm_num)
    _ = 1 / 2 := by ring

/-- **置き方を移す。** -/
theorem transfer {K : Set E3} {s : ℝ} {g : Motion} (hg : IsProper g) (hin : g '' K ⊆ s • cube)
    {P : M3} (hP : P ∈ Gc) :
    ∃ g' : Motion, IsProper g' ∧ g' '' K ⊆ s • cube ∧ g'.symm 0 = g.symm 0 ∧
      rotMat g' = P * rotMat g := by
  have hPSO : P ∈ SO3 :=
    Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).2 hP.1, hP.2.1⟩
  have hA : P * rotMat g ∈ SO3 := mul_mem hPSO (PolyLP.rotMat_mem_SO hg)
  have hx : ∀ x, UpperG.place (P * rotMat g) (UpperG.orth_of_SO hA) (mv P (g 0)) x = mv P (g x) :=
    fun x => by rw [UpperG.place_apply, PolyLP.motion_eq_mv g x, mv_add', mv_mul]
  refine ⟨UpperG.place (P * rotMat g) (UpperG.orth_of_SO hA) (mv P (g 0)),
    UpperG.place_proper hA _, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [hx]
    exact Gc_cube hP (hin ⟨y, hy, rfl⟩)
  · rw [AffineIsometryEquiv.symm_apply_eq, hx, AffineIsometryEquiv.apply_symm_apply, mv_zero']
  · apply mat_eq_of_mv
    intro x
    have h1 := PolyLP.motion_eq_mv (UpperG.place (P * rotMat g) (UpperG.orth_of_SO hA) (mv P (g 0))) x
    rw [UpperG.place_apply, UpperG.place_apply, mv_zero', zero_add] at h1
    exact (add_right_cancel h1).symm

/-! ## 3. 箱の木から面 0 へ -/

theorem trace_symM_diag (a b c : ℤ) (Q : M3) :
    (symM [a, 0, 0, 0, b, 0, 0, 0, c] * Q).trace = a * Q 0 0 + b * Q 1 1 + c * Q 2 2 := by
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three, symM]

/-- **箱の木から面 0 へ。** 検査が受理され、点が駒の中、立方体の回転が `Gc` に入れば、回転の置き方で
面 0 が中心を内側に置く。 -/
theorem side0_of_tree {m : ℕ} {L s : ℝ} (hs : 0 ≤ s) (cfg : Cfg) (toks : List Tok)
    (hrun : runOk cfg toks = true) (hden : 0 < cfg.den) (hD : 0 < cfg.D)
    (hc : (cfg.D : ℝ) * s / 2 ≤ cfg.c) (hh : (cfg.h : ℝ) ≤ cfg.D * inr m)
    (hpts : ∀ k, ∃ x ∈ prism m L, ∀ j, (cfg.D : ℝ) * x j = ptOf cfg.pts k j)
    (hsyms : ∀ k, symM (cfg.syms.getD k idL) ∈ Gc) :
    ∀ g : Motion, IsProper g → g '' prism m L ⊆ s • cube → g.symm 0 0 < inr m := by
  intro g hg hin
  by_contra hcon
  have hcon := not_lt.1 hcon
  obtain ⟨P0, hP0, hmax⟩ := exists_max_trace_Gc (rotMat g)
  obtain ⟨g1, hg1, hin1, hsy, hrot⟩ := transfer hg hin hP0
  have hQmax : ∀ P ∈ Gc, (P * rotMat g1).trace ≤ (rotMat g1).trace := fun P hP => by
    rw [hrot, ← Matrix.mul_assoc]
    exact hmax _ (mul_mem_Gc hP hP0)
  have H := Charts.rels_of_SO (PolyLP.rotMat_mem_SO hg1)
  have t1 := hQmax _ (symOk_sound (P := [1, 0, 0, 0, -1, 0, 0, 0, -1]) (by decide))
  have t2 := hQmax _ (symOk_sound (P := [-1, 0, 0, 0, 1, 0, 0, 0, -1]) (by decide))
  have t3 := hQmax _ (symOk_sound (P := [-1, 0, 0, 0, -1, 0, 0, 0, 1]) (by decide))
  rw [trace_symM_diag] at t1 t2 t3
  have tr : (rotMat g1).trace = rotMat g1 0 0 + rotMat g1 1 1 + rotMat g1 2 2 := by
    simp [Matrix.trace, Fin.sum_univ_three]
  rw [tr] at t1 t2 t3
  push_cast at t1 t2 t3
  have hden' : (0 : ℝ) < cfg.den := by exact_mod_cast hden
  obtain ⟨u, hu⟩ := Charts.chart0_pt H hden' ⟨by linarith, by linarith, by linarith⟩
  have huB : InB (root cfg.den) u := by
    have hb := hu.1
    simp only [root, InB]
    push_cast
    exact ⟨hb 0, hb 1, hb 2⟩
  obtain ⟨b, ⟨t, ht⟩, hub⟩ := run_sound cfg toks hrun u huB
  cases t with
  | S a => simp [leafOk] at ht
  | D k =>
    have h1 := leafD_sound cfg hu hub ht
    have h2 := hQmax _ (hsyms k)
    linarith
  | F e ix =>
    have h1 := leafF_sound hs cfg hD hc hh hpts g1 hin1 hu hub ht
    rw [hsy] at h1
    linarith

end

end PackLean.NS5L
