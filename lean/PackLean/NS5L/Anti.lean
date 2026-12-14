import PackLean.NS5L.TreeGen
import PackLean.NS5L.TypeM

/-!
# NS5L 段 3：反角柱の下界の部品（重ねの型、`s* = 2h`、2026-12-04）

設計 `plan/NS5L_design.md` 16 節。型 M の角柱（`Centre`・`Orbit`・`Mirror`・`TypeM`）と同じ組み立てを
反角柱 `antiprism m`（`Spec.lean`）で。

1. `apF m k y`：三角形 `k` の面の値（`k : ℕ`、周期 `2m`）。`mem_antiprism_iff`：`Fin (2m)` の面を `ℕ` の面へ。
2. 面の軌道：`arot (πj/m) ((−1)^j)`（z 軸のまわりの回転、`j` が奇数なら上下の折り返しつき、行列式は ±1）は
   反角柱を自分に移し、面 `k` を面 `k + j` へ（`apF_arot`）。`apF_of_face0`：面 0 の仮定から全部の三角形へ。
3. 鏡映：`flipY`（`Mirror.lean`）は反角柱を自分に移し、面 0 の値を変えない（`ap_face0_of_proper`）。
4. 枠の回転：`apQ m`（y 軸のまわり、`e₀` を面 0 の単位法線へ）。`apK m = {p | Q p ∈ antiprism m}` の面 0 は
   `p₀ < apD m`（`apD = h(R+ρ)/√3`）。`ap_face0_of_frame`：`apK` の「回転の置き方で `(g⁻¹0)₀ < apD`」から反角柱の面 0 へ。
   面の法線の長さ：`anti_norm`（`h² + (R−ρ)² = 3/4`）。
5. ふた：`cap_face_disc`（駒が高さ `±L/2` に半径 `ρ` の円板を含めば、`Centre.cap_face` と同じ結論）と
   `antiprism_disc`（反角柱は上下の面に内接円の円板を含む）。
6. 組み立て：`antiprism_not_fitsRefl_of_tree`（`TreeGen.side0_of_tree_gen` を `apK` に）。
-/

namespace PackLean.NS5L

open Real PackLean.Formal Finset
open PackLean.NS5L.Core
open PackLean.Formal.PolyLP (M3 mv mv_apply mv_mul mv_one)
open scoped Matrix Pointwise

noncomputable section

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-! ## 1. 面の値 -/

/-- 三角形 `k` の面の値（`k : ℕ`）。`Spec.antiprism` の `Fin (2m)` の面と同じ式。 -/
def apF (m k : ℕ) (y : E3) : ℝ :=
  antiH m * (cos (π * k / m) * y 0 + sin (π * k / m) * y 1) + (-1) ^ (k + 1) * (circR m - inr m) * y 2

/-- 三角形の面の右辺 `h (R + ρ) / 2`。 -/
def apB (m : ℕ) : ℝ := antiH m * (circR m + inr m) / 2

theorem apF_add_period {m : ℕ} (hm : 0 < m) (k q : ℕ) (y : E3) :
    apF m (k + 2 * m * q) y = apF m k y := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hang : π * ((k + 2 * m * q : ℕ) : ℝ) / m = π * k / m + q * (2 * π) := by
    push_cast; field_simp
  have hsg : ((-1 : ℝ)) ^ (k + 2 * m * q + 1) = (-1) ^ (k + 1) := by
    rw [show k + 2 * m * q + 1 = (k + 1) + 2 * (m * q) by ring, pow_add, pow_mul]; simp
  unfold apF
  rw [hang, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi, hsg]

theorem mem_antiprism_iff {m : ℕ} (hm : 0 < m) (y : E3) :
    y ∈ antiprism m ↔ |y 2| ≤ antiH m / 2 ∧ ∀ k : ℕ, apF m k y ≤ apB m := by
  constructor
  · rintro ⟨h2, hj⟩
    refine ⟨h2, fun k => ?_⟩
    have h2m : 0 < 2 * m := by omega
    have hk := hj ⟨k % (2 * m), Nat.mod_lt _ h2m⟩
    have e := apF_add_period hm (k % (2 * m)) (k / (2 * m)) y
    rw [Nat.mod_add_div] at e
    rw [e]
    exact hk
  · rintro ⟨h2, hk⟩
    exact ⟨h2, fun j => hk j⟩

/-! ## 2. 面の軌道 -/

/-- z 軸のまわりの角 `α` の回転に、z の成分の `ε` 倍を合わせた行列。 -/
def arot (α ε : ℝ) : M3 := !![cos α, -sin α, 0; sin α, cos α, 0; 0, 0, ε]

theorem arot_orth (α ε : ℝ) (hε : ε ^ 2 = 1) : (arot α ε)ᵀ * arot α ε = 1 := by
  have h := sin_sq_add_cos_sq α
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [arot, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first | ring1 | linear_combination h | linear_combination hε

theorem mv_arot (α ε : ℝ) (p : E3) :
    (mv (arot α ε) p) 0 = cos α * p 0 - sin α * p 1 ∧
      (mv (arot α ε) p) 1 = sin α * p 0 + cos α * p 1 ∧ (mv (arot α ε) p) 2 = ε * p 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [arot, Fin.sum_univ_three] <;> ring

theorem neg_one_pow_sq (j : ℕ) : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
  rw [← pow_mul]; exact Even.neg_one_pow ⟨j, by ring⟩

/-- 回した点の面 `k + j` の値は、元の点の面 `k` の値。 -/
theorem apF_arot (m k j : ℕ) (p : E3) :
    apF m (k + j) (mv (arot (π * j / m) ((-1) ^ j)) p) = apF m k p := by
  obtain ⟨e0, e1, e2⟩ := mv_arot (π * j / m) ((-1) ^ j) p
  have hang : π * ((k + j : ℕ) : ℝ) / m = π * k / m + π * j / m := by push_cast; ring
  have hsg : ((-1 : ℝ)) ^ (k + j + 1) * (-1) ^ j = (-1) ^ (k + 1) := by
    rw [← pow_add, show k + j + 1 + j = (k + 1) + 2 * j by ring, pow_add, pow_mul]; simp
  unfold apF
  rw [e0, e1, e2, hang, cos_add, sin_add]
  linear_combination (antiH m * (cos (π * k / m) * p 0 + sin (π * k / m) * p 1)) *
    (sin_sq_add_cos_sq (π * j / m)) + ((circR m - inr m) * p 2) * hsg

theorem arot_mem {m : ℕ} (hm : 0 < m) (j : ℕ) {p : E3} (hp : p ∈ antiprism m) :
    mv (arot (π * j / m) ((-1) ^ j)) p ∈ antiprism m := by
  rw [mem_antiprism_iff hm] at hp ⊢
  obtain ⟨h2, hk⟩ := hp
  obtain ⟨_, _, e2⟩ := mv_arot (π * j / m) ((-1) ^ j) p
  refine ⟨?_, fun n => ?_⟩
  · rw [e2, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact h2
  · have hle : j ≤ n + 2 * m * j := by nlinarith
    have h := apF_arot m (n + 2 * m * j - j) j p
    rw [Nat.sub_add_cancel hle, apF_add_period hm] at h
    rw [h]
    exact hk _

/-- **面の軌道。** 入るどの置き方でも面 0 が中心を内側に置けば、全部の三角形が中心を内側に置く。 -/
theorem apF_of_face0 {m : ℕ} (hm : 0 < m) {s : ℝ}
    (h0 : ∀ g : Motion, g '' antiprism m ⊆ s • cube → apF m 0 (g.symm 0) < apB m) :
    ∀ g : Motion, g '' antiprism m ⊆ s • cube → ∀ j : ℕ, apF m j (g.symm 0) < apB m := by
  intro g hin j
  have hA : (arot (π * j / m) ((-1) ^ j))ᵀ * arot (π * j / m) ((-1) ^ j) = 1 :=
    arot_orth _ _ (neg_one_pow_sq j)
  let r := UpperG.rotLI (arot (π * j / m) ((-1) ^ j)) hA
  let g' : Motion := r.toAffineIsometryEquiv.trans g
  have hin' : g' '' antiprism m ⊆ s • cube := by
    rintro _ ⟨y, hy, rfl⟩
    exact hin ⟨r y, arot_mem hm j hy, rfl⟩
  have hsymm : g'.symm 0 = r.symm (g.symm 0) := by
    rw [AffineIsometryEquiv.symm_apply_eq]
    change (0 : E3) = g (r (r.symm (g.symm 0)))
    rw [LinearIsometryEquiv.apply_symm_apply, AffineIsometryEquiv.apply_symm_apply]
  have h := h0 g' hin'
  rw [hsymm] at h
  have e : apF m j (g.symm 0) = apF m 0 (r.symm (g.symm 0)) := by
    have := apF_arot m 0 j (r.symm (g.symm 0))
    rw [zero_add] at this
    rw [← this]
    congr 1
    exact (r.apply_symm_apply (g.symm 0)).symm
  rw [e]
  exact h

/-! ## 3. 鏡映 -/

theorem flip_mem_antiprism {m : ℕ} (hm : 0 < m) {y : E3} (hy : y ∈ antiprism m) :
    flipLI y ∈ antiprism m := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [mem_antiprism_iff hm] at hy ⊢
  obtain ⟨h2, hk⟩ := hy
  rw [flipLI_apply]
  have e0 : (mv flipY y) 0 = y 0 := by simp [flipY, Fin.sum_univ_three]
  have e1 : (mv flipY y) 1 = -y 1 := by simp [flipY, Fin.sum_univ_three]
  have e2 : (mv flipY y) 2 = y 2 := by simp [flipY, Fin.sum_univ_three]
  refine ⟨by rw [e2]; exact h2, fun n => ?_⟩
  have hle : n ≤ 2 * m * n := by nlinarith
  have hsum : 2 * m * n - n + n = 2 * m * n := Nat.sub_add_cancel hle
  have hang : π * ((2 * m * n - n : ℕ) : ℝ) / m = -(π * n / m) + n * (2 * π) := by
    rw [Nat.cast_sub hle]; push_cast; field_simp; ring
  have hXY : ((-1 : ℝ)) ^ (2 * m * n - n) * (-1) ^ n = 1 := by
    rw [← pow_add, hsum]; exact Even.neg_one_pow ⟨m * n, by ring⟩
  have hX : ((-1 : ℝ)) ^ (2 * m * n - n) = (-1) ^ n := by
    linear_combination (-((-1 : ℝ) ^ (2 * m * n - n))) * neg_one_pow_sq n + (-1 : ℝ) ^ n * hXY
  have hsg : ((-1 : ℝ)) ^ (2 * m * n - n + 1) = (-1) ^ (n + 1) := by
    rw [pow_succ, hX, pow_succ]
  have e : apF m n (mv flipY y) = apF m (2 * m * n - n) y := by
    unfold apF
    rw [e0, e1, e2, hang, hsg, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi, cos_neg, sin_neg]
    ring
  rw [e]
  exact hk _

theorem apF0_flip_symm (m : ℕ) (y : E3) : apF m 0 (flipLI.symm y) = apF m 0 y := by
  rw [flipLI_symm_apply]
  simp [apF, flipY, Fin.sum_univ_three, Matrix.transpose_apply]

/-- **鏡映込みから回転へ。** -/
theorem ap_face0_of_proper {m : ℕ} (hm : 0 < m) {s : ℝ}
    (h0 : ∀ g : Motion, IsProper g → g '' antiprism m ⊆ s • cube → apF m 0 (g.symm 0) < apB m) :
    ∀ g : Motion, g '' antiprism m ⊆ s • cube → apF m 0 (g.symm 0) < apB m := by
  intro g hin
  rcases det_motion g with hd | hd
  · exact h0 g hd hin
  · let g' : Motion := flipLI.toAffineIsometryEquiv.trans g
    have hp : IsProper g' := by
      have hlin : (g'.linearIsometryEquiv.toLinearEquiv : E3 →ₗ[ℝ] E3)
          = (g.linearIsometryEquiv.toLinearEquiv : E3 →ₗ[ℝ] E3) ∘ₗ
            (flipLI.toLinearEquiv : E3 →ₗ[ℝ] E3) := by
        refine LinearMap.ext fun x => ?_
        rfl
      rw [IsProper, hlin, LinearMap.det_comp, hd, det_flipLI]
      norm_num
    have hin' : g' '' antiprism m ⊆ s • cube := by
      rintro _ ⟨y, hy, rfl⟩
      exact hin ⟨flipLI y, flip_mem_antiprism hm hy, rfl⟩
    have hsymm : g'.symm 0 = flipLI.symm (g.symm 0) := by
      rw [AffineIsometryEquiv.symm_apply_eq]
      change (0 : E3) = g (flipLI (flipLI.symm (g.symm 0)))
      rw [LinearIsometryEquiv.apply_symm_apply, AffineIsometryEquiv.apply_symm_apply]
    have h := h0 g' hp hin'
    rw [hsymm, apF0_flip_symm] at h
    exact h

/-! ## 4. 枠の回転 -/

theorem circR_sin {m : ℕ} (hm : 3 ≤ m) : circR m * sin (π / m) = 1 / 2 := by
  have hs := (sin_pi_div_pos hm).ne'
  rw [circR]; field_simp

theorem circR_nonneg {m : ℕ} (hm : 3 ≤ m) : 0 ≤ circR m := by
  have := sin_pi_div_pos hm; rw [circR]; positivity

theorem antiH_arg {m : ℕ} (hm : 3 ≤ m) : 1 / 2 ≤ 1 - 2 * circR m ^ 2 * (1 - cos (π / m)) := by
  have hRs := circR_sin hm
  have hc := cos_pi_div_pos hm
  have hc1 := cos_le_one (π / m)
  have hsc := sin_sq_add_cos_sq (π / m)
  have hR2 : circR m ^ 2 * (1 - cos (π / m)) * (1 + cos (π / m)) = 1 / 4 := by
    linear_combination (circR m * sin (π / m) + 1 / 2) * hRs - circR m ^ 2 * hsc
  have hn : 0 ≤ circR m ^ 2 * (1 - cos (π / m)) := mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith [mul_nonneg hn hc.le]

theorem antiH_sq {m : ℕ} (hm : 3 ≤ m) : antiH m ^ 2 = 1 - 2 * circR m ^ 2 * (1 - cos (π / m)) :=
  Real.sq_sqrt (by linarith [antiH_arg hm])

theorem antiH_pos {m : ℕ} (hm : 3 ≤ m) : 0 < antiH m :=
  Real.sqrt_pos.2 (by linarith [antiH_arg hm])

theorem inr_le_circR {m : ℕ} (hm : 3 ≤ m) : inr m ≤ circR m := by
  rw [← circR_mul_cos hm]
  have := circR_nonneg hm
  nlinarith [cos_le_one (π / m)]

/-- 三角形の面の法線 `(h, 0, −(R−ρ))` の長さの 2 乗は `3/4`。 -/
theorem anti_norm {m : ℕ} (hm : 3 ≤ m) : antiH m ^ 2 + (circR m - inr m) ^ 2 = 3 / 4 := by
  rw [antiH_sq hm, ← circR_mul_cos hm]
  have hRs := circR_sin hm
  have hsc := sin_sq_add_cos_sq (π / m)
  linear_combination (-(circR m * sin (π / m) + 1 / 2)) * hRs + circR m ^ 2 * hsc

/-- 枠の回転の成分 `a = 2h/√3`・`b = 2(R−ρ)/√3`。 -/
def apA (m : ℕ) : ℝ := 2 * antiH m / √3
def apBb (m : ℕ) : ℝ := 2 * (circR m - inr m) / √3

/-- 枠の回転（y 軸のまわり、`e₀ ↦ (a, 0, −b)`）。 -/
def apQ (m : ℕ) : M3 := !![apA m, 0, apBb m; 0, 1, 0; -apBb m, 0, apA m]

/-- 面 0 を x 軸に向けた反角柱 `{p | Q p ∈ antiprism m}`。 -/
def apK (m : ℕ) : Set E3 := {p | mv (apQ m) p ∈ antiprism m}

/-- `apK` の面 0 の高さ `h (R + ρ) / √3`。 -/
def apD (m : ℕ) : ℝ := 2 * apB m / √3

theorem apAB_sq {m : ℕ} (hm : 3 ≤ m) : apA m ^ 2 + apBb m ^ 2 = 1 := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have h33 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have := anti_norm hm
  rw [apA, apBb, div_pow, div_pow, h33]
  linear_combination (4 / 3 : ℝ) * this

theorem apQ_orth {m : ℕ} (hm : 3 ≤ m) : (apQ m)ᵀ * apQ m = 1 := by
  have h := apAB_sq hm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [apQ, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first | ring1 | linear_combination h

theorem apQ_orth' {m : ℕ} (hm : 3 ≤ m) : apQ m * (apQ m)ᵀ = 1 := by
  have h := apAB_sq hm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [apQ, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first | ring1 | linear_combination h

theorem apQ_SO {m : ℕ} (hm : 3 ≤ m) : apQ m ∈ SO3 := by
  have h := apAB_sq hm
  refine Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).2 (apQ_orth hm), ?_⟩
  rw [Matrix.det_fin_three]
  simp [apQ]
  linear_combination h

/-- **枠の回転。** `apK` の回転の置き方で `(g⁻¹ 0)₀ < apD` なら、反角柱の回転の置き方で面 0 が中心を内側に置く。 -/
theorem ap_face0_of_frame {m : ℕ} (hm : 3 ≤ m) {s : ℝ}
    (h0 : ∀ g : Motion, IsProper g → g '' apK m ⊆ s • cube → g.symm 0 0 < apD m) :
    ∀ g : Motion, IsProper g → g '' antiprism m ⊆ s • cube → apF m 0 (g.symm 0) < apB m := by
  intro g hg hin
  have hA : rotMat g * apQ m ∈ SO3 := mul_mem (PolyLP.rotMat_mem_SO hg) (apQ_SO hm)
  let g' : Motion := UpperG.place (rotMat g * apQ m) (UpperG.orth_of_SO hA) (g 0)
  have hx : ∀ x, g' x = g (mv (apQ m) x) := fun x => by
    rw [UpperG.place_apply, PolyLP.motion_eq_mv g (mv (apQ m) x), mv_mul]
  have hin' : g' '' apK m ⊆ s • cube := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hx]
    exact hin ⟨_, hp, rfl⟩
  have hsy : g'.symm 0 = mv (apQ m)ᵀ (g.symm 0) := by
    rw [AffineIsometryEquiv.symm_apply_eq, hx, ← mv_mul, apQ_orth' hm,
      mv_one, AffineIsometryEquiv.apply_symm_apply]
  have h := h0 g' (UpperG.place_proper hA _) hin'
  rw [hsy] at h
  have e : (mv (apQ m)ᵀ (g.symm 0)) 0 = apA m * g.symm 0 0 - apBb m * g.symm 0 2 := by
    simp [apQ, Fin.sum_univ_three, Matrix.transpose_apply]
    ring
  rw [e] at h
  have h3 : (0 : ℝ) < √3 := by positivity
  have h33 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have e2 : apF m 0 (g.symm 0) = √3 / 2 * (apA m * g.symm 0 0 - apBb m * g.symm 0 2) := by
    simp only [apF, apA, apBb, Nat.cast_zero, mul_zero, zero_div, cos_zero, sin_zero, zero_add]
    field_simp
    ring
  have e3 : apB m = √3 / 2 * apD m := by
    rw [apD]; field_simp
  rw [e2, e3]
  exact mul_lt_mul_of_pos_left h (by positivity)

/-! ## 5. ふた -/

/-- **ふたの補題（円板の形）。** 駒が高さ `±L/2` に半径 `ρ` の円板を含めば、`s < 2L`・`L ≤ 17/10·ρ` で
入る置き方 `g` について `τ (g⁻¹ 0)₂ < L/2`（`Centre.cap_face` と同じ論法）。 -/
theorem cap_face_disc {K : Set E3} {ρ L s : ℝ} (hρ0 : 0 ≤ ρ) (hL : 0 < L) (hs0 : 0 ≤ s)
    (hs : s < 2 * L) (hρ : L ≤ 17 / 10 * ρ)
    (hdisc : ∀ a b τ : ℝ, a ^ 2 + b ^ 2 ≤ ρ ^ 2 → (τ = 1 ∨ τ = -1) →
      (WithLp.toLp 2 ![a, b, τ * (L / 2)] : E3) ∈ K)
    (g : Motion) (hin : g '' K ⊆ s • cube) (τ : ℝ) (hτ : τ = 1 ∨ τ = -1) :
    τ * g.symm 0 2 < L / 2 := by
  have hτ2 : τ ^ 2 = 1 := by rcases hτ with h | h <;> rw [h] <;> norm_num
  let σ : Fin 3 → ℝ := fun i => if 0 ≤ τ * rotMat g i 2 then 1 else -1
  let n : Fin 3 → ℝ := fun i => √(rotMat g i 0 ^ 2 + rotMat g i 1 ^ 2)
  let v : Fin 3 → E3 := fun i => WithLp.toLp 2
    ![-(ρ * (σ i * rotMat g i 0) / n i), -(ρ * (σ i * rotMat g i 1) / n i), (-τ) * (L / 2)]
  have hσ : ∀ i, σ i * (τ * rotMat g i 2) = |τ * rotMat g i 2| := fun i => by
    simp only [σ]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h)]; ring
  have hσ2 : ∀ i, σ i ^ 2 = 1 := fun i => by simp only [σ]; split_ifs <;> norm_num
  have hv : ∀ i, v i ∈ K := fun i => by
    refine hdisc _ _ (-τ) ?_ (by rcases hτ with h | h <;> rw [h] <;> norm_num)
    have hn0 : 0 ≤ n i := Real.sqrt_nonneg _
    have hnn : n i ^ 2 = rotMat g i 0 ^ 2 + rotMat g i 1 ^ 2 := Real.sq_sqrt (by positivity)
    rcases eq_or_lt_of_le hn0 with h | h
    · rw [← h]; simp; positivity
    · rw [neg_sq, neg_sq, div_pow, div_pow, ← add_div, div_le_iff₀ (by positivity)]
      refine le_of_eq ?_
      linear_combination (ρ ^ 2 * (rotMat g i 0 ^ 2 + rotMat g i 1 ^ 2)) * hσ2 i - ρ ^ 2 * hnn
  have hb := face_bound hs0 g hin ![0, 0, τ] v hv
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, zero_mul, mul_zero, zero_add] at hb
  have hu : ∀ i, rotMat g i 2 * τ * (∑ j, rotMat g i j * v i j)
      ≤ -(ρ * (|rotMat g i 2 * τ| * √(1 - (rotMat g i 2 * τ) ^ 2)))
        - L / 2 * (rotMat g i 2 * τ) ^ 2 := fun i => by
    have hrow := rotMat_row_sq g i
    have hsq : √(1 - (rotMat g i 2 * τ) ^ 2) = n i := by
      show √(1 - (rotMat g i 2 * τ) ^ 2) = √(rotMat g i 0 ^ 2 + rotMat g i 1 ^ 2)
      congr 1; rw [mul_pow, hτ2]; linarith
    have hnn : n i * n i = rotMat g i 0 ^ 2 + rotMat g i 1 ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    have hdiv : (rotMat g i 0 ^ 2 + rotMat g i 1 ^ 2) / n i = n i := by
      have hn0 : 0 ≤ n i := Real.sqrt_nonneg _
      rcases eq_or_lt_of_le hn0 with h | h
      · rw [← h, div_zero]
      · rw [div_eq_iff h.ne', hnn]
    have hsum : ∑ j, rotMat g i j * v i j
        = -(ρ * σ i * ((rotMat g i 0 ^ 2 + rotMat g i 1 ^ 2) / n i))
          - τ * (L / 2) * rotMat g i 2 := by
      rw [Fin.sum_univ_three]
      change rotMat g i 0 * (-(ρ * (σ i * rotMat g i 0) / n i))
          + rotMat g i 1 * (-(ρ * (σ i * rotMat g i 1) / n i))
          + rotMat g i 2 * ((-τ) * (L / 2)) = _
      ring
    rw [hsum, hdiv, hsq, mul_comm (rotMat g i 2) τ, ← hσ i]
    have : (τ * rotMat g i 2) ^ 2 = rotMat g i 2 ^ 2 := by rw [mul_pow, hτ2, one_mul]
    rw [this]
    refine le_of_eq ?_
    linear_combination (-(L / 2) * rotMat g i 2 ^ 2) * hτ2
  have hcol := rotMat_col_sq g 2
  have hcr := cap_real (s := s) (L := L) (ρ := ρ) (fun i => rotMat g i 2 * τ)
    (fun i => ∑ j, rotMat g i j * v i j)
    (by simp only [mul_pow, hτ2, mul_one]; exact hcol) hL hs hρ hu
  simp only [Fin.sum_univ_three] at hcr
  linarith

/-- 反角柱は上下の面（高さ `±h/2`）に内接円の円板を含む。 -/
theorem antiprism_disc {m : ℕ} (hm : 3 ≤ m) (a b τ : ℝ) (hab : a ^ 2 + b ^ 2 ≤ inr m ^ 2)
    (hτ : τ = 1 ∨ τ = -1) : (WithLp.toLp 2 ![a, b, τ * (antiH m / 2)] : E3) ∈ antiprism m := by
  have hh := (antiH_pos hm).le
  have hρ0 := (inr_pos hm).le
  have hRρ : 0 ≤ circR m - inr m := by linarith [inr_le_circR hm]
  have hτa : |τ| = 1 := by rcases hτ with h | h <;> rw [h] <;> norm_num
  refine ⟨?_, fun j => ?_⟩
  · change |τ * (antiH m / 2)| ≤ antiH m / 2
    rw [abs_mul, hτa, one_mul, abs_of_nonneg (by linarith)]
  · change antiH m * (cos (π * ((j : ℕ) : ℝ) / m) * a + sin (π * ((j : ℕ) : ℝ) / m) * b)
        + (-1) ^ ((j : ℕ) + 1) * (circR m - inr m) * (τ * (antiH m / 2))
        ≤ antiH m * (circR m + inr m) / 2
    set c := cos (π * ((j : ℕ) : ℝ) / m)
    set sn := sin (π * ((j : ℕ) : ℝ) / m)
    have hsc : sn ^ 2 + c ^ 2 = 1 := sin_sq_add_cos_sq _
    have hsq : (c * a + sn * b) ^ 2 ≤ inr m ^ 2 := by nlinarith [sq_nonneg (c * b - sn * a)]
    have hlin : c * a + sn * b ≤ inr m := by nlinarith
    have h1 : antiH m * (c * a + sn * b) ≤ antiH m * inr m := mul_le_mul_of_nonneg_left hlin hh
    have hst : |(-1 : ℝ) ^ ((j : ℕ) + 1) * τ| = 1 := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, hτa, one_mul]
    have h2 : (-1) ^ ((j : ℕ) + 1) * (circR m - inr m) * (τ * (antiH m / 2))
        ≤ (circR m - inr m) * (antiH m / 2) := by
      have e : (-1) ^ ((j : ℕ) + 1) * (circR m - inr m) * (τ * (antiH m / 2))
          = ((-1 : ℝ) ^ ((j : ℕ) + 1) * τ) * ((circR m - inr m) * (antiH m / 2)) := by ring
      rw [e]
      have hp : 0 ≤ (circR m - inr m) * (antiH m / 2) := by positivity
      calc ((-1 : ℝ) ^ ((j : ℕ) + 1) * τ) * ((circR m - inr m) * (antiH m / 2))
          ≤ |(-1 : ℝ) ^ ((j : ℕ) + 1) * τ| * ((circR m - inr m) * (antiH m / 2)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hp
        _ = (circR m - inr m) * (antiH m / 2) := by rw [hst, one_mul]
    linarith

/-! ## 6. 組み立て -/

/-- 反角柱の全部の面で狭義の不等式を満たす点は、反角柱の内部。 -/
theorem mem_interior_antiprism {m : ℕ} {y : E3}
    (hk : ∀ j : Fin (2 * m), apF m j y < apB m) (hz : |y 2| < antiH m / 2) :
    y ∈ interior (antiprism m) := by
  have h1 : IsOpen {y : E3 | ∀ j : Fin (2 * m), apF m j y < apB m} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (by unfold apF; fun_prop) continuous_const
  have h2 : IsOpen {y : E3 | |y 2| < antiH m / 2} := isOpen_lt (by fun_prop) continuous_const
  refine mem_interior.2 ⟨_ ∩ _, ?_, h1.inter h2, ⟨hk, hz⟩⟩
  intro z hz
  exact ⟨hz.2.le, fun j => (hz.1 j).le⟩

/-- 面 0（枠の回転の後の `x₀ < apD`）の仮定から、反角柱 2 個は辺 `s < 2h` の立方体に入らない（鏡映込み）。 -/
theorem antiprism_not_fitsRefl_of_frame {m : ℕ} (hm : 3 ≤ m) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s < 2 * antiH m) (hρ : antiH m ≤ 17 / 10 * inr m)
    (h0 : ∀ g : Motion, IsProper g → g '' apK m ⊆ s • cube → g.symm 0 0 < apD m) :
    ¬ FitsRefl (antiprism m) cube 2 s := by
  have hm0 : 0 < m := by omega
  have hface := apF_of_face0 hm0 (ap_face0_of_proper hm0 (ap_face0_of_frame hm h0))
  have hdisc := antiprism_disc hm
  refine not_fitsWith_two_of_centre fun g _ hin => zero_mem_interior_image g ?_
  refine mem_interior_antiprism (fun j => hface g hin j) (abs_lt.2 ⟨?_, ?_⟩)
  · have := cap_face_disc (inr_pos hm).le (antiH_pos hm) hs0 hs hρ hdisc g hin (-1) (Or.inr rfl)
    linarith
  · have := cap_face_disc (inr_pos hm).le (antiH_pos hm) hs0 hs hρ hdisc g hin 1 (Or.inl rfl)
    linarith

/-- **反角柱の下界（鏡映込み）。** 箱の木が受理され、点が `apK` の中、立方体の回転が `symOk` の検査に
合格すれば、`antiprism m` 2 個は辺 `s < 2h` の立方体に入らない。 -/
theorem antiprism_not_fitsRefl_of_tree {m : ℕ} (hm : 3 ≤ m) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s < 2 * antiH m) (hρ : antiH m ≤ 17 / 10 * inr m)
    (cfg : Cfg) (toks : List Tok) (hrun : runOk cfg toks = true) (hden : 0 < cfg.den)
    (hD : 0 < cfg.D) (hc : (cfg.D : ℝ) * s / 2 ≤ cfg.c) (hh : (cfg.h : ℝ) ≤ cfg.D * apD m)
    (hpts : ∀ k, ∃ x ∈ apK m, ∀ j, (cfg.D : ℝ) * x j = ptOf cfg.pts k j)
    (hsyms : cfg.syms.all symOk = true) :
    ¬ FitsRefl (antiprism m) cube 2 s :=
  antiprism_not_fitsRefl_of_frame hm hs0 hs hρ
    (side0_of_tree_gen hs0 cfg toks hrun hden hD hc hh hpts
      fun k => symOk_sound (all_getD (d := idL) hsyms (by decide +kernel) k))

end

end PackLean.NS5L
