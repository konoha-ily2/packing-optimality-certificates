import PackLean.NS5L.AntiVert
import PackLean.NS5L.ApUpper

/-!
# NS5L：幅の型の反角柱（`m` が偶数、`s* = 2 R cos(π/2m)`）の部品（2026-12-07、課題 NS5Lap）

設計 `plan/NS5L_design.md` 34 節。幅の型（ap6・ap8）の `s*` は、上から見た正 `2m` 角形の最小の幅
`w = 2 R cos(π/2m)`（`R = circR m`）。**駒 1 個でも、ある軸の幅が `w` 以上**なので、箱の木も近傍の Core も
使わず、単位の向き `r = (x, y, S)` と頂点の組だけの主張で下界が出る（31 節の「幅の谷」と同じ向き）。

* `band_num`：数の部分。`u² + V² + T² = 1`・`V·C ≤ u·s`（`C = cos(π/2m)`・`s = sin(π/2m)`）・`T ≤ T₁` なら
  `C ≤ u C + V s`（同じ高さの向かい合う頂点の組）か `C ≤ u C + h' T`（上と下の頂点の組、`h' = h/(2R)`）。
  `T ≤ T₀` は谷（2 つの組の両方が小さいと `u² + V² + T² < 1`）、`T₀ ≤ T ≤ T₁` は `T` の 2 次式の端の 2 点。
* `ap_width`：向き `r` の `|S| ≤ T₁` なら、頂点の組 `n`・`k` で `⟨r, apVert n − apVert k⟩ ≥ w`。
  水平の向きは `2m` 個の `(k + 1/2)π/m` のうち `r` との内積が最大のもの（偏角は使わない）。
* `ap_no_place_of_width`：`T₁² ≥ 1/3` まで言えれば（ap6）、駒の軸の成分が最小の軸でそのまま入らない。
* `ap_bisect`・`antiprism_fits_two_twist`：上界。駒を軸のまわりに `π/2m` 回して 2 個重ねる。
-/

namespace PackLean.NS5L

open Real PackLean.Formal
open PackLean.Formal.PolyLP (M3 mv mv_apply)
open scoped Pointwise Matrix

noncomputable section

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

namespace ApW

theorem sq_le_imp {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hn
  push Not at hn
  nlinarith [mul_pos (sub_pos.2 hn) (by linarith : 0 < a + b)]

/-! ## 1. 数の部分 -/

/-- **帯の数の部分。** `C`・`s`・`h'` は `cos(π/2m)`・`sin(π/2m)`・`h/(2R)`、ほかは有理数の囲み。 -/
theorem band_num {C s h' a1 a2 b γ T0 T1 u0 u V T : ℝ}
    (hC : 0 < C) (hs : 0 < s) (hh : 0 < h') (hCs : C ^ 2 + s ^ 2 = 1)
    (ha1 : C ≤ a1 * s) (ha2 : C ≤ a2 * h') (hb : b * C ≤ h') (hγ : γ ≤ C ^ 2)
    (hγ0 : 0 ≤ γ) (hT01 : T0 < T1)
    (hA1 : u0 ^ 2 ≤ γ * (1 - T0 ^ 2)) (hA2 : (a1 ^ 2 + a2 ^ 2) * (1 - u0) < 1 + u0)
    (hB0 : (1 - b * T0) ^ 2 ≤ γ * (1 - T0 ^ 2)) (hB1 : (1 - b * T1) ^ 2 ≤ γ * (1 - T1 ^ 2))
    (hu : 0 ≤ u) (hV : 0 ≤ V) (hT : 0 ≤ T) (hT1 : T ≤ T1)
    (hsph : u ^ 2 + V ^ 2 + T ^ 2 = 1) (hVu : V * C ≤ u * s) :
    C ≤ u * C + V * s ∨ C ≤ u * C + h' * T := by
  by_contra hneg
  push Not at hneg
  obtain ⟨h1, h2⟩ := hneg
  have hT2 : T ^ 2 ≤ 1 := by nlinarith [sq_nonneg u, sq_nonneg V]
  have hu2 : C ^ 2 * (1 - T ^ 2) ≤ u ^ 2 := by
    have h3 : (V * C) ^ 2 ≤ (u * s) ^ 2 := pow_le_pow_left₀ (by positivity) hVu 2
    have e1 : (V * C) ^ 2 = (1 - u ^ 2 - T ^ 2) * C ^ 2 := by
      rw [mul_pow, show V ^ 2 = 1 - u ^ 2 - T ^ 2 by linarith]
    have e2 : (u * s) ^ 2 = u ^ 2 * (1 - C ^ 2) := by
      rw [mul_pow, show s ^ 2 = 1 - C ^ 2 by linarith]
    rw [e1, e2] at h3
    nlinarith
  have hVs : 0 ≤ V * s := mul_nonneg hV hs.le
  have hhT : 0 ≤ h' * T := mul_nonneg hh.le hT
  have ht : 0 < 1 - u := by
    have h4 : u * C < 1 * C := by linarith
    have := lt_of_mul_lt_mul_right h4 hC.le
    linarith
  rcases le_total T T0 with hc | hc
  · -- 谷：2 つの組の両方が小さいと `u² + V² + T² < 1`
    have hu0' : u0 ≤ u := by
      apply sq_le_imp hu
      have h4 : T ^ 2 ≤ T0 ^ 2 := pow_le_pow_left₀ hT hc 2
      have h5 : γ * (1 - T0 ^ 2) ≤ γ * (1 - T ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hγ0
      have h6 : γ * (1 - T ^ 2) ≤ C ^ 2 * (1 - T ^ 2) :=
        mul_le_mul_of_nonneg_right hγ (by linarith)
      linarith
    have hVt : V ≤ a1 * (1 - u) := by
      have h7 : V * s ≤ a1 * (1 - u) * s := by
        have := mul_le_mul_of_nonneg_right ha1 ht.le
        nlinarith
      exact le_of_mul_le_mul_right h7 hs
    have hTt : T ≤ a2 * (1 - u) := by
      have h7 : T * h' ≤ a2 * (1 - u) * h' := by
        have := mul_le_mul_of_nonneg_right ha2 ht.le
        nlinarith
      exact le_of_mul_le_mul_right h7 hh
    have hV2 : V ^ 2 ≤ (a1 * (1 - u)) ^ 2 := pow_le_pow_left₀ hV hVt 2
    have hT2' : T ^ 2 ≤ (a2 * (1 - u)) ^ 2 := pow_le_pow_left₀ hT hTt 2
    have h8 : (1 - u) * (1 + u) ≤ (1 - u) * ((a1 ^ 2 + a2 ^ 2) * (1 - u)) := by
      nlinarith [hV2, hT2', hsph]
    have h9 : 1 + u ≤ (a1 ^ 2 + a2 ^ 2) * (1 - u) := le_of_mul_le_mul_left h8 ht
    have h10 : (a1 ^ 2 + a2 ^ 2) * (1 - u) ≤ (a1 ^ 2 + a2 ^ 2) * (1 - u0) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  · -- 帯：`T` の 2 次式 `γ(1 − T²) − (1 − bT)²` は上に凸で、端の 2 点で 0 以上
    have key : (T1 - T0) * (γ * (1 - T ^ 2) - (1 - b * T) ^ 2)
        = (T1 - T) * (γ * (1 - T0 ^ 2) - (1 - b * T0) ^ 2)
          + (T - T0) * (γ * (1 - T1 ^ 2) - (1 - b * T1) ^ 2)
          + (γ + b ^ 2) * (T - T0) * (T1 - T) * (T1 - T0) := by ring
    have hq0 : (T1 - T0) * 0 ≤ (T1 - T0) * (γ * (1 - T ^ 2) - (1 - b * T) ^ 2) := by
      rw [key, mul_zero]
      have i1 := mul_nonneg (sub_nonneg.2 hT1) (sub_nonneg.2 hB0)
      have i2 := mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 hB1)
      have i3 : 0 ≤ (γ + b ^ 2) * (T - T0) * (T1 - T) * (T1 - T0) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hc))
          (sub_nonneg.2 hT1)) (sub_pos.2 hT01).le
      linarith
    have hq := le_of_mul_le_mul_left hq0 (sub_pos.2 hT01)
    have hub : u < 1 - b * T := by
      have h11 : b * C * T ≤ h' * T := mul_le_mul_of_nonneg_right hb hT
      have h12 : (u + b * T) * C < 1 * C := by linarith
      have := lt_of_mul_lt_mul_right h12 hC.le
      linarith
    have h12 : u ^ 2 < (1 - b * T) ^ 2 := pow_lt_pow_left₀ hub hu two_ne_zero
    have h13 : γ * (1 - T ^ 2) ≤ C ^ 2 * (1 - T ^ 2) :=
      mul_le_mul_of_nonneg_right hγ (by linarith)
    linarith

/-! ## 2. 幅の補題 -/

theorem circR_pos {m : ℕ} (hm : 3 ≤ m) : 0 < circR m := by
  have := sin_pi_div_pos hm
  rw [circR]
  positivity

/-- **幅の補題。** `m` が偶数で、数の部分 `hnum`（`band_num` の結論）が `T ≤ T₁` で成り立つなら、
単位の向き `(x, y, S)`（`|S| ≤ T₁`）に対し、頂点の組で内積の差が `2 R cos(π/2m)` 以上のものがある。 -/
theorem ap_width {m : ℕ} (hm : 3 ≤ m) (hev : Even m) {T1 : ℝ}
    (hnum : ∀ u V T : ℝ, 0 ≤ u → 0 ≤ V → 0 ≤ T → T ≤ T1 → u ^ 2 + V ^ 2 + T ^ 2 = 1 →
      V * cos (π / m / 2) ≤ u * sin (π / m / 2) →
      cos (π / m / 2) ≤ u * cos (π / m / 2) + V * sin (π / m / 2) ∨
      cos (π / m / 2) ≤ u * cos (π / m / 2) + antiH m / (2 * circR m) * T)
    {x y S : ℝ} (hxyS : x ^ 2 + y ^ 2 + S ^ 2 = 1) (hS : |S| ≤ T1) :
    ∃ n k : ℕ, 2 * circR m * cos (π / m / 2) ≤
      x * (apVert m n 0 - apVert m k 0) + y * (apVert m n 1 - apVert m k 1)
        + S * (apVert m n 2 - apVert m k 2) := by
  have hθ0' := pi_div_pos hm
  have hθ3' := pi_div_le hm
  have hR := circR_pos hm
  have hh := antiH_pos hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmθ' : (m : ℝ) * (π / m) = π := by field_simp
  -- 頂点との内積
  have ip : ∀ n : ℕ, x * apVert m n 0 + y * apVert m n 1 + S * apVert m n 2
      = circR m * (x * cos (n * (π / m)) + y * sin (n * (π / m)))
        + S * ((-1) ^ n * antiH m / 2) := by
    intro n; rw [apVert_0, apVert_1, apVert_2]; ring
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = π / m := ⟨_, rfl⟩
  rw [← hθ] at hnum hθ0' hθ3' hmθ' ip ⊢
  have hp := pi_pos
  obtain ⟨C, hC⟩ : ∃ C, C = cos (θ / 2) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = sin (θ / 2) := ⟨_, rfl⟩
  rw [← hC, ← hs] at hnum
  rw [← hC]
  have hC0 : 0 < C := by
    rw [hC]; exact cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs0 : 0 < s := by
    rw [hs]; exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hCs : C ^ 2 + s ^ 2 = 1 := by rw [hC, hs]; exact cos_sq_add_sin_sq _
  have hcθ : cos θ = 2 * C ^ 2 - 1 := by
    have e : θ = 2 * (θ / 2) := by ring
    rw [e, cos_two_mul, ← hC]
  -- 水平の一次式
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, ∀ a, f a = x * cos a + y * sin a := ⟨_, fun _ => rfl⟩
  have f_pi : ∀ a, f (a + π) = -f a := fun a => by rw [hf, hf, cos_add_pi, sin_add_pi]; ring
  have f_per : ∀ a (q : ℕ), f (a + q * (2 * π)) = f a := fun a q => by
    rw [hf, hf, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]
  have f_rec : ∀ a, f (a + θ) + f (a - θ) = 2 * cos θ * f a := fun a => by
    rw [hf, hf, hf, cos_add, sin_add, cos_sub, sin_sub]; ring
  have ip' : ∀ n : ℕ, x * apVert m n 0 + y * apVert m n 1 + S * apVert m n 2
      = circR m * f (n * θ) + S * ((-1) ^ n * antiH m / 2) := by
    intro n; rw [ip, hf]
  have fm : ∀ n : ℕ, f (((n + m : ℕ) : ℝ) * θ) = -f (n * θ) := by
    intro n
    have e : ((n + m : ℕ) : ℝ) * θ = n * θ + π := by push_cast; rw [← hmθ']; ring
    rw [e, f_pi]
  have pm : ∀ n : ℕ, (-1 : ℝ) ^ (n + m) = (-1) ^ n := by
    intro n; rw [pow_add, hev.neg_one_pow, mul_one]
  have hip : ∀ n k : ℕ, x * (apVert m n 0 - apVert m k 0) + y * (apVert m n 1 - apVert m k 1)
      + S * (apVert m n 2 - apVert m k 2)
      = (circR m * f (n * θ) + S * ((-1) ^ n * antiH m / 2))
        - (circR m * f (k * θ) + S * ((-1) ^ k * antiH m / 2)) := by
    intro n k
    have h1 := ip' n
    have h2 := ip' k
    linarith
  -- 内積が最大の向き
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image (Finset.range (2 * m))
    (fun n : ℕ => f (n * θ) + f (n * θ + θ)) ⟨0, Finset.mem_range.2 (by omega)⟩
  have hmax : ∀ n : ℕ, f (n * θ) + f (n * θ + θ) ≤ f (k * θ) + f (k * θ + θ) := by
    intro n
    have h := hk (n % (2 * m)) (Finset.mem_range.2 (Nat.mod_lt _ (by omega)))
    have h2 : (n : ℝ) = ((n % (2 * m) : ℕ) : ℝ) + 2 * m * ((n / (2 * m) : ℕ) : ℝ) := by
      have := Nat.mod_add_div n (2 * m)
      exact_mod_cast this.symm
    have e : (n : ℝ) * θ
        = ((n % (2 * m) : ℕ) : ℝ) * θ + ((n / (2 * m) : ℕ) : ℝ) * (2 * π) := by
      rw [← hmθ']
      calc (n : ℝ) * θ = (((n % (2 * m) : ℕ) : ℝ) + 2 * m * ((n / (2 * m) : ℕ) : ℝ)) * θ := by
            rw [← h2]
        _ = _ := by ring
    have e' : (n : ℝ) * θ + θ
        = (((n % (2 * m) : ℕ) : ℝ) * θ + θ) + ((n / (2 * m) : ℕ) : ℝ) * (2 * π) := by
      rw [e]; ring
    rw [e', e, f_per, f_per]
    exact h
  obtain ⟨A, hA⟩ : ∃ A, A = f (k * θ) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = f (k * θ + θ) := ⟨_, rfl⟩
  rw [← hA, ← hB] at hmax
  have ek1 : ((k + 1 : ℕ) : ℝ) * θ = k * θ + θ := by push_cast; ring
  have h1 : B * cos θ ≤ A := by
    have h := hmax (k + 1)
    rw [ek1, ← hB] at h
    have r := f_rec (k * θ + θ)
    rw [show (k : ℝ) * θ + θ - θ = k * θ by ring, ← hA, ← hB] at r
    linarith
  have h2 : A * cos θ ≤ B := by
    obtain ⟨j, hj⟩ : ∃ j : ℕ, j + 1 = k + 2 * m := ⟨k + 2 * m - 1, by omega⟩
    have hjr : (j : ℝ) = k + 2 * m - 1 := by
      have : ((j + 1 : ℕ) : ℝ) = ((k + 2 * m : ℕ) : ℝ) := by rw [hj]
      push_cast at this
      linarith
    have e1 : (j : ℝ) * θ = (k * θ - θ) + ((1 : ℕ) : ℝ) * (2 * π) := by
      rw [hjr, ← hmθ']; push_cast; ring
    have e2 : (j : ℝ) * θ + θ = k * θ + ((1 : ℕ) : ℝ) * (2 * π) := by
      rw [hjr, ← hmθ']; push_cast; ring
    have h := hmax j
    rw [e2, e1, f_per, f_per, ← hA] at h
    have r := f_rec (k * θ)
    rw [← hA, ← hB] at r
    linarith
  have h3 : 0 ≤ A + B := by
    have h := hmax (k + m)
    have e : ((k + m : ℕ) : ℝ) * θ = k * θ + π := by push_cast; rw [← hmθ']; ring
    have e' : ((k + m : ℕ) : ℝ) * θ + θ = (k * θ + θ) + π := by rw [e]; ring
    rw [e', e, f_pi, f_pi, ← hA, ← hB] at h
    linarith
  -- 向き `(k + 1/2)θ` の座標
  obtain ⟨β, hβ⟩ : ∃ β, β = k * θ + θ / 2 := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = θ / 2 := ⟨_, rfl⟩
  rw [← hφ] at hC hs
  obtain ⟨u, hu⟩ : ∃ u, u = x * cos β + y * sin β := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = -x * sin β + y * cos β := ⟨_, rfl⟩
  have hAuv : A = u * C - v * s := by
    rw [hA, hf, show (k : ℝ) * θ = β - φ by rw [hβ, hφ]; ring, cos_sub, sin_sub, hu, hv,
      hC, hs]
    ring
  have hBuv : B = u * C + v * s := by
    rw [hB, hf, show (k : ℝ) * θ + θ = β + φ by rw [hβ, hφ]; ring, cos_add, sin_add, hu,
      hv, hC, hs]
    ring
  have huv : u ^ 2 + v ^ 2 = x ^ 2 + y ^ 2 := by
    rw [hu, hv]
    linear_combination (x ^ 2 + y ^ 2) * sin_sq_add_cos_sq β
  have hu0 : 0 ≤ u := by
    by_contra hn
    push Not at hn
    have := mul_neg_of_neg_of_pos hn hC0
    have e : A + B = 2 * (u * C) := by rw [hAuv, hBuv]; ring
    linarith
  have hsC : 0 < 2 * s * C := by positivity
  have hv1 : v * C ≤ u * s := by
    have key : 2 * s * C * (v * C - u * s) = B * cos θ - A := by
      rw [hBuv, hAuv, hcθ]; linear_combination (-2 * u * C) * hCs
    by_contra hn
    push Not at hn
    have := mul_pos hsC (sub_pos.2 hn)
    linarith
  have hv2 : -v * C ≤ u * s := by
    have key : 2 * s * C * (-v * C - u * s) = A * cos θ - B := by
      rw [hBuv, hAuv, hcθ]; linear_combination (-2 * u * C) * hCs
    by_contra hn
    push Not at hn
    have := mul_pos hsC (sub_pos.2 hn)
    linarith
  have hVu : |v| * C ≤ u * s := by
    rcases abs_cases v with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  have hsph : u ^ 2 + |v| ^ 2 + |S| ^ 2 = 1 := by rw [sq_abs, sq_abs]; linarith
  have hAB : A + B = 2 * u * C := by rw [hAuv, hBuv]; ring
  rcases hnum u |v| |S| hu0 (abs_nonneg v) (abs_nonneg S) hS hsph hVu with hc | hc
  · -- 同じ高さの向かい合う頂点
    by_cases hv0 : 0 ≤ v
    · rw [abs_of_nonneg hv0, ← hBuv] at hc
      refine ⟨k + 1, k + 1 + m, ?_⟩
      rw [hip, fm (k + 1), pm (k + 1), ek1, ← hB]
      have := mul_le_mul_of_nonneg_left hc hR.le
      linarith
    · rw [abs_of_neg (not_le.1 hv0)] at hc
      have hc' : C ≤ A := by rw [hAuv]; linarith
      refine ⟨k, k + m, ?_⟩
      rw [hip, fm k, pm k, ← hA]
      have := mul_le_mul_of_nonneg_left hc' hR.le
      linarith
  · -- 上と下の頂点
    have key : 2 * circR m * C ≤ circR m * (A + B) + antiH m * |S| := by
      have h4 := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 2 * circR m)
      have e : 2 * circR m * (u * C + antiH m / (2 * circR m) * |S|)
          = circR m * (A + B) + antiH m * |S| := by
        rw [hAB]; field_simp
      linarith
    have ps : (-1 : ℝ) ^ (k + 1) = -(-1) ^ k := by rw [pow_succ]; ring
    -- 組 1：`(k, k+1+m)` は `R(A+B) + ε h S`、組 2：`(k+1, k+m)` は `R(A+B) − ε h S`
    have p1 : x * (apVert m k 0 - apVert m (k + 1 + m) 0)
        + y * (apVert m k 1 - apVert m (k + 1 + m) 1)
        + S * (apVert m k 2 - apVert m (k + 1 + m) 2)
        = circR m * (A + B) + (-1) ^ k * (antiH m * S) := by
      rw [hip, fm (k + 1), pm (k + 1), ek1, ← hA, ← hB, ps]; ring
    have p2 : x * (apVert m (k + 1) 0 - apVert m (k + m) 0)
        + y * (apVert m (k + 1) 1 - apVert m (k + m) 1)
        + S * (apVert m (k + 1) 2 - apVert m (k + m) 2)
        = circR m * (A + B) - (-1) ^ k * (antiH m * S) := by
      rw [hip, fm k, pm k, ek1, ← hA, ← hB, ps]; ring
    rcases neg_one_pow_eq_or ℝ k with hε | hε <;> rcases abs_cases S with ⟨eS, _⟩ | ⟨eS, _⟩
    · exact ⟨k, k + 1 + m, by rw [p1, hε]; rw [eS] at key; linarith⟩
    · exact ⟨k + 1, k + m, by rw [p2, hε]; rw [eS] at key; linarith⟩
    · exact ⟨k + 1, k + m, by rw [p2, hε]; rw [eS] at key; linarith⟩
    · exact ⟨k, k + 1 + m, by rw [p1, hε]; rw [eS] at key; linarith⟩

/-! ## 3. 入らない（駒 1 個） -/

/-- 幅の補題が `S² ≤ 1/3` の全部の向きで言えれば、`s < w` の立方体に駒は 1 個も入らない
（駒の軸の成分 `Rᵢ₂` の 2 乗が最小の軸 `i` は `Rᵢ₂² ≤ 1/3`）。 -/
theorem ap_no_place_of_width {m : ℕ} (hm : 3 ≤ m) {w : ℝ}
    (hw : ∀ x y S : ℝ, x ^ 2 + y ^ 2 + S ^ 2 = 1 → S ^ 2 ≤ 1 / 3 → ∃ n k : ℕ,
      w ≤ x * (apVert m n 0 - apVert m k 0) + y * (apVert m n 1 - apVert m k 1)
        + S * (apVert m n 2 - apVert m k 2))
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s < w) (g : Motion) : ¬ g '' antiprism m ⊆ s • cube := by
  intro hin
  have hcol := rotMat_col_sq g 2
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, rotMat g i 2 ^ 2 ≤ 1 / 3 := by
    by_contra hn
    push Not at hn
    have a0 := hn 0
    have a1 := hn 1
    have a2 := hn 2
    linarith
  obtain ⟨n, k, hnk⟩ := hw _ _ _ (rotMat_row_sq g i) hi
  have ap := abs_le_of_mem_smul_cube hs0 (hin ⟨apVert m n, apVert_mem hm n, rfl⟩) i
  have aq := abs_le_of_mem_smul_cube hs0 (hin ⟨apVert m k, apVert_mem hm k, rfl⟩) i
  rw [motion_apply_coord, Fin.sum_univ_three] at ap aq
  rw [abs_le] at ap aq
  linarith [ap.2, aq.1]

/-! ## 4. 上界：軸のまわりに `π/2m` 回して 2 個重ねる -/

/-- 三角形 `j`・`j+1` の和から、水平の向き `(j + 1/2)π/m` の座標は `R cos(π/2m)` 以下。 -/
theorem ap_bisect {m : ℕ} (hm : 3 ≤ m) {y : E3} (hy : y ∈ antiprism m) (j : ℕ) :
    cos (j * (π / m) + π / m / 2) * y 0 + sin (j * (π / m) + π / m / 2) * y 1
      ≤ circR m * cos (π / m / 2) := by
  rw [mem_antiprism_iff (by omega)] at hy
  obtain ⟨-, hk⟩ := hy
  have h0 := hk j
  have h1 := hk (j + 1)
  unfold apF apB at h0 h1
  have hh := antiH_pos hm
  have hθ0 := pi_div_pos hm
  have hθ3 := pi_div_le hm
  have hp := pi_pos
  have hC0 : 0 < cos (π / m / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hρ : inr m = circR m * (2 * cos (π / m / 2) ^ 2 - 1) := by
    rw [← circR_mul_cos hm, ← cos_two_mul]
    congr 2; ring
  obtain ⟨β, hβ⟩ : ∃ β, β = j * (π / m) + π / m / 2 := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = π / m / 2 := ⟨_, rfl⟩
  have e0 : π * (j : ℝ) / m = β - φ := by rw [hβ, hφ]; ring
  have e1 : π * ((j + 1 : ℕ) : ℝ) / m = β + φ := by rw [hβ, hφ]; push_cast; ring
  have ps : (-1 : ℝ) ^ (j + 1 + 1) = -(-1) ^ (j + 1) := by rw [pow_succ]; ring
  rw [← hβ, ← hφ]
  rw [← hφ] at hC0 hρ
  rw [e0, cos_sub, sin_sub, hρ] at h0
  rw [e1, cos_add, sin_add, ps, hρ] at h1
  have hsum : antiH m * (2 * cos φ) * (cos β * y 0 + sin β * y 1)
      ≤ antiH m * (2 * cos φ) * (circR m * cos φ) := by
    linarith
  exact le_of_mul_le_mul_left hsum (by positivity)

/-- 回し：行は `(cos φ, sin φ, 0)`・`(−sin φ, cos φ, 0)`・`(0, 0, 1)`。 -/
def twistM (φ : ℝ) : M3 := !![cos φ, sin φ, 0; -sin φ, cos φ, 0; 0, 0, 1]

set_option linter.flexible false in -- 成分ごとの simp のあと ring1 か linear_combination（apQ_orth と同じ形）
theorem twist_orth (φ : ℝ) : (twistM φ)ᵀ * twistM φ = 1 := by
  have h := sin_sq_add_cos_sq φ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [twistM, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first | ring1 | linear_combination h

set_option linter.flexible false in
theorem twist_SO (φ : ℝ) : twistM φ ∈ SO3 := by
  have h := sin_sq_add_cos_sq φ
  refine Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).2 (twist_orth φ), ?_⟩
  rw [Matrix.det_fin_three]
  simp [twistM]
  try linear_combination h

/-- 置き方：`x ↦ twistM φ x + (0, 0, c)`。 -/
def gt (φ c : ℝ) : Motion := UpperG.place (twistM φ) (UpperG.orth_of_SO (twist_SO φ)) (tz c)

set_option linter.flexible false in
theorem gt_apply (φ c : ℝ) (y : E3) :
    gt φ c y 0 = cos φ * y 0 + sin φ * y 1 ∧
    gt φ c y 1 = -sin φ * y 0 + cos φ * y 1 ∧
    gt φ c y 2 = y 2 + c := by
  simp [gt, UpperG.place_apply, twistM, tz, Fin.sum_univ_three]

/-- 駒の点を `φ = π/2m` 回した水平の座標は `[−R cos φ, R cos φ]`（`m = 2j`）。 -/
theorem twist_bound {m j : ℕ} (hm : 3 ≤ m) (hmj : m = 2 * j) {y : E3} (hy : y ∈ antiprism m) :
    |cos (π / m / 2) * y 0 + sin (π / m / 2) * y 1| ≤ circR m * cos (π / m / 2) ∧
    |-sin (π / m / 2) * y 0 + cos (π / m / 2) * y 1| ≤ circR m * cos (π / m / 2) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hj : (j : ℝ) = m / 2 := by rw [hmj]; push_cast; ring
  have b0 := ap_bisect hm hy 0
  have b1 := ap_bisect hm hy j
  have b2 := ap_bisect hm hy (2 * j)
  have b3 := ap_bisect hm hy (3 * j)
  have a0 : ((0 : ℕ) : ℝ) * (π / m) + π / m / 2 = π / m / 2 := by push_cast; ring
  have a1 : (j : ℝ) * (π / m) + π / m / 2 = π / m / 2 + π / 2 := by rw [hj]; field_simp; ring
  have a2 : ((2 * j : ℕ) : ℝ) * (π / m) + π / m / 2 = π / m / 2 + π := by
    push_cast; rw [hj]; field_simp; ring
  have a3 : ((3 * j : ℕ) : ℝ) * (π / m) + π / m / 2 = (π / m / 2 + π / 2) + π := by
    push_cast; rw [hj]; field_simp; ring
  rw [a0] at b0
  rw [a1, cos_add_pi_div_two, sin_add_pi_div_two] at b1
  rw [a2, cos_add_pi, sin_add_pi] at b2
  rw [a3, cos_add_pi, sin_add_pi, cos_add_pi_div_two, sin_add_pi_div_two] at b3
  exact ⟨abs_le.2 ⟨by linarith, b0⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

theorem gt_image {m j : ℕ} (hm : 3 ≤ m) (hmj : m = 2 * j)
    (hH : antiH m ≤ circR m * cos (π / m / 2)) {c : ℝ} (hc : |c| ≤ antiH m / 2) :
    gt (π / m / 2) c '' antiprism m ⊆ (2 * circR m * cos (π / m / 2)) • cube := by
  rintro _ ⟨y, hy, rfl⟩
  have hL := antiH_pos hm
  apply mem_smul_cube (by linarith)
  intro i
  obtain ⟨g0, g1, g2⟩ := gt_apply (π / m / 2) c y
  obtain ⟨a0, a1⟩ := twist_bound hm hmj hy
  have h2 := hy.1
  fin_cases i
  · change |gt (π / m / 2) c y 0| ≤ _
    rw [g0]; linarith
  · change |gt (π / m / 2) c y 1| ≤ _
    rw [g1]; linarith
  · change |gt (π / m / 2) c y 2| ≤ _
    rw [g2]
    rw [abs_le] at hc h2 ⊢
    constructor <;> linarith [hc.1, hc.2, h2.1, h2.2]

/-- **幅の型の上界：** `m` が偶数・`h ≤ R cos(π/2m)` なら、軸のまわりに `π/2m` 回した 2 個を重ねて
辺 `2 R cos(π/2m)` の立方体に入る。 -/
theorem antiprism_fits_two_twist {m j : ℕ} (hm : 3 ≤ m) (hmj : m = 2 * j)
    (hH : antiH m ≤ circR m * cos (π / m / 2)) :
    Fits (antiprism m) cube 2 (2 * circR m * cos (π / m / 2)) := by
  have hL := antiH_pos hm
  refine ⟨![gt (π / m / 2) (-(antiH m / 2)), gt (π / m / 2) (antiH m / 2)],
    fun i => ?_, fun i => ?_, fun i i2 hij => ?_⟩
  · fin_cases i <;> exact UpperG.place_proper (twist_SO _) _
  · fin_cases i
    · exact gt_image hm hmj hH (by rw [abs_neg, abs_of_pos (by positivity)])
    · exact gt_image hm hmj hH (by rw [abs_of_pos (by positivity)])
  · have hlo : ∀ p ∈ gt (π / m / 2) (-(antiH m / 2)) '' antiprism m, Polytope.dot e2 p ≤ 0 := by
      rintro _ ⟨y, hy, rfl⟩
      rw [dot_e2, (gt_apply _ _ y).2.2]
      have := (abs_le.1 hy.1).2
      linarith
    have hhi : ∀ p ∈ gt (π / m / 2) (antiH m / 2) '' antiprism m, 0 ≤ Polytope.dot e2 p := by
      rintro _ ⟨y, hy, rfl⟩
      rw [dot_e2, (gt_apply _ _ y).2.2]
      have := (abs_le.1 hy.1).1
      linarith
    have hd := UpperG.disjoint_of_plane e2_ne _ _ hlo hhi
    fin_cases i <;> fin_cases i2
    · exact absurd rfl hij
    · exact hd
    · exact hd.symm
    · exact absurd rfl hij

end ApW

end

end PackLean.NS5L
