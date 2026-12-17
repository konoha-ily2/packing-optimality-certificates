import PackLean.TS1.CylTreeSound
import PackLean.TS1.CylTree2K

/-!
# TS1e 段 1 (2)(3)：端点への帰着と、`r = 1.705` の 2 次元の木（2026-12-07）

設計 `plan/TS1_theory_map.md` 17.1 の (b)・17.5 の 1。

側面の量は `fR a r σ = G_a(w)`、`w = (σ₁B₁, σ₂B₂, B₃)`、`Bᵢ = max(dᵢ(r), 0)`、
`dᵢ(r) = r(1 − aᵢ/2) − qᵢ`、`G_a(w) = |w|² − (a·w)²`。`|a| = 1` なら `G_a(w) = |a × w|²` は
`w` の凸な 2 次形式。

**端点への帰着** `fR_le_of_endpoint`：`1 ≤ r ≤ R` なら、0 で切った式のまま
`fR a r σ ≤ max(3/4, max_τ fR a R τ)`。示し方：座標ごとに
`(R − 1)·Bᵢ(r) = (R − r)·pᵢ + (r − 1)·bᵢ`、`|pᵢ| ≤ 1/2`、`|bᵢ| ≤ Bᵢ(R)` と書ける
（`dᵢ(r) > 0` なら `pᵢ = dᵢ(1)`・`bᵢ = dᵢ(R) = Bᵢ(R)`、そうでなければ両方 0）。`G` の凸性で
`G(w(r))` は `G(P) ≤ |P|² ≤ 3/4` と `G(Q)` の重みつきの平均以下、`Q` は箱 `Π[−Bᵢ(R), Bᵢ(R)]` の点
なので `G(Q)` は角の値（符号 4 通りの `fR a R τ`）以下。

**2 次元の木** `side_top`：`r* = rTop/D`（`⌈1.705 D⌉/D`）の 1 点で、並べた向きの主張
（`CylTree2K.lean` の `chk_root2`、節 2135・葉 1068）。

**合わせて** `side_sorted_1705`：`0 ≤ a₁ ≤ a₂ ≤ a₃`（単位）、`1 ≤ r ≤ 341/200` で `fR < 1`。
-/

namespace PackLean.TS1

open Real

noncomputable section

/-! ## 1. 2 次形式 `G_a(w) = |w|² − (a·w)²` -/

/-- `G_a(w) = |w|² − (a·w)²`。 -/
def gQ (a1 a2 a3 w1 w2 w3 : ℝ) : ℝ :=
  w1 ^ 2 + w2 ^ 2 + w3 ^ 2 - (a1 * w1 + a2 * w2 + a3 * w3) ^ 2

/-- `|a| = 1` なら `G_a(w) = |a × w|²`（ラグランジュの恒等式）。 -/
theorem gQ_eq_cross {a1 a2 a3 : ℝ} (hu : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1) (w1 w2 w3 : ℝ) :
    gQ a1 a2 a3 w1 w2 w3 =
      (a2 * w3 - a3 * w2) ^ 2 + (a3 * w1 - a1 * w3) ^ 2 + (a1 * w2 - a2 * w1) ^ 2 := by
  unfold gQ
  linear_combination (-(w1 ^ 2 + w2 ^ 2 + w3 ^ 2)) * hu

theorem gQ_nonneg {a1 a2 a3 : ℝ} (hu : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1) (w1 w2 w3 : ℝ) :
    0 ≤ gQ a1 a2 a3 w1 w2 w3 := by
  rw [gQ_eq_cross hu]; positivity

theorem gQ_le_sq (a1 a2 a3 w1 w2 w3 : ℝ) :
    gQ a1 a2 a3 w1 w2 w3 ≤ w1 ^ 2 + w2 ^ 2 + w3 ^ 2 := by
  unfold gQ; nlinarith [sq_nonneg (a1 * w1 + a2 * w2 + a3 * w3)]

/-- **凸性**（重み `t, s ≥ 0`、割り算なしの形）：
`G(tP + sQ) ≤ (t + s)(t G(P) + s G(Q))`。差は `t s G(P − Q)`。 -/
theorem gQ_convex {a1 a2 a3 : ℝ} (hu : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1) {t s : ℝ} (ht : 0 ≤ t)
    (hs : 0 ≤ s) (p1 p2 p3 q1 q2 q3 : ℝ) :
    gQ a1 a2 a3 (t * p1 + s * q1) (t * p2 + s * q2) (t * p3 + s * q3) ≤
      (t + s) * (t * gQ a1 a2 a3 p1 p2 p3 + s * gQ a1 a2 a3 q1 q2 q3) := by
  have e : (t + s) * (t * gQ a1 a2 a3 p1 p2 p3 + s * gQ a1 a2 a3 q1 q2 q3) -
      gQ a1 a2 a3 (t * p1 + s * q1) (t * p2 + s * q2) (t * p3 + s * q3) =
      t * s * gQ a1 a2 a3 (p1 - q1) (p2 - q2) (p3 - q3) := by
    unfold gQ; ring
  have k := mul_nonneg (mul_nonneg ht hs) (gQ_nonneg hu (p1 - q1) (p2 - q2) (p3 - q3))
  linarith

/-- 1 つ目の座標について凸：`|t| ≤ B` なら `G(t, y, z)` は `t = ±B` のどちらかの値以下。 -/
theorem gQ_coord1 {a1 a2 a3 : ℝ} (ha : a1 ^ 2 ≤ 1) {t B : ℝ} (ht : |t| ≤ B) (y z : ℝ) :
    ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ gQ a1 a2 a3 t y z ≤ gQ a1 a2 a3 (τ * B) y z := by
  obtain ⟨h1, h2⟩ := abs_le.mp ht
  have hα : 0 ≤ 1 - a1 ^ 2 := by linarith
  rcases le_total (a1 * (a2 * y + a3 * z)) 0 with hβ | hβ
  · refine ⟨1, Or.inl rfl, ?_⟩
    have e : gQ a1 a2 a3 (1 * B) y z - gQ a1 a2 a3 t y z =
        (B - t) * ((1 - a1 ^ 2) * (B + t)) + (B - t) * (-2 * (a1 * (a2 * y + a3 * z))) := by
      unfold gQ; ring
    have k1 := mul_nonneg (show 0 ≤ B - t by linarith) (mul_nonneg hα (show 0 ≤ B + t by linarith))
    have k2 := mul_nonneg (show 0 ≤ B - t by linarith)
      (show 0 ≤ -2 * (a1 * (a2 * y + a3 * z)) by linarith)
    linarith
  · refine ⟨-1, Or.inr rfl, ?_⟩
    have e : gQ a1 a2 a3 (-1 * B) y z - gQ a1 a2 a3 t y z =
        (B + t) * ((1 - a1 ^ 2) * (B - t)) + (B + t) * (2 * (a1 * (a2 * y + a3 * z))) := by
      unfold gQ; ring
    have k1 := mul_nonneg (show 0 ≤ B + t by linarith) (mul_nonneg hα (show 0 ≤ B - t by linarith))
    have k2 := mul_nonneg (show 0 ≤ B + t by linarith)
      (show 0 ≤ 2 * (a1 * (a2 * y + a3 * z)) by linarith)
    linarith

theorem gQ_swap12 (a1 a2 a3 w1 w2 w3 : ℝ) : gQ a1 a2 a3 w1 w2 w3 = gQ a2 a1 a3 w2 w1 w3 := by
  unfold gQ; ring

theorem gQ_swap13 (a1 a2 a3 w1 w2 w3 : ℝ) : gQ a1 a2 a3 w1 w2 w3 = gQ a3 a2 a1 w3 w2 w1 := by
  unfold gQ; ring

theorem gQ_neg (a1 a2 a3 w1 w2 w3 : ℝ) : gQ a1 a2 a3 (-w1) (-w2) (-w3) = gQ a1 a2 a3 w1 w2 w3 := by
  unfold gQ; ring

/-- **箱の点は角の値以下**：`|wᵢ| ≤ Bᵢ` で、角 `(τ₁B₁, τ₂B₂, τ₃B₃)` の値がみな `M` 以下なら
`G(w) ≤ M`。 -/
theorem gQ_box {a1 a2 a3 : ℝ} (hu : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1) {w1 w2 w3 B1 B2 B3 M : ℝ}
    (h1 : |w1| ≤ B1) (h2 : |w2| ≤ B2) (h3 : |w3| ≤ B3)
    (hc : ∀ τ1 τ2 τ3 : ℝ, (τ1 = 1 ∨ τ1 = -1) → (τ2 = 1 ∨ τ2 = -1) → (τ3 = 1 ∨ τ3 = -1) →
      gQ a1 a2 a3 (τ1 * B1) (τ2 * B2) (τ3 * B3) ≤ M) :
    gQ a1 a2 a3 w1 w2 w3 ≤ M := by
  have ha1 : a1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg a2, sq_nonneg a3]
  have ha2 : a2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg a1, sq_nonneg a3]
  have ha3 : a3 ^ 2 ≤ 1 := by nlinarith [sq_nonneg a1, sq_nonneg a2]
  obtain ⟨τ1, hτ1, e1⟩ := gQ_coord1 (a2 := a2) (a3 := a3) ha1 h1 w2 w3
  obtain ⟨τ2, hτ2, e2⟩ := gQ_coord1 (a2 := a1) (a3 := a3) ha2 h2 (τ1 * B1) w3
  obtain ⟨τ3, hτ3, e3⟩ := gQ_coord1 (a2 := a2) (a3 := a1) ha3 h3 (τ2 * B2) (τ1 * B1)
  rw [gQ_swap12 a2 a1 a3 w2 (τ1 * B1) w3, gQ_swap12 a2 a1 a3 (τ2 * B2) (τ1 * B1) w3] at e2
  rw [gQ_swap13 a3 a2 a1 w3 (τ2 * B2) (τ1 * B1),
    gQ_swap13 a3 a2 a1 (τ3 * B3) (τ2 * B2) (τ1 * B1)] at e3
  exact le_trans e1 (le_trans e2 (le_trans e3 (hc τ1 τ2 τ3 hτ1 hτ2 hτ3)))

/-! ## 2. 座標ごとの分解と `r = 1` の端 -/

/-- `r = 1` の端：`|1 − a/2 − √(1 − a²)| ≤ 1/2`（`0 ≤ a ≤ 1`）。 -/
theorem d_one_abs {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : |1 - a / 2 - √(1 - a ^ 2)| ≤ 1 / 2 := by
  have lo : (1 - a) / 2 ≤ √(1 - a ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hi : √(1 - a ^ 2) ≤ (3 - a) / 2 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg (a - 3 / 5)]⟩
  rw [abs_le]; constructor <;> linarith

theorem sq_le_quarter {p : ℝ} (h : |p| ≤ 1 / 2) : p ^ 2 ≤ 1 / 4 := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  nlinarith

/-- **座標ごとの分解**：`(R − 1)·B(r) = (R − r)·p + (r − 1)·b`、`|p| ≤ 1/2`、`|b| ≤ B(R)`。 -/
theorem bR_split {r R q a : ℝ} (ha1 : a ≤ 1) (hq : |1 - a / 2 - q| ≤ 1 / 2) (hrR : r ≤ R) :
    ∃ p b : ℝ, |p| ≤ 1 / 2 ∧ |b| ≤ bR R q a ∧
      (R - 1) * bR r q a = (R - r) * p + (r - 1) * b := by
  unfold bR
  by_cases h : 0 < r - (q + r * a / 2)
  · have hR : r - (q + r * a / 2) ≤ R - (q + R * a / 2) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hrR) (show 0 ≤ 1 - a / 2 by linarith)]
    refine ⟨1 - a / 2 - q, R - (q + R * a / 2), hq, ?_, ?_⟩
    · rw [max_eq_left (by linarith), abs_of_nonneg (by linarith)]
    · rw [max_eq_left h.le]; ring
  · refine ⟨0, 0, by norm_num, ?_, ?_⟩
    · rw [abs_zero]; exact le_max_right _ _
    · rw [max_eq_right (not_lt.mp h)]; ring

/-- `fR` を `G` で書く。 -/
theorem fR_eq_gQ {a1 a2 a3 r σ1 σ2 : ℝ} (hσ1 : σ1 = 1 ∨ σ1 = -1) (hσ2 : σ2 = 1 ∨ σ2 = -1) :
    fR a1 a2 a3 r σ1 σ2 = gQ a1 a2 a3 (σ1 * bR r (√(1 - a1 ^ 2)) a1)
      (σ2 * bR r (√(1 - a2 ^ 2)) a2) (bR r (√(a1 ^ 2 + a2 ^ 2)) a3) := by
  unfold fR gQ
  rcases hσ1 with rfl | rfl <;> rcases hσ2 with rfl | rfl <;> ring

/-! ## 3. 端点への帰着 -/

/-- **端点への帰着**（0 で切った式のまま）：`1 ≤ r ≤ R` で、上の端 `R` での値が符号 4 通りとも `M` 以下、
`3/4 ≤ M` なら、`r` での値も `M` 以下。向きの並びは要らない（`aᵢ ≥ 0` と単位だけ）。 -/
theorem fR_le_of_endpoint {a1 a2 a3 r R M σ1 σ2 : ℝ} (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3)
    (hu : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1) (hr1 : 1 ≤ r) (hrR : r ≤ R) (hM : 3 / 4 ≤ M)
    (hσ1 : σ1 = 1 ∨ σ1 = -1) (hσ2 : σ2 = 1 ∨ σ2 = -1)
    (hend : ∀ τ1 τ2 : ℝ, (τ1 = 1 ∨ τ1 = -1) → (τ2 = 1 ∨ τ2 = -1) → fR a1 a2 a3 R τ1 τ2 ≤ M) :
    fR a1 a2 a3 r σ1 σ2 ≤ M := by
  have a1le : a1 ≤ 1 := by nlinarith
  have a2le : a2 ≤ 1 := by nlinarith
  have a3le : a3 ≤ 1 := by nlinarith
  have e3 : √(a1 ^ 2 + a2 ^ 2) = √(1 - a3 ^ 2) := by
    rw [show a1 ^ 2 + a2 ^ 2 = 1 - a3 ^ 2 by linarith]
  rcases eq_or_lt_of_le (show (1 : ℝ) ≤ R by linarith) with hR1 | hR1
  · have : r = R := by linarith
    subst this
    exact hend σ1 σ2 hσ1 hσ2
  obtain ⟨p1, b1, hp1, hb1, s1⟩ := bR_split (r := r) (R := R) a1le (d_one_abs h1 a1le) hrR
  obtain ⟨p2, b2, hp2, hb2, s2⟩ := bR_split (r := r) (R := R) a2le (d_one_abs h2 a2le) hrR
  obtain ⟨p3, b3, hp3, hb3, s3⟩ := bR_split (r := r) (R := R) a3le (d_one_abs h3 a3le) hrR
  rw [← e3] at hb3 s3
  have hσ1s : σ1 ^ 2 = 1 := by rcases hσ1 with rfl | rfl <;> norm_num
  have hσ2s : σ2 ^ 2 = 1 := by rcases hσ2 with rfl | rfl <;> norm_num
  have hσ1a : |σ1| = 1 := by rcases hσ1 with rfl | rfl <;> norm_num
  have hσ2a : |σ2| = 1 := by rcases hσ2 with rfl | rfl <;> norm_num
  rw [fR_eq_gQ hσ1 hσ2]
  set B1 := bR r (√(1 - a1 ^ 2)) a1 with hB1
  set B2 := bR r (√(1 - a2 ^ 2)) a2 with hB2
  set B3 := bR r (√(a1 ^ 2 + a2 ^ 2)) a3 with hB3
  have hL : 0 < R - 1 := by linarith
  -- `(R − 1)·w(r) = (R − r)·P + (r − 1)·Q`
  have hsc : (R - 1) ^ 2 * gQ a1 a2 a3 (σ1 * B1) (σ2 * B2) B3 =
      gQ a1 a2 a3 ((R - r) * (σ1 * p1) + (r - 1) * (σ1 * b1))
        ((R - r) * (σ2 * p2) + (r - 1) * (σ2 * b2)) ((R - r) * p3 + (r - 1) * b3) := by
    have t1 : (R - r) * (σ1 * p1) + (r - 1) * (σ1 * b1) = (R - 1) * (σ1 * B1) := by
      linear_combination (-σ1) * s1
    have t2 : (R - r) * (σ2 * p2) + (r - 1) * (σ2 * b2) = (R - 1) * (σ2 * B2) := by
      linear_combination (-σ2) * s2
    rw [t1, t2, ← s3]
    unfold gQ; ring
  have hcv := gQ_convex hu (sub_nonneg.mpr hrR) (sub_nonneg.mpr hr1)
    (σ1 * p1) (σ2 * p2) p3 (σ1 * b1) (σ2 * b2) b3
  -- `r = 1` の側：`G(P) ≤ |P|² ≤ 3/4`
  have hP : gQ a1 a2 a3 (σ1 * p1) (σ2 * p2) p3 ≤ M := by
    have k := gQ_le_sq a1 a2 a3 (σ1 * p1) (σ2 * p2) p3
    have q1 : p1 ^ 2 ≤ 1 / 4 := sq_le_quarter hp1
    have q2 : p2 ^ 2 ≤ 1 / 4 := sq_le_quarter hp2
    have q3 : p3 ^ 2 ≤ 1 / 4 := sq_le_quarter hp3
    have z1 : (σ1 * p1) ^ 2 = p1 ^ 2 := by rw [mul_pow, hσ1s, one_mul]
    have z2 : (σ2 * p2) ^ 2 = p2 ^ 2 := by rw [mul_pow, hσ2s, one_mul]
    rw [z1, z2] at k
    linarith
  -- 上の端の側：箱の点は角の値以下
  have hQ : gQ a1 a2 a3 (σ1 * b1) (σ2 * b2) b3 ≤ M := by
    refine gQ_box hu (B1 := bR R (√(1 - a1 ^ 2)) a1) (B2 := bR R (√(1 - a2 ^ 2)) a2)
      (B3 := bR R (√(a1 ^ 2 + a2 ^ 2)) a3) ?_ ?_ hb3 ?_
    · rw [abs_mul, hσ1a, one_mul]; exact hb1
    · rw [abs_mul, hσ2a, one_mul]; exact hb2
    · intro τ1 τ2 τ3 hτ1 hτ2 hτ3
      rcases hτ3 with rfl | rfl
      · have := hend τ1 τ2 hτ1 hτ2
        rw [fR_eq_gQ hτ1 hτ2] at this
        rwa [one_mul]
      · have n1 : -τ1 = 1 ∨ -τ1 = -1 := by rcases hτ1 with rfl | rfl <;> simp
        have n2 : -τ2 = 1 ∨ -τ2 = -1 := by rcases hτ2 with rfl | rfl <;> simp
        have := hend (-τ1) (-τ2) n1 n2
        rw [fR_eq_gQ n1 n2, ← gQ_neg] at this
        have e : gQ a1 a2 a3 (τ1 * bR R (√(1 - a1 ^ 2)) a1) (τ2 * bR R (√(1 - a2 ^ 2)) a2)
            (-1 * bR R (√(a1 ^ 2 + a2 ^ 2)) a3) =
            gQ a1 a2 a3 (-(-τ1 * bR R (√(1 - a1 ^ 2)) a1)) (-(-τ2 * bR R (√(1 - a2 ^ 2)) a2))
              (-bR R (√(a1 ^ 2 + a2 ^ 2)) a3) := by
          congr 1 <;> ring
        rw [e]; exact this
  -- 組み立て：`(R − 1)² G(w) ≤ (R − 1)((R − r) M + (r − 1) M) = (R − 1)² M`
  have hsum : (R - r) + (r - 1) = R - 1 := by ring
  rw [← hsc, hsum] at hcv
  have k1 := mul_le_mul_of_nonneg_left hP (sub_nonneg.mpr hrR)
  have k2 := mul_le_mul_of_nonneg_left hQ (sub_nonneg.mpr hr1)
  have k3 : (R - 1) ^ 2 * gQ a1 a2 a3 (σ1 * B1) (σ2 * B2) B3 ≤ (R - 1) ^ 2 * M := by
    have h4 := mul_le_mul_of_nonneg_left (add_le_add k1 k2) hL.le
    have e5 : (R - 1) * ((R - r) * M + (r - 1) * M) = (R - 1) ^ 2 * M := by ring
    rw [e5] at h4
    exact le_trans hcv h4
  exact le_of_mul_le_mul_left k3 (by positivity)

/-- 狭義の形：上の端で符号 4 通りとも `< 1` なら、`[1, R]` のどの `r` でも `< 1`。 -/
theorem fR_lt_one_of_endpoint {a1 a2 a3 r R σ1 σ2 : ℝ} (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3)
    (hu : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1) (hr1 : 1 ≤ r) (hrR : r ≤ R)
    (hσ1 : σ1 = 1 ∨ σ1 = -1) (hσ2 : σ2 = 1 ∨ σ2 = -1)
    (hend : ∀ τ1 τ2 : ℝ, (τ1 = 1 ∨ τ1 = -1) → (τ2 = 1 ∨ τ2 = -1) → fR a1 a2 a3 R τ1 τ2 < 1) :
    fR a1 a2 a3 r σ1 σ2 < 1 := by
  have i1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have i2 : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  set M := max (3 / 4) (max (max (fR a1 a2 a3 R 1 1) (fR a1 a2 a3 R 1 (-1)))
    (max (fR a1 a2 a3 R (-1) 1) (fR a1 a2 a3 R (-1) (-1)))) with hMd
  have hM1 : M < 1 := by
    rw [hMd]
    exact max_lt (by norm_num) (max_lt (max_lt (hend 1 1 i1 i1) (hend 1 (-1) i1 i2))
      (max_lt (hend (-1) 1 i2 i1) (hend (-1) (-1) i2 i2)))
  refine lt_of_le_of_lt (fR_le_of_endpoint (M := M) h1 h2 h3 hu hr1 hrR (le_max_left _ _) hσ1 hσ2
    ?_) hM1
  intro τ1 τ2 hτ1 hτ2
  rw [hMd]
  rcases hτ1 with rfl | rfl <;> rcases hτ2 with rfl | rfl
  · exact le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
  · exact le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
  · exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  · exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))

/-! ## 4. `r = 1.705` の 2 次元の木と、区間 `[1, 341/200]` の主張 -/

/-- 上の端 `r* = rTop / D`（`341/200` 以上、差は `2^-40` 未満）。 -/
def rStar : ℝ := (rTop : ℝ) / (D : ℝ)

theorem rStar_ge : (341 / 200 : ℝ) ≤ rStar := by
  unfold rStar
  rw [le_div_iff₀ D_pos]
  norm_num [rTop, D]

/-- **2 次元の木**：上の端 `r*` の 1 点で、並べた向きの側面の主張（`chk_root2`）。 -/
theorem side_top {a1 a2 a3 σ1 σ2 : ℝ} (h0 : 0 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3)
    (hu : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1)
    (hσ1 : σ1 = 1 ∨ σ1 = -1) (hσ2 : σ2 = 1 ∨ σ2 = -1) : fR a1 a2 a3 rStar σ1 σ2 < 1 := by
  refine chk_sound 19 root2 chk_root2 a1 a2 rStar ?_ a3 σ1 σ2 h0 h12 h23 hu hσ1 hσ2
  have hD : (D : ℝ) = 1099511627776 := by norm_num [D]
  have q1 : a1 ^ 2 ≤ 1 / 3 := by nlinarith
  have q2 : a2 ^ 2 ≤ 1 / 2 := by nlinarith
  have h2 : 0 ≤ a2 := by linarith
  have er : (D : ℝ) * rStar = (rTop : ℝ) := by
    unfold rStar; field_simp [D_pos.ne']
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp only [root2, hD]; push_cast; positivity
  · simp only [root2, hD]; push_cast; nlinarith
  · simp only [root2, hD]; push_cast; positivity
  · simp only [root2, hD]; push_cast; nlinarith
  · simp only [root2]; rw [er]
  · simp only [root2]; rw [er]

/-- **並べた向きの側面の主張、上の端 1.705**（端点への帰着 + 2 次元の木）：
`0 ≤ a₁ ≤ a₂ ≤ a₃`、`|a| = 1`、`1 ≤ r ≤ 341/200`、`σ = ±1` なら `F < 1`。 -/
theorem side_sorted_1705 {a1 a2 a3 r σ1 σ2 : ℝ} (h0 : 0 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3)
    (hu : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1) (hr1 : 1 ≤ r) (hr2 : r ≤ 341 / 200)
    (hσ1 : σ1 = 1 ∨ σ1 = -1) (hσ2 : σ2 = 1 ∨ σ2 = -1) : fR a1 a2 a3 r σ1 σ2 < 1 :=
  fR_lt_one_of_endpoint h0 (by linarith) (by linarith) hu hr1 (le_trans hr2 rStar_ge) hσ1 hσ2
    (fun _ _ hτ1 hτ2 => side_top h0 h12 h23 hu hτ1 hτ2)

end

#print axioms fR_le_of_endpoint
#print axioms side_top
#print axioms side_sorted_1705

end PackLean.TS1
