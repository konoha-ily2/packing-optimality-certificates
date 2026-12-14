import PackLean.NS5L.Centre

/-!
# NS5L：幅の谷の補題（連続族の件 pr5l3・ap12 の近傍、2026-12-07、課題 NS5Lp5）

設計 `plan/NS5L_design.md` 31.1・31.2 節。駒 `K` の幅が向き `d` で `w`、`d` のまわりで 1 次で増える（増え方の
下限 `κ`）なら、`d` から角 `arccos c` の内側の全部の向きで幅は `w` 以上（`w²(1 − c) ≤ κ²(1 + c)`）。
したがって辺 `s < w` の容器に入る置き方では、回転のどの行 `r` も `|⟨r, d⟩| < c`。
面も像も根も使わない（駒 1 個と回転の 1 行だけ）。

* `valley_num`：数の部分。
* `ValleyH K d w κ`：仮定の形（`d` に直交するどの `t` にも、`⟨d, p − q⟩ = w`・`⟨t, p − q⟩ ≥ κ‖t‖` の 2 点）。
* `width_valley`：単位の `r` で `⟨r, d⟩ ≥ c` なら `⟨r, p − q⟩ ≥ w` の 2 点がある。
* `not_fits_of_valley`：置き方へ。`g '' K ⊆ s • cube`・`s < w` なら `|Σⱼ R i j · dⱼ| < c`。
* `prism_valleyH`・`prism_axis_tube`：角柱の軸（`d = e₂`、`w = L`、`κ = 2 inr m`、内接円の上の点の組）。
* `valleyH_cap`：駒を y 軸のまわりに回した座標（ふたの木、`p = (y₂, y₁, −y₀)`）へ移す。

後半（ap12 の帯）は別の課題。
-/

namespace PackLean.NS5L

open Real PackLean.Formal Finset
open scoped Pointwise

noncomputable section

/-- **谷の補題の数の部分。** -/
theorem valley_num {w κ x y c : ℝ} (hw : 0 ≤ w) (hκ : 0 ≤ κ) (hy : 0 ≤ y)
    (hxy : x ^ 2 + y ^ 2 = 1) (hc : c ≤ x) (h : w ^ 2 * (1 - c) ≤ κ ^ 2 * (1 + c)) :
    w ≤ x * w + y * κ := by
  have hx1 : x ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg (x - 1)]
  have hin : 0 ≤ κ ^ 2 * (1 + x) - w ^ 2 * (1 - x) := by
    nlinarith [mul_nonneg (add_nonneg (sq_nonneg κ) (sq_nonneg w)) (sub_nonneg.2 hc)]
  have hid : (y * κ) ^ 2 - (w * (1 - x)) ^ 2 = (1 - x) * (κ ^ 2 * (1 + x) - w ^ 2 * (1 - x)) := by
    linear_combination κ ^ 2 * hxy
  have hsq : (w * (1 - x)) ^ 2 ≤ (y * κ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hx1) hin]
  have hA : 0 ≤ y * κ := mul_nonneg hy hκ
  have hBA : w * (1 - x) ≤ y * κ := by
    by_contra hlt
    push_neg at hlt
    nlinarith [mul_pos (sub_pos.2 hlt) (lt_of_le_of_lt hA hlt), mul_nonneg hA (sub_pos.2 hlt).le]
  have e : w * (1 - x) = w - x * w := by ring
  linarith

/-- **谷の仮定。** `d` に直交するどの `t` にも、`K` の 2 点 `p`・`q` で `⟨d, p − q⟩ = w` かつ
`⟨t, p − q⟩ ≥ κ‖t‖` となるものがある。 -/
def ValleyH (K : Set E3) (d : Fin 3 → ℝ) (w κ : ℝ) : Prop :=
  ∀ t : Fin 3 → ℝ, t 0 * d 0 + t 1 * d 1 + t 2 * d 2 = 0 →
    ∃ p ∈ K, ∃ q ∈ K, d 0 * (p 0 - q 0) + d 1 * (p 1 - q 1) + d 2 * (p 2 - q 2) = w ∧
      κ * √(t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2)
        ≤ t 0 * (p 0 - q 0) + t 1 * (p 1 - q 1) + t 2 * (p 2 - q 2)

/-- **幅の谷の補題。** 単位の `r` で `⟨r, d⟩ ≥ c` なら、`K` の 2 点で `⟨r, p − q⟩ ≥ w`。 -/
theorem width_valley {K : Set E3} {d : Fin 3 → ℝ} {w κ c : ℝ} (hV : ValleyH K d w κ)
    (hd : d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 = 1) (hw : 0 ≤ w) (hκ : 0 ≤ κ)
    (h : w ^ 2 * (1 - c) ≤ κ ^ 2 * (1 + c)) (r : Fin 3 → ℝ)
    (hr : r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 = 1) (hc : c ≤ r 0 * d 0 + r 1 * d 1 + r 2 * d 2) :
    ∃ p ∈ K, ∃ q ∈ K, w ≤ r 0 * (p 0 - q 0) + r 1 * (p 1 - q 1) + r 2 * (p 2 - q 2) := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = r 0 * d 0 + r 1 * d 1 + r 2 * d 2 := ⟨_, rfl⟩
  rw [← hx] at hc
  have hort : (r 0 - x * d 0) * d 0 + (r 1 - x * d 1) * d 1 + (r 2 - x * d 2) * d 2 = 0 := by
    linear_combination (-x) * hd - hx
  obtain ⟨p, hp, q, hq, hdw, ht⟩ := hV (fun j => r j - x * d j) hort
  beta_reduce at ht
  have hS : (r 0 - x * d 0) ^ 2 + (r 1 - x * d 1) ^ 2 + (r 2 - x * d 2) ^ 2 = 1 - x ^ 2 := by
    linear_combination hr + x ^ 2 * hd + 2 * x * hx
  rw [hS] at ht
  have h0 : 0 ≤ 1 - x ^ 2 := by rw [← hS]; positivity
  have hy := Real.sqrt_nonneg (1 - x ^ 2)
  have hyy : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h0
  have hv := valley_num hw hκ hy (by linarith : x ^ 2 + √(1 - x ^ 2) ^ 2 = 1) hc h
  refine ⟨p, hp, q, hq, ?_⟩
  have e : r 0 * (p 0 - q 0) + r 1 * (p 1 - q 1) + r 2 * (p 2 - q 2)
      = ((r 0 - x * d 0) * (p 0 - q 0) + (r 1 - x * d 1) * (p 1 - q 1) + (r 2 - x * d 2) * (p 2 - q 2))
        + x * (d 0 * (p 0 - q 0) + d 1 * (p 1 - q 1) + d 2 * (p 2 - q 2)) := by ring
  rw [e, hdw]
  linarith

/-- **置き方へ。** 谷の仮定の駒が辺 `s < w` の容器に入る置き方では、回転のどの行も `|⟨Rᵢ, d⟩| < c`。 -/
theorem not_fits_of_valley {K : Set E3} {d : Fin 3 → ℝ} {w κ c s : ℝ} (hV : ValleyH K d w κ)
    (hd : d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 = 1) (hκ : 0 ≤ κ) (h : w ^ 2 * (1 - c) ≤ κ ^ 2 * (1 + c))
    (hs0 : 0 ≤ s) (hs : s < w) (g : Motion) (hin : g '' K ⊆ s • cube) (i : Fin 3) :
    |rotMat g i 0 * d 0 + rotMat g i 1 * d 1 + rotMat g i 2 * d 2| < c := by
  have hw : 0 ≤ w := by linarith
  have key : ∀ p ∈ K, ∀ q ∈ K, rotMat g i 0 * (p 0 - q 0) + rotMat g i 1 * (p 1 - q 1)
      + rotMat g i 2 * (p 2 - q 2) ≤ s := by
    intro p hp q hq
    have ap := abs_le_of_mem_smul_cube hs0 (hin ⟨p, hp, rfl⟩) i
    have aq := abs_le_of_mem_smul_cube hs0 (hin ⟨q, hq, rfl⟩) i
    rw [motion_apply_coord] at ap aq
    simp only [Fin.sum_univ_three] at ap aq
    rw [abs_le] at ap aq
    linarith [ap.2, aq.1]
  have hrow := rotMat_row_sq g i
  by_contra hcon
  rw [not_lt] at hcon
  rcases le_abs'.1 hcon with h1 | h1
  · have hr' : (-rotMat g i 0) ^ 2 + (-rotMat g i 1) ^ 2 + (-rotMat g i 2) ^ 2 = 1 := by
      linear_combination hrow
    have hc' : c ≤ -rotMat g i 0 * d 0 + -rotMat g i 1 * d 1 + -rotMat g i 2 * d 2 := by linarith
    obtain ⟨p, hp, q, hq, hpq⟩ := width_valley hV hd hw hκ h (fun j => -rotMat g i j) hr' hc'
    beta_reduce at hpq
    have := key q hq p hp
    linarith
  · obtain ⟨p, hp, q, hq, hpq⟩ := width_valley hV hd hw hκ h (fun j => rotMat g i j) hrow h1
    beta_reduce at hpq
    have := key p hp q hq
    linarith

/-! ## 角柱の軸 -/

theorem e2_0 : (![0, 0, 1] : Fin 3 → ℝ) 0 = 0 := rfl
theorem e2_1 : (![0, 0, 1] : Fin 3 → ℝ) 1 = 0 := rfl
theorem e2_2 : (![0, 0, 1] : Fin 3 → ℝ) 2 = 1 := rfl
theorem e0_0 : (![1, 0, 0] : Fin 3 → ℝ) 0 = 1 := rfl
theorem e0_1 : (![1, 0, 0] : Fin 3 → ℝ) 1 = 0 := rfl
theorem e0_2 : (![1, 0, 0] : Fin 3 → ℝ) 2 = 0 := rfl

/-- **角柱の軸の谷。** `d = e₂`、幅 `L`、増え方 `2 inr m`（内接円の上の向かい合う 2 点、高さ `±L/2`）。 -/
theorem prism_valleyH {m : ℕ} (hm : 3 ≤ m) {L : ℝ} (hL : 0 ≤ L) :
    ValleyH (prism m L) ![0, 0, 1] L (2 * inr m) := by
  intro t ht
  rw [e2_0, e2_1, e2_2] at ht
  have ht2 : t 2 = 0 := by linarith
  have hN' : √((-t 0) ^ 2 + (-t 1) ^ 2) = √(t 0 ^ 2 + t 1 ^ 2) := by rw [neg_sq, neg_sq]
  have hnn : √(t 0 ^ 2 + t 1 ^ 2) * √(t 0 ^ 2 + t 1 ^ 2) = t 0 ^ 2 + t 1 ^ 2 :=
    Real.mul_self_sqrt (by positivity)
  have hdiv : (t 0 ^ 2 + t 1 ^ 2) / √(t 0 ^ 2 + t 1 ^ 2) = √(t 0 ^ 2 + t 1 ^ 2) := by
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (t 0 ^ 2 + t 1 ^ 2)) with h | h
    · rw [← h, div_zero]
    · rw [div_eq_iff h.ne', hnn]
  have hsum : t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2 = t 0 ^ 2 + t 1 ^ 2 := by rw [ht2]; ring
  let p : E3 := !₂[-(inr m * (-t 0) / √((-t 0) ^ 2 + (-t 1) ^ 2)),
    -(inr m * (-t 1) / √((-t 0) ^ 2 + (-t 1) ^ 2)), L / 2]
  let q : E3 := !₂[-(inr m * t 0 / √(t 0 ^ 2 + t 1 ^ 2)),
    -(inr m * t 1 / √(t 0 ^ 2 + t 1 ^ 2)), -(L / 2)]
  refine ⟨p, ⟨fun k => side_of_circle hm _ (-t 0) (-t 1), ?_⟩,
    q, ⟨fun k => side_of_circle hm _ (t 0) (t 1), ?_⟩, ?_, ?_⟩
  · change |L / 2| ≤ L / 2
    rw [abs_of_nonneg (by linarith)]
  · change |-(L / 2)| ≤ L / 2
    rw [abs_neg, abs_of_nonneg (by linarith)]
  · rw [e2_0, e2_1, e2_2]
    change 0 * (p 0 - q 0) + 0 * (p 1 - q 1) + 1 * (L / 2 - -(L / 2)) = L
    ring
  · rw [hsum]
    have e : t 0 * (p 0 - q 0) + t 1 * (p 1 - q 1) + t 2 * (p 2 - q 2)
        = 2 * inr m * ((t 0 ^ 2 + t 1 ^ 2) / √(t 0 ^ 2 + t 1 ^ 2)) := by
      change t 0 * (-(inr m * (-t 0) / √((-t 0) ^ 2 + (-t 1) ^ 2))
            - -(inr m * t 0 / √(t 0 ^ 2 + t 1 ^ 2)))
          + t 1 * (-(inr m * (-t 1) / √((-t 0) ^ 2 + (-t 1) ^ 2))
            - -(inr m * t 1 / √(t 0 ^ 2 + t 1 ^ 2)))
          + t 2 * (L / 2 - -(L / 2)) = _
      rw [hN', ht2]
      ring
    rw [e, hdiv]

/-- **角柱の軸の管。** 長さ `L` の角柱が辺 `s < L` の容器に入る置き方では、駒の軸は立方体のどの軸からも
離れている：`|R i 2| < c`（`L²(1 − c) ≤ 4 (inr m)²(1 + c)`）。 -/
theorem prism_axis_tube {m : ℕ} (hm : 3 ≤ m) {L s c : ℝ} (hs0 : 0 ≤ s) (hs : s < L)
    (h : L ^ 2 * (1 - c) ≤ (2 * inr m) ^ 2 * (1 + c)) (g : Motion)
    (hin : g '' prism m L ⊆ s • cube) (i : Fin 3) : |rotMat g i 2| < c := by
  have hd : (![0, 0, 1] : Fin 3 → ℝ) 0 ^ 2 + (![0, 0, 1] : Fin 3 → ℝ) 1 ^ 2
      + (![0, 0, 1] : Fin 3 → ℝ) 2 ^ 2 = 1 := by rw [e2_0, e2_1, e2_2]; norm_num
  have := not_fits_of_valley (prism_valleyH hm (by linarith)) hd (by linarith [inr_pos hm]) h
    hs0 hs g hin i
  rw [e2_0, e2_1, e2_2] at this
  have e : rotMat g i 0 * 0 + rotMat g i 1 * 0 + rotMat g i 2 * 1 = rotMat g i 2 := by ring
  rwa [e] at this

/-! ## 駒を回した座標（ふたの木）へ -/

/-- 谷の仮定を、駒を y 軸のまわりに回した駒 `K'`（`K` の点 `y` に `K'` の点 `(y₂, y₁, −y₀)`）へ移す。
軸 `e₂` は `e₀` になる。 -/
theorem valleyH_cap {K K' : Set E3} {w κ : ℝ} (hV : ValleyH K ![0, 0, 1] w κ)
    (hK : ∀ y ∈ K, ∃ p ∈ K', p 0 = y 2 ∧ p 1 = y 1 ∧ p 2 = -y 0) :
    ValleyH K' ![1, 0, 0] w κ := by
  intro t ht
  rw [e0_0, e0_1, e0_2] at ht
  have ht0 : t 0 = 0 := by linarith
  have a0 : (![-t 2, t 1, t 0] : Fin 3 → ℝ) 0 = -t 2 := rfl
  have a1 : (![-t 2, t 1, t 0] : Fin 3 → ℝ) 1 = t 1 := rfl
  have a2 : (![-t 2, t 1, t 0] : Fin 3 → ℝ) 2 = t 0 := rfl
  obtain ⟨y, hy, z, hz, hdw, hyz⟩ := hV ![-t 2, t 1, t 0] (by
    rw [a0, a1, a2, e2_0, e2_1, e2_2]; linarith)
  rw [e2_0, e2_1, e2_2] at hdw
  rw [a0, a1, a2] at hyz
  obtain ⟨p, hp, p0, p1, p2⟩ := hK y hy
  obtain ⟨q, hq, q0, q1, q2⟩ := hK z hz
  refine ⟨p, hp, q, hq, ?_, ?_⟩
  · rw [e0_0, e0_1, e0_2, p0, q0]
    linarith
  · have e : t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2 = (-t 2) ^ 2 + t 1 ^ 2 + t 0 ^ 2 := by ring
    rw [e, p0, p1, p2, q0, q1, q2]
    linarith

/-- `not_fits_of_valley` の `d = e₀` の形：`|R i 0| < c`。 -/
theorem axis0_tube {K : Set E3} {w κ c s : ℝ} (hV : ValleyH K ![1, 0, 0] w κ) (hκ : 0 ≤ κ)
    (h : w ^ 2 * (1 - c) ≤ κ ^ 2 * (1 + c)) (hs0 : 0 ≤ s) (hs : s < w) (g : Motion)
    (hin : g '' K ⊆ s • cube) (i : Fin 3) : |rotMat g i 0| < c := by
  have hd : (![1, 0, 0] : Fin 3 → ℝ) 0 ^ 2 + (![1, 0, 0] : Fin 3 → ℝ) 1 ^ 2
      + (![1, 0, 0] : Fin 3 → ℝ) 2 ^ 2 = 1 := by rw [e0_0, e0_1, e0_2]; norm_num
  have := not_fits_of_valley hV hd hκ h hs0 hs g hin i
  rw [e0_0, e0_1, e0_2] at this
  have e : rotMat g i 0 * 1 + rotMat g i 1 * 0 + rotMat g i 2 * 0 = rotMat g i 0 := by ring
  rwa [e] at this

end

end PackLean.NS5L
