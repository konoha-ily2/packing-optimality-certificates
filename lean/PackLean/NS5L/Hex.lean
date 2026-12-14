import PackLean.NS5L.CapHex
import PackLean.NS5L.TypeM
import PackLean.NS5L.StackUpper

/-!
# NS5L 段 3：正六角柱（m = 6）の部品（2026-12-04、設計 `plan/NS5L_design.md` 17.8 節の手順 4・5）

- `trig6`：側面の法線の `10⁴` 倍の挟み込みの表（`export_tree.py` の `trig_table(6)` と同じ）。
- `inr6_ge`・`inr6_le`：`inr 6 = √3/2 ≈ 0.866025`（`CapHex.inr6`）の挟み込み。
- `prism6_not_fitsRefl_of_tree`：`TypeM.prism_not_fitsRefl_of_tree` の写しで、ふたの仮定
  （`L ≤ 17/10·inr m`）を `CapHex.prism6_not_fitsRefl_two_of_side0`（`cap_face_hex`、`L ≤ 3/2`）に替えたもの。
  `TypeM.lean` は直さない。
- `prism6_fits_two_stack`：上界。`4 ∤ 6` なので `StackUpper.prism_fits_two_stack` は使えない。面 0・3 から
  `|y₀| ≤ √3/2`、面 1 と 2（4 と 5）を足して `|y₁| ≤ 1`。`1 ≤ L` なら並進 `(0, 0, ∓L/2)` で辺 `2L` の立方体に 2 個。
`CapHex.lean` の √3 の幅は `sqrt3_bounds_hex`（12/05 NS5Lf2 で `Dodec.sqrt3_bounds` との名前の重なりを避けて改名）。
-/

namespace PackLean.NS5L

open Real PackLean.Formal
open PackLean.NS5L.Core
open scoped Pointwise

/-- 法線の挟み込みの表（`10⁴` 倍、下・上）。 -/
def cl6 : Fin 6 → ℤ := ![10000, 5000, -5000, -10000, -5000, 5000]
def cu6 : Fin 6 → ℤ := ![10000, 5000, -5000, -10000, -5000, 5000]
def sl6 : Fin 6 → ℤ := ![0, 8660, 8660, 0, -8661, -8661]
def su6 : Fin 6 → ℤ := ![0, 8661, 8661, 0, -8660, -8660]

theorem trig6 : TrigTab 6 cl6 cu6 sl6 su6 := by
  intro k
  have hang : 2 * π * ((k : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = ((k : ℕ) : ℝ) * (π / 3) := by push_cast; ring
  rw [hang]
  obtain ⟨l3, u3⟩ := sqrt3_bounds_hex
  fin_cases k <;> simp [cl6, cu6, sl6, su6]
  · norm_num; constructor <;> linarith
  · rw [show (2 : ℝ) * (π / 3) = π - π / 3 by ring, cos_pi_sub, sin_pi_sub, cos_pi_div_three,
      sin_pi_div_three]
    norm_num; constructor <;> linarith
  · rw [show (3 : ℝ) * (π / 3) = π by ring]; simp
  · rw [show (4 : ℝ) * (π / 3) = π / 3 + π by ring, cos_add_pi, sin_add_pi, cos_pi_div_three,
      sin_pi_div_three]
    norm_num; constructor <;> linarith
  · rw [show (5 : ℝ) * (π / 3) = 2 * π - π / 3 by ring, cos_two_pi_sub, sin_two_pi_sub,
      cos_pi_div_three, sin_pi_div_three]
    norm_num; constructor <;> linarith

/-- `0.86602 ≤ inr 6`（`inr 6 = √3/2 ≈ 0.866025`）。 -/
theorem inr6_ge : (86602 : ℝ) / 100000 ≤ inr 6 := by
  rw [inr6]
  have hs := sqrt3_sq
  have h0 := Real.sqrt_nonneg 3
  nlinarith

theorem inr6_le : inr 6 ≤ (86603 : ℝ) / 100000 := by
  rw [inr6]
  have hs := sqrt3_sq
  have h0 := Real.sqrt_nonneg 3
  nlinarith

/-- **正六角柱の下界（鏡映込み）。** `TypeM.prism_not_fitsRefl_of_tree` の写しで、ふたは `cap_face_hex`
（`L ≤ 3/2`）。箱の木が受理され、点が `ptOk` の検査に合格し、立方体の回転が `symOk` の検査に合格すれば、
`prism 6 (Lnum/Lden)` 2 個は辺 `s < 2L` の立方体に入らない。 -/
theorem prism6_not_fitsRefl_of_tree {cl cu sl su : Fin 6 → ℤ}
    (ht : TrigTab 6 cl cu sl su) {r4 Lnum Lden : ℤ} (hr4 : (r4 : ℝ) / 10000 ≤ inr 6) (hLd : 0 < Lden)
    {s : ℝ} (hL : 0 < (Lnum : ℝ) / Lden) (hL2 : (Lnum : ℝ) / Lden ≤ 3 / 2) (hs0 : 0 ≤ s)
    (hs : s < 2 * ((Lnum : ℝ) / Lden))
    (cfg : Cfg) (toks : List Tok) (hrun : runOk cfg toks = true) (hden : 0 < cfg.den)
    (hD : 0 < cfg.D) (hc : (cfg.D : ℝ) * s / 2 ≤ cfg.c) (hh : (cfg.h : ℝ) ≤ cfg.D * inr 6)
    (hpts : cfg.pts.all (ptOk 6 cl cu sl su r4 Lnum Lden cfg.D) = true)
    (hnil : ptOk 6 cl cu sl su r4 Lnum Lden cfg.D [] = true)
    (hsyms : cfg.syms.all symOk = true) :
    ¬ FitsRefl (prism 6 ((Lnum : ℝ) / Lden)) cube 2 s := by
  refine prism6_not_fitsRefl_two_of_side0 hL hL2 hs0 hs (side0_of_proper (by norm_num) ?_)
  refine side0_of_tree hs0 cfg toks hrun hden hD hc hh ?_ ?_
  · intro k
    obtain ⟨x, hx, hxj⟩ := ptOk_sound ht hr4 hLd hD (all_getD (d := []) hpts hnil k)
    exact ⟨x, hx, fun j => hxj j⟩
  · intro k
    exact symOk_sound (all_getD (d := idL) hsyms (by decide +kernel) k)

noncomputable section

/-- 正六角柱の点は `|y₀| ≤ √3/2`・`|y₁| ≤ 1`（面 0・3 と、面 1＋2・面 4＋5）。 -/
theorem prism6_abs {L : ℝ} {y : E3} (hy : y ∈ prism 6 L) : |y 0| ≤ √3 / 2 ∧ |y 1| ≤ 1 := by
  have a : ∀ j : ℕ, 2 * π * (j : ℝ) / ((6 : ℕ) : ℝ) = j * (π / 3) := fun j => by push_cast; ring
  have f : ∀ k : ℕ, k < 6 → cos (k * (π / 3)) * y 0 + sin (k * (π / 3)) * y 1 ≤ √3 / 2 := by
    intro k hk
    have h := hy.1 ⟨k, hk⟩
    simp only at h
    rwa [a, inr6] at h
  have c1 : cos (π / 3) = 1 / 2 := cos_pi_div_three
  have s1 : sin (π / 3) = √3 / 2 := sin_pi_div_three
  have h0 := f 0 (by norm_num)
  have h1 := f 1 (by norm_num)
  have h2 := f 2 (by norm_num)
  have h3 := f 3 (by norm_num)
  have h4 := f 4 (by norm_num)
  have h5 := f 5 (by norm_num)
  rw [show ((0 : ℕ) : ℝ) * (π / 3) = 0 by push_cast; ring, cos_zero, sin_zero] at h0
  rw [show ((1 : ℕ) : ℝ) * (π / 3) = π / 3 by push_cast; ring, c1, s1] at h1
  rw [show ((2 : ℕ) : ℝ) * (π / 3) = π - π / 3 by push_cast; ring, cos_pi_sub, sin_pi_sub, c1, s1]
    at h2
  rw [show ((3 : ℕ) : ℝ) * (π / 3) = π by push_cast; ring, cos_pi, sin_pi] at h3
  rw [show ((4 : ℕ) : ℝ) * (π / 3) = π / 3 + π by push_cast; ring, cos_add_pi, sin_add_pi, c1, s1]
    at h4
  rw [show ((5 : ℕ) : ℝ) * (π / 3) = 2 * π - π / 3 by push_cast; ring, cos_two_pi_sub,
    sin_two_pi_sub, c1, s1] at h5
  have hr : (0 : ℝ) < √3 := by positivity
  have u1 : √3 * y 1 ≤ √3 := by linarith
  have u2 : -(√3 * y 1) ≤ √3 := by linarith
  have v1 : y 1 ≤ 1 := by nlinarith
  have v2 : -1 ≤ y 1 := by nlinarith
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨v2, v1⟩⟩

theorem gz_image_stack6 {L : ℝ} (hL1 : 1 ≤ L) {c : ℝ} (hc : |c| ≤ L / 2) :
    gz c '' prism 6 L ⊆ (2 * L) • cube := by
  rintro _ ⟨y, hy, rfl⟩
  have hL : 0 < L := by linarith
  apply mem_smul_cube (by positivity)
  intro i
  rw [gz_apply]
  obtain ⟨a0, a1⟩ := prism6_abs hy
  have h3 := sqrt3_bounds_hex
  have h2 := hy.2
  fin_cases i
  · simp only [tz]; simpa using (by linarith : |y 0| ≤ 2 * L / 2)
  · simp only [tz]; simpa using (by linarith : |y 1| ≤ 2 * L / 2)
  · simp only [tz]
    simp
    rw [abs_le] at hc h2 ⊢
    constructor <;> linarith [hc.1, hc.2, h2.1, h2.2]

/-- **正六角柱の上界：** `1 ≤ L` なら、辺 `2L` の立方体に 2 個入る（並進 `(0, 0, ∓L/2)`）。
`StackUpper.prism_fits_two_stack` の写しで、駒の座標の上界を `prism6_abs` に替えたもの。 -/
theorem prism6_fits_two_stack {L : ℝ} (hL1 : 1 ≤ L) : Fits (prism 6 L) cube 2 (2 * L) := by
  have hL : 0 < L := by linarith
  refine ⟨![gz (-(L / 2)), gz (L / 2)], fun i => ?_, fun i => ?_, fun i i2 hij => ?_⟩
  · fin_cases i <;> exact UpperG.place_proper (one_mem _) _
  · fin_cases i
    · exact gz_image_stack6 hL1 (by rw [abs_neg, abs_of_pos (by positivity)])
    · exact gz_image_stack6 hL1 (by rw [abs_of_pos (by positivity)])
  · have hlo : ∀ p ∈ gz (-(L / 2)) '' prism 6 L, Polytope.dot e2 p ≤ 0 := by
      rintro _ ⟨y, hy, rfl⟩
      rw [dot_e2, gz_apply]
      have := (abs_le.1 hy.2).2
      simp [tz]; linarith
    have hhi : ∀ p ∈ gz (L / 2) '' prism 6 L, 0 ≤ Polytope.dot e2 p := by
      rintro _ ⟨y, hy, rfl⟩
      rw [dot_e2, gz_apply]
      have := (abs_le.1 hy.2).1
      simp [tz]; linarith
    have hd := UpperG.disjoint_of_plane e2_ne _ _ hlo hhi
    fin_cases i <;> fin_cases i2
    · exact absurd rfl hij
    · exact hd
    · exact hd.symm
    · exact absurd rfl hij

end

end PackLean.NS5L
