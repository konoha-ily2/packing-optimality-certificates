import PackLean.NS5L.Anti

/-!
# NS5L 段 3：点が `apK m`（面 0 を x 軸に向けた反角柱）に入ることの整数の検査（2026-12-04）

設計 `plan/NS5L_design.md` 16 節。点 `p / D`（分母 `D` の整数 3 個）について、`y = Q p` を区間で求め
（`Q` の成分 `a`・`b` は `W` 倍の整数の区間）、上下の面 `|y₂| ≤ h/2` と三角形 `2m` 枚 `apF m j y ≤ apB m` を
区間の演算で確かめる（`apPtOk`）。`apPtOk_sound` がその健全性。表（`a, b, h, R−ρ` の区間、`apB` の下界、
`cos(jπ/m)`・`sin(jπ/m)` の区間）は件ごとに実数で示す。
-/

namespace PackLean.NS5L

open Real PackLean.Formal
open PackLean.NS5L.Core
open PackLean.Formal.PolyLP (M3 mv mv_apply)

/-- 区間の積。 -/
def ivMul (I J : Iv) : Iv := ⟨mulLo I J, mulHi I J⟩

/-- 表の既定の値。 -/
def ivZ2 : Iv × Iv := (⟨0, 0⟩, ⟨0, 0⟩)

/-- 三角形 `j` の検査（`Y0`・`Y1`・`Y2` は `D W y` の区間）。 -/
def apFaceOk (W D : ℤ) (H C : Iv) (Blo : ℤ) (cs : List (Iv × Iv)) (Y0 Y1 Y2 : Iv) (j : ℕ) : Bool :=
  decide (mulHi H ((ivMul (cs.getD j ivZ2).1 Y0).add (ivMul (cs.getD j ivZ2).2 Y1))
    + (if j % 2 = 1 then W * mulHi C Y2 else -(W * mulLo C Y2)) ≤ W * W * D * Blo)

/-- 点 `p / D` が `apK m` に入ることの整数の検査（`n = 2m`）。 -/
def apPtOk (W D : ℤ) (A Bb H C : Iv) (Blo : ℤ) (cs : List (Iv × Iv)) (n : ℕ) (p : List ℤ) : Bool :=
  decide (2 * ((Bb.scale (-p.getD 0 0)).add (A.scale (p.getD 2 0))).hi ≤ D * H.lo) &&
  decide (-(D * H.lo) ≤ 2 * ((Bb.scale (-p.getD 0 0)).add (A.scale (p.getD 2 0))).lo) &&
  (List.range n).all (apFaceOk W D H C Blo cs ((A.scale (p.getD 0 0)).add (Bb.scale (p.getD 2 0)))
    ⟨W * p.getD 1 0, W * p.getD 1 0⟩ ((Bb.scale (-p.getD 0 0)).add (A.scale (p.getD 2 0))))

noncomputable section

theorem ivMem_mul {x y : ℝ} {I J : Iv} (hx : IvMem x I) (hy : IvMem y J) :
    IvMem (x * y) (ivMul I J) :=
  ⟨mulLo_le hx hy, le_mulHi hx hy⟩

theorem mv_apQ (m : ℕ) (x : E3) :
    (mv (apQ m) x) 0 = apA m * x 0 + apBb m * x 2 ∧ (mv (apQ m) x) 1 = x 1 ∧
      (mv (apQ m) x) 2 = -apBb m * x 0 + apA m * x 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [apQ, Fin.sum_univ_three]

/-- 表の仮定。 -/
structure ApTabOk (m : ℕ) (W : ℤ) (A Bb H C : Iv) (Blo : ℤ) (cs : List (Iv × Iv)) : Prop where
  hA : IvMem (W * apA m) A
  hB : IvMem (W * apBb m) Bb
  hH : IvMem (W * antiH m) H
  hC : IvMem (W * (circR m - inr m)) C
  hBlo : (Blo : ℝ) ≤ W * apB m
  hcs : ∀ j < 2 * m, IvMem (W * cos (π * j / m)) (cs.getD j ivZ2).1 ∧
    IvMem (W * sin (π * j / m)) (cs.getD j ivZ2).2

theorem neg_one_pow_succ_of_mod (j : ℕ) :
    ((-1 : ℝ)) ^ (j + 1) = if j % 2 = 1 then 1 else -1 := by
  split_ifs with h
  · exact Even.neg_one_pow (by rw [Nat.even_add_one, Nat.not_even_iff_odd, Nat.odd_iff]; exact h)
  · exact Odd.neg_one_pow (by
      rw [Nat.odd_add_one, Nat.not_odd_iff_even, Nat.even_iff]; omega)

/-- **点の検査の健全性。** -/
theorem apPtOk_sound {m : ℕ} {W D : ℤ} (hW : 0 < W) (hD : 0 < D) {A Bb H C : Iv} {Blo : ℤ}
    {cs : List (Iv × Iv)} (ht : ApTabOk m W A Bb H C Blo cs) {p : List ℤ}
    (h : apPtOk W D A Bb H C Blo cs (2 * m) p = true) :
    ∃ x ∈ apK m, ∀ j : Fin 3, (D : ℝ) * x j = ((p.getD j.val 0 : ℤ) : ℝ) := by
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  set p0 := p.getD 0 0
  set p1 := p.getD 1 0
  set p2 := p.getD 2 0
  let x : E3 := WithLp.toLp 2 (fun j => ((p.getD j.val 0 : ℤ) : ℝ) / D)
  have hx0 : (D : ℝ) * x 0 = p0 := by show (D : ℝ) * (((p0 : ℤ) : ℝ) / D) = _; field_simp
  have hx1 : (D : ℝ) * x 1 = p1 := by show (D : ℝ) * (((p1 : ℤ) : ℝ) / D) = _; field_simp
  have hx2 : (D : ℝ) * x 2 = p2 := by show (D : ℝ) * (((p2 : ℤ) : ℝ) / D) = _; field_simp
  refine ⟨x, ?_, fun j => by show (D : ℝ) * (((p.getD j.val 0 : ℤ) : ℝ) / D) = _; field_simp⟩
  set y := mv (apQ m) x with hy
  obtain ⟨e0, e1, e2⟩ := mv_apQ m x
  -- 区間
  set Y0 : Iv := (A.scale p0).add (Bb.scale p2)
  set Y1 : Iv := ⟨W * p1, W * p1⟩
  set Y2 : Iv := (Bb.scale (-p0)).add (A.scale p2)
  have hY0 : IvMem ((D : ℝ) * W * y 0) Y0 := by
    have := ivMem_add (ivMem_scale p0 ht.hA) (ivMem_scale p2 ht.hB)
    convert this using 1
    rw [← hx0, ← hx2, e0]; ring
  have hY1 : IvMem ((D : ℝ) * W * y 1) Y1 := by
    have e : (D : ℝ) * W * y 1 = ((W * p1 : ℤ) : ℝ) := by rw [e1]; push_cast; rw [← hx1]; ring
    rw [e]; exact ⟨le_rfl, le_rfl⟩
  have hY2 : IvMem ((D : ℝ) * W * y 2) Y2 := by
    have := ivMem_add (ivMem_scale (-p0) ht.hB) (ivMem_scale p2 ht.hA)
    convert this using 1
    rw [e2]; push_cast; rw [← hx0, ← hx2]; ring
  simp only [apPtOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hc1, hc2⟩, hf⟩ := h
  have hDW : (0 : ℝ) < D * W := mul_pos hD' hW'
  have hHlo : (D : ℝ) * H.lo ≤ D * (W * antiH m) := mul_le_mul_of_nonneg_left ht.hH.1 hD'.le
  refine ⟨?_, fun j => ?_⟩
  · -- 上下の面
    have a1 : ((2 * Y2.hi : ℤ) : ℝ) ≤ ((D * H.lo : ℤ) : ℝ) := by exact_mod_cast hc1
    have a2 : ((-(D * H.lo) : ℤ) : ℝ) ≤ ((2 * Y2.lo : ℤ) : ℝ) := by exact_mod_cast hc2
    push_cast at a1 a2
    have b1 := hY2.1
    have b2 := hY2.2
    rw [abs_le]
    constructor
    · have : (D * W) * (-(antiH m / 2)) ≤ (D * W) * y 2 := by nlinarith
      exact le_of_mul_le_mul_left this hDW
    · have : (D * W) * y 2 ≤ (D * W) * (antiH m / 2) := by nlinarith
      exact le_of_mul_le_mul_left this hDW
  · -- 三角形 j
    have hj := j.isLt
    have hfj := hf j hj
    obtain ⟨hcj, hsj⟩ := ht.hcs j hj
    simp only [apFaceOk, decide_eq_true_eq] at hfj
    set I := (ivMul (cs.getD (j : ℕ) ivZ2).1 Y0).add (ivMul (cs.getD (j : ℕ) ivZ2).2 Y1)
    have hI : IvMem ((W * cos (π * (j : ℕ) / m)) * ((D : ℝ) * W * y 0)
        + (W * sin (π * (j : ℕ) / m)) * ((D : ℝ) * W * y 1)) I :=
      ivMem_add (ivMem_mul hcj hY0) (ivMem_mul hsj hY1)
    have t1 := le_mulHi ht.hH hI
    have hS := ivMem_mul ht.hC hY2
    have hsg := neg_one_pow_succ_of_mod (j : ℕ)
    have t2 : (W : ℝ) * ((-1) ^ ((j : ℕ) + 1) * ((W * (circR m - inr m)) * ((D : ℝ) * W * y 2)))
        ≤ ((if (j : ℕ) % 2 = 1 then W * mulHi C Y2 else -(W * mulLo C Y2) : ℤ) : ℝ) := by
      rw [hsg]
      split_ifs
      · push_cast; rw [one_mul]; exact mul_le_mul_of_nonneg_left hS.2 hW'.le
      · push_cast
        have := mul_le_mul_of_nonneg_left (show ((mulLo C Y2 : ℤ) : ℝ) ≤ _ from hS.1) hW'.le
        linarith
    have hfjR : ((mulHi H I + (if (j : ℕ) % 2 = 1 then W * mulHi C Y2 else -(W * mulLo C Y2)) : ℤ) : ℝ)
        ≤ ((W * W * D * Blo : ℤ) : ℝ) := by exact_mod_cast hfj
    push_cast at hfjR t2
    have hB3 : (W : ℝ) * W * D * Blo ≤ W * W * D * (W * apB m) :=
      mul_le_mul_of_nonneg_left ht.hBlo (by positivity)
    have hsum : (W : ℝ) ^ 3 * D * apF m j y
        = (W * antiH m) * ((W * cos (π * (j : ℕ) / m)) * ((D : ℝ) * W * y 0)
          + (W * sin (π * (j : ℕ) / m)) * ((D : ℝ) * W * y 1))
          + W * ((-1) ^ ((j : ℕ) + 1) * ((W * (circR m - inr m)) * ((D : ℝ) * W * y 2))) := by
      unfold apF; ring
    have hW3 : (0 : ℝ) < (W : ℝ) ^ 3 * D := by positivity
    have : ((W : ℝ) ^ 3 * D) * apF m j y ≤ ((W : ℝ) ^ 3 * D) * apB m := by
      rw [hsum]; nlinarith
    exact le_of_mul_le_mul_left this hW3

end

end PackLean.NS5L
