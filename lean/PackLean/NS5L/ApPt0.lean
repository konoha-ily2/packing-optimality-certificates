import PackLean.NS5L.ApPt

/-!
# NS5L：点が `antiprism m`（駒の座標のまま）に入ることの整数の検査（2026-12-07、課題 NS5Lap）

`ApPt.lean` の `apPtOk` は面 0 を x 軸に向けた `apK m` の点の検査（枠の回転 `Q` つき）。幅の型の木
（ap8、葉は D・T・W だけ）は駒の座標のまま歩くので、`Q` なしの写しを置く。三角形の検査 `apFaceOk` は
そのまま使い、`D W y` の区間が 1 点（`W p`）になるだけ。表の倍率 `W` は件ごと（ap8 は `10⁶`）。
-/

namespace PackLean.NS5L

open Real PackLean.Formal
open PackLean.NS5L.Core

/-- 点 `p / D` が `antiprism m` に入ることの整数の検査（`n = 2m`）。 -/
def apPtOk0 (W D : ℤ) (H C : Iv) (Blo : ℤ) (cs : List (Iv × Iv)) (n : ℕ) (p : List ℤ) : Bool :=
  decide (2 * (W * p.getD 2 0) ≤ D * H.lo) && decide (-(D * H.lo) ≤ 2 * (W * p.getD 2 0)) &&
  (List.range n).all (apFaceOk W D H C Blo cs ⟨W * p.getD 0 0, W * p.getD 0 0⟩
    ⟨W * p.getD 1 0, W * p.getD 1 0⟩ ⟨W * p.getD 2 0, W * p.getD 2 0⟩)

noncomputable section

/-- 表の仮定（`ApTabOk` から枠の回転の 2 つを除いたもの）。 -/
structure ApTab0 (m : ℕ) (W : ℤ) (H C : Iv) (Blo : ℤ) (cs : List (Iv × Iv)) : Prop where
  hH : IvMem (W * antiH m) H
  hC : IvMem (W * (circR m - inr m)) C
  hBlo : (Blo : ℝ) ≤ W * apB m
  hcs : ∀ j < 2 * m, IvMem (W * cos (π * j / m)) (cs.getD j ivZ2).1 ∧
    IvMem (W * sin (π * j / m)) (cs.getD j ivZ2).2

/-- **点の検査の健全性（駒の座標のまま）。** -/
theorem apPtOk0_sound {m : ℕ} {W D : ℤ} (hW : 0 < W) (hD : 0 < D) {H C : Iv} {Blo : ℤ}
    {cs : List (Iv × Iv)} (ht : ApTab0 m W H C Blo cs) {p : List ℤ}
    (h : apPtOk0 W D H C Blo cs (2 * m) p = true) :
    ∃ x ∈ antiprism m, ∀ j : Fin 3, (D : ℝ) * x j = ((p.getD j.val 0 : ℤ) : ℝ) := by
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  set p0 := p.getD 0 0
  set p1 := p.getD 1 0
  set p2 := p.getD 2 0
  let x : E3 := WithLp.toLp 2 (fun j => ((p.getD j.val 0 : ℤ) : ℝ) / D)
  have hx0 : (D : ℝ) * x 0 = p0 := by change (D : ℝ) * (((p0 : ℤ) : ℝ) / D) = _; field_simp
  have hx1 : (D : ℝ) * x 1 = p1 := by change (D : ℝ) * (((p1 : ℤ) : ℝ) / D) = _; field_simp
  have hx2 : (D : ℝ) * x 2 = p2 := by change (D : ℝ) * (((p2 : ℤ) : ℝ) / D) = _; field_simp
  refine ⟨x, ?_, fun j => by change (D : ℝ) * (((p.getD j.val 0 : ℤ) : ℝ) / D) = _; field_simp⟩
  set Y0 : Iv := ⟨W * p0, W * p0⟩
  set Y1 : Iv := ⟨W * p1, W * p1⟩
  set Y2 : Iv := ⟨W * p2, W * p2⟩
  have hY0 : IvMem ((D : ℝ) * W * x 0) Y0 := by
    have e : (D : ℝ) * W * x 0 = ((W * p0 : ℤ) : ℝ) := by push_cast; rw [← hx0]; ring
    rw [e]; exact ⟨le_rfl, le_rfl⟩
  have hY1 : IvMem ((D : ℝ) * W * x 1) Y1 := by
    have e : (D : ℝ) * W * x 1 = ((W * p1 : ℤ) : ℝ) := by push_cast; rw [← hx1]; ring
    rw [e]; exact ⟨le_rfl, le_rfl⟩
  have hY2 : IvMem ((D : ℝ) * W * x 2) Y2 := by
    have e : (D : ℝ) * W * x 2 = ((W * p2 : ℤ) : ℝ) := by push_cast; rw [← hx2]; ring
    rw [e]; exact ⟨le_rfl, le_rfl⟩
  simp only [apPtOk0, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hc1, hc2⟩, hf⟩ := h
  have hDW : (0 : ℝ) < D * W := mul_pos hD' hW'
  have hHlo : (D : ℝ) * H.lo ≤ D * (W * antiH m) := mul_le_mul_of_nonneg_left ht.hH.1 hD'.le
  refine ⟨?_, fun j => ?_⟩
  · -- 上下の面
    have a1 : ((2 * (W * p2) : ℤ) : ℝ) ≤ ((D * H.lo : ℤ) : ℝ) := by exact_mod_cast hc1
    have a2 : ((-(D * H.lo) : ℤ) : ℝ) ≤ ((2 * (W * p2) : ℤ) : ℝ) := by exact_mod_cast hc2
    push_cast at a1 a2
    have e2 : (D : ℝ) * W * x 2 = W * p2 := by rw [← hx2]; ring
    rw [abs_le]
    constructor
    · have : (D * W) * (-(antiH m / 2)) ≤ (D * W) * x 2 := by nlinarith
      exact le_of_mul_le_mul_left this hDW
    · have : (D * W) * x 2 ≤ (D * W) * (antiH m / 2) := by nlinarith
      exact le_of_mul_le_mul_left this hDW
  · -- 三角形 j
    have hj := j.isLt
    have hfj := hf j hj
    obtain ⟨hcj, hsj⟩ := ht.hcs j hj
    simp only [apFaceOk, decide_eq_true_eq] at hfj
    set I := (ivMul (cs.getD (j : ℕ) ivZ2).1 Y0).add (ivMul (cs.getD (j : ℕ) ivZ2).2 Y1)
    have hI : IvMem ((W * cos (π * (j : ℕ) / m)) * ((D : ℝ) * W * x 0)
        + (W * sin (π * (j : ℕ) / m)) * ((D : ℝ) * W * x 1)) I :=
      ivMem_add (ivMem_mul hcj hY0) (ivMem_mul hsj hY1)
    have t1 := le_mulHi ht.hH hI
    have hS := ivMem_mul ht.hC hY2
    have hsg := neg_one_pow_succ_of_mod (j : ℕ)
    have t2 : (W : ℝ) * ((-1) ^ ((j : ℕ) + 1) * ((W * (circR m - inr m)) * ((D : ℝ) * W * x 2)))
        ≤ ((if (j : ℕ) % 2 = 1 then W * mulHi C Y2 else -(W * mulLo C Y2) : ℤ) : ℝ) := by
      rw [hsg]
      split_ifs
      · push_cast; rw [one_mul]; exact mul_le_mul_of_nonneg_left hS.2 hW'.le
      · push_cast
        have := mul_le_mul_of_nonneg_left (show ((mulLo C Y2 : ℤ) : ℝ) ≤ _ from hS.1) hW'.le
        linarith
    have hfjR :
        ((mulHi H I + (if (j : ℕ) % 2 = 1 then W * mulHi C Y2 else -(W * mulLo C Y2)) : ℤ) : ℝ)
          ≤ ((W * W * D * Blo : ℤ) : ℝ) := by exact_mod_cast hfj
    push_cast at hfjR t2
    have hB3 : (W : ℝ) * W * D * Blo ≤ W * W * D * (W * apB m) :=
      mul_le_mul_of_nonneg_left ht.hBlo (by positivity)
    have hsum : (W : ℝ) ^ 3 * D * apF m j x
        = (W * antiH m) * ((W * cos (π * (j : ℕ) / m)) * ((D : ℝ) * W * x 0)
          + (W * sin (π * (j : ℕ) / m)) * ((D : ℝ) * W * x 1))
          + W * ((-1) ^ ((j : ℕ) + 1) * ((W * (circR m - inr m)) * ((D : ℝ) * W * x 2))) := by
      unfold apF; ring
    have hW3 : (0 : ℝ) < (W : ℝ) ^ 3 * D := by positivity
    have : ((W : ℝ) ^ 3 * D) * apF m j x ≤ ((W : ℝ) ^ 3 * D) * apB m := by
      rw [hsum]; nlinarith
    exact le_of_mul_le_mul_left this hW3

end

end PackLean.NS5L
