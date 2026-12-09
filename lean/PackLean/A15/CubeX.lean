import PackLean.Formal.TetintLocalCube
import PackLean.A15.FarCore

/-!
# A15 stage 1: cube test at an interval centre ⇒ inside the cube at the real centre (N5, `cube_pointX`)

Design notes §3.2, §7 (`plan/A15_design.md`, authors' working notes). A copy of `Formal/TetintLocalCube.cube_point` (integer centre `ce.q`),
with the centre made real (a₀, a₁, a₂, a₃) and the test replaced by `rInCubeIv` (each centre component is held as an interval [lo_j, hi_j]/qd,
and each component of `q̄ ⊗ v`, viewed as linear in q, is checked by its lower end `lbLin` over the interval box).

* `lbLin_le`: qd·(Σ c_j a_j) ≥ `lbLin c lo hi` (a_j ∈ [lo_j, hi_j]/qd).
* `wcoef_sum`: Σ_j (wcoef v i)_j a_j is component i of q̄ ⊗ v (in the form of `TetintLocalCube.Lf`).
* `cube_pointX`: if `rInCubeIv P rb lo hi = true` and a lies in the intervals, then the rotation at a point of the R box is
  the rotation of a ⊗ (1, p) (|p_i| ≤ r₀).
-/

namespace PackLean.A15.CubeX

open PackLean.D40 (Prm RBox rVerts qmulI nth)
open PackLean.A15 (ebar wcoef lbLin lin2 rInCubeIv)
open PackLean.Formal PackLean.Formal.PolyLP PackLean.Formal.TetintFar PackLean.Formal.TetintCover
  PackLean.Formal.TetintLocalForm PackLean.Formal.TetintLocalCube
open scoped Matrix

noncomputable section

/-! ## 1. Lower end of a linear form over an interval box -/

theorem min_le_mul {c l h : ℤ} {y : ℝ} (hl : (l : ℝ) ≤ y) (hh : y ≤ (h : ℝ)) :
    ((min (c * l) (c * h) : ℤ) : ℝ) ≤ c * y := by
  rw [Int.cast_min]; push_cast
  rcases le_total 0 (c : ℝ) with hc | hc
  · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hl hc)
  · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hh hc)

/-- **Soundness of `lbLin`**: if each centre component lies in the interval [lo_j, hi_j]/qd, then qd·Σ c_j a_j ≥ lbLin. -/
theorem lbLin_le {c lo hi : List ℤ} {qd : ℤ} (hqd : 0 < qd) {a : ℕ → ℝ}
    (ha : ∀ j < 4, ((nth lo j 0 : ℤ) : ℝ) / qd ≤ a j ∧ a j ≤ ((nth hi j 0 : ℤ) : ℝ) / qd) :
    ((lbLin c lo hi : ℤ) : ℝ) ≤ qd * (((nth c 0 0 : ℤ) : ℝ) * a 0 + ((nth c 1 0 : ℤ) : ℝ) * a 1 +
      ((nth c 2 0 : ℤ) : ℝ) * a 2 + ((nth c 3 0 : ℤ) : ℝ) * a 3) := by
  have hq : (0 : ℝ) < qd := by exact_mod_cast hqd
  have t : ∀ j < 4, ((min (nth c j 0 * nth lo j 0) (nth c j 0 * nth hi j 0) : ℤ) : ℝ)
      ≤ ((nth c j 0 : ℤ) : ℝ) * (qd * a j) := by
    intro j hj
    obtain ⟨h1, h2⟩ := ha j hj
    refine min_le_mul ?_ ?_
    · rw [div_le_iff₀ hq] at h1; linarith
    · rw [le_div_iff₀ hq] at h2; linarith
  have e : lbLin c lo hi = min (nth c 0 0 * nth lo 0 0) (nth c 0 0 * nth hi 0 0) +
      min (nth c 1 0 * nth lo 1 0) (nth c 1 0 * nth hi 1 0) +
      min (nth c 2 0 * nth lo 2 0) (nth c 2 0 * nth hi 2 0) +
      min (nth c 3 0 * nth lo 3 0) (nth c 3 0 * nth hi 3 0) := by
    simp only [lbLin, range4, List.foldl_cons, List.foldl_nil, zero_add]
  rw [e]; push_cast [Int.cast_add]
  have t0 := t 0 (by norm_num); have t1 := t 1 (by norm_num)
  have t2 := t 2 (by norm_num); have t3 := t 3 (by norm_num)
  push_cast at t0 t1 t2 t3
  nlinarith

theorem lin2_nth (a : ℤ) (c : List ℤ) (b : ℤ) (d : List ℤ) {j : ℕ} (hj : j < 4) :
    nth (lin2 a c b d) j 0 = a * nth c j 0 + b * nth d j 0 := by
  simp only [lin2, nth]
  rw [List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

/-! ## 2. Components of q̄ ⊗ v as linear forms in q -/

/-- (a₀, a₁, a₂, a₃) as a function of the index. -/
def af (a0 a1 a2 a3 : ℝ) : ℕ → ℝ := fun j => [a0, a1, a2, a3].getD j 0

theorem wcoef_sum (a0 a1 a2 a3 : ℝ) (v : List ℤ) (hv : ∃ v0 v1 v2 v3 : ℤ, v = [v0, v1, v2, v3]) :
    let W := fun i => ((nth (wcoef v i) 0 0 : ℤ) : ℝ) * a0 + ((nth (wcoef v i) 1 0 : ℤ) : ℝ) * a1 +
      ((nth (wcoef v i) 2 0 : ℤ) : ℝ) * a2 + ((nth (wcoef v i) 3 0 : ℤ) : ℝ) * a3
    W 0 = Lf a0 a1 a2 a3 (v.map Int.cast) ∧ W 1 = Lf (-a1) a0 a3 (-a2) (v.map Int.cast) ∧
    W 2 = Lf (-a2) (-a3) a0 a1 (v.map Int.cast) ∧ W 3 = Lf (-a3) a2 (-a1) a0 (v.map Int.cast) := by
  obtain ⟨v0, v1, v2, v3, rfl⟩ := hv
  simp only [wcoef, ebar, range4, qmulI, nth, List.map_cons, List.map_nil, List.getD_cons_zero,
    List.getD_cons_succ, Lf]
  push_cast
  refine ⟨by ring, by ring, by ring, by ring⟩

/-! ## 3. Rotation of a point in the box (copy of `cube_point`) -/

set_option maxHeartbeats 4000000 in
/-- **N5: from the cube test at the interval centre to the cube at the real centre.** -/
theorem cube_pointX {P : Prm} (hr0 : 0 < P.r0.2) (hqd : 0 < P.qd) {lo hi : List ℤ}
    {a0 a1 a2 a3 : ℝ}
    (ha : ∀ j < 4, ((nth lo j 0 : ℤ) : ℝ) / P.qd ≤ af a0 a1 a2 a3 j ∧
      af a0 a1 a2 a3 j ≤ ((nth hi j 0 : ℤ) : ℝ) / P.qd)
    (hA : 0 < a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) {rb : RBox}
    (hcube : rInCubeIv P rb lo hi = true) {R : M3} {u : Fin 3 → ℝ}
    (hcu : Charts.ChartPt R P.den rb.ch u) (hin : InB rb rb.ch u) :
    ∃ p1 p2 p3 : ℝ, |p1| * P.r0.2 ≤ P.r0.1 ∧ |p2| * P.r0.2 ≤ P.r0.1 ∧ |p3| * P.r0.2 ≤ P.r0.1 ∧
      ∃ Qv : ℝ, 0 < Qv ∧
        (let q := qmulR a0 a1 a2 a3 1 p1 p2 p3
         (∀ t < 9, nth (QuadSem.rqList q.1 q.2.1 q.2.2.1 q.2.2.2) t 0
            = Qv * OctFar.rN R (t / 3) (t % 3)) ∧
         q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 2 + q.2.2.2 ^ 2 = Qv) := by
  have hq : (0 : ℝ) < P.qd := by exact_mod_cast hqd
  set r1 : ℝ := ((P.r0.1 : ℤ) : ℝ) with hr1
  set r2 : ℝ := (P.r0.2 : ℝ) with hr2
  have hr2p : 0 < r2 := by rw [hr2]; exact_mod_cast hr0
  -- test at the vertices (integers)
  simp only [rInCubeIv, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    List.all_eq_true, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at hcube
  rw [rVerts_eq] at hcube
  obtain ⟨sg, hsg, hall⟩ : ∃ sg : ℤ, (sg = 1 ∨ sg = -1) ∧
      ∀ x ∈ List.map (insQ rb.ch P.den) (PackLean.D31.rVerts (cvB rb)),
        lbLin (lin2 sg (wcoef x 0) 0 (wcoef x 0)) lo hi > 0 ∧
        ((lbLin (lin2 (P.r0.1 * sg) (wcoef x 0) (-(P.r0.2 : ℤ)) (wcoef x 1)) lo hi ≥ 0 ∧
          lbLin (lin2 (P.r0.1 * sg) (wcoef x 0) (P.r0.2 : ℤ) (wcoef x 1)) lo hi ≥ 0) ∧
         (lbLin (lin2 (P.r0.1 * sg) (wcoef x 0) (-(P.r0.2 : ℤ)) (wcoef x 2)) lo hi ≥ 0 ∧
          lbLin (lin2 (P.r0.1 * sg) (wcoef x 0) (P.r0.2 : ℤ) (wcoef x 2)) lo hi ≥ 0) ∧
          lbLin (lin2 (P.r0.1 * sg) (wcoef x 0) (-(P.r0.2 : ℤ)) (wcoef x 3)) lo hi ≥ 0 ∧
          lbLin (lin2 (P.r0.1 * sg) (wcoef x 0) (P.r0.2 : ℤ) (wcoef x 3)) lo hi ≥ 0) := by
    rcases hcube with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨-1, Or.inr rfl, h⟩
  set sgr : ℝ := (sg : ℝ) with hsgr
  -- vertex conditions at the real centre
  have key : ∀ (al be : ℤ) (c d : List ℤ), lbLin (lin2 al c be d) lo hi ≥ 0 →
      0 ≤ (al : ℝ) * (((nth c 0 0 : ℤ) : ℝ) * a0 + ((nth c 1 0 : ℤ) : ℝ) * a1 + ((nth c 2 0 : ℤ) : ℝ) * a2 +
        ((nth c 3 0 : ℤ) : ℝ) * a3) + (be : ℝ) * (((nth d 0 0 : ℤ) : ℝ) * a0 + ((nth d 1 0 : ℤ) : ℝ) * a1 +
        ((nth d 2 0 : ℤ) : ℝ) * a2 + ((nth d 3 0 : ℤ) : ℝ) * a3) := by
    intro al be c d h
    have := lbLin_le (c := lin2 al c be d) hqd ha
    simp only [af, List.getD_cons_zero, List.getD_cons_succ] at this
    rw [lin2_nth _ _ _ _ (by norm_num : 0 < 4), lin2_nth _ _ _ _ (by norm_num : 1 < 4),
      lin2_nth _ _ _ _ (by norm_num : 2 < 4), lin2_nth _ _ _ _ (by norm_num : 3 < 4)] at this
    have h' : (0 : ℝ) ≤ ((lbLin (lin2 al c be d) lo hi : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at this
    have := le_trans h' this
    have e : (P.qd : ℝ) * (((al : ℝ) * ((nth c 0 0 : ℤ) : ℝ) + (be : ℝ) * ((nth d 0 0 : ℤ) : ℝ)) * a0 +
        ((al : ℝ) * ((nth c 1 0 : ℤ) : ℝ) + (be : ℝ) * ((nth d 1 0 : ℤ) : ℝ)) * a1 +
        ((al : ℝ) * ((nth c 2 0 : ℤ) : ℝ) + (be : ℝ) * ((nth d 2 0 : ℤ) : ℝ)) * a2 +
        ((al : ℝ) * ((nth c 3 0 : ℤ) : ℝ) + (be : ℝ) * ((nth d 3 0 : ℤ) : ℝ)) * a3) =
        (P.qd : ℝ) * ((al : ℝ) * (((nth c 0 0 : ℤ) : ℝ) * a0 + ((nth c 1 0 : ℤ) : ℝ) * a1 + ((nth c 2 0 : ℤ) : ℝ) * a2 +
        ((nth c 3 0 : ℤ) : ℝ) * a3) + (be : ℝ) * (((nth d 0 0 : ℤ) : ℝ) * a0 + ((nth d 1 0 : ℤ) : ℝ) * a1 +
        ((nth d 2 0 : ℤ) : ℝ) * a2 + ((nth d 3 0 : ℤ) : ℝ) * a3)) := by ring
    rw [e] at this
    by_contra hc; push_neg at hc
    linarith [mul_neg_of_pos_of_neg hq hc]
  have keyp : ∀ (c : List ℤ), lbLin (lin2 sg c 0 c) lo hi > 0 →
      0 < sgr * (((nth c 0 0 : ℤ) : ℝ) * a0 + ((nth c 1 0 : ℤ) : ℝ) * a1 + ((nth c 2 0 : ℤ) : ℝ) * a2 +
        ((nth c 3 0 : ℤ) : ℝ) * a3) := by
    intro c h
    have := lbLin_le (c := lin2 sg c 0 c) hqd ha
    simp only [af, List.getD_cons_zero, List.getD_cons_succ] at this
    rw [lin2_nth _ _ _ _ (by norm_num : 0 < 4), lin2_nth _ _ _ _ (by norm_num : 1 < 4),
      lin2_nth _ _ _ _ (by norm_num : 2 < 4), lin2_nth _ _ _ _ (by norm_num : 3 < 4)] at this
    have h' : (0 : ℝ) < ((lbLin (lin2 sg c 0 c) lo hi : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at this
    have := lt_of_lt_of_le h' this
    by_contra hc; push_neg at hc
    have : (P.qd : ℝ) * (((sg : ℝ) * ((nth c 0 0 : ℤ) : ℝ) + 0 * ((nth c 0 0 : ℤ) : ℝ)) * a0 +
        ((sg : ℝ) * ((nth c 1 0 : ℤ) : ℝ) + 0 * ((nth c 1 0 : ℤ) : ℝ)) * a1 +
        ((sg : ℝ) * ((nth c 2 0 : ℤ) : ℝ) + 0 * ((nth c 2 0 : ℤ) : ℝ)) * a2 +
        ((sg : ℝ) * ((nth c 3 0 : ℤ) : ℝ) + 0 * ((nth c 3 0 : ℤ) : ℝ)) * a3) ≤ 0 := by
      have e : (((sg : ℝ) * ((nth c 0 0 : ℤ) : ℝ) + 0 * ((nth c 0 0 : ℤ) : ℝ)) * a0 +
        ((sg : ℝ) * ((nth c 1 0 : ℤ) : ℝ) + 0 * ((nth c 1 0 : ℤ) : ℝ)) * a1 +
        ((sg : ℝ) * ((nth c 2 0 : ℤ) : ℝ) + 0 * ((nth c 2 0 : ℤ) : ℝ)) * a2 +
        ((sg : ℝ) * ((nth c 3 0 : ℤ) : ℝ) + 0 * ((nth c 3 0 : ℤ) : ℝ)) * a3) = sgr * (((nth c 0 0 : ℤ) : ℝ) * a0 +
          ((nth c 1 0 : ℤ) : ℝ) * a1 + ((nth c 2 0 : ℤ) : ℝ) * a2 + ((nth c 3 0 : ℤ) : ℝ) * a3) := by
        rw [hsgr]; ring
      rw [e]; exact mul_nonpos_of_nonneg_of_nonpos hq.le hc
    linarith
  have hvert : ∀ t ∈ PackLean.D31.rVerts (cvB rb),
      let v := (insQ rb.ch P.den t).map (Int.cast : ℤ → ℝ)
      0 < sgr * Lf a0 a1 a2 a3 v ∧
      |Lf (-a1) a0 a3 (-a2) v| * r2 ≤ r1 * (sgr * Lf a0 a1 a2 a3 v) ∧
      |Lf (-a2) (-a3) a0 a1 v| * r2 ≤ r1 * (sgr * Lf a0 a1 a2 a3 v) ∧
      |Lf (-a3) a2 (-a1) a0 v| * r2 ≤ r1 * (sgr * Lf a0 a1 a2 a3 v) := by
    intro t ht v
    obtain ⟨c1, ⟨c2a, c2b⟩, ⟨c3a, c3b⟩, c4a, c4b⟩ := hall _ (List.mem_map.2 ⟨t, ht, rfl⟩)
    obtain ⟨e0, e1, e2, e3⟩ := wcoef_sum a0 a1 a2 a3 _ (insQ_four rb.ch P.den t)
    simp only at e0 e1 e2 e3
    have p0 := keyp _ c1
    rw [e0] at p0
    have hab : ∀ (W : ℝ), 0 ≤ r1 * sgr * Lf a0 a1 a2 a3 v + -r2 * W →
        0 ≤ r1 * sgr * Lf a0 a1 a2 a3 v + r2 * W → |W| * r2 ≤ r1 * (sgr * Lf a0 a1 a2 a3 v) := by
      intro W h1 h2
      rcases abs_cases W with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> nlinarith
    have q1 := key _ _ _ _ c2a; have q1' := key _ _ _ _ c2b
    have q2 := key _ _ _ _ c3a; have q2' := key _ _ _ _ c3b
    have q3 := key _ _ _ _ c4a; have q3' := key _ _ _ _ c4b
    rw [e0, e1] at q1 q1'; rw [e0, e2] at q2 q2'; rw [e0, e3] at q3 q3'
    push_cast at q1 q1' q2 q2' q3 q3'
    refine ⟨p0, hab _ (by rw [hsgr]; linarith) (by rw [hsgr]; linarith),
      hab _ (by rw [hsgr]; linarith) (by rw [hsgr]; linarith),
      hab _ (by rw [hsgr]; linarith) (by rw [hsgr]; linarith)⟩
  -- the same condition at the box points (below, a copy of `cube_point` with a_i real)
  have Lf_lin : ∀ (c0 c1 c2 c3 d0 d1 d2 d3 α β : ℝ) (v : List ℝ),
      α * Lf c0 c1 c2 c3 v + β * Lf d0 d1 d2 d3 v
        = Lf (α * c0 + β * d0) (α * c1 + β * d1) (α * c2 + β * d2) (α * c3 + β * d3) v := by
    intro c0 c1 c2 c3 d0 d1 d2 d3 α β v; simp only [Lf]; ring
  set qq := QuadSem.chq rb.ch P.den (u 0) (u 1) (u 2) with hqq
  have pt_le : ∀ (c0 c1 c2 c3 d0 d1 d2 d3 α β : ℝ),
      (∀ t ∈ PackLean.D31.rVerts (cvB rb),
        α * Lf c0 c1 c2 c3 ((insQ rb.ch P.den t).map (Int.cast : ℤ → ℝ))
          + β * Lf d0 d1 d2 d3 ((insQ rb.ch P.den t).map (Int.cast : ℤ → ℝ)) ≤ 0) →
      α * Lf c0 c1 c2 c3 qq + β * Lf d0 d1 d2 d3 qq ≤ 0 := by
    intro c0 c1 c2 c3 d0 d1 d2 d3 α β h
    rw [Lf_lin]
    exact box_lin hin _ _ _ _ 0 fun t ht => by rw [← Lf_lin]; exact h t ht
  set W0 := Lf a0 a1 a2 a3 qq with hW0
  set W1 := Lf (-a1) a0 a3 (-a2) qq with hW1
  set W2 := Lf (-a2) (-a3) a0 a1 qq with hW2
  set W3 := Lf (-a3) a2 (-a1) a0 qq with hW3
  have g0 : 0 ≤ sgr * W0 := by
    have := pt_le a0 a1 a2 a3 0 0 0 0 (-sgr) 0 fun t ht => by
      have := (hvert t ht).1; simp only [zero_mul, add_zero]; linarith
    simp only [zero_mul, add_zero] at this; linarith
  have gi : ∀ (c0 c1 c2 c3 : ℝ),
      (∀ t ∈ PackLean.D31.rVerts (cvB rb),
        |Lf c0 c1 c2 c3 ((insQ rb.ch P.den t).map (Int.cast : ℤ → ℝ))| * r2
          ≤ r1 * (sgr * Lf a0 a1 a2 a3 ((insQ rb.ch P.den t).map (Int.cast : ℤ → ℝ)))) →
      |Lf c0 c1 c2 c3 qq| * r2 ≤ r1 * (sgr * W0) := by
    intro c0 c1 c2 c3 h
    have up := pt_le c0 c1 c2 c3 a0 a1 a2 a3 r2 (-(r1 * sgr)) fun t ht => by
      have := h t ht; have := le_abs_self (Lf c0 c1 c2 c3 ((insQ rb.ch P.den t).map (Int.cast : ℤ → ℝ)))
      nlinarith
    have lo := pt_le c0 c1 c2 c3 a0 a1 a2 a3 (-r2) (-(r1 * sgr)) fun t ht => by
      have := h t ht; have := neg_abs_le (Lf c0 c1 c2 c3 ((insQ rb.ch P.den t).map (Int.cast : ℤ → ℝ)))
      nlinarith
    rcases abs_cases (Lf c0 c1 c2 c3 qq) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> nlinarith
  have g1 := gi _ _ _ _ fun t ht => (hvert t ht).2.1
  have g2 := gi _ _ _ _ fun t ht => (hvert t ht).2.2.1
  have g3 := gi _ _ _ _ fun t ht => (hvert t ht).2.2.2
  obtain ⟨_, hN, hl⟩ := hcu
  set Q0 := qq.getD 0 0 with hQ0
  set Q1 := qq.getD 1 0 with hQ1
  set Q2 := qq.getD 2 0 with hQ2
  set Q3 := qq.getD 3 0 with hQ3
  have hsq : sgr * sgr = 1 := by rcases hsg with h | h <;> simp [hsgr, h]
  have hnorm : W0 ^ 2 + W1 ^ 2 + W2 ^ 2 + W3 ^ 2
      = (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (Q0 ^ 2 + Q1 ^ 2 + Q2 ^ 2 + Q3 ^ 2) := by
    simp only [hW0, hW1, hW2, hW3, Lf, hQ0, hQ1, hQ2, hQ3]; ring
  have hNpos : 0 < Q0 ^ 2 + Q1 ^ 2 + Q2 ^ 2 + Q3 ^ 2 := hN
  have hpos : 0 < sgr * W0 := by
    rcases lt_or_eq_of_le g0 with h | h
    · exact h
    · exfalso
      have z1 : W1 = 0 := by
        have : |W1| * r2 ≤ 0 := by rw [← h] at g1; simpa using g1
        exact abs_eq_zero.1 (le_antisymm (by nlinarith [abs_nonneg W1]) (abs_nonneg _))
      have z2 : W2 = 0 := by
        have : |W2| * r2 ≤ 0 := by rw [← h] at g2; simpa using g2
        exact abs_eq_zero.1 (le_antisymm (by nlinarith [abs_nonneg W2]) (abs_nonneg _))
      have z3 : W3 = 0 := by
        have : |W3| * r2 ≤ 0 := by rw [← h] at g3; simpa using g3
        exact abs_eq_zero.1 (le_antisymm (by nlinarith [abs_nonneg W3]) (abs_nonneg _))
      have z0 : W0 = 0 := by
        have : sgr * (sgr * W0) = 0 := by rw [← h]; ring
        rw [← mul_assoc, hsq, one_mul] at this; exact this
      have := mul_pos hA hNpos
      rw [← hnorm, z0, z1, z2, z3] at this
      norm_num at this
  have hW0ne : W0 ≠ 0 := by intro h0; rw [h0, mul_zero] at hpos; exact lt_irrefl _ hpos
  have habs0 : |W0| = sgr * W0 := by
    rcases hsg with h | h
    · have : sgr = 1 := by simp [hsgr, h]
      rw [this, one_mul] at hpos ⊢; exact abs_of_pos hpos
    · have : sgr = -1 := by simp [hsgr, h]
      rw [this] at hpos ⊢; rw [abs_of_neg (by linarith)]; ring
  have hpb : ∀ Wi : ℝ, |Wi| * r2 ≤ r1 * (sgr * W0) → |Wi / W0| * r2 ≤ r1 := by
    intro Wi h
    rw [abs_div, habs0, div_mul_eq_mul_div, div_le_iff₀ hpos]
    linarith
  refine ⟨W1 / W0, W2 / W0, W3 / W0, hpb W1 g1, hpb W2 g2, hpb W3 g3, ?_⟩
  set A := a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 with hAdef
  set lam := A / W0 with hlam
  have hqv : qmulR a0 a1 a2 a3 1 (W1 / W0) (W2 / W0) (W3 / W0)
      = (lam * Q0, lam * Q1, lam * Q2, lam * Q3) := by
    have i0 : a0 * W0 - a1 * W1 - a2 * W2 - a3 * W3 = A * Q0 := by
      simp only [hW0, hW1, hW2, hW3, Lf, hAdef, hQ0, hQ1, hQ2, hQ3]; ring
    have i1 : a0 * W1 + a1 * W0 + a2 * W3 - a3 * W2 = A * Q1 := by
      simp only [hW0, hW1, hW2, hW3, Lf, hAdef, hQ0, hQ1, hQ2, hQ3]; ring
    have i2 : a0 * W2 - a1 * W3 + a2 * W0 + a3 * W1 = A * Q2 := by
      simp only [hW0, hW1, hW2, hW3, Lf, hAdef, hQ0, hQ1, hQ2, hQ3]; ring
    have i3 : a0 * W3 + a1 * W2 - a2 * W1 + a3 * W0 = A * Q3 := by
      simp only [hW0, hW1, hW2, hW3, Lf, hAdef, hQ0, hQ1, hQ2, hQ3]; ring
    simp only [qmulR, hlam]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp only; rw [div_mul_eq_mul_div, eq_div_iff hW0ne, ← i0]; field_simp
    · simp only; rw [div_mul_eq_mul_div, eq_div_iff hW0ne, ← i1]; field_simp
    · simp only; rw [div_mul_eq_mul_div, eq_div_iff hW0ne, ← i2]; field_simp
    · simp only; rw [div_mul_eq_mul_div, eq_div_iff hW0ne, ← i3]; field_simp
  have hlam0 : lam ≠ 0 := div_ne_zero hA.ne' hW0ne
  refine ⟨lam ^ 2 * (Q0 ^ 2 + Q1 ^ 2 + Q2 ^ 2 + Q3 ^ 2), by positivity, ?_⟩
  simp only [hqv]
  refine ⟨fun t ht => ?_, by ring⟩
  simp only [QuadSem.rqList, List.cons.injEq] at hl
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, _⟩ := hl
  interval_cases t <;> simp only [nth, QuadSem.rqList, List.getD_cons_zero, List.getD_cons_succ,
    OctFar.rN] <;> norm_num
  · linear_combination lam ^ 2 * l0
  · linear_combination lam ^ 2 * l1
  · linear_combination lam ^ 2 * l2
  · linear_combination lam ^ 2 * l3
  · linear_combination lam ^ 2 * l4
  · linear_combination lam ^ 2 * l5
  · linear_combination lam ^ 2 * l6
  · linear_combination lam ^ 2 * l7
  · linear_combination lam ^ 2 * l8

end

end PackLean.A15.CubeX
