import PackLean.A15.LocSound
import PackLean.A15.ConstsX

/-!
# A15 stage 1: local-region soundness -- part 3: polynomial values of the centre rotation (`centerMQX_PV`)

Design notes §4.2, §16.5 (`plan/A15_design.md`, authors' working notes). A copy of `TetintLocalForm.centerMQ_PV`, with the components of the centre quaternion
given as polynomials in g (`cenQ i`, numerators over the common denominator Dc = `cenDen i`). At points with x₅ = gX,
the components of `centerMQX i` are the `rqList` of q = (Dc·c) ⊗ (1, x₂, x₃, x₄) and the value of |q|² (c = `cenX i ·` is the exact centre).
-/

namespace PackLean.A15

open PackLean.D40 (Poly psmul psum pmul nth rotP)
open PackLean.Formal PackLean.Formal.TetintPoly
open PackLean.Formal.TetintLocalForm (qmulR range4)
open PackLean.A12 PackLean.A15.ConstsData

noncomputable section

variable {x : ℕ → ℝ}

/-! ## 1. Quaternion product and rotation (6 variables) -/

theorem qmulPP_PV {a b c d e f g h : Poly} {A B C D E F G H : ℝ}
    (ha : PV6 x a A) (hb : PV6 x b B) (hc : PV6 x c C) (hd : PV6 x d D)
    (he : PV6 x e E) (hf : PV6 x f F) (hg : PV6 x g G) (hh : PV6 x h H) :
    let r := qmulR A B C D E F G H
    PV6 x (nth (qmulPP [a, b, c, d] [e, f, g, h]) 0 []) r.1 ∧
    PV6 x (nth (qmulPP [a, b, c, d] [e, f, g, h]) 1 []) r.2.1 ∧
    PV6 x (nth (qmulPP [a, b, c, d] [e, f, g, h]) 2 []) r.2.2.1 ∧
    PV6 x (nth (qmulPP [a, b, c, d] [e, f, g, h]) 3 []) r.2.2.2 := by
  intro r
  simp only [qmulPP, nth, List.getD_cons_zero, List.getD_cons_succ, r, qmulR]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (PV6.psum4 (ha.mul he) ((hb.mul hf).smul (-1)) ((hc.mul hg).smul (-1))
      ((hd.mul hh).smul (-1))).congr (by push_cast; ring)
  · exact (PV6.psum4 (ha.mul hf) (hb.mul he) (hc.mul hh) ((hd.mul hg).smul (-1))).congr
      (by push_cast; ring)
  · exact (PV6.psum4 (ha.mul hg) ((hb.mul hh).smul (-1)) (hc.mul he) (hd.mul hf)).congr
      (by push_cast; ring)
  · exact (PV6.psum4 (ha.mul hh) (hb.mul hg) ((hc.mul hf).smul (-1)) (hd.mul he)).congr
      (by push_cast; ring)

theorem rotP_PV6 {w y1 y2 y3 : Poly} {W Y1 Y2 Y3 : ℝ} (hw : PV6 x w W) (h1 : PV6 x y1 Y1)
    (h2 : PV6 x y2 Y2) (h3 : PV6 x y3 Y3) :
    (∀ t < 9, PV6 x (nth (rotP [w, y1, y2, y3]).1 t []) (nth (QuadSem.rqList W Y1 Y2 Y3) t 0)) ∧
    PV6 x (rotP [w, y1, y2, y3]).2 (W ^ 2 + Y1 ^ 2 + Y2 ^ 2 + Y3 ^ 2) := by
  refine ⟨fun t ht => ?_, ?_⟩
  · interval_cases t <;> simp only [rotP, nth, List.getD_cons_zero, List.getD_cons_succ,
      QuadSem.rqList]
    · exact (((hw.mul hw).add (h1.mul h1)).sub (h2.mul h2)).sub (h3.mul h3) |>.congr (by ring)
    · exact ((h1.mul h2).sub (hw.mul h3)).smul 2 |>.congr (by push_cast; ring)
    · exact ((h1.mul h3).add (hw.mul h2)).smul 2 |>.congr (by push_cast; ring)
    · exact ((h1.mul h2).add (hw.mul h3)).smul 2 |>.congr (by push_cast; ring)
    · exact (((hw.mul hw).add (h2.mul h2)).sub (h1.mul h1)).sub (h3.mul h3) |>.congr (by ring)
    · exact ((h2.mul h3).sub (hw.mul h1)).smul 2 |>.congr (by push_cast; ring)
    · exact ((h1.mul h3).sub (hw.mul h2)).smul 2 |>.congr (by push_cast; ring)
    · exact ((h2.mul h3).add (hw.mul h1)).smul 2 |>.congr (by push_cast; ring)
    · exact (((hw.mul hw).add (h3.mul h3)).sub (h1.mul h1)).sub (h2.mul h2) |>.congr (by ring)
  · simp only [rotP]
    exact (((hw.mul hw).add (h1.mul h1)).add ((h2.mul h2).add (h3.mul h3))).congr (by ring)

/-! ## 2. Centre components -/

/-- Shape check of the centre table (length 4, denominators nonzero and dividing Dc, Dc > 0). -/
def cenFacts : Bool :=
  (List.range 7).all fun i => decide (0 < cenDen i) && ((cens.getD i []).length == 4) &&
    (List.range 4).all fun j => ((cenUP i j).2 != 0) && (cenDen i % (cenUP i j).2 == 0)

theorem cenFacts_true : cenFacts = true := by decide +kernel

theorem cen_facts {i : ℕ} (hi : i < 7) : 0 < cenDen i ∧ (cens.getD i []).length = 4 ∧
    ∀ j < 4, (cenUP i j).2 ≠ 0 ∧ cenDen i % (cenUP i j).2 = 0 := by
  have h := cenFacts_true
  simp only [cenFacts, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h i hi
  exact ⟨h0, h1, fun j hj => h2 j hj⟩

theorem len4 {α : Type*} {l : List α} (h : l.length = 4) : ∃ a b c d, l = [a, b, c, d] := by
  match l, h with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

theorem cenQ_eq {i : ℕ} (hl : (cens.getD i []).length = 4) :
    cenQ i = [gpoly (upSmul (cenDen i / (cenUP i 0).2) (cenUP i 0).1),
      gpoly (upSmul (cenDen i / (cenUP i 1).2) (cenUP i 1).1),
      gpoly (upSmul (cenDen i / (cenUP i 2).2) (cenUP i 2).1),
      gpoly (upSmul (cenDen i / (cenUP i 3).2) (cenUP i 3).1)] := by
  unfold cenQ cenUP
  obtain ⟨a, b, c, d, hl'⟩ := len4 hl
  rw [hl']
  rfl

theorem cen_comp_PV (hg : x 5 = gX) {i j : ℕ} (hd : (cenUP i j).2 ≠ 0)
    (hdv : cenDen i % (cenUP i j).2 = 0) :
    PV6 x (gpoly (upSmul (cenDen i / (cenUP i j).2) (cenUP i j).1)) (cenDen i * cenX i j) := by
  refine (gpoly_PV6 _).congr ?_
  rw [upEval_smul, hg, cenX]
  have hk : ((cenDen i / (cenUP i j).2 : ℤ) : ℝ) * (cenUP i j).2 = cenDen i := by
    exact_mod_cast Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hdv)
  have hd' : ((cenUP i j).2 : ℝ) ≠ 0 := by exact_mod_cast hd
  rw [← hk]
  field_simp

theorem qmulPP_eta (a b c d e f g h : Poly) :
    qmulPP [a, b, c, d] [e, f, g, h] = [nth (qmulPP [a, b, c, d] [e, f, g, h]) 0 [],
      nth (qmulPP [a, b, c, d] [e, f, g, h]) 1 [], nth (qmulPP [a, b, c, d] [e, f, g, h]) 2 [],
      nth (qmulPP [a, b, c, d] [e, f, g, h]) 3 []] := rfl

/-- q = (Dc·c) ⊗ (1, x₂, x₃, x₄) at the point x. -/
def qcX (i : ℕ) (x : ℕ → ℝ) : ℝ × ℝ × ℝ × ℝ :=
  qmulR (cenDen i * cenX i 0) (cenDen i * cenX i 1) (cenDen i * cenX i 2) (cenDen i * cenX i 3) 1
    (x 2) (x 3) (x 4)

/-- **Polynomial values of the centre rotation**. -/
theorem centerMQX_PV (hg : x 5 = gX) {i : ℕ} (hi : i < 7) :
    (∀ t < 9, PV6 x (nth (centerMQX i).1 t [])
      (nth (QuadSem.rqList (qcX i x).1 (qcX i x).2.1 (qcX i x).2.2.1 (qcX i x).2.2.2) t 0)) ∧
    PV6 x (centerMQX i).2
      ((qcX i x).1 ^ 2 + (qcX i x).2.1 ^ 2 + (qcX i x).2.2.1 ^ 2 + (qcX i x).2.2.2 ^ 2) := by
  obtain ⟨_, hl, hf⟩ := cen_facts hi
  have c0 := cen_comp_PV (x := x) hg (hf 0 (by norm_num)).1 (hf 0 (by norm_num)).2
  have c1 := cen_comp_PV (x := x) hg (hf 1 (by norm_num)).1 (hf 1 (by norm_num)).2
  have c2 := cen_comp_PV (x := x) hg (hf 2 (by norm_num)).1 (hf 2 (by norm_num)).2
  have c3 := cen_comp_PV (x := x) hg (hf 3 (by norm_num)).1 (hf 3 (by norm_num)).2
  have v0 : PV6 x (pconst6 1) 1 := (PV6.const 1).congr (by norm_num)
  have v2 : PV6 x (pvar6 2) (x 2) := PV6.var 2 (by norm_num)
  have v3 : PV6 x (pvar6 3) (x 3) := PV6.var 3 (by norm_num)
  have v4 : PV6 x (pvar6 4) (x 4) := PV6.var 4 (by norm_num)
  obtain ⟨e0, e1, e2, e3⟩ := qmulPP_PV c0 c1 c2 c3 v0 v2 v3 v4
  simp only [centerMQX, cenQ_eq hl]
  rw [qmulPP_eta]
  exact rotP_PV6 e0 e1 e2 e3

/-- `rqList` is quadratic: multiplying each component by D multiplies it by D². -/
theorem rqList_smul (D w a b c : ℝ) (t : ℕ) (ht : t < 9) :
    nth (QuadSem.rqList (D * w) (D * a) (D * b) (D * c)) t 0
      = D ^ 2 * nth (QuadSem.rqList w a b c) t 0 := by
  interval_cases t <;> simp only [QuadSem.rqList, nth, List.getD_cons_zero, List.getD_cons_succ] <;>
    ring

end

end PackLean.A15
