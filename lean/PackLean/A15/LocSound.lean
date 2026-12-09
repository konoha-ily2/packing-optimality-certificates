import PackLean.Formal.TetintLocalForm
import PackLean.A15.LocTab
import PackLean.A15.Poly6
import PackLean.A15.FarSound

/-!
# A15 stage 1: local-region soundness (equality form) -- part 1: value of the candidate polynomial (N4, `locPXT_val`)

Design notes §4.2, §7, §16.1 (`plan/A15_design.md`, authors' working notes). A copy of `Formal/TetintLocalForm.locP_val`,
with the integer constants of s̄ and κ̃ replaced by polynomials in g (`gpoly SUP`, `kapPX`), and the 6th variable x₅ set to the value `gX` of g.
Proved directly for the per-centre table form (`locPXT side (mkTab side (M, Q))`), not via `locPX`.

* `gpoly_PV6`: the value of `gpoly a` is `upEval a (x 5)`.
* `locPXT_val`: if the rotation components are Qv·R and |q|² = Qv, then
  the value of `locPXT side (mkTab side (M, Q)) c` = 8·SD·KDX·Qv·(dualC (s0X/2) (pS side h k) R c + sgn side · kapX (0,1) h k).
-/

namespace PackLean.A15

open PackLean.D40 (Cand Poly Mono padd psmul psub psum pmul mv2 dotIP dotPP vt bvec nth vsub)
open PackLean.Formal.TetintPoly
open PackLean.Formal PackLean.Formal.PolyLP PackLean.Formal.TetintFar PackLean.Formal.TetintCover
open PackLean.Formal.TetintLocalForm (range3 range4)
open PackLean.Formal.Polytope (dot)
open PackLean.Formal.TetSep (bT)
open PackLean.A12 PackLean.A15.ConstsData
open scoped Matrix

noncomputable section

variable {x : ℕ → ℝ}

/-! ## 1. Summation tools (length-6 copy of `TetintLocalForm` §1) -/

theorem PV6.nil : PV6 x [] 0 := ⟨fun e he => by simp at he, rfl⟩

theorem PV6.foldl {ι : Type*} (f : ι → Poly) (g : ι → ℝ) :
    ∀ (L : List ι), (∀ i ∈ L, PV6 x (f i) (g i)) → ∀ (acc : Poly) (a : ℝ), PV6 x acc a →
      PV6 x ((L.map f).foldl padd acc) (a + (L.map g).sum)
  | [], _, acc, a, h => by simpa using h
  | i :: L, hL, acc, a, h => by
    simp only [List.map_cons, List.foldl_cons, List.sum_cons]
    have := PV6.foldl f g L (fun j hj => hL j (List.mem_cons_of_mem _ hj)) _ _
      (h.add (hL i (by simp)))
    exact this.congr (by ring)

theorem PV6.psum_map {ι : Type*} (L : List ι) (f : ι → Poly) (g : ι → ℝ)
    (h : ∀ i ∈ L, PV6 x (f i) (g i)) : PV6 x (psum (L.map f)) (L.map g).sum :=
  (PV6.foldl f g L h [] 0 PV6.nil).congr (by ring)

theorem PV6.psum4 {p0 p1 p2 p3 : Poly} {a b c d : ℝ} (h0 : PV6 x p0 a) (h1 : PV6 x p1 b)
    (h2 : PV6 x p2 c) (h3 : PV6 x p3 d) : PV6 x (psum [p0, p1, p2, p3]) (a + b + c + d) :=
  ((((PV6.nil.add h0).add h1).add h2).add h3).congr (by ring)

theorem PV6.psum3 {p0 p1 p2 : Poly} {a b c : ℝ} (h0 : PV6 x p0 a) (h1 : PV6 x p1 b)
    (h2 : PV6 x p2 c) : PV6 x (psum [p0, p1, p2]) (a + b + c) :=
  (((PV6.nil.add h0).add h1).add h2).congr (by ring)

theorem PV6.psum2 {p0 p1 : Poly} {a b : ℝ} (h0 : PV6 x p0 a) (h1 : PV6 x p1 b) :
    PV6 x (psum [p0, p1]) (a + b) :=
  ((PV6.nil.add h0).add h1).congr (by ring)

theorem PV6.psum1 {p0 : Poly} {a : ℝ} (h0 : PV6 x p0 a) : PV6 x (psum [p0]) a :=
  (PV6.nil.add h0).congr (by ring)

/-! ## 2. Values of polynomials in g -/

theorem gmono_PV6 (i : ℕ) (c : ℤ) : PV6 x (gmono i c) (c * x 5 ^ i) := by
  unfold gmono
  split_ifs with h
  · have : c = 0 := by simpa using h
    subst this; simpa using (PV6.nil (x := x))
  · refine ⟨fun e he => by simp at he; rw [he]; rfl, ?_⟩
    simp [mval]

theorem upEval_range (t : ℝ) : ∀ a : UP,
    upEval a t = ((List.range a.length).map (fun i => ((a.getD i 0 : ℤ) : ℝ) * t ^ i)).sum
  | [] => by simp
  | c :: a => by
    rw [upEval_cons, upEval_range t a, List.length_cons, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.sum_cons, List.getD_cons_zero, pow_zero, mul_one,
      Function.comp_def, List.getD_cons_succ, pow_succ]
    rw [← List.sum_map_mul_left]
    congr 1
    congr 1
    apply List.map_congr_left
    intro i _
    ring

theorem gpoly_PV6 (a : UP) : PV6 x (gpoly a) (upEval a (x 5)) := by
  unfold gpoly
  rw [upEval_range]
  exact PV6.psum_map _ _ _ fun i _ => gmono_PV6 i _

/-- Numerator of s₀: the value of `gpoly SUP` is SD·s0X (at x₅ = gX). -/
theorem S_PV6 (hg : x 5 = gX) : PV6 x (gpoly SUP) (SD * s0X) := by
  refine (gpoly_PV6 SUP).congr ?_
  have hSD : (SD : ℝ) ≠ 0 := by unfold SD; norm_num
  rw [hg, s0X]; field_simp

/-- κ̃·KDX: the value of `kapPX` is KDX·kapX (0,1) (x₀, x₁). -/
theorem kap_PV6 (hg : x 5 = gX) : PV6 x kapPX (KDX * kapX (0, 1) (x 0) (x 1)) := by
  unfold kapPX
  have h6 := (gpoly_PV6 (x := x) (upSmul 6 A0UP))
  have h4 := (gpoly_PV6 (x := x) (upSmul 4 A1UP))
  refine (h6.add ((h4.mul (PV6.var 0 (by norm_num))).add
    ((PV6.var 1 (by norm_num)).smul (-25 * 2571)))).congr ?_
  rw [upEval_smul, upEval_smul, hg, kapX, a0X_eq, a1X_eq]
  simp only [A0D, A1D, KDX]
  push_cast
  ring

/-! ## 3. Value of the candidate polynomial -/

/-- The vertex rows of the table (v < 4) are `mv2 M v`. -/
theorem tab_mv (side : ℕ) (MQ : List Poly × Poly) {v : ℕ} (hv : v < 4) :
    nth (mkTab side MQ).mv v [] = mv2 MQ.1 v := by
  interval_cases v <;> rfl

/-- **N4: value of the candidate polynomial** (types F and M; copy of `TetintLocalForm.locP_val`). -/
theorem locPXT_val (hg : x 5 = gX) {side : ℕ} (hs : side = 0 ∨ side = 1) {c : Cand} (ht : c.typ ≠ 2)
    (htop : c.top < 4) (hvs : ∀ f < 4, nth c.vs f 0 < 4) {MQ : List Poly × Poly} {Qv : ℝ} {R : M3}
    (hM : ∀ t < 9, PV6 x (nth MQ.1 t []) (Qv * OctFar.rN R (t / 3) (t % 3))) (hQ : PV6 x MQ.2 Qv) :
    PV6 x (locPXT side (mkTab side MQ) c)
      (8 * SD * KDX * Qv * (dualC (s0X / 2) (pS side (x 0) (x 1)) R c
        + sgn side * kapX (0, 1) (x 0) (x 1))) := by
  have ht' : (c.typ == 2) = false := by simpa using ht
  have hS := S_PV6 hg
  have hK := kap_PV6 hg
  have c1 : PV6 x (pconst6 1) 1 := (PV6.const 1).congr (by norm_num)
  have cm : PV6 x (pconst6 (-1)) (-1) := (PV6.const (-1)).congr (by norm_num)
  have v0 : PV6 x (pvar6 0) (x 0) := PV6.var 0 (by norm_num)
  have v1 : PV6 x (pvar6 1) (x 1) := PV6.var 1 (by norm_num)
  have e0 := tab_mv side MQ (hvs 0 (by norm_num))
  have e1 := tab_mv side MQ (hvs 1 (by norm_num))
  have e2 := tab_mv side MQ (hvs 2 (by norm_num))
  have e3 := tab_mv side MQ (hvs 3 (by norm_num))
  have et := tab_mv side MQ htop
  simp only [locPXT, range4, List.map_cons, List.map_nil]
  rw [e0, e1, e2, e3, et]
  rcases hs with rfl | rfl
  all_goals
    simp only [mkTab, ht', Bool.false_eq_true, if_false, nPoly6, beq_self_eq_true, if_true,
      show ((1 : ℕ) == 0) = false from rfl, mv2, dotPP, dotIP, range3, range4,
      List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_left, nth,
      List.getD_cons_zero, List.getD_cons_succ, bvec, vsub]
    apply PV6.congr
    · repeat' (first
        | with_reducible apply PV6.psum4 | with_reducible apply PV6.psum3
        | with_reducible apply PV6.psum2 | with_reducible apply PV6.psum1
        | with_reducible apply PV6.add | with_reducible apply PV6.sub
        | with_reducible apply PV6.mul | with_reducible apply PV6.smul
        | with_reducible exact PV6.const _ | exact v0 | exact v1 | exact c1 | exact cm
        | exact hS | exact hK | exact hQ | exact hM _ (by norm_num))
    · simp only [dualC, muC, pS, sgn, Fin.sum_univ_four, Fin.sum_univ_three, dot,
        mv_apply, VD, vtR, bT, OctFar.rN, nth, if_true, if_false, one_ne_zero]
      simp
      field_simp
      ring

end

end PackLean.A15
