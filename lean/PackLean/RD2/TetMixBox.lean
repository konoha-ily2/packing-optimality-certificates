import PackLean.RD2.TetMix
import PackLean.Formal.PolySem5

/-!
# RD2c stage 3 (i) (2026-11-29): the polynomial check of the mixed acceptance on a box

Written by hand (Claude, Opus 5.5); no third-party review. Design: `plan/RD2_leaf_rules.md` §14–16.
`TetMix` gives the meaning of the mixed acceptance at one point (`low_of_mix`, `mix_step`), with the
hypothesis "the mixed dual bound `dualMix` is at least `κ`". This file gives a computable check of
that hypothesis on a whole box `N × R` and its soundness.

The box coordinates are `x = (sx, sy, s₁, s₂, s₃) ∈ [-1, 1]⁵` (the `n` box as in `TetFar.nx`, `ny`;
the `R` box as in `rotQ (rboxQ …)`). The weights of a slot are the integer linear forms of `TetMix`
(`lin 5 a`, divided by `QA`).

* `mixPoly`: the sparse polynomial (five variables, coefficients in `ℚ(√ps)`, `D28.Poly`) equal to
  `4 · L · QA · nden · dv · Nv · (dualMix − κ)`, built from the data by `padd`, `pmul`, … only
  (`L = c0.den · β.den · kden`, `Nv = |q|²`);
* `mixPoly_eval` (**the identity**): its value at `x` is that quantity;
* `mixLb`: the lower bound of `PolySem5.lbFold_le` (the same `monoLb` rule as the present checks);
* `mix_accept` (**soundness**): `mixLb ≥ 0` gives `κ ≤ dualMix` at every point of the box;
* `mix_accept_low`: together with the integer slot checks (`TetMix.slotOk`) and `μ ≥ p · b_f`, the
  conclusion `TetReduction.Low` of `TetMix.mix_step`.

The top face (`f = 2`) has the weight `μ − p · b₂ = 0`; its slot is `topSlot` (vertex 0, weight 1).
-/

namespace PackLean.RD2.TetMixBox

open PackLean.D28 (FE fofInt fmul fsmul fzero Mono Poly padd psum pmul psmulZ psmulF incAt zeroMono
  loHi monoLb Prob NBox RBox rboxQ rotQ Quad nth vecGet)
open PackLean.Formal PackLean.Formal.FieldSem PackLean.Formal.PolyLP PackLean.Formal.QuadSem
  PackLean.Formal.FarAccept
open PackLean.Formal.PolySem5 (pEval5 WF5 m5 m5_five lbFold_le)
open PackLean.Formal.PolySemG (BracketG maskOf)
open PackLean.Formal.Polytope (dot)
open PackLean.Formal.TetSep (bT)
open PackLean.Formal.TetFar (WF VV c0r betar nx ny)
open PackLean.Formal.TetReduction (Low)
open PackLean.RD2.TetMix

/-! ## 1. The building blocks (computable) -/

section Build

variable (ps : List ℕ) (k : ℕ)

/-- The integer constant `c`. -/
def pc (c : ℤ) : Poly := [(zeroMono, fofInt k c)]

/-- The monomial `w · x_i`. -/
def pv (w : ℤ) (i : ℕ) : Poly := [(incAt zeroMono i, fofInt k w)]

/-- The monomials of a `Quad` in the variables `x₂, x₃, x₄` (the order of `QuadSem.qmono`). -/
def qmon : List Mono :=
  [[0, 0, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1], [0, 0, 2, 0, 0],
   [0, 0, 1, 1, 0], [0, 0, 1, 0, 1], [0, 0, 0, 2, 0], [0, 0, 0, 1, 1], [0, 0, 0, 0, 2]]

/-- A `Quad` (integer quadratic in the `R` box coordinates) as a polynomial in `x`. -/
def ofQuad (q : Quad) : Poly := psum (List.zipWith (fun m c => [(m, fofInt k c)]) qmon q)

/-- The linear form `a₀ + Σ_{i<5} a_{i+1} x_i` (the weights of `TetMix.lin 5`, times `QA`). -/
def linP (a : List ℤ) : Poly :=
  psum (pc k (a.getD 0 0) :: (List.range 5).map fun i => pv k (a.getD (i + 1) 0) i)

/-- `Σ_{i,j} U_i · vv_j · Rq_{ij}`. -/
def formP (U Rq : List Poly) (vv : List FE) : Poly :=
  psum ((List.range 9).map fun t =>
    pmul ps (nth U (t / 3) []) (psmulF ps (vecGet vv (t % 3) k) (nth Rq t [])))

/-- `Σ_t lin(a_t) · F(v_t)` over a slot. -/
def slotP (sl : List (ℕ × List ℤ)) (F : ℕ → Poly) : Poly :=
  psum (sl.map fun t => pmul ps (linP k t.2) (F t.1))

end Build

/-- The container normals of `TetSep` (as integers). -/
def bI (f i : ℕ) : ℤ := nth (nth [[-1, -1, -1], [-1, 1, 1], [1, -1, 1], [1, 1, -1]] f []) i 0

section Prob

variable (P : Prob) (nb : NBox) (rb : RBox)

/-- `nden · p` (`p = (x, y, 1)` of the box `nb`). -/
def nNP : List Poly :=
  [psum [pc P.nb ((nb.l0 + nb.h0) / 2), pv P.nb ((nb.h0 - nb.l0) / 2) 0],
   psum [pc P.nb ((nb.l1 + nb.h1) / 2), pv P.nb ((nb.h1 - nb.l1) / 2) 1],
   pc P.nb P.nden]

/-- `nden · (p · b₂ − p · b_f)`. -/
def wP (f : ℕ) : Poly :=
  psum ((List.range 3).map fun i => psmulZ (bI 2 i - bI f i) (nth (nNP P nb) i []))

/-- `nden · (p · b₂)`. -/
def mP : Poly := psum ((List.range 3).map fun i => psmulZ (bI 2 i) (nth (nNP P nb) i []))

/-- The constant vector `b_f`. -/
def bP (f : ℕ) : List Poly := (List.range 3).map fun i => pc P.nb (bI f i)

/-- `Rq` (nine entries) and `N` as polynomials in `x`. -/
def RqP : List Poly := (List.range 9).map fun t => ofQuad P.nb (nth (rotQ (rboxQ P.rden rb)).1 t [])
def NP : Poly := ofQuad P.nb (rotQ (rboxQ P.rden rb)).2

/-- The part of the vertex `v` in the slot of `n` and in the slot of the face `f`. -/
def F0 (v : ℕ) : Poly := formP P.ps P.nb (nNP P nb) (RqP P rb) (nth P.verts v [])
def Ff (f v : ℕ) : Poly := pmul P.ps (wP P nb f) (formP P.ps P.nb (bP P f) (RqP P rb) (nth P.verts v []))

/-- The constant part `−4 · QA · dv · N · L · nden · (c0 μ + κ)`. -/
def constP (qa : ℕ) : Poly :=
  psmulZ (-(4 * (qa : ℤ) * P.dv)) (pmul P.ps (psum
    [psmulF P.ps P.c0.num (psmulZ ((P.beta.den : ℤ) * nb.kden) (mP P nb)),
     pc P.nb ((P.c0.den : ℤ) * P.beta.den * nb.knum * P.nden),
     psmulF P.ps P.beta.num (psmulZ ((P.c0.den : ℤ) * nb.kden) (nth (nNP P nb) 1 []))]) (NP P rb))

/-- **The mixed polynomial** (slots in the order of `rd2c_tetmix.SLOTS`: `n`, faces 0, 1, 3). -/
def mixPoly (qa : ℕ) (sl : List (List (ℕ × List ℤ))) : Poly :=
  let L : ℤ := (P.c0.den : ℤ) * P.beta.den * nb.kden
  psum [psmulZ (4 * L) (slotP P.ps P.nb (nth sl 0 []) (F0 P nb rb)),
    psmulZ L (slotP P.ps P.nb (nth sl 1 []) (Ff P nb rb 0)),
    psmulZ L (slotP P.ps P.nb (nth sl 2 []) (Ff P nb rb 1)),
    psmulZ L (slotP P.ps P.nb (nth sl 3 []) (Ff P nb rb 3)),
    constP P nb rb qa]

/-- The lower bound of the mixed polynomial on `[-1, 1]⁵` (times `K`). -/
def mixLb (qa : ℕ) (sl : List (List (ℕ × List ℤ))) : ℤ :=
  (mixPoly P nb rb qa sl).foldl (fun acc (e : Mono × FE) =>
    acc + monoLb (if e.1.all (· == 0) then 0 else if e.1.all (· % 2 == 0) then 1 else 2)
      (loHi P.sqb e.2)) 0

/-- The slot of the top face (weight `μ − p · b₂ = 0`): vertex 0 with weight 1. -/
def topSlot (qa : ℕ) : List (ℕ × List ℤ) := [(0, [(qa : ℤ), 0, 0, 0, 0, 0])]

/-- The four face slots of `TetMix` from the three of the data. -/
def faceSlots (qa : ℕ) (sl : List (List (ℕ × List ℤ))) : Fin 4 → List (ℕ × List ℤ)
  | 0 => nth sl 1 []
  | 1 => nth sl 2 []
  | 2 => topSlot qa
  | 3 => nth sl 3 []

/-- **The whole check of one mixed leaf** (integer slot checks and `mixLb ≥ 0`). -/
def mixOk (qa : ℕ) (sl : List (List (ℕ × List ℤ))) : Bool :=
  decide (0 < qa) && slotOk 5 qa P.verts.length (nth sl 0 []) &&
  slotOk 5 qa P.verts.length (nth sl 1 []) && slotOk 5 qa P.verts.length (nth sl 2 []) &&
  slotOk 5 qa P.verts.length (nth sl 3 []) && decide (0 < P.verts.length) &&
  decide (0 ≤ mixLb P nb rb qa sl)

end Prob

/-! ## 2. Values of the building blocks -/

/-- `p` is well formed with value `v` at `x`. -/
def Ev (ps : List ℕ) (x : Fin 5 → ℝ) (p : Poly) (v : ℝ) : Prop := WF5 ps p ∧ pEval5 ps p x = v

section Ev

variable {ps : List ℕ} (x : Fin 5 → ℝ)

theorem ev_padd {p q : Poly} {a b : ℝ} (hp : Ev ps x p a) (hq : Ev ps x q b) :
    Ev ps x (padd p q) (a + b) :=
  ⟨PolySem5.padd_WF hp.1 hq.1, by rw [PolySem5.pEval5_padd x hp.1 hq.1, hp.2, hq.2]⟩

theorem ev_pmul {p q : Poly} {a b : ℝ} (hp : Ev ps x p a) (hq : Ev ps x q b) :
    Ev ps x (pmul ps p q) (a * b) :=
  ⟨(PolySem5.pmul_spec x hp.1 hq.1).1, by rw [(PolySem5.pmul_spec x hp.1 hq.1).2, hp.2, hq.2]⟩

theorem ev_smul (c : ℤ) {p : Poly} {a : ℝ} (hp : Ev ps x p a) : Ev ps x (psmulZ c p) (c * a) :=
  ⟨PolySem5.psmulZ_WF c hp.1, by rw [PolySem5.pEval5_psmulZ x c p, hp.2]⟩

theorem ev_smulF {c : FE} (hc : Len ps c) {p : Poly} {a : ℝ} (hp : Ev ps x p a) :
    Ev ps x (psmulF ps c p) (fval ps c * a) :=
  ⟨PolySem5.psmulF_WF hc hp.1, by rw [PolySem5.pEval5_psmulF x hc hp.1, hp.2]⟩

theorem ev_psum {l : List Poly} {vs : List ℝ} (h : List.Forall₂ (Ev ps x) l vs) :
    Ev ps x (psum l) vs.sum := by
  have hw : ∀ p ∈ l, WF5 ps p := by

    induction h with
    | nil => simp
    | cons hab _ ih =>
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hab.1
      · exact ih p hp
  refine ⟨PolySem5.psum_WF hw, ?_⟩
  rw [PolySem5.pEval5_psum x hw]
  clear hw
  induction h with
  | nil => simp
  | cons hab _ ih => simp [hab.2, ih]

theorem ev_psum_map {α : Type*} (l : List α) (f : α → Poly) (g : α → ℝ)
    (h : ∀ a ∈ l, Ev ps x (f a) (g a)) : Ev ps x (psum (l.map f)) (l.map g).sum := by
  apply ev_psum
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons]
    exact List.Forall₂.cons (h a List.mem_cons_self)
      (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem ev_pc (c : ℤ) : Ev ps x (pc (2 ^ ps.length) c) c := by
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [pc, List.mem_singleton] at he
    subst he
    exact ⟨rfl, len_fofInt ps c⟩
  · simp [pc, zeroMono, m5_five, fval_fofInt]

theorem ev_pv (w : ℤ) (i : Fin 5) : Ev ps x (pv (2 ^ ps.length) w i.val) (w * x i) := by
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [pv, List.mem_singleton] at he
    subst he
    refine ⟨?_, len_fofInt ps w⟩
    fin_cases i <;> rfl
  · fin_cases i <;> simp [pv, zeroMono, incAt, m5_five, fval_fofInt]

theorem ev_pcF {c : FE} (hc : Len ps c) : Ev ps x [(zeroMono, c)] (fval ps c) := by
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [List.mem_singleton] at he
    subst he
    exact ⟨rfl, hc⟩
  · simp [zeroMono, m5_five]

/-- The `R` box coordinates `(x₂, x₃, x₄)`. -/
def sR (x : Fin 5 → ℝ) : Fin 3 → ℝ := ![x 2, x 3, x 4]

/-- The box coordinates as in `TetMix.lin` (`s k = x k`, `k < 5`). -/
def sN (x : Fin 5 → ℝ) : ℕ → ℝ
  | 0 => x 0
  | 1 => x 1
  | 2 => x 2
  | 3 => x 3
  | 4 => x 4
  | _ => 0

theorem sN_abs {x : Fin 5 → ℝ} (hx : ∀ i, |x i| ≤ 1) : ∀ k < 5, |sN x k| ≤ 1 := by
  intro k hk
  interval_cases k <;> simp only [sN] <;> exact hx _

variable {k : ℕ} (hk : k = 2 ^ ps.length)
include hk

theorem ev_pcK (c : ℤ) : Ev ps x (pc k c) c := by subst hk; exact ev_pc x c

theorem ev_pvK (w : ℤ) (i : Fin 5) : Ev ps x (pv k w i.val) (w * x i) := by subst hk; exact ev_pv x w i

theorem ev_ofQuad (q : Quad) (hq : q.length = 10) : Ev ps x (ofQuad k q) (qEval q (sR x)) := by
  subst hk
  match q, hq with
  | [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9], _ =>
    have hw : ∀ p ∈ List.zipWith (fun m c => [(m, fofInt (2 ^ ps.length) c)]) qmon
        [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9], WF5 ps p := by
      intro p hp e he
      simp only [qmon, List.zipWith_cons_cons, List.zipWith_nil_left, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [List.mem_singleton] at he; subst he; exact ⟨rfl, len_fofInt ps _⟩)
    refine ⟨PolySem5.psum_WF hw, ?_⟩
    rw [ofQuad, PolySem5.pEval5_psum x hw]
    simp [qmon, qEval, qmono, sR, m5_five, fval_fofInt]

theorem ev_linP (a : List ℤ) : Ev ps x (linP k a) (lin 5 a (sN x)) := by
  have h := ev_psum x (List.Forall₂.cons (ev_pcK x hk (a.getD 0 0))
    (List.Forall₂.cons (ev_pvK x hk (a.getD 1 0) 0) (List.Forall₂.cons (ev_pvK x hk (a.getD 2 0) 1)
    (List.Forall₂.cons (ev_pvK x hk (a.getD 3 0) 2) (List.Forall₂.cons (ev_pvK x hk (a.getD 4 0) 3)
    (List.Forall₂.cons (ev_pvK x hk (a.getD 5 0) 4) List.Forall₂.nil))))))
  have e : linP k a = psum [pc k (a.getD 0 0), pv k (a.getD 1 0) 0, pv k (a.getD 2 0) 1,
      pv k (a.getD 3 0) 2, pv k (a.getD 4 0) 3, pv k (a.getD 5 0) 4] := rfl
  rw [e]
  refine ⟨h.1, h.2.trans ?_⟩
  simp [lin, sN, Finset.sum_range_succ]
  ring

omit hk in
theorem ev_formP {U Rq : List Poly} {vv : List FE} {u r : ℕ → ℝ}
    (hU : ∀ i < 3, Ev ps x (nth U i []) (u i)) (hR : ∀ t < 9, Ev ps x (nth Rq t []) (r t))
    (hv : ∀ j, Len ps (vecGet vv j k)) :
    Ev ps x (formP ps k U Rq vv)
      ((List.range 9).map fun t => u (t / 3) * (fval ps (vecGet vv (t % 3) k) * r t)).sum :=
  ev_psum_map x _ _ _ fun t ht => by
    have ht' := List.mem_range.1 ht
    exact ev_pmul x (hU _ (by omega)) (ev_smulF x (hv _) (hR t ht'))

theorem ev_slotP (sl : List (ℕ × List ℤ)) {F : ℕ → Poly} {Fv : ℕ → ℝ} (hF : ∀ v, Ev ps x (F v) (Fv v)) :
    Ev ps x (slotP ps k sl F) ((sl.map fun t => lin 5 t.2 (sN x) * Fv t.1).sum) :=
  ev_psum_map x _ _ _ fun t _ => ev_pmul x (ev_linP x hk t.2) (hF t.1)

end Ev

/-- `Σ_t lin(a_t) · c(v_t) = QA · Σ_t β_t c(v_t)`. -/
theorem sum_lin_wsum (m qa : ℕ) (hq : 0 < qa) (sl : List (ℕ × List ℤ)) (s : ℕ → ℝ) (c : ℕ → ℝ) :
    (sl.map fun t => lin m t.2 s * c t.1).sum = qa * wsum (slotW m qa sl s) c := by
  have hqa : (qa : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  induction sl with
  | nil => simp [wsum, slotW]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, wsum, slotW, List.map_map, Function.comp_def] at ih ⊢
    rw [ih, mul_add]
    congr 1
    field_simp

/-! ## 3. Values of the parts of `mixPoly` -/

/-- The values of `nNP` (`nden · p`). -/
noncomputable def nval (P : Prob) (nb : NBox) (x : Fin 5 → ℝ) : ℕ → ℝ
  | 0 => nx nb (x 0)
  | 1 => ny nb (x 1)
  | _ => P.nden

/-- The direction of the box at `x`. -/
noncomputable def pdir (P : Prob) (nb : NBox) (x : Fin 5 → ℝ) : E3 := !₂[nx nb (x 0) / P.nden, ny nb (x 1) / P.nden, 1]

section Values

variable {P : Prob} (nb : NBox) (rb : RBox) (hwf : WF P) (x : Fin 5 → ℝ)
include hwf

theorem ev_nNP : ∀ i < 3, Ev P.ps x (nth (nNP P nb) i []) (nval P nb x i) := by
  intro i hi
  interval_cases i
  · simp only [nNP, nth, List.getD_cons_zero]
    have h := ev_psum x (List.Forall₂.cons (ev_pcK x hwf.nb ((nb.l0 + nb.h0) / 2))
      (List.Forall₂.cons (ev_pvK x hwf.nb ((nb.h0 - nb.l0) / 2) 0) List.Forall₂.nil))
    refine ⟨h.1, h.2.trans ?_⟩
    simp [nval, nx]
  · simp only [nNP, nth, List.getD_cons_zero, List.getD_cons_succ]
    have h := ev_psum x (List.Forall₂.cons (ev_pcK x hwf.nb ((nb.l1 + nb.h1) / 2))
      (List.Forall₂.cons (ev_pvK x hwf.nb ((nb.h1 - nb.l1) / 2) 1) List.Forall₂.nil))
    refine ⟨h.1, h.2.trans ?_⟩
    simp [nval, ny]
  · simp only [nNP, nth, List.getD_cons_zero, List.getD_cons_succ]
    exact ev_pcK x hwf.nb _

omit hwf in
theorem nval_dot (f : Fin 4) (hnd : (P.nden : ℝ) ≠ 0) :
    ((List.range 3).map fun i => ((bI f.val i : ℤ) : ℝ) * nval P nb x i).sum
      = P.nden * dot (pdir P nb x) (bT f) := by
  fin_cases f <;>
  · simp [bI, nth, nval, pdir, dot, bT, Fin.sum_univ_three, show List.range 3 = [0, 1, 2] from rfl]
    field_simp
    ring

theorem ev_mP (hnd : (P.nden : ℝ) ≠ 0) : Ev P.ps x (mP P nb) (P.nden * dot (pdir P nb x) (bT 2)) := by
  have h := ev_psum_map x (List.range 3) (fun i => psmulZ (bI 2 i) (nth (nNP P nb) i []))
    (fun i => ((bI 2 i : ℤ) : ℝ) * nval P nb x i)
    (fun i hi => ev_smul x _ (ev_nNP nb hwf x i (List.mem_range.1 hi)))
  refine ⟨h.1, h.2.trans ?_⟩
  exact nval_dot nb x 2 hnd

theorem ev_wP (f : Fin 4) (hnd : (P.nden : ℝ) ≠ 0) :
    Ev P.ps x (wP P nb f.val) (P.nden * (dot (pdir P nb x) (bT 2) - dot (pdir P nb x) (bT f))) := by
  have h := ev_psum_map x (List.range 3) (fun i => psmulZ (bI 2 i - bI f.val i) (nth (nNP P nb) i []))
    (fun i => ((bI 2 i - bI f.val i : ℤ) : ℝ) * nval P nb x i)
    (fun i hi => ev_smul x _ (ev_nNP nb hwf x i (List.mem_range.1 hi)))
  refine ⟨h.1, h.2.trans ?_⟩
  have e2 := nval_dot nb x 2 hnd
  have ef := nval_dot nb x f hnd
  simp only [show List.range 3 = [0, 1, 2] from rfl, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Int.cast_sub] at h e2 ef ⊢
  simp only [Fin.val_two] at e2
  linear_combination e2 - ef

theorem ev_bP (f : ℕ) : ∀ i < 3, Ev P.ps x (nth (bP P f) i []) ((bI f i : ℤ) : ℝ) := by
  intro i hi
  interval_cases i <;> simpa [bP, nth] using ev_pcK x hwf.nb _

theorem ev_RqP : ∀ t < 9, Ev P.ps x (nth (RqP P rb) t [])
    (qEval (nth (rotQ (rboxQ P.rden rb)).1 t []) (sR x)) := by
  intro t ht
  have e : nth (RqP P rb) t [] = ofQuad P.nb (nth (rotQ (rboxQ P.rden rb)).1 t []) := by
    simp [RqP, nth, List.getD_eq_getElem?_getD, List.getElem?_range ht]
  rw [e]
  exact ev_ofQuad x hwf.nb _ (TetFar.mem_rq (P := P) ht)

theorem ev_NP : Ev P.ps x (NP P rb) (qEval (rotQ (rboxQ P.rden rb)).2 (sR x)) := by
  obtain ⟨wq, xq, yq, zq, hq⟩ := QuadSem.rboxQ_four P.rden rb
  obtain ⟨_, _, hlN⟩ := QuadSem.rotQ_length wq xq yq zq
  rw [← hq] at hlN
  exact ev_ofQuad x hwf.nb _ hlN

variable {R : M3} {Nv : ℝ}
  (hR : ∀ i j : Fin 3, qEval (nth (rotQ (rboxQ P.rden rb)).1 (3 * i.val + j.val) []) (sR x) = Nv * R i j)
include hR

theorem form_val (u : ℕ → ℝ) (v : ℕ) :
    ((List.range 9).map fun t => u (t / 3) * (fval P.ps (vecGet (nth P.verts v []) (t % 3) P.nb)
      * qEval (nth (rotQ (rboxQ P.rden rb)).1 t []) (sR x))).sum
      = P.dv * Nv * dot !₂[u 0, u 1, u 2] (mv R (VV P v)) := by
  have e00 := hR 0 0; have e01 := hR 0 1; have e02 := hR 0 2
  have e10 := hR 1 0; have e11 := hR 1 1; have e12 := hR 1 2
  have e20 := hR 2 0; have e21 := hR 2 1; have e22 := hR 2 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at e00 e01 e02 e10 e11 e12 e20 e21 e22
  norm_num at e00 e01 e02 e10 e11 e12 e20 e21 e22
  have hdv : (P.dv : ℝ) ≠ 0 := by exact_mod_cast hwf.dv.ne'
  simp only [show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.reduceDiv, Nat.reduceMod, e00, e01, e02, e10, e11, e12, e20,
    e21, e22]
  simp only [dot, mv_apply, Fin.sum_univ_three, VV, vec_apply, ent]
  simp
  field_simp
  ring

theorem ev_F0 (hnd : (P.nden : ℝ) ≠ 0) (v : ℕ) :
    Ev P.ps x (F0 P nb rb v) (P.nden * P.dv * Nv * dot (pdir P nb x) (mv R (VV P v))) := by
  have h := ev_formP x (k := P.nb) (ev_nNP nb hwf x) (ev_RqP rb hwf x)
    (fun j => len_get hwf.nb hwf.verts v j)
  refine ⟨h.1, h.2.trans ?_⟩
  rw [form_val rb hwf x hR]
  have : (!₂[nval P nb x 0, nval P nb x 1, nval P nb x 2] : E3) = (P.nden : ℝ) • pdir P nb x := by
    ext i; fin_cases i <;> simp [nval, pdir] <;> field_simp
  rw [this]
  simp only [dot, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

theorem ev_Ff (hnd : (P.nden : ℝ) ≠ 0) (f : Fin 4) (v : ℕ) :
    Ev P.ps x (Ff P nb rb f.val v) (P.nden * (dot (pdir P nb x) (bT 2) - dot (pdir P nb x) (bT f))
      * (P.dv * Nv * dot (bT f) (mv R (VV P v)))) := by
  have h := ev_formP x (k := P.nb) (ev_bP hwf x f.val) (ev_RqP rb hwf x)
    (fun j => len_get hwf.nb hwf.verts v j)
  have hw := ev_wP nb hwf x f hnd
  have hm := ev_pmul x hw h
  refine ⟨hm.1, hm.2.trans ?_⟩
  rw [form_val rb hwf x hR (fun i => ((bI f.val i : ℤ) : ℝ))]
  have : (!₂[((bI f.val 0 : ℤ) : ℝ), ((bI f.val 1 : ℤ) : ℝ), ((bI f.val 2 : ℤ) : ℝ)] : E3) = bT f := by
    ext i; fin_cases f <;> fin_cases i <;> simp [bI, nth, bT]
  rw [this]

end Values

theorem wsum_cmul (ws : List (ℕ × ℝ)) (a : ℝ) (g : ℕ → ℝ) :
    wsum ws (fun v => a * g v) = a * wsum ws g := (wsum_mul_left ws g a).symm

/-! ## 4. The identity and the soundness of the check -/

section Main

variable {P : Prob} {nb : NBox} {rb : RBox} (hwf : WF P) {x : Fin 5 → ℝ} {R : M3} {Nv : ℝ}
  (hR : ∀ i j : Fin 3, qEval (nth (rotQ (rboxQ P.rden rb)).1 (3 * i.val + j.val) []) (sR x) = Nv * R i j)
  (hN : qEval (rotQ (rboxQ P.rden rb)).2 (sR x) = Nv)
include hwf hR hN

/-- **The identity**: the value of `mixPoly` at `x` is `4 · L · QA · nden · dv · Nv · (dualMix − κ)`
(`κ = k + β y` as in `TetFar.accept_low`). -/
theorem mixPoly_eval (hkd : 0 < nb.kden) {qa : ℕ} (hq : 0 < qa) (sl : List (List (ℕ × List ℤ))) :
    Ev P.ps x (mixPoly P nb rb qa sl)
      (4 * ((P.c0.den : ℝ) * P.beta.den * nb.kden) * qa * P.nden * P.dv * Nv *
        (dualMix (VV P) (c0r P) (pdir P nb x) R (dot (pdir P nb x) (bT 2))
          (slotW 5 qa (nth sl 0 []) (sN x)) (fun f => slotW 5 qa (faceSlots qa sl f) (sN x))
          - ((nb.knum : ℝ) / nb.kden + betar P * (ny nb (x 1) / P.nden)))) := by
  have hnd : (P.nden : ℝ) ≠ 0 := by exact_mod_cast hwf.nden.ne'
  have s0 : Ev P.ps x (slotP P.ps P.nb (nth sl 0 []) (F0 P nb rb)) (qa * wsum (slotW 5 qa (nth sl 0 []) (sN x))
      (fun v => P.nden * P.dv * Nv * dot (pdir P nb x) (mv R (VV P v)))) := by
    have h := ev_slotP x hwf.nb (nth sl 0 []) (ev_F0 nb rb hwf x hR hnd)
    exact ⟨h.1, h.2.trans (sum_lin_wsum 5 qa hq _ _ (fun v => P.nden * P.dv * Nv * dot (pdir P nb x) (mv R (VV P v))))⟩
  have sf : ∀ (f : Fin 4) (j : ℕ), Ev P.ps x (slotP P.ps P.nb (nth sl j []) (Ff P nb rb f.val))
      (qa * wsum (slotW 5 qa (nth sl j []) (sN x)) (fun v => P.nden * (dot (pdir P nb x) (bT 2)
        - dot (pdir P nb x) (bT f)) * (P.dv * Nv * dot (bT f) (mv R (VV P v))))) := by
    intro f j
    have h := ev_slotP x hwf.nb (nth sl j []) (ev_Ff nb rb hwf x hR hnd f)
    exact ⟨h.1, h.2.trans (sum_lin_wsum 5 qa hq _ _ (fun v => P.nden * (dot (pdir P nb x) (bT 2)
        - dot (pdir P nb x) (bT f)) * (P.dv * Nv * dot (bT f) (mv R (VV P v)))))⟩
  have s1 := sf 0 1
  have s2 := sf 1 2
  have s3 := sf 3 3
  have hm := ev_mP nb hwf x hnd
  have hn1 := ev_nNP nb hwf x 1 (by norm_num)
  have hc := ev_psum x (List.Forall₂.cons (ev_smulF x hwf.c0 (ev_smul x ((P.beta.den : ℤ) * nb.kden) hm))
    (List.Forall₂.cons (ev_pcK x hwf.nb ((P.c0.den : ℤ) * P.beta.den * nb.knum * P.nden))
    (List.Forall₂.cons (ev_smulF x hwf.beta (ev_smul x ((P.c0.den : ℤ) * nb.kden) hn1))
    List.Forall₂.nil)))
  have hC := ev_smul x (-(4 * (qa : ℤ) * P.dv)) (ev_pmul x hc (ev_NP rb hwf x))
  have htot := ev_psum x (List.Forall₂.cons (ev_smul x (4 * ((P.c0.den : ℤ) * P.beta.den * nb.kden)) s0)
    (List.Forall₂.cons (ev_smul x ((P.c0.den : ℤ) * P.beta.den * nb.kden) s1)
    (List.Forall₂.cons (ev_smul x ((P.c0.den : ℤ) * P.beta.den * nb.kden) s2)
    (List.Forall₂.cons (ev_smul x ((P.c0.den : ℤ) * P.beta.den * nb.kden) s3)
    (List.Forall₂.cons hC List.Forall₂.nil)))))
  refine ⟨htot.1, htot.2.trans ?_⟩
  rw [hN]
  simp only [wsum_cmul, dualMix, Fin.sum_univ_four, faceSlots, sub_self, zero_mul, add_zero,
    List.sum_cons, List.sum_nil, nval, c0r, betar]
  have hc0 : (P.c0.den : ℝ) ≠ 0 := by exact_mod_cast hwf.c0d.ne'
  have hbd : (P.beta.den : ℝ) ≠ 0 := by exact_mod_cast hwf.bd.ne'
  have hkd' : (nb.kden : ℝ) ≠ 0 := by exact_mod_cast hkd.ne'
  have hqa : (qa : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  push_cast
  field_simp
  ring

/-- **Soundness of the check**: `mixLb ≥ 0` gives `κ ≤ dualMix` at every point of the box. -/
theorem mix_accept {K : ℝ} (hb : BracketG P.sqb (maskOf P.ps) K) (hK : 0 < K) (hkd : 0 < nb.kden)
    {qa : ℕ} (hq : 0 < qa) {sl : List (List (ℕ × List ℤ))} (hA : 0 ≤ mixLb P nb rb qa sl)
    (hx : ∀ i, |x i| ≤ 1) (hNv : 0 < Nv) :
    (nb.knum : ℝ) / nb.kden + betar P * (ny nb (x 1) / P.nden)
      ≤ dualMix (VV P) (c0r P) (pdir P nb x) R (dot (pdir P nb x) (bT 2))
          (slotW 5 qa (nth sl 0 []) (sN x)) (fun f => slotW 5 qa (faceSlots qa sl f) (sN x)) := by
  have he := mixPoly_eval hwf hR hN hkd hq sl
  have hL := lbFold_le hb he.1 x hx
  have h0 : (0 : ℝ) ≤ (mixLb P nb rb qa sl : ℝ) := by exact_mod_cast hA
  have h3 := le_trans h0 hL
  rw [he.2] at h3
  generalize dualMix (VV P) (c0r P) (pdir P nb x) R (dot (pdir P nb x) (bT 2))
    (slotW 5 qa (nth sl 0 []) (sN x)) (fun f => slotW 5 qa (faceSlots qa sl f) (sN x)) = D at h3 ⊢
  generalize (nb.knum : ℝ) / nb.kden + betar P * (ny nb (x 1) / P.nden) = κ at h3 ⊢
  have hpos : 0 < K * (4 * ((P.c0.den : ℝ) * P.beta.den * nb.kden) * qa * P.nden * P.dv * Nv) := by
    have := hwf.c0d; have := hwf.bd; have := hwf.dv
    have : (0 : ℝ) < P.nden := by exact_mod_cast hwf.nden
    have : (0 : ℝ) < qa := by exact_mod_cast hq
    have : (0 : ℝ) < nb.kden := by exact_mod_cast hkd
    positivity
  have h4 : 0 ≤ K * (4 * ((P.c0.den : ℝ) * P.beta.den * nb.kden) * qa * P.nden * P.dv * Nv) * (D - κ) := by
    rw [mul_assoc]; exact h3
  have := (mul_nonneg_iff_of_pos_left hpos).1 h4
  linarith

/-- **One mixed leaf, with its conclusion `Low`** (the form of `TetMix.mix_step`): `mixOk` and
`μ ≥ p · b_f` give `TetReduction.Low` at the point `x` of the box. -/
theorem mix_accept_low {K : ℝ} (hb : BracketG P.sqb (maskOf P.ps) K) (hK : 0 < K) (hkd : 0 < nb.kden)
    {qa : ℕ} {sl : List (List (ℕ × List ℤ))} (hok : mixOk P nb rb qa sl = true)
    (hx : ∀ i, |x i| ≤ 1) (hNv : 0 < Nv) (hμ : ∀ f, dot (pdir P nb x) (bT f) ≤ dot (pdir P nb x) (bT 2)) :
    Low (VV P) P.verts.length (c0r P) (pdir P nb x) R
      ((nb.knum : ℝ) / nb.kden + betar P * (ny nb (x 1) / P.nden)) := by
  simp only [mixOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hq, h0⟩, h1⟩, h2⟩, h3⟩, hnv⟩, hA⟩ := hok
  have hs := sN_abs hx
  have htop : slotOk 5 qa P.verts.length (topSlot qa) = true := by
    simp [slotOk, topSlot, hnv, Finset.sum_range_succ]
    intro i hi
    interval_cases i <;> rfl
  refine low_of_mix (slotOk_spec hq h0 hs) (fun f => ?_) hμ
    (mix_accept hwf hR hN hb hK hkd hq hA hx hNv)
  fin_cases f
  · exact slotOk_spec hq h1 hs
  · exact slotOk_spec hq h2 hs
  · exact slotOk_spec hq htop hs
  · exact slotOk_spec hq h3 hs

end Main

end PackLean.RD2.TetMixBox

/-! The axioms (expected: `propext`, `Classical.choice`, `Quot.sound`). -/
#print axioms PackLean.RD2.TetMixBox.mixPoly_eval
#print axioms PackLean.RD2.TetMixBox.mix_accept
#print axioms PackLean.RD2.TetMixBox.mix_accept_low
