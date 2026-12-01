import PackLean.Formal.FarAccept
import PackLean.RD2.CaCore

/-!
# RD2 stage 2 (2026-11-28): soundness of the far leaves with affine multipliers (`caAcceptOk`)

Written by hand (Claude, Opus 5.5); no third-party review. Design: `plan/RD2_leaf_rules.md` 1 and 9.

* `lbCubic_le`: `lbCubic` (with `cubSrc`) is a lower bound of `K · Σ_b s_b · gEval Q_b` on `[-1, 1]³`
  (`s₀ := 1`), the cubic analogue of `QuadSem.lbQuad_le`;
* `caQ_gEval`: the value of `caQ` (coefficient by coefficient `G + c·U + cN·N`);
* `caSum_geom`: `Σ_b s_b · gEval (caQ … b) = Kc · N · GC`, where `GC` is the expression of
  `FarAccept.Gexpr` with the constant multipliers replaced by the values at `s` of the affine ones
  (`lamC`, `muC`) and `qlam` by `qa`;
* `caAccept_G`: `caAcceptOk = true` gives `GC ≥ 0` at every vertex of `P_T`, at every rotation of the box;
* `caAccept_bound`: then `S ≥ S̄` inside `T · P_T` (weak duality with `λ_fv = α_fv(s) / qa`,
  `μ = μ(s) / qa`, as `FarAccept.accept_bound`).

The tree walk `cfarRun` and the sandwich are in `PackLean.RD2.CaSandwich`.
-/

namespace PackLean.RD2.CaSound

open PackLean.D28 (FE fadd fsub fneg fsmul fzero fofInt fmul loHi monoLb Quad RBox rboxQ rboxWf rotQ
  combine nth vecGet Mono)
open PackLean.D16 (Prob fdot)
open PackLean.RD2
open PackLean.Formal PackLean.Formal.FieldSem PackLean.Formal.Polytope PackLean.Formal.PolyLP
  PackLean.Formal.QuadSem PackLean.Formal.FarAccept
open PackLean.Formal.PolySem (monoEval monoEval_three)
open PackLean.Formal.PolySemG (BracketG maskOf term_lb)


noncomputable section

/-! ## 1. `lbCubic` -/

/-- The 20 monomials of a cubic (the order of `CaCore.mulIdx`). -/
def cmono (s : Fin 3 → ℝ) : List ℝ :=
  [1, s 0, s 1, s 2, s 0 ^ 2, s 0 * s 1, s 0 * s 2, s 1 ^ 2, s 1 * s 2, s 2 ^ 2,
   s 0 ^ 3, s 0 ^ 2 * s 1, s 0 ^ 2 * s 2, s 0 * s 1 ^ 2, s 0 * s 1 * s 2, s 0 * s 2 ^ 2,
   s 1 ^ 3, s 1 ^ 2 * s 2, s 1 * s 2 ^ 2, s 2 ^ 3]

/-- Their exponents. -/
def cExp : List Mono :=
  [[0, 0, 0], [1, 0, 0], [0, 1, 0], [0, 0, 1], [2, 0, 0], [1, 1, 0], [1, 0, 1], [0, 2, 0], [0, 1, 1],
   [0, 0, 2], [3, 0, 0], [2, 1, 0], [2, 0, 1], [1, 2, 0], [1, 1, 1], [1, 0, 2], [0, 3, 0], [0, 2, 1],
   [0, 1, 2], [0, 0, 3]]

/-- `s_b` with `s₀ := 1`. -/
def sv (s : Fin 3 → ℝ) (b : ℕ) : ℝ := [1, s 0, s 1, s 2].getD b 0

theorem cterm_lb {ps : List ℕ} {sqb : List (ℤ × ℤ)} {K : ℝ} (hb : BracketG sqb (maskOf ps) K)
    {s : Fin 3 → ℝ} (hs : ∀ i, |s i| ≤ 1) (i : ℕ) (hi : i < 20) (g : FE) (hg : Len ps g) :
    ((monoLb (cubKind i) (loHi sqb g) : ℤ) : ℝ) ≤ K * (fval ps g * (cmono s).getD i 0) := by
  have h := term_lb hb (cExp.getD i []) g (by interval_cases i <;> rfl) hg s hs
  interval_cases i <;> simpa [cExp, cubKind, cmono, monoEval_three, pow_two, pow_succ] using h

theorem cubSrc_eq : cubSrc =
    [[(0, 0)], [(0, 1), (1, 0)], [(0, 2), (2, 0)], [(0, 3), (3, 0)], [(0, 4), (1, 1)],
     [(0, 5), (1, 2), (2, 1)], [(0, 6), (1, 3), (3, 1)], [(0, 7), (2, 2)], [(0, 8), (2, 3), (3, 2)],
     [(0, 9), (3, 3)], [(1, 4)], [(1, 5), (2, 4)], [(1, 6), (3, 4)], [(1, 7), (2, 5)],
     [(1, 8), (2, 6), (3, 5)], [(1, 9), (3, 6)], [(2, 7)], [(2, 8), (3, 7)], [(2, 9), (3, 8)],
     [(3, 9)]] := by decide

theorem foldl_int_sum {α : Type*} (f : α → ℤ) :
    ∀ (L : List α) (a : ℤ), L.foldl (fun acc x => acc + f x) a = a + (L.map f).sum
  | [], a => by simp
  | x :: L, a => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [foldl_int_sum f L]; ring

/-- The entry `t` of the `b`-th quadratic. -/
def ent2 (nb : ℕ) (Qs : List (List FE)) (b t : ℕ) : FE := nth (nth Qs b []) t (fzero nb)

/-- Four quadratics with 10 coefficients of the right length. -/
def QsOk (ps : List ℕ) (Qs : List (List FE)) : Prop := Qs.length = 4 ∧ ∀ Q ∈ Qs, AccOk ps Q

theorem len_ent2 {ps : List ℕ} {Qs : List (List FE)} (h : QsOk ps Qs) (b t : ℕ) :
    Len ps (ent2 (2 ^ ps.length) Qs b t) := by
  unfold ent2 nth
  rcases lt_or_ge b Qs.length with hb | hb
  · rw [List.getD_eq_getElem _ _ hb]
    have hQ := h.2 _ (List.getElem_mem hb)
    rcases lt_or_ge t (Qs[b]).length with ht | ht
    · rw [List.getD_eq_getElem _ _ ht]; exact hQ.2 _ (List.getElem_mem ht)
    · rw [List.getD_eq_default _ _ ht]; exact len_fzero ps
  · rw [List.getD_eq_default _ _ hb]; simp only [List.getD_nil]; exact len_fzero ps

/-- The value of an `AccOk` quadratic by entries. -/
theorem gEval_ent {ps : List ℕ} {Q : List FE} (hQ : AccOk ps Q) (nb : ℕ) (s : Fin 3 → ℝ) :
    gEval ps Q s = ((List.range 10).map fun t => fval ps (nth Q t (fzero nb)) * (qmono s).getD t 0).sum := by
  obtain ⟨hl, _⟩ := hQ
  match Q, hl with
  | [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9], _ =>
    simp [gEval, qmono, nth, show List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] from rfl]

/-- The combinatorial identity behind `cubSrc`: the cubic coefficients are `Σ_{(b, t)} Q_b[t]`. -/
theorem src_identity (v : ℕ → ℕ → ℝ) (s : Fin 3 → ℝ) :
    ((List.zip (List.range 20) cubSrc).map fun x =>
        (x.2.map fun bt => v bt.1 bt.2).sum * (cmono s).getD x.1 0).sum
      = ((List.range 4).map fun b => sv s b *
          ((List.range 10).map fun t => v b t * (qmono s).getD t 0).sum).sum := by
  rw [cubSrc_eq]
  simp [cmono, qmono, sv, show List.range 20 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
    17, 18, 19] from rfl, show List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] from rfl,
    show List.range 4 = [0, 1, 2, 3] from rfl]
  ring

/-- **`lbCubic`** is a lower bound of `K · Σ_b s_b · gEval Q_b` on `[-1, 1]³`. -/
theorem lbCubic_le {P : Prob} {K : ℝ} (hb : BracketG P.sqb (maskOf P.ps) K) (hnb : P.nb = 2 ^ P.ps.length)
    {s : Fin 3 → ℝ} (hs : ∀ i, |s i| ≤ 1) {Qs : List (List FE)} (hQ : QsOk P.ps Qs) :
    (lbCubic P Qs cubSrc : ℝ)
      ≤ K * ((List.range 4).map fun b => sv s b * gEval P.ps (nth Qs b []) s).sum := by
  have hsrc : ∀ x ∈ List.zip (List.range 20) cubSrc, x.1 < 20 := by
    intro x hx
    exact List.mem_range.1 (List.of_mem_zip hx).1
  have hc : ∀ L : List (ℕ × ℕ),
      Len P.ps (L.foldl (fun a (bt : ℕ × ℕ) => fadd a (nth (nth Qs bt.1 []) bt.2 (fzero P.nb))) (fzero P.nb)) ∧
      fval P.ps (L.foldl (fun a (bt : ℕ × ℕ) => fadd a (nth (nth Qs bt.1 []) bt.2 (fzero P.nb))) (fzero P.nb))
        = (L.map fun bt => fval P.ps (ent2 P.nb Qs bt.1 bt.2)).sum := by
    intro L
    have lz : Len P.ps (fzero P.nb) := by rw [hnb]; exact len_fzero _
    obtain ⟨h1, h2⟩ := fval_foldl (ps := P.ps) (fun (bt : ℕ × ℕ) => ent2 P.nb Qs bt.1 bt.2) L (fzero P.nb)
      (fun bt _ => by rw [hnb]; exact len_ent2 hQ _ _) lz
    rw [fval_fzero, zero_add] at h2
    exact ⟨h1, h2⟩
  unfold lbCubic
  rw [foldl_int_sum, zero_add, Int.cast_list_sum, List.map_map]
  refine le_trans (list_sum_le _ _ (fun x => K * ((x.2.map fun bt => fval P.ps (ent2 P.nb Qs bt.1 bt.2)).sum
    * (cmono s).getD x.1 0)) fun x hx => ?_) (le_of_eq ?_)
  · show ((monoLb (cubKind x.1) (loHi P.sqb _) : ℤ) : ℝ) ≤ _
    rw [← (hc x.2).2]
    exact cterm_lb hb hs x.1 (hsrc x hx) _ (hc x.2).1
  · rw [List.sum_map_mul_left, src_identity (fun b t => fval P.ps (ent2 P.nb Qs b t)) s]
    congr 2
    refine List.map_congr_left fun b hb' => ?_
    have hb4 : b < Qs.length := by rw [hQ.1]; exact List.mem_range.1 hb'
    have hQb : AccOk P.ps (nth Qs b []) := by
      unfold nth; rw [List.getD_eq_getElem _ _ hb4]; exact hQ.2 _ (List.getElem_mem hb4)
    rw [gEval_ent hQb P.nb s]
    rfl

/-! ## 2. The value of `caQ` -/

theorem zw_fadd {ps : List ℕ} : ∀ (A B : List FE) (m : List ℝ), (∀ a ∈ A, Len ps a) → (∀ b ∈ B, Len ps b) →
    A.length = B.length →
      (List.zipWith (fun (e : FE) (x : ℝ) => fval ps e * x) (List.zipWith fadd A B) m).sum
        = (List.zipWith (fun (e : FE) (x : ℝ) => fval ps e * x) A m).sum
          + (List.zipWith (fun (e : FE) (x : ℝ) => fval ps e * x) B m).sum
  | [], [], _, _, _, _ => by simp
  | [], _ :: _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, _, _ => by simp
  | a :: A, b :: B, x :: m, ha, hb, h => by
    simp only [List.zipWith_cons_cons, List.sum_cons]
    rw [zw_fadd A B m (fun e he => ha e (List.mem_cons_of_mem _ he)) (fun e he => hb e (List.mem_cons_of_mem _ he))
      (by simpa using h), fval_fadd (ha a (List.mem_cons_self ..)) (hb b (List.mem_cons_self ..))]
    ring

theorem len_zw_fadd {ps : List ℕ} : ∀ (A B : List FE), (∀ a ∈ A, Len ps a) → (∀ b ∈ B, Len ps b) →
    ∀ e ∈ List.zipWith fadd A B, Len ps e
  | [], _, _, _, e, he => by simp at he
  | _ :: _, [], _, _, e, he => by simp at he
  | a :: A, b :: B, ha, hb, e, he => by
    simp only [List.zipWith_cons_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact len_fadd (ha a (List.mem_cons_self ..)) (hb b (List.mem_cons_self ..))
    · exact len_zw_fadd A B (fun x hx => ha x (List.mem_cons_of_mem _ hx))
        (fun x hx => hb x (List.mem_cons_of_mem _ hx)) e he

theorem zw_smulc {ps : List ℕ} (c : ℤ) : ∀ (U : List FE) (m : List ℝ),
    (List.zipWith (fun (e : FE) (x : ℝ) => fval ps e * x) (U.map (fsmul c)) m).sum
      = c * (List.zipWith (fun (e : FE) (x : ℝ) => fval ps e * x) U m).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | u :: U, x :: m => by
    simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons]
    rw [zw_smulc c U m, fval_fsmul]; ring

theorem zw_smulN {ps : List ℕ} (cN : FE) : ∀ (N : Quad) (m : List ℝ),
    (List.zipWith (fun (e : FE) (x : ℝ) => fval ps e * x) (N.map (fun r => fsmul r cN)) m).sum
      = fval ps cN * (List.zipWith (fun (d : ℤ) (x : ℝ) => (d : ℝ) * x) N m).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | r :: N, x :: m => by
    simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons]
    rw [zw_smulN cN N m, fval_fsmul]; ring

/-- The shape of `caQ`: coefficient by coefficient `G + c·U + cN·N`. -/
theorem shape_spec {ps : List ℕ} {G U : List FE} (hG : AccOk ps G) (hU : AccOk ps U) {N : Quad}
    (hN : N.length = 10) {cN : FE} (hc : Len ps cN) (c : ℤ) (s : Fin 3 → ℝ) :
    AccOk ps (List.zipWith fadd (List.zipWith fadd G (U.map (fsmul c))) (N.map (fun r => fsmul r cN))) ∧
    gEval ps (List.zipWith fadd (List.zipWith fadd G (U.map (fsmul c))) (N.map (fun r => fsmul r cN))) s
      = gEval ps G s + c * gEval ps U s + fval ps cN * qEval N s := by
  obtain ⟨hGl, hGa⟩ := hG
  obtain ⟨hUl, hUa⟩ := hU
  have hU' : ∀ a ∈ U.map (fsmul c), Len ps a := by
    intro a ha; simp only [List.mem_map] at ha; obtain ⟨u, hu, rfl⟩ := ha; exact len_fsmul c (hUa u hu)
  have hN' : ∀ a ∈ N.map (fun r => fsmul r cN), Len ps a := by
    intro a ha; simp only [List.mem_map] at ha; obtain ⟨u, _, rfl⟩ := ha; exact len_fsmul u hc
  have hGU := len_zw_fadd G _ hGa hU'
  refine ⟨⟨by simp [hGl, hUl, hN], len_zw_fadd _ _ hGU hN'⟩, ?_⟩
  unfold gEval qEval
  rw [zw_fadd _ _ _ hGU hN' (by simp [hGl, hUl, hN]), zw_fadd _ _ _ hGa hU' (by simp [hGl, hUl]),
    zw_smulc, zw_smulN]

section Raw

variable (P : Prob)

/-- `caG`'s coefficient of `Rq_t` (copied from `CaCore.caG`). -/
def coefC (ts : List CTerm) (b t : ℕ) : FE :=
  let k := P.nb; let ps := P.ps
  let a1 : Int := (P.dn0 : Int) * P.dp * P.d0.den * P.sbar.2 * P.tt.2
  let i := t / 3; let j := t % 3
  ts.foldl (fun acc (tm : CTerm) =>
    let n := nth P.normals tm.f []; let v := nth P.verts tm.v []
    fadd acc (fsmul (nth tm.a b 0 * a1) (fmul ps (vecGet n i k) (vecGet v j k)))) (fzero k)

/-- `caQ`'s coefficient of `N` (copied from `CaCore.caQ`). -/
def cNC (qa : ℕ) (mu : List Int) (ts : List CTerm) (w : List FE) (b : ℕ) : FE :=
  let k := P.nb; let ps := P.ps
  let d0d : Int := P.d0.den
  let sn := P.sbar.1; let sd : Int := P.sbar.2
  let tn := P.tt.1; let td : Int := P.tt.2
  let dn : Int := P.dn; let dv : Int := P.dv; let dn0 : Int := P.dn0; let dp : Int := P.dp
  let kD := dn * dv * dn0 * dp * sd * td
  let kS := dn * dv * dn0 * dp * d0d * td
  let kT := dv * dn0 * d0d * sd
  let mb : Int := nth mu b 0
  let nw : FE := ts.foldl (fun acc (tm : CTerm) =>
    fadd acc (fsmul (nth tm.a b 0) (fdot ps k (nth P.normals tm.f []) w))) (fzero k)
  let sT : Int := if b == 0 then (qa : Int) * sn * kS else 0
  fadd (fsub (fsmul (mb * kD) P.d0.num) (fofInt k sT)) (fsmul (tn * kT) nw)

theorem caG_eq (Rq : List Quad) (ts : List CTerm) (b : ℕ) :
    caG P Rq ts b = combine P.nb ((List.range 9).map fun t => (coefC P ts b t, nth Rq t [])) := rfl

theorem caU_eq (Rq : List Quad) (w : List FE) :
    caU P Rq w = combine P.nb ((List.range 9).map fun t =>
      (fmul P.ps (vecGet w (t / 3) P.nb) (vecGet P.n0 (t % 3) P.nb), nth Rq t [])) := rfl

theorem caQ_eq (qa : ℕ) (N : Quad) (mu : List Int) (ts : List CTerm) (G U : List FE) (w : List FE) (b : ℕ) :
    caQ P qa N mu ts G U w b = List.zipWith fadd (List.zipWith fadd G (U.map (fsmul (nth mu b 0 * P.tt.1 * ckU P))))
      (N.map (fun r => fsmul r (cNC P qa mu ts w b))) := rfl

/-- The value of `Σ_b s_b Q_b` with real multipliers `lam`, `mu` and `q` in place of `qlam`
(the polynomial `FarAccept.rawA` with real multipliers). -/
def rawC (ts : List CTerm) (lam : CTerm → ℝ) (mu q : ℝ) (w : List FE) (e : ℕ → ℕ → ℝ) (Nv : ℝ) : ℝ :=
  (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
    ((ts.map fun tm => lam tm * ((ca1 P : ℝ) * (nI P tm.f i * vI P tm.v j))).sum
      + mu * (((P.tt.1 * ckU P : ℤ) : ℝ) * (FarAccept.ent P.ps P.nb w i * oI P j))) * e i j)
  + (mu * ((ckD P : ℝ) * fval P.ps P.d0.num) - q * (((P.sbar.1 * ckS P : ℤ) : ℝ))
      + ((P.tt.1 * ckT P : ℤ) : ℝ) * (ts.map fun tm => lam tm *
          (nI P tm.f 0 * FarAccept.ent P.ps P.nb w 0 + nI P tm.f 1 * FarAccept.ent P.ps P.nb w 1
            + nI P tm.f 2 * FarAccept.ent P.ps P.nb w 2)).sum) * Nv

end Raw

theorem fval_coefC {P : Prob} (hwf : WF P) (ts : List CTerm) (b t : ℕ) :
    Len P.ps (coefC P ts b t) ∧ fval P.ps (coefC P ts b t)
      = (ts.map fun tm => ((nth tm.a b 0 : ℤ) : ℝ) * ((ca1 P : ℝ) * (nI P tm.f (t / 3) * vI P tm.v (t % 3)))).sum := by
  have lz : Len P.ps (fzero P.nb) := by rw [hwf.nb]; exact len_fzero _
  obtain ⟨h1, h2⟩ := fval_foldl (ps := P.ps) (fun (tm : CTerm) => fsmul (nth tm.a b 0 * ca1 P)
    (fmul P.ps (vecGet (nth P.normals tm.f []) (t / 3) P.nb) (vecGet (nth P.verts tm.v []) (t % 3) P.nb))) ts
    (fzero P.nb) (fun tm _ => len_fsmul _ (len_fmul (len_get hwf.nb hwf.normals _ _) (len_get hwf.nb hwf.verts _ _)))
    lz
  refine ⟨h1, ?_⟩
  have e : coefC P ts b t = ts.foldl (fun acc (tm : CTerm) => fadd acc (fsmul (nth tm.a b 0 * ca1 P)
    (fmul P.ps (vecGet (nth P.normals tm.f []) (t / 3) P.nb) (vecGet (nth P.verts tm.v []) (t % 3) P.nb))))
    (fzero P.nb) := rfl
  rw [e, h2, fval_fzero, zero_add]
  congr 1
  refine List.map_congr_left fun tm _ => ?_
  rw [fval_fsmul, fval_fmul (len_get hwf.nb hwf.normals _ _) (len_get hwf.nb hwf.verts _ _), Int.cast_mul]
  simp only [nI, vI, FarAccept.ent]
  ring

theorem fval_cNC {P : Prob} (hwf : WF P) (qa : ℕ) (mu : List Int) (ts : List CTerm)
    (hts : ∀ tm ∈ ts, tm.f < P.normals.length) {w : List FE} (hw : LenV P.ps w) (b : ℕ) :
    Len P.ps (cNC P qa mu ts w b) ∧ fval P.ps (cNC P qa mu ts w b)
      = ((nth mu b 0 : ℤ) : ℝ) * ((ckD P : ℝ) * fval P.ps P.d0.num)
        - (if b = 0 then (qa : ℝ) else 0) * (((P.sbar.1 * ckS P : ℤ) : ℝ))
        + ((P.tt.1 * ckT P : ℤ) : ℝ) * (ts.map fun tm => ((nth tm.a b 0 : ℤ) : ℝ) *
          (nI P tm.f 0 * FarAccept.ent P.ps P.nb w 0 + nI P tm.f 1 * FarAccept.ent P.ps P.nb w 1
            + nI P tm.f 2 * FarAccept.ent P.ps P.nb w 2)).sum := by
  have lz : Len P.ps (fzero P.nb) := by rw [hwf.nb]; exact len_fzero _
  have hd := fun tm (htm : tm ∈ ts) => fval_fdot hwf.nb (lenV_nth hwf.normals (hts tm htm)) hw
  obtain ⟨h1, h2⟩ := fval_foldl (ps := P.ps) (fun (tm : CTerm) => fsmul (nth tm.a b 0)
    (fdot P.ps P.nb (nth P.normals tm.f []) w)) ts (fzero P.nb)
    (fun tm htm => len_fsmul _ (hd tm htm).1) lz
  have la := len_fsmul (nth mu b 0 * ckD P) hwf.d0
  have lb : Len P.ps (fofInt P.nb (if b == 0 then (qa : ℤ) * P.sbar.1 * ckS P else 0)) := by
    rw [hwf.nb]; exact len_fofInt _ _
  have lc := len_fsmul (P.tt.1 * ckT P) h1
  refine ⟨len_fadd (len_fsub la lb) lc, ?_⟩
  have e : cNC P qa mu ts w b = fadd (fsub (fsmul (nth mu b 0 * ckD P) P.d0.num)
      (fofInt P.nb (if b == 0 then (qa : ℤ) * P.sbar.1 * ckS P else 0)))
      (fsmul (P.tt.1 * ckT P) (ts.foldl (fun acc (tm : CTerm) => fadd acc (fsmul (nth tm.a b 0)
        (fdot P.ps P.nb (nth P.normals tm.f []) w))) (fzero P.nb))) := rfl
  have hfo : ∀ c : ℤ, fval P.ps (fofInt P.nb c) = c := fun c => by rw [hwf.nb]; exact fval_fofInt _ _
  rw [e, fval_fadd (len_fsub la lb) lc, fval_fsub la lb, fval_fsmul, fval_fsmul, h2, hfo, fval_fzero, zero_add]
  have h3 : (ts.map fun tm => fval P.ps (fsmul (nth tm.a b 0) (fdot P.ps P.nb (nth P.normals tm.f []) w))).sum
      = (ts.map fun tm => ((nth tm.a b 0 : ℤ) : ℝ) * (nI P tm.f 0 * FarAccept.ent P.ps P.nb w 0 + nI P tm.f 1 * FarAccept.ent P.ps P.nb w 1
            + nI P tm.f 2 * FarAccept.ent P.ps P.nb w 2)).sum := by
    congr 1
    refine List.map_congr_left fun tm htm => ?_
    rw [fval_fsmul, (hd tm htm).2]
    simp only [nI]
  rw [h3]
  by_cases hb : b = 0
  · subst hb
    rw [if_pos (show ((0 : ℕ) == 0) = true from rfl), if_pos rfl]
    simp only [Int.cast_mul, Int.cast_natCast]
    ring
  · have e1 : (b == 0) = false := by simpa using hb
    rw [if_neg (by rw [e1]; exact Bool.false_ne_true), if_neg hb, Int.cast_zero, zero_mul, sub_zero]
    simp only [Int.cast_mul]
    ring

theorem combine_spec {P : Prob} (hwf : WF P) {Rq : List Quad} (hRq : Rq.length = 9)
    (hRq' : ∀ e ∈ Rq, e.length = 10) (c : ℕ → FE) (hc : ∀ t, Len P.ps (c t)) (s : Fin 3 → ℝ) :
    AccOk P.ps (combine P.nb ((List.range 9).map fun t => (c t, nth Rq t []))) ∧
      gEval P.ps (combine P.nb ((List.range 9).map fun t => (c t, nth Rq t []))) s
        = ((List.range 9).map fun t => fval P.ps (c t) * qEval (nth Rq t []) s).sum := by
  have ht : TermsOk P.ps ((List.range 9).map fun t => (c t, nth Rq t [])) := by
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    refine ⟨hc t, hRq' _ ?_⟩
    unfold nth; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  obtain ⟨h1, h2⟩ := gEval_combine s ht
  rw [← hwf.nb] at h1 h2
  refine ⟨h1, ?_⟩
  rw [h2, List.map_map]
  rfl

/-- **The value of `caQ`** for the `b`-th coefficients. -/
theorem caQ_spec {P : Prob} (hwf : WF P) (qa : ℕ) (mu : List Int) {ts : List CTerm}
    (hts : ∀ tm ∈ ts, tm.f < P.normals.length) {w : List FE} (hw : LenV P.ps w) {Rq : List Quad}
    (hRq : Rq.length = 9) (hRq' : ∀ e ∈ Rq, e.length = 10) {N : Quad} (hN : N.length = 10)
    (s : Fin 3 → ℝ) (b : ℕ) :
    AccOk P.ps (caQ P qa N mu ts (caG P Rq ts b) (caU P Rq w) w b) ∧
    gEval P.ps (caQ P qa N mu ts (caG P Rq ts b) (caU P Rq w) w b) s
      = rawC P ts (fun tm => ((nth tm.a b 0 : ℤ) : ℝ)) ((nth mu b 0 : ℤ) : ℝ) (if b = 0 then (qa : ℝ) else 0) w
          (fun i j => qEval (nth Rq (3 * i + j) []) s) (qEval N s) := by
  obtain ⟨hG1, hG2⟩ := combine_spec hwf hRq hRq' (coefC P ts b) (fun t => (fval_coefC hwf ts b t).1) s
  have hm := fun i j => fmul_spec P.ps _ _ (len_get1 hwf.nb hw i) (len_get1 hwf.nb hwf.n0 j)
  obtain ⟨hU1, hU2⟩ := combine_spec hwf hRq hRq' (fun t => fmul P.ps (vecGet w (t / 3) P.nb)
    (vecGet P.n0 (t % 3) P.nb)) (fun t => (hm (t / 3) (t % 3)).1) s
  have hc := fval_cNC hwf qa mu ts hts hw b
  rw [caQ_eq, caG_eq, caU_eq]
  obtain ⟨hA, hV⟩ := shape_spec hG1 hU1 hN hc.1 (nth mu b 0 * P.tt.1 * ckU P) s
  refine ⟨hA, ?_⟩
  rw [hV, hG2, hU2, hc.2]
  simp only [(fval_coefC hwf ts b _).2, rawC, show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, add_zero, Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, (hm _ _).2]
  simp only [oI, FarAccept.ent, Int.cast_mul]
  ring

/-! ## 3. The sum over `b` and the geometric meaning -/

/-- The value at `s` of the affine multiplier of a term (times `qa`). -/
def lamC (s : Fin 3 → ℝ) (tm : CTerm) : ℝ := ((List.range 4).map fun b => sv s b * ((nth tm.a b 0 : ℤ) : ℝ)).sum

/-- The value at `s` of the affine `μ` (times `qa`). -/
def muC (s : Fin 3 → ℝ) (mu : List Int) : ℝ := ((List.range 4).map fun b => sv s b * ((nth mu b 0 : ℤ) : ℝ)).sum

theorem lsum_lam (s : Fin 3 → ℝ) (X : CTerm → ℝ) :
    ∀ L : List CTerm, (L.map fun tm => lamC s tm * X tm).sum
      = ((List.range 4).map fun b => sv s b * (L.map fun tm => ((nth tm.a b 0 : ℤ) : ℝ) * X tm).sum).sum
  | [] => by simp [show List.range 4 = [0, 1, 2, 3] from rfl]
  | tm :: L => by
    simp only [List.map_cons, List.sum_cons]
    rw [lsum_lam s X L]
    simp only [lamC, show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    ring

theorem rawC_sum (P : Prob) (ts : List CTerm) (qa : ℕ) (mu : List Int) (w : List FE) (e : ℕ → ℕ → ℝ) (Nv : ℝ)
    (s : Fin 3 → ℝ) :
    ((List.range 4).map fun b => sv s b * rawC P ts (fun tm => ((nth tm.a b 0 : ℤ) : ℝ)) ((nth mu b 0 : ℤ) : ℝ)
        (if b = 0 then (qa : ℝ) else 0) w e Nv).sum
      = rawC P ts (lamC s) (muC s mu) qa w e Nv := by
  simp only [rawC, lsum_lam, muC]
  simp only [show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    sv, Finset.sum_range_succ, Finset.sum_range_zero, if_pos, List.getD_cons_zero, List.getD_cons_succ]
  norm_num
  ring

section Geom

variable (P : Prob)

/-- What an accepted box certifies at one point (divided by `K · N`): `Gexpr` with real multipliers. -/
def GCW (ts : List CTerm) (lam : CTerm → ℝ) (mu q : ℝ) (R : M3) (W : E3) : ℝ :=
  (ts.map fun tm => lam tm * dot (NCv P tm.f) (mv R (Vv P tm.v))).sum + mu * D0r P
    - q * Sb P + Tr P * (ts.map fun tm => lam tm * dot (NCv P tm.f) W).sum
    + mu * Tr P * dot (mv R (N0v P)) W

end Geom

/-- **`rawC = K · N · GCW`** when the entries are `N · R` (as `FarAccept.rawA_geom`). -/
theorem rawC_geom {P : Prob} (hd : Dens P) (ts : List CTerm) (lam : CTerm → ℝ) (mu q : ℝ) (w : List FE)
    (R : M3) (Nv : ℝ) (e : ℕ → ℕ → ℝ) (he : ∀ i j : Fin 3, e i.val j.val = Nv * R i j) :
    rawC P ts lam mu q w e Nv = Kc P * Nv * GCW P ts lam mu q R (Wv P w) := by
  have hdn : (P.dn : ℝ) ≠ 0 := by have := hd.dn; positivity
  have hdv : (P.dv : ℝ) ≠ 0 := by have := hd.dv; positivity
  have hdn0 : (P.dn0 : ℝ) ≠ 0 := by have := hd.dn0; positivity
  have hdp : (P.dp : ℝ) ≠ 0 := by have := hd.dp; positivity
  have hd0 : (P.d0.den : ℝ) ≠ 0 := by have := hd.d0; positivity
  have hsd : (P.sbar.2 : ℝ) ≠ 0 := by have := hd.sd; positivity
  have htd : (P.tt.2 : ℝ) ≠ 0 := by have := hd.td; positivity
  obtain ⟨nr, hn1, hn2⟩ : ∃ nr : ℕ → ℕ → ℝ, (∀ f i, nI P f i = P.dn * nr f i) ∧
      ∀ f (i : Fin 3), NCv P f i = nr f i.val :=
    ⟨fun f i => nI P f i / P.dn, fun f i => by field_simp, fun f i => rfl⟩
  obtain ⟨vr, hv1, hv2⟩ : ∃ vr : ℕ → ℕ → ℝ, (∀ l j, vI P l j = P.dv * vr l j) ∧
      ∀ l (j : Fin 3), Vv P l j = vr l j.val :=
    ⟨fun l j => vI P l j / P.dv, fun l j => by field_simp, fun l j => rfl⟩
  obtain ⟨orr, ho1, ho2⟩ : ∃ orr : ℕ → ℝ, (∀ j, oI P j = P.dn0 * orr j) ∧
      ∀ (j : Fin 3), N0v P j = orr j.val :=
    ⟨fun j => oI P j / P.dn0, fun j => by field_simp, fun j => rfl⟩
  obtain ⟨wr, hw1, hw2⟩ : ∃ wr : ℕ → ℝ, (∀ j, FarAccept.ent P.ps P.nb w j = P.dp * wr j) ∧
      ∀ (j : Fin 3), Wv P w j = wr j.val :=
    ⟨fun j => FarAccept.ent P.ps P.nb w j / P.dp, fun j => by field_simp, fun j => rfl⟩
  have hD : fval P.ps P.d0.num = P.d0.den * D0r P := by unfold D0r; field_simp
  have hS : (P.sbar.1 : ℝ) = P.sbar.2 * Sb P := by unfold Sb; field_simp
  have hT : (P.tt.1 : ℝ) = P.tt.2 * Tr P := by unfold Tr; field_simp
  have e00 := he 0 0; have e01 := he 0 1; have e02 := he 0 2
  have e10 := he 1 0; have e11 := he 1 1; have e12 := he 1 2
  have e20 := he 2 0; have e21 := he 2 1; have e22 := he 2 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at e00 e01 e02 e10 e11 e12 e20 e21 e22
  unfold rawC GCW
  simp only [dot, mv_apply, Fin.sum_univ_three, hn2, hv2, ho2, hw2, Fin.val_zero, Fin.val_one,
    Fin.val_two, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hn1, hv1, ho1, hw1,
    e00, e01, e02, e10, e11, e12, e20, e21, e22, ca1, ckU, ckD, ckS, ckT]
  push_cast
  rw [hD, hS, hT]
  unfold Kc
  induction ts with
  | nil => simp only [List.map_nil, List.sum_nil]; ring
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    linear_combination ih

theorem nth_map_range {α : Type*} (f : ℕ → α) {n b : ℕ} (hb : b < n) (d : α) :
    nth ((List.range n).map f) b d = f b := by
  unfold nth
  rw [List.getD_eq_getElem _ _ (by simpa using hb)]
  simp

/-- **The value of the cubic of `caAcceptOk`** at a point of the box: `K · N · GCW` (and the four
quadratics are well formed). -/
theorem ca_value {P : Prob} (hwf : WF P) (hd : Dens P) (qa : ℕ) (mu : List Int) {ts : List CTerm}
    (hts : ∀ tm ∈ ts, tm.f < P.normals.length) {w : List FE} (hw : LenV P.ps w) {Rq : List Quad}
    (hRq : Rq.length = 9) (hRq' : ∀ e ∈ Rq, e.length = 10) {N : Quad} (hN : N.length = 10)
    (s : Fin 3 → ℝ) {R : M3} {Nv : ℝ}
    (hR : ∀ i j : Fin 3, qEval (nth Rq (3 * i.val + j.val) []) s = Nv * R i j) (hNv : qEval N s = Nv) :
    QsOk P.ps ((List.range 4).map fun b => caQ P qa N mu ts (nth ((List.range 4).map (caG P Rq ts)) b [])
        (caU P Rq w) w b) ∧
      ((List.range 4).map fun b => sv s b * gEval P.ps (nth ((List.range 4).map fun b =>
          caQ P qa N mu ts (nth ((List.range 4).map (caG P Rq ts)) b []) (caU P Rq w) w b) b []) s).sum
        = Kc P * Nv * GCW P ts (lamC s) (muC s mu) qa R (Wv P w) := by
  have hQ : ∀ b ∈ List.range 4, caQ P qa N mu ts (nth ((List.range 4).map (caG P Rq ts)) b []) (caU P Rq w) w b
      = caQ P qa N mu ts (caG P Rq ts b) (caU P Rq w) w b := by
    intro b hb; rw [nth_map_range _ (List.mem_range.1 hb)]
  refine ⟨⟨by simp, fun Q hQm => ?_⟩, ?_⟩
  · simp only [List.mem_map] at hQm
    obtain ⟨b, hb, rfl⟩ := hQm
    rw [hQ b hb]
    exact (caQ_spec hwf qa mu hts hw hRq hRq' hN s b).1
  · rw [← rawC_geom hd ts (lamC s) (muC s mu) qa w R Nv (fun i j => qEval (nth Rq (3 * i + j) []) s) (fun i j => hR i j), ← hNv,
      ← rawC_sum P ts qa mu w _ (qEval N s) s]
    congr 1
    refine List.map_congr_left fun b hb => ?_
    rw [nth_map_range _ (List.mem_range.1 hb), hQ b hb, (caQ_spec hwf qa mu hts hw hRq hRq' hN s b).2]

/-! ## 4. Accepted boxes -/

theorem foldl_coef (ts : List CTerm) (b : ℕ) :
    coefSum ts b = (ts.map fun tm => nth tm.a b 0).sum := by
  unfold coefSum
  rw [foldl_int_sum (fun tm : CTerm => nth tm.a b 0), zero_add]

/-- What `linNonneg` says: the affine function is `≥ 0` on `[-1, 1]³`. -/
theorem linNonneg_spec {l : List Int} (h : linNonneg l = true) {s : Fin 3 → ℝ} (hs : ∀ i, |s i| ≤ 1) :
    0 ≤ ((List.range 4).map fun b => sv s b * ((nth l b 0 : ℤ) : ℝ)).sum := by
  match l, h with
  | [a0, a1, a2, a3], h =>
    simp only [linNonneg, decide_eq_true_eq] at h
    have h0 : |a1| + |a2| + |a3| ≤ a0 := by simpa [Int.natCast_natAbs] using h
    have h' : (|(a1 : ℝ)| + |(a2 : ℝ)| + |(a3 : ℝ)|) ≤ a0 := by exact_mod_cast h0
    simp only [show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, sv, nth, List.getD_cons_zero, List.getD_cons_succ]
    have b1 : -(|(a1 : ℝ)|) ≤ s 0 * a1 := by
      have := abs_mul (s 0) (a1 : ℝ); have := abs_le.1 (hs 0)
      have : |s 0 * a1| ≤ |(a1 : ℝ)| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hs 0)
      linarith [neg_abs_le (s 0 * (a1 : ℝ))]
    have b2 : -(|(a2 : ℝ)|) ≤ s 1 * a2 := by
      have : |s 1 * a2| ≤ |(a2 : ℝ)| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hs 1)
      linarith [neg_abs_le (s 1 * (a2 : ℝ))]
    have b3 : -(|(a3 : ℝ)|) ≤ s 2 * a3 := by
      have : |s 2 * a3| ≤ |(a3 : ℝ)| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hs 2)
      linarith [neg_abs_le (s 2 * (a3 : ℝ))]
    linarith

/-- What `ctermsOk` says at a point `s` of the box. -/
theorem cterms_spec {P : Prob} {qa : ℕ} {mu : List Int} {ts : List CTerm} (h : ctermsOk P qa mu ts = true)
    {s : Fin 3 → ℝ} (hs : ∀ i, |s i| ≤ 1) :
    (∀ tm ∈ ts, tm.f < P.normals.length ∧ tm.v < P.verts.length ∧ 0 ≤ lamC s tm) ∧ 0 ≤ muC s mu ∧
      (ts.map fun tm => lamC s tm).sum = qa := by
  simp only [ctermsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, hmu⟩, c0⟩, c1⟩, c2⟩, c3⟩ := h
  refine ⟨fun tm htm => ?_, linNonneg_spec hmu hs, ?_⟩
  · obtain ⟨⟨a, b⟩, c⟩ := h1 tm htm
    exact ⟨a, b, linNonneg_spec c hs⟩
  · have e := lsum_lam s (fun _ => 1) ts
    simp only [mul_one] at e
    rw [e]
    rw [foldl_coef] at c0 c1 c2 c3
    have k : ∀ b, (ts.map fun tm => ((nth tm.a b 0 : ℤ) : ℝ)).sum = (((ts.map fun tm => nth tm.a b 0).sum : ℤ) : ℝ) := by
      intro b; rw [Int.cast_list_sum, List.map_map]; rfl
    simp only [show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, k, c0, c1, c2, c3, sv, List.getD_cons_zero, List.getD_cons_succ]
    push_cast
    ring

/-- **An accepted box at one of its rotations.** If `caAcceptOk` passes and the box coordinate `s` gives
the rotation `R` (`Rq = N · R`, `N > 0`), then `GCW ≥ 0` at every vertex of `P_T`, with the multipliers
of the point `s`. -/
theorem caAccept_G {P : Prob} {Kb : ℝ} (hb : BracketG P.sqb (maskOf P.ps) Kb) (hKb : 0 < Kb) (hwf : WF P)
    (hd : Dens P) {qa : ℕ} {b : RBox} {mu : List Int} {ts : List CTerm}
    (hacc : caAcceptOk P qa b mu ts = true)
    {s : Fin 3 → ℝ} (hs : ∀ i, |s i| ≤ 1) {R : M3} {Nv : ℝ} (hNv : 0 < Nv)
    (hR : ∀ i j : Fin 3, qEval (nth (rotQ (rboxQ P.rden b)).1 (3 * i.val + j.val) []) s = Nv * R i j)
    (hN : qEval (rotQ (rboxQ P.rden b)).2 s = Nv) :
    ∀ w ∈ P.pv, 0 ≤ GCW P ts (lamC s) (muC s mu) qa R (Wv P w) := by
  simp only [caAcceptOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hacc
  obtain ⟨hts, hpv⟩ := hacc
  obtain ⟨hts', _, _⟩ := cterms_spec hts hs
  intro w hw
  obtain ⟨wq, xq, yq, zq, hq⟩ := rboxQ_four P.rden b
  obtain ⟨hl9, hl10, hlN⟩ := rotQ_length wq xq yq zq
  rw [← hq] at hl9 hl10 hlN
  obtain ⟨hQs, hval⟩ := ca_value hwf hd qa mu (fun tm htm => (hts' tm htm).1) (hwf.pv w hw) hl9 hl10 hlN s hR hN
  have h1 := hpv w hw
  have h2 := lbCubic_le hb hwf.nb hs hQs
  rw [hval] at h2
  have h3 : (0 : ℝ) ≤ Kb * (Kc P * Nv * GCW P ts (lamC s) (muC s mu) qa R (Wv P w)) :=
    le_trans (by exact_mod_cast h1) h2
  have hK := Kc_pos hd
  have hpos : 0 < Kb * (Kc P * Nv) := by positivity
  by_contra hneg
  push Not at hneg
  have := mul_neg_of_pos_of_neg hpos hneg
  nlinarith

theorem convex_GCW (P : Prob) (ts : List CTerm) (lam : CTerm → ℝ) (mu q : ℝ) (R : M3) :
    Convex ℝ {W | 0 ≤ GCW P ts lam mu q R W} := by
  set C := (ts.map fun tm => lam tm * dot (NCv P tm.f) (mv R (Vv P tm.v))).sum + mu * D0r P - q * Sb P
  have hl : IsLinearMap ℝ (fun W => Tr P * (ts.map fun tm => lam tm * dot (NCv P tm.f) W).sum
      + mu * Tr P * dot (mv R (N0v P)) W) := by
    constructor
    · intro x y; rw [lsum_add, dot_add]; ring
    · intro c x; rw [lsum_smul, dot_smul, smul_eq_mul]; ring
  have : {W | 0 ≤ GCW P ts lam mu q R W} = {W | -C ≤ Tr P * (ts.map fun tm => lam tm *
      dot (NCv P tm.f) W).sum + mu * Tr P * dot (mv R (N0v P)) W} := by
    ext W; simp only [Set.mem_ofPred_eq, GCW, C]; constructor <;> intro h <;> linarith
  rw [this]
  exact convex_halfSpace_ge hl _

/-- **`S ≥ S̄` inside `T · P_T`** for an accepted box at the point `s` (as `FarAccept.accept_bound`, with
the weights `λ_fv = α_fv(s) / qa` and `μ = μ(s) / qa`). -/
theorem caAccept_bound {P : Prob} {qa : ℕ} {mu : List Int} {ts : List CTerm} {R : M3} {s : Fin 3 → ℝ}
    (hs : ∀ i, |s i| ≤ 1)
    (hG : ∀ w ∈ P.pv, 0 ≤ GCW P ts (lamC s) (muC s mu) qa R (Wv P w)) (hts : ctermsOk P qa mu ts = true)
    (hq : 0 < qa) (hTr : 0 < Tr P)
    (hPT : ∀ x : E3, (∀ j < P.normals.length, dot (NCv P j) x ≤ 1) →
      x ∈ convexHull ℝ (Wv P '' {w | w ∈ P.pv}))
    {t : E3} {S : ℝ}
    (hLP : polyLP (Vv P) P.verts.length (NCv P) P.normals.length (N0v P) (D0r P) R t S)
    (hin : ∀ j < P.normals.length, dot (NCv P j) t ≤ Tr P) : Sb P ≤ S := by
  obtain ⟨hts', hmu, hsum⟩ := cterms_spec hts hs
  set x : E3 := (Tr P)⁻¹ • t with hx
  have hxP : ∀ j < P.normals.length, dot (NCv P j) x ≤ 1 := by
    intro j hj
    rw [hx, dot_smul]
    have := hin j hj
    rw [inv_mul_le_iff₀ hTr]; linarith
  have hsub : convexHull ℝ (Wv P '' {w | w ∈ P.pv}) ⊆ {W | 0 ≤ GCW P ts (lamC s) (muC s mu) qa R W} := by
    refine convexHull_min ?_ (convex_GCW P ts (lamC s) (muC s mu) qa R)
    rintro _ ⟨w, hw, rfl⟩
    exact hG w hw
  have hGx : 0 ≤ GCW P ts (lamC s) (muC s mu) qa R x := hsub (hPT x hxP)
  have hqR : (0 : ℝ) < qa := by exact_mod_cast hq
  have hW := polyLP_weak hLP (ts.map fun tm => (tm.f, tm.v, lamC s tm / qa))
    (by
      intro y hy
      simp only [List.mem_map] at hy
      obtain ⟨tm, htm, rfl⟩ := hy
      exact ⟨(hts' tm htm).1, (hts' tm htm).2.1, div_nonneg (hts' tm htm).2.2 hqR.le⟩)
    (by
      simp only [List.map_map, Function.comp_def]
      rw [lsum_div, hsum, div_self hqR.ne'])
    (μ := muC s mu / qa) (div_nonneg hmu hqR.le)
  simp only [List.map_map, Function.comp_def] at hW
  rw [lsum_split] at hW
  unfold GCW at hGx
  rw [hx, lsum_smul, dot_smul] at hGx
  have e1 : Tr P * ((Tr P)⁻¹ * (ts.map fun tm => lamC s tm * dot (NCv P tm.f) t).sum)
      = (ts.map fun tm => lamC s tm * dot (NCv P tm.f) t).sum := by field_simp
  have e2 : muC s mu * Tr P * ((Tr P)⁻¹ * dot (mv R (N0v P)) t) = muC s mu * dot (mv R (N0v P)) t := by
    field_simp
  rw [e1, e2] at hGx
  have e3 : muC s mu / qa * (D0r P + dot (mv R (N0v P)) t)
      = (muC s mu * D0r P + muC s mu * dot (mv R (N0v P)) t) / qa := by ring
  rw [e3, ← add_div, div_le_iff₀ hqR] at hW
  nlinarith

end

end PackLean.RD2.CaSound
