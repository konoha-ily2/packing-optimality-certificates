import PackLean.A12.KGradW
import PackLean.A12.NearS3Sound

/-!
# A12gh: from the `K` side (`gradZeroTW`, sign checks) to the hypotheses `hwR`, `hgz` of `nearS3_main`

Written by hand (Claude, Opus 5.5); no third-party review.  Design: `plan/A12f_design.md` §21.3 (item 1), §22.
`KGradW.lean` (but for one line of its header) and `NearS3Sound.lean` are not changed.

The octinoct chain (`Test/OctOctK.lean`, `kside`) takes `pst = fun i => a i / a 3`, rewrites `P.ps` to `[p]`,
writes the list `fs` of `gradZeroT` out by hand (two candidates) and closes by `simpa`.  Here the same link for
any W groups, with weights in the field:

* **`kside_w`**: `P.ps = [p]`, `pst = fun i => a i / a 3`, the list of `gradZeroTW` for the W group `j` is
  `Wl[j].map (fun x => (ω j x.1, F⁰_{x.1}, G_{x.1}))` (same order, same length: it is the *same* list mapped),
  `wR j k = val (ω j k) / M` with `M > 0`.  From gradZero (`gradZeroTW = true` for `i < 3`) and the sign checks
  as real inequalities (`0 < val ω`, `(c̄ − η) M ≤ val ω ≤ (c̄ + η) M`): the hypotheses `hwR` and `hgz` of
  `NearS.nearS3_main`, word for word.
* **`nearS3_main_K`**: `nearS3_main` with `hwR`, `hgz` replaced by the hypotheses of `kside_w` (so the two
  statements are known to fit, not only on paper).

The weight `ω j k` may depend on the W group `j` (as `wR j k` does).  A candidate that occurs twice in one group
gets the same `ω` both times (§21.3 item 3): the generator does not repeat a candidate within a group.
-/

namespace PackLean.A12.NearS

open PackLean.D28 (FE Poly nth)
open PackLean.D16 (Prob Cand)
open PackLean.A9q.PolySemT (CSem)
open PackLean.Formal.PolySemG (BracketG maskOf pEval)
open PackLean.A12.KTab (TRow headOk rowsOk)
open PackLean.A12.KGrad (gradZeroTW gradZeroTW_spec sum_div_zero)
open PackLean.A12.NearX (F0P GP cd0)

noncomputable section

/-- The list of `gradZeroTW` for one W group: the group itself, each entry `(k, c̄)` replaced by
`(ω k, F⁰_k, G_k)`. -/
def wFs (P : Prob) (cands : List Cand) (om : ℕ → FE) (W : List (ℕ × ℕ)) : List (FE × Poly × Poly) :=
  W.map (fun x => (om x.1, F0P P (nth cands x.1 cd0), GP P (nth cands x.1 cd0)))

variable {C : CSem}

/-- **The `K` side of the W groups with weights in the field**: `hwR` and `hgz` of `nearS3_main` for
`pst = a i / a 3` and `wR j k = val (ω j k) / M`. -/
theorem kside_w {one : FE} (hone : C.good one) (hone1 : C.val one = 1) {gens : List FE} {a : ℕ → ℝ}
    (hg : ∀ g < gens.length, C.good (nth gens g []) ∧ C.val (nth gens g []) = a g) (hlen : gens.length = 5)
    {tab : List TRow} (hh : headOk one gens tab = true)
    (hr : rowsOk C.mul gens tab 1 (tab.length - 1) = true)
    {k : ℤ} (hk : k ≠ 0) {p : ℕ} (ha4 : a 4 = k * √(p : ℝ)) (ha3 : a 3 ≠ 0) {d : ℕ}
    {zK : FE → Bool} (hz : ∀ {x}, C.good x → zK x = true → C.val x = 0)
    {s2 : ℤ} (hs2 : s2 ≠ 0) {s0 : FE} (hs0 : C.good s0) {S0 : ℝ} (hS0 : C.val s0 = s2 * S0)
    {P : Prob} (hps : P.ps = [p]) {cands : List Cand} {Wl : List (List (ℕ × ℕ))} {eta : ℤ}
    {om : ℕ → ℕ → FE} {M : ℝ} (hM : 0 < M)
    (hw : ∀ j < Wl.length, ∀ x ∈ nth Wl j [], C.good (om j x.1) ∧
      PackLean.Formal.PolySemG.WF [p] (F0P P (nth cands x.1 cd0)) ∧
      PackLean.Formal.PolySemG.WF [p] (GP P (nth cands x.1 cd0)))
    (hsg : ∀ j < Wl.length, ∀ x ∈ nth Wl j [], 0 < C.val (om j x.1) ∧
      ((x.2 : ℝ) - (eta : ℝ)) * M ≤ C.val (om j x.1) ∧ C.val (om j x.1) ≤ ((x.2 : ℝ) + (eta : ℝ)) * M)
    (hgr : ∀ j < Wl.length, ∀ i < 3,
      gradZeroTW C.mul zK C.zero tab k d s2 s0 i (wFs P cands (om j) (nth Wl j [])) = true) :
    (∀ j < Wl.length, ∀ x ∈ nth Wl j [], 0 < C.val (om j x.1) / M ∧
      |C.val (om j x.1) / M - (x.2 : ℝ)| ≤ (eta : ℝ)) ∧
    (∀ j < Wl.length, ∀ i < 3, ((nth Wl j []).map (fun x : ℕ × ℕ => C.val (om j x.1) / M *
      (pEval P.ps (pder i (F0P P (nth cands x.1 cd0))) (fun i : Fin 3 => a i.val / a 3) -
        S0 * pEval P.ps (pder i (GP P (nth cands x.1 cd0))) (fun i : Fin 3 => a i.val / a 3)))).sum = 0) := by
  refine ⟨fun j hj x hx => ?_, fun j hj i hi => ?_⟩
  · obtain ⟨h0, h1, h2⟩ := hsg j hj x hx
    refine ⟨div_pos h0 hM, abs_le.2 ⟨?_, ?_⟩⟩
    · rw [le_sub_iff_add_le, le_div_iff₀ hM]; linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hM]; linarith
  · have hw' : ∀ y ∈ wFs P cands (om j) (nth Wl j []), C.good y.1 ∧
        PackLean.Formal.PolySemG.WF [p] y.2.1 ∧ PackLean.Formal.PolySemG.WF [p] y.2.2 := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      dsimp only
      exact hw j hj x hx
    have h := gradZeroTW_spec hone hone1 hg hlen hh hr hk ha4 ha3 hz hs2 hs0 hS0 i hw' (hgr j hj i hi)
    simp only [wFs, List.map_map, Function.comp_def] at h
    rw [hps]
    exact sum_div_zero (nth Wl j []) (fun x : ℕ × ℕ => C.val (om j x.1))
      (fun x : ℕ × ℕ => pEval [p] (pder i (F0P P (nth cands x.1 cd0))) (fun i : Fin 3 => a i.val / a 3) -
        S0 * pEval [p] (pder i (GP P (nth cands x.1 cd0))) (fun i : Fin 3 => a i.val / a 3)) M h

end

#assert_std_axioms PackLean.A12.NearS.kside_w

noncomputable section

open PackLean.Formal PackLean.Formal.FieldSem PackLean.Formal.PolyLP PackLean.Formal.FarAccept
  PackLean.Formal.LocalG PackLean.Formal.LocalW

variable {C : CSem}

/-- **`nearS3_main` from the `K` side**: the hypotheses `hwR`, `hgz` replaced by gradZero in the field
(`gradZeroTW`) and the sign checks of the weights (`kside_w`); `pst = a i / a 3`. -/
theorem nearS3_main_K {one : FE} (hone : C.good one) (hone1 : C.val one = 1) {gens : List FE} {a : ℕ → ℝ}
    (hg : ∀ g < gens.length, C.good (nth gens g []) ∧ C.val (nth gens g []) = a g) (hlen : gens.length = 5)
    {tab : List TRow} (hh : headOk one gens tab = true)
    (hr : rowsOk C.mul gens tab 1 (tab.length - 1) = true)
    {k : ℤ} (hk : k ≠ 0) {p : ℕ} (ha4 : a 4 = k * √(p : ℝ)) (ha3 : a 3 ≠ 0) {d : ℕ}
    {zK : FE → Bool} (hz : ∀ {x}, C.good x → zK x = true → C.val x = 0)
    {s2 : ℤ} (hs2 : s2 ≠ 0) {s0 : FE} (hs0 : C.good s0) {S0 : ℝ} (hS0 : C.val s0 = s2 * S0)
    {P : Prob} (hps : P.ps = [p]) {cands : List Cand} {Wl : List (List (ℕ × ℕ))} {eta : ℤ}
    {om : ℕ → ℕ → FE} {M : ℝ} (hM : 0 < M)
    (hw : ∀ j < Wl.length, ∀ x ∈ nth Wl j [], C.good (om j x.1) ∧
      PackLean.Formal.PolySemG.WF [p] (F0P P (nth cands x.1 cd0)) ∧
      PackLean.Formal.PolySemG.WF [p] (GP P (nth cands x.1 cd0)))
    (hsg : ∀ j < Wl.length, ∀ x ∈ nth Wl j [], 0 < C.val (om j x.1) ∧
      ((x.2 : ℝ) - (eta : ℝ)) * M ≤ C.val (om j x.1) ∧ C.val (om j x.1) ≤ ((x.2 : ℝ) + (eta : ℝ)) * M)
    (hgr : ∀ j < Wl.length, ∀ i < 3,
      gradZeroTW C.mul zK C.zero tab k d s2 s0 i (wFs P cands (om j) (nth Wl j [])) = true)
    {Kb : ℝ} (hb : BracketG P.sqb (maskOf P.ps) Kb) (hKb : 0 < Kb)
    (hwf : WF P) (hd : Dens P) (hrden : 0 < P.rden)
    {X : SC} {ez : List Bool} {faces : List (List STok2)}
    (hrun : nearRunS3 P X cands ez Wl eta faces = true)
    (hcw : ∀ c ∈ cands, ∀ v ∈ c.minv, LenV P.ps v)
    (hq : ∀ i : Fin 3, ((nth X.qlo i 0 : ℤ) : ℝ) ≤ X.D * (a i.val / a 3) ∧
      X.D * (a i.val / a 3) ≤ ((nth X.qhi i 0 : ℤ) : ℝ))
    (hs : ((nth X.qlo 3 0 : ℤ) : ℝ) ≤ X.D * S0 ∧ X.D * S0 ≤ ((nth X.qhi 3 0 : ℤ) : ℝ))
    (hez : ∀ n < cands.length, nth ez n false = true →
      pEval P.ps (F0P P (nth cands n cd0)) (fun i : Fin 3 => a i.val / a 3) -
        S0 * pEval P.ps (GP P (nth cands n cd0)) (fun i : Fin 3 => a i.val / a 3) = 0)
    (hcov : ∀ i : Fin 3, |a i.val / a 3| + (P.r0 : ℝ) / P.rden ≤ (X.r1 : ℝ) / X.D)
    {R : M3} {u : Fin 3 → ℝ} (hc : Charts.ChartPt R P.rden 0 u) (hu : ∀ i, |u i| ≤ P.r0)
    {t : E3} {S : ℝ}
    (hLP : polyLP (Vv P) P.verts.length (NCv P) P.normals.length (N0v P) (D0r P) R t S) :
    S0 ≤ S := by
  obtain ⟨hwR, hgz⟩ := kside_w hone hone1 hg hlen hh hr hk ha4 ha3 hz hs2 hs0 hS0 hps hM hw hsg hgr
  exact nearS3_main hb hKb hwf hd hrden hrun hcw (pst := fun i : Fin 3 => a i.val / a 3) hq hs hez
    (wR := fun j n => C.val (om j n) / M) hwR hgz hcov hc hu hLP

end

#assert_std_axioms PackLean.A12.NearS.nearS3_main_K

end PackLean.A12.NearS
