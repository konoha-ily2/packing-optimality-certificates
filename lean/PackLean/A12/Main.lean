import PackLean.RD2.CaFarOnlyL
import PackLean.Formal.D16Main

/-!
# A12 F10 (A13, 2026-12-06): **far + near + exact upper ⇒ `IsMinEdge`** (case-independent)

Written by hand (Claude, Opus 5.5).  Reviewed only by other Claude sessions (Opus 5.5; Fable read the
statements of the two theorems; `plan/A14pr_review.md`); no review by a person.
The equality cases `s* = s₀` of P1 (§6.7)
are proved in three parts:

* the far region (`RD2.CaFarOnlyL.far_onlyCL`, e.g. `P1k.CubDodEq.far_eq`): a feasible `(R, t, S)` has a
  feasible representative `Q` with `S̄ ≤ S` or `Q` in the local cube;
* the near region (A12 F8, e.g. `A12.Test.CubDodNearMain.near_eq`): every feasible `(Q, t, S)` with `Q`
  in the local cube has `σ s₀ ≤ S`;
* the exact upper bound: one feasible `(R*, t*)` of the LP at `S = σ s₀`.

This file joins them:

* **`lp_lower_of_far_near`**: far + near + `σ s₀ ≤ S̄` ⇒ every feasible `(R, t, S)` has `σ s₀ ≤ S`;
* **`fits_of_polyLP`**: a feasible `(R, t, S)` of the LP (`R ∈ SO(3)`, piece and container symmetric under
  `x ↦ -x`, the piece on the side `n0 · x ≤ D0`) places two copies in `(S / σ) • C`
  (`UpperG.upper_fits` with the vertices `R V l`);
* **`bridge_facts`**: what `farConstsOk` and the bridge `bridgeOk` give for the lower bound (interior,
  face orbit) and for the upper bound (symmetric vertices, `n0 · V l ≤ D0`);
* **`isMinEdge_of_far_near`**: the main theorem: the far region of a `Prob` (`far_onlyCL`'s statement),
  the near region, `σ s₀ ≤ S̄` and a feasible point at `σ s₀` give `IsMinEdge K C 2 s₀`.
-/

namespace PackLean.A12.Main

open PackLean.D28 (FE nth)
open PackLean.D16 (Prob pieceOk)
open PackLean.RD2.CaFarOnlyL (farConstsOk)
open PackLean.Formal PackLean.Formal.FieldSem PackLean.Formal.PolyLP PackLean.Formal.FarAccept
open PackLean.Formal.Polytope (dot Cert okParts OkParts getD_mem)
open PackLean.Formal.D16Bridge (bridgeOk Vs_eq N_eq lenV_nrm pos_of_fpos horb_of)
open PackLean.Formal.UpperG (orth_of_SO upper_fits)
open scoped Matrix

noncomputable section

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

theorem dot_add_right (u x y : E3) : dot u (x + y) = dot u x + dot u y := by
  simp only [dot, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

/-- **The LP lower bound from far + near.** -/
theorem lp_lower_of_far_near {V : ℕ → E3} {nv : ℕ} {NC : ℕ → E3} {mc : ℕ} {n0 : E3} {D0 : ℝ}
    (Near : M3 → Prop) {Sb Sst : ℝ}
    (hfar : ∀ R ∈ SO3, ∀ (t : E3) (S : ℝ), polyLP V nv NC mc n0 D0 R t S →
      ∃ Q ∈ SO3, (∃ t' : E3, polyLP V nv NC mc n0 D0 Q t' S) ∧ (Sb ≤ S ∨ Near Q))
    (hnear : ∀ Q, Near Q → ∀ (t : E3) (S : ℝ), polyLP V nv NC mc n0 D0 Q t S → Sst ≤ S)
    (hgap : Sst ≤ Sb) :
    ∀ R ∈ SO3, ∀ (t : E3) (S : ℝ), polyLP V nv NC mc n0 D0 R t S → Sst ≤ S := by
  intro R hR t S h
  obtain ⟨Q, _, ⟨t', hQ⟩, hor⟩ := hfar R hR t S h
  rcases hor with hS | hN
  · exact hgap.trans hS
  · exact hnear Q hN t' S hQ

/-- **Two copies from a feasible point of the LP.** -/
theorem fits_of_polyLP {K C KV : Set E3} (hK : K = convexHull ℝ KV) {V : ℕ → E3} {nv : ℕ}
    {NC : ℕ → E3} {mc : ℕ} {n0 : E3} {D0 σ S : ℝ} {A R : M3} {t : E3}
    (hA : A ∈ SO3) (hAV : ∀ x ∈ KV, ∃ l < nv, mv A x = V l)
    (hsym : ∀ l < nv, ∃ l' < nv, V l' = -V l)
    (hNsym : ∀ j < mc, ∃ j' < mc, NC j' = -NC j)
    (hn0V : ∀ l < nv, dot n0 (V l) ≤ D0) (hn0 : n0 ≠ 0)
    (hσ : 0 < σ) (hS : 0 < S)
    (hC : ∀ y : E3, (∀ j < mc, dot (NC j) y ≤ σ) → y ∈ C)
    (hR : R ∈ SO3) (hlp : polyLP V nv NC mc n0 D0 R t S) :
    Fits K C 2 (S / σ) := by
  obtain ⟨hrow, hface⟩ := hlp
  have hRo := orth_of_SO hR
  have hRA : R * A ∈ SO3 := mul_mem hR hA
  refine upper_fits (V := fun l => mv R (V l)) (NC := NC) (mc := mc) (n0 := mv R n0) (T := t)
    hK hRA (fun x hx => ?_) (fun l hl => ?_) hσ hS hC
    (fun l hl j hj => by rw [dot_add_right]; exact hrow j hj l hl)
    (fun l hl j hj => ?_) (fun l hl => ?_) ?_
  · obtain ⟨l, hl, he⟩ := hAV x hx
    exact ⟨l, hl, by rw [mv_mul, he]⟩
  · obtain ⟨l', hl', he⟩ := hsym l hl
    refine ⟨l', hl', ?_⟩
    rw [he]
    ext i
    simp [mv]
  · obtain ⟨j', hj', he⟩ := hNsym j hj
    have := hrow j' hj' l hl
    rw [he] at this
    have e : dot (-NC j) (mv R (V l)) + dot (-NC j) t = dot (NC j) (-(mv R (V l) + t)) := by
      rw [UpperG.dot_neg_left, UpperG.dot_neg_left, UpperG.dot_neg_right, dot_add_right]; ring
    linarith
  · have e : dot (mv R n0) (mv R (V l) + t) = dot n0 (V l) + dot (mv R n0) t := by
      rw [dot_add_right, dot_mv_orth hRo]
    rw [e]
    linarith [hn0V l hl]
  · intro h0
    apply hn0
    have := congrArg (mv Rᵀ) h0
    rwa [← mv_mul, hRo, mv_one, show mv Rᵀ (0 : E3) = 0 by ext i; simp [mv]] at this

/-- **What the far constants and the bridge give** (as in `CaFarOnlyL.far_onlyCL`): the interior of the
rotated piece by its faces, the face orbit, the symmetric vertices and `n0 · V l ≤ D0`. -/
theorem bridge_facts {P : Prob} {cK cT : Cert} {hs : List (List (List FE))} {dh : ℕ}
    (hco : farConstsOk P = true) (hbr : bridgeOk P cK cT hs dh [] = true) :
    (∀ y : E3, (∀ f < cK.normals.length, dot (cK.N f) y < D0r P) →
      y ∈ interior (convexHull ℝ (Vv P '' {l | l < P.verts.length}))) ∧
    (∀ f < cK.normals.length, ∃ g ∈ SO3, (∀ l < P.verts.length, ∃ l' < P.verts.length,
      mv g (Vv P l) = Vv P l') ∧ mv g (N0v P) = cK.N f) ∧
    (∀ l < P.verts.length, ∃ l' < P.verts.length, Vv P l' = -Vv P l) ∧
    (∀ l < P.verts.length, dot (N0v P) (Vv P l) ≤ D0r P) ∧ 0 < D0r P ∧
    0 < dot (N0v P) (N0v P) := by
  simp only [bridgeOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hbr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hwfo, _⟩, _⟩, hd0p⟩, _⟩, hn0p⟩, _⟩, hcK⟩, hKps⟩, hKv⟩, hKdv⟩,
    hKoff⟩, hKdoff⟩, _⟩, horbo⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hbr
  simp only [farConstsOk, Bool.and_eq_true, decide_eq_true_eq] at hco
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hpiece⟩, _⟩, hbnd⟩, hdv⟩, hdn⟩, hdn0⟩, hdp⟩, _⟩, _⟩, _⟩ := hco
  have hwf := wf_of_ok hwfo
  obtain ⟨hsd, htd, _, _⟩ := D16Main.bnd_parts hbnd
  have hd : Dens P := ⟨hdn, hdv, hdn0, hdp, D16Main.d0den_of hpiece, hsd, htd⟩
  have HK := okParts hcK
  have hD0 : 0 < D0r P := by
    unfold D0r
    have := pos_of_fpos hwf.pos hwf.d0 hd0p
    have : (0 : ℝ) < P.d0.den := by exact_mod_cast hd.d0
    positivity
  have hnn := fval_fdot hwf.nb hwf.n0 hwf.n0
  have hN0 : 0 < dot (N0v P) (N0v P) := by
    have := pos_of_fpos hwf.pos hnn.1 hn0p
    rw [N0v, dot_vec, ← hnn.2]
    have : (0 : ℝ) < P.dn0 := by exact_mod_cast hd.dn0
    positivity
  have hKVs : cK.Vs = Vv P '' {l | l < P.verts.length} := by
    rw [Vs_eq HK P.nb]
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, hKv, Vv, hKps, hKdv]
  have hKD : cK.D = D0r P := by rw [Cert.D, D0r, hKps, hKoff, hKdoff]
  have hint : ∀ y : E3, (∀ f < cK.normals.length, dot (cK.N f) y < D0r P) →
      y ∈ interior (convexHull ℝ (Vv P '' {l | l < P.verts.length})) := fun y hy => by
    rw [← hKVs]; exact Polytope.interior_of_ok hcK fun f hf => by rw [hKD]; exact hy f hf
  have horb := horb_of hwf hd HK hKps horbo
  have hsym := D16Main.hsym_of hwf hpiece
  refine ⟨hint, horb, hsym, fun l hl => ?_, hD0, hN0⟩
  obtain ⟨g, hg, hperm, hgn⟩ := horb 0 HK.m
  obtain ⟨l', hl', he⟩ := hperm l hl
  have hgo := orth_of_SO hg
  have hle := Polytope.verts_le HK (Vv P l') (by rw [hKVs]; exact ⟨l', hl', rfl⟩) 0 HK.m
  rw [← he, ← hgn, dot_mv_orth hgo, hKD] at hle
  exact hle

/-- The far-region hypothesis of a `Prob` `P`, as `far_onlyCL` states it. -/
def FarHyp (P : Prob) : Prop := ∀ R ∈ SO3, ∀ (t : E3) (S : ℝ),
  polyLP (Vv P) P.verts.length (NCv P) P.normals.length (N0v P) (D0r P) R t S →
  ∃ Q ∈ SO3, (∃ t' : E3, polyLP (Vv P) P.verts.length (NCv P) P.normals.length (N0v P) (D0r P) Q t' S) ∧
    (Sb P ≤ S ∨ ∃ u, Charts.ChartPt Q P.rden 0 u ∧ ∀ i, |u i| ≤ P.r0)

/-- The near-region hypothesis: every feasible point with the chart-0 point in the local cube has `Sst ≤ S`. -/
def NearHyp (P : Prob) (Sst : ℝ) : Prop := ∀ {Q : M3} {u : Fin 3 → ℝ}, Charts.ChartPt Q P.rden 0 u →
  (∀ i, |u i| ≤ P.r0) → ∀ {t : E3} {S : ℝ},
    polyLP (Vv P) P.verts.length (NCv P) P.normals.length (N0v P) (D0r P) Q t S → Sst ≤ S

/-- **The exact lower bound (far + near).** With the piece `K` of the claim (`K = conv KV`, rotated by `A`
onto the vertices of `P`) and the container `C` inside `{y | NC j · y ≤ σ}`: if two copies fit in
`s • C` (`s ≥ 0`), then `s₀ ≤ s`. -/
theorem le_of_fits_far_near {P : Prob} {cK cT : Cert} {hs : List (List (List FE))} {dh : ℕ}
    (hco : farConstsOk P = true) (hbr : bridgeOk P cK cT hs dh [] = true) (hfar : FarHyp P)
    {σ s₀ : ℝ} (hσ : 0 < σ) (hnear : NearHyp P (σ * s₀)) (hgap : σ * s₀ ≤ Sb P)
    {K C KV : Set E3} (hK : K = convexHull ℝ KV) {A : M3} (hA : A ∈ SO3)
    (hAV : ∀ x ∈ KV, ∃ l < P.verts.length, mv A x = Vv P l)
    (hVA : ∀ l < P.verts.length, mv Aᵀ (Vv P l) ∈ KV)
    (hCin : ∀ y ∈ C, ∀ j < P.normals.length, dot (NCv P j) y ≤ σ)
    {s : ℝ} (hs : 0 ≤ s) (hfit : Fits K C 2 s) : s₀ ≤ s := by
  obtain ⟨hint, horb, _⟩ := bridge_facts hco hbr
  have hLP := lp_lower_of_far_near (fun Q => ∃ u, Charts.ChartPt Q P.rden 0 u ∧ ∀ i, |u i| ≤ P.r0)
    hfar (fun Q ⟨u, hc, hu⟩ t S h => hnear hc hu h) hgap
  have hlow := poly_lower_of_LP (K := convexHull ℝ (Vv P '' {l | l < P.verts.length}))
    (fun l hl => subset_convexHull ℝ _ ⟨l, hl, rfl⟩) hint hCin horb hLP hs
    (D16Main.fits_rot hK hA hAV hVA hfit)
  exact le_of_mul_le_mul_left hlow hσ

/-- The container normals are symmetric under `x ↦ -x` (Boolean). -/
def nsymOk (P : Prob) : Bool :=
  P.normals.all fun v => P.normals.any fun w => w == PackLean.D16.vsmul (-1) v

theorem nsym_of {P : Prob} (hwf : WF P) (h : nsymOk P = true) :
    ∀ j < P.normals.length, ∃ j' < P.normals.length, NCv P j' = -NCv P j := by
  simp only [nsymOk, List.all_eq_true, List.any_eq_true, beq_iff_eq] at h
  intro j hj
  have hv : nth P.normals j [] ∈ P.normals := by
    unfold nth; rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  obtain ⟨w, hw, hwe⟩ := h _ hv
  obtain ⟨j', hj', he⟩ := FarG.exists_nth hw []
  refine ⟨j', hj', ?_⟩
  obtain ⟨_, hne⟩ := UpperG.neg_spec (nb := P.nb) (lenV_nth hwf.normals hj)
  ext i
  rw [PiLp.neg_apply, NCv, NCv, FarAccept.vec_apply, FarAccept.vec_apply, he, hwe]
  rw [hne, neg_div]

/-- **The main theorem (F10).** The far region of a `Prob` `P` (as `far_onlyCL` states it), the near region
(every feasible point with the chart-0 point of `Q` in the local cube has `σ s₀ ≤ S`), `σ s₀ ≤ S̄`, and a
feasible point of the LP at `S = σ s₀`, with the piece `K` of the claim (`K = conv KV`, rotated by `A` onto
the vertices of `P`) and the container `C` (`= {y | NC j · y ≤ σ}`, normals symmetric under `x ↦ -x`):
`s₀` is the least edge. -/
theorem isMinEdge_of_far_near {P : Prob} {cK cT : Cert} {hs : List (List (List FE))} {dh : ℕ}
    (hco : farConstsOk P = true) (hbr : bridgeOk P cK cT hs dh [] = true) (hfar : FarHyp P)
    {σ s₀ : ℝ} (hσ : 0 < σ) (hs₀ : 0 < s₀) (hnear : NearHyp P (σ * s₀)) (hgap : σ * s₀ ≤ Sb P)
    (hup : ∃ R ∈ SO3, ∃ t : E3,
      polyLP (Vv P) P.verts.length (NCv P) P.normals.length (N0v P) (D0r P) R t (σ * s₀))
    {K C KV : Set E3} (hK : K = convexHull ℝ KV) {A : M3} (hA : A ∈ SO3)
    (hAV : ∀ x ∈ KV, ∃ l < P.verts.length, mv A x = Vv P l)
    (hVA : ∀ l < P.verts.length, mv Aᵀ (Vv P l) ∈ KV)
    (hCin : ∀ y ∈ C, ∀ j < P.normals.length, dot (NCv P j) y ≤ σ)
    (hCout : ∀ y : E3, (∀ j < P.normals.length, dot (NCv P j) y ≤ σ) → y ∈ C)
    (hNsym : ∀ j < P.normals.length, ∃ j' < P.normals.length, NCv P j' = -NCv P j) :
    IsMinEdge K C 2 s₀ := by
  obtain ⟨_, _, hsym, hn0V, _, hN0⟩ := bridge_facts hco hbr
  have hn0 : N0v P ≠ 0 := by
    intro h0; rw [h0] at hN0; simp [dot] at hN0
  refine ⟨⟨hs₀.le, ?_⟩, fun s ⟨hs, hfit⟩ =>
    le_of_fits_far_near hco hbr hfar hσ hnear hgap hK hA hAV hVA hCin hs hfit⟩
  obtain ⟨R, hR, t, hlp⟩ := hup
  have := fits_of_polyLP hK hA hAV hsym hNsym hn0V hn0 hσ (mul_pos hσ hs₀) hCout hR hlp
  rwa [mul_div_cancel_left₀ _ hσ.ne'] at this

end

#assert_std_axioms PackLean.A12.Main.lp_lower_of_far_near PackLean.A12.Main.fits_of_polyLP
  PackLean.A12.Main.bridge_facts PackLean.A12.Main.le_of_fits_far_near
  PackLean.A12.Main.nsym_of PackLean.A12.Main.isMinEdge_of_far_near

end PackLean.A12.Main
