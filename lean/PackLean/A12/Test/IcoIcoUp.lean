import PackLean.A12.Test.IcoIcoKAll
import PackLean.A12.Test.IcoIcoUpZa
import PackLean.A12.Test.IcoIcoUpZb
import PackLean.A12.Test.IcoIcoUpZc
import PackLean.A12.Test.IcoIcoUpZd
import PackLean.A12.Test.IcoIcoUpZe
import PackLean.A12.Test.IcoIcoUpZf
import PackLean.A12.Test.IcoIcoUpZg
import PackLean.A12.Test.IcoIcoUpRows

/-!
# A14 stage 3: **the exact upper bound of icoinico** — a feasible point of the LP at `S₀ = ((3 + √5)/4) · (γ / lK)`

Written by hand (Claude, Opus 5.5); no third-party review.  For every root `γ` of `Pf` in `[gl, gh] / 2^4000`:
`R* = qrot(W, U₀, U₁, U₂)` and `t* = T/(dt·N)` (`IcoIcoUpD`, in `L = K[√1]`, made by
`lean/tools/a12/gen_up_icoico.py` from three active rows) satisfy every row
`NC_j · (R* V_l) + NC_j · t* ≤ S₀` (240 rows: `IcoIcoUpR`) and the face row `(R* n0) · t* ≤ −D0`
(`IcoIcoUpZg.face`).  The values of the rows are `A12.UpL.rowK_val`/`faceK_val` with `p = 5`, `k = kR` and the
scale `sc = 2 lK` (`s0n` has the value `4 kR lK · S₀ = 2 k · sc · S₀`: the denominator of `σ = (3 + √5)/4` is 4);
the signs are `UpL.lle0`.  `rq` and `rrq` are checked entry by entry (`IcoIcoUpZb.rq_nth`, `IcoIcoUpZc.rrq_nth`:
one kernel computation for all nine entries went over the 14 GB limit of the runner).  The frame (`K`, `L`, `r5 = kR √5`, the value of `s0n`) is `KSide.frame_vals`,
`KSide.lpos_of`, `KSide.s0n_val` on `IcoIcoKAll.frame`, the one of `IcoIcoK.kside`; the lengths of the generators
and of `s0n` and the value of `gens[4]` are `KSide.gens_len`, `KSide.s0n_len`, `KSide.gen4_val` (shared with
`KSide.kside_gen`; A14s3r, minor item 5); the rest follows `DodDodUp.up_at`.
-/

namespace PackLean.A12.Test.IcoIcoUp

open PackLean.A12 PackLean.A12.UpK PackLean.A12.KTab PackLean.A12.Test PackLean.A12.Test.IcoIcoKD
open PackLean.A12.Test.IcoIcoUpD
open PackLean.D28 (FE fadd fsmul nth)
open PackLean.A9q.Tower (SignOk)
open PackLean.Formal PackLean.Formal.FieldSem PackLean.Formal.PolyLP PackLean.Formal.FarAccept
open PackLean.P1k.IcoIcoEq.PEq (Pe)

noncomputable section

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

set_option maxRecDepth 100000

theorem wf_ok : wfOk Pe = true := by decide +kernel

theorem nth_map {f : FE → FE} {l : List FE} {e : ℕ} (h : e < l.length) : nth (l.map f) e [] = f (nth l e []) := by
  unfold nth
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h, List.getElem_map]

theorem nth_mem {α : Type} {l : List (List α)} {e : ℕ} (h : e < l.length) : nth l e [] ∈ l := by
  unfold nth; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

set_option maxHeartbeats 800000 in
/-- **The exact upper bound**: at every root `γ` of `Pf` in `[gl, gh]/2^4000`, the LP of `Pe` is feasible at
`σ s₀ = ((3 + √5)/4) · (γ / lK)`. -/
theorem up_at {γ : ℝ} (hγ : γ ∈ Set.Icc ((gl : ℝ) / DG) ((gh : ℝ) / DG)) (hf : upEval Pf γ = 0) :
    ∃ R ∈ SO3, ∃ t : E3, polyLP (Vv Pe) Pe.verts.length (NCv Pe) Pe.normals.length (N0v Pe) (D0r Pe)
      R t (((3 + √5) / 4) * (γ / lK)) := by
  have F := IcoIcoKAll.frame
  have hl5 := IcoIcoKZ.gens5
  obtain ⟨hb, h1v, hxv, hDpos, hr5⟩ := KSide.frame_vals F hγ hf
  have hD0 : 0 ≤ upEval Dp γ := hDpos.le
  have hKb : (0 : ℝ) < 2 ^ 3600 := by positivity
  have hkR : (0 : ℝ) < kR := by exact_mod_cast F.kR_pos
  have hlK : (0 : ℝ) < lK := by exact_mod_cast IcoIcoKZ.lK_pos
  have hsc : (0 : ℝ) < ((2 * lK : ℤ) : ℝ) := by
    have : (0 : ℤ) < 2 * lK := mul_pos (by norm_num) IcoIcoKZ.lK_pos
    exact_mod_cast this
  -- `L = K[√D']`
  set S := LS Pf γ hf F.monic Dp F.hdl hD0 with hS
  have le0 : ∀ {a : FE}, S.good a → UpL.lle0 Pf sqb Dp a = true → S.val a ≤ 0 :=
    fun ha h => UpL.lle0_spec hb hKb hDpos ha h
  have gd : ∀ {a : FE}, a.length = 2 * (Pf.length - 1) → S.good a := fun h => LS_good_of_len h
  have lpos : ∀ {x : FE}, x.length = 2 * (Pf.length - 1) → KSideB.lsgF Pf sqb Dp x = some 1 → 0 < S.val x :=
    fun {x} hx h => KSide.lpos_of hb F.hdl hDpos hx h
  have len_g : ∀ g < gens.length, (nth gens g []).length = 2 * (Pf.length - 1) :=
    KSide.gens_len IcoIcoKZ.gens_len
  have good_g : ∀ g < gens.length, S.good (nth gens g []) := fun g hg => gd (len_g g hg)
  set a : ℕ → ℝ := fun g => S.val (nth gens g []) with ha
  have g0 := good_g 0 (by rw [hl5]; norm_num)
  have g1 := good_g 1 (by rw [hl5]; norm_num)
  have g2 := good_g 2 (by rw [hl5]; norm_num)
  have g3 := good_g 3 (by rw [hl5]; norm_num)
  have g4 := good_g 4 (by rw [hl5]; norm_num)
  -- `r = kR √5`
  have ha4 : S.val (nth gens 4 []) = ((kR : ℤ) : ℝ) * √((5 : ℕ) : ℝ) :=
    KSide.gen4_val (hf := hf) (hm := F.monic) F.hdl hD0 F.hr5l hr5 IcoIcoKZ.r_eq
  -- `W > 0`
  have ha3 : 0 < a 3 := lpos (len_g 3 (by rw [hl5]; norm_num)) IcoIcoKZ.W_pos
  -- `s0n = 4 kR lK · S₀ = 2 kR · (2 lK) · S₀`
  have hsL : s0n.length = 2 * (Pf.length - 1) := KSide.s0n_len F.monic IcoIcoKZ.s0n_eq
  have hs0g : S.good s0n := gd hsL
  have hs0v : S.val s0n = 2 * (kR : ℝ) * ((2 * lK : ℤ) : ℝ) * (((3 + √5) / 4) * (γ / lK)) := by
    have h := KSide.s0n_val (hf := hf) (hm := F.monic) (cd := 4) (lK := lK) F.hdl hD0 F.hol F.hxl F.hr5l h1v hxv hr5
      (by norm_num) IcoIcoKZ.lK_pos.ne' IcoIcoKZ.s0n_eq
    rw [hS, h]
    push_cast
    ring
  -- the data
  obtain ⟨lrq, lrrq, lT, lrT, lall⟩ := IcoIcoUpZa.lens
  simp only [List.all_eq_true, beq_iff_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at lall
  have grq : ∀ e < 9, S.good (nth rq e []) := fun e he => gd (lall _ (Or.inl (Or.inl (Or.inl (Or.inl
    (nth_mem (by rw [lrq]; exact he)))))))
  have grrq : ∀ e < 9, S.good (nth rrq e []) := fun e he => gd (lall _ (Or.inl (Or.inl (Or.inl (Or.inr
    (nth_mem (by rw [lrrq]; exact he)))))))
  have gT : ∀ i < 3, S.good (nth T i []) := fun i hi => gd (lall _ (Or.inl (Or.inl (Or.inr
    (nth_mem (by rw [lT]; exact hi))))))
  have grT : ∀ i < 3, S.good (nth rT i []) := fun i hi => gd (lall _ (Or.inl (Or.inr
    (nth_mem (by rw [lrT]; exact hi)))))
  have gNK : S.good NK := gd (lall _ (Or.inr (Or.inl rfl)))
  have gNS : S.good NS := gd (lall _ (Or.inr (Or.inr (Or.inl rfl))))
  have gNN : S.good NN := gd (lall _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have grNN : S.good rNN := gd (lall _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have H : UpL.RHyp S 5 kR rq rrq T rT := by
    refine ⟨grq, grrq, fun e he => ?_, gT, grT, fun i hi => ?_⟩
    · rw [IcoIcoUpZc.rrq_nth e he,
        show lmul Pf Dp (nth gens 4 []) (nth rq e []) = S.mul (nth gens 4 []) (nth rq e []) from rfl,
        S.val_mul g4 (grq e he), ha4]
    · have := IcoIcoUpZe.rT_eq
      rw [this, nth_map (by rw [lT]; exact hi),
        show lmul Pf Dp (nth gens 4 []) (nth T i []) = S.mul (nth gens 4 []) (nth T i []) from rfl,
        S.val_mul g4 (gT i hi), ha4]
  -- `N`, `R*`, `t*`
  set N := a 3 ^ 2 + a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 with hN
  have hN0 : 0 < N := by positivity
  have hNK : S.val NK = N := by
    rw [IcoIcoUpZd.NK_eq]
    exact (nF_val (S := S) g3 g0 g1 g2).2
  have hrq : ∀ e < 9, S.val (nth rq e []) = (QuadSem.rqList (a 3) (a 0) (a 1) (a 2)).getD e 0 := by
    intro e he
    rw [IcoIcoUpZb.rq_nth e he]
    exact (rqF_val (S := S) g3 g0 g1 g2 e he).2
  set R := qrot (a 3) (a 0) (a 1) (a 2) with hR
  have hQ : ∀ i m : Fin 3, S.val (nth rq (3 * i.val + m.val) []) = N * R i m := by
    intro i m
    rw [hrq _ (by omega), rqList_qrot hN0]
  obtain ⟨hps, hdn, hdv, hdn0, hd0d, hdt, nrm⟩ := IcoIcoUpZa.dims
  have hdt' : (0 : ℝ) < dt := by exact_mod_cast hdt
  set t : E3 := WithLp.toLp 2 (fun i => S.val (nth T i.val []) / (dt * N)) with ht
  have hT : ∀ i : Fin 3, S.val (nth T i.val []) = dt * N * t i := by
    intro i
    simp only [ht]
    field_simp
  have hNS : S.val NS = N * (2 * (kR : ℝ) * ((2 * lK : ℤ) : ℝ) * (((3 + √5) / 4) * (γ / lK))) := by
    rw [IcoIcoUpZd.NS_eq, show lmul Pf Dp NK s0n = S.mul NK s0n from rfl, S.val_mul gNK hs0g, hNK, hs0v]
  have hNN : S.val NN = N ^ 2 := by
    rw [IcoIcoUpZd.NN_eq, show lmul Pf Dp NK NK = S.mul NK NK from rfl, S.val_mul gNK gNK, hNK]; ring
  have hrNN : S.val rNN = ((kR : ℤ) : ℝ) * √((5 : ℕ) : ℝ) * N ^ 2 := by
    rw [IcoIcoUpZd.rNN_eq, show lmul Pf Dp (nth gens 4 []) NN = S.mul (nth gens 4 []) NN from rfl,
      S.val_mul g4 gNN, hNN, ha4]
  have hwf := wf_of_ok wf_ok
  have hdnp : (0 : ℝ) < Pe.dn := by exact_mod_cast hdn
  have hdvp : (0 : ℝ) < Pe.dv := by exact_mod_cast hdv
  have hdn0p : (0 : ℝ) < Pe.dn0 := by exact_mod_cast hdn0
  have hd0p : (0 : ℝ) < Pe.d0.den := by exact_mod_cast hd0d
  refine ⟨R, qrot_SO hN0, t, ?_, ?_⟩
  · -- the rows
    intro j hj l hl
    have hn : LenV [5] (nth Pe.normals j []) := hps ▸ hwf.normals _ (nth_mem hj)
    have hv : LenV [5] (nth Pe.verts l []) := hps ▸ hwf.verts _ (nth_mem hl)
    obtain ⟨g, v⟩ := UpL.rowK_val (nb := Pe.nb) H gNS hQ hT hNS hdnp.ne' hdvp.ne' hn hv
    have h0 := le0 g (UpL.rowsLe_get IcoIcoUpRows.rows (by rw [nrm] at hj; exact hj) hl)
    rw [v] at h0
    have hc : 0 < 2 * (kR : ℝ) ^ 2 * (Pe.dn : ℝ) * (Pe.dv : ℝ) * (dt : ℝ) * ((2 * lK : ℤ) : ℝ) * N :=
      mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hkR 2)) hdnp) hdvp) hdt')
        hsc) hN0
    have h2 : Polytope.dot (vec [5] Pe.nb Pe.dn (nth Pe.normals j []))
          (mv R (vec [5] Pe.nb Pe.dv (nth Pe.verts l []))) +
        Polytope.dot (vec [5] Pe.nb Pe.dn (nth Pe.normals j [])) t - ((3 + √5) / 4) * (γ / lK) ≤ 0 := by
      by_contra h'
      exact absurd h0 (not_le.2 (mul_pos hc (not_le.1 h')))
    simp only [NCv, Vv, hps]
    linarith only [h2]
  · -- the face
    have hn0 : LenV [5] Pe.n0 := hps ▸ hwf.n0
    have hd0 : Pe.d0.num.length = 2 := by have := hwf.d0; rw [hps] at this; simpa [Len] using this
    obtain ⟨g, v⟩ := UpL.faceK_val (nb := Pe.nb) H hn0 hd0 IcoIcoUpZf.FT_eq gNN grNN hQ hT hNN hrNN
      hdn0p.ne' hd0p.ne'
    have h0 := le0 g IcoIcoUpZg.face
    rw [v] at h0
    have hc : 0 < (kR : ℝ) * (Pe.dn0 : ℝ) * (dt : ℝ) * N ^ 2 * (Pe.d0.den : ℝ) :=
      mul_pos (mul_pos (mul_pos (mul_pos hkR hdn0p) hdt') (pow_pos hN0 2)) hd0p
    have h2 : Polytope.dot (mv R (vec [5] Pe.nb Pe.dn0 Pe.n0)) t + fval [5] Pe.d0.num / Pe.d0.den ≤ 0 := by
      by_contra h'
      exact absurd h0 (not_le.2 (mul_pos hc (not_le.1 h')))
    simp only [N0v, D0r, hps]
    linarith only [h2]

end

#assert_std_axioms PackLean.A12.Test.IcoIcoUp.up_at

end PackLean.A12.Test.IcoIcoUp
