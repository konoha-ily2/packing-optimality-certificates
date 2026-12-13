import PackLean.A12.Test.DodDodKZ
import PackLean.A12.Test.DodDodUpZ
import PackLean.A12.Test.DodDodUpRows

/-!
# A14 stage 2: **the exact upper bound of dodindod** — a feasible point of the LP at `S₀ = (1 + √5/2) · (γ / lK)`

Written by hand (Claude, Opus 5.5); no third-party review.  For every root `γ` of `Pf` in `[gl, gh] / 2^4000`:
`R* = qrot(W, U₀, U₁, U₂)` and `t* = T/(dt·N)` (`DodDodUpD`, in `L = K[√D']`, made by
`lean/tools/a12/gen_up_doddod.py` from three active rows) satisfy every row
`NC_j · (R* V_l) + NC_j · t* ≤ S₀` (240 rows: `DodDodUpR`) and the face row `(R* n0) · t* ≤ −D0`
(`DodDodUpZ.face`).  The values of the rows are `A12.UpL.rowK_val`/`faceK_val` with `p = 5`, `k = kR`
(`r = gens[4]` has the value `kR √5`, from `r5² = 5 kR²` and `r5 > 0`); the signs are `UpL.lle0`.
The frame (`K`, `L`, `r5`) is the one of `DodDodK.kside`; the rest follows `OctOctUp.up_at`.
-/

namespace PackLean.A12.Test.DodDodUp

open PackLean.A12 PackLean.A12.UpK PackLean.A12.KTab PackLean.A12.Test.DodDodKD PackLean.A12.Test.DodDodUpD
open PackLean.D28 (FE fadd fsmul nth)
open PackLean.A9q.Tower (SignOk)
open PackLean.Formal PackLean.Formal.FieldSem PackLean.Formal.PolyLP PackLean.Formal.FarAccept
open PackLean.P1k.DodDodEq.PEq (Pe)

noncomputable section

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

set_option maxRecDepth 100000

theorem wf_ok : wfOk Pe = true := by decide +kernel

theorem nth_map {f : FE → FE} {l : List FE} {e : ℕ} (h : e < l.length) : nth (l.map f) e [] = f (nth l e []) := by
  unfold nth
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h, List.getElem_map]

theorem nth_mem {α : Type} {l : List (List α)} {e : ℕ} (h : e < l.length) : nth l e [] ∈ l := by
  unfold nth; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem pos_of_signOk {x : ℝ} (h : SignOk 1 x) : 0 < x := by
  rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact h
  · norm_num at h
  · norm_num at h

set_option maxHeartbeats 800000 in
/-- **The exact upper bound**: at every root `γ` of `Pf` in `[gl, gh]/2^4000`, the LP of `Pe` is feasible at
`σ s₀ = (1 + √5/2) · (γ / lK)`. -/
theorem up_at {γ : ℝ} (hγ : γ ∈ Set.Icc ((gl : ℝ) / DG) ((gh : ℝ) / DG)) (hf : upEval Pf γ = 0) :
    ∃ R ∈ SO3, ∃ t : E3, polyLP (Vv Pe) Pe.verts.length (NCv Pe) Pe.normals.length (N0v Pe) (D0r Pe)
      R t ((1 + √5 / 2) * (γ / lK)) := by
  obtain ⟨hl5, hgl, hol, hxl, hdl, hr5l, homl, homa⟩ := DodDodKZ.shape
  obtain ⟨hoL, hsL⟩ := DodDodKZ.shapeL
  set K := KS Pf γ hf DodDodKZ.monic with hK
  have hb : K.Brk sqb ((2 : ℝ) ^ 3600) := brk_K DodDodKZ.sqb_len DodDodKZ.brk hγ
  have hKb : (0 : ℝ) < 2 ^ 3600 := by positivity
  have sgn : ∀ {a : FE}, K.good a → ksgn sqb a = some 1 → 0 < K.val a := fun {a} ha h =>
    pos_of_signOk (ksgn_spec hb hKb (fun a h => KS_zero a h) ha h)
  have h1v : upEval oneK γ = 1 := by rw [DodDodKZ.one_eq]; simp [upEval_replicate_zero]
  have hxv : upEval xg γ = γ := by rw [DodDodKZ.xg_eq]; simp [upEval_replicate_zero]
  have hDpos : 0 < upEval Dp γ := sgn (a := Dp) hdl DodDodKZ.dp_pos
  have hD0 : 0 ≤ upEval Dp γ := hDpos.le
  have hz0 : upEval (List.replicate (Pf.length - 1) 0) γ = 0 := upEval_replicate_zero _ γ
  have hkR : (0 : ℝ) < kR := by exact_mod_cast DodDodKZ.kR_pos
  have hlK : (0 : ℝ) < lK := by exact_mod_cast DodDodKZ.lK_pos
  -- `r5 = kR √5`
  have hr5p : 0 < upEval r5 γ := sgn (a := r5) hr5l DodDodKZ.r5_pos
  have hr5sq : upEval r5 γ ^ 2 = ((kR : ℝ) * √5) ^ 2 := by
    have h := congrArg K.val DodDodKZ.r5_sq
    have e1 : K.val (kMul Pf r5 r5) = upEval r5 γ * upEval r5 γ := K.val_mul (a := r5) (b := r5) hr5l hr5l
    have e2 : K.val (fsmul (5 * kR * kR) oneK) = ((5 * kR * kR : ℤ) : ℝ) * upEval oneK γ := K.val_smul _ _
    rw [e1, e2, h1v] at h
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), sq, h]
    push_cast
    ring
  have hr5 : upEval r5 γ = (kR : ℝ) * √5 := by
    have h := (sq_eq_sq_iff_abs_eq_abs _ _).1 hr5sq
    rwa [abs_of_pos hr5p, abs_of_pos (mul_pos hkR (Real.sqrt_pos.2 (by norm_num)))] at h
  -- `L = K[√D']`
  set S := LS Pf γ hf DodDodKZ.monic Dp hdl hD0 with hS
  have le0 : ∀ {a : FE}, S.good a → UpL.lle0 Pf sqb Dp a = true → S.val a ≤ 0 :=
    fun ha h => UpL.lle0_spec hb hKb hDpos ha h
  have gd : ∀ {a : FE}, a.length = 2 * (Pf.length - 1) → S.good a := fun h => LS_good_of_len h
  have lpos : ∀ {x : FE}, x.length = 2 * (Pf.length - 1) → lsg x = some 1 → 0 < S.val x := by
    intro x hx h
    have h1 : (x.take (Pf.length - 1)).length = Pf.length - 1 := by simp only [List.length_take]; omega
    have h2 : (x.drop (Pf.length - 1)).length = Pf.length - 1 := by simp only [List.length_drop]; omega
    have hv := pos_of_signOk (LS_sgn hb hKb hdl hDpos h1 h2 h)
    rw [hS, LS_val]
    linarith only [hv, mul_comm (upEval (x.drop (Pf.length - 1)) γ) (√(upEval Dp γ))]
  have len_g : ∀ g < gens.length, (nth gens g []).length = 2 * (Pf.length - 1) := by
    intro g hg
    simp only [List.all_eq_true, beq_iff_eq] at hgl
    exact hgl _ (nth_mem hg)
  have good_g : ∀ g < gens.length, S.good (nth gens g []) := fun g hg => gd (len_g g hg)
  set a : ℕ → ℝ := fun g => S.val (nth gens g []) with ha
  have g0 := good_g 0 (by rw [hl5]; norm_num)
  have g1 := good_g 1 (by rw [hl5]; norm_num)
  have g2 := good_g 2 (by rw [hl5]; norm_num)
  have g3 := good_g 3 (by rw [hl5]; norm_num)
  have g4 := good_g 4 (by rw [hl5]; norm_num)
  -- `r = kR √5`
  have ha4 : S.val (nth gens 4 []) = ((kR : ℤ) : ℝ) * √((5 : ℕ) : ℝ) := by
    rw [DodDodKZ.r_eq, hS, LS_val_append hr5l, hz0, hr5]; push_cast; ring
  -- `W > 0`
  have ha3 : 0 < a 3 := lpos (len_g 3 (by rw [hl5]; norm_num)) DodDodKZ.W_pos
  -- `s0n = 2 kR lK · S₀`
  have hs0g : S.good s0n := gd hsL
  have hs0v : S.val s0n = 2 * (kR : ℝ) * (lK : ℝ) * ((1 + √5 / 2) * (γ / lK)) := by
    have gk : K.good (fadd (fsmul (2 * kR) oneK) r5) := K.good_add (K.good_smul _ hol) hr5l
    have lm : (kMul Pf (fadd (fsmul (2 * kR) oneK) r5) xg).length = Pf.length - 1 := K.good_mul gk hxl
    have vm : upEval (kMul Pf (fadd (fsmul (2 * kR) oneK) r5) xg) γ = (2 * kR + kR * √5) * γ := by
      have e1 : K.val (kMul Pf (fadd (fsmul (2 * kR) oneK) r5) xg) =
          K.val (fadd (fsmul (2 * kR) oneK) r5) * K.val xg := K.val_mul gk hxl
      have e2 : K.val (fadd (fsmul (2 * kR) oneK) r5) = K.val (fsmul (2 * kR) oneK) + K.val r5 :=
        K.val_add (K.good_smul _ hol) hr5l
      have e3 : K.val (fsmul (2 * kR) oneK) = ((2 * kR : ℤ) : ℝ) * upEval oneK γ := K.val_smul _ _
      have e4 : K.val xg = γ := hxv
      have e5 : K.val r5 = (kR : ℝ) * √5 := hr5
      refine e1.trans ?_
      rw [e2, e3, e4, e5, h1v]; push_cast; ring
    have e : γ / (lK : ℝ) * lK = γ := div_mul_cancel₀ γ hlK.ne'
    rw [DodDodKZ.s0n_eq, hS, LS_val_append lm, hz0, vm]
    linear_combination (-(2 * (kR : ℝ)) * (1 + √5 / 2)) * e
  -- the data
  obtain ⟨lrq, lrrq, lT, lrT, lall⟩ := DodDodUpZ.lens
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
    · have := DodDodUpZ.rrq_eq
      rw [this, nth_map (by rw [lrq]; exact he),
        show lmul Pf Dp (nth gens 4 []) (nth rq e []) = S.mul (nth gens 4 []) (nth rq e []) from rfl,
        S.val_mul g4 (grq e he), ha4]
    · have := DodDodUpZ.rT_eq
      rw [this, nth_map (by rw [lT]; exact hi),
        show lmul Pf Dp (nth gens 4 []) (nth T i []) = S.mul (nth gens 4 []) (nth T i []) from rfl,
        S.val_mul g4 (gT i hi), ha4]
  -- `N`, `R*`, `t*`
  set N := a 3 ^ 2 + a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 with hN
  have hN0 : 0 < N := by positivity
  have hNK : S.val NK = N := by
    rw [DodDodUpZ.NK_eq]
    exact (nF_val (S := S) g3 g0 g1 g2).2
  have hrq : ∀ e < 9, S.val (nth rq e []) = (QuadSem.rqList (a 3) (a 0) (a 1) (a 2)).getD e 0 := by
    intro e he
    rw [DodDodUpZ.rq_eq]
    exact (rqF_val (S := S) g3 g0 g1 g2 e he).2
  set R := qrot (a 3) (a 0) (a 1) (a 2) with hR
  have hQ : ∀ i m : Fin 3, S.val (nth rq (3 * i.val + m.val) []) = N * R i m := by
    intro i m
    rw [hrq _ (by omega), rqList_qrot hN0]
  obtain ⟨hps, hdn, hdv, hdn0, hd0d, hdt, nrm⟩ := DodDodUpZ.dims
  have hdt' : (0 : ℝ) < dt := by exact_mod_cast hdt
  set t : E3 := WithLp.toLp 2 (fun i => S.val (nth T i.val []) / (dt * N)) with ht
  have hT : ∀ i : Fin 3, S.val (nth T i.val []) = dt * N * t i := by
    intro i
    simp only [ht]
    field_simp
  have hNS : S.val NS = N * (2 * (kR : ℝ) * (lK : ℝ) * ((1 + √5 / 2) * (γ / lK))) := by
    rw [DodDodUpZ.NS_eq, show lmul Pf Dp NK s0n = S.mul NK s0n from rfl, S.val_mul gNK hs0g, hNK, hs0v]
  have hNN : S.val NN = N ^ 2 := by
    rw [DodDodUpZ.NN_eq, show lmul Pf Dp NK NK = S.mul NK NK from rfl, S.val_mul gNK gNK, hNK]; ring
  have hrNN : S.val rNN = ((kR : ℤ) : ℝ) * √((5 : ℕ) : ℝ) * N ^ 2 := by
    rw [DodDodUpZ.rNN_eq, show lmul Pf Dp (nth gens 4 []) NN = S.mul (nth gens 4 []) NN from rfl,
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
    have h0 := le0 g (UpL.rowsLe_get DodDodUpRows.rows (by rw [nrm] at hj; exact hj) hl)
    rw [v] at h0
    have hc : 0 < 2 * (kR : ℝ) ^ 2 * (Pe.dn : ℝ) * (Pe.dv : ℝ) * (dt : ℝ) * (lK : ℝ) * N :=
      mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hkR 2)) hdnp) hdvp) hdt')
        hlK) hN0
    have h2 : Polytope.dot (vec [5] Pe.nb Pe.dn (nth Pe.normals j []))
          (mv R (vec [5] Pe.nb Pe.dv (nth Pe.verts l []))) +
        Polytope.dot (vec [5] Pe.nb Pe.dn (nth Pe.normals j [])) t - (1 + √5 / 2) * (γ / lK) ≤ 0 := by
      by_contra h'
      exact absurd h0 (not_le.2 (mul_pos hc (not_le.1 h')))
    simp only [NCv, Vv, hps]
    linarith only [h2]
  · -- the face
    have hn0 : LenV [5] Pe.n0 := hps ▸ hwf.n0
    have hd0 : Pe.d0.num.length = 2 := by have := hwf.d0; rw [hps] at this; simpa [Len] using this
    obtain ⟨g, v⟩ := UpL.faceK_val (nb := Pe.nb) H hn0 hd0 DodDodUpZ.FT_eq gNN grNN hQ hT hNN hrNN
      hdn0p.ne' hd0p.ne'
    have h0 := le0 g DodDodUpZ.face
    rw [v] at h0
    have hc : 0 < (kR : ℝ) * (Pe.dn0 : ℝ) * (dt : ℝ) * N ^ 2 * (Pe.d0.den : ℝ) :=
      mul_pos (mul_pos (mul_pos (mul_pos hkR hdn0p) hdt') (pow_pos hN0 2)) hd0p
    have h2 : Polytope.dot (mv R (vec [5] Pe.nb Pe.dn0 Pe.n0)) t + fval [5] Pe.d0.num / Pe.d0.den ≤ 0 := by
      by_contra h'
      exact absurd h0 (not_le.2 (mul_pos hc (not_le.1 h')))
    simp only [N0v, D0r, hps]
    linarith only [h2]

end

#assert_std_axioms PackLean.A12.Test.DodDodUp.up_at

end PackLean.A12.Test.DodDodUp
