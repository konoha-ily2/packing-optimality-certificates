import PackLean.A12.Test.OctOctKZ
import PackLean.A12.Test.OctOctUpZ
import PackLean.A12.Test.OctOctUpRows

/-!
# A14 (F9): **the exact upper bound of octinoct** — a feasible point of the LP at `S₀ = √2/2 · (γ / lK)`

Written by hand (Claude, Opus 5.5); no third-party review.  For every root `γ` of `Pf` in `[gl, gh] / 2^4000`:
`R* = qrot(W, U₀, U₁, U₂)` (the quaternion `q · conj q̂`, in `K`) and `t* = T/(dt·N)` (`OctOctUpD`, in `L = K[√2]`,
made by `lean/tools/a12/gen_up_octoct.py` from three active rows) satisfy every row
`NC_j · (R* V_l) + NC_j · t* ≤ S₀` (48 rows: `OctOctUpR`, 4 of them `0`) and the face row `(R* n0) · t* ≤ −D0`
(`OctOctUpZ.face`, `0`).  The values of the rows are `A12.UpL.rowK_val`/`faceK_val`; the signs are `UpL.lle0`.
-/

namespace PackLean.A12.Test.OctOctUp

open PackLean.A12 PackLean.A12.UpK PackLean.A12.KTab PackLean.A12.Test.OctOctKD PackLean.A12.Test.OctOctUpD
open PackLean.D28 (FE fadd fsmul nth)
open PackLean.A9q.Tower (SignOk)
open PackLean.Formal PackLean.Formal.FieldSem PackLean.Formal.PolyLP PackLean.Formal.FarAccept
open PackLean.P1k.OctOctEq.PEq (Pe)

noncomputable section

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

set_option maxRecDepth 100000

theorem wf_ok : wfOk Pe = true := by decide +kernel

theorem nth_map {f : FE → FE} {l : List FE} {e : ℕ} (h : e < l.length) : nth (l.map f) e [] = f (nth l e []) := by
  unfold nth
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h, List.getElem_map]

theorem nth_mem {α : Type} {l : List (List α)} {e : ℕ} (h : e < l.length) : nth l e [] ∈ l := by
  unfold nth; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

/-- **The exact upper bound**: at every root `γ` of `Pf` in `[gl, gh]/2^4000`, the LP of `Pe` is feasible at
`σ s₀ = √2/2 · (γ / lK)`. -/
theorem up_at {γ : ℝ} (hγ : γ ∈ Set.Icc ((gl : ℝ) / DG) ((gh : ℝ) / DG)) (hf : upEval Pf γ = 0) :
    ∃ R ∈ SO3, ∃ t : E3, polyLP (Vv Pe) Pe.verts.length (NCv Pe) Pe.normals.length (N0v Pe) (D0r Pe)
      R t (√2 / 2 * (γ / lK)) := by
  obtain ⟨hl5, hgl, hgkl, hol, hxl, hdl⟩ := OctOctKZ.shape
  obtain ⟨hoL, hsL⟩ := OctOctKZ.shapeL
  set K := KS Pf γ hf OctOctKZ.monic with hK
  have hb : K.Brk sqb ((2 : ℝ) ^ 3600) := brk_K OctOctKZ.sqb_len OctOctKZ.brk hγ
  have hKb : (0 : ℝ) < 2 ^ 3600 := by positivity
  have h1v : upEval oneK γ = 1 := by rw [OctOctKZ.one_eq]; simp [upEval_replicate_zero]
  have hxv : upEval xg γ = γ := by rw [OctOctKZ.xg_eq]; simp [upEval_replicate_zero]
  have hD2v : upEval D2 γ = 2 := by rw [OctOctKZ.d2_eq]; simp [upEval_replicate_zero]
  have hD0 : 0 ≤ upEval D2 γ := by rw [hD2v]; norm_num
  have hDpos : 0 < upEval D2 γ := by rw [hD2v]; norm_num
  have hz0 : upEval (List.replicate (Pf.length - 1) 0) γ = 0 := upEval_replicate_zero _ γ
  have hzl : (List.replicate (Pf.length - 1) (0 : ℤ)).length = Pf.length - 1 := List.length_replicate
  set S := LS Pf γ hf OctOctKZ.monic D2 hdl hD0 with hS
  have le0 : ∀ {a : FE}, S.good a → UpL.lle0 Pf sqb D2 a = true → S.val a ≤ 0 :=
    fun ha h => UpL.lle0_spec hb hKb hDpos ha h
  have gd : ∀ {a : FE}, a.length = 2 * (Pf.length - 1) → S.good a := fun h => LS_good_of_len h
  have good_g : ∀ g < gens.length, S.good (nth gens g []) := by
    intro g hg
    simp only [List.all_eq_true, beq_iff_eq] at hgl
    exact gd (hgl _ (nth_mem hg))
  set a : ℕ → ℝ := fun g => S.val (nth gens g []) with ha
  have g0 := good_g 0 (by rw [hl5]; norm_num)
  have g1 := good_g 1 (by rw [hl5]; norm_num)
  have g2 := good_g 2 (by rw [hl5]; norm_num)
  have g3 := good_g 3 (by rw [hl5]; norm_num)
  have g4 := good_g 4 (by rw [hl5]; norm_num)
  -- `r = √2`
  have ha4 : S.val (nth gens 4 []) = ((1 : ℤ) : ℝ) * √((2 : ℕ) : ℝ) := by
    rw [OctOctKZ.r_eq, hS, LS_val_append hzl, hz0, h1v, hD2v]; push_cast; ring
  -- `W > 0`
  have ha3 : 0 < a 3 := by
    have hk3 : (nth gK 3 []).length = Pf.length - 1 := by
      simp only [List.all_eq_true, beq_iff_eq] at hgkl
      have hl : gK.length = 4 := rfl
      exact hgkl _ (nth_mem (by rw [hl]; norm_num))
    show 0 < S.val (nth gens 3 [])
    rw [OctOctKZ.gens_eq 3 (by norm_num), hS, LS_val_append hk3, hz0]
    have hp : SignOk 1 (K.val (nth gK 3 [])) :=
      ksgn_spec hb hKb (fun a h => KS_zero a h) hk3 OctOctKZ.W_pos
    have : 0 < upEval (nth gK 3 []) γ := by
      rcases hp with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · norm_num at h
      · norm_num at h
    linarith
  -- `s0n = 2 lK · S₀`
  have hlK : (0 : ℝ) < lK := by exact_mod_cast OctOctKZ.lK_pos
  have hs0g : S.good s0n := gd hsL
  have hs0v : S.val s0n = 2 * lK * (√2 / 2 * (γ / lK)) := by
    have e : γ / (lK : ℝ) * lK = γ := div_mul_cancel₀ γ hlK.ne'
    rw [OctOctKZ.s0n_eq, hS, LS_val_append hzl, hz0, hxv, hD2v]
    linear_combination (-√2) * e
  -- the data
  obtain ⟨lrq, lrrq, lT, lrT, lall⟩ := OctOctUpZ.lens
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
  have H : UpL.RHyp S 2 1 rq rrq T rT := by
    refine ⟨grq, grrq, fun e he => ?_, gT, grT, fun i hi => ?_⟩
    · have := OctOctUpZ.rrq_eq
      rw [this, nth_map (by rw [lrq]; exact he),
        show lmul Pf D2 (nth gens 4 []) (nth rq e []) = S.mul (nth gens 4 []) (nth rq e []) from rfl,
        S.val_mul g4 (grq e he), ha4]
    · have := OctOctUpZ.rT_eq
      rw [this, nth_map (by rw [lT]; exact hi),
        show lmul Pf D2 (nth gens 4 []) (nth T i []) = S.mul (nth gens 4 []) (nth T i []) from rfl,
        S.val_mul g4 (gT i hi), ha4]
  -- `N`, `R*`, `t*`
  set N := a 3 ^ 2 + a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 with hN
  have hN0 : 0 < N := by positivity
  have hNK : S.val NK = N := by
    rw [OctOctUpZ.NK_eq]
    exact (nF_val (S := S) g3 g0 g1 g2).2
  have hrq : ∀ e < 9, S.val (nth rq e []) = (QuadSem.rqList (a 3) (a 0) (a 1) (a 2)).getD e 0 := by
    intro e he
    rw [OctOctUpZ.rq_eq]
    exact (rqF_val (S := S) g3 g0 g1 g2 e he).2
  set R := qrot (a 3) (a 0) (a 1) (a 2) with hR
  have hQ : ∀ i m : Fin 3, S.val (nth rq (3 * i.val + m.val) []) = N * R i m := by
    intro i m
    rw [hrq _ (by omega), rqList_qrot hN0]
  obtain ⟨hps, hdn, hdv, hdn0, hd0d, hdt, nrm⟩ := OctOctUpZ.dims
  have hdt' : (0 : ℝ) < dt := by exact_mod_cast hdt
  set t : E3 := WithLp.toLp 2 (fun i => S.val (nth T i.val []) / (dt * N)) with ht
  have hT : ∀ i : Fin 3, S.val (nth T i.val []) = dt * N * t i := by
    intro i
    simp only [ht]
    field_simp
  have hNS : S.val NS = N * (2 * ((1 : ℤ) : ℝ) * (lK : ℝ) * (√2 / 2 * (γ / lK))) := by
    rw [OctOctUpZ.NS_eq, show lmul Pf D2 NK s0n = S.mul NK s0n from rfl, S.val_mul gNK hs0g, hNK, hs0v]
    push_cast; ring
  have hNN : S.val NN = N ^ 2 := by
    rw [OctOctUpZ.NN_eq, show lmul Pf D2 NK NK = S.mul NK NK from rfl, S.val_mul gNK gNK, hNK]; ring
  have hrNN : S.val rNN = ((1 : ℤ) : ℝ) * √((2 : ℕ) : ℝ) * N ^ 2 := by
    rw [OctOctUpZ.rNN_eq, show lmul Pf D2 (nth gens 4 []) NN = S.mul (nth gens 4 []) NN from rfl,
      S.val_mul g4 gNN, hNN, ha4]
  have hwf := wf_of_ok wf_ok
  have hdnp : (0 : ℝ) < Pe.dn := by exact_mod_cast hdn
  have hdvp : (0 : ℝ) < Pe.dv := by exact_mod_cast hdv
  have hdn0p : (0 : ℝ) < Pe.dn0 := by exact_mod_cast hdn0
  have hd0p : (0 : ℝ) < Pe.d0.den := by exact_mod_cast hd0d
  have h1 : (0 : ℝ) < ((1 : ℤ) : ℝ) := by norm_num
  refine ⟨R, qrot_SO hN0, t, ?_, ?_⟩
  · -- the rows
    intro j hj l hl
    have hn : LenV [2] (nth Pe.normals j []) := hps ▸ hwf.normals _ (nth_mem hj)
    have hv : LenV [2] (nth Pe.verts l []) := hps ▸ hwf.verts _ (nth_mem hl)
    obtain ⟨g, v⟩ := UpL.rowK_val (nb := Pe.nb) H gNS hQ hT hNS hdnp.ne' hdvp.ne' hn hv
    have h0 := le0 g (UpL.rowsLe_get OctOctUpRows.rows (by rw [nrm] at hj; exact hj) hl)
    rw [v] at h0
    have hc : 0 < 2 * ((1 : ℤ) : ℝ) ^ 2 * (Pe.dn : ℝ) * (Pe.dv : ℝ) * (dt : ℝ) * (lK : ℝ) * N := by positivity
    have h2 : Polytope.dot (vec [2] Pe.nb Pe.dn (nth Pe.normals j []))
          (mv R (vec [2] Pe.nb Pe.dv (nth Pe.verts l []))) +
        Polytope.dot (vec [2] Pe.nb Pe.dn (nth Pe.normals j [])) t - √2 / 2 * (γ / lK) ≤ 0 := by
      by_contra h'
      exact absurd h0 (not_le.2 (mul_pos hc (not_le.1 h')))
    simp only [NCv, Vv, hps]
    linarith
  · -- the face
    have hn0 : LenV [2] Pe.n0 := hps ▸ hwf.n0
    have hd0 : Pe.d0.num.length = 2 := by have := hwf.d0; rw [hps] at this; simpa [Len] using this
    obtain ⟨g, v⟩ := UpL.faceK_val (nb := Pe.nb) H hn0 hd0 OctOctUpZ.FT_eq gNN grNN hQ hT hNN hrNN
      hdn0p.ne' hd0p.ne'
    have h0 := le0 g OctOctUpZ.face
    rw [v] at h0
    have hc : 0 < ((1 : ℤ) : ℝ) * (Pe.dn0 : ℝ) * (dt : ℝ) * N ^ 2 * (Pe.d0.den : ℝ) := by positivity
    have h2 : Polytope.dot (mv R (vec [2] Pe.nb Pe.dn0 Pe.n0)) t + fval [2] Pe.d0.num / Pe.d0.den ≤ 0 := by
      by_contra h'
      exact absurd h0 (not_le.2 (mul_pos hc (not_le.1 h')))
    simp only [N0v, D0r, hps]
    linarith

end

#assert_std_axioms PackLean.A12.Test.OctOctUp.up_at

end PackLean.A12.Test.OctOctUp
