import PackLean.A12.Test.CubDodK
import PackLean.A12.Test.CubDodUpZ
import PackLean.A12.Test.CubDodUpR.R00
import PackLean.A12.Test.CubDodUpR.R01
import PackLean.A12.Test.CubDodUpR.R02
import PackLean.A12.Test.CubDodUpR.R03

/-!
# A13 stage 2 (F9): **the exact upper bound of cubindod** — a feasible point of the LP at `S₀ = (2 + √5)/2 · γ`

Written by hand (Claude, Opus 5.5).  For every root `γ` of `f` in `[gl, gh] / 2^4000` (not only the one of `kside`):
`R* = qrot(W, U₀, U₁, U₂)` (the quaternion `q · conj q̂` of `K`, the point `p* = U/W` of chart 0) and
`t* = T/(dt·N)` (`CubDodUpD`, made by `lean/tools/a12/gen_up_cubdod.py` from three active rows) satisfy every row
`NC_j · (R* V_l) + NC_j · t* ≤ S₀` (96 rows: `CubDodUpR`, 6 of them `0`) and the face row `(R* n0) · t* ≤ −D0`
(`CubDodUpZ.face`, `0`).  The values of the rows are `A12.UpK.rowK_val`/`faceK_val`; the signs are `ksgn`'s bracket.
-/

namespace PackLean.A12.Test.CubDodUp

open PackLean.A12 PackLean.A12.UpK PackLean.A12.KTab PackLean.A12.Test.CubDodKD PackLean.A12.Test.CubDodUpD
open PackLean.D28 (FE fadd fsmul nth)
open PackLean.Formal PackLean.Formal.FieldSem PackLean.Formal.PolyLP PackLean.Formal.FarAccept
open PackLean.P1k.CubDodEq.PEq (Pe)

noncomputable section

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

set_option maxRecDepth 100000

theorem nrm : Pe.normals.length = 12 := by decide +kernel
theorem wf_ok : wfOk Pe = true := by decide +kernel
theorem dims : Pe.ps = [5] ∧ 0 < Pe.dn ∧ 0 < Pe.dv ∧ 0 < Pe.dn0 ∧ 0 < Pe.d0.den ∧ (0 : ℤ) < dt := by
  decide +kernel

theorem rows : rowsLe sqb k5 dt Pe.dv Pe.dn Pe.nb rq rrq T rT NS Pe.normals Pe.verts 0 12 = true :=
  rowsLe_add 0 9 3 (rowsLe_add 0 6 3 (rowsLe_add 0 3 3 CubDodUpR.R00.ok CubDodUpR.R01.ok) CubDodUpR.R02.ok)
    CubDodUpR.R03.ok

theorem nth_map {f : FE → FE} {l : List FE} {e : ℕ} (h : e < l.length) : nth (l.map f) e [] = f (nth l e []) := by
  unfold nth
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h, List.getElem_map]

theorem nth_mem {α : Type} {l : List (List α)} {e : ℕ} (h : e < l.length) : nth l e [] ∈ l := by
  unfold nth; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

/-- **The exact upper bound**: at every root `γ` of `f` in `[gl, gh]/2^4000`, the LP of `Pe` is feasible at `σγ`. -/
theorem up_at {γ : ℝ} (hγ : γ ∈ Set.Icc ((gl : ℝ) / DG) ((gh : ℝ) / DG)) (hf : upEval Pf γ = 0) :
    ∃ R ∈ SO3, ∃ t : E3, polyLP (Vv Pe) Pe.verts.length (NCv Pe) Pe.normals.length (N0v Pe) (D0r Pe)
      R t ((2 + √5) / 2 * γ) := by
  set S := KS Pf γ hf CubDodKZ.monic with hS
  have hb : S.Brk sqb ((2 : ℝ) ^ 3600) := brk_K CubDodKZ.sqb_len CubDodKZ.brk hγ
  have hK : (0 : ℝ) < 2 ^ 3600 := by positivity
  have hzK : ∀ a : FE, upIsZero a = true → S.val a = 0 := fun a h => KS_zero a h
  have sgn : ∀ {a : FE}, S.good a → ksgn sqb a = some 1 → 0 < S.val a := by
    intro a ha h
    rcases ksgn_spec hb hK hzK ha h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · norm_num at h
    · norm_num at h
  have le0 : ∀ {a : FE}, S.good a → kle0 sqb a = true → S.val a ≤ 0 := fun ha h => kle0_spec hb hK hzK ha h
  have gd : ∀ {a : FE}, a.length = Pf.length - 1 → S.good a := fun h => (KS_good _).2 h
  obtain ⟨hl5, hgl, hol, hxl, hsl⟩ := CubDodKZ.shape
  have good_g : ∀ g < gens.length, S.good (nth gens g []) := by
    intro g hg
    simp only [List.all_eq_true, beq_iff_eq] at hgl
    exact hgl _ (nth_mem hg)
  set a : ℕ → ℝ := fun g => S.val (nth gens g []) with ha
  have hone : S.good oneK := hol
  have hone1 : S.val oneK = 1 := by
    show upEval oneK γ = 1
    rw [CubDodKZ.one_eq]; simp [upEval_replicate_zero]
  have hxg : S.val xg = γ := by
    show upEval xg γ = γ
    rw [CubDodKZ.xg_eq]; simp [upEval_replicate_zero]
  have hxgg : S.good xg := hxl
  have g0 := good_g 0 (by rw [hl5]; norm_num)
  have g1 := good_g 1 (by rw [hl5]; norm_num)
  have g2 := good_g 2 (by rw [hl5]; norm_num)
  have g3 := good_g 3 (by rw [hl5]; norm_num)
  have g4 := good_g 4 (by rw [hl5]; norm_num)
  -- `r = k5 √5`
  have hr0 : 0 < a 4 := sgn g4 CubDodKZ.r5_pos
  have hk5 : (0 : ℝ) < k5 := by exact_mod_cast CubDodKZ.k5_pos
  have hsq : a 4 * a 4 = 5 * (k5 : ℝ) ^ 2 := by
    have h := hzK _ CubDodKZ.r5sq
    have hgm := S.good_mul g4 g4
    rw [show kMul Pf (nth gens 4 []) (nth gens 4 []) = S.mul (nth gens 4 []) (nth gens 4 []) from rfl,
      S.val_add hgm (S.good_smul _ hone), S.val_mul g4 g4, S.val_smul, hone1] at h
    push_cast at h
    simp only [ha]; linear_combination h
  have ha4 : a 4 = k5 * √5 := by
    have h5 : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hp : 0 < a 4 + k5 * √5 := by positivity
    have : (a 4 - k5 * √5) * (a 4 + k5 * √5) = 0 := by
      have e : (a 4 - k5 * √5) * (a 4 + k5 * √5) = a 4 * a 4 - (k5 : ℝ) ^ 2 * √(5 : ℝ) ^ 2 := by ring
      rw [e, hsq, h5]; ring
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have ha3 : 0 < a 3 := sgn g3 CubDodKZ.W_pos
  -- `s0n = 2 k5 · S₀`
  have hs0g : S.good s0n := hsl
  have hs0v : S.val s0n = 2 * k5 * ((2 + √5) / 2 * γ) := by
    have e := CubDodKZ.s0n_eq
    have g1' := S.good_add (S.good_smul (2 * k5) hone) g4
    rw [e, show kMul Pf (fadd (fsmul (2 * k5) oneK) (nth gens 4 [])) xg =
      S.mul (fadd (fsmul (2 * k5) oneK) (nth gens 4 [])) xg from rfl, S.val_mul g1' hxgg,
      S.val_add (S.good_smul _ hone) g4, S.val_smul, hone1, hxg]
    have : S.val (nth gens 4 []) = a 4 := rfl
    rw [this, ha4]; push_cast; ring
  -- the data
  obtain ⟨lrq, lrrq, lT, lrT, lall⟩ := CubDodUpZ.lens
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
  have H : RHyp S k5 rq rrq T rT := by
    refine ⟨grq, grrq, fun e he => ?_, gT, grT, fun i hi => ?_⟩
    · have := CubDodUpZ.rrq_eq
      rw [this, nth_map (by rw [lrq]; exact he),
        show kMul Pf (nth gens 4 []) (nth rq e []) = S.mul (nth gens 4 []) (nth rq e []) from rfl,
        S.val_mul g4 (grq e he)]
      show a 4 * _ = _
      rw [ha4]
    · have := CubDodUpZ.rT_eq
      rw [this, nth_map (by rw [lT]; exact hi),
        show kMul Pf (nth gens 4 []) (nth T i []) = S.mul (nth gens 4 []) (nth T i []) from rfl,
        S.val_mul g4 (gT i hi)]
      show a 4 * _ = _
      rw [ha4]
  -- `N`, `R*`, `t*`
  set N := a 3 ^ 2 + a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 with hN
  have hN0 : 0 < N := by positivity
  have hNK : S.val NK = N := by
    rw [CubDodUpZ.NK_eq]
    exact (nF_val (S := S) g3 g0 g1 g2).2
  have hrq : ∀ e < 9, S.val (nth rq e []) = (QuadSem.rqList (a 3) (a 0) (a 1) (a 2)).getD e 0 := by
    intro e he
    rw [CubDodUpZ.rq_eq]
    exact (rqF_val (S := S) g3 g0 g1 g2 e he).2
  set R := qrot (a 3) (a 0) (a 1) (a 2) with hR
  have hQ : ∀ i m : Fin 3, S.val (nth rq (3 * i.val + m.val) []) = N * R i m := by
    intro i m
    rw [hrq _ (by omega), rqList_qrot hN0]
  obtain ⟨hps, hdn, hdv, hdn0, hd0d, hdt⟩ := dims
  have hdt' : (0 : ℝ) < dt := by exact_mod_cast hdt
  set t : E3 := WithLp.toLp 2 (fun i => S.val (nth T i.val []) / (dt * N)) with ht
  have hT : ∀ i : Fin 3, S.val (nth T i.val []) = dt * N * t i := by
    intro i
    simp only [ht]
    field_simp
  have hNS : S.val NS = N * (2 * k5 * ((2 + √5) / 2 * γ)) := by
    rw [CubDodUpZ.NS_eq, show kMul Pf NK s0n = S.mul NK s0n from rfl, S.val_mul gNK hs0g, hNK, hs0v]
  have hNN : S.val NN = N ^ 2 := by
    rw [CubDodUpZ.NN_eq, show kMul Pf NK NK = S.mul NK NK from rfl, S.val_mul gNK gNK, hNK]; ring
  have hrNN : S.val rNN = k5 * √5 * N ^ 2 := by
    rw [CubDodUpZ.rNN_eq, show kMul Pf (nth gens 4 []) NN = S.mul (nth gens 4 []) NN from rfl,
      S.val_mul g4 gNN, hNN]
    show a 4 * _ = _
    rw [ha4]
  have hwf := wf_of_ok wf_ok
  refine ⟨R, qrot_SO hN0, t, ?_, ?_⟩
  · -- the rows
    intro j hj l hl
    have hn : LenV [5] (nth Pe.normals j []) := hps ▸ hwf.normals _ (nth_mem hj)
    have hv : LenV [5] (nth Pe.verts l []) := hps ▸ hwf.verts _ (nth_mem hl)
    have hdn' : (Pe.dn : ℝ) ≠ 0 := by exact_mod_cast hdn.ne'
    have hdv' : (Pe.dv : ℝ) ≠ 0 := by exact_mod_cast hdv.ne'
    obtain ⟨g, v⟩ := rowK_val (nb := Pe.nb) H gNS hQ hT hNS hdn' hdv' hn hv
    have h0 := le0 g (rowsLe_get rows (by rw [nrm] at hj; exact hj) hl)
    rw [v] at h0
    have hc : 0 < 2 * (k5 : ℝ) ^ 2 * Pe.dn * Pe.dv * dt * N := by
      have : (0 : ℝ) < Pe.dn := by exact_mod_cast hdn
      have : (0 : ℝ) < Pe.dv := by exact_mod_cast hdv
      positivity
    simp only [NCv, Vv, hps]
    nlinarith [h0, hc]
  · -- the face
    have hn0 : LenV [5] Pe.n0 := hps ▸ hwf.n0
    have hd0 : Pe.d0.num.length = 2 := by have := hwf.d0; rw [hps] at this; simpa [Len] using this
    have hdn0' : (Pe.dn0 : ℝ) ≠ 0 := by exact_mod_cast hdn0.ne'
    have hd0' : (Pe.d0.den : ℝ) ≠ 0 := by exact_mod_cast hd0d.ne'
    obtain ⟨g, v⟩ := faceK_val (nb := Pe.nb) (n0 := []) H hn0 hd0 CubDodUpZ.FT_eq gNN grNN hQ hT hNN hrNN hdn0' hd0'
    have h0 := le0 g CubDodUpZ.face
    rw [v] at h0
    have hc : 0 < (k5 : ℝ) * Pe.dn0 * dt * N ^ 2 * Pe.d0.den := by
      have : (0 : ℝ) < Pe.dn0 := by exact_mod_cast hdn0
      have : (0 : ℝ) < Pe.d0.den := by exact_mod_cast hd0d
      positivity
    have h1 : Polytope.dot (mv R (vec [5] Pe.nb Pe.dn0 Pe.n0)) t + fval [5] Pe.d0.num / Pe.d0.den ≤ 0 := by
      by_contra h'
      exact absurd h0 (not_le.2 (mul_pos hc (not_le.1 h')))
    simp only [N0v, D0r, hps]
    linarith

end

#assert_std_axioms PackLean.A12.Test.CubDodUp.up_at

end PackLean.A12.Test.CubDodUp
