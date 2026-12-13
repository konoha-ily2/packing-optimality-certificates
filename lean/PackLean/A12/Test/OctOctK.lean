import PackLean.A12.Test.OctOctKRows
import PackLean.A12.Test.OctOctKE0
import PackLean.A12.Test.OctOctKE1
import PackLean.A12.Test.OctOctKG0
import PackLean.A12.Test.OctOctKG1
import PackLean.A12.Test.OctOctKG2

/-! # A14: the `K` side of the octinoct near region, as real numbers

Written by hand (Claude, Opus 5.5); no third-party review.  `γ` a root of the monic `Pf` (degree 20, `γ = lK · s₀`,
`lK = 12`) in `[gl, gh] / 2^4000`, `L = K[√2]` (`LExt.LS`), `p* = U / W` (in `K`), `S₀ = √2/2 · (γ / lK)`
(`= s₀ / √2`).  From the checks (`OctOctKZ`, the table `OctOctKT`, the zero tests `OctOctKE*`, gradZero
`OctOctKG*`): `(p*, S₀)` is in the `(q, s)` box of `OctOctNearS.XS`, both candidates have
`F⁰_k(p*) − S₀ G_k(p*) = 0`, and the W group `[(0, 1), (1, 1)]` has `Σ_k c_k (∂_i F⁰_k − S₀ ∂_i G_k)(p*) = 0`
(**`kside`**: the hypotheses `hq`, `hs`, `hez`, `hgz` of `NearS.nearS2_main`). -/

set_option maxRecDepth 100000

namespace PackLean.A12.Test.OctOctK
open PackLean.A12 PackLean.A12.KTab PackLean.A12.KGrad PackLean.A12.Test.OctOctKD PackLean.A12.NearX
open PackLean.A12.Test
open PackLean.A12.NearS (pder)
open PackLean.A12.Test.OctOctNearS (XS candsS ezS WlS)
open PackLean.D28 (FE fadd fsmul nth)
open PackLean.A9q.Tower (SignOk)
open PackLean.Formal.PolySemG (pEval)
open PackLean.P1k.OctOctEq.PEq (Pe)

theorem pos_of_signOk {x : ℝ} (h : SignOk 1 x) : 0 < x := by
  rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact h
  · norm_num at h
  · norm_num at h

theorem kside : ∃ γ : ℝ, γ ∈ Set.Icc ((gl : ℝ) / DG) ((gh : ℝ) / DG) ∧ upEval Pf γ = 0 ∧
    ∃ pst : Fin 3 → ℝ,
      (∀ k : Fin 3, ((nth XS.qlo k 0 : ℤ) : ℝ) ≤ (XS.D : ℝ) * pst k ∧
        (XS.D : ℝ) * pst k ≤ ((nth XS.qhi k 0 : ℤ) : ℝ)) ∧
      (((nth XS.qlo 3 0 : ℤ) : ℝ) ≤ (XS.D : ℝ) * (√2 / 2 * (γ / lK)) ∧
        (XS.D : ℝ) * (√2 / 2 * (γ / lK)) ≤ ((nth XS.qhi 3 0 : ℤ) : ℝ)) ∧
      (∀ k < candsS.length, nth ezS k false = true →
        pEval Pe.ps (F0P Pe (nth candsS k cd0)) pst -
          (√2 / 2 * (γ / lK)) * pEval Pe.ps (GP Pe (nth candsS k cd0)) pst = 0) ∧
      (∀ j < WlS.length, ∀ i < 3, ((nth WlS j []).map (fun x : ℕ × ℕ => (x.2 : ℝ) *
        (pEval Pe.ps (pder i (F0P Pe (nth candsS x.1 cd0))) pst -
          (√2 / 2 * (γ / lK)) * pEval Pe.ps (pder i (GP Pe (nth candsS x.1 cd0))) pst))).sum = 0) := by
  obtain ⟨γ, hγ, hf⟩ := root_exists_of_rootOk OctOctKZ.root
  refine ⟨γ, hγ, hf, ?_⟩
  obtain ⟨hl5, hgl, hgkl, hol, hxl, hdl⟩ := OctOctKZ.shape
  obtain ⟨hoL, hsL⟩ := OctOctKZ.shapeL
  set K := KS Pf γ hf OctOctKZ.monic with hK
  have hb : K.Brk sqb ((2 : ℝ) ^ 3600) := brk_K OctOctKZ.sqb_len OctOctKZ.brk hγ
  have hKb : (0 : ℝ) < 2 ^ 3600 := by positivity
  have sgn : ∀ {a : FE}, K.good a → ksgn sqb a = some 1 → 0 < K.val a := fun {a} ha h =>
    pos_of_signOk (ksgn_spec hb hKb (fun a h => KS_zero a h) ha h)
  -- the constants of `K`
  have h1v : upEval oneK γ = 1 := by rw [OctOctKZ.one_eq]; simp [upEval_replicate_zero]
  have hxv : upEval xg γ = γ := by rw [OctOctKZ.xg_eq]; simp [upEval_replicate_zero]
  have hD2v : upEval D2 γ = 2 := by rw [OctOctKZ.d2_eq]; simp [upEval_replicate_zero]
  have hD0 : 0 ≤ upEval D2 γ := by rw [hD2v]; norm_num
  have hDpos : 0 < upEval D2 γ := by rw [hD2v]; norm_num
  have hz0 : upEval (List.replicate (Pf.length - 1) 0) γ = 0 := upEval_replicate_zero _ γ
  have hzl : (List.replicate (Pf.length - 1) (0 : ℤ)).length = Pf.length - 1 := List.length_replicate
  -- `L = K[√2]`
  set S := LS Pf γ hf OctOctKZ.monic D2 hdl hD0 with hS
  have hzL : ∀ {x : FE}, S.good x → lzero Pf x = true → S.val x = 0 := fun {x} _ h => LS_zero h
  have good_g : ∀ g < gens.length, S.good (nth gens g []) := by
    intro g hg
    simp only [List.all_eq_true, beq_iff_eq] at hgl
    have hm : nth gens g [] ∈ gens := by unfold nth; rw [List.getD_eq_getElem _ _ hg]; exact List.getElem_mem hg
    exact LS_good_of_len (hgl _ hm)
  have good_k : ∀ g < 4, K.good (nth gK g []) := by
    intro g hg
    simp only [List.all_eq_true, beq_iff_eq] at hgkl
    have hl : gK.length = 4 := rfl
    have hm : nth gK g [] ∈ gK := by
      unfold nth; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    exact hgkl _ hm
  set a : ℕ → ℝ := fun g => S.val (nth gens g []) with ha
  have hg : ∀ g < gens.length, S.good (nth gens g []) ∧ S.val (nth gens g []) = a g := fun g h => ⟨good_g g h, rfl⟩
  have aK : ∀ g < 4, a g = K.val (nth gK g []) := by
    intro g hg4
    show S.val (nth gens g []) = _
    rw [OctOctKZ.gens_eq g hg4, hS, LS_val_append (good_k g hg4), hz0]
    show upEval (nth gK g []) γ + _ = upEval (nth gK g []) γ
    ring
  have hone : S.good oneL := LS_good_of_len hoL
  have hone1 : S.val oneL = 1 := by
    rw [OctOctKZ.oneL_eq, hS, LS_val_append hol, hz0, h1v]; ring
  have ha4 : a 4 = ((1 : ℤ) : ℝ) * √((2 : ℕ) : ℝ) := by
    show S.val (nth gens 4 []) = _
    rw [OctOctKZ.r_eq, hS, LS_val_append hzl, hz0, h1v, hD2v]; push_cast; ring
  have g3 := good_k 3 (by norm_num)
  have w3 : 0 < K.val (nth gK 3 []) := sgn g3 OctOctKZ.W_pos
  have ha3 : 0 < a 3 := by rw [aK 3 (by norm_num)]; exact w3
  have hlK : (0 : ℝ) < lK := by exact_mod_cast OctOctKZ.lK_pos
  have s2ne : (2 * lK : ℤ) ≠ 0 := by have := OctOctKZ.lK_pos; omega
  have hs0g : S.good s0n := LS_good_of_len hsL
  have hs0v : S.val s0n = ((2 * lK : ℤ) : ℝ) * (√2 / 2 * (γ / lK)) := by
    have e : γ / (lK : ℝ) * lK = γ := div_mul_cancel₀ γ hlK.ne'
    rw [OctOctKZ.s0n_eq, hS, LS_val_append hzl, hz0, hxv, hD2v]; push_cast
    linear_combination (-√2) * e
  have hrows : rowsOk S.mul gens tab 1 (tab.length - 1) = true := OctOctKRows.rows
  refine ⟨fun i => a i.val / a 3, ?_, ?_, ?_, ?_⟩
  · intro k
    have hk3 : (k : ℕ) < 3 := k.isLt
    obtain ⟨h1, h2⟩ := OctOctKZ.qbox k hk3
    have gk := good_k k (by omega)
    have v1 := sgn (K.good_add (K.good_smul _ gk) (K.good_smul _ g3)) h1
    have v2 := sgn (K.good_add (K.good_smul _ g3) (K.good_smul _ gk)) h2
    rw [K.val_add (K.good_smul _ gk) (K.good_smul _ g3), K.val_smul, K.val_smul] at v1
    rw [K.val_add (K.good_smul _ g3) (K.good_smul _ gk), K.val_smul, K.val_smul] at v2
    show _ ≤ (XS.D : ℝ) * (a k / a 3) ∧ (XS.D : ℝ) * (a k / a 3) ≤ _
    rw [aK k (by omega), aK 3 (by norm_num), mul_div_assoc']
    constructor
    · rw [le_div_iff₀ w3]; push_cast at v1 ⊢; linarith
    · rw [div_le_iff₀ w3]; push_cast at v2 ⊢; linarith
  · obtain ⟨h1, h2⟩ := OctOctKZ.sbox
    have l1 : (fsmul (-(2 * lK * nth XS.qlo 3 0)) oneK).length = Pf.length - 1 := K.good_smul _ hol
    have l2 : (fsmul XS.D xg).length = Pf.length - 1 := K.good_smul _ hxl
    have l3 : (fsmul (2 * lK * nth XS.qhi 3 0) oneK).length = Pf.length - 1 := K.good_smul _ hol
    have l4 : (fsmul (-XS.D) xg).length = Pf.length - 1 := K.good_smul _ hxl
    have v1 := pos_of_signOk (LS_sgn hb hKb hdl hDpos l1 l2 h1)
    have v2 := pos_of_signOk (LS_sgn hb hKb hdl hDpos l3 l4 h2)
    have e1 : ∀ (c : ℤ) (x : FE), upEval (fsmul c x) γ = c * upEval x γ := fun c x => K.val_smul c x
    rw [e1, e1, h1v, hxv, hD2v] at v1 v2
    have key : (XS.D : ℝ) * (√2 / 2 * (γ / lK)) = (XS.D : ℝ) * γ * √2 / (2 * lK) := by field_simp
    rw [key]
    constructor
    · rw [le_div_iff₀ (by positivity)]; push_cast at v1 ⊢; linarith
    · rw [div_le_iff₀ (by positivity)]; push_cast at v2 ⊢; linarith
  · intro k hk hez
    rw [OctOctKZ.ps_eq]
    have hk2 : k < 2 := by rw [OctOctKZ.ncand] at hk; exact hk
    interval_cases k
    · exact eZeroT_spec hone hone1 hg hl5 OctOctKZ.head hrows (k := 1) one_ne_zero ha4 ha3.ne' hzL
        s2ne hs0g hs0v (wf_of_wfB OctOctKE0.wf.1) (wf_of_wfB OctOctKE0.wf.2) OctOctKE0.ez
    · exact eZeroT_spec hone hone1 hg hl5 OctOctKZ.head hrows (k := 1) one_ne_zero ha4 ha3.ne' hzL
        s2ne hs0g hs0v (wf_of_wfB OctOctKE1.wf.1) (wf_of_wfB OctOctKE1.wf.2) OctOctKE1.ez
  · intro j hj i hi
    have hW : WlS = [[(0, 1), (1, 1)]] := rfl
    have hj0 : j = 0 := by rw [hW] at hj; simpa using hj
    subst hj0
    have hn : nth WlS 0 [] = [(0, 1), (1, 1)] := rfl
    have hw : ∀ x ∈ [((1 : ℤ), F0P Pe (nth candsS 0 cd0), GP Pe (nth candsS 0 cd0)),
        ((1 : ℤ), F0P Pe (nth candsS 1 cd0), GP Pe (nth candsS 1 cd0))],
        PackLean.Formal.PolySemG.WF [2] x.2.1 ∧ PackLean.Formal.PolySemG.WF [2] x.2.2 := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨wf_of_wfB OctOctKE0.wf.1, wf_of_wfB OctOctKE0.wf.2⟩
      · exact ⟨wf_of_wfB OctOctKE1.wf.1, wf_of_wfB OctOctKE1.wf.2⟩
    rw [OctOctKZ.ps_eq, hn]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.cast_one]
    interval_cases i
    · have h := gradZeroT_spec hone hone1 hg hl5 OctOctKZ.head hrows (k := 1) one_ne_zero ha4 ha3.ne' hzL
        s2ne hs0g hs0v 0 hw OctOctKG0.gz
      simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one] using h
    · have h := gradZeroT_spec hone hone1 hg hl5 OctOctKZ.head hrows (k := 1) one_ne_zero ha4 ha3.ne' hzL
        s2ne hs0g hs0v 1 hw OctOctKG1.gz
      simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one] using h
    · have h := gradZeroT_spec hone hone1 hg hl5 OctOctKZ.head hrows (k := 1) one_ne_zero ha4 ha3.ne' hzL
        s2ne hs0g hs0v 2 hw OctOctKG2.gz
      simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one] using h

#assert_std_axioms PackLean.A12.Test.OctOctK.kside

end PackLean.A12.Test.OctOctK
