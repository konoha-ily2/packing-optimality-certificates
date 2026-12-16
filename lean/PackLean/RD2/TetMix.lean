import PackLean.Formal.TetFar
import PackLean.Formal.TetReduction

/-!
# RD2c stage 2 (2026-11-29): the mixed acceptance for the tet far region (D28), point by point

Written by hand (Claude, Opus 5.5); no third-party review. Design: `plan/RD2_leaf_rules.md` §14–15.
The Python checker `pp/global_opt/rd2c_tetmix.py` accepts an R box when a dual bound with the vertices
`v0`, `v_f` replaced by convex mixtures `Σ_v β_σv(s) v` (weights linear in the box coordinates `s`)
is at least `κ`. This file gives the meaning of such an acceptance at one point:

* `wsum_le_pick`: a convex combination `Σ β_t c_t` is at most `c_t` for some listed `t`;
* `low_of_mix` (**the pointwise lemma**): if the mixed dual bound `dualMix` is at least `κ` (with
  `μ ≥ p · b_f` for every face), then `TetReduction.Low` holds, with the vertices picked slot by slot;
  so the mixed `G` gives the same kind of inequality as the present `G` (`TetFar.accept_low`).
  The weights `μ − p · b_f` need not be `≥ 0` for the pick (each slot is linear in its weights); the
  hypothesis `p · b_f ≤ μ` is the one `Low` asks for anyway.
* `dualMix_single`: with one vertex of weight 1 in every slot, `dualMix` is `TetFar.dualB`;
* `dot_mixVec`: the geometric meaning `u · R (Σ β_v v) = Σ β_v u · R v`;
* `slotOk_spec`: the integer checks `Σ_v a_v0 = QA`, `Σ_v a_vk = 0`, `a_v0 ≥ Σ_k |a_vk|` give, at every
  point `|s_k| ≤ 1` of the box, `β_v(s) = (a_v0 + Σ_k a_vk s_k) / QA ≥ 0` and `Σ_v β_v(s) = 1`;
* `mix_step`: one accepted box in the form of `RD2.CaCore` (integer slot checks + the mixed bound at
  every point of the box ⇒ `Low` at every point). The polynomial check that gives the mixed bound
  (`G · N · QA`, quartic in `s`) is not written here.
-/

namespace PackLean.RD2.TetMix

open PackLean.Formal PackLean.Formal.PolyLP
open PackLean.Formal.Polytope (dot)
open PackLean.Formal.TetSep (bT)
open PackLean.Formal.TetReduction (Low)

noncomputable section

/-! ## 1. Convex combinations over a list -/

/-- The weighted sum `Σ_t β_t c(v_t)` of a list of (vertex, weight). -/
def wsum (ws : List (ℕ × ℝ)) (c : ℕ → ℝ) : ℝ := (ws.map fun t => t.2 * c t.1).sum

/-- The sum of the weights. -/
def wtot (ws : List (ℕ × ℝ)) : ℝ := (ws.map Prod.snd).sum

theorem wsum_le_bound {ws : List (ℕ × ℝ)} {c : ℕ → ℝ} {M : ℝ} (hw : ∀ t ∈ ws, 0 ≤ t.2)
    (hc : ∀ t ∈ ws, c t.1 ≤ M) : wsum ws c ≤ wtot ws * M := by
  induction ws with
  | nil => simp [wsum, wtot]
  | cons a l ih =>
    have h1 := ih (fun t ht => hw t (List.mem_cons_of_mem _ ht))
      (fun t ht => hc t (List.mem_cons_of_mem _ ht))
    have h2 : a.2 * c a.1 ≤ a.2 * M :=
      mul_le_mul_of_nonneg_left (hc a List.mem_cons_self) (hw a List.mem_cons_self)
    simp only [wsum, wtot, List.map_cons, List.sum_cons] at h1 ⊢
    nlinarith

theorem exists_argmax {ws : List (ℕ × ℝ)} (hne : ws ≠ []) (c : ℕ → ℝ) :
    ∃ t ∈ ws, ∀ t' ∈ ws, c t'.1 ≤ c t.1 := by
  induction ws with
  | nil => exact absurd rfl hne
  | cons a l ih =>
    by_cases hl : l = []
    · subst hl
      exact ⟨a, List.mem_cons_self, fun t' ht' => by simp at ht'; rw [ht']⟩
    · obtain ⟨t, ht, hmax⟩ := ih hl
      by_cases hca : c t.1 ≤ c a.1
      · refine ⟨a, List.mem_cons_self, fun t' ht' => ?_⟩
        rcases List.mem_cons.1 ht' with rfl | ht'
        · exact le_rfl
        · exact le_trans (hmax t' ht') hca
      · refine ⟨t, List.mem_cons_of_mem _ ht, fun t' ht' => ?_⟩
        rcases List.mem_cons.1 ht' with rfl | ht'
        · exact le_of_lt (lt_of_not_ge hca)
        · exact hmax t' ht'

/-- **A convex combination is at most one of its terms.** -/
theorem wsum_le_pick {ws : List (ℕ × ℝ)} (hw : ∀ t ∈ ws, 0 ≤ t.2) (h1 : wtot ws = 1) (c : ℕ → ℝ) :
    ∃ t ∈ ws, wsum ws c ≤ c t.1 := by
  have hne : ws ≠ [] := by rintro rfl; simp [wtot] at h1
  obtain ⟨t, ht, hmax⟩ := exists_argmax hne c
  refine ⟨t, ht, ?_⟩
  have := wsum_le_bound hw hmax
  rwa [h1, one_mul] at this

theorem wsum_mul_left (ws : List (ℕ × ℝ)) (c : ℕ → ℝ) (a : ℝ) :
    a * wsum ws c = wsum ws (fun v => a * c v) := by
  induction ws with
  | nil => simp [wsum]
  | cons x l ih =>
    simp only [wsum, List.map_cons, List.sum_cons] at ih ⊢
    rw [mul_add, ih]; ring

/-! ## 2. The mixed dual bound and the pointwise lemma -/

/-- **The mixed dual bound** at the direction `p`, the rotation `R` and the weight `μ`: the vertex `v0`
is replaced by the mixture `w0`, the vertex `v_f` of the face `f` by the mixture `wf f`. -/
def dualMix (V : ℕ → E3) (cb : ℝ) (p : E3) (R : M3) (μ : ℝ) (w0 : List (ℕ × ℝ))
    (wf : Fin 4 → List (ℕ × ℝ)) : ℝ :=
  wsum w0 (fun v => dot p (mv R (V v)))
    + 1 / 4 * ∑ f, (μ - dot p (bT f)) * wsum (wf f) (fun v => dot (bT f) (mv R (V v)))
    - cb * μ

/-- A slot: every vertex is listed (`< nv`), the weights are `≥ 0` and sum to `1`. -/
def SlotGood (nv : ℕ) (ws : List (ℕ × ℝ)) : Prop :=
  (∀ t ∈ ws, t.1 < nv ∧ 0 ≤ t.2) ∧ wtot ws = 1

/-- **The pointwise lemma.** If every slot is a convex combination of listed vertices, `μ ≥ p · b_f`
for every face, and the mixed dual bound is at least `κ`, then `Low V nv cb p R κ` holds (first case,
with one vertex per slot). -/
theorem low_of_mix {V : ℕ → E3} {nv : ℕ} {cb : ℝ} {p : E3} {R : M3} {μ κ : ℝ}
    {w0 : List (ℕ × ℝ)} {wf : Fin 4 → List (ℕ × ℝ)} (h0 : SlotGood nv w0) (hf : ∀ f, SlotGood nv (wf f))
    (hμ : ∀ f, dot p (bT f) ≤ μ) (hκ : κ ≤ dualMix V cb p R μ w0 wf) : Low V nv cb p R κ := by
  left
  obtain ⟨t0, ht0, hp0⟩ := wsum_le_pick (fun t ht => (h0.1 t ht).2) h0.2 (fun v => dot p (mv R (V v)))
  have hpick : ∀ f : Fin 4, ∃ t ∈ wf f,
      wsum (wf f) (fun v => (μ - dot p (bT f)) * dot (bT f) (mv R (V v)))
        ≤ (μ - dot p (bT f)) * dot (bT f) (mv R (V t.1)) := fun f =>
    wsum_le_pick (fun t ht => ((hf f).1 t ht).2) (hf f).2 _
  choose tf htf hpf using hpick
  refine ⟨μ, t0.1, (h0.1 t0 ht0).1, fun f => (tf f).1, fun f => ((hf f).1 (tf f) (htf f)).1, hμ, ?_⟩
  refine le_trans hκ ?_
  unfold dualMix
  have hs : ∑ f, (μ - dot p (bT f)) * wsum (wf f) (fun v => dot (bT f) (mv R (V v)))
      ≤ ∑ f, (μ - dot p (bT f)) * dot (bT f) (mv R (V (tf f).1)) := by
    apply Finset.sum_le_sum
    intro f _
    rw [wsum_mul_left]
    exact hpf f
  linarith

/-- With one vertex of weight `1` in every slot, `dualMix` is the present dual bound
(`TetFar.dualB`, `μ = p · b₂`). -/
theorem dualMix_single (P : PackLean.D28.Prob) (p : E3) (R : M3) (v0 : ℕ) (lf : Fin 4 → ℕ) :
    dualMix (TetFar.VV P) (TetFar.c0r P) p R (dot p (bT 2)) [(v0, 1)] (fun f => [(lf f, 1)])
      = TetFar.dualB P p R v0 lf := by
  simp [dualMix, TetFar.dualB, wsum]

/-! ## 3. The geometric meaning: `u · R (Σ β_v v)` -/

/-- The mixed vertex `Σ_t β_t V(v_t)`. -/
def mixVec (V : ℕ → E3) (ws : List (ℕ × ℝ)) : E3 := (ws.map fun t => t.2 • V t.1).sum

theorem dot_mixVec (V : ℕ → E3) (ws : List (ℕ × ℝ)) (u : E3) (R : M3) :
    dot u (mv R (mixVec V ws)) = wsum ws (fun v => dot u (mv R (V v))) := by
  induction ws with
  | nil =>
    simp [mixVec, wsum, dot, mv_apply]
  | cons a l ih =>
    simp only [mixVec, wsum, List.map_cons, List.sum_cons] at ih ⊢
    rw [← ih]
    simp only [dot, mv_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring

/-- `dualMix` in the vector form: the vertices `v0`, `v_f` of `dualB` replaced by `R (Σ β_v v)`. -/
theorem dualMix_vec (V : ℕ → E3) (cb : ℝ) (p : E3) (R : M3) (μ : ℝ) (w0 : List (ℕ × ℝ))
    (wf : Fin 4 → List (ℕ × ℝ)) :
    dualMix V cb p R μ w0 wf = dot p (mv R (mixVec V w0))
      + 1 / 4 * ∑ f, (μ - dot p (bT f)) * dot (bT f) (mv R (mixVec V (wf f))) - cb * μ := by
  simp only [dualMix, dot_mixVec]

/-! ## 4. The integer slot checks give convex weights on the box -/

/-- The linear form `a₀ + Σ_{k<m} a_{k+1} s_k`. -/
def lin (m : ℕ) (a : List ℤ) (s : ℕ → ℝ) : ℝ :=
  ((a.getD 0 0 : ℤ) : ℝ) + ∑ k ∈ Finset.range m, ((a.getD (k + 1) 0 : ℤ) : ℝ) * s k

/-- The weights of a slot at the box point `s`: `β_v(s) = lin(a_v, s) / QA`. -/
def slotW (m qa : ℕ) (as : List (ℕ × List ℤ)) (s : ℕ → ℝ) : List (ℕ × ℝ) :=
  as.map fun t => (t.1, lin m t.2 s / qa)

/-- The integer checks of a slot (as in `rd2c_tetmix.py`): vertices `< nv`, `Σ_v a_v0 = QA`,
`Σ_v a_vk = 0` (`1 ≤ k ≤ m`), `a_v0 ≥ Σ_k |a_vk|`. -/
def slotOk (m qa nv : ℕ) (as : List (ℕ × List ℤ)) : Bool :=
  as.all (fun t => decide (t.1 < nv)) &&
  decide ((as.map fun t => t.2.getD 0 0).sum = (qa : ℤ)) &&
  (List.range m).all (fun k => decide ((as.map fun t => t.2.getD (k + 1) 0).sum = 0)) &&
  as.all (fun t => decide (∑ k ∈ Finset.range m, |t.2.getD (k + 1) 0| ≤ t.2.getD 0 0))

theorem lin_nonneg {m : ℕ} {a : List ℤ} {s : ℕ → ℝ} (hs : ∀ k < m, |s k| ≤ 1)
    (h : ∑ k ∈ Finset.range m, |a.getD (k + 1) 0| ≤ a.getD 0 0) : 0 ≤ lin m a s := by
  unfold lin
  have hk : ∀ k ∈ Finset.range m,
      -((|a.getD (k + 1) 0| : ℤ) : ℝ) ≤ ((a.getD (k + 1) 0 : ℤ) : ℝ) * s k := by
    intro k hk
    have hsk := hs k (Finset.mem_range.1 hk)
    have e1 : |((a.getD (k + 1) 0 : ℤ) : ℝ) * s k| ≤ ((|a.getD (k + 1) 0| : ℤ) : ℝ) := by
      rw [abs_mul, Int.cast_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) hsk
    linarith [neg_abs_le (((a.getD (k + 1) 0 : ℤ) : ℝ) * s k)]
  have hsum := Finset.sum_le_sum hk
  rw [Finset.sum_neg_distrib] at hsum
  have hc : (∑ k ∈ Finset.range m, ((|a.getD (k + 1) 0| : ℤ) : ℝ)) ≤ ((a.getD 0 0 : ℤ) : ℝ) := by
    rw [← Int.cast_sum]; exact Int.cast_le.2 h
  linarith

theorem list_sum_finset_sum {α : Type*} (l : List α) (m : ℕ) (g : α → ℕ → ℝ) :
    (l.map fun t => ∑ k ∈ Finset.range m, g t k).sum
      = ∑ k ∈ Finset.range m, (l.map fun t => g t k).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Finset.sum_add_distrib]

theorem sum_lin (m : ℕ) (as : List (ℕ × List ℤ)) (s : ℕ → ℝ) :
    (as.map fun t => lin m t.2 s).sum
      = (((as.map fun t => t.2.getD 0 0).sum : ℤ) : ℝ)
        + ∑ k ∈ Finset.range m, (((as.map fun t => t.2.getD (k + 1) 0).sum : ℤ) : ℝ) * s k := by
  unfold lin
  rw [List.sum_map_add, list_sum_finset_sum]
  push_cast
  congr 1
  · simp [List.map_map, Function.comp_def]
  · apply Finset.sum_congr rfl; intro k _
    rw [List.sum_map_mul_right]
    simp [List.map_map, Function.comp_def]

/-- **The integer checks give convex weights** at every point `|s_k| ≤ 1` of the box. -/
theorem slotOk_spec {m qa nv : ℕ} {as : List (ℕ × List ℤ)} (hq : 0 < qa) (h : slotOk m qa nv as = true)
    {s : ℕ → ℝ} (hs : ∀ k < m, |s k| ≤ 1) : SlotGood nv (slotW m qa as s) := by
  simp only [slotOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  obtain ⟨⟨⟨hv, h0⟩, hk⟩, hn⟩ := h
  have hqa : (0 : ℝ) < qa := by exact_mod_cast hq
  refine ⟨fun t ht => ?_, ?_⟩
  · simp only [slotW, List.mem_map] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    exact ⟨hv u hu, div_nonneg (lin_nonneg hs (hn u hu)) hqa.le⟩
  · simp only [wtot, slotW, List.map_map, Function.comp_def]
    simp only [div_eq_mul_inv]
    rw [List.sum_map_mul_right, sum_lin, h0]
    have : ∀ k ∈ Finset.range m,
        (((as.map fun t => t.2.getD (k + 1) 0).sum : ℤ) : ℝ) * s k = 0 := by
      intro k hkm
      rw [hk k (Finset.mem_range.1 hkm)]; simp
    rw [Finset.sum_eq_zero this, add_zero]
    push_cast
    exact mul_inv_cancel₀ hqa.ne'

/-! ## 5. One accepted box (the form of a step of `RD2.CaCore`) -/

/-- **One mixed acceptance.** The four slot lists of integer coefficients (`a0s` for `v0`, `afs f` for
the face `f`) pass `slotOk`; at every point `s` of the box (`|s_k| ≤ 1`, `k < m`; the direction
`p(s)`, the rotation `R(s)` and the weight `μ(s)` are given as functions of `s`) we have
`μ(s) ≥ p(s) · b_f` and the mixed dual bound with the weights `β(s)` is at least `κ(s)` (this is
what the polynomial check of `rd2c_tetmix.py` asserts). Then `Low` holds at every point of the box. -/
theorem mix_step {V : ℕ → E3} {nv m qa : ℕ} {cb : ℝ} (hq : 0 < qa) {a0s : List (ℕ × List ℤ)}
    {afs : Fin 4 → List (ℕ × List ℤ)} (h0 : slotOk m qa nv a0s = true)
    (hf : ∀ f, slotOk m qa nv (afs f) = true) {p : (ℕ → ℝ) → E3} {R : (ℕ → ℝ) → M3}
    {μ κ : (ℕ → ℝ) → ℝ}
    (hμ : ∀ s, (∀ k < m, |s k| ≤ 1) → ∀ f, dot (p s) (bT f) ≤ μ s)
    (hG : ∀ s, (∀ k < m, |s k| ≤ 1) →
      κ s ≤ dualMix V cb (p s) (R s) (μ s) (slotW m qa a0s s) (fun f => slotW m qa (afs f) s))
    {s : ℕ → ℝ} (hs : ∀ k < m, |s k| ≤ 1) : Low V nv cb (p s) (R s) (κ s) :=
  low_of_mix (slotOk_spec hq h0 hs) (fun f => slotOk_spec hq (hf f) hs) (hμ s hs) (hG s hs)

end

end PackLean.RD2.TetMix

/-! The axioms (expected: `propext`, `Classical.choice`, `Quot.sound`). -/
#print axioms PackLean.RD2.TetMix.low_of_mix
#print axioms PackLean.RD2.TetMix.slotOk_spec
#print axioms PackLean.RD2.TetMix.mix_step
#print axioms PackLean.RD2.TetMix.dualMix_single
#print axioms PackLean.RD2.TetMix.dualMix_vec
