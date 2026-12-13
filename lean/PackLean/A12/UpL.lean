import PackLean.A12.UpK
import PackLean.A12.LExt

/-!
# A14: a feasible point of the LP over a coefficient meaning with `r = k √p` — `UpK` for any `p`, and the sign of `L`

Written by hand (Claude, Opus 5.5).  Reviewed only by other Claude sessions (Opus 5.5 twice, Fable on
`rowK_val`, `faceK_val` and their use; `plan/A14pr_review.md`); no review by a person.
`A12.UpK` is stated for `ps = [5]` and the bracket sign
of `K`.  Here the same rows for `ps = [p]` (`r` an element with value `k·√p`), with the test `≤ 0` a parameter
(`le0 : FE → Bool`), and the test of `L = K[√D]` (`lle0`: both halves zero, or `qsgn = −1`; **`lle0_spec`**).

* `rowK p k …` and **`rowK_val`**: value `2k²·dn·dv·dt·sc·N · (NC·(R V) + NC·t − S₀)`.
* **`faceK_val`** (the element is `UpK.faceK`): value `k·dn0·dt·N²·d0den · ((R n0)·t + D0)`.
-/

namespace PackLean.A12.UpL

open PackLean.D28 (FE fadd fsmul nth vecGet)
open PackLean.A9q.PolySemT (CSem)
open PackLean.A9q.Tower (SignOk)
open PackLean.Formal PackLean.Formal.FieldSem PackLean.Formal.PolyLP PackLean.Formal.FarAccept
open PackLean.Formal.Polytope (dot)
open PackLean.A12.UpK (pr embT sum3 rowB rnK ftF faceK sum3_val)

/-! ## The Bool side -/

/-- `(a₀ + a₁√p)(b₀ + b₁√p)`. -/
def qpm (p : ℕ) (a b : FE) : ℤ × ℤ :=
  (a.getD 0 0 * b.getD 0 0 + (p : ℤ) * (a.getD 1 0 * b.getD 1 0), a.getD 0 0 * b.getD 1 0 + a.getD 1 0 * b.getD 0 0)

def rowA (p : ℕ) (k : ℤ) (nb : ℕ) (rq rrq : List FE) (n v : List FE) : FE :=
  sum3 fun i => sum3 fun m =>
    embT k (qpm p (vecGet n i nb) (vecGet v m nb)) (nth rq (3 * i + m) []) (nth rrq (3 * i + m) [])

def rowK (p : ℕ) (k dt sc : ℤ) (dv dn : ℕ) (nb : ℕ) (rq rrq T rT : List FE) (NS : FE) (n v : List FE) : FE :=
  fadd (fadd (fsmul (2 * k * dt * sc) (rowA p k nb rq rrq n v)) (fsmul (2 * k * dv * sc) (rowB k nb T rT n)))
    (fsmul (-(dn * dv * dt * k)) NS)

/-- Every row `(j, l)` with `j ∈ [j0, j0 + c)`, `l < nv` passes `le0`. -/
def rowsLe (le0 : FE → Bool) (p : ℕ) (k dt sc : ℤ) (dv dn : ℕ) (nb : ℕ) (rq rrq T rT : List FE) (NS : FE)
    (normals verts : List (List FE)) (j0 c : ℕ) : Bool :=
  (List.range' j0 c).all fun j => (List.range verts.length).all fun l =>
    le0 (rowK p k dt sc dv dn nb rq rrq T rT NS (nth normals j []) (nth verts l []))

theorem rowsLe_add {le0 p k dt sc dv dn nb rq rrq T rT NS normals verts} (j0 c1 c2 : ℕ)
    (h1 : rowsLe le0 p k dt sc dv dn nb rq rrq T rT NS normals verts j0 c1 = true)
    (h2 : rowsLe le0 p k dt sc dv dn nb rq rrq T rT NS normals verts (j0 + c1) c2 = true) :
    rowsLe le0 p k dt sc dv dn nb rq rrq T rT NS normals verts j0 (c1 + c2) = true := by
  unfold rowsLe at *
  rw [List.range'_append_1 |>.symm, List.all_append, h1, h2]
  rfl

theorem rowsLe_get {le0 p k dt sc dv dn nb rq rrq T rT NS normals verts} {c : ℕ}
    (h : rowsLe le0 p k dt sc dv dn nb rq rrq T rT NS normals verts 0 c = true) {j l : ℕ} (hj : j < c)
    (hl : l < verts.length) :
    le0 (rowK p k dt sc dv dn nb rq rrq T rT NS (nth normals j []) (nth verts l [])) = true := by
  unfold rowsLe at h
  simp only [List.all_eq_true, List.mem_range'_1, List.mem_range] at h
  exact h j ⟨Nat.zero_le _, by omega⟩ l hl

/-- `≤ 0` in `L = K[√D]`: both halves are zero, or the sign is known to be `−1`. -/
def lle0 (f : UP) (sqb : List (ℤ × ℤ)) (D a : FE) : Bool :=
  lzero f a || (qsgn (kMul f) (ksgn sqb) D (a.take (f.length - 1)) (a.drop (f.length - 1)) == some (-1))

theorem lle0_spec {f : UP} {γ : ℝ} {hf : upEval f γ = 0} {hm : monicOk f = true} {D : FE}
    {hDl : D.length = f.length - 1} {hD : 0 ≤ upEval D γ}
    {sqb : List (ℤ × ℤ)} {Kb : ℝ} (hb : (KS f γ hf hm).Brk sqb Kb) (hKb : 0 < Kb) (hDpos : 0 < upEval D γ)
    {a : FE} (ha : (LS f γ hf hm D hDl hD).good a) (h : lle0 f sqb D a = true) :
    (LS f γ hf hm D hDl hD).val a ≤ 0 := by
  unfold lle0 at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact (LS_zero h).le
  · obtain ⟨_, g1, g2, _⟩ := ha
    have hs := LS_sgn hb hKb hDl hDpos g1 g2 (beq_iff_eq.1 h)
    rw [LS_val]
    rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1⟩
    · norm_num at h1
    · norm_num at h1
    · have e : upEval (List.take (f.length - 1) a) γ + √(upEval D γ) * upEval (List.drop (f.length - 1) a) γ =
          upEval (qfst (f.length - 1) a) γ + upEval (qsnd (f.length - 1) a) γ * √(upEval D γ) := by
        simp only [qfst, qsnd]; ring
      rw [e]; exact h1.le

/-! ## Values -/

variable {S : CSem}

theorem fvalp {p : ℕ} {e : FE} (he : e.length = 2) :
    fval [p] e = (e.getD 0 0 : ℝ) + √(p : ℝ) * (e.getD 1 0 : ℝ) := by
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 he
  simp [FieldSem.fval_cons, FieldSem.fval_nil]

theorem qpm_val {p : ℕ} {a b : FE} (ha : a.length = 2) (hb : b.length = 2) :
    ((qpm p a b).1 : ℝ) + √(p : ℝ) * ((qpm p a b).2 : ℝ) = fval [p] a * fval [p] b := by
  rw [fvalp ha, fvalp hb]
  have h5 : √(p : ℝ) ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg p)
  simp only [qpm]
  push_cast
  linear_combination (-(a.getD 1 0 : ℝ) * (b.getD 1 0 : ℝ)) * h5

theorem pr_val {p : ℕ} {a : FE} (ha : a.length = 2) :
    ((pr a).1 : ℝ) + √(p : ℝ) * ((pr a).2 : ℝ) = fval [p] a := by
  rw [fvalp ha]; rfl

theorem embT_val {p : ℕ} {k : ℤ} {c : ℤ × ℤ} {x rx : FE} (hx : S.good x) (hrx : S.good rx)
    (hr : S.val rx = k * √(p : ℝ) * S.val x) {z : ℝ} (hc : (c.1 : ℝ) + √(p : ℝ) * c.2 = z) :
    S.good (embT k c x rx) ∧ S.val (embT k c x rx) = k * z * S.val x := by
  refine ⟨S.good_add (S.good_smul _ hx) (S.good_smul _ hrx), ?_⟩
  rw [embT, S.val_add (S.good_smul _ hx) (S.good_smul _ hrx), S.val_smul, S.val_smul, hr, ← hc]
  push_cast; ring

theorem len_vecGet {p : ℕ} {v : List FE} (hv : LenV [p] v) {i : ℕ} (hi : i < 3) (nb : ℕ) :
    (vecGet v i nb).length = 2 := by
  have hi' : i < v.length := by rw [hv.1]; exact hi
  have : vecGet v i nb = v[i] := by unfold vecGet; rw [List.getD_eq_getElem _ _ hi']
  rw [this]
  exact hv.2 _ (List.getElem_mem hi')

/-- The hypotheses on the data `rq`, `rrq = r·rq`, `T`, `rT = r·T` (with `r = k √p`). -/
structure RHyp (S : CSem) (p : ℕ) (k : ℤ) (rq rrq T rT : List FE) : Prop where
  grq : ∀ e < 9, S.good (nth rq e [])
  grrq : ∀ e < 9, S.good (nth rrq e [])
  vrrq : ∀ e < 9, S.val (nth rrq e []) = k * √(p : ℝ) * S.val (nth rq e [])
  gT : ∀ i < 3, S.good (nth T i [])
  grT : ∀ i < 3, S.good (nth rT i [])
  vrT : ∀ i < 3, S.val (nth rT i []) = k * √(p : ℝ) * S.val (nth T i [])

theorem rowA_val {p : ℕ} {k : ℤ} {nb : ℕ} {rq rrq T rT : List FE} (H : RHyp S p k rq rrq T rT) {n v : List FE}
    (hn : LenV [p] n) (hv : LenV [p] v) :
    S.good (rowA p k nb rq rrq n v) ∧ S.val (rowA p k nb rq rrq n v) =
      ∑ i : Fin 3, ∑ m : Fin 3, k * (fval [p] (vecGet n i nb) * fval [p] (vecGet v m nb)) *
        S.val (nth rq (3 * i.val + m.val) []) := by
  apply sum3_val
  intro i
  apply sum3_val
  intro m
  have he : 3 * i.val + m.val < 9 := by omega
  exact embT_val (H.grq _ he) (H.grrq _ he) (H.vrrq _ he)
    (qpm_val (len_vecGet hn i.isLt nb) (len_vecGet hv m.isLt nb))

theorem rowB_val {p : ℕ} {k : ℤ} {nb : ℕ} {rq rrq T rT : List FE} (H : RHyp S p k rq rrq T rT) {n : List FE}
    (hn : LenV [p] n) :
    S.good (rowB k nb T rT n) ∧ S.val (rowB k nb T rT n) =
      ∑ i : Fin 3, k * fval [p] (vecGet n i nb) * S.val (nth T i.val []) := by
  apply sum3_val
  intro i
  exact embT_val (H.gT _ i.isLt) (H.grT _ i.isLt) (H.vrT _ i.isLt) (pr_val (len_vecGet hn i.isLt nb))

theorem rnK_val {p : ℕ} {k : ℤ} {nb : ℕ} {rq rrq T rT : List FE} (H : RHyp S p k rq rrq T rT) {n0 : List FE}
    (hn : LenV [p] n0) (i : Fin 3) :
    S.good (rnK k nb rq rrq n0 i) ∧ S.val (rnK k nb rq rrq n0 i) =
      ∑ m : Fin 3, k * fval [p] (vecGet n0 m nb) * S.val (nth rq (3 * i.val + m.val) []) := by
  apply sum3_val
  intro m
  have he : 3 * i.val + m.val < 9 := by omega
  exact embT_val (H.grq _ he) (H.grrq _ he) (H.vrrq _ he) (pr_val (len_vecGet hn m.isLt nb))

/-- **The value of a row.**  With `rq_im = N R_im`, `T_i = dt N t_i`, `NS = N · 2k·sc·S₀` (`sc` an integer scale of `S₀`). -/
theorem rowK_val {p : ℕ} {k dt sc : ℤ} {dv dn : ℕ} {nb : ℕ} {rq rrq T rT : List FE} {NS : FE}
    (H : RHyp S p k rq rrq T rT)
    (gNS : S.good NS) {N S₀ : ℝ} {R : M3} {t : E3}
    (hQ : ∀ i m : Fin 3, S.val (nth rq (3 * i.val + m.val) []) = N * R i m)
    (hT : ∀ i : Fin 3, S.val (nth T i.val []) = dt * N * t i)
    (hNS : S.val NS = N * (2 * k * sc * S₀)) (hdn : (dn : ℝ) ≠ 0) (hdv : (dv : ℝ) ≠ 0)
    {n v : List FE} (hn : LenV [p] n) (hv : LenV [p] v) :
    S.good (rowK p k dt sc dv dn nb rq rrq T rT NS n v) ∧
      S.val (rowK p k dt sc dv dn nb rq rrq T rT NS n v) = 2 * k ^ 2 * dn * dv * dt * sc * N *
        (dot (vec [p] nb dn n) (mv R (vec [p] nb dv v)) + dot (vec [p] nb dn n) t - S₀) := by
  obtain ⟨gA, vA⟩ := rowA_val (nb := nb) H hn hv
  obtain ⟨gB, vB⟩ := rowB_val (nb := nb) H hn
  have g1 := S.good_add (S.good_smul (2 * k * dt * sc) gA) (S.good_smul (2 * k * dv * sc) gB)
  refine ⟨S.good_add g1 (S.good_smul _ gNS), ?_⟩
  rw [rowK, S.val_add g1 (S.good_smul _ gNS), S.val_add (S.good_smul _ gA) (S.good_smul _ gB),
    S.val_smul, S.val_smul, S.val_smul, vA, vB, hNS]
  simp only [hQ, hT, dot, mv_apply, vec_apply, ent, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
    Fin.val_two]
  push_cast
  field_simp
  ring

/-- **The value of the face row.**  `FT = Σ_i RnK_i T_i`, `NN = N²`, `rNN = r N²`. -/
theorem faceK_val {p : ℕ} {k dt : ℤ} {dn0 d0den : ℕ} {nb : ℕ} {rq rrq T rT : List FE}
    (H : RHyp S p k rq rrq T rT)
    {d0 : FE} {FT NN rNN : FE} {n0v : List FE} (hn0 : LenV [p] n0v) (hd0 : d0.length = 2)
    (hFT : FT = ftF S.mul k nb rq rrq n0v T) (gNN : S.good NN) (grNN : S.good rNN)
    {N : ℝ} {R : M3} {t : E3}
    (hQ : ∀ i m : Fin 3, S.val (nth rq (3 * i.val + m.val) []) = N * R i m)
    (hT : ∀ i : Fin 3, S.val (nth T i.val []) = dt * N * t i)
    (hNN : S.val NN = N ^ 2) (hrNN : S.val rNN = k * √(p : ℝ) * N ^ 2) (hdn0 : (dn0 : ℝ) ≠ 0)
    (hd : (d0den : ℝ) ≠ 0) :
    S.good (faceK k dt dn0 d0den d0 FT NN rNN) ∧
      S.val (faceK k dt dn0 d0den d0 FT NN rNN) = k * dn0 * dt * N ^ 2 * d0den *
        (dot (mv R (vec [p] nb dn0 n0v)) t + fval [p] d0 / d0den) := by
  have hft : S.good FT ∧ S.val FT = ∑ i : Fin 3,
      (∑ m : Fin 3, k * fval [p] (vecGet n0v m nb) * S.val (nth rq (3 * i.val + m.val) [])) *
        S.val (nth T i.val []) := by
    rw [hFT]
    apply sum3_val
    intro i
    obtain ⟨g, v⟩ := rnK_val (nb := nb) H hn0 i
    exact ⟨S.good_mul g (H.gT _ i.isLt), by rw [S.val_mul g (H.gT _ i.isLt), v]⟩
  obtain ⟨ge, ve⟩ := embT_val (p := p) (k := k) (c := pr d0) gNN grNN (by rw [hrNN, hNN]) (pr_val hd0)
  refine ⟨S.good_add (S.good_smul _ hft.1) (S.good_smul _ ge), ?_⟩
  rw [faceK, S.val_add (S.good_smul _ hft.1) (S.good_smul _ ge), S.val_smul, S.val_smul, hft.2, ve, hNN]
  simp only [hQ, hT, dot, mv_apply, vec_apply, ent, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
    Fin.val_two]
  push_cast
  field_simp

#assert_std_axioms PackLean.A12.UpL.lle0_spec PackLean.A12.UpL.rowK_val PackLean.A12.UpL.faceK_val

end PackLean.A12.UpL
