import PackLean.A12.Brk
import PackLean.Formal.FarAccept
import PackLean.Formal.PolytopeSolids

/-!
# A13 stage 2 (F9): a feasible point of the LP over `K = ℤ[γ]/(f)` — the rows as elements of `K`

Written by hand (Claude, Opus 5.5).  The rotation is `R = qrot w x y z = rqList(w, x, y, z)/N` (`N = w² + x² + y² + z²`)
for elements `w, x, y, z` of `K`, the shift is `t = T/(dt·N)` for three elements `T` of `K`, and `r ∈ K` has the value
`k5·√5`.  The data of the piece and the container are in `ℚ(√5)` (`ps = [5]`, entries `[a, b] = a + b√5`).

* `rowK`: `2k5·dt·Σ_{i,m} (k5·w₀·rq_im + w₁·rrq_im) + 2k5·dv·Σ_i (k5·n₀·T_i + n₁·rT_i) − dn·dv·dt·k5·NS`
  (`w = n_i v_m`, `rrq = r·rq`, `rT = r·T`, `NS = N·s0`); **`rowK_val`**: its value is
  `2k5²·dn·dv·dt·N · (NC·(R V) + NC·t − S₀)`.
* `faceK`: `d0den·FT + dn0·dt·(k5·a·NN + b·rNN)` (`FT = Σ_i RnK_i·T_i`); **`faceK_val`**: its value is
  `k5·dn0·dt·N²·d0den · ((R n0)·t + D0)`.
* `kle0`: zero, or a negative upper end of the bracket; **`kle0_spec`**: then the value is `≤ 0`.
* `qrot`, **`qrot_SO`**: the rotation of a nonzero quaternion (as `TetintCase.qrot`).
-/

namespace PackLean.A12.UpK

open PackLean.D28 (FE fadd fsmul nth vecGet loHi fzero)
open PackLean.A9q.PolySemT (CSem)
open PackLean.Formal PackLean.Formal.FieldSem PackLean.Formal.PolyLP PackLean.Formal.FarAccept
open PackLean.Formal.Polytope (dot fval_five)

/-! ## The Bool side -/

/-- `(a₀ + a₁√5)(b₀ + b₁√5)`. -/
def q5m (a b : FE) : ℤ × ℤ :=
  (a.getD 0 0 * b.getD 0 0 + 5 * (a.getD 1 0 * b.getD 1 0), a.getD 0 0 * b.getD 1 0 + a.getD 1 0 * b.getD 0 0)

def pr (a : FE) : ℤ × ℤ := (a.getD 0 0, a.getD 1 0)

/-- `(c₀ + c₁√5)·x` scaled by `k5`, from `x` and `r x`. -/
def embT (k5 : ℤ) (c : ℤ × ℤ) (x rx : FE) : FE := fadd (fsmul (k5 * c.1) x) (fsmul c.2 rx)

def sum3 (f : ℕ → FE) : FE := fadd (f 0) (fadd (f 1) (f 2))

def fsub' (a b : FE) : FE := fadd a (fsmul (-1) b)

/-- The entries of `rqList w x y z` in `K`. -/
def rqF (mul : FE → FE → FE) (w x y z : FE) : List FE :=
  [fsub' (fsub' (fadd (mul w w) (mul x x)) (mul y y)) (mul z z), fsmul 2 (fsub' (mul x y) (mul w z)),
   fsmul 2 (fadd (mul x z) (mul w y)),
   fsmul 2 (fadd (mul x y) (mul w z)), fsub' (fsub' (fadd (mul w w) (mul y y)) (mul x x)) (mul z z),
   fsmul 2 (fsub' (mul y z) (mul w x)),
   fsmul 2 (fsub' (mul x z) (mul w y)), fsmul 2 (fadd (mul y z) (mul w x)),
   fsub' (fsub' (fadd (mul w w) (mul z z)) (mul x x)) (mul y y)]

/-- `w² + x² + y² + z²` in `K`. -/
def nF (mul : FE → FE → FE) (w x y z : FE) : FE := fadd (mul w w) (fadd (mul x x) (fadd (mul y y) (mul z z)))

def rowA (k5 : ℤ) (nb : ℕ) (rq rrq : List FE) (n v : List FE) : FE :=
  sum3 fun i => sum3 fun m =>
    embT k5 (q5m (vecGet n i nb) (vecGet v m nb)) (nth rq (3 * i + m) []) (nth rrq (3 * i + m) [])

def rowB (k5 : ℤ) (nb : ℕ) (T rT : List FE) (n : List FE) : FE :=
  sum3 fun i => embT k5 (pr (vecGet n i nb)) (nth T i []) (nth rT i [])

def rowK (k5 dt : ℤ) (dv dn : ℕ) (nb : ℕ) (rq rrq T rT : List FE) (NS : FE) (n v : List FE) : FE :=
  fadd (fadd (fsmul (2 * k5 * dt) (rowA k5 nb rq rrq n v)) (fsmul (2 * k5 * dv) (rowB k5 nb T rT n)))
    (fsmul (-(dn * dv * dt * k5)) NS)

def rnK (k5 : ℤ) (nb : ℕ) (rq rrq : List FE) (n0 : List FE) (i : ℕ) : FE :=
  sum3 fun m => embT k5 (pr (vecGet n0 m nb)) (nth rq (3 * i + m) []) (nth rrq (3 * i + m) [])

def ftF (mul : FE → FE → FE) (k5 : ℤ) (nb : ℕ) (rq rrq : List FE) (n0 : List FE) (T : List FE) : FE :=
  sum3 fun i => mul (rnK k5 nb rq rrq n0 i) (nth T i [])

def faceK (k5 dt : ℤ) (dn0 d0den : ℕ) (d0 : FE) (FT NN rNN : FE) : FE :=
  fadd (fsmul d0den FT) (fsmul (dn0 * dt) (embT k5 (pr d0) NN rNN))

/-- Zero, or known to be negative. -/
def kle0 (sqb : List (ℤ × ℤ)) (a : FE) : Bool := upIsZero a || decide ((loHi sqb a).2 < 0)

/-- Every row `(j, l)` with `j ∈ [j0, j0 + c)`, `l < nv` is `≤ 0`. -/
def rowsLe (sqb : List (ℤ × ℤ)) (k5 dt : ℤ) (dv dn : ℕ) (nb : ℕ) (rq rrq T rT : List FE) (NS : FE)
    (normals verts : List (List FE)) (j0 c : ℕ) : Bool :=
  (List.range' j0 c).all fun j => (List.range verts.length).all fun l =>
    kle0 sqb (rowK k5 dt dv dn nb rq rrq T rT NS (nth normals j []) (nth verts l []))

theorem rowsLe_add {sqb k5 dt dv dn nb rq rrq T rT NS normals verts} (j0 c1 c2 : ℕ)
    (h1 : rowsLe sqb k5 dt dv dn nb rq rrq T rT NS normals verts j0 c1 = true)
    (h2 : rowsLe sqb k5 dt dv dn nb rq rrq T rT NS normals verts (j0 + c1) c2 = true) :
    rowsLe sqb k5 dt dv dn nb rq rrq T rT NS normals verts j0 (c1 + c2) = true := by
  unfold rowsLe at *
  rw [List.range'_append_1 |>.symm, List.all_append, h1, h2]
  rfl

theorem rowsLe_get {sqb k5 dt dv dn nb rq rrq T rT NS normals verts} {c : ℕ}
    (h : rowsLe sqb k5 dt dv dn nb rq rrq T rT NS normals verts 0 c = true) {j l : ℕ} (hj : j < c)
    (hl : l < verts.length) :
    kle0 sqb (rowK k5 dt dv dn nb rq rrq T rT NS (nth normals j []) (nth verts l [])) = true := by
  unfold rowsLe at h
  simp only [List.all_eq_true, List.mem_range'_1, List.mem_range] at h
  exact h j ⟨Nat.zero_le _, by omega⟩ l hl

/-! ## Values -/

variable {S : CSem}

theorem kle0_spec {sqb : List (ℤ × ℤ)} {K : ℝ} (hb : S.Brk sqb K) (hK : 0 < K)
    (hz : ∀ a, upIsZero a = true → S.val a = 0) {a : FE} (ha : S.good a) (h : kle0 sqb a = true) :
    S.val a ≤ 0 := by
  unfold kle0 at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact (hz a h).le
  · exact (neg_of_brk hb hK ha (of_decide_eq_true h)).le

theorem fval5 {e : FE} (he : e.length = 2) : fval [5] e = (e.getD 0 0 : ℝ) + √5 * (e.getD 1 0 : ℝ) := by
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 he
  simp [fval_five]

theorem q5m_val {a b : FE} (ha : a.length = 2) (hb : b.length = 2) :
    ((q5m a b).1 : ℝ) + √5 * ((q5m a b).2 : ℝ) = fval [5] a * fval [5] b := by
  rw [fval5 ha, fval5 hb]
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  simp only [q5m]
  push_cast
  linear_combination (-(a.getD 1 0 : ℝ) * (b.getD 1 0 : ℝ)) * h5

theorem pr_val {a : FE} (ha : a.length = 2) : ((pr a).1 : ℝ) + √5 * ((pr a).2 : ℝ) = fval [5] a := by
  rw [fval5 ha]; rfl

theorem embT_val {k5 : ℤ} {c : ℤ × ℤ} {x rx : FE} (hx : S.good x) (hrx : S.good rx)
    (hr : S.val rx = k5 * √5 * S.val x) {z : ℝ} (hc : (c.1 : ℝ) + √5 * c.2 = z) :
    S.good (embT k5 c x rx) ∧ S.val (embT k5 c x rx) = k5 * z * S.val x := by
  refine ⟨S.good_add (S.good_smul _ hx) (S.good_smul _ hrx), ?_⟩
  rw [embT, S.val_add (S.good_smul _ hx) (S.good_smul _ hrx), S.val_smul, S.val_smul, hr, ← hc]
  push_cast; ring

theorem sum3_val {f : ℕ → FE} {g : Fin 3 → ℝ} (h : ∀ i : Fin 3, S.good (f i) ∧ S.val (f i) = g i) :
    S.good (sum3 f) ∧ S.val (sum3 f) = ∑ i, g i := by
  obtain ⟨g0, v0⟩ := h 0
  obtain ⟨g1, v1⟩ := h 1
  obtain ⟨g2, v2⟩ := h 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at g0 v0 g1 v1 g2 v2
  refine ⟨S.good_add g0 (S.good_add g1 g2), ?_⟩
  rw [sum3, S.val_add g0 (S.good_add g1 g2), S.val_add g1 g2, v0, v1, v2, Fin.sum_univ_three]
  ring

theorem fsub'_val {a b : FE} (ha : S.good a) (hb : S.good b) :
    S.good (fsub' a b) ∧ S.val (fsub' a b) = S.val a - S.val b := by
  refine ⟨S.good_add ha (S.good_smul _ hb), ?_⟩
  rw [fsub', S.val_add ha (S.good_smul _ hb), S.val_smul]; push_cast; ring

/-- The entries of `rqF` are good, with the values of `rqList`. -/
theorem rqF_val {w x y z : FE} (hw : S.good w) (hx : S.good x) (hy : S.good y) (hz : S.good z) :
    ∀ e < 9, S.good (nth (rqF S.mul w x y z) e []) ∧
      S.val (nth (rqF S.mul w x y z) e []) = (QuadSem.rqList (S.val w) (S.val x) (S.val y) (S.val z)).getD e 0 := by
  have m : ∀ {a b : FE}, S.good a → S.good b → S.good (S.mul a b) ∧ S.val (S.mul a b) = S.val a * S.val b :=
    fun ha hb => ⟨S.good_mul ha hb, S.val_mul ha hb⟩
  have ad : ∀ {a b : FE}, S.good a → S.good b → S.good (fadd a b) ∧ S.val (fadd a b) = S.val a + S.val b :=
    fun ha hb => ⟨S.good_add ha hb, S.val_add ha hb⟩
  have sm : ∀ (c : ℤ) {a : FE}, S.good a → S.good (fsmul c a) ∧ S.val (fsmul c a) = c * S.val a :=
    fun c _ ha => ⟨S.good_smul c ha, S.val_smul c _⟩
  have ww := m hw hw; have xx := m hx hx; have yy := m hy hy; have zz := m hz hz
  have xy := m hx hy; have wz := m hw hz; have xz := m hx hz; have wy := m hw hy
  have yz := m hy hz; have wx := m hw hx
  intro e he
  interval_cases e <;> simp only [rqF, nth, List.getD_cons_zero, List.getD_cons_succ, QuadSem.rqList]
  · obtain ⟨g1, v1⟩ := ad ww.1 xx.1
    obtain ⟨g2, v2⟩ := fsub'_val g1 yy.1
    obtain ⟨g3, v3⟩ := fsub'_val g2 zz.1
    exact ⟨g3, by rw [v3, v2, v1, ww.2, xx.2, yy.2, zz.2]; ring⟩
  · obtain ⟨g1, v1⟩ := fsub'_val xy.1 wz.1
    obtain ⟨g2, v2⟩ := sm 2 g1
    exact ⟨g2, by rw [v2, v1, xy.2, wz.2]; push_cast; ring⟩
  · obtain ⟨g1, v1⟩ := ad xz.1 wy.1
    obtain ⟨g2, v2⟩ := sm 2 g1
    exact ⟨g2, by rw [v2, v1, xz.2, wy.2]; push_cast; ring⟩
  · obtain ⟨g1, v1⟩ := ad xy.1 wz.1
    obtain ⟨g2, v2⟩ := sm 2 g1
    exact ⟨g2, by rw [v2, v1, xy.2, wz.2]; push_cast; ring⟩
  · obtain ⟨g1, v1⟩ := ad ww.1 yy.1
    obtain ⟨g2, v2⟩ := fsub'_val g1 xx.1
    obtain ⟨g3, v3⟩ := fsub'_val g2 zz.1
    exact ⟨g3, by rw [v3, v2, v1, ww.2, xx.2, yy.2, zz.2]; ring⟩
  · obtain ⟨g1, v1⟩ := fsub'_val yz.1 wx.1
    obtain ⟨g2, v2⟩ := sm 2 g1
    exact ⟨g2, by rw [v2, v1, yz.2, wx.2]; push_cast; ring⟩
  · obtain ⟨g1, v1⟩ := fsub'_val xz.1 wy.1
    obtain ⟨g2, v2⟩ := sm 2 g1
    exact ⟨g2, by rw [v2, v1, xz.2, wy.2]; push_cast; ring⟩
  · obtain ⟨g1, v1⟩ := ad yz.1 wx.1
    obtain ⟨g2, v2⟩ := sm 2 g1
    exact ⟨g2, by rw [v2, v1, yz.2, wx.2]; push_cast; ring⟩
  · obtain ⟨g1, v1⟩ := ad ww.1 zz.1
    obtain ⟨g2, v2⟩ := fsub'_val g1 xx.1
    obtain ⟨g3, v3⟩ := fsub'_val g2 yy.1
    exact ⟨g3, by rw [v3, v2, v1, ww.2, xx.2, yy.2, zz.2]; ring⟩

theorem nF_val {w x y z : FE} (hw : S.good w) (hx : S.good x) (hy : S.good y) (hz : S.good z) :
    S.good (nF S.mul w x y z) ∧
      S.val (nF S.mul w x y z) = S.val w ^ 2 + S.val x ^ 2 + S.val y ^ 2 + S.val z ^ 2 := by
  have g1 := S.good_add (S.good_mul hy hy) (S.good_mul hz hz)
  have g2 := S.good_add (S.good_mul hx hx) g1
  refine ⟨S.good_add (S.good_mul hw hw) g2, ?_⟩
  rw [nF, S.val_add (S.good_mul hw hw) g2, S.val_add (S.good_mul hx hx) g1,
    S.val_add (S.good_mul hy hy) (S.good_mul hz hz), S.val_mul hw hw, S.val_mul hx hx, S.val_mul hy hy,
    S.val_mul hz hz]
  ring

/-! ## The rotation of a quaternion -/

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The rotation `M(q)/|q|²` of a real quaternion `q = (w, a, b, c) ≠ 0` (as `TetintCase.qrot`). -/
noncomputable def qrot (w a b c : ℝ) : M3 :=
  let N := w ^ 2 + a ^ 2 + b ^ 2 + c ^ 2
  !![(w*w + a*a - b*b - c*c) / N, 2*(a*b - w*c) / N, 2*(a*c + w*b) / N;
     2*(a*b + w*c) / N, (w*w - a*a + b*b - c*c) / N, 2*(b*c - w*a) / N;
     2*(a*c - w*b) / N, 2*(b*c + w*a) / N, (w*w - a*a - b*b + c*c) / N]

theorem qrot_SO {w a b c : ℝ} (hN : 0 < w ^ 2 + a ^ 2 + b ^ 2 + c ^ 2) : qrot w a b c ∈ SO3 := by
  have hN' := hN.ne'
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).2 ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [qrot, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring
  · simp only [qrot, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.head_fin_const]
    field_simp
    ring

/-- `rqList` is `N · qrot`, entry by entry. -/
theorem rqList_qrot {w a b c : ℝ} (hN : 0 < w ^ 2 + a ^ 2 + b ^ 2 + c ^ 2) (i m : Fin 3) :
    (QuadSem.rqList w a b c).getD (3 * i.val + m.val) 0 = (w ^ 2 + a ^ 2 + b ^ 2 + c ^ 2) * qrot w a b c i m := by
  have hN' := hN.ne'
  fin_cases i <;> fin_cases m <;>
    simp [QuadSem.rqList, qrot] <;> field_simp <;> ring

/-! ## The rows -/

theorem len_vecGet {v : List FE} (hv : LenV [5] v) {i : ℕ} (hi : i < 3) (nb : ℕ) : (vecGet v i nb).length = 2 := by
  have hi' : i < v.length := by rw [hv.1]; exact hi
  have : vecGet v i nb = v[i] := by unfold vecGet; rw [List.getD_eq_getElem _ _ hi']
  rw [this]
  exact hv.2 _ (List.getElem_mem hi')

/-- The hypotheses on the data `rq`, `rrq = r·rq`, `T`, `rT = r·T` (with `r = k5 √5`). -/
structure RHyp (S : CSem) (k5 : ℤ) (rq rrq T rT : List FE) : Prop where
  grq : ∀ e < 9, S.good (nth rq e [])
  grrq : ∀ e < 9, S.good (nth rrq e [])
  vrrq : ∀ e < 9, S.val (nth rrq e []) = k5 * √5 * S.val (nth rq e [])
  gT : ∀ i < 3, S.good (nth T i [])
  grT : ∀ i < 3, S.good (nth rT i [])
  vrT : ∀ i < 3, S.val (nth rT i []) = k5 * √5 * S.val (nth T i [])

theorem rowA_val {k5 : ℤ} {nb : ℕ} {rq rrq T rT : List FE} (H : RHyp S k5 rq rrq T rT) {n v : List FE}
    (hn : LenV [5] n) (hv : LenV [5] v) :
    S.good (rowA k5 nb rq rrq n v) ∧ S.val (rowA k5 nb rq rrq n v) =
      ∑ i : Fin 3, ∑ m : Fin 3, k5 * (fval [5] (vecGet n i nb) * fval [5] (vecGet v m nb)) *
        S.val (nth rq (3 * i.val + m.val) []) := by
  apply sum3_val
  intro i
  apply sum3_val
  intro m
  have he : 3 * i.val + m.val < 9 := by omega
  exact embT_val (H.grq _ he) (H.grrq _ he) (H.vrrq _ he)
    (q5m_val (len_vecGet hn i.isLt nb) (len_vecGet hv m.isLt nb))

theorem rowB_val {k5 : ℤ} {nb : ℕ} {rq rrq T rT : List FE} (H : RHyp S k5 rq rrq T rT) {n : List FE}
    (hn : LenV [5] n) :
    S.good (rowB k5 nb T rT n) ∧ S.val (rowB k5 nb T rT n) =
      ∑ i : Fin 3, k5 * fval [5] (vecGet n i nb) * S.val (nth T i.val []) := by
  apply sum3_val
  intro i
  exact embT_val (H.gT _ i.isLt) (H.grT _ i.isLt) (H.vrT _ i.isLt) (pr_val (len_vecGet hn i.isLt nb))

theorem rnK_val {k5 : ℤ} {nb : ℕ} {rq rrq T rT : List FE} (H : RHyp S k5 rq rrq T rT) {n0 : List FE}
    (hn : LenV [5] n0) (i : Fin 3) :
    S.good (rnK k5 nb rq rrq n0 i) ∧ S.val (rnK k5 nb rq rrq n0 i) =
      ∑ m : Fin 3, k5 * fval [5] (vecGet n0 m nb) * S.val (nth rq (3 * i.val + m.val) []) := by
  apply sum3_val
  intro m
  have he : 3 * i.val + m.val < 9 := by omega
  exact embT_val (H.grq _ he) (H.grrq _ he) (H.vrrq _ he) (pr_val (len_vecGet hn m.isLt nb))

/-- **The value of a row.**  With `rq_im = N R_im`, `T_i = dt N t_i`, `NS = N · 2k5 S₀`. -/
theorem rowK_val {k5 dt : ℤ} {dv dn : ℕ} {nb : ℕ} {rq rrq T rT : List FE} {NS : FE} (H : RHyp S k5 rq rrq T rT)
    (gNS : S.good NS) {N S₀ : ℝ} {R : M3} {t : E3}
    (hQ : ∀ i m : Fin 3, S.val (nth rq (3 * i.val + m.val) []) = N * R i m)
    (hT : ∀ i : Fin 3, S.val (nth T i.val []) = dt * N * t i)
    (hNS : S.val NS = N * (2 * k5 * S₀)) (hdn : (dn : ℝ) ≠ 0) (hdv : (dv : ℝ) ≠ 0)
    {n v : List FE} (hn : LenV [5] n) (hv : LenV [5] v) :
    S.good (rowK k5 dt dv dn nb rq rrq T rT NS n v) ∧
      S.val (rowK k5 dt dv dn nb rq rrq T rT NS n v) = 2 * k5 ^ 2 * dn * dv * dt * N *
        (dot (vec [5] nb dn n) (mv R (vec [5] nb dv v)) + dot (vec [5] nb dn n) t - S₀) := by
  obtain ⟨gA, vA⟩ := rowA_val (nb := nb) H hn hv
  obtain ⟨gB, vB⟩ := rowB_val (nb := nb) H hn
  have g1 := S.good_add (S.good_smul (2 * k5 * dt) gA) (S.good_smul (2 * k5 * dv) gB)
  refine ⟨S.good_add g1 (S.good_smul _ gNS), ?_⟩
  rw [rowK, S.val_add g1 (S.good_smul _ gNS), S.val_add (S.good_smul _ gA) (S.good_smul _ gB),
    S.val_smul, S.val_smul, S.val_smul, vA, vB, hNS]
  simp only [hQ, hT, dot, mv_apply, vec_apply, ent, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
    Fin.val_two]
  push_cast
  field_simp
  ring

/-- **The value of the face row.**  `FT = Σ_i RnK_i T_i`, `NN = N²`, `rNN = r N²`. -/
theorem faceK_val {k5 dt : ℤ} {dn0 d0den : ℕ} {nb : ℕ} {rq rrq T rT : List FE} (H : RHyp S k5 rq rrq T rT)
    {n0 d0 : FE} {FT NN rNN : FE} {n0v : List FE} (hn0 : LenV [5] n0v) (hd0 : d0.length = 2)
    (hFT : FT = ftF S.mul k5 nb rq rrq n0v T) (gNN : S.good NN) (grNN : S.good rNN)
    {N : ℝ} {R : M3} {t : E3}
    (hQ : ∀ i m : Fin 3, S.val (nth rq (3 * i.val + m.val) []) = N * R i m)
    (hT : ∀ i : Fin 3, S.val (nth T i.val []) = dt * N * t i)
    (hNN : S.val NN = N ^ 2) (hrNN : S.val rNN = k5 * √5 * N ^ 2) (hdn0 : (dn0 : ℝ) ≠ 0) (hd : (d0den : ℝ) ≠ 0) :
    S.good (faceK k5 dt dn0 d0den d0 FT NN rNN) ∧
      S.val (faceK k5 dt dn0 d0den d0 FT NN rNN) = k5 * dn0 * dt * N ^ 2 * d0den *
        (dot (mv R (vec [5] nb dn0 n0v)) t + fval [5] d0 / d0den) := by
  have hft : S.good FT ∧ S.val FT = ∑ i : Fin 3,
      (∑ m : Fin 3, k5 * fval [5] (vecGet n0v m nb) * S.val (nth rq (3 * i.val + m.val) [])) *
        S.val (nth T i.val []) := by
    rw [hFT]
    apply sum3_val
    intro i
    obtain ⟨g, v⟩ := rnK_val (nb := nb) H hn0 i
    exact ⟨S.good_mul g (H.gT _ i.isLt), by rw [S.val_mul g (H.gT _ i.isLt), v]⟩
  obtain ⟨ge, ve⟩ := embT_val (k5 := k5) (c := pr d0) gNN grNN (by rw [hrNN, hNN]) (pr_val hd0)
  refine ⟨S.good_add (S.good_smul _ hft.1) (S.good_smul _ ge), ?_⟩
  rw [faceK, S.val_add (S.good_smul _ hft.1) (S.good_smul _ ge), S.val_smul, S.val_smul, hft.2, ve, hNN]
  simp only [hQ, hT, dot, mv_apply, vec_apply, ent, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
    Fin.val_two]
  push_cast
  field_simp

end PackLean.A12.UpK
