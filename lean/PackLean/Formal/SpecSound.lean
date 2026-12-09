import PackLean.Formal.Spec

/-!
# Sanity lemmas for the five vertex sets of `Spec.lean` (CG5s)

`Spec.lean` defines the five Platonic solids as convex hulls of the vertex sets `tetV`, `cubeV`,
`octV`, `icoV`, `dodV`.  This file proves, for each of these sets `V` (kernel only, no
`native_decide`; nothing imports this file, and `Spec.lean` is unchanged):

* `*_ncard`     : the number of points of `V` (4, 8, 6, 12, 20);
* `*_min_dist`  : two different points of `V` are at distance `≥ 1`;
* `*_nbr`       : every point of `V` has exactly `d` points of `V` at distance exactly 1
                  (`d` = 3, 3, 4, 5, 3; so there are `N·d/2` = 6, 12, 12, 30, 30 pairs at distance 1,
                  the number of edges);
* `*_norm`      : all points of `V` have the same norm (the circumscribed sphere is centred at the origin);
* `*_centroid`  : the sum of the points of `V` is 0;
* `*_interior`  : the solid `convexHull ℝ V` has nonempty interior.

What is **not** proved here: that the faces of the convex hull are regular polygons, or that the pairs
at distance 1 are exactly the edges of the convex hull (no definition of "edge of a polytope" is used).

Method: every vertex is `c · (a + b φ)` coordinatewise with small integers `a`, `b`
(`gpt`), so a squared distance is `c² (A + B φ)` with integers `A`, `B` (`dist_sq_gpt`), and the
classification of all pairs is an integer computation checked by `decide +kernel` (`Chk`).
The tables below are generated (order of the cases of the definitions in `Spec.lean`).
-/

namespace PackLean.Formal.SpecSound

open PackLean.Formal

noncomputable section

/-! ## The golden ratio -/

theorem sqrt5_gt : (2236 : ℝ) / 1000 < √5 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem sqrt5_lt : √5 < (2238 : ℝ) / 1000 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem φ_gt : (1618 : ℝ) / 1000 < φ := by unfold φ; linarith [sqrt5_gt]

theorem φ_lt : φ < (1619 : ℝ) / 1000 := by unfold φ; linarith [sqrt5_lt]

theorem φ_pos : 0 < φ := by linarith [φ_gt]

theorem φ_sq : φ ^ 2 = φ + 1 := by
  have h : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold φ; linear_combination h / 4

theorem abs_eq' {u v : ℝ} (hv : 0 ≤ v) (h : u = v ∨ u = -v) : |u| = v := (abs_eq hv).2 h

/-! ## Points with coordinates `c (a + b φ)` -/

/-- The point with coordinates `c (a k + b k φ)`. -/
def gpt (c : ℝ) (a b : Fin 3 → ℤ) : E3 :=
  !₂[c * (a 0 + b 0 * φ), c * (a 1 + b 1 * φ), c * (a 2 + b 2 * φ)]

@[simp] theorem gpt_apply (c : ℝ) (a b : Fin 3 → ℤ) (k : Fin 3) :
    gpt c a b k = c * (a k + b k * φ) := by
  fin_cases k <;> simp [gpt]

/-- The rational part of `∑ ((a - a') + (b - b') φ)²`. -/
def qA (a b a' b' : Fin 3 → ℤ) : ℤ :=
  (a 0 - a' 0) * (a 0 - a' 0) + (b 0 - b' 0) * (b 0 - b' 0)
  + ((a 1 - a' 1) * (a 1 - a' 1) + (b 1 - b' 1) * (b 1 - b' 1))
  + ((a 2 - a' 2) * (a 2 - a' 2) + (b 2 - b' 2) * (b 2 - b' 2))

/-- The `φ` part of `∑ ((a - a') + (b - b') φ)²` (using `φ² = φ + 1`). -/
def qB (a b a' b' : Fin 3 → ℤ) : ℤ :=
  2 * (a 0 - a' 0) * (b 0 - b' 0) + (b 0 - b' 0) * (b 0 - b' 0)
  + (2 * (a 1 - a' 1) * (b 1 - b' 1) + (b 1 - b' 1) * (b 1 - b' 1))
  + (2 * (a 2 - a' 2) * (b 2 - b' 2) + (b 2 - b' 2) * (b 2 - b' 2))

theorem dist_sq_gpt (c : ℝ) (a b a' b' : Fin 3 → ℤ) :
    dist (gpt c a b) (gpt c a' b') ^ 2
      = c ^ 2 * ((qA a b a' b' : ℤ) + (qB a b a' b' : ℤ) * φ) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [gpt_apply, qA, qB, Fin.sum_univ_three, Real.dist_eq, sq_abs]
  push_cast
  linear_combination c ^ 2 * (((b 0 : ℝ) - b' 0) ^ 2 + ((b 1 : ℝ) - b' 1) ^ 2
    + ((b 2 : ℝ) - b' 2) ^ 2) * φ_sq

/-- A sufficient integer test for `m < A + B φ` (from `1.618 < φ < 1.619`). -/
def farB (m A B : ℤ) : Bool :=
  (decide (0 ≤ B) && decide (1000 * m < 1000 * A + 1618 * B)) ||
  (decide (B < 0) && decide (1000 * m < 1000 * A + 1619 * B))

theorem farB_gt {m A B : ℤ} (h : farB m A B = true) : (m : ℝ) < A + B * φ := by
  simp only [farB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hB, h⟩ | ⟨hB, h⟩
  · have hB' : (0 : ℝ) ≤ B := by exact_mod_cast hB
    have h' : (1000 * m : ℝ) < 1000 * A + 1618 * B := by exact_mod_cast h
    have := mul_nonneg hB' (sub_nonneg.2 φ_gt.le)
    linarith
  · have hB' : (B : ℝ) < 0 := by exact_mod_cast hB
    have h' : (1000 * m : ℝ) < 1000 * A + 1619 * B := by exact_mod_cast h
    have := mul_pos_of_neg_of_neg hB' (sub_neg.2 φ_lt)
    linarith

/-! ## A table of `N` points -/

/-- The `i`-th point of the table `(a, b)` at scale `c`. -/
def P {N : ℕ} (c : ℝ) (a b : Fin N → Fin 3 → ℤ) (i : Fin N) : E3 := gpt c (a i) (b i)

/-- Integer test: the squared distance of the points `i`, `j` is `c² m` (which will be 1). -/
def nb {N : ℕ} (m : ℤ) (a b : Fin N → Fin 3 → ℤ) (i j : Fin N) : Bool :=
  decide (qA (a i) (b i) (a j) (b j) = m ∧ qB (a i) (b i) (a j) (b j) = 0)

/-- Integer test: the squared distance of the points `i`, `j` is larger than `c² m`. -/
def far {N : ℕ} (m : ℤ) (a b : Fin N → Fin 3 → ℤ) (i j : Fin N) : Bool :=
  farB m (qA (a i) (b i) (a j) (b j)) (qB (a i) (b i) (a j) (b j))

/-- Every pair of indices is equal, at distance 1, or at distance larger than 1. -/
def Chk {N : ℕ} (m : ℤ) (a b : Fin N → Fin 3 → ℤ) : Prop :=
  ∀ i j : Fin N, i = j ∨ nb m a b i j = true ∨ far m a b i j = true

instance {N : ℕ} (m : ℤ) (a b : Fin N → Fin 3 → ℤ) : Decidable (Chk m a b) := by
  unfold Chk; infer_instance

section Table

variable {N : ℕ} {c : ℝ} {m : ℤ} {a b : Fin N → Fin 3 → ℤ}

theorem c_sq_pos (hc : c ^ 2 * (m : ℝ) = 1) : 0 < c ^ 2 :=
  (sq_nonneg c).lt_of_ne fun h => by rw [← h, zero_mul] at hc; exact zero_ne_one hc

theorem dist_of_nb (hc : c ^ 2 * (m : ℝ) = 1) {i j : Fin N} (h : nb m a b i j = true) :
    dist (P c a b i) (P c a b j) = 1 := by
  simp only [nb, decide_eq_true_eq] at h
  have h2 : dist (P c a b i) (P c a b j) ^ 2 = _ := dist_sq_gpt c (a i) (b i) (a j) (b j)
  rw [h.1, h.2] at h2
  have h3 : dist (P c a b i) (P c a b j) ^ 2 = 1 := by
    rw [h2]; push_cast; linarith
  rw [← Real.sqrt_sq dist_nonneg, h3, Real.sqrt_one]

theorem dist_of_far (hc : c ^ 2 * (m : ℝ) = 1) {i j : Fin N} (h : far m a b i j = true) :
    1 < dist (P c a b i) (P c a b j) := by
  have h1 := farB_gt h
  have h2 : dist (P c a b i) (P c a b j) ^ 2 = _ := dist_sq_gpt c (a i) (b i) (a j) (b j)
  have h3 : 1 < dist (P c a b i) (P c a b j) ^ 2 := by
    rw [h2]
    have := mul_lt_mul_of_pos_left h1 (c_sq_pos hc)
    linarith
  by_contra hle
  have hle := not_lt.1 hle
  nlinarith [dist_nonneg (x := P c a b i) (y := P c a b j)]

theorem dist_eq_one_iff (hc : c ^ 2 * (m : ℝ) = 1) (hk : Chk m a b) (i j : Fin N) :
    dist (P c a b i) (P c a b j) = 1 ↔ nb m a b i j = true := by
  refine ⟨fun h => ?_, dist_of_nb hc⟩
  rcases hk i j with rfl | h' | h'
  · rw [dist_self] at h; exact absurd h zero_ne_one
  · exact h'
  · exact absurd h (dist_of_far hc h').ne'

theorem one_le_dist (hc : c ^ 2 * (m : ℝ) = 1) (hk : Chk m a b) {i j : Fin N} (hij : i ≠ j) :
    1 ≤ dist (P c a b i) (P c a b j) := by
  rcases hk i j with h | h | h
  · exact absurd h hij
  · exact (dist_of_nb hc h).ge
  · exact (dist_of_far hc h).le

theorem P_injective (hc : c ^ 2 * (m : ℝ) = 1) (hk : Chk m a b) : Function.Injective (P c a b) := by
  intro i j h
  by_contra hij
  have := one_le_dist hc hk hij
  rw [h, dist_self] at this
  exact absurd this (by norm_num)

theorem ncard_range (hc : c ^ 2 * (m : ℝ) = 1) (hk : Chk m a b) :
    (Set.range (P c a b)).ncard = N := by
  rw [← Set.image_univ, Set.ncard_image_of_injective _ (P_injective hc hk), Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

theorem min_dist_range (hc : c ^ 2 * (m : ℝ) = 1) (hk : Chk m a b) :
    ∀ x ∈ Set.range (P c a b), ∀ y ∈ Set.range (P c a b), x ≠ y → 1 ≤ dist x y := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
  exact one_le_dist hc hk fun e => h (by rw [e])

theorem nbr_ncard (hc : c ^ 2 * (m : ℝ) = 1) (hk : Chk m a b) (i : Fin N) :
    {y | y ∈ Set.range (P c a b) ∧ dist (P c a b i) y = 1}.ncard
      = (Finset.univ.filter fun j => nb m a b i j = true).card := by
  have : {y | y ∈ Set.range (P c a b) ∧ dist (P c a b i) y = 1}
      = P c a b '' ((Finset.univ.filter fun j => nb m a b i j = true : Finset (Fin N)) : Set (Fin N)) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_range, Set.mem_image, Finset.coe_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨j, rfl⟩, h⟩; exact ⟨j, (dist_eq_one_iff hc hk i j).1 h, rfl⟩
    · rintro ⟨j, h, rfl⟩; exact ⟨⟨j, rfl⟩, dist_of_nb hc h⟩
  rw [this, Set.ncard_image_of_injective _ (P_injective hc hk), Set.ncard_coe_finset]

theorem nbr_range (hc : c ^ 2 * (m : ℝ) = 1) (hk : Chk m a b) {d : ℕ}
    (hd : ∀ i : Fin N, (Finset.univ.filter fun j => nb m a b i j = true).card = d) :
    ∀ x ∈ Set.range (P c a b), {y | y ∈ Set.range (P c a b) ∧ dist x y = 1}.ncard = d := by
  rintro _ ⟨i, rfl⟩
  exact (nbr_ncard hc hk i).trans (hd i)

theorem norm_sq_P (i : Fin N) :
    ‖P c a b i‖ ^ 2 = c ^ 2 * ((qA (a i) (b i) 0 0 : ℤ) + (qB (a i) (b i) 0 0 : ℤ) * φ) := by
  have h0 : gpt c 0 0 = 0 := by ext k; simp
  rw [← dist_zero_right, ← h0]
  exact dist_sq_gpt c (a i) (b i) 0 0

theorem norm_range {rA rB : ℤ} (hn : ∀ i : Fin N, qA (a i) (b i) 0 0 = rA ∧ qB (a i) (b i) 0 0 = rB) :
    ∀ x ∈ Set.range (P c a b), ‖x‖ ^ 2 = c ^ 2 * ((rA : ℝ) + rB * φ) := by
  rintro _ ⟨i, rfl⟩
  rw [norm_sq_P, (hn i).1, (hn i).2]

theorem sum_P (h : ∀ k, ∑ i, a i k = 0 ∧ ∑ i, b i k = 0) : ∑ i, P c a b i = 0 := by
  ext k
  have hk : (∑ i, P c a b i) k = ∑ i, (P c a b i) k :=
    map_sum (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) _ _
  rw [hk]
  simp only [P, gpt_apply]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Int.cast_sum, ← Int.cast_sum,
    (h k).1, (h k).2]
  simp

theorem centroid_range (hc : c ^ 2 * (m : ℝ) = 1) (hk : Chk m a b)
    (h : ∀ k, ∑ i, a i k = 0 ∧ ∑ i, b i k = 0) : ∑ᶠ x ∈ Set.range (P c a b), x = 0 := by
  rw [finsum_mem_range (P_injective hc hk), finsum_eq_sum_of_fintype, sum_P h]

end Table

/-! ## Nonempty interior -/

theorem interior_of_vectorSpan {s : Set E3} (hs : s.Nonempty)
    (h : ∀ i : Fin 3, EuclideanSpace.single i (1 : ℝ) ∈ vectorSpan ℝ s) :
    (interior (convexHull ℝ s)).Nonempty := by
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ E3 E3 hs, eq_top_iff]
  intro x _
  have hx : x = ∑ i, x i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; fin_cases j <;> simp [Fin.sum_univ_three]
  rw [hx]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h i)

theorem single_mem_of_pair {s : Set E3} {i : Fin 3} {p q : E3} (hp : p ∈ s) (hq : q ∈ s)
    (hi : p i ≠ q i) (hj : ∀ j, j ≠ i → p j = q j) :
    EuclideanSpace.single i (1 : ℝ) ∈ vectorSpan ℝ s := by
  have h := Submodule.smul_mem _ (p i - q i)⁻¹ (vsub_mem_vectorSpan ℝ hp hq)
  convert h using 1
  ext j
  by_cases hji : j = i
  · subst hji; simp [sub_ne_zero.2 hi]
  · simp [hji, hj j hji]

theorem interior_range {N : ℕ} {c : ℝ} {m : ℤ} {a b : Fin N → Fin 3 → ℤ}
    (hc : c ^ 2 * (m : ℝ) = 1) (hk : Chk m a b)
    (hI : ∀ k : Fin 3, ∃ i j : Fin N, i ≠ j ∧ ∀ l, l ≠ k → a i l = a j l ∧ b i l = b j l) :
    (interior (convexHull ℝ (Set.range (P c a b)))).Nonempty := by
  refine interior_of_vectorSpan ⟨_, ⟨(hI 0).choose, rfl⟩⟩ fun k => ?_
  obtain ⟨i, j, hij, h⟩ := hI k
  have heq : ∀ l, l ≠ k → P c a b i l = P c a b j l := fun l hl => by
    simp only [P, gpt_apply, (h l hl).1, (h l hl).2]
  refine single_mem_of_pair ⟨i, rfl⟩ ⟨j, rfl⟩ (fun hk' => hij (P_injective hc hk ?_)) heq
  ext l
  by_cases hl : l = k
  · rw [hl]; exact hk'
  · exact heq l hl

/-! ## Tetrahedron -/

def tetA : Fin 4 → Fin 3 → ℤ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]
def tetB : Fin 4 → Fin 3 → ℤ := fun _ _ => 0

theorem tetV_eq : tetV = Set.range (P (√2 / 4) tetA tetB) := by
  ext x
  simp only [tetV, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by ext j; fin_cases j <;> simp [P, tetA, tetB]⟩
    · exact ⟨1, by ext j; fin_cases j <;> simp [P, tetA, tetB]⟩
    · exact ⟨2, by ext j; fin_cases j <;> simp [P, tetA, tetB]⟩
    · exact ⟨3, by ext j; fin_cases j <;> simp [P, tetA, tetB]⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · left; ext j; fin_cases j <;> simp [P, tetA, tetB]
    · right; left; ext j; fin_cases j <;> simp [P, tetA, tetB]
    · right; right; left; ext j; fin_cases j <;> simp [P, tetA, tetB]
    · right; right; right; ext j; fin_cases j <;> simp [P, tetA, tetB]

theorem tet_hc : (√2 / 4) ^ 2 * (((8 : ℤ) : ℝ)) = 1 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem tet_chk : Chk 8 tetA tetB := by decide +kernel

theorem tet_deg : ∀ i : Fin 4, (Finset.univ.filter fun j => nb 8 tetA tetB i j = true).card = 3 := by
  decide +kernel

theorem tet_nrm : ∀ i : Fin 4, qA (tetA i) (tetB i) 0 0 = 3 ∧ qB (tetA i) (tetB i) 0 0 = 0 := by
  decide +kernel

theorem tet_sum : ∀ k, ∑ i, tetA i k = 0 ∧ ∑ i, tetB i k = 0 := by decide +kernel

/-- `tetV` has 4 points. -/
theorem tetV_ncard : tetV.ncard = 4 := by
  rw [tetV_eq]; exact ncard_range tet_hc tet_chk

/-- Two different points of `tetV` are at distance at least 1. -/
theorem tetV_min_dist : ∀ x ∈ tetV, ∀ y ∈ tetV, x ≠ y → 1 ≤ dist x y := by
  rw [tetV_eq]; exact min_dist_range tet_hc tet_chk

/-- Every point of `tetV` has exactly 3 points of `tetV` at distance 1. -/
theorem tetV_nbr : ∀ x ∈ tetV, {y | y ∈ tetV ∧ dist x y = 1}.ncard = 3 := by
  rw [tetV_eq]; exact nbr_range tet_hc tet_chk tet_deg

/-- All points of `tetV` are at the same distance from the origin. -/
theorem tetV_norm : ∀ x ∈ tetV, ‖x‖ ^ 2 = 3 / 8 := by
  rw [tetV_eq]
  intro x hx
  rw [norm_range tet_nrm x hx]
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- The sum of the points of `tetV` is 0 (the centroid is the origin). -/
theorem tetV_centroid : ∑ᶠ x ∈ tetV, x = 0 := by
  rw [tetV_eq]; exact centroid_range tet_hc tet_chk tet_sum

/-- The solid `tet` has nonempty interior. -/
theorem tet_interior : (interior tet).Nonempty := by
  rw [tet, tetV_eq]
  have hc : (√2 : ℝ) ≠ 0 := by positivity
  have h1 := vsub_mem_vectorSpan ℝ (Set.mem_range_self (f := P (√2 / 4) tetA tetB) 0) (Set.mem_range_self 1)
  have h2 := vsub_mem_vectorSpan ℝ (Set.mem_range_self (f := P (√2 / 4) tetA tetB) 0) (Set.mem_range_self 2)
  have h3 := vsub_mem_vectorSpan ℝ (Set.mem_range_self (f := P (√2 / 4) tetA tetB) 0) (Set.mem_range_self 3)
  refine interior_of_vectorSpan ⟨_, Set.mem_range_self 0⟩ fun k => ?_
  fin_cases k
  · convert Submodule.smul_mem _ (√2)⁻¹ (Submodule.sub_mem _ (Submodule.add_mem _ h2 h3) h1) using 1
    ext j; fin_cases j <;> simp [P, tetA, tetB]
    all_goals field_simp
    all_goals ring
  · convert Submodule.smul_mem _ (√2)⁻¹ (Submodule.sub_mem _ (Submodule.add_mem _ h1 h3) h2) using 1
    ext j; fin_cases j <;> simp [P, tetA, tetB]
    all_goals field_simp
    all_goals ring
  · convert Submodule.smul_mem _ (√2)⁻¹ (Submodule.sub_mem _ (Submodule.add_mem _ h1 h2) h3) using 1
    ext j; fin_cases j <;> simp [P, tetA, tetB]
    all_goals field_simp
    all_goals ring

/-! ## Cube -/

def cubeA : Fin 8 → Fin 3 → ℤ := ![![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1], ![-1, 1, 1], ![-1, 1, -1], ![-1, -1, 1], ![-1, -1, -1]]
def cubeB : Fin 8 → Fin 3 → ℤ := fun _ _ => 0

theorem cubeV_eq : cubeV = Set.range (P (1 / 2) cubeA cubeB) := by
  ext x
  constructor
  · intro hx
    have h0 := eq_or_eq_neg_of_abs_eq (hx 0)
    have h1 := eq_or_eq_neg_of_abs_eq (hx 1)
    have h2 := eq_or_eq_neg_of_abs_eq (hx 2)
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact ⟨0, by ext j; fin_cases j <;> simp [P, cubeA, cubeB, h0, h1, h2]⟩
    · exact ⟨1, by ext j; fin_cases j <;> simp [P, cubeA, cubeB, h0, h1, h2]⟩
    · exact ⟨2, by ext j; fin_cases j <;> simp [P, cubeA, cubeB, h0, h1, h2]⟩
    · exact ⟨3, by ext j; fin_cases j <;> simp [P, cubeA, cubeB, h0, h1, h2]⟩
    · exact ⟨4, by ext j; fin_cases j <;> simp [P, cubeA, cubeB, h0, h1, h2]⟩
    · exact ⟨5, by ext j; fin_cases j <;> simp [P, cubeA, cubeB, h0, h1, h2]⟩
    · exact ⟨6, by ext j; fin_cases j <;> simp [P, cubeA, cubeB, h0, h1, h2]⟩
    · exact ⟨7, by ext j; fin_cases j <;> simp [P, cubeA, cubeB, h0, h1, h2]⟩
  · rintro ⟨i, rfl⟩ j
    refine abs_eq' (by norm_num) ?_
    fin_cases i <;> fin_cases j <;> simp [P, cubeA, cubeB]

theorem cube_hc : (1 / 2) ^ 2 * (((4 : ℤ) : ℝ)) = 1 := by
  norm_num

theorem cube_chk : Chk 4 cubeA cubeB := by decide +kernel

theorem cube_deg : ∀ i : Fin 8, (Finset.univ.filter fun j => nb 4 cubeA cubeB i j = true).card = 3 := by
  decide +kernel

theorem cube_nrm : ∀ i : Fin 8, qA (cubeA i) (cubeB i) 0 0 = 3 ∧ qB (cubeA i) (cubeB i) 0 0 = 0 := by
  decide +kernel

theorem cube_sum : ∀ k, ∑ i, cubeA i k = 0 ∧ ∑ i, cubeB i k = 0 := by decide +kernel

/-- `cubeV` has 8 points. -/
theorem cubeV_ncard : cubeV.ncard = 8 := by
  rw [cubeV_eq]; exact ncard_range cube_hc cube_chk

/-- Two different points of `cubeV` are at distance at least 1. -/
theorem cubeV_min_dist : ∀ x ∈ cubeV, ∀ y ∈ cubeV, x ≠ y → 1 ≤ dist x y := by
  rw [cubeV_eq]; exact min_dist_range cube_hc cube_chk

/-- Every point of `cubeV` has exactly 3 points of `cubeV` at distance 1. -/
theorem cubeV_nbr : ∀ x ∈ cubeV, {y | y ∈ cubeV ∧ dist x y = 1}.ncard = 3 := by
  rw [cubeV_eq]; exact nbr_range cube_hc cube_chk cube_deg

/-- All points of `cubeV` are at the same distance from the origin. -/
theorem cubeV_norm : ∀ x ∈ cubeV, ‖x‖ ^ 2 = 3 / 4 := by
  rw [cubeV_eq]
  intro x hx
  rw [norm_range cube_nrm x hx]
  norm_num

/-- The sum of the points of `cubeV` is 0 (the centroid is the origin). -/
theorem cubeV_centroid : ∑ᶠ x ∈ cubeV, x = 0 := by
  rw [cubeV_eq]; exact centroid_range cube_hc cube_chk cube_sum

theorem cube_pairs : ∀ k : Fin 3, ∃ i j : Fin 8, i ≠ j ∧ ∀ l, l ≠ k → cubeA i l = cubeA j l ∧ cubeB i l = cubeB j l := by
  decide +kernel

/-- The solid `cube` has nonempty interior. -/
theorem cube_interior : (interior cube).Nonempty := by
  rw [cube, cubeV_eq]; exact interior_range cube_hc cube_chk cube_pairs

/-! ## Octahedron -/

def octA : Fin 6 → Fin 3 → ℤ := ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]
def octB : Fin 6 → Fin 3 → ℤ := fun _ _ => 0

theorem octV_eq : octV = Set.range (P (√2 / 2) octA octB) := by
  ext x
  constructor
  · rintro ⟨k, hk, h⟩
    have hk := eq_or_eq_neg_of_abs_eq hk
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    · have h1 := h 1 (by decide)
      have h2 := h 2 (by decide)
      rcases hk with h0 | h0
      · exact ⟨0, by ext j; fin_cases j <;> simp [P, octA, octB, h0, h1, h2]⟩
      · exact ⟨1, by ext j; fin_cases j <;> simp [P, octA, octB, h0, h1, h2]⟩
    · have h0 := h 0 (by decide)
      have h2 := h 2 (by decide)
      rcases hk with h1 | h1
      · exact ⟨2, by ext j; fin_cases j <;> simp [P, octA, octB, h0, h1, h2]⟩
      · exact ⟨3, by ext j; fin_cases j <;> simp [P, octA, octB, h0, h1, h2]⟩
    · have h0 := h 0 (by decide)
      have h1 := h 1 (by decide)
      rcases hk with h2 | h2
      · exact ⟨4, by ext j; fin_cases j <;> simp [P, octA, octB, h0, h1, h2]⟩
      · exact ⟨5, by ext j; fin_cases j <;> simp [P, octA, octB, h0, h1, h2]⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · refine ⟨0, abs_eq' (by positivity) (Or.inl (by simp [P, octA, octB])), fun j hj => ?_⟩
      fin_cases j <;> first | exact absurd rfl hj | simp [P, octA, octB]
    · refine ⟨0, abs_eq' (by positivity) (Or.inr (by simp [P, octA, octB])), fun j hj => ?_⟩
      fin_cases j <;> first | exact absurd rfl hj | simp [P, octA, octB]
    · refine ⟨1, abs_eq' (by positivity) (Or.inl (by simp [P, octA, octB])), fun j hj => ?_⟩
      fin_cases j <;> first | exact absurd rfl hj | simp [P, octA, octB]
    · refine ⟨1, abs_eq' (by positivity) (Or.inr (by simp [P, octA, octB])), fun j hj => ?_⟩
      fin_cases j <;> first | exact absurd rfl hj | simp [P, octA, octB]
    · refine ⟨2, abs_eq' (by positivity) (Or.inl (by simp [P, octA, octB])), fun j hj => ?_⟩
      fin_cases j <;> first | exact absurd rfl hj | simp [P, octA, octB]
    · refine ⟨2, abs_eq' (by positivity) (Or.inr (by simp [P, octA, octB])), fun j hj => ?_⟩
      fin_cases j <;> first | exact absurd rfl hj | simp [P, octA, octB]

theorem oct_hc : (√2 / 2) ^ 2 * (((2 : ℤ) : ℝ)) = 1 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem oct_chk : Chk 2 octA octB := by decide +kernel

theorem oct_deg : ∀ i : Fin 6, (Finset.univ.filter fun j => nb 2 octA octB i j = true).card = 4 := by
  decide +kernel

theorem oct_nrm : ∀ i : Fin 6, qA (octA i) (octB i) 0 0 = 1 ∧ qB (octA i) (octB i) 0 0 = 0 := by
  decide +kernel

theorem oct_sum : ∀ k, ∑ i, octA i k = 0 ∧ ∑ i, octB i k = 0 := by decide +kernel

/-- `octV` has 6 points. -/
theorem octV_ncard : octV.ncard = 6 := by
  rw [octV_eq]; exact ncard_range oct_hc oct_chk

/-- Two different points of `octV` are at distance at least 1. -/
theorem octV_min_dist : ∀ x ∈ octV, ∀ y ∈ octV, x ≠ y → 1 ≤ dist x y := by
  rw [octV_eq]; exact min_dist_range oct_hc oct_chk

/-- Every point of `octV` has exactly 4 points of `octV` at distance 1. -/
theorem octV_nbr : ∀ x ∈ octV, {y | y ∈ octV ∧ dist x y = 1}.ncard = 4 := by
  rw [octV_eq]; exact nbr_range oct_hc oct_chk oct_deg

/-- All points of `octV` are at the same distance from the origin. -/
theorem octV_norm : ∀ x ∈ octV, ‖x‖ ^ 2 = 1 / 2 := by
  rw [octV_eq]
  intro x hx
  rw [norm_range oct_nrm x hx]
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- The sum of the points of `octV` is 0 (the centroid is the origin). -/
theorem octV_centroid : ∑ᶠ x ∈ octV, x = 0 := by
  rw [octV_eq]; exact centroid_range oct_hc oct_chk oct_sum

theorem oct_pairs : ∀ k : Fin 3, ∃ i j : Fin 6, i ≠ j ∧ ∀ l, l ≠ k → octA i l = octA j l ∧ octB i l = octB j l := by
  decide +kernel

/-- The solid `oct` has nonempty interior. -/
theorem oct_interior : (interior oct).Nonempty := by
  rw [oct, octV_eq]; exact interior_range oct_hc oct_chk oct_pairs

/-! ## Icosahedron -/

def icoA : Fin 12 → Fin 3 → ℤ := ![![0, 1, 0], ![0, 1, 0], ![0, -1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, 1], ![0, 0, -1], ![0, 0, -1], ![1, 0, 0], ![1, 0, 0], ![-1, 0, 0], ![-1, 0, 0]]
def icoB : Fin 12 → Fin 3 → ℤ := ![![0, 0, 1], ![0, 0, -1], ![0, 0, 1], ![0, 0, -1], ![1, 0, 0], ![-1, 0, 0], ![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 1, 0], ![0, -1, 0]]

theorem icoV_eq : icoV = Set.range (P (1 / 2) icoA icoB) := by
  ext x
  constructor
  · rintro ⟨k, g0, g1, g2⟩
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl | rfl
    · have h0 : x 0 = 0 := g0
      have h1 := eq_or_eq_neg_of_abs_eq (show |x 1| = 1 / 2 from g1)
      have h2 := eq_or_eq_neg_of_abs_eq (show |x 2| = φ / 2 from g2)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact ⟨0, by ext j; fin_cases j <;> simp [P, icoA, icoB, h0, h1, h2]; all_goals ring⟩
      · exact ⟨1, by ext j; fin_cases j <;> simp [P, icoA, icoB, h0, h1, h2]; all_goals ring⟩
      · exact ⟨2, by ext j; fin_cases j <;> simp [P, icoA, icoB, h0, h1, h2]; all_goals ring⟩
      · exact ⟨3, by ext j; fin_cases j <;> simp [P, icoA, icoB, h0, h1, h2]; all_goals ring⟩
    · have h1 : x 1 = 0 := g0
      have h2 := eq_or_eq_neg_of_abs_eq (show |x 2| = 1 / 2 from g1)
      have h0 := eq_or_eq_neg_of_abs_eq (show |x 0| = φ / 2 from g2)
      rcases h2 with h2 | h2 <;> rcases h0 with h0 | h0
      · exact ⟨4, by ext j; fin_cases j <;> simp [P, icoA, icoB, h0, h1, h2]; all_goals ring⟩
      · exact ⟨5, by ext j; fin_cases j <;> simp [P, icoA, icoB, h0, h1, h2]; all_goals ring⟩
      · exact ⟨6, by ext j; fin_cases j <;> simp [P, icoA, icoB, h0, h1, h2]; all_goals ring⟩
      · exact ⟨7, by ext j; fin_cases j <;> simp [P, icoA, icoB, h0, h1, h2]; all_goals ring⟩
    · have h2 : x 2 = 0 := g0
      have h0 := eq_or_eq_neg_of_abs_eq (show |x 0| = 1 / 2 from g1)
      have h1 := eq_or_eq_neg_of_abs_eq (show |x 1| = φ / 2 from g2)
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · exact ⟨8, by ext j; fin_cases j <;> simp [P, icoA, icoB, h0, h1, h2]; all_goals ring⟩
      · exact ⟨9, by ext j; fin_cases j <;> simp [P, icoA, icoB, h0, h1, h2]; all_goals ring⟩
      · exact ⟨10, by ext j; fin_cases j <;> simp [P, icoA, icoB, h0, h1, h2]; all_goals ring⟩
      · exact ⟨11, by ext j; fin_cases j <;> simp [P, icoA, icoB, h0, h1, h2]; all_goals ring⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, by simp [P, icoA, icoB], abs_eq' (by norm_num) (Or.inl (by simp [P, icoA, icoB])),
        abs_eq' (by have := φ_pos; positivity) (Or.inl (by simp [P, icoA, icoB]; ring))⟩
    · exact ⟨0, by simp [P, icoA, icoB], abs_eq' (by norm_num) (Or.inl (by simp [P, icoA, icoB])),
        abs_eq' (by have := φ_pos; positivity) (Or.inr (by simp [P, icoA, icoB]; ring))⟩
    · exact ⟨0, by simp [P, icoA, icoB], abs_eq' (by norm_num) (Or.inr (by simp [P, icoA, icoB])),
        abs_eq' (by have := φ_pos; positivity) (Or.inl (by simp [P, icoA, icoB]; ring))⟩
    · exact ⟨0, by simp [P, icoA, icoB], abs_eq' (by norm_num) (Or.inr (by simp [P, icoA, icoB])),
        abs_eq' (by have := φ_pos; positivity) (Or.inr (by simp [P, icoA, icoB]; ring))⟩
    · exact ⟨1, by simp [P, icoA, icoB], abs_eq' (by norm_num) (Or.inl (by simp [P, icoA, icoB])),
        abs_eq' (by have := φ_pos; positivity) (Or.inl (by simp [P, icoA, icoB]; ring))⟩
    · exact ⟨1, by simp [P, icoA, icoB], abs_eq' (by norm_num) (Or.inl (by simp [P, icoA, icoB])),
        abs_eq' (by have := φ_pos; positivity) (Or.inr (by simp [P, icoA, icoB]; ring))⟩
    · exact ⟨1, by simp [P, icoA, icoB], abs_eq' (by norm_num) (Or.inr (by simp [P, icoA, icoB])),
        abs_eq' (by have := φ_pos; positivity) (Or.inl (by simp [P, icoA, icoB]; ring))⟩
    · exact ⟨1, by simp [P, icoA, icoB], abs_eq' (by norm_num) (Or.inr (by simp [P, icoA, icoB])),
        abs_eq' (by have := φ_pos; positivity) (Or.inr (by simp [P, icoA, icoB]; ring))⟩
    · exact ⟨2, by simp [P, icoA, icoB], abs_eq' (by norm_num) (Or.inl (by simp [P, icoA, icoB])),
        abs_eq' (by have := φ_pos; positivity) (Or.inl (by simp [P, icoA, icoB]; ring))⟩
    · exact ⟨2, by simp [P, icoA, icoB], abs_eq' (by norm_num) (Or.inl (by simp [P, icoA, icoB])),
        abs_eq' (by have := φ_pos; positivity) (Or.inr (by simp [P, icoA, icoB]; ring))⟩
    · exact ⟨2, by simp [P, icoA, icoB], abs_eq' (by norm_num) (Or.inr (by simp [P, icoA, icoB])),
        abs_eq' (by have := φ_pos; positivity) (Or.inl (by simp [P, icoA, icoB]; ring))⟩
    · exact ⟨2, by simp [P, icoA, icoB], abs_eq' (by norm_num) (Or.inr (by simp [P, icoA, icoB])),
        abs_eq' (by have := φ_pos; positivity) (Or.inr (by simp [P, icoA, icoB]; ring))⟩

theorem ico_hc : (1 / 2) ^ 2 * (((4 : ℤ) : ℝ)) = 1 := by
  norm_num

theorem ico_chk : Chk 4 icoA icoB := by decide +kernel

theorem ico_deg : ∀ i : Fin 12, (Finset.univ.filter fun j => nb 4 icoA icoB i j = true).card = 5 := by
  decide +kernel

theorem ico_nrm : ∀ i : Fin 12, qA (icoA i) (icoB i) 0 0 = 2 ∧ qB (icoA i) (icoB i) 0 0 = 1 := by
  decide +kernel

theorem ico_sum : ∀ k, ∑ i, icoA i k = 0 ∧ ∑ i, icoB i k = 0 := by decide +kernel

/-- `icoV` has 12 points. -/
theorem icoV_ncard : icoV.ncard = 12 := by
  rw [icoV_eq]; exact ncard_range ico_hc ico_chk

/-- Two different points of `icoV` are at distance at least 1. -/
theorem icoV_min_dist : ∀ x ∈ icoV, ∀ y ∈ icoV, x ≠ y → 1 ≤ dist x y := by
  rw [icoV_eq]; exact min_dist_range ico_hc ico_chk

/-- Every point of `icoV` has exactly 5 points of `icoV` at distance 1. -/
theorem icoV_nbr : ∀ x ∈ icoV, {y | y ∈ icoV ∧ dist x y = 1}.ncard = 5 := by
  rw [icoV_eq]; exact nbr_range ico_hc ico_chk ico_deg

/-- All points of `icoV` are at the same distance from the origin. -/
theorem icoV_norm : ∀ x ∈ icoV, ‖x‖ ^ 2 = (φ + 2) / 4 := by
  rw [icoV_eq]
  intro x hx
  rw [norm_range ico_nrm x hx]
  push_cast; ring

/-- The sum of the points of `icoV` is 0 (the centroid is the origin). -/
theorem icoV_centroid : ∑ᶠ x ∈ icoV, x = 0 := by
  rw [icoV_eq]; exact centroid_range ico_hc ico_chk ico_sum

theorem ico_pairs : ∀ k : Fin 3, ∃ i j : Fin 12, i ≠ j ∧ ∀ l, l ≠ k → icoA i l = icoA j l ∧ icoB i l = icoB j l := by
  decide +kernel

/-- The solid `ico` has nonempty interior. -/
theorem ico_interior : (interior ico).Nonempty := by
  rw [ico, icoV_eq]; exact interior_range ico_hc ico_chk ico_pairs

/-! ## Dodecahedron -/

def dodA : Fin 20 → Fin 3 → ℤ := ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 1, 1], ![0, 1, -1], ![0, -1, 1], ![0, -1, -1], ![1, 0, 1], ![-1, 0, 1], ![1, 0, -1], ![-1, 0, -1], ![1, 1, 0], ![1, -1, 0], ![-1, 1, 0], ![-1, -1, 0]]
def dodB : Fin 20 → Fin 3 → ℤ := ![![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1], ![-1, 1, 1], ![-1, 1, -1], ![-1, -1, 1], ![-1, -1, -1], ![0, 0, 1], ![0, 0, -1], ![0, 0, 1], ![0, 0, -1], ![1, 0, 0], ![-1, 0, 0], ![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 1, 0], ![0, -1, 0]]

theorem dodV_eq : dodV = Set.range (P (1 / 2) dodA dodB) := by
  ext x
  constructor
  · rintro (hx | ⟨k, g0, g1, g2⟩)
    · have h0 := eq_or_eq_neg_of_abs_eq (hx 0)
      have h1 := eq_or_eq_neg_of_abs_eq (hx 1)
      have h2 := eq_or_eq_neg_of_abs_eq (hx 2)
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact ⟨0, by ext j; fin_cases j <;> simp [P, dodA, dodB, h0, h1, h2]; all_goals ring⟩
      · exact ⟨1, by ext j; fin_cases j <;> simp [P, dodA, dodB, h0, h1, h2]; all_goals ring⟩
      · exact ⟨2, by ext j; fin_cases j <;> simp [P, dodA, dodB, h0, h1, h2]; all_goals ring⟩
      · exact ⟨3, by ext j; fin_cases j <;> simp [P, dodA, dodB, h0, h1, h2]; all_goals ring⟩
      · exact ⟨4, by ext j; fin_cases j <;> simp [P, dodA, dodB, h0, h1, h2]; all_goals ring⟩
      · exact ⟨5, by ext j; fin_cases j <;> simp [P, dodA, dodB, h0, h1, h2]; all_goals ring⟩
      · exact ⟨6, by ext j; fin_cases j <;> simp [P, dodA, dodB, h0, h1, h2]; all_goals ring⟩
      · exact ⟨7, by ext j; fin_cases j <;> simp [P, dodA, dodB, h0, h1, h2]; all_goals ring⟩
    · have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk with rfl | rfl | rfl
      · have h0 : x 0 = 0 := g0
        have h1 := eq_or_eq_neg_of_abs_eq (show |x 1| = 1 / 2 from g1)
        have h2 := eq_or_eq_neg_of_abs_eq (show |x 2| = φ ^ 2 / 2 from g2)
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact ⟨8, by ext j; fin_cases j <;> simp [P, dodA, dodB, φ_sq, h0, h1, h2]; all_goals ring⟩
        · exact ⟨9, by ext j; fin_cases j <;> simp [P, dodA, dodB, φ_sq, h0, h1, h2]; all_goals ring⟩
        · exact ⟨10, by ext j; fin_cases j <;> simp [P, dodA, dodB, φ_sq, h0, h1, h2]; all_goals ring⟩
        · exact ⟨11, by ext j; fin_cases j <;> simp [P, dodA, dodB, φ_sq, h0, h1, h2]; all_goals ring⟩
      · have h1 : x 1 = 0 := g0
        have h2 := eq_or_eq_neg_of_abs_eq (show |x 2| = 1 / 2 from g1)
        have h0 := eq_or_eq_neg_of_abs_eq (show |x 0| = φ ^ 2 / 2 from g2)
        rcases h2 with h2 | h2 <;> rcases h0 with h0 | h0
        · exact ⟨12, by ext j; fin_cases j <;> simp [P, dodA, dodB, φ_sq, h0, h1, h2]; all_goals ring⟩
        · exact ⟨13, by ext j; fin_cases j <;> simp [P, dodA, dodB, φ_sq, h0, h1, h2]; all_goals ring⟩
        · exact ⟨14, by ext j; fin_cases j <;> simp [P, dodA, dodB, φ_sq, h0, h1, h2]; all_goals ring⟩
        · exact ⟨15, by ext j; fin_cases j <;> simp [P, dodA, dodB, φ_sq, h0, h1, h2]; all_goals ring⟩
      · have h2 : x 2 = 0 := g0
        have h0 := eq_or_eq_neg_of_abs_eq (show |x 0| = 1 / 2 from g1)
        have h1 := eq_or_eq_neg_of_abs_eq (show |x 1| = φ ^ 2 / 2 from g2)
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
        · exact ⟨16, by ext j; fin_cases j <;> simp [P, dodA, dodB, φ_sq, h0, h1, h2]; all_goals ring⟩
        · exact ⟨17, by ext j; fin_cases j <;> simp [P, dodA, dodB, φ_sq, h0, h1, h2]; all_goals ring⟩
        · exact ⟨18, by ext j; fin_cases j <;> simp [P, dodA, dodB, φ_sq, h0, h1, h2]; all_goals ring⟩
        · exact ⟨19, by ext j; fin_cases j <;> simp [P, dodA, dodB, φ_sq, h0, h1, h2]; all_goals ring⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · refine Or.inl fun j => abs_eq' (by have := φ_pos; positivity) ?_
      fin_cases j <;> simp [P, dodA, dodB] <;> ring_nf <;> simp
    · refine Or.inl fun j => abs_eq' (by have := φ_pos; positivity) ?_
      fin_cases j <;> simp [P, dodA, dodB] <;> ring_nf <;> simp
    · refine Or.inl fun j => abs_eq' (by have := φ_pos; positivity) ?_
      fin_cases j <;> simp [P, dodA, dodB] <;> ring_nf <;> simp
    · refine Or.inl fun j => abs_eq' (by have := φ_pos; positivity) ?_
      fin_cases j <;> simp [P, dodA, dodB] <;> ring_nf <;> simp
    · refine Or.inl fun j => abs_eq' (by have := φ_pos; positivity) ?_
      fin_cases j <;> simp [P, dodA, dodB] <;> ring_nf <;> simp
    · refine Or.inl fun j => abs_eq' (by have := φ_pos; positivity) ?_
      fin_cases j <;> simp [P, dodA, dodB] <;> ring_nf <;> simp
    · refine Or.inl fun j => abs_eq' (by have := φ_pos; positivity) ?_
      fin_cases j <;> simp [P, dodA, dodB] <;> ring_nf <;> simp
    · refine Or.inl fun j => abs_eq' (by have := φ_pos; positivity) ?_
      fin_cases j <;> simp [P, dodA, dodB] <;> ring_nf <;> simp
    · exact Or.inr ⟨0, by simp [P, dodA, dodB], abs_eq' (by norm_num) (Or.inl (by simp [P, dodA, dodB])),
        abs_eq' (by have := φ_pos; positivity) (Or.inl (by simp [P, dodA, dodB, φ_sq]; ring))⟩
    · exact Or.inr ⟨0, by simp [P, dodA, dodB], abs_eq' (by norm_num) (Or.inl (by simp [P, dodA, dodB])),
        abs_eq' (by have := φ_pos; positivity) (Or.inr (by simp [P, dodA, dodB, φ_sq]; ring))⟩
    · exact Or.inr ⟨0, by simp [P, dodA, dodB], abs_eq' (by norm_num) (Or.inr (by simp [P, dodA, dodB])),
        abs_eq' (by have := φ_pos; positivity) (Or.inl (by simp [P, dodA, dodB, φ_sq]; ring))⟩
    · exact Or.inr ⟨0, by simp [P, dodA, dodB], abs_eq' (by norm_num) (Or.inr (by simp [P, dodA, dodB])),
        abs_eq' (by have := φ_pos; positivity) (Or.inr (by simp [P, dodA, dodB, φ_sq]; ring))⟩
    · exact Or.inr ⟨1, by simp [P, dodA, dodB], abs_eq' (by norm_num) (Or.inl (by simp [P, dodA, dodB])),
        abs_eq' (by have := φ_pos; positivity) (Or.inl (by simp [P, dodA, dodB, φ_sq]; ring))⟩
    · exact Or.inr ⟨1, by simp [P, dodA, dodB], abs_eq' (by norm_num) (Or.inl (by simp [P, dodA, dodB])),
        abs_eq' (by have := φ_pos; positivity) (Or.inr (by simp [P, dodA, dodB, φ_sq]; ring))⟩
    · exact Or.inr ⟨1, by simp [P, dodA, dodB], abs_eq' (by norm_num) (Or.inr (by simp [P, dodA, dodB])),
        abs_eq' (by have := φ_pos; positivity) (Or.inl (by simp [P, dodA, dodB, φ_sq]; ring))⟩
    · exact Or.inr ⟨1, by simp [P, dodA, dodB], abs_eq' (by norm_num) (Or.inr (by simp [P, dodA, dodB])),
        abs_eq' (by have := φ_pos; positivity) (Or.inr (by simp [P, dodA, dodB, φ_sq]; ring))⟩
    · exact Or.inr ⟨2, by simp [P, dodA, dodB], abs_eq' (by norm_num) (Or.inl (by simp [P, dodA, dodB])),
        abs_eq' (by have := φ_pos; positivity) (Or.inl (by simp [P, dodA, dodB, φ_sq]; ring))⟩
    · exact Or.inr ⟨2, by simp [P, dodA, dodB], abs_eq' (by norm_num) (Or.inl (by simp [P, dodA, dodB])),
        abs_eq' (by have := φ_pos; positivity) (Or.inr (by simp [P, dodA, dodB, φ_sq]; ring))⟩
    · exact Or.inr ⟨2, by simp [P, dodA, dodB], abs_eq' (by norm_num) (Or.inr (by simp [P, dodA, dodB])),
        abs_eq' (by have := φ_pos; positivity) (Or.inl (by simp [P, dodA, dodB, φ_sq]; ring))⟩
    · exact Or.inr ⟨2, by simp [P, dodA, dodB], abs_eq' (by norm_num) (Or.inr (by simp [P, dodA, dodB])),
        abs_eq' (by have := φ_pos; positivity) (Or.inr (by simp [P, dodA, dodB, φ_sq]; ring))⟩

theorem dod_hc : (1 / 2) ^ 2 * (((4 : ℤ) : ℝ)) = 1 := by
  norm_num

theorem dod_chk : Chk 4 dodA dodB := by decide +kernel

theorem dod_deg : ∀ i : Fin 20, (Finset.univ.filter fun j => nb 4 dodA dodB i j = true).card = 3 := by
  decide +kernel

theorem dod_nrm : ∀ i : Fin 20, qA (dodA i) (dodB i) 0 0 = 3 ∧ qB (dodA i) (dodB i) 0 0 = 3 := by
  decide +kernel

theorem dod_sum : ∀ k, ∑ i, dodA i k = 0 ∧ ∑ i, dodB i k = 0 := by decide +kernel

/-- `dodV` has 20 points. -/
theorem dodV_ncard : dodV.ncard = 20 := by
  rw [dodV_eq]; exact ncard_range dod_hc dod_chk

/-- Two different points of `dodV` are at distance at least 1. -/
theorem dodV_min_dist : ∀ x ∈ dodV, ∀ y ∈ dodV, x ≠ y → 1 ≤ dist x y := by
  rw [dodV_eq]; exact min_dist_range dod_hc dod_chk

/-- Every point of `dodV` has exactly 3 points of `dodV` at distance 1. -/
theorem dodV_nbr : ∀ x ∈ dodV, {y | y ∈ dodV ∧ dist x y = 1}.ncard = 3 := by
  rw [dodV_eq]; exact nbr_range dod_hc dod_chk dod_deg

/-- All points of `dodV` are at the same distance from the origin. -/
theorem dodV_norm : ∀ x ∈ dodV, ‖x‖ ^ 2 = 3 * φ ^ 2 / 4 := by
  rw [dodV_eq]
  intro x hx
  rw [norm_range dod_nrm x hx]
  rw [φ_sq]; push_cast; ring

/-- The sum of the points of `dodV` is 0 (the centroid is the origin). -/
theorem dodV_centroid : ∑ᶠ x ∈ dodV, x = 0 := by
  rw [dodV_eq]; exact centroid_range dod_hc dod_chk dod_sum

theorem dod_pairs : ∀ k : Fin 3, ∃ i j : Fin 20, i ≠ j ∧ ∀ l, l ≠ k → dodA i l = dodA j l ∧ dodB i l = dodB j l := by
  decide +kernel

/-- The solid `dod` has nonempty interior. -/
theorem dod_interior : (interior dod).Nonempty := by
  rw [dod, dodV_eq]; exact interior_range dod_hc dod_chk dod_pairs

end

end PackLean.Formal.SpecSound
