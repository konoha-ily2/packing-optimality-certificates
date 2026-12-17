import p4_simplex_walls_1217_astra
import p4_packing_inballs_1217_astra
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases

namespace TetraSix
open scoped InnerProductSpace
open P4SimplexWalls

private theorem major {a b c d u v w z : ℝ}
    (ab : a ≥ b) (bc : b ≥ c) (cd : c ≥ d)
    (ha : a ≤ u) (hb : a+b ≤ u+v) (hd : z ≤ d)
    (hs : a+b+c+d = 0) (ht : u+v+w+z = 0) :
    a^2+b^2+c^2+d^2 ≤ u^2+v^2+w^2+z^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ab),
    mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr bc),
    mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr cd),
    congrArg (fun x : ℝ => x*c) (hs.trans ht.symm),
    sq_nonneg (a-u), sq_nonneg (b-v), sq_nonneg (c-w), sq_nonneg (d-z)]

private theorem corner {a b c d s : ℝ}
    (ab : a ≥ b) (bc : b ≥ c) (cd : c ≥ d)
    (ha : a ≤ 4*s) (hb : a+b ≤ 4*s) (hd : -4*s ≤ d)
    (span : a-d ≤ 7*s) (hs : a+b+c+d = 0) :
    a^2+b^2+c^2+d^2 ≤ 26*s^2 := by
  by_cases h : a ≤ 3*s
  · have m := major ab bc cd h (v := s) (w := 0) (by linarith) hd hs (by ring)
    linarith
  · have m := major ab bc cd (le_refl a) (v := 4*s-a) (w := 3*s-a)
      (z := a-7*s) (by linarith) (by linarith) hs (by ring)
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr ha)]

def Cell (s : ℝ) (x : Fin 4 → ℝ) : Option (Fin 4) → Prop
  | none => ∀ i, x i ≤ 3*s
  | some i => 3*s ≤ x i ∧ ∀ j, x j ≤ x i

theorem cover (s : ℝ) (x : Fin 4 → ℝ) : ∃ t, Cell s x t := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  rcases le_total (x i) (3*s) with h | h
  · exact ⟨none, fun j => (hi j (Finset.mem_univ _)).trans h⟩
  · exact ⟨some i,h,fun j => hi j (Finset.mem_univ _)⟩

set_option maxHeartbeats 1000000 in
theorem diameter {s : ℝ} {x y : Fin 4 → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (sx : ∑ i, x i = 7*s) (sy : ∑ i, y i = 7*s)
    {t : Option (Fin 4)} (cx : Cell s x t) (cy : Cell s y t) :
    ∑ i, (x i-y i)^2 ≤ 26*s^2 := by
  let f := fun i => x i-y i
  let e := Tuple.sortDesc f
  have hm : Antitone (f ∘ e) := Tuple.antitone_sortDesc f
  have ab := hm (show (0 : Fin 4) ≤ 1 by decide)
  have bc := hm (show (1 : Fin 4) ≤ 2 by decide)
  have cd := hm (show (2 : Fin 4) ≤ 3 by decide)
  rw [← Equiv.sum_comp e (fun i => (x i-y i)^2), Fin.sum_univ_four]
  rw [← Equiv.sum_comp e x, Fin.sum_univ_four] at sx
  rw [← Equiv.sum_comp e y, Fin.sum_univ_four] at sy
  simp only [Function.comp_apply, f] at ab bc cd
  have x0 := hx (e 0)
  have x1 := hx (e 1)
  have x2 := hx (e 2)
  have x3 := hx (e 3)
  have y0 := hy (e 0)
  have y1 := hy (e 1)
  have y2 := hy (e 2)
  have y3 := hy (e 3)
  cases t with
  | none =>
    have m := major ab bc cd (u := 3*s) (v := 2*s) (w := -2*s) (z := -3*s)
      (by linarith [cx (e 0)]) (by linarith [cx (e 0),cx (e 1),cy (e 2),cy (e 3)])
      (by linarith [cy (e 3)]) (by linarith) (by ring)
    linarith
  | some i =>
    obtain ⟨j,rfl⟩ := e.surjective i
    obtain ⟨lx,mx⟩ := cx
    obtain ⟨ly,my⟩ := cy
    have m0 := mx (e 0)
    have m3 := my (e 3)
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    apply corner ab bc cd
    all_goals rcases hj with rfl|rfl|rfl|rfl <;> linarith

abbrev Space := EuclideanSpace ℝ (Fin 3)
noncomputable def coord (v : Fin 4 → Space) (s : ℝ) (p : Space) (i : Fin 4) :=
  7 * ((s + 3*⟪v i,p⟫_ℝ)/4)

theorem metric (v : Fin 4 → Space) (hv : Gram 3 v) (s : ℝ) (p q : Space) :
    ∑ i, (coord v s p i - coord v s q i)^2 = 147/4 * ‖p-q‖^2 := by
  have recn (u : Space) := weight_reconstruct_on_span (d := 3) (by decide) hv
    (x := u) (by rw [euclidean_span_top (by decide) hv]; trivial)
  have h := congrArg (fun z : Space => ⟪z,p-q⟫_ℝ) (congrArg₂ (· - ·) (recn p) (recn q))
  change ⟪_,p-q⟫_ℝ = ⟪p-q,p-q⟫_ℝ at h
  rw [real_inner_self_eq_norm_sq, inner_sub_left, sum_inner, sum_inner,
    ← Finset.sum_sub_distrib] at h
  rw [← h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_left, real_inner_smul_left, inner_sub_right]
  norm_num [coord, weight]
  ring

theorem packing {n : ℕ} (hn : 6 ≤ n) {a r : ℝ} (hr : 0 < r)
    (v : Fin 4 → Space) (hv : Gram 3 v)
    (K : Set Space) (z : Space) (g : Fin n → Space ≃ᵃⁱ[ℝ] Space)
    (hin : Metric.closedBall z r ⊆ K)
    (hfit : ∀ i, g i '' K ⊆ {x | ∀ j, ⟪-v j,x⟫_ℝ ≤ a})
    (hdis : ∀ i j, i ≠ j → Disjoint (interior (g i '' K)) (interior (g j '' K))) :
    1 + 7 / Real.sqrt 78 ≤ a/r := by
  have hvn (j : Fin 4) : ‖-v j‖ = 1 := by
    rw [norm_neg]
    have h := hv.1 j
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (v j)]
  obtain ⟨sep,wall⟩ := P4PackingInballs.packing_inball_centers hin hr.le g hfit hdis
    (fun j => -v j) (fun _ => a) hvn (fun _ hx => hx)
  let s := 3*(a-r)
  let x := fun i => coord v s (g i z)
  have pos (i : Fin n) (j : Fin 4) : 0 ≤ x i j := by
    have h := wall i j
    rw [inner_neg_left] at h
    dsimp [x,coord,s]
    linarith
  have sm (i : Fin n) : ∑ j, x i j = 7*s := by
    have h := weight_sum (d := 3) (by decide) hv (g i z)
    change ∑ j : Fin 4, weight v (g i z) j = 1 at h
    rw [Fin.sum_univ_four] at h
    norm_num [weight] at h
    simp only [x, coord, Fin.sum_univ_four]
    linarith
  choose label member using fun i => cover s (x i)
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt label (by simp; omega)
  have hd := diameter (pos i) (pos j) (sm i) (sm j) (member i) (eq.symm ▸ member j)
  unfold x at hd
  rw [metric v hv] at hd
  have hs : 0 ≤ s := by
    have h := Finset.sum_nonneg (s := Finset.univ) (fun k _ => pos i k)
    rw [sm] at h
    linarith
  have hh := sep i j ne
  rw [dist_eq_norm] at hh
  have bound : 49*r^2 ≤ 78*(a-r)^2 := by
    unfold s at hd
    nlinarith [sq_le_sq₀ (by positivity : 0 ≤ 2*r) (norm_nonneg _) |>.mpr hh]
  have hp : 0 < Real.sqrt 78 := by positivity
  apply (le_div_iff₀ hr).2
  rw [add_mul, one_mul, div_mul_eq_mul_div, add_comm, ← le_sub_iff_add_le, div_le_iff₀ hp]
  unfold s at hs
  have ha : 0 ≤ a-r := by linarith
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 78)]
  linarith

#print axioms TetraSix.packing
end TetraSix

namespace TetraSix
open scoped InnerProductSpace
open P4SimplexWalls

def rows : Fin 6 → Fin 4 → ℤ :=
  ![![7,0,0,0], ![0,7,0,0], ![0,0,7,0], ![0,0,0,7], ![3,3,1,0], ![0,1,3,3]]

set_option maxHeartbeats 2000000 in
private theorem dataOK :
    (∀ i j, 0 ≤ rows i j) ∧ (∀ i, ∑ j, rows i j = 7) ∧
    (∀ i k, i ≠ k → 26 ≤ ∑ j, (rows i j - rows k j)^2) := by decide

theorem six_centres (v : Fin 4 → Space) (hv : Gram 3 v) :
    ∃ p : Fin 6 → Space, (∀ i j, ⟪-v j,p i⟫_ℝ ≤ 7 / Real.sqrt 78) ∧
      ∀ i k, i ≠ k → 2 ≤ dist (p i) (p k) := by
  let s := 21 / Real.sqrt 78
  have hs : 0 < s := by unfold s; positivity
  have hs2 : 26*s^2 = 147 := by
    unfold s
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 78)]
    norm_num
  let w := fun i j => (rows i j : ℝ)/7
  let u := fun i => ∑ j, w i j • v j
  let p := fun i => s • u i
  have hc (i j) : coord v s (p i) j = s * rows i j := by
    have hw : ∑ j, w i j = 1 := by
      unfold w
      rw [← Finset.sum_div, ← Int.cast_sum, dataOK.2.1]
      norm_num
    have h := weight_unique (d := 3) (by decide) hv (u i) (w i) hw rfl j
    norm_num [w,weight] at h
    unfold coord p
    rw [real_inner_smul_right]
    linarith only [congrArg (fun a : ℝ => s*a) h]
  refine ⟨p, ?_, ?_⟩
  · intro i j
    have h : 0 ≤ coord v s (p i) j := by
      rw [hc]
      exact mul_nonneg hs.le (by exact_mod_cast dataOK.1 i j)
    unfold coord s at h
    rw [inner_neg_left]
    rw [show (21:ℝ) / Real.sqrt 78 = 3*(7 / Real.sqrt 78) by ring] at h
    linarith
  · intro i k ne
    have h : (26:ℝ) ≤ ∑ j, ((rows i j : ℝ) - rows k j)^2 := by
      exact_mod_cast dataOK.2.2 i k ne
    have m := metric v hv s (p i) (p k)
    simp_rw [hc, ← mul_sub, mul_pow, ← Finset.mul_sum] at m
    rw [dist_eq_norm]
    nlinarith only [m, mul_le_mul_of_nonneg_left h (sq_nonneg s), hs2,
      norm_nonneg (p i - p k)]

#print axioms TetraSix.six_centres
end TetraSix
