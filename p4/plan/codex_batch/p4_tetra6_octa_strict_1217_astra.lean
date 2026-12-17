import p4_tetra6_cell_equality_1217_astra
import p4_tetra6_octa_geometry_1217_astra

namespace TetraSixStrict
open scoped InnerProductSpace BigOperators
open P4SimplexWalls TetraSixEquality

/- In the normalized six-centre equality case there is a tangent pair:
an apex centre with coordinate zero at a certain wall, and a centre whose
coordinate at that same wall is 3S. -/
set_option maxHeartbeats 1000000 in
theorem critical_centres_forbidden_pair {s : ℝ} (hs : 0 < s)
    (x : Fin 6 → Fin 4 → ℝ) (xp : ∀ n i, 0 ≤ x n i)
    (xs : ∀ n, ∑ i,x n i=7*s) (hd : ∀ n m, n ≠ m → TetraSixEquality.Sep s (x n) (x m)) :
    ∃ p q j, p ≠ q ∧ x p j=0 ∧ x q j=3*s ∧ ∑ i,(x p i-x q i)^2=26*s^2 := by
  classical
  have H (k : Fin 6) : ∃ t : Option (Fin 4), TetraSix.Cell s (x k) t ∧
      (t=none ↔ IsInner s (x k)) := by
    by_cases z : IsInner s (x k)
    · exact ⟨none,z,by simp [z]⟩
    · obtain ⟨t,ht⟩ := TetraSix.cover s (x k)
      cases t with
      | none => exact False.elim (z ht)
      | some i => exact ⟨some i,ht,by simp [z]⟩
  choose f hf hnone using H
  have same_none (j k : Fin 6) (jk : j ≠ k) (eq : f j=f k) : f j=none := by
    cases c : f j with
    | none => rfl
    | some i =>
      have c' : f k=some i := eq.symm.trans c
      have A : TetraSix.Cell s (x j) (some i) := c ▸ hf j
      have B : TetraSix.Cell s (x k) (some i) := c' ▸ hf k
      rcases outer_pair hs (xp j) (xp k) (xs j) (xs k) A B (hd j k jk) with u | u
      · have e := c'.symm.trans ((hnone k).2 u.2); simp at e
      · have e := c.symm.trans ((hnone j).2 u.2); simp at e
  obtain ⟨p,q,pq,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by decide)
  have pn : f p=none := same_none p q pq eq
  have qn : f q=none := eq.symm.trans pn
  have pH := (hnone p).1 pn
  have qH := (hnone q).1 qn
  obtain ⟨P⟩ := inner_pair (xp p) (xp q) (xs p) (xs q) pH qH (hd p q pq)
  have no_third (k : Fin 6) (pk : p ≠ k) (qk : q ≠ k) (kn : f k=none) : False := by
    have kH := (hnone k).1 kn
    obtain ⟨A⟩ := inner_pair (xp p) (xp k) (xs p) (xs k) pH kH (hd p k pk)
    obtain ⟨B⟩ := inner_pair (xp q) (xp k) (xs q) (xs k) qH kH (hd q k qk)
    let j := P.perm 0
    rcases inner_pair_cover B j with z | z
    · exact inner_pair_not_both hs P j ⟨P.x0,z⟩
    · exact inner_pair_not_both hs A j ⟨P.x0,z⟩
  have only₂ (k : Fin 6) (hp : k ≠ p) (hn : f k=none) : k=q := by
    by_contra hq
    exact no_third k hp.symm (fun e => hq e.symm) hn
  let tag : Fin 6 → Option (Option (Fin 4)) := fun k =>
    if k=p then none else some (f k)
  have inj : Function.Injective tag := by
    intro j k e
    by_cases hj : j=p <;> by_cases hk : k=p
    · exact hj.trans hk.symm
    · simp [tag,hj,hk] at e
    · simp [tag,hj,hk] at e
    · simp only [tag,ite_eq_right hj,ite_eq_right hk,Option.some.injEq] at e
      by_contra jk
      have jn := same_none j k jk e
      exact jk ((only₂ j hj jn).trans (only₂ k hk (e.symm.trans jn)).symm)
  have surj : Function.Surjective tag := by
    by_contra h
    have v := Fintype.card_lt_of_injective_not_surjective tag inj h
    norm_num at v
  let i : Fin 4 := 0
  obtain ⟨u,hu⟩ := surj (some (some i))
  have un : f u=some i := by
    by_cases hup : u=p
    · simp [tag,hup] at hu
    · simpa only [tag,ite_eq_right hup,Option.some.injEq] using hu
  have ucell : TetraSix.Cell s (x u) (some i) := un ▸ hf u
  obtain ⟨w,wn,w3,j,ji,wj⟩ : ∃ w, f w=none ∧ x w i=3*s ∧ ∃ j, j ≠ i ∧ x w j=3*s := by
    rcases inner_pair_cover P i with h | h
    · exact ⟨p,pn,h,(inner_pair_two hs P i).1 h⟩
    · exact ⟨q,qn,h,(inner_pair_two hs P i).2 h⟩
  have une : u ≠ w := by
    intro q
    rw [q,wn] at un
    simp at un
  have wH := (hnone w).1 wn
  have wcell : TetraSix.Cell s (x w) (some i) := ⟨w3.ge,fun j => (wH j).trans w3.ge⟩
  have ap : Apex s (x u) i := by
    rcases outer_pair hs (xp u) (xp w) (xs u) (xs w) ucell wcell (hd u w une) with a | a
    · exact a.1
    · exact False.elim (by have k := a.1.1; linarith only [k,w3,hs])
  refine ⟨u,w,j,une,ap.2 j ji,wj,le_antisymm ?_ (hd u w une)⟩
  exact TetraSix.diameter (xp u) (xp w) (xs u) (xs w) ucell wcell

/- Every actual placement of six or more inradius-one regular octahedra fits
only at a strictly larger inradius than the six-ball threshold. -/
set_option maxHeartbeats 1000000 in
theorem strictly_larger_at_every_placement {n : ℕ} (hn : 6 ≤ n)
    (v : Fin 4 → E) (hv : Gram 3 v) (a : ℝ)
    (g : Fin n → E ≃ᵃⁱ[ℝ] E)
    (hfit : ∀ i, g i '' K ⊆ {x | ∀ j, ⟪-v j,x⟫_ℝ ≤ a})
    (hdis : ∀ i j, i ≠ j → Disjoint (interior (g i '' K)) (interior (g j '' K))) :
    1 + 7 / Real.sqrt 78 < a := by
  have bK : Metric.closedBall (0:E) 1 ⊆ K := P4CrosspolyBody.closedBall_subset 3
  have low := TetraSix.packing hn (show 0 < (1:ℝ) by norm_num) v hv K 0 g bK hfit hdis
  rw [div_one] at low
  apply lt_of_le_of_ne low
  intro hae
  let h : Fin 6 → E ≃ᵃⁱ[ℝ] E := fun i => g (Fin.castLE hn i)
  have hd (i j : Fin 6) (ne : i ≠ j) :
      Disjoint (interior (h i '' K)) (interior (h j '' K)) := by
    apply hdis
    exact fun e => ne (Fin.ext (congrArg (fun a : Fin n => a.val) e))
  have hu (j : Fin 4) : ‖-v j‖ = 1 := by
    have q := hv.1 j
    rw [real_inner_self_eq_norm_sq] at q
    rw [norm_neg]
    nlinarith only [q,norm_nonneg (v j)]
  obtain ⟨ssep,sfit⟩ := P4PackingInballs.packing_inball_centers bK (by norm_num) h
    (fun i => hfit (Fin.castLE hn i)) hd (fun j => -v j) (fun _ => a) hu
    (fun _ hx => hx)
  let s := 3*(a-1)
  have hr : 0 < Real.sqrt (78:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hs : 0 < s := by
    dsimp only [s]
    rw [← hae]
    linarith only [div_pos (by norm_num : 0 < (7:ℝ)) hr]
  have hsq : s^2=147/26 := by
    dsimp only [s]
    rw [← hae]
    ring_nf
    field_simp [hr.ne']
    nlinarith only [Real.sq_sqrt (by norm_num : 0 ≤ (78:ℝ))]
  let x := fun i => TetraSix.coord v s (h i 0)
  have xp (i : Fin 6) (j : Fin 4) : 0 ≤ x i j := by
    have q := sfit i j
    rw [inner_neg_left] at q

    dsimp [x,TetraSix.coord,s]
    linarith only [q]
  have xs (i : Fin 6) : ∑ j,x i j=7*s := by
    have q := weight_sum (d:=3) (by decide) hv (h i 0)
    change ∑ j : Fin 4, weight v (h i 0) j=1 at q
    rw [Fin.sum_univ_four] at q
    norm_num [weight] at q
    simp only [x,TetraSix.coord,Fin.sum_univ_four]
    linarith only [q]
  have xsep (i j : Fin 6) (ne : i ≠ j) : TetraSixEquality.Sep s (x i) (x j) := by
    unfold TetraSixEquality.Sep x
    rw [TetraSix.metric v hv]
    have q := ssep i j ne
    rw [dist_eq_norm] at q
    norm_num at q
    nlinarith only [hsq,(sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 2) (norm_nonneg _)).2 q]
  obtain ⟨p,q,j,npq,hzero,hthree,heq⟩ := critical_centres_forbidden_pair hs x xp xs xsep
  unfold x at heq
  rw [TetraSix.metric v hv] at heq
  have hsep : dist (h p 0) (h q 0)=2 := by
    rw [dist_eq_norm]
    have b : ‖h p 0-h q 0‖^2=4 := by nlinarith only [heq,hsq]
    nlinarith only [b,norm_nonneg (h p 0-h q 0)]
  exact no_vertex_inner_contact v hv a hae.symm (h p) (h q) j
    (fun z hz => hfit (Fin.castLE hn p) hz j) (hd p q npq) hsep hzero hthree

#print axioms critical_centres_forbidden_pair
#print axioms strictly_larger_at_every_placement
end TetraSixStrict
