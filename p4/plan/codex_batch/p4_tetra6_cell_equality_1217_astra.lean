import p4_tetra_bound_1217

namespace TetraSixEquality
open scoped BigOperators

def IsInner (s : ℝ) (x : Fin 4 → ℝ) := ∀ j, x j ≤ 3*s
def Apex (s : ℝ) (x : Fin 4 → ℝ) (i : Fin 4) :=
  x i = 7*s ∧ ∀ j, j ≠ i → x j = 0
def Sep (s : ℝ) (x y : Fin 4 → ℝ) := 26*s^2 ≤ ∑ j, (x j-y j)^2

private theorem major_rigid {a b c d u v w z : ℝ}
    (ab : a ≥ b) (bc : b ≥ c) (cd : c ≥ d)
    (ha : a ≤ u) (hb : a+b ≤ u+v) (hd : z ≤ d)
    (hs : a+b+c+d = 0) (ht : u+v+w+z = 0)
    (hh : u^2+v^2+w^2+z^2 ≤ a^2+b^2+c^2+d^2) :
    a=u ∧ b=v ∧ c=w ∧ d=z := by
  have h : (a-u)^2+(b-v)^2+(c-w)^2+(d-z)^2 ≤ 0 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ab),
      mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr bc),
      mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr cd),
      congrArg (fun x : ℝ => x*c) (hs.trans ht.symm), hh]
  have qa : (a-u)^2 = 0 := by nlinarith only [h,sq_nonneg (a-u),sq_nonneg (b-v),sq_nonneg (c-w),sq_nonneg (d-z)]
  have qb : (b-v)^2 = 0 := by nlinarith only [h,sq_nonneg (a-u),sq_nonneg (b-v),sq_nonneg (c-w),sq_nonneg (d-z)]
  have qc : (c-w)^2 = 0 := by nlinarith only [h,sq_nonneg (a-u),sq_nonneg (b-v),sq_nonneg (c-w),sq_nonneg (d-z)]
  have qd : (d-z)^2 = 0 := by nlinarith only [h,sq_nonneg (a-u),sq_nonneg (b-v),sq_nonneg (c-w),sq_nonneg (d-z)]
  exact ⟨by nlinarith only [qa],by nlinarith only [qb],
    by nlinarith only [qc],by nlinarith only [qd]⟩

private theorem major_bound {a b c d u v w z : ℝ}
    (ab : a ≥ b) (bc : b ≥ c) (cd : c ≥ d)
    (ha : a ≤ u) (hb : a+b ≤ u+v) (hd : z ≤ d)
    (hs : a+b+c+d = 0) (ht : u+v+w+z = 0) :
    a^2+b^2+c^2+d^2 ≤ u^2+v^2+w^2+z^2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ab),
    mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr bc),
    mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr cd),
    congrArg (fun x : ℝ => x*c) (hs.trans ht.symm),
    sq_nonneg (a-u),sq_nonneg (b-v),sq_nonneg (c-w),sq_nonneg (d-z)]

private theorem end_eq {a b c d s : ℝ}
    (ab : a ≥ b) (bc : b ≥ c) (cd : c ≥ d)
    (ha : a ≤ 4*s) (hb : a+b ≤ 4*s) (hd : -4*s ≤ d)
    (span : a-d ≤ 7*s) (hs : a+b+c+d = 0)
    (hh : 26*s^2 ≤ a^2+b^2+c^2+d^2) : a=4*s ∨ d=-4*s := by
  by_cases h : a ≤ 3*s
  · right
    exact (major_rigid ab bc cd h (v:=s) (w:=0) (by linarith) hd hs
      (by ring) (by nlinarith only [hh])).2.2.2
  · have hb' : a+b ≤ a+(4*s-a) := by linarith only [hb]
    have hd' : a-7*s ≤ d := by linarith only [span]
    have ht : a+(4*s-a)+(3*s-a)+(a-7*s)=0 := by ring
    have m := major_bound ab bc cd (le_refl a) hb' hd' hs ht
    have k : (a-3*s)*(4*s-a)=0 := by
      apply le_antisymm
      · nlinarith only [m,hh]
      · exact mul_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h))) (sub_nonneg.mpr ha)
    rcases mul_eq_zero.mp k with q | q
    · exfalso
      apply h
      linarith only [q]
    · left
      linarith only [q]

private theorem coord_pair_sum {s : ℝ} {x : Fin 4 → ℝ}
    (hx : ∀ i, 0 ≤ x i) (sx : ∑ i,x i=7*s) {i j : Fin 4} (hij : i ≠ j) :
    x i+x j ≤ 7*s := by
  rw [← sx,← Finset.sum_pair hij]
  exact Finset.sum_le_sum_of_subset_of_nonneg (by simp) (fun k _ _ => hx k)

private theorem coord_le_sum {s : ℝ} {x : Fin 4 → ℝ}
    (hx : ∀ i, 0 ≤ x i) (sx : ∑ i,x i=7*s) (i : Fin 4) :
    x i ≤ 7*s := by
  rw [← sx]
  exact Finset.single_le_sum (fun k _ => hx k) (Finset.mem_univ i)

private theorem outer_side {s : ℝ} (hp : 0 < s) {x y : Fin 4 → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (sx : ∑ i,x i=7*s)
    {i k : Fin 4} (cx : TetraSix.Cell s x (some i)) (cy : TetraSix.Cell s y (some i))
    (he : x k-y k=4*s) : Apex s x i ∧ IsInner s y := by
  have hk : k=i := by
    by_contra e
    have p := coord_pair_sum hx sx e
    linarith only [p,cx.2 k,hy k,he,hp]
  subst k
  have ei : x i = 7*s := by linarith only [he,cy.1,coord_le_sum hx sx i]
  refine ⟨⟨ei,fun j hj => ?_⟩,fun j => ?_⟩
  · linarith only [coord_pair_sum hx sx hj,ei,hx j]
  · linarith only [ei,he,cy.2 j]

set_option maxHeartbeats 1000000 in
theorem outer_pair {s : ℝ} (hp : 0 < s) {x y : Fin 4 → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (sx : ∑ i,x i=7*s) (sy : ∑ i,y i=7*s)
    {i : Fin 4} (cx : TetraSix.Cell s x (some i)) (cy : TetraSix.Cell s y (some i))
    (hsep : Sep s x y) :
    (Apex s x i ∧ IsInner s y) ∨ (Apex s y i ∧ IsInner s x) := by
  let f := fun i => x i-y i
  let e := Tuple.sortDesc f
  have hm : Antitone (f ∘ e) := Tuple.antitone_sortDesc f
  have ab := hm (show (0:Fin 4) ≤ 1 by decide)
  have bc := hm (show (1:Fin 4) ≤ 2 by decide)
  have cd := hm (show (2:Fin 4) ≤ 3 by decide)
  simp only [Function.comp_apply,f] at ab bc cd
  unfold Sep at hsep
  rw [← Equiv.sum_comp e (fun i => (x i-y i)^2),Fin.sum_univ_four] at hsep
  have sx' := sx
  have sy' := sy
  rw [← Equiv.sum_comp e x,Fin.sum_univ_four] at sx'
  rw [← Equiv.sum_comp e y,Fin.sum_univ_four] at sy'
  have x0 := hx (e 0)
  have x1 := hx (e 1)
  have x2 := hx (e 2)
  have x3 := hx (e 3)
  have y0 := hy (e 0)
  have y1 := hy (e 1)
  have y2 := hy (e 2)
  have y3 := hy (e 3)
  obtain ⟨j,rfl⟩ := e.surjective i
  have lx := cx.1
  have mx := cx.2
  have ly := cy.1
  have my := cy.2
  have m0 := mx (e 0)
  have m3 := my (e 3)
  have hj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  have ee : x (e 0)-y (e 0)=4*s ∨ x (e 3)-y (e 3) = -4*s := by
    apply end_eq ab bc cd
    all_goals rcases hj with rfl | rfl | rfl | rfl <;> linarith
  rcases ee with q | q
  · exact Or.inl (outer_side hp hx hy sx cx cy q)
  · exact Or.inr (outer_side hp hy hx sy cy cx (by linarith only [q]))

structure InnerPair (s : ℝ) (x y : Fin 4 → ℝ) where
  perm : Equiv.Perm (Fin 4)
  x0 : x (perm 0)=3*s
  y0 : y (perm 0)=0
  x1 : x (perm 1)=3*s
  y1 : y (perm 1)=s
  x2 : x (perm 2)=s
  y2 : y (perm 2)=3*s
  x3 : x (perm 3)=0
  y3 : y (perm 3)=3*s

set_option maxHeartbeats 1000000 in
theorem inner_pair {s : ℝ} {x y : Fin 4 → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (sx : ∑ i,x i=7*s) (sy : ∑ i,y i=7*s)
    (cx : IsInner s x) (cy : IsInner s y) (hsep : Sep s x y) :
    Nonempty (InnerPair s x y) := by
  let f := fun i => x i-y i
  let e := Tuple.sortDesc f
  have hm : Antitone (f ∘ e) := Tuple.antitone_sortDesc f
  have ab := hm (show (0:Fin 4) ≤ 1 by decide)
  have bc := hm (show (1:Fin 4) ≤ 2 by decide)
  have cd := hm (show (2:Fin 4) ≤ 3 by decide)
  simp only [Function.comp_apply,f] at ab bc cd
  unfold Sep at hsep
  rw [← Equiv.sum_comp e (fun i => (x i-y i)^2),Fin.sum_univ_four] at hsep
  rw [← Equiv.sum_comp e x,Fin.sum_univ_four] at sx
  rw [← Equiv.sum_comp e y,Fin.sum_univ_four] at sy
  have hv := major_rigid ab bc cd (u:=3*s) (v:=2*s) (w:= -2*s) (z:= -3*s)
    (by linarith only [cx (e 0),hy (e 0)])
    (by linarith only [cx (e 0),cx (e 1),cy (e 2),cy (e 3),sy])
    (by linarith only [hx (e 3),cy (e 3)])
    (by linarith only [sx,sy]) (by ring) (by nlinarith only [hsep])
  rcases hv with ⟨a,b,c,d⟩
  have x0 : x (e 0)=3*s := by linarith only [a,cx (e 0),hy (e 0)]
  have y0 : y (e 0)=0 := by linarith only [a,x0]
  have y3 : y (e 3)=3*s := by linarith only [d,cy (e 3),hx (e 3)]
  have x3 : x (e 3)=0 := by linarith only [d,y3]
  have x1 : x (e 1)=3*s := by linarith only [sx,x0,x3,cx (e 1),cy (e 2),c]
  have x2 : x (e 2)=s := by linarith only [sx,x0,x1,x3]
  refine ⟨⟨e,x0,y0,x1,?_,x2,?_,x3,y3⟩⟩
  · linarith only [b,x1]
  · linarith only [c,x2]

theorem inner_pair_cover {s : ℝ} {x y : Fin 4 → ℝ}
    (h : InnerPair s x y) (j : Fin 4) :
    x j = 3*s ∨ y j = 3*s := by
  obtain ⟨i,rfl⟩ := h.perm.surjective j
  fin_cases i
  · exact Or.inl h.x0
  · exact Or.inl h.x1
  · exact Or.inr h.y2
  · exact Or.inr h.y3

theorem inner_pair_not_both {s : ℝ} (hp : 0 < s) {x y : Fin 4 → ℝ}
    (h : InnerPair s x y) (j : Fin 4) :
    ¬ (x j = 3*s ∧ y j = 3*s) := by
  obtain ⟨i,rfl⟩ := h.perm.surjective j
  rintro ⟨a,b⟩
  fin_cases i
  · change y (h.perm 0) = _ at b; linarith only [h.y0,b,hp]
  · change y (h.perm 1) = _ at b; linarith only [h.y1,b,hp]
  · change x (h.perm 2) = _ at a; linarith only [h.x2,a,hp]
  · change x (h.perm 3) = _ at a; linarith only [h.x3,a,hp]

theorem inner_pair_two {s : ℝ} (hp : 0 < s) {x y : Fin 4 → ℝ}
    (h : InnerPair s x y) (j : Fin 4) :
    (x j=3*s → ∃ k, k ≠ j ∧ x k=3*s) ∧
    (y j=3*s → ∃ k, k ≠ j ∧ y k=3*s) := by
  obtain ⟨i,rfl⟩ := h.perm.surjective j
  have h01 : h.perm 0 ≠ h.perm 1 := fun q => (by decide : (0:Fin 4) ≠ 1) (h.perm.injective q)
  have h23 : h.perm 2 ≠ h.perm 3 := fun q => (by decide : (2:Fin 4) ≠ 3) (h.perm.injective q)
  fin_cases i
  · exact ⟨fun _ => ⟨h.perm 1,Ne.symm h01,h.x1⟩,fun a => by change y (h.perm 0) = _ at a; linarith only [a,h.y0,hp]⟩
  · exact ⟨fun _ => ⟨h.perm 0,h01,h.x0⟩,fun a => by change y (h.perm 1) = _ at a; linarith only [a,h.y1,hp]⟩
  · exact ⟨fun a => by change x (h.perm 2) = _ at a; linarith only [a,h.x2,hp],fun _ => ⟨h.perm 3,Ne.symm h23,h.y3⟩⟩
  · exact ⟨fun a => by change x (h.perm 3) = _ at a; linarith only [a,h.x3,hp],fun _ => ⟨h.perm 2,h23,h.y2⟩⟩

#print axioms outer_pair
#print axioms inner_pair
#print axioms inner_pair_cover
#print axioms inner_pair_not_both
#print axioms inner_pair_two
end TetraSixEquality
