import PackLean.TS1.Cyl8FreePair
import PackLean.TS1.Cyl8FreeRay
import PackLean.TS1.Cyl8TwoInward

/-! At the CYL8 equality side, the two cylinder axes must coincide as
coordinate directions, not merely be axis-parallel individually. -/
namespace PackLean.TS1
open Real PackLean.Formal PackLean.NS5L
open scoped Pointwise
noncomputable section

private theorem cyl8_boundary_motion {K : Set E3} {ρ L : ℝ} (hρ : 0 < ρ)
    (hL : (1+1/√2)*ρ < L)
    (hcyl : ∀ x : E3, x 0^2+x 1^2 ≤ ρ^2 → |x 2| ≤ L/2 → x ∈ K)
    (g : Motion) (hg : g '' K ⊆ (2*((1+1/√2)*ρ)) • cube)
    (hnot : (0:E3) ∉ interior (g '' K)) :
    cyl8Radial (fun i => rotMat g i 2) (fun i => g 0 i) = ρ := by
  obtain ⟨ha,hr,_⟩ := cyl8_motion_endpoint_rigid hρ hL hcyl g hg
  rcases lt_or_eq_of_le hr with h | h
  · exfalso
    apply hnot
    apply cyl8_point_mem_interior hcyl
    · simpa only [PiLp.zero_apply,sub_zero] using ha
    · have hpos : 0 ≤ cyl8Radial (fun i => rotMat g i 2) (fun i => g 0 i) := by
        unfold cyl8Radial
        positivity
      have hp := pow_lt_pow_left₀ h hpos (by decide : (2:ℕ) ≠ 0)
      simpa only [PiLp.zero_apply,sub_zero] using hp
  · exact h

theorem cyl8_pair_normals {K : Set E3} {ρ L : ℝ} (hρ : 0 < ρ)
    (hL : (1+1/√2)*ρ < L) (hconv : Convex ℝ K)
    (hcyl : ∀ x : E3, x 0^2+x 1^2 ≤ ρ^2 → |x 2| ≤ L/2 → x ∈ K)
    (g h : Motion) (hg : g '' K ⊆ (2*((1+1/√2)*ρ)) • cube)
    (hh : h '' K ⊆ (2*((1+1/√2)*ρ)) • cube)
    (hdis : Disjoint (interior (g '' K)) (interior (h '' K))) :
    let a := fun i => rotMat g i 2
    let b := fun i => rotMat h i 2
    let c := fun i => g 0 i
    let d := fun i => h 0 i
    cyl8Radial a c = ρ ∧ cyl8Radial b d = ρ ∧
      (∀ i, cyl8Project a c i = -(cyl8Project b d i)) := by
  let a := fun i => rotMat g i 2
  let b := fun i => rotMat h i 2
  let c := fun i => g 0 i
  let d := fun i => h 0 i
  let U := cyl8Project a c
  let V := cyl8Project b d
  change cyl8Radial a c = ρ ∧ cyl8Radial b d = ρ ∧ (∀ i, U i= -(V i))
  have hl : 0 < L := (by positivity : 0 < (1+1/√2)*ρ).trans hL
  have hc := cyl8_origin_closure_interior hρ hl hconv hcyl g
    (cyl8_origin_or_interior hρ hL hcyl g hg).1
  have hd := cyl8_origin_closure_interior hρ hl hconv hcyl h
    (cyl8_origin_or_interior hρ hL hcyl h hh).1
  have ng : (0:E3) ∉ interior (g '' K) := by
    intro ha
    obtain ⟨p,hp,hq⟩ := mem_closure_iff.mp hd _ isOpen_interior ha
    exact (Set.disjoint_left.mp hdis) hp hq
  have nh : (0:E3) ∉ interior (h '' K) := by
    intro hb
    obtain ⟨p,hp,hq⟩ := mem_closure_iff.mp hc _ isOpen_interior hb
    exact (Set.disjoint_left.mp hdis) hq hp
  have rg : cyl8Radial a c = ρ := cyl8_boundary_motion hρ hL hcyl g hg ng
  have rh : cyl8Radial b d = ρ := cyl8_boundary_motion hρ hL hcyl h hh nh
  refine ⟨rg,rh,?_⟩
  have hg₂ : cyl8Radial a c^2=ρ^2 := by rw [rg]
  have hh₂ : cyl8Radial b d^2=ρ^2 := by rw [rh]
  have hgA : |cyl8Axial a c| < L/2 := (cyl8_motion_endpoint_rigid hρ hL hcyl g hg).1
  have hhA : |cyl8Axial b d| < L/2 := (cyl8_motion_endpoint_rigid hρ hL hcyl h hh).1
  by_contra! hn
  obtain ⟨i,hi⟩ := hn
  have he : U 0^2+U 1^2+U 2^2 = V 0^2+V 1^2+V 2^2 := by
    change _ = cyl8Project b d 0^2+cyl8Project b d 1^2+cyl8Project b d 2^2
    change (cyl8Project a c 0^2+cyl8Project a c 1^2+cyl8Project a c 2^2) = _
    rw [← cyl8_project_sq a c,← cyl8_project_sq b d,rg,rh]
  have hneq : U 0+V 0 ≠ 0 ∨ U 1+V 1 ≠ 0 ∨ U 2+V 2 ≠ 0 := by
    have e : U i+V i ≠ 0 := by intro h; apply hi; linarith
    fin_cases i
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)
  obtain ⟨v0,v1,v2,hvg,hvh⟩ := cyl8_two_inward he hneq
  let v : Fin 3 → ℝ := ![-v0,-v1,-v2]
  have vg : 0 < cyl8Axial U v := by
    change 0 < U 0*(-v0)+U 1*(-v1)+U 2*(-v2)
    linarith
  have vh : 0 < cyl8Axial V v := by
    change 0 < V 0*(-v0)+V 1*(-v1)+V 2*(-v2)
    linarith
  obtain ⟨εg,hεg,ing⟩ := cyl8_small_inward a c v (rotMat_col_sq g 2) hgA hg₂ vg
  obtain ⟨εh,hεh,inh⟩ := cyl8_small_inward b d v (rotMat_col_sq h 2) hhA hh₂ vh
  let t := min εg εh / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have hgt : t < εg := (by dsimp [t]; linarith [lt_min hεg hεh] : t < min εg εh).trans_le (min_le_left _ _)
  have hht : t < εh := (by dsimp [t]; linarith [lt_min hεg hεh] : t < min εg εh).trans_le (min_le_right _ _)
  let p : E3 := WithLp.toLp 2 ![t*v 0,t*v 1,t*v 2]
  have hp (j : Fin 3) : p j=t*v j := by fin_cases j <;> rfl
  have iG := ing t ht hgt
  have iH := inh t ht hht
  have H0 : p ∈ interior (g '' K) := by
    apply cyl8_point_mem_interior hcyl g p
    · simpa only [hp] using iG.1
    · simpa only [hp] using iG.2
  have H1 : p ∈ interior (h '' K) := by
    apply cyl8_point_mem_interior hcyl h p
    · simpa only [hp] using iH.1
    · simpa only [hp] using iH.2
  exact (Set.disjoint_left.mp hdis) H0 H1

#print axioms cyl8_pair_normals

end
end PackLean.TS1
