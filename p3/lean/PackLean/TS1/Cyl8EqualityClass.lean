import PackLean.TS1.Cyl8FreeSameAxis
import PackLean.TS1.Cyl8AxisSupport

/-! Equality rigidity and the end of the multiplicity plateau. -/
namespace PackLean.TS1
open Real PackLean.Formal PackLean.NS5L
open scoped Pointwise
noncomputable section

theorem cyl8_same_coordinate_axis {K : Set E3} {ρ L : ℝ} (hρ : 0 < ρ)
    (hL : (1+1/√2)*ρ < L) (hconv : Convex ℝ K)
    (hcyl : ∀ x : E3, x 0^2+x 1^2 ≤ ρ^2 → |x 2| ≤ L/2 → x ∈ K)
    (g h : Motion) (hg : g '' K ⊆ (2*((1+1/√2)*ρ)) • cube)
    (hh : h '' K ⊆ (2*((1+1/√2)*ρ)) • cube)
    (hdis : Disjoint (interior (g '' K)) (interior (h '' K))) :
    ∃ i : Fin 3, (∀ j ≠ i, rotMat g j 2=0) ∧ (∀ j ≠ i, rotMat h j 2=0) := by
  let a := fun i => rotMat g i 2
  let b := fun i => rotMat h i 2
  let c := fun i => g 0 i
  let d := fun i => h 0 i
  have h0 : 0 ≤ L := ((by positivity : 0 < (1+1/√2)*ρ).trans hL).le
  have hwidth (f : Motion) (hf : f '' K ⊆ (2*((1+1/√2)*ρ)) • cube) (i : Fin 3) :
      |f 0 i|+cyl8Width ρ L (rotMat f i 2) ≤ (1+1/√2)*ρ := by
    exact (cyl8_free_box h0 (by positivity) hcyl f hf i).trans (le_of_eq (by ring))
  obtain ⟨ha,hb⟩ := cyl8_two_axes hρ hL hconv hcyl g h hg hh hdis
  obtain ⟨rg,rh,hop⟩ := cyl8_pair_normals hρ hL hconv hcyl g h hg hh hdis
  obtain ⟨i,hi,hi'⟩ := cyl8_contact_support hρ a c (rotMat_col_sq g 2) ha rg (hwidth g hg)
  obtain ⟨j,hj,hj'⟩ := cyl8_contact_support hρ b d (rotMat_col_sq h 2) hb rh (hwidth h hh)
  have e := cyl8_coincident_axes hi' hj' hop
  exact ⟨i,hi,e.symm ▸ hj⟩

/-- At any height strictly greater than κρ, three pieces containing the
same cylinder cannot fit at the lower side 2κρ, even with reflections. -/
theorem cyl8_no_three_at_endpoint {K : Set E3} {ρ L : ℝ} {n : ℕ} (hρ : 0 < ρ)
    (hL : (1+1/√2)*ρ < L) (hn : 3 ≤ n) (hconv : Convex ℝ K)
    (hcyl : ∀ x : E3, x 0^2+x 1^2 ≤ ρ^2 → |x 2| ≤ L/2 → x ∈ K) :
    ¬ FitsRefl K cube n (2*((1+1/√2)*ρ)) := by
  intro hfit
  obtain ⟨g,_,hfit,hdis⟩ := hfit
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let k : Fin n := ⟨2,by omega⟩
  have hij : i ≠ j := by intro h; have h' := congrArg Fin.val h; simp [i,j] at h'
  have hik : i ≠ k := by intro h; have h' := congrArg Fin.val h; simp [i,k] at h'
  have hjk : j ≠ k := by intro h; have h' := congrArg Fin.val h; simp [j,k] at h'
  let a (f : Motion) := fun l => rotMat f l 2
  let c (f : Motion) := fun l => f 0 l
  let u (f : Motion) := cyl8Project (a f) (c f)
  obtain ⟨ri,_,hij'⟩ := cyl8_pair_normals hρ hL hconv hcyl (g i) (g j)
    (hfit i) (hfit j) (hdis i j hij)
  obtain ⟨_,_,hik'⟩ := cyl8_pair_normals hρ hL hconv hcyl (g i) (g k)
    (hfit i) (hfit k) (hdis i k hik)
  obtain ⟨_,_,hjk'⟩ := cyl8_pair_normals hρ hL hconv hcyl (g j) (g k)
    (hfit j) (hfit k) (hdis j k hjk)
  have hzero (l : Fin 3) : u (g i) l=0 := by
    have h1 : u (g i) l= -(u (g j) l) := hij' l
    have h2 : u (g i) l= -(u (g k) l) := hik' l
    have h3 : u (g j) l= -(u (g k) l) := hjk' l
    linarith
  have e := cyl8_project_sq (a (g i)) (c (g i))
  change cyl8Radial (a (g i)) (c (g i)) = ρ at ri
  change cyl8Radial (a (g i)) (c (g i))^2 =
    u (g i) 0^2+u (g i) 1^2+u (g i) 2^2 at e
  rw [ri,hzero 0,hzero 1,hzero 2] at e
  nlinarith only [e,sq_pos_of_ne_zero hρ.ne']

#print axioms cyl8_same_coordinate_axis
#print axioms cyl8_no_three_at_endpoint
end
end PackLean.TS1
