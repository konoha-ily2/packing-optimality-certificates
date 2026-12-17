import PackLean.TS1.Cyl8Capacity
import PackLean.TS1.Cyl8QuarterVolume
import PackLean.TS1.Cyl8InwardQuarter
import PackLean.TS1.Cyl8Plateau

/-! Combining the direction budget with the weak common-point theorem:
at the critical height the cylinder packing capacity is exactly four. -/
namespace PackLean.TS1
open Real PackLean.Formal PackLean.NS5L MeasureTheory Set
open scoped Pointwise RealInnerProductSpace

noncomputable section

theorem cyl8_global_quarter {K : Set E3} {ρ L : ℝ} (hρ : 0<ρ)
    (hL : (1+1/√2)*ρ≤L)
    (hcyl : ∀ x : E3, x 0^2+x 1^2≤ρ^2 → |x 2| ≤ L/2 → x∈K)
    (g : Motion) (hfit : g '' K ⊆ (2*((1+1/√2)*ρ)) • cube) :
    ∃ u v : E3, u≠0 ∧ v≠0 ∧ ⟪u,v⟫=0 ∧
      ∀ w ∈ cyl8OpenQuarter u v, ∃ ε : ℝ, 0<ε ∧ ∀ t : ℝ, 0<t → t<ε →
        t • w ∈ interior (g '' K) := by
  let y := g.symm 0
  let r := g.linearIsometryEquiv
  have hLp : 0<L := (by positivity : 0<(1+1/√2)*ρ).trans_le hL
  obtain ⟨hxy,hz⟩ := cyl8_critical_local hρ hL hcyl g hfit
  obtain ⟨a,b,s,hab,hsg,hinside⟩ := cyl8_local_quarter hρ hLp hcyl y hxy hz
  let U : E3 := WithLp.toLp 2 ![a,b,0]
  let V : E3 := WithLp.toLp 2 ![0,0,s]
  have hU : U≠0 := by
    intro h
    have ea : a=0 := by simpa [U] using congrArg (fun z : E3 => z 0) h
    have eb : b=0 := by simpa [U] using congrArg (fun z : E3 => z 1) h
    simp [ea,eb] at hab
  have hV : V≠0 := by
    intro h
    have e : s=0 := by simpa [V] using congrArg (fun z : E3 => z 2) h
    rcases hsg with p | p <;> linarith
  have hUV : ⟪U,V⟫ = 0 := by
    simp [PiLp.inner_apply,Fin.sum_univ_three,U,V]
  refine ⟨r U,r V,?_,?_,?_,?_⟩
  · intro h
    apply hU
    exact r.injective (by simpa using h)
  · intro h
    apply hV
    exact r.injective (by simpa using h)
  · rw [r.inner_map_map]
    exact hUV
  · intro w hw
    obtain ⟨-,hw₁,hw₂⟩ := hw
    let x := r.symm w
    have he : r x=w := r.apply_symm_apply w
    rw [← he,r.inner_map_map] at hw₁ hw₂
    have hx₁ : a*x 0+b*x 1<0 := by
      simpa [PiLp.inner_apply,Fin.sum_univ_three,U,mul_comm] using hw₁
    have hx₂ : s*x 2<0 := by
      simpa [PiLp.inner_apply,Fin.sum_univ_three,V,mul_comm] using hw₂
    obtain ⟨ε,hε,hy⟩ := hinside x hx₁ hx₂
    refine ⟨ε,hε,?_⟩
    intro t ht hte
    have hh := hy t ht hte
    have hmap : g (y+t • x) = t • w := by
      have h := g.map_vadd y (t • x)
      change g (t • x+y) = r (t • x)+g y at h
      rw [map_smul,he,show g y=0 by simp [y],add_zero] at h
      rwa [add_comm] at h
    exact mem_interior.2 ⟨g '' interior K,Set.image_mono interior_subset,
      g.toHomeomorph.isOpenMap _ isOpen_interior,⟨_,hh,hmap⟩⟩

theorem cyl8_critical_count {K : Set E3} {ρ L : ℝ} {n : ℕ} (hρ : 0<ρ)
    (hL : (1+1/√2)*ρ≤L)
    (hcyl : ∀ x : E3, x 0^2+x 1^2≤ρ^2 → |x 2|≤L/2 → x∈K)
    (hf : FitsRefl K cube n (2*((1+1/√2)*ρ))) : n≤4 := by
  classical
  obtain ⟨g,_,hfit,hdis⟩ := hf
  have hh (i : Fin n) := cyl8_global_quarter hρ hL hcyl (g i) (hfit i)
  choose u v hu hv huv hine using hh
  let U := fun i => cyl8OpenQuarter (u i) (v i)
  have hd : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    obtain ⟨ε,hε,h₁⟩ := hine i w hw₁
    obtain ⟨δ,hδ,h₂⟩ := hine j w hw₂
    let t := min ε δ/2
    have hm : 0 < min ε δ := lt_min hε hδ
    have ht : 0<t := by positivity
    have hx : t < min ε δ := by dsimp [t]; linarith
    exact Set.disjoint_left.mp (hdis i j hij)
      (h₁ t ht (hx.trans_le (min_le_left _ _)))
      (h₂ t ht (hx.trans_le (min_le_right _ _)))
  have hsub (i : Fin n) : U i ⊆ Metric.ball (0:E3) 1 := by
    intro x hx
    have H : ‖x‖<1 := hx.1
    simpa [Metric.mem_ball,dist_zero_right] using H
  apply cyl8_measure_count volume (Metric.ball (0:E3) 1) U
    (Metric.measure_ball_pos volume 0 (by norm_num)) measure_ball_lt_top.ne
    (fun i => cyl8_oq_measurable _ _) hd hsub
  intro i
  exact cyl8_open_quarter_lower (hu i) (hv i) (huv i)

theorem cyl8_critical_cylinder_count {ρ : ℝ} {n : ℕ} (hρ : 0<ρ) :
    let L := (1+1/√2)*ρ
    FitsRefl (cyl8Cylinder ρ L) cube n (2*L) ↔ n≤4 := by
  dsimp
  constructor
  · exact cyl8_critical_count hρ le_rfl (fun _ h₁ h₂ => ⟨h₁,h₂⟩)
  · intro hn
    exact FitsWith.of_le hn (cyl8_four hρ
      (fun _ => cyl8_cyl_box hρ.le) (fun _ => cyl8_cyl_diag hρ.le)).fitsRefl

theorem cyl8_critical_prism_count {j n : ℕ} (hj : 0<j) :
    let L := (1+1/√2)*inr (8*j)
    FitsRefl (prism (8*j) L) cube n (2*L) ↔ n≤4 := by
  dsimp
  constructor
  · exact cyl8_critical_count (inr_pos (by omega)) le_rfl (prism_cyl (by omega))
  · intro hn
    exact FitsWith.of_le hn (cyl8_four (inr_pos (by omega))
      (fun _ => cyl8_prism_box hj) (fun _ => cyl8_prism_diag hj)).fitsRefl

#print axioms cyl8_critical_cylinder_count
#print axioms cyl8_critical_prism_count
end
end PackLean.TS1
