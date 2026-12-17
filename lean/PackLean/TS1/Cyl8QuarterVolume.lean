import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import PackLean.Formal.Spec
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Orthogonal strict halfspaces through the center occupy a quarter of a
Euclidean ball.  The bound uses volume, so no normalization of the sphere
measure is needed. -/
namespace PackLean.TS1

open PackLean.Formal MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
noncomputable section

def cyl8ClosedQuarter (u v : E3) : Set E3 :=
  {x | ‖x‖ < 1 ∧ ⟪u,x⟫ ≤ 0 ∧ ⟪v,x⟫ ≤ 0}

def cyl8OpenQuarter (u v : E3) : Set E3 :=
  {x | ‖x‖ < 1 ∧ ⟪u,x⟫ < 0 ∧ ⟪v,x⟫ < 0}

private theorem cq_measurable (u v : E3) : MeasurableSet (cyl8ClosedQuarter u v) := by
  change MeasurableSet ({x : E3 | ‖x‖ < 1} ∩ ({x : E3 | ⟪u,x⟫ ≤ 0} ∩ {x : E3 | ⟪v,x⟫ ≤ 0}))
  exact ((isOpen_lt continuous_norm continuous_const).measurableSet).inter
    ((isClosed_le (by fun_prop) continuous_const).measurableSet.inter
      (isClosed_le (by fun_prop) continuous_const).measurableSet)

theorem cyl8_oq_measurable (u v : E3) : MeasurableSet (cyl8OpenQuarter u v) := by
  change MeasurableSet ({x : E3 | ‖x‖ < 1} ∩ ({x : E3 | ⟪u,x⟫ < 0} ∩ {x : E3 | ⟪v,x⟫ < 0}))
  exact ((isOpen_lt continuous_norm continuous_const).measurableSet).inter
    ((isOpen_lt (by fun_prop) continuous_const).measurableSet.inter
      (isOpen_lt (by fun_prop) continuous_const).measurableSet)

private theorem cyl8_quarter_flip (u v : E3) (huv : ⟪u,v⟫ = 0) :
    volume (cyl8ClosedQuarter (-u) v) = volume (cyl8ClosedQuarter u v) := by
  let K : Submodule ℝ E3 := (ℝ ∙ u)ᗮ
  let r := K.reflection
  have ru : r u = -u := Submodule.reflection_orthogonalComplement_singleton_eq_neg u
  have rv : r v = v := K.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr huv)
  have ri (x : E3) (w : E3) : ⟪w,r x⟫ = ⟪r w,x⟫ := by
    calc
      _ = ⟪r w,r (r x)⟫ := (r.inner_map_map _ _).symm
      _ = _ := by rw [K.reflection_reflection]
  have he : r ⁻¹' cyl8ClosedQuarter u v = cyl8ClosedQuarter (-u) v := by
    ext x
    change (‖r x‖ < 1 ∧ ⟪u,r x⟫ ≤ 0 ∧ ⟪v,r x⟫ ≤ 0) ↔ _
    rw [r.norm_map,ri x u,ri x v,ru,rv]
    rfl
  rw [← he]
  exact r.measurePreserving.measure_preimage (cq_measurable u v).nullMeasurableSet

private theorem cyl8_wall_null (u : E3) (hu : u ≠ 0) :
    volume {x : E3 | ⟪u,x⟫ = 0} = 0 := by
  let K : Submodule ℝ E3 := (ℝ ∙ u)ᗮ
  have hn : K ≠ ⊤ := by
    intro ht
    have hmem : u ∈ K := by rw [ht]; trivial
    have he := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hmem
    exact hu (inner_self_eq_zero.mp he)
  have he : (K : Set E3) = {x | ⟪u,x⟫ = 0} := by
    ext x
    exact Submodule.mem_orthogonal_singleton_iff_inner_right
  rw [← he]
  exact Measure.addHaar_submodule volume K hn

theorem cyl8_open_quarter_lower {u v : E3} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : ⟪u,v⟫ = 0) : volume (Metric.ball (0 : E3) 1) ≤
      4 * volume (cyl8OpenQuarter u v) := by
  have hf := cyl8_quarter_flip u v huv
  have hh : ⟪v,u⟫=0 := real_inner_comm u v ▸ huv
  have hswap (x y : E3) : cyl8ClosedQuarter x y = cyl8ClosedQuarter y x := by
    ext p
    simp only [cyl8ClosedQuarter,Set.mem_setOf_eq]
    tauto
  have hf' : volume (cyl8ClosedQuarter u (-v)) = volume (cyl8ClosedQuarter u v) := by
    rw [hswap u (-v),hswap u v]
    exact cyl8_quarter_flip v u hh
  have hf'' : volume (cyl8ClosedQuarter (-u) (-v)) = volume (cyl8ClosedQuarter u v) :=
    (cyl8_quarter_flip u (-v) (by simp [huv])).trans hf'
  have hc : Metric.ball (0:E3) 1 ⊆ cyl8ClosedQuarter u v ∪ cyl8ClosedQuarter (-u) v ∪
      cyl8ClosedQuarter u (-v) ∪ cyl8ClosedQuarter (-u) (-v) := by
    intro x hx
    have b : ‖x‖ < 1 := by simpa [Metric.mem_ball,dist_zero_right] using hx
    rcases le_total ⟪u,x⟫ 0 with hu0 | hu0 <;> rcases le_total ⟪v,x⟫ 0 with hv0 | hv0
    · exact Or.inl (Or.inl (Or.inl ⟨b,hu0,hv0⟩))
    · exact Or.inl (Or.inr ⟨b,hu0,by simpa using hv0⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨b,by simpa using hu0,hv0⟩))
    · exact Or.inr ⟨b,by simpa using hu0,by simpa using hv0⟩
  have hc' : cyl8ClosedQuarter u v ⊆ cyl8OpenQuarter u v ∪
      {x | ⟪u,x⟫=0} ∪ {x | ⟪v,x⟫=0} := by
    intro x h
    obtain ⟨h₀,h₁,h₂⟩ := h
    rcases lt_or_eq_of_le h₁ with p | p <;> rcases lt_or_eq_of_le h₂ with q | q
    · exact Or.inl (Or.inl ⟨h₀,p,q⟩)
    · exact Or.inr q
    · exact Or.inl (Or.inr p)
    · exact Or.inl (Or.inr p)
  have hm : volume (cyl8ClosedQuarter u v) ≤ volume (cyl8OpenQuarter u v) := by
    have h := (measure_mono (μ := (volume : Measure E3)) hc').trans
      ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    simpa only [cyl8_wall_null u hu,cyl8_wall_null v hv,add_zero] using h
  calc
    _ ≤ volume (cyl8ClosedQuarter u v ∪ cyl8ClosedQuarter (-u) v ∪
        cyl8ClosedQuarter u (-v) ∪ cyl8ClosedQuarter (-u) (-v)) := measure_mono hc
    _ ≤ ((volume (cyl8ClosedQuarter u v)+volume (cyl8ClosedQuarter (-u) v))+
          volume (cyl8ClosedQuarter u (-v)))+volume (cyl8ClosedQuarter (-u) (-v)) :=
      (measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)
    _ = 4 * volume (cyl8ClosedQuarter u v) := by rw [hf,hf',hf'']; ring
    _ ≤ _ := by gcongr

#print axioms cyl8_open_quarter_lower
end
end PackLean.TS1
