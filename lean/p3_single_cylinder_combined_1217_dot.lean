import PackLean.TS1.Cyl8SingleUpper
import p3_single_cylinder_lower_1217_dot

namespace PackLean.TS1
open Real PackLean.Formal PackLean.NS5L
open scoped Pointwise

/-- The exact cube side for a single right circular cylinder, at every height.
The attaining placement uses a proper rotation; the lower bound also permits
reflections. This is a one-piece claim, not a two-piece result beyond T. -/
theorem cyl8_cylinder_single_all_heights {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L) :
    let s := min (max (2*r) L) (2*r*√(2/3)+L/√3)
    IsMinEdge (cyl8Cylinder r L) cube 1 s ∧
    IsMinEdgeRefl (cyl8Cylinder r L) cube 1 s := by
  dsimp only
  have hf := cyl8_cylinder_fits_one_min hr hL
  have h0 : 0 ≤ min (max (2*r) L) (2*r*√(2/3)+L/√3) := by
    apply le_min
    · exact hL.trans (le_max_right _ _)
    · positivity
  exact ⟨⟨⟨h0,hf⟩,fun _ h => single_cylinder_lower_for_fits hr.le hL h.1 h.2.fitsRefl⟩,
    ⟨⟨h0,hf.fitsRefl⟩,fun _ h => single_cylinder_lower_for_fits hr.le hL h.1 h.2⟩⟩

#print axioms cyl8_cylinder_single_all_heights
end PackLean.TS1
