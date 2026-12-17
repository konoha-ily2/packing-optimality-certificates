import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace PackLean.TS1

open Real

/-- If both points are in an interval, the maximum distance is attained only
at its two endpoints. -/
theorem cyl8_interval_diameter {a x y : ℝ} (ha : 0 ≤ a)
    (hx : |x| ≤ a) (hy : |y| ≤ a) (he : (x-y)^2 = (2*a)^2) :
    (x = a ∧ y = -a) ∨ (x = -a ∧ y = a) := by
  have hd₁ := abs_le_of_sq_le_sq he.le (by positivity : 0 ≤ 2*a)
  have hd₂ : |2*a| ≤ |x-y| :=
    abs_le_of_sq_le_sq (by rw [sq_abs]; exact he.ge) (abs_nonneg (x-y))
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*a)] at hd₂
  have hd := le_antisymm hd₁ hd₂
  obtain ⟨hx₀,hx₁⟩ := abs_le.mp hx
  obtain ⟨hy₀,hy₁⟩ := abs_le.mp hy
  rcases le_total 0 (x-y) with h | h
  · rw [abs_of_nonneg h] at hd
    exact Or.inl ⟨by linarith, by linarith⟩
  · rw [abs_of_nonpos h] at hd
    exact Or.inr ⟨by linarith, by linarith⟩

/-- Equality of the square diameter forces opposite corners. -/
theorem cyl8_square_diameter {a x y u v : ℝ} (ha : 0 ≤ a)
    (hx : |x| ≤ a) (hy : |y| ≤ a) (hu : |u| ≤ a) (hv : |v| ≤ a)
    (hsep : 8*a^2 ≤ (x-u)^2 + (y-v)^2) :
    ((x = a ∧ u = -a) ∨ (x = -a ∧ u = a)) ∧
      ((y = a ∧ v = -a) ∨ (y = -a ∧ v = a)) := by
  have hab (p q : ℝ) (hp : |p| ≤ a) (hq : |q| ≤ a) : (p-q)^2 ≤ (2*a)^2 := by
    obtain ⟨hp₀,hp₁⟩ := abs_le.mp hp
    obtain ⟨hq₀,hq₁⟩ := abs_le.mp hq
    exact sq_le_sq' (by linarith) (by linarith)
  have h₁ := hab x u hx hu
  have h₂ := hab y v hy hv
  exact ⟨cyl8_interval_diameter ha hx hu (by nlinarith),
    cyl8_interval_diameter ha hy hv (by nlinarith)⟩

/-- The center square of two upright radius-ρ disks at the CYL8 side
has exactly the required diameter. A separated pair lies at opposite corners. -/
theorem cyl8_upright_centers {ρ x y u v : ℝ} (hρ : 0 < ρ)
    (hx : |x| ≤ ρ/√2) (hy : |y| ≤ ρ/√2) (hu : |u| ≤ ρ/√2) (hv : |v| ≤ ρ/√2)
    (hsep : (2*ρ)^2 ≤ (x-u)^2 + (y-v)^2) :
    ((x = ρ/√2 ∧ u = -(ρ/√2)) ∨ (x = -(ρ/√2) ∧ u = ρ/√2)) ∧
      ((y = ρ/√2 ∧ v = -(ρ/√2)) ∨ (y = -(ρ/√2) ∧ v = ρ/√2)) := by
  apply cyl8_square_diameter (by positivity) hx hy hu hv
  have he : 8*(ρ/√2)^2 = (2*ρ)^2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rwa [he]

/-- Two upright copies taller than half the box have a common interior height. -/
theorem cyl8_axial_overlap {L s a b : ℝ} (hL : 0 < L) (hs : s < 2 * L)
    (ha : |a| + L / 2 ≤ s / 2) (hb : |b| + L / 2 ≤ s / 2) :
    ∃ z : ℝ, |z - a| < L / 2 ∧ |z - b| < L / 2 := by
  have ha' := abs_le.mp (show |a| ≤ s / 2 - L / 2 by linarith)
  have hb' := abs_le.mp (show |b| ≤ s / 2 - L / 2 by linarith)
  refine ⟨(a+b)/2, abs_lt.mpr ⟨by linarith [ha'.2,hb'.1], by linarith [ha'.1,hb'.2]⟩,
    abs_lt.mpr ⟨by linarith [ha'.1,hb'.2], by linarith [ha'.2,hb'.1]⟩⟩

/-- A normalized separating direction for tangent disks is uniquely fixed
by the line of centers. The tangency information here is a squared distance. -/
theorem cyl8_tangent_normal {ρ dx dy nx ny : ℝ} (hρ : 0 < ρ)
    (hn : nx^2+ny^2 = 1) (hd : dx^2+dy^2 = (2*ρ)^2)
    (hsep : 2*ρ ≤ nx*dx+ny*dy) : dx = 2*ρ*nx ∧ dy = 2*ρ*ny := by
  have hm := mul_le_mul_of_nonneg_left hsep (show 0 ≤ 4*ρ by positivity)
  have he := congrArg (fun x : ℝ => (2*ρ)^2 * x) hn
  have h : (dx-2*ρ*nx)^2 + (dy-2*ρ*ny)^2 ≤ 0 := by
    nlinarith only [hm,he,hd]
  constructor
  · nlinarith [sq_nonneg (dy-2*ρ*ny)]
  · nlinarith [sq_nonneg (dx-2*ρ*nx)]

/-- The index relation between a wall normal and a diagonal normal
forces the polygon order to be a multiple of eight. -/
theorem cyl8_dvd_of_angle_index {m j k : ℕ} (h : m*(2*j+1) = 8*k) : 8 ∣ m := by
  have ho : Odd (2*j+1) := ⟨j, by omega⟩
  have hc : Nat.Coprime 8 (2*j+1) := by
    have hh := ho.coprime_two_left.pow_left 3
    norm_num at hh
    exact hh
  have hd : 8 ∣ m*(2*j+1) := ⟨k,h⟩
  first | exact hc.dvd_of_dvd_mul_left hd | exact hc.dvd_of_dvd_mul_right hd

#print axioms cyl8_dvd_of_angle_index
#print axioms cyl8_tangent_normal
#print axioms cyl8_axial_overlap
#print axioms cyl8_upright_centers

end PackLean.TS1
