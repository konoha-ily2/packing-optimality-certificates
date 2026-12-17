import cyl8n_planar_onecopy_stage15j_1217_astra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Exact W for the regular circumscribed polygon when 4 ∣ m. The
coordinate-aligned normal model is equivalent to the usual unit
inradius description by equally spaced supporting lines. -/
namespace Cyl8Planar

open Set

noncomputable def normalAngle (m : ℕ) (j : Fin m) : ℝ := 2*Real.pi*(j:ℕ)/(m:ℝ)

def regularWallPolygon (m : ℕ) : Set Plane :=
  {x | ∀ j : Fin m, Real.cos (normalAngle m j)*x 0+Real.sin (normalAngle m j)*x 1  ≤  1}

theorem disc_one_subset_regular_wall (m : ℕ) : disc 1 ⊆ regularWallPolygon m := by
  intro x hx j
  have H : dot x x  ≤  (1:ℝ)^2 := hx
  simp only [dot,Fin.sum_univ_two] at H
  let θ := normalAngle m j
  change Real.cos θ*x 0+Real.sin θ*x 1  ≤  1
  have H2 := Real.cos_sq_add_sin_sq θ
  nlinarith only [H,H2,sq_nonneg (Real.cos θ-x 0),sq_nonneg (Real.sin θ-x 1)]

theorem regular_wall_subset_square_of_four_dvd {m : ℕ} (hm : 0 < m) (hd : 4∣m) :
    regularWallPolygon m ⊆ box 1 := by
  obtain ⟨t,rfl⟩ := hd
  have htn : 0 < t := by omega
  have ht : (0:ℝ) < t := by exact_mod_cast htn
  have HA (a : ℕ) (ha : a*t < 4*t) :
      normalAngle (4*t) ⟨a*t,ha⟩=(a:ℝ)*Real.pi/2 := by
    unfold normalAngle
    push_cast
    field_simp; ring
  intro x hx
  have H₀ : (0:ℝ)+Real.cos (normalAngle (4*t) ⟨0,hm⟩)*x 0+
      Real.sin (normalAngle (4*t) ⟨0,hm⟩)*x 1  ≤  1 := by
    simpa only [zero_add] using hx ⟨0,hm⟩
  have h0 : normalAngle (4*t) ⟨0,hm⟩=0 := by simp [normalAngle]
  rw [h0] at H₀
  simp only [Real.cos_zero,Real.sin_zero,one_mul,zero_mul,add_zero,zero_add] at H₀
  have H₁ := hx ⟨1*t,by omega⟩
  change Real.cos (normalAngle (4*t) ⟨1*t,by omega⟩)*x 0+
      Real.sin (normalAngle (4*t) ⟨1*t,by omega⟩)*x 1  ≤  1 at H₁
  rw [HA 1 (by omega)] at H₁
  norm_num at H₁
  have H₂ := hx ⟨2*t,by omega⟩
  change Real.cos (normalAngle (4*t) ⟨2*t,by omega⟩)*x 0+
      Real.sin (normalAngle (4*t) ⟨2*t,by omega⟩)*x 1  ≤  1 at H₂
  rw [HA 2 (by omega)] at H₂
  have hπ : (2:ℝ)*Real.pi/2=Real.pi := by ring
  norm_num [hπ,Real.cos_pi,Real.sin_pi] at H₂
  have H₃ := hx ⟨3*t,by omega⟩
  change Real.cos (normalAngle (4*t) ⟨3*t,by omega⟩)*x 0+
      Real.sin (normalAngle (4*t) ⟨3*t,by omega⟩)*x 1  ≤  1 at H₃
  rw [HA 3 (by omega)] at H₃
  have h3π : (3:ℝ)*Real.pi/2=Real.pi+Real.pi/2 := by ring
  simp only [Nat.cast_ofNat,h3π,Real.cos_add,Real.sin_add,Real.cos_pi,Real.sin_pi,
    Real.cos_pi_div_two,Real.sin_pi_div_two] at H₃
  norm_num at H₃
  intro i
  fin_cases i
  · change (-1:ℝ) ≤ x 0 ∧ x 0 ≤ 1
    exact ⟨by linarith only [H₂],H₀⟩
  · change (-1:ℝ) ≤ x 1 ∧ x 1 ≤ 1
    exact ⟨by linarith only [H₃],H₁⟩

theorem single_fit_ge_one_of_disc {P : Set Plane} (hin : disc 1⊆P)
    {T : Set Frame} (ht : T⊆frames) {k : ℝ} (hk : SingleFits T P k) :
    1 ≤ k := by
  obtain ⟨f,hf,c,hc⟩ := hk
  have H := imageBase_inner_disc hin (ht hf)
  have qi (a : ℝ) (ha : a*a=1) : axis (0:Fin 2) a∈disc 1 := by
    change dot (axis 0 a) (axis 0 a) ≤ (1:ℝ)^2
    rw [dot_axis]; simp [axis,ha]
  have Hp := hc (show c+axis 0 1∈placed c (imageBase P f) from
    ⟨axis 0 1,H (qi 1 (by norm_num)),rfl⟩) 0
  have Hm := hc (show c+axis 0 (-1)∈placed c (imageBase P f) from
    ⟨axis 0 (-1),H (qi (-1) (by norm_num)),rfl⟩) 0
  simp [axis,Pi.add_apply] at Hp Hm
  linarith only [Hp.2,Hm.1]

/-- For a unit-inradius regular polygon with order divisible by four,
the least half-side is W=1 with all frames and with proper frames alone. -/
theorem regular_wall_W_one_of_four_dvd {m : ℕ} (hm : 0 < m) (hd : 4∣m) :
    IsLeast {k | SingleFits frames (regularWallPolygon m) k} 1 ∧
    IsLeast {k | SingleFits properFrames (regularWallPolygon m) k} 1 := by
  let f : Frame := (axis 0 1,1)
  have hf : f∈properFrames := by
    refine ⟨?_,by simp [f]⟩
    change dot (axis 0 1) (axis 0 1)=1
    rw [dot_axis]
    simp [axis]
  have hi (x : Plane) : orient f x=x := by
    ext j
    fin_cases j <;> simp [f,orient,axis]
  have H : SingleFits properFrames (regularWallPolygon m) 1 := by
    refine ⟨f,hf,0,?_⟩
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    change (0:Plane)+orient f x ∈ box 1
    rw [hi,zero_add]
    exact regular_wall_subset_square_of_four_dvd hm hd hx
  exact ⟨⟨single_fit_all_iff_proper.mpr H,fun _ hk=>single_fit_ge_one_of_disc
    (disc_one_subset_regular_wall m) (fun _ h=>h) hk⟩,
    ⟨H,fun _ hk=>single_fit_ge_one_of_disc (disc_one_subset_regular_wall m) properFrames_subset_frames hk⟩⟩

/-- The balancing step for the other two residue cases: for two
complementary angular deviations, the larger cosine is minimized when
they are equal. This lemma does not identify the actual polygon grids. -/
theorem equal_angles_minimax_cos {β : ℝ} (hβ : 0 ≤ β) (hπ : β ≤ Real.pi) :
    IsLeast {q | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b=β ∧ q=max (Real.cos a) (Real.cos b)}
      (Real.cos (β/2)) := by
  constructor
  · exact ⟨β/2,β/2,by linarith,by linarith,by ring,by simp⟩
  · rintro _ ⟨a,b,ha,hb,hab,rfl⟩
    have hb' : β/2 ≤ Real.pi := by linarith
    by_cases H : a ≤ β/2
    · exact (Real.cos_le_cos_of_nonneg_of_le_pi ha hb' H).trans (le_max_left _ _)
    · have hb'' : b ≤ β/2 := by linarith only [hab,le_of_not_ge H]
      exact (Real.cos_le_cos_of_nonneg_of_le_pi hb hb' hb'').trans (le_max_right _ _)

#print axioms regular_wall_W_one_of_four_dvd
#print axioms equal_angles_minimax_cos

noncomputable def foldedDistance (g u : ℝ) : ℝ := min u (g-u)

noncomputable def halfGridShift (g u : ℝ) : ℝ := if u ≤ g/2 then u+g/2 else u-g/2

theorem half_grid_shift_complement {g u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ g) :
    foldedDistance g u+foldedDistance g (halfGridShift g u)=g/2 ∧
    0 ≤ foldedDistance g u ∧ 0 ≤ foldedDistance g (halfGridShift g u) := by
  unfold foldedDistance halfGridShift
  by_cases H : u ≤ g/2
  · rw [ite_eq_left H,min_eq_left (by linarith : u ≤ g-u),
      min_eq_right (by linarith : g-(u+g/2) ≤ u+g/2)]
    exact ⟨by ring,h0,by linarith⟩
  · have H' := le_of_not_ge H
    rw [ite_eq_right H,min_eq_right (by linarith : g-u ≤ u),
      min_eq_left (by linarith : u-g/2 ≤ g-(u-g/2))]
    exact ⟨by ring,by linarith,by linarith⟩

/-- The exact cosine minimization on a folded grid and its half-spacing
translate. The actual polygon-to-grid correspondence is a separate step. -/
theorem half_grid_cosine_minimax {g R : ℝ} (hg : 0 ≤ g) (hπ : g/2 ≤ Real.pi)
    (hR : 0 ≤ R) :
    IsLeast {w | ∃ u∈Set.Icc 0 g, w=R*max (Real.cos (foldedDistance g u))
      (Real.cos (foldedDistance g (halfGridShift g u)))} (R*Real.cos (g/4)) := by
  have h14 : g/4∈Set.Icc 0 g := ⟨by linarith,by linarith⟩
  have hq : foldedDistance g (g/4)=g/4 :=
    min_eq_left (by linarith : g/4 ≤ g-g/4)
  have H := (half_grid_shift_complement h14.1 h14.2).1
  rw [hq] at H
  have hq' : foldedDistance g (halfGridShift g (g/4))=g/4 := by linarith only [H]
  constructor
  · exact ⟨g/4,h14,by rw [hq,hq',max_self]⟩
  · rintro _ ⟨u,hu,rfl⟩
    obtain ⟨hS,hua,hub⟩ := half_grid_shift_complement hu.1 hu.2
    have hm := (equal_angles_minimax_cos (by linarith : 0 ≤ g/2) hπ).2
      (show max (Real.cos (foldedDistance g u))
        (Real.cos (foldedDistance g (halfGridShift g u))) ∈
        {q | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b=g/2 ∧ q=max (Real.cos a) (Real.cos b)}
        from ⟨_,_,hua,hub,hS,rfl⟩)
    have hE : g/2/2=g/4 := by ring
    rw [hE] at hm
    exact mul_le_mul_of_nonneg_left hm hR

theorem perpendicular_residue_even_two (t : ℕ) :
    let β := Real.pi/(4*(t:ℝ)+2)
    Real.pi/2=(t:ℝ)*(2*β)+β := by
  dsimp
  have h : 0<4*(t:ℝ)+2 := by positivity
  field_simp; ring

theorem perpendicular_residue_odd (t : ℕ) :
    let β := Real.pi/(2*(t:ℝ)+1)
    Real.pi/2=(t:ℝ)*β+β/2 := by
  dsimp
  have h : 0<2*(t:ℝ)+1 := by positivity
  field_simp

#print axioms half_grid_cosine_minimax
#print axioms perpendicular_residue_even_two
#print axioms perpendicular_residue_odd

end Cyl8Planar
