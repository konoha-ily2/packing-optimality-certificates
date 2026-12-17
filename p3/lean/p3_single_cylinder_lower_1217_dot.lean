import PackLean.TS1.Cyl8Fourth

namespace PackLean.TS1
open Real PackLean.Formal PackLean.NS5L
open scoped Pointwise

noncomputable def singleWidth (r L t : ℝ) : ℝ := 2*r*√(1-t^2)+L*t
noncomputable def singleDiag (r L : ℝ) : ℝ := singleWidth r L (1/√3)
noncomputable def singleMin (r L : ℝ) : ℝ := min (max (2*r) L) (singleDiag r L)

private theorem arc_chord {x y a : ℝ} (hx : x^2 ≤ 1) (hy : y^2 ≤ 1)
    (ha : 0 ≤ a) (hb : a ≤ 1) :
    (1-a)*√(1-x^2)+a*√(1-y^2) ≤ √(1-((1-a)*x+a*y)^2) := by
  let u := √(1-x^2)
  let v := √(1-y^2)
  have hu : u^2 = 1-x^2 := Real.sq_sqrt (sub_nonneg.mpr hx)
  have hv : v^2 = 1-y^2 := Real.sq_sqrt (sub_nonneg.mpr hy)
  have e : (((1-a)*u+a*v)^2 + ((1-a)*x+a*y)^2) =
      1-a*(1-a)*((u-v)^2+(x-y)^2) := calc
    _ = (1-a)*(u^2+x^2)+a*(v^2+y^2)-a*(1-a)*((u-v)^2+(x-y)^2) := by ring
    _ = _ := by rw [hu,hv]; ring
  have hnon : 0 ≤ a*(1-a)*((u-v)^2+(x-y)^2) := by positivity
  apply Real.le_sqrt_of_sq_le
  change ((1-a)*u+a*v)^2 ≤ _
  linarith only [e,hnon]

private theorem width_segment {r L x y t : ℝ} (hr : 0 ≤ r)
    (hx : x^2 ≤ 1) (hy : y^2 ≤ 1) (hxy : x < y) (htx : x ≤ t) (hty : t ≤ y) :
    min (singleWidth r L x) (singleWidth r L y) ≤ singleWidth r L t := by
  let a := (t-x)/(y-x)
  have hpos : 0 < y-x := sub_pos.mpr hxy
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr htx) hpos.le
  have hb : a ≤ 1 := (div_le_one hpos).2 (by linarith)
  have he : (1-a)*x+a*y=t := by dsimp [a]; field_simp; ring
  have h := mul_le_mul_of_nonneg_left (arc_chord hx hy ha hb) (show 0 ≤ 2*r by positivity)
  rw [he] at h
  let u := min (singleWidth r L x) (singleWidth r L y)
  have hl := mul_le_mul_of_nonneg_left (min_le_left (singleWidth r L x) (singleWidth r L y))
    (sub_nonneg.mpr hb)
  have hr' := mul_le_mul_of_nonneg_left (min_le_right (singleWidth r L x) (singleWidth r L y)) ha
  change (1-a)*u ≤ _ at hl
  change a*u ≤ _ at hr'
  change u ≤ singleWidth r L t
  unfold singleWidth at hl hr' ⊢
  have he' := congrArg (fun z => L*z) he
  nlinarith only [h,hl,hr',he']

theorem single_width_min_of_unit_column {r L s : ℝ} (hr : 0 ≤ r)
    (a : Fin 3 → ℝ) (hua : a 0^2+a 1^2+a 2^2=1)
    (hw : ∀ i, singleWidth r L |a i| ≤ s) :
    singleMin r L ≤ s := by
  let d := 1/√(3:ℝ)
  have h3 : (√(3:ℝ))^2=3 := Real.sq_sqrt (by norm_num)
  have hd0 : 0 < d := by dsimp [d]; positivity
  have hds : d^2=1/3 := by dsimp [d]; rw [div_pow,h3]; norm_num
  have hd1 : d < 1 := by nlinarith [sq_nonneg (d-1), hd0.le]
  have habs (i : Fin 3) : |a i|^2 ≤ 1 := by
    rw [sq_abs]
    by_contra! hbad
    fin_cases i
    · change 1 < a 0 ^ 2 at hbad
      nlinarith only [hua,hbad,sq_nonneg (a 1),sq_nonneg (a 2)]
    · change 1 < a 1 ^ 2 at hbad
      nlinarith only [hua,hbad,sq_nonneg (a 0),sq_nonneg (a 2)]
    · change 1 < a 2 ^ 2 at hbad
      nlinarith only [hua,hbad,sq_nonneg (a 0),sq_nonneg (a 1)]
  have a1 (i : Fin 3) : |a i| ≤ 1 := le_of_sq_le_sq (by simpa using habs i) (by norm_num)
  obtain ⟨i,hi⟩ : ∃ i, a i^2 ≤ 1/3 := by by_contra! h; linarith [h 0,h 1,h 2]
  obtain ⟨j,hj⟩ : ∃ j, 1/3 ≤ a j^2 := by by_contra! h; linarith [h 0,h 1,h 2]
  have hUi : |a i| ≤ d := le_of_sq_le_sq (by rw [sq_abs,hds]; exact hi) hd0.le
  have hLj : d ≤ |a j| := le_of_sq_le_sq (by rw [sq_abs,hds]; exact hj) (abs_nonneg _)
  have hl := (width_segment hr (x:=0) (y:=d) (by norm_num) (by rw [hds]; norm_num)
    hd0 (abs_nonneg (a i)) hUi).trans (hw i)
  have hh := (width_segment hr (x:=d) (y:=1) (by rw [hds]; norm_num) (by norm_num)
    hd1 hLj (a1 j)).trans (hw j)
  have w0 : singleWidth r L 0 = 2*r := by simp [singleWidth]
  have w1 : singleWidth r L 1 = L := by simp [singleWidth]
  rw [w0] at hl
  rw [w1] at hh
  change min (max (2*r) L) (singleWidth r L d) ≤ s
  rcases min_le_iff.mp hl with h | h
  · rcases min_le_iff.mp hh with h' | h'
    · exact (min_le_right _ _).trans h'
    · exact (min_le_left _ _).trans (max_le h h')
  · exact (min_le_right _ _).trans h

theorem single_cylinder_lower {r L s : ℝ} (hr : 0 ≤ r) (hL : 0 ≤ L) (hs : 0 ≤ s)
    (g : Motion) (hg : g '' cyl8Cylinder r L ⊆ s • cube) : singleMin r L ≤ s := by
  apply single_width_min_of_unit_column hr (fun i => rotMat g i 2) (rotMat_col_sq g 2)
  intro i
  have h := cyl8_free_box hL hs (K := cyl8Cylinder r L) (ρ := r)
    (fun x hx hy => ⟨hx,hy⟩) g hg i
  unfold singleWidth cyl8Width at *
  rw [sq_abs]
  nlinarith only [h, abs_nonneg (g 0 i)]

theorem singleDiag_eq (r L : ℝ) : singleDiag r L = 2*r*√(2/3)+L/√3 := by
  have h3 : (√(3:ℝ))^2=3 := Real.sq_sqrt (by norm_num)
  have hd : (1/√(3:ℝ))^2=1/3 := by rw [div_pow,h3]; norm_num
  unfold singleDiag singleWidth
  rw [hd, show (1:ℝ)-1/3=2/3 by norm_num]
  ring

theorem single_cylinder_lower_for_fits {r L s : ℝ} (hr : 0 ≤ r) (hL : 0 ≤ L)
    (hs : 0 ≤ s) (h : FitsRefl (cyl8Cylinder r L) cube 1 s) :
    min (max (2*r) L) (2*r*√(2/3)+L/√3) ≤ s := by
  obtain ⟨g,_,hf,_⟩ := h
  have hb := single_cylinder_lower hr hL hs (g 0) (hf 0)
  unfold singleMin at hb
  rwa [singleDiag_eq] at hb

#print axioms single_cylinder_lower_for_fits


#print axioms single_width_min_of_unit_column
#print axioms single_cylinder_lower
end PackLean.TS1


