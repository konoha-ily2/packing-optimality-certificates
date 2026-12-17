import cyl8n_regular_directional_support_stage15o_1217_astra

/-! CYL8N 15o: angular widths from the wall-arc support formula.
The floor remainder handles endpoint rays and every period uniformly. -/
namespace Cyl8Planar
open Set

noncomputable def angleMod (g θ : ℝ) : ℝ := θ-g*((⌊θ/g⌋:ℤ):ℝ)

theorem angleMod_bounds {g : ℝ} (hg : 0 < g) (θ : ℝ) :
    0 ≤ angleMod g θ ∧ angleMod g θ < g := by
  have h0 := (le_div_iff₀ hg).1 (Int.floor_le (θ/g))
  have h1 := (div_lt_iff₀ hg).1 (Int.lt_floor_add_one (θ/g))
  unfold angleMod
  constructor <;> nlinarith only [h0,h1]

theorem angleMod_of_parts {g s : ℝ} (hg : 0 < g) (k : ℤ) (hs0 : 0 ≤ s) (hs1 : s < g) :
    angleMod g (g*(k:ℝ)+s)=s := by
  have H : ⌊(g*(k:ℝ)+s)/g⌋=k := by
    apply Int.floor_eq_iff.mpr
    exact ⟨(le_div_iff₀ hg).2 (by nlinarith only [hs0]),
      (div_lt_iff₀ hg).2 (by nlinarith only [hs1])⟩
  rw [angleMod,H]
  ring

theorem angleMod_add_intCast {g : ℝ} (hg : 0 < g) (θ : ℝ) (q : ℤ) :
    angleMod g (θ+g*(q:ℝ))=angleMod g θ := by
  have hs := angleMod_bounds hg θ
  have EQ : θ+g*(q:ℝ) = g*((⌊θ/g⌋+q:ℤ):ℝ)+angleMod g θ := by
    unfold angleMod
    push_cast; ring
  rw [EQ,angleMod_of_parts hg _ hs.1 hs.2]

theorem angleMod_half_translate {g : ℝ} (hg : 0 < g) (θ : ℝ) :
    angleMod g (θ+g/2)=if angleMod g θ < g/2 then angleMod g θ+g/2 else angleMod g θ-g/2 := by
  let s := angleMod g θ
  have hs := angleMod_bounds hg θ
  have hθ : θ=g*(⌊θ/g⌋:ℤ)+s := by dsimp [s,angleMod]; ring
  change angleMod g (θ+g/2)=if s < g/2 then s+g/2 else s-g/2
  by_cases H : s < g/2
  · rw [ite_eq_left H,show θ+g/2=g*(⌊θ/g⌋:ℤ)+(s+g/2) by linarith only [hθ]]
    exact angleMod_of_parts hg _ (by linarith only [hg,hs.1]) (by linarith)
  · rw [ite_eq_right H,show θ+g/2=g*((⌊θ/g⌋+1:ℤ):ℝ)+(s-g/2) by push_cast; linarith only [hθ]]
    exact angleMod_of_parts hg _ (by linarith only [le_of_not_gt H]) (by linarith only [hs.2,hg])

theorem angleMod_divide_spacing_two {g : ℝ} (hg : 0 < g) (θ : ℝ) :
    angleMod g θ=if angleMod (2*g) θ < g then angleMod (2*g) θ else angleMod (2*g) θ-g := by
  let s := angleMod (2*g) θ
  have hs := angleMod_bounds (show 0 < 2*g by positivity) θ
  have hθ : θ=2*g*(⌊θ/(2*g)⌋:ℤ)+s := by dsimp [s,angleMod]; ring
  change angleMod g θ=if s < g then s else s-g
  by_cases H : s < g
  · rw [ite_eq_left H,show θ=g*((2*⌊θ/(2*g)⌋:ℤ):ℝ)+s by push_cast; linarith only [hθ]]
    exact angleMod_of_parts hg _ hs.1 H
  · rw [ite_eq_right H,show θ=g*((2*⌊θ/(2*g)⌋+1:ℤ):ℝ)+(s-g) by push_cast; linarith only [hθ]]
    exact angleMod_of_parts hg _ (by linarith only [le_of_not_gt H]) (by linarith only [hs.2])

noncomputable def gridDistance (g θ : ℝ) : ℝ := |angleMod g θ-g/2|

theorem gridDistance_add_intCast {g : ℝ} (hg : 0 < g) (θ : ℝ) (z : ℤ) :
    gridDistance g (θ+g*(z:ℝ))=gridDistance g θ := by
  unfold gridDistance
  rw [angleMod_add_intCast hg]

theorem gridDistance_sum_half_translate {g : ℝ} (hg : 0 < g) (θ : ℝ) :
    gridDistance g θ+gridDistance g (θ+g/2)=g/2 := by
  let s := angleMod g θ
  have hs := angleMod_bounds hg θ
  unfold gridDistance
  rw [angleMod_half_translate hg]
  change |s-g/2|+|(if s < g/2 then s+g/2 else s-g/2)-g/2|=g/2
  by_cases H : s < g/2
  · rw [ite_eq_left H,abs_of_nonpos (by linarith only [H]),
      abs_of_nonneg (by linarith only [hs.1])]
    ring
  · rw [ite_eq_right H,abs_of_nonneg (by linarith only [le_of_not_gt H]),
      abs_of_nonpos (by linarith only [hs.2])]
    ring

theorem gridDistance_quarter {g : ℝ} (hg : 0 < g) :
    gridDistance g (g/4)=g/4 ∧ gridDistance g (g/4+g/2)=g/4 := by
  have he : angleMod g (g/4)=g/4 := by
    simpa only [Int.cast_zero,mul_zero,zero_add] using
      angleMod_of_parts hg 0 (by linarith : 0 ≤ g/4) (by linarith : g/4 < g)
  have H : gridDistance g (g/4)=g/4 := by
    unfold gridDistance
    rw [he,abs_of_nonpos (by linarith : g/4-g/2 ≤ 0)]
    ring
  have hp := gridDistance_sum_half_translate hg (g/4)
  exact ⟨H,by linarith only [H,hp]⟩

theorem angular_grid_minimum {g r : ℝ} (hg : 0 < g) (hπ : g/2 ≤ Real.pi) (hr : 0 ≤ r) :
    IsLeast {w | ∃ θ, w=r * max (Real.cos (gridDistance g θ))
      (Real.cos (gridDistance g (θ+g/2)))} (r*Real.cos (g/4)) := by
  constructor
  · obtain ⟨H,H'⟩ := gridDistance_quarter hg
    exact ⟨g/4,by rw [H,H',max_self]⟩
  · rintro _ ⟨θ,rfl⟩
    have H := gridDistance_sum_half_translate hg θ
    have hb := (equal_angles_minimax_cos (by linarith : 0 ≤ g/2) hπ).2
      (show max (Real.cos (gridDistance g θ)) (Real.cos (gridDistance g (θ+g/2))) ∈
        {q | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b=g/2 ∧ q=max (Real.cos a) (Real.cos b)}
        from ⟨_,_,abs_nonneg _,abs_nonneg _,H,rfl⟩)
    rw [show g/2/2=g/4 by ring] at hb
    exact mul_le_mul_of_nonneg_left hb hr

theorem support_ray_eq {m : ℕ} (hm : 3 ≤ m) {h : Plane→ℝ}
    (hs : IsSupport (regularWallPolygon m) h) (θ : ℝ) :
    h (ray θ)=radius m*Real.cos (wallRemainder m θ-beta m) := by
  obtain ⟨H,x,hx,he⟩ := regular_wall_directional_support hm θ
  obtain ⟨p,hp,hh⟩ := (hs (ray θ)).2
  exact le_antisymm (hh ▸ H p hp) (he ▸ (hs (ray θ)).1 x hx)

noncomputable def angleWidth (h : Plane→ℝ) (θ : ℝ) : ℝ :=
    (h (ray θ)+h (ray (θ+Real.pi)))/2

noncomputable def anglePairScore (h : Plane→ℝ) (θ : ℝ) : ℝ :=
    max (angleWidth h θ) (angleWidth h (θ+Real.pi/2))

theorem angleWidth_even {m t : ℕ} (hm : 3 ≤ m) (hme : m=2*t)
    {h : Plane→ℝ} (hs : IsSupport (regularWallPolygon m) h) (θ : ℝ) :
    angleWidth h θ=radius m*Real.cos (gridDistance (2*beta m) θ) := by
  have hp := beta_pos (show 0 < m by omega)
  have hM : Real.pi=2*beta m*(t:ℝ) := by
    have HH := beta_mul_order (show 0 < m by omega)
    have Hcast : (m:ℝ)=2*(t:ℝ) := by exact_mod_cast hme
    rw [Hcast] at HH
    nlinarith only [HH]
  have H : wallRemainder m (θ+Real.pi)=wallRemainder m θ := by
    change angleMod (2*beta m) (θ+Real.pi)=angleMod (2*beta m) θ
    rw [hM]
    exact angleMod_add_intCast (by positivity) θ t
  unfold angleWidth gridDistance
  rw [support_ray_eq hm hs,support_ray_eq hm hs,H,Real.cos_abs,show 2*beta m/2=beta m by ring]
  change (radius m*Real.cos (wallRemainder m θ-beta m)+
    radius m*Real.cos (wallRemainder m θ-beta m))/2=
      radius m*Real.cos (wallRemainder m θ-beta m)
  ring

private theorem cos_arc_average (s b : ℝ) :
    (Real.cos (s-b)+Real.cos s)/2=Real.cos (b/2)*Real.cos (s-b/2) := by
  have h1 : Real.cos (s-b)=Real.cos (s-b/2)*Real.cos (b/2)+
      Real.sin (s-b/2)*Real.sin (b/2) := by rw [←Real.cos_sub]; congr 1; ring
  have h2 : Real.cos s=Real.cos (s-b/2)*Real.cos (b/2)-
      Real.sin (s-b/2)*Real.sin (b/2) := by rw [←Real.cos_add]; congr 1; ring
  linarith only [h1,h2]

theorem angleWidth_odd {m t : ℕ} (hm : 3 ≤ m) (hmo : m=2*t+1)
    {h : Plane→ℝ} (hs : IsSupport (regularWallPolygon m) h) (θ : ℝ) :
    angleWidth h θ=radius m*Real.cos (beta m/2)*Real.cos (gridDistance (beta m) θ) := by
  let b := beta m
  let s := angleMod (2*b) θ
  have hp : 0 < b := beta_pos (show 0 < m by omega)
  have hg : 0 < 2*b := by positivity
  have hM : Real.pi=2*b*(t:ℝ)+b := by
    have H := beta_mul_order (show 0 < m by omega)
    change b*(m:ℝ)=Real.pi at H
    rw [hmo,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at H
    nlinarith only [H]
  have H : wallRemainder m (θ+Real.pi)=if s < b then s+b else s-b := by
    change angleMod (2*b) (θ+Real.pi)=_
    rw [hM,show θ+(2*b*(t:ℝ)+b)=θ+b+2*b*(t:ℝ) by ring]
    have hv := angleMod_add_intCast hg (θ+b) (t:ℤ)
    push_cast at hv
    rw [hv]
    have H := angleMod_half_translate hg θ
    change angleMod (2*b) (θ+(2*b)/2)=if s<(2*b)/2 then s+(2*b)/2 else s-(2*b)/2 at H
    simpa only [show 2*b/2=b by ring] using H
  have hRed := angleMod_divide_spacing_two hp θ
  change angleMod b θ=if s < b then s else s-b at hRed
  unfold angleWidth gridDistance
  rw [support_ray_eq hm hs,support_ray_eq hm hs,H]
  change (radius m*Real.cos (s-b)+radius m*Real.cos ((if s < b then s+b else s-b)-b))/2=
      radius m*Real.cos (b/2)*Real.cos |angleMod b θ-b/2|
  rw [hRed,Real.cos_abs]
  by_cases hs' : s < b
  · simp only [ite_eq_left hs']
    rw [show s+b-b=s by ring]
    calc
      _=radius m*((Real.cos (s-b)+Real.cos s)/2) := by ring
      _=_ := by rw [cos_arc_average]; ring
  · simp only [ite_eq_right hs']
    calc
      _=radius m*((Real.cos ((s-b)-b)+Real.cos (s-b))/2) := by ring
      _=_ := by rw [cos_arc_average]; ring

theorem anglePairScore_min_even_two {m t : ℕ} (hm : 3 ≤ m) (hme : m=4*t+2)
    {h : Plane→ℝ} (hs : IsSupport (regularWallPolygon m) h) :
    IsLeast {w | ∃ θ, w=anglePairScore h θ} (radius m*Real.cos (beta m/2)) := by
  let b := beta m
  have hp : 0 < b := beta_pos (show 0 < m by omega)
  have hg : 0 < 2*b := by positivity
  have he : m=2*(2*t+1) := by omega
  have hπ : Real.pi/2=2*b*(t:ℝ)+b := by
    have H := perpendicular_residue_even_two t
    dsimp at H
    dsimp only [b,beta]
    have Hcast : (m:ℝ)=4*(t:ℝ)+2 := by exact_mod_cast hme
    rw [Hcast]
    simpa only [mul_comm (t:ℝ)] using H
  have hEq (θ : ℝ) : anglePairScore h θ =
      radius m*max (Real.cos (gridDistance (2*b) θ))
        (Real.cos (gridDistance (2*b) (θ+(2*b)/2))) := by
    unfold anglePairScore
    rw [angleWidth_even hm he hs,angleWidth_even hm he hs,←mul_max_of_nonneg _ _ (radius_pos hm).le]
    rw [hπ,show θ+(2*b*(t:ℝ)+b)=θ+b+2*b*(t:ℝ) by ring]
    have H := gridDistance_add_intCast hg (θ+b) (t:ℤ)
    push_cast at H
    rw [H]
    rw [show 2*b/2=b by ring]
  have H := angular_grid_minimum hg (show (2*b)/2 ≤ Real.pi by
      have hh := twice_beta_lt_pi hm
      dsimp [b]; linarith) (radius_pos hm).le
  have hC : 2*b/4=b/2 := by ring
  rw [hC] at H
  simpa only [hEq] using H

theorem anglePairScore_min_odd {m t : ℕ} (hm : 3 ≤ m) (hmo : m=2*t+1)
    {h : Plane→ℝ} (hs : IsSupport (regularWallPolygon m) h) :
    IsLeast {w | ∃ θ, w=anglePairScore h θ}
      (radius m*Real.cos (beta m/2)*Real.cos (beta m/4)) := by
  let b := beta m
  have hp : 0 < b := beta_pos (show 0 < m by omega)
  have hπ : Real.pi/2=b*(t:ℝ)+b/2 := by
    have H := perpendicular_residue_odd t
    dsimp at H
    dsimp only [b,beta]
    rw [hmo,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    simpa only [mul_comm (t:ℝ)] using H
  have hcos : 0 ≤ Real.cos (b/2) := (Real.cos_pos_of_mem_Ioo
    ⟨by linarith only [hp,Real.pi_pos],by
      have H := twice_beta_lt_pi hm
      dsimp [b]; linarith only [H,Real.pi_pos]⟩).le
  have hrp : 0 ≤ radius m*Real.cos (b/2) := mul_nonneg (radius_pos hm).le hcos
  have hEq (θ : ℝ) : anglePairScore h θ =
      (radius m*Real.cos (b/2))*max (Real.cos (gridDistance b θ))
        (Real.cos (gridDistance b (θ+b/2))) := by
    unfold anglePairScore
    rw [angleWidth_odd hm hmo hs,angleWidth_odd hm hmo hs,←mul_max_of_nonneg _ _ hrp]
    rw [hπ,show θ+(b*(t:ℝ)+b/2)=θ+b/2+b*(t:ℝ) by ring]
    have H := gridDistance_add_intCast hp (θ+b/2) (t:ℤ)
    push_cast at H
    rw [H]
  have H := angular_grid_minimum hp (show b/2 ≤ Real.pi by
      have hh := twice_beta_lt_pi hm
      dsimp [b]; linarith only [hh,Real.pi_pos]) hrp
  simpa only [hEq] using H

#print axioms support_ray_eq
#print axioms angleWidth_even
#print axioms angleWidth_odd
#print axioms anglePairScore_min_even_two
#print axioms anglePairScore_min_odd

end Cyl8Planar
