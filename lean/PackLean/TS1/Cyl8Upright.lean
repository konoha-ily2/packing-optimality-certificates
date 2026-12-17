import PackLean.TS1.CylSide
import PackLean.TS1.Cyl8Corner

/-! Upright prisms: the axis is the shared third coordinate direction.
The yaw angle is free for each copy. -/
namespace PackLean.TS1

open Real PackLean.Formal PackLean.NS5L
open scoped Pointwise

noncomputable section

def cyl8Angle (m : ℕ) (θ : ℝ) (i : Fin m) : ℝ := θ + 2 * π * (i : ℕ) / m

def cyl8Upright (m : ℕ) (L θ x y z : ℝ) : Set E3 :=
  {p | (∀ i : Fin m, cos (cyl8Angle m θ i) * (p 0 - x) +
     sin (cyl8Angle m θ i) * (p 1 - y) ≤ inr m) ∧ |p 2 - z| ≤ L/2}

theorem cyl8_upright_interior {m : ℕ} {L θ x y z : ℝ} {p : E3}
    (hface : ∀ i : Fin m, cos (cyl8Angle m θ i) * (p 0 - x) +
      sin (cyl8Angle m θ i) * (p 1 - y) < inr m)
    (hz : |p 2-z| < L/2) : p ∈ interior (cyl8Upright m L θ x y z) := by
  have ho : IsOpen {q : E3 | ∀ i : Fin m, cos (cyl8Angle m θ i) * (q 0-x) +
      sin (cyl8Angle m θ i) * (q 1-y) < inr m} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) continuous_const
  have hz' : IsOpen {q : E3 | |q 2-z| < L/2} := isOpen_lt (by fun_prop) continuous_const
  refine mem_interior.2 ⟨_, ?_, ho.inter hz', ⟨hface,hz⟩⟩
  intro q hq
  exact ⟨fun i => (hq.1 i).le,hq.2.le⟩

theorem cyl8_upright_disk {m : ℕ} (hm : 3 ≤ m) {L θ x y z : ℝ} {p : E3}
    (hxy : (p 0-x)^2+(p 1-y)^2 ≤ inr m^2) (hz : |p 2-z| ≤ L/2) :
    p ∈ cyl8Upright m L θ x y z := by
  refine ⟨fun i => ?_,hz⟩
  set c := cos (cyl8Angle m θ i)
  set s := sin (cyl8Angle m θ i)
  have hcs : c^2+s^2 = 1 := cos_sq_add_sin_sq _
  apply le_of_sq_le_sq _ (inr_pos hm).le
  have h := congrArg (fun t : ℝ => t*((p 0-x)^2+(p 1-y)^2)) hcs
  nlinarith only [hxy, h, sq_nonneg (c*(p 1-y)-s*(p 0-x))]

theorem cyl8_upright_open_disk {m : ℕ} (hm : 3 ≤ m) {L θ x y z : ℝ} {p : E3}
    (hxy : (p 0-x)^2+(p 1-y)^2 < inr m^2) (hz : |p 2-z| < L/2) :
    p ∈ interior (cyl8Upright m L θ x y z) := by
  apply cyl8_upright_interior _ hz
  intro i
  set c := cos (cyl8Angle m θ i)
  set s := sin (cyl8Angle m θ i)
  have hcs : c^2+s^2 = 1 := cos_sq_add_sin_sq _
  have h := congrArg (fun t : ℝ => t*((p 0-x)^2+(p 1-y)^2)) hcs
  have hh : (c*(p 0-x)+s*(p 1-y))^2 < inr m^2 := by
    nlinarith only [hxy, h, sq_nonneg (c*(p 1-y)-s*(p 0-x))]
  by_contra! hge
  have := sq_le_sq' (show - (c*(p 0-x)+s*(p 1-y)) ≤ inr m by
    linarith [inr_pos hm]) hge
  exact not_le_of_gt hh this

private theorem cyl8_coord_limits (q a : ℝ) {b : ℝ}
    (hp : |q+a| ≤ b) (hm : |q-a| ≤ b) : |q| + a ≤ b := by
  have h : |q| ≤ b-a := abs_le.mpr
    ⟨by linarith [(abs_le.mp hm).1],by linarith [(abs_le.mp hp).2]⟩
  linarith

theorem cyl8_upright_box {m : ℕ} (hm : 3 ≤ m) {L θ x y z s : ℝ}
    (hL : 0 ≤ L) (hs : 0 ≤ s) (hbox : cyl8Upright m L θ x y z ⊆ s • cube) :
    |x| + inr m ≤ s/2 ∧ |y| + inr m ≤ s/2 ∧ |z| + L/2 ≤ s/2 := by
  let ρ := inr m
  have hd (a b c : ℝ) (hxy : a^2+b^2 ≤ ρ^2) (hz : |c| ≤ L/2) (i : Fin 3) :
      |(WithLp.toLp 2 ![x+a,y+b,z+c] : E3) i| ≤ s/2 := by
    apply abs_le_of_mem_smul_cube hs (hbox ?_) i
    apply cyl8_upright_disk hm
    · change (x+a-x)^2+(y+b-y)^2 ≤ ρ^2
      convert hxy using 1 <;> ring
    · change |z+c-z| ≤ L/2
      simpa only [add_sub_cancel_left] using hz
  have hρ := inr_pos hm
  have hc : |(0:ℝ)| ≤ L/2 := by rw [abs_zero]; positivity
  have hpos : |L/2| ≤ L/2 := by rw [abs_of_nonneg (by positivity : 0 ≤ L/2)]
  have hneg : |-(L/2)| ≤ L/2 := by rwa [abs_neg]
  refine ⟨cyl8_coord_limits x ρ ?_ ?_,
    cyl8_coord_limits y ρ ?_ ?_,
    cyl8_coord_limits z (L/2) ?_ ?_⟩
  · exact hd ρ 0 0 (by nlinarith) hc 0
  · rw [sub_eq_add_neg]
    exact hd (-ρ) 0 0 (by nlinarith) hc 0
  · exact hd 0 ρ 0 (by nlinarith) hc 1
  · rw [sub_eq_add_neg]
    exact hd 0 (-ρ) 0 (by nlinarith) hc 1
  · exact hd 0 0 (L/2) (by nlinarith [sq_nonneg ρ]) hpos 2
  · rw [sub_eq_add_neg]
    exact hd 0 0 (-(L/2)) (by nlinarith [sq_nonneg ρ]) hneg 2

theorem cyl8_upright_separated {m : ℕ} (hm : 3 ≤ m) {L θ φ x y z X Y Z w : ℝ}
    (hz : |w-z| < L/2) (hZ : |w-Z| < L/2)
    (hd : Disjoint (interior (cyl8Upright m L θ x y z))
      (interior (cyl8Upright m L φ X Y Z))) :
    (2*inr m)^2 ≤ (x-X)^2+(y-Y)^2 := by
  by_contra! h
  let p : E3 := WithLp.toLp 2 ![(x+X)/2,(y+Y)/2,w]
  have a : p ∈ interior (cyl8Upright m L θ x y z) := by
    apply cyl8_upright_open_disk hm _ hz
    change ((x+X)/2-x)^2+((y+Y)/2-y)^2 < inr m^2
    nlinarith only [h]
  have b : p ∈ interior (cyl8Upright m L φ X Y Z) := by
    apply cyl8_upright_open_disk hm _ hZ
    change ((x+X)/2-X)^2+((y+Y)/2-Y)^2 < inr m^2
    nlinarith only [h]
  exact (Set.disjoint_left.mp hd) a b

theorem cyl8_upright_corner_of_pack {m : ℕ} (hm : 3 ≤ m)
    {L θ φ x y z X Y Z : ℝ} (hL : (1+1/√2)*inr m < L)
    (ha : cyl8Upright m L θ x y z ⊆ (2*((1+1/√2)*inr m)) • cube)
    (hb : cyl8Upright m L φ X Y Z ⊆ (2*((1+1/√2)*inr m)) • cube)
    (hd : Disjoint (interior (cyl8Upright m L θ x y z))
      (interior (cyl8Upright m L φ X Y Z))) :
    let t := inr m/√2
    ∃ w : ℝ, (|w-z| < L/2 ∧ |w-Z| < L/2) ∧
      (((x=t ∧ X= -t) ∨ (x= -t ∧ X=t)) ∧ ((y=t ∧ Y= -t) ∨ (y= -t ∧ Y=t))) := by
  let s := 2*((1+1/√2)*inr m)
  have hρ := inr_pos hm
  have hk : 0 < (1+1/√2)*inr m := by positivity
  have hl : 0 < L := hk.trans hL
  obtain ⟨hx,hy,hz⟩ := cyl8_upright_box hm hl.le (s := s) (by positivity) ha
  obtain ⟨hX,hY,hZ⟩ := cyl8_upright_box hm hl.le (s := s) (by positivity) hb
  obtain ⟨w,hw,hW⟩ := cyl8_axial_overlap hl (s := s) (by dsimp [s]; linarith) hz hZ
  have hsep := cyl8_upright_separated hm hw hW hd
  have he : s/2 = inr m + inr m/√2 := by dsimp [s]; ring
  rw [he] at hx hy hX hY
  exact ⟨w,⟨hw,hW⟩,cyl8_upright_centers hρ (by linarith) (by linarith)
    (by linarith) (by linarith) hsep⟩

#print axioms cyl8_upright_corner_of_pack

end
end PackLean.TS1
