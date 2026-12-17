import cyl8n_planar_regular_W_stage15j_1217_astra

/-! CYL8N 15o: exact directional support of the regular circumscribed
polygon. The extremal point is the corner of the two consecutive walls. -/
namespace Cyl8Planar
open Set

noncomputable def beta (m : ℕ) : ℝ := Real.pi/(m:ℝ)
noncomputable def radius (m : ℕ) : ℝ := (Real.cos (beta m))⁻¹
noncomputable def ray (θ : ℝ) : Plane := fun i => if i=0 then Real.cos θ else Real.sin θ

theorem beta_pos {m : ℕ} (hm : 0 < m) : 0 < beta m :=
  div_pos Real.pi_pos (by exact_mod_cast hm)

theorem beta_mul_order {m : ℕ} (hm : 0 < m) : beta m*(m:ℝ)=Real.pi :=
  div_mul_cancel₀ _ (by exact_mod_cast (Nat.ne_of_gt hm))

theorem twice_beta_lt_pi {m : ℕ} (hm : 3  ≤  m) : 2*beta m < Real.pi := by
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hd : (3:ℝ) ≤ m := by exact_mod_cast hm
  have h := mul_le_mul_of_nonneg_right hd Real.pi_pos.le
  unfold beta
  rw [←mul_div_assoc]
  exact (div_lt_iff₀ hp).2 (by nlinarith only [h,Real.pi_pos])

theorem cos_beta_pos {m : ℕ} (hm : 3 ≤ m) : 0 < Real.cos (beta m) := by
  have hp := beta_pos (show 0 < m by omega)
  have hlt := twice_beta_lt_pi hm
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith only [hp,Real.pi_pos],by linarith only [hlt]⟩

theorem radius_pos {m : ℕ} (hm : 3 ≤ m) : 0 < radius m := inv_pos.mpr (cos_beta_pos hm)

theorem radius_cos {m : ℕ} (hm : 3 ≤ m) : radius m*Real.cos (beta m)=1 :=
  inv_mul_cancel₀ (cos_beta_pos hm).ne'

theorem dot_ray (a b : ℝ) : dot (ray a) (ray b)=Real.cos (a-b) := by
  simp [dot,ray,Fin.sum_univ_two,Real.cos_sub]

theorem ray_periodic (a : ℝ) (k : ℤ) : ray (a+(k:ℝ)*(2*Real.pi))=ray a := by
  ext i
  fin_cases i <;> simp [ray,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]

theorem dot_add_left (x y z : Plane) : dot (x+y) z=dot x z+dot y z := by
  rw [dot_comm (x+y),dot_add_right,dot_comm z x,dot_comm z y]

theorem ray_arc_sine (a s δ : ℝ) :
    Real.sin δ • ray (a+s) = Real.sin (δ-s) • ray a + Real.sin s • ray (a+δ) := by
  ext j
  fin_cases j <;>
    simp [ray,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Real.sin_sub,Real.sin_add,Real.cos_add] <;> ring

theorem normalAngle_eq {m : ℕ} (j : Fin m) : normalAngle m j=2*beta m*(j:ℕ) := by
  unfold normalAngle beta
  ring

theorem integer_wall_le {m : ℕ} (hm : 0 < m) {x : Plane}
    (hx : x∈regularWallPolygon m) (k : ℤ) :
    dot (ray (2*beta m*(k:ℝ))) x ≤ 1 := by
  let r : ℤ := k%(m:ℤ)
  let q : ℤ := k/(m:ℤ)
  have hmz : (0:ℤ) < m := by exact_mod_cast hm
  have hr0 : 0 ≤ r := Int.emod_nonneg k hmz.ne'
  have hrm : r<(m:ℤ) := Int.emod_lt_of_pos k hmz
  have hc : (r.toNat:ℤ)=r := Int.toNat_of_nonneg hr0
  have hrn : r.toNat < m := by
    have H : (r.toNat:ℤ)<(m:ℤ) := by rwa [hc]
    exact_mod_cast H
  let j : Fin m := ⟨r.toNat,hrn⟩
  have he : (r:ℝ)+(q:ℝ)*(m:ℝ)=(k:ℝ) := by
    exact_mod_cast Int.emod_add_ediv_mul k (m:ℤ)
  have hj : (j:ℕ)=(r.toNat:ℕ) := rfl
  have hjr : ((j:ℕ):ℝ)=(r:ℝ) := by
    rw [hj]
    exact_mod_cast hc
  have Hθ : 2*beta m*(k:ℝ)=normalAngle m j+(q:ℝ)*(2*Real.pi) := by
    rw [normalAngle_eq,hjr,←he]
    have hp := congrArg (fun t : ℝ=>2*(q:ℝ)*t) (beta_mul_order hm)
    nlinarith only [hp]
  rw [Hθ,ray_periodic]
  simpa [dot,ray,Fin.sum_univ_two] using hx j

/-- Any odd multiple of the half-spacing is no closer to a wall normal
modulo a full turn than one half-spacing. -/
theorem cos_odd_multiple_le_cos_beta {m : ℕ} (hm : 3 ≤ m) {n : ℤ}
    (hn : Odd n) : Real.cos (beta m*(n:ℝ))  ≤  Real.cos (beta m) := by
  have hmn : 0 < m := by omega
  have bpos := beta_pos hmn
  let M : ℤ := 2*(m:ℤ)
  have hM : 0 < M := by dsimp [M]; positivity
  let r : ℤ := n%M
  let q : ℤ := n/M
  have h0 : 0 ≤ r := Int.emod_nonneg n hM.ne'
  have h1 : r < M := Int.emod_lt_of_pos n hM
  have he : r+q*M=n := Int.emod_add_ediv_mul n M
  have hodd : 1 ≤ r := by
    rcases hn with ⟨z,hz⟩
    have he' : r+2*(q*(m:ℤ))=n := by
      calc _=r+q*M := by dsimp only [M]; ring
           _=n := he
    omega
  have hr1 : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast hodd
  have h2 : r ≤ 2*(m:ℤ)-1 := by dsimp only [M] at h1; omega
  have hr2 : (r:ℝ) ≤ 2*(m:ℝ)-1 := by exact_mod_cast h2
  let x : ℝ := beta m*(r:ℝ)
  have hlo : beta m ≤ x := by simpa using mul_le_mul_of_nonneg_left hr1 bpos.le
  have hhi : x ≤ 2*Real.pi-beta m := by
    have H := mul_le_mul_of_nonneg_left hr2 bpos.le
    have hp := beta_mul_order hmn
    dsimp only [x]
    nlinarith only [H,hp]
  have hcast : (r:ℝ)+(q:ℝ)*(2*(m:ℝ))=(n:ℝ) := by
    dsimp only [M] at he
    exact_mod_cast he
  have hθ : beta m*(n:ℝ)=x+(q:ℝ)*(2*Real.pi) := by
    dsimp only [x]
    rw [←hcast]
    have hp := congrArg (fun y : ℝ=>2*(q:ℝ)*y) (beta_mul_order hmn)
    nlinarith only [hp]
  rw [hθ,Real.cos_add_int_mul_two_pi]
  by_cases H : x ≤ Real.pi
  · exact Real.cos_le_cos_of_nonneg_of_le_pi bpos.le H hlo
  · rw [←Real.cos_two_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi bpos.le (by linarith only [le_of_not_ge H]) (by linarith only [hhi])

noncomputable def wallCorner (m : ℕ) (k : ℤ) : Plane :=
  radius m • ray (2*beta m*(k:ℝ)+beta m)

theorem dot_ray_entries (a : ℝ) (x : Plane) :
    dot (ray a) x=Real.cos a*x 0+Real.sin a*x 1 := by
  simp [dot,ray,Fin.sum_univ_two]

theorem wall_corner_mem {m : ℕ} (hm : 3 ≤ m) (k : ℤ) :
    wallCorner m k∈regularWallPolygon m := by
  intro j
  rw [←dot_ray_entries]
  unfold wallCorner
  rw [dot_smul_right,dot_ray,normalAngle_eq]
  let n : ℤ := 2*((j:ℕ):ℤ)-2*k-1
  have hn : Odd n := ⟨((j:ℕ):ℤ)-k-1,by dsimp [n]; ring⟩
  have he : 2*beta m*((j:ℕ):ℝ)-(2*beta m*(k:ℝ)+beta m)=beta m*(n:ℝ) := by
    dsimp only [n]; push_cast; ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left (cos_odd_multiple_le_cos_beta hm hn) (radius_pos hm).le).trans_eq
    (radius_cos hm)

theorem wall_corner_two_supports {m : ℕ} (hm : 3 ≤ m) (k : ℤ) :
    dot (ray (2*beta m*(k:ℝ))) (wallCorner m k)=1 ∧
    dot (ray (2*beta m*((k:ℝ)+1))) (wallCorner m k)=1 := by
  unfold wallCorner
  simp only [dot_smul_right,dot_ray]
  have he₁ : 2*beta m*(k:ℝ)-(2*beta m*(k:ℝ)+beta m)= -beta m := by ring
  have he₂ : 2*beta m*((k:ℝ)+1)-(2*beta m*(k:ℝ)+beta m)=beta m := by ring
  rw [he₁,he₂,Real.cos_neg,radius_cos hm]
  exact ⟨rfl,rfl⟩

/-- Within a full wall-to-wall arc the corner is an attained maximum,
including either endpoint of the closed arc. -/
theorem support_in_wall_arc {m : ℕ} (hm : 3 ≤ m) (k : ℤ) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 2*beta m) :
    (∀ x∈regularWallPolygon m,
      dot (ray (2*beta m*(k:ℝ)+s)) x ≤ radius m*Real.cos (s-beta m)) ∧
    ∃ x∈regularWallPolygon m,
      dot (ray (2*beta m*(k:ℝ)+s)) x=radius m*Real.cos (s-beta m) := by
  let a := 2*beta m*(k:ℝ)
  let δ := 2*beta m
  let p := wallCorner m k
  have hp := wall_corner_mem hm k
  have hδ2 : δ < Real.pi := twice_beta_lt_pi hm
  have hδ0 : 0<δ := mul_pos (by norm_num) (beta_pos (show 0 < m by omega))
  have hsδ := Real.sin_pos_of_pos_of_lt_pi hδ0 hδ2
  have hsa := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hs1) (by linarith only [hδ2,hs0])
  have hsb := Real.sin_nonneg_of_nonneg_of_le_pi hs0 (hs1.trans hδ2.le)
  have step (x : Plane) :
      Real.sin δ*dot (ray (a+s)) x =
        Real.sin (δ-s)*dot (ray a) x+Real.sin s*dot (ray (a+δ)) x := by
    have H := congrArg (fun u=>dot u x) (ray_arc_sine a s δ)
    simpa only [dot_add_left,dot_smul_left] using H
  have haP : dot (ray a) p=1 := (wall_corner_two_supports hm k).1
  have hbP : dot (ray (a+δ)) p=1 := by
    have hE : a+δ=2*beta m*((k:ℝ)+1) := by dsimp [a,δ]; ring
    rw [hE]
    exact (wall_corner_two_supports hm k).2
  have hVal : dot (ray (a+s)) p=radius m*Real.cos (s-beta m) := by
    unfold p wallCorner
    rw [dot_smul_right,dot_ray]
    congr 2
    dsimp [a]; ring
  constructor
  · intro x hx
    have hx₁ := integer_wall_le (show 0 < m by omega) hx k
    have hx₂ : dot (ray (a+δ)) x ≤ 1 := by
      have H := integer_wall_le (show 0 < m by omega) hx (k+1)
      have Eq : a+δ=2*beta m*((k+1:ℤ):ℝ) := by dsimp [a,δ]; push_cast; ring
      simpa only [Eq] using H
    have hh₁ := mul_le_mul_of_nonneg_left hx₁ hsa
    have hh₂ := mul_le_mul_of_nonneg_left hx₂ hsb
    have hstepP := step p
    rw [haP,hbP] at hstepP
    have hle : Real.sin δ*dot (ray (a+s)) x  ≤  Real.sin δ*dot (ray (a+s)) p := by
      rw [step x,hstepP]
      exact add_le_add hh₁ hh₂
    have H := le_of_mul_le_mul_left hle hsδ
    simpa only [hVal] using H
  · exact ⟨p,hp,hVal⟩

noncomputable def wallRemainder (m : ℕ) (θ : ℝ) : ℝ :=
  θ-2*beta m*((⌊θ/(2*beta m)⌋:ℤ):ℝ)

theorem wallRemainder_bounds {m : ℕ} (hm : 0 < m) (θ : ℝ) :
    0 ≤ wallRemainder m θ ∧ wallRemainder m θ < 2*beta m := by
  have hp : 0 < 2*beta m := mul_pos (by norm_num) (beta_pos hm)
  have h0 := (le_div_iff₀ hp).1 (Int.floor_le (θ/(2*beta m)))
  have h1 := (div_lt_iff₀ hp).1 (Int.lt_floor_add_one (θ/(2*beta m)))
  unfold wallRemainder
  constructor <;> nlinarith only [h0,h1]

theorem regular_wall_directional_support {m : ℕ} (hm : 3 ≤ m) (θ : ℝ) :
    (∀ x∈regularWallPolygon m,
      dot (ray θ) x ≤ radius m*Real.cos (wallRemainder m θ-beta m)) ∧
    ∃ x∈regularWallPolygon m,
      dot (ray θ) x=radius m*Real.cos (wallRemainder m θ-beta m) := by
  have H := wallRemainder_bounds (show 0 < m by omega) θ
  let q : ℤ := ⌊θ/(2*beta m)⌋
  have he : 2*beta m*(q:ℝ)+wallRemainder m θ=θ := by dsimp [wallRemainder,q]; ring
  simpa only [he] using support_in_wall_arc hm q H.1 H.2.le

#print axioms integer_wall_le
#print axioms cos_odd_multiple_le_cos_beta
#print axioms wall_corner_mem
#print axioms support_in_wall_arc
#print axioms regular_wall_directional_support

end Cyl8Planar
