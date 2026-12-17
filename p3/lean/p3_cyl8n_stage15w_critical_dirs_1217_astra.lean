import PackLean.TS1.Cyl8FourthGeometry
import Mathlib.Tactic

namespace P3Cyl8NCriticalDirs15w

open Set PackLean.Formal
open scoped BigOperators

abbrev Code := Fin 3 → Bool

def large (a : Fin 3) : Fin 3 := if a=2 then 1 else 2
def small (a : Fin 3) : Fin 3 := if a=0 then 1 else 0

theorem large_ne : ∀ a, large a ≠ a := by decide
theorem small_ne : ∀ a, small a ≠ a := by decide
theorem small_large : ∀ a, small a ≠ large a := by decide

noncomputable def mag (i : Fin 3) : ℝ := ![1,3,9] i
noncomputable def sign (b : Bool) : ℝ := if b then 1 else -1

theorem mag_pos (i : Fin 3) : 0 < mag i := by fin_cases i <;> norm_num [mag]
private theorem mag_ratio (a : Fin 3) : 3 * mag (small a) ≤ mag (large a) := by
  fin_cases a <;> norm_num [large,small,mag]

theorem abs_sign (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]

def chooseCode (a : Fin 3) (ax la sm : Bool) : Code :=
  fun i => if i=a then ax else if i=large a then la else sm

@[simp] theorem code_ax (a : Fin 3) (ax la sm : Bool) : chooseCode a ax la sm a=ax := by
  simp [chooseCode]
@[simp] theorem code_large (a : Fin 3) (ax la sm : Bool) : chooseCode a ax la sm (large a)=la := by
  simp [chooseCode,large_ne]
@[simp] theorem code_small (a : Fin 3) (ax la sm : Bool) : chooseCode a ax la sm (small a)=sm := by
  simp [chooseCode,small_ne,small_large]

noncomputable def dirVec (d : Code) : E3 :=
  WithLp.toLp 2 (fun i => sign (d i) * mag i)

@[simp] theorem dir_apply (d : Code) (i : Fin 3) : dirVec d i=sign (d i)*mag i := rfl

private theorem sum_radial (a : Fin 3) (f : Fin 3 → ℝ) :
    (∑ j : Fin 3, if j=a then 0 else f j) = f (large a)+f (small a) := by
  rw [Fin.sum_univ_three]
  fin_cases a <;> norm_num [large,small] <;> ring

theorem inward_axial {c K t : ℝ} (hK : 0<K) (hc : |c|≤K/2)
    (a : Fin 3) (la sm : Bool) (ht : 0<t) (htK : t * mag a < K/2) :
    |c-(t • dirVec (chooseCode a (decide (0≤c)) la sm)) a| < K/2 := by
  rw [PiLp.smul_apply,smul_eq_mul,dir_apply,code_ax]
  by_cases h : 0≤c
  · simp [sign,h]
    rw [abs_of_nonneg h] at hc
    exact abs_lt.2 ⟨by linarith only [h,htK],by linarith only [hc,mul_pos ht (mag_pos a)]⟩
  · simp [sign,h]
    have hn : c<0 := lt_of_not_ge h
    rw [abs_of_neg hn] at hc
    exact abs_lt.2 ⟨by linarith only [hc,mul_pos ht (mag_pos a)],by linarith only [hn,htK]⟩

/-- One family of just eight rays suffices for every possible coordinate axis.
For the chosen half of the axial signs, both signs of the smaller radial
component work. The positive radius step below gives a point in the open
unit disc, irrespective of that smaller sign. -/
theorem radial_hit {c : E3} (a : Fin 3)
    (hc : ∀ j, j≠a → |c j| ≤ (77/100:ℝ)) (ax sm : Bool) :
    let d := chooseCode a ax (decide (0≤c (large a))) sm
    ∃ t₀ : ℝ, 0<t₀ ∧
      (∑ j : Fin 3, if j=a then 0 else (c j-(t₀ • dirVec d) j)^2)<1 := by
  let b := large a
  let e := small a
  let t₀ : ℝ := (38/100)/mag b
  have hb : 0 < mag b := mag_pos b
  have he : 0 < t₀ := div_pos (by norm_num) hb
  have hb38 : t₀ * mag b = 38/100 := by
    dsimp only [t₀]
    field_simp [hb.ne']
  let d := chooseCode a ax (decide (0≤c b)) sm
  refine ⟨t₀,he,?_⟩
  rw [sum_radial]
  change (c b-(t₀ • dirVec d) b)^2+(c e-(t₀ • dirVec d) e)^2<1
  have Big : |c b-(t₀ • dirVec d) b|≤39/100 := by
    have h := hc b (large_ne a)
    change |c b-t₀*(sign (d b)*mag b)|≤39/100
    dsimp only [d,b]
    rw [code_large]
    change |c b-t₀*(sign (decide (0≤c b))*mag b)|≤39/100
    rw [show t₀*(sign (decide (0≤c b))*mag b)=sign (decide (0≤c b))*(t₀*mag b) by ring,hb38]
    by_cases nz : 0≤c b
    · rw [abs_of_nonneg nz] at h
      simp [sign,nz]
      exact abs_le.2 ⟨by linarith only [nz],by linarith only [h]⟩
    · have nz' := lt_of_not_ge nz
      rw [abs_of_neg nz'] at h
      simp [sign,nz]
      exact abs_le.2 ⟨by linarith only [h],by linarith only [nz']⟩
  have Small : |c e-(t₀ • dirVec d) e|≤269/300 := by
    have S : t₀ * mag e ≤ 38/300 := by
      have HH := mul_le_mul_of_nonneg_left (mag_ratio a) he.le
      change t₀*(3*mag e) ≤ t₀*mag b at HH
      linarith only [HH,hb38]
    have hx : |(t₀ • dirVec d) e| = t₀ * mag e := by
      rw [PiLp.smul_apply,smul_eq_mul,dir_apply,abs_mul,abs_mul,abs_sign,one_mul,
        abs_of_pos he,abs_of_pos (mag_pos e)]
    have tri := abs_add_le (c e) (-((t₀ • dirVec d) e))
    rw [←sub_eq_add_neg,abs_neg] at tri
    linarith only [tri,hx,hc e (small_ne a),S]
  have q := (sq_le_sq₀ (abs_nonneg _) (by norm_num : 0 ≤ (39/100:ℝ))).2 Big
  have r := (sq_le_sq₀ (abs_nonneg _) (by norm_num : 0 ≤ (269/300:ℝ))).2 Small
  rw [sq_abs] at q r
  nlinarith only [q,r]

def Inward (A : Set E3) (d : Code) : Prop :=
  ∃ ε : ℝ, 0<ε ∧ ∀ t : ℝ, 0<t → t<ε → t • dirVec d ∈ interior A

/-- The two directions differing in the smaller radial sign are distinct.
Every pair of interior-disjoint bodies must use disjoint ray codes. -/
theorem capacity_of_two_codes {n : ℕ} (A : Fin n → Set E3)
    (hd : ∀ i j, i≠j → Disjoint (interior (A i)) (interior (A j)))
    (hw : ∀ i, ∃ (a : Fin 3) (ax la : Bool), ∀ t, Inward (A i) (chooseCode a ax la t)) :
    n≤4 := by
  classical
  choose a ax la hh using hw
  let F : Fin n × Bool → Code := fun ij => chooseCode (a ij.1) (ax ij.1) (la ij.1) ij.2
  have hF : Function.Injective F := by
    rintro ⟨i,k⟩ ⟨j,l⟩ (e : F (i,k)=F (j,l))
    have eq : i=j := by
      by_contra ne
      obtain ⟨r,hr,xr⟩ := hh i k
      obtain ⟨s,hs,xs⟩ := hh j l
      let y := min r s / 2
      have p : 0< min r s := lt_min hr hs
      have py : 0<y := by dsimp only [y]; positivity
      have yr : y<r := by dsimp only [y]; linarith only [p,min_le_left r s]
      have ys : y<s := by dsimp only [y]; linarith only [p,min_le_right r s]
      have m₁ := xr y py yr
      have m₂ := xs y py ys
      change y • dirVec (F (i,k)) ∈ interior (A i) at m₁
      change y • dirVec (F (j,l)) ∈ interior (A j) at m₂
      rw [e] at m₁
      exact Set.disjoint_left.mp (hd i j ne) m₁ m₂
    subst j
    have b : k=l := by simpa [F] using congrFun e (small (a i))
    exact Prod.ext rfl b
  have q := Fintype.card_le_of_injective F hF
  have c : Fintype.card Code = 8 := by decide
  rw [c] at q
  simp at q
  omega

#print axioms radial_hit
#print axioms inward_axial
#print axioms capacity_of_two_codes
end P3Cyl8NCriticalDirs15w
