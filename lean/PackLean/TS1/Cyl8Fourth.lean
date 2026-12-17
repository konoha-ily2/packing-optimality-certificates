import PackLean.TS1.Cyl8Main
import PackLean.TS1.Cyl8FreeBox

/-! The fourth interval: at large heights two upright columns fit in side L,
and a single cylinder already forces side at least L. -/
namespace PackLean.TS1
open Real PackLean.Formal PackLean.NS5L
open scoped Pointwise
noncomputable section

def cyl8LongThreshold (ρ : ℝ) : ℝ := 2*ρ*√(2+√3)

theorem cyl8_chord_long {t : ℝ} (ht : t ≤ 1) (hlo : 1 ≤ √3*t) :
    √(2+√3)*(1-t) ≤ √(1-t^2) := by
  have h3 : (√(3:ℝ))^2=3 := Real.sq_sqrt (by norm_num)
  have ht3 := congrArg (fun x : ℝ => x*t) h3
  have hlin : 0 ≤ (1+t)-(2+√3)*(1-t) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hlo) (show 0 ≤ (1+√3 : ℝ) by positivity),ht3]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (2+√3:ℝ))]
  have hnn : 0 ≤ 1-t^2 := by
    have ht0 : 0 ≤ t := by
      by_contra! hn
      have hneg := mul_neg_of_pos_of_neg (by positivity : (0:ℝ)<√3) hn
      linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 1+t by linarith)]
  rw [Real.sq_sqrt hnn]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht) hlin]

theorem cyl8_single_forces_length {K : Set E3} {ρ L s : ℝ}
    (hρ : 0 < ρ) (hL : 0 ≤ L) (hLmax : L ≤ cyl8LongThreshold ρ) (hs : 0 ≤ s)
    (hcyl : ∀ x : E3, x 0^2+x 1^2 ≤ ρ^2 → |x 2| ≤ L/2 → x ∈ K)
    (g : Motion) (hin : g '' K ⊆ s • cube) : L ≤ s := by
  let a := fun i => rotMat g i 2
  have hcol : a 0^2+a 1^2+a 2^2=1 := rotMat_col_sq g 2
  have hi : ∃ i : Fin 3, 1/3 ≤ a i^2 := by
    by_contra! hn
    linarith [hn 0,hn 1,hn 2]
  obtain ⟨i,hi⟩ := hi
  let t := |a i|
  have ha (i : Fin 3) : a i^2 ≤ 1 := by
    fin_cases i
    · change a 0^2 ≤ 1
      nlinarith [sq_nonneg (a 1),sq_nonneg (a 2)]
    · change a 1^2 ≤ 1
      nlinarith [sq_nonneg (a 0),sq_nonneg (a 2)]
    · change a 2^2 ≤ 1
      nlinarith [sq_nonneg (a 0),sq_nonneg (a 1)]
  have ht : t ≤ 1 := abs_le_of_sq_le_sq
    (by simpa only [one_pow] using ha i) (by norm_num)
  have ht3 : 1 ≤ √3*t := by
    have hs3 : (√(3:ℝ))^2=3 := Real.sq_sqrt (by norm_num)
    have hh : (√3*t)^2 = 3*(a i)^2 := by
      dsimp only [t]; rw [mul_pow,hs3,sq_abs]
    exact le_of_sq_le_sq (by nlinarith only [hh,hi]) (by positivity)
  have hch := cyl8_chord_long ht ht3
  have hch' := mul_le_mul_of_nonneg_left hch (by positivity : 0 ≤ 2*ρ)
  have hh := mul_le_mul_of_nonneg_right hLmax (sub_nonneg.mpr ht)
  have hw : L ≤ 2 * cyl8Width ρ L (a i) := by
    unfold cyl8Width cyl8LongThreshold at *
    dsimp [t] at hch' hh
    rw [sq_abs] at hch'
    nlinarith only [hch',hh]
  have hcont := cyl8_free_box hL hs hcyl g hin i
  change |g 0 i| + cyl8Width ρ L (a i) ≤ s/2 at hcont
  linarith [abs_nonneg (g 0 i)]

theorem cyl8_columns_at_height {K : Set E3} {ρ L : ℝ} (hρ : 0 < ρ)
    (hL : 2*((1+1/√2)*ρ) ≤ L)
    (hbox : ∀ p ∈ K, |p 0| ≤ ρ ∧ |p 1| ≤ ρ ∧ |p 2| ≤ L/2)
    (hdiag : ∀ p ∈ K, |p 0+p 1| ≤ √2*ρ) : Fits K cube 2 L := by
  let t := ρ/√2
  have ht : 0 ≤ t := by positivity
  have hL0 : 0 < L := (by positivity : 0 < 2*((1+1/√2)*ρ)).trans_le hL
  have ht2 : t+t=√2*ρ := by
    dsimp [t]
    have hs2 : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
    field_simp
    nlinarith
  have htL : ρ+t ≤ L/2 := by
    have he : (1+1/√2)*ρ=ρ+t := by dsimp [t]; ring
    linarith only [hL,he]
  apply cyl8_fits_two_shift hL0 (WithLp.toLp 2 ![t,t,0]) cyl8Diag cyl8Diag_ne
  · intro p hp i
    obtain ⟨h0,h1,h2⟩ := hbox p hp
    fin_cases i
    · change |p 0|+|t| ≤ _
      rw [abs_of_nonneg ht]
      linarith
    · change |p 1|+|t| ≤ _
      rw [abs_of_nonneg ht]
      linarith
    · change |p 2|+|(0:ℝ)| ≤ _
      simpa using h2
  · intro p hp
    rw [cyl8Diag_dot,cyl8Diag_dot]
    change |p 0+p 1| ≤ t+t
    rw [ht2]
    exact hdiag p hp

theorem cyl8_fourth_min {K : Set E3} {ρ L : ℝ} (hρ : 0 < ρ)
    (hL : 2*((1+1/√2)*ρ) ≤ L) (hmax : L ≤ cyl8LongThreshold ρ)
    (hcyl : ∀ x : E3, x 0^2+x 1^2 ≤ ρ^2 → |x 2| ≤ L/2 → x ∈ K)
    (hbox : ∀ p ∈ K, |p 0| ≤ ρ ∧ |p 1| ≤ ρ ∧ |p 2| ≤ L/2)
    (hdiag : ∀ p ∈ K, |p 0+p 1| ≤ √2*ρ) :
    IsMinEdge K cube 2 L ∧ IsMinEdgeRefl K cube 2 L := by
  have h0 : 0 ≤ L := (by positivity : 0 ≤ 2*((1+1/√2)*ρ)).trans hL
  have hf := cyl8_columns_at_height hρ hL hbox hdiag
  have low (s : ℝ) (hs : 0 ≤ s) (f : FitsRefl K cube 2 s) : L ≤ s := by
    obtain ⟨g,_,hinc,_⟩ := f
    exact cyl8_single_forces_length hρ h0 hmax hs hcyl (g 0) (hinc 0)
  exact ⟨⟨⟨h0,hf⟩,fun _ h => low _ h.1 h.2.fitsRefl⟩,
    ⟨⟨h0,hf.fitsRefl⟩,fun _ h => low _ h.1 h.2⟩⟩

theorem cyl8_cylinder_fourth {ρ L : ℝ} (hρ : 0 < ρ)
    (hL : 2*((1+1/√2)*ρ) ≤ L) (hmax : L ≤ cyl8LongThreshold ρ) :
    IsMinEdge (cyl8Cylinder ρ L) cube 2 L ∧
      IsMinEdgeRefl (cyl8Cylinder ρ L) cube 2 L :=
  cyl8_fourth_min hρ hL hmax (fun _ a b => ⟨a,b⟩)
    (fun _ => cyl8_cyl_box hρ.le) (fun _ => cyl8_cyl_diag hρ.le)

theorem cyl8_prism_fourth {j : ℕ} (hj : 0 < j) {L : ℝ}
    (hL : 2*((1+1/√2)*inr (8*j)) ≤ L) (hmax : L ≤ cyl8LongThreshold (inr (8*j))) :
    IsMinEdge (prism (8*j) L) cube 2 L ∧ IsMinEdgeRefl (prism (8*j) L) cube 2 L :=
  cyl8_fourth_min (inr_pos (by omega)) hL hmax (prism_cyl (by omega))
    (fun _ => cyl8_prism_box hj) (fun _ => cyl8_prism_diag hj)

#print axioms cyl8_cylinder_fourth
#print axioms cyl8_prism_fourth

end
end PackLean.TS1
