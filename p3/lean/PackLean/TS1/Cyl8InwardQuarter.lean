import PackLean.TS1.Cyl8CriticalClosed

/-! At a point of a closed cylinder, an open quarter of all directions
enters its strict interior.  The angle measure is a separate lemma. -/
namespace PackLean.TS1
open Real PackLean.Formal

theorem cyl8_strict_after {A B C D : ℝ} (h : C ≤ D) (hA : C=D → A<0) :
    ∃ ε : ℝ, 0<ε ∧ ∀ t : ℝ, 0<t → t<ε → C+A*t+B*t^2<D := by
  rcases lt_or_eq_of_le h with h | h
  · let ε := min 1 ((D-C)/(|A| + |B| + 1))
    have hden : 0 < |A| + |B| + 1 := by positivity
    have hε : 0<ε := lt_min (by norm_num) (div_pos (by linarith) hden)
    refine ⟨ε,hε,?_⟩
    intro t ht htε
    have ht1 : t≤1 := (htε.trans_le (min_le_left _ _)).le
    have htd : t < (D-C)/(|A| + |B| + 1) := htε.trans_le (min_le_right _ _)
    have htD := (lt_div_iff₀ hden).mp htd
    have ha := mul_le_mul_of_nonneg_right (le_abs_self A) ht.le
    have hb := mul_le_mul_of_nonneg_right (le_abs_self B) (sq_nonneg t)
    have hsq : t^2≤t := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
    have hc := mul_le_mul_of_nonneg_left hsq (abs_nonneg B)
    linarith [htD,ha,hb,hc,ht]
  · have hn := hA h
    let ε := -A/(|B| + 1)
    have hd : 0< |B| + 1 := by positivity
    refine ⟨ε,div_pos (neg_pos.mpr hn) hd,?_⟩
    intro t ht hte
    have he := (lt_div_iff₀ hd).mp hte
    have hb := mul_le_mul_of_nonneg_right (le_abs_self B) ht.le
    have hn' : A+B*t<0 := by nlinarith only [he,hb,ht]
    have hm := mul_neg_of_pos_of_neg ht hn'
    nlinarith only [hm,h]

theorem cyl8_local_quarter {K : Set E3} {ρ L : ℝ} (hρ : 0<ρ) (hL : 0<L)
    (hcyl : ∀ x : E3, x 0^2+x 1^2≤ρ^2 → |x 2| ≤ L/2 → x∈K)
    (y : E3) (hyx : y 0^2+y 1^2≤ρ^2) (hyz : |y 2| ≤ L/2) :
    ∃ a b σ : ℝ, 0<a^2+b^2 ∧ (σ=1 ∨ σ= -1) ∧
      ∀ v : E3, a*v 0+b*v 1<0 → σ*v 2<0 →
        ∃ ε : ℝ, 0<ε ∧ ∀ t : ℝ, 0<t → t<ε → y+t • v ∈ interior K := by
  let A := if y 0^2+y 1^2=ρ^2 then y 0 else 1
  let B := if y 0^2+y 1^2=ρ^2 then y 1 else 0
  let S : ℝ := if 0 ≤ y 2 then 1 else -1
  have hAB : 0<A^2+B^2 := by
    by_cases h : y 0^2+y 1^2=ρ^2
    · dsimp only [A,B]; rw [ite_eq_left h,ite_eq_left h,h]; positivity
    · dsimp only [A,B]; rw [ite_eq_right h,ite_eq_right h]; norm_num
  have hS : S=1 ∨ S= -1 := by
    dsimp only [S]; split_ifs <;> simp
  refine ⟨A,B,S,hAB,hS,?_⟩
  intro v hvxy hvz
  have hir : y 0^2+y 1^2=ρ^2 → 2*(y 0*v 0+y 1*v 1)<0 := by
    intro h
    dsimp only [A,B] at hvxy
    rw [ite_eq_left h,ite_eq_left h] at hvxy
    linarith
  have hzy : (y 2)^2 ≤ (L/2)^2 := by
    exact sq_le_sq.mpr (by simpa only [abs_of_nonneg (by positivity : 0≤L/2)] using hyz)
  have hiz : (y 2)^2=(L/2)^2 → 2*y 2*v 2<0 := by
    intro h
    by_cases hy : 0 ≤ y 2
    · have hp : 0<y 2 := by nlinarith only [h,hy,sq_pos_of_ne_zero hL.ne']
      dsimp only [S] at hvz
      rw [ite_eq_left hy,one_mul] at hvz
      linarith [mul_neg_of_pos_of_neg hp hvz]
    · have hn : y 2<0 := lt_of_not_ge hy
      dsimp only [S] at hvz
      rw [ite_eq_right hy] at hvz
      have hp : 0<v 2 := by linarith
      linarith [mul_neg_of_neg_of_pos hn hp]
  obtain ⟨εr,hεr,hr⟩ := cyl8_strict_after (B := v 0^2+v 1^2) hyx hir
  obtain ⟨εz,hεz,hz⟩ := cyl8_strict_after (B := v 2^2) hzy hiz
  refine ⟨min εr εz,lt_min hεr hεz,?_⟩
  intro t ht htt
  have tr := hr t ht (htt.trans_le (min_le_left _ _))
  have tz := hz t ht (htt.trans_le (min_le_right _ _))
  apply mem_interior_of_cyl hcyl
  · simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    nlinarith only [tr]
  · apply (lt_of_pow_lt_pow_left₀ (n := 2) (by positivity : 0 ≤ L/2))
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,sq_abs]
    nlinarith only [tz]

#print axioms cyl8_local_quarter
end PackLean.TS1
