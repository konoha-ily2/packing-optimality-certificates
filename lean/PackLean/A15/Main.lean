import PackLean.A15.MainCert
import PackLean.A15.UpperX

/-!
# A15: equality for tetintet (quintic field) -- two statements

Design notes §18 (`plan/A15_design.md`, authors' working notes). Passes the far- and local-region certificate `tet_cert` (`MainCert`: bundled trees, kernel only) and
the exact upper-bound configuration `upperX` (`UpperX`) to `eq_of_cert`.

* `tetintet_n02_eq`: the two statements of `SpecEqTet` (every root of P in the interval [1.9535, 1.9536] is the minimal edge; the `∃!` form).
* `tetintet_n02_eq_one`: the single combined statement of `SpecEqTet` (P has a root s in the interval, it is unique there, and s is the minimal edge;
  review 1r, item L1; the statement was moved into the definition `SpecEqTet` in review A15r, item L3).
-/

namespace PackLean.A15

open PackLean.Formal

/-- **Equality for tetintet** (the two statements of `SpecEqTet`). -/
theorem tetintet_n02_eq : tetintet_n02_eq_root ∧ tetintet_n02_eq_unique :=
  main_of_fits upperX

/-- Combined form: P has a root s in the interval [1.9535, 1.9536], it is the only root in the interval, and s is the minimal edge. -/
theorem tetintet_n02_eq_one : PackLean.Formal.tetintet_n02_eq_one :=
  ⟨s0X, s0X_mem, P_s0X, isMinEdge_of_tetcert s0X_pos.le tet_cert upperX,
    fun _ ht hP => root_unique ht hP⟩

#assert_std_axioms PackLean.A15.tetintet_n02_eq
#assert_std_axioms PackLean.A15.tetintet_n02_eq_one

end PackLean.A15
