-- A9q (2026-11-29): the constants of way X (`pp/global_opt/NOTES_dodintet.md` §10) for the far part of dodintet.
-- The same form as `P2of` of `E3i.Consts`, with c̄ replaced by c_hi (an upper bound of c₀, denominator 2^99)
-- and the κ gradient kh by k_r (denominator 2^100). ETA = 2^−99 is added to the constant term κ″ of every tree
-- by the exporter (`lean/tools/a9q/export_far_x.py`). Soundness of the far check with these constants: `A9q/FarX.lean`.
import PackLean.E3i.Consts

namespace PackLean.A9q
open PackLean.D45DT PackLean.E3i

/-- The leaf constants of way X: c_hi and k_r. -/
def PX : Prm := { P with
  cnum := 1899797091032561020484544665363
  cden := 633825300114114700748351602688
  kd := 1267650600228229401496703205376
  kh := [-407020237885884337968703492521, 1269097195048369329157194655351, 228080413816937093573837092263] }

/-- `E3i.P2of` for way X. -/
def P2X (nd : Int) : Prm := { PX with nd := nd, kd := KD2, sqb := SQB2 }

end PackLean.A9q
