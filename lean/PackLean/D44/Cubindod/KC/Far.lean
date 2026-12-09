-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- fold and far_okR of Cubindod (v1.0.0 KR/Far.lean) from the chains KC/FarNN.lean.
import PackLean.D44.Cubindod.KC.Far00
import PackLean.D44.Cubindod.KC.Far01
import PackLean.D44.Cubindod.KC.Far02
import PackLean.D44.Cubindod.KC.Far03
import PackLean.D44.Cubindod.KC.Far04
import PackLean.D44.Cubindod.KC.Far05
import PackLean.D44.Cubindod.KC.Far06
import PackLean.D44.Cubindod.KC.Far07
import PackLean.D44.Cubindod.KC.Far08
import PackLean.D44.Cubindod.KC.Far09
import PackLean.D44.Cubindod.KC.Far10
import PackLean.D44.Cubindod.KC.Far11
import PackLean.D44.Cubindod.KC.Far12
import PackLean.D44.Cubindod.KC.Far13
import PackLean.D44.Cubindod.KC.Far14
import PackLean.D44.Cubindod.KC.Far15
import PackLean.D44.Cubindod.KC.Far16
import PackLean.D44.Cubindod.KC.Far17
import PackLean.D44.Cubindod.KC.Far18
import PackLean.D44.Cubindod.KC.Far19
import PackLean.D44.Cubindod.KC.Far20
import PackLean.D44.Cubindod.KC.Far21
import PackLean.D44.Cubindod.KC.Far22
import PackLean.D44.Cubindod.KC.Far23
import PackLean.D44.Cubindod.KC.Far24
import PackLean.D44.Cubindod.KC.Far25
import PackLean.D44.Cubindod.KC.Far26
import PackLean.D44.Cubindod.KC.Far27
import PackLean.D44.Cubindod.KC.Far28
import PackLean.D44.Cubindod.KC.Far29
import PackLean.D44.Cubindod.KC.Far30
import PackLean.D44.Cubindod.KC.Far31
import PackLean.D44.Cubindod.KC.Far32
import PackLean.D44.Cubindod.KC.Far33
import PackLean.D44.Cubindod.KC.Far34
import PackLean.D44.Cubindod.KC.Far35
import PackLean.D44.Cubindod.KC.Far36
import PackLean.D44.Cubindod.KC.Far37
import PackLean.D44.Cubindod.KC.Far38
import PackLean.D44.Cubindod.KC.Far39
import PackLean.D44.Cubindod.KC.Far40
import PackLean.D44.Cubindod.KC.Far41
import PackLean.D44.Cubindod.KC.Far42
import PackLean.D44.Cubindod.KC.Far43
import PackLean.D44.Cubindod.KC.Far44
import PackLean.D44.Cubindod.KC.Far45
import PackLean.D44.Cubindod.KC.Far46
import PackLean.D44.Cubindod.KC.Far47
import PackLean.D44.Cubindod.KC.Far48
import PackLean.D44.Cubindod.KC.Far49
import PackLean.D44.Cubindod.KC.Far50
import PackLean.D44.Cubindod.KC.Far51
import PackLean.D44.Cubindod.KC.Far52
import PackLean.D44.Cubindod.KC.Far53
import PackLean.D44.Cubindod.KC.Far54
import PackLean.D44.Cubindod.KC.Far55
import PackLean.D44.Cubindod.KC.Far56
import PackLean.D44.Cubindod.KC.Far57
import PackLean.D44.Cubindod.KC.Far58
import PackLean.D44.Cubindod.KC.Far59
import PackLean.D44.Cubindod.KC.Far60
import PackLean.D44.Cubindod.KC.Far61
import PackLean.D44.Cubindod.KC.Far62
import PackLean.D44.Cubindod.KC.Far63
import PackLean.D44.Cubindod.KC.Far64
import PackLean.D44.Cubindod.KC.Far65
import PackLean.D44.Cubindod.KC.Far66
import PackLean.D44.Cubindod.KC.Far67
import PackLean.D44.Cubindod.KC.Far68
import PackLean.D44.Cubindod.KC.Far69
import PackLean.D44.Cubindod.KC.Far70
import PackLean.D44.Cubindod.KC.Far71
import PackLean.D44.Cubindod.KC.Far72
import PackLean.D44.Cubindod.KC.Far73
import PackLean.D44.Cubindod.KC.Far74
import PackLean.D44.Cubindod.KC.Far75
import PackLean.D44.Cubindod.KC.Far76
import PackLean.D44.Cubindod.KC.Far77
import PackLean.D44.Cubindod.KC.Far78
import PackLean.D44.Cubindod.KC.Far79
import PackLean.D44.Cubindod.KC.Far80
import PackLean.D44.Cubindod.KC.Far81
import PackLean.D44.Cubindod.KC.Far82
import PackLean.D44.Cubindod.KC.Far83
import PackLean.D44.Cubindod.KC.Far84
import PackLean.D44.Cubindod.KC.Far85
import PackLean.D44.Cubindod.KC.Far86
import PackLean.D44.Cubindod.KC.Far87
import PackLean.D44.Cubindod.KC.Far88
import PackLean.D44.Cubindod.KC.Far89
import PackLean.D44.Cubindod.KC.Far90
import PackLean.D44.Cubindod.KC.Far91
import PackLean.D44.Cubindod.KC.Far92
import PackLean.D44.Cubindod.KC.Far93
import PackLean.D44.Cubindod.KC.Far94
import PackLean.D44.Cubindod.KC.Far95
import PackLean.D44.Cubindod.KC.Far96
import PackLean.D44.Cubindod.KC.Far97
import PackLean.D44.Cubindod.KC.Far98
import PackLean.D44.Cubindod.KC.Far99
import PackLean.D44.Cubindod.KC.Far100
import PackLean.D44.Cubindod.KC.Far101
import PackLean.D44.Cubindod.KC.Far102
import PackLean.D44.Cubindod.KC.Far103
import PackLean.D44.Cubindod.KC.Far104

namespace PackLean.D44.Cubindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
/-- 並びを全部進めた状態。 -/
theorem fold : (toks.drop 0).foldl (wstepR P sbR) s_0 = s_94360 :=
  f00.trans <| f01.trans <| f02.trans <| f03.trans <| f04.trans <| f05.trans <| f06.trans <| f07.trans <| f08.trans <| f09.trans <| f10.trans <| f11.trans <| f12.trans <| f13.trans <| f14.trans <| f15.trans <| f16.trans <| f17.trans <| f18.trans <| f19.trans <| f20.trans <| f21.trans <| f22.trans <| f23.trans <| f24.trans <| f25.trans <| f26.trans <| f27.trans <| f28.trans <| f29.trans <| f30.trans <| f31.trans <| f32.trans <| f33.trans <| f34.trans <| f35.trans <| f36.trans <| f37.trans <| f38.trans <| f39.trans <| f40.trans <| f41.trans <| f42.trans <| f43.trans <| f44.trans <| f45.trans <| f46.trans <| f47.trans <| f48.trans <| f49.trans <| f50.trans <| f51.trans <| f52.trans <| f53.trans <| f54.trans <| f55.trans <| f56.trans <| f57.trans <| f58.trans <| f59.trans <| f60.trans <| f61.trans <| f62.trans <| f63.trans <| f64.trans <| f65.trans <| f66.trans <| f67.trans <| f68.trans <| f69.trans <| f70.trans <| f71.trans <| f72.trans <| f73.trans <| f74.trans <| f75.trans <| f76.trans <| f77.trans <| f78.trans <| f79.trans <| f80.trans <| f81.trans <| f82.trans <| f83.trans <| f84.trans <| f85.trans <| f86.trans <| f87.trans <| f88.trans <| f89.trans <| f90.trans <| f91.trans <| f92.trans <| f93.trans <| f94.trans <| f95.trans <| f96.trans <| f97.trans <| f98.trans <| f99.trans <| f100.trans <| f101.trans <| f102.trans <| f103.trans <| f104.trans <| finR (by decide +kernel)

set_option maxRecDepth 100000 in
/-- 遠方の全部（wstepR、S̄″ = sbR）：受理 46658・捨てた 524・L 0。 -/
theorem far_okR : farRunR P sbR toks = (true, 46658, 524, 0) := by
  have h := fold
  simp only [List.drop_zero, s_0] at h
  unfold farRunR
  rw [h]
  decide +kernel

end PackLean.D44.Cubindod.KC
