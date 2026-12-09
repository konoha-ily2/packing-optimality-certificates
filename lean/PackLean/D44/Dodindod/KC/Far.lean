-- SC1 (release/sc1/sc1_gen.py): joins the chunked proofs of A. Zarzuelo Urdiales (review of platonic-packing#150, review/150/lean150.py). Generated; do not edit.
-- fold and far_okR of Dodindod (v1.0.0 KR/Far.lean) from the chains KC/FarNN.lean.
import PackLean.D44.Dodindod.KC.Far00
import PackLean.D44.Dodindod.KC.Far01
import PackLean.D44.Dodindod.KC.Far02
import PackLean.D44.Dodindod.KC.Far03
import PackLean.D44.Dodindod.KC.Far04
import PackLean.D44.Dodindod.KC.Far05
import PackLean.D44.Dodindod.KC.Far06
import PackLean.D44.Dodindod.KC.Far07
import PackLean.D44.Dodindod.KC.Far08
import PackLean.D44.Dodindod.KC.Far09
import PackLean.D44.Dodindod.KC.Far10
import PackLean.D44.Dodindod.KC.Far11
import PackLean.D44.Dodindod.KC.Far12
import PackLean.D44.Dodindod.KC.Far13
import PackLean.D44.Dodindod.KC.Far14
import PackLean.D44.Dodindod.KC.Far15
import PackLean.D44.Dodindod.KC.Far16
import PackLean.D44.Dodindod.KC.Far17
import PackLean.D44.Dodindod.KC.Far18
import PackLean.D44.Dodindod.KC.Far19
import PackLean.D44.Dodindod.KC.Far20
import PackLean.D44.Dodindod.KC.Far21
import PackLean.D44.Dodindod.KC.Far22
import PackLean.D44.Dodindod.KC.Far23
import PackLean.D44.Dodindod.KC.Far24
import PackLean.D44.Dodindod.KC.Far25
import PackLean.D44.Dodindod.KC.Far26
import PackLean.D44.Dodindod.KC.Far27
import PackLean.D44.Dodindod.KC.Far28
import PackLean.D44.Dodindod.KC.Far29
import PackLean.D44.Dodindod.KC.Far30
import PackLean.D44.Dodindod.KC.Far31
import PackLean.D44.Dodindod.KC.Far32
import PackLean.D44.Dodindod.KC.Far33
import PackLean.D44.Dodindod.KC.Far34
import PackLean.D44.Dodindod.KC.Far35
import PackLean.D44.Dodindod.KC.Far36
import PackLean.D44.Dodindod.KC.Far37
import PackLean.D44.Dodindod.KC.Far38
import PackLean.D44.Dodindod.KC.Far39
import PackLean.D44.Dodindod.KC.Far40
import PackLean.D44.Dodindod.KC.Far41
import PackLean.D44.Dodindod.KC.Far42
import PackLean.D44.Dodindod.KC.Far43
import PackLean.D44.Dodindod.KC.Far44
import PackLean.D44.Dodindod.KC.Far45
import PackLean.D44.Dodindod.KC.Far46
import PackLean.D44.Dodindod.KC.Far47
import PackLean.D44.Dodindod.KC.Far48
import PackLean.D44.Dodindod.KC.Far49
import PackLean.D44.Dodindod.KC.Far50
import PackLean.D44.Dodindod.KC.Far51
import PackLean.D44.Dodindod.KC.Far52
import PackLean.D44.Dodindod.KC.Far53
import PackLean.D44.Dodindod.KC.Far54
import PackLean.D44.Dodindod.KC.Far55
import PackLean.D44.Dodindod.KC.Far56
import PackLean.D44.Dodindod.KC.Far57
import PackLean.D44.Dodindod.KC.Far58
import PackLean.D44.Dodindod.KC.Far59
import PackLean.D44.Dodindod.KC.Far60
import PackLean.D44.Dodindod.KC.Far61
import PackLean.D44.Dodindod.KC.Far62
import PackLean.D44.Dodindod.KC.Far63
import PackLean.D44.Dodindod.KC.Far64
import PackLean.D44.Dodindod.KC.Far65
import PackLean.D44.Dodindod.KC.Far66
import PackLean.D44.Dodindod.KC.Far67
import PackLean.D44.Dodindod.KC.Far68
import PackLean.D44.Dodindod.KC.Far69
import PackLean.D44.Dodindod.KC.Far70
import PackLean.D44.Dodindod.KC.Far71
import PackLean.D44.Dodindod.KC.Far72
import PackLean.D44.Dodindod.KC.Far73
import PackLean.D44.Dodindod.KC.Far74
import PackLean.D44.Dodindod.KC.Far75
import PackLean.D44.Dodindod.KC.Far76
import PackLean.D44.Dodindod.KC.Far77
import PackLean.D44.Dodindod.KC.Far78
import PackLean.D44.Dodindod.KC.Far79
import PackLean.D44.Dodindod.KC.Far80
import PackLean.D44.Dodindod.KC.Far81
import PackLean.D44.Dodindod.KC.Far82
import PackLean.D44.Dodindod.KC.Far83
import PackLean.D44.Dodindod.KC.Far84
import PackLean.D44.Dodindod.KC.Far85
import PackLean.D44.Dodindod.KC.Far86
import PackLean.D44.Dodindod.KC.Far87
import PackLean.D44.Dodindod.KC.Far88
import PackLean.D44.Dodindod.KC.Far89
import PackLean.D44.Dodindod.KC.Far90
import PackLean.D44.Dodindod.KC.Far91
import PackLean.D44.Dodindod.KC.Far92
import PackLean.D44.Dodindod.KC.Far93
import PackLean.D44.Dodindod.KC.Far94
import PackLean.D44.Dodindod.KC.Far95
import PackLean.D44.Dodindod.KC.Far96
import PackLean.D44.Dodindod.KC.Far97
import PackLean.D44.Dodindod.KC.Far98
import PackLean.D44.Dodindod.KC.Far99
import PackLean.D44.Dodindod.KC.Far100
import PackLean.D44.Dodindod.KC.Far101
import PackLean.D44.Dodindod.KC.Far102
import PackLean.D44.Dodindod.KC.Far103
import PackLean.D44.Dodindod.KC.Far104
import PackLean.D44.Dodindod.KC.Far105
import PackLean.D44.Dodindod.KC.Far106
import PackLean.D44.Dodindod.KC.Far107
import PackLean.D44.Dodindod.KC.Far108
import PackLean.D44.Dodindod.KC.Far109
import PackLean.D44.Dodindod.KC.Far110
import PackLean.D44.Dodindod.KC.Far111
import PackLean.D44.Dodindod.KC.Far112
import PackLean.D44.Dodindod.KC.Far113
import PackLean.D44.Dodindod.KC.Far114
import PackLean.D44.Dodindod.KC.Far115
import PackLean.D44.Dodindod.KC.Far116
import PackLean.D44.Dodindod.KC.Far117
import PackLean.D44.Dodindod.KC.Far118

namespace PackLean.D44.Dodindod.KC
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Dodindod PackLean.D44.Dodindod.K PackLean.D44.Dodindod.KR

set_option maxRecDepth 100000 in
/-- 並びを全部進めた状態。 -/
theorem fold : (toks.drop 0).foldl (wstepR P sbR) s_0 = s_110666 :=
  f00.trans <| f01.trans <| f02.trans <| f03.trans <| f04.trans <| f05.trans <| f06.trans <| f07.trans <| f08.trans <| f09.trans <| f10.trans <| f11.trans <| f12.trans <| f13.trans <| f14.trans <| f15.trans <| f16.trans <| f17.trans <| f18.trans <| f19.trans <| f20.trans <| f21.trans <| f22.trans <| f23.trans <| f24.trans <| f25.trans <| f26.trans <| f27.trans <| f28.trans <| f29.trans <| f30.trans <| f31.trans <| f32.trans <| f33.trans <| f34.trans <| f35.trans <| f36.trans <| f37.trans <| f38.trans <| f39.trans <| f40.trans <| f41.trans <| f42.trans <| f43.trans <| f44.trans <| f45.trans <| f46.trans <| f47.trans <| f48.trans <| f49.trans <| f50.trans <| f51.trans <| f52.trans <| f53.trans <| f54.trans <| f55.trans <| f56.trans <| f57.trans <| f58.trans <| f59.trans <| f60.trans <| f61.trans <| f62.trans <| f63.trans <| f64.trans <| f65.trans <| f66.trans <| f67.trans <| f68.trans <| f69.trans <| f70.trans <| f71.trans <| f72.trans <| f73.trans <| f74.trans <| f75.trans <| f76.trans <| f77.trans <| f78.trans <| f79.trans <| f80.trans <| f81.trans <| f82.trans <| f83.trans <| f84.trans <| f85.trans <| f86.trans <| f87.trans <| f88.trans <| f89.trans <| f90.trans <| f91.trans <| f92.trans <| f93.trans <| f94.trans <| f95.trans <| f96.trans <| f97.trans <| f98.trans <| f99.trans <| f100.trans <| f101.trans <| f102.trans <| f103.trans <| f104.trans <| f105.trans <| f106.trans <| f107.trans <| f108.trans <| f109.trans <| f110.trans <| f111.trans <| f112.trans <| f113.trans <| f114.trans <| f115.trans <| f116.trans <| f117.trans <| f118.trans <| finR (by decide +kernel)

set_option maxRecDepth 100000 in
/-- 遠方の全部（wstepR、S̄″ = sbR）：受理 52461・捨てた 2866・L 8。 -/
theorem far_okR : farRunR P sbR toks = (true, 52461, 2866, 8) := by
  have h := fold
  simp only [List.drop_zero, s_0] at h
  unfold farRunR
  rw [h]
  decide +kernel

end PackLean.D44.Dodindod.KC
