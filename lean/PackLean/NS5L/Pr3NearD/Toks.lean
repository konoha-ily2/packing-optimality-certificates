import PackLean.NS5L.LocCore

/-! 書き出し `pp/newsolids/ns5l/export_pr3l3_near.py`（2026-12-05 19:43）。手で直さない。 -/

/-! # pr3l3 の近傍の木の字句（360 字句、{"nodes": 360, "W0": 84, "W1": 26, "W2": 22, "F": 51, "maxdepth": 12}） -/

namespace PackLean.NS5L.Pr3NearD

open PackLean.NS5L.Core

set_option maxHeartbeats 0 in
def toks : List LTok := [
  .F, .S 0, .S 2, .W 0, .S 3, .W 2, .S 0, .S 2, .W 0, .W 1, .S 2, .W 0, .W 1, .S 2, .W 0, .S 3, .S 0, .W 2, .S 2, .W 0, .W 2, .S 0, .S 2, .W 0, .W 1, .S 2, .W 0, .W 1, .S 0, .S 1,
  .S 3, .S 0, .S 1, .F, .W 0, .S 1, .F, .W 0, .S 0, .W 0, .S 1, .F, .W 0, .W 0, .S 1, .S 3, .S 0, .S 1, .F, .W 0, .S 1, .F, .W 0, .S 0, .S 1, .F, .W 0, .S 1, .F, .W 0,
  .W 0, .W 1, .S 0, .S 1, .S 2, .S 0, .F, .S 1, .F, .F, .S 0, .S 1, .F, .W 2, .S 1, .F, .W 2, .S 2, .S 0, .S 1, .S 2, .W 0, .S 0, .S 1, .S 2, .W 0, .S 0, .S 1, .F, .W 0,
  .S 1, .F, .W 0, .W 0, .S 1, .S 2, .W 0, .S 0, .S 1, .F, .W 0, .S 1, .F, .S 2, .W 0, .W 0, .W 0, .W 0, .S 1, .S 2, .W 0, .S 0, .S 1, .S 2, .W 0, .S 0, .S 1, .F, .S 2, .W 0,
  .W 0, .S 1, .F, .S 2, .W 0, .W 2, .W 0, .S 1, .S 2, .W 0, .S 0, .S 1, .F, .S 2, .W 0, .W 2, .S 1, .F, .S 2, .W 0, .W 2, .W 0, .W 0, .W 2, .S 1, .S 2, .S 0, .S 1, .F, .S 2,
  .F, .F, .S 1, .F, .S 2, .F, .F, .S 0, .S 1, .F, .W 2, .S 1, .S 2, .F, .W 1, .S 2, .W 2, .W 1, .S 2, .S 0, .S 1, .S 2, .W 0, .S 0, .S 1, .S 2, .W 0, .S 0, .S 1, .F,
  .S 2, .W 0, .W 2, .S 1, .F, .S 2, .W 0, .W 2, .W 0, .S 1, .S 2, .W 0, .S 0, .S 1, .F, .S 2, .W 0, .W 2, .S 1, .F, .S 2, .W 0, .W 2, .W 0, .W 0, .S 1, .S 2, .W 0, .S 0, .S 1,
  .S 2, .W 0, .S 0, .S 1, .F, .S 2, .W 0, .W 2, .S 1, .F, .S 2, .W 0, .W 2, .W 0, .S 1, .S 2, .W 0, .S 0, .S 1, .F, .S 2, .W 0, .W 2, .S 1, .F, .S 2, .W 0, .W 2, .W 0, .W 0,
  .S 0, .W 2, .S 1, .W 2, .W 2, .S 0, .S 1, .S 2, .S 0, .S 1, .F, .F, .S 1, .F, .S 2, .W 0, .F, .W 1, .S 2, .S 0, .W 0, .S 1, .S 2, .W 0, .W 0, .W 0, .S 0, .S 1, .W 1, .S 2,
  .W 0, .W 1, .S 1, .W 1, .S 2, .S 0, .S 1, .W 1, .W 0, .S 1, .W 1, .W 0, .W 1, .S 1, .S 2, .S 0, .S 1, .F, .S 2, .W 0, .S 0, .S 1, .F, .F, .S 1, .F, .F, .S 1, .F, .S 2,
  .W 0, .S 0, .S 1, .F, .S 2, .W 0, .F, .S 1, .F, .S 2, .W 0, .F, .S 0, .W 1, .S 1, .W 1, .W 1, .S 2, .S 0, .S 1, .S 2, .W 0, .W 0, .W 0, .S 1, .S 2, .W 0, .S 0, .S 1, .W 0,
  .W 0, .S 1, .W 0, .W 0, .W 0, .S 0, .S 1, .W 1, .S 2, .S 0, .S 1, .W 1, .W 0, .S 1, .W 1, .W 0, .W 1, .S 1, .S 2, .W 1, .W 1, .S 2, .S 0, .S 1, .W 1, .W 0, .S 1, .W 1, .W 0, .W 1
]

end PackLean.NS5L.Pr3NearD
