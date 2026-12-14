import PackLean.NS5L.Pr3NearD.Cfg
import PackLean.NS5L.Pr3NearD.Toks
import PackLean.NS5L.Pr3LocD.Cfg

/-! 書き出し `pp/newsolids/ns5l/export_pr3l3_near.py`（2026-12-05 19:43）。手で直さない。 -/

/-! # pr3l3 の近傍：計算した区間が書き出した区間に入ること（`subOk`）と木の検査（`decide +kernel`） -/

namespace PackLean.NS5L.Pr3NearD

open PackLean.NS5L.Core

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subW0 : subOk (pLeaf true (pRest nb.fW0)) lW0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subW1 : subOk (pLeaf true (pRest nb.fW1)) lW1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subW2 : subOk (pLeaf true (pRest nb.fW2)) lW2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subA0 : subOk (pLeaf false nb.fA0) lA0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subA1 : subOk (pLeaf false nb.fA1) lA1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subA2 : subOk (pLeaf false nb.fA2) lA2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG0 : subOk (pLeaf true (pRest nb.fG0)) lG0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG1 : subOk (pLeaf true (pRest nb.fG1)) lG1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem run : runOkL cfg PackLean.NS5L.Pr3LocD.roots toks = true := by decide +kernel

end PackLean.NS5L.Pr3NearD
