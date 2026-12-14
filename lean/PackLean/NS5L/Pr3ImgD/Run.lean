import PackLean.NS5L.Pr3ImgD.Data
import PackLean.NS5L.Pr3NearD.Cfg
import PackLean.NS5L.Pr3l3Side.Cfg

/-! 書き出し `pp/newsolids/ns5l/export_pr3l3_near.py`（2026-12-05 19:43）。手で直さない。 -/

/-! # pr3l3 の像の表の検査（`decide +kernel`） -/

namespace PackLean.NS5L.Pr3ImgD

open PackLean.NS5L.Core

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem imgs_ok : imgsOk PackLean.NS5L.Pr3NearD.nb 192 PackLean.NS5L.Pr3l3Side.nearsL Gs Ps ms = true := by
  decide +kernel

end PackLean.NS5L.Pr3ImgD
