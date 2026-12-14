import PackLean.NS5L.Pr6l2ImgD.Data
import PackLean.NS5L.Pr3l1NearD
import PackLean.NS5L.Pr6l2Side.Cfg

-- 自動で書き出したもの（pp/newsolids/ns5l/export_pr3l1_near.py、2026-12-06 22:20）。手で直さない。

/-! # Pr6l2 の像の表の検査（`decide +kernel`） -/

namespace PackLean.NS5L.Pr6l2ImgD

open PackLean.NS5L.Core

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem imgs_ok : imgsOk1 PackLean.NS5L.Pr3l1NearD.tb 192 PackLean.NS5L.Pr6l2Side.nearsL Gs Ps ms = true := by
  decide +kernel

end PackLean.NS5L.Pr6l2ImgD
