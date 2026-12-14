import PackLean.NS5L.Pr5l15ImgD.Data
import PackLean.NS5L.Pr5l15NearD
import PackLean.NS5L.Pr5l15Side.Cfg

-- 自動で書き出したもの（pp/newsolids/ns5l/export_pr3l1_near.py、2026-12-07 22:56）。手で直さない。

/-! # Pr5l15 の像の表の検査（`decide +kernel`） -/

namespace PackLean.NS5L.Pr5l15ImgD

open PackLean.NS5L.Core

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem imgs_ok : imgsOk1 PackLean.NS5L.Pr5l15NearD.tb 192 PackLean.NS5L.Pr5l15Side.nearsL Gs Ps ms = true := by
  decide +kernel

end PackLean.NS5L.Pr5l15ImgD
