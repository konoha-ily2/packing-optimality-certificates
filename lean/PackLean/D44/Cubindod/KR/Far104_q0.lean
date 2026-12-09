-- 自動で書き出したもの（lean/tools/export_kernel_far.py、E3c）。手で直さない。
-- E3e：区間 3120〜3120（歩 94310〜94360）を wstepR で decide +kernel。
import PackLean.D44.Cubindod.KR.FarH
import PackLean.Review150.SegChunk
import PackLean.Review150.Chunks.Cubindod

namespace PackLean.D44.Cubindod.KR
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Cubindod PackLean.D44.Cubindod.K PackLean.D44.Cubindod.KR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_94310_94360 : stEq (runR P sbR toks s_94310 94310 94360) s_94360 = true := by
  rw [PackLean.Review150.runR_in2 PackLean.Review150.Cubindod.ab031 PackLean.Review150.Cubindod.len_toks031 List.length_nil (by decide) (by decide) (by decide)]
  decide +kernel

end PackLean.D44.Cubindod.KR
