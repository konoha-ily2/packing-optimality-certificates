-- 自動で書き出したもの（lean/tools/export_kernel_far.py、E3c）。手で直さない。
-- E3e：区間 1080〜1082（歩 33348〜33458）を wstepR で decide +kernel。
import PackLean.D44.Octinoct.KR.FarH
import PackLean.Review150.SegChunk
import PackLean.Review150.Chunks.Octinoct

namespace PackLean.D44.Octinoct.KR
open PackLean.D16 PackLean.D16.KSegW PackLean.D16.KSegR PackLean.D44.Octinoct PackLean.D44.Octinoct.K PackLean.D44.Octinoct.KR

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_33348_33390 : stEq (runR P sbR toks s_33348 33348 33390) s_33390 = true := by
  rw [PackLean.Review150.runR_in2 PackLean.Review150.Octinoct.ab011 PackLean.Review150.Octinoct.len_toks011 List.length_nil (by decide) (by decide) (by decide)]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_33390_33437 : stEq (runR P sbR toks s_33390 33390 33437) s_33437 = true := by
  rw [PackLean.Review150.runR_in2 PackLean.Review150.Octinoct.ab011 PackLean.Review150.Octinoct.len_toks011 List.length_nil (by decide) (by decide) (by decide)]
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r_33437_33458 : stEq (runR P sbR toks s_33437 33437 33458) s_33458 = true := by
  rw [PackLean.Review150.runR_in2 PackLean.Review150.Octinoct.ab011 PackLean.Review150.Octinoct.len_toks011 List.length_nil (by decide) (by decide) (by decide)]
  decide +kernel

end PackLean.D44.Octinoct.KR
