import PackLean.TS1.CylTree

/-!
# TS1e 段 3：r = ⌈κD⌉/D の 1 点・a₂ ≥ 1/5 の 2 次元の木の受理（`pp/ts1/ts1e_gen_tree.py` の書き出し、手で直さない）

根の箱 `rootK`（`a₁ ∈ [0, 0.5774]`、`a₂ ∈ [1/5, 0.7072]`、`r = ⌈(1 + 1/√2)·D⌉/D` の 1 点）・深さ 12・
節 161・葉 81。節 150 以下の部分木は 1 本の `decide +kernel`（2 本）、それより上の節は
2 分の結果を literal で受けて `chk_glue` でつなぐ（1 本）。
-/

namespace PackLean.TS1

/-- 上の端 `r* = rTopK / D`（`⌈(1 + 1/√2)·D⌉`）。 -/
def rTopK : Int := 1876983755770

/-- 根の箱（`r` は 1 点）。 -/
def rootK : Box := ((0, 634858013878), (219902325555, 777574623164), (rTopK, rTopK))

end PackLean.TS1

namespace PackLean.TS1.K3

open PackLean.TS1

theorem t2 : chk 11 (((317429006939, 634858013878), (219902325555, 777574623164), (1876983755770, 1876983755770)) : Box) = true := by decide +kernel  -- 節 13

theorem t1 : chk 11 (((0, 317429006939), (219902325555, 777574623164), (1876983755770, 1876983755770)) : Box) = true := by decide +kernel  -- 節 147

theorem t0 : chk 12 (((0, 634858013878), (219902325555, 777574623164), (1876983755770, 1876983755770)) : Box) = true :=
  chk_glue (l := ((0, 317429006939), (219902325555, 777574623164), (1876983755770, 1876983755770))) (r := ((317429006939, 634858013878), (219902325555, 777574623164), (1876983755770, 1876983755770))) (by decide +kernel) t1 t2

end PackLean.TS1.K3

namespace PackLean.TS1

/-- **2 次元の木 1 本の受理**（区切った定理から）。 -/
theorem chk_rootK : chk 12 rootK = true := by
  have h := K3.t0
  exact h

end PackLean.TS1
