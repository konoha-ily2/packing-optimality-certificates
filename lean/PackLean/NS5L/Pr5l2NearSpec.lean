import PackLean.NS5L.Pr5l2NearCore

/-!
# NS5L 段 5：pr5l2 の近傍の検査の取り出し（Mathlib なし、2026-12-07）

設計 `plan/NS5L_design.md` 37 節。`Pr6l3NearSpec` の写し（`Core5` 用）。`Core5.regionOk`・`choiceOk` の中の数 `1`・`-1` は
Mathlib なしで書かれているので、ここで定数 `c1`・`cm1` を置いた形に取り出し、実数の側はこの定数で書く。
-/

namespace PackLean.NS5L.Core5

open PackLean.NS5L.Core

def c1 : Int := 1
def cm1 : Int := -1

theorem band {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

theorem choice_spec0 {b : TB} {v : VB} {B : List Iv} {D σ2 : Int} {c : TChoice}
    (h : choiceOk b v B D σ2 c = true) : ivHi B D (pH (fP b v 1 (-1) σ2 c.v0 c.v1 c.v2)) < 0 := by
  unfold choiceOk at h
  exact of_decide_eq_true h

theorem sign_spec {b : TB} {B : List Iv} {D : Int} (h : signOk b B D = true) :
    0 < ivLo B D (pFull (b.fA 0)) ∧ ivHi B D (pFull (b.fA 1)) < 0 :=
  ⟨of_decide_eq_true (band h).1, of_decide_eq_true (band h).2⟩

theorem region_spec0 {b : TB} {v : VB} {D : Int} {r : TRegion} (h : regionOk b v D r = true) :
    (0 < ivLo (List.zipWith Iv.mk r.lo r.hi) D (pFull (b.fA 0)) ∧
      ivHi (List.zipWith Iv.mk r.lo r.hi) D (pFull (b.fA 1)) < 0) ∧
    ivHi (List.zipWith Iv.mk r.lo r.hi) D (pH (fP b v 1 (-1) 1 r.cp.v0 r.cp.v1 r.cp.v2)) < 0 ∧
    ivHi (List.zipWith Iv.mk r.lo r.hi) D (pH (fP b v 1 (-1) (-1) r.cm.v0 r.cm.v1 r.cm.v2)) < 0 := by
  unfold regionOk at h
  obtain ⟨h1, h3⟩ := band h
  obtain ⟨h0, h2⟩ := band h1
  exact ⟨sign_spec h0, choice_spec0 h2, choice_spec0 h3⟩

/-- 同じものを定数 `c1`・`cm1` で（Mathlib を読むファイルから使う形）。 -/
theorem region_spec {b : TB} {v : VB} {D : Int} {r : TRegion} (h : regionOk b v D r = true) :
    (0 < ivLo (List.zipWith Iv.mk r.lo r.hi) D (pFull (b.fA 0)) ∧
      ivHi (List.zipWith Iv.mk r.lo r.hi) D (pFull (b.fA 1)) < 0) ∧
    ivHi (List.zipWith Iv.mk r.lo r.hi) D (pH (fP b v c1 cm1 c1 r.cp.v0 r.cp.v1 r.cp.v2)) < 0 ∧
    ivHi (List.zipWith Iv.mk r.lo r.hi) D (pH (fP b v c1 cm1 cm1 r.cm.v0 r.cm.v1 r.cm.v2)) < 0 := by
  have h' := region_spec0 h
  unfold c1 cm1
  exact h'

end PackLean.NS5L.Core5
