import PackLean.NS5L.IvPoly
import PackLean.NS5L.Pr3LocD.Poly

/-! 書き出し `pp/newsolids/ns5l/export_pr3l3_upper.py`。手で直さない。

# pr3l3 の上界の符号の検査（根の箱 B5 の上で正、`coefOk`、分母 CU = 10⁶） -/

namespace PackLean.NS5L.Pr3UpperD

open PackLean.NS5L.Core PackLean.NS5L.Pr3LocD

def E1 : List (List Nat × Int) := [([0, 0, 1, 0, 0], 2), ([1, 1, 0, 0, 0], -2)]
def E3 : List (List Nat × Int) := [([0, 0, 0, 0, 1], -1), ([0, 0, 1, 0, 0], -2), ([0, 0, 2, 0, 1], 1), ([0, 2, 0, 0, 1], 1), ([1, 1, 0, 0, 0], 2), ([2, 0, 0, 0, 1], -1)]
def E4 : List (List Nat × Int) := [([0, 1, 0, 0, 0], 2), ([1, 0, 1, 0, 0], 2)]
def E5 : List (List Nat × Int) := [([0, 0, 0, 0, 0], -1), ([0, 0, 2, 0, 0], 1), ([0, 2, 0, 0, 0], -1), ([2, 0, 0, 0, 0], 1)]
def E6 : List (List Nat × Int) := [([0, 0, 0, 0, 0], -1), ([0, 0, 1, 0, 1], -2), ([0, 0, 2, 0, 0], 1), ([0, 2, 0, 0, 0], -1), ([1, 1, 0, 0, 1], -2), ([2, 0, 0, 0, 0], 1)]
def E7 : List (List Nat × Int) := [([0, 0, 0, 0, 0], -1), ([0, 0, 1, 0, 1], 2), ([0, 0, 2, 0, 0], 1), ([0, 2, 0, 0, 0], -1), ([1, 1, 0, 0, 1], 2), ([2, 0, 0, 0, 0], 1)]
def E8 : List (List Nat × Int) := [([0, 1, 1, 0, 0], -2), ([1, 0, 0, 0, 0], 2)]
def E9 : List (List Nat × Int) := [([0, 1, 0, 0, 1], -2), ([1, 0, 1, 0, 1], 2)]
def E10 : List (List Nat × Int) := [([0, 0, 0, 0, 0], 1), ([0, 0, 2, 0, 0], 1), ([0, 2, 0, 0, 0], -1), ([2, 0, 0, 0, 0], -1)]
def E11 : List (List Nat × Int) := [([0, 0, 0, 0, 0], 1), ([0, 0, 0, 1, 0], 1), ([0, 0, 2, 0, 0], -1), ([0, 0, 2, 1, 0], 1), ([0, 1, 1, 0, 0], 6), ([0, 2, 0, 0, 0], 1), ([0, 2, 0, 1, 0], 1), ([1, 0, 0, 0, 0], -6), ([2, 0, 0, 0, 0], -1), ([2, 0, 0, 1, 0], 1)]
def E12 : List (List Nat × Int) := [([0, 0, 0, 0, 0], 1), ([0, 0, 1, 0, 1], 2), ([0, 0, 2, 0, 0], -1), ([0, 2, 0, 0, 0], -1), ([1, 1, 0, 0, 1], -2), ([2, 0, 0, 0, 0], 1)]

theorem E1_ok : coefOk B5 D5 1000000 E1 ⟨1, 1000000000000⟩ = true := by decide +kernel
theorem E3_ok : coefOk B5 D5 1000000 E3 ⟨1, 1000000000000⟩ = true := by decide +kernel
theorem E4_ok : coefOk B5 D5 1000000 E4 ⟨1, 1000000000000⟩ = true := by decide +kernel
theorem E5_ok : coefOk B5 D5 1000000 E5 ⟨1, 1000000000000⟩ = true := by decide +kernel
theorem E6_ok : coefOk B5 D5 1000000 E6 ⟨1, 1000000000000⟩ = true := by decide +kernel
theorem E7_ok : coefOk B5 D5 1000000 E7 ⟨1, 1000000000000⟩ = true := by decide +kernel
theorem E8_ok : coefOk B5 D5 1000000 E8 ⟨1, 1000000000000⟩ = true := by decide +kernel
theorem E9_ok : coefOk B5 D5 1000000 E9 ⟨1, 1000000000000⟩ = true := by decide +kernel
theorem E10_ok : coefOk B5 D5 1000000 E10 ⟨1, 1000000000000⟩ = true := by decide +kernel
theorem E11_ok : coefOk B5 D5 1000000 E11 ⟨1, 1000000000000⟩ = true := by decide +kernel
theorem E12_ok : coefOk B5 D5 1000000 E12 ⟨1, 1000000000000⟩ = true := by decide +kernel

end PackLean.NS5L.Pr3UpperD
