import PackLean.A15.LocTab

/-!
A15 stage 2: print the values of the table `mkTab side (centerMQX i)` for each centre, one line each (read by lean/tools/a15/export_k.py).
Usage (in lean/): lake env lean tools/a15/tab_print.lean > ../pp/logs/a15_tabs.txt
-/

open PackLean.D40 (Poly)
open PackLean.A15

def monoS (m : List Nat) : String := "[" ++ ", ".intercalate (m.map toString) ++ "]"
def polyS (p : Poly) : String := "[" ++ ", ".intercalate (p.map fun x => "(" ++ monoS x.1 ++ ", " ++ toString x.2 ++ ")") ++ "]"
def lpS (l : List Poly) : String := "[" ++ ", ".intercalate (l.map polyS) ++ "]"
def tabS (T : CenTab) : String :=
  "⟨[" ++ ", ".intercalate (T.mv.map lpS) ++ "], " ++ polyS T.sQ ++ ", " ++ polyS T.nsQ ++ ", " ++ polyS T.kQ ++ "⟩"

/-- Side of centre i (0 = A, 1 = B): the side of the centre in the local record (T_S to P_cyc2 are A, T_C is B). -/
def sideOf (i : Nat) : Nat := if i == 6 then 1 else 0

#eval do
  for i in List.range 7 do
    IO.println s!"TAB {i} {tabS (mkTab (sideOf i) (centerMQX i))}"
