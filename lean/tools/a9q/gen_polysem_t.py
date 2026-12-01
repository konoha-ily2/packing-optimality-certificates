"""A9q (2026-11-29): copy PackLean/Formal/PolySemN.lean (coefficients in ℚ(√ps)) mechanically into
PackLean/A9q/PolySemT.lean, with the meaning of the coefficients as a parameter `S : CSem` (PolySemN is not changed).
Lemmas that do not depend on the field (monoN, incAt, sAt, affAt, ax_param_le, …) are not copied; those of
PolySemN are opened and used.
  python -X utf8 lean/tools/a9q/gen_polysem_t.py"""
import os, re
HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.normpath(os.path.join(HERE, "..", ".."))
src = open(os.path.join(LEAN, "PackLean", "Formal", "PolySemN.lean"), encoding="utf-8").read().splitlines()

# split into declaration blocks (a preceding /-- … -/ goes with the next declaration)
START = re.compile(r"^(/--|/-!|@\[simp\] theorem |theorem |def |noncomputable def |#assert|end |namespace |open |variable )")
blocks, cur = [], []
for ln in src:
    if START.match(ln) and cur:
        if not (cur[0].startswith("/--") and all(not START.match(x) or x.startswith("/--") for x in cur)
                and cur[-1].rstrip().endswith("-/")):
            blocks.append(cur); cur = []
    cur.append(ln)
blocks.append(cur)

SKIP = {"getD_replicate_zero", "monoN_replicate", "monoN_zero", "incAt_length", "incAt_getD", "monoN_incAt",
        "getD_memN", "sAt", "sAt_fin", "sAt_fin'", "affAt", "foldl_add_getD", "ax_param_le", "nth_zipWith",
        "all_zipWith", "deg_of_not_any"}
NAME = re.compile(r"(?:theorem|def|noncomputable def) (\S+)")

out = []
for b in blocks:
    head = next((x for x in b if NAME.match(x.replace("@[simp] ", ""))), None)
    nm = NAME.match(head.replace("@[simp] ", "")).group(1) if head else None
    if nm in SKIP:
        continue
    if b[0].startswith("import") or b[0].startswith("/-!\n# A9n") or (b[0].startswith("/-!") and "A9n" in "".join(b[:3])):
        continue
    if b[0].startswith(("namespace", "end ", "open ", "#assert", "variable")):
        continue
    out.append("\n".join(b))
body = "\n".join(out)

REP = [
    ("fval ps", "S.val"), ("Len ps", "S.good"), ("WFN n ps", "WFN n S"), ("pEvalN n ps", "pEvalN n S"),
    ("StepOk n ps", "StepOk n S"), ("fmul ps", "S.mul"), ("pmul ps p q", "pmulS S p q"),
    ("psmulF ps c p", "psmulS S c p"), ("PackLean.D28.psmulF", "psmulS"),
    ("BracketG sqb (maskOf ps) K", "S.Brk sqb K"), ("fzero (2 ^ ps.length)", "S.zero"),
    ("(len_fzero ps)", "S.good_zero"), ("fval_fzero", "S.val_zero"),
    ("(n : ℕ) (ps : List ℕ)", "(n : ℕ) (S : CSem)"),
    ("fval_fadd", "S.val_add"), ("len_fadd", "S.good_add"), ("fval_fsmul", "S.val_smul"),
    ("len_fsmul", "S.good_smul"), ("fval_fmul", "S.val_mul"), ("len_fmul", "S.good_mul"),
    ("loHi_spec hb ha", "hb ha"),
]
for a, b in REP:
    body = body.replace(a, b)
body = body.replace("`2 ^ ps.length` components per coefficient", "good coefficients")
left = [l for l in body.splitlines() if re.search(r"ps", l)]
assert not left, left[:5]

HEAD = '''import PackLean.Formal.PolySemN

/-!
# A9q stage 4: the sparse polynomials of `D28.Core` with the coefficient meaning as a parameter

Written by `lean/tools/a9q/gen_polysem_t.py` from `PackLean/Formal/PolySemN.lean` (which is unchanged):
`fval ps` / `Len ps` / `fmul ps` are replaced by the fields of `S : CSem` (a value map that is additive,
`ℤ`-homogeneous and multiplicative on the good coefficients), and the √-bracket `BracketG sqb (maskOf ps) K` by
`S.Brk sqb K` (`loHi` brackets `K · value`).  The lemmas that do not depend on the coefficients
(`monoN_zero`, `monoN_incAt`, `affAt`, `ax_param_le`, …) are those of `PolySemN`.

Used with the tower `ℤ[φ][√c₁][√c₃]` of way X (`A9q.TowerSem.TS`); nothing else depends on it.
-/

namespace PackLean.A9q.PolySemT

open PackLean.D28 (FE fadd fsmul fzero fofInt fone loHi monoLb Mono Poly padd paddF psum
  psmulZ incAt pmulAff nth)
open PackLean.Formal.BoxTree (monoN monoN_zipWith)
open PackLean.Formal.PolySemN (getD_replicate_zero monoN_replicate monoN_zero incAt_length incAt_getD
  monoN_incAt getD_memN sAt sAt_fin sAt_fin' affAt foldl_add_getD ax_param_le nth_zipWith all_zipWith
  deg_of_not_any)

/-- The meaning of a coefficient. -/
structure CSem where
  val : FE → ℝ
  good : FE → Prop
  mul : FE → FE → FE
  zero : FE
  val_add : ∀ {a b : FE}, good a → good b → val (fadd a b) = val a + val b
  good_add : ∀ {a b : FE}, good a → good b → good (fadd a b)
  val_smul : ∀ (c : ℤ) (a : FE), val (fsmul c a) = c * val a
  good_smul : ∀ (c : ℤ) {a : FE}, good a → good (fsmul c a)
  val_mul : ∀ {a b : FE}, good a → good b → val (mul a b) = val a * val b
  good_mul : ∀ {a b : FE}, good a → good b → good (mul a b)
  val_zero : val zero = 0
  good_zero : good zero

/-- `loHi sqb` brackets `K · value` of every good coefficient. -/
def CSem.Brk (S : CSem) (sqb : List (ℤ × ℤ)) (K : ℝ) : Prop :=
  ∀ {c : FE}, S.good c → ((loHi sqb c).1 : ℝ) ≤ K * S.val c ∧ K * S.val c ≤ (loHi sqb c).2

/-- The product of polynomials (the body of `D28.pmul` with `S.mul`). -/
def pmulS (S : CSem) (p q : Poly) : Poly :=
  psum (p.map (fun (m, a) => q.map (fun (n, b) => (List.zipWith (· + ·) m n, S.mul a b))))

def psmulS (S : CSem) (c : FE) (p : Poly) : Poly := p.map (fun (m, a) => (m, S.mul c a))

variable {n : ℕ} {S : CSem} (x : Fin n → ℝ)

'''
TAIL = '''
#assert_std_axioms PackLean.A9q.PolySemT.pmul_spec PackLean.A9q.PolySemT.shiftLbN_spec
  PackLean.A9q.PolySemT.step_lam PackLean.A9q.PolySemT.pEvalN_zero

end PackLean.A9q.PolySemT
'''
dst = os.path.join(LEAN, "PackLean", "A9q", "PolySemT.lean")
open(dst, "w", encoding="utf-8", newline="\n").write(HEAD + body.strip() + "\n" + TAIL)
print(dst, len((HEAD + body + TAIL).splitlines()), "lines")
