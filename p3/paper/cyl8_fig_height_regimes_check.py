"""Check the plotted normalized regimes against the manuscript's exact formulas."""
import re
from pathlib import Path
from sympy import Rational, sqrt, simplify, sympify

source = Path(__file__).with_suffix(".tex").with_name("cyl8_fig_height_regimes.tex")
tex = source.read_text(encoding="ascii")
values = {}
for name, expr in re.findall(r"\\pgfmathsetmacro\{\\(\w+)\}\{([^\n{}]+)\}", tex):
    values[name] = simplify(sympify(re.sub(r"\\(\w+)", r"\1", expr),locals=values))
assert set(values) == { "rt", "kap", "twok", "tauu"}
r, k, k2, t = (values[n] for n in ("rt", "kap", "twok", "tauu"))
assert simplify(r - 2*(sqrt(3)-sqrt(2))) == 0
assert simplify(k - (1+1/sqrt(2))) == 0
assert simplify(k2 - 2*k) == 0
assert simplify(t - 2*sqrt(2+sqrt(3))) == 0
for a, b in zip((0,r,1,k,k2),(r,1,k,k2,t)):
    assert bool(a < b)
assert simplify(2*sqrt(Rational(2,3)) + t/sqrt(3) - t) == 0
curves = [lambda x: 2, lambda x: 2*x, lambda x: k2, lambda x: x]
for i, pt in enumerate((1,k,k2)):
    assert simplify(curves[i](pt)-curves[i+1](pt)) == 0
assert r"\draw[regime] (\rt,2)--(1,2)--(\kap,\twok)--(\twok,\twok)--(\tauu,\tauu);" in tex
assert r"\draw[tick] (\rt,1.13)--(\kap,1.13);" in tex
assert r"(\kap,\twok) circle[radius=1.8pt]" in tex
assert simplify(curves[1](k) - 2*k) == 0
print("CYL8 height figure: five exact breakpoints, continuity, and scope marks OK")

