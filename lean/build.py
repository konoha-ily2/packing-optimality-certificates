"""Build the Lean re-check of one case (or the injected-error tests), one module at a time.

Usage (from this lean/ directory, with elan installed; lean-toolchain pins the version):
  python build.py icoinoct                 # one case: cubinoct | icoincub | dodinico | icoinoct | icointet | cubintet
                                           #           | icoindod | octindod | cubinico | octintet
                                           #           | octinico | tetintet | dodincub | dodinoct | tetintet_n05
                                           #           | dodintet | cubindod | icoinico | dodindod | octinoct (v1.0.0, sandwich)
  python build.py all                      # all cases, then the #print axioms summaries
  python build.py inject [d16|b2|d28|d30|d31|d30s3|d40|d30x|d37n05|d45dt]  # injected-error certificates: every target must FAIL
                                           # (b2 = only the D16 tests of icoindod / octindod; d30x = dodincub and
                                           #  dodinoct; D30, D31, D30S3, D40 and D30X
                                           #  also build the targets listed in EXPECT_PASS, which must build)
  python build.py plateau                  # plateau corollaries (icointet / octintet, n = 2..5), decide +kernel
  python build.py inject plateau           # injected errors of the plateau corollaries (24 files): every target must FAIL
  python build.py kernel                   # optional kernel (decide +kernel) trials on parts of icoinoct / icointet
  python build.py d87                      # n >= 3 upper bounds (v1.0.0): octincub_n09 and dodinico_n13, decide +kernel
  python build.py inject d44               # injected errors of the four sandwich cases (v1.0.0): 27 must FAIL, 1 builds
  python build.py formal                   # v1.0: the 19 n = 2 main theorems (Formal/Spec.lean) and N2All.n2_all,
                                           #       kernel only (no native_decide), Mathlib; needs the dodintet modules
                                           #       of PackLean/E3i/ rebuilt first (tools/e3i/README.md, rebuild.py)
  python build.py tets                     # v1.2.0: the second proofs of icointet_n02 and cubintet_n02 (coarser n tree,
                                           #       shared D leaves; D28/IcoS, D28/CubS, Formal/Cases/IcoTetS, CubTetS),
                                           #       kernel only, Mathlib; about 830 far modules, one at a time
  python build.py tetm                     # v1.5.0: the third proofs of icointet_n02 and cubintet_n02 (mixed leaves;
                                           #       D28/IcoM, D28/CubM, Formal/Cases/IcoTetM, CubTetM), kernel only,
                                           #       Mathlib; 487 far modules, one at a time; pair modules up to 8.5 GB,
                                           #       K/Far up to 9.6 GB
  python build.py sc1                      # v1.2.0: the far segments of cubindod, icoinico, dodindod, octinoct through
                                           #       chunks (route of the review of platonic-packing#150): chunk
                                           #       modules, 668 part files, chains, case files, SC1/Check; one at a time.
                                           #       The part files need about 4.7 GB, KC/Far of dodindod about 18.5 GB
  python build.py eqs0                     # v1.3.0: the equalities s* = s0 of cubindod, icoinico, dodindod, octinoct
                                           #       (A12/, Formal/SpecEqS0, Formal/Cases/EqS0), kernel only, Mathlib;
                                           #       the 422 new modules one at a time in import order (their other
                                           #       imports, e.g. the far modules of P1k and D44, are built by Lake)

Modules are built in dependency order with `lake build <module>`, one at a time, so that at most one Lean
process runs (memory). For each case the script lists the modules and prints pass/fail and the wall time.
"""
import re
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
PL = HERE / "PackLean"

CASES = {
    # case: (directory under PackLean, module-name prefix)
    "icoinoct": ("D16/IcoOct", "PackLean.D16.IcoOct"),
    "icoincub": ("D16/IcoCub", "PackLean.D16.IcoCub"),
    "dodinico": ("D16/DodIco", "PackLean.D16.DodIco"),
    "cubinoct": ("D16/CubOct", "PackLean.D16.CubOct"),
    "icointet": ("D28/Ico", "PackLean.D28.Ico"),
    "cubintet": ("D28/Cub", "PackLean.D28.Cub"),
    "icoindod": ("D16/IcoDod", "PackLean.D16.IcoDod"),
    "octindod": ("D16/OctDod", "PackLean.D16.OctDod"),
    "cubinico": ("D30", "PackLean.D30"),
    "octintet": ("D31", "PackLean.D31"),
    "octinico": ("D30S3", "PackLean.D30S3"),
    "tetintet": ("D40", "PackLean.D40"),
    "dodincub": ("D30X/Cub", "PackLean.D30X.Cub"),
    "dodinoct": ("D30X/Oct", "PackLean.D30X.Oct"),
    "tetintet_n05": ("D37N05", "PackLean.D37N05"),
    "dodintet": ("D45DT", "PackLean.D45DT"),
    # v1.0.0 (D44): the n = 2 sandwiches of the four cases without a closed form
    "cubindod": ("D44/Cubindod", "PackLean.D44.Cubindod"),
    "icoinico": ("D44/Icoinico", "PackLean.D44.Icoinico"),
    "dodindod": ("D44/Dodindod", "PackLean.D44.Dodindod"),
    "octinoct": ("D44/Octinoct", "PackLean.D44.Octinoct"),
}
# cases whose modules are built in their own order (other stems in the directory, e.g. D31/Core, are left to the imports)
CASE_ORDER = {
    "octintet": [r"Data", r"Consts", r"Far\d+", r"Far", r"LocJ\d+", r"LocC\d+", r"Local"],
    "octinico": [r"Data", r"Tok\d+", r"Far", r"Local", r"Consts"],
    "tetintet": [r"Data", r"Consts", r"Far\d+", r"Far", r"Loc\d+", r"Local"],
    "dodincub": [r"Data", r"Tok\d+", r"Far", r"Local", r"Consts"],
    "dodinoct": [r"Data", r"Tok\d+", r"Far", r"Local", r"Consts"],
    "tetintet_n05": [r"Data", r"Consts", r"Far\d+", r"Far", r"Loc\d+", r"Local"],
    "dodintet": [r"Data", r"Consts", r"Local", r"Far\d+", r"Far"],
}
# summaries with #print axioms, built after the cases by `all`
AXIOMS = ["PackLean.D16.Axioms", "PackLean.D16.AxiomsB2", "PackLean.D28.Ico.Axioms", "PackLean.D28.Cub.Axioms",
          "PackLean.D30.Axioms", "PackLean.D31.Axioms", "PackLean.D30S3.Axioms", "PackLean.D40.Axioms",
          "PackLean.D30X.Cub.Axioms", "PackLean.D30X.Oct.Axioms",
          "PackLean.D37N05.Axioms", "PackLean.D45DT.Axioms",
          "PackLean.D44.Cubindod.Axioms", "PackLean.D44.Icoinico.Axioms", "PackLean.D44.Dodindod.Axioms",
          "PackLean.D44.Octinoct.Axioms"]
# injected-error modules that are expected to BUILD. In D30/Test/RhoBig only the local theorem is the injected-error
# test: the far theorem passes, because widening the L region only makes the far check easier, and the constants
# theorem passes, because ρ₀ = 1/8 and r0 = ρ₀·rden are consistent with each other (Consts was not built in the
# original Q58 test run; it is listed here so that it is not counted as an injected-error target)
EXPECT_PASS = {"PackLean.D30.Test.RhoBig.Far", "PackLean.D30.Test.RhoBig.Consts"}
# D31/Test/UJ (U_J 5/16 -> 5/32): only the far module Far000 is the injected-error test (its L leaves of J leave the
# narrower J range). The local module LocJ passes: narrowing J only makes the local check easier (as in test n2 of D31)
EXPECT_PASS |= {"PackLean.D31.Test.UJ.LocJ"}
# D30S3 (octinico, tube): the tube far part and the local root boxes read the same constants S3. RhoBig (ρ₀ 1/64 -> 1/32)
# and TwBig (TW 9/512 -> 9/256) widen the tube: the far theorem passes, because the leaves of the original (narrower)
# tube stay inside the wider one, so the far check only gets easier; the constants theorem passes, because the widened
# values are consistent with each other (RhoBig also sets ρ₀ and r0 of D16 to 1/32) and TW is not a checked constant.
# TcShift (TC 1/512 -> 5/256) moves the tube centre, which is not part of the constants check, so its Consts passes.
# The injected-error tests of these three are the Local modules (and Far for TcShift)
EXPECT_PASS |= {"PackLean.D30S3.Test.RhoBig.Far", "PackLean.D30S3.Test.RhoBig.Consts",
                "PackLean.D30S3.Test.TwBig.Far", "PackLean.D30S3.Test.TwBig.Consts",
                "PackLean.D30S3.Test.TcShift.Consts"}
# D40/Test/R0Big (r₀ 1/32 -> 1/16): the local modules LocS and LocC are the injected-error tests. The far module Far000
# (an n box with L leaves) passes: widening L keeps the 1/32 L leaves inside it, so the far check only gets easier
EXPECT_PASS |= {"PackLean.D40.Test.R0Big.Far000"}
# D30X/{Cub,Oct}/Test/RhoBig (ρ₀ doubled): only the local module is the injected-error test. The far theorem passes,
# because widening the L region only makes the far check easier, and the constants theorem passes, because the doubled
# ρ₀ and r0 are consistent with each other (as for D30/Test/RhoBig)
EXPECT_PASS |= {"PackLean.D30X.Cub.Test.RhoBig.Far", "PackLean.D30X.Cub.Test.RhoBig.Consts",
                "PackLean.D30X.Oct.Test.RhoBig.Far", "PackLean.D30X.Oct.Test.RhoBig.Consts"}
# D37N05/Test/R0Big (r0 1/16 -> 1/8): LocS, LocC and Consts (regionOk) are the injected-error tests. The far module
# Far000 (an n box with L leaves) passes: widening L keeps the 1/16 L leaves inside it, so the far check only gets easier
EXPECT_PASS |= {"PackLean.D37N05.Test.R0Big.Far000"}
# D45DT/Test/R0Big (r0 1/32 -> 1/16): the local module is the injected-error test; the far module Far000 (an n box with
# L leaves) passes: widening the tubes keeps the 1/32 L leaves inside them, so the far check only gets easier
EXPECT_PASS |= {"PackLean.D45DT.Test.R0Big.Far000"}
# D30S3 exports every part (Data, Tok, Far, Local, Consts) into each Test/<name>/ directory, but an injected error touches
# only some of them; the untouched parts are not tests and are not built. Listed here: the injected-error targets
# (expected to FAIL) of each D30S3 test, as built in the original run (plan D12 section 19), besides EXPECT_PASS
INJECT_ONLY = {"D30S3": {
    "Lam": ["Far"], "Sum": ["Far"], "Drop": ["Far"], "Disc": ["Far"], "Ident": ["Local", "Consts"], "Tsmall": ["Consts"],
    "LocCand": ["Local"], "LocDrop": ["Local"], "Nolift": ["Local"], "WCand": ["Local"], "RhoBig": ["Local"],
    "TwBig": ["Local"], "TcShift": ["Local", "Far"], "LiftZero": ["Local"], "LiftHalf": ["Local"], "WHalf": ["Local"]},
    # D44 (v1.0.0): SBig of icoinico and dodindod writes every part, but in the original run (plan D12 section 24,
    # pp/logs/a11_lean_inject.json) only their local and constants modules were built as tests; the far modules are
    # not targets
    "D44/Icoinico": {"SBig": ["Local", "Consts"]}, "D44/Dodindod": {"SBig": ["Local", "Consts"]}}
# kernel trials (not part of `all`); for cubinico only the trials that finished (ConstsAll and LocalAll were stopped)
KERNEL = ["PackLean.D16.IcoOct.Kernel", "PackLean.D28.Ico.Kernel.Axioms", "PackLean.D30.Kernel.Axioms"]
# octintet: constants and identities, then the far/local trials (D31/Kernel/Loc3, a C face with 215 leaves, took
# about 7 min and 9.5 GB in the original run)
KERNEL += ["PackLean.D31.Kernel.Consts", "PackLean.D31.Kernel.Axioms"]
# octinico: the trials that finished (Kernel/Local, one whole tube edge, was stopped at 10.7 GB); one local leaf took
# about 50 s and 3.4 GB in the original run
KERNEL += ["PackLean.D30S3.Kernel.Axioms"]
# tetintet: constants, three small n boxes (Far000, about 400 s and 7.1 GB in the original run) and three local faces
# (Loc: two faces, Loc2: one face; Kernel/Far001, the middle n box, was stopped at 8 GB)
KERNEL += ["PackLean.D40.Kernel.Axioms"]
# order inside a case directory: data first, then the far chunks, the far theorem, the local theorem, the constants
ORDER = [r"Data", r"CoverData", r"Tok\d+", r"CoverTok\d+", r"Far\d+", r"Far", r"CoverFar", r"Local", r"CoverLocal", r"Consts"]

# cases whose modules are listed explicitly, in dependency order (flat directory; the axioms files are included)
EXPLICIT = {
    # v1.0.0: the exact upper-bound placements of octincub_n09 and dodinico_n13 (decide +kernel, no Mathlib)
    "d87": ["PackLean.D87Oct.Arith", "PackLean.D87Dod.Arith"],
    # v1.0: the 19 n = 2 main theorems, one module per case (the last theorem `<case>_n02_proof` of each), then the
    # conjunction N2All.n2_all. Each module prints its `#print axioms`; the claims are stated in Formal/Spec.lean.
    # cubinoct's main theorem is in Formal/CubinoctUpper.lean (`Up.cubinoct_n02_proof`), cubindod's in Cases/CubDodR.
    "formal": ["PackLean.Formal.CubinoctUpper"] + ["PackLean.Formal.Cases." + s for s in
               ("IcoCub", "DodIco", "IcoOct", "IcoDod", "OctDod", "CubIco", "IcoTet", "CubTet", "OctTet", "OctIco",
                "DodCub", "DodOct", "TetTet", "DodTet", "CubDodR", "IcoIco", "DodDod", "OctOct")]
              + ["PackLean.Formal.N2All"],
    "plateau": ["PackLean.Plateau." + s for s in
                ("Core", "Data", "Ico", "Oct", "N5Data", "N5", "N5EndCore", "N5End", "Axioms", "N5Axioms")],
}
# inject groups whose Test/ directories sit one level deeper
INJECT_GROUPS = {"d30x": ["D30X/Cub", "D30X/Oct"],
                 "d44": ["D44/Cubindod", "D44/Icoinico", "D44/Dodindod", "D44/Octinoct"]}
# D44/Octinoct/Test/SBig (s-bar raised to s_up + 1e-10): the local and constants modules are the injected-error tests.
# The far module builds: the far boxes keep a margin above the raised S-bar, because the neighbourhood of R-hat is in
# the local region L (the original expectation table listed it wrongly; plan D12 section 24, pp/logs/a11_lean_inject.json)
EXPECT_PASS |= {"PackLean.D44.Octinoct.Test.SBig.Far"}
# injected-error groups kept as flat files in <dir>/Test/, and the Lean messages that count as "rejected by the check".
# These use `decide +kernel`: a wrong certificate fails either with "application type mismatch" (the kernel does not
# accept the value as true) or with "`decide` proved that the proposition ... is false".
FLAT_INJECT = {"plateau": ("Plateau", ["application type mismatch", "proved that the proposition"])}


def rank(stem):
    for i, pat in enumerate(ORDER):
        if re.fullmatch(pat, stem):
            return (i, stem)
    return (len(ORDER), stem)


def case_modules(case):
    d, prefix = CASES[case]
    stems = [p.stem for p in (PL / d).glob("*.lean") if p.stem not in ("Axioms", "Kernel")]
    if case in CASE_ORDER:
        order = CASE_ORDER[case]
        key = lambda s: (next(i for i, pat in enumerate(order) if re.fullmatch(pat, s)), s)
        return [f"{prefix}.{s}" for s in sorted((s for s in stems if any(re.fullmatch(p, s) for p in order)), key=key)]
    # only the stems named in ORDER: v1.0 puts kernel-only helpers of the formal proofs (e.g. D28/Ico/Upper.lean)
    # next to the v0.3.0 case files, and they are not part of the native_decide re-check
    return [f"{prefix}.{s}" for s in sorted((s for s in stems if rank(s)[0] < len(ORDER)), key=rank)]


def tets_modules():
    """v1.2.0: the far modules of D28/IcoS and D28/CubS in dependency order (data, the table of D leaves and its check,
    the keys, the segments, the pairs, the far theorem), each followed by its case module."""
    order = [r"DTab", r"DTabOk", r"FarKey\d+", r"FarS\d+_\d+", r"Far\d+", r"Far"]

    def key(s):
        i = next(i for i, pat in enumerate(order) if re.fullmatch(pat, s))
        return (i, [int(x) for x in re.findall(r"\d+", s)])
    out = []
    for d, case in (("IcoS", "IcoTetS"), ("CubS", "CubTetS")):
        stems = [p.stem for p in (PL / "D28" / d / "K").glob("*.lean") if any(re.fullmatch(q, p.stem) for q in order)]
        out += [f"PackLean.D28.{d}.Data"] + [f"PackLean.D28.{d}.K.{s}" for s in sorted(stems, key=key)]
        out.append(f"PackLean.Formal.Cases.{case}")
    return out


def tetm_modules():
    """v1.5.0: the bridge of the mixed leaves, then the far modules of D28/IcoM and D28/CubM in dependency order (data,
    the table of D leaves and its check, the keys, the segments, the pairs, the far theorem), each followed by its case module."""
    order = [r"DTab", r"DTabOk", r"FarKey\d+", r"FarS\d+_\d+", r"Far\d+", r"Far"]

    def key(s):
        i = next(i for i, pat in enumerate(order) if re.fullmatch(pat, s))
        return (i, [int(x) for x in re.findall(r"\d+", s)])
    out = ["PackLean.Formal.TetFarKMCase"]
    for d, case in (("IcoM", "IcoTetM"), ("CubM", "CubTetM")):
        stems = [p.stem for p in (PL / "D28" / d / "K").glob("*.lean") if any(re.fullmatch(q, p.stem) for q in order)]
        out += [f"PackLean.D28.{d}.Data"] + [f"PackLean.D28.{d}.K.{s}" for s in sorted(stems, key=key)]
        out.append(f"PackLean.Formal.Cases.{case}")
    return out


def sc1_modules():
    """v1.2.0: per case the chunk module, the part files of the far segments, the chains, KC/Far, the case module and
    SC1/<case>; then SC1/Check.  The other imports (data, local, constants) are built by Lake when first needed."""
    nums = lambda p: [int(x) for x in re.findall(r"\d+", p.stem)]
    out = []
    for c, cx in (("Dodindod", "DodDod"), ("Cubindod", "CubDodR"), ("Icoinico", "IcoIco"), ("Octinoct", "OctOct")):
        d = PL / "D44" / c
        out.append(f"PackLean.Review150.Chunks.{c}")
        out += [f"PackLean.D44.{c}.KR.{p.stem}" for p in sorted((d / "KR").glob("Far*_q*.lean"), key=nums)]
        out += [f"PackLean.D44.{c}.KC.{p.stem}" for p in sorted((d / "KC").glob("Far?*.lean"), key=nums)]
        out += [f"PackLean.D44.{c}.KC.Far", f"PackLean.Formal.Cases.{cx}C", f"PackLean.SC1.{c}"]
    return out + ["PackLean.SC1.Check"]


def eqs0_modules():
    """v1.3.0: the modules of A12/ and Formal/SpecEqS0, Formal/Cases/EqS0 in the import closure of Formal.Cases.EqS0,
    in import order (each after the modules it imports).  The other imports are built by Lake when first needed."""
    root, out, seen = "PackLean.Formal.Cases.EqS0", [], set()
    mine = lambda m: m.startswith("PackLean.A12.") or m in ("PackLean.Formal.SpecEqS0", root)

    def imports(m):
        res = []
        with open(HERE / (m.replace(".", "/") + ".lean"), encoding="utf-8") as f:
            for line in f:
                s = line.strip()
                if s.startswith("import "):
                    res.append(s.split()[1])
                elif s.startswith(("/-", "namespace", "open", "def", "theorem", "set_option", "section")):
                    break
        return [i for i in res if i.startswith("PackLean.")]
    stack = [(root, False)]
    while stack:                      # iterative post-order (the closure is deep)
        m, done = stack.pop()
        if done:
            if mine(m):
                out.append(m)
            continue
        if m in seen:
            continue
        seen.add(m)
        stack.append((m, True))
        stack += [(i, False) for i in reversed(imports(m)) if i not in seen]
    return out

def inject_targets(group):
    """Injected-error modules: in each Test/<name>/ directory, the modules that are not data or tree chunks."""
    out = []
    b2 = group is not None and group.lower() == "b2"
    if group is None:
        groups = ["D16", "D28", "D30", "D31", "D30S3", "D40", "D37N05", "D45DT"] + [g for gs in INJECT_GROUPS.values() for g in gs]
    elif group.lower() in INJECT_GROUPS:
        groups = INJECT_GROUPS[group.lower()]
    else:
        groups = ["D16" if b2 else group.upper()]
    for g in groups:
        for d in sorted((PL / g / "Test").iterdir()):
            if d.is_dir() and (not b2 or d.name.startswith(("IcoDod", "OctDod"))):
                only = INJECT_ONLY.get(g, {}).get(d.name)
                for p in sorted(d.glob("*.lean")):
                    if only is not None and p.stem not in only:
                        continue
                    if not re.fullmatch(r"Data|CoverData|Tok\d+|CoverTok\d+", p.stem):
                        m = f"PackLean.{g.replace('/', '.')}.Test.{d.name}.{p.stem}"
                        if m not in EXPECT_PASS:
                            out.append(m)
    return out


def build(mod):
    t0 = time.time()
    p = subprocess.run(["lake", "build", mod], cwd=HERE, capture_output=True, text=True, encoding="utf-8", errors="replace")
    dt = time.time() - t0
    return p.returncode == 0, dt, p.stdout + p.stderr


def run(mods, expect_fail=False, marks=None):
    t_all = time.time()
    bad = []
    for m in mods:
        ok, dt, log = build(m)
        if expect_fail:
            # an injected error must make `native_decide` evaluate the statement to false (not a syntax/other error)
            hit = any(s in log for s in (marks or ["native_decide` evaluated that the proposition"]))
            good = (not ok) and hit
            print(f"{m}: {'rejected as expected' if good else 'UNEXPECTED: ' + ('built' if ok else 'failed for another reason')} ({dt:.0f} s)", flush=True)
        else:
            good = ok
            print(f"{m}: {'passed' if ok else 'FAILED'} ({dt:.0f} s)", flush=True)
            for line in log.splitlines():
                if "axioms" in line or "depends on" in line:
                    print("   " + line.strip())
        if not good:
            bad.append(m)
            print("\n".join(l for l in log.splitlines() if "error" in l.lower())[-2000:], flush=True)
    print(f"== {len(mods) - len(bad)}/{len(mods)} as expected, {time.time() - t_all:.0f} s total")
    if not mods:      # v1.1.0 (CG7g): an empty list of modules is not a pass
        print("== no module to build: FAILED", flush=True)
    return bool(mods) and not bad


def main(argv):
    if not argv:
        print(__doc__); return 2
    what = argv[0]
    if what in CASES:
        return 0 if run(case_modules(what)) else 1
    if what in EXPLICIT:
        return 0 if run(EXPLICIT[what]) else 1
    if what == "inject" and len(argv) > 1 and argv[1] in FLAT_INJECT:
        d, marks = FLAT_INJECT[argv[1]]
        mods = [f"PackLean.{d}.Test.{p.stem}" for p in sorted((PL / d / "Test").glob("*.lean"))]
        return 0 if run(mods, expect_fail=True, marks=marks) else 1
    if what == "all":
        mods = [m for c in CASES for m in case_modules(c)]
        mods += AXIOMS
        return 0 if run(mods) else 1
    if what == "inject":
        group = argv[1] if len(argv) > 1 else None
        ok = run(inject_targets(group), expect_fail=True)
        exp = sorted(m for m in EXPECT_PASS if group is None or m.startswith(f"PackLean.{group.upper()}."))
        if exp:
            print("expected to build (EXPECT_PASS):")
            ok = run(exp) and ok
        return 0 if ok else 1
    if what == "kernel":
        return 0 if run(KERNEL) else 1
    if what == "tets":
        return 0 if run(tets_modules()) else 1
    if what == "tetm":
        return 0 if run(tetm_modules()) else 1
    if what == "sc1":
        return 0 if run(sc1_modules()) else 1
    if what == "eqs0":
        return 0 if run(eqs0_modules()) else 1
    print(__doc__); return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
