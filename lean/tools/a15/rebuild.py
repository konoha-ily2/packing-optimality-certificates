"""A15 (2026-12-06): regenerate the generated modules of the tetintet equality proof, compare them with the
SHA-256 list, and build it.

`PackLean.A15.Main.tetintet_n02_eq_one` (and `tetintet_n02_eq`, the two forms of `Formal/SpecEqTet.lean`) imports
250 generated files, all stored in the repository:

  PackLean/A15/ConstsData.lean     1  export_consts.py   (s0, a0, a1 as polynomials in g, P, its cofactor, centres)
  PackLean/A15/UpperData.lean      1  export_upper.py    (the exact upper-bound configuration and the row cofactors)
  PackLean/A15/K/                248  export_k.py        (far and local trees cut into kernel-sized segments, the
                                                           tables of the local centres, LocData; K/items.txt is the
                                                           build list)

The generators (with the helper module stage0.py) read only the certificate files d40x_far.boxes.jsonl.gz and
d40x_local.leaves.jsonl.gz (in certificates/; pp/global_opt/ in the authors' working tree) and the output of
tools/a15/tab_print.lean (the tables of the seven local centres, computed by `#eval` from PackLean.A15.LocTab).
sha256_a15.txt (next to this file) lists the SHA-256 of these inputs and of the 250 generated files.

Stages (run in this order):

  tabs    lake build PackLean.A15.LocTab, then `lake env lean tools/a15/tab_print.lean` → WORK/a15_tabs.txt,
          compared with the list
  export  the three generators with A15_OUT=WORK/A15 (they write there, not into PackLean/A15), then every
          written file is compared with the list (and the set of files must be exactly the listed one)
  build   lake build of the 245 modules of K/items.txt, one module per call, in the order of the list
          (skip: .olean newer than .lean)
  final   lake build PackLean.A15.Main (MainCert, UpperX, K/LocData and the hand-written modules)
  axioms  lean/tools/check.py --axioms on the two main theorems, K.Far.far_hb and K.LocData.hlocA:
          only propext, Classical.choice, Quot.sound

The first two stages take about half a minute and need no heavy Lean build (tabs builds the hand-written
prerequisites of LocTab if they are missing). Build times on the authors' machine (Ryzen 7 5800X, 64 GB):
the 245 modules of `build` took 19.2 h of one module at a time in sum (the longest 20 min, peak RSS at most
5.3 GB each); in `final`, K/LocData together with Pre and LocGlue peaked at 17.8 GB, MainCert and
Main at 10.2 GB (a later build with one `lake build` call per module peaked at about 10.2 GB in all).
Do not run `final` beside other heavy Lean jobs.

Usage (from anywhere; standard library only):
  python -X utf8 lean/tools/a15/rebuild.py --dry-run        list the stages and their commands
  python -X utf8 lean/tools/a15/rebuild.py [--from STAGE] [--only STAGE] [--no-skip] [--work DIR]
  python -X utf8 lean/tools/a15/rebuild.py --check-sha      only compare the inputs and the stored files with the list
  python -X utf8 lean/tools/a15/rebuild.py --write-sha      (authors) write sha256_a15.txt from the current files
                                                            (the table file from WORK, after the stage tabs)
Exit code 0 only when every stage passed; 1 at the first failing stage.
"""
import argparse
import glob
import hashlib
import os
import shutil
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.normpath(os.path.join(HERE, "..", ".."))
ROOT = os.path.dirname(LEAN)
A15 = os.path.join(LEAN, "PackLean", "A15")
OLEAN = os.path.join(LEAN, ".lake", "build", "lib", "lean")
SHA = os.path.join(HERE, "sha256_a15.txt")
PY = [sys.executable, "-X", "utf8"]
STD = {"propext", "Classical.choice", "Quot.sound"}
AXIOMS = ("PackLean/A15/Main.lean",
          ["PackLean.A15.tetintet_n02_eq", "PackLean.A15.tetintet_n02_eq_one",
           "PackLean.A15.K.far_hb", "PackLean.A15.K.hlocA"])
# the data the generators read, listed with their paths in the public repository; in the authors' working tree
# certificates/ is pp/global_opt/
PUB = os.path.isdir(os.path.join(ROOT, "certificates")) and os.path.isdir(os.path.join(ROOT, "verifier"))
INPUTS = ["certificates/d40x_far.boxes.jsonl.gz", "certificates/d40x_local.leaves.jsonl.gz"]


def here(p):
    """An input path of the list in this layout."""
    return p if PUB else p.replace("certificates/", "pp/global_opt/", 1)
TABS = "a15_tabs.txt"   # listed as "work/a15_tabs.txt"; the authors' copy is pp/logs/a15_tabs.txt
STAGES = ["tabs", "export", "build", "final", "axioms"]
FLAGS = (0x08000000 | 0x4000) if os.name == "nt" else 0   # no window, below-normal priority on Windows


def rel(p):
    return os.path.relpath(p, ROOT).replace(os.sep, "/")


def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def generated():
    """Paths (relative to lean/PackLean/A15/) of the stored generated files, sorted."""
    out = ["ConstsData.lean", "UpperData.lean"]
    out += sorted("K/" + os.path.basename(p) for p in glob.glob(os.path.join(A15, "K", "*")))
    return out


def sha_list():
    """{kind: {path: sha256}}; kind is "input" (relative to the root), "work" or "A15" (relative to PackLean/A15)."""
    d = {"input": {}, "work": {}, "A15": {}}
    for ln in open(SHA, encoding="utf-8"):
        if not ln.strip() or ln.startswith("#"):
            continue
        h, p = ln.split(None, 1)
        p = p.strip()
        if p.startswith("work/"):
            d["work"][p[5:]] = h
        elif p.startswith("lean/PackLean/A15/"):
            d["A15"][p[len("lean/PackLean/A15/"):]] = h
        else:
            d["input"][here(p)] = h
    return d


def compare(what, listed, base, exact_set=True):
    bad = [p for p, h in listed.items() if not os.path.exists(os.path.join(base, p)) or sha(os.path.join(base, p)) != h]
    extra = []
    if exact_set:
        have = {os.path.relpath(p, base).replace(os.sep, "/") for p in glob.glob(os.path.join(base, "**", "*"), recursive=True)
                if os.path.isfile(p)}
        extra = sorted(have - set(listed))
    if bad or extra:
        print(f"  SHA-256 of {what}: {len(bad)} of {len(listed)} differ or are missing {bad[:3]}, "
              f"{len(extra)} not listed {extra[:3]}: stop", flush=True)
        return False
    print(f"  SHA-256 of {what}: {len(listed)} of {len(listed)} match", flush=True)
    return True


def check_inputs():
    return compare("the inputs", sha_list()["input"], ROOT, exact_set=False)


def check_stored():
    L = sha_list()
    ok = check_inputs()
    return compare("the stored files in lean/PackLean/A15", L["A15"], A15, exact_set=False) and ok


def write_sha(work):
    rows = [f"{sha(os.path.join(ROOT, here(p)))}  {p}" for p in INPUTS]
    tabs = os.path.join(work, TABS)          # from the stage tabs; the authors' first copy is pp/logs/a15_tabs.txt
    if not os.path.exists(tabs):
        tabs = os.path.join(ROOT, "pp", "logs", TABS)
    rows.append(f"{sha(tabs)}  work/{TABS}")
    gen = generated()
    rows += [f"{sha(os.path.join(A15, p))}  lean/PackLean/A15/{p}" for p in gen]
    head = ["# SHA-256 of the inputs and of the generated files of the tetintet equality proof (A15), paths relative",
            "# to the repository root; work/ is the scratch directory of lean/tools/a15/rebuild.py.",
            "# Check the stored files:  python -X utf8 lean/tools/a15/rebuild.py --check-sha",
            f"# {len(INPUTS)} inputs, 1 table file, {len(gen)} generated files (ConstsData, UpperData, "
            f"K/ {len(gen) - 2}); written by rebuild.py --write-sha."]
    with open(SHA, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(head + rows) + "\n")
    print(f"{rel(SHA)}: {len(rows)} files")


def built(mod):
    src = os.path.join(LEAN, *mod.split(".")) + ".lean"
    ol = os.path.join(OLEAN, *mod.split(".")) + ".olean"
    return os.path.exists(ol) and os.path.exists(src) and os.path.getmtime(ol) >= os.path.getmtime(src)


def items():
    """Modules of K/items.txt in order (a line "A,B:C" means C after A and B; A and B are listed before it)."""
    out = []
    for tok in open(os.path.join(A15, "K", "items.txt"), encoding="utf-8").read().split():
        m = tok.split(":")[-1]
        if m not in out:
            out.append(m)
    return out


def plan(stage, a):
    """(reason to skip or None, [(description, command or callable, cwd)])"""
    work = a.work
    if stage == "tabs":
        def tabs():
            os.makedirs(work, exist_ok=True)
            with open(os.path.join(work, TABS), "w", encoding="utf-8", newline="") as f:
                p = subprocess.run(["lake", "env", "lean", "tools/a15/tab_print.lean"], cwd=LEAN, stdout=f,
                                   creationflags=FLAGS)
            return p.returncode == 0 and compare("the tables", sha_list()["work"], work, exact_set=False)
        return None, [("LocTab", ["lake", "build", "PackLean.A15.LocTab"], LEAN),
                      ("tab_print.lean → work/" + TABS, tabs, None)]
    if stage == "export":
        out = os.path.join(work, "A15")

        def clean():
            shutil.rmtree(out, ignore_errors=True)
            os.makedirs(out)
            return check_inputs()
        env = dict(os.environ, A15_OUT=out, A15_TABS=os.path.join(work, TABS))
        return None, [("clear work/A15 and check the inputs", clean, None),
                      ("export_consts.py", PY + [os.path.join(HERE, "export_consts.py")], (ROOT, env)),
                      ("export_upper.py", PY + [os.path.join(HERE, "export_upper.py")], (ROOT, env)),
                      ("export_k.py", PY + [os.path.join(HERE, "export_k.py")], (ROOT, env)),
                      ("export_k.py --only locdata", PY + [os.path.join(HERE, "export_k.py"), "--only", "locdata"],
                       (ROOT, env)),
                      ("SHA-256 check of work/A15", lambda: compare("work/A15", sha_list()["A15"], out), None)]
    if stage == "build":
        mods = items()
        st = [(f"K {m.rsplit('.', 1)[1]}", ["lake", "build", m], LEAN) for m in mods if a.no_skip or not built(m)]
        return (None if st else f"all {len(mods)} modules of K/items.txt are built"), st
    if stage == "final":
        return None, [("Main", ["lake", "build", "PackLean.A15.Main"], LEAN)]
    if stage == "axioms":
        return None, [("axioms", PY + [os.path.join(LEAN, "tools", "check.py"), AXIOMS[0], "--axioms"] + AXIOMS[1], ROOT)]
    raise ValueError(stage)


def show(cmd):
    if callable(cmd):
        return "(internal)"
    return " ".join(rel(x) if os.path.isabs(x) and x.startswith(ROOT) else ("python" if x == sys.executable else x)
                    for x in cmd)


def run(desc, cmd, cwd):
    t0 = time.time()
    print(f"{time.strftime('%H:%M:%S')} {desc}\n  $ {show(cmd)}", flush=True)
    if callable(cmd):
        return cmd()
    env = None
    if isinstance(cwd, tuple):
        cwd, env = cwd
    if "--axioms" in cmd:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, encoding="utf-8", errors="replace",
                           creationflags=FLAGS)
        print(p.stdout.rstrip(), flush=True)
        ok = p.returncode == 0
        seen = 0
        for ln in p.stdout.splitlines():
            if ln.startswith("PackLean.") and ": " in ln:
                seen += 1
                used = {x.strip() for x in ln.split(": ", 1)[1].split("!!!")[0].split(",")}
                ok = ok and used <= STD   # also fails on the checker's "no axioms" / "could not read" messages
        ok = ok and seen == len(AXIOMS[1])
        print(f"  axioms: {'only the three standard axioms' if ok else 'CHECK THE OUTPUT ABOVE'}", flush=True)
        return ok
    p = subprocess.run(cmd, cwd=cwd, env=env, creationflags=FLAGS)
    print(f"  exit={p.returncode}, {time.time() - t0:.0f} s", flush=True)
    return p.returncode == 0


def main():
    ap = argparse.ArgumentParser(description="regenerate the A15 modules, compare them with sha256_a15.txt, build Main")
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--from", dest="frm", choices=STAGES, default=STAGES[0])
    ap.add_argument("--only", choices=STAGES)
    ap.add_argument("--no-skip", action="store_true")
    ap.add_argument("--work", default=os.path.join(LEAN, ".lake", "a15_rebuild"),
                    help="scratch directory for the regenerated files (default lean/.lake/a15_rebuild)")
    ap.add_argument("--check-sha", action="store_true")
    ap.add_argument("--write-sha", action="store_true")
    a = ap.parse_args()
    if a.write_sha:
        write_sha(a.work)
        return 0
    if a.check_sha:
        return 0 if check_stored() else 1
    stages = [a.only] if a.only else STAGES[STAGES.index(a.frm):]
    t0 = time.time()
    for s in stages:
        skip, cmds = plan(s, a)
        if skip:
            print(f"== {s}: skip ({skip})", flush=True)
            continue
        print(f"== {s}: {len(cmds)} steps", flush=True)
        if a.dry_run:
            for d, c, _ in cmds[:6]:
                print(f"  {d}\n    $ {show(c)}")
            if len(cmds) > 6:
                print(f"  … and {len(cmds) - 6} more")
            continue
        for d, c, cwd in cmds:
            if not run(d, c, cwd):
                print(f"== stopped at stage {s} ({time.time() - t0:.0f} s)", flush=True)
                return 1
    print(f"== done ({time.time() - t0:.0f} s{', dry run' if a.dry_run else ''})", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
