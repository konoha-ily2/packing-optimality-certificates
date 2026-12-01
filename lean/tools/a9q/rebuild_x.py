"""A9q (2026-11-30): regenerate the generated modules of the dodintet equality proof and build it.

`PackLean.A9q.Main.dodintet_n02_eq_proof : PackLean.Formal.dodintet_n02_eq` (`IsMinEdge dod tet 2 s₀`,
`Formal/SpecEq.lean`) imports 330 generated modules that are not stored in the repository:

  PackLean/A9q/GenX/     101  export_far_x.py   (far intervals, way X constants)
  PackLean/A9q/BunX/     153  bundle_x.py       (chains of the intervals, records, far certificate)
  PackLean/A9q/LocalXK/   76  gen_local_kl.lean (local part, kernel tables and intervals)

Their SHA-256 are listed in sha256_a9q.txt (next to this file); every generation stage below compares the
written files with that list and stops if a single file differs or is missing.

Stages (run in this order; a stage is skipped when its output is already there):

  e3i     the inputs shared with E3i (v1.0.0): lean/tools/e3i/rebuild.py --only coarse, --only export,
          --only bundle (the merged far trees Coarse/, the E3i Gen/ files that bundle.py reads, and
          E3i/Bun/Recs.lean and E3i/NT/NTree.lean, which BunX imports). No E3i module is built here
          except those that BunX imports (lake builds them as prerequisites).
  export  export_far_x.py --files 0-50 → GenX/ (101), then the SHA-256 check   skip: all GenX match
  genX    lake build of the 101 GenX modules, --jobs per call                  skip: .olean newer than .lean
  bundle  bundle_x.py → BunX/ (153), then the SHA-256 check                    skip: all BunX match
  bunF    lake build of BunX/F*_* (101), --bun-jobs per call                   as genX
  bunR    lake build of BunX/R* (51), --bun-jobs per call                      as genX
  local   lake build PackLean.A9q.LocalXSeg PackLean.A9q.LocalXData, then
          `lake env lean tools/a9q/gen_local_kl.lean` → LocalXK/ (76), then the SHA-256 check
                                                                               skip: all LocalXK match
  localK  lake build of the 66 modules of kernel_items_lx.txt, --jobs per call as genX
  final   lake build PackLean.A9q.Main (BunX.All, LocalXDone and the hand-written modules)
  axioms  lean/tools/check.py --axioms on the main theorem, BunX.All.okAll and LocalXDone.hlocX:
          only propext, Classical.choice, Quot.sound

Usage (from anywhere; standard library only):
  python -X utf8 lean/tools/a9q/rebuild_x.py --dry-run     list the stages as "skip" or "run" with their commands
  python -X utf8 lean/tools/a9q/rebuild_x.py [--jobs 4] [--bun-jobs 2] [--from STAGE] [--only STAGE] [--no-skip]
  python -X utf8 lean/tools/a9q/rebuild_x.py --check-sha   only compare the generated files with sha256_a9q.txt
  python -X utf8 lean/tools/a9q/rebuild_x.py --write-sha   (authors) write sha256_a9q.txt from the current files
--jobs: modules per `lake build` call for GenX and LocalXK (one GenX module: about 11 min, peak RSS 3.0 GB).
--bun-jobs: modules per call for BunX F and R (one F module: about 1 min, peak RSS 9–10 GB; three at once went
over 28 GB on the authors' machine). lake has no -j option, so one call builds its modules side by side.
Exit code 0 only after the axiom check passes; 1 at the first failing stage.
"""
import argparse
import glob
import hashlib
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.normpath(os.path.join(HERE, "..", ".."))
ROOT = os.path.dirname(LEAN)
A9Q = os.path.join(LEAN, "PackLean", "A9q")
OLEAN = os.path.join(LEAN, ".lake", "build", "lib", "lean")
SHA = os.path.join(HERE, "sha256_a9q.txt")
E3I_REBUILD = os.path.join(LEAN, "tools", "e3i", "rebuild.py")
PY = [sys.executable, "-X", "utf8"]
STD = {"propext", "Classical.choice", "Quot.sound"}
AXIOMS = ("PackLean/A9q/Main.lean",
          ["PackLean.A9q.Main.dodintet_n02_eq_proof", "PackLean.A9q.BunX.All.okAll", "PackLean.A9q.LocalXDone.hlocX"])
DIRS = {"export": "GenX", "bundle": "BunX", "local": "LocalXK"}
STAGES = ["e3i", "export", "genX", "bundle", "bunF", "bunR", "local", "localK", "final", "axioms"]
FLAGS = (0x08000000 | 0x4000) if os.name == "nt" else 0   # no window, below-normal priority on Windows


def rel(p):
    return os.path.relpath(p, ROOT).replace(os.sep, "/")


def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


def sha_list(sub=None):
    """[(sha256, path relative to lean/)] of sha256_a9q.txt, only those under PackLean/A9q/<sub>/ if sub is given."""
    out = []
    for ln in open(SHA, encoding="utf-8"):
        if not ln.strip() or ln.startswith("#"):
            continue
        h, p = ln.split(None, 1)
        p = p.strip().lstrip("*")
        if sub is None or p.startswith(f"PackLean/A9q/{sub}/"):
            out.append((h, p))
    return out


def sha_bad(sub=None):
    L = sha_list(sub)
    bad = [p for h, p in L if not os.path.exists(os.path.join(LEAN, p)) or sha(os.path.join(LEAN, p)) != h]
    return bad, len(L)


def check_sha(sub=None):
    bad, n = sha_bad(sub)
    what = f"PackLean/A9q/{sub}/" if sub else "GenX, BunX and LocalXK"
    if bad or n == 0:      # n == 0: an empty SHA list is not a pass (v1.1.0, CG7g)
        print(f"  SHA-256 of {what}: {len(bad)} of {n} files differ or are missing, e.g. {bad[:3]}: stop", flush=True)
        return False
    print(f"  SHA-256 of {what}: {n} of {n} match", flush=True)
    return True


def write_sha():
    rows = []
    for sub in ("GenX", "BunX", "LocalXK"):
        for p in sorted(glob.glob(os.path.join(A9Q, sub, "*.lean"))):
            rows.append(f"{sha(p)}  {os.path.relpath(p, LEAN).replace(os.sep, '/')}")
    head = ["# SHA-256 of the generated modules of the dodintet equality proof (A9q), paths relative to lean/.",
            "# Check in lean/:  grep -v '^#' tools/a9q/sha256_a9q.txt | sha256sum -c --quiet",
            f"# {len(rows)} files: GenX 101, BunX 153, LocalXK 76 (written by lean/tools/a9q/rebuild_x.py --write-sha)."]
    with open(SHA, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(head + rows) + "\n")
    print(f"{rel(SHA)}: {len(rows)} files")


def mod_of(path):
    return os.path.relpath(path, LEAN)[:-5].replace(os.sep, ".")


def built(mod):
    src = os.path.join(LEAN, *mod.split(".")) + ".lean"
    ol = os.path.join(OLEAN, *mod.split(".")) + ".olean"
    return os.path.exists(ol) and os.path.exists(src) and os.path.getmtime(ol) >= os.path.getmtime(src)


def lake_steps(name, mods, k, a):
    out = []
    for i in range(0, len(mods), k):
        ch = mods[i:i + k]
        if not a.no_skip and all(built(m) for m in ch):
            continue
        out.append((f"{name} {ch[0].split('.')[-1]}… ({len(ch)} modules)", ["lake", "build"] + ch, LEAN))
    return out


def gen_stage(stage, cmds, a):
    sub = DIRS[stage]
    bad, n = sha_bad(sub)
    if not bad and not a.no_skip:
        return f"all {n} files of {sub}/ match sha256_a9q.txt", []
    return None, cmds + [(f"SHA-256 check of {sub}/", ["(internal) compare with sha256_a9q.txt"], "SHA:" + sub)]


def plan(stage, a):
    """(reason to skip or None, [(description, command, cwd)])"""
    if stage == "e3i":
        return None, [(f"E3i {s}", PY + [E3I_REBUILD, "--only", s], ROOT) for s in ("coarse", "export", "bundle")]
    if stage == "export":
        return gen_stage(stage, [("export_far_x.py", PY + [os.path.join(HERE, "export_far_x.py"), "--files", "0-50"], ROOT)], a)
    if stage == "genX":
        mods = [f"PackLean.A9q.GenX.{h[1].rsplit('/', 1)[1][:-5]}" for h in sha_list("GenX")]
        st = lake_steps("GenX", mods, a.jobs, a)
        return (None if st else f"all {len(mods)} GenX modules are built"), st
    if stage == "bundle":
        return gen_stage(stage, [("bundle_x.py", PY + [os.path.join(HERE, "bundle_x.py")], ROOT)], a)
    if stage in ("bunF", "bunR"):
        pre = "F" if stage == "bunF" else "R"
        mods = [f"PackLean.A9q.BunX.{p.rsplit('/', 1)[1][:-5]}" for _, p in sha_list("BunX")
                if p.rsplit("/", 1)[1].startswith(pre) and p.rsplit("/", 1)[1][1].isdigit()]
        st = lake_steps(stage, mods, a.bun_jobs, a)
        return (None if st else f"all {len(mods)} modules are built"), st
    if stage == "local":
        return gen_stage(stage, [
            ("prerequisites of gen_local_kl.lean", ["lake", "build", "PackLean.A9q.LocalXSeg", "PackLean.A9q.LocalXData"], LEAN),
            ("gen_local_kl.lean", ["lake", "env", "lean", "tools/a9q/gen_local_kl.lean"], LEAN)], a)
    if stage == "localK":
        mods = open(os.path.join(HERE, "kernel_items_lx.txt"), encoding="utf-8-sig").read().split()
        st = lake_steps("LocalXK", mods, a.jobs, a)
        return (None if st else f"all {len(mods)} LocalXK modules are built"), st
    if stage == "final":
        return None, [("Main", ["lake", "build", "PackLean.A9q.Main"], LEAN)]
    if stage == "axioms":
        return None, [("axioms", PY + [os.path.join(LEAN, "tools", "check.py"), AXIOMS[0], "--axioms"] + AXIOMS[1], ROOT)]
    raise ValueError(stage)


def show(cmd):
    return " ".join(rel(x) if os.path.isabs(x) and x.startswith(ROOT) else ("python" if x == sys.executable else x)
                    for x in cmd)


def run(desc, cmd, cwd):
    t0 = time.time()
    print(f"{time.strftime('%H:%M:%S')} {desc}\n  $ {show(cmd)}", flush=True)
    if cwd.startswith("SHA:"):
        return check_sha(cwd[4:])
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
    p = subprocess.run(cmd, cwd=cwd, creationflags=FLAGS)
    print(f"  exit={p.returncode}, {time.time() - t0:.0f} s", flush=True)
    return p.returncode == 0


def main():
    ap = argparse.ArgumentParser(description="regenerate the A9q modules and build PackLean.A9q.Main")
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--bun-jobs", type=int, default=2)
    ap.add_argument("--from", dest="frm", choices=STAGES, default=STAGES[0])
    ap.add_argument("--only", choices=STAGES)
    ap.add_argument("--no-skip", action="store_true")
    ap.add_argument("--check-sha", action="store_true")
    ap.add_argument("--write-sha", action="store_true")
    a = ap.parse_args()
    if a.write_sha:
        write_sha()
        return 0
    if a.check_sha:
        return 0 if check_sha() else 1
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
