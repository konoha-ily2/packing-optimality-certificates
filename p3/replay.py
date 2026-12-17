#!/usr/bin/env python3
"""Replay a fixed P3 source bundle, with no reused project oleans."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess as sp
import time

HERE = Path(__file__).resolve().parent
PROJECT = HERE / "lean"
WIN = os.name == "nt"
FLAGS = sp.CREATE_NO_WINDOW if WIN else 0
PIN = "leanprover/lean4:v4.36.0-rc2"
COMMIT = "b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a"
STOCK = {"propext", "Classical.choice", "Quot.sound"}
OPTS = ["-Dpp.unicode.fun=true", "-DrelaxedAutoImplicit=false",
        "-Dweak.linter.mathlibStandardSet=true", "-DmaxSynthPendingDepth=3"]

def require(test, msg):
    if not test:
        raise RuntimeError(str(msg))

def checked_dir(d):
    require(d.is_dir(), ("missing directory", d))
    return d

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def verify():
    entries = {}
    for row in (HERE / "SHA256SUMS").read_text("utf8").splitlines():
        digest, rel = row.split("  ", 1)
        p = HERE / rel
        require(rel not in entries and p.resolve().is_relative_to(HERE), rel)
        require(sha(p) == digest, ("SHA256 mismatch", rel))
        entries[rel] = digest
    files = {p.relative_to(HERE).as_posix() for p in HERE.rglob("*")
             if p.is_file() and p.name != "SHA256SUMS"}
    require(set(entries) == files, ("unlisted or missing bundle files", files ^ entries.keys()))
    return entries

def checked(cmd, cwd, env=None):
    return sp.check_output(cmd, cwd=cwd, env=env, text=True, encoding="utf8", creationflags=FLAGS, timeout=60).strip()

def paper(out):
    work = out / "paper"
    work.mkdir()
    import shutil
    for p in (HERE / "paper").iterdir():
        if p.suffix in (".tex", ".py", ".tsv"):
            shutil.copyfile(p, work / p.name)
    main = "cyl8_integrated_1217_dot"
    for i in (1, 2):
        with (work / f"build_{i}.log.txt").open("wb") as log:
            sp.run(["pdflatex", "-interaction=nonstopmode", "-halt-on-error", main + ".tex"], cwd=work,
                   stdout=log, stderr=sp.STDOUT, timeout=180, creationflags=FLAGS, check=True)
    log = (work / "build_2.log.txt").read_text("utf8", errors="replace")
    require(not re.search(r"LaTeX Warning|Package .* Warning|Overfull|undefined references", log), "TeX warnings")
    require(re.search(r"Output written on .* \(19 pages,", log), "PDF must have 19 pages")
    def pdftext(pdf):
        return checked(["pdftotext", "-layout", str(pdf), "-"], work)
    require(pdftext(work / (main + ".pdf")) == pdftext(HERE / "paper" / (main + ".pdf")), "PDF layout text mismatch")
    for p in sorted(work.glob("*.py")):
        print(checked([os.sys.executable, "-X", "utf8", str(p)], work), flush=True)
    print("PAPER PASS 19 pages; layout text identical; two figures and the §8 spot check", flush=True)

def lean(args, meta):
    import psutil
    require(psutil.virtual_memory().available >= (25 << 30), "25 GiB free RAM required to start")
    me = psutil.Process()
    if WIN:
        me.nice(psutil.BELOW_NORMAL_PRIORITY_CLASS)
    else:
        me.nice(5)
    allowed = me.cpu_affinity()
    loads = psutil.cpu_percent(interval=0.5, percpu=True)
    me.cpu_affinity([min(allowed, key=loads.__getitem__)])
    require((PROJECT / "lean-toolchain").read_text().strip() == PIN, "unexpected toolchain")
    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN_")}
    env["LEAN_NUM_THREADS"] = "1"
    version = checked([args.lean, "--version"], PROJECT, env)
    require(COMMIT in version and "4.36.0-rc2" in version, version)

    external = []
    pins = {}
    for pkg in json.loads((PROJECT / "lake-manifest.json").read_text("utf8"))["packages"]:
        checkout = checked_dir(args.deps.resolve() / pkg["name"])
        got = checked(["git", "rev-parse", "HEAD"], checkout)
        require(got == pkg["rev"], (pkg["name"], got, pkg["rev"]))
        require(not checked(["git", "status", "--porcelain", "--untracked-files=no"], checkout), ("dirty dependency",checkout))
        cache = checkout / ".lake/build/lib/lean"
        require(not (cache / "PackLean").exists(), cache)
        if cache.is_dir():
            external.append(cache)
        else:
            require(pkg["name"] == "Cli", cache)
        pins[pkg["name"]] = {"url": pkg["url"], "revision": got, "cached_oleans": cache.is_dir()}
    require(len(external) == 8, external)

    graph = meta["internal_graph"]
    seq, active, seen = [], set(), set()
    def visit(m):
        if m in seen:
            return
        require(m in graph and m not in active, ("missing import or cyclic dependency", m))
        active.add(m)
        for n in graph[m]:
            if n in graph:
                visit(n)
        active.remove(m)
        seen.add(m)
        seq.append(m)
    for root in meta["roots"]:
        visit(root)
    require(set(seq) == set(graph) and len(seq) == 181, "invalid dependency closure")
    require({p.relative_to(PROJECT).with_suffix("").as_posix().replace("/", ".")
             for p in PROJECT.rglob("*.lean") if p.name != "P3IntegratedAudit.lean"} == set(seq), "bundle source set mismatch")
    dest = args.out / "oleans"
    dest.mkdir()
    logs = args.out / "modules"
    logs.mkdir()
    env["LEAN_PATH"] = os.pathsep.join(str(p) for p in [dest, *external])
    report = args.out / "build-plan.json"
    report.write_text(json.dumps(dict(toolchain=version, pins=pins, sequence=seq, pid=os.getpid(),
                                      cpu=me.cpu_affinity(), external_cache=True, project_cache=False), indent=2), encoding="utf8")
    start = time.monotonic()
    print("LEAN START", len(seq), "new project modules;", version, "PID", os.getpid(), flush=True)

    def run(name, src, target=None):
        cmd = [args.lean, "-j", "1", f"--root={PROJECT}"] + (OPTS if name.startswith("PackLean.") else [])
        if target:
            target.parent.mkdir(parents=True, exist_ok=True)
            cmd += ["-o", str(target)]
        log = logs / (name + ".log")
        t = time.monotonic()
        with log.open("xb") as fp:
            print("START", name, flush=True)
            p = sp.Popen(cmd + [str(src)], cwd=PROJECT, stdout=fp, stderr=sp.STDOUT,
                         env=env, creationflags=FLAGS)
            peak = 0
            try:
                q = psutil.Process(p.pid)
                while p.poll() is None:
                    try:
                        mem = q.memory_info()
                        peak = max(peak, getattr(mem, "peak_wset", mem.rss))
                    except psutil.NoSuchProcess:
                        pass
                    require(peak < 18 << 30 and psutil.virtual_memory().available >= 8 << 30
                            and time.monotonic() - t < 600 and time.monotonic() - start < 5400,
                            ("resource limit", name, peak))
                    time.sleep(.25)
            finally:
                if p.poll() is None:
                    p.kill()
                    p.wait()
        text = log.read_text("utf8", errors="replace")
        require(p.returncode == 0 and (target is None or target.is_file()), ("Lean failed", name, p.returncode, text[-1600:]))
        require(not re.search(r"sorryAx|declaration uses .sorry.", text), ("unexpected sorry", name, log))
        print("PASS", name, round(time.monotonic() - t, 2), "peak_GiB", round(peak / (1 << 30), 2), flush=True)
        return text

    for name in seq:
        rel = Path(*name.split("."))
        run(name, PROJECT / rel.with_suffix(".lean"), dest / rel.with_suffix(".olean"))
    require(len(list(dest.rglob("*.olean"))) == 181, "expected 181 new oleans")
    text = run("P3IntegratedAudit", PROJECT / "P3IntegratedAudit.lean")
    pairs = re.findall(r"^'([\w.]+)' depends on axioms: \[([^]]*)\]$", text, re.M)
    require(len(pairs) == 34 and {n for n, _ in pairs} == set(meta["axioms_audit"]), "unexpected audit entries")
    for name, axioms in pairs:
        require({a.strip() for a in axioms.split(",")} == STOCK, (name, axioms))

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=["verify", "paper", "lean"])
    p.add_argument("--out", type=Path)
    p.add_argument("--deps", type=Path)
    p.add_argument("--lean", default="lean")
    args = p.parse_args()
    inputs = verify()
    print("MANIFEST PASS", len(inputs), "files", flush=True)
    if args.mode == "verify":
        return
    require(args.out is not None, "--out is required")
    args.out = args.out.resolve()
    require(not args.out.is_relative_to(HERE), "--out must be outside the bundle")
    args.out.mkdir(exist_ok=False)
    if args.mode == "paper":
        paper(args.out)
    else:
        require(args.deps is not None, "--deps is required for Lean replay")
        lean(args, json.loads((HERE / "LEAN_SNAPSHOT.json").read_text("utf8")))
    require(verify() == inputs, "inputs changed")
    if args.mode == "lean":
        print("== CYL8N REVIEW LEAN PASS: 181 new project oleans, 34 audited declarations, pinned external caches reused", flush=True)

if __name__ == "__main__":
    main()
