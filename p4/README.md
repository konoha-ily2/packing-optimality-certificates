# Paper IV: public proof and replay package (v1.6.0)

Published as a preprint and replay package under the repository [MIT licence](../LICENSE).
This package contains the 14-page PDF and all of its TeX inputs, byte-pinned source for the
Lean replay, and the author's completed replay evidence. No project oleans,
external package caches, runtime executables, or unrelated repository files
are included. Preserve source bytes exactly (no line-ending conversion).

## Read or build the paper

Open `paper/p4/p4_manuscript_5ah_1217_dot.pdf`. For typesetting, switch to
`paper/p4` and run `pdflatex -interaction=nonstopmode -halt-on-error
p4_manuscript_5ah_1217_dot.tex` twice. TeX and ordinary LaTeX packages are
required. A locally generated PDF need not be byte-identical to the supplied
one because TeX records build metadata.

The 26-declaration source map,
`paper/p4/p4_formal_sources_5ah_1217_dot.tsv`, was checked against the exact
replay module order, public declaration manifest, and hashes of the actual
source snapshots. Its SHA-256 is
`2913a31cc7264c7b68f27fa10e384611e3b428733e68ef004c1bffa4ee5400e7`.

## Verify and replay

From this package directory:

    python verify_snapshot.py
    python paper/p4/replay_p4_1217_stage5ah_astra.py --check
    python paper/p4/replay_p4_1217_stage5ah_astra.py

The first command needs only Python. The latter two need Python 3.9+, Git,
Lean 4.36.0-rc2 (commit `b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`) and
**project-local** checkouts and caches of the exact external revisions pinned
in `lean/lake-manifest.json` (run the usual pinned Mathlib/Lake cache setup
from `lean/`, or provide those equivalent prepared checkouts/caches).
The archive **cannot run the Lean replay offline by itself**. The runner does
not fetch/install dependencies and rejects symlinks to cached package
directories outside the extracted root. It writes under a fresh `pp/logs/`
directory; `--check` checks bytes, toolchain, and external cache/commit
availability but is not a proof replay. The author-side test used this code
and these bytes in the original project tree with prebuilt dependency caches;
the external dependency setup was not repeated starting from this zip.

The integrated local replay rebuilt **57 project modules** (5 PackLean
prerequisites and 52 P4 modules) into an initially empty output directory,
followed by **one separate audit invocation** for **26 declarations**.
The audit output for every one of those 26 declarations lists exactly
`propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.
The final added declaration is `P4SimplexBalls.packing_at_threshold`.
Logs, the actual generated audit source, the manifest, and the success
receipt are in `evidence/replay/`. This was not a clean rebuild of Mathlib
or an independent third-party validation, and the axiom audit does not
certify all paper prose or prior-art statements.

Editorial follow-up: Appendix A now states its assumptions, the inequality, and its constants before its proof, and explains the final strict inequality. The main text links to the Appendix theorem. No claims or Lean bytes were changed.
