# Paper III: public proof and replay package (v1.6.0)
Start with paper/cyl8_integrated_1217_dot.pdf (19 pages; SHA256 adf162e517803a9839940fbf89718134b638f74956810c0e14717e52b8232c2c).
Published as a preprint and replay package under the repository [MIT licence](../LICENSE). The replay was run by the author, not by a third party.
The changes from the 18-page review candidate are attribution, scope, documentation,
and typesetting. The existing Lean source bytes and external dependency pins are unchanged.
The formal entry point is P3Cyl8NAllClosed15t.physical_regular_closed_minimum_and_capacity.
It covers every regular order m>=8 within W <= L/rho <= T for both motion classes and
the exact W/K table. The paper's general transfer statement keeps K<=1.74;
the formal transfer covers K<=1.763 with its stated assumptions.
It does not classify all minimizing orientations.

The author-side replay rebuilt 181 project modules using an empty project output
directory and reused only the pinned external dependency outputs. The integrated
audit checked 34 declarations with the standard three axioms and no sorryAx.
See evidence/full-author-replay-receipt.txt and evidence/full-author-audit.log.
Earlier staged replay evidence is retained for the same byte-for-byte Lean sources.

Run python replay.py verify. Then python replay.py paper --out PATH (outside the
snapshot) for paper replay; it needs pdflatex and pdftotext. For Lean:
python replay.py lean --deps PATH_TO_PINNED_LAKE_PACKAGES --out SEPARATE_NEW_PATH.
See evidence/verified-pins.json for dependency revisions. For a fixed citation, use the [v1.6.0 tag](https://github.com/konoha-ily2/packing-optimality-certificates/tree/v1.6.0).

Editorial follow-up: The abstract again notes that some arguments remain paper proofs, and the scope table now repeats the Lean transfer condition K <= 1.763. Citations, theorem ranges, and Lean bytes were preserved.
