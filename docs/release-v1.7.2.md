# v1.7.2: Lean build recipe for Paper V, replay commands in Paper VII

This release answers two editorial requests about reproducibility. It adds no mathematical claims, certificate inputs, checkers or Lean theorems.

- **Paper V (companion ZIP only):** the [Lean guide](https://github.com/konoha-ily2/packing-optimality-certificates/blob/v1.7.2/paper/evidence/p5-editorial-v1.7.2.zip) (`lean/README.md` in the ZIP) now gives a build command with a tested memory setting, the platforms it was run on, and the memory measured on Linux. The former guide relied on the driver's default limit of 3,500 MB, which was tested only on Windows; an independent Linux replay exhausted a limit of 6,000 MB. The packet README and the two hash lists changed accordingly. The manuscript (PDF, TeX and Markdown), the Lean sources, the driver `replay_lean.py`, the lock file and the pyramid replay archive are byte-identical to v1.7.1.
- **Paper VII:** the two replay commands on page 3 are now set as verbatim code. In the v1.7.1 PDF the double hyphen of `--manifest-only` was printed as a dash, so the copied command failed. The TeX, the PDF, the companion README and its hash list changed; the equality evidence archive is byte-identical.

Papers I–IV and VI are unchanged. Start with the [paper index](https://github.com/konoha-ily2/packing-optimality-certificates/blob/v1.7.2/paper/README.md) and the [SHA-256 manifest](https://github.com/konoha-ily2/packing-optimality-certificates/blob/v1.7.2/paper/SHA256SUMS-v1.7.2.txt). The original submission tags and the earlier releases are preserved.
