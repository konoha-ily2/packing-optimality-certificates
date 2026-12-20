# v1.7.0

This release collects Papers V–VII in the [paper index](../paper/README.md) with their existing publicly released evidence packets. It adds no new proofs to the repository's Lean project. The new ZIPs are stored unchanged and have separate reproduction instructions; the previous Papers I–IV, checkers, certificate records, and committed Paper III manifest are unchanged.

## Added preprints

All three are dated 20 December 2026 and have not been human peer-reviewed. The ZIP files include the exact PDFs. For a fixed citation, use the respective preprint tag.

- **Paper V:** [Eliminating translations in finite convex packing](../paper/p5.pdf). Selected Lean results; paper arguments and exact finite checks for the square pyramid and channel. [Companion ZIP](../paper/evidence/p5-submission-evidence.zip) · [Fixed preprint tag](https://github.com/konoha-ily2/packing-optimality-certificates/releases/tag/p5-preprint-2026-12-20).
- **Paper VI:** [From Inballs to Convex Pieces: Initial Growth and Plateaus in Finite Packing](../paper/p6.pdf). Selected Lean results; the post-plateau and five-dodecahedron supplements use separate paper arguments and finite checks. [Companion ZIP](../paper/evidence/p6-submission-evidence.zip) · [Fixed preprint tag](https://github.com/konoha-ily2/packing-optimality-certificates/releases/tag/p6-preprint-2026-12-20).
- **Paper VII:** [Stability and the set of optimal packings](../paper/p7.pdf). Paper proofs of equality classification and stability with a finite-cover replay; no Lean theorem is claimed for these results. [Companion ZIP](../paper/evidence/p7-submission-evidence.zip) · [Fixed preprint tag](https://github.com/konoha-ily2/packing-optimality-certificates/releases/tag/p7-preprint-2026-12-20).

In Paper VII, the three-cube comparator assumes a common fixed orientation and is not a free-rotation result. The finite-cover checks do not replace the stated paper arguments.

## Reproduction note

The v1.6.0 tag archive omitted `p3/PUBLICATION_NOTE.md` from its manifest. This tag includes the already committed manifest correction, so `python p3/replay.py verify` works directly from the new source archive. No Paper III PDF or Lean source was changed.

The Paper V and VI bundles contain selected Lean sources and pinned dependencies; their README files say exactly which statements they cover. A source-manifest check or a finite-certificate replay is not a fresh full Lean rebuild or human peer review.

## Checksums

These SHA-256 values match those recorded on the fixed preprint releases.

| Paper | PDF | Companion ZIP |
|---|---|---|
| 5 | `d90a09bdc421accc5b65c680abfe823c4511a9254668a4a61997efc6a80c8e30` | `e6b5a20e1ab113dbb59ed8c77e8d6ae85e27b18b2704305ed95b6b86d78c1f0e` |
| 6 | `0b0ceff5cfdf460a9e1884eb713c343a3b983d2ffe41f37b494218c7a5a9f076` | `7b1539cd4e755b85fa21a154f973f4b33e52f86a6465311c1659002ea02f29cb` |
| 7 | `d9d0c99942688295e0f30488df19bf3ed3956fadc99653e915a6d547c0933d64` | `c8ea417d5d1c23cdb1aea519126fc634ec5d5b47cfa697c494f1624195de4b1e` |

No version-specific DOI is asserted for this release. The repository concept DOI is unchanged.
