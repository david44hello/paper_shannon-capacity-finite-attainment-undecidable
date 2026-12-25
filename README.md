# No Algorithm Can Tell Whether Shannon Capacity Is Ever Reached, Even When Its Value Is Known

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/PHPHF.QOMZN  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25601804  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25326767

## Abstract

Given a connected finite graph and its exact Shannon capacity, promised to be an integer, it is undecidable whether a finite strong power attains that capacity. This holds even with a fitting matrix over the fixed field of order 41 whose rank certifies the capacity, and with a prescribed exponential bound on the relative deficit at every length. We encode a finite permutation test in an ordinary confusability graph. At equality, two counting inequalities force exact agreement of local records. Individual occurrences can still be matched in many ways. We use words with one or two marked positions to recover products of matrices of orthogonal projections. They yield a finite-dimensional strategy for a tailored nonlocal game. Finally we use complementary graphs to make the relative deficit exponentially small while preserving every length attaining the rank bound.

## Lean 4 Verification

All 9 of 9 compared statements are proved unconditionally from Lean's three standard axioms alone, with no cited hypotheses, no unproved proof steps, and no external computer checks; checked with `lake comparator` using `nanoda 0.4.32`.

Theorem numbers as in version 2 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000023&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_shannon-capacity-finite-attainment-undecidable/

## Contents

- `paper/shannon_capacity_finite_attainment_undecidable_v2.pdf`: the paper (v2, 10 pages).
- `paper/shannon_capacity_finite_attainment_undecidable_v2.tex`: its LaTeX source.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `THIRD_PARTY.md` and `NOTICE`: third-party Apache-2.0 provenance and Lean v4.35.0 adaptation notices.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 13:27:30 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981438** (`2026-12-24 13:53:07 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
