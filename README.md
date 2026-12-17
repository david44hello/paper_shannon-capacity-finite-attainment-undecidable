# No Algorithm Can Tell Whether Shannon Capacity Is Ever Reached, Even When Its Value Is Known

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *No Algorithm Can Tell Whether Shannon Capacity Is Ever Reached, Even When Its Value Is Known*.

## Summary

Given a connected finite graph and its exact Shannon capacity, promised to be an integer, we prove that it is undecidable whether a finite strong power attains that capacity — even with a fitting matrix over the fixed field of order `41` whose rank certifies the capacity, and with a prescribed exponential bound `C⁻ⁿ` on the relative deficit `1 − α(G^⊠n)/Q^n` at every length `n ≥ 1`. Encoding a finite permutation test in an ordinary confusability graph, two counting inequalities at equality force exact agreement of local records while words with one or two marked positions recover products of orthogonal-projection matrices yielding a finite-dimensional strategy for a tailored nonlocal game; complementary graphs then shrink the relative deficit exponentially while preserving every attaining length.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/shannon_capacity_finite_attainment_undecidable_v1.pdf` | Frozen `v1` manuscript PDF (10 pages) |
| `paper/shannon_capacity_finite_attainment_undecidable.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`33` distinct mapped declarations across `27` `.lean` files, `0` custom axioms, net `0` unproved cited inputs) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`33` distinct mapped declarations across `34` mapped rows, `0` custom axioms, net `0` unproved cited inputs; Lemma 2, Lemma 3 as stated, Proposition 4, Sections 3–5 code-level arguments, and computability of the reduction remain in paper):** We verify in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`), checked with `lake comparator` using `nanoda 0.4.32`, elementary steps of the proofs from Lean's three standard axioms alone: the rank bound for codes; Lemma 5; Proposition 6 at each input, with `Θ(G) = Q′`; the pointwise conclusion of Theorem 1 given a nonempty graph with fitting ranks at most `Q` over both fields of orders `41` and `83` and with attainment of `Q` equivalent to halting; the existence of the complementary graphs `D` and `B` of Section 6; the two-prime tests in the proof of Lemma 3; and the elementary and numerical steps of Sections 4 and 7. Lemma 2 (derived from the tailored-game theorem of Bowen, Chapman, and Vidick), Lemma 3 as stated, Proposition 4, the arguments of Sections 3–5, and the computability of the map in Theorem 1 remain outside the formalization. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
