<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-25-000023](https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000023&version=1).**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 25, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_shannon-capacity-finite-attainment-undecidable/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: finite attainment of Shannon capacity is undecidable even when the capacity is given

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_shannon-capacity-finite-attainment-undecidable/


Theorem numbers as in version 2 of the paper.

Lean 4 source: https://github.com/david44hello/paper_shannon-capacity-finite-attainment-undecidable/tree/main/lean

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_shannon-capacity-finite-attainment-undecidable) ([doi:10.5281/zenodo.25326767](https://doi.org/10.5281/zenodo.25326767); version 2: [doi:10.5281/zenodo.25601804](https://doi.org/10.5281/zenodo.25601804)). All 9 of 9 compared statements are proved unconditionally from Lean's three standard axioms alone, with no cited hypotheses, no unproved proof steps, and no external computer checks; checked with `lake comparator` using `nanoda 0.4.32`.

## Scope and assumptions

This folder proves in Lean 4 (`v4.35.0`), with Mathlib, **all six main results of version 2 of the paper together with the three corollaries of Theorem 1 and the Sections 4–5 converse**, with **no cited hypotheses, no unproved proof steps, and no external computer checks**:

- **Theorem 1** (`ShannonAttain.theorem1_main`): for every integer `C ≥ 2`, there is a computable map from programs (`Nat.Partrec.Code`) to connected finite graphs `G`, integers `Q ≥ 5`, and `𝔽_41`-fitting matrices of rank `Q` giving a sharp upper bound on the Shannon capacity with `Θ(G) = Q`, exponential relative deficit `0 ≤ 1 - α(G^{⊠ n}) / Q^n ≤ C^{-n}` for every `n ≥ 1`, and `L(G) ≠ ∅` if and only if the program halts on empty input (`HaltsOnEmpty`).
- **Theorem 1, "In particular" — undecidability** (`ShannonAttain.theorem1_undecidable`): for every integer `C ≥ 2`, no computable predicate agrees with `L(G) ≠ ∅` on the promise instances of Theorem 1.
- **Theorem 1, "In particular" — promise r.e.-completeness** (`ShannonAttain.theorem1_re_complete`): for every integer `C ≥ 2`, `L(G) ≠ ∅` on the promise instances of Theorem 1 is both recursively enumerable and many-one r.e.-hard.
- **Theorem 1, "In particular" — no computable bound on the first attaining length** (`ShannonAttain.theorem1_no_computable_bound`): for every integer `C ≥ 2`, there is no computable upper bound on the least attaining length of attaining promise instances (with `L(G) ≠ ∅`), neither in terms of `Q` alone nor in terms of the encoded input.
- **Lemma 2** (`ShannonAttain.lemma2_test`): computable map from programs to valid finite permutation tests with perfect-action completeness and finite-dimensional complex unitary-model soundness. Derived unconditionally from the computable tailored halting reduction of Bowen, Chapman, and Vidick needed for Lemma 2 (nonhalting synchronous value `≤ 1/2`), proved in Lean in the vendored Apache-2.0 libraries `MIPRE`, `MIPStarRE`, and `V9Upstream` (see [THIRD_PARTY.md](../THIRD_PARTY.md)).
- **Lemma 3** (`ShannonAttain.lemma3_switch`): computable construction sending every `nZ ≥ 1` to outgoing and incoming symmetric switch matrices over `𝔽_41, 𝔽_53, 𝔽_71, 𝔽_83` and `ℝ` (with explicit rational entries) satisfying the diagonal, rank-product, real positive-semidefiniteness, and separation properties.
- **Proposition 4 and Sections 4–5 converse** (`ShannonAttain.prop4_and_converse`): computable map from valid permutation tests to nonempty finite graphs `A` with `𝔽_41` and `𝔽_83` fitting matrices of rank at most `Q ≥ 1`, yielding `α(A^{⊠ n}) = Q^n` from any `n`-point perfect action (Proposition 4) and recovering a finite-dimensional complex unitary model from any `n ≥ 1` with `α(A^{⊠ n}) = Q^n` (Sections 4–5).
- **Lemma 5** (`ShannonAttain.lemma5_proper_stmt`, also `ShannonAttain.lemma5_proper`): for finite graphs `X` and `Y` with fitting matrices over one common field `F` of ranks at most `l` and strictly less than `l`, respectively, every code of size `l^n` on `X ∨ Y` uses only letters of `X`.
- **Proposition 6** (`ShannonAttain.prop6_amplify_effective`, and pointwise `ShannonAttain.prop6_amplify`): computable amplification taking `(C, A, Q, M_41, M_83)` — for every integer `C ≥ 2`, finite nonempty graph `A`, `Q ≥ 1`, and `𝔽_41`- and `𝔽_83`-fitting matrices of ranks at most `Q` — to a connected finite graph `G`, integer `Q' ≥ 5`, and `𝔽_41`-fitting matrix of exact rank `Q'` giving a sharp upper bound on the Shannon capacity with `Θ(G) = Q'`, relative deficit at most `C^{-n}`, and `α(G^{⊠ n}) = (Q')^n ↔ α(A^{⊠ n}) = Q^n` for every `n ≥ 1` (preserving the positive lengths attaining the supplied rank bound `Q`).

Every theorem in the solution library is proved from Lean's three standard axioms alone, with no `sorry`, no custom `axiom`, and no `native_decide` (`RegistryChallenge.lean` contains the nine open comparison goals for `lake comparator`). Effectivity is formalized using Mathlib's `Computable` on the stated finite encodings; Turing machines are represented by Mathlib's `Nat.Partrec.Code`, and finite permutation test acceptance predicates by finite CNF formulas.

Full statement alignment, definitions, and proof differences: [WHAT_TO_READ.md](WHAT_TO_READ.md) and [CLAIM_MAP.tsv](CLAIM_MAP.tsv). All nine compared statements stand in the standalone pure-Mathlib file [RegistryChallenge.lean](RegistryChallenge.lean) and are matched by [RegistrySolution.lean](RegistrySolution.lean).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It verifies the hashes of the frozen statement files, scans the sources for forbidden constructs, fetches compiled Mathlib artifacts, builds the full library and `RegistrySolution`, and confirms that Lean's `#print axioms` output for every mapped declaration matches [AUDIT.md](AUDIT.md).
3. To check the nine compared theorems independently with `lake comparator`, run in this folder:

       lake comparator --config=comparator.json

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
