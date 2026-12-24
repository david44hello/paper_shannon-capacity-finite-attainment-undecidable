# Third-Party Lean Sources

To prove Lemma 2 and Theorem 1 unconditionally with zero external hypotheses, this package vendors the exact transitive Lean 4 modules of `MIPRE`, `MIPStarRE`, and `V9Upstream` (1,335 modules total) required by `MIPRE.Tailored.tailored_halting_reduction_of_answerReduction` and `MIPRE.Tailored.AnsRed.Typed.tailoredAnswerReduction`, which formalize the computable tailored halting reduction of Bowen, Chapman, and Vidick (arXiv:2501.00173, Theorem 2.31, in the computable form with nonhalting synchronous value `≤ 1/2` needed for Lemma 2).

All vendored files are licensed under the Apache License 2.0 and retain their original copyright and license headers.

## Upstream Provenance

- **`lean/MIPRE/`** (1,012 modules): from the Apache-2.0 `MIPRE` Lean 4 repository (commit `5926bdff5db6`), which itself vendors two CSLib modules (`MIPRE/Cslib/Foundations/Data/RelatesInSteps.lean` and `MIPRE/Cslib/Computability/Machines/Turing/MultiTape/Deterministic.lean`, Apache-2.0).
- **`lean/MIPStarRE/`** (322 modules) and **`lean/V9Upstream/`** (1 module): Apache-2.0 Lean 4.35.0 formalization libraries supporting `MIPRE` (`MIPStarRE` low-degree test modules and `V9Upstream.VerifiedImports`).

## Files Adapted for Lean v4.35.0 (Apache License 2.0, Section 4(b))

Seven files in `lean/MIPRE/` were adapted for Mathlib `v4.35.0` API compatibility and carry the prominent top-of-file notice `-- This file was changed from its original, see THIRD_PARTY.md.`:

1. `lean/MIPRE/Foundations/BlockOrder.lean`
2. `lean/MIPRE/Foundations/BipartiteModel.lean`
3. `lean/MIPRE/Foundations/Correlations.lean`
4. `lean/MIPRE/Foundations/CommutingModel.lean`
5. `lean/MIPRE/Background/LIDT/Presentation.lean`
6. `lean/MIPRE/Foundations/LowDegree/BinaryKummerComposition.lean`
7. `lean/MIPRE/TM/CookLevin/LayoutProg.lean`

All other vendored files are unmodified. All 42 audited declarations in this package depend strictly on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`.
