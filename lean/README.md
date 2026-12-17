# Lean proofs: codes, fitting matrices and the amplification step for finite attainment of Shannon capacity

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_shannon-capacity-finite-attainment-undecidable).

The paper's main theorem, that finite attainment of the Shannon capacity is undecidable even when the capacity is given, rests on a test derived from the tailored-game theorem of Bowen, Chapman and Vidick (Lemma 2), on the matrix Lemma 3, on Proposition 4 and on the code-level arguments of Sections 3 to 5; these are not formalized here, and the computability of the map is not stated in Lean. This folder proves in Lean 4, with Mathlib, the framework of codes, Shannon capacity and fitting matrices with the rank bound, Lemma 5 and Proposition 6 at each input, with the identity `Θ(G) = Q'`, the main theorem at a single input (for every graph whose attainment of its rank bound is equivalent to a given proposition), the existence of the complementary graphs of Section 6, the elementary steps of Section 4, the two-prime tests in the proof of Lemma 3, and the numerical and algebraic steps of Section 7. They are proved from Lean's three standard axioms, with no other axiom, no cited result and no computer check assumed.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 33 distinct declarations across 34 mapped rows (22 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
