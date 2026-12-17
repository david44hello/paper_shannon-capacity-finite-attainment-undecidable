-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# The Paley matrices of Section 7 ("One odd prime and the reals")

* `paley t`: `H_{ij} = χ(i - j)` on `𝔽_t`, with `χ` the quadratic character extended by zero.
* `paleyBordered t`: `H - I` bordered by a first row and a first column all `+1`; the border index
  is `none`.
-/

@[expose] public section

namespace ShannonAttain

/-- The Paley matrix `H_{ij} = χ(i - j)` on `𝔽_t` (Section 7). -/
def paley (t : ℕ) [Fact t.Prime] : Matrix (ZMod t) (ZMod t) ℤ :=
  Matrix.of fun i j => quadraticChar (ZMod t) (i - j)

/-- `H - I` bordered by a first row and column all `+1` (Section 7); `none` is the border index. -/
def paleyBordered (t : ℕ) [Fact t.Prime] : Matrix (Option (ZMod t)) (Option (ZMod t)) ℤ :=
  Matrix.of fun a b => match a, b with
    | none, _ => 1
    | some _, none => 1
    | some i, some j => paley t i j - if i = j then 1 else 0

end ShannonAttain
