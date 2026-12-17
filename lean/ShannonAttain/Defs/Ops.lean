-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Defs.Codes
public import Mathlib.Algebra.Field.ZMod

/-!
# Graph operations of Section 6, and the complementary pair

* `sumGraph X Y`: the disjoint union `X ⊔ Y` on `V ⊕ W`.
* `joinGraph X Y`: the complete join `X ∨ Y` on `V ⊕ W` (every cross pair adjacent).
* `copies j X`: `j` disjoint copies `jX` of `X`, on `Fin j × V`.
* `addUniversal X`: `X` with one added vertex (`none`) adjacent to all old vertices.
* `ComplementaryPair u v`: the two graphs `𝖣, 𝖡` of Section 6 ("Complementary graphs") on a common
  set of `u * v` vertices, with the three properties listed there.
-/

@[expose] public section

namespace ShannonAttain

variable {V W : Type*}

/-- The disjoint union `X ⊔ Y` (Section 6). -/
def sumGraph (X : SimpleGraph V) (Y : SimpleGraph W) : SimpleGraph (V ⊕ W) where
  Adj a b := match a, b with
    | Sum.inl x, Sum.inl x' => X.Adj x x'
    | Sum.inr y, Sum.inr y' => Y.Adj y y'
    | _, _ => False
  symm := by
    constructor
    intro a b h
    cases a <;> cases b
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm
  loopless := ⟨fun a h => by
    cases a
    · exact X.loopless.irrefl _ h
    · exact Y.loopless.irrefl _ h⟩

/-- The complete join `X ∨ Y`, with every possible cross edge (Section 6). -/
def joinGraph (X : SimpleGraph V) (Y : SimpleGraph W) : SimpleGraph (V ⊕ W) where
  Adj a b := match a, b with
    | Sum.inl x, Sum.inl x' => X.Adj x x'
    | Sum.inr y, Sum.inr y' => Y.Adj y y'
    | _, _ => True
  symm := by
    constructor
    intro a b h
    cases a <;> cases b
    · exact h.symm
    · trivial
    · trivial
    · exact h.symm
  loopless := ⟨fun a h => by
    cases a
    · exact X.loopless.irrefl _ h
    · exact Y.loopless.irrefl _ h⟩

/-- `j` disjoint copies `jX` of `X` (Section 6). -/
def copies (j : ℕ) (X : SimpleGraph V) : SimpleGraph (Fin j × V) where
  Adj a b := a.1 = b.1 ∧ X.Adj a.2 b.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => X.loopless.irrefl _ h.2⟩

/-- `X` with one added universal vertex `none` (last paragraph of the proof of Proposition 6). -/
def addUniversal (X : SimpleGraph V) : SimpleGraph (Option V) where
  Adj a b := match a, b with
    | some x, some y => X.Adj x y
    | none, some _ => True
    | some _, none => True
    | none, none => False
  symm := by
    constructor
    intro a b h
    cases a <;> cases b
    · exact h
    · trivial
    · trivial
    · exact h.symm
  loopless := ⟨fun a h => by
    cases a
    · exact h
    · exact X.loopless.irrefl _ h⟩

/-- The two fixed graphs `𝖣, 𝖡` of Section 6 ("Complementary graphs") on the same set of `u v`
vertices, with properties 1–3 there. -/
structure ComplementaryPair (u v : ℕ) where
  /-- The graph `𝖣`. -/
  D : SimpleGraph (Fin (u * v))
  /-- The graph `𝖡`. -/
  B : SimpleGraph (Fin (u * v))
  /-- Property 1: over `𝔽_41`, `𝖣` has fitting rank at most `u`. -/
  fitD41 : FitRankLE (ZMod 41) D u
  /-- Property 1: over `𝔽_41`, `𝖡` has fitting rank at most `v`. -/
  fitB41 : FitRankLE (ZMod 41) B v
  /-- Property 1: `α(𝖡) = v`. -/
  alphaB : alpha B 1 = v
  /-- Property 2: over `𝔽_83`, `𝖣` has a fitting matrix of rank strictly less than `u`. -/
  fitD83 : ∃ M : Matrix (Fin (u * v)) (Fin (u * v)) (ZMod 83), IsFitting D M ∧ M.rank < u
  /-- Property 3: the diagonal pairs `(w, w)` form a code on `𝖣 ⊠ 𝖡`: two distinct diagonal
  pairs are nonconfusable in `𝖣` or in `𝖡`. -/
  diag : ∀ w w' : Fin (u * v), w ≠ w' → ¬ Confusable D w w' ∨ ¬ Confusable B w w'

end ShannonAttain
