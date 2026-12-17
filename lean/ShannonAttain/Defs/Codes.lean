-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum.Prime

/-!
# Codes, Shannon capacity and fitting matrices (Section 1)

* `Confusable G x y`: `x = y` or `x, y` adjacent.
* `IsCode G n S`: each two distinct words of `S ⊆ V^n` have a nonconfusable pair of letters at some
  position.
* `alpha G n`: the maximum size of a code of length `n`, that is `α(G^{⊠ n})`.
* `theta G = sup_{n ≥ 1} α(G^{⊠ n})^{1/n}` and `attainSet G = {n ≥ 1 : α(G^{⊠ n}) = Θ(G)^n}`.
* `IsFitting G M`: ones on the diagonal and zeros on nonconfusable pairs.
* `FitRankLE F G r`: `G` has a fitting matrix over `F` of rank at most `r`.
-/

@[expose] public section

namespace ShannonAttain

variable {V : Type*}

/-- Two vertices of `G` are *confusable* if they are equal or adjacent (Section 1). -/
def Confusable (G : SimpleGraph V) (x y : V) : Prop := x = y ∨ G.Adj x y

/-- A *code of length `n`* in `G`: a set of words in `V(G)^n` such that each two distinct words
have a nonconfusable pair of letters somewhere (Section 1). -/
def IsCode (G : SimpleGraph V) (n : ℕ) (S : Set (Fin n → V)) : Prop :=
  ∀ X ∈ S, ∀ Y ∈ S, X ≠ Y → ∃ i, ¬ Confusable G (X i) (Y i)

open Classical in
/-- `alpha G n` is the maximum size of a code of length `n` in `G`, the independence number
`α(G^{⊠ n})` of the strong power (Section 1). -/
noncomputable def alpha [Fintype V] (G : SimpleGraph V) (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n → V))).filter
    (fun S : Finset (Fin n → V) => IsCode G n (S : Set (Fin n → V)))).sup Finset.card

/-- The Shannon capacity `Θ(G) = sup_{n ≥ 1} α(G^{⊠ n})^{1/n}` (Section 1); the index `k`
stands for the length `n = k + 1`. -/
noncomputable def theta [Fintype V] (G : SimpleGraph V) : ℝ :=
  ⨆ k : ℕ, (alpha G (k + 1) : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 1))

/-- The set `L(G) = {n ≥ 1 : α(G^{⊠ n}) = Θ(G)^n}` of attaining lengths (Section 1). -/
def attainSet [Fintype V] (G : SimpleGraph V) : Set ℕ :=
  {n | 1 ≤ n ∧ (alpha G n : ℝ) = theta G ^ n}

/-- A *fitting matrix* of `G`: rows and columns indexed by vertices, ones on the diagonal and
zeros on nonconfusable pairs (Section 1). -/
def IsFitting {F : Type*} [Zero F] [One F] (G : SimpleGraph V) (M : Matrix V V F) : Prop :=
  (∀ x, M x x = 1) ∧ ∀ x y, ¬ Confusable G x y → M x y = 0

/-- `G` has a fitting matrix over the field `F` of rank at most `r`. -/
def FitRankLE (F : Type*) [Field F] [Fintype V] (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ M : Matrix V V F, IsFitting G M ∧ M.rank ≤ r

instance fact_prime_41 : Fact (Nat.Prime 41) := ⟨by norm_num⟩
instance fact_prime_83 : Fact (Nat.Prime 83) := ⟨by norm_num⟩

end ShannonAttain
