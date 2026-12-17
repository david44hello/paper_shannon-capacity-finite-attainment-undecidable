-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Defs.Codes
public import ShannonAttain.Defs.Ops
public import ShannonAttain.Defs.Paley
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Computability.Halting
public import Mathlib.InformationTheory.Hamming
public import ShannonAttain.Proofs.FromPair
public import ShannonAttain.Proofs.Elementary
public import ShannonAttain.Proofs.Amplify
public import ShannonAttain.Proofs.Capacity
public import ShannonAttain.Proofs.Fitting
public import ShannonAttain.Proofs.Sec7Numerics
public import ShannonAttain.Proofs.PaleyProofs
public import ShannonAttain.Proofs.URank
public import ShannonAttain.Proofs.TwoPrimes
public import ShannonAttain.Proofs.Complementary

/-!
# Statements: one theorem per formalized claim of the paper

Numbering follows the paper's shared counter: Theorem 1 (main), Lemma 2 (test), Lemma 3 (switch),
Proposition 4 (lower), Lemma 5 (proper join), Proposition 6 (amplify). Each docstring names the
section of the paper. Rows ending in `_of_pair` take the complementary pair of Section 6 as an
explicit hypothesis `ComplementaryPair u v`.
-/

@[expose] public section

namespace ShannonAttain

open Finset Matrix

/-! ## Section 1: the rank bound -/

/-- Section 1: the `n`-fold tensor power of a fitting matrix is the identity on any code of
length `n`, so a code has at most `rank^n` words. -/
theorem sec1_code_card_le_rank {F : Type*} [Field F] {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (M : Matrix V V F) (hM : IsFitting G M) (n : ℕ)
    (S : Finset (Fin n → V)) (hS : IsCode G n (S : Set (Fin n → V))) :
    S.card ≤ M.rank ^ n :=
  sec1_code_card_le_rank_proved G M hM n S hS

/-- Section 1: `α(G^{⊠ n}) ≤ rank^n` for a fitting matrix. -/
theorem sec1_alpha_le_rank_pow {F : Type*} [Field F] {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (M : Matrix V V F) (hM : IsFitting G M) (n : ℕ) :
    alpha G n ≤ M.rank ^ n :=
  sec1_alpha_le_rank_pow_proved G M hM n

/-- Section 1: the rank of a fitting matrix bounds `Θ(G)`. -/
theorem sec1_theta_le_rank {F : Type*} [Field F] {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (M : Matrix V V F) (hM : IsFitting G M) :
    theta G ≤ M.rank :=
  sec1_theta_le_rank_proved G M hM

/-! ## Section 3: the singleton case -/

/-- Sections 3 and 6: with no logical letter, the singleton graph `K_1` with bound `5` is used; it
has fitting rank at most `5` over both fields and `α(K_1^{⊠ n}) = 1 < 5^n` for `n ≥ 1`. -/
theorem thm1_singleton_case :
    FitRankLE (ZMod 41) (⊥ : SimpleGraph Unit) 5 ∧ FitRankLE (ZMod 83) (⊥ : SimpleGraph Unit) 5 ∧
    ∀ n, 1 ≤ n → alpha (⊥ : SimpleGraph Unit) n = 1 ∧ 1 < 5 ^ n :=
  thm1_singleton_case_proved

/-! ## Section 4: elementary steps -/

/-- Section 4: from `∑ f(X)^{-1} ≤ |𝒞|` and `∑ f(X) ≤ |𝒞|` with `f > 0`, every `f(X) = 1`
(since `t + t^{-1} ≥ 2` with equality only at `t = 1`). -/
theorem sec4_weights_force_one {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i)
    (h1 : ∑ i, (f i)⁻¹ ≤ Fintype.card ι) (h2 : ∑ i, f i ≤ Fintype.card ι) :
    ∀ i, f i = 1 :=
  sec4_weights_force_one_proved f hf h1 h2

/-- Section 4: unique factorization: a product of integer powers of distinct primes equal to `1`
has all exponents `0`. -/
theorem sec4_exponents_zero {ι : Type*} [Fintype ι] (p : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (d : ι → ℤ) (h : ∏ i, ((p i : ℚ) ^ d i) = 1) :
    ∀ i, d i = 0 :=
  sec4_exponents_zero_proved p hp hinj d h

/-- Section 4: counts `m_{τ,𝐚} ≤ ℓ` whose sum over all settings is (number of settings) `· ℓ` are
all equal to `ℓ`. -/
theorem sec4_counts_full {ι : Type*} [Fintype ι] (m : ι → ℕ) (ell : ℕ) (hle : ∀ a, m a ≤ ell)
    (hsum : ∑ a, m a = Fintype.card ι * ell) : ∀ a, m a = ell :=
  sec4_counts_full_proved m ell hle hsum

/-! ## Section 6: unions, joins, Lemma 5 and Proposition 6 -/

/-- Section 6: if `X, Y` have fitting matrices of ranks at most `u, v` over one field, their
disjoint union has one of rank at most `u + v`. -/
theorem sec6_sum_fitRank {F : Type*} [Field F] {V W : Type*} [Fintype V] [Fintype W]
    (X : SimpleGraph V) (Y : SimpleGraph W) (u v : ℕ) (hX : FitRankLE F X u)
    (hY : FitRankLE F Y v) : FitRankLE F (sumGraph X Y) (u + v) :=
  sec6_sum_fitRank_proved X Y u v hX hY

/-- Section 6: under the same hypotheses the complete join has a fitting matrix of rank at most
`max u v`. -/
theorem sec6_join_fitRank {F : Type*} [Field F] {V W : Type*} [Fintype V] [Fintype W]
    (X : SimpleGraph V) (Y : SimpleGraph W) (u v : ℕ) (hX : FitRankLE F X u)
    (hY : FitRankLE F Y v) : FitRankLE F (joinGraph X Y) (max u v) :=
  sec6_join_fitRank_proved X Y u v hX hY

/-- Lemma 5: if `X, Y` have fitting matrices over one field of ranks at most `l` and strictly less
than `l`, every code of size `l^n` on `X ∨ Y` uses only letters of `X`. -/
theorem lemma5_proper {F : Type*} [Field F] {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (X : SimpleGraph V) (Y : SimpleGraph W) (l : ℕ)
    (hX : FitRankLE F X l) (hY : ∃ M : Matrix W W F, IsFitting Y M ∧ M.rank < l) (n : ℕ)
    (S : Finset (Fin n → V ⊕ W)) (hS : IsCode (joinGraph X Y) n (S : Set (Fin n → V ⊕ W)))
    (hcard : S.card = l ^ n) : ∀ w ∈ S, ∀ i, ∃ x, w i = Sum.inl x :=
  lemma5_proper_proved X Y l hX hY n S hS hcard

/-- Proof of Proposition 6: the maximum code size on `jA` is `j^n α(A^{⊠ n})`, by splitting
according to all copy indices. -/
theorem sec6_copies_alpha {V : Type*} [Fintype V] [DecidableEq V] (A : SimpleGraph V)
    (j n : ℕ) : alpha (copies j A) n = j ^ n * alpha A n :=
  sec6_copies_alpha_proved A j n

/-- Proof of Proposition 6: adding one universal vertex to a nonempty graph preserves every code
optimum. -/
theorem sec6_addUniversal_alpha {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (n : ℕ) : alpha (addUniversal G) n = alpha G n :=
  sec6_addUniversal_alpha_proved G n

/-- Proof of Proposition 6: duplicating a fixed old letter's row and column fits the added
universal vertex and preserves the rank bound. -/
theorem sec6_addUniversal_fitRank {F : Type*} [Field F] {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (r : ℕ) (h : FitRankLE F G r) : FitRankLE F (addUniversal G) r :=
  sec6_addUniversal_fitRank_proved G r h

/-- Proof of Proposition 6: the pattern bounds sum to `(Q')^n`, with `Q' = Q (u + b v)`:
`∑_j C(n,j) b^{n-j} (uQ)^j (vQ)^{n-j} = (Q (u + b v))^n`. -/
theorem sec6_pattern_sum (n u v b Q : ℕ) :
    ∑ j ∈ range (n + 1), n.choose j * b ^ (n - j) * (u * Q) ^ j * (v * Q) ^ (n - j) =
      (Q * (u + b * v)) ^ n :=
  sec6_pattern_sum_proved n u v b Q

/-- Proof of Proposition 6: the binomial tail
`∑_{j > n/2} C(n,j) λ^j (1-λ)^{n-j} ≤ 2^n λ^{n/2} ≤ C^{-n}` when `λ ≤ 1/(4C^2)`. -/
theorem sec6_binomial_tail (n : ℕ) (lam C : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hC : 0 < C)
    (hlam : lam ≤ 1 / (4 * C ^ 2)) :
    (∑ j ∈ (range (n + 1)).filter (fun j => n < 2 * j),
        (n.choose j : ℝ) * lam ^ j * (1 - lam) ^ (n - j)) ≤ 2 ^ n * Real.sqrt lam ^ n ∧
      2 ^ n * Real.sqrt lam ^ n ≤ (C ^ n)⁻¹ :=
  sec6_binomial_tail_proved n lam C h0 h1 hC hlam

/-- Proof of Proposition 6, last line: the estimates
`(1 - C^{-n}) (Q')^n ≤ α(G^{⊠ n}) ≤ (Q')^n` for all `n ≥ 1` imply `Θ(G) = Q'`. -/
theorem sec6_theta_eq_of_bounds {V : Type*} [Fintype V] (G : SimpleGraph V) (Q' C : ℕ)
    (hC : 2 ≤ C)
    (hb : ∀ n, 1 ≤ n → (1 - ((C : ℝ) ^ n)⁻¹) * (Q' : ℝ) ^ n ≤ (alpha G n : ℝ) ∧
      alpha G n ≤ Q' ^ n) :
    theta G = Q' :=
  sec6_theta_eq_of_bounds_proved G Q' C hC hb

/-- Proposition 6, pointwise (the effectivity of the construction is not formalized), given the
complementary pair of Section 6 as an explicit hypothesis; with the bound `Q u ≤ Q'` used for
`Q' ≥ 5` at the end of Section 6. -/
theorem prop6_amplify_of_pair {u v : ℕ} (P : ComplementaryPair u v) (hv : 0 < v)
    {VA : Type} [Fintype VA] [DecidableEq VA] [Nonempty VA] (A : SimpleGraph VA) (Q : ℕ)
    (hQ : 1 ≤ Q) (h41 : FitRankLE (ZMod 41) A Q) (h83 : FitRankLE (ZMod 83) A Q) (C : ℕ)
    (hC : 2 ≤ C) :
    ∃ (k Q' : ℕ) (G : SimpleGraph (Fin k)) (M : Matrix (Fin k) (Fin k) (ZMod 41)),
      G.Connected ∧ IsFitting G M ∧ M.rank = Q' ∧ Q * u ≤ Q' ∧
      (∀ n, 1 ≤ n → (1 - ((C : ℝ) ^ n)⁻¹) * (Q' : ℝ) ^ n ≤ (alpha G n : ℝ) ∧
        alpha G n ≤ Q' ^ n) ∧
      (∀ n, 1 ≤ n → (alpha G n = Q' ^ n ↔ alpha A n = Q ^ n)) :=
  prop6_amplify_of_pair_proved P hv A Q hQ h41 h83 C hC

/-- Theorem 1 at one input (pointwise), given the complementary pair of Section 6. For any graph
`A` with fitting ranks at most `Q` over `𝔽_41` and `𝔽_83` such that attainment of the rank bound
`Q` (some `n ≥ 1` with `α(A^{⊠ n}) = Q^n`) is equivalent to a proposition `Halts`, there are a
connected `G` and `Q' ≥ 5` with `Θ(G) = Q'`, a fitting matrix of rank `Q'` over `𝔽_41`,
`L(G) ≠ ∅ ↔ Halts`, and `0 ≤ 1 - α(G^{⊠ n})/(Q')^n ≤ C^{-n}`. The hypotheses `h41`, `h83`, `hA`
are what the paper's reduction (Lemma 2, Proposition 4, Sections 3–5) supplies for the graph `A`
built from a machine; that reduction, and the computability of the map, are not formalized. -/
theorem thm1_pointwise_of_pair {u v : ℕ} (P : ComplementaryPair u v) (hu : 5 ≤ u) (hv : 0 < v)
    (C : ℕ) (hC : 2 ≤ C) (Halts : Prop)
    {VA : Type} [Fintype VA] [DecidableEq VA] [Nonempty VA] (A : SimpleGraph VA) (Q : ℕ)
    (hQ : 1 ≤ Q) (h41 : FitRankLE (ZMod 41) A Q) (h83 : FitRankLE (ZMod 83) A Q)
    (hA : (∃ n, 1 ≤ n ∧ alpha A n = Q ^ n) ↔ Halts) :
    ∃ (k Q' : ℕ) (G : SimpleGraph (Fin k)) (M : Matrix (Fin k) (Fin k) (ZMod 41)),
      G.Connected ∧ 5 ≤ Q' ∧ IsFitting G M ∧ M.rank = Q' ∧ theta G = Q' ∧
      ((attainSet G).Nonempty ↔ Halts) ∧
      ∀ n, 1 ≤ n → 0 ≤ 1 - (alpha G n : ℝ) / (Q' : ℝ) ^ n ∧
        1 - (alpha G n : ℝ) / (Q' : ℝ) ^ n ≤ ((C : ℝ) ^ n)⁻¹ :=
  thm1_pointwise_of_pair_proved P hu hv C hC Halts A Q hQ h41 h83 hA

/-! ## Section 7: the complementary pair and the numerics -/

/-- Sections 6 and 7: complementary graphs `𝖣, 𝖡` with properties 1–3 of Section 6 exist, with
`u ≥ 5` and `v ≥ 1`. -/
theorem sec7_complementaryPair_exists :
    ∃ u v : ℕ, 5 ≤ u ∧ 0 < v ∧ Nonempty (ComplementaryPair u v) :=
  sec7_complementaryPair_exists_proved

/-- Proposition 6, pointwise (the effectivity of the construction is not formalized), with
`Q' ≥ 5`. -/
theorem prop6_amplify {VA : Type} [Fintype VA] [DecidableEq VA] [Nonempty VA]
    (A : SimpleGraph VA) (Q : ℕ) (hQ : 1 ≤ Q) (h41 : FitRankLE (ZMod 41) A Q)
    (h83 : FitRankLE (ZMod 83) A Q) (C : ℕ) (hC : 2 ≤ C) :
    ∃ (k Q' : ℕ) (G : SimpleGraph (Fin k)) (M : Matrix (Fin k) (Fin k) (ZMod 41)),
      G.Connected ∧ IsFitting G M ∧ M.rank = Q' ∧ 5 ≤ Q' ∧
      (∀ n, 1 ≤ n → (1 - ((C : ℝ) ^ n)⁻¹) * (Q' : ℝ) ^ n ≤ (alpha G n : ℝ) ∧
        alpha G n ≤ Q' ^ n) ∧
      (∀ n, 1 ≤ n → (alpha G n = Q' ^ n ↔ alpha A n = Q ^ n)) :=
  prop6_amplify_from_exists sec7_complementaryPair_exists A Q hQ h41 h83 C hC

/-- Theorem 1 at one input (pointwise), as `thm1_pointwise_of_pair` without the pair hypothesis.
The hypotheses `h41`, `h83`, `hA` (attainment of the rank bound `Q` equivalent to `Halts`) are what
the paper's reduction (Lemma 2, Proposition 4, Sections 3–5) supplies; that reduction, and the
computability of the map, are not formalized. -/
theorem thm1_pointwise (C : ℕ) (hC : 2 ≤ C) (Halts : Prop)
    {VA : Type} [Fintype VA] [DecidableEq VA] [Nonempty VA] (A : SimpleGraph VA) (Q : ℕ)
    (hQ : 1 ≤ Q) (h41 : FitRankLE (ZMod 41) A Q) (h83 : FitRankLE (ZMod 83) A Q)
    (hA : (∃ n, 1 ≤ n ∧ alpha A n = Q ^ n) ↔ Halts) :
    ∃ (k Q' : ℕ) (G : SimpleGraph (Fin k)) (M : Matrix (Fin k) (Fin k) (ZMod 41)),
      G.Connected ∧ 5 ≤ Q' ∧ IsFitting G M ∧ M.rank = Q' ∧ theta G = Q' ∧
      ((attainSet G).Nonempty ↔ Halts) ∧
      ∀ n, 1 ≤ n → 0 ≤ 1 - (alpha G n : ℝ) / (Q' : ℝ) ^ n ∧
        1 - (alpha G n : ℝ) / (Q' : ℝ) ^ n ≤ ((C : ℝ) ^ n)⁻¹ :=
  thm1_pointwise_from_exists sec7_complementaryPair_exists C hC Halts A Q hQ h41 h83 hA

/-- Sections 1 and 7: the fields `41, 53, 71, 83` are prime, and `t = 4p - 1` is respectively
`163, 211, 283, 331`, all primes congruent to `3` modulo `4`. -/
theorem sec7_primes :
    (∀ p ∈ ({41, 53, 71, 83} : Finset ℕ), p.Prime ∧ (4 * p - 1).Prime ∧ (4 * p - 1) % 4 = 3) ∧
      (4 * 41 - 1, 4 * 53 - 1, 4 * 71 - 1, 4 * 83 - 1) = (163, 211, 283, 331) :=
  sec7_primes_proved

/-- Section 1: the binary strings have length `83 · 41 = 3403` and the relative exclusion radius
`2/83 + 2/41` is below `4/41`. -/
theorem sec7_length_radius : 83 * 41 = 3403 ∧ (2 : ℚ) / 83 + 2 / 41 < 4 / 41 :=
  sec7_length_radius_proved

/-- Section 7: the Fermat form of the test `U`: for an odd prime `p` dividing `m`, over `𝔽_p`,
`1 - (∑_i (-1)^{x_i + y_i})^{p-1}` is `1` if `p` divides the Hamming distance and `0` otherwise. -/
theorem sec7_U_entry (p m : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hpm : p ∣ m) (x y : Fin m → Bool) :
    1 - (∑ i, (if x i = y i then (1 : ZMod p) else -1)) ^ (p - 1) =
      if p ∣ hammingDist x y then 1 else 0 :=
  sec7_U_entry_proved p m hp2 hpm x y

/-- Section 7 ("Two odd primes"): on the group of even binary vectors of length `m`, with `p` an
odd prime dividing `m`, the test `U` of divisibility of the Hamming distance by `p` has rank over
`𝔽_p` at most `|A_0|`, the number of even vectors of weight at most `p - 1` (expansion of
`(∑_i (-1)^{x_i + y_i})^{p-1}` into products of evenly many distinct coordinate signs). -/
theorem sec7_U_rank (p m : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hpm : p ∣ m) :
    (Matrix.of fun x y : {x : Fin m → ZMod 2 // Even (hammingNorm x)} =>
        if p ∣ hammingDist x.1 y.1 then (1 : ZMod p) else 0).rank ≤
      (univ.filter fun x : Fin m → ZMod 2 => Even (hammingNorm x) ∧ hammingNorm x ≤ p - 1).card :=
  sec7_U_rank_proved p m hp2 hpm

/-- Proof of Lemma 3, "Two odd primes": for distinct primes `p, q ≥ 41` there are alphabets of
sizes `A, B ≥ 1` and symmetric tests `P` over `𝔽_p` and `V` over `𝔽_q` on triples `(z, a, b)` with
`z` binary, with diagonal one and ranks at most `A` and `B`, such that (1) simultaneous passage
forces equality of `z, a, b`, (2) at fixed `z, b` passage of `P` forces `a` equal, and (3) at fixed
`z, a` passage of `V` forces `b` equal. -/
theorem lemma3_two_primes (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : 41 ≤ p) (hq : 41 ≤ q)
    (hpq : p ≠ q) :
    ∃ (A B : ℕ) (P : Matrix (Bool × Fin A × Fin B) (Bool × Fin A × Fin B) (ZMod p))
      (V : Matrix (Bool × Fin A × Fin B) (Bool × Fin A × Fin B) (ZMod q)),
      0 < A ∧ 0 < B ∧ P.IsSymm ∧ V.IsSymm ∧ (∀ x, P x x = 1) ∧ (∀ x, V x x = 1) ∧
      P.rank ≤ A ∧ V.rank ≤ B ∧
      (∀ x y, P x y ≠ 0 → V x y ≠ 0 → x = y) ∧
      (∀ z a a' b, P (z, a, b) (z, a', b) ≠ 0 → a = a') ∧
      (∀ z a b b', V (z, a, b) (z, a, b') ≠ 0 → b = b') :=
  lemma3_two_primes_proved p q hp hq hpq

/-- Section 7: the binomial tail `∑_{i ≤ m t} C(m,i) ≤ 2^{m H_2(t)}` for `0 < t ≤ 1/2`, with
`H_2` the binary entropy in bits. -/
theorem sec7_ball_entropy (m : ℕ) (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) :
    (∑ i ∈ (range (m + 1)).filter (fun i : ℕ => (i : ℝ) ≤ m * t), (m.choose i : ℝ)) ≤
      (2 : ℝ) ^ ((m : ℝ) * (Real.binEntropy t / Real.log 2)) :=
  sec7_ball_entropy_proved m t ht0 ht

/-- Section 7: the two entropy values `H_2(4/41)` and `H_2(1/41)` (in bits) are below `0.5` and
`0.2` respectively. -/
theorem sec7_entropy_values :
    Real.binEntropy (4 / 41) / Real.log 2 < 1 / 2 ∧
      Real.binEntropy (1 / 41) / Real.log 2 < 1 / 5 :=
  sec7_entropy_values_proved

/-- Section 7: the binomial estimate `∑_{i ≤ p} C(4p, i) ≤ 2^p (3/2)^{4p} = (81/8)^p` used to
bound `|A_0|` (the inequality `|A_0| ≤ ∑_{i ≤ p} C(4p, i)` itself is not formalized). -/
theorem sec7_A0_card_bound (p : ℕ) :
    (∑ i ∈ range (p + 1), ((4 * p).choose i : ℝ)) ≤ (81 / 8 : ℝ) ^ p :=
  sec7_A0_card_bound_proved p

/-- Section 7: `2 (81/8)^p (4p)^2 < 2^{4p-2}` for `p ≥ 41`. -/
theorem sec7_greedy_ineq (p : ℕ) (hp : 41 ≤ p) :
    2 * (81 / 8 : ℝ) ^ p * (4 * p : ℝ) ^ 2 < 2 ^ (4 * p - 2) :=
  sec7_greedy_ineq_proved p hp

/-- Section 7 (Paley): for a prime `t ≡ 3 (mod 4)`, `H^T = -H`, `H 𝟏 = 0` and
`H H^T = t I - 𝟏 𝟏^T`. -/
theorem sec7_paley (t : ℕ) [Fact t.Prime] (ht : t % 4 = 3) :
    (paley t)ᵀ = -paley t ∧ (paley t).mulVec (fun _ => 1) = 0 ∧
      paley t * (paley t)ᵀ = (t : ℤ) • (1 : Matrix (ZMod t) (ZMod t) ℤ) - Matrix.of (fun _ _ => 1) :=
  sec7_paley_proved t ht

/-- Section 7 (Paley): the bordered matrix has `±1` entries, first coordinate `+1` in every row,
orthogonal rows, and an even number of `-1` entries in every row. -/
theorem sec7_paley_bordered (t : ℕ) [Fact t.Prime] (ht : t % 4 = 3) :
    (∀ a b, paleyBordered t a b = 1 ∨ paleyBordered t a b = -1) ∧
      (∀ a, paleyBordered t a none = 1) ∧
      paleyBordered t * (paleyBordered t)ᵀ =
        ((t : ℤ) + 1) • (1 : Matrix (Option (ZMod t)) (Option (ZMod t)) ℤ) ∧
      ∀ a, Even (univ.filter (fun b => paleyBordered t a b = -1)).card :=
  sec7_paley_bordered_proved t ht

/-! ## Theorem 1, "In particular": the undecidability skeleton -/

/-- Theorem 1, "In particular": a computable map from programs to instances that turns halting
into a predicate `P` makes `P` undecidable (Mathlib's halting problem). -/
theorem thm1_undecidable_of_map {α : Type*} [Primcodable α] (P : α → Prop)
    (f : Nat.Partrec.Code → α) (hf : Computable f)
    (hP : ∀ c, P (f c) ↔ (c.eval 0).Dom) : ¬ ComputablePred P :=
  thm1_undecidable_of_map_proved P f hf hP

end ShannonAttain
