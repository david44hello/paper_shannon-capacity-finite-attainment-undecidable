-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Defs.Core
public import ShannonAttain.Paper.Statements
public import ShannonAttain.Proofs.Lemma2.Unconditional
public import ShannonAttain.Proofs.Lemma3.Assemble
public import ShannonAttain.Proofs.Prop4.Assemble
public import ShannonAttain.Proofs.Prop6Effective
public import ShannonAttain.Proofs.Theorem1Wire

/-!
# Full Statements for the Paper (All 6 Main Results + Sections 4–5 Converse)

Unconditional proofs (zero custom axioms, zero cited hypotheses, strictly
`[propext, Classical.choice, Quot.sound]`) of all 6 main results of the paper plus the
Sections 4–5 converse:
- **Theorem 1** (`theorem1_main`, `theorem1_undecidable`, `theorem1_re_complete`,
  `theorem1_no_computable_bound`)
- **Lemma 2** (`lemma2_test`)
- **Lemma 3** (`lemma3_switch`)
- **Proposition 4** & **Sections 4–5 Converse** (`prop4_and_converse`)
- **Lemma 5** (`lemma5_proper_stmt`)
- **Proposition 6** (`prop6_amplify_effective`)
-/

@[expose] public section

namespace ShannonAttain

open Matrix

/-- **Lemma 2** (Section 2): there is a computable map from programs `c : Nat.Partrec.Code` to
valid finite permutation tests `t = f c` such that:
1. if `c` halts on empty input (`HaltsOnEmpty c`), then `t` has a perfect right permutation action
   on some nonempty finite set `Fin N`;
2. conversely, if on any nonzero finite-dimensional complex Hilbert space `H` there exist an
   orthonormal basis `z` and unitary operators `U` for the generators such that for every basis
   vector `z k` and tested word `w`, either `U_w (z k) = z k` or `U_w (z k) ⊥ z k`, and the
   resulting return bits pass `t`, then `c` halts on empty input. -/
theorem lemma2_test :
    ∃ f : Nat.Partrec.Code → PermTestData, Computable f ∧
      ∀ c : Nat.Partrec.Code,
        (f c).Valid ∧
        (HaltsOnEmpty c → ∃ N, (f c).HasPerfectAction N) ∧
        (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
           [FiniteDimensional ℂ H] [Nontrivial H]
           {ι : Type} [Fintype ι] [DecidableEq ι]
           (z : OrthonormalBasis ι ℂ H) (U : Fin (f c).nGen → (H ≃ₗᵢ[ℂ] H)),
           (f c).PassesUnitaryModel z U → HaltsOnEmpty c) :=
  lemma2_perm_test_proved

/-- **Lemma 3** (Section 3 & Section 7): there is a computable map sending each `nZ ≥ 1` to
`d : SwitchData` with `d.Valid nZ` — i.e. `R ≥ 1` and outgoing/incoming symmetric matrices on
`Fin nZ × Fin R` over `𝔽_41, 𝔽_53, 𝔽_71, 𝔽_83` and `ℝ` (with rational entries cast to `ℝ`),
diagonal `1`, rank products ≤ `R`, real PSD, cross-field passage forcing `(z, r) = (z', r')`,
and same-field passage at `z = z'` forcing `r = r'`. -/
theorem lemma3_switch :
    ∃ f : ℕ → SwitchData, Computable f ∧
      ∀ nZ : ℕ, 0 < nZ → (f nZ).Valid nZ :=
  Lemma3.lemma3_switch_proved

/-- **Proposition 4** (Section 3) and **Sections 4–5 Converse**: there is a computable map from
finite permutation tests `t` to `(gA, Q, M41, M83)` such that for every valid `t`:
1. `gA` is nonempty (`0 < gA.nV`), `1 ≤ Q`, and `M41, M83` are fitting matrices of `gA.toGraph`
   over `𝔽_41` and `𝔽_83` of ranks at most `Q`;
2. (Proposition 4) every perfect finite action of `t` on `n` points yields `α(A^{⊠ n}) = Q^n`;
3. (Sections 4–5 converse) if `α(A^{⊠ n}) = Q^n` for some `n ≥ 1`, then `t` admits a
   finite-dimensional complex unitary model `t.HasUnitaryModel`. -/
theorem prop4_and_converse :
    ∃ f : PermTestData → GraphData × ℕ × MatData × MatData, Computable f ∧
      ∀ t : PermTestData, t.Valid →
        let r := f t
        let gA := r.1
        let Q := r.2.1
        let M41 := r.2.2.1
        let M83 := r.2.2.2
        0 < gA.nV ∧ 1 ≤ Q ∧
        IsFitting gA.toGraph (M41.toMatrix 41 gA.nV) ∧ (M41.toMatrix 41 gA.nV).rank ≤ Q ∧
        IsFitting gA.toGraph (M83.toMatrix 83 gA.nV) ∧ (M83.toMatrix 83 gA.nV).rank ≤ Q ∧
        (∀ n, t.HasPerfectAction n → alpha gA.toGraph n = Q ^ n) ∧
        ((∃ n, 1 ≤ n ∧ alpha gA.toGraph n = Q ^ n) → t.HasUnitaryModel) :=
  prop4_and_converse_proved

universe u v w

/-- **Lemma 5** (Section 6): if finite graphs `X, Y` have fitting matrices over one field `F` of
ranks at most `l` and strictly less than `l`, respectively, then every code of size `l^n` on
`X ∨ Y` uses only letters of `X`. -/
theorem lemma5_proper_stmt {F : Type u} [hF : Field F] {V : Type v} {W : Type w}
    [hFV : Fintype V] [hdecV : DecidableEq V] [hFW : Fintype W] [hdecW : DecidableEq W]
    (X : SimpleGraph V) (Y : SimpleGraph W) (l : ℕ)
    (hX : FitRankLE F X l) (hY : ∃ M : Matrix W W F, IsFitting Y M ∧ M.rank < l) (n : ℕ)
    (S : Finset (Fin n → V ⊕ W)) (hS : IsCode (joinGraph X Y) n (S : Set (Fin n → V ⊕ W)))
    (hcard : S.card = l ^ n) : ∀ w ∈ S, ∀ i, ∃ x, w i = Sum.inl x :=
  lemma5_proper X Y l hX hY n S hS hcard

/-- **Proposition 6** (Section 6, effective): there is a computable map taking `(C, gA, Q, M41,
M83)` (for any integer `C ≥ 2`, nonempty finite graph `gA`, `Q ≥ 1`, and fitting matrices `M41`
over `𝔽_41` and `M83` over `𝔽_83` of ranks at most `Q`) to `(gG, Q', M41')` such that `gG.toGraph`
is connected, `Q' ≥ 5`, `M41'` is an `𝔽_41`-fitting matrix of exact rank `Q'`, `Θ(G) = Q'`,
`(1 - C^{-n})(Q')^n ≤ α(G^{⊠ n}) ≤ (Q')^n` for all `n ≥ 1`, and
`α(G^{⊠ n}) = (Q')^n ↔ α(A^{⊠ n}) = Q^n` for all `n ≥ 1`. -/
theorem prop6_amplify_effective :
    ∃ f : ℕ × (GraphData × ℕ × MatData × MatData) → GraphData × ℕ × MatData, Computable f ∧
      ∀ (C : ℕ) (gA : GraphData) (Q : ℕ) (M41 M83 : MatData),
        2 ≤ C → 0 < gA.nV → 1 ≤ Q →
        IsFitting gA.toGraph (M41.toMatrix 41 gA.nV) → (M41.toMatrix 41 gA.nV).rank ≤ Q →
        IsFitting gA.toGraph (M83.toMatrix 83 gA.nV) → (M83.toMatrix 83 gA.nV).rank ≤ Q →
        let r := f (C, (gA, Q, M41, M83))
        let gG := r.1
        let Q' := r.2.1
        let M41' := r.2.2
        gG.toGraph.Connected ∧ 5 ≤ Q' ∧
        IsFitting gG.toGraph (M41'.toMatrix 41 gG.nV) ∧
        (M41'.toMatrix 41 gG.nV).rank = Q' ∧
        theta gG.toGraph = (Q' : ℝ) ∧
        (∀ n, 1 ≤ n →
          (1 - ((C : ℝ) ^ n)⁻¹) * (Q' : ℝ) ^ n ≤ (alpha gG.toGraph n : ℝ) ∧
          alpha gG.toGraph n ≤ Q' ^ n) ∧
        (∀ n, 1 ≤ n → (alpha gG.toGraph n = Q' ^ n ↔ alpha gA.toGraph n = Q ^ n)) :=
  prop6_amplify_effective_proved

/-- **Theorem 1** (Section 1): for every integer `C ≥ 2` there is a computable map from programs
`c : Nat.Partrec.Code` to connected finite graphs `G`, integers `Q ≥ 5`, and `𝔽_41`-fitting
matrices of rank `Q` such that `Θ(G) = Q`, `L(G) ≠ ∅ ↔ HaltsOnEmpty c`, and
`0 ≤ 1 - α(G^{⊠ n}) / Q^n ≤ C^{-n}` for every `n ≥ 1`. -/
theorem theorem1_main (C : ℕ) (hC : 2 ≤ C) :
    ∃ f : Nat.Partrec.Code → GraphData × ℕ × MatData, Computable f ∧
      ∀ c : Nat.Partrec.Code,
        PromiseInstance C (f c) ∧
        ((attainSet (f c).1.toGraph).Nonempty ↔ HaltsOnEmpty c) :=
  theorem1_main_of_parts lemma2_test prop4_and_converse prop6_amplify_effective C hC

/-- **Theorem 1, "In particular" (undecidability)** (Section 1): for every integer `C ≥ 2`, no
computable predicate agrees with `L(G) ≠ ∅` on the promise instances of Theorem 1. -/
theorem theorem1_undecidable (C : ℕ) (hC : 2 ≤ C) (P : GraphData × ℕ × MatData → Prop)
    (hP : ∀ x, PromiseInstance C x → (P x ↔ (attainSet x.1.toGraph).Nonempty)) :
    ¬ ComputablePred P :=
  theorem1_undecidable_of_main C hC (theorem1_main C hC) P hP

/-- **Theorem 1, "In particular" (promise RE-completeness)** (Section 1): for every integer
`C ≥ 2`:
1. (RE-membership) there is a recursively enumerable predicate `P` agreeing with `L(G) ≠ ∅` on
   every promise instance `PromiseInstance C x`;
2. (RE-hardness) every recursively enumerable predicate `L : ℕ → Prop` many-one reduces via a
   computable map landing in `PromiseInstance C` to `L(G) ≠ ∅`. -/
theorem theorem1_re_complete (C : ℕ) (hC : 2 ≤ C) :
    (∃ P : GraphData × ℕ × MatData → Prop, REPred P ∧
      ∀ x, PromiseInstance C x → (P x ↔ (attainSet x.1.toGraph).Nonempty)) ∧
    (∀ L : ℕ → Prop, REPred L →
      ∃ r : ℕ → GraphData × ℕ × MatData, Computable r ∧
        ∀ k : ℕ, PromiseInstance C (r k) ∧
          (L k ↔ (attainSet (r k).1.toGraph).Nonempty)) :=
  theorem1_re_complete_of_main C hC (theorem1_main C hC)

/-- **Theorem 1, "In particular" (no computable bound on the first attaining length)** (Section 1):
for every integer `C ≥ 2`, there is no computable upper bound `B : ℕ → ℕ` on the first attaining
length of attaining promise instances, neither in terms of `Q` alone nor in terms of the encoded
input `Encodable.encode x` (which is equivalent to existence of a computable bound in terms of
input length, since code length is computable from `Encodable.encode x` and conversely the finite
maximum over codes of bounded length is computable). -/
theorem theorem1_no_computable_bound (C : ℕ) (hC : 2 ≤ C) :
    (¬ ∃ B : ℕ → ℕ, Computable B ∧
      ∀ x, PromiseInstance C x → (attainSet x.1.toGraph).Nonempty →
        ∃ n ∈ attainSet x.1.toGraph, n ≤ B x.2.1) ∧
    (¬ ∃ B : ℕ → ℕ, Computable B ∧
      ∀ x, PromiseInstance C x → (attainSet x.1.toGraph).Nonempty →
        ∃ n ∈ attainSet x.1.toGraph, n ≤ B (Encodable.encode x)) :=
  theorem1_no_computable_bound_of_main C hC (theorem1_main C hC)

end ShannonAttain
