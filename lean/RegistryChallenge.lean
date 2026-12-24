-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Computability.Halting
public import Mathlib.Computability.Reduce

/-!
# Core public definitions for the paper

All definitions appearing in the compared statements (Theorem 1, Lemma 2, Lemma 3, Proposition 4,
Sections 4–5 converse, Lemma 5, and effective Proposition 6) live in this single pure-Mathlib
module.
-/

@[expose] public section

namespace ShannonAttain

open Matrix

/-! ## Section 1: Codes, Shannon capacity, and fitting matrices -/

variable {V W : Type*}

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
instance fact_prime_53 : Fact (Nat.Prime 53) := ⟨by norm_num⟩
instance fact_prime_71 : Fact (Nat.Prime 71) := ⟨by norm_num⟩
instance fact_prime_83 : Fact (Nat.Prime 83) := ⟨by norm_num⟩

/-! ## Concrete `Primcodable` encodings of finite graphs and matrices (Theorem 1) -/

/-- A concrete finite simple graph on `Fin nV`, given by a list of edges interpreted
symmetrically and irreflexively. -/
structure GraphData where
  nV : ℕ
  edges : List (ℕ × ℕ)
deriving DecidableEq

/-- Equivalence encoding `GraphData` as `ℕ × List (ℕ × ℕ)` for `Primcodable`. -/
def GraphData.equivProd : GraphData ≃ ℕ × List (ℕ × ℕ) where
  toFun g := (g.nV, g.edges)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable GraphData := Primcodable.ofEquiv _ GraphData.equivProd

/-- The finite simple graph on `Fin g.nV` represented by `g`. -/
def GraphData.toGraph (g : GraphData) : SimpleGraph (Fin g.nV) where
  Adj x y := x ≠ y ∧ ((x.val, y.val) ∈ g.edges ∨ (y.val, x.val) ∈ g.edges)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- Concrete finite matrix over `ZMod p` stored as a row-major `List (List ℕ)`. -/
abbrev MatData := List (List ℕ)

/-- Interpret `M : MatData` as an `n × n` matrix over `ZMod p` (missing entries default to `0`). -/
def MatData.toMatrix (p n : ℕ) (M : MatData) : Matrix (Fin n) (Fin n) (ZMod p) :=
  Matrix.of fun i j => (((M.getD i.val []).getD j.val 0) : ZMod p)

/-- Halting on the empty input (`0`) for Mathlib's `Nat.Partrec.Code` model of computation. -/
def HaltsOnEmpty (c : Nat.Partrec.Code) : Prop := (c.eval 0).Dom

/-- The promise of Theorem 1 for parameter `C ≥ 2`: a connected finite graph `G`, an integer
`Q ≥ 5`, and an `𝔽_41`-fitting matrix `M` of rank `Q` certifying `Θ(G) = Q` and
`0 ≤ 1 - α(G^{⊠ n}) / Q^n ≤ C^{-n}` for all `n ≥ 1`. -/
def PromiseInstance (C : ℕ) (x : GraphData × ℕ × MatData) : Prop :=
  let G := x.1.toGraph
  let Q := x.2.1
  let M := x.2.2.toMatrix 41 x.1.nV
  G.Connected ∧ 5 ≤ Q ∧ IsFitting G M ∧ M.rank = Q ∧ theta G = (Q : ℝ) ∧
    ∀ n, 1 ≤ n →
      0 ≤ 1 - (alpha G n : ℝ) / (Q : ℝ) ^ n ∧
      1 - (alpha G n : ℝ) / (Q : ℝ) ^ n ≤ ((C : ℝ) ^ n)⁻¹

/-! ## Section 2: Finite permutation tests and unitary models (Lemma 2) -/

/-- A word in generators indexed by `ℕ`, where `(g, false)` is `g` and `(g, true)` is `g⁻¹`. -/
abbrev Word := List (ℕ × Bool)

/-- Auxiliary stack pass for computable free reduction of words. -/
def freeReduceAux : Word → Word → Word
  | [], acc => acc.reverse
  | (g, b) :: ws, (g', b') :: acc =>
      if g = g' ∧ b = !b' then freeReduceAux ws acc
      else freeReduceAux ws ((g, b) :: (g', b') :: acc)
  | x :: ws, [] => freeReduceAux ws [x]

/-- Free reduction of a word in generators and their inverses. -/
def freeReduce (w : Word) : Word := freeReduceAux w []

/-- A word is freely reduced if it contains no adjacent inverse pair `(g, b), (g, !b)`. -/
def IsReducedWord : Word → Prop
  | [] => True
  | [_] => True
  | (g, b) :: (g', b') :: ws => ¬ (g = g' ∧ b = !b') ∧ IsReducedWord ((g', b') :: ws)

/-- A finite permutation test (Section 2): `nGen` generators, a finite list of freely reduced
tested words `testedWords`, and a Boolean predicate on the list of return bits encoded in CNF
(`clauses`: each clause is a disjunction of `(wordIndex, expectedBit)` literals). -/
structure PermTestData where
  nGen : ℕ
  testedWords : List Word
  clauses : List (List (ℕ × Bool))
deriving DecidableEq

/-- Equivalence encoding `PermTestData` for `Primcodable`. -/
def PermTestData.equivProd : PermTestData ≃ ℕ × List Word × List (List (ℕ × Bool)) where
  toFun t := (t.nGen, t.testedWords, t.clauses)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable PermTestData := Primcodable.ofEquiv _ PermTestData.equivProd

/-- Every tested word of `t` is freely reduced and uses only generator indices `< t.nGen`. -/
def PermTestData.Valid (t : PermTestData) : Prop :=
  ∀ w ∈ t.testedWords, IsReducedWord w ∧ ∀ l ∈ w, l.1 < t.nGen

/-- Evaluate the CNF Boolean predicate `t.clauses` on a list of return bits. -/
def PermTestData.eval (t : PermTestData) (bits : List Bool) : Bool :=
  t.clauses.all (fun c => c.any (fun lit => bits.getD lit.1 false == lit.2))

/-- Right permutation action of a word `w` on `Fin N`, following the letters in written order
(Section 2). -/
def actWord {N nGen : ℕ} (act : Fin nGen → Equiv.Perm (Fin N)) (i : Fin N) : Word → Fin N
  | [] => i
  | (g, inv) :: ws =>
      let i' := if h : g < nGen then (if inv then (act ⟨g, h⟩)⁻¹ i else act ⟨g, h⟩ i) else i
      actWord act i' ws

/-- `t` has a perfect finite right permutation action on `N > 0` points (Section 2). -/
def PermTestData.HasPerfectAction (t : PermTestData) (N : ℕ) : Prop :=
  0 < N ∧ ∃ act : Fin t.nGen → Equiv.Perm (Fin N),
    ∀ i : Fin N,
      t.eval (t.testedWords.map (fun w => decide (actWord act i w = i))) = true

/-- Unitary operator product `U_w` extended from generators `U` by products and adjoints
satisfying `U_{uv} = U_u ∘ U_v` (Section 2). -/
noncomputable def unitaryWord {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {nGen : ℕ} (U : Fin nGen → (H ≃ₗᵢ[ℂ] H)) : Word → (H ≃ₗᵢ[ℂ] H)
  | [] => LinearIsometryEquiv.refl ℂ H
  | (g, inv) :: ws =>
      let step := if h : g < nGen then (if inv then (U ⟨g, h⟩).symm else U ⟨g, h⟩)
                  else LinearIsometryEquiv.refl ℂ H
      (unitaryWord U ws).trans step

open Classical in
/-- The unitary-model hypothesis of Lemma 2(2): on an orthonormal basis `z` of a nonzero
finite-dimensional complex Hilbert space `H`, for every basis vector `z k` and tested word `w`,
either `U_w (z k) = z k` or `U_w (z k) ⊥ z k`, and the resulting return bits pass `t`. -/
def PermTestData.PassesUnitaryModel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} [Fintype ι] (t : PermTestData)
    (z : OrthonormalBasis ι ℂ H) (U : Fin t.nGen → (H ≃ₗᵢ[ℂ] H)) : Prop :=
  ∀ k : ι,
    (∀ w ∈ t.testedWords,
      unitaryWord U w (z k) = z k ∨ inner ℂ (unitaryWord U w (z k)) (z k) = 0) ∧
    t.eval (t.testedWords.map (fun w => decide (unitaryWord U w (z k) = z k))) = true

/-- Existence of a finite-dimensional complex unitary model passing `t` (output of Sections 4–5,
input to Lemma 2(2)). -/
def PermTestData.HasUnitaryModel (t : PermTestData) : Prop :=
  ∃ (d : ℕ) (_ : 0 < d)
    (z : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    (U : Fin t.nGen → (EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d))),
    t.PassesUnitaryModel z U

/-! ## Section 3: Concrete `Lemma 3` switching matrices -/

/-- Concrete `Primcodable` encoding of the `Lemma 3` outgoing/incoming matrices on `Fin nZ × Fin R`:
four finite-field pairs over `𝔽_41, 𝔽_53, 𝔽_71, 𝔽_83` and a rational pair `(num, den)` cast to `ℝ`. -/
structure SwitchData where
  R : ℕ
  out41 : MatData
  inc41 : MatData
  out53 : MatData
  inc53 : MatData
  out71 : MatData
  inc71 : MatData
  out83 : MatData
  inc83 : MatData
  outQ : List (List (ℤ × ℕ))
  incQ : List (List (ℤ × ℕ))
deriving DecidableEq

/-- Equivalence encoding `SwitchData` for `Primcodable`. -/
def SwitchData.equivProd :
    SwitchData ≃
      ℕ × MatData × MatData × MatData × MatData × MatData × MatData × MatData × MatData ×
        List (List (ℤ × ℕ)) × List (List (ℤ × ℕ)) where
  toFun d := (d.R, d.out41, d.inc41, d.out53, d.inc53, d.out71, d.inc71,
              d.out83, d.inc83, d.outQ, d.incQ)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1,
               p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.1,
               p.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable SwitchData := Primcodable.ofEquiv _ SwitchData.equivProd

/-- Interpret a `MatData` as a matrix on `Fin nZ × Fin R` over `ZMod p`. -/
def MatData.toPairMatrix (p nZ R : ℕ) (M : MatData) :
    Matrix (Fin nZ × Fin R) (Fin nZ × Fin R) (ZMod p) :=
  Matrix.of fun x y =>
    let ix := x.1.val * R + x.2.val
    let iy := y.1.val * R + y.2.val
    (((M.getD ix []).getD iy 0) : ZMod p)

/-- Interpret a rational `List (List (ℤ × ℕ))` as a matrix on `Fin nZ × Fin R` over `ℚ`. -/
def toPairRatMatrix (nZ R : ℕ) (M : List (List (ℤ × ℕ))) :
    Matrix (Fin nZ × Fin R) (Fin nZ × Fin R) ℚ :=
  Matrix.of fun x y =>
    let ix := x.1.val * R + x.2.val
    let iy := y.1.val * R + y.2.val
    let q := (M.getD ix []).getD iy (0, 1)
    (q.1 : ℚ) / (q.2 : ℚ)

/-- Nonzero passage test for the outgoing matrix at field index `k : Fin 5` (`0=41, 1=53, 2=71,
3=83, 4=ℝ`). -/
def SwitchData.outPass (nZ : ℕ) (d : SwitchData) (k : Fin 5)
    (x y : Fin nZ × Fin d.R) : Prop :=
  match k with
  | ⟨0, _⟩ => d.out41.toPairMatrix 41 nZ d.R x y ≠ 0
  | ⟨1, _⟩ => d.out53.toPairMatrix 53 nZ d.R x y ≠ 0
  | ⟨2, _⟩ => d.out71.toPairMatrix 71 nZ d.R x y ≠ 0
  | ⟨3, _⟩ => d.out83.toPairMatrix 83 nZ d.R x y ≠ 0
  | ⟨4, _⟩ => toPairRatMatrix nZ d.R d.outQ x y ≠ 0

/-- Nonzero passage test for the incoming matrix at field index `k : Fin 5`. -/
def SwitchData.incPass (nZ : ℕ) (d : SwitchData) (k : Fin 5)
    (x y : Fin nZ × Fin d.R) : Prop :=
  match k with
  | ⟨0, _⟩ => d.inc41.toPairMatrix 41 nZ d.R x y ≠ 0
  | ⟨1, _⟩ => d.inc53.toPairMatrix 53 nZ d.R x y ≠ 0
  | ⟨2, _⟩ => d.inc71.toPairMatrix 71 nZ d.R x y ≠ 0
  | ⟨3, _⟩ => d.inc83.toPairMatrix 83 nZ d.R x y ≠ 0
  | ⟨4, _⟩ => toPairRatMatrix nZ d.R d.incQ x y ≠ 0

/-- All conclusions of Lemma 3 (plus rationality of the real matrices) for `d : SwitchData`
on `Fin nZ × Fin d.R`. -/
def SwitchData.Valid (nZ : ℕ) (d : SwitchData) : Prop :=
  let o41 := d.out41.toPairMatrix 41 nZ d.R
  let i41 := d.inc41.toPairMatrix 41 nZ d.R
  let o53 := d.out53.toPairMatrix 53 nZ d.R
  let i53 := d.inc53.toPairMatrix 53 nZ d.R
  let o71 := d.out71.toPairMatrix 71 nZ d.R
  let i71 := d.inc71.toPairMatrix 71 nZ d.R
  let o83 := d.out83.toPairMatrix 83 nZ d.R
  let i83 := d.inc83.toPairMatrix 83 nZ d.R
  let oR : Matrix (Fin nZ × Fin d.R) (Fin nZ × Fin d.R) ℝ :=
    (toPairRatMatrix nZ d.R d.outQ).map Rat.cast
  let iR : Matrix (Fin nZ × Fin d.R) (Fin nZ × Fin d.R) ℝ :=
    (toPairRatMatrix nZ d.R d.incQ).map Rat.cast
  0 < d.R ∧
    o41.IsSymm ∧ i41.IsSymm ∧ o53.IsSymm ∧ i53.IsSymm ∧
    o71.IsSymm ∧ i71.IsSymm ∧ o83.IsSymm ∧ i83.IsSymm ∧
    oR.IsSymm ∧ iR.IsSymm ∧
    (∀ x, o41 x x = 1 ∧ i41 x x = 1 ∧ o53 x x = 1 ∧ i53 x x = 1 ∧
          o71 x x = 1 ∧ i71 x x = 1 ∧ o83 x x = 1 ∧ i83 x x = 1 ∧
          oR x x = 1 ∧ iR x x = 1) ∧
    o41.rank * i41.rank ≤ d.R ∧
    o53.rank * i53.rank ≤ d.R ∧
    o71.rank * i71.rank ≤ d.R ∧
    o83.rank * i83.rank ≤ d.R ∧
    oR.rank * iR.rank ≤ d.R ∧
    oR.PosSemidef ∧ iR.PosSemidef ∧
    (∀ k₁ k₂ : Fin 5, k₁ ≠ k₂ → ∀ x y, d.outPass nZ k₁ x y → d.incPass nZ k₂ x y → x = y) ∧
    (∀ k : Fin 5, ∀ z r r', d.outPass nZ k (z, r) (z, r') → d.incPass nZ k (z, r) (z, r') →
      r = r')

/-! ## Section 6: Graph operations and complementary pair (preserved from v1) -/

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
  D : SimpleGraph (Fin (u * v))
  B : SimpleGraph (Fin (u * v))
  fitD41 : FitRankLE (ZMod 41) D u
  fitB41 : FitRankLE (ZMod 41) B v
  alphaB : alpha B 1 = v
  fitD83 : ∃ M : Matrix (Fin (u * v)) (Fin (u * v)) (ZMod 83), IsFitting D M ∧ M.rank < u
  diag : ∀ w w' : Fin (u * v), w ≠ w' → ¬ Confusable D w w' ∨ ¬ Confusable B w w'

/-! ## Section 7: Paley matrices (preserved from v1) -/

/-- The Paley matrix `H_{ij} = χ(i - j)` on `𝔽_t` (Section 7). -/
def paley (t : ℕ) [Fact t.Prime] : Matrix (ZMod t) (ZMod t) ℤ :=
  Matrix.of fun i j => quadraticChar (ZMod t) (i - j)

/-- `H - I` bordered by a first row and column all `+1` (Section 7); `none` is the border index. -/
def paleyBordered (t : ℕ) [Fact t.Prime] : Matrix (Option (ZMod t)) (Option (ZMod t)) ℤ :=
  Matrix.of fun a b => match a, b with
    | none, _ => 1
    | some _, none => 1
    | some i, some j => paley t i j - if i = j then 1 else 0

/-! ## Main Theorem Statements (Open Proofs for Verification) -/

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
           (f c).PassesUnitaryModel z U → HaltsOnEmpty c) := by
  sorry

/-- **Lemma 3** (Section 3 & Section 7): there is a computable map sending each `nZ ≥ 1` to
`d : SwitchData` with `d.Valid nZ` — i.e. `R ≥ 1` and outgoing/incoming symmetric matrices on
`Fin nZ × Fin R` over `𝔽_41, 𝔽_53, 𝔽_71, 𝔽_83` and `ℝ` (with rational entries cast to `ℝ`),
diagonal `1`, rank products ≤ `R`, real PSD, cross-field passage forcing `(z, r) = (z', r')`,
and same-field passage at `z = z'` forcing `r = r'`. -/
theorem lemma3_switch :
    ∃ f : ℕ → SwitchData, Computable f ∧
      ∀ nZ : ℕ, 0 < nZ → (f nZ).Valid nZ := by
  sorry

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
        ((∃ n, 1 ≤ n ∧ alpha gA.toGraph n = Q ^ n) → t.HasUnitaryModel) := by
  sorry

universe u v w

/-- **Lemma 5** (Section 6): if finite graphs `X, Y` have fitting matrices over one field `F` of
ranks at most `l` and strictly less than `l`, respectively, then every code of size `l^n` on
`X ∨ Y` uses only letters of `X`. -/
theorem lemma5_proper_stmt {F : Type u} [hF : Field F] {V : Type v} {W : Type w}
    [hFV : Fintype V] [hdecV : DecidableEq V] [hFW : Fintype W] [hdecW : DecidableEq W]
    (X : SimpleGraph V) (Y : SimpleGraph W) (l : ℕ)
    (hX : FitRankLE F X l) (hY : ∃ M : Matrix W W F, IsFitting Y M ∧ M.rank < l) (n : ℕ)
    (S : Finset (Fin n → V ⊕ W)) (hS : IsCode (joinGraph X Y) n (S : Set (Fin n → V ⊕ W)))
    (hcard : S.card = l ^ n) : ∀ w ∈ S, ∀ i, ∃ x, w i = Sum.inl x := by
  sorry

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
        (∀ n, 1 ≤ n → (alpha gG.toGraph n = Q' ^ n ↔ alpha gA.toGraph n = Q ^ n)) := by
  sorry

/-- **Theorem 1** (Section 1): for every integer `C ≥ 2` there is a computable map from programs
`c : Nat.Partrec.Code` to connected finite graphs `G`, integers `Q ≥ 5`, and `𝔽_41`-fitting
matrices of rank `Q` such that `Θ(G) = Q`, `L(G) ≠ ∅ ↔ HaltsOnEmpty c`, and
`0 ≤ 1 - α(G^{⊠ n}) / Q^n ≤ C^{-n}` for every `n ≥ 1`. -/
theorem theorem1_main (C : ℕ) (hC : 2 ≤ C) :
    ∃ f : Nat.Partrec.Code → GraphData × ℕ × MatData, Computable f ∧
      ∀ c : Nat.Partrec.Code,
        PromiseInstance C (f c) ∧
        ((attainSet (f c).1.toGraph).Nonempty ↔ HaltsOnEmpty c) := by
  sorry

/-- **Theorem 1, "In particular" (undecidability)** (Section 1): for every integer `C ≥ 2`, no
computable predicate agrees with `L(G) ≠ ∅` on the promise instances of Theorem 1. -/
theorem theorem1_undecidable (C : ℕ) (hC : 2 ≤ C) (P : GraphData × ℕ × MatData → Prop)
    (hP : ∀ x, PromiseInstance C x → (P x ↔ (attainSet x.1.toGraph).Nonempty)) :
    ¬ ComputablePred P := by
  sorry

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
          (L k ↔ (attainSet (r k).1.toGraph).Nonempty)) := by
  sorry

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
        ∃ n ∈ attainSet x.1.toGraph, n ≤ B (Encodable.encode x)) := by
  sorry

end ShannonAttain
