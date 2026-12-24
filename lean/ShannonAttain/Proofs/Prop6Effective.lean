-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Defs.Core
public import ShannonAttain.Proofs.Amplify
public import ShannonAttain.Proofs.Complementary
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Effective Proposition 6 (Section 6)

Proves `prop6_amplify_effective_proved`: a computable amplification map
`ℕ × (GraphData × ℕ × MatData × MatData) → GraphData × ℕ × MatData`
constructing a connected graph `G`, integer `Q' ≥ 5`, and explicit `𝔽_41`-fitting matrix of exact
rank `Q'`, certifying `Θ(G) = Q'`, exponential deficit `≤ C^{-n}`, and exact preservation of
attaining lengths `α(G^{⊠ n}) = (Q')^n ↔ α(A^{⊠ n}) = Q^n`.
-/

@[expose] public section

namespace ShannonAttain
namespace Prop6Effective

open Matrix Amplification

/-! ## Primitive-recursive helpers -/

theorem primrec₂_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  have h : Primrec (fun p : ℕ × ℕ => (fun acc => p.1 * acc)^[p.2] 1) :=
    Primrec.nat_iterate Primrec.snd (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  refine h.to₂.of_eq fun a b => ?_
  induction b with
  | zero => simp
  | succ b ih => simp [Function.iterate_succ_apply', ih, pow_succ']

theorem primrec_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).all (p a) := by
  have h : Primrec fun a => (f a).foldl (fun acc b => acc && p a b) true :=
    Primrec.list_foldl hf (Primrec.const true)
      (Primrec.and.comp (Primrec.fst.comp Primrec.snd)
        (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂
  refine h.of_eq fun a => ?_
  have hgen : ∀ (l : List β) (init : Bool),
      l.foldl (fun acc b => acc && p a b) init = (init && l.all (p a)) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, List.all_cons, ih, Bool.and_assoc]
  simpa using hgen (f a) true

theorem primrec_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).any (p a) := by
  have h : Primrec fun a => (f a).foldl (fun acc b => acc || p a b) false :=
    Primrec.list_foldl hf (Primrec.const false)
      (Primrec.or.comp (Primrec.fst.comp Primrec.snd)
        (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂
  refine h.of_eq fun a => ?_
  have hgen : ∀ (l : List β) (init : Bool),
      l.foldl (fun acc b => acc || p a b) init = (init || l.any (p a)) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, List.any_cons, ih, Bool.or_assoc]
  simpa using hgen (f a) false

theorem primrec_list_filter₂ {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).filter (p a) := by
  have h : Primrec fun a =>
      (f a).flatMap fun b => if p a b = true then [b] else [] :=
    Primrec.list_flatMap hf
      (Primrec.ite (Primrec.eq.comp hp (Primrec.const true))
        (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
        (Primrec.const [])).to₂
  refine h.of_eq fun a => ?_
  induction f a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.filter_cons, ih]
    cases p a x <;> simp

theorem primrec_graphData_nV : Primrec GraphData.nV :=
  Primrec.fst.comp Primrec.of_equiv

theorem primrec_graphData_edges : Primrec GraphData.edges :=
  Primrec.snd.comp Primrec.of_equiv

theorem primrec_graphData_mk : Primrec₂ GraphData.mk :=
  (Primrec.of_equiv_symm (e := GraphData.equivProd)).to₂

/-! ## Concrete matrix & edge lookup and base-41 factorization search -/

/-- Entry `(i, j)` of a concrete `MatData` (default `0`). -/
def matGet (M : MatData) (i j : ℕ) : ℕ := (M.getD i []).getD j 0

theorem primrec_matGet {α : Type*} [Primcodable α]
    {fM : α → MatData} {fi fj : α → ℕ}
    (hM : Primrec fM) (hi : Primrec fi) (hj : Primrec fj) :
    Primrec fun a => matGet (fM a) (fi a) (fj a) :=
  (Primrec.list_getD 0).comp ((Primrec.list_getD []).comp hM hi) hj

/-- Adjacency predicate on `ℕ × ℕ` for an edge list (irreflexive, symmetric). -/
def adjEdges (edges : List (ℕ × ℕ)) (x y : ℕ) : Bool :=
  decide (x ≠ y) && edges.any fun e => decide (e = (x, y) ∨ e = (y, x))

theorem primrec_adjEdges {α : Type*} [Primcodable α]
    {fe : α → List (ℕ × ℕ)} {fx fy : α → ℕ}
    (he : Primrec fe) (hx : Primrec fx) (hy : Primrec fy) :
    Primrec fun a => adjEdges (fe a) (fx a) (fy a) := by
  unfold adjEdges
  refine Primrec.and.comp (Primrec.eq.not.decide.comp hx hy) ?_
  refine primrec_list_any he ?_
  have h1 : PrimrecPred fun p : α × (ℕ × ℕ) => p.2 = (fx p.1, fy p.1) :=
    Primrec.eq.comp Primrec.snd ((hx.comp Primrec.fst).pair (hy.comp Primrec.fst))
  have h2 : PrimrecPred fun p : α × (ℕ × ℕ) => p.2 = (fy p.1, fx p.1) :=
    Primrec.eq.comp Primrec.snd ((hy.comp Primrec.fst).pair (hx.comp Primrec.fst))
  exact (h1.or h2).decide.to₂

theorem adjEdges_iff_toGraph (g : GraphData) (x y : Fin g.nV) :
    adjEdges g.edges x.val y.val = true ↔ g.toGraph.Adj x y := by
  simp only [adjEdges, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, GraphData.toGraph]
  constructor
  · rintro ⟨hne, ⟨e, he, rfl | rfl⟩⟩
    · exact ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
    · exact ⟨fun h => hne (congrArg Fin.val h), Or.inr he⟩
  · rintro ⟨hne, h | h⟩
    · exact ⟨fun h' => hne (Fin.ext h'), ⟨(x.val, y.val), h, Or.inl rfl⟩⟩
    · exact ⟨fun h' => hne (Fin.ext h'), ⟨(y.val, x.val), h, Or.inr rfl⟩⟩

/-- Base-41 digit at position `pos` of `code`. -/
def digit41 (code pos : ℕ) : ℕ := (code / 41 ^ pos) % 41

theorem primrec_digit41 {α : Type*} [Primcodable α] {fc fp : α → ℕ}
    (hc : Primrec fc) (hp : Primrec fp) : Primrec fun a => digit41 (fc a) (fp a) :=
  Primrec.nat_mod.comp
    (Primrec.nat_div.comp hc (primrec₂_pow.comp (Primrec.const 41) hp))
    (Primrec.const 41)

/-- Left factor entry `L[i, q]` decoded from `code`. -/
def factorL (Q code i q : ℕ) : ℕ := digit41 code (i * Q + q)

/-- Right factor entry `R[j, q]` decoded from `code`. -/
def factorR (n Q code j q : ℕ) : ℕ := digit41 code (n * Q + j * Q + q)

/-- Inner product `∑ q < Q, L[i, q] * R[j, q]` decoded from `code`. -/
def dot41 (n Q code i j : ℕ) : ℕ :=
  (List.range Q).foldl (fun acc q => acc + factorL Q code i q * factorR n Q code j q) 0

theorem dot41_eq_sum (n Q code i j : ℕ) :
    dot41 n Q code i j = ∑ q ∈ Finset.range Q, factorL Q code i q * factorR n Q code j q := by
  unfold dot41
  have hgen : ∀ (k init : ℕ),
      (List.range k).foldl (fun acc q => acc + factorL Q code i q * factorR n Q code j q) init =
      init + ∑ q ∈ Finset.range k, factorL Q code i q * factorR n Q code j q := by
    intro k
    induction k with
    | zero => intro init; simp
    | succ k ih =>
      intro init
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Finset.sum_range_succ, Nat.add_assoc]
  simpa using hgen Q 0

theorem primrec_dot41 {α : Type*} [Primcodable α]
    {fn fQ fc fi fj : α → ℕ}
    (hn : Primrec fn) (hQ : Primrec fQ) (hc : Primrec fc) (hi : Primrec fi) (hj : Primrec fj) :
    Primrec fun a => dot41 (fn a) (fQ a) (fc a) (fi a) (fj a) := by
  unfold dot41 factorL factorR
  have hL : Primrec fun p : α × (ℕ × ℕ) =>
      digit41 (fc p.1) (fi p.1 * fQ p.1 + p.2.2) :=
    primrec_digit41 (hc.comp Primrec.fst)
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (hi.comp Primrec.fst) (hQ.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd))
  have hR : Primrec fun p : α × (ℕ × ℕ) =>
      digit41 (fc p.1) (fn p.1 * fQ p.1 + fj p.1 * fQ p.1 + p.2.2) :=
    primrec_digit41 (hc.comp Primrec.fst)
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (hn.comp Primrec.fst) (hQ.comp Primrec.fst))
          (Primrec.nat_mul.comp (hj.comp Primrec.fst) (hQ.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.snd))
  have hstep : Primrec₂ fun (a : α) (p : ℕ × ℕ) =>
      p.1 + digit41 (fc a) (fi a * fQ a + p.2) *
        digit41 (fc a) (fn a * fQ a + fj a * fQ a + p.2) :=
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.nat_mul.comp hL hR)).to₂
  exact Primrec.list_foldl (Primrec.list_range.comp hQ) (Primrec.const 0) hstep

/-- Check whether `code` encodes a rank-`Q` factorization of `M` over `ZMod 41`. -/
def isFactor41 (n Q : ℕ) (M : MatData) (code : ℕ) : Bool :=
  (List.range n).all fun i =>
    (List.range n).all fun j =>
      decide (dot41 n Q code i j % 41 = matGet M i j % 41)

theorem primrec_isFactor41 :
    Primrec fun p : (ℕ × ℕ × MatData) × ℕ => isFactor41 p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  unfold isFactor41
  let P := (ℕ × ℕ × MatData) × ℕ
  have hn : Primrec fun p : P => p.1.1 := Primrec.fst.comp Primrec.fst
  have hQ : Primrec fun p : P => p.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hM : Primrec fun p : P => p.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hc : Primrec fun p : P => p.2 := Primrec.snd
  have hinner : Primrec fun r : P × ℕ =>
      (List.range r.1.1.1).all fun j =>
        decide (dot41 r.1.1.1 r.1.1.2.1 r.1.2 r.2 j % 41 = matGet r.1.1.2.2 r.2 j % 41) := by
    refine primrec_list_all (Primrec.list_range.comp (hn.comp Primrec.fst)) ?_
    have hdot : Primrec fun q : (P × ℕ) × ℕ =>
        dot41 q.1.1.1.1 q.1.1.1.2.1 q.1.1.2 q.1.2 q.2 % 41 :=
      Primrec.nat_mod.comp
        (primrec_dot41
          (hn.comp (Primrec.fst.comp Primrec.fst))
          (hQ.comp (Primrec.fst.comp Primrec.fst))
          (hc.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.fst)
          Primrec.snd)
        (Primrec.const 41)
    have hget : Primrec fun q : (P × ℕ) × ℕ =>
        matGet q.1.1.1.2.2 q.1.2 q.2 % 41 :=
      Primrec.nat_mod.comp
        (primrec_matGet (hM.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.const 41)
    exact ((Primrec.eq (α := ℕ)).decide.comp hdot hget).to₂
  exact primrec_list_all (Primrec.list_range.comp hn) hinner.to₂

/-- Computable bounded search for a base-41 code of a rank-`Q` factorization of `M` over `ZMod 41`. -/
def findFactor41 (n Q : ℕ) (M : MatData) : ℕ :=
  Nat.findGreatest (fun code => isFactor41 n Q M code = true) (41 ^ (2 * n * Q))

theorem primrec_findFactor41 :
    Primrec fun p : ℕ × ℕ × MatData => findFactor41 p.1 p.2.1 p.2.2 := by
  unfold findFactor41
  have hbound : Primrec fun p : ℕ × ℕ × MatData => 41 ^ (2 * p.1 * p.2.1) :=
    primrec₂_pow.comp (Primrec.const 41)
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)
        (Primrec.fst.comp Primrec.snd))
  have hpred : PrimrecRel fun (p : ℕ × ℕ × MatData) (code : ℕ) =>
      isFactor41 p.1 p.2.1 p.2.2 code = true :=
    Primrec.eq.comp primrec_isFactor41 (Primrec.const true)
  exact Primrec.nat_findGreatest hbound hpred

/-! ## Base-41 encoding/decoding correctness -/

def encode41 (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => d 0 + 41 * encode41 (fun t => d (t + 1)) k

theorem encode41_lt (d : ℕ → ℕ) (K : ℕ) (hd : ∀ t < K, d t < 41) :
    encode41 d K < 41 ^ K := by
  induction K generalizing d with
  | zero => simp [encode41]
  | succ k ih =>
    have h0 : d 0 < 41 := hd 0 (Nat.zero_lt_succ k)
    have hrest : encode41 (fun t => d (t + 1)) k < 41 ^ k :=
      ih (fun t => d (t + 1)) (fun t ht => hd (t + 1) (Nat.succ_lt_succ ht))
    simp only [encode41, pow_succ']
    omega

theorem digit41_encode41 (d : ℕ → ℕ) (K : ℕ) (hd : ∀ t < K, d t < 41) :
    ∀ pos < K, digit41 (encode41 d K) pos = d pos := by
  induction K generalizing d with
  | zero => intro pos hpos; omega
  | succ k ih =>
    intro pos hpos
    have h0 : d 0 < 41 := hd 0 (Nat.zero_lt_succ k)
    cases pos with
    | zero =>
      simp only [digit41, encode41, pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ pos' =>
      simp only [digit41, encode41, pow_succ', ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_left _ _ (by omega : 0 < 41), Nat.div_eq_of_lt h0, zero_add]
      exact ih (fun t => d (t + 1)) (fun t ht => hd (t + 1) (Nat.succ_lt_succ ht))
        pos' (Nat.lt_of_succ_lt_succ hpos)

theorem findFactor41_spec (n Q : ℕ) (M : MatData)
    (hr : (M.toMatrix 41 n).rank ≤ Q) :
    ∀ i j : Fin n,
      (∑ q : Fin Q,
        (factorL Q (findFactor41 n Q M) i.val q.val : ZMod 41) *
        (factorR n Q (findFactor41 n Q M) j.val q.val : ZMod 41)) =
      M.toMatrix 41 n i j := by
  obtain ⟨L, R, hLR, _⟩ :=
    supported_factor (M.toMatrix 41 n) (Finset.univ : Finset (Fin Q)) (by simpa)
  have h2nQ : 2 * n * Q = n * Q + n * Q := by ring
  let d : ℕ → ℕ := fun t =>
    if h1 : t < n * Q then
      if hQ : 0 < Q then
        (L ⟨t / Q, (Nat.div_lt_iff_lt_mul hQ).2 h1⟩ ⟨t % Q, Nat.mod_lt t hQ⟩).val
      else 0
    else if h2 : t < 2 * n * Q then
      if hQ : 0 < Q then
        (R ⟨(t - n * Q) / Q, (Nat.div_lt_iff_lt_mul hQ).2 (by omega)⟩
          ⟨(t - n * Q) % Q, Nat.mod_lt _ hQ⟩).val
      else 0
    else 0
  have hd_lt : ∀ t < 2 * n * Q, d t < 41 := by
    intro t ht
    unfold d
    split_ifs <;> first | exact ZMod.val_lt _ | omega
  let code0 := encode41 d (2 * n * Q)
  have hcode0_le : code0 ≤ 41 ^ (2 * n * Q) := (encode41_lt d (2 * n * Q) hd_lt).le
  have hcode0_ok : isFactor41 n Q M code0 = true := by
    simp only [isFactor41, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro i hi j hj
    have hsumZ :
        (dot41 n Q code0 i j : ZMod 41) = (matGet M i j : ZMod 41) := by
      rw [dot41_eq_sum, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
      have hterm : ∀ q : Fin Q,
          ((factorL Q code0 i q.val * factorR n Q code0 j q.val : ℕ) : ZMod 41) =
          L ⟨i, hi⟩ q * R ⟨j, hj⟩ q := by
        intro q
        have hQ : 0 < Q := Nat.zero_lt_of_lt q.isLt
        have hp1 : i * Q + q.val < n * Q := by
          calc i * Q + q.val < i * Q + Q := Nat.add_lt_add_left q.isLt _
            _ = (i + 1) * Q := by ring
            _ ≤ n * Q := Nat.mul_le_mul_right Q hi
        have hp2 : n * Q + j * Q + q.val < 2 * n * Q := by
          have hjQ : j * Q + q.val < n * Q := by
            calc j * Q + q.val < j * Q + Q := Nat.add_lt_add_left q.isLt _
              _ = (j + 1) * Q := by ring
              _ ≤ n * Q := Nat.mul_le_mul_right Q hj
          omega
        have hLval : factorL Q code0 i q.val = (L ⟨i, hi⟩ q).val := by
          unfold factorL
          rw [digit41_encode41 d (2 * n * Q) hd_lt (i * Q + q.val) (by omega)]
          simp only [d, hp1, hQ, dite_true]
          have hd1 : (i * Q + q.val) / Q = i := by
            rw [Nat.mul_comm, Nat.mul_add_div hQ, Nat.div_eq_of_lt q.isLt, add_zero]
          have hm1 : (i * Q + q.val) % Q = q.val := by
            rw [Nat.mul_add_mod_of_lt q.isLt]
          congr 2 <;> exact Fin.ext (by assumption)
        have hRval : factorR n Q code0 j q.val = (R ⟨j, hj⟩ q).val := by
          unfold factorR
          rw [digit41_encode41 d (2 * n * Q) hd_lt (n * Q + j * Q + q.val) hp2]
          have hnot1 : ¬ (n * Q + j * Q + q.val < n * Q) := by omega
          simp only [d, hnot1, hp2, hQ, dite_false, dite_true]
          have hsub : n * Q + j * Q + q.val - n * Q = j * Q + q.val := by omega
          have hd2 : (n * Q + j * Q + q.val - n * Q) / Q = j := by
            rw [hsub, Nat.mul_comm, Nat.mul_add_div hQ, Nat.div_eq_of_lt q.isLt, add_zero]
          have hm2 : (n * Q + j * Q + q.val - n * Q) % Q = q.val := by
            rw [hsub, Nat.mul_add_mod_of_lt q.isLt]
          congr 2 <;> exact Fin.ext (by assumption)
        rw [Nat.cast_mul, hLval, hRval, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      simp_rw [hterm]
      exact hLR ⟨i, hi⟩ ⟨j, hj⟩
    have hval := congrArg ZMod.val hsumZ
    simpa [ZMod.val_natCast] using hval
  have hfound : isFactor41 n Q M (findFactor41 n Q M) = true :=
    Nat.findGreatest_spec (P := fun code => isFactor41 n Q M code = true) hcode0_le hcode0_ok
  intro i j
  simp only [isFactor41, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hfound
  have hij := hfound i.val i.isLt j.val j.isLt
  have hcast : ((dot41 n Q (findFactor41 n Q M) i.val j.val : ℕ) : ZMod 41) =
      (matGet M i.val j.val : ZMod 41) := by
    rw [ZMod.natCast_eq_natCast_iff']
    exact hij
  rw [dot41_eq_sum, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range] at hcast
  simpa [MatData.toMatrix, matGet] using hcast

/-! ## Concrete `GraphData` and `MatData` amplification construction -/

/-- Vertex counts for the concrete amplification graph. -/
abbrev bCount (u C : ℕ) : ℕ := (2 * C) ^ 2 * u
abbrev szLA (u nA : ℕ) : ℕ := u * nA
abbrev szLD (u v Q : ℕ) : ℕ := Q * (u * v)
abbrev szL (u v nA Q : ℕ) : ℕ := szLA u nA + szLD u v Q
abbrev szRA (v nA : ℕ) : ℕ := v * nA
abbrev szRB (u v Q : ℕ) : ℕ := Q * (u * v)
abbrev szRBlock (u v nA Q : ℕ) : ℕ := szRA v nA + szRB u v Q
abbrev szR (u v C nA Q : ℕ) : ℕ := bCount u C * szRBlock u v nA Q
abbrev szBase (u v C nA Q : ℕ) : ℕ := szL u v nA Q + szR u v C nA Q
abbrev szG (u v C nA Q : ℕ) : ℕ := 1 + szBase u v C nA Q

/-- Concrete adjacency test on `0 .. szBase - 1` matching `base P gA.toGraph Q b`. -/
def adjBaseNat (u v : ℕ) (edgesD edgesB : List (ℕ × ℕ)) (gA : GraphData) (Q : ℕ)
    (x' y' : ℕ) : Bool :=
  let nA := gA.nV
  let sLA := szLA u nA
  let sL := szL u v nA Q
  let sRA := szRA v nA
  let sRBlk := szRBlock u v nA Q
  if x' < sL && y' < sL then
    if x' < sLA && y' < sLA then
      decide (x' / nA = y' / nA) && adjEdges gA.edges (x' % nA) (y' % nA)
    else if sLA ≤ x' && sLA ≤ y' then
      decide ((x' - sLA) / (u * v) = (y' - sLA) / (u * v)) &&
        adjEdges edgesD ((x' - sLA) % (u * v)) ((y' - sLA) % (u * v))
    else true
  else if sL ≤ x' && sL ≤ y' then
    let xr := x' - sL
    let yr := y' - sL
    if xr / sRBlk == yr / sRBlk then
      let xb := xr % sRBlk
      let yb := yr % sRBlk
      if xb < sRA && yb < sRA then
        decide (xb / nA = yb / nA) && adjEdges gA.edges (xb % nA) (yb % nA)
      else if sRA ≤ xb && sRA ≤ yb then
        decide ((xb - sRA) / (u * v) = (yb - sRA) / (u * v)) &&
          adjEdges edgesB ((xb - sRA) % (u * v)) ((yb - sRA) % (u * v))
      else true
    else false
  else false

def adjGNat (u v : ℕ) (edgesD edgesB : List (ℕ × ℕ)) (gA : GraphData) (Q : ℕ)
    (x y : ℕ) : Bool :=
  if x == y then false
  else if x == 0 || y == 0 then true
  else adjBaseNat u v edgesD edgesB gA Q (x - 1) (y - 1)

/-- Concrete fitting matrix entry on `0 .. szBase - 1` (over `ℕ`, cast to `ZMod 41`). -/
def matEntryBaseNat (u v : ℕ) (MD MB LD RD LB RB : MatData)
    (nA Q : ℕ) (M41 : MatData) (code : ℕ) (x' y' : ℕ) : ℕ :=
  let sLA := szLA u nA
  let sL := szL u v nA Q
  let sRA := szRA v nA
  let sRBlk := szRBlock u v nA Q
  if x' < sL && y' < sL then
    if x' < sLA then
      if y' < sLA then
        if x' / nA = y' / nA then matGet M41 (x' % nA) (y' % nA) else 0
      else
        factorL Q code (x' % nA) ((y' - sLA) / (u * v)) *
          matGet RD ((y' - sLA) % (u * v)) (x' / nA)
    else
      if y' < sLA then
        matGet LD ((x' - sLA) % (u * v)) (y' / nA) *
          factorR nA Q code (y' % nA) ((x' - sLA) / (u * v))
      else
        if (x' - sLA) / (u * v) = (y' - sLA) / (u * v) then
          matGet MD ((x' - sLA) % (u * v)) ((y' - sLA) % (u * v))
        else 0
  else if sL ≤ x' && sL ≤ y' then
    let xr := x' - sL
    let yr := y' - sL
    if xr / sRBlk = yr / sRBlk then
      let xb := xr % sRBlk
      let yb := yr % sRBlk
      if xb < sRA then
        if yb < sRA then
          if xb / nA = yb / nA then matGet M41 (xb % nA) (yb % nA) else 0
        else
          factorL Q code (xb % nA) ((yb - sRA) / (u * v)) *
            matGet RB ((yb - sRA) % (u * v)) (xb / nA)
      else
        if yb < sRA then
          matGet LB ((xb - sRA) % (u * v)) (yb / nA) *
            factorR nA Q code (yb % nA) ((xb - sRA) / (u * v))
        else
          if (xb - sRA) / (u * v) = (yb - sRA) / (u * v) then
            matGet MB ((xb - sRA) % (u * v)) ((yb - sRA) % (u * v))
          else 0
    else 0
  else 0

def matEntryGNat (u v : ℕ) (MD MB LD RD LB RB : MatData)
    (nA Q : ℕ) (M41 : MatData) (code : ℕ) (x y : ℕ) : ℕ :=
  let x' := if x = 0 then 0 else x - 1
  let y' := if y = 0 then 0 else y - 1
  matEntryBaseNat u v MD MB LD RD LB RB nA Q M41 code x' y'

/-- The full concrete computable amplification function parameterized by fixed constant data
from a `ComplementaryPair u v`. -/
def amplifyFun (u v : ℕ) (edgesD edgesB : List (ℕ × ℕ)) (MD MB LD RD LB RB : MatData)
    (inp : ℕ × (GraphData × ℕ × MatData × MatData)) : GraphData × ℕ × MatData :=
  let C := inp.1
  let gA := inp.2.1
  let Q := inp.2.2.1
  let M41 := inp.2.2.2.1
  let nA := gA.nV
  let b := bCount u C
  let Q' := u * Q + b * v * Q
  let nG := szG u v C nA Q
  let edgesG : List (ℕ × ℕ) :=
    (List.range nG).flatMap fun x =>
      ((List.range nG).filter fun y => adjGNat u v edgesD edgesB gA Q x y).map fun y => (x, y)
  let code := findFactor41 nA Q M41
  let M41' : MatData :=
    (List.range nG).map fun x =>
      (List.range nG).map fun y =>
        matEntryGNat u v MD MB LD RD LB RB nA Q M41 code x y
  (⟨nG, edgesG⟩, Q', M41')

/-! ## Primrec proof for `amplifyFun` -/

theorem primrec_adjBaseNat (u v : ℕ) (edgesD edgesB : List (ℕ × ℕ)) :
    Primrec fun p : (GraphData × ℕ) × (ℕ × ℕ) =>
      adjBaseNat u v edgesD edgesB p.1.1 p.1.2 p.2.1 p.2.2 := by
  unfold adjBaseNat
  have hgA : Primrec fun p : (GraphData × ℕ) × (ℕ × ℕ) => p.1.1 := Primrec.fst.comp Primrec.fst
  have hnA : Primrec fun p : (GraphData × ℕ) × (ℕ × ℕ) => p.1.1.nV :=
    primrec_graphData_nV.comp hgA
  have hedgesA : Primrec fun p : (GraphData × ℕ) × (ℕ × ℕ) => p.1.1.edges :=
    primrec_graphData_edges.comp hgA
  have hQ : Primrec fun p : (GraphData × ℕ) × (ℕ × ℕ) => p.1.2 := Primrec.snd.comp Primrec.fst
  have hx : Primrec fun p : (GraphData × ℕ) × (ℕ × ℕ) => p.2.1 := Primrec.fst.comp Primrec.snd
  have hy : Primrec fun p : (GraphData × ℕ) × (ℕ × ℕ) => p.2.2 := Primrec.snd.comp Primrec.snd
  have hsLA : Primrec fun p : (GraphData × ℕ) × (ℕ × ℕ) => u * p.1.1.nV :=
    Primrec.nat_mul.comp (Primrec.const u) hnA
  have hsL : Primrec fun p : (GraphData × ℕ) × (ℕ × ℕ) => u * p.1.1.nV + p.1.2 * (u * v) :=
    Primrec.nat_add.comp hsLA (Primrec.nat_mul.comp hQ (Primrec.const (u * v)))
  have hsRA : Primrec fun p : (GraphData × ℕ) × (ℕ × ℕ) => v * p.1.1.nV :=
    Primrec.nat_mul.comp (Primrec.const v) hnA
  have hsRBlk : Primrec fun p : (GraphData × ℕ) × (ℕ × ℕ) => v * p.1.1.nV + p.1.2 * (u * v) :=
    Primrec.nat_add.comp hsRA (Primrec.nat_mul.comp hQ (Primrec.const (u * v)))
  have hxr : Primrec fun p : (GraphData × ℕ) × (ℕ × ℕ) =>
      p.2.1 - (u * p.1.1.nV + p.1.2 * (u * v)) :=
    Primrec.nat_sub.comp hx hsL
  have hyr : Primrec fun p : (GraphData × ℕ) × (ℕ × ℕ) =>
      p.2.2 - (u * p.1.1.nV + p.1.2 * (u * v)) :=
    Primrec.nat_sub.comp hy hsL
  have hxb : Primrec fun p : (GraphData × ℕ) × (ℕ × ℕ) =>
      (p.2.1 - (u * p.1.1.nV + p.1.2 * (u * v))) % (v * p.1.1.nV + p.1.2 * (u * v)) :=
    Primrec.nat_mod.comp hxr hsRBlk
  have hyb : Primrec fun p : (GraphData × ℕ) × (ℕ × ℕ) =>
      (p.2.2 - (u * p.1.1.nV + p.1.2 * (u * v))) % (v * p.1.1.nV + p.1.2 * (u * v)) :=
    Primrec.nat_mod.comp hyr hsRBlk
  have hL_AA : Primrec fun p : (GraphData × ℕ) × (ℕ × ℕ) =>
      decide (p.2.1 / p.1.1.nV = p.2.2 / p.1.1.nV) &&
        adjEdges p.1.1.edges (p.2.1 % p.1.1.nV) (p.2.2 % p.1.1.nV) :=
    Primrec.and.comp
      (Primrec.eq.decide.comp (Primrec.nat_div.comp hx hnA) (Primrec.nat_div.comp hy hnA))
      (primrec_adjEdges hedgesA (Primrec.nat_mod.comp hx hnA) (Primrec.nat_mod.comp hy hnA))
  have hL_DD : Primrec fun p : (GraphData × ℕ) × (ℕ × ℕ) =>
      decide ((p.2.1 - u * p.1.1.nV) / (u * v) = (p.2.2 - u * p.1.1.nV) / (u * v)) &&
        adjEdges edgesD ((p.2.1 - u * p.1.1.nV) % (u * v)) ((p.2.2 - u * p.1.1.nV) % (u * v)) :=
    Primrec.and.comp
      (Primrec.eq.decide.comp
        (Primrec.nat_div.comp (Primrec.nat_sub.comp hx hsLA) (Primrec.const (u * v)))
        (Primrec.nat_div.comp (Primrec.nat_sub.comp hy hsLA) (Primrec.const (u * v))))
      (primrec_adjEdges (Primrec.const edgesD)
        (Primrec.nat_mod.comp (Primrec.nat_sub.comp hx hsLA) (Primrec.const (u * v)))
        (Primrec.nat_mod.comp (Primrec.nat_sub.comp hy hsLA) (Primrec.const (u * v))))
  have hL_branch :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.and.comp (Primrec.nat_lt.decide.comp hx hsLA)
        (Primrec.nat_lt.decide.comp hy hsLA)) (Primrec.const true))
      hL_AA
      (Primrec.ite
        (Primrec.eq.comp (Primrec.and.comp (Primrec.nat_le.decide.comp hsLA hx)
          (Primrec.nat_le.decide.comp hsLA hy)) (Primrec.const true))
        hL_DD (Primrec.const true))
  have hR_AA : Primrec fun p : (GraphData × ℕ) × (ℕ × ℕ) =>
      decide (((p.2.1 - (u * p.1.1.nV + p.1.2 * (u * v))) % (v * p.1.1.nV + p.1.2 * (u * v))) /
          p.1.1.nV =
        ((p.2.2 - (u * p.1.1.nV + p.1.2 * (u * v))) % (v * p.1.1.nV + p.1.2 * (u * v))) /
          p.1.1.nV) &&
        adjEdges p.1.1.edges
          (((p.2.1 - (u * p.1.1.nV + p.1.2 * (u * v))) % (v * p.1.1.nV + p.1.2 * (u * v))) %
            p.1.1.nV)
          (((p.2.2 - (u * p.1.1.nV + p.1.2 * (u * v))) % (v * p.1.1.nV + p.1.2 * (u * v))) %
            p.1.1.nV) :=
    Primrec.and.comp
      (Primrec.eq.decide.comp (Primrec.nat_div.comp hxb hnA) (Primrec.nat_div.comp hyb hnA))
      (primrec_adjEdges hedgesA (Primrec.nat_mod.comp hxb hnA) (Primrec.nat_mod.comp hyb hnA))
  have hR_BB : Primrec fun p : (GraphData × ℕ) × (ℕ × ℕ) =>
      decide ((((p.2.1 - (u * p.1.1.nV + p.1.2 * (u * v))) %
          (v * p.1.1.nV + p.1.2 * (u * v))) - v * p.1.1.nV) / (u * v) =
        (((p.2.2 - (u * p.1.1.nV + p.1.2 * (u * v))) %
          (v * p.1.1.nV + p.1.2 * (u * v))) - v * p.1.1.nV) / (u * v)) &&
        adjEdges edgesB
          ((((p.2.1 - (u * p.1.1.nV + p.1.2 * (u * v))) %
            (v * p.1.1.nV + p.1.2 * (u * v))) - v * p.1.1.nV) % (u * v))
          ((((p.2.2 - (u * p.1.1.nV + p.1.2 * (u * v))) %
            (v * p.1.1.nV + p.1.2 * (u * v))) - v * p.1.1.nV) % (u * v)) :=
    Primrec.and.comp
      (Primrec.eq.decide.comp
        (Primrec.nat_div.comp (Primrec.nat_sub.comp hxb hsRA) (Primrec.const (u * v)))
        (Primrec.nat_div.comp (Primrec.nat_sub.comp hyb hsRA) (Primrec.const (u * v))))
      (primrec_adjEdges (Primrec.const edgesB)
        (Primrec.nat_mod.comp (Primrec.nat_sub.comp hxb hsRA) (Primrec.const (u * v)))
        (Primrec.nat_mod.comp (Primrec.nat_sub.comp hyb hsRA) (Primrec.const (u * v))))
  have hR_inner :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.and.comp (Primrec.nat_lt.decide.comp hxb hsRA)
        (Primrec.nat_lt.decide.comp hyb hsRA)) (Primrec.const true))
      hR_AA
      (Primrec.ite
        (Primrec.eq.comp (Primrec.and.comp (Primrec.nat_le.decide.comp hsRA hxb)
          (Primrec.nat_le.decide.comp hsRA hyb)) (Primrec.const true))
        hR_BB (Primrec.const true))
  have hR_branch :=
    Primrec.ite
      (Primrec.eq.comp
        (Primrec.beq.comp (Primrec.nat_div.comp hxr hsRBlk) (Primrec.nat_div.comp hyr hsRBlk))
        (Primrec.const true))
      hR_inner (Primrec.const false)
  exact Primrec.ite
    (Primrec.eq.comp (Primrec.and.comp (Primrec.nat_lt.decide.comp hx hsL)
      (Primrec.nat_lt.decide.comp hy hsL)) (Primrec.const true))
    hL_branch
    (Primrec.ite
      (Primrec.eq.comp (Primrec.and.comp (Primrec.nat_le.decide.comp hsL hx)
        (Primrec.nat_le.decide.comp hsL hy)) (Primrec.const true))
      hR_branch (Primrec.const false))

theorem primrec_adjGNat (u v : ℕ) (edgesD edgesB : List (ℕ × ℕ)) :
    Primrec fun p : (GraphData × ℕ) × (ℕ × ℕ) =>
      adjGNat u v edgesD edgesB p.1.1 p.1.2 p.2.1 p.2.2 := by
  unfold adjGNat
  have hx : Primrec fun p : (GraphData × ℕ) × (ℕ × ℕ) => p.2.1 := Primrec.fst.comp Primrec.snd
  have hy : Primrec fun p : (GraphData × ℕ) × (ℕ × ℕ) => p.2.2 := Primrec.snd.comp Primrec.snd
  have hbase : Primrec fun p : (GraphData × ℕ) × (ℕ × ℕ) =>
      adjBaseNat u v edgesD edgesB p.1.1 p.1.2 (p.2.1 - 1) (p.2.2 - 1) :=
    (primrec_adjBaseNat u v edgesD edgesB).comp
      (Primrec.fst.pair
        ((Primrec.nat_sub.comp hx (Primrec.const 1)).pair
          (Primrec.nat_sub.comp hy (Primrec.const 1))))
  exact Primrec.ite
    (Primrec.eq.comp (Primrec.beq.comp hx hy) (Primrec.const true))
    (Primrec.const false)
    (Primrec.ite
      (Primrec.eq.comp
        (Primrec.or.comp (Primrec.beq.comp hx (Primrec.const 0))
          (Primrec.beq.comp hy (Primrec.const 0)))
        (Primrec.const true))
      (Primrec.const true)
      hbase)

theorem primrec_matEntryBaseNat (u v : ℕ) (MD MB LD RD LB RB : MatData) :
    Primrec fun p : ((ℕ × ℕ × MatData × ℕ) × (ℕ × ℕ)) =>
      matEntryBaseNat u v MD MB LD RD LB RB p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2 := by
  unfold matEntryBaseNat factorL factorR
  let T := (ℕ × ℕ × MatData × ℕ) × (ℕ × ℕ)
  have hnA : Primrec fun p : T => p.1.1 := Primrec.fst.comp Primrec.fst
  have hQ : Primrec fun p : T => p.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hM41 : Primrec fun p : T => p.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hcode : Primrec fun p : T => p.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hx : Primrec fun p : T => p.2.1 := Primrec.fst.comp Primrec.snd
  have hy : Primrec fun p : T => p.2.2 := Primrec.snd.comp Primrec.snd
  have hsLA : Primrec fun p : T => u * p.1.1 := Primrec.nat_mul.comp (Primrec.const u) hnA
  have hsL : Primrec fun p : T => u * p.1.1 + p.1.2.1 * (u * v) :=
    Primrec.nat_add.comp hsLA (Primrec.nat_mul.comp hQ (Primrec.const (u * v)))
  have hsRA : Primrec fun p : T => v * p.1.1 := Primrec.nat_mul.comp (Primrec.const v) hnA
  have hsRBlk : Primrec fun p : T => v * p.1.1 + p.1.2.1 * (u * v) :=
    Primrec.nat_add.comp hsRA (Primrec.nat_mul.comp hQ (Primrec.const (u * v)))
  have hxr : Primrec fun p : T => p.2.1 - (u * p.1.1 + p.1.2.1 * (u * v)) :=
    Primrec.nat_sub.comp hx hsL
  have hyr : Primrec fun p : T => p.2.2 - (u * p.1.1 + p.1.2.1 * (u * v)) :=
    Primrec.nat_sub.comp hy hsL
  have hxb : Primrec fun p : T =>
      (p.2.1 - (u * p.1.1 + p.1.2.1 * (u * v))) % (v * p.1.1 + p.1.2.1 * (u * v)) :=
    Primrec.nat_mod.comp hxr hsRBlk
  have hyb : Primrec fun p : T =>
      (p.2.2 - (u * p.1.1 + p.1.2.1 * (u * v))) % (v * p.1.1 + p.1.2.1 * (u * v)) :=
    Primrec.nat_mod.comp hyr hsRBlk
  have hL_AA :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_div.comp hx hnA) (Primrec.nat_div.comp hy hnA))
      (primrec_matGet hM41 (Primrec.nat_mod.comp hx hnA) (Primrec.nat_mod.comp hy hnA))
      (Primrec.const 0)
  have hL_AD :=
    Primrec.nat_mul.comp
      (primrec_digit41 hcode
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (Primrec.nat_mod.comp hx hnA) hQ)
          (Primrec.nat_div.comp (Primrec.nat_sub.comp hy hsLA) (Primrec.const (u * v)))))
      (primrec_matGet (Primrec.const RD)
        (Primrec.nat_mod.comp (Primrec.nat_sub.comp hy hsLA) (Primrec.const (u * v)))
        (Primrec.nat_div.comp hx hnA))
  have hL_DA :=
    Primrec.nat_mul.comp
      (primrec_matGet (Primrec.const LD)
        (Primrec.nat_mod.comp (Primrec.nat_sub.comp hx hsLA) (Primrec.const (u * v)))
        (Primrec.nat_div.comp hy hnA))
      (primrec_digit41 hcode
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp
            (Primrec.nat_mul.comp hnA hQ)
            (Primrec.nat_mul.comp (Primrec.nat_mod.comp hy hnA) hQ))
          (Primrec.nat_div.comp (Primrec.nat_sub.comp hx hsLA) (Primrec.const (u * v)))))
  have hL_DD :=
    Primrec.ite
      (Primrec.eq.comp
        (Primrec.nat_div.comp (Primrec.nat_sub.comp hx hsLA) (Primrec.const (u * v)))
        (Primrec.nat_div.comp (Primrec.nat_sub.comp hy hsLA) (Primrec.const (u * v))))
      (primrec_matGet (Primrec.const MD)
        (Primrec.nat_mod.comp (Primrec.nat_sub.comp hx hsLA) (Primrec.const (u * v)))
        (Primrec.nat_mod.comp (Primrec.nat_sub.comp hy hsLA) (Primrec.const (u * v))))
      (Primrec.const 0)
  have hL_branch :=
    Primrec.ite (Primrec.nat_lt.comp hx hsLA)
      (Primrec.ite (Primrec.nat_lt.comp hy hsLA) hL_AA hL_AD)
      (Primrec.ite (Primrec.nat_lt.comp hy hsLA) hL_DA hL_DD)
  have hR_AA :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_div.comp hxb hnA) (Primrec.nat_div.comp hyb hnA))
      (primrec_matGet hM41 (Primrec.nat_mod.comp hxb hnA) (Primrec.nat_mod.comp hyb hnA))
      (Primrec.const 0)
  have hR_AB :=
    Primrec.nat_mul.comp
      (primrec_digit41 hcode
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (Primrec.nat_mod.comp hxb hnA) hQ)
          (Primrec.nat_div.comp (Primrec.nat_sub.comp hyb hsRA) (Primrec.const (u * v)))))
      (primrec_matGet (Primrec.const RB)
        (Primrec.nat_mod.comp (Primrec.nat_sub.comp hyb hsRA) (Primrec.const (u * v)))
        (Primrec.nat_div.comp hxb hnA))
  have hR_BA :=
    Primrec.nat_mul.comp
      (primrec_matGet (Primrec.const LB)
        (Primrec.nat_mod.comp (Primrec.nat_sub.comp hxb hsRA) (Primrec.const (u * v)))
        (Primrec.nat_div.comp hyb hnA))
      (primrec_digit41 hcode
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp
            (Primrec.nat_mul.comp hnA hQ)
            (Primrec.nat_mul.comp (Primrec.nat_mod.comp hyb hnA) hQ))
          (Primrec.nat_div.comp (Primrec.nat_sub.comp hxb hsRA) (Primrec.const (u * v)))))
  have hR_BB :=
    Primrec.ite
      (Primrec.eq.comp
        (Primrec.nat_div.comp (Primrec.nat_sub.comp hxb hsRA) (Primrec.const (u * v)))
        (Primrec.nat_div.comp (Primrec.nat_sub.comp hyb hsRA) (Primrec.const (u * v))))
      (primrec_matGet (Primrec.const MB)
        (Primrec.nat_mod.comp (Primrec.nat_sub.comp hxb hsRA) (Primrec.const (u * v)))
        (Primrec.nat_mod.comp (Primrec.nat_sub.comp hyb hsRA) (Primrec.const (u * v))))
      (Primrec.const 0)
  have hR_inner :=
    Primrec.ite (Primrec.nat_lt.comp hxb hsRA)
      (Primrec.ite (Primrec.nat_lt.comp hyb hsRA) hR_AA hR_AB)
      (Primrec.ite (Primrec.nat_lt.comp hyb hsRA) hR_BA hR_BB)
  have hR_branch :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.nat_div.comp hxr hsRBlk) (Primrec.nat_div.comp hyr hsRBlk))
      hR_inner (Primrec.const 0)
  exact Primrec.ite
    (Primrec.eq.comp (Primrec.and.comp (Primrec.nat_lt.decide.comp hx hsL)
      (Primrec.nat_lt.decide.comp hy hsL)) (Primrec.const true))
    hL_branch
    (Primrec.ite
      (Primrec.eq.comp (Primrec.and.comp (Primrec.nat_le.decide.comp hsL hx)
        (Primrec.nat_le.decide.comp hsL hy)) (Primrec.const true))
      hR_branch (Primrec.const 0))

theorem primrec_matEntryGNat (u v : ℕ) (MD MB LD RD LB RB : MatData) :
    Primrec fun p : ((ℕ × ℕ × MatData × ℕ) × (ℕ × ℕ)) =>
      matEntryGNat u v MD MB LD RD LB RB p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2 := by
  unfold matEntryGNat
  let T := (ℕ × ℕ × MatData × ℕ) × (ℕ × ℕ)
  have hx : Primrec fun p : T => p.2.1 := Primrec.fst.comp Primrec.snd
  have hy : Primrec fun p : T => p.2.2 := Primrec.snd.comp Primrec.snd
  have hx' := Primrec.ite (Primrec.eq.comp hx (Primrec.const 0)) (Primrec.const 0)
    (Primrec.nat_sub.comp hx (Primrec.const 1))
  have hy' := Primrec.ite (Primrec.eq.comp hy (Primrec.const 0)) (Primrec.const 0)
    (Primrec.nat_sub.comp hy (Primrec.const 1))
  exact (primrec_matEntryBaseNat u v MD MB LD RD LB RB).comp (Primrec.fst.pair (hx'.pair hy'))

theorem primrec_amplifyFun (u v : ℕ) (edgesD edgesB : List (ℕ × ℕ))
    (MD MB LD RD LB RB : MatData) :
    Primrec (amplifyFun u v edgesD edgesB MD MB LD RD LB RB) := by
  unfold amplifyFun
  let Inp := ℕ × (GraphData × ℕ × MatData × MatData)
  have hC : Primrec fun p : Inp => p.1 := Primrec.fst
  have hgA : Primrec fun p : Inp => p.2.1 := Primrec.fst.comp Primrec.snd
  have hnA : Primrec fun p : Inp => p.2.1.nV := primrec_graphData_nV.comp hgA
  have hQ : Primrec fun p : Inp => p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hM41 : Primrec fun p : Inp => p.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hb : Primrec fun p : Inp => (2 * p.1) ^ 2 * u :=
    Primrec.nat_mul.comp
      (primrec₂_pow.comp (Primrec.nat_mul.comp (Primrec.const 2) hC) (Primrec.const 2))
      (Primrec.const u)
  have hQ' : Primrec fun p : Inp => u * p.2.2.1 + (2 * p.1) ^ 2 * u * v * p.2.2.1 :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const u) hQ)
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp hb (Primrec.const v)) hQ)
  have hnG : Primrec fun p : Inp =>
      1 + (u * p.2.1.nV + p.2.2.1 * (u * v) +
        (2 * p.1) ^ 2 * u * (v * p.2.1.nV + p.2.2.1 * (u * v))) :=
    Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const u) hnA)
          (Primrec.nat_mul.comp hQ (Primrec.const (u * v))))
        (Primrec.nat_mul.comp hb
          (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const v) hnA)
            (Primrec.nat_mul.comp hQ (Primrec.const (u * v))))))
  have hrange : Primrec fun p : Inp =>
      List.range (1 + (u * p.2.1.nV + p.2.2.1 * (u * v) +
        (2 * p.1) ^ 2 * u * (v * p.2.1.nV + p.2.2.1 * (u * v)))) :=
    Primrec.list_range.comp hnG
  have hrowEdges : Primrec₂ fun (p : Inp) (x : ℕ) =>
      ((List.range (szG u v p.1 p.2.1.nV p.2.2.1)).filter fun y =>
        adjGNat u v edgesD edgesB p.2.1 p.2.2.1 x y).map fun y => (x, y) := by
    have hfilt : Primrec fun q : Inp × ℕ =>
        (List.range (szG u v q.1.1 q.1.2.1.nV q.1.2.2.1)).filter fun y =>
          adjGNat u v edgesD edgesB q.1.2.1 q.1.2.2.1 q.2 y := by
      refine primrec_list_filter₂ (hrange.comp Primrec.fst) ?_
      have harg : Primrec fun r : (Inp × ℕ) × ℕ =>
          ((r.1.1.2.1, r.1.1.2.2.1), (r.1.2, r.2)) :=
        ((hgA.comp (Primrec.fst.comp Primrec.fst)).pair
          (hQ.comp (Primrec.fst.comp Primrec.fst))).pair
          ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
      exact ((primrec_adjGNat u v edgesD edgesB).comp harg).to₂
    have hpair : Primrec₂ fun (q : Inp × ℕ) (y : ℕ) => (q.2, y) :=
      ((Primrec.snd.comp (Primrec.fst (α := Inp × ℕ) (β := ℕ))).pair Primrec.snd).to₂
    exact (Primrec.list_map hfilt hpair).to₂
  have hedges : Primrec fun p : Inp =>
      (List.range (szG u v p.1 p.2.1.nV p.2.2.1)).flatMap fun x =>
        ((List.range (szG u v p.1 p.2.1.nV p.2.2.1)).filter fun y =>
          adjGNat u v edgesD edgesB p.2.1 p.2.2.1 x y).map fun y => (x, y) :=
    Primrec.list_flatMap hrange hrowEdges
  have hgG : Primrec fun p : Inp =>
      GraphData.mk (szG u v p.1 p.2.1.nV p.2.2.1)
        ((List.range (szG u v p.1 p.2.1.nV p.2.2.1)).flatMap fun x =>
          ((List.range (szG u v p.1 p.2.1.nV p.2.2.1)).filter fun y =>
            adjGNat u v edgesD edgesB p.2.1 p.2.2.1 x y).map fun y => (x, y)) :=
    primrec_graphData_mk.comp hnG hedges
  have hcode : Primrec fun p : Inp => findFactor41 p.2.1.nV p.2.2.1 p.2.2.2.1 :=
    primrec_findFactor41.comp (hnA.pair (hQ.pair hM41))
  have hrowMat : Primrec₂ fun (p : Inp) (x : ℕ) =>
      (List.range (szG u v p.1 p.2.1.nV p.2.2.1)).map fun y =>
        matEntryGNat u v MD MB LD RD LB RB p.2.1.nV p.2.2.1 p.2.2.2.1
          (findFactor41 p.2.1.nV p.2.2.1 p.2.2.2.1) x y := by
    have hentry : Primrec₂ fun (q : Inp × ℕ) (y : ℕ) =>
        matEntryGNat u v MD MB LD RD LB RB q.1.2.1.nV q.1.2.2.1 q.1.2.2.2.1
          (findFactor41 q.1.2.1.nV q.1.2.2.1 q.1.2.2.2.1) q.2 y := by
      have harg : Primrec fun r : (Inp × ℕ) × ℕ =>
          ((r.1.1.2.1.nV, r.1.1.2.2.1, r.1.1.2.2.2.1,
            findFactor41 r.1.1.2.1.nV r.1.1.2.2.1 r.1.1.2.2.2.1), (r.1.2, r.2)) :=
        ((hnA.comp (Primrec.fst.comp Primrec.fst)).pair
          ((hQ.comp (Primrec.fst.comp Primrec.fst)).pair
            ((hM41.comp (Primrec.fst.comp Primrec.fst)).pair
              (hcode.comp (Primrec.fst.comp Primrec.fst))))).pair
          ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
      exact ((primrec_matEntryGNat u v MD MB LD RD LB RB).comp harg).to₂
    exact (Primrec.list_map (hrange.comp Primrec.fst) hentry).to₂
  have hM41' : Primrec fun p : Inp =>
      (List.range (szG u v p.1 p.2.1.nV p.2.2.1)).map fun x =>
        (List.range (szG u v p.1 p.2.1.nV p.2.2.1)).map fun y =>
          matEntryGNat u v MD MB LD RD LB RB p.2.1.nV p.2.2.1 p.2.2.2.1
            (findFactor41 p.2.1.nV p.2.2.1 p.2.2.2.1) x y :=
    Primrec.list_map hrange hrowMat
  exact hgG.pair (hQ'.pair hM41')

/-! ## Explicit vertex equivalence & graph isomorphism -/

abbrev BaseV (u v nA Q b : ℕ) :=
  ((Fin u × Fin nA) ⊕ (Fin Q × Fin (u * v))) ⊕
  (Fin b × ((Fin v × Fin nA) ⊕ (Fin Q × Fin (u * v))))

def eL (u v nA Q : ℕ) : Fin (szL u v nA Q) ≃ (Fin u × Fin nA) ⊕ (Fin Q × Fin (u * v)) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm)

def eRB (u v nA Q : ℕ) : Fin (szRBlock u v nA Q) ≃ (Fin v × Fin nA) ⊕ (Fin Q × Fin (u * v)) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm)

def eR (u v C nA Q : ℕ) :
    Fin (szR u v C nA Q) ≃ Fin (bCount u C) × ((Fin v × Fin nA) ⊕ (Fin Q × Fin (u * v))) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) (eRB u v nA Q))

def eBase (u v C nA Q : ℕ) : Fin (szBase u v C nA Q) ≃ BaseV u v nA Q (bCount u C) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (eL u v nA Q) (eR u v C nA Q))

def eOption (m : ℕ) : Fin (1 + m) ≃ Option (Fin m) where
  toFun k := if h : k.val = 0 then none else some ⟨k.val - 1, by have := k.isLt; omega⟩
  invFun
    | none => ⟨0, by omega⟩
    | some k => ⟨k.val + 1, by have := k.isLt; omega⟩
  left_inv k := by
    by_cases h : k.val = 0
    · simp only [h, dite_true]; exact Fin.ext h.symm
    · simp only [h, dite_false]; exact Fin.ext (by dsimp; omega)
  right_inv o := by
    cases o with
    | none => simp
    | some k => simp

def eG (u v C nA Q : ℕ) : Fin (szG u v C nA Q) ≃ Option (BaseV u v nA Q (bCount u C)) :=
  (eOption (szBase u v C nA Q)).trans (Equiv.optionCongr (eBase u v C nA Q))

/-! ## Helper lemmas for `finSumFinEquiv.symm` and `finProdFinEquiv.symm` -/

theorem finSumFinEquiv_symm_of_lt {m n : ℕ} (k : Fin (m + n)) (h : k.val < m) :
    finSumFinEquiv.symm k = Sum.inl ⟨k.val, h⟩ := by
  apply finSumFinEquiv.injective
  simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
  exact Fin.ext rfl

theorem finSumFinEquiv_symm_of_ge {m n : ℕ} (k : Fin (m + n)) (h : m ≤ k.val) :
    finSumFinEquiv.symm k = Sum.inr ⟨k.val - m, by omega⟩ := by
  apply finSumFinEquiv.injective
  simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
  exact Fin.ext (by dsimp; omega)

theorem finProdFinEquiv_symm_fst_val {m n : ℕ} (k : Fin (m * n)) :
    (finProdFinEquiv.symm k).1.val = k.val / n := rfl

theorem finProdFinEquiv_symm_snd_val {m n : ℕ} (k : Fin (m * n)) :
    (finProdFinEquiv.symm k).2.val = k.val % n := rfl

/-! ## Correctness of `adjBaseNat` and `adjGNat` -/

theorem adjBaseNat_iff {u v : ℕ} (P : ComplementaryPair u v)
    (edgesD edgesB : List (ℕ × ℕ))
    (hD : ∀ x y : Fin (u * v), adjEdges edgesD x.val y.val = true ↔ P.D.Adj x y)
    (hB : ∀ x y : Fin (u * v), adjEdges edgesB x.val y.val = true ↔ P.B.Adj x y)
    (C : ℕ) (gA : GraphData) (Q : ℕ)
    (x y : Fin (szBase u v C gA.nV Q)) :
    adjBaseNat u v edgesD edgesB gA Q x.val y.val = true ↔
      (base P gA.toGraph Q (bCount u C)).Adj (eBase u v C gA.nV Q x) (eBase u v C gA.nV Q y) := by
  unfold adjBaseNat eBase
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply]
  by_cases hxL : x.val < szL u v gA.nV Q <;> by_cases hyL : y.val < szL u v gA.nV Q
  · rw [finSumFinEquiv_symm_of_lt x hxL, finSumFinEquiv_symm_of_lt y hyL]
    simp only [Sum.map_inl, base, sumGraph, left, hxL, hyL, decide_true, Bool.and_self, ite_true]
    unfold eL
    simp only [Equiv.trans_apply, Equiv.sumCongr_apply]
    by_cases hxA : x.val < szLA u gA.nV <;> by_cases hyA : y.val < szLA u gA.nV
    · rw [finSumFinEquiv_symm_of_lt ⟨x.val, hxL⟩ hxA, finSumFinEquiv_symm_of_lt ⟨y.val, hyL⟩ hyA]
      simp only [Sum.map_inl, joinGraph, copies, hxA, hyA, decide_true, Bool.and_self, ite_true,
        Bool.and_eq_true, decide_eq_true_eq]
      rw [← adjEdges_iff_toGraph gA]
      simp only [Fin.ext_iff, finProdFinEquiv_symm_fst_val, finProdFinEquiv_symm_snd_val]
    · have hnot : ¬ (szLA u gA.nV ≤ x.val) := by omega
      have hgeY : szLA u gA.nV ≤ y.val := by omega
      rw [finSumFinEquiv_symm_of_lt ⟨x.val, hxL⟩ hxA,
        finSumFinEquiv_symm_of_ge ⟨y.val, hyL⟩ hgeY]
      simp [hxA, hyA, hnot, joinGraph]
    · have hnot : ¬ (szLA u gA.nV ≤ y.val) := by omega
      have hgeX : szLA u gA.nV ≤ x.val := by omega
      rw [finSumFinEquiv_symm_of_ge ⟨x.val, hxL⟩ hgeX,
        finSumFinEquiv_symm_of_lt ⟨y.val, hyL⟩ hyA]
      simp [hxA, hyA, hnot, joinGraph]
    · have hgeX : szLA u gA.nV ≤ x.val := by omega
      have hgeY : szLA u gA.nV ≤ y.val := by omega
      rw [finSumFinEquiv_symm_of_ge ⟨x.val, hxL⟩ hgeX,
        finSumFinEquiv_symm_of_ge ⟨y.val, hyL⟩ hgeY]
      simp only [Sum.map_inr, joinGraph, copies, hxA, hyA, hgeX, hgeY, decide_false, decide_true,
        Bool.and_self, Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true,
        decide_eq_true_eq]
      rw [← hD]
      simp only [Fin.ext_iff, finProdFinEquiv_symm_fst_val, finProdFinEquiv_symm_snd_val]
  · have hgeY : szL u v gA.nV Q ≤ y.val := by omega
    have hnotX : ¬ (szL u v gA.nV Q ≤ x.val) := by omega
    rw [finSumFinEquiv_symm_of_lt x hxL, finSumFinEquiv_symm_of_ge y hgeY]
    simp [hxL, hyL, hnotX, base, sumGraph]
  · have hgeX : szL u v gA.nV Q ≤ x.val := by omega
    have hnotY : ¬ (szL u v gA.nV Q ≤ y.val) := by omega
    rw [finSumFinEquiv_symm_of_ge x hgeX, finSumFinEquiv_symm_of_lt y hyL]
    simp [hxL, hyL, hnotY, base, sumGraph]
  · have hgeX : szL u v gA.nV Q ≤ x.val := by omega
    have hgeY : szL u v gA.nV Q ≤ y.val := by omega
    have hrxLt : x.val - szL u v gA.nV Q < szR u v C gA.nV Q := Nat.sub_lt_left_of_lt_add hgeX x.isLt
    have hryLt : y.val - szL u v gA.nV Q < szR u v C gA.nV Q := Nat.sub_lt_left_of_lt_add hgeY y.isLt
    rw [finSumFinEquiv_symm_of_ge x hgeX, finSumFinEquiv_symm_of_ge y hgeY]
    simp only [Sum.map_inr, base, sumGraph, right, copies, hxL, hyL, hgeX, hgeY, decide_false,
      decide_true, Bool.and_self, Bool.false_eq_true, ite_false, ite_true]
    unfold eR
    simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_def, Equiv.refl_apply]
    set rx : Fin (szR u v C gA.nV Q) := ⟨x.val - szL u v gA.nV Q, hrxLt⟩
    set ry : Fin (szR u v C gA.nV Q) := ⟨y.val - szL u v gA.nV Q, hryLt⟩
    by_cases hcopy : rx.val / szRBlock u v gA.nV Q = ry.val / szRBlock u v gA.nV Q
    · have hceq : (finProdFinEquiv.symm rx).1 = (finProdFinEquiv.symm ry).1 :=
        Fin.ext hcopy
      simp only [rx, ry] at hcopy hceq ⊢
      simp only [hcopy, beq_self_eq_true, ite_true, hceq, true_and]
      set bx : Fin (szRBlock u v gA.nV Q) := (finProdFinEquiv.symm rx).2
      set by_ : Fin (szRBlock u v gA.nV Q) := (finProdFinEquiv.symm ry).2
      have hbxv : bx.val = (x.val - szL u v gA.nV Q) % szRBlock u v gA.nV Q := rfl
      have hbyv : by_.val = (y.val - szL u v gA.nV Q) % szRBlock u v gA.nV Q := rfl
      unfold eRB
      simp only [Equiv.trans_apply, Equiv.sumCongr_apply]
      by_cases hbxA : bx.val < szRA v gA.nV <;> by_cases hbyA : by_.val < szRA v gA.nV
      · rw [finSumFinEquiv_symm_of_lt bx hbxA, finSumFinEquiv_symm_of_lt by_ hbyA]
        simp only [Sum.map_inl, joinGraph, hbxv, hbyv] at hbxA hbyA ⊢
        simp only [hbxA, hbyA, decide_true, Bool.and_self, ite_true, Bool.and_eq_true,
          decide_eq_true_eq]
        rw [← adjEdges_iff_toGraph gA]
        simp only [Fin.ext_iff, finProdFinEquiv_symm_fst_val, finProdFinEquiv_symm_snd_val]
      · have hnot : ¬ (szRA v gA.nV ≤ bx.val) := by omega
        have hgeBY : szRA v gA.nV ≤ by_.val := by omega
        rw [finSumFinEquiv_symm_of_lt bx hbxA, finSumFinEquiv_symm_of_ge by_ hgeBY]
        rw [hbxv] at hbxA hnot; rw [hbyv] at hbyA
        simp [hbxA, hbyA, hnot, joinGraph]
      · have hnot : ¬ (szRA v gA.nV ≤ by_.val) := by omega
        have hgeBX : szRA v gA.nV ≤ bx.val := by omega
        rw [finSumFinEquiv_symm_of_ge bx hgeBX, finSumFinEquiv_symm_of_lt by_ hbyA]
        rw [hbxv] at hbxA; rw [hbyv] at hbyA hnot
        simp [hbxA, hbyA, hnot, joinGraph]
      · have hgeBX : szRA v gA.nV ≤ bx.val := by omega
        have hgeBY : szRA v gA.nV ≤ by_.val := by omega
        rw [finSumFinEquiv_symm_of_ge bx hgeBX, finSumFinEquiv_symm_of_ge by_ hgeBY]
        rw [hbxv] at hbxA hgeBX; rw [hbyv] at hbyA hgeBY
        simp only [Sum.map_inr, joinGraph, hbxA, hbyA, hgeBX, hgeBY, decide_false,
          decide_true, Bool.and_self, Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true,
          decide_eq_true_eq]
        rw [← hB]
        simp only [Fin.ext_iff, finProdFinEquiv_symm_fst_val, finProdFinEquiv_symm_snd_val,
          hbxv, hbyv]
    · have hcne : (finProdFinEquiv.symm rx).1 ≠ (finProdFinEquiv.symm ry).1 :=
        fun h => hcopy (congrArg Fin.val h)
      have hbeq : ((x.val - szL u v gA.nV Q) / szRBlock u v gA.nV Q ==
          (y.val - szL u v gA.nV Q) / szRBlock u v gA.nV Q) = false :=
        beq_false_of_ne hcopy
      simp only [hbeq, Bool.false_eq_true, ite_false, false_iff, not_and]
      intro heq
      exact absurd heq hcne

theorem adjGNat_iff {u v : ℕ} (P : ComplementaryPair u v)
    (edgesD edgesB : List (ℕ × ℕ))
    (hD : ∀ x y : Fin (u * v), adjEdges edgesD x.val y.val = true ↔ P.D.Adj x y)
    (hB : ∀ x y : Fin (u * v), adjEdges edgesB x.val y.val = true ↔ P.B.Adj x y)
    (C : ℕ) (gA : GraphData) (Q : ℕ)
    (x y : Fin (szG u v C gA.nV Q)) :
    adjGNat u v edgesD edgesB gA Q x.val y.val = true ↔
      (addUniversal (base P gA.toGraph Q (bCount u C))).Adj
        (eG u v C gA.nV Q x) (eG u v C gA.nV Q y) := by
  unfold adjGNat eG eOption
  dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk]
  by_cases hxy : x.val = y.val
  · have hxeq : x = y := Fin.ext hxy
    subst hxeq
    simp [SimpleGraph.irrefl]
  · have hbeq : (x.val == y.val) = false := beq_false_of_ne hxy
    simp only [hbeq, Bool.false_eq_true, ite_false]
    by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0
    · exact absurd (hx0.trans hy0.symm) hxy
    · simp [hx0, hy0, addUniversal]
    · simp [hx0, hy0, addUniversal]
    · simp only [beq_false_of_ne hx0, beq_false_of_ne hy0, hx0, hy0, Bool.or_self,
        Bool.false_eq_true, ite_false, dite_false, Equiv.optionCongr_apply, Option.map_some,
        addUniversal]
      have hxlt : x.val - 1 < szBase u v C gA.nV Q :=
        Nat.sub_lt_left_of_lt_add (Nat.pos_of_ne_zero hx0) x.isLt
      have hylt : y.val - 1 < szBase u v C gA.nV Q :=
        Nat.sub_lt_left_of_lt_add (Nat.pos_of_ne_zero hy0) y.isLt
      exact adjBaseNat_iff P edgesD edgesB hD hB C gA Q ⟨x.val - 1, hxlt⟩ ⟨y.val - 1, hylt⟩

/-! ## Correctness of `matEntryBaseNat` and `matEntryGNat` (rank & fitting) -/

abbrev InnerIdx (u v Q b : ℕ) := (Fin u × Fin Q) ⊕ (Fin b × Fin v × Fin Q)

theorem matEntryBaseNat_exists_factor {u v : ℕ}
    (MD MB LD RD LB RB : MatData)
    (hMD : ∀ w w' : Fin (u * v),
      (∑ i : Fin u, (matGet LD w.val i.val : ZMod 41) * (matGet RD w'.val i.val : ZMod 41)) =
        (matGet MD w.val w'.val : ZMod 41))
    (hMB : ∀ w w' : Fin (u * v),
      (∑ i : Fin v, (matGet LB w.val i.val : ZMod 41) * (matGet RB w'.val i.val : ZMod 41)) =
        (matGet MB w.val w'.val : ZMod 41))
    (C : ℕ) (nA Q : ℕ) (M41 : MatData) (code : ℕ)
    (hcode : ∀ i j : Fin nA,
      (∑ q : Fin Q,
        (factorL Q code i.val q.val : ZMod 41) * (factorR nA Q code j.val q.val : ZMod 41)) =
        (matGet M41 i.val j.val : ZMod 41)) :
    ∃ Lf Rf : BaseV u v nA Q (bCount u C) → InnerIdx u v Q (bCount u C) → ZMod 41,
      ∀ x y : Fin (szBase u v C nA Q),
        (matEntryBaseNat u v MD MB LD RD LB RB nA Q M41 code x.val y.val : ZMod 41) =
          ∑ t : InnerIdx u v Q (bCount u C),
            Lf (eBase u v C nA Q x) t * Rf (eBase u v C nA Q y) t := by
  let b := bCount u C
  let Lf : BaseV u v nA Q b → InnerIdx u v Q b → ZMod 41 := fun x t =>
    match x, t with
    | .inl (.inl (i, a)), .inl (i', q') =>
        if i' = i then (factorL Q code a.val q'.val : ZMod 41) else 0
    | .inl (.inr (q, w)), .inl (i', q') =>
        if q' = q then (matGet LD w.val i'.val : ZMod 41) else 0
    | .inr (c, .inl (i, a)), .inr (c', i', q') =>
        if c' = c ∧ i' = i then (factorL Q code a.val q'.val : ZMod 41) else 0
    | .inr (c, .inr (q, w)), .inr (c', i', q') =>
        if c' = c ∧ q' = q then (matGet LB w.val i'.val : ZMod 41) else 0
    | _, _ => 0
  let Rf : BaseV u v nA Q b → InnerIdx u v Q b → ZMod 41 := fun y t =>
    match y, t with
    | .inl (.inl (j, a)), .inl (i', q') =>
        if i' = j then (factorR nA Q code a.val q'.val : ZMod 41) else 0
    | .inl (.inr (q, w)), .inl (i', q') =>
        if q' = q then (matGet RD w.val i'.val : ZMod 41) else 0
    | .inr (c, .inl (j, a)), .inr (c', i', q') =>
        if c' = c ∧ i' = j then (factorR nA Q code a.val q'.val : ZMod 41) else 0
    | .inr (c, .inr (q, w)), .inr (c', i', q') =>
        if c' = c ∧ q' = q then (matGet RB w.val i'.val : ZMod 41) else 0
    | _, _ => 0
  refine ⟨Lf, Rf, fun x y => ?_⟩
  unfold matEntryBaseNat eBase
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply]
  by_cases hxL : x.val < szL u v nA Q <;> by_cases hyL : y.val < szL u v nA Q
  · rw [finSumFinEquiv_symm_of_lt x hxL, finSumFinEquiv_symm_of_lt y hyL]
    simp only [Sum.map_inl, hxL, hyL, decide_true, Bool.and_self, ite_true, Fintype.sum_sum_type]
    unfold eL
    simp only [Equiv.trans_apply, Equiv.sumCongr_apply]
    by_cases hxA : x.val < szLA u nA <;> by_cases hyA : y.val < szLA u nA
    · rw [finSumFinEquiv_symm_of_lt ⟨x.val, hxL⟩ hxA, finSumFinEquiv_symm_of_lt ⟨y.val, hyL⟩ hyA]
      simp only [Sum.map_inl, hxA, hyA, ite_true, Lf, Rf, mul_zero, Finset.sum_const_zero, add_zero,
        Fintype.sum_prod_type]
      set ix := (finProdFinEquiv.symm ⟨x.val, hxA⟩).1
      set ax := (finProdFinEquiv.symm ⟨x.val, hxA⟩).2
      set iy := (finProdFinEquiv.symm ⟨y.val, hyA⟩).1
      set ay := (finProdFinEquiv.symm ⟨y.val, hyA⟩).2
      have hixv : ix.val = x.val / nA := rfl
      have haxv : ax.val = x.val % nA := rfl
      have hiyv : iy.val = y.val / nA := rfl
      have hayv : ay.val = y.val % nA := rfl
      have hsum : (∑ i' : Fin u, ∑ q' : Fin Q,
          (if i' = ix then (factorL Q code ax.val q'.val : ZMod 41) else 0) *
          (if i' = iy then (factorR nA Q code ay.val q'.val : ZMod 41) else 0)) =
          if ix = iy then (matGet M41 ax.val ay.val : ZMod 41) else 0 := by
        trans (∑ i' : Fin u, if i' = ix then
            (if i' = iy then ∑ q' : Fin Q,
              (factorL Q code ax.val q'.val : ZMod 41) * (factorR nA Q code ay.val q'.val : ZMod 41)
            else 0) else 0)
        · congr 1; ext i'; split_ifs <;> simp [*]
        simp [Finset.sum_ite_eq', hcode ax ay]
      rw [hsum, ← hixv, ← hiyv, ← haxv, ← hayv]
      by_cases he : ix = iy
      · simp [he]
      · have hne : ix.val ≠ iy.val := fun h => he (Fin.ext h)
        simp [he, hne]
    · have hgeY : szLA u nA ≤ y.val := by omega
      have hyDLt : y.val - szLA u nA < szLD u v Q := Nat.sub_lt_left_of_lt_add hgeY hyL
      rw [finSumFinEquiv_symm_of_lt ⟨x.val, hxL⟩ hxA, finSumFinEquiv_symm_of_ge ⟨y.val, hyL⟩ hgeY]
      simp only [Sum.map_inl, Sum.map_inr, hxA, hyA, ite_true, ite_false, Lf, Rf, mul_zero,
        Finset.sum_const_zero, add_zero, Fintype.sum_prod_type, Nat.cast_mul]
      set ix := (finProdFinEquiv.symm ⟨x.val, hxA⟩).1
      set ax := (finProdFinEquiv.symm ⟨x.val, hxA⟩).2
      set qy := (finProdFinEquiv.symm ⟨y.val - szLA u nA, hyDLt⟩).1
      set wy := (finProdFinEquiv.symm ⟨y.val - szLA u nA, hyDLt⟩).2
      simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
      rfl
    · have hgeX : szLA u nA ≤ x.val := by omega
      have hxDLt : x.val - szLA u nA < szLD u v Q := Nat.sub_lt_left_of_lt_add hgeX hxL
      rw [finSumFinEquiv_symm_of_ge ⟨x.val, hxL⟩ hgeX, finSumFinEquiv_symm_of_lt ⟨y.val, hyL⟩ hyA]
      simp only [Sum.map_inl, Sum.map_inr, hxA, hyA, ite_true, ite_false, Lf, Rf, mul_zero,
        Finset.sum_const_zero, add_zero, Fintype.sum_prod_type, Nat.cast_mul]
      set qx := (finProdFinEquiv.symm ⟨x.val - szLA u nA, hxDLt⟩).1
      set wx := (finProdFinEquiv.symm ⟨x.val - szLA u nA, hxDLt⟩).2
      set iy := (finProdFinEquiv.symm ⟨y.val, hyA⟩).1
      set ay := (finProdFinEquiv.symm ⟨y.val, hyA⟩).2
      simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rfl
    · have hgeX : szLA u nA ≤ x.val := by omega
      have hgeY : szLA u nA ≤ y.val := by omega
      have hxDLt : x.val - szLA u nA < szLD u v Q := Nat.sub_lt_left_of_lt_add hgeX hxL
      have hyDLt : y.val - szLA u nA < szLD u v Q := Nat.sub_lt_left_of_lt_add hgeY hyL
      rw [finSumFinEquiv_symm_of_ge ⟨x.val, hxL⟩ hgeX,
        finSumFinEquiv_symm_of_ge ⟨y.val, hyL⟩ hgeY]
      simp only [Sum.map_inr, hxA, hyA, ite_false, Lf, Rf, mul_zero, Finset.sum_const_zero,
        add_zero, Fintype.sum_prod_type]
      set qx := (finProdFinEquiv.symm ⟨x.val - szLA u nA, hxDLt⟩).1
      set wx := (finProdFinEquiv.symm ⟨x.val - szLA u nA, hxDLt⟩).2
      set qy := (finProdFinEquiv.symm ⟨y.val - szLA u nA, hyDLt⟩).1
      set wy := (finProdFinEquiv.symm ⟨y.val - szLA u nA, hyDLt⟩).2
      have hsum : (∑ i' : Fin u, ∑ q' : Fin Q,
          (if q' = qx then (matGet LD wx.val i'.val : ZMod 41) else 0) *
          (if q' = qy then (matGet RD wy.val i'.val : ZMod 41) else 0)) =
          if qx = qy then (matGet MD wx.val wy.val : ZMod 41) else 0 := by
        by_cases hq : qx = qy
        · simp only [hq, ite_true, ← hMD wx wy]
          congr 1; ext i'
          simp [ite_mul, mul_ite, Finset.sum_ite_eq']
        · simp only [hq, ite_false]
          apply Finset.sum_eq_zero; intro i' _
          apply Finset.sum_eq_zero; intro q' _
          by_cases h1 : q' = qx
          · simp [h1, hq]
          · simp [h1]
      rw [hsum]
      have hqxv : qx.val = (x.val - szLA u nA) / (u * v) := rfl
      have hqyv : qy.val = (y.val - szLA u nA) / (u * v) := rfl
      have hwxv : wx.val = (x.val - szLA u nA) % (u * v) := rfl
      have hwyv : wy.val = (y.val - szLA u nA) % (u * v) := rfl
      rw [← hqxv, ← hqyv, ← hwxv, ← hwyv]
      by_cases he : qx = qy
      · simp [he]
      · have hne : qx.val ≠ qy.val := fun h => he (Fin.ext h)
        simp [he, hne]
  · have hgeY : szL u v nA Q ≤ y.val := by omega
    have hnotX : ¬ (szL u v nA Q ≤ x.val) := by omega
    have hryLt : y.val - szL u v nA Q < szR u v C nA Q := Nat.sub_lt_left_of_lt_add hgeY y.isLt
    rw [finSumFinEquiv_symm_of_lt x hxL, finSumFinEquiv_symm_of_ge y hgeY]
    simp only [Sum.map_inl, Sum.map_inr, hxL, hyL, hnotX, decide_false, decide_true,
      Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, Nat.cast_zero,
      Fintype.sum_sum_type]
    have h1 : ∀ t : Fin u × Fin Q, Lf (.inl (eL u v nA Q ⟨x.val, hxL⟩)) (.inl t) *
        Rf (.inr (eR u v C nA Q ⟨y.val - szL u v nA Q, hryLt⟩)) (.inl t) = 0 := by
      intro t; simp [Rf]
    have h2 : ∀ t : Fin b × Fin v × Fin Q, Lf (.inl (eL u v nA Q ⟨x.val, hxL⟩)) (.inr t) *
        Rf (.inr (eR u v C nA Q ⟨y.val - szL u v nA Q, hryLt⟩)) (.inr t) = 0 := by
      intro t; simp [Lf]
    simp [h1, h2]
  · have hgeX : szL u v nA Q ≤ x.val := by omega
    have hnotY : ¬ (szL u v nA Q ≤ y.val) := by omega
    have hrxLt : x.val - szL u v nA Q < szR u v C nA Q := Nat.sub_lt_left_of_lt_add hgeX x.isLt
    rw [finSumFinEquiv_symm_of_ge x hgeX, finSumFinEquiv_symm_of_lt y hyL]
    simp only [Sum.map_inl, Sum.map_inr, hxL, hyL, hnotY, decide_false, decide_true,
      Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, Nat.cast_zero,
      Fintype.sum_sum_type]
    have h1 : ∀ t : Fin u × Fin Q,
        Lf (.inr (eR u v C nA Q ⟨x.val - szL u v nA Q, hrxLt⟩)) (.inl t) *
        Rf (.inl (eL u v nA Q ⟨y.val, hyL⟩)) (.inl t) = 0 := by
      intro t; simp [Lf]
    have h2 : ∀ t : Fin b × Fin v × Fin Q,
        Lf (.inr (eR u v C nA Q ⟨x.val - szL u v nA Q, hrxLt⟩)) (.inr t) *
        Rf (.inl (eL u v nA Q ⟨y.val, hyL⟩)) (.inr t) = 0 := by
      intro t; simp [Rf]
    simp [h1, h2]
  · have hgeX : szL u v nA Q ≤ x.val := by omega
    have hgeY : szL u v nA Q ≤ y.val := by omega
    have hrxLt : x.val - szL u v nA Q < szR u v C nA Q := Nat.sub_lt_left_of_lt_add hgeX x.isLt
    have hryLt : y.val - szL u v nA Q < szR u v C nA Q := Nat.sub_lt_left_of_lt_add hgeY y.isLt
    rw [finSumFinEquiv_symm_of_ge x hgeX, finSumFinEquiv_symm_of_ge y hgeY]
    simp only [Sum.map_inr, hxL, hyL, hgeX, hgeY, decide_false, decide_true, Bool.and_self,
      Bool.false_eq_true, ite_false, ite_true, Fintype.sum_sum_type]
    have hzeroL : ∀ t : Fin u × Fin Q,
        Lf (.inr (eR u v C nA Q ⟨x.val - szL u v nA Q, hrxLt⟩)) (.inl t) *
        Rf (.inr (eR u v C nA Q ⟨y.val - szL u v nA Q, hryLt⟩)) (.inl t) = 0 := by
      intro t; simp [Lf]
    simp only [hzeroL, Finset.sum_const_zero, zero_add]
    unfold eR
    simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_def, Equiv.refl_apply]
    set rx : Fin (szR u v C nA Q) := ⟨x.val - szL u v nA Q, hrxLt⟩
    set ry : Fin (szR u v C nA Q) := ⟨y.val - szL u v nA Q, hryLt⟩
    set cx := (finProdFinEquiv.symm rx).1
    set cy := (finProdFinEquiv.symm ry).1
    set bx := (finProdFinEquiv.symm rx).2
    set by_ := (finProdFinEquiv.symm ry).2
    have hcxv : cx.val = (x.val - szL u v nA Q) / szRBlock u v nA Q := rfl
    have hcyv : cy.val = (y.val - szL u v nA Q) / szRBlock u v nA Q := rfl
    have hbxv : bx.val = (x.val - szL u v nA Q) % szRBlock u v nA Q := rfl
    have hbyv : by_.val = (y.val - szL u v nA Q) % szRBlock u v nA Q := rfl
    by_cases hcopy : cx = cy
    · simp only [← hcxv, ← hcyv, hcopy, ite_true]
      unfold eRB
      simp only [Equiv.trans_apply, Equiv.sumCongr_apply]
      by_cases hbxA : bx.val < szRA v nA <;> by_cases hbyA : by_.val < szRA v nA
      · rw [finSumFinEquiv_symm_of_lt bx hbxA, finSumFinEquiv_symm_of_lt by_ hbyA]
        simp only [Sum.map_inl, Lf, Rf, Fintype.sum_prod_type]
        have hbxA' : (x.val - szL u v nA Q) % szRBlock u v nA Q < szRA v nA := hbxA
        have hbyA' : (y.val - szL u v nA Q) % szRBlock u v nA Q < szRA v nA := hbyA
        simp only [hbxA', hbyA', ite_true]
        set ix := (finProdFinEquiv.symm ⟨bx.val, hbxA⟩).1
        set ax := (finProdFinEquiv.symm ⟨bx.val, hbxA⟩).2
        set iy := (finProdFinEquiv.symm ⟨by_.val, hbyA⟩).1
        set ay := (finProdFinEquiv.symm ⟨by_.val, hbyA⟩).2
        have hsum : (∑ c' : Fin b, ∑ i' : Fin v, ∑ q' : Fin Q,
            (if c' = cy ∧ i' = ix then (factorL Q code ax.val q'.val : ZMod 41) else 0) *
            (if c' = cy ∧ i' = iy then (factorR nA Q code ay.val q'.val : ZMod 41) else 0)) =
            if ix = iy then (matGet M41 ax.val ay.val : ZMod 41) else 0 := by
          trans (∑ c' : Fin b, if c' = cy then
              ∑ i' : Fin v, if i' = ix then
                (if i' = iy then ∑ q' : Fin Q,
                  (factorL Q code ax.val q'.val : ZMod 41) *
                    (factorR nA Q code ay.val q'.val : ZMod 41)
                else 0)
              else 0
            else 0)
          · congr 1; ext c'; by_cases hc : c' = cy
            · simp only [hc, true_and, ite_true]
              congr 1; ext i'; split_ifs <;> simp [*]
            · simp [hc]
          simp [Finset.sum_ite_eq', hcode ax ay]
        rw [hsum]
        have hixv : ix.val = ((x.val - szL u v nA Q) % szRBlock u v nA Q) / nA := rfl
        have haxv : ax.val = ((x.val - szL u v nA Q) % szRBlock u v nA Q) % nA := rfl
        have hiyv : iy.val = ((y.val - szL u v nA Q) % szRBlock u v nA Q) / nA := rfl
        have hayv : ay.val = ((y.val - szL u v nA Q) % szRBlock u v nA Q) % nA := rfl
        rw [← hixv, ← hiyv, ← haxv, ← hayv]
        by_cases he : ix = iy
        · simp [he]
        · have hne : ix.val ≠ iy.val := fun h => he (Fin.ext h)
          simp [he, hne]
      · have hgeBY : szRA v nA ≤ by_.val := by omega
        have hbyBLt : by_.val - szRA v nA < szRB u v Q := Nat.sub_lt_left_of_lt_add hgeBY by_.isLt
        rw [finSumFinEquiv_symm_of_lt bx hbxA, finSumFinEquiv_symm_of_ge by_ hgeBY]
        simp only [Sum.map_inl, Sum.map_inr, Lf, Rf, Fintype.sum_prod_type]
        have hbxA' : (x.val - szL u v nA Q) % szRBlock u v nA Q < szRA v nA := hbxA
        have hbyA' : ¬ ((y.val - szL u v nA Q) % szRBlock u v nA Q < szRA v nA) := hbyA
        simp only [hbxA', hbyA', ite_true, ite_false, Nat.cast_mul]
        set ix := (finProdFinEquiv.symm ⟨bx.val, hbxA⟩).1
        set ax := (finProdFinEquiv.symm ⟨bx.val, hbxA⟩).2
        set qy := (finProdFinEquiv.symm ⟨by_.val - szRA v nA, hbyBLt⟩).1
        set wy := (finProdFinEquiv.symm ⟨by_.val - szRA v nA, hbyBLt⟩).2
        have hsum : (∑ c' : Fin b, ∑ i' : Fin v, ∑ q' : Fin Q,
            (if c' = cy ∧ i' = ix then (factorL Q code ax.val q'.val : ZMod 41) else 0) *
            (if c' = cy ∧ q' = qy then (matGet RB wy.val i'.val : ZMod 41) else 0)) =
            (factorL Q code ax.val qy.val : ZMod 41) * (matGet RB wy.val ix.val : ZMod 41) := by
          trans (∑ c' : Fin b, if c' = cy then
              ∑ i' : Fin v, ∑ q' : Fin Q,
                (if i' = ix then (factorL Q code ax.val q'.val : ZMod 41) else 0) *
                (if q' = qy then (matGet RB wy.val i'.val : ZMod 41) else 0)
            else 0)
          · congr 1; ext c'; split_ifs with hc <;> simp [hc]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_mul, zero_mul, mul_ite,
            mul_zero]
        exact hsum.symm
      · have hgeBX : szRA v nA ≤ bx.val := by omega
        have hbxBLt : bx.val - szRA v nA < szRB u v Q := Nat.sub_lt_left_of_lt_add hgeBX bx.isLt
        rw [finSumFinEquiv_symm_of_ge bx hgeBX, finSumFinEquiv_symm_of_lt by_ hbyA]
        simp only [Sum.map_inl, Sum.map_inr, Lf, Rf, Fintype.sum_prod_type]
        have hbxA' : ¬ ((x.val - szL u v nA Q) % szRBlock u v nA Q < szRA v nA) := hbxA
        have hbyA' : (y.val - szL u v nA Q) % szRBlock u v nA Q < szRA v nA := hbyA
        simp only [hbxA', hbyA', ite_true, ite_false, Nat.cast_mul]
        set qx := (finProdFinEquiv.symm ⟨bx.val - szRA v nA, hbxBLt⟩).1
        set wx := (finProdFinEquiv.symm ⟨bx.val - szRA v nA, hbxBLt⟩).2
        set iy := (finProdFinEquiv.symm ⟨by_.val, hbyA⟩).1
        set ay := (finProdFinEquiv.symm ⟨by_.val, hbyA⟩).2
        have hsum : (∑ c' : Fin b, ∑ i' : Fin v, ∑ q' : Fin Q,
            (if c' = cy ∧ q' = qx then (matGet LB wx.val i'.val : ZMod 41) else 0) *
            (if c' = cy ∧ i' = iy then (factorR nA Q code ay.val q'.val : ZMod 41) else 0)) =
            (matGet LB wx.val iy.val : ZMod 41) * (factorR nA Q code ay.val qx.val : ZMod 41) := by
          trans (∑ c' : Fin b, if c' = cy then
              ∑ i' : Fin v, ∑ q' : Fin Q,
                (if q' = qx then (matGet LB wx.val i'.val : ZMod 41) else 0) *
                (if i' = iy then (factorR nA Q code ay.val q'.val : ZMod 41) else 0)
            else 0)
          · congr 1; ext c'; split_ifs with hc <;> simp [hc]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_mul, zero_mul, mul_ite,
            mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero]
        exact hsum.symm
      · have hgeBX : szRA v nA ≤ bx.val := by omega
        have hgeBY : szRA v nA ≤ by_.val := by omega
        have hbxBLt : bx.val - szRA v nA < szRB u v Q := Nat.sub_lt_left_of_lt_add hgeBX bx.isLt
        have hbyBLt : by_.val - szRA v nA < szRB u v Q := Nat.sub_lt_left_of_lt_add hgeBY by_.isLt
        rw [finSumFinEquiv_symm_of_ge bx hgeBX, finSumFinEquiv_symm_of_ge by_ hgeBY]
        simp only [Sum.map_inr, Lf, Rf, Fintype.sum_prod_type]
        have hbxA' : ¬ ((x.val - szL u v nA Q) % szRBlock u v nA Q < szRA v nA) := hbxA
        have hbyA' : ¬ ((y.val - szL u v nA Q) % szRBlock u v nA Q < szRA v nA) := hbyA
        simp only [hbxA', hbyA', ite_false]
        set qx := (finProdFinEquiv.symm ⟨bx.val - szRA v nA, hbxBLt⟩).1
        set wx := (finProdFinEquiv.symm ⟨bx.val - szRA v nA, hbxBLt⟩).2
        set qy := (finProdFinEquiv.symm ⟨by_.val - szRA v nA, hbyBLt⟩).1
        set wy := (finProdFinEquiv.symm ⟨by_.val - szRA v nA, hbyBLt⟩).2
        have hsum : (∑ c' : Fin b, ∑ i' : Fin v, ∑ q' : Fin Q,
            (if c' = cy ∧ q' = qx then (matGet LB wx.val i'.val : ZMod 41) else 0) *
            (if c' = cy ∧ q' = qy then (matGet RB wy.val i'.val : ZMod 41) else 0)) =
            if qx = qy then (matGet MB wx.val wy.val : ZMod 41) else 0 := by
          trans (∑ c' : Fin b, if c' = cy then
              if qx = qy then (matGet MB wx.val wy.val : ZMod 41) else 0
            else 0)
          · congr 1; ext c'; by_cases hc : c' = cy
            · simp only [hc, true_and, ite_true]
              by_cases hq : qx = qy
              · simp only [hq, ite_true, ← hMB wx wy]
                congr 1; ext i'
                simp [ite_mul, mul_ite, Finset.sum_ite_eq']
              · simp only [hq, ite_false]
                apply Finset.sum_eq_zero; intro i' _
                apply Finset.sum_eq_zero; intro q' _
                by_cases h1 : q' = qx
                · simp [h1, hq]
                · simp [h1]
            · simp [hc]
          simp [Finset.sum_ite_eq']
        rw [hsum]
        have hqxv : qx.val = ((x.val - szL u v nA Q) % szRBlock u v nA Q - szRA v nA) / (u * v) := rfl
        have hqyv : qy.val = ((y.val - szL u v nA Q) % szRBlock u v nA Q - szRA v nA) / (u * v) := rfl
        have hwxv : wx.val = ((x.val - szL u v nA Q) % szRBlock u v nA Q - szRA v nA) % (u * v) := rfl
        have hwyv : wy.val = ((y.val - szL u v nA Q) % szRBlock u v nA Q - szRA v nA) % (u * v) := rfl
        rw [← hqxv, ← hqyv, ← hwxv, ← hwyv]
        by_cases he : qx = qy
        · simp [he]
        · have hne : qx.val ≠ qy.val := fun h => he (Fin.ext h)
          simp [he, hne]
    · have hne : cx.val ≠ cy.val := fun h => hcopy (Fin.ext h)
      simp only [← hcxv, ← hcyv, hne, ite_false, Nat.cast_zero]
      symm
      apply Finset.sum_eq_zero
      rintro ⟨c', i', q'⟩ _
      by_cases hc : c' = cx
      · have hnc : c' ≠ cy := by rw [hc]; exact hcopy
        cases eRB u v nA Q bx <;> cases eRB u v nA Q by_ <;> simp [Lf, Rf, hnc]
      · cases eRB u v nA Q bx <;> cases eRB u v nA Q by_ <;> simp [Lf, Rf, hc]

theorem matEntryBaseNat_isFitting {u v : ℕ} (P : ComplementaryPair u v)
    (MD MB LD RD LB RB : MatData)
    (hMDfit : IsFitting P.D (Matrix.of fun w w' : Fin (u * v) => (matGet MD w.val w'.val : ZMod 41)))
    (hMBfit : IsFitting P.B (Matrix.of fun w w' : Fin (u * v) => (matGet MB w.val w'.val : ZMod 41)))
    (C : ℕ) (gA : GraphData) (Q : ℕ) (M41 : MatData) (code : ℕ)
    (hAfit : IsFitting gA.toGraph (M41.toMatrix 41 gA.nV)) :
    IsFitting ((base P gA.toGraph Q (bCount u C)).comap (eBase u v C gA.nV Q))
      (Matrix.of fun x y : Fin (szBase u v C gA.nV Q) =>
        (matEntryBaseNat u v MD MB LD RD LB RB gA.nV Q M41 code x.val y.val : ZMod 41)) := by
  constructor
  · intro x
    simp only [Matrix.of_apply]
    unfold matEntryBaseNat
    by_cases hxL : x.val < szL u v gA.nV Q
    · simp only [hxL, decide_true, Bool.and_self, ite_true]
      by_cases hxA : x.val < szLA u gA.nV
      · simp only [hxA, ite_true]
        have hax : x.val % gA.nV < gA.nV :=
          Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by simp [szLA, h0] at hxA)
        simpa [MatData.toMatrix, matGet] using hAfit.1 ⟨x.val % gA.nV, hax⟩
      · simp only [hxA, ite_false]
        have huv : 0 < u * v := Nat.pos_of_ne_zero fun h0 => by
          have : szL u v gA.nV Q = szLA u gA.nV := by
            change u * gA.nV + Q * (u * v) = u * gA.nV; rw [h0]; simp
          omega
        simpa using hMDfit.1 ⟨(x.val - szLA u gA.nV) % (u * v), Nat.mod_lt _ huv⟩
    · have hgeX : szL u v gA.nV Q ≤ x.val := by omega
      simp only [hxL, hgeX, decide_false, decide_true, Bool.and_self, Bool.false_eq_true,
        ite_false, ite_true]
      set xb := (x.val - szL u v gA.nV Q) % szRBlock u v gA.nV Q
      by_cases hbxA : xb < szRA v gA.nV
      · simp only [hbxA, ite_true]
        have hax : xb % gA.nV < gA.nV :=
          Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hbxA)
        simpa [MatData.toMatrix, matGet] using hAfit.1 ⟨xb % gA.nV, hax⟩
      · simp only [hbxA, ite_false]
        have hszR : 0 < szRBlock u v gA.nV Q :=
          Nat.pos_of_ne_zero fun h0 => by
            have := x.isLt
            have : szBase u v C gA.nV Q = szL u v gA.nV Q := by
              change szL u v gA.nV Q + bCount u C * szRBlock u v gA.nV Q = szL u v gA.nV Q
              rw [h0]; simp
            omega
        have hxb_lt : xb < szRBlock u v gA.nV Q := Nat.mod_lt _ hszR
        have huv : 0 < u * v := Nat.pos_of_ne_zero fun h0 => by
          have : szRBlock u v gA.nV Q = szRA v gA.nV := by
            change v * gA.nV + Q * (u * v) = v * gA.nV; rw [h0]; simp
          omega
        simpa using hMBfit.1 ⟨(xb - szRA v gA.nV) % (u * v), Nat.mod_lt _ huv⟩
  · intro x y hnc
    simp only [Matrix.of_apply]
    unfold matEntryBaseNat
    have hnc' : ¬ Confusable (base P gA.toGraph Q (bCount u C))
        (eBase u v C gA.nV Q x) (eBase u v C gA.nV Q y) := by
      rintro (heq | hadj)
      · exact hnc (Or.inl ((eBase u v C gA.nV Q).injective heq))
      · exact hnc (Or.inr hadj)
    unfold eBase at hnc'
    simp only [Equiv.trans_apply, Equiv.sumCongr_apply] at hnc'
    by_cases hxL : x.val < szL u v gA.nV Q <;> by_cases hyL : y.val < szL u v gA.nV Q
    · rw [finSumFinEquiv_symm_of_lt x hxL, finSumFinEquiv_symm_of_lt y hyL] at hnc'
      simp only [Sum.map_inl, hxL, hyL, decide_true, Bool.and_self, ite_true] at hnc' ⊢
      unfold eL at hnc'
      simp only [Equiv.trans_apply, Equiv.sumCongr_apply] at hnc'
      by_cases hxA : x.val < szLA u gA.nV <;> by_cases hyA : y.val < szLA u gA.nV
      · rw [finSumFinEquiv_symm_of_lt ⟨x.val, hxL⟩ hxA,
          finSumFinEquiv_symm_of_lt ⟨y.val, hyL⟩ hyA] at hnc'
        simp only [Sum.map_inl, hxA, hyA, ite_true] at hnc' ⊢
        by_cases hcp : x.val / gA.nV = y.val / gA.nV
        · simp only [hcp, ite_true]
          set ix := (finProdFinEquiv.symm ⟨x.val, hxA⟩).1
          set ax := (finProdFinEquiv.symm ⟨x.val, hxA⟩).2
          set iy := (finProdFinEquiv.symm ⟨y.val, hyA⟩).1
          set ay := (finProdFinEquiv.symm ⟨y.val, hyA⟩).2
          have hixy : ix = iy := Fin.ext hcp
          have hncA : ¬ Confusable gA.toGraph ax ay := by
            rintro (he | ha)
            · exact hnc' (Or.inl (congrArg (Sum.inl ∘ Sum.inl) (Prod.ext hixy he)))
            · exact hnc' (Or.inr ⟨hixy, ha⟩)
          simpa [MatData.toMatrix, matGet, ax, ay, finProdFinEquiv_symm_snd_val] using
            hAfit.2 ax ay hncA
        · simp [hcp]
      · have hgeY : szLA u gA.nV ≤ y.val := by omega
        rw [finSumFinEquiv_symm_of_lt ⟨x.val, hxL⟩ hxA,
          finSumFinEquiv_symm_of_ge ⟨y.val, hyL⟩ hgeY] at hnc'
        exact absurd (Or.inr trivial) hnc'
      · have hgeX : szLA u gA.nV ≤ x.val := by omega
        rw [finSumFinEquiv_symm_of_ge ⟨x.val, hxL⟩ hgeX,
          finSumFinEquiv_symm_of_lt ⟨y.val, hyL⟩ hyA] at hnc'
        exact absurd (Or.inr trivial) hnc'
      · have hgeX : szLA u gA.nV ≤ x.val := by omega
        have hgeY : szLA u gA.nV ≤ y.val := by omega
        have hxDLt : x.val - szLA u gA.nV < szLD u v Q := Nat.sub_lt_left_of_lt_add hgeX hxL
        have hyDLt : y.val - szLA u gA.nV < szLD u v Q := Nat.sub_lt_left_of_lt_add hgeY hyL
        rw [finSumFinEquiv_symm_of_ge ⟨x.val, hxL⟩ hgeX,
          finSumFinEquiv_symm_of_ge ⟨y.val, hyL⟩ hgeY] at hnc'
        simp only [Sum.map_inr, hxA, hyA, ite_false] at hnc' ⊢
        by_cases hcp : (x.val - szLA u gA.nV) / (u * v) = (y.val - szLA u gA.nV) / (u * v)
        · simp only [hcp, ite_true]
          set qx := (finProdFinEquiv.symm ⟨x.val - szLA u gA.nV, hxDLt⟩).1
          set wx := (finProdFinEquiv.symm ⟨x.val - szLA u gA.nV, hxDLt⟩).2
          set qy := (finProdFinEquiv.symm ⟨y.val - szLA u gA.nV, hyDLt⟩).1
          set wy := (finProdFinEquiv.symm ⟨y.val - szLA u gA.nV, hyDLt⟩).2
          have hqxy : qx = qy := Fin.ext hcp
          have hncD : ¬ Confusable P.D wx wy := by
            rintro (he | ha)
            · exact hnc' (Or.inl (congrArg (Sum.inl ∘ Sum.inr) (Prod.ext hqxy he)))
            · exact hnc' (Or.inr ⟨hqxy, ha⟩)
          simpa [wx, wy, finProdFinEquiv_symm_snd_val] using hMDfit.2 wx wy hncD
        · simp [hcp]
    · have hnotX : ¬ (szL u v gA.nV Q ≤ x.val) := by omega
      simp [hxL, hyL, hnotX]
    · have hnotY : ¬ (szL u v gA.nV Q ≤ y.val) := by omega
      simp [hxL, hyL, hnotY]
    · have hgeX : szL u v gA.nV Q ≤ x.val := by omega
      have hgeY : szL u v gA.nV Q ≤ y.val := by omega
      have hrxLt : x.val - szL u v gA.nV Q < szR u v C gA.nV Q := Nat.sub_lt_left_of_lt_add hgeX x.isLt
      have hryLt : y.val - szL u v gA.nV Q < szR u v C gA.nV Q := Nat.sub_lt_left_of_lt_add hgeY y.isLt
      rw [finSumFinEquiv_symm_of_ge x hgeX, finSumFinEquiv_symm_of_ge y hgeY] at hnc'
      simp only [Sum.map_inr, hxL, hyL, hgeX, hgeY, decide_false, decide_true, Bool.and_self,
        Bool.false_eq_true, ite_false, ite_true] at hnc' ⊢
      unfold eR at hnc'
      simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_def, Equiv.refl_apply] at hnc'
      set rx : Fin (szR u v C gA.nV Q) := ⟨x.val - szL u v gA.nV Q, hrxLt⟩
      set ry : Fin (szR u v C gA.nV Q) := ⟨y.val - szL u v gA.nV Q, hryLt⟩
      by_cases hcopy : (x.val - szL u v gA.nV Q) / szRBlock u v gA.nV Q =
          (y.val - szL u v gA.nV Q) / szRBlock u v gA.nV Q
      · simp only [hcopy, ite_true]
        have hceq : (finProdFinEquiv.symm rx).1 = (finProdFinEquiv.symm ry).1 := Fin.ext hcopy
        set bx := (finProdFinEquiv.symm rx).2
        set by_ := (finProdFinEquiv.symm ry).2
        have hbxv : bx.val = (x.val - szL u v gA.nV Q) % szRBlock u v gA.nV Q := rfl
        have hbyv : by_.val = (y.val - szL u v gA.nV Q) % szRBlock u v gA.nV Q := rfl
        unfold eRB at hnc'
        simp only [Equiv.trans_apply, Equiv.sumCongr_apply] at hnc'
        by_cases hbxA : bx.val < szRA v gA.nV <;> by_cases hbyA : by_.val < szRA v gA.nV
        · rw [finSumFinEquiv_symm_of_lt bx hbxA, finSumFinEquiv_symm_of_lt by_ hbyA] at hnc'
          have hbxA' : (x.val - szL u v gA.nV Q) % szRBlock u v gA.nV Q < szRA v gA.nV := hbxA
          have hbyA' : (y.val - szL u v gA.nV Q) % szRBlock u v gA.nV Q < szRA v gA.nV := hbyA
          simp only [Sum.map_inl, hbxA', hbyA', ite_true] at hnc' ⊢
          by_cases hcp : bx.val / gA.nV = by_.val / gA.nV
          · have hcp' : ((x.val - szL u v gA.nV Q) % szRBlock u v gA.nV Q) / gA.nV =
                ((y.val - szL u v gA.nV Q) % szRBlock u v gA.nV Q) / gA.nV := hcp
            simp only [hcp', ite_true]
            set ix := (finProdFinEquiv.symm ⟨bx.val, hbxA⟩).1
            set ax := (finProdFinEquiv.symm ⟨bx.val, hbxA⟩).2
            set iy := (finProdFinEquiv.symm ⟨by_.val, hbyA⟩).1
            set ay := (finProdFinEquiv.symm ⟨by_.val, hbyA⟩).2
            have hixy : ix = iy := Fin.ext hcp
            have hncA : ¬ Confusable gA.toGraph ax ay := by
              rintro (he | ha)
              · exact hnc' (Or.inl (congrArg Sum.inr
                  (Prod.ext hceq (congrArg Sum.inl (Prod.ext hixy he)))))
              · exact hnc' (Or.inr ⟨hceq, ⟨hixy, ha⟩⟩)
            simpa [MatData.toMatrix, matGet, ax, ay, finProdFinEquiv_symm_snd_val, hbxv, hbyv]
              using hAfit.2 ax ay hncA
          · have hcp' : ((x.val - szL u v gA.nV Q) % szRBlock u v gA.nV Q) / gA.nV ≠
                ((y.val - szL u v gA.nV Q) % szRBlock u v gA.nV Q) / gA.nV := hcp
            simp [hcp']
        · have hgeBY : szRA v gA.nV ≤ by_.val := by omega
          rw [finSumFinEquiv_symm_of_lt bx hbxA, finSumFinEquiv_symm_of_ge by_ hgeBY] at hnc'
          exact absurd (Or.inr ⟨hceq, trivial⟩) hnc'
        · have hgeBX : szRA v gA.nV ≤ bx.val := by omega
          rw [finSumFinEquiv_symm_of_ge bx hgeBX, finSumFinEquiv_symm_of_lt by_ hbyA] at hnc'
          exact absurd (Or.inr ⟨hceq, trivial⟩) hnc'
        · have hgeBX : szRA v gA.nV ≤ bx.val := by omega
          have hgeBY : szRA v gA.nV ≤ by_.val := by omega
          have hbxBLt : bx.val - szRA v gA.nV < szRB u v Q := Nat.sub_lt_left_of_lt_add hgeBX bx.isLt
          have hbyBLt : by_.val - szRA v gA.nV < szRB u v Q := Nat.sub_lt_left_of_lt_add hgeBY by_.isLt
          rw [finSumFinEquiv_symm_of_ge bx hgeBX, finSumFinEquiv_symm_of_ge by_ hgeBY] at hnc'
          have hbxA' : ¬ ((x.val - szL u v gA.nV Q) % szRBlock u v gA.nV Q < szRA v gA.nV) := hbxA
          have hbyA' : ¬ ((y.val - szL u v gA.nV Q) % szRBlock u v gA.nV Q < szRA v gA.nV) := hbyA
          simp only [Sum.map_inr, hbxA', hbyA', ite_false] at hnc' ⊢
          by_cases hcp : (bx.val - szRA v gA.nV) / (u * v) = (by_.val - szRA v gA.nV) / (u * v)
          · have hcp' : (((x.val - szL u v gA.nV Q) % szRBlock u v gA.nV Q) - szRA v gA.nV) / (u * v) =
                (((y.val - szL u v gA.nV Q) % szRBlock u v gA.nV Q) - szRA v gA.nV) / (u * v) := hcp
            simp only [hcp', ite_true]
            set qx := (finProdFinEquiv.symm ⟨bx.val - szRA v gA.nV, hbxBLt⟩).1
            set wx := (finProdFinEquiv.symm ⟨bx.val - szRA v gA.nV, hbxBLt⟩).2
            set qy := (finProdFinEquiv.symm ⟨by_.val - szRA v gA.nV, hbyBLt⟩).1
            set wy := (finProdFinEquiv.symm ⟨by_.val - szRA v gA.nV, hbyBLt⟩).2
            have hqxy : qx = qy := Fin.ext hcp
            have hncB : ¬ Confusable P.B wx wy := by
              rintro (he | ha)
              · exact hnc' (Or.inl (congrArg Sum.inr
                  (Prod.ext hceq (congrArg Sum.inr (Prod.ext hqxy he)))))
              · exact hnc' (Or.inr ⟨hceq, ⟨hqxy, ha⟩⟩)
            simpa [wx, wy, finProdFinEquiv_symm_snd_val, hbxv, hbyv] using hMBfit.2 wx wy hncB
          · have hcp' : (((x.val - szL u v gA.nV Q) % szRBlock u v gA.nV Q) - szRA v gA.nV) / (u * v) ≠
                (((y.val - szL u v gA.nV Q) % szRBlock u v gA.nV Q) - szRA v gA.nV) / (u * v) := hcp
            simp [hcp']
      · simp [hcopy]

/-! ## Extracting concrete data from a `ComplementaryPair` -/

theorem complementaryPair_concrete {u v : ℕ} (P : ComplementaryPair u v) :
    ∃ (edgesD edgesB : List (ℕ × ℕ)) (MD MB LD RD LB RB : MatData),
      (∀ x y : Fin (u * v), adjEdges edgesD x.val y.val = true ↔ P.D.Adj x y) ∧
      (∀ x y : Fin (u * v), adjEdges edgesB x.val y.val = true ↔ P.B.Adj x y) ∧
      IsFitting P.D (Matrix.of fun w w' : Fin (u * v) => (matGet MD w.val w'.val : ZMod 41)) ∧
      IsFitting P.B (Matrix.of fun w w' : Fin (u * v) => (matGet MB w.val w'.val : ZMod 41)) ∧
      (∀ w w' : Fin (u * v),
        (∑ i : Fin u, (matGet LD w.val i.val : ZMod 41) * (matGet RD w'.val i.val : ZMod 41)) =
          (matGet MD w.val w'.val : ZMod 41)) ∧
      (∀ w w' : Fin (u * v),
        (∑ i : Fin v, (matGet LB w.val i.val : ZMod 41) * (matGet RB w'.val i.val : ZMod 41)) =
          (matGet MB w.val w'.val : ZMod 41)) := by
  classical
  let mkEdges (X : SimpleGraph (Fin (u * v))) : List (ℕ × ℕ) :=
    (List.range (u * v)).flatMap fun x =>
      ((List.range (u * v)).filter fun y =>
        decide (∃ (hx : x < u * v) (hy : y < u * v), X.Adj ⟨x, hx⟩ ⟨y, hy⟩)).map fun y => (x, y)
  have hmkEdges (X : SimpleGraph (Fin (u * v))) (x y : Fin (u * v)) :
      adjEdges (mkEdges X) x.val y.val = true ↔ X.Adj x y := by
    simp only [adjEdges, mkEdges, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨hne, ⟨e, ⟨a, ha, b, ⟨hb, ⟨ha', hb', hab⟩⟩, rfl⟩, heq | heq⟩⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact hab
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact hab.symm
    · intro hadj
      refine ⟨fun h => X.loopless.irrefl _ (Fin.ext h ▸ hadj), (x.val, y.val), ?_, Or.inl rfl⟩
      exact ⟨x.val, x.isLt, y.val, ⟨y.isLt, x.isLt, y.isLt, hadj⟩, rfl⟩
  let mkMat {r c : ℕ} (f : Fin r → Fin c → ZMod 41) : MatData :=
    (List.range r).map fun i =>
      (List.range c).map fun j =>
        if hi : i < r then if hj : j < c then (f ⟨i, hi⟩ ⟨j, hj⟩).val else 0 else 0
  have hmkMat {r c : ℕ} (f : Fin r → Fin c → ZMod 41) (i : Fin r) (j : Fin c) :
      (matGet (mkMat f) i.val j.val : ZMod 41) = f i j := by
    simp [matGet, mkMat, List.getD_eq_getElem?_getD, i.isLt, j.isLt]
  obtain ⟨AD, hADfit, hADr⟩ := P.fitD41
  obtain ⟨AB, hABfit, hABr⟩ := P.fitB41
  obtain ⟨fLD, fRD, hLRD, _⟩ := supported_factor AD (Finset.univ : Finset (Fin u)) (by simpa)
  obtain ⟨fLB, fRB, hLRB, _⟩ := supported_factor AB (Finset.univ : Finset (Fin v)) (by simpa)
  refine ⟨mkEdges P.D, mkEdges P.B, mkMat AD, mkMat AB, mkMat fLD, mkMat fRD, mkMat fLB, mkMat fRB,
    hmkEdges P.D, hmkEdges P.B, ?_, ?_, ?_, ?_⟩
  · convert hADfit using 1; ext w w'; exact hmkMat AD w w'
  · convert hABfit using 1; ext w w'; exact hmkMat AB w w'
  · intro w w'; rw [hmkMat AD w w']; simp_rw [hmkMat]; exact hLRD w w'
  · intro w w'; rw [hmkMat AB w w']; simp_rw [hmkMat]; exact hLRB w w'

/-! ## Helper for reading entries of a `List.map (List.range n)` matrix -/

theorem toMatrix_of_range (p n : ℕ) (f : ℕ → ℕ → ℕ) (i j : Fin n) :
    MatData.toMatrix p n ((List.range n).map fun x => (List.range n).map fun y => f x y) i j =
      (f i.val j.val : ZMod p) := by
  simp [MatData.toMatrix, List.getD_eq_getElem?_getD]

end Prop6Effective

/-! ## Main Theorem: Effective Proposition 6 -/

open Matrix Amplification Prop6Effective in
theorem prop6_amplify_effective_proved :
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
  obtain ⟨u, v, hu5, hv, ⟨P⟩⟩ := sec7_complementaryPair_exists_proved
  obtain ⟨edgesD, edgesB, MD, MB, LD, RD, LB, RB, hD, hB, hMDfit, hMBfit, hMD, hMB⟩ :=
    complementaryPair_concrete P
  refine ⟨amplifyFun u v edgesD edgesB MD MB LD RD LB RB,
    (primrec_amplifyFun u v edgesD edgesB MD MB LD RD LB RB).to_comp, ?_⟩
  intro C gA Q M41 M83 hC hnA hQ hM41fit hM41r hM83fit hM83r
  dsimp only [amplifyFun]
  set b := bCount u C
  set Q' := u * Q + b * v * Q
  set nG := szG u v C gA.nV Q
  set code := findFactor41 gA.nV Q M41
  set edgesG : List (ℕ × ℕ) :=
    (List.range nG).flatMap fun x =>
      ((List.range nG).filter fun y => adjGNat u v edgesD edgesB gA Q x y).map fun y => (x, y)
  set gG : GraphData := ⟨nG, edgesG⟩
  set M41' : MatData :=
    (List.range nG).map fun x =>
      (List.range nG).map fun y =>
        matEntryGNat u v MD MB LD RD LB RB gA.nV Q M41 code x y
  have hu : 0 < u := by omega
  have : NeZero u := ⟨hu.ne'⟩
  have : Nonempty (Fin gA.nV) := ⟨⟨0, hnA⟩⟩
  have : Nonempty (BaseV u v gA.nV Q b) := ⟨.inl (.inl (⟨0, hu⟩, ⟨0, hnA⟩))⟩
  have h41 : FitRankLE (ZMod 41) gA.toGraph Q := ⟨M41.toMatrix 41 gA.nV, hM41fit, hM41r⟩
  have h83 : FitRankLE (ZMod 83) gA.toGraph Q := ⟨M83.toMatrix 83 gA.nV, hM83fit, hM83r⟩
  -- 1. Graph isomorphism gG.toGraph ≃g addUniversal (base P gA.toGraph Q b)
  have hGadj : ∀ x y : Fin nG,
      gG.toGraph.Adj x y ↔
        (addUniversal (base P gA.toGraph Q b)).Adj (eG u v C gA.nV Q x) (eG u v C gA.nV Q y) := by
    intro x y
    have hmem : (x.val, y.val) ∈ edgesG ↔ adjGNat u v edgesD edgesB gA Q x.val y.val = true := by
      simp only [edgesG, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter]
      constructor
      · rintro ⟨a, _, b', ⟨_, hab⟩, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact hab
      · intro h
        exact ⟨x.val, x.isLt, y.val, ⟨y.isLt, h⟩, rfl⟩
    have hmem' : (y.val, x.val) ∈ edgesG ↔ adjGNat u v edgesD edgesB gA Q y.val x.val = true := by
      simp only [edgesG, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter]
      constructor
      · rintro ⟨a, _, b', ⟨_, hab⟩, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact hab
      · intro h
        exact ⟨y.val, y.isLt, x.val, ⟨x.isLt, h⟩, rfl⟩
    rw [← adjGNat_iff P edgesD edgesB hD hB C gA Q x y]
    simp only [GraphData.toGraph, gG, hmem, hmem']
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · rw [adjGNat_iff P edgesD edgesB hD hB C gA Q y x] at h
        rw [adjGNat_iff P edgesD edgesB hD hB C gA Q x y]
        exact h.symm
    · intro h
      refine ⟨?_, Or.inl h⟩
      intro heq; subst heq
      rw [adjGNat_iff P edgesD edgesB hD hB C gA Q x x] at h
      exact (addUniversal (base P gA.toGraph Q b)).loopless.irrefl _ h
  let isoG : gG.toGraph ≃g addUniversal (base P gA.toGraph Q b) :=
    { toEquiv := eG u v C gA.nV Q
      map_rel_iff' := by intro x y; exact (hGadj x y).symm }
  -- 2. Connectedness
  have hConn : gG.toGraph.Connected := by
    rw [isoG.connected_iff, SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨none, ?_⟩
    rintro (_ | w)
    · exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable (by trivial)
  -- 3. 5 ≤ Q'
  have hQ'5 : 5 ≤ Q' := by
    have : u ≤ u * Q := Nat.le_mul_of_pos_right u hQ
    omega
  -- 4. alpha equality with base
  have hConf : ∀ x y : Fin nG,
      Confusable gG.toGraph x y ↔
        Confusable (addUniversal (base P gA.toGraph Q b))
          (eG u v C gA.nV Q x) (eG u v C gA.nV Q y) := by
    intro x y
    simp only [Confusable, (eG u v C gA.nV Q).injective.eq_iff, hGadj]
  have hAlpha : ∀ n, alpha gG.toGraph n = alpha (base P gA.toGraph Q b) n := by
    intro n
    rw [← sec6_addUniversal_alpha_proved (base P gA.toGraph Q b) n]
    refine le_antisymm
      (alpha_of_letter_map (eG u v C gA.nV Q) (fun x y => (hConf x y).mpr) n)
      (alpha_of_letter_map (eG u v C gA.nV Q).symm (fun x y hxy => by
        simpa only [Equiv.apply_symm_apply] using (hConf _ _).mp hxy) n)
  -- 5. Bounds and theta = Q'
  have hb_ineq : (2 * C) ^ 2 * (u * Q) ≤ Q' := by
    calc (2 * C) ^ 2 * (u * Q) = b * Q := by unfold b bCount; ring
      _ ≤ b * v * Q := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hv)
      _ ≤ Q' := Nat.le_add_left _ _
  have hBounds : ∀ n, 1 ≤ n →
      (1 - ((C : ℝ) ^ n)⁻¹) * (Q' : ℝ) ^ n ≤ (alpha gG.toGraph n : ℝ) ∧
      alpha gG.toGraph n ≤ Q' ^ n := by
    intro n _
    rw [hAlpha n]
    exact ⟨lower_of_good (u * Q) (b * v * Q) C n (alpha (base P gA.toGraph Q b) n) hC hb_ineq
        (base_many P gA.toGraph Q b n),
      (base_fit P gA.toGraph Q b h41).bound n⟩
  have hTheta : theta gG.toGraph = (Q' : ℝ) :=
    sec6_theta_eq_of_bounds_proved gG.toGraph Q' C hC hBounds
  -- 6. M41'.toMatrix 41 nG is fitting and has rank ≤ Q' (hence = Q')
  have hBasePos : 0 < szBase u v C gA.nV Q := by
    unfold szBase szL szLA
    have : 0 < u * gA.nV := Nat.mul_pos hu hnA
    omega
  let proj : Fin nG → Fin (szBase u v C gA.nV Q) :=
    fun x => if h : x.val = 0 then ⟨0, hBasePos⟩
      else ⟨x.val - 1, Nat.sub_lt_left_of_lt_add (Nat.pos_of_ne_zero h) x.isLt⟩
  have hM41'_eq : M41'.toMatrix 41 nG =
      (Matrix.of fun x y : Fin (szBase u v C gA.nV Q) =>
        (matEntryBaseNat u v MD MB LD RD LB RB gA.nV Q M41 code x.val y.val : ZMod 41)).submatrix
        proj proj := by
    ext x y
    rw [toMatrix_of_range]
    simp only [Matrix.submatrix_apply, Matrix.of_apply, matEntryGNat, proj]
    split_ifs <;> rfl
  have hBaseFit := matEntryBaseNat_isFitting P MD MB LD RD LB RB hMDfit hMBfit C gA Q M41 code hM41fit
  have hM41'_fit : IsFitting gG.toGraph (M41'.toMatrix 41 nG) := by
    rw [hM41'_eq]
    constructor
    · intro x
      exact hBaseFit.1 (proj x)
    · intro x y hnc
      rw [hConf] at hnc
      have hx0 : x.val ≠ 0 := by
        intro hx; apply hnc
        have hxe : eG u v C gA.nV Q x = none := by
          unfold eG eOption; simp only [Equiv.trans_apply, Equiv.coe_fn_mk, hx, dite_true,
            Equiv.optionCongr_apply, Option.map_none]
        rw [hxe]
        cases eG u v C gA.nV Q y
        · exact Or.inl rfl
        · exact Or.inr trivial
      have hy0 : y.val ≠ 0 := by
        intro hy; apply hnc
        have hye : eG u v C gA.nV Q y = none := by
          unfold eG eOption; simp only [Equiv.trans_apply, Equiv.coe_fn_mk, hy, dite_true,
            Equiv.optionCongr_apply, Option.map_none]
        rw [hye]
        cases eG u v C gA.nV Q x
        · exact Or.inl rfl
        · exact Or.inr trivial
      apply hBaseFit.2 (proj x) (proj y)
      rintro (he | ha)
      · apply hnc
        left
        unfold eG eOption
        simp only [Equiv.trans_apply, Equiv.coe_fn_mk, hx0, hy0, dite_false, Equiv.optionCongr_apply,
          Option.map_some]
        congr 1
        simp only [proj, hx0, hy0, dite_false] at he
        exact congrArg (eBase u v C gA.nV Q) he
      · apply hnc
        right
        unfold eG eOption
        simp only [Equiv.trans_apply, Equiv.coe_fn_mk, hx0, hy0, dite_false, Equiv.optionCongr_apply,
          Option.map_some, addUniversal]
        simp only [proj, hx0, hy0, dite_false] at ha
        exact ha
  have hCodeSpec : ∀ i j : Fin gA.nV,
      (∑ q : Fin Q,
        (factorL Q code i.val q.val : ZMod 41) * (factorR gA.nV Q code j.val q.val : ZMod 41)) =
        (matGet M41 i.val j.val : ZMod 41) := by
    intro i j
    simpa [MatData.toMatrix, matGet] using findFactor41_spec gA.nV Q M41 hM41r i j
  have hBaseRank :
      (Matrix.of fun x y : Fin (szBase u v C gA.nV Q) =>
        (matEntryBaseNat u v MD MB LD RD LB RB gA.nV Q M41 code x.val y.val : ZMod 41)).rank ≤ Q' := by
    obtain ⟨Lf, Rf, hfac⟩ :=
      matEntryBaseNat_exists_factor MD MB LD RD LB RB hMD hMB C gA.nV Q M41 code hCodeSpec
    let Lmat : Matrix (Fin (szBase u v C gA.nV Q)) (InnerIdx u v Q b) (ZMod 41) :=
      Matrix.of fun x t => Lf (eBase u v C gA.nV Q x) t
    let Rmat : Matrix (InnerIdx u v Q b) (Fin (szBase u v C gA.nV Q)) (ZMod 41) :=
      Matrix.of fun t y => Rf (eBase u v C gA.nV Q y) t
    have hmul :
        (Matrix.of fun x y : Fin (szBase u v C gA.nV Q) =>
          (matEntryBaseNat u v MD MB LD RD LB RB gA.nV Q M41 code x.val y.val : ZMod 41)) =
        Lmat * Rmat := by
      ext x y
      simp only [Matrix.of_apply, Matrix.mul_apply, Lmat, Rmat]
      exact hfac x y
    rw [hmul]
    calc (Lmat * Rmat).rank ≤ Lmat.rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card (InnerIdx u v Q b) := Matrix.rank_le_card_width Lmat
      _ = Q' := by
        simp [InnerIdx, Q', mul_assoc]
  have hRankLe : (M41'.toMatrix 41 nG).rank ≤ Q' := by
    rw [hM41'_eq]
    exact (Matrix.rank_submatrix_le _ proj proj).trans hBaseRank
  have hRankEq : (M41'.toMatrix 41 nG).rank = Q' := by
    have hle := sec1_theta_le_rank_proved gG.toGraph (M41'.toMatrix 41 nG) hM41'_fit
    rw [hTheta] at hle
    exact le_antisymm hRankLe (by exact_mod_cast hle)
  -- 7. Exact attaining-length equivalence
  have hFullIff : ∀ n, 1 ≤ n → (alpha gG.toGraph n = Q' ^ n ↔ alpha gA.toGraph n = Q ^ n) := by
    intro n _
    rw [hAlpha n]
    exact base_full_iff P gA.toGraph Q b hQ h41 h83 n
  exact ⟨hConn, hQ'5, hM41'_fit, hRankEq, hTheta, hBounds, hFullIff⟩

end ShannonAttain
