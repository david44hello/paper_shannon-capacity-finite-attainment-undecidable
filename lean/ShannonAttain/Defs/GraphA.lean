-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Defs.Core
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Shared Section 3 Definitions for Graph `A` (Proposition 4 & Sections 4–5 Converse)

Defines the reduced-word balls `W_r`, tag alphabet `TagVal`, pair labels, logical letters,
port records, distinct port primes `p_{g,o}`, extra symbols `(a, r)`, the 5 confusability tests,
and the 4 detection rules (with Rule 4 strictly excluding Rules 1–3 change types).

Both `Proposition 4` (forward `Q^n`-code, `𝔽_41`/`𝔽_83` fitting matrices, computability) and
`Sections 4–5 Converse` (averaging, matched permutations, Gram bases, marker projections, unitary
model recovery) share this single definition module.
-/

namespace ShannonAttain.GraphA
@[expose] public section

open Finset Matrix

/-! ## Reduced-word operations and balls `W_r` -/

/-- Inverse of a word in generators and their inverses. -/
def wordInv (w : Word) : Word :=
  w.reverse.map fun l => (l.1, !l.2)

/-- Free product of two words (reduced). -/
def wordMul (u v : Word) : Word :=
  freeReduce (u ++ v)

/-- Check decidably whether a word is freely reduced. -/
def isReducedBool : Word → Bool
  | [] => true
  | [_] => true
  | (g, b) :: (g', b') :: ws => !(g == g' && b == !b') && isReducedBool ((g', b') :: ws)

theorem isReducedBool_iff (w : Word) : isReducedBool w = true ↔ IsReducedWord w := by
  induction w with
  | nil => simp [isReducedBool, IsReducedWord]
  | cons x xs ih =>
    cases xs with
    | nil => simp [isReducedBool, IsReducedWord]
    | cons y ys =>
      rcases x with ⟨g, b⟩; rcases y with ⟨g', b'⟩
      simp only [isReducedBool, IsReducedWord, Bool.and_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq, ih]
      tauto

/-- Enumerate all freely reduced words of length `≤ r` over `d` generators (`0 .. d-1`),
with no duplicates. -/
def wordBallList (d : ℕ) : ℕ → List Word
  | 0 => [[]]
  | r + 1 =>
    let prev := wordBallList d r
    let letters : List (ℕ × Bool) :=
      (List.range d).flatMap fun g => [(g, false), (g, true)]
    let next := prev.flatMap fun w =>
      letters.filterMap fun l =>
        let w' := l :: w
        if isReducedBool w' then some w' else none
    (prev ++ next).eraseDups

/-- Membership in `W_r`: freely reduced words of length `≤ r` with generator indices `< d`. -/
def InWordBall (d r : ℕ) (w : Word) : Prop :=
  IsReducedWord w ∧ w.length ≤ r ∧ ∀ l ∈ w, l.1 < d

instance instDecidableInWordBall (d r : ℕ) (w : Word) : Decidable (InWordBall d r w) :=
  decidable_of_iff (isReducedBool w = true ∧ w.length ≤ r ∧ ∀ l ∈ w, l.1 < d) (by
    simp [InWordBall, isReducedBool_iff])

theorem nil_mem_wordBallList (d r : ℕ) : [] ∈ wordBallList d r := by
  induction r with
  | zero => simp [wordBallList]
  | succ r ih =>
    simp only [wordBallList, List.mem_eraseDups, List.mem_append]
    exact Or.inl ih

theorem eraseDups_nodup {α : Type*} [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup := by
  suffices ∀ (xs acc : List α), acc.Nodup →
      (List.eraseDupsBy.loop (fun x y => x == y) xs acc).Nodup from
    this l [] List.nodup_nil
  intro xs
  induction xs with
  | nil =>
    intro acc hacc
    simpa [List.eraseDupsBy.loop] using hacc
  | cons a as ih =>
    intro acc hacc
    simp only [List.eraseDupsBy.loop]
    split
    · exact ih acc hacc
    · rename_i hnot
      apply ih (a :: acc)
      refine List.nodup_cons.mpr ⟨fun ha => ?_, hacc⟩
      have htrue : (acc.any fun y => a == y) = true :=
        List.any_eq_true.mpr ⟨a, ha, beq_self_eq_true a⟩
      simp [hnot] at htrue

theorem wordBallList_nodup (d r : ℕ) : (wordBallList d r).Nodup := by
  cases r with
  | zero => simp [wordBallList]
  | succ r =>
    simp only [wordBallList]
    exact eraseDups_nodup _

/-- Finite subtype `W_r` of reduced words of length `≤ r` over `d` generators. -/
abbrev WordBall (d r : ℕ) := {w : Word // w ∈ wordBallList d r}

instance (d r : ℕ) : Fintype (WordBall d r) :=
  Fintype.ofList (wordBallList d r).attach (fun x => List.mem_attach _ x)

/-- Tested-word radius `h = max 1 (max_{w ∈ testedWords} |w|)`. -/
def testRadius (t : PermTestData) : ℕ :=
  max 1 (t.testedWords.foldl (fun acc w => max acc w.length) 0)

/-! ## Tag alphabet `{⊥, L} ∪ 𝒜` and pair labels (Section 3) -/

/-- The tag alphabet `{⊥, L} ∪ 𝒜` where `𝒜 = Fin qA` (`qA` prime, additive group mod `qA`). -/
inductive TagVal (qA : ℕ) where
  | blank : TagVal qA
  | markL : TagVal qA
  | elem : Fin qA → TagVal qA
deriving DecidableEq

instance instFintypeTagVal (qA : ℕ) : Fintype (TagVal qA) :=
  Fintype.ofEquiv (Option (Option (Fin qA)))
    { toFun := fun o => match o with
        | none => .blank
        | some none => .markL
        | some (some a) => .elem a
      invFun := fun v => match v with
        | .blank => none
        | .markL => some none
        | .elem a => some (some a)
      left_inv := fun o => by rcases o with _ | (_ | _) <;> rfl
      right_inv := fun v => by cases v <;> rfl }

/-- Two tag fields `(B, C)`. -/
abbrev TagPair (qA : ℕ) := TagVal qA × TagVal qA

/-- Index set `ℐ = (W_h × W_h) ∪ {(w, w) : w ∈ W_{2h}}` as a concrete duplicate-free list. -/
def indexPairsList (t : PermTestData) : List (Word × Word) :=
  let d := t.nGen
  let h := testRadius t
  let wh := wordBallList d h
  let w2h := wordBallList d (2 * h)
  let prod1 := wh.flatMap fun u => wh.map fun v => (u, v)
  let diag2 := w2h.map fun w => (w, w)
  (prod1 ++ diag2).eraseDups

/-- Computable prime `qA` strictly exceeding `2 |W_{2h}| + 2 |ℐ| + 3` via Euclid's `minFac (N! + 1)`. -/
def tagPrime (t : PermTestData) : ℕ :=
  let d := t.nGen
  let h := testRadius t
  let bound := 2 * (wordBallList d (2 * h)).length + 2 * (indexPairsList t).length + 5
  Nat.minFac (Nat.factorial bound + 1)

theorem tagPrime_prime (t : PermTestData) : (tagPrime t).Prime := by
  unfold tagPrime
  apply Nat.minFac_prime
  have := Nat.factorial_pos (2 * (wordBallList t.nGen (2 * testRadius t)).length +
    2 * (indexPairsList t).length + 5)
  omega

theorem tagPrime_gt (t : PermTestData) :
    2 * (wordBallList t.nGen (2 * testRadius t)).length +
      2 * (indexPairsList t).length + 3 < tagPrime t := by
  set bound := 2 * (wordBallList t.nGen (2 * testRadius t)).length +
    2 * (indexPairsList t).length + 5
  have hgt : bound < tagPrime t := by
    by_contra hle
    push Not at hle
    have hprime : (tagPrime t).Prime := tagPrime_prime t
    have hdvd1 : tagPrime t ∣ Nat.factorial bound := Nat.dvd_factorial hprime.pos hle
    have hdvd2 : tagPrime t ∣ Nat.factorial bound + 1 := Nat.minFac_dvd _
    have hdvd1' : tagPrime t ∣ 1 := (Nat.dvd_add_right hdvd1).mp hdvd2
    exact hprime.not_dvd_one hdvd1'
  omega

instance instNeZeroTagPrime (t : PermTestData) : NeZero (tagPrime t) :=
  ⟨(tagPrime_prime t).ne_zero⟩

instance instFactTagPrime (t : PermTestData) : Fact (tagPrime t).Prime :=
  ⟨tagPrime_prime t⟩

/-- Reserved element `D = 0 ∈ Fin (tagPrime t)`. -/
def tagD (t : PermTestData) : Fin (tagPrime t) := ⟨0, (tagPrime_prime t).pos⟩

/-- Reserved elements `a_{uv}, b_{uv} ∈ 𝒜 \ {D}` for the `k`-th pair in `indexPairsList t`. -/
def tagA (t : PermTestData) (k : ℕ) : Fin (tagPrime t) :=
  ⟨(2 * k + 1) % tagPrime t, Nat.mod_lt _ (tagPrime_prime t).pos⟩
def tagB (t : PermTestData) (k : ℕ) : Fin (tagPrime t) :=
  ⟨(2 * k + 2) % tagPrime t, Nat.mod_lt _ (tagPrime_prime t).pos⟩

/-- Pair label for distinct `x, y ∈ Fin (tagPrime t)`: returns the unique `w ∈ W_{2h}`
whose reserved difference `±(idx + 1) (mod qA)` matches `x - y`, or `[]` (`e`) otherwise. -/
def pairLabel (t : PermTestData) (x y : Fin (tagPrime t)) : Word :=
  let q := tagPrime t
  let w2h := wordBallList t.nGen (2 * testRadius t)
  let dxy := (x.val + q - y.val) % q
  let dyx := (y.val + q - x.val) % q
  match (List.range w2h.length).find? fun m =>
      dxy == (m + 1) % q || dyx == (m + 1) % q with
  | some m => w2h.getD m []
  | none => []

/-! ## Logical letters and port records (Section 3) -/

/-- Number of colors: `|W_{12h+2}| + 1`. -/
def numColors (t : PermTestData) : ℕ :=
  (wordBallList t.nGen (12 * testRadius t + 2)).length + 1

/-- A label on one word position: `(color, (B, C))`. -/
abbrev SiteLabel (t : PermTestData) := Fin (numColors t) × TagPair (tagPrime t)

/-- A logical letter labels `W_{6h+1}` by `(color, tagB, tagC)` such that equal colors have
equal tags and the root return bits pass `t`. -/
structure LogicalLetter (t : PermTestData) where
  label : WordBall t.nGen (6 * testRadius t + 1) → SiteLabel t
  eq_color_tag : ∀ u v, (label u).1 = (label v).1 → (label u).2 = (label v).2
  root_pass :
    let e0 : WordBall t.nGen (6 * testRadius t + 1) := ⟨[], nil_mem_wordBallList _ _⟩
    t.eval (t.testedWords.map fun w =>
      if hw : w ∈ wordBallList t.nGen (6 * testRadius t + 1)
      then decide ((label ⟨w, hw⟩).1 = (label e0).1)
      else false) = true

noncomputable instance instDecidableEqLogicalLetter (t : PermTestData) :
    DecidableEq (LogicalLetter t) := Classical.decEq _

/-- Lookup label at any word `w` in a `LogicalLetter` (defaults to blank at root if outside ball). -/
def LogicalLetter.atWord {t : PermTestData} (L : LogicalLetter t) (w : Word) : SiteLabel t :=
  if hw : w ∈ wordBallList t.nGen (6 * testRadius t + 1) then L.label ⟨w, hw⟩
  else L.label ⟨[], nil_mem_wordBallList _ _⟩

def LogicalLetter.centralTag {t : PermTestData} (L : LogicalLetter t) : TagPair (tagPrime t) :=
  (L.label ⟨[], nil_mem_wordBallList _ _⟩).2

/-! ## Port records, port primes `p_{g,o}`, and full letters -/

/-- A port record consists of two `W_{6h}` balls (at `e, g` for outgoing, or `g⁻¹, e` for incoming). -/
abbrev PortRecord (t : PermTestData) :=
  (WordBall t.nGen (6 * testRadius t) → SiteLabel t) ×
  (WordBall t.nGen (6 * testRadius t) → SiteLabel t)

/-- Outgoing port record of a logical letter `L` for generator `g`: balls of radius `6h` at `e` and `g`. -/
def LogicalLetter.outRecord {t : PermTestData} (L : LogicalLetter t) (g : Fin t.nGen) :
    PortRecord t :=
  (fun v => L.atWord v.1, fun v => L.atWord (wordMul [(g.val, false)] v.1))

/-- Incoming port record of a logical letter `L` for generator `g`: balls of radius `6h` at `g⁻¹` and `e`. -/
def LogicalLetter.incRecord {t : PermTestData} (L : LogicalLetter t) (g : Fin t.nGen) :
    PortRecord t :=
  (fun v => L.atWord (wordMul [(g.val, true)] v.1), fun v => L.atWord v.1)

/-- Detection predicates on two `SiteLabel` maps over `W_{2h}` (Section 3, Rules 1–4). -/
def isUnorderedPair {α : Type*} [DecidableEq α] (a b x y : α) : Bool :=
  (x == a && y == b) || (x == b && y == a)

def isBlank {qA : ℕ} : TagVal qA → Bool
  | .blank => true
  | _ => false

/-- Check whether `(u, v)` is a `Rule 1` pair labeled `w` within `𝒜`. -/
def rule1Pair (t : PermTestData) (w : Word) (u v : TagVal (tagPrime t)) : Bool :=
  match u, v with
  | .elem a, .elem b => a != b && pairLabel t a b == w
  | _, _ => false

/-- Complete detection test `hasDetection` on two logical-letter views over `W_{2h}` (Section 3,
Rules 1–4, with Rule 4 strictly excluding changes within `𝒜` and conditional types of Rules 2–3). -/
def hasDetection (t : PermTestData) (bX cX bY cY : Word → TagVal (tagPrime t)) : Bool :=
  let w2h := wordBallList t.nGen (2 * testRadius t)
  let pairs := indexPairsList t
  -- Rule 1: at every w ∈ W_{2h}, distinct elements of 𝒜 forming a pair labeled w
  let r1 := w2h.any fun w => rule1Pair t w (bX w) (bY w) || rule1Pair t w (cX w) (cY w)
  -- Rule 2: {⊥, a_uv} in B at e, {⊥, b_uv} in C at e, and joint at (u, v)
  let oppPair (a b x1 y1 x2 y2 : TagVal (tagPrime t)) : Bool :=
    (x1 == .blank && y1 == a && x2 == b && y2 == .blank) ||
    (x1 == a && y1 == .blank && x2 == .blank && y2 == b)
  let r2 := (List.range pairs.length).any fun k =>
    let uv := pairs.getD k ([], [])
    let u := uv.1; let v := uv.2
    let s := wordMul (wordInv u) v
    let sinv := wordInv s
    let a := TagVal.elem (tagA t k)
    let b := TagVal.elem (tagB t k)
    let bChgE := isUnorderedPair .blank a (bX []) (bY [])
    let cChgE := isUnorderedPair .blank b (cX []) (cY [])
    let cMatchS := oppPair a b (bX []) (bY []) (cX s) (cY s)
    let bMatchSinv := oppPair b a (cX []) (cY []) (bX sinv) (bY sinv)
    let jointUV := oppPair a b (bX u) (bY u) (cX v) (cY v)
    (bChgE && !cMatchS) || (cChgE && !bMatchSinv) || jointUV
  -- Rule 3: {⊥, L} and {D, L} in either field at e
  let tagDVal : TagVal (tagPrime t) := .elem (tagD t)
  let bBlankL := isUnorderedPair .blank .markL (bX []) (bY [])
  let cBlankL := isUnorderedPair .blank .markL (cX []) (cY [])
  let bDL := isUnorderedPair tagDVal .markL (bX []) (bY [])
  let cDL := isUnorderedPair tagDVal .markL (cX []) (cY [])
  let cHasBlankD := w2h.any fun w => isUnorderedPair .blank tagDVal (cX w) (cY w)
  let bHasBlankD := w2h.any fun w => isUnorderedPair .blank tagDVal (bX w) (bY w)
  let cHasBlankNonblank := w2h.any fun w => isBlank (cX w) != isBlank (cY w)
  let bHasBlankNonblank := w2h.any fun w => isBlank (bX w) != isBlank (bY w)
  let r3 :=
    (bBlankL && !cHasBlankD) || (cBlankL && !bHasBlankD) ||
    (bDL && !cHasBlankNonblank) || (cDL && !bHasBlankNonblank)
  -- Rule 4: residual central changes excluding within-𝒜 and Rules 2–3 conditional types
  let bothInA (x y : TagVal (tagPrime t)) : Bool :=
    match x, y with | .elem _, .elem _ => true | _, _ => false
  let isRule2B := (List.range pairs.length).any fun k =>
    isUnorderedPair .blank (.elem (tagA t k)) (bX []) (bY [])
  let isRule2C := (List.range pairs.length).any fun k =>
    isUnorderedPair .blank (.elem (tagB t k)) (cX []) (cY [])
  let r4B := (bX [] != bY []) && !bothInA (bX []) (bY []) && !isRule2B && !bBlankL && !bDL
  let r4C := (cX [] != cY []) && !bothInA (cX []) (cY []) && !isRule2C && !cBlankL && !cDL
  r1 || r2 || r3 || r4B || r4C

/-! ## Extra data (`p_{g,o}`, `W(g)`, `D_0`, `Q`), 5 confusability tests, and graph `A` -/

/-- Canonical computable bijection `TagVal qA ≃ Fin (qA + 2)`. -/
def tagValEquivFin (qA : ℕ) : TagVal qA ≃ Fin (qA + 2) where
  toFun
    | .blank => ⟨0, by omega⟩
    | .markL => ⟨1, by omega⟩
    | .elem a => ⟨a.val + 2, by omega⟩
  invFun i :=
    match i.val, i.isLt with
    | 0, _ => .blank
    | 1, _ => .markL
    | k + 2, hk => .elem ⟨k, by omega⟩
  left_inv x := by
    cases x with
    | blank => rfl
    | markL => rfl
    | elem a => rfl
  right_inv i := by
    rcases i with ⟨v, hv⟩
    match v with
    | 0 => rfl
    | 1 => rfl
    | k + 2 => rfl

/-- Cardinality of `SiteLabel t`. -/
def siteLabelCard (t : PermTestData) : ℕ :=
  numColors t * ((tagPrime t + 2) * (tagPrime t + 2))

theorem siteLabelCard_pos (t : PermTestData) : 0 < siteLabelCard t := by
  unfold siteLabelCard numColors
  positivity

/-- Canonical computable bijection `SiteLabel t ≃ Fin (siteLabelCard t)`. -/
def siteLabelEquivFin (t : PermTestData) : SiteLabel t ≃ Fin (siteLabelCard t) :=
  (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.prodCongr (tagValEquivFin (tagPrime t)) (tagValEquivFin (tagPrime t))).trans
      finProdFinEquiv)).trans finProdFinEquiv

/-- Canonical computable bijection `WordBall d r ≃ Fin (wordBallList d r).length`. -/
def wordBallEquivFin (d r : ℕ) : WordBall d r ≃ Fin (wordBallList d r).length where
  toFun w := ⟨(wordBallList d r).idxOf w.1, List.idxOf_lt_length_iff.mpr w.2⟩
  invFun i := ⟨(wordBallList d r)[i.val], List.getElem_mem i.isLt⟩
  left_inv w := Subtype.ext (List.getElem_idxOf _)
  right_inv i := Fin.ext ((wordBallList_nodup d r).idxOf_getElem i.val i.isLt)

/-- Base-`S` encoding of `f : Fin L → Fin S` as an integer in `[0, S^L)`. -/
def funFinEncode (L S : ℕ) (f : Fin L → Fin S) : ℕ :=
  ∑ j : Fin L, (f j).val * S ^ j.val

theorem funFinEncode_lt (L S : ℕ) (f : Fin L → Fin S) : funFinEncode L S f < S ^ L := by
  induction L with
  | zero => simp [funFinEncode]
  | succ L ih =>
    have hsplit : funFinEncode (L + 1) S f =
        (f 0).val + S * funFinEncode L S (fun j => f j.succ) := by
      unfold funFinEncode
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', ← mul_assoc,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsplit, pow_succ']
    have h0 : (f 0).val < S := (f 0).isLt
    have h1 : funFinEncode L S (fun j => f j.succ) < S ^ L := ih _
    nlinarith

theorem funFinDecode_encode (L S : ℕ) (f : Fin L → Fin S) (j : Fin L) :
    (funFinEncode L S f / S ^ j.val) % S = (f j).val := by
  induction L with
  | zero => exact j.elim0
  | succ L ih =>
    have hS : 0 < S := Nat.zero_lt_of_lt (f j).isLt
    have hsplit : funFinEncode (L + 1) S f =
        (f 0).val + S * funFinEncode L S (fun i => f i.succ) := by
      unfold funFinEncode
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', ← mul_assoc,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsplit]
    refine Fin.cases ?_ ?_ j
    · simp only [Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (f 0).isLt]
    · intro i
      simp only [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_left _ _ hS, Nat.div_eq_of_lt (f 0).isLt, zero_add]
      exact ih (fun k => f k.succ) i

theorem funFinEncode_decode (L S : ℕ) (hS : 0 < S) (k : ℕ) (hk : k < S ^ L) :
    funFinEncode L S (fun j : Fin L => ⟨(k / S ^ j.val) % S, Nat.mod_lt _ hS⟩) = k := by
  induction L generalizing k with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hk
    simp [funFinEncode, hk]
  | succ L ih =>
    have hsplit : funFinEncode (L + 1) S
        (fun j : Fin (L + 1) => ⟨(k / S ^ j.val) % S, Nat.mod_lt _ hS⟩) =
        k % S + S * funFinEncode L S
          (fun j : Fin L => ⟨((k / S) / S ^ j.val) % S, Nat.mod_lt _ hS⟩) := by
      unfold funFinEncode
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ, pow_succ',
        ← Nat.div_div_eq_div_mul, ← mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsplit]
    have hdiv : k / S < S ^ L := by
      rw [Nat.div_lt_iff_lt_mul hS]
      simpa [pow_succ, mul_comm] using hk
    rw [ih (k / S) hdiv, Nat.mod_add_div]

/-- Canonical computable bijection `(Fin L → Fin S) ≃ Fin (S ^ L)` for `0 < S`. -/
def funFinEquivFin (L S : ℕ) (hS : 0 < S) : (Fin L → Fin S) ≃ Fin (S ^ L) where
  toFun f := ⟨funFinEncode L S f, funFinEncode_lt L S f⟩
  invFun k j := ⟨(k.val / S ^ j.val) % S, Nat.mod_lt _ hS⟩
  left_inv f := funext fun j => Fin.ext (funFinDecode_encode L S f j)
  right_inv k := Fin.ext (funFinEncode_decode L S hS k.val k.isLt)

/-- Cardinality of one radius-`6h` ball map and of `PortRecord t`. -/
def portRecordHalfCard (t : PermTestData) : ℕ :=
  siteLabelCard t ^ (wordBallList t.nGen (6 * testRadius t)).length

def portRecordCard (t : PermTestData) : ℕ :=
  portRecordHalfCard t * portRecordHalfCard t

/-- Canonical computable bijection `PortRecord t ≃ Fin (portRecordCard t)`. -/
def portRecordEquivFin (t : PermTestData) : PortRecord t ≃ Fin (portRecordCard t) :=
  let halfEquiv : (WordBall t.nGen (6 * testRadius t) → SiteLabel t) ≃ Fin (portRecordHalfCard t) :=
    (Equiv.arrowCongr (wordBallEquivFin t.nGen (6 * testRadius t)) (siteLabelEquivFin t)).trans
      (funFinEquivFin _ _ (siteLabelCard_pos t))
  (Equiv.prodCongr halfEquiv halfEquiv).trans finProdFinEquiv

theorem card_portRecord (t : PermTestData) : Fintype.card (PortRecord t) = portRecordCard t := by
  rw [Fintype.card_congr (portRecordEquivFin t), Fintype.card_fin]

/-- Canonical enumeration index of `PortRecord t` (backed by the computable `portRecordEquivFin t`,
so `permTestToGraphData` matches `portPrime` identically). -/
noncomputable def portRecordIdx (t : PermTestData) : PortRecord t ≃ Fin (Fintype.card (PortRecord t)) :=
  (portRecordEquivFin t).trans (finCongr (card_portRecord t).symm)

theorem portRecordIdx_val (t : PermTestData) (o : PortRecord t) :
    (portRecordIdx t o).val = (portRecordEquivFin t o).val := rfl

/-- Distinct prime `p_{g,o}` assigned to each pair `(g, o) : Fin t.nGen × PortRecord t`. -/
noncomputable def portPrime (t : PermTestData) (g : Fin t.nGen) (o : PortRecord t) : ℕ :=
  Nat.nth Nat.Prime (g.val * Fintype.card (PortRecord t) + (portRecordIdx t o).val)

theorem portPrime_prime (t : PermTestData) (g : Fin t.nGen) (o : PortRecord t) :
    (portPrime t g o).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

theorem portPrime_injective (t : PermTestData) :
    Function.Injective (fun p : Fin t.nGen × PortRecord t => portPrime t p.1 p.2) := by
  intro ⟨g₁, o₁⟩ ⟨g₂, o₂⟩ h
  have hidx := Nat.nth_injective Nat.infinite_setOfPred_prime h
  set K := Fintype.card (PortRecord t)
  have ho₁ : (portRecordIdx t o₁).val < K := (portRecordIdx t o₁).isLt
  have ho₂ : (portRecordIdx t o₂).val < K := (portRecordIdx t o₂).isLt
  have hK : 0 < K := Nat.zero_lt_of_lt ho₁
  have hidx' : g₁.val * K + (portRecordIdx t o₁).val = g₂.val * K + (portRecordIdx t o₂).val := hidx
  have hg : g₁.val = g₂.val := by
    have h1 := congrArg (· / K) hidx'
    rw [mul_comm g₁.val K, mul_comm g₂.val K,
        Nat.mul_add_div hK, Nat.div_eq_of_lt ho₁, add_zero,
        Nat.mul_add_div hK, Nat.div_eq_of_lt ho₂, add_zero] at h1
    exact h1
  have ho : (portRecordIdx t o₁).val = (portRecordIdx t o₂).val := by
    have h2 := congrArg (· % K) hidx'
    rw [mul_comm g₁.val K, mul_comm g₂.val K,
        Nat.mul_add_mod, Nat.mod_eq_of_lt ho₁,
        Nat.mul_add_mod, Nat.mod_eq_of_lt ho₂] at h2
    exact h2
  exact Prod.ext (Fin.ext hg) ((portRecordIdx t).injective (Fin.ext ho))

/-- `W(g) = ∏_o p_{g,o}` (Section 3). -/
noncomputable def Wg (t : PermTestData) (g : Fin t.nGen) : ℕ :=
  ∏ o : PortRecord t, portPrime t g o

theorem Wg_pos (t : PermTestData) (g : Fin t.nGen) : 0 < Wg t g :=
  Finset.prod_pos fun o _ => (portPrime_prime t g o).pos

theorem portPrime_dvd_Wg (t : PermTestData) (g : Fin t.nGen) (o : PortRecord t) :
    portPrime t g o ∣ Wg t g :=
  Finset.dvd_prod_of_mem _ (Finset.mem_univ o)

/-- First coordinate of `a ∈ Fin (W(g))` at record `o`: `a % p_{g,o} ∈ Fin p_{g,o}`. -/
noncomputable def firstCoord (t : PermTestData) (g : Fin t.nGen) (o : PortRecord t)
    (a : Fin (Wg t g)) : ℕ :=
  a.val % portPrime t g o

/-- Second coordinate of `a ∈ Fin (W(g))` at record `o`: `a / p_{g,o} ∈ Fin (W(g) / p_{g,o})`. -/
noncomputable def secondCoord (t : PermTestData) (g : Fin t.nGen) (o : PortRecord t)
    (a : Fin (Wg t g)) : ℕ :=
  a.val / portPrime t g o

/-- Type of port triples `z = (g, o, a)` passed to Lemma 3. -/
abbrev PortZ (t : PermTestData) := Σ g : Fin t.nGen, PortRecord t × Fin (Wg t g)

noncomputable instance instFintypePortRecord (t : PermTestData) : Fintype (PortRecord t) := by
  classical
  exact @instFintypeProd _ _ Pi.instFintype Pi.instFintype

/-- A full vertex of graph `A` given switching data `sw : SwitchData` on `Fin (card (PortZ t))`:
a logical letter `L` plus outgoing/incoming extra symbols `(a, r)` at every generator `g`. -/
structure FullLetter (t : PermTestData) (R : ℕ) where
  L : LogicalLetter t
  outA : ∀ g : Fin t.nGen, Fin (Wg t g)
  incA : ∀ g : Fin t.nGen, Fin (Wg t g)
  outR : Fin t.nGen → Fin R
  incR : Fin t.nGen → Fin R

noncomputable instance instDecidableEqFullLetter (t : PermTestData) (R : ℕ) :
    DecidableEq (FullLetter t R) := Classical.decEq _

noncomputable instance instFintypeLogicalLetter (t : PermTestData) : Fintype (LogicalLetter t) := by
  classical
  exact Fintype.ofEquiv
    { f : WordBall t.nGen (6 * testRadius t + 1) → SiteLabel t //
        (∀ u v, (f u).1 = (f v).1 → (f u).2 = (f v).2) ∧
        t.eval (t.testedWords.map fun w =>
          if hw : w ∈ wordBallList t.nGen (6 * testRadius t + 1)
          then decide ((f ⟨w, hw⟩).1 = (f ⟨[], nil_mem_wordBallList _ _⟩).1)
          else false) = true }
    { toFun := fun s => ⟨s.1, s.2.1, s.2.2⟩
      invFun := fun L => ⟨L.label, L.eq_color_tag, L.root_pass⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

noncomputable instance instFintypeFullLetter (t : PermTestData) (R : ℕ) :
    Fintype (FullLetter t R) := by
  classical
  exact Fintype.ofEquiv
    (LogicalLetter t × (∀ g : Fin t.nGen, Fin (Wg t g)) × (∀ g : Fin t.nGen, Fin (Wg t g)) ×
      (Fin t.nGen → Fin R) × (Fin t.nGen → Fin R))
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
      invFun := fun x => (x.L, x.outA, x.incA, x.outR, x.incR)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- `D_0 = R^d * ∏_{g ∈ S} W(g)` and `Q = N * D_0` (Section 3). -/
noncomputable def D0 (t : PermTestData) (R : ℕ) : ℕ :=
  R ^ t.nGen * ∏ g : Fin t.nGen, Wg t g

noncomputable def QParam (t : PermTestData) (R : ℕ) : ℕ :=
  Fintype.card (TagPair (tagPrime t)) * D0 t R

/-- Given `sw : SwitchData` valid for `nZ = max 1 (card (PortZ t))` and an enumeration
`eZ : PortZ t ≃ Fin (card (PortZ t))`, test whether all ports pass field `k : Fin 5`. -/
noncomputable def portsPass (t : PermTestData) (sw : SwitchData)
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t)))
    (k : Fin 5) (x y : FullLetter t sw.R) : Prop :=
  let nZ := max 1 (Fintype.card (PortZ t))
  ∀ g : Fin t.nGen,
    let zxOut : Fin nZ := ⟨(eZ ⟨g, x.L.outRecord g, x.outA g⟩).val,
      lt_of_lt_of_le (eZ _).isLt (le_max_right _ _)⟩
    let zyOut : Fin nZ := ⟨(eZ ⟨g, y.L.outRecord g, y.outA g⟩).val,
      lt_of_lt_of_le (eZ _).isLt (le_max_right _ _)⟩
    let zxInc : Fin nZ := ⟨(eZ ⟨g, x.L.incRecord g, x.incA g⟩).val,
      lt_of_lt_of_le (eZ _).isLt (le_max_right _ _)⟩
    let zyInc : Fin nZ := ⟨(eZ ⟨g, y.L.incRecord g, y.incA g⟩).val,
      lt_of_lt_of_le (eZ _).isLt (le_max_right _ _)⟩
    sw.outPass nZ k (zxOut, x.outR g) (zyOut, y.outR g) ∧
    sw.incPass nZ k (zxInc, x.incR g) (zyInc, y.incR g)

/-- The five confusability tests of Section 3 (`test1` = 41, `test2` = 83, `test3` = 53,
`test4` = 71, `test5` = ℝ). -/
noncomputable def test1 (t : PermTestData) (sw : SwitchData)
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))) (x y : FullLetter t sw.R) : Prop :=
  portsPass t sw eZ 0 x y ∧ x.L.centralTag = y.L.centralTag ∧ x.outA = y.outA

noncomputable def test2 (t : PermTestData) (sw : SwitchData)
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))) (x y : FullLetter t sw.R) : Prop :=
  portsPass t sw eZ 3 x y ∧ x.L.centralTag = y.L.centralTag ∧ x.outA = y.outA

noncomputable def test3 (t : PermTestData) (sw : SwitchData)
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))) (x y : FullLetter t sw.R) : Prop :=
  portsPass t sw eZ 1 x y ∧ x.L.centralTag = y.L.centralTag ∧
    (∀ g : Fin t.nGen, x.L.outRecord g = y.L.outRecord g →
      firstCoord t g (x.L.outRecord g) (x.outA g) = firstCoord t g (y.L.outRecord g) (y.outA g)) ∧
    (∀ g : Fin t.nGen, x.L.incRecord g = y.L.incRecord g →
      secondCoord t g (x.L.incRecord g) (x.incA g) = secondCoord t g (y.L.incRecord g) (y.incA g))

noncomputable def test4 (t : PermTestData) (sw : SwitchData)
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))) (x y : FullLetter t sw.R) : Prop :=
  portsPass t sw eZ 2 x y ∧ x.L.centralTag = y.L.centralTag ∧
    (∀ g : Fin t.nGen, x.L.outRecord g = y.L.outRecord g →
      secondCoord t g (x.L.outRecord g) (x.outA g) = secondCoord t g (y.L.outRecord g) (y.outA g)) ∧
    (∀ g : Fin t.nGen, x.L.incRecord g = y.L.incRecord g →
      firstCoord t g (x.L.incRecord g) (x.incA g) = firstCoord t g (y.L.incRecord g) (y.incA g))

noncomputable def test5 (t : PermTestData) (sw : SwitchData)
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))) (x y : FullLetter t sw.R) : Prop :=
  portsPass t sw eZ 4 x y ∧ x.outA = y.outA ∧
    hasDetection t (fun w => (x.L.atWord w).2.1) (fun w => (x.L.atWord w).2.2)
                   (fun w => (y.L.atWord w).2.1) (fun w => (y.L.atWord w).2.2) = false

/-- The confusability graph `A` on `FullLetter t sw.R` (Section 3): two distinct letters are
adjacent iff they pass at least one of the five tests (symmetrized to make `SimpleGraph.symm`
immediate; all five tests are themselves symmetric when `sw.Valid`). -/
noncomputable def graphA (t : PermTestData) (sw : SwitchData)
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))) : SimpleGraph (FullLetter t sw.R) where
  Adj x y := x ≠ y ∧
    ((test1 t sw eZ x y ∨ test2 t sw eZ x y ∨ test3 t sw eZ x y ∨
      test4 t sw eZ x y ∨ test5 t sw eZ x y) ∨
     (test1 t sw eZ y x ∨ test2 t sw eZ y x ∨ test3 t sw eZ y x ∨
      test4 t sw eZ y x ∨ test5 t sw eZ y x))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

end
end ShannonAttain.GraphA
