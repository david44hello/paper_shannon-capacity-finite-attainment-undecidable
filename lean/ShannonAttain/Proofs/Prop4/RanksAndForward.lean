-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Defs.GraphA
public import ShannonAttain.Proofs.Fitting
public import Mathlib.Computability.Primrec.List

/-!
# Proposition 4: Fitting Matrices (`𝔽_41`, `𝔽_83`), Forward `Q^n`-Code, and Computable Serialization

Proves Proposition 4 (Section 3 of the paper) on top of `ShannonAttain.Defs.GraphA`:
1. Symmetry of all five confusability tests and explicit fitting matrices `fitMat41`, `fitMat83`
   of rank `≤ QParam t sw.R`, plus the fixed-central-tag rank bound `≤ D0 t sw.R` needed by Section 4.
2. Forward `Q^n`-code construction (`prop4_forward_code`): any perfect finite right action of `t`
   on `n > 0` points yields `Nonempty (LogicalLetter t)` and `alpha (graphA t sw eZ) n = (QParam t sw.R) ^ n`.
3. Computable concrete serialization `permTestToGraphData` from `PermTestData` to
   `GraphData × ℕ × MatData × MatData` (given any computable valid `swFn : ℕ → SwitchData`).
-/

namespace ShannonAttain.Prop4
@[expose] public section

open Finset Matrix ShannonAttain ShannonAttain.GraphA

/-! ## Section 1: Port indices, detection helpers, and symmetry of the five confusability tests -/

/-- Outgoing port `Z`-index for letter `x` at generator `g`. -/
noncomputable def portZOut (t : PermTestData) (sw : SwitchData)
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t)))
    (x : FullLetter t sw.R) (g : Fin t.nGen) : Fin (max 1 (Fintype.card (PortZ t))) :=
  ⟨(eZ ⟨g, x.L.outRecord g, x.outA g⟩).val,
    lt_of_lt_of_le (eZ _).isLt (le_max_right _ _)⟩

/-- Incoming port `Z`-index for letter `x` at generator `g`. -/
noncomputable def portZInc (t : PermTestData) (sw : SwitchData)
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t)))
    (x : FullLetter t sw.R) (g : Fin t.nGen) : Fin (max 1 (Fintype.card (PortZ t))) :=
  ⟨(eZ ⟨g, x.L.incRecord g, x.incA g⟩).val,
    lt_of_lt_of_le (eZ _).isLt (le_max_right _ _)⟩

private theorem beq_symm' {α : Type*} [DecidableEq α] (x y : α) : (x == y) = (y == x) := by
  by_cases h : x = y
  · subst h; simp
  · have h' : y ≠ x := Ne.symm h
    simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h']

private theorem bne_symm' {α : Type*} [DecidableEq α] (x y : α) : (x != y) = (y != x) := by
  simp [bne, beq_symm']

theorem isUnorderedPair_eq_true_iff {α : Type*} [DecidableEq α] (a b x y : α) :
    isUnorderedPair a b x y = true ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  simp [isUnorderedPair]

theorem isUnorderedPair_symm {α : Type*} [DecidableEq α] (a b x y : α) :
    isUnorderedPair a b x y = isUnorderedPair a b y x := by
  cases h : isUnorderedPair a b x y <;> cases h' : isUnorderedPair a b y x
  · rfl
  · rw [isUnorderedPair_eq_true_iff] at h'
    have : isUnorderedPair a b x y = true := (isUnorderedPair_eq_true_iff _ _ _ _).mpr
      (by rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩)
    rw [h] at this; exact absurd this (by decide)
  · rw [isUnorderedPair_eq_true_iff] at h
    have : isUnorderedPair a b y x = true := (isUnorderedPair_eq_true_iff _ _ _ _).mpr
      (by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩)
    rw [h'] at this; exact absurd this (by decide)
  · rfl

private theorem list_any_congr_mem {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.any_cons]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem pairLabel_symm (t : PermTestData) (a b : Fin (tagPrime t)) :
    pairLabel t a b = pairLabel t b a := by
  unfold pairLabel
  dsimp only
  have hp : (fun m =>
      ((a.val + tagPrime t - b.val) % tagPrime t == (m + 1) % tagPrime t) ||
      ((b.val + tagPrime t - a.val) % tagPrime t == (m + 1) % tagPrime t)) =
      (fun m =>
      ((b.val + tagPrime t - a.val) % tagPrime t == (m + 1) % tagPrime t) ||
      ((a.val + tagPrime t - b.val) % tagPrime t == (m + 1) % tagPrime t)) :=
    funext fun m => Bool.or_comm _ _
  rw [hp]

theorem rule1Pair_symm (t : PermTestData) (w : Word) (u v : TagVal (tagPrime t)) :
    rule1Pair t w u v = rule1Pair t w v u := by
  cases u <;> cases v <;> simp only [rule1Pair]
  rename_i a b
  rw [pairLabel_symm t a b, bne_symm']

private theorem oppPair_symm {qA : ℕ} (a b x1 y1 x2 y2 : TagVal qA) :
    ((x1 == .blank && y1 == a && x2 == b && y2 == .blank) ||
     (x1 == a && y1 == .blank && x2 == .blank && y2 == b)) =
    ((y1 == .blank && x1 == a && y2 == b && x2 == .blank) ||
     (y1 == a && x1 == .blank && y2 == .blank && x2 == b)) := by
  rw [Bool.or_comm]
  congr 1 <;> simp only [Bool.and_assoc] <;>
    cases (x1 == .blank) <;> cases (y1 == a) <;> cases (x2 == b) <;> cases (y2 == .blank) <;>
    cases (x1 == a) <;> cases (y1 == .blank) <;> cases (x2 == .blank) <;> cases (y2 == b) <;> rfl

theorem hasDetection_symm (t : PermTestData) (bX cX bY cY : Word → TagVal (tagPrime t)) :
    hasDetection t bX cX bY cY = hasDetection t bY cY bX cX := by
  unfold hasDetection
  dsimp only
  have hr1 : (wordBallList t.nGen (2 * testRadius t)).any
      (fun w => rule1Pair t w (bX w) (bY w) || rule1Pair t w (cX w) (cY w)) =
      (wordBallList t.nGen (2 * testRadius t)).any
      (fun w => rule1Pair t w (bY w) (bX w) || rule1Pair t w (cY w) (cX w)) := by
    congr 1; funext w
    rw [rule1Pair_symm t w (bX w) (bY w), rule1Pair_symm t w (cX w) (cY w)]
  have hr2 : (List.range (indexPairsList t).length).any (fun k =>
      let uv := (indexPairsList t).getD k ([], [])
      let u := uv.1; let v := uv.2
      let s := wordMul (wordInv u) v
      let sinv := wordInv s
      let a := TagVal.elem (tagA t k)
      let b := TagVal.elem (tagB t k)
      (isUnorderedPair .blank a (bX []) (bY []) &&
        !((bX [] == .blank && bY [] == a && cX s == b && cY s == .blank) ||
          (bX [] == a && bY [] == .blank && cX s == .blank && cY s == b))) ||
      (isUnorderedPair .blank b (cX []) (cY []) &&
        !((cX [] == .blank && cY [] == b && bX sinv == a && bY sinv == .blank) ||
          (cX [] == b && cY [] == .blank && bX sinv == .blank && bY sinv == a))) ||
      ((bX u == .blank && bY u == a && cX v == b && cY v == .blank) ||
       (bX u == a && bY u == .blank && cX v == .blank && cY v == b))) =
      (List.range (indexPairsList t).length).any (fun k =>
      let uv := (indexPairsList t).getD k ([], [])
      let u := uv.1; let v := uv.2
      let s := wordMul (wordInv u) v
      let sinv := wordInv s
      let a := TagVal.elem (tagA t k)
      let b := TagVal.elem (tagB t k)
      (isUnorderedPair .blank a (bY []) (bX []) &&
        !((bY [] == .blank && bX [] == a && cY s == b && cX s == .blank) ||
          (bY [] == a && bX [] == .blank && cY s == .blank && cX s == b))) ||
      (isUnorderedPair .blank b (cY []) (cX []) &&
        !((cY [] == .blank && cX [] == b && bY sinv == a && bX sinv == .blank) ||
          (cY [] == b && cX [] == .blank && bY sinv == .blank && bX sinv == a))) ||
      ((bY u == .blank && bX u == a && cY v == b && cX v == .blank) ||
       (bY u == a && bX u == .blank && cY v == .blank && cX v == b))) := by
    congr 1; funext k; dsimp only
    rw [isUnorderedPair_symm .blank (TagVal.elem (tagA t k)) (bX []) (bY []),
        isUnorderedPair_symm .blank (TagVal.elem (tagB t k)) (cX []) (cY []),
        oppPair_symm (TagVal.elem (tagA t k)) (TagVal.elem (tagB t k)) (bX []) (bY []) (cX _) (cY _),
        oppPair_symm (TagVal.elem (tagB t k)) (TagVal.elem (tagA t k)) (cX []) (cY []) (bX _) (bY _),
        oppPair_symm (TagVal.elem (tagA t k)) (TagVal.elem (tagB t k)) (bX _) (bY _) (cX _) (cY _)]
  have hbnb : ∀ (f g : Word → TagVal (tagPrime t)),
      (wordBallList t.nGen (2 * testRadius t)).any (fun w => isBlank (f w) != isBlank (g w)) =
      (wordBallList t.nGen (2 * testRadius t)).any (fun w => isBlank (g w) != isBlank (f w)) := by
    intro f g; congr 1; funext w; exact bne_symm' _ _
  have hbd : ∀ (f g : Word → TagVal (tagPrime t)),
      (wordBallList t.nGen (2 * testRadius t)).any
        (fun w => isUnorderedPair .blank (.elem (tagD t)) (f w) (g w)) =
      (wordBallList t.nGen (2 * testRadius t)).any
        (fun w => isUnorderedPair .blank (.elem (tagD t)) (g w) (f w)) := by
    intro f g; congr 1; funext w; exact isUnorderedPair_symm _ _ _ _
  have hboth : ∀ (x y : TagVal (tagPrime t)),
      (match x, y with | .elem _, .elem _ => true | _, _ => false) =
      (match y, x with | .elem _, .elem _ => true | _, _ => false) := by
    intro x y; cases x <;> cases y <;> rfl
  have hr2B : (List.range (indexPairsList t).length).any
      (fun k => isUnorderedPair .blank (.elem (tagA t k)) (bX []) (bY [])) =
      (List.range (indexPairsList t).length).any
      (fun k => isUnorderedPair .blank (.elem (tagA t k)) (bY []) (bX [])) := by
    congr 1; funext k; exact isUnorderedPair_symm _ _ _ _
  have hr2C : (List.range (indexPairsList t).length).any
      (fun k => isUnorderedPair .blank (.elem (tagB t k)) (cX []) (cY [])) =
      (List.range (indexPairsList t).length).any
      (fun k => isUnorderedPair .blank (.elem (tagB t k)) (cY []) (cX [])) := by
    congr 1; funext k; exact isUnorderedPair_symm _ _ _ _
  have hr3 :
      ((isUnorderedPair .blank .markL (bX []) (bY []) &&
          !(wordBallList t.nGen (2 * testRadius t)).any
            (fun w => isUnorderedPair .blank (.elem (tagD t)) (cX w) (cY w))) ||
        (isUnorderedPair .blank .markL (cX []) (cY []) &&
          !(wordBallList t.nGen (2 * testRadius t)).any
            (fun w => isUnorderedPair .blank (.elem (tagD t)) (bX w) (bY w))) ||
        (isUnorderedPair (.elem (tagD t)) .markL (bX []) (bY []) &&
          !(wordBallList t.nGen (2 * testRadius t)).any
            (fun w => isBlank (cX w) != isBlank (cY w))) ||
        (isUnorderedPair (.elem (tagD t)) .markL (cX []) (cY []) &&
          !(wordBallList t.nGen (2 * testRadius t)).any
            (fun w => isBlank (bX w) != isBlank (bY w)))) =
      ((isUnorderedPair .blank .markL (bY []) (bX []) &&
          !(wordBallList t.nGen (2 * testRadius t)).any
            (fun w => isUnorderedPair .blank (.elem (tagD t)) (cY w) (cX w))) ||
        (isUnorderedPair .blank .markL (cY []) (cX []) &&
          !(wordBallList t.nGen (2 * testRadius t)).any
            (fun w => isUnorderedPair .blank (.elem (tagD t)) (bY w) (bX w))) ||
        (isUnorderedPair (.elem (tagD t)) .markL (bY []) (bX []) &&
          !(wordBallList t.nGen (2 * testRadius t)).any
            (fun w => isBlank (cY w) != isBlank (cX w))) ||
        (isUnorderedPair (.elem (tagD t)) .markL (cY []) (cX []) &&
          !(wordBallList t.nGen (2 * testRadius t)).any
            (fun w => isBlank (bY w) != isBlank (bX w)))) := by
    rw [isUnorderedPair_symm .blank .markL (bX []) (bY []),
        isUnorderedPair_symm .blank .markL (cX []) (cY []),
        isUnorderedPair_symm (.elem (tagD t)) .markL (bX []) (bY []),
        isUnorderedPair_symm (.elem (tagD t)) .markL (cX []) (cY []),
        hbd bX bY, hbd cX cY, hbnb bX bY, hbnb cX cY]
  have hr4B :
      ((bX [] != bY []) &&
        !(match bX [], bY [] with | .elem _, .elem _ => true | _, _ => false) &&
        !((List.range (indexPairsList t).length).any
            (fun k => isUnorderedPair .blank (.elem (tagA t k)) (bX []) (bY []))) &&
        !isUnorderedPair .blank .markL (bX []) (bY []) &&
        !isUnorderedPair (.elem (tagD t)) .markL (bX []) (bY [])) =
      ((bY [] != bX []) &&
        !(match bY [], bX [] with | .elem _, .elem _ => true | _, _ => false) &&
        !((List.range (indexPairsList t).length).any
            (fun k => isUnorderedPair .blank (.elem (tagA t k)) (bY []) (bX []))) &&
        !isUnorderedPair .blank .markL (bY []) (bX []) &&
        !isUnorderedPair (.elem (tagD t)) .markL (bY []) (bX [])) := by
    rw [bne_symm' (bX []) (bY []), hboth (bX []) (bY []), hr2B,
        isUnorderedPair_symm .blank .markL (bX []) (bY []),
        isUnorderedPair_symm (.elem (tagD t)) .markL (bX []) (bY [])]
  have hr4C :
      ((cX [] != cY []) &&
        !(match cX [], cY [] with | .elem _, .elem _ => true | _, _ => false) &&
        !((List.range (indexPairsList t).length).any
            (fun k => isUnorderedPair .blank (.elem (tagB t k)) (cX []) (cY []))) &&
        !isUnorderedPair .blank .markL (cX []) (cY []) &&
        !isUnorderedPair (.elem (tagD t)) .markL (cX []) (cY [])) =
      ((cY [] != cX []) &&
        !(match cY [], cX [] with | .elem _, .elem _ => true | _, _ => false) &&
        !((List.range (indexPairsList t).length).any
            (fun k => isUnorderedPair .blank (.elem (tagB t k)) (cY []) (cX []))) &&
        !isUnorderedPair .blank .markL (cY []) (cX []) &&
        !isUnorderedPair (.elem (tagD t)) .markL (cY []) (cX [])) := by
    rw [bne_symm' (cX []) (cY []), hboth (cX []) (cY []), hr2C,
        isUnorderedPair_symm .blank .markL (cX []) (cY []),
        isUnorderedPair_symm (.elem (tagD t)) .markL (cX []) (cY [])]
  exact congrArg₂ (· || ·)
    (congrArg₂ (· || ·) (congrArg₂ (· || ·) (congrArg₂ (· || ·) hr1 hr2) hr3) hr4B) hr4C

-- Five clean projection lemmas from `hasDetection = false`
theorem hasDetection_false_r1 {t : PermTestData} {bX cX bY cY : Word → TagVal (tagPrime t)}
    (h : hasDetection t bX cX bY cY = false) {w : Word}
    (hw : w ∈ wordBallList t.nGen (2 * testRadius t)) :
    rule1Pair t w (bX w) (bY w) = false ∧ rule1Pair t w (cX w) (cY w) = false := by
  unfold hasDetection at h
  simp only [Bool.or_eq_false_iff, List.any_eq_false] at h
  have hw' := h.1.1.1.1 w hw
  simp only [Bool.or_eq_false_iff, Bool.not_eq_true] at hw'
  exact hw'

theorem hasDetection_false_r2 {t : PermTestData} {bX cX bY cY : Word → TagVal (tagPrime t)}
    (h : hasDetection t bX cX bY cY = false) {idx : ℕ}
    (hidx : idx < (indexPairsList t).length) :
    let uv := (indexPairsList t).getD idx ([], [])
    let u := uv.1; let v := uv.2
    let s := wordMul (wordInv u) v; let sinv := wordInv s
    let a := TagVal.elem (tagA t idx); let b := TagVal.elem (tagB t idx)
    let opp (a b x1 y1 x2 y2 : TagVal (tagPrime t)) : Bool :=
      (x1 == .blank && y1 == a && x2 == b && y2 == .blank) ||
      (x1 == a && y1 == .blank && x2 == .blank && y2 == b)
    (isUnorderedPair .blank a (bX []) (bY []) && !opp a b (bX []) (bY []) (cX s) (cY s)) = false ∧
    (isUnorderedPair .blank b (cX []) (cY []) && !opp b a (cX []) (cY []) (bX sinv) (bY sinv)) = false ∧
    opp a b (bX u) (bY u) (cX v) (cY v) = false := by
  unfold hasDetection at h
  simp only [Bool.or_eq_false_iff, List.any_eq_false] at h
  have hk := h.1.1.1.2 idx (List.mem_range.mpr hidx)
  simp only [Bool.or_eq_false_iff, Bool.not_eq_true] at hk
  exact ⟨hk.1.1, hk.1.2, Bool.or_eq_false_iff.mpr hk.2⟩

theorem hasDetection_false_r3 {t : PermTestData} {bX cX bY cY : Word → TagVal (tagPrime t)}
    (h : hasDetection t bX cX bY cY = false) :
    (isUnorderedPair .blank .markL (bX []) (bY []) &&
      !(wordBallList t.nGen (2 * testRadius t)).any
        (fun w => isUnorderedPair .blank (.elem (tagD t)) (cX w) (cY w))) = false ∧
    (isUnorderedPair .blank .markL (cX []) (cY []) &&
      !(wordBallList t.nGen (2 * testRadius t)).any
        (fun w => isUnorderedPair .blank (.elem (tagD t)) (bX w) (bY w))) = false ∧
    (isUnorderedPair (.elem (tagD t)) .markL (bX []) (bY []) &&
      !(wordBallList t.nGen (2 * testRadius t)).any
        (fun w => isBlank (cX w) != isBlank (cY w))) = false ∧
    (isUnorderedPair (.elem (tagD t)) .markL (cX []) (cY []) &&
      !(wordBallList t.nGen (2 * testRadius t)).any
        (fun w => isBlank (bX w) != isBlank (bY w))) = false := by
  unfold hasDetection at h
  simp only [Bool.or_eq_false_iff] at h
  exact ⟨h.1.1.2.1.1.1, h.1.1.2.1.1.2, h.1.1.2.1.2, h.1.1.2.2⟩

theorem hasDetection_false_r4B {t : PermTestData} {bX cX bY cY : Word → TagVal (tagPrime t)}
    (h : hasDetection t bX cX bY cY = false) :
    ((bX [] != bY []) &&
      !(match bX [], bY [] with | .elem _, .elem _ => true | _, _ => false) &&
      !((List.range (indexPairsList t).length).any fun k =>
        isUnorderedPair .blank (.elem (tagA t k)) (bX []) (bY [])) &&
      !isUnorderedPair .blank .markL (bX []) (bY []) &&
      !isUnorderedPair (.elem (tagD t)) .markL (bX []) (bY [])) = false := by
  unfold hasDetection at h
  simp only [Bool.or_eq_false_iff] at h
  exact h.1.2

theorem hasDetection_false_r4C {t : PermTestData} {bX cX bY cY : Word → TagVal (tagPrime t)}
    (h : hasDetection t bX cX bY cY = false) :
    ((cX [] != cY []) &&
      !(match cX [], cY [] with | .elem _, .elem _ => true | _, _ => false) &&
      !((List.range (indexPairsList t).length).any fun k =>
        isUnorderedPair .blank (.elem (tagB t k)) (cX []) (cY [])) &&
      !isUnorderedPair .blank .markL (cX []) (cY []) &&
      !isUnorderedPair (.elem (tagD t)) .markL (cX []) (cY [])) = false := by
  unfold hasDetection at h
  simp only [Bool.or_eq_false_iff] at h
  exact h.2

theorem switchData_outPass_symm {nZ : ℕ} {sw : SwitchData} (hsw : sw.Valid nZ)
    (k : Fin 5) (a b : Fin nZ × Fin sw.R) :
    sw.outPass nZ k a b ↔ sw.outPass nZ k b a := by
  rcases hsw with ⟨_, so41, _, so53, _, so71, _, so83, _, soR, _, _, _, _, _, _, _, _, _, _, _⟩
  fin_cases k
  · simp only [SwitchData.outPass, so41.apply a b]
  · simp only [SwitchData.outPass, so53.apply a b]
  · simp only [SwitchData.outPass, so71.apply a b]
  · simp only [SwitchData.outPass, so83.apply a b]
  · simp only [SwitchData.outPass]
    have hq : toPairRatMatrix nZ sw.R sw.outQ b a = toPairRatMatrix nZ sw.R sw.outQ a b :=
      Rat.cast_injective (α := ℝ) (by simpa [Matrix.map_apply] using soR.apply a b)
    rw [hq]

theorem switchData_incPass_symm {nZ : ℕ} {sw : SwitchData} (hsw : sw.Valid nZ)
    (k : Fin 5) (a b : Fin nZ × Fin sw.R) :
    sw.incPass nZ k a b ↔ sw.incPass nZ k b a := by
  rcases hsw with ⟨_, _, si41, _, si53, _, si71, _, si83, _, siR, _, _, _, _, _, _, _, _, _, _⟩
  fin_cases k
  · simp only [SwitchData.incPass, si41.apply a b]
  · simp only [SwitchData.incPass, si53.apply a b]
  · simp only [SwitchData.incPass, si71.apply a b]
  · simp only [SwitchData.incPass, si83.apply a b]
  · simp only [SwitchData.incPass]
    have hq : toPairRatMatrix nZ sw.R sw.incQ b a = toPairRatMatrix nZ sw.R sw.incQ a b :=
      Rat.cast_injective (α := ℝ) (by simpa [Matrix.map_apply] using siR.apply a b)
    rw [hq]

theorem switchData_outPass_refl {nZ : ℕ} {sw : SwitchData} (hsw : sw.Valid nZ)
    (k : Fin 5) (a : Fin nZ × Fin sw.R) : sw.outPass nZ k a a := by
  rcases hsw with ⟨_, _, _, _, _, _, _, _, _, _, _, hdiag, _, _, _, _, _, _, _, _, _⟩
  rcases hdiag a with ⟨d41, _, d53, _, d71, _, d83, _, dR, _⟩
  fin_cases k
  · simp only [SwitchData.outPass, d41]; exact one_ne_zero
  · simp only [SwitchData.outPass, d53]; exact one_ne_zero
  · simp only [SwitchData.outPass, d71]; exact one_ne_zero
  · simp only [SwitchData.outPass, d83]; exact one_ne_zero
  · simp only [SwitchData.outPass]
    have hq : toPairRatMatrix nZ sw.R sw.outQ a a = 1 :=
      Rat.cast_injective (α := ℝ) (by simpa [Matrix.map_apply] using dR)
    rw [hq]; exact one_ne_zero

theorem switchData_incPass_refl {nZ : ℕ} {sw : SwitchData} (hsw : sw.Valid nZ)
    (k : Fin 5) (a : Fin nZ × Fin sw.R) : sw.incPass nZ k a a := by
  rcases hsw with ⟨_, _, _, _, _, _, _, _, _, _, _, hdiag, _, _, _, _, _, _, _, _, _⟩
  rcases hdiag a with ⟨_, d41, _, d53, _, d71, _, d83, _, dR⟩
  fin_cases k
  · simp only [SwitchData.incPass, d41]; exact one_ne_zero
  · simp only [SwitchData.incPass, d53]; exact one_ne_zero
  · simp only [SwitchData.incPass, d71]; exact one_ne_zero
  · simp only [SwitchData.incPass, d83]; exact one_ne_zero
  · simp only [SwitchData.incPass]
    have hq : toPairRatMatrix nZ sw.R sw.incQ a a = 1 :=
      Rat.cast_injective (α := ℝ) (by simpa [Matrix.map_apply] using dR)
    rw [hq]; exact one_ne_zero

theorem portsPass_symm {t : PermTestData} {sw : SwitchData}
    (hsw : sw.Valid (max 1 (Fintype.card (PortZ t))))
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))) (k : Fin 5) (x y : FullLetter t sw.R) :
    portsPass t sw eZ k x y ↔ portsPass t sw eZ k y x := by
  dsimp only [portsPass]
  constructor <;> intro h g <;>
    exact ⟨(switchData_outPass_symm hsw k _ _).mp (h g).1,
           (switchData_incPass_symm hsw k _ _).mp (h g).2⟩

theorem portsPass_refl {t : PermTestData} {sw : SwitchData}
    (hsw : sw.Valid (max 1 (Fintype.card (PortZ t))))
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))) (k : Fin 5) (x : FullLetter t sw.R) :
    portsPass t sw eZ k x x := fun _ =>
  ⟨switchData_outPass_refl hsw k _, switchData_incPass_refl hsw k _⟩

theorem test1_symm {t : PermTestData} {sw : SwitchData}
    (hsw : sw.Valid (max 1 (Fintype.card (PortZ t))))
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))) (x y : FullLetter t sw.R) :
    test1 t sw eZ x y ↔ test1 t sw eZ y x := by
  unfold test1; rw [portsPass_symm hsw, eq_comm (a := x.L.centralTag), eq_comm (a := x.outA)]

theorem test2_symm {t : PermTestData} {sw : SwitchData}
    (hsw : sw.Valid (max 1 (Fintype.card (PortZ t))))
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))) (x y : FullLetter t sw.R) :
    test2 t sw eZ x y ↔ test2 t sw eZ y x := by
  unfold test2; rw [portsPass_symm hsw, eq_comm (a := x.L.centralTag), eq_comm (a := x.outA)]

theorem test3_symm {t : PermTestData} {sw : SwitchData}
    (hsw : sw.Valid (max 1 (Fintype.card (PortZ t))))
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))) (x y : FullLetter t sw.R) :
    test3 t sw eZ x y ↔ test3 t sw eZ y x := by
  unfold test3
  rw [portsPass_symm hsw, eq_comm (a := x.L.centralTag)]
  constructor <;> rintro ⟨hp, ht, h1, h2⟩ <;>
    exact ⟨hp, ht, fun g hg => (h1 g hg.symm).symm, fun g hg => (h2 g hg.symm).symm⟩

theorem test4_symm {t : PermTestData} {sw : SwitchData}
    (hsw : sw.Valid (max 1 (Fintype.card (PortZ t))))
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))) (x y : FullLetter t sw.R) :
    test4 t sw eZ x y ↔ test4 t sw eZ y x := by
  unfold test4
  rw [portsPass_symm hsw, eq_comm (a := x.L.centralTag)]
  constructor <;> rintro ⟨hp, ht, h1, h2⟩ <;>
    exact ⟨hp, ht, fun g hg => (h1 g hg.symm).symm, fun g hg => (h2 g hg.symm).symm⟩

theorem test5_symm {t : PermTestData} {sw : SwitchData}
    (hsw : sw.Valid (max 1 (Fintype.card (PortZ t))))
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))) (x y : FullLetter t sw.R) :
    test5 t sw eZ x y ↔ test5 t sw eZ y x := by
  unfold test5
  rw [portsPass_symm hsw, eq_comm (a := x.outA), hasDetection_symm]

theorem confusable_graphA_iff {t : PermTestData} {sw : SwitchData}
    (hsw : sw.Valid (max 1 (Fintype.card (PortZ t))))
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))) (x y : FullLetter t sw.R) :
    Confusable (graphA t sw eZ) x y ↔
      x = y ∨ test1 t sw eZ x y ∨ test2 t sw eZ x y ∨
        test3 t sw eZ x y ∨ test4 t sw eZ x y ∨ test5 t sw eZ x y := by
  simp only [Confusable, graphA]
  constructor
  · rintro (rfl | ⟨_, h | h⟩)
    · exact Or.inl rfl
    · exact Or.inr h
    · refine Or.inr ?_
      rcases h with h | h | h | h | h
      · exact Or.inl ((test1_symm hsw eZ x y).mpr h)
      · exact Or.inr (Or.inl ((test2_symm hsw eZ x y).mpr h))
      · exact Or.inr (Or.inr (Or.inl ((test3_symm hsw eZ x y).mpr h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ((test4_symm hsw eZ x y).mpr h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ((test5_symm hsw eZ x y).mpr h))))
  · rintro (rfl | h)
    · exact Or.inl rfl
    · by_cases hxy : x = y
      · exact Or.inl hxy
      · exact Or.inr ⟨hxy, Or.inl h⟩

theorem confusable_graphA_iff_tests {t : PermTestData} {sw : SwitchData}
    (hsw : sw.Valid (max 1 (Fintype.card (PortZ t))))
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))) (x y : FullLetter t sw.R) :
    Confusable (graphA t sw eZ) x y ↔
      test1 t sw eZ x y ∨ test2 t sw eZ x y ∨
        test3 t sw eZ x y ∨ test4 t sw eZ x y ∨ test5 t sw eZ x y := by
  rw [confusable_graphA_iff hsw eZ]
  constructor
  · rintro (rfl | h)
    · exact Or.inl ⟨portsPass_refl hsw eZ 0 x, rfl, rfl⟩
    · exact h
  · exact Or.inr

/-! ## Section 2: Fitting matrices over `𝔽_41` and `𝔽_83` and rank bounds `≤ Q`, `≤ D_0` -/

/-- Generic product-of-ports matrix over any field `K` (without central-tag check), used to obtain
the fixed-central-tag rank bound `≤ D_0` and the full fitting matrices of rank `≤ Q`. -/
noncomputable def fitMatNoTag {K : Type*} [CommRing K] (t : PermTestData) (sw : SwitchData)
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t)))
    (oM iM : Matrix (Fin (max 1 (Fintype.card (PortZ t))) × Fin sw.R)
                    (Fin (max 1 (Fintype.card (PortZ t))) × Fin sw.R) K) :
    Matrix (FullLetter t sw.R) (FullLetter t sw.R) K :=
  Matrix.of fun x y =>
    if x.outA = y.outA then
      ∏ g : Fin t.nGen,
        oM (portZOut t sw eZ x g, x.outR g) (portZOut t sw eZ y g, y.outR g) *
        iM (portZInc t sw eZ x g, x.incR g) (portZInc t sw eZ y g, y.incR g)
    else 0

/-- Generic full fitting matrix over `K` requiring equality of central tags and outgoing `a`
symbols, multiplied by the port matrices. -/
noncomputable def fitMatGeneric {K : Type*} [CommRing K] (t : PermTestData) (sw : SwitchData)
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t)))
    (oM iM : Matrix (Fin (max 1 (Fintype.card (PortZ t))) × Fin sw.R)
                    (Fin (max 1 (Fintype.card (PortZ t))) × Fin sw.R) K) :
    Matrix (FullLetter t sw.R) (FullLetter t sw.R) K :=
  Matrix.of fun x y =>
    if x.L.centralTag = y.L.centralTag ∧ x.outA = y.outA then
      ∏ g : Fin t.nGen,
        oM (portZOut t sw eZ x g, x.outR g) (portZOut t sw eZ y g, y.outR g) *
        iM (portZInc t sw eZ x g, x.incR g) (portZInc t sw eZ y g, y.incR g)
    else 0

/-- Explicit `𝔽_41` fitting matrix for `graphA` (Proposition 4). -/
noncomputable def fitMat41 (t : PermTestData) (sw : SwitchData)
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))) :
    Matrix (FullLetter t sw.R) (FullLetter t sw.R) (ZMod 41) :=
  let nZ := max 1 (Fintype.card (PortZ t))
  fitMatGeneric t sw eZ (sw.out41.toPairMatrix 41 nZ sw.R) (sw.inc41.toPairMatrix 41 nZ sw.R)

/-- Explicit `𝔽_83` fitting matrix for `graphA` (Proposition 4). -/
noncomputable def fitMat83 (t : PermTestData) (sw : SwitchData)
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))) :
    Matrix (FullLetter t sw.R) (FullLetter t sw.R) (ZMod 83) :=
  let nZ := max 1 (Fintype.card (PortZ t))
  fitMatGeneric t sw eZ (sw.out83.toPairMatrix 83 nZ sw.R) (sw.inc83.toPairMatrix 83 nZ sw.R)

theorem fitMatNoTag_rank_le {K : Type*} [Field K] (t : PermTestData) (sw : SwitchData)
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t)))
    (oM iM : Matrix (Fin (max 1 (Fintype.card (PortZ t))) × Fin sw.R)
                    (Fin (max 1 (Fintype.card (PortZ t))) × Fin sw.R) K)
    (hr : oM.rank * iM.rank ≤ sw.R) :
    (fitMatNoTag t sw eZ oM iM).rank ≤ D0 t sw.R := by
  classical
  obtain ⟨lO, rO, hO, _⟩ := supported_factor oM (univ : Finset (Fin oM.rank)) (by simp)
  obtain ⟨lI, rI, hI, _⟩ := supported_factor iM (univ : Finset (Fin iM.rank)) (by simp)
  let Idx := (∀ g : Fin t.nGen, Fin (Wg t g)) × (Fin t.nGen → Fin oM.rank × Fin iM.rank)
  let A : Matrix (FullLetter t sw.R) Idx K := Matrix.of fun x p =>
    if x.outA = p.1 then
      ∏ g : Fin t.nGen,
        lO (portZOut t sw eZ x g, x.outR g) (p.2 g).1 *
        lI (portZInc t sw eZ x g, x.incR g) (p.2 g).2
    else 0
  let B : Matrix Idx (FullLetter t sw.R) K := Matrix.of fun p y =>
    if y.outA = p.1 then
      ∏ g : Fin t.nGen,
        rO (portZOut t sw eZ y g, y.outR g) (p.2 g).1 *
        rI (portZInc t sw eZ y g, y.incR g) (p.2 g).2
    else 0
  have hAB : A * B = fitMatNoTag t sw eZ oM iM := by
    ext x y
    simp only [Matrix.mul_apply, A, B, fitMatNoTag, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    have hsumA : ∀ a : (∀ g : Fin t.nGen, Fin (Wg t g)),
        ∑ uv : Fin t.nGen → Fin oM.rank × Fin iM.rank,
          (if x.outA = a then ∏ g, lO (portZOut t sw eZ x g, x.outR g) (uv g).1 *
            lI (portZInc t sw eZ x g, x.incR g) (uv g).2 else 0) *
          (if y.outA = a then ∏ g, rO (portZOut t sw eZ y g, y.outR g) (uv g).1 *
            rI (portZInc t sw eZ y g, y.incR g) (uv g).2 else 0) =
        if x.outA = a ∧ y.outA = a then
          ∏ g : Fin t.nGen,
            oM (portZOut t sw eZ x g, x.outR g) (portZOut t sw eZ y g, y.outR g) *
            iM (portZInc t sw eZ x g, x.incR g) (portZInc t sw eZ y g, y.incR g)
        else 0 := by
      intro a
      by_cases hx : x.outA = a
      · by_cases hy : y.outA = a
        · simp only [hx, hy, and_self, ↓reduceIte, ← Finset.prod_mul_distrib]
          let f : Fin t.nGen → Fin oM.rank × Fin iM.rank → K := fun g p =>
            (lO (portZOut t sw eZ x g, x.outR g) p.1 * rO (portZOut t sw eZ y g, y.outR g) p.1) *
            (lI (portZInc t sw eZ x g, x.incR g) p.2 * rI (portZInc t sw eZ y g, y.incR g) p.2)
          have hrearr : (∑ uv : Fin t.nGen → Fin oM.rank × Fin iM.rank,
              ∏ g : Fin t.nGen,
                (lO (portZOut t sw eZ x g, x.outR g) (uv g).1 *
                 lI (portZInc t sw eZ x g, x.incR g) (uv g).2) *
                (rO (portZOut t sw eZ y g, y.outR g) (uv g).1 *
                 rI (portZInc t sw eZ y g, y.incR g) (uv g).2)) =
              ∑ uv : Fin t.nGen → Fin oM.rank × Fin iM.rank, ∏ g : Fin t.nGen, f g (uv g) := by
            refine Finset.sum_congr rfl fun uv _ => Finset.prod_congr rfl fun g _ => by
              simp only [f]; ring
          rw [hrearr, ← Fintype.prod_sum f]
          refine Finset.prod_congr rfl fun g _ => ?_
          rw [Fintype.sum_prod_type]
          simp only [f]
          have hfact : (∑ u : Fin oM.rank, ∑ v : Fin iM.rank,
              (lO (portZOut t sw eZ x g, x.outR g) u * rO (portZOut t sw eZ y g, y.outR g) u) *
              (lI (portZInc t sw eZ x g, x.incR g) v * rI (portZInc t sw eZ y g, y.incR g) v)) =
              (∑ u : Fin oM.rank, lO (portZOut t sw eZ x g, x.outR g) u *
                rO (portZOut t sw eZ y g, y.outR g) u) *
              (∑ v : Fin iM.rank, lI (portZInc t sw eZ x g, x.incR g) v *
                rI (portZInc t sw eZ y g, y.incR g) v) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          rw [hfact, hO, hI]
        · simp [hx, hy]
      · simp [hx]
    simp_rw [hsumA]
    by_cases hxy : x.outA = y.outA
    · simp only [hxy, ↓reduceIte, and_self]
      rw [Finset.sum_eq_single y.outA]
      · simp
      · intro a _ hne; simp [Ne.symm hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hxy, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ => ?_
      have : ¬ (x.outA = a ∧ y.outA = a) := fun ⟨h1, h2⟩ => hxy (h1.trans h2.symm)
      simp [this]
  rw [← hAB]
  refine (Matrix.rank_mul_le_left A B).trans ((Matrix.rank_le_card_width A).trans ?_)
  have hcard : Fintype.card Idx = (∏ g : Fin t.nGen, Wg t g) * (oM.rank * iM.rank) ^ t.nGen := by
    simp [Idx, Fintype.card_prod, Fintype.card_pi]
  rw [hcard, D0, mul_comm (sw.R ^ t.nGen)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr t.nGen)

theorem fitMatGeneric_rank_le {K : Type*} [Field K] (t : PermTestData) (sw : SwitchData)
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t)))
    (oM iM : Matrix (Fin (max 1 (Fintype.card (PortZ t))) × Fin sw.R)
                    (Fin (max 1 (Fintype.card (PortZ t))) × Fin sw.R) K)
    (hr : oM.rank * iM.rank ≤ sw.R) :
    (fitMatGeneric t sw eZ oM iM).rank ≤ QParam t sw.R := by
  classical
  set M0 := fitMatNoTag t sw eZ oM iM
  have hM0 : M0.rank ≤ D0 t sw.R := fitMatNoTag_rank_le t sw eZ oM iM hr
  obtain ⟨L0, R0, hLR0, _⟩ := supported_factor M0 (univ : Finset (Fin (D0 t sw.R))) (by simpa)
  let A : Matrix (FullLetter t sw.R) (TagPair (tagPrime t) × Fin (D0 t sw.R)) K :=
    Matrix.of fun x p => if x.L.centralTag = p.1 then L0 x p.2 else 0
  let B : Matrix (TagPair (tagPrime t) × Fin (D0 t sw.R)) (FullLetter t sw.R) K :=
    Matrix.of fun p y => if y.L.centralTag = p.1 then R0 y p.2 else 0
  have hAB : A * B = fitMatGeneric t sw eZ oM iM := by
    ext x y
    simp only [Matrix.mul_apply, A, B, fitMatGeneric, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    have hsum : ∀ τ : TagPair (tagPrime t),
        ∑ r : Fin (D0 t sw.R),
          (if x.L.centralTag = τ then L0 x r else 0) *
          (if y.L.centralTag = τ then R0 y r else 0) =
        if x.L.centralTag = τ ∧ y.L.centralTag = τ then M0 x y else 0 := by
      intro τ
      by_cases hx : x.L.centralTag = τ
      · by_cases hy : y.L.centralTag = τ
        · simp [hx, hy, hLR0]
        · simp [hx, hy]
      · simp [hx]
    simp_rw [hsum]
    by_cases hτ : x.L.centralTag = y.L.centralTag
    · have hite : (∑ τ : TagPair (tagPrime t),
          if x.L.centralTag = τ ∧ y.L.centralTag = τ then M0 x y else 0) =
          ∑ τ ∈ (Finset.univ : Finset (TagPair (tagPrime t))),
            if y.L.centralTag = τ then M0 x y else 0 := by
        refine Finset.sum_congr rfl fun τ _ => by simp [hτ]
      rw [hite, Finset.sum_ite_eq]
      simp [hτ, M0, fitMatNoTag]
    · simp only [hτ, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun τ _ => ?_
      have : ¬ (x.L.centralTag = τ ∧ y.L.centralTag = τ) := fun ⟨h1, h2⟩ => hτ (h1.trans h2.symm)
      simp [this]
  rw [← hAB]
  refine (Matrix.rank_mul_le_left A B).trans ((Matrix.rank_le_card_width A).trans ?_)
  rw [Fintype.card_prod, Fintype.card_fin]; exact le_rfl

theorem fitMat41_isFitting (t : PermTestData) (sw : SwitchData)
    (hsw : sw.Valid (max 1 (Fintype.card (PortZ t))))
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))) :
    IsFitting (graphA t sw eZ) (fitMat41 t sw eZ) := by
  refine ⟨fun x => ?_, fun x y hnc => ?_⟩
  · simp only [fitMat41, fitMatGeneric, Matrix.of_apply, and_self, ↓reduceIte]
    refine Finset.prod_eq_one fun g _ => ?_
    rcases hsw with ⟨_, _, _, _, _, _, _, _, _, _, _, hdiag, _, _, _, _, _, _, _, _, _⟩
    rw [(hdiag _).1, (hdiag _).2.1, mul_one]
  · simp only [fitMat41, fitMatGeneric, Matrix.of_apply]
    split_ifs with h
    · have hnt1 : ¬ test1 t sw eZ x y := fun ht1 =>
        hnc ((confusable_graphA_iff_tests hsw eZ x y).mpr (Or.inl ht1))
      have hnp : ¬ portsPass t sw eZ 0 x y := fun hp => hnt1 ⟨hp, h.1, h.2⟩
      dsimp only [portsPass] at hnp
      push Not at hnp
      obtain ⟨g, hg⟩ := hnp
      refine Finset.prod_eq_zero (Finset.mem_univ g) ?_
      by_cases ho : sw.outPass (max 1 (Fintype.card (PortZ t))) 0
          (portZOut t sw eZ x g, x.outR g) (portZOut t sw eZ y g, y.outR g)
      · have hi : ¬ sw.incPass (max 1 (Fintype.card (PortZ t))) 0
            (portZInc t sw eZ x g, x.incR g) (portZInc t sw eZ y g, y.incR g) := hg ho
        simp only [SwitchData.incPass, not_not] at hi
        rw [hi, mul_zero]
      · simp only [SwitchData.outPass, not_not] at ho
        rw [ho, zero_mul]
    · rfl

theorem fitMat83_isFitting (t : PermTestData) (sw : SwitchData)
    (hsw : sw.Valid (max 1 (Fintype.card (PortZ t))))
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))) :
    IsFitting (graphA t sw eZ) (fitMat83 t sw eZ) := by
  refine ⟨fun x => ?_, fun x y hnc => ?_⟩
  · simp only [fitMat83, fitMatGeneric, Matrix.of_apply, and_self, ↓reduceIte]
    refine Finset.prod_eq_one fun g _ => ?_
    rcases hsw with ⟨_, _, _, _, _, _, _, _, _, _, _, hdiag, _, _, _, _, _, _, _, _, _⟩
    rw [(hdiag _).2.2.2.2.2.2.1, (hdiag _).2.2.2.2.2.2.2.1, mul_one]
  · simp only [fitMat83, fitMatGeneric, Matrix.of_apply]
    split_ifs with h
    · have hnt2 : ¬ test2 t sw eZ x y := fun ht2 =>
        hnc ((confusable_graphA_iff_tests hsw eZ x y).mpr (Or.inr (Or.inl ht2)))
      have hnp : ¬ portsPass t sw eZ 3 x y := fun hp => hnt2 ⟨hp, h.1, h.2⟩
      dsimp only [portsPass] at hnp
      push Not at hnp
      obtain ⟨g, hg⟩ := hnp
      refine Finset.prod_eq_zero (Finset.mem_univ g) ?_
      by_cases ho : sw.outPass (max 1 (Fintype.card (PortZ t))) 3
          (portZOut t sw eZ x g, x.outR g) (portZOut t sw eZ y g, y.outR g)
      · have hi : ¬ sw.incPass (max 1 (Fintype.card (PortZ t))) 3
            (portZInc t sw eZ x g, x.incR g) (portZInc t sw eZ y g, y.incR g) := hg ho
        simp only [SwitchData.incPass, not_not] at hi
        rw [hi, mul_zero]
      · simp only [SwitchData.outPass, not_not] at ho
        rw [ho, zero_mul]
    · rfl

theorem fitMat41_rank_le (t : PermTestData) (sw : SwitchData)
    (hsw : sw.Valid (max 1 (Fintype.card (PortZ t))))
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))) :
    (fitMat41 t sw eZ).rank ≤ QParam t sw.R :=
  fitMatGeneric_rank_le t sw eZ _ _ hsw.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem fitMat83_rank_le (t : PermTestData) (sw : SwitchData)
    (hsw : sw.Valid (max 1 (Fintype.card (PortZ t))))
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))) :
    (fitMat83 t sw eZ).rank ≤ QParam t sw.R :=
  fitMatGeneric_rank_le t sw eZ _ _ hsw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Fixed-central-tag rank bound `≤ D_0` over `𝔽_41`. -/
theorem fitMat41_fixedTag_rank_le (t : PermTestData) (sw : SwitchData)
    (hsw : sw.Valid (max 1 (Fintype.card (PortZ t))))
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t)))
    (τ : TagPair (tagPrime t)) :
    ((fitMat41 t sw eZ).submatrix
      (fun x : {x : FullLetter t sw.R // x.L.centralTag = τ} => x.val)
      (fun x : {x : FullLetter t sw.R // x.L.centralTag = τ} => x.val)).rank ≤ D0 t sw.R := by
  have heq : (fitMat41 t sw eZ).submatrix
      (fun x : {x : FullLetter t sw.R // x.L.centralTag = τ} => x.val)
      (fun x : {x : FullLetter t sw.R // x.L.centralTag = τ} => x.val) =
      (fitMatNoTag t sw eZ
        (sw.out41.toPairMatrix 41 (max 1 (Fintype.card (PortZ t))) sw.R)
        (sw.inc41.toPairMatrix 41 (max 1 (Fintype.card (PortZ t))) sw.R)).submatrix
      Subtype.val Subtype.val := by
    ext x y
    simp only [Matrix.submatrix_apply, fitMat41, fitMatGeneric, fitMatNoTag, Matrix.of_apply]
    simp [x.2, y.2]
  rw [heq]
  exact (Matrix.rank_submatrix_le _ _ _).trans
    (fitMatNoTag_rank_le t sw eZ _ _ hsw.2.2.2.2.2.2.2.2.2.2.2.2.1)

/-- Fixed-central-tag rank bound `≤ D_0` over `𝔽_83`. -/
theorem fitMat83_fixedTag_rank_le (t : PermTestData) (sw : SwitchData)
    (hsw : sw.Valid (max 1 (Fintype.card (PortZ t))))
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t)))
    (τ : TagPair (tagPrime t)) :
    ((fitMat83 t sw eZ).submatrix
      (fun x : {x : FullLetter t sw.R // x.L.centralTag = τ} => x.val)
      (fun x : {x : FullLetter t sw.R // x.L.centralTag = τ} => x.val)).rank ≤ D0 t sw.R := by
  have heq : (fitMat83 t sw eZ).submatrix
      (fun x : {x : FullLetter t sw.R // x.L.centralTag = τ} => x.val)
      (fun x : {x : FullLetter t sw.R // x.L.centralTag = τ} => x.val) =
      (fitMatNoTag t sw eZ
        (sw.out83.toPairMatrix 83 (max 1 (Fintype.card (PortZ t))) sw.R)
        (sw.inc83.toPairMatrix 83 (max 1 (Fintype.card (PortZ t))) sw.R)).submatrix
      Subtype.val Subtype.val := by
    ext x y
    simp only [Matrix.submatrix_apply, fitMat83, fitMatGeneric, fitMatNoTag, Matrix.of_apply]
    simp [x.2, y.2]
  rw [heq]
  exact (Matrix.rank_submatrix_le _ _ _).trans
    (fitMatNoTag_rank_le t sw eZ _ _ hsw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

/-- Section 4: any code in `graphA` whose words all share a fixed central-tag
array `τ : Fin n → TagPair (tagPrime t)` has size at most `(D0 t sw.R) ^ n`. -/
theorem code_card_fixedCentralTags_le_D0_pow (t : PermTestData) (sw : SwitchData)
    (hsw : sw.Valid (max 1 (Fintype.card (PortZ t))))
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t)))
    (n : ℕ) (τ : Fin n → TagPair (tagPrime t))
    (S : Finset (Fin n → FullLetter t sw.R))
    (hS : IsCode (graphA t sw eZ) n (S : Set (Fin n → FullLetter t sw.R)))
    (hτ : ∀ X ∈ S, ∀ i : Fin n, (X i).L.centralTag = τ i) :
    S.card ≤ (D0 t sw.R) ^ n := by
  classical
  set nZ := max 1 (Fintype.card (PortZ t))
  set M0 := fitMatNoTag t sw eZ (sw.out41.toPairMatrix 41 nZ sw.R) (sw.inc41.toPairMatrix 41 nZ sw.R)
  have hM0rank : M0.rank ≤ D0 t sw.R :=
    fitMatNoTag_rank_le t sw eZ _ _ hsw.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨L, R, hLR, _⟩ := supported_factor M0 (univ : Finset (Fin (D0 t sw.R))) (by simpa)
  have hfit41 := fitMat41_isFitting t sw hsw eZ
  have hbound := tensor_bound (D := fun _ : Fin n => Fin (D0 t sw.R))
    (fun (X : ↥S) i => L (X.val i)) (fun (X : ↥S) i => R (X.val i))
    (fun X i => by
      rw [hLR]
      have h1 := hfit41.1 (X.val i)
      simpa [M0, fitMatNoTag, fitMat41, fitMatGeneric] using h1)
    (fun X Y hne => by
      have hne' : X.val ≠ Y.val := fun h => hne (Subtype.ext h)
      obtain ⟨i, hi⟩ := hS X.val X.2 Y.val Y.2 hne'
      refine ⟨i, ?_⟩
      rw [hLR]
      have h0 := hfit41.2 (X.val i) (Y.val i) hi
      have htag : (X.val i).L.centralTag = (Y.val i).L.centralTag :=
        (hτ X.val X.2 i).trans (hτ Y.val Y.2 i).symm
      simpa [M0, fitMatNoTag, fitMat41, fitMatGeneric, htag] using h0)
  simpa using hbound

/-! ## Section 3: Reduced-word algebra, balls `W_r`, and permutation actions -/

theorem actWord_append {N d : ℕ} (act : Fin d → Equiv.Perm (Fin N)) (i : Fin N) (u v : Word) :
    actWord act i (u ++ v) = actWord act (actWord act i u) v := by
  induction u generalizing i with
  | nil => rfl
  | cons l ws ih =>
    rcases l with ⟨g, b⟩
    simp only [List.cons_append, actWord]
    exact ih _

theorem actWord_inv_cancel {N d : ℕ} (act : Fin d → Equiv.Perm (Fin N)) (i : Fin N)
    (g : ℕ) (b : Bool) (ws : Word) :
    actWord act i ((g, b) :: (g, !b) :: ws) = actWord act i ws := by
  by_cases h : g < d
  · cases b <;> simp [actWord, h]
  · cases b <;> simp [actWord, h]

theorem actWord_freeReduceAux {N d : ℕ} (act : Fin d → Equiv.Perm (Fin N)) (i : Fin N)
    (ws acc : Word) :
    actWord act i (freeReduceAux ws acc) = actWord act i (acc.reverse ++ ws) := by
  induction ws generalizing acc with
  | nil => simp [freeReduceAux]
  | cons l ws ih =>
    rcases l with ⟨g, b⟩
    cases acc with
    | nil =>
      simp only [freeReduceAux, List.reverse_nil, List.nil_append]
      rw [ih [(g, b)]]
      simp
    | cons l' acc' =>
      rcases l' with ⟨g', b'⟩
      simp only [freeReduceAux]
      split_ifs with h
      · rw [ih acc']
        rcases h with ⟨rfl, rfl⟩
        rw [List.reverse_cons, List.append_assoc, List.singleton_append,
            actWord_append, actWord_append]
        exact (actWord_inv_cancel act (actWord act i acc'.reverse) g b' ws).symm
      · rw [ih ((g, b) :: (g', b') :: acc')]
        simp [List.reverse_cons, List.append_assoc]

theorem actWord_freeReduce {N d : ℕ} (act : Fin d → Equiv.Perm (Fin N)) (i : Fin N) (w : Word) :
    actWord act i (freeReduce w) = actWord act i w := by
  simpa [freeReduce] using actWord_freeReduceAux act i w []

theorem actWord_wordMul {N d : ℕ} (act : Fin d → Equiv.Perm (Fin N)) (i : Fin N) (u v : Word) :
    actWord act i (wordMul u v) = actWord act (actWord act i u) v := by
  rw [wordMul, actWord_freeReduce, actWord_append]

theorem wordInv_wordInv (w : Word) : wordInv (wordInv w) = w := by
  unfold wordInv
  rw [← List.map_reverse, List.reverse_reverse, List.map_map]
  have : ((fun l : ℕ × Bool => (l.1, !l.2)) ∘ (fun l : ℕ × Bool => (l.1, !l.2))) = id := by
    funext ⟨g, b⟩; simp
  rw [this, List.map_id]

theorem actWord_wordInv {N d : ℕ} (act : Fin d → Equiv.Perm (Fin N)) (i : Fin N) (w : Word) :
    actWord act (actWord act i w) (wordInv w) = i := by
  induction w generalizing i with
  | nil => rfl
  | cons l ws ih =>
    rcases l with ⟨g, b⟩
    have hinv : wordInv ((g, b) :: ws) = wordInv ws ++ [(g, !b)] := by
      simp [wordInv]
    rw [hinv, actWord_append]
    have hstep : actWord act i ((g, b) :: ws) = actWord act (actWord act i [(g, b)]) ws := by
      simpa using actWord_append act i [(g, b)] ws
    rw [hstep, ih]
    have h2 : actWord act (actWord act i [(g, b)]) [(g, !b)] = actWord act i ((g, b) :: (g, !b) :: []) := by
      simpa using (actWord_append act i [(g, b)] [(g, !b)]).symm
    rw [h2, actWord_inv_cancel]
    rfl

theorem actWord_wordInv_left {N d : ℕ} (act : Fin d → Equiv.Perm (Fin N)) (i : Fin N) (w : Word) :
    actWord act (actWord act i (wordInv w)) w = i := by
  have := actWord_wordInv act i (wordInv w)
  rwa [wordInv_wordInv] at this

theorem isReducedWord_cons_iff (x y : ℕ × Bool) (ws : Word) :
    IsReducedWord (x :: y :: ws) ↔ ¬ (x.1 = y.1 ∧ x.2 = !y.2) ∧ IsReducedWord (y :: ws) := by
  rcases x with ⟨g, b⟩; rcases y with ⟨g', b'⟩; rfl

theorem isReducedWord_tail {x : ℕ × Bool} {ws : Word} (h : IsReducedWord (x :: ws)) :
    IsReducedWord ws := by
  cases ws with
  | nil => trivial
  | cons y ys => exact h.2

theorem isReducedWord_append_singleton {ws : Word} {x : ℕ × Bool} :
    IsReducedWord (ws ++ [x]) ↔
      IsReducedWord ws ∧ match ws.getLast? with
        | none => True
        | some y => ¬ (y.1 = x.1 ∧ y.2 = !x.2) := by
  induction ws with
  | nil => simp [IsReducedWord]
  | cons a as ih =>
    cases as with
    | nil =>
      rcases a with ⟨g, b⟩; rcases x with ⟨g', b'⟩
      simp [IsReducedWord]
    | cons b bs =>
      simp only [List.cons_append, isReducedWord_cons_iff, List.getLast?_cons_cons] at ih ⊢
      tauto

theorem isReducedWord_reverse {ws : Word} (h : IsReducedWord ws) : IsReducedWord ws.reverse := by
  induction ws with
  | nil => trivial
  | cons x xs ih =>
    rw [List.reverse_cons, isReducedWord_append_singleton]
    refine ⟨ih (isReducedWord_tail h), ?_⟩
    cases xs with
    | nil => simp
    | cons y ys =>
      rw [List.reverse_cons, List.getLast?_concat]
      rintro ⟨hg, hb⟩
      rcases x with ⟨gx, bx⟩; rcases y with ⟨gy, by_⟩
      exact h.1 ⟨hg.symm, by cases bx <;> cases by_ <;> simp at hb ⊢⟩

theorem isReducedWord_wordInv {ws : Word} (h : IsReducedWord ws) : IsReducedWord (wordInv ws) := by
  have hmap : ∀ l : Word, IsReducedWord l → IsReducedWord (l.map fun p => (p.1, !p.2)) := by
    intro l
    induction l with
    | nil => intro _; trivial
    | cons a as ih =>
      cases as with
      | nil => intro _; trivial
      | cons b bs =>
        intro hred
        rcases a with ⟨g1, b1⟩; rcases b with ⟨g2, b2⟩
        refine ⟨?_, ih hred.2⟩
        rintro ⟨hg, hb⟩
        exact hred.1 ⟨hg, by cases b1 <;> cases b2 <;> simp at hb ⊢⟩
  exact hmap _ (isReducedWord_reverse h)

theorem freeReduceAux_reduced (ws acc : Word) (hacc : IsReducedWord acc) :
    IsReducedWord (freeReduceAux ws acc) := by
  induction ws generalizing acc with
  | nil => exact isReducedWord_reverse hacc
  | cons l ws ih =>
    rcases l with ⟨g, b⟩
    cases acc with
    | nil => exact ih [(g, b)] trivial
    | cons l' acc' =>
      rcases l' with ⟨g', b'⟩
      simp only [freeReduceAux]
      split_ifs with h
      · exact ih acc' (isReducedWord_tail hacc)
      · exact ih ((g, b) :: (g', b') :: acc') ⟨h, hacc⟩

theorem freeReduce_reduced (w : Word) : IsReducedWord (freeReduce w) :=
  freeReduceAux_reduced w [] trivial

theorem freeReduceAux_length_le (ws acc : Word) :
    (freeReduceAux ws acc).length ≤ ws.length + acc.length := by
  induction ws generalizing acc with
  | nil => simp [freeReduceAux]
  | cons l ws ih =>
    rcases l with ⟨g, b⟩
    cases acc with
    | nil =>
      have := ih [(g, b)]
      simp only [freeReduceAux, List.length_cons, List.length_nil] at this ⊢
      omega
    | cons l' acc' =>
      rcases l' with ⟨g', b'⟩
      simp only [freeReduceAux]
      split_ifs
      · have := ih acc'
        simp only [List.length_cons] at this ⊢
        omega
      · have := ih ((g, b) :: (g', b') :: acc')
        simp only [List.length_cons] at this ⊢
        omega

theorem freeReduce_length_le (w : Word) : (freeReduce w).length ≤ w.length := by
  simpa [freeReduce] using freeReduceAux_length_le w []

theorem freeReduceAux_gens {d : ℕ} (ws acc : Word)
    (hws : ∀ l ∈ ws, l.1 < d) (hacc : ∀ l ∈ acc, l.1 < d) :
    ∀ l ∈ freeReduceAux ws acc, l.1 < d := by
  induction ws generalizing acc with
  | nil =>
    intro l hl
    simp only [freeReduceAux, List.mem_reverse] at hl
    exact hacc l hl
  | cons x xs ih =>
    rcases x with ⟨g, b⟩
    have hx : g < d := hws (g, b) List.mem_cons_self
    have hxs : ∀ l ∈ xs, l.1 < d := fun l hl => hws l (List.mem_cons_of_mem _ hl)
    cases acc with
    | nil =>
      exact ih [(g, b)] hxs (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; exact hx)
    | cons y ys =>
      rcases y with ⟨g', b'⟩
      simp only [freeReduceAux]
      split_ifs
      · exact ih ys hxs (fun l hl => hacc l (List.mem_cons_of_mem _ hl))
      · refine ih ((g, b) :: (g', b') :: ys) hxs fun l hl => ?_
        rcases List.mem_cons.mp hl with rfl | hl'
        · exact hx
        · exact hacc l hl'

theorem freeReduce_gens {d : ℕ} (w : Word) (hw : ∀ l ∈ w, l.1 < d) :
    ∀ l ∈ freeReduce w, l.1 < d :=
  freeReduceAux_gens w [] hw (by simp)

theorem mem_wordBallList_iff (d r : ℕ) (w : Word) :
    w ∈ wordBallList d r ↔ InWordBall d r w := by
  induction r generalizing w with
  | zero =>
    simp only [wordBallList, List.mem_singleton, InWordBall, Nat.le_zero, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨trivial, rfl, by simp⟩
    · rintro ⟨_, h, _⟩; exact h
  | succ r ih =>
    simp only [wordBallList, List.mem_eraseDups, List.mem_append, List.mem_flatMap,
      List.mem_filterMap, List.mem_range]
    constructor
    · rintro (h | ⟨w₀, hw₀, l, ⟨g, hg, hl⟩, hsome⟩)
      · rcases (ih w).mp h with ⟨hred, hlen, hgen⟩
        exact ⟨hred, Nat.le_succ_of_le hlen, hgen⟩
      · split_ifs at hsome with hredb
        simp only [Option.some.injEq] at hsome
        subst hsome
        rcases (ih w₀).mp hw₀ with ⟨_, hlen, hgen⟩
        have hl1 : l.1 < d := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> exact hg
        refine ⟨(isReducedBool_iff _).mp hredb, by simp; omega, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hl1
        · exact hgen x hx'
    · rintro ⟨hred, hlen, hgen⟩
      by_cases hle : w.length ≤ r
      · exact Or.inl ((ih w).mpr ⟨hred, hle, hgen⟩)
      · cases w with
        | nil => simp at hle
        | cons l ws =>
          refine Or.inr ⟨ws, (ih ws).mpr ⟨isReducedWord_tail hred, by simp at hlen; omega,
            fun x hx => hgen x (List.mem_cons_of_mem _ hx)⟩, l, ?_, ?_⟩
          · refine ⟨l.1, hgen l List.mem_cons_self, ?_⟩
            rcases l with ⟨g, b⟩
            cases b <;> simp
          · simp [(isReducedBool_iff _).mpr hred]

theorem wordBallList_mono {d r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {w : Word}
    (hw : w ∈ wordBallList d r₁) : w ∈ wordBallList d r₂ := by
  rw [mem_wordBallList_iff] at hw ⊢
  exact ⟨hw.1, hw.2.1.trans hr, hw.2.2⟩

theorem wordInv_mem_wordBallList {d r : ℕ} {w : Word} (hw : w ∈ wordBallList d r) :
    wordInv w ∈ wordBallList d r := by
  rw [mem_wordBallList_iff] at hw ⊢
  refine ⟨isReducedWord_wordInv hw.1, ?_, ?_⟩
  · simpa [wordInv] using hw.2.1
  · intro l hl
    simp only [wordInv, List.mem_map, List.mem_reverse] at hl
    rcases hl with ⟨x, hx, rfl⟩
    exact hw.2.2 x hx

theorem wordMul_mem_wordBallList {d r₁ r₂ : ℕ} {u v : Word}
    (hu : u ∈ wordBallList d r₁) (hv : v ∈ wordBallList d r₂) :
    wordMul u v ∈ wordBallList d (r₁ + r₂) := by
  rw [mem_wordBallList_iff] at hu hv ⊢
  have hu_len := hu.2.1
  have hv_len := hv.2.1
  refine ⟨freeReduce_reduced _, ?_, ?_⟩
  · exact (freeReduce_length_le _).trans (by simp; omega)
  · refine freeReduce_gens _ fun l hl => ?_
    rcases List.mem_append.mp hl with h | h
    · exact hu.2.2 l h
    · exact hv.2.2 l h

theorem gen_mem_wordBallList {d : ℕ} (g : Fin d) (b : Bool) :
    [(g.val, b)] ∈ wordBallList d 1 := by
  rw [mem_wordBallList_iff]
  exact ⟨trivial, le_rfl, fun l hl => by simp only [List.mem_singleton] at hl; subst hl; exact g.isLt⟩

theorem foldl_max_ge (L : List Word) (init : ℕ) :
    init ≤ L.foldl (fun acc w => max acc w.length) init ∧
    ∀ w ∈ L, w.length ≤ L.foldl (fun acc w => max acc w.length) init := by
  induction L generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons]
    have h1 := (ih (max init a.length)).1
    have h2 := (ih (max init a.length)).2
    refine ⟨(le_max_left init a.length).trans h1, fun w hw => ?_⟩
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact (le_max_right init w.length).trans h1
    · exact h2 w hw'

theorem testedWord_mem_wordBallList {t : PermTestData} (ht : t.Valid) {w : Word}
    (hw : w ∈ t.testedWords) : w ∈ wordBallList t.nGen (testRadius t) := by
  rw [mem_wordBallList_iff]
  have hv := ht w hw
  refine ⟨hv.1, ?_, hv.2⟩
  exact ((foldl_max_ge t.testedWords 0).2 w hw).trans (le_max_right 1 _)

theorem mem_indexPairsList_mem {t : PermTestData} {u v : Word}
    (h : (u, v) ∈ indexPairsList t) :
    u ∈ wordBallList t.nGen (2 * testRadius t) ∧ v ∈ wordBallList t.nGen (2 * testRadius t) := by
  unfold indexPairsList at h
  simp only [List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_map] at h
  rcases h with ⟨u', hu', v', hv', heq⟩ | ⟨w, hw, heq⟩
  · injection heq with h1 h2
    subst h1; subst h2
    exact ⟨wordBallList_mono (by omega) hu', wordBallList_mono (by omega) hv'⟩
  · injection heq with h1 h2
    subst h1; subst h2
    exact ⟨hw, hw⟩

/-! ## Section 4: Distance-`≤ 12h + 2` greedy coloring and Forward `Q^n`-code (`Proposition 4`) -/

/-- Greedy coloring of `Fin n` with `numColors t = |W_{12h+2}| + 1` colors so that distinct points
at word distance `≤ 12h + 2` receive distinct colors. -/
theorem exists_distance_coloring (t : PermTestData) (n : ℕ)
    (act : Fin t.nGen → Equiv.Perm (Fin n)) :
    ∃ col : Fin n → Fin (numColors t),
      ∀ i j : Fin n, i ≠ j →
        (∃ w ∈ wordBallList t.nGen (12 * testRadius t + 2), actWord act i w = j) →
        col i ≠ col j := by
  classical
  set W := wordBallList t.nGen (12 * testRadius t + 2)
  have hcol_k : ∀ k : ℕ, k ≤ n →
      ∃ col : Fin n → Fin (numColors t),
        ∀ i j : Fin n, i.val < k → j.val < k → i ≠ j →
          (∃ w ∈ W, actWord act i w = j) → col i ≠ col j := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun _ => ⟨0, by unfold numColors; omega⟩, fun i _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      intro hk
      obtain ⟨col, hcol⟩ := ih (Nat.le_of_succ_le hk)
      let i₀ : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
      let forbid : Finset (Fin (numColors t)) := W.toFinset.image (fun w => col (actWord act i₀ w))
      have hcard : forbid.card < Fintype.card (Fin (numColors t)) := by
        calc forbid.card ≤ W.toFinset.card := Finset.card_image_le
          _ ≤ W.length := List.toFinset_card_le W
          _ < numColors t := by simp only [numColors, W]; omega
          _ = Fintype.card (Fin (numColors t)) := by simp
      have hne : (Finset.univ \ forbid).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : (Finset.univ : Finset (Fin (numColors t))) ⊆ forbid :=
          Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle := Finset.card_le_card hsub
        rw [Finset.card_univ] at hle
        omega
      obtain ⟨c, hc⟩ := hne
      have hc_not : c ∉ forbid := (Finset.mem_sdiff.mp hc).2
      refine ⟨Function.update col i₀ c, fun i j hi hj hij ⟨w, hw, hactw⟩ => ?_⟩
      by_cases hi0 : i = i₀
      · subst hi0
        have hj0 : j ≠ i₀ := hij.symm
        rw [Function.update_self, Function.update_of_ne hj0]
        intro heq
        apply hc_not
        rw [heq, ← hactw]
        exact Finset.mem_image.mpr ⟨w, List.mem_toFinset.mpr hw, rfl⟩
      · by_cases hj0 : j = i₀
        · subst hj0
          rw [Function.update_of_ne hi0, Function.update_self]
          intro heq
          apply hc_not
          have hwinv : wordInv w ∈ W := wordInv_mem_wordBallList hw
          have hback : actWord act i₀ (wordInv w) = i := by
            rw [← hactw]; exact actWord_wordInv act i w
          rw [← heq, ← hback]
          exact Finset.mem_image.mpr ⟨wordInv w, List.mem_toFinset.mpr hwinv, rfl⟩
        · rw [Function.update_of_ne hi0, Function.update_of_ne hj0]
          have hi' : i.val < k := by
            have : i.val ≠ k := fun h => hi0 (Fin.ext h)
            omega
          have hj' : j.val < k := by
            have : j.val ≠ k := fun h => hj0 (Fin.ext h)
            omega
          exact hcol i j hi' hj' hij ⟨w, hw, hactw⟩
  obtain ⟨col, hcol⟩ := hcol_k n le_rfl
  exact ⟨col, fun i j hij h => hcol i j i.isLt j.isLt hij h⟩

/-- Logical letter seen at site `i` under coloring `col`, action `act`, and tag array `τ`. -/
def mkLogicalLetter {t : PermTestData} (ht : t.Valid) {n : ℕ}
    (act : Fin t.nGen → Equiv.Perm (Fin n))
    (hact : ∀ i : Fin n, t.eval (t.testedWords.map fun w => decide (actWord act i w = i)) = true)
    (col : Fin n → Fin (numColors t))
    (hcol : ∀ i j : Fin n, i ≠ j →
      (∃ w ∈ wordBallList t.nGen (12 * testRadius t + 2), actWord act i w = j) → col i ≠ col j)
    (τ : Fin n → TagPair (tagPrime t)) (i : Fin n) : LogicalLetter t where
  label w := (col (actWord act i w.1), τ (actWord act i w.1))
  eq_color_tag u v hce := by
    have hpt : actWord act i u.1 = actWord act i v.1 := by
      by_contra hne
      apply hcol _ _ hne _ hce
      refine ⟨wordMul (wordInv u.1) v.1, ?_, ?_⟩
      · have hm := wordMul_mem_wordBallList (wordInv_mem_wordBallList u.2) v.2
        exact wordBallList_mono (by omega) hm
      · rw [actWord_wordMul, actWord_wordInv]
    simp [hpt]
  root_pass := by
    dsimp only
    have hmap : (t.testedWords.map fun w =>
        if hw : w ∈ wordBallList t.nGen (6 * testRadius t + 1)
        then decide (col (actWord act i w) = col (actWord act i []))
        else false) =
        (t.testedWords.map fun w => decide (actWord act i w = i)) := by
      refine List.map_congr_left fun w hw => ?_
      have hwm : w ∈ wordBallList t.nGen (6 * testRadius t + 1) :=
        wordBallList_mono (by omega) (testedWord_mem_wordBallList ht hw)
      simp only [hwm, ↓reduceDIte, actWord]
      have hiff : col (actWord act i w) = col i ↔ actWord act i w = i := by
        constructor
        · intro hce
          by_contra hne
          exact hcol _ _ (Ne.symm hne) ⟨w, wordBallList_mono (by omega) hwm, rfl⟩ hce.symm
        · intro heq; rw [heq]
      simp [hiff]
    rw [hmap]
    exact hact i

theorem mkLogicalLetter_atWord {t : PermTestData} (ht : t.Valid) {n : ℕ}
    (act : Fin t.nGen → Equiv.Perm (Fin n))
    (hact : ∀ i : Fin n, t.eval (t.testedWords.map fun w => decide (actWord act i w = i)) = true)
    (col : Fin n → Fin (numColors t))
    (hcol : ∀ i j : Fin n, i ≠ j →
      (∃ w ∈ wordBallList t.nGen (12 * testRadius t + 2), actWord act i w = j) → col i ≠ col j)
    (τ : Fin n → TagPair (tagPrime t)) (i : Fin n) {w : Word}
    (hw : w ∈ wordBallList t.nGen (6 * testRadius t + 1)) :
    (mkLogicalLetter ht act hact col hcol τ i).atWord w =
      (col (actWord act i w), τ (actWord act i w)) := by
  simp [LogicalLetter.atWord, hw, mkLogicalLetter]

/-- Message type for the forward `Q^n`-code: central tags plus one free `(a, r)` per directed edge. -/
abbrev ForwardMsg (t : PermTestData) (R n : ℕ) :=
  Fin n → TagPair (tagPrime t) × (∀ g : Fin t.nGen, Fin (Wg t g)) × (Fin t.nGen → Fin R)

theorem card_forwardMsg (t : PermTestData) (R n : ℕ) :
    Fintype.card (ForwardMsg t R n) = (QParam t R) ^ n := by
  simp only [ForwardMsg, QParam, D0, Fintype.card_fun, Fintype.card_prod, Fintype.card_pi,
    Fintype.card_fin]
  congr 1
  ring

/-- Encode a message `m : ForwardMsg t sw.R n` into a length-`n` word over `FullLetter t sw.R`. -/
noncomputable def encodeForwardMsg {t : PermTestData} (ht : t.Valid) (sw : SwitchData) {n : ℕ}
    (act : Fin t.nGen → Equiv.Perm (Fin n))
    (hact : ∀ i : Fin n, t.eval (t.testedWords.map fun w => decide (actWord act i w = i)) = true)
    (col : Fin n → Fin (numColors t))
    (hcol : ∀ i j : Fin n, i ≠ j →
      (∃ w ∈ wordBallList t.nGen (12 * testRadius t + 2), actWord act i w = j) → col i ≠ col j)
    (m : ForwardMsg t sw.R n) (i : Fin n) : FullLetter t sw.R where
  L := mkLogicalLetter ht act hact col hcol (fun j => (m j).1) i
  outA g := (m i).2.1 g
  incA g := (m ((act g)⁻¹ i)).2.1 g
  outR g := (m i).2.2 g
  incR g := (m ((act g)⁻¹ i)).2.2 g

/-- Uniform indexing of the five tests matching the field index `k : Fin 5` (`0=41, 1=53, 2=71,
3=83, 4=ℝ`). -/
noncomputable def testByField (t : PermTestData) (sw : SwitchData)
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))) (k : Fin 5)
    (x y : FullLetter t sw.R) : Prop :=
  match k with
  | ⟨0, _⟩ => test1 t sw eZ x y
  | ⟨1, _⟩ => test3 t sw eZ x y
  | ⟨2, _⟩ => test4 t sw eZ x y
  | ⟨3, _⟩ => test2 t sw eZ x y
  | ⟨4, _⟩ => test5 t sw eZ x y

theorem testByField_portsPass {t : PermTestData} {sw : SwitchData}
    {eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))} {k : Fin 5} {x y : FullLetter t sw.R}
    (h : testByField t sw eZ k x y) : portsPass t sw eZ k x y := by
  fin_cases k <;> exact h.1

theorem confusable_iff_exists_testByField {t : PermTestData} {sw : SwitchData}
    (hsw : sw.Valid (max 1 (Fintype.card (PortZ t))))
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))) (x y : FullLetter t sw.R) :
    Confusable (graphA t sw eZ) x y ↔ ∃ k : Fin 5, testByField t sw eZ k x y := by
  rw [confusable_graphA_iff_tests hsw eZ]
  constructor
  · rintro (h | h | h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨3, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨4, h⟩
  · rintro ⟨k, hk⟩
    fin_cases k
    · exact Or.inl hk
    · exact Or.inr (Or.inr (Or.inl hk))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hk)))
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr (Or.inr (Or.inr hk)))

theorem tagD_ne_tagA (t : PermTestData) {k : ℕ} (hk : k < (indexPairsList t).length) :
    tagD t ≠ tagA t k := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [tagD, tagA] at hv
  have hgt := tagPrime_gt t
  have hlt : 2 * k + 1 < tagPrime t := by omega
  rw [Nat.mod_eq_of_lt hlt] at hv
  omega

theorem tagD_ne_tagB (t : PermTestData) {k : ℕ} (hk : k < (indexPairsList t).length) :
    tagD t ≠ tagB t k := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [tagD, tagB] at hv
  have hgt := tagPrime_gt t
  have hlt : 2 * k + 2 < tagPrime t := by omega
  rw [Nat.mod_eq_of_lt hlt] at hv
  omega

theorem pairLabel_mem_wordBallList (t : PermTestData) (a b : Fin (tagPrime t)) :
    pairLabel t a b ∈ wordBallList t.nGen (2 * testRadius t) := by
  unfold pairLabel
  dsimp only
  cases hfind : (List.range (wordBallList t.nGen (2 * testRadius t)).length).find? _ with
  | none => exact nil_mem_wordBallList _ _
  | some m =>
    have hmem : m ∈ List.range (wordBallList t.nGen (2 * testRadius t)).length :=
      List.mem_of_find?_eq_some hfind
    rw [List.mem_range] at hmem
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmem]

/-- Forward `Q^n`-code separation theorem (`Proposition 4`, the paper). -/
theorem encodeForwardMsg_separates {t : PermTestData} (ht : t.Valid) (sw : SwitchData)
    (hsw : sw.Valid (max 1 (Fintype.card (PortZ t))))
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))) {n : ℕ}
    (act : Fin t.nGen → Equiv.Perm (Fin n))
    (hact : ∀ i : Fin n, t.eval (t.testedWords.map fun w => decide (actWord act i w = i)) = true)
    (col : Fin n → Fin (numColors t))
    (hcol : ∀ i j : Fin n, i ≠ j →
      (∃ w ∈ wordBallList t.nGen (12 * testRadius t + 2), actWord act i w = j) → col i ≠ col j) :
    Separates (graphA t sw eZ) (encodeForwardMsg ht sw act hact col hcol) := by
  classical
  intro m₁ m₂ hconf
  set X := encodeForwardMsg ht sw act hact col hcol m₁
  set Y := encodeForwardMsg ht sw act hact col hcol m₂
  set τ₁ : Fin n → TagPair (tagPrime t) := fun i => (m₁ i).1
  set τ₂ : Fin n → TagPair (tagPrime t) := fun i => (m₂ i).1
  set h := testRadius t
  set nZ := max 1 (Fintype.card (PortZ t))
  -- Step 1: pick a passing test k(i) ∈ Fin 5 at every site i
  have hk_ex : ∀ i : Fin n, ∃ k : Fin 5, testByField t sw eZ k (X i) (Y i) := fun i =>
    (confusable_iff_exists_testByField hsw eZ _ _).mp (hconf i)
  choose k hk using hk_ex
  -- Endpoint record and extra-symbol agreement across every directed edge (i, g) → (act g i)
  have hrec_edge : ∀ (m : ForwardMsg t sw.R n) (i : Fin n) (g : Fin t.nGen),
      (encodeForwardMsg ht sw act hact col hcol m i).L.outRecord g =
      (encodeForwardMsg ht sw act hact col hcol m (act g i)).L.incRecord g := by
    intro m i g
    refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
    · have hv1 : v.1 ∈ wordBallList t.nGen (6 * h + 1) := wordBallList_mono (by omega) v.2
      have hv2 : wordMul [(g.val, true)] v.1 ∈ wordBallList t.nGen (6 * h + 1) :=
        wordBallList_mono (by omega) (wordMul_mem_wordBallList (gen_mem_wordBallList g true) v.2)
      simp only [LogicalLetter.outRecord, LogicalLetter.incRecord, encodeForwardMsg]
      rw [mkLogicalLetter_atWord ht act hact col hcol _ i hv1,
          mkLogicalLetter_atWord ht act hact col hcol _ (act g i) hv2]
      have hpt : actWord act (act g i) (wordMul [(g.val, true)] v.1) = actWord act i v.1 := by
        rw [actWord_wordMul]
        simp [actWord, g.isLt]
      rw [hpt]
    · have hv1 : wordMul [(g.val, false)] v.1 ∈ wordBallList t.nGen (6 * h + 1) :=
        wordBallList_mono (by omega) (wordMul_mem_wordBallList (gen_mem_wordBallList g false) v.2)
      have hv2 : v.1 ∈ wordBallList t.nGen (6 * h + 1) := wordBallList_mono (by omega) v.2
      simp only [LogicalLetter.outRecord, LogicalLetter.incRecord, encodeForwardMsg]
      rw [mkLogicalLetter_atWord ht act hact col hcol _ i hv1,
          mkLogicalLetter_atWord ht act hact col hcol _ (act g i) hv2]
      have hpt : actWord act i (wordMul [(g.val, false)] v.1) = actWord act (act g i) v.1 := by
        rw [actWord_wordMul]
        simp [actWord, g.isLt]
      rw [hpt]
  have houtA_edge : ∀ (m : ForwardMsg t sw.R n) (i : Fin n) (g : Fin t.nGen),
      (encodeForwardMsg ht sw act hact col hcol m i).outA g =
      (encodeForwardMsg ht sw act hact col hcol m (act g i)).incA g := by
    intro m i g; simp [encodeForwardMsg]
  have houtR_edge : ∀ (m : ForwardMsg t sw.R n) (i : Fin n) (g : Fin t.nGen),
      (encodeForwardMsg ht sw act hact col hcol m i).outR g =
      (encodeForwardMsg ht sw act hact col hcol m (act g i)).incR g := by
    intro m i g; simp [encodeForwardMsg]
  have hportZ_edge : ∀ (m : ForwardMsg t sw.R n) (i : Fin n) (g : Fin t.nGen),
      portZOut t sw eZ (encodeForwardMsg ht sw act hact col hcol m i) g =
      portZInc t sw eZ (encodeForwardMsg ht sw act hact col hcol m (act g i)) g := by
    intro m i g
    simp only [portZOut, portZInc, hrec_edge, houtA_edge]
  -- Step 2: Across an edge where k changes, sw.Valid forces full record + (a, r) agreement
  have hedge_switch : ∀ (i : Fin n) (g : Fin t.nGen), k i ≠ k (act g i) →
      (X i).L.outRecord g = (Y i).L.outRecord g ∧
      (X i).outA g = (Y i).outA g ∧
      (X i).outR g = (Y i).outR g := by
    intro i g hne
    have hout := (testByField_portsPass (hk i) g).1
    have hinc := (testByField_portsPass (hk (act g i)) g).2
    have hdiff := hsw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    change sw.outPass nZ (k i) (portZOut t sw eZ (X i) g, (X i).outR g)
        (portZOut t sw eZ (Y i) g, (Y i).outR g) at hout
    change sw.incPass nZ (k (act g i)) (portZInc t sw eZ (X (act g i)) g, (X (act g i)).incR g)
        (portZInc t sw eZ (Y (act g i)) g, (Y (act g i)).incR g) at hinc
    rw [← hportZ_edge m₁ i g, ← hportZ_edge m₂ i g,
        ← houtR_edge m₁ i g, ← houtR_edge m₂ i g] at hinc
    have heq := hdiff (k i) (k (act g i)) hne _ _ hout hinc
    have hz : eZ ⟨g, (X i).L.outRecord g, (X i).outA g⟩ =
        eZ ⟨g, (Y i).L.outRecord g, (Y i).outA g⟩ :=
      Fin.ext (congrArg (fun p => p.1.val) heq)
    have hsig := eZ.injective hz
    have hpair : ((X i).L.outRecord g, (X i).outA g) = ((Y i).L.outRecord g, (Y i).outA g) :=
      eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
    exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair, congrArg Prod.snd heq⟩
  -- Both endpoint balls of radius 6h agree whenever k switches across a single generator step
  have hstep_ball : ∀ (p : Fin n) (g : Fin t.nGen) (b : Bool),
      k p ≠ k (actWord act p [(g.val, b)]) →
      ∀ v ∈ wordBallList t.nGen (6 * h), τ₁ (actWord act p v) = τ₂ (actWord act p v) := by
    intro p g b hne v hv
    have hv1 : v ∈ wordBallList t.nGen (6 * h + 1) := wordBallList_mono (by omega) hv
    cases b with
    | false =>
      have hne' : k p ≠ k (act g p) := by simpa [actWord, g.isLt] using hne
      have hrec := (hedge_switch p g hne').1
      have h1 := congrFun (congrArg Prod.fst hrec) ⟨v, hv⟩
      simp only [LogicalLetter.outRecord, X, Y, encodeForwardMsg] at h1
      rw [mkLogicalLetter_atWord ht act hact col hcol _ p hv1,
          mkLogicalLetter_atWord ht act hact col hcol _ p hv1] at h1
      exact congrArg Prod.snd h1
    | true =>
      set q := (act g)⁻¹ p
      have hqp : act g q = p := by simp [q]
      have hne' : k q ≠ k (act g q) := by
        rw [hqp]
        intro heq
        exact hne (by simpa [actWord, g.isLt, q] using heq.symm)
      have hrec := (hedge_switch q g hne').1
      rw [hrec_edge m₁ q g, hrec_edge m₂ q g, hqp] at hrec
      have h2 := congrFun (congrArg Prod.snd hrec) ⟨v, hv⟩
      simp only [LogicalLetter.incRecord, encodeForwardMsg] at h2
      rw [mkLogicalLetter_atWord ht act hact col hcol _ p hv1,
          mkLogicalLetter_atWord ht act hact col hcol _ p hv1] at h2
      exact congrArg Prod.snd h2
  -- Step 3: Any site with changed central tag has k = 4 and every path of length ≤ 6h stays in k = 4
  have hk_real_of_chg : ∀ i : Fin n, τ₁ i ≠ τ₂ i → k i = 4 := by
    intro i hne
    have hki := hk i
    have hct1 : (X i).L.centralTag = τ₁ i := rfl
    have hct2 : (Y i).L.centralTag = τ₂ i := rfl
    generalize hkeq : k i = ki at hki ⊢
    fin_cases ki
    · dsimp only [testByField] at hki
      exact (hne (hct1.symm.trans (hki.2.1.trans hct2))).elim
    · dsimp only [testByField] at hki
      exact (hne (hct1.symm.trans (hki.2.1.trans hct2))).elim
    · dsimp only [testByField] at hki
      exact (hne (hct1.symm.trans (hki.2.1.trans hct2))).elim
    · dsimp only [testByField] at hki
      exact (hne (hct1.symm.trans (hki.2.1.trans hct2))).elim
    · rfl
  have hk_const_path : ∀ (i₀ : Fin n), τ₁ i₀ ≠ τ₂ i₀ →
      ∀ (w : Word), w.length ≤ 6 * h → (∀ l ∈ w, l.1 < t.nGen) →
      k (actWord act i₀ w) = 4 := by
    intro i₀ hchg w
    refine List.reverseRecOn w ?_ ?_
    · intro _ _; simpa [actWord] using hk_real_of_chg i₀ hchg
    · intro w' l ih hlen hgen
      rcases l with ⟨g, b⟩
      have hg : g < t.nGen := hgen (g, b) (by simp)
      have hw'len : w'.length ≤ 6 * h := by simp at hlen; omega
      have hw'gen : ∀ x ∈ w', x.1 < t.nGen := fun x hx => hgen x (List.mem_append_left _ hx)
      have hkp : k (actWord act i₀ w') = 4 := ih hw'len hw'gen
      rw [actWord_append]
      by_contra hne
      have hne' : k (actWord act i₀ w') ≠ k (actWord act (actWord act i₀ w') [(g, b)]) := by
        rw [hkp]; exact fun heq => hne heq.symm
      have hball := hstep_ball (actWord act i₀ w') ⟨g, hg⟩ b hne'
      let v := freeReduce (wordInv w')
      have hv_mem : v ∈ wordBallList t.nGen (6 * h) := by
        rw [mem_wordBallList_iff]
        refine ⟨freeReduce_reduced _, (freeReduce_length_le _).trans (by simp [wordInv]; omega),
          freeReduce_gens _ fun x hx => ?_⟩
        simp only [wordInv, List.mem_map, List.mem_reverse] at hx
        rcases hx with ⟨y, hy, rfl⟩
        exact hw'gen y hy
      have hv_eq := hball v hv_mem
      have hback : actWord act (actWord act i₀ w') v = i₀ := by
        simp only [v, actWord_freeReduce]
        exact actWord_wordInv act i₀ w'
      rw [hback] at hv_eq
      exact hchg hv_eq
  -- Helper: when k j = 4, hasDetection on the actual tag arrays at j is false
  have hdet_false : ∀ j : Fin n, k j = 4 →
      hasDetection t
        (fun w => (τ₁ (actWord act j w)).1) (fun w => (τ₁ (actWord act j w)).2)
        (fun w => (τ₂ (actWord act j w)).1) (fun w => (τ₂ (actWord act j w)).2) = false := by
    intro j hkj
    have h5 : test5 t sw eZ (X j) (Y j) := by
      have := hk j; rw [hkj] at this; exact this
    have hraw := h5.2.2
    have hlookup : ∀ (m : ForwardMsg t sw.R n) (w : Word),
        w ∈ wordBallList t.nGen (6 * h + 1) →
        ((encodeForwardMsg ht sw act hact col hcol m j).L.atWord w).2 = (m (actWord act j w)).1 := by
      intro m w hw
      simp only [encodeForwardMsg]
      rw [mkLogicalLetter_atWord ht act hact col hcol _ j hw]
    have hEqDet : hasDetection t
        (fun w => ((X j).L.atWord w).2.1) (fun w => ((X j).L.atWord w).2.2)
        (fun w => ((Y j).L.atWord w).2.1) (fun w => ((Y j).L.atWord w).2.2) =
        hasDetection t
        (fun w => (τ₁ (actWord act j w)).1) (fun w => (τ₁ (actWord act j w)).2)
        (fun w => (τ₂ (actWord act j w)).1) (fun w => (τ₂ (actWord act j w)).2) := by
      have h0 : [] ∈ wordBallList t.nGen (6 * h + 1) := nil_mem_wordBallList _ _
      have h2h : ∀ w ∈ wordBallList t.nGen (2 * h), w ∈ wordBallList t.nGen (6 * h + 1) :=
        fun w hw => wordBallList_mono (by omega) hw
      dsimp only [hasDetection]
      have hr1 : (wordBallList t.nGen (2 * h)).any (fun w =>
          rule1Pair t w ((X j).L.atWord w).2.1 ((Y j).L.atWord w).2.1 ||
          rule1Pair t w ((X j).L.atWord w).2.2 ((Y j).L.atWord w).2.2) =
          (wordBallList t.nGen (2 * h)).any (fun w =>
          rule1Pair t w (τ₁ (actWord act j w)).1 (τ₂ (actWord act j w)).1 ||
          rule1Pair t w (τ₁ (actWord act j w)).2 (τ₂ (actWord act j w)).2) := by
        refine list_any_congr_mem fun w hw => ?_
        rw [hlookup m₁ w (h2h w hw), hlookup m₂ w (h2h w hw)]
      have hpair_mem : ∀ idx ∈ List.range (indexPairsList t).length,
          let uv := (indexPairsList t).getD idx ([], [])
          uv.1 ∈ wordBallList t.nGen (6 * h + 1) ∧
          uv.2 ∈ wordBallList t.nGen (6 * h + 1) ∧
          wordMul (wordInv uv.1) uv.2 ∈ wordBallList t.nGen (6 * h + 1) ∧
          wordInv (wordMul (wordInv uv.1) uv.2) ∈ wordBallList t.nGen (6 * h + 1) := by
        intro idx hidx
        rw [List.mem_range] at hidx
        have hget : (indexPairsList t).getD idx ([], []) = (indexPairsList t)[idx] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
        rw [hget]
        have hmem := mem_indexPairsList_mem (List.getElem_mem hidx)
        have hs := wordMul_mem_wordBallList (wordInv_mem_wordBallList hmem.1) hmem.2
        have hsinv := wordInv_mem_wordBallList hs
        exact ⟨wordBallList_mono (by omega) hmem.1, wordBallList_mono (by omega) hmem.2,
               wordBallList_mono (by omega) hs, wordBallList_mono (by omega) hsinv⟩
      have hr2 : (List.range (indexPairsList t).length).any (fun idx =>
          let uv := (indexPairsList t).getD idx ([], [])
          let u := uv.1; let v := uv.2
          let s := wordMul (wordInv u) v; let sinv := wordInv s
          let a := TagVal.elem (tagA t idx); let b := TagVal.elem (tagB t idx)
          let opp (a b x1 y1 x2 y2 : TagVal (tagPrime t)) : Bool :=
            (x1 == .blank && y1 == a && x2 == b && y2 == .blank) ||
            (x1 == a && y1 == .blank && x2 == .blank && y2 == b)
          (isUnorderedPair .blank a ((X j).L.atWord []).2.1 ((Y j).L.atWord []).2.1 &&
            !opp a b ((X j).L.atWord []).2.1 ((Y j).L.atWord []).2.1 ((X j).L.atWord s).2.2 ((Y j).L.atWord s).2.2) ||
          (isUnorderedPair .blank b ((X j).L.atWord []).2.2 ((Y j).L.atWord []).2.2 &&
            !opp b a ((X j).L.atWord []).2.2 ((Y j).L.atWord []).2.2 ((X j).L.atWord sinv).2.1 ((Y j).L.atWord sinv).2.1) ||
          opp a b ((X j).L.atWord u).2.1 ((Y j).L.atWord u).2.1 ((X j).L.atWord v).2.2 ((Y j).L.atWord v).2.2) =
          (List.range (indexPairsList t).length).any (fun idx =>
          let uv := (indexPairsList t).getD idx ([], [])
          let u := uv.1; let v := uv.2
          let s := wordMul (wordInv u) v; let sinv := wordInv s
          let a := TagVal.elem (tagA t idx); let b := TagVal.elem (tagB t idx)
          let opp (a b x1 y1 x2 y2 : TagVal (tagPrime t)) : Bool :=
            (x1 == .blank && y1 == a && x2 == b && y2 == .blank) ||
            (x1 == a && y1 == .blank && x2 == .blank && y2 == b)
          (isUnorderedPair .blank a (τ₁ (actWord act j [])).1 (τ₂ (actWord act j [])).1 &&
            !opp a b (τ₁ (actWord act j [])).1 (τ₂ (actWord act j [])).1 (τ₁ (actWord act j s)).2 (τ₂ (actWord act j s)).2) ||
          (isUnorderedPair .blank b (τ₁ (actWord act j [])).2 (τ₂ (actWord act j [])).2 &&
            !opp b a (τ₁ (actWord act j [])).2 (τ₂ (actWord act j [])).2 (τ₁ (actWord act j sinv)).1 (τ₂ (actWord act j sinv)).1) ||
          opp a b (τ₁ (actWord act j u)).1 (τ₂ (actWord act j u)).1 (τ₁ (actWord act j v)).2 (τ₂ (actWord act j v)).2) := by
        refine list_any_congr_mem fun idx hidx => ?_
        rcases hpair_mem idx hidx with ⟨hu, hv, hs, hsinv⟩
        dsimp only
        rw [hlookup m₁ [] h0, hlookup m₂ [] h0,
            hlookup m₁ _ hu, hlookup m₂ _ hu,
            hlookup m₁ _ hv, hlookup m₂ _ hv,
            hlookup m₁ _ hs, hlookup m₂ _ hs,
            hlookup m₁ _ hsinv, hlookup m₂ _ hsinv]
      have hbdC : (wordBallList t.nGen (2 * h)).any (fun w =>
          isUnorderedPair .blank (.elem (tagD t)) ((X j).L.atWord w).2.2 ((Y j).L.atWord w).2.2) =
          (wordBallList t.nGen (2 * h)).any (fun w =>
          isUnorderedPair .blank (.elem (tagD t)) (τ₁ (actWord act j w)).2 (τ₂ (actWord act j w)).2) := by
        refine list_any_congr_mem fun w hw => ?_
        rw [hlookup m₁ w (h2h w hw), hlookup m₂ w (h2h w hw)]
      have hbdB : (wordBallList t.nGen (2 * h)).any (fun w =>
          isUnorderedPair .blank (.elem (tagD t)) ((X j).L.atWord w).2.1 ((Y j).L.atWord w).2.1) =
          (wordBallList t.nGen (2 * h)).any (fun w =>
          isUnorderedPair .blank (.elem (tagD t)) (τ₁ (actWord act j w)).1 (τ₂ (actWord act j w)).1) := by
        refine list_any_congr_mem fun w hw => ?_
        rw [hlookup m₁ w (h2h w hw), hlookup m₂ w (h2h w hw)]
      have hbnC : (wordBallList t.nGen (2 * h)).any (fun w =>
          isBlank ((X j).L.atWord w).2.2 != isBlank ((Y j).L.atWord w).2.2) =
          (wordBallList t.nGen (2 * h)).any (fun w =>
          isBlank (τ₁ (actWord act j w)).2 != isBlank (τ₂ (actWord act j w)).2) := by
        refine list_any_congr_mem fun w hw => ?_
        rw [hlookup m₁ w (h2h w hw), hlookup m₂ w (h2h w hw)]
      have hbnB : (wordBallList t.nGen (2 * h)).any (fun w =>
          isBlank ((X j).L.atWord w).2.1 != isBlank ((Y j).L.atWord w).2.1) =
          (wordBallList t.nGen (2 * h)).any (fun w =>
          isBlank (τ₁ (actWord act j w)).1 != isBlank (τ₂ (actWord act j w)).1) := by
        refine list_any_congr_mem fun w hw => ?_
        rw [hlookup m₁ w (h2h w hw), hlookup m₂ w (h2h w hw)]
      rw [hr1, hr2, hbdC, hbdB, hbnC, hbnB, hlookup m₁ [] h0, hlookup m₂ [] h0]
    rw [← hEqDet, hraw]
  -- Step 4: Eliminate every possible central tag change using Rules 1–4
  -- 4.1: No change within 𝒜 in B or C
  have hno_inA_B : ∀ i : Fin n, ∀ a b : Fin (tagPrime t), a ≠ b →
      ¬ ((τ₁ i).1 = .elem a ∧ (τ₂ i).1 = .elem b) := by
    intro i a b hab ⟨h1, h2⟩
    have hchg : τ₁ i ≠ τ₂ i := fun heq => hab (by have := congrArg Prod.fst heq; rw [h1, h2] at this; exact TagVal.elem.inj this)
    set w := pairLabel t a b
    have hw : w ∈ wordBallList t.nGen (2 * h) := pairLabel_mem_wordBallList t a b
    have hwinv := wordInv_mem_wordBallList hw
    have hwinv_ball := (mem_wordBallList_iff _ _ _).mp hwinv
    have hwinv_len : (wordInv w).length ≤ 6 * h := hwinv_ball.2.1.trans (by omega)
    set j := actWord act i (wordInv w)
    have hkj : k j = 4 := hk_const_path i hchg (wordInv w) hwinv_len hwinv_ball.2.2
    have h1f := (hasDetection_false_r1 (hdet_false j hkj) hw).1
    have hback : actWord act j w = i := actWord_wordInv_left act i w
    rw [hback, h1, h2] at h1f
    simp [rule1Pair, bne_eq_false_iff_eq, hab, w] at h1f
  have hno_inA_C : ∀ i : Fin n, ∀ a b : Fin (tagPrime t), a ≠ b →
      ¬ ((τ₁ i).2 = .elem a ∧ (τ₂ i).2 = .elem b) := by
    intro i a b hab ⟨h1, h2⟩
    have hchg : τ₁ i ≠ τ₂ i := fun heq => hab (by have := congrArg Prod.snd heq; rw [h1, h2] at this; exact TagVal.elem.inj this)
    set w := pairLabel t a b
    have hw : w ∈ wordBallList t.nGen (2 * h) := pairLabel_mem_wordBallList t a b
    have hwinv := wordInv_mem_wordBallList hw
    have hwinv_ball := (mem_wordBallList_iff _ _ _).mp hwinv
    have hwinv_len : (wordInv w).length ≤ 6 * h := hwinv_ball.2.1.trans (by omega)
    set j := actWord act i (wordInv w)
    have hkj : k j = 4 := hk_const_path i hchg (wordInv w) hwinv_len hwinv_ball.2.2
    have h1f := (hasDetection_false_r1 (hdet_false j hkj) hw).2
    have hback : actWord act j w = i := actWord_wordInv_left act i w
    rw [hback, h1, h2] at h1f
    simp [rule1Pair, bne_eq_false_iff_eq, hab, w] at h1f
  -- 4.2: No {⊥, a_idx} in B and no {⊥, b_idx} in C
  have hno_rule2B : ∀ i : Fin n, ∀ idx < (indexPairsList t).length,
      isUnorderedPair .blank (.elem (tagA t idx)) (τ₁ i).1 (τ₂ i).1 = false := by
    intro i idx hidx
    by_contra htr
    simp only [Bool.not_eq_false] at htr
    have hchg : τ₁ i ≠ τ₂ i := by
      intro heq
      rw [isUnorderedPair_eq_true_iff] at htr
      have h1 := congrArg Prod.fst heq
      rw [h1] at htr
      rcases htr with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> cases (ha.symm.trans hb)
    have hr2i := hasDetection_false_r2 (hdet_false i (hk_real_of_chg i hchg)) hidx
    set uv := (indexPairsList t).getD idx ([], [])
    set u := uv.1; set v := uv.2
    set s := wordMul (wordInv u) v
    have hget : uv = (indexPairsList t)[idx] := by
      simp [uv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    have huv_mem : (u, v) ∈ indexPairsList t := by
      have := List.getElem_mem hidx
      rw [← hget] at this; exact this
    have hu_mem : u ∈ wordBallList t.nGen (2 * h) := (mem_indexPairsList_mem huv_mem).1
    have huinv_ball := (mem_wordBallList_iff _ _ _).mp (wordInv_mem_wordBallList hu_mem)
    have huinv_len : (wordInv u).length ≤ 6 * h := huinv_ball.2.1.trans (by omega)
    have hcMatchS :
        (((τ₁ i).1 == .blank && (τ₂ i).1 == .elem (tagA t idx) &&
          (τ₁ (actWord act i s)).2 == .elem (tagB t idx) && (τ₂ (actWord act i s)).2 == .blank) ||
         ((τ₁ i).1 == .elem (tagA t idx) && (τ₂ i).1 == .blank &&
          (τ₁ (actWord act i s)).2 == .blank && (τ₂ (actWord act i s)).2 == .elem (tagB t idx))) = true := by
      have h1 := hr2i.1
      simp only [actWord] at h1
      change (isUnorderedPair .blank (.elem (tagA t idx)) (τ₁ i).1 (τ₂ i).1 && !_) = false at h1
      rw [htr, Bool.true_and, Bool.not_eq_false'] at h1
      exact h1
    set j := actWord act i (wordInv u)
    have hr2j := (hasDetection_false_r2 (hdet_false j (hk_const_path i hchg (wordInv u) huinv_len huinv_ball.2.2)) hidx).2.2
    have hju : actWord act j u = i := actWord_wordInv_left act i u
    have hjv : actWord act j v = actWord act i s := by simp only [j, s, actWord_wordMul]
    change (((τ₁ (actWord act j u)).1 == .blank && (τ₂ (actWord act j u)).1 == .elem (tagA t idx) &&
             (τ₁ (actWord act j v)).2 == .elem (tagB t idx) && (τ₂ (actWord act j v)).2 == .blank) ||
            ((τ₁ (actWord act j u)).1 == .elem (tagA t idx) && (τ₂ (actWord act j u)).1 == .blank &&
             (τ₁ (actWord act j v)).2 == .blank && (τ₂ (actWord act j v)).2 == .elem (tagB t idx))) = false at hr2j
    rw [hju, hjv, hcMatchS] at hr2j
    exact Bool.noConfusion hr2j
  have hno_rule2C : ∀ i : Fin n, ∀ idx < (indexPairsList t).length,
      isUnorderedPair .blank (.elem (tagB t idx)) (τ₁ i).2 (τ₂ i).2 = false := by
    intro i idx hidx
    by_contra htr
    simp only [Bool.not_eq_false] at htr
    have hchg : τ₁ i ≠ τ₂ i := by
      intro heq
      rw [isUnorderedPair_eq_true_iff] at htr
      have h2 := congrArg Prod.snd heq
      rw [h2] at htr
      rcases htr with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> cases (ha.symm.trans hb)
    have hr2i := hasDetection_false_r2 (hdet_false i (hk_real_of_chg i hchg)) hidx
    set uv := (indexPairsList t).getD idx ([], [])
    set u := uv.1; set v := uv.2
    set s := wordMul (wordInv u) v
    have hget : uv = (indexPairsList t)[idx] := by
      simp [uv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    have huv_mem : (u, v) ∈ indexPairsList t := by
      have := List.getElem_mem hidx
      rw [← hget] at this; exact this
    have hv_mem : v ∈ wordBallList t.nGen (2 * h) := (mem_indexPairsList_mem huv_mem).2
    have hvinv_ball := (mem_wordBallList_iff _ _ _).mp (wordInv_mem_wordBallList hv_mem)
    have hvinv_len : (wordInv v).length ≤ 6 * h := hvinv_ball.2.1.trans (by omega)
    have hbMatchSinv :
        (((τ₁ i).2 == .blank && (τ₂ i).2 == .elem (tagB t idx) &&
          (τ₁ (actWord act i (wordInv s))).1 == .elem (tagA t idx) && (τ₂ (actWord act i (wordInv s))).1 == .blank) ||
         ((τ₁ i).2 == .elem (tagB t idx) && (τ₂ i).2 == .blank &&
          (τ₁ (actWord act i (wordInv s))).1 == .blank && (τ₂ (actWord act i (wordInv s))).1 == .elem (tagA t idx))) = true := by
      have h2 := hr2i.2.1
      simp only [actWord] at h2
      change (isUnorderedPair .blank (.elem (tagB t idx)) (τ₁ i).2 (τ₂ i).2 && !_) = false at h2
      rw [htr, Bool.true_and, Bool.not_eq_false'] at h2
      exact h2
    set j := actWord act i (wordInv v)
    have hr2j := (hasDetection_false_r2 (hdet_false j (hk_const_path i hchg (wordInv v) hvinv_len hvinv_ball.2.2)) hidx).2.2
    have hjv : actWord act j v = i := actWord_wordInv_left act i v
    have hju : actWord act j u = actWord act i (wordInv s) := by
      have hs_back : actWord act (actWord act j u) s = i := by
        simp only [s, actWord_wordMul, actWord_wordInv, hjv]
      rw [← hs_back, actWord_wordInv]
    change (((τ₁ (actWord act j u)).1 == .blank && (τ₂ (actWord act j u)).1 == .elem (tagA t idx) &&
             (τ₁ (actWord act j v)).2 == .elem (tagB t idx) && (τ₂ (actWord act j v)).2 == .blank) ||
            ((τ₁ (actWord act j u)).1 == .elem (tagA t idx) && (τ₂ (actWord act j u)).1 == .blank &&
             (τ₁ (actWord act j v)).2 == .blank && (τ₂ (actWord act j v)).2 == .elem (tagB t idx))) = false at hr2j
    rw [hju, hjv] at hr2j
    have hswap : ∀ (c1 c2 b1 b2 : TagVal (tagPrime t)),
        ((c1 == .blank && c2 == .elem (tagB t idx) && b1 == .elem (tagA t idx) && b2 == .blank) ||
         (c1 == .elem (tagB t idx) && c2 == .blank && b1 == .blank && b2 == .elem (tagA t idx))) =
        ((b1 == .blank && b2 == .elem (tagA t idx) && c1 == .elem (tagB t idx) && c2 == .blank) ||
         (b1 == .elem (tagA t idx) && b2 == .blank && c1 == .blank && c2 == .elem (tagB t idx))) := by
      intro c1 c2 b1 b2
      rw [Bool.or_comm]
      congr 1 <;> simp only [Bool.and_assoc] <;>
        cases (c1 == .blank) <;> cases (c2 == .elem (tagB t idx)) <;>
        cases (b1 == .elem (tagA t idx)) <;> cases (b2 == .blank) <;>
        cases (c1 == .elem (tagB t idx)) <;> cases (c2 == .blank) <;>
        cases (b1 == .blank) <;> cases (b2 == .elem (tagA t idx)) <;> rfl
    rw [← hswap, hbMatchSinv] at hr2j
    exact Bool.noConfusion hr2j
  have hisRule2B_false : ∀ i : Fin n,
      ((List.range (indexPairsList t).length).any fun idx =>
        isUnorderedPair .blank (.elem (tagA t idx)) (τ₁ i).1 (τ₂ i).1) = false := by
    intro i; rw [List.any_eq_false]; intro idx hidx; rw [List.mem_range] at hidx; simp [hno_rule2B i idx hidx]
  have hisRule2C_false : ∀ i : Fin n,
      ((List.range (indexPairsList t).length).any fun idx =>
        isUnorderedPair .blank (.elem (tagB t idx)) (τ₁ i).2 (τ₂ i).2) = false := by
    intro i; rw [List.any_eq_false]; intro idx hidx; rw [List.mem_range] at hidx; simp [hno_rule2C i idx hidx]
  -- 4.3: No {⊥, D} in B or C (caught by Rule 4)
  have hno_blankD_B : ∀ i : Fin n,
      isUnorderedPair .blank (.elem (tagD t)) (τ₁ i).1 (τ₂ i).1 = false := by
    intro i
    by_contra htr
    simp only [Bool.not_eq_false] at htr
    rw [isUnorderedPair_eq_true_iff] at htr
    have hchg : τ₁ i ≠ τ₂ i := by
      intro heq; have h1 := congrArg Prod.fst heq; rw [h1] at htr
      rcases htr with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> cases (ha.symm.trans hb)
    have hr4 := hasDetection_false_r4B (hdet_false i (hk_real_of_chg i hchg))
    simp only [actWord, hisRule2B_false i] at hr4
    rcases htr with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb, isUnorderedPair] at hr4
  have hno_blankD_C : ∀ i : Fin n,
      isUnorderedPair .blank (.elem (tagD t)) (τ₁ i).2 (τ₂ i).2 = false := by
    intro i
    by_contra htr
    simp only [Bool.not_eq_false] at htr
    rw [isUnorderedPair_eq_true_iff] at htr
    have hchg : τ₁ i ≠ τ₂ i := by
      intro heq; have h2 := congrArg Prod.snd heq; rw [h2] at htr
      rcases htr with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> cases (ha.symm.trans hb)
    have hr4 := hasDetection_false_r4C (hdet_false i (hk_real_of_chg i hchg))
    simp only [actWord, hisRule2C_false i] at hr4
    rcases htr with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb, isUnorderedPair] at hr4
  -- 4.4: No {⊥, L} in B or C (caught by Rule 3 since no {⊥, D} exists)
  have hno_blankL_B : ∀ i : Fin n,
      isUnorderedPair .blank .markL (τ₁ i).1 (τ₂ i).1 = false := by
    intro i
    by_contra htr
    simp only [Bool.not_eq_false] at htr
    have hchg : τ₁ i ≠ τ₂ i := by
      intro heq; rw [isUnorderedPair_eq_true_iff] at htr
      have h1 := congrArg Prod.fst heq; rw [h1] at htr
      rcases htr with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> cases (ha.symm.trans hb)
    have hr3 := (hasDetection_false_r3 (hdet_false i (hk_real_of_chg i hchg))).1
    simp only [actWord] at hr3
    have hcD : ((wordBallList t.nGen (2 * h)).any fun w =>
        isUnorderedPair .blank (.elem (tagD t)) (τ₁ (actWord act i w)).2 (τ₂ (actWord act i w)).2) = false := by
      rw [List.any_eq_false]; intro w _; simp [hno_blankD_C]
    rw [htr, hcD] at hr3
    exact Bool.noConfusion hr3
  have hno_blankL_C : ∀ i : Fin n,
      isUnorderedPair .blank .markL (τ₁ i).2 (τ₂ i).2 = false := by
    intro i
    by_contra htr
    simp only [Bool.not_eq_false] at htr
    have hchg : τ₁ i ≠ τ₂ i := by
      intro heq; rw [isUnorderedPair_eq_true_iff] at htr
      have h2 := congrArg Prod.snd heq; rw [h2] at htr
      rcases htr with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> cases (ha.symm.trans hb)
    have hr3 := (hasDetection_false_r3 (hdet_false i (hk_real_of_chg i hchg))).2.1
    simp only [actWord] at hr3
    have hbD : ((wordBallList t.nGen (2 * h)).any fun w =>
        isUnorderedPair .blank (.elem (tagD t)) (τ₁ (actWord act i w)).1 (τ₂ (actWord act i w)).1) = false := by
      rw [List.any_eq_false]; intro w _; simp [hno_blankD_B]
    rw [htr, hbD] at hr3
    exact Bool.noConfusion hr3
  -- 4.5: Blank status never changes in B or C
  have hno_blankChg_B : ∀ i : Fin n, (isBlank (τ₁ i).1 != isBlank (τ₂ i).1) = false := by
    intro i
    by_contra htr
    simp only [Bool.not_eq_false] at htr
    have hchg : τ₁ i ≠ τ₂ i := by
      intro heq; have h1 := congrArg Prod.fst heq; rw [h1] at htr; simp at htr
    have hr4 := hasDetection_false_r4B (hdet_false i (hk_real_of_chg i hchg))
    simp only [actWord, hisRule2B_false i, hno_blankL_B i] at hr4
    cases hx : (τ₁ i).1 <;> cases hy : (τ₂ i).1 <;>
      simp [isBlank, isUnorderedPair, hx, hy] at htr hr4
  have hno_blankChg_C : ∀ i : Fin n, (isBlank (τ₁ i).2 != isBlank (τ₂ i).2) = false := by
    intro i
    by_contra htr
    simp only [Bool.not_eq_false] at htr
    have hchg : τ₁ i ≠ τ₂ i := by
      intro heq; have h2 := congrArg Prod.snd heq; rw [h2] at htr; simp at htr
    have hr4 := hasDetection_false_r4C (hdet_false i (hk_real_of_chg i hchg))
    simp only [actWord, hisRule2C_false i, hno_blankL_C i] at hr4
    cases hx : (τ₁ i).2 <;> cases hy : (τ₂ i).2 <;>
      simp [isBlank, isUnorderedPair, hx, hy] at htr hr4
  -- 4.6: No {D, L} in B or C (caught by Rule 3 since blank status never changes)
  have hno_DL_B : ∀ i : Fin n,
      isUnorderedPair (.elem (tagD t)) .markL (τ₁ i).1 (τ₂ i).1 = false := by
    intro i
    by_contra htr
    simp only [Bool.not_eq_false] at htr
    have hchg : τ₁ i ≠ τ₂ i := by
      intro heq; rw [isUnorderedPair_eq_true_iff] at htr
      have h1 := congrArg Prod.fst heq; rw [h1] at htr
      rcases htr with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> cases (ha.symm.trans hb)
    have hr3 := (hasDetection_false_r3 (hdet_false i (hk_real_of_chg i hchg))).2.2.1
    simp only [actWord] at hr3
    have hcBN : ((wordBallList t.nGen (2 * h)).any fun w =>
        isBlank (τ₁ (actWord act i w)).2 != isBlank (τ₂ (actWord act i w)).2) = false := by
      rw [List.any_eq_false]; intro w _; simp [hno_blankChg_C]
    rw [htr, hcBN] at hr3
    exact Bool.noConfusion hr3
  have hno_DL_C : ∀ i : Fin n,
      isUnorderedPair (.elem (tagD t)) .markL (τ₁ i).2 (τ₂ i).2 = false := by
    intro i
    by_contra htr
    simp only [Bool.not_eq_false] at htr
    have hchg : τ₁ i ≠ τ₂ i := by
      intro heq; rw [isUnorderedPair_eq_true_iff] at htr
      have h2 := congrArg Prod.snd heq; rw [h2] at htr
      rcases htr with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> cases (ha.symm.trans hb)
    have hr3 := (hasDetection_false_r3 (hdet_false i (hk_real_of_chg i hchg))).2.2.2
    simp only [actWord] at hr3
    have hbBN : ((wordBallList t.nGen (2 * h)).any fun w =>
        isBlank (τ₁ (actWord act i w)).1 != isBlank (τ₂ (actWord act i w)).1) = false := by
      rw [List.any_eq_false]; intro w _; simp [hno_blankChg_B]
    rw [htr, hbBN] at hr3
    exact Bool.noConfusion hr3
  -- 4.7: All central tags agree!
  have hτ_eq : ∀ i : Fin n, τ₁ i = τ₂ i := by
    intro i
    have hB : (τ₁ i).1 = (τ₂ i).1 := by
      by_contra hne
      have hchg : τ₁ i ≠ τ₂ i := fun h => hne (congrArg Prod.fst h)
      have hr4 := hasDetection_false_r4B (hdet_false i (hk_real_of_chg i hchg))
      simp only [actWord, hisRule2B_false i, hno_blankL_B i, hno_DL_B i] at hr4
      have hbn := hno_blankChg_B i
      cases hx : (τ₁ i).1 <;> cases hy : (τ₂ i).1
      · exact hne (hx.trans hy.symm)
      · simp [isBlank, hx, hy] at hbn
      · simp [isBlank, hx, hy] at hbn
      · simp [isBlank, hx, hy] at hbn
      · exact hne (hx.trans hy.symm)
      · simp [hx, hy] at hr4
      · simp [isBlank, hx, hy] at hbn
      · simp [hx, hy] at hr4
      · rename_i a b
        exact hno_inA_B i a b (fun h => hne (by rw [hx, hy, h])) ⟨hx, hy⟩
    have hC : (τ₁ i).2 = (τ₂ i).2 := by
      by_contra hne
      have hchg : τ₁ i ≠ τ₂ i := fun h => hne (congrArg Prod.snd h)
      have hr4 := hasDetection_false_r4C (hdet_false i (hk_real_of_chg i hchg))
      simp only [actWord, hisRule2C_false i, hno_blankL_C i, hno_DL_C i] at hr4
      have hbn := hno_blankChg_C i
      cases hx : (τ₁ i).2 <;> cases hy : (τ₂ i).2
      · exact hne (hx.trans hy.symm)
      · simp [isBlank, hx, hy] at hbn
      · simp [isBlank, hx, hy] at hbn
      · simp [isBlank, hx, hy] at hbn
      · exact hne (hx.trans hy.symm)
      · simp [hx, hy] at hr4
      · simp [isBlank, hx, hy] at hbn
      · simp [hx, hy] at hr4
      · rename_i a b
        exact hno_inA_C i a b (fun h => hne (by rw [hx, hy, h])) ⟨hx, hy⟩
    exact Prod.ext hB hC
  -- Step 5: All logical letters agree, so all records agree; hence (a, r) agrees on every edge!
  have hL_eq : ∀ i : Fin n, (X i).L = (Y i).L := by
    intro i
    have hτfun : (fun j => (m₁ j).1) = (fun j => (m₂ j).1) := funext hτ_eq
    simp only [X, Y, encodeForwardMsg, hτfun]
  have houtAR_eq : ∀ (i : Fin n) (g : Fin t.nGen),
      (X i).outA g = (Y i).outA g ∧ (X i).outR g = (Y i).outR g := by
    intro i g
    by_cases hsw_k : k i ≠ k (act g i)
    · exact ⟨(hedge_switch i g hsw_k).2.1, (hedge_switch i g hsw_k).2.2⟩
    · push Not at hsw_k
      have hrecO : (X i).L.outRecord g = (Y i).L.outRecord g := by rw [hL_eq i]
      have hrecI : (X (act g i)).L.incRecord g = (Y (act g i)).L.incRecord g := by rw [hL_eq (act g i)]
      have houtA : (X i).outA g = (Y i).outA g := by
        have hki := hk i
        have hkj := hk (act g i)
        rw [← hsw_k] at hkj
        generalize hfield : k i = ki at hki hkj
        fin_cases ki
        · dsimp only [testByField] at hki; exact congrFun hki.2.2 g
        · dsimp only [testByField] at hki hkj
          have hf := hki.2.2.1 g hrecO
          have hs := hkj.2.2.2 g hrecI
          rw [← hrec_edge m₁ i g, ← hrec_edge m₂ i g,
              ← houtA_edge m₁ i g, ← houtA_edge m₂ i g] at hs
          rw [hrecO] at hf hs
          apply Fin.ext
          have h1 := Nat.div_add_mod ((X i).outA g).val (portPrime t g ((Y i).L.outRecord g))
          have h2 := Nat.div_add_mod ((Y i).outA g).val (portPrime t g ((Y i).L.outRecord g))
          simp only [firstCoord, secondCoord] at hf hs
          rw [← h1, ← h2, hs, hf]
        · dsimp only [testByField] at hki hkj
          have hs := hki.2.2.1 g hrecO
          have hf := hkj.2.2.2 g hrecI
          rw [← hrec_edge m₁ i g, ← hrec_edge m₂ i g,
              ← houtA_edge m₁ i g, ← houtA_edge m₂ i g] at hf
          rw [hrecO] at hf hs
          apply Fin.ext
          have h1 := Nat.div_add_mod ((X i).outA g).val (portPrime t g ((Y i).L.outRecord g))
          have h2 := Nat.div_add_mod ((Y i).outA g).val (portPrime t g ((Y i).L.outRecord g))
          simp only [firstCoord, secondCoord] at hf hs
          rw [← h1, ← h2, hs, hf]
        · dsimp only [testByField] at hki; exact congrFun hki.2.2 g
        · dsimp only [testByField] at hki; exact congrFun hki.2.1 g
      refine ⟨houtA, ?_⟩
      have hout := (testByField_portsPass (hk i) g).1
      have hinc := (testByField_portsPass (hk (act g i)) g).2
      rw [← hsw_k] at hinc
      change sw.outPass nZ (k i) (portZOut t sw eZ (X i) g, (X i).outR g)
          (portZOut t sw eZ (Y i) g, (Y i).outR g) at hout
      change sw.incPass nZ (k i) (portZInc t sw eZ (X (act g i)) g, (X (act g i)).incR g)
          (portZInc t sw eZ (Y (act g i)) g, (Y (act g i)).incR g) at hinc
      rw [← hportZ_edge m₁ i g, ← hportZ_edge m₂ i g,
          ← houtR_edge m₁ i g, ← houtR_edge m₂ i g] at hinc
      have hz : portZOut t sw eZ (X i) g = portZOut t sw eZ (Y i) g := by
        simp only [portZOut, hrecO, houtA]
      rw [hz] at hout hinc
      exact hsw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (k i) _ _ _ hout hinc
  funext i
  refine Prod.ext (hτ_eq i) (Prod.ext (funext fun g => (houtAR_eq i g).1)
    (funext fun g => (houtAR_eq i g).2))

/-- **Proposition 4** (forward `Q^n`-code): a perfect finite right action of `t` on `n > 0` points
implies `Nonempty (LogicalLetter t)` and `alpha (graphA t sw eZ) n = (QParam t sw.R) ^ n`. -/
theorem prop4_forward_code (t : PermTestData) (ht : t.Valid) (sw : SwitchData)
    (hsw : sw.Valid (max 1 (Fintype.card (PortZ t))))
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t)))
    (n : ℕ) (hact : t.HasPerfectAction n) :
    Nonempty (LogicalLetter t) ∧ alpha (graphA t sw eZ) n = (QParam t sw.R) ^ n := by
  rcases hact with ⟨hn, act, hact_pass⟩
  obtain ⟨col, hcol⟩ := exists_distance_coloring t n act
  refine ⟨⟨mkLogicalLetter ht act hact_pass col hcol (fun _ => (.blank, .blank)) ⟨0, hn⟩⟩, ?_⟩
  apply le_antisymm
  · exact (alpha_le_fit (graphA t sw eZ) n (fitMat41_isFitting t sw hsw eZ)).trans
      (Nat.pow_le_pow_left (fitMat41_rank_le t sw hsw eZ) n)
  · have hsep := encodeForwardMsg_separates ht sw hsw eZ act hact_pass col hcol
    have hle := hsep.le_alpha
    rwa [card_forwardMsg] at hle

/-! ## Section 5: Computable `nthPrime` and `Primrec` combinators -/

/-- Decidable primality check on `ℕ`. -/
def isPrimeBool (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range n).all fun d => decide (d < 2) || decide (n % d ≠ 0)

theorem isPrimeBool_iff (n : ℕ) : isPrimeBool n = true ↔ n.Prime := by
  unfold isPrimeBool
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, ne_eq]
  rw [Nat.prime_def_lt']
  constructor
  · rintro ⟨h2, hall⟩
    refine ⟨h2, fun m hm2 hmn hdvd => ?_⟩
    rcases hall m hmn with hlt | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨h2, hndvd⟩
    refine ⟨h2, fun d hd => ?_⟩
    by_cases hlt : d < 2
    · exact Or.inl hlt
    · refine Or.inr fun hmod => hndvd d (by omega) hd (Nat.dvd_of_mod_eq_zero hmod)

/-- Least prime strictly greater than `p`, using Euclid's bound `p! + 1`. -/
def nextPrime (p : ℕ) : ℕ :=
  ((List.range (p.factorial + 2)).find? fun m => decide (p < m) && isPrimeBool m).getD 2

theorem nextPrime_spec (p : ℕ) :
    (nextPrime p).Prime ∧ p < nextPrime p ∧ ∀ m, p < m → m < nextPrime p → ¬ m.Prime := by
  let pred : ℕ → Bool := fun m => decide (p < m) && isPrimeBool m
  have hex : ∃ m ∈ List.range (p.factorial + 2), pred m = true := by
    let q := Nat.minFac (p.factorial + 1)
    have hq_prime : q.Prime := Nat.minFac_prime (by have := Nat.factorial_pos p; omega)
    have hq_gt : p < q := by
      by_contra hle; push Not at hle
      have h1 : q ∣ p.factorial := Nat.dvd_factorial hq_prime.pos hle
      have h2 : q ∣ p.factorial + 1 := Nat.minFac_dvd _
      exact hq_prime.not_dvd_one ((Nat.dvd_add_right h1).mp h2)
    have hq_le : q ≤ p.factorial + 1 := Nat.minFac_le (by positivity)
    refine ⟨q, List.mem_range.mpr (by omega), ?_⟩
    simp [pred, hq_gt, (isPrimeBool_iff q).mpr hq_prime]
  cases hfind : (List.range (p.factorial + 2)).find? pred with
  | none =>
    obtain ⟨m, hm, hpm⟩ := hex
    have hfalse := List.find?_eq_none.mp hfind m hm
    simp [hpm] at hfalse
  | some q =>
    have hnp : nextPrime p = q := by simp [nextPrime, pred, hfind]
    rw [hnp]
    have hq_pred : pred q = true := List.find?_some hfind
    have hq_mem : q ∈ List.range (p.factorial + 2) := List.mem_of_find?_eq_some hfind
    simp only [pred, Bool.and_eq_true, decide_eq_true_eq, isPrimeBool_iff] at hq_pred
    refine ⟨hq_pred.2, hq_pred.1, fun m hpm hmq hm_prime => ?_⟩
    have hm_lt : m < p.factorial + 2 := lt_trans hmq (List.mem_range.mp hq_mem)
    obtain ⟨_, l₁, l₂, heq, hl₁⟩ := List.find?_eq_some_iff_append.mp hfind
    have hq_idx : l₁.length = q := by
      have hopt : (List.range (p.factorial + 2))[l₁.length]? = some q := by
        rw [heq, List.getElem?_append_right le_rfl]; simp
      have hlen : l₁.length < p.factorial + 2 := by
        have := congrArg List.length heq; simp at this; omega
      rw [List.getElem?_range hlen] at hopt
      exact Option.some.inj hopt
    have hm_in_l1 : m ∈ l₁ := by
      have hml : m < l₁.length := by omega
      have hopt : (l₁ ++ q :: l₂)[m]? = some m := by
        rw [← heq, List.getElem?_range hm_lt]
      rw [List.getElem?_append_left hml] at hopt
      exact List.mem_of_getElem? hopt
    have hfalse := hl₁ m hm_in_l1
    have htrue : pred m = true := by simp [pred, hpm, (isPrimeBool_iff m).mpr hm_prime]
    simp [htrue] at hfalse

/-- Computable `k`-th prime (`0 ↦ 2, 1 ↦ 3, 2 ↦ 5, ...`). -/
def nthPrime : ℕ → ℕ
  | 0 => 2
  | k + 1 => nextPrime (nthPrime k)

theorem nthPrime_eq_nat_nth (k : ℕ) : nthPrime k = Nat.nth Nat.Prime k := by
  induction k with
  | zero =>
    have h0 : Nat.count Nat.Prime 2 = 0 := by decide
    have := Nat.nth_count Nat.prime_two
    rw [h0] at this
    exact this.symm
  | succ k ih =>
    have hspec := nextPrime_spec (nthPrime k)
    have hlt_r : nthPrime k < Nat.nth Nat.Prime (k + 1) := by
      rw [ih]
      exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k)
    have hr_prime : (Nat.nth Nat.Prime (k + 1)).Prime :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    have hle1 : nextPrime (nthPrime k) ≤ Nat.nth Nat.Prime (k + 1) := by
      by_contra hgt; push Not at hgt
      exact hspec.2.2 _ hlt_r hgt hr_prime
    have hle2 : Nat.nth Nat.Prime (k + 1) ≤ nextPrime (nthPrime k) := by
      have hcnt : k < Nat.count Nat.Prime (nextPrime (nthPrime k)) := by
        by_contra hle; push Not at hle
        have hmono := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hle
        rw [Nat.nth_count hspec.1, ← ih] at hmono
        exact not_lt_of_ge hmono hspec.2.1
      have hmono := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.succ_le_of_lt hcnt)
      rwa [Nat.nth_count hspec.1] at hmono
    exact le_antisymm hle1 hle2

/-! ### Reusable `Primrec` combinators -/

theorem primrec_pow' : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec.nat_iff.mpr Nat.Primrec.pow

theorem primrec_factorial : Primrec Nat.factorial := by
  have hg : Primrec₂ (fun (_ : Unit) (p : ℕ × ℕ) => (p.1 + 1) * p.2) :=
    Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  have h := Primrec.nat_rec (Primrec.const (α := Unit) 1) hg
  exact (h.comp (Primrec.const ()) Primrec.id).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ k ih => simp only [Nat.factorial_succ, id_eq, ← ih]

theorem primrec_nat_max : Primrec₂ (max : ℕ → ℕ → ℕ) :=
  (Primrec.ite (PrimrecRel.comp Primrec.nat_le Primrec.fst Primrec.snd)
    Primrec.snd Primrec.fst).of_eq fun ⟨a, b⟩ => by
      dsimp only
      by_cases h : a ≤ b
      · simp [h]
      · simp [h, max_eq_left (le_of_not_ge h)]

theorem primrec_bool_not : Primrec (fun b : Bool => !b) :=
  (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const true))
    (Primrec.const false) (Primrec.const true)).of_eq fun b => by cases b <;> rfl

theorem primrec_bool_and : Primrec₂ (fun a b : Bool => a && b) :=
  (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
    Primrec.snd (Primrec.const false)).of_eq fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl

theorem primrec_bool_or : Primrec₂ (fun a b : Bool => a || b) :=
  (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
    (Primrec.const true) Primrec.snd).of_eq fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl

theorem primrec_beq {α : Type*} [Primcodable α] [BEq α] [LawfulBEq α] :
    Primrec₂ (fun a b : α => a == b) := by
  let : DecidableEq α := fun a b => decidable_of_iff ((a == b) = true) beq_iff_eq
  exact Primrec₂.of_eq Primrec.eq.decide fun a b => Bool.eq_iff_iff.mpr (by simp)

theorem primrec_bne {α : Type*} [Primcodable α] [BEq α] [LawfulBEq α] :
    Primrec₂ (fun a b : α => a != b) :=
  (primrec_bool_not.comp primrec_beq).of_eq fun ⟨a, b⟩ => by simp [bne]

theorem primrec_list_getD' {α : Type*} [Primcodable α] :
    Primrec (fun p : List α × ℕ × α => p.1.getD p.2.1 p.2.2) :=
  (Primrec.option_getD.comp
    (Primrec.list_getElem?.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)).of_eq fun _ => List.getD_eq_getElem?_getD.symm

theorem primrec_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).any (p a) := by
  have heq : ∀ (l : List β) (q : β → Bool),
      l.any q = l.foldl (fun acc x => acc || q x) false := by
    intro l q
    suffices ∀ init, (init || l.any q) = l.foldl (fun acc x => acc || q x) init by
      simpa using this false
    induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.any_cons, List.foldl_cons, ← ih, Bool.or_assoc]
  have hh : Primrec₂ (fun (a : α) (sb : Bool × β) => sb.1 || p a sb.2) :=
    primrec_bool_or.comp (Primrec.fst.comp Primrec.snd)
      (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
  exact (Primrec.list_foldl hf (Primrec.const false) hh).of_eq fun a => (heq (f a) (p a)).symm

theorem primrec_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).all (p a) := by
  have heq : ∀ (l : List β) (q : β → Bool),
      l.all q = l.foldl (fun acc x => acc && q x) true := by
    intro l q
    suffices ∀ init, (init && l.all q) = l.foldl (fun acc x => acc && q x) init by
      simpa using this true
    induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.all_cons, List.foldl_cons, ← ih, Bool.and_assoc]
  have hh : Primrec₂ (fun (a : α) (sb : Bool × β) => sb.1 && p a sb.2) :=
    primrec_bool_and.comp (Primrec.fst.comp Primrec.snd)
      (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
  exact (Primrec.list_foldl hf (Primrec.const true) hh).of_eq fun a => (heq (f a) (p a)).symm

theorem primrec_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).filter (p a) := by
  have heq : ∀ (l : List β) (q : β → Bool),
      l.filter q = (l.foldl (fun acc x => if q x then x :: acc else acc) []).reverse := by
    intro l q
    suffices ∀ acc : List β, acc.reverse ++ l.filter q =
        (l.foldl (fun acc x => if q x then x :: acc else acc) acc).reverse by
      simpa using this []
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.filter_cons, List.foldl_cons]
      cases hq : q x
      · simp [ih]
      · simp [← ih]
  have hh : Primrec₂ (fun (a : α) (sb : List β × β) => if p a sb.2 then sb.2 :: sb.1 else sb.1) :=
    Primrec.ite (Primrec.eq.comp (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd)) (Primrec.const true))
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd)
  exact (Primrec.list_reverse.comp (Primrec.list_foldl hf (Primrec.const []) hh)).of_eq
    fun a => (heq (f a) (p a)).symm

theorem primrec_list_flatMap {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α → β → List γ} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun a => (f a).flatMap (g a) := by
  have heq : ∀ (l : List β) (h : β → List γ),
      l.flatMap h = l.foldl (fun acc x => acc ++ h x) [] := by
    intro l h
    suffices ∀ acc : List γ, acc ++ l.flatMap h = l.foldl (fun acc x => acc ++ h x) acc by
      simpa using this []
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.flatMap_cons, List.foldl_cons, ← ih, List.append_assoc]
  have hh : Primrec₂ (fun (a : α) (sb : List γ × β) => sb.1 ++ g a sb.2) :=
    Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
      (hg.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
  exact (Primrec.list_foldl hf (Primrec.const []) hh).of_eq fun a => (heq (f a) (g a)).symm

theorem primrec_list_filterMap {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α → β → Option γ} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun a => (f a).filterMap (g a) := by
  have heq : ∀ (l : List β) (h : β → Option γ),
      l.filterMap h = (l.foldl (fun acc x => Option.casesOn (motive := fun _ => List γ) (h x) acc (fun y => y :: acc)) []).reverse := by
    intro l h
    suffices ∀ acc : List γ, acc.reverse ++ l.filterMap h =
        (l.foldl (fun acc x => Option.casesOn (motive := fun _ => List γ) (h x) acc (fun y => y :: acc)) acc).reverse by
      simpa using this []
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.filterMap_cons, List.foldl_cons]
      cases hh : h x
      · simp [ih]
      · simp [← ih]
  have hcons : Primrec₂ (fun (p : α × List γ × β) (y : γ) => y :: p.2.1) :=
    Primrec.list_cons.comp Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have hh : Primrec₂ (fun (a : α) (sb : List γ × β) =>
      Option.casesOn (motive := fun _ => List γ) (g a sb.2) sb.1 (fun y => y :: sb.1)) :=
    Primrec.option_casesOn (hg.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd) hcons
  exact (Primrec.list_reverse.comp (Primrec.list_foldl hf (Primrec.const []) hh)).of_eq
    fun a => (heq (f a) (g a)).symm

theorem primrec_list_find? {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).find? (p a) := by
  have heq : ∀ (l : List β) (q : β → Bool),
      l.find? q = l.foldl (fun acc x => Option.casesOn (motive := fun _ => Option β) acc (if q x then some x else none) some) none := by
    intro l q
    suffices ∀ acc : Option β, (Option.casesOn (motive := fun _ => Option β) acc (l.find? q) some) =
        l.foldl (fun acc x => Option.casesOn (motive := fun _ => Option β) acc (if q x then some x else none) some) acc by
      simpa using this none
    induction l with
    | nil => intro acc; cases acc <;> rfl
    | cons x xs ih =>
      intro acc
      cases acc with
      | some y => simpa [List.foldl_cons] using ih (some y)
      | none =>
        simp only [List.find?_cons, List.foldl_cons]
        cases hq : q x
        · simpa using ih none
        · simpa using ih (some x)
  have hsome : Primrec₂ (fun (_ : α × Option β × β) (y : β) => some y) :=
    Primrec.option_some.comp Primrec.snd
  have hh : Primrec₂ (fun (a : α) (sb : Option β × β) =>
      Option.casesOn (motive := fun _ => Option β) sb.1 (if p a sb.2 then some sb.2 else none) some) :=
    Primrec.option_casesOn (Primrec.fst.comp Primrec.snd)
      (Primrec.ite (Primrec.eq.comp (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd)) (Primrec.const true))
        (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.const none))
      hsome
  exact (Primrec.list_foldl hf (Primrec.const none) hh).of_eq fun a => (heq (f a) (p a)).symm

theorem primrec_list_idxOf {α : Type*} [Primcodable α] [BEq α] [LawfulBEq α] :
    Primrec₂ (fun (l : List α) (x : α) => l.idxOf x) := by
  have heq : ∀ (l : List α) (x : α), l.idxOf x = l.findIdx (fun y => y == x) := by
    intro l x
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.idxOf_cons, List.findIdx_cons, ih]
  have hp : Primrec₂ (fun (p : List α × α) (y : α) => y == p.2) :=
    primrec_beq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
  exact (Primrec.list_findIdx Primrec.fst hp).of_eq fun ⟨l, x⟩ => (heq l x).symm

theorem primrec_list_eraseDups {α : Type*} [Primcodable α] [BEq α] [LawfulBEq α] :
    Primrec (fun l : List α => l.eraseDups) := by
  have heq : ∀ (l acc : List α),
      List.eraseDupsBy.loop (fun x y => x == y) l acc =
      (l.foldl (fun acc x => if acc.any (fun y => x == y) then acc else x :: acc) acc).reverse := by
    intro l
    induction l with
    | nil => intro acc; simp [List.eraseDupsBy.loop]
    | cons x xs ih =>
      intro acc
      simp only [List.eraseDupsBy.loop, List.foldl_cons]
      cases acc.any (fun y => x == y) <;> simp [ih]
  have hany : Primrec (fun p : List α × List α × α => p.2.1.any fun y => p.2.2 == y) :=
    primrec_list_any (Primrec.fst.comp Primrec.snd)
      (primrec_beq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  have hh : Primrec₂ (fun (_ : List α) (sb : List α × α) =>
      if sb.1.any (fun y => sb.2 == y) then sb.1 else sb.2 :: sb.1) :=
    Primrec.ite (Primrec.eq.comp hany (Primrec.const true))
      (Primrec.fst.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))
  exact (Primrec.list_reverse.comp (Primrec.list_foldl Primrec.id (Primrec.const []) hh)).of_eq
    fun l => (heq l []).symm

theorem primrec_isPrimeBool : Primrec isPrimeBool := by
  unfold isPrimeBool
  refine primrec_bool_and.comp
    ((PrimrecRel.comp Primrec.nat_le (Primrec.const 2) Primrec.id).decide) ?_
  refine primrec_list_all Primrec.list_range ?_
  exact primrec_bool_or.comp
    ((PrimrecRel.comp Primrec.nat_lt Primrec.snd (Primrec.const 2)).decide)
    (primrec_bool_not.comp
      ((Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst Primrec.snd) (Primrec.const 0)).decide))

theorem primrec_nextPrime : Primrec nextPrime := by
  unfold nextPrime
  refine Primrec.option_getD.comp ?_ (Primrec.const 2)
  refine primrec_list_find?
    (Primrec.list_range.comp (Primrec.nat_add.comp primrec_factorial (Primrec.const 2))) ?_
  exact primrec_bool_and.comp
    ((PrimrecRel.comp Primrec.nat_lt Primrec.fst Primrec.snd).decide)
    (primrec_isPrimeBool.comp Primrec.snd)

theorem primrec_nthPrime : Primrec nthPrime := by
  have hg : Primrec₂ (fun (_ : Unit) (p : ℕ × ℕ) => nextPrime p.2) :=
    primrec_nextPrime.comp (Primrec.snd.comp Primrec.snd)
  have h := Primrec.nat_rec (Primrec.const (α := Unit) 2) hg
  exact (h.comp (Primrec.const ()) Primrec.id).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ k ih => simp only [nthPrime, id_eq, ← ih]

/-! ### `Primrec` for `PermTestData`, `SwitchData`, `GraphData`, and `GraphA` primitives -/

theorem primrec_permTest_nGen : Primrec (fun t : PermTestData => t.nGen) :=
  Primrec.fst.comp Primrec.of_equiv

theorem primrec_permTest_testedWords : Primrec (fun t : PermTestData => t.testedWords) :=
  Primrec.fst.comp (Primrec.snd.comp Primrec.of_equiv)

theorem primrec_permTest_clauses : Primrec (fun t : PermTestData => t.clauses) :=
  Primrec.snd.comp (Primrec.snd.comp Primrec.of_equiv)

theorem primrec_testRadius : Primrec testRadius := by
  unfold testRadius
  refine primrec_nat_max.comp (Primrec.const 1) ?_
  have hh : Primrec₂ (fun (_ : PermTestData) (sw : ℕ × Word) => max sw.1 sw.2.length) :=
    primrec_nat_max.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_foldl primrec_permTest_testedWords (Primrec.const 0) hh

theorem primrec_isReducedBool : Primrec isReducedBool := by
  have hstep : Primrec (fun p : (ℕ × Bool) × Word × Bool =>
      Option.casesOn (motive := fun _ => Bool) p.2.1[0]? true fun y =>
        !(p.1.1 == y.1 && p.1.2 == !y.2) && p.2.2) := by
    have hsome : Primrec₂ (fun (p : (ℕ × Bool) × Word × Bool) (y : ℕ × Bool) =>
        !(p.1.1 == y.1 && p.1.2 == !y.2) && p.2.2) :=
      primrec_bool_and.comp
        (primrec_bool_not.comp (primrec_bool_and.comp
          (primrec_beq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd))
          (primrec_beq.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (primrec_bool_not.comp (Primrec.snd.comp Primrec.snd)))))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    exact Primrec.option_casesOn
      (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0))
      (Primrec.const true) hsome
  have hstep2 : Primrec₂ (fun (_ : Word) (p : (ℕ × Bool) × Word × Bool) =>
      Option.casesOn (motive := fun _ => Bool) p.2.1[0]? true fun y =>
        !(p.1.1 == y.1 && p.1.2 == !y.2) && p.2.2) :=
    hstep.comp Primrec.snd
  have hrec := Primrec.list_rec Primrec.id (Primrec.const (α := Word) true) hstep2
  exact hrec.of_eq fun w => by
    induction w with
    | nil => rfl
    | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
        rcases x with ⟨g, b⟩; rcases y with ⟨g', b'⟩
        simp only [isReducedBool, id_eq, ← ih]
        rfl

theorem primrec_freeReduce : Primrec freeReduce := by
  let step : Word × (ℕ × Bool) → Word := fun p =>
    match p.1 with
    | [] => [p.2]
    | (g', b') :: acc' =>
      if p.2.1 = g' ∧ p.2.2 = !b' then acc' else p.2 :: (g', b') :: acc'
  have haux : ∀ (ws acc : Word),
      freeReduceAux ws acc = (ws.foldl (fun a x => step (a, x)) acc).reverse := by
    intro ws
    induction ws with
    | nil => intro acc; rfl
    | cons x xs ih =>
      intro acc
      rcases x with ⟨g, b⟩
      cases acc with
      | nil => simpa [freeReduceAux, step] using ih [(g, b)]
      | cons y ys =>
        rcases y with ⟨g', b'⟩
        simp only [freeReduceAux, List.foldl_cons, step]
        split_ifs <;> exact ih _
  have hstep : Primrec step := by
    have hh : Primrec₂ (fun (p : Word × (ℕ × Bool)) (q : (ℕ × Bool) × Word × Word) =>
        if p.2.1 = q.1.1 ∧ p.2.2 = !q.1.2 then q.2.1 else p.2 :: q.1 :: q.2.1) :=
      Primrec.ite
        (PrimrecPred.and
          (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
            (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
          (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
            (primrec_bool_not.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
    have hrec := Primrec.list_rec Primrec.fst
      (Primrec.list_cons.comp Primrec.snd (Primrec.const [])) hh
    exact hrec.of_eq fun ⟨acc, x⟩ => by
      cases acc with
      | nil => rfl
      | cons y ys => rcases y with ⟨g', b'⟩; rfl
  have hfold : Primrec₂ (fun (_ : Word) (p : Word × (ℕ × Bool)) => step p) :=
    hstep.comp Primrec.snd
  exact (Primrec.list_reverse.comp
    (Primrec.list_foldl Primrec.id (Primrec.const []) hfold)).of_eq fun w =>
      (haux w []).symm

theorem primrec_wordInv : Primrec wordInv := by
  unfold wordInv
  have hm : Primrec₂ (fun (_ : Word) (l : ℕ × Bool) => (l.1, !l.2)) :=
    Primrec.pair (Primrec.fst.comp Primrec.snd)
      (primrec_bool_not.comp (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_map Primrec.list_reverse hm

theorem primrec_wordMul : Primrec₂ wordMul :=
  primrec_freeReduce.comp Primrec.list_append

theorem primrec_wordBallList : Primrec₂ wordBallList := by
  have hletters : Primrec (fun p : ℕ × (ℕ × List Word) =>
      (List.range p.1).flatMap fun g => [(g, false), (g, true)]) := by
    have hg : Primrec₂ (fun (_ : ℕ × (ℕ × List Word)) (g : ℕ) => [(g, false), (g, true)]) :=
      Primrec.list_cons.comp (Primrec.pair Primrec.snd (Primrec.const false))
        (Primrec.list_cons.comp (Primrec.pair Primrec.snd (Primrec.const true)) (Primrec.const []))
    exact primrec_list_flatMap (Primrec.list_range.comp Primrec.fst) hg
  have hfm : Primrec₂ (fun (pw : (ℕ × (ℕ × List Word)) × Word) (l : ℕ × Bool) =>
      if isReducedBool (l :: pw.2) then some (l :: pw.2) else none) :=
    Primrec.ite
      (Primrec.eq.comp
        (primrec_isReducedBool.comp (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))
        (Primrec.const true))
      (Primrec.option_some.comp (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))
      (Primrec.const none)
  have hnext : Primrec (fun p : ℕ × (ℕ × List Word) =>
      p.2.2.flatMap fun w =>
        ((List.range p.1).flatMap fun g => [(g, false), (g, true)]).filterMap fun l =>
          if isReducedBool (l :: w) then some (l :: w) else none) :=
    primrec_list_flatMap (Primrec.snd.comp Primrec.snd)
      (primrec_list_filterMap (hletters.comp Primrec.fst) hfm)
  have hstep : Primrec₂ (fun (d : ℕ) (p : ℕ × List Word) =>
      (p.2 ++ p.2.flatMap fun w =>
        ((List.range d).flatMap fun g => [(g, false), (g, true)]).filterMap fun l =>
          if isReducedBool (l :: w) then some (l :: w) else none).eraseDups) :=
    (primrec_list_eraseDups.comp
      (Primrec.list_append.comp (Primrec.snd.comp Primrec.snd) hnext)).of_eq fun ⟨_, _⟩ => rfl
  exact Primrec₂.of_eq (Primrec.nat_rec (Primrec.const [[]]) hstep) fun d r => by
    induction r with
    | zero => rfl
    | succ r ih => simp only [wordBallList, ← ih]

theorem primrec_indexPairsList : Primrec indexPairsList := by
  unfold indexPairsList
  have hwh := primrec_wordBallList.comp primrec_permTest_nGen primrec_testRadius
  have hw2h := primrec_wordBallList.comp primrec_permTest_nGen
    (Primrec.nat_mul.comp (Primrec.const 2) primrec_testRadius)
  have hpair : Primrec₂ (fun (tu : PermTestData × Word) (v : Word) => (tu.2, v)) :=
    Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hmap1 : Primrec₂ (fun (t : PermTestData) (u : Word) =>
      (wordBallList t.nGen (testRadius t)).map fun v => (u, v)) :=
    Primrec.list_map (hwh.comp Primrec.fst) hpair
  have hprod1 := primrec_list_flatMap hwh hmap1
  have hdiag_f : Primrec₂ (fun (_ : PermTestData) (w : Word) => (w, w)) :=
    Primrec.pair Primrec.snd Primrec.snd
  have hdiag2 := Primrec.list_map hw2h hdiag_f
  exact (primrec_list_eraseDups.comp (Primrec.list_append.comp hprod1 hdiag2)).of_eq fun _ => rfl

/-- Computable `minFac` for `n ≥ 2`. -/
def minFacComp (n : ℕ) : ℕ :=
  ((List.range (n + 1)).find? fun d => decide (2 ≤ d) && decide (n % d = 0)).getD 1

theorem minFacComp_eq {n : ℕ} (hn : 2 ≤ n) : minFacComp n = n.minFac := by
  let pred : ℕ → Bool := fun d => decide (2 ≤ d) && decide (n % d = 0)
  have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmf_le : n.minFac ≤ n := Nat.minFac_le (by omega)
  have hmf_pred : pred n.minFac = true := by
    simp [pred, hmf_prime.two_le, Nat.mod_eq_zero_of_dvd hmf_dvd]
  cases hfind : (List.range (n + 1)).find? pred with
  | none =>
    have hf := List.find?_eq_none.mp hfind n.minFac (List.mem_range.mpr (by omega))
    simp [hmf_pred] at hf
  | some d =>
    have hmc : minFacComp n = d := by simp [minFacComp, pred, hfind]
    rw [hmc]
    have hd_pred : pred d = true := List.find?_some hfind
    simp only [pred, Bool.and_eq_true, decide_eq_true_eq] at hd_pred
    have hle1 : n.minFac ≤ d := Nat.minFac_le_of_dvd hd_pred.1 (Nat.dvd_of_mod_eq_zero hd_pred.2)
    have hle2 : d ≤ n.minFac := by
      by_contra hgt; push Not at hgt
      obtain ⟨_, l₁, l₂, heq, hl₁⟩ := List.find?_eq_some_iff_append.mp hfind
      have hd_idx : l₁.length = d := by
        have hopt : (List.range (n + 1))[l₁.length]? = some d := by
          rw [heq, List.getElem?_append_right le_rfl]; simp
        have hlen : l₁.length < n + 1 := by
          have := congrArg List.length heq; simp at this; omega
        rw [List.getElem?_range hlen] at hopt
        exact Option.some.inj hopt
      have hmf_in : n.minFac ∈ l₁ := by
        have hlt : n.minFac < l₁.length := by omega
        have hopt : (l₁ ++ d :: l₂)[n.minFac]? = some n.minFac := by
          rw [← heq, List.getElem?_range (by omega)]
        rw [List.getElem?_append_left hlt] at hopt
        exact List.mem_of_getElem? hopt
      have hf := hl₁ n.minFac hmf_in
      simp [hmf_pred] at hf
    exact le_antisymm hle2 hle1

theorem primrec_minFacComp : Primrec minFacComp := by
  unfold minFacComp
  refine Primrec.option_getD.comp ?_ (Primrec.const 1)
  refine primrec_list_find? (Primrec.list_range.comp Primrec.succ) ?_
  exact primrec_bool_and.comp
    ((PrimrecRel.comp Primrec.nat_le (Primrec.const 2) Primrec.snd).decide)
    ((Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst Primrec.snd) (Primrec.const 0)).decide)

theorem primrec_tagPrime : Primrec tagPrime := by
  have hbound : Primrec (fun t : PermTestData =>
      2 * (wordBallList t.nGen (2 * testRadius t)).length + 2 * (indexPairsList t).length + 5) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec.list_length.comp
            (primrec_wordBallList.comp primrec_permTest_nGen
              (Primrec.nat_mul.comp (Primrec.const 2) primrec_testRadius))))
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.list_length.comp primrec_indexPairsList)))
      (Primrec.const 5)
  refine (primrec_minFacComp.comp
    (Primrec.succ.comp (primrec_factorial.comp hbound))).of_eq fun t => ?_
  have hpos := Nat.factorial_pos
    (2 * (wordBallList t.nGen (2 * testRadius t)).length + 2 * (indexPairsList t).length + 5)
  exact minFacComp_eq (by omega)

theorem primrec_numColors : Primrec numColors :=
  Primrec.succ.comp (Primrec.list_length.comp
    (primrec_wordBallList.comp primrec_permTest_nGen
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 12) primrec_testRadius)
        (Primrec.const 2))))

theorem primrec_siteLabelCard : Primrec siteLabelCard := by
  unfold siteLabelCard
  have htc := Primrec.nat_add.comp primrec_tagPrime (Primrec.const 2)
  exact Primrec.nat_mul.comp primrec_numColors (Primrec.nat_mul.comp htc htc)

theorem primrec_portRecordHalfCard : Primrec portRecordHalfCard := by
  unfold portRecordHalfCard
  exact primrec_pow'.comp primrec_siteLabelCard
    (Primrec.list_length.comp
      (primrec_wordBallList.comp primrec_permTest_nGen
        (Primrec.nat_mul.comp (Primrec.const 6) primrec_testRadius)))

theorem primrec_portRecordCard : Primrec portRecordCard :=
  Primrec.nat_mul.comp primrec_portRecordHalfCard primrec_portRecordHalfCard

/-! ## Section 6: Concrete `ℕ`-encodings for `LogicalLetter`, `PortZ`, `FullLetter` -/

/-- Decode `(color, tagB, tagC)` from a `SiteLabel` code `< siteLabelCard t`. -/
def siteColor (t : PermTestData) (lab : ℕ) : ℕ :=
  lab / ((tagPrime t + 2) * (tagPrime t + 2))

def siteTagB (t : PermTestData) (lab : ℕ) : ℕ :=
  (lab % ((tagPrime t + 2) * (tagPrime t + 2))) / (tagPrime t + 2)

def siteTagC (t : PermTestData) (lab : ℕ) : ℕ :=
  (lab % ((tagPrime t + 2) * (tagPrime t + 2))) % (tagPrime t + 2)

theorem siteLabelEquivFin_val (t : PermTestData) (s : SiteLabel t) :
    (siteLabelEquivFin t s).val =
      (tagValEquivFin (tagPrime t) s.2.2).val +
      (tagPrime t + 2) * (tagValEquivFin (tagPrime t) s.2.1).val +
      (tagPrime t + 2) * (tagPrime t + 2) * s.1.val := by
  rcases s with ⟨c, b, c'⟩
  rfl

theorem siteColor_equiv (t : PermTestData) (s : SiteLabel t) :
    siteColor t (siteLabelEquivFin t s).val = s.1.val := by
  unfold siteColor
  rw [siteLabelEquivFin_val]
  have hb := (tagValEquivFin (tagPrime t) s.2.1).isLt
  have hc := (tagValEquivFin (tagPrime t) s.2.2).isLt
  have hlt : (tagValEquivFin (tagPrime t) s.2.2).val +
      (tagPrime t + 2) * (tagValEquivFin (tagPrime t) s.2.1).val <
      (tagPrime t + 2) * (tagPrime t + 2) := by nlinarith
  have hpos : 0 < (tagPrime t + 2) * (tagPrime t + 2) := by positivity
  rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]

theorem siteTagB_equiv (t : PermTestData) (s : SiteLabel t) :
    siteTagB t (siteLabelEquivFin t s).val = (tagValEquivFin (tagPrime t) s.2.1).val := by
  unfold siteTagB
  rw [siteLabelEquivFin_val]
  have hb := (tagValEquivFin (tagPrime t) s.2.1).isLt
  have hc := (tagValEquivFin (tagPrime t) s.2.2).isLt
  have hmod : ((tagValEquivFin (tagPrime t) s.2.2).val +
      (tagPrime t + 2) * (tagValEquivFin (tagPrime t) s.2.1).val +
      (tagPrime t + 2) * (tagPrime t + 2) * s.1.val) % ((tagPrime t + 2) * (tagPrime t + 2)) =
      (tagValEquivFin (tagPrime t) s.2.2).val +
        (tagPrime t + 2) * (tagValEquivFin (tagPrime t) s.2.1).val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by nlinarith)]
  rw [hmod, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hc, zero_add]

theorem siteTagC_equiv (t : PermTestData) (s : SiteLabel t) :
    siteTagC t (siteLabelEquivFin t s).val = (tagValEquivFin (tagPrime t) s.2.2).val := by
  unfold siteTagC
  rw [siteLabelEquivFin_val]
  have hb := (tagValEquivFin (tagPrime t) s.2.1).isLt
  have hc := (tagValEquivFin (tagPrime t) s.2.2).isLt
  have hmod : ((tagValEquivFin (tagPrime t) s.2.2).val +
      (tagPrime t + 2) * (tagValEquivFin (tagPrime t) s.2.1).val +
      (tagPrime t + 2) * (tagPrime t + 2) * s.1.val) % ((tagPrime t + 2) * (tagPrime t + 2)) =
      (tagValEquivFin (tagPrime t) s.2.2).val +
        (tagPrime t + 2) * (tagValEquivFin (tagPrime t) s.2.1).val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by nlinarith)]
  rw [hmod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

/-- Label code at word-ball index `idx` inside a logical-letter code `Lcode`. -/
def logicalLabelAtIdx (t : PermTestData) (Lcode idx : ℕ) : ℕ :=
  (Lcode / siteLabelCard t ^ idx) % siteLabelCard t

/-- Label code at arbitrary word `w` inside a logical-letter code `Lcode` (matching `atWord`). -/
def logicalLabelAtWord (t : PermTestData) (Lcode : ℕ) (w : Word) : ℕ :=
  let w6h1 := wordBallList t.nGen (6 * testRadius t + 1)
  let idx := w6h1.idxOf w
  if idx < w6h1.length then logicalLabelAtIdx t Lcode idx
  else logicalLabelAtIdx t Lcode (w6h1.idxOf [])

/-- Decidable check whether `Lcode < siteLabelCard t ^ |W_{6h+1}|` encodes a valid `LogicalLetter t`. -/
def isLogicalCode (t : PermTestData) (Lcode : ℕ) : Bool :=
  let w6h1 := wordBallList t.nGen (6 * testRadius t + 1)
  let eIdx := w6h1.idxOf []
  let eqCT := (List.range w6h1.length).all fun u =>
    (List.range w6h1.length).all fun v =>
      let lu := logicalLabelAtIdx t Lcode u
      let lv := logicalLabelAtIdx t Lcode v
      !(siteColor t lu == siteColor t lv) ||
        (siteTagB t lu == siteTagB t lv && siteTagC t lu == siteTagC t lv)
  let bits := t.testedWords.map fun w =>
    let idx := w6h1.idxOf w
    if idx < w6h1.length then
      siteColor t (logicalLabelAtIdx t Lcode idx) == siteColor t (logicalLabelAtIdx t Lcode eIdx)
    else false
  eqCT && t.eval bits

/-- Concrete duplicate-free list of all valid `LogicalLetter t` codes. -/
def logicalCodes (t : PermTestData) : List ℕ :=
  (List.range (siteLabelCard t ^ (wordBallList t.nGen (6 * testRadius t + 1)).length)).filter
    (isLogicalCode t)

/-- Canonical `ℕ` code of a `LogicalLetter t`. -/
def encodeLogical (t : PermTestData) (L : LogicalLetter t) : ℕ :=
  funFinEncode (wordBallList t.nGen (6 * testRadius t + 1)).length (siteLabelCard t)
    (fun j => siteLabelEquivFin t (L.label ((wordBallEquivFin t.nGen (6 * testRadius t + 1)).symm j)))

theorem logicalLabelAtIdx_encodeLogical (t : PermTestData) (L : LogicalLetter t)
    (j : Fin (wordBallList t.nGen (6 * testRadius t + 1)).length) :
    logicalLabelAtIdx t (encodeLogical t L) j.val =
      (siteLabelEquivFin t (L.label ((wordBallEquivFin t.nGen (6 * testRadius t + 1)).symm j))).val :=
  funFinDecode_encode _ _ _ j

theorem logicalLabelAtWord_encodeLogical (t : PermTestData) (L : LogicalLetter t) (w : Word) :
    logicalLabelAtWord t (encodeLogical t L) w = (siteLabelEquivFin t (L.atWord w)).val := by
  unfold logicalLabelAtWord LogicalLetter.atWord
  dsimp only
  by_cases hw : w ∈ wordBallList t.nGen (6 * testRadius t + 1)
  · have hidx : (wordBallList t.nGen (6 * testRadius t + 1)).idxOf w <
        (wordBallList t.nGen (6 * testRadius t + 1)).length := List.idxOf_lt_length_iff.mpr hw
    simp only [hidx, hw, ↓reduceIte, ↓reduceDIte]; rw [ logicalLabelAtIdx_encodeLogical t L ⟨_, hidx⟩]
    have hsub : (wordBallEquivFin t.nGen (6 * testRadius t + 1)).symm ⟨_, hidx⟩ = ⟨w, hw⟩ :=
      Subtype.ext (List.getElem_idxOf hidx)
    rw [hsub]
  · have hidx : ¬ (wordBallList t.nGen (6 * testRadius t + 1)).idxOf w <
        (wordBallList t.nGen (6 * testRadius t + 1)).length :=
      fun h => hw (List.idxOf_lt_length_iff.mp h)
    have he : (wordBallList t.nGen (6 * testRadius t + 1)).idxOf [] <
        (wordBallList t.nGen (6 * testRadius t + 1)).length :=
      List.idxOf_lt_length_iff.mpr (nil_mem_wordBallList _ _)
    simp only [hidx, hw, ↓reduceIte, ↓reduceDIte]; rw [ logicalLabelAtIdx_encodeLogical t L ⟨_, he⟩]
    have hsub : (wordBallEquivFin t.nGen (6 * testRadius t + 1)).symm ⟨_, he⟩ =
        ⟨[], nil_mem_wordBallList _ _⟩ := Subtype.ext (List.getElem_idxOf he)
    rw [hsub]

theorem isLogicalCode_encodeLogical (t : PermTestData) (L : LogicalLetter t) :
    isLogicalCode t (encodeLogical t L) = true := by
  unfold isLogicalCode
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, beq_iff_eq]
  refine ⟨fun u hu v hv => ?_, ?_⟩
  · rw [logicalLabelAtIdx_encodeLogical t L ⟨u, hu⟩, logicalLabelAtIdx_encodeLogical t L ⟨v, hv⟩,
        siteColor_equiv, siteColor_equiv, siteTagB_equiv, siteTagB_equiv,
        siteTagC_equiv, siteTagC_equiv]
    by_cases hce : (L.label ((wordBallEquivFin t.nGen (6 * testRadius t + 1)).symm ⟨u, hu⟩)).1.val =
        (L.label ((wordBallEquivFin t.nGen (6 * testRadius t + 1)).symm ⟨v, hv⟩)).1.val
    · refine Or.inr ?_
      have htag := L.eq_color_tag _ _ (Fin.ext hce)
      rw [htag]; exact ⟨rfl, rfl⟩
    · exact Or.inl hce
  · have hbits : (t.testedWords.map fun w =>
        let w6h1 := wordBallList t.nGen (6 * testRadius t + 1)
        if w6h1.idxOf w < w6h1.length then
          siteColor t (logicalLabelAtIdx t (encodeLogical t L) (w6h1.idxOf w)) ==
          siteColor t (logicalLabelAtIdx t (encodeLogical t L) (w6h1.idxOf []))
        else false) =
        (t.testedWords.map fun w =>
          if hw : w ∈ wordBallList t.nGen (6 * testRadius t + 1) then
            decide ((L.label ⟨w, hw⟩).1 = (L.label ⟨[], nil_mem_wordBallList _ _⟩).1)
          else false) := by
      refine List.map_congr_left fun w _ => ?_
      dsimp only
      by_cases hw : w ∈ wordBallList t.nGen (6 * testRadius t + 1)
      · have hidx : (wordBallList t.nGen (6 * testRadius t + 1)).idxOf w <
            (wordBallList t.nGen (6 * testRadius t + 1)).length := List.idxOf_lt_length_iff.mpr hw
        have he : (wordBallList t.nGen (6 * testRadius t + 1)).idxOf [] <
            (wordBallList t.nGen (6 * testRadius t + 1)).length :=
          List.idxOf_lt_length_iff.mpr (nil_mem_wordBallList _ _)
        simp only [hidx, hw, ↓reduceIte, ↓reduceDIte]; rw [
            logicalLabelAtIdx_encodeLogical t L ⟨_, hidx⟩,
            logicalLabelAtIdx_encodeLogical t L ⟨_, he⟩,
            siteColor_equiv, siteColor_equiv]
        have hu1 : (wordBallEquivFin t.nGen (6 * testRadius t + 1)).symm ⟨_, hidx⟩ = ⟨w, hw⟩ :=
          Subtype.ext (List.getElem_idxOf hidx)
        have hu2 : (wordBallEquivFin t.nGen (6 * testRadius t + 1)).symm ⟨_, he⟩ =
            ⟨[], nil_mem_wordBallList _ _⟩ := Subtype.ext (List.getElem_idxOf he)
        rw [hu1, hu2]
        exact Bool.eq_iff_iff.mpr (by simp [Fin.ext_iff])
      · have hidx : ¬ (wordBallList t.nGen (6 * testRadius t + 1)).idxOf w <
            (wordBallList t.nGen (6 * testRadius t + 1)).length :=
          fun h => hw (List.idxOf_lt_length_iff.mp h)
        simp only [hidx, hw, ↓reduceIte, ↓reduceDIte]
    rw [hbits]
    exact L.root_pass

theorem encodeLogical_mem_logicalCodes (t : PermTestData) (L : LogicalLetter t) :
    encodeLogical t L ∈ logicalCodes t := by
  simp only [logicalCodes, List.mem_filter, List.mem_range]
  exact ⟨funFinEncode_lt _ _ _, isLogicalCode_encodeLogical t L⟩

/-- Decode a valid code in `logicalCodes t` back to a `LogicalLetter t`. -/
def decodeLogical (t : PermTestData) (code : ℕ) (hcode : code ∈ logicalCodes t) :
    LogicalLetter t where
  label w :=
    (siteLabelEquivFin t).symm
      ⟨logicalLabelAtIdx t code ((wordBallEquivFin t.nGen (6 * testRadius t + 1) w).val),
        Nat.mod_lt _ (siteLabelCard_pos t)⟩
  eq_color_tag u v hce := by
    have his : isLogicalCode t code = true := (List.mem_filter.mp hcode).2
    unfold isLogicalCode at his
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, beq_iff_eq] at his
    let iu := wordBallEquivFin t.nGen (6 * testRadius t + 1) u
    let iv := wordBallEquivFin t.nGen (6 * testRadius t + 1) v
    have hpair := his.1 iu.val iu.isLt iv.val iv.isLt
    have hcu : siteColor t (logicalLabelAtIdx t code iu.val) =
        ((siteLabelEquivFin t).symm ⟨logicalLabelAtIdx t code iu.val, Nat.mod_lt _ (siteLabelCard_pos t)⟩).1.val := by
      have := siteColor_equiv t ((siteLabelEquivFin t).symm ⟨logicalLabelAtIdx t code iu.val, Nat.mod_lt _ (siteLabelCard_pos t)⟩)
      simpa using this
    have hcv : siteColor t (logicalLabelAtIdx t code iv.val) =
        ((siteLabelEquivFin t).symm ⟨logicalLabelAtIdx t code iv.val, Nat.mod_lt _ (siteLabelCard_pos t)⟩).1.val := by
      have := siteColor_equiv t ((siteLabelEquivFin t).symm ⟨logicalLabelAtIdx t code iv.val, Nat.mod_lt _ (siteLabelCard_pos t)⟩)
      simpa using this
    rcases hpair with hne | ⟨hB, hC⟩
    · exact absurd (by rw [hcu, hcv]; exact congrArg Fin.val hce) hne
    · have hBu := siteTagB_equiv t ((siteLabelEquivFin t).symm ⟨logicalLabelAtIdx t code iu.val, Nat.mod_lt _ (siteLabelCard_pos t)⟩)
      have hBv := siteTagB_equiv t ((siteLabelEquivFin t).symm ⟨logicalLabelAtIdx t code iv.val, Nat.mod_lt _ (siteLabelCard_pos t)⟩)
      have hCu := siteTagC_equiv t ((siteLabelEquivFin t).symm ⟨logicalLabelAtIdx t code iu.val, Nat.mod_lt _ (siteLabelCard_pos t)⟩)
      have hCv := siteTagC_equiv t ((siteLabelEquivFin t).symm ⟨logicalLabelAtIdx t code iv.val, Nat.mod_lt _ (siteLabelCard_pos t)⟩)
      simp only [Equiv.apply_symm_apply] at hBu hBv hCu hCv
      exact Prod.ext
        ((tagValEquivFin (tagPrime t)).injective (Fin.ext (by rw [← hBu, ← hBv]; exact hB)))
        ((tagValEquivFin (tagPrime t)).injective (Fin.ext (by rw [← hCu, ← hCv]; exact hC)))
  root_pass := by
    have his : isLogicalCode t code = true := (List.mem_filter.mp hcode).2
    unfold isLogicalCode at his
    have hpass := (Bool.and_eq_true _ _).mp his |>.2
    have hbits : (t.testedWords.map fun w =>
        if hw : w ∈ wordBallList t.nGen (6 * testRadius t + 1) then
          decide ((((siteLabelEquivFin t).symm
            ⟨logicalLabelAtIdx t code (wordBallEquivFin t.nGen (6 * testRadius t + 1) ⟨w, hw⟩).val,
              Nat.mod_lt _ (siteLabelCard_pos t)⟩).1) =
            (((siteLabelEquivFin t).symm
            ⟨logicalLabelAtIdx t code (wordBallEquivFin t.nGen (6 * testRadius t + 1) ⟨[], nil_mem_wordBallList _ _⟩).val,
              Nat.mod_lt _ (siteLabelCard_pos t)⟩).1))
        else false) =
        (t.testedWords.map fun w =>
          let w6h1 := wordBallList t.nGen (6 * testRadius t + 1)
          if w6h1.idxOf w < w6h1.length then
            siteColor t (logicalLabelAtIdx t code (w6h1.idxOf w)) ==
            siteColor t (logicalLabelAtIdx t code (w6h1.idxOf []))
          else false) := by
      refine List.map_congr_left fun w _ => ?_
      dsimp only
      by_cases hw : w ∈ wordBallList t.nGen (6 * testRadius t + 1)
      · have hidx : (wordBallList t.nGen (6 * testRadius t + 1)).idxOf w <
            (wordBallList t.nGen (6 * testRadius t + 1)).length := List.idxOf_lt_length_iff.mpr hw
        simp only [hw, hidx, ↓reduceDIte, ↓reduceIte]
        simp only [wordBallEquivFin, Equiv.coe_fn_mk]
        have hc1 := siteColor_equiv t ((siteLabelEquivFin t).symm
          ⟨logicalLabelAtIdx t code ((wordBallList t.nGen (6 * testRadius t + 1)).idxOf w), Nat.mod_lt _ (siteLabelCard_pos t)⟩)
        have hc2 := siteColor_equiv t ((siteLabelEquivFin t).symm
          ⟨logicalLabelAtIdx t code ((wordBallList t.nGen (6 * testRadius t + 1)).idxOf []), Nat.mod_lt _ (siteLabelCard_pos t)⟩)
        simp only [Equiv.apply_symm_apply] at hc1 hc2
        rw [hc1, hc2]; exact Bool.eq_iff_iff.mpr (by simp [Fin.ext_iff])
      · have hidx : ¬ (wordBallList t.nGen (6 * testRadius t + 1)).idxOf w <
            (wordBallList t.nGen (6 * testRadius t + 1)).length :=
          fun h => hw (List.idxOf_lt_length_iff.mp h)
        simp only [hw, hidx, ↓reduceDIte, ↓reduceIte]
    dsimp only
    rw [hbits]
    exact hpass

theorem logicalCodes_nodup (t : PermTestData) : (logicalCodes t).Nodup :=
  (List.nodup_range).filter _

theorem encodeLogical_decodeLogical (t : PermTestData) (code : ℕ) (hcode : code ∈ logicalCodes t) :
    encodeLogical t (decodeLogical t code hcode) = code := by
  have hlt : code < siteLabelCard t ^ (wordBallList t.nGen (6 * testRadius t + 1)).length :=
    List.mem_range.mp (List.mem_filter.mp hcode).1
  unfold encodeLogical decodeLogical
  simp only [Equiv.apply_symm_apply]
  exact funFinEncode_decode _ _ (siteLabelCard_pos t) code hlt

theorem decodeLogical_encodeLogical (t : PermTestData) (L : LogicalLetter t) :
    decodeLogical t (encodeLogical t L) (encodeLogical_mem_logicalCodes t L) = L := by
  cases L with | mk label eq_ct rp =>
    simp only [decodeLogical, LogicalLetter.mk.injEq]
    funext w
    have hdec := logicalLabelAtIdx_encodeLogical t ⟨label, eq_ct, rp⟩
      (wordBallEquivFin t.nGen (6 * testRadius t + 1) w)
    simp only [Equiv.symm_apply_apply] at hdec
    have hfin : (⟨logicalLabelAtIdx t (encodeLogical t ⟨label, eq_ct, rp⟩)
        (wordBallEquivFin t.nGen (6 * testRadius t + 1) w).val,
        Nat.mod_lt _ (siteLabelCard_pos t)⟩ : Fin (siteLabelCard t)) =
        siteLabelEquivFin t (label w) := Fin.ext hdec
    rw [hfin, Equiv.symm_apply_apply]

/-- Canonical computable bijection `LogicalLetter t ≃ Fin (logicalCodes t).length`. -/
def logicalLetterEquivFin (t : PermTestData) : LogicalLetter t ≃ Fin (logicalCodes t).length where
  toFun L := ⟨(logicalCodes t).idxOf (encodeLogical t L),
    List.idxOf_lt_length_iff.mpr (encodeLogical_mem_logicalCodes t L)⟩
  invFun i := decodeLogical t ((logicalCodes t)[i.val]) (List.getElem_mem i.isLt)
  left_inv L := by
    dsimp only
    have hget : (logicalCodes t)[(logicalCodes t).idxOf (encodeLogical t L)]'(
        List.idxOf_lt_length_iff.mpr (encodeLogical_mem_logicalCodes t L)) = encodeLogical t L :=
      List.getElem_idxOf _
    simp only [hget, decodeLogical_encodeLogical]
  right_inv i := Fin.ext (by
    dsimp only
    rw [encodeLogical_decodeLogical]
    exact (logicalCodes_nodup t).idxOf_getElem i.val i.isLt)

/-! ### Port records, `wgComp`, `prodWg`, `eZComp`, and mixed-radix `outA`/`incA` -/

theorem foldl_range_add_eq_sum (n : ℕ) (f : ℕ → ℕ) :
    (List.range n).foldl (fun acc j => acc + f j) 0 = ∑ j : Fin n, f j.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Fin.sum_univ_castSucc]
    rfl

theorem foldl_range_mul_eq_prod (n : ℕ) (f : ℕ → ℕ) :
    (List.range n).foldl (fun acc j => acc * f j) 1 = ∏ j : Fin n, f j.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Fin.prod_univ_castSucc]
    rfl

/-- Outgoing port-record index (`< portRecordCard t`) computed directly from `Lcode` and `g`. -/
def outRecordCode (t : PermTestData) (Lcode g : ℕ) : ℕ :=
  let w6h := wordBallList t.nGen (6 * testRadius t)
  let S := siteLabelCard t
  let n1 := (List.range w6h.length).foldl
    (fun acc j => acc + logicalLabelAtWord t Lcode (w6h.getD j []) * S ^ j) 0
  let n2 := (List.range w6h.length).foldl
    (fun acc j => acc + logicalLabelAtWord t Lcode (wordMul [(g, false)] (w6h.getD j [])) * S ^ j) 0
  n1 * portRecordHalfCard t + n2

/-- Incoming port-record index (`< portRecordCard t`) computed directly from `Lcode` and `g`. -/
def incRecordCode (t : PermTestData) (Lcode g : ℕ) : ℕ :=
  let w6h := wordBallList t.nGen (6 * testRadius t)
  let S := siteLabelCard t
  let n1 := (List.range w6h.length).foldl
    (fun acc j => acc + logicalLabelAtWord t Lcode (wordMul [(g, true)] (w6h.getD j [])) * S ^ j) 0
  let n2 := (List.range w6h.length).foldl
    (fun acc j => acc + logicalLabelAtWord t Lcode (w6h.getD j []) * S ^ j) 0
  n1 * portRecordHalfCard t + n2

theorem portRecordEquivFin_val (t : PermTestData) (o : PortRecord t) :
    (portRecordEquivFin t o).val =
      funFinEncode (wordBallList t.nGen (6 * testRadius t)).length (siteLabelCard t)
        (fun j => siteLabelEquivFin t (o.1 ((wordBallEquivFin t.nGen (6 * testRadius t)).symm j))) *
        portRecordHalfCard t +
      funFinEncode (wordBallList t.nGen (6 * testRadius t)).length (siteLabelCard t)
        (fun j => siteLabelEquivFin t (o.2 ((wordBallEquivFin t.nGen (6 * testRadius t)).symm j))) := by
  change funFinEncode _ _ _ + portRecordHalfCard t * funFinEncode _ _ _ = _
  rw [add_comm, mul_comm]; rfl

theorem outRecordCode_eq (t : PermTestData) (L : LogicalLetter t) (g : Fin t.nGen) :
    outRecordCode t (encodeLogical t L) g.val = (portRecordIdx t (L.outRecord g)).val := by
  rw [portRecordIdx_val, portRecordEquivFin_val]
  unfold outRecordCode funFinEncode
  dsimp only
  rw [foldl_range_add_eq_sum, foldl_range_add_eq_sum]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hget : (wordBallList t.nGen (6 * testRadius t)).getD j.val [] =
        (wordBallList t.nGen (6 * testRadius t))[j.val] := by
      simp [List.getD_eq_getElem?_getD]
    rw [hget, logicalLabelAtWord_encodeLogical]
    rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hget : (wordBallList t.nGen (6 * testRadius t)).getD j.val [] =
        (wordBallList t.nGen (6 * testRadius t))[j.val] := by
      simp [List.getD_eq_getElem?_getD]
    rw [hget, logicalLabelAtWord_encodeLogical]
    rfl

theorem incRecordCode_eq (t : PermTestData) (L : LogicalLetter t) (g : Fin t.nGen) :
    incRecordCode t (encodeLogical t L) g.val = (portRecordIdx t (L.incRecord g)).val := by
  rw [portRecordIdx_val, portRecordEquivFin_val]
  unfold incRecordCode funFinEncode
  dsimp only
  rw [foldl_range_add_eq_sum, foldl_range_add_eq_sum]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hget : (wordBallList t.nGen (6 * testRadius t)).getD j.val [] =
        (wordBallList t.nGen (6 * testRadius t))[j.val] := by
      simp [List.getD_eq_getElem?_getD]
    rw [hget, logicalLabelAtWord_encodeLogical]
    rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hget : (wordBallList t.nGen (6 * testRadius t)).getD j.val [] =
        (wordBallList t.nGen (6 * testRadius t))[j.val] := by
      simp [List.getD_eq_getElem?_getD]
    rw [hget, logicalLabelAtWord_encodeLogical]
    rfl

/-- Computable `W(g) = ∏_{o < portRecordCard t} nthPrime (g * portRecordCard t + o)`. -/
def wgComp (t : PermTestData) (g : ℕ) : ℕ :=
  (List.range (portRecordCard t)).foldl
    (fun acc o => acc * nthPrime (g * portRecordCard t + o)) 1

theorem wgComp_eq (t : PermTestData) (g : Fin t.nGen) : wgComp t g.val = Wg t g := by
  unfold wgComp Wg portPrime
  rw [foldl_range_mul_eq_prod]
  simp_rw [nthPrime_eq_nat_nth]
  rw [← Equiv.prod_comp (portRecordEquivFin t)]
  refine Finset.prod_congr rfl fun o _ => ?_
  rw [portRecordIdx_val, card_portRecord]

theorem wgComp_pos (t : PermTestData) (g : ℕ) : 0 < wgComp t g := by
  unfold wgComp
  rw [foldl_range_mul_eq_prod]
  refine Finset.prod_pos fun o _ => ?_
  rw [nthPrime_eq_nat_nth]
  exact (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _).pos

/-- Prefix product `∏_{j < g} wgComp t j`. -/
def wgPrefixProd (t : PermTestData) (g : ℕ) : ℕ :=
  (List.range g).foldl (fun acc j => acc * wgComp t j) 1

def prodWg (t : PermTestData) : ℕ := wgPrefixProd t t.nGen

theorem prodWg_eq (t : PermTestData) : prodWg t = ∏ g : Fin t.nGen, Wg t g := by
  unfold prodWg wgPrefixProd
  rw [foldl_range_mul_eq_prod]
  exact Finset.prod_congr rfl fun g _ => wgComp_eq t g

theorem prodWg_pos (t : PermTestData) : 0 < prodWg t := by
  rw [prodWg_eq]; exact Finset.prod_pos fun g _ => Wg_pos t g

/-- Prefix sum `∑_{j < g} portRecordCard t * wgComp t j` for indexing `PortZ t`. -/
def portZOffset (t : PermTestData) (g : ℕ) : ℕ :=
  (List.range g).foldl (fun acc j => acc + portRecordCard t * wgComp t j) 0

def cardPortZ (t : PermTestData) : ℕ := portZOffset t t.nGen

theorem cardPortZ_eq (t : PermTestData) : cardPortZ t = Fintype.card (PortZ t) := by
  unfold cardPortZ portZOffset
  rw [foldl_range_add_eq_sum]
  dsimp only [PortZ]
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Fintype.card_prod, Fintype.card_fin, card_portRecord, wgComp_eq]

/-- Computable index of `(g, oCode, a)` inside `0 .. cardPortZ t - 1`. -/
def portZCode (t : PermTestData) (g oCode a : ℕ) : ℕ :=
  portZOffset t g + oCode * wgComp t g + a

theorem portZOffset_succ (t : PermTestData) (g : ℕ) :
    portZOffset t (g + 1) = portZOffset t g + portRecordCard t * wgComp t g := by
  simp [portZOffset, List.range_succ]

theorem portZOffset_mono (t : PermTestData) {g₁ g₂ : ℕ} (h : g₁ ≤ g₂) :
    portZOffset t g₁ ≤ portZOffset t g₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [portZOffset_succ]; omega

theorem portZCode_lt (t : PermTestData) (p : PortZ t) :
    portZCode t p.1.val (portRecordIdx t p.2.1).val p.2.2.val < Fintype.card (PortZ t) := by
  rw [← cardPortZ_eq]
  unfold cardPortZ portZCode
  have ho : (portRecordIdx t p.2.1).val < portRecordCard t := by
    rw [portRecordIdx_val]; exact (portRecordEquivFin t p.2.1).isLt
  have ha : p.2.2.val < wgComp t p.1.val := by rw [wgComp_eq]; exact p.2.2.isLt
  have hstep : portZOffset t p.1.val + (portRecordIdx t p.2.1).val * wgComp t p.1.val + p.2.2.val <
      portZOffset t (p.1.val + 1) := by
    rw [portZOffset_succ]
    have hmul : ((portRecordIdx t p.2.1).val + 1) * wgComp t p.1.val ≤
        portRecordCard t * wgComp t p.1.val := Nat.mul_le_mul_right _ ho
    nlinarith
  exact lt_of_lt_of_le hstep (portZOffset_mono t p.1.isLt)

/-- Concrete computable enumeration `eZComp t : PortZ t ≃ Fin (Fintype.card (PortZ t))` matching
`portZCode`. -/
noncomputable def eZComp (t : PermTestData) : PortZ t ≃ Fin (Fintype.card (PortZ t)) :=
  Equiv.ofBijective
    (fun p : PortZ t => ⟨portZCode t p.1.val (portRecordIdx t p.2.1).val p.2.2.val, portZCode_lt t p⟩)
    (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun p₁ p₂ heq => ?_, by simp⟩
      have hv : portZCode t p₁.1.val (portRecordIdx t p₁.2.1).val p₁.2.2.val =
          portZCode t p₂.1.val (portRecordIdx t p₂.2.1).val p₂.2.2.val := congrArg Fin.val heq
      have hbound : ∀ p : PortZ t,
          portZCode t p.1.val (portRecordIdx t p.2.1).val p.2.2.val < portZOffset t (p.1.val + 1) := by
        intro p
        unfold portZCode
        rw [portZOffset_succ]
        have ho : (portRecordIdx t p.2.1).val < portRecordCard t := by
          rw [portRecordIdx_val]; exact (portRecordEquivFin t p.2.1).isLt
        have ha : p.2.2.val < wgComp t p.1.val := by rw [wgComp_eq]; exact p.2.2.isLt
        have hmul : ((portRecordIdx t p.2.1).val + 1) * wgComp t p.1.val ≤
            portRecordCard t * wgComp t p.1.val := Nat.mul_le_mul_right _ ho
        nlinarith
      have hg : p₁.1 = p₂.1 := by
        rcases lt_trichotomy p₁.1.val p₂.1.val with hlt | heqg | hgt
        · exfalso
          have h1 := hbound p₁
          have h2 : portZOffset t (p₁.1.val + 1) ≤ portZOffset t p₂.1.val :=
            portZOffset_mono t hlt
          have h3 : portZOffset t p₂.1.val ≤ portZCode t p₂.1.val (portRecordIdx t p₂.2.1).val p₂.2.2.val := by
            unfold portZCode; omega
          omega
        · exact Fin.ext heqg
        · exfalso
          have h1 := hbound p₂
          have h2 : portZOffset t (p₂.1.val + 1) ≤ portZOffset t p₁.1.val :=
            portZOffset_mono t hgt
          have h3 : portZOffset t p₁.1.val ≤ portZCode t p₁.1.val (portRecordIdx t p₁.2.1).val p₁.2.2.val := by
            unfold portZCode; omega
          omega
      rcases p₁ with ⟨g₁, o₁, a₁⟩
      rcases p₂ with ⟨g₂, o₂, a₂⟩
      dsimp only at hg hv
      subst hg
      simp only [portZCode] at hv
      have hsub : a₁.val + wgComp t g₁.val * (portRecordIdx t o₁).val =
          a₂.val + wgComp t g₁.val * (portRecordIdx t o₂).val := by nlinarith
      have ha₁ : a₁.val < wgComp t g₁.val := by rw [wgComp_eq]; exact a₁.isLt
      have ha₂ : a₂.val < wgComp t g₁.val := by rw [wgComp_eq]; exact a₂.isLt
      have hWpos : 0 < wgComp t g₁.val := wgComp_pos t g₁.val
      have ha : a₁.val = a₂.val := by
        have h1 := congrArg (· % wgComp t g₁.val) hsub
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt ha₁, Nat.mod_eq_of_lt ha₂] at h1
        exact h1
      have ho : (portRecordIdx t o₁).val = (portRecordIdx t o₂).val := by
        have h1 := congrArg (· / wgComp t g₁.val) hsub
        rw [Nat.add_mul_div_left _ _ hWpos, Nat.add_mul_div_left _ _ hWpos,
            Nat.div_eq_of_lt ha₁, Nat.div_eq_of_lt ha₂, zero_add, zero_add] at h1
        exact h1
      have ho' : o₁ = o₂ := (portRecordIdx t).injective (Fin.ext ho)
      have ha' : a₁ = a₂ := Fin.ext ha
      subst ho'; subst ha'; rfl)

theorem eZComp_val (t : PermTestData) (p : PortZ t) :
    (eZComp t p).val = portZCode t p.1.val (portRecordIdx t p.2.1).val p.2.2.val := rfl

/-! ### Mixed-radix encoding `(∀ g : Fin d, Fin (W g)) ≃ Fin (∏ g, W g)` -/

def prefixProdNat (W : ℕ → ℕ) (k : ℕ) : ℕ :=
  (List.range k).foldl (fun acc j => acc * W j) 1

theorem prefixProdNat_zero (W : ℕ → ℕ) : prefixProdNat W 0 = 1 := rfl

theorem prefixProdNat_succ (W : ℕ → ℕ) (k : ℕ) :
    prefixProdNat W (k + 1) = prefixProdNat W k * W k := by
  simp [prefixProdNat, List.range_succ]

theorem prefixProdNat_shift (W : ℕ → ℕ) (k : ℕ) :
    prefixProdNat W (k + 1) = W 0 * prefixProdNat (fun j => W (j + 1)) k := by
  induction k with
  | zero => simp [prefixProdNat_succ, prefixProdNat_zero]
  | succ k ih =>
    rw [prefixProdNat_succ, ih, prefixProdNat_succ]; ring

def mixedEncode (d : ℕ) (W : ℕ → ℕ) (f : ∀ g : Fin d, Fin (W g.val)) : ℕ :=
  ∑ g : Fin d, (f g).val * prefixProdNat W g.val

theorem mixedEncode_lt (d : ℕ) (W : ℕ → ℕ) (f : ∀ g : Fin d, Fin (W g.val)) :
    mixedEncode d W f < prefixProdNat W d := by
  induction d generalizing W with
  | zero => simp [mixedEncode, prefixProdNat_zero]
  | succ d ih =>
    have hsplit : mixedEncode (d + 1) W f =
        (f 0).val + W 0 * mixedEncode d (fun j => W (j + 1)) (fun j => f j.succ) := by
      unfold mixedEncode
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, prefixProdNat_zero, mul_one, Fin.val_succ, prefixProdNat_shift,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit, prefixProdNat_shift]
    have h0 : (f 0).val < W 0 := (f 0).isLt
    have h1 : mixedEncode d (fun j => W (j + 1)) (fun j => f j.succ) <
        prefixProdNat (fun j => W (j + 1)) d := ih _ _
    nlinarith

theorem mixedDecode_encode (d : ℕ) (W : ℕ → ℕ)
    (f : ∀ g : Fin d, Fin (W g.val)) (g : Fin d) :
    (mixedEncode d W f / prefixProdNat W g.val) % W g.val = (f g).val := by
  induction d generalizing W with
  | zero => exact g.elim0
  | succ d ih =>
    have hW0 : 0 < W 0 := Nat.zero_lt_of_lt (f 0).isLt
    have hsplit : mixedEncode (d + 1) W f =
        (f 0).val + W 0 * mixedEncode d (fun j => W (j + 1)) (fun j => f j.succ) := by
      unfold mixedEncode
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, prefixProdNat_zero, mul_one, Fin.val_succ, prefixProdNat_shift,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    refine Fin.cases ?_ ?_ g
    · simp only [Fin.val_zero, prefixProdNat_zero, Nat.div_one, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (f 0).isLt
    · intro j
      simp only [Fin.val_succ, prefixProdNat_shift, ← Nat.div_div_eq_div_mul]
      have hf0 : (f 0).val < W 0 := (f 0).isLt
      rw [Nat.add_mul_div_left _ _ hW0, Nat.div_eq_of_lt hf0, zero_add]
      exact ih (fun i => W (i + 1)) (fun i => f i.succ) j

theorem mixedEncode_decode (d : ℕ) (W : ℕ → ℕ) (hW : ∀ g < d, 0 < W g)
    (k : ℕ) (hk : k < prefixProdNat W d) :
    mixedEncode d W (fun g : Fin d => ⟨(k / prefixProdNat W g.val) % W g.val,
      Nat.mod_lt _ (hW g.val g.isLt)⟩) = k := by
  induction d generalizing W k with
  | zero =>
    simp only [prefixProdNat_zero, Nat.lt_one_iff] at hk
    simp [mixedEncode, hk]
  | succ d ih =>
    have hW0 : 0 < W 0 := hW 0 (Nat.zero_lt_succ d)
    have hsplit : mixedEncode (d + 1) W
        (fun g : Fin (d + 1) => ⟨(k / prefixProdNat W g.val) % W g.val,
          Nat.mod_lt _ (hW g.val g.isLt)⟩) =
        k % W 0 + W 0 * mixedEncode d (fun j => W (j + 1))
          (fun g : Fin d => ⟨((k / W 0) / prefixProdNat (fun j => W (j + 1)) g.val) % W (g.val + 1),
            Nat.mod_lt _ (hW (g.val + 1) (Nat.succ_lt_succ g.isLt))⟩) := by
      unfold mixedEncode
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, prefixProdNat_zero, Nat.div_one, mul_one, Fin.val_succ,
        prefixProdNat_shift, ← Nat.div_div_eq_div_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    have hdiv : k / W 0 < prefixProdNat (fun j => W (j + 1)) d := by
      rw [Nat.div_lt_iff_lt_mul hW0]
      rw [prefixProdNat_shift, mul_comm] at hk
      exact hk
    rw [ih (fun j => W (j + 1)) (fun j hj => hW (j + 1) (Nat.succ_lt_succ hj)) (k / W 0) hdiv,
        Nat.mod_add_div]

/-- Canonical computable bijection `(∀ g : Fin t.nGen, Fin (Wg t g)) ≃ Fin (prodWg t)`. -/
noncomputable def vecWgEquivFin (t : PermTestData) :
    (∀ g : Fin t.nGen, Fin (Wg t g)) ≃ Fin (prodWg t) where
  toFun f :=
    ⟨mixedEncode t.nGen (wgComp t) (fun g => ⟨(f g).val, by rw [wgComp_eq]; exact (f g).isLt⟩),
      mixedEncode_lt t.nGen (wgComp t) _⟩
  invFun k g :=
    ⟨(k.val / wgPrefixProd t g.val) % wgComp t g.val,
      by rw [← wgComp_eq]; exact Nat.mod_lt _ (wgComp_pos t g.val)⟩
  left_inv f := funext fun g => Fin.ext (mixedDecode_encode t.nGen (wgComp t) _ g)
  right_inv k := Fin.ext (mixedEncode_decode t.nGen (wgComp t) (fun g _ => wgComp_pos t g) k.val k.isLt)

theorem vecWgEquivFin_coord (t : PermTestData) (f : ∀ g : Fin t.nGen, Fin (Wg t g))
    (g : Fin t.nGen) :
    ((vecWgEquivFin t f).val / wgPrefixProd t g.val) % wgComp t g.val = (f g).val :=
  mixedDecode_encode t.nGen (wgComp t) _ g

/-- Total number of vertices of `graphA t sw eZ`. -/
def fullLetterCard (t : PermTestData) (R : ℕ) : ℕ :=
  ((((logicalCodes t).length * prodWg t) * prodWg t) * R ^ t.nGen) * R ^ t.nGen

/-- Canonical bijection `FullLetter t R ≃ Fin (fullLetterCard t R)` for `0 < R`. -/
noncomputable def fullLetterEquivFin (t : PermTestData) (R : ℕ) (hR : 0 < R) :
    FullLetter t R ≃ Fin (fullLetterCard t R) :=
  let e1 : FullLetter t R ≃
      ((((LogicalLetter t × (∀ g : Fin t.nGen, Fin (Wg t g))) ×
          (∀ g : Fin t.nGen, Fin (Wg t g))) ×
          (Fin t.nGen → Fin R)) × (Fin t.nGen → Fin R)) :=
    { toFun := fun x => ((((x.L, x.outA), x.incA), x.outR), x.incR)
      invFun := fun p => ⟨p.1.1.1.1, p.1.1.1.2, p.1.1.2, p.1.2, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e2 := Equiv.prodCongr
    (Equiv.prodCongr
      (Equiv.prodCongr
        (Equiv.prodCongr (logicalLetterEquivFin t) (vecWgEquivFin t))
        (vecWgEquivFin t))
      (funFinEquivFin t.nGen R hR))
    (funFinEquivFin t.nGen R hR)
  let e3 := ((Equiv.prodCongr
      ((Equiv.prodCongr
        ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv)
        (Equiv.refl _)).trans finProdFinEquiv)
      (Equiv.refl _)).trans finProdFinEquiv)
  (e1.trans e2).trans e3

/-! ## Section 7: Concrete `permTestToGraphData` and isomorphism / fitting specification -/

/-- Unpack the 5 coordinates `(iL, iOutA, iIncA, iOutR, iIncR)` of vertex index `u : ℕ`. -/
def unpackIncR (t : PermTestData) (R u : ℕ) : ℕ := u % (R ^ t.nGen)
def unpackOutR (t : PermTestData) (R u : ℕ) : ℕ := (u / (R ^ t.nGen)) % (R ^ t.nGen)
def unpackIncA (t : PermTestData) (R u : ℕ) : ℕ := ((u / (R ^ t.nGen)) / (R ^ t.nGen)) % prodWg t
def unpackOutA (t : PermTestData) (R u : ℕ) : ℕ := (((u / (R ^ t.nGen)) / (R ^ t.nGen)) / prodWg t) % prodWg t
def unpackIL (t : PermTestData) (R u : ℕ) : ℕ := (((u / (R ^ t.nGen)) / (R ^ t.nGen)) / prodWg t) / prodWg t
def unpackLcode (t : PermTestData) (R u : ℕ) : ℕ := (logicalCodes t).getD (unpackIL t R u) 0

theorem unpack_fullLetterEquivFin (t : PermTestData) (R : ℕ) (hR : 0 < R)
    (u : Fin (fullLetterCard t R)) :
    let x := (fullLetterEquivFin t R hR).symm u
    unpackLcode t R u.val = encodeLogical t x.L ∧
    unpackOutA t R u.val = (vecWgEquivFin t x.outA).val ∧
    unpackIncA t R u.val = (vecWgEquivFin t x.incA).val ∧
    unpackOutR t R u.val = (funFinEquivFin t.nGen R hR x.outR).val ∧
    unpackIncR t R u.val = (funFinEquivFin t.nGen R hR x.incR).val := by
  dsimp only
  set x := (fullLetterEquivFin t R hR).symm u
  have hu : fullLetterEquivFin t R hR x = u := (fullLetterEquivFin t R hR).apply_symm_apply u
  have hRd : 0 < R ^ t.nGen := pow_pos hR _
  have hP : 0 < prodWg t := prodWg_pos t
  have hIR_lt := (funFinEquivFin t.nGen R hR x.incR).isLt
  have hOR_lt := (funFinEquivFin t.nGen R hR x.outR).isLt
  have hIA_lt := (vecWgEquivFin t x.incA).isLt
  have hOA_lt := (vecWgEquivFin t x.outA).isLt
  have hval : u.val = (funFinEquivFin t.nGen R hR x.incR).val + R ^ t.nGen *
      ((funFinEquivFin t.nGen R hR x.outR).val + R ^ t.nGen *
      ((vecWgEquivFin t x.incA).val + prodWg t *
      ((vecWgEquivFin t x.outA).val + prodWg t * (logicalLetterEquivFin t x.L).val))) := by
    rw [← hu]
    change (funFinEquivFin t.nGen R hR x.incR).val + R ^ t.nGen *
      ((funFinEquivFin t.nGen R hR x.outR).val + R ^ t.nGen *
      ((vecWgEquivFin t x.incA).val + prodWg t *
      ((vecWgEquivFin t x.outA).val + prodWg t * (logicalLetterEquivFin t x.L).val))) = _
    rfl
  have hd1 : u.val / R ^ t.nGen = (funFinEquivFin t.nGen R hR x.outR).val + R ^ t.nGen *
      ((vecWgEquivFin t x.incA).val + prodWg t *
      ((vecWgEquivFin t x.outA).val + prodWg t * (logicalLetterEquivFin t x.L).val)) := by
    rw [hval, Nat.add_mul_div_left _ _ hRd, Nat.div_eq_of_lt hIR_lt, zero_add]
  have hd2 : (u.val / R ^ t.nGen) / R ^ t.nGen = (vecWgEquivFin t x.incA).val + prodWg t *
      ((vecWgEquivFin t x.outA).val + prodWg t * (logicalLetterEquivFin t x.L).val) := by
    rw [hd1, Nat.add_mul_div_left _ _ hRd, Nat.div_eq_of_lt hOR_lt, zero_add]
  have hd3 : ((u.val / R ^ t.nGen) / R ^ t.nGen) / prodWg t =
      (vecWgEquivFin t x.outA).val + prodWg t * (logicalLetterEquivFin t x.L).val := by
    rw [hd2, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hIA_lt, zero_add]
  have hL : unpackIL t R u.val = (logicalLetterEquivFin t x.L).val := by
    unfold unpackIL; rw [hd3, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hOA_lt, zero_add]
  have hOA : unpackOutA t R u.val = (vecWgEquivFin t x.outA).val := by
    unfold unpackOutA; rw [hd3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hOA_lt]
  have hIA : unpackIncA t R u.val = (vecWgEquivFin t x.incA).val := by
    unfold unpackIncA; rw [hd2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hIA_lt]
  have hOR : unpackOutR t R u.val = (funFinEquivFin t.nGen R hR x.outR).val := by
    unfold unpackOutR; rw [hd1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hOR_lt]
  have hIR : unpackIncR t R u.val = (funFinEquivFin t.nGen R hR x.incR).val := by
    unfold unpackIncR; rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hIR_lt]
  refine ⟨?_, hOA, hIA, hOR, hIR⟩
  unfold unpackLcode
  rw [hL]
  simp only [logicalLetterEquivFin, Equiv.coe_fn_mk]
  have hlt := List.idxOf_lt_length_iff.mpr (encodeLogical_mem_logicalCodes t x.L)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  exact List.getElem_idxOf hlt

/-- Concrete `ℕ`-coded `pairLabel` on `a b < tagPrime t` (matching `pairLabel` on `Fin`). -/
def pairLabelCode (t : PermTestData) (a b : ℕ) : Word :=
  let q := tagPrime t
  let w2h := wordBallList t.nGen (2 * testRadius t)
  let dxy := (a + q - b) % q
  let dyx := (b + q - a) % q
  match (List.range w2h.length).find? fun m =>
      dxy == (m + 1) % q || dyx == (m + 1) % q with
  | some m => w2h.getD m []
  | none => []

/-- Concrete `ℕ`-coded `hasDetection` on `LcodeX, LcodeY : ℕ`. -/
def hasDetectionCode (t : PermTestData) (LcodeX LcodeY : ℕ) : Bool :=
  let q := tagPrime t
  let w2h := wordBallList t.nGen (2 * testRadius t)
  let pairs := indexPairsList t
  let bX (w : Word) : ℕ := siteTagB t (logicalLabelAtWord t LcodeX w)
  let cX (w : Word) : ℕ := siteTagC t (logicalLabelAtWord t LcodeX w)
  let bY (w : Word) : ℕ := siteTagB t (logicalLabelAtWord t LcodeY w)
  let cY (w : Word) : ℕ := siteTagC t (logicalLabelAtWord t LcodeY w)
  let rule1 (w : Word) (u v : ℕ) : Bool :=
    decide (2 ≤ u) && decide (2 ≤ v) && (u != v) && (pairLabelCode t (u - 2) (v - 2) == w)
  let r1 := w2h.any fun w => rule1 w (bX w) (bY w) || rule1 w (cX w) (cY w)
  let opp (a b x1 y1 x2 y2 : ℕ) : Bool :=
    (x1 == 0 && y1 == a && x2 == b && y2 == 0) ||
    (x1 == a && y1 == 0 && x2 == 0 && y2 == b)
  let r2 := (List.range pairs.length).any fun k =>
    let uv := pairs.getD k ([], [])
    let u := uv.1; let v := uv.2
    let s := wordMul (wordInv u) v
    let sinv := wordInv s
    let a := (2 * k + 1) % q + 2
    let b := (2 * k + 2) % q + 2
    let bChgE := isUnorderedPair 0 a (bX []) (bY [])
    let cChgE := isUnorderedPair 0 b (cX []) (cY [])
    let cMatchS := opp a b (bX []) (bY []) (cX s) (cY s)
    let bMatchSinv := opp b a (cX []) (cY []) (bX sinv) (bY sinv)
    let jointUV := opp a b (bX u) (bY u) (cX v) (cY v)
    (bChgE && !cMatchS) || (cChgE && !bMatchSinv) || jointUV
  let bBlankL := isUnorderedPair 0 1 (bX []) (bY [])
  let cBlankL := isUnorderedPair 0 1 (cX []) (cY [])
  let bDL := isUnorderedPair 2 1 (bX []) (bY [])
  let cDL := isUnorderedPair 2 1 (cX []) (cY [])
  let cHasBlankD := w2h.any fun w => isUnorderedPair 0 2 (cX w) (cY w)
  let bHasBlankD := w2h.any fun w => isUnorderedPair 0 2 (bX w) (bY w)
  let cHasBlankNonblank := w2h.any fun w => (cX w == 0) != (cY w == 0)
  let bHasBlankNonblank := w2h.any fun w => (bX w == 0) != (bY w == 0)
  let r3 :=
    (bBlankL && !cHasBlankD) || (cBlankL && !bHasBlankD) ||
    (bDL && !cHasBlankNonblank) || (cDL && !bHasBlankNonblank)
  let bothInA (x y : ℕ) : Bool := decide (2 ≤ x) && decide (2 ≤ y)
  let isRule2B := (List.range pairs.length).any fun k =>
    isUnorderedPair 0 ((2 * k + 1) % q + 2) (bX []) (bY [])
  let isRule2C := (List.range pairs.length).any fun k =>
    isUnorderedPair 0 ((2 * k + 2) % q + 2) (cX []) (cY [])
  let r4B := (bX [] != bY []) && !bothInA (bX []) (bY []) && !isRule2B && !bBlankL && !bDL
  let r4C := (cX [] != cY []) && !bothInA (cX []) (cY []) && !isRule2C && !cBlankL && !cDL
  r1 || r2 || r3 || r4B || r4C

theorem hasDetectionCode_eq (t : PermTestData) (Lx Ly : LogicalLetter t) :
    hasDetectionCode t (encodeLogical t Lx) (encodeLogical t Ly) =
      hasDetection t (fun w => (Lx.atWord w).2.1) (fun w => (Lx.atWord w).2.2)
                     (fun w => (Ly.atWord w).2.1) (fun w => (Ly.atWord w).2.2) := by
  have hbX : ∀ w, siteTagB t (logicalLabelAtWord t (encodeLogical t Lx) w) =
      (tagValEquivFin (tagPrime t) (Lx.atWord w).2.1).val := fun w => by
    rw [logicalLabelAtWord_encodeLogical, siteTagB_equiv]
  have hcX : ∀ w, siteTagC t (logicalLabelAtWord t (encodeLogical t Lx) w) =
      (tagValEquivFin (tagPrime t) (Lx.atWord w).2.2).val := fun w => by
    rw [logicalLabelAtWord_encodeLogical, siteTagC_equiv]
  have hbY : ∀ w, siteTagB t (logicalLabelAtWord t (encodeLogical t Ly) w) =
      (tagValEquivFin (tagPrime t) (Ly.atWord w).2.1).val := fun w => by
    rw [logicalLabelAtWord_encodeLogical, siteTagB_equiv]
  have hcY : ∀ w, siteTagC t (logicalLabelAtWord t (encodeLogical t Ly) w) =
      (tagValEquivFin (tagPrime t) (Ly.atWord w).2.2).val := fun w => by
    rw [logicalLabelAtWord_encodeLogical, siteTagC_equiv]
  have heq_tag : ∀ (u v : TagVal (tagPrime t)),
      ((tagValEquivFin (tagPrime t) u).val == (tagValEquivFin (tagPrime t) v).val) = (u == v) := by
    intro u v
    by_cases h : u = v
    · subst h; simp
    · have hne : (tagValEquivFin (tagPrime t) u).val ≠ (tagValEquivFin (tagPrime t) v).val :=
        fun hv => h ((tagValEquivFin (tagPrime t)).injective (Fin.ext hv))
      simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hne]
  have hne_tag : ∀ (u v : TagVal (tagPrime t)),
      ((tagValEquivFin (tagPrime t) u).val != (tagValEquivFin (tagPrime t) v).val) = (u != v) := by
    intro u v; simp [bne, heq_tag]
  have huop : ∀ (a b u v : TagVal (tagPrime t)),
      isUnorderedPair (tagValEquivFin (tagPrime t) a).val (tagValEquivFin (tagPrime t) b).val
        (tagValEquivFin (tagPrime t) u).val (tagValEquivFin (tagPrime t) v).val =
      isUnorderedPair a b u v := by
    intro a b u v; simp only [isUnorderedPair, heq_tag]
  have hrule1 : ∀ (w : Word) (u v : TagVal (tagPrime t)),
      (decide (2 ≤ (tagValEquivFin (tagPrime t) u).val) &&
       decide (2 ≤ (tagValEquivFin (tagPrime t) v).val) &&
       ((tagValEquivFin (tagPrime t) u).val != (tagValEquivFin (tagPrime t) v).val) &&
       (pairLabelCode t ((tagValEquivFin (tagPrime t) u).val - 2)
         ((tagValEquivFin (tagPrime t) v).val - 2) == w)) =
      rule1Pair t w u v := by
    intro w u v
    cases u with
    | blank => cases v <;> rfl
    | markL => cases v <;> rfl
    | elem a =>
      cases v with
      | blank => rfl
      | markL => rfl
      | elem b =>
        simp only [tagValEquivFin, Equiv.coe_fn_mk, Fin.val_mk, rule1Pair, pairLabelCode, pairLabel,
          Nat.add_sub_cancel]
        have h1 : 2 ≤ a.val + 2 := by omega
        have h2 : 2 ≤ b.val + 2 := by omega
        have hne : (a.val + 2 != b.val + 2) = (a != b) :=
          Bool.eq_iff_iff.mpr (by simp [Fin.ext_iff])
        simp only [h1, h2, decide_true, Bool.true_and, hne]; rfl
  have hblank : ∀ u : TagVal (tagPrime t),
      ((tagValEquivFin (tagPrime t) u).val == 0) = isBlank u := by
    intro u; cases u <;> rfl
  have hboth : ∀ u v : TagVal (tagPrime t),
      (decide (2 ≤ (tagValEquivFin (tagPrime t) u).val) &&
       decide (2 ≤ (tagValEquivFin (tagPrime t) v).val)) =
      (match u, v with | .elem _, .elem _ => true | _, _ => false) := by
    intro u v
    cases u with
    | blank => cases v <;> rfl
    | markL => cases v <;> rfl
    | elem a =>
      cases v with
      | blank => rfl
      | markL => rfl
      | elem b =>
        change (decide (2 ≤ a.val + 2) && decide (2 ≤ b.val + 2)) = true
        rw [decide_eq_true (by omega : 2 ≤ a.val + 2), decide_eq_true (by omega : 2 ≤ b.val + 2)]
        rfl
  have huop01 : ∀ u v : TagVal (tagPrime t),
      isUnorderedPair 0 1 (tagValEquivFin (tagPrime t) u).val (tagValEquivFin (tagPrime t) v).val =
      isUnorderedPair .blank .markL u v := fun u v => huop .blank .markL u v
  have huop02 : ∀ u v : TagVal (tagPrime t),
      isUnorderedPair 0 2 (tagValEquivFin (tagPrime t) u).val (tagValEquivFin (tagPrime t) v).val =
      isUnorderedPair .blank (.elem (tagD t)) u v := fun u v => huop .blank (.elem (tagD t)) u v
  have huop21 : ∀ u v : TagVal (tagPrime t),
      isUnorderedPair 2 1 (tagValEquivFin (tagPrime t) u).val (tagValEquivFin (tagPrime t) v).val =
      isUnorderedPair (.elem (tagD t)) .markL u v := fun u v => huop (.elem (tagD t)) .markL u v
  have huop0A : ∀ k (u v : TagVal (tagPrime t)),
      isUnorderedPair 0 ((2 * k + 1) % tagPrime t + 2)
        (tagValEquivFin (tagPrime t) u).val (tagValEquivFin (tagPrime t) v).val =
      isUnorderedPair .blank (.elem (tagA t k)) u v := fun k u v => huop .blank (.elem (tagA t k)) u v
  have huop0B : ∀ k (u v : TagVal (tagPrime t)),
      isUnorderedPair 0 ((2 * k + 2) % tagPrime t + 2)
        (tagValEquivFin (tagPrime t) u).val (tagValEquivFin (tagPrime t) v).val =
      isUnorderedPair .blank (.elem (tagB t k)) u v := fun k u v => huop .blank (.elem (tagB t k)) u v
  have hopp : ∀ (a b x1 y1 x2 y2 : TagVal (tagPrime t)),
      (((tagValEquivFin (tagPrime t) x1).val == 0 &&
        (tagValEquivFin (tagPrime t) y1).val == (tagValEquivFin (tagPrime t) a).val &&
        (tagValEquivFin (tagPrime t) x2).val == (tagValEquivFin (tagPrime t) b).val &&
        (tagValEquivFin (tagPrime t) y2).val == 0) ||
       ((tagValEquivFin (tagPrime t) x1).val == (tagValEquivFin (tagPrime t) a).val &&
        (tagValEquivFin (tagPrime t) y1).val == 0 &&
        (tagValEquivFin (tagPrime t) x2).val == 0 &&
        (tagValEquivFin (tagPrime t) y2).val == (tagValEquivFin (tagPrime t) b).val)) =
      ((x1 == .blank && y1 == a && x2 == b && y2 == .blank) ||
       (x1 == a && y1 == .blank && x2 == .blank && y2 == b)) := by
    intro a b x1 y1 x2 y2
    change (((tagValEquivFin (tagPrime t) x1).val == (tagValEquivFin (tagPrime t) .blank).val &&
        (tagValEquivFin (tagPrime t) y1).val == (tagValEquivFin (tagPrime t) a).val &&
        (tagValEquivFin (tagPrime t) x2).val == (tagValEquivFin (tagPrime t) b).val &&
        (tagValEquivFin (tagPrime t) y2).val == (tagValEquivFin (tagPrime t) .blank).val) ||
       ((tagValEquivFin (tagPrime t) x1).val == (tagValEquivFin (tagPrime t) a).val &&
        (tagValEquivFin (tagPrime t) y1).val == (tagValEquivFin (tagPrime t) .blank).val &&
        (tagValEquivFin (tagPrime t) x2).val == (tagValEquivFin (tagPrime t) .blank).val &&
        (tagValEquivFin (tagPrime t) y2).val == (tagValEquivFin (tagPrime t) b).val)) = _
    simp only [heq_tag]
  have hoppAB : ∀ k (x1 y1 x2 y2 : TagVal (tagPrime t)),
      (((tagValEquivFin (tagPrime t) x1).val == 0 &&
        (tagValEquivFin (tagPrime t) y1).val == (2 * k + 1) % tagPrime t + 2 &&
        (tagValEquivFin (tagPrime t) x2).val == (2 * k + 2) % tagPrime t + 2 &&
        (tagValEquivFin (tagPrime t) y2).val == 0) ||
       ((tagValEquivFin (tagPrime t) x1).val == (2 * k + 1) % tagPrime t + 2 &&
        (tagValEquivFin (tagPrime t) y1).val == 0 &&
        (tagValEquivFin (tagPrime t) x2).val == 0 &&
        (tagValEquivFin (tagPrime t) y2).val == (2 * k + 2) % tagPrime t + 2)) =
      ((x1 == .blank && y1 == .elem (tagA t k) && x2 == .elem (tagB t k) && y2 == .blank) ||
       (x1 == .elem (tagA t k) && y1 == .blank && x2 == .blank && y2 == .elem (tagB t k))) :=
    fun k x1 y1 x2 y2 => hopp (.elem (tagA t k)) (.elem (tagB t k)) x1 y1 x2 y2
  have hoppBA : ∀ k (x1 y1 x2 y2 : TagVal (tagPrime t)),
      (((tagValEquivFin (tagPrime t) x1).val == 0 &&
        (tagValEquivFin (tagPrime t) y1).val == (2 * k + 2) % tagPrime t + 2 &&
        (tagValEquivFin (tagPrime t) x2).val == (2 * k + 1) % tagPrime t + 2 &&
        (tagValEquivFin (tagPrime t) y2).val == 0) ||
       ((tagValEquivFin (tagPrime t) x1).val == (2 * k + 2) % tagPrime t + 2 &&
        (tagValEquivFin (tagPrime t) y1).val == 0 &&
        (tagValEquivFin (tagPrime t) x2).val == 0 &&
        (tagValEquivFin (tagPrime t) y2).val == (2 * k + 1) % tagPrime t + 2)) =
      ((x1 == .blank && y1 == .elem (tagB t k) && x2 == .elem (tagA t k) && y2 == .blank) ||
       (x1 == .elem (tagB t k) && y1 == .blank && x2 == .blank && y2 == .elem (tagA t k))) :=
    fun k x1 y1 x2 y2 => hopp (.elem (tagB t k)) (.elem (tagA t k)) x1 y1 x2 y2
  unfold hasDetectionCode hasDetection
  dsimp only
  simp only [hbX, hcX, hbY, hcY]
  simp only [hrule1, hoppAB, hoppBA, huop01, huop02, huop21, huop0A, huop0B]
  simp only [hblank, hboth, hne_tag]
  rfl

/-- Concrete matrix-entry nonzero checks for `ZMod p` and `ℚ`. -/
def matPassBool (p : ℕ) (M : MatData) (ix iy : ℕ) : Bool :=
  ((M.getD ix []).getD iy 0) % p != 0

def ratPassBool (M : List (List (ℤ × ℕ))) (ix iy : ℕ) : Bool :=
  let q := (M.getD ix []).getD iy (0, 1)
  decide (q.1 ≠ 0) && decide (q.2 ≠ 0)

theorem matPassBool_iff (p : ℕ) [Fact p.Prime] (nZ R : ℕ) (M : MatData)
    (x y : Fin nZ × Fin R) :
    matPassBool p M (x.1.val * R + x.2.val) (y.1.val * R + y.2.val) = true ↔
      M.toPairMatrix p nZ R x y ≠ 0 := by
  unfold matPassBool MatData.toPairMatrix
  simp only [Matrix.of_apply, bne_iff_ne, ne_eq]
  rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]

theorem ratPassBool_iff (nZ R : ℕ) (M : List (List (ℤ × ℕ))) (x y : Fin nZ × Fin R) :
    ratPassBool M (x.1.val * R + x.2.val) (y.1.val * R + y.2.val) = true ↔
      toPairRatMatrix nZ R M x y ≠ 0 := by
  unfold ratPassBool toPairRatMatrix
  simp only [Matrix.of_apply, Bool.and_eq_true, decide_eq_true_eq, ne_eq, div_ne_zero_iff,
    Int.cast_eq_zero, Nat.cast_eq_zero]

/-- Concrete `portsPass` check at field index `k ∈ {0, 1, 2, 3, 4}` for vertex codes `u, v`. -/
def portsPassCode (t : PermTestData) (sw : SwitchData) (k u v : ℕ) : Bool :=
  let R := sw.R
  let lu := unpackLcode t R u; let lv := unpackLcode t R v
  let oaU := unpackOutA t R u; let oaV := unpackOutA t R v
  let iaU := unpackIncA t R u; let iaV := unpackIncA t R v
  let orU := unpackOutR t R u; let orV := unpackOutR t R v
  let irU := unpackIncR t R u; let irV := unpackIncR t R v
  (List.range t.nGen).all fun g =>
    let aOu := (oaU / wgPrefixProd t g) % wgComp t g
    let aOv := (oaV / wgPrefixProd t g) % wgComp t g
    let aIu := (iaU / wgPrefixProd t g) % wgComp t g
    let aIv := (iaV / wgPrefixProd t g) % wgComp t g
    let rOu := (orU / R ^ g) % R
    let rOv := (orV / R ^ g) % R
    let rIu := (irU / R ^ g) % R
    let rIv := (irV / R ^ g) % R
    let ixO := portZCode t g (outRecordCode t lu g) aOu * R + rOu
    let iyO := portZCode t g (outRecordCode t lv g) aOv * R + rOv
    let ixI := portZCode t g (incRecordCode t lu g) aIu * R + rIu
    let iyI := portZCode t g (incRecordCode t lv g) aIv * R + rIv
    match k with
    | 0 => matPassBool 41 sw.out41 ixO iyO && matPassBool 41 sw.inc41 ixI iyI
    | 1 => matPassBool 53 sw.out53 ixO iyO && matPassBool 53 sw.inc53 ixI iyI
    | 2 => matPassBool 71 sw.out71 ixO iyO && matPassBool 71 sw.inc71 ixI iyI
    | 3 => matPassBool 83 sw.out83 ixO iyO && matPassBool 83 sw.inc83 ixI iyI
    | _ => ratPassBool sw.outQ ixO iyO && ratPassBool sw.incQ ixI iyI

/-- Check whether vertex codes `u, v` have equal central tags. -/
def eqCentralTagCode (t : PermTestData) (R u v : ℕ) : Bool :=
  let lu := logicalLabelAtWord t (unpackLcode t R u) []
  let lv := logicalLabelAtWord t (unpackLcode t R v) []
  siteTagB t lu == siteTagB t lv && siteTagC t lu == siteTagC t lv

/-- Concrete Boolean evaluator for the disjunction of Tests 1–5 on vertex codes `u, v`. -/
def anyTestCode (t : PermTestData) (sw : SwitchData) (u v : ℕ) : Bool :=
  let R := sw.R
  let lu := unpackLcode t R u; let lv := unpackLcode t R v
  let oaU := unpackOutA t R u; let oaV := unpackOutA t R v
  let iaU := unpackIncA t R u; let iaV := unpackIncA t R v
  let eqCT := eqCentralTagCode t R u v
  let eqOA := oaU == oaV
  let t1 := portsPassCode t sw 0 u v && eqCT && eqOA
  let t2 := portsPassCode t sw 3 u v && eqCT && eqOA
  let t3 := portsPassCode t sw 1 u v && eqCT &&
    ((List.range t.nGen).all fun g =>
      let oU := outRecordCode t lu g; let oV := outRecordCode t lv g
      let p := nthPrime (g * portRecordCard t + oU)
      let aU := (oaU / wgPrefixProd t g) % wgComp t g
      let aV := (oaV / wgPrefixProd t g) % wgComp t g
      !(oU == oV) || (aU % p == aV % p)) &&
    ((List.range t.nGen).all fun g =>
      let oU := incRecordCode t lu g; let oV := incRecordCode t lv g
      let p := nthPrime (g * portRecordCard t + oU)
      let aU := (iaU / wgPrefixProd t g) % wgComp t g
      let aV := (iaV / wgPrefixProd t g) % wgComp t g
      !(oU == oV) || (aU / p == aV / p))
  let t4 := portsPassCode t sw 2 u v && eqCT &&
    ((List.range t.nGen).all fun g =>
      let oU := outRecordCode t lu g; let oV := outRecordCode t lv g
      let p := nthPrime (g * portRecordCard t + oU)
      let aU := (oaU / wgPrefixProd t g) % wgComp t g
      let aV := (oaV / wgPrefixProd t g) % wgComp t g
      !(oU == oV) || (aU / p == aV / p)) &&
    ((List.range t.nGen).all fun g =>
      let oU := incRecordCode t lu g; let oV := incRecordCode t lv g
      let p := nthPrime (g * portRecordCard t + oU)
      let aU := (iaU / wgPrefixProd t g) % wgComp t g
      let aV := (iaV / wgPrefixProd t g) % wgComp t g
      !(oU == oV) || (aU % p == aV % p))
  let t5 := portsPassCode t sw 4 u v && eqOA && !hasDetectionCode t lu lv
  t1 || t2 || t3 || t4 || t5

/-- Concrete fitting-matrix entry `(u, v)` mod `p` matching `fitMat41`/`fitMat83`. -/
def fitEntryCode (p : ℕ) (outM incM : MatData) (t : PermTestData) (sw : SwitchData) (u v : ℕ) : ℕ :=
  let R := sw.R
  if eqCentralTagCode t R u v && (unpackOutA t R u == unpackOutA t R v) then
    let lu := unpackLcode t R u; let lv := unpackLcode t R v
    let oaU := unpackOutA t R u; let oaV := unpackOutA t R v
    let iaU := unpackIncA t R u; let iaV := unpackIncA t R v
    let orU := unpackOutR t R u; let orV := unpackOutR t R v
    let irU := unpackIncR t R u; let irV := unpackIncR t R v
    (List.range t.nGen).foldl (fun acc g =>
      let aOu := (oaU / wgPrefixProd t g) % wgComp t g
      let aOv := (oaV / wgPrefixProd t g) % wgComp t g
      let aIu := (iaU / wgPrefixProd t g) % wgComp t g
      let aIv := (iaV / wgPrefixProd t g) % wgComp t g
      let rOu := (orU / R ^ g) % R
      let rOv := (orV / R ^ g) % R
      let rIu := (irU / R ^ g) % R
      let rIv := (irV / R ^ g) % R
      let ixO := portZCode t g (outRecordCode t lu g) aOu * R + rOu
      let iyO := portZCode t g (outRecordCode t lv g) aOv * R + rOv
      let ixI := portZCode t g (incRecordCode t lu g) aIu * R + rIu
      let iyI := portZCode t g (incRecordCode t lv g) aIv * R + rIv
      let eO := (outM.getD ixO []).getD iyO 0
      let eI := (incM.getD ixI []).getD iyI 0
      (acc * ((eO * eI) % p)) % p) 1
  else 0

/-- Concrete builder from `(t, sw)` to `(GraphData, Q, M41, M83)`, with the `(K_1, 5, [[1]], [[1]])`
fallback when `LogicalLetter t` is empty. -/
def buildFromSwitch (t : PermTestData) (sw : SwitchData) :
    GraphData × ℕ × MatData × MatData :=
  if (logicalCodes t).length == 0 then
    ({ nV := 1, edges := [] }, 5, [[1]], [[1]])
  else
    let nV := fullLetterCard t sw.R
    let edges := (List.range nV).flatMap fun u =>
      (List.range nV).filterMap fun v =>
        if u != v && anyTestCode t sw u v then some (u, v) else none
    let Q := (tagPrime t + 2) * (tagPrime t + 2) * (sw.R ^ t.nGen * prodWg t)
    let M41 := (List.range nV).map fun u =>
      (List.range nV).map fun v => fitEntryCode 41 sw.out41 sw.inc41 t sw u v
    let M83 := (List.range nV).map fun u =>
      (List.range nV).map fun v => fitEntryCode 83 sw.out83 sw.inc83 t sw u v
    ({ nV := nV, edges := edges }, Q, M41, M83)

/-- Computable concrete serialization `PermTestData → GraphData × ℕ × MatData × MatData`
parameterized by any computable switching-matrix generator `swFn : ℕ → SwitchData`. -/
def permTestToGraphData (swFn : ℕ → SwitchData) (t : PermTestData) :
    GraphData × ℕ × MatData × MatData :=
  buildFromSwitch t (swFn (max 1 (cardPortZ t)))

/-! ### Correctness proofs: `SimpleGraph.Iso` and fitting-matrix agreement -/

theorem eqCentralTagCode_iff (t : PermTestData) (R : ℕ) (hR : 0 < R)
    (u v : Fin (fullLetterCard t R)) :
    eqCentralTagCode t R u.val v.val = true ↔
      ((fullLetterEquivFin t R hR).symm u).L.centralTag =
      ((fullLetterEquivFin t R hR).symm v).L.centralTag := by
  have hu := (unpack_fullLetterEquivFin t R hR u).1
  have hv := (unpack_fullLetterEquivFin t R hR v).1
  unfold eqCentralTagCode
  dsimp only
  rw [hu, hv, logicalLabelAtWord_encodeLogical, logicalLabelAtWord_encodeLogical,
      siteTagB_equiv, siteTagB_equiv, siteTagC_equiv, siteTagC_equiv]
  have h1 : (((fullLetterEquivFin t R hR).symm u).L.atWord []).2 =
      ((fullLetterEquivFin t R hR).symm u).L.centralTag := by
    simp [LogicalLetter.atWord, LogicalLetter.centralTag, nil_mem_wordBallList]
  have h2 : (((fullLetterEquivFin t R hR).symm v).L.atWord []).2 =
      ((fullLetterEquivFin t R hR).symm v).L.centralTag := by
    simp [LogicalLetter.atWord, LogicalLetter.centralTag, nil_mem_wordBallList]
  rw [h1, h2]
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hB, hC⟩
    exact Prod.ext
      ((tagValEquivFin (tagPrime t)).injective (Fin.ext hB))
      ((tagValEquivFin (tagPrime t)).injective (Fin.ext hC))
  · intro h; rw [h]; exact ⟨rfl, rfl⟩

theorem portsPassCode_iff (t : PermTestData) (sw : SwitchData) (hR : 0 < sw.R)
    (k : Fin 5) (u v : Fin (fullLetterCard t sw.R)) :
    portsPassCode t sw k.val u.val v.val = true ↔
      portsPass t sw (eZComp t) k
        ((fullLetterEquivFin t sw.R hR).symm u)
        ((fullLetterEquivFin t sw.R hR).symm v) := by
  set x := (fullLetterEquivFin t sw.R hR).symm u
  set y := (fullLetterEquivFin t sw.R hR).symm v
  rcases unpack_fullLetterEquivFin t sw.R hR u with ⟨huL, huOA, huIA, huOR, huIR⟩
  rcases unpack_fullLetterEquivFin t sw.R hR v with ⟨hvL, hvOA, hvIA, hvOR, hvIR⟩
  unfold portsPassCode portsPass
  dsimp only
  rw [List.all_eq_true]
  constructor
  · intro hall g
    have hg := hall g.val (List.mem_range.mpr g.isLt)
    have haOu : (unpackOutA t sw.R u.val / wgPrefixProd t g.val) % wgComp t g.val = (x.outA g).val := by
      rw [huOA]; exact vecWgEquivFin_coord t x.outA g
    have haOv : (unpackOutA t sw.R v.val / wgPrefixProd t g.val) % wgComp t g.val = (y.outA g).val := by
      rw [hvOA]; exact vecWgEquivFin_coord t y.outA g
    have haIu : (unpackIncA t sw.R u.val / wgPrefixProd t g.val) % wgComp t g.val = (x.incA g).val := by
      rw [huIA]; exact vecWgEquivFin_coord t x.incA g
    have haIv : (unpackIncA t sw.R v.val / wgPrefixProd t g.val) % wgComp t g.val = (y.incA g).val := by
      rw [hvIA]; exact vecWgEquivFin_coord t y.incA g
    have hrOu : (unpackOutR t sw.R u.val / sw.R ^ g.val) % sw.R = (x.outR g).val := by
      rw [huOR]; exact funFinDecode_encode t.nGen sw.R x.outR g
    have hrOv : (unpackOutR t sw.R v.val / sw.R ^ g.val) % sw.R = (y.outR g).val := by
      rw [hvOR]; exact funFinDecode_encode t.nGen sw.R y.outR g
    have hrIu : (unpackIncR t sw.R u.val / sw.R ^ g.val) % sw.R = (x.incR g).val := by
      rw [huIR]; exact funFinDecode_encode t.nGen sw.R x.incR g
    have hrIv : (unpackIncR t sw.R v.val / sw.R ^ g.val) % sw.R = (y.incR g).val := by
      rw [hvIR]; exact funFinDecode_encode t.nGen sw.R y.incR g
    let pxO : Fin (max 1 (Fintype.card (PortZ t))) × Fin sw.R := (portZOut t sw (eZComp t) x g, x.outR g)
    let pyO : Fin (max 1 (Fintype.card (PortZ t))) × Fin sw.R := (portZOut t sw (eZComp t) y g, y.outR g)
    let pxI : Fin (max 1 (Fintype.card (PortZ t))) × Fin sw.R := (portZInc t sw (eZComp t) x g, x.incR g)
    let pyI : Fin (max 1 (Fintype.card (PortZ t))) × Fin sw.R := (portZInc t sw (eZComp t) y g, y.incR g)
    have hxO : portZCode t g.val (outRecordCode t (unpackLcode t sw.R u.val) g.val)
        ((unpackOutA t sw.R u.val / wgPrefixProd t g.val) % wgComp t g.val) * sw.R +
        (unpackOutR t sw.R u.val / sw.R ^ g.val) % sw.R = pxO.1.val * sw.R + pxO.2.val := by
      rw [huL, outRecordCode_eq, haOu, hrOu]; rfl
    have hyO : portZCode t g.val (outRecordCode t (unpackLcode t sw.R v.val) g.val)
        ((unpackOutA t sw.R v.val / wgPrefixProd t g.val) % wgComp t g.val) * sw.R +
        (unpackOutR t sw.R v.val / sw.R ^ g.val) % sw.R = pyO.1.val * sw.R + pyO.2.val := by
      rw [hvL, outRecordCode_eq, haOv, hrOv]; rfl
    have hxI : portZCode t g.val (incRecordCode t (unpackLcode t sw.R u.val) g.val)
        ((unpackIncA t sw.R u.val / wgPrefixProd t g.val) % wgComp t g.val) * sw.R +
        (unpackIncR t sw.R u.val / sw.R ^ g.val) % sw.R = pxI.1.val * sw.R + pxI.2.val := by
      rw [huL, incRecordCode_eq, haIu, hrIu]; rfl
    have hyI : portZCode t g.val (incRecordCode t (unpackLcode t sw.R v.val) g.val)
        ((unpackIncA t sw.R v.val / wgPrefixProd t g.val) % wgComp t g.val) * sw.R +
        (unpackIncR t sw.R v.val / sw.R ^ g.val) % sw.R = pyI.1.val * sw.R + pyI.2.val := by
      rw [hvL, incRecordCode_eq, haIv, hrIv]; rfl
    rw [hxO, hyO, hxI, hyI] at hg
    fin_cases k
    · simp only [Bool.and_eq_true] at hg
      exact ⟨(matPassBool_iff 41 _ _ sw.out41 pxO pyO).mp hg.1,
             (matPassBool_iff 41 _ _ sw.inc41 pxI pyI).mp hg.2⟩
    · simp only [Bool.and_eq_true] at hg
      exact ⟨(matPassBool_iff 53 _ _ sw.out53 pxO pyO).mp hg.1,
             (matPassBool_iff 53 _ _ sw.inc53 pxI pyI).mp hg.2⟩
    · simp only [Bool.and_eq_true] at hg
      exact ⟨(matPassBool_iff 71 _ _ sw.out71 pxO pyO).mp hg.1,
             (matPassBool_iff 71 _ _ sw.inc71 pxI pyI).mp hg.2⟩
    · simp only [Bool.and_eq_true] at hg
      exact ⟨(matPassBool_iff 83 _ _ sw.out83 pxO pyO).mp hg.1,
             (matPassBool_iff 83 _ _ sw.inc83 pxI pyI).mp hg.2⟩
    · simp only [Bool.and_eq_true] at hg
      exact ⟨(ratPassBool_iff _ _ sw.outQ pxO pyO).mp hg.1,
             (ratPassBool_iff _ _ sw.incQ pxI pyI).mp hg.2⟩
  · intro hp g hg_mem
    have hg_lt : g < t.nGen := List.mem_range.mp hg_mem
    let gf : Fin t.nGen := ⟨g, hg_lt⟩
    have hpg := hp gf
    have haOu : (unpackOutA t sw.R u.val / wgPrefixProd t g) % wgComp t g = (x.outA gf).val := by
      rw [huOA]; exact vecWgEquivFin_coord t x.outA gf
    have haOv : (unpackOutA t sw.R v.val / wgPrefixProd t g) % wgComp t g = (y.outA gf).val := by
      rw [hvOA]; exact vecWgEquivFin_coord t y.outA gf
    have haIu : (unpackIncA t sw.R u.val / wgPrefixProd t g) % wgComp t g = (x.incA gf).val := by
      rw [huIA]; exact vecWgEquivFin_coord t x.incA gf
    have haIv : (unpackIncA t sw.R v.val / wgPrefixProd t g) % wgComp t g = (y.incA gf).val := by
      rw [hvIA]; exact vecWgEquivFin_coord t y.incA gf
    have hrOu : (unpackOutR t sw.R u.val / sw.R ^ g) % sw.R = (x.outR gf).val := by
      rw [huOR]; exact funFinDecode_encode t.nGen sw.R x.outR gf
    have hrOv : (unpackOutR t sw.R v.val / sw.R ^ g) % sw.R = (y.outR gf).val := by
      rw [hvOR]; exact funFinDecode_encode t.nGen sw.R y.outR gf
    have hrIu : (unpackIncR t sw.R u.val / sw.R ^ g) % sw.R = (x.incR gf).val := by
      rw [huIR]; exact funFinDecode_encode t.nGen sw.R x.incR gf
    have hrIv : (unpackIncR t sw.R v.val / sw.R ^ g) % sw.R = (y.incR gf).val := by
      rw [hvIR]; exact funFinDecode_encode t.nGen sw.R y.incR gf
    let pxO : Fin (max 1 (Fintype.card (PortZ t))) × Fin sw.R := (portZOut t sw (eZComp t) x gf, x.outR gf)
    let pyO : Fin (max 1 (Fintype.card (PortZ t))) × Fin sw.R := (portZOut t sw (eZComp t) y gf, y.outR gf)
    let pxI : Fin (max 1 (Fintype.card (PortZ t))) × Fin sw.R := (portZInc t sw (eZComp t) x gf, x.incR gf)
    let pyI : Fin (max 1 (Fintype.card (PortZ t))) × Fin sw.R := (portZInc t sw (eZComp t) y gf, y.incR gf)
    have hxO : portZCode t g (outRecordCode t (unpackLcode t sw.R u.val) g)
        ((unpackOutA t sw.R u.val / wgPrefixProd t g) % wgComp t g) * sw.R +
        (unpackOutR t sw.R u.val / sw.R ^ g) % sw.R = pxO.1.val * sw.R + pxO.2.val := by
      rw [huL, show g = gf.val from rfl, outRecordCode_eq, haOu, hrOu]; rfl
    have hyO : portZCode t g (outRecordCode t (unpackLcode t sw.R v.val) g)
        ((unpackOutA t sw.R v.val / wgPrefixProd t g) % wgComp t g) * sw.R +
        (unpackOutR t sw.R v.val / sw.R ^ g) % sw.R = pyO.1.val * sw.R + pyO.2.val := by
      rw [hvL, show g = gf.val from rfl, outRecordCode_eq, haOv, hrOv]; rfl
    have hxI : portZCode t g (incRecordCode t (unpackLcode t sw.R u.val) g)
        ((unpackIncA t sw.R u.val / wgPrefixProd t g) % wgComp t g) * sw.R +
        (unpackIncR t sw.R u.val / sw.R ^ g) % sw.R = pxI.1.val * sw.R + pxI.2.val := by
      rw [huL, show g = gf.val from rfl, incRecordCode_eq, haIu, hrIu]; rfl
    have hyI : portZCode t g (incRecordCode t (unpackLcode t sw.R v.val) g)
        ((unpackIncA t sw.R v.val / wgPrefixProd t g) % wgComp t g) * sw.R +
        (unpackIncR t sw.R v.val / sw.R ^ g) % sw.R = pyI.1.val * sw.R + pyI.2.val := by
      rw [hvL, show g = gf.val from rfl, incRecordCode_eq, haIv, hrIv]; rfl
    rw [hxO, hyO, hxI, hyI]
    fin_cases k
    · simp only [Bool.and_eq_true]
      exact ⟨(matPassBool_iff 41 _ _ sw.out41 pxO pyO).mpr hpg.1,
             (matPassBool_iff 41 _ _ sw.inc41 pxI pyI).mpr hpg.2⟩
    · simp only [Bool.and_eq_true]
      exact ⟨(matPassBool_iff 53 _ _ sw.out53 pxO pyO).mpr hpg.1,
             (matPassBool_iff 53 _ _ sw.inc53 pxI pyI).mpr hpg.2⟩
    · simp only [Bool.and_eq_true]
      exact ⟨(matPassBool_iff 71 _ _ sw.out71 pxO pyO).mpr hpg.1,
             (matPassBool_iff 71 _ _ sw.inc71 pxI pyI).mpr hpg.2⟩
    · simp only [Bool.and_eq_true]
      exact ⟨(matPassBool_iff 83 _ _ sw.out83 pxO pyO).mpr hpg.1,
             (matPassBool_iff 83 _ _ sw.inc83 pxI pyI).mpr hpg.2⟩
    · simp only [Bool.and_eq_true]
      exact ⟨(ratPassBool_iff _ _ sw.outQ pxO pyO).mpr hpg.1,
             (ratPassBool_iff _ _ sw.incQ pxI pyI).mpr hpg.2⟩

theorem anyTestCode_iff (t : PermTestData) (sw : SwitchData) (hR : 0 < sw.R)
    (u v : Fin (fullLetterCard t sw.R)) :
    anyTestCode t sw u.val v.val = true ↔
      test1 t sw (eZComp t) ((fullLetterEquivFin t sw.R hR).symm u) ((fullLetterEquivFin t sw.R hR).symm v) ∨
      test2 t sw (eZComp t) ((fullLetterEquivFin t sw.R hR).symm u) ((fullLetterEquivFin t sw.R hR).symm v) ∨
      test3 t sw (eZComp t) ((fullLetterEquivFin t sw.R hR).symm u) ((fullLetterEquivFin t sw.R hR).symm v) ∨
      test4 t sw (eZComp t) ((fullLetterEquivFin t sw.R hR).symm u) ((fullLetterEquivFin t sw.R hR).symm v) ∨
      test5 t sw (eZComp t) ((fullLetterEquivFin t sw.R hR).symm u) ((fullLetterEquivFin t sw.R hR).symm v) := by
  set x := (fullLetterEquivFin t sw.R hR).symm u
  set y := (fullLetterEquivFin t sw.R hR).symm v
  rcases unpack_fullLetterEquivFin t sw.R hR u with ⟨huL, huOA, huIA, _, _⟩
  rcases unpack_fullLetterEquivFin t sw.R hR v with ⟨hvL, hvOA, hvIA, _, _⟩
  have heqOA : (unpackOutA t sw.R u.val == unpackOutA t sw.R v.val) = true ↔ x.outA = y.outA := by
    rw [huOA, hvOA, beq_iff_eq]
    constructor
    · intro h; exact (vecWgEquivFin t).injective (Fin.ext h)
    · intro h; rw [h]
  have heqCT := eqCentralTagCode_iff t sw.R hR u v
  have hp0 : portsPassCode t sw 0 u.val v.val = true ↔ portsPass t sw (eZComp t) 0 x y :=
    portsPassCode_iff t sw hR 0 u v
  have hp1 : portsPassCode t sw 1 u.val v.val = true ↔ portsPass t sw (eZComp t) 1 x y :=
    portsPassCode_iff t sw hR 1 u v
  have hp2 : portsPassCode t sw 2 u.val v.val = true ↔ portsPass t sw (eZComp t) 2 x y :=
    portsPassCode_iff t sw hR 2 u v
  have hp3 : portsPassCode t sw 3 u.val v.val = true ↔ portsPass t sw (eZComp t) 3 x y :=
    portsPassCode_iff t sw hR 3 u v
  have hp4 : portsPassCode t sw 4 u.val v.val = true ↔ portsPass t sw (eZComp t) 4 x y :=
    portsPassCode_iff t sw hR 4 u v
  have hdet : (!hasDetectionCode t (unpackLcode t sw.R u.val) (unpackLcode t sw.R v.val)) = true ↔
      hasDetection t (fun w => (x.L.atWord w).2.1) (fun w => (x.L.atWord w).2.2)
                     (fun w => (y.L.atWord w).2.1) (fun w => (y.L.atWord w).2.2) = false := by
    rw [huL, hvL, hasDetectionCode_eq, Bool.not_eq_true']
  have ht3_out : ((List.range t.nGen).all fun g =>
      let oU := outRecordCode t (unpackLcode t sw.R u.val) g
      let oV := outRecordCode t (unpackLcode t sw.R v.val) g
      let p := nthPrime (g * portRecordCard t + oU)
      let aU := (unpackOutA t sw.R u.val / wgPrefixProd t g) % wgComp t g
      let aV := (unpackOutA t sw.R v.val / wgPrefixProd t g) % wgComp t g
      !(oU == oV) || (aU % p == aV % p)) = true ↔
      (∀ g : Fin t.nGen, x.L.outRecord g = y.L.outRecord g →
        firstCoord t g (x.L.outRecord g) (x.outA g) = firstCoord t g (y.L.outRecord g) (y.outA g)) := by
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, beq_iff_eq, huL, hvL]
    constructor
    · intro hall g hrec
      have hg := hall g.val g.isLt
      rw [outRecordCode_eq, outRecordCode_eq, hrec] at hg
      have haU : (unpackOutA t sw.R u.val / wgPrefixProd t g.val) % wgComp t g.val = (x.outA g).val := by
        rw [huOA]; exact vecWgEquivFin_coord t x.outA g
      have haV : (unpackOutA t sw.R v.val / wgPrefixProd t g.val) % wgComp t g.val = (y.outA g).val := by
        rw [hvOA]; exact vecWgEquivFin_coord t y.outA g
      rw [haU, haV, nthPrime_eq_nat_nth, ← card_portRecord] at hg
      rcases hg with hne | heq
      · exact absurd rfl hne
      · simpa [firstCoord, portPrime, hrec] using heq
    · intro h g hg
      let gf : Fin t.nGen := ⟨g, hg⟩
      change outRecordCode t (encodeLogical t x.L) gf.val ≠ outRecordCode t (encodeLogical t y.L) gf.val ∨ _
      rw [outRecordCode_eq, outRecordCode_eq]
      by_cases hrec : x.L.outRecord gf = y.L.outRecord gf
      · refine Or.inr ?_
        have haU : (unpackOutA t sw.R u.val / wgPrefixProd t gf.val) % wgComp t gf.val = (x.outA gf).val := by
          rw [huOA]; exact vecWgEquivFin_coord t x.outA gf
        have haV : (unpackOutA t sw.R v.val / wgPrefixProd t gf.val) % wgComp t gf.val = (y.outA gf).val := by
          rw [hvOA]; exact vecWgEquivFin_coord t y.outA gf
        rw [haU, haV, nthPrime_eq_nat_nth, ← card_portRecord]
        have hfc := h gf hrec
        simpa [firstCoord, portPrime, hrec] using hfc
      · exact Or.inl fun heq => hrec ((portRecordIdx t).injective (Fin.ext heq))
  have ht3_inc : ((List.range t.nGen).all fun g =>
      let oU := incRecordCode t (unpackLcode t sw.R u.val) g
      let oV := incRecordCode t (unpackLcode t sw.R v.val) g
      let p := nthPrime (g * portRecordCard t + oU)
      let aU := (unpackIncA t sw.R u.val / wgPrefixProd t g) % wgComp t g
      let aV := (unpackIncA t sw.R v.val / wgPrefixProd t g) % wgComp t g
      !(oU == oV) || (aU / p == aV / p)) = true ↔
      (∀ g : Fin t.nGen, x.L.incRecord g = y.L.incRecord g →
        secondCoord t g (x.L.incRecord g) (x.incA g) = secondCoord t g (y.L.incRecord g) (y.incA g)) := by
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, beq_iff_eq, huL, hvL]
    constructor
    · intro hall g hrec
      have hg := hall g.val g.isLt
      rw [incRecordCode_eq, incRecordCode_eq, hrec] at hg
      have haU : (unpackIncA t sw.R u.val / wgPrefixProd t g.val) % wgComp t g.val = (x.incA g).val := by
        rw [huIA]; exact vecWgEquivFin_coord t x.incA g
      have haV : (unpackIncA t sw.R v.val / wgPrefixProd t g.val) % wgComp t g.val = (y.incA g).val := by
        rw [hvIA]; exact vecWgEquivFin_coord t y.incA g
      rw [haU, haV, nthPrime_eq_nat_nth, ← card_portRecord] at hg
      rcases hg with hne | heq
      · exact absurd rfl hne
      · simpa [secondCoord, portPrime, hrec] using heq
    · intro h g hg
      let gf : Fin t.nGen := ⟨g, hg⟩
      change incRecordCode t (encodeLogical t x.L) gf.val ≠ incRecordCode t (encodeLogical t y.L) gf.val ∨ _
      rw [incRecordCode_eq, incRecordCode_eq]
      by_cases hrec : x.L.incRecord gf = y.L.incRecord gf
      · refine Or.inr ?_
        have haU : (unpackIncA t sw.R u.val / wgPrefixProd t gf.val) % wgComp t gf.val = (x.incA gf).val := by
          rw [huIA]; exact vecWgEquivFin_coord t x.incA gf
        have haV : (unpackIncA t sw.R v.val / wgPrefixProd t gf.val) % wgComp t gf.val = (y.incA gf).val := by
          rw [hvIA]; exact vecWgEquivFin_coord t y.incA gf
        rw [haU, haV, nthPrime_eq_nat_nth, ← card_portRecord]
        have hsc := h gf hrec
        simpa [secondCoord, portPrime, hrec] using hsc
      · exact Or.inl fun heq => hrec ((portRecordIdx t).injective (Fin.ext heq))
  have ht4_out : ((List.range t.nGen).all fun g =>
      let oU := outRecordCode t (unpackLcode t sw.R u.val) g
      let oV := outRecordCode t (unpackLcode t sw.R v.val) g
      let p := nthPrime (g * portRecordCard t + oU)
      let aU := (unpackOutA t sw.R u.val / wgPrefixProd t g) % wgComp t g
      let aV := (unpackOutA t sw.R v.val / wgPrefixProd t g) % wgComp t g
      !(oU == oV) || (aU / p == aV / p)) = true ↔
      (∀ g : Fin t.nGen, x.L.outRecord g = y.L.outRecord g →
        secondCoord t g (x.L.outRecord g) (x.outA g) = secondCoord t g (y.L.outRecord g) (y.outA g)) := by
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, beq_iff_eq, huL, hvL]
    constructor
    · intro hall g hrec
      have hg := hall g.val g.isLt
      rw [outRecordCode_eq, outRecordCode_eq, hrec] at hg
      have haU : (unpackOutA t sw.R u.val / wgPrefixProd t g.val) % wgComp t g.val = (x.outA g).val := by
        rw [huOA]; exact vecWgEquivFin_coord t x.outA g
      have haV : (unpackOutA t sw.R v.val / wgPrefixProd t g.val) % wgComp t g.val = (y.outA g).val := by
        rw [hvOA]; exact vecWgEquivFin_coord t y.outA g
      rw [haU, haV, nthPrime_eq_nat_nth, ← card_portRecord] at hg
      rcases hg with hne | heq
      · exact absurd rfl hne
      · simpa [secondCoord, portPrime, hrec] using heq
    · intro h g hg
      let gf : Fin t.nGen := ⟨g, hg⟩
      change outRecordCode t (encodeLogical t x.L) gf.val ≠ outRecordCode t (encodeLogical t y.L) gf.val ∨ _
      rw [outRecordCode_eq, outRecordCode_eq]
      by_cases hrec : x.L.outRecord gf = y.L.outRecord gf
      · refine Or.inr ?_
        have haU : (unpackOutA t sw.R u.val / wgPrefixProd t gf.val) % wgComp t gf.val = (x.outA gf).val := by
          rw [huOA]; exact vecWgEquivFin_coord t x.outA gf
        have haV : (unpackOutA t sw.R v.val / wgPrefixProd t gf.val) % wgComp t gf.val = (y.outA gf).val := by
          rw [hvOA]; exact vecWgEquivFin_coord t y.outA gf
        rw [haU, haV, nthPrime_eq_nat_nth, ← card_portRecord]
        have hsc := h gf hrec
        simpa [secondCoord, portPrime, hrec] using hsc
      · exact Or.inl fun heq => hrec ((portRecordIdx t).injective (Fin.ext heq))
  have ht4_inc : ((List.range t.nGen).all fun g =>
      let oU := incRecordCode t (unpackLcode t sw.R u.val) g
      let oV := incRecordCode t (unpackLcode t sw.R v.val) g
      let p := nthPrime (g * portRecordCard t + oU)
      let aU := (unpackIncA t sw.R u.val / wgPrefixProd t g) % wgComp t g
      let aV := (unpackIncA t sw.R v.val / wgPrefixProd t g) % wgComp t g
      !(oU == oV) || (aU % p == aV % p)) = true ↔
      (∀ g : Fin t.nGen, x.L.incRecord g = y.L.incRecord g →
        firstCoord t g (x.L.incRecord g) (x.incA g) = firstCoord t g (y.L.incRecord g) (y.incA g)) := by
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, beq_iff_eq, huL, hvL]
    constructor
    · intro hall g hrec
      have hg := hall g.val g.isLt
      rw [incRecordCode_eq, incRecordCode_eq, hrec] at hg
      have haU : (unpackIncA t sw.R u.val / wgPrefixProd t g.val) % wgComp t g.val = (x.incA g).val := by
        rw [huIA]; exact vecWgEquivFin_coord t x.incA g
      have haV : (unpackIncA t sw.R v.val / wgPrefixProd t g.val) % wgComp t g.val = (y.incA g).val := by
        rw [hvIA]; exact vecWgEquivFin_coord t y.incA g
      rw [haU, haV, nthPrime_eq_nat_nth, ← card_portRecord] at hg
      rcases hg with hne | heq
      · exact absurd rfl hne
      · simpa [firstCoord, portPrime, hrec] using heq
    · intro h g hg
      let gf : Fin t.nGen := ⟨g, hg⟩
      change incRecordCode t (encodeLogical t x.L) gf.val ≠ incRecordCode t (encodeLogical t y.L) gf.val ∨ _
      rw [incRecordCode_eq, incRecordCode_eq]
      by_cases hrec : x.L.incRecord gf = y.L.incRecord gf
      · refine Or.inr ?_
        have haU : (unpackIncA t sw.R u.val / wgPrefixProd t gf.val) % wgComp t gf.val = (x.incA gf).val := by
          rw [huIA]; exact vecWgEquivFin_coord t x.incA gf
        have haV : (unpackIncA t sw.R v.val / wgPrefixProd t gf.val) % wgComp t gf.val = (y.incA gf).val := by
          rw [hvIA]; exact vecWgEquivFin_coord t y.incA gf
        rw [haU, haV, nthPrime_eq_nat_nth, ← card_portRecord]
        have hfc := h gf hrec
        simpa [firstCoord, portPrime, hrec] using hfc
      · exact Or.inl fun heq => hrec ((portRecordIdx t).injective (Fin.ext heq))
  change anyTestCode t sw u.val v.val = true ↔
    test1 t sw (eZComp t) x y ∨ test2 t sw (eZComp t) x y ∨
    test3 t sw (eZComp t) x y ∨ test4 t sw (eZComp t) x y ∨ test5 t sw (eZComp t) x y
  unfold anyTestCode test1 test2 test3 test4 test5
  dsimp only
  simp only [Bool.or_eq_true, Bool.and_eq_true]
  rw [hp0, hp1, hp2, hp3, hp4, heqCT, heqOA, ht3_out, ht3_inc, ht4_out, ht4_inc, hdet]
  simp only [or_assoc, and_assoc]
  exact Iff.rfl

private theorem foldl_range_mul_mod_zmod (p n : ℕ) (f : ℕ → ℕ) :
    (((List.range n).foldl (fun acc g => (acc * (f g % p)) % p) 1 : ℕ) : ZMod p) =
    ∏ g : Fin n, ((f g.val : ℕ) : ZMod p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, ih, Fin.prod_univ_castSucc]
    rfl

theorem fitEntryCode_eq_fitMatGeneric (p : ℕ) (outM incM : MatData) (t : PermTestData)
    (sw : SwitchData) (hR : 0 < sw.R) (u v : Fin (fullLetterCard t sw.R)) :
    ((fitEntryCode p outM incM t sw u.val v.val : ℕ) : ZMod p) =
      fitMatGeneric t sw (eZComp t)
        (outM.toPairMatrix p (max 1 (Fintype.card (PortZ t))) sw.R)
        (incM.toPairMatrix p (max 1 (Fintype.card (PortZ t))) sw.R)
        ((fullLetterEquivFin t sw.R hR).symm u)
        ((fullLetterEquivFin t sw.R hR).symm v) := by
  set x := (fullLetterEquivFin t sw.R hR).symm u
  set y := (fullLetterEquivFin t sw.R hR).symm v
  rcases unpack_fullLetterEquivFin t sw.R hR u with ⟨huL, huOA, huIA, huOR, huIR⟩
  rcases unpack_fullLetterEquivFin t sw.R hR v with ⟨hvL, hvOA, hvIA, hvOR, hvIR⟩
  have heqOA : (unpackOutA t sw.R u.val == unpackOutA t sw.R v.val) = true ↔ x.outA = y.outA := by
    rw [huOA, hvOA, beq_iff_eq]
    exact ⟨fun h => (vecWgEquivFin t).injective (Fin.ext h), fun h => by rw [h]⟩
  have heqCT := eqCentralTagCode_iff t sw.R hR u v
  unfold fitEntryCode fitMatGeneric
  simp only [Matrix.of_apply]
  by_cases hcond : x.L.centralTag = y.L.centralTag ∧ x.outA = y.outA
  · have hbt : (eqCentralTagCode t sw.R u.val v.val && (unpackOutA t sw.R u.val == unpackOutA t sw.R v.val)) = true :=
      Bool.and_eq_true _ _ |>.mpr ⟨heqCT.mpr hcond.1, heqOA.mpr hcond.2⟩
    simp only [hbt, hcond, and_self, ↓reduceIte]
    rw [foldl_range_mul_mod_zmod]
    refine Finset.prod_congr rfl fun g _ => ?_
    have haOu : (unpackOutA t sw.R u.val / wgPrefixProd t g.val) % wgComp t g.val = (x.outA g).val := by
      rw [huOA]; exact vecWgEquivFin_coord t x.outA g
    have haOv : (unpackOutA t sw.R v.val / wgPrefixProd t g.val) % wgComp t g.val = (y.outA g).val := by
      rw [hvOA]; exact vecWgEquivFin_coord t y.outA g
    have haIu : (unpackIncA t sw.R u.val / wgPrefixProd t g.val) % wgComp t g.val = (x.incA g).val := by
      rw [huIA]; exact vecWgEquivFin_coord t x.incA g
    have haIv : (unpackIncA t sw.R v.val / wgPrefixProd t g.val) % wgComp t g.val = (y.incA g).val := by
      rw [hvIA]; exact vecWgEquivFin_coord t y.incA g
    have hrOu : (unpackOutR t sw.R u.val / sw.R ^ g.val) % sw.R = (x.outR g).val := by
      rw [huOR]; exact funFinDecode_encode t.nGen sw.R x.outR g
    have hrOv : (unpackOutR t sw.R v.val / sw.R ^ g.val) % sw.R = (y.outR g).val := by
      rw [hvOR]; exact funFinDecode_encode t.nGen sw.R y.outR g
    have hrIu : (unpackIncR t sw.R u.val / sw.R ^ g.val) % sw.R = (x.incR g).val := by
      rw [huIR]; exact funFinDecode_encode t.nGen sw.R x.incR g
    have hrIv : (unpackIncR t sw.R v.val / sw.R ^ g.val) % sw.R = (y.incR g).val := by
      rw [hvIR]; exact funFinDecode_encode t.nGen sw.R y.incR g
    simp only [huL, hvL, haOu, haOv, haIu, haIv, hrOu, hrOv, hrIu, hrIv,
      outRecordCode_eq, incRecordCode_eq, Nat.cast_mul, MatData.toPairMatrix, Matrix.of_apply,
      portZOut, portZInc, eZComp_val]
    rfl
  · have hbf : (eqCentralTagCode t sw.R u.val v.val && (unpackOutA t sw.R u.val == unpackOutA t sw.R v.val)) = false := by
      cases hc : (eqCentralTagCode t sw.R u.val v.val && (unpackOutA t sw.R u.val == unpackOutA t sw.R v.val))
      · rfl
      · exfalso
        rw [Bool.and_eq_true] at hc
        exact hcond ⟨heqCT.mp hc.1, heqOA.mp hc.2⟩
    simp [hbf, hcond]

/-- Specification of `permTestToGraphData` when `LogicalLetter t` is nonempty:
the serialized `GraphData` is isomorphic (`SimpleGraph.Iso`) to `graphA t sw (eZComp t)`,
`Q = QParam t sw.R`, and both `M41` and `M83` are fitting matrices of rank `≤ Q`. -/
theorem permTestToGraphData_spec (swFn : ℕ → SwitchData)
    (hswValid : ∀ nZ, 0 < nZ → (swFn nZ).Valid nZ)
    (t : PermTestData) (hne : Nonempty (LogicalLetter t)) :
    let res := permTestToGraphData swFn t
    let sw := swFn (max 1 (Fintype.card (PortZ t)))
    Nonempty (res.1.toGraph ≃g graphA t sw (eZComp t)) ∧
      res.2.1 = QParam t sw.R ∧
      IsFitting res.1.toGraph (res.2.2.1.toMatrix 41 res.1.nV) ∧
      (res.2.2.1.toMatrix 41 res.1.nV).rank ≤ res.2.1 ∧
      IsFitting res.1.toGraph (res.2.2.2.toMatrix 83 res.1.nV) ∧
      (res.2.2.2.toMatrix 83 res.1.nV).rank ≤ res.2.1 := by
  dsimp only
  set sw := swFn (max 1 (Fintype.card (PortZ t)))
  have hsw : sw.Valid (max 1 (Fintype.card (PortZ t))) :=
    hswValid _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have hR : 0 < sw.R := hsw.1
  have hlen_ne : (logicalCodes t).length ≠ 0 := by
    obtain ⟨L⟩ := hne
    exact Nat.ne_of_gt (Nat.zero_lt_of_lt (logicalLetterEquivFin t L).isLt)
  have hsw_eq : swFn (max 1 (cardPortZ t)) = sw := by rw [cardPortZ_eq]
  have hres : permTestToGraphData swFn t =
      ({ nV := fullLetterCard t sw.R
         edges := (List.range (fullLetterCard t sw.R)).flatMap fun u =>
           (List.range (fullLetterCard t sw.R)).filterMap fun v =>
             if u != v && anyTestCode t sw u v then some (u, v) else none },
       (tagPrime t + 2) * (tagPrime t + 2) * (sw.R ^ t.nGen * prodWg t),
       (List.range (fullLetterCard t sw.R)).map fun u =>
         (List.range (fullLetterCard t sw.R)).map fun v => fitEntryCode 41 sw.out41 sw.inc41 t sw u v,
       (List.range (fullLetterCard t sw.R)).map fun u =>
         (List.range (fullLetterCard t sw.R)).map fun v => fitEntryCode 83 sw.out83 sw.inc83 t sw u v) := by
    unfold permTestToGraphData buildFromSwitch
    rw [hsw_eq]
    simp [hlen_ne]
  rw [hres]
  set e : Fin (fullLetterCard t sw.R) ≃ FullLetter t sw.R := (fullLetterEquivFin t sw.R hR).symm
  have hedge_mem : ∀ u v : Fin (fullLetterCard t sw.R),
      (u.val, v.val) ∈ ((List.range (fullLetterCard t sw.R)).flatMap fun a =>
        (List.range (fullLetterCard t sw.R)).filterMap fun b =>
          if a != b && anyTestCode t sw a b then some (a, b) else none) ↔
        u ≠ v ∧ anyTestCode t sw u.val v.val = true := by
    intro u v
    simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]
    constructor
    · rintro ⟨a, _, b, _, hsome⟩
      split_ifs at hsome with hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, bne_iff_ne] at hc
      exact ⟨fun h => hc.1 (congrArg Fin.val h), hc.2⟩
    · rintro ⟨hne_uv, htest⟩
      refine ⟨u.val, u.isLt, v.val, v.isLt, ?_⟩
      have hne_val : u.val ≠ v.val := fun h => hne_uv (Fin.ext h)
      simp [bne_iff_ne, hne_val, htest]
  set Gdata : GraphData :=
    { nV := fullLetterCard t sw.R
      edges := (List.range (fullLetterCard t sw.R)).flatMap fun a =>
        (List.range (fullLetterCard t sw.R)).filterMap fun b =>
          if a != b && anyTestCode t sw a b then some (a, b) else none }
  let hiso : Gdata.toGraph ≃g graphA t sw (eZComp t) :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        change (e u ≠ e v ∧ _) ↔ (u ≠ v ∧ _)
        simp only [Gdata, hedge_mem, anyTestCode_iff t sw hR]
        constructor
        · rintro ⟨hne_e, h | h⟩
          · exact ⟨fun h' => hne_e (congrArg e h'), Or.inl ⟨fun h' => hne_e (congrArg e h'), h⟩⟩
          · exact ⟨fun h' => hne_e (congrArg e h'), Or.inr ⟨fun h' => hne_e (congrArg e h'.symm), h⟩⟩
        · rintro ⟨hne_uv, ⟨_, h⟩ | ⟨_, h⟩⟩
          · exact ⟨fun h' => hne_uv (e.injective h'), Or.inl h⟩
          · exact ⟨fun h' => hne_uv (e.injective h'), Or.inr h⟩ }
  have hQ : (tagPrime t + 2) * (tagPrime t + 2) * (sw.R ^ t.nGen * prodWg t) = QParam t sw.R := by
    have hcardTV : Fintype.card (TagVal (tagPrime t)) = tagPrime t + 2 := by
      rw [Fintype.card_congr (tagValEquivFin (tagPrime t)), Fintype.card_fin]
    have hcardTP : Fintype.card (TagPair (tagPrime t)) = (tagPrime t + 2) * (tagPrime t + 2) := by
      rw [Fintype.card_prod, hcardTV]
    unfold QParam D0
    rw [hcardTP, prodWg_eq]
  have hM41 : MatData.toMatrix 41 (fullLetterCard t sw.R)
      ((List.range (fullLetterCard t sw.R)).map fun a =>
        (List.range (fullLetterCard t sw.R)).map fun b =>
          fitEntryCode 41 sw.out41 sw.inc41 t sw a b) =
      (fitMat41 t sw (eZComp t)).submatrix e e := by
    ext u v
    simp only [MatData.toMatrix, Matrix.of_apply, Matrix.submatrix_apply, fitMat41]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range u.isLt]
    simp only [Option.map_some, Option.getD_some]
    rw [List.getElem?_map, List.getElem?_range v.isLt]
    simp only [Option.map_some, Option.getD_some]
    exact fitEntryCode_eq_fitMatGeneric 41 sw.out41 sw.inc41 t sw hR u v
  have hM83 : MatData.toMatrix 83 (fullLetterCard t sw.R)
      ((List.range (fullLetterCard t sw.R)).map fun a =>
        (List.range (fullLetterCard t sw.R)).map fun b =>
          fitEntryCode 83 sw.out83 sw.inc83 t sw a b) =
      (fitMat83 t sw (eZComp t)).submatrix e e := by
    ext u v
    simp only [MatData.toMatrix, Matrix.of_apply, Matrix.submatrix_apply, fitMat83]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range u.isLt]
    simp only [Option.map_some, Option.getD_some]
    rw [List.getElem?_map, List.getElem?_range v.isLt]
    simp only [Option.map_some, Option.getD_some]
    exact fitEntryCode_eq_fitMatGeneric 83 sw.out83 sw.inc83 t sw hR u v
  have hfit_of_iso : ∀ {F : Type} [Zero F] [One F]
      (M : Matrix (FullLetter t sw.R) (FullLetter t sw.R) F),
      IsFitting (graphA t sw (eZComp t)) M →
      IsFitting Gdata.toGraph (M.submatrix e e) := by
    intro F _ _ M hM
    refine ⟨fun u => hM.1 (e u), fun u v hnc => hM.2 (e u) (e v) fun hc => hnc ?_⟩
    rcases hc with heq | hadj
    · exact Or.inl (e.injective heq)
    · exact Or.inr (hiso.map_rel_iff.mp (show (graphA t sw (eZComp t)).Adj (hiso u) (hiso v) from hadj))
  refine ⟨⟨hiso⟩, hQ, ?_, ?_, ?_, ?_⟩
  · rw [hM41]; exact hfit_of_iso _ (fitMat41_isFitting t sw hsw (eZComp t))
  · rw [hM41, hQ]
    exact (Matrix.rank_submatrix_le _ _ _).trans (fitMat41_rank_le t sw hsw (eZComp t))
  · rw [hM83]; exact hfit_of_iso _ (fitMat83_isFitting t sw hsw (eZComp t))
  · rw [hM83, hQ]
    exact (Matrix.rank_submatrix_le _ _ _).trans (fitMat83_rank_le t sw hsw (eZComp t))

/-- Fallback specification of `permTestToGraphData` when `LogicalLetter t` is empty:
returns `(K_1, 5, [[1]], [[1]])`, valid over `𝔽_41` and `𝔽_83` with rank `1 ≤ 5`. -/
theorem permTestToGraphData_empty_spec (swFn : ℕ → SwitchData) (t : PermTestData)
    (hemp : IsEmpty (LogicalLetter t)) :
    permTestToGraphData swFn t = ({ nV := 1, edges := [] }, 5, [[1]], [[1]]) := by
  have hlen : (logicalCodes t).length = 0 := by
    by_contra hne
    have hpos : 0 < (logicalCodes t).length := Nat.pos_of_ne_zero hne
    exact hemp.false ((logicalLetterEquivFin t).symm ⟨0, hpos⟩)
  unfold permTestToGraphData buildFromSwitch
  simp [hlen]

/-! ## Section 8: `Primrec` / `Computable` proof for `permTestToGraphData` -/

private theorem primrec_list_all' {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α × β → Bool} (hf : Primrec f) (hp : Primrec p) :
    Primrec fun a => (f a).all fun b => p (a, b) :=
  primrec_list_all hf (Primrec.of_eq hp fun ⟨_, _⟩ => rfl)

private theorem primrec_list_any' {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α × β → Bool} (hf : Primrec f) (hp : Primrec p) :
    Primrec fun a => (f a).any fun b => p (a, b) :=
  primrec_list_any hf (Primrec.of_eq hp fun ⟨_, _⟩ => rfl)

private theorem primrec_list_map' {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α × β → γ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => (f a).map fun b => g (a, b) :=
  Primrec.list_map hf (Primrec.of_eq hg fun ⟨_, _⟩ => rfl)

private theorem primrec_list_foldl' {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → σ} {h : α × σ × β → σ}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => (f a).foldl (fun s b => h (a, s, b)) (g a) :=
  Primrec.list_foldl (h := fun a sb => h (a, sb)) hf hg (Primrec.of_eq hh fun ⟨_, _⟩ => rfl)

private theorem primrec_list_filterMap' {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α × β → Option γ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => (f a).filterMap fun b => g (a, b) :=
  primrec_list_filterMap hf (Primrec.of_eq hg fun ⟨_, _⟩ => rfl)

private theorem primrec_list_flatMap' {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α × β → List γ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => (f a).flatMap fun b => g (a, b) :=
  primrec_list_flatMap hf (Primrec.of_eq hg fun ⟨_, _⟩ => rfl)

private theorem primrec_comp3 {α β₁ β₂ β₃ σ : Type*}
    [Primcodable α] [Primcodable β₁] [Primcodable β₂] [Primcodable β₃] [Primcodable σ]
    {f : β₁ → β₂ → β₃ → σ} {g₁ : α → β₁} {g₂ : α → β₂} {g₃ : α → β₃}
    (hf : Primrec (fun p : β₁ × β₂ × β₃ => f p.1 p.2.1 p.2.2))
    (hg₁ : Primrec g₁) (hg₂ : Primrec g₂) (hg₃ : Primrec g₃) :
    Primrec (fun a => f (g₁ a) (g₂ a) (g₃ a)) :=
  (hf.comp (Primrec.pair hg₁ (Primrec.pair hg₂ hg₃))).of_eq fun _ => rfl

private theorem primrec_comp4 {α β₁ β₂ β₃ β₄ σ : Type*}
    [Primcodable α] [Primcodable β₁] [Primcodable β₂] [Primcodable β₃] [Primcodable β₄] [Primcodable σ]
    {f : β₁ → β₂ → β₃ → β₄ → σ} {g₁ : α → β₁} {g₂ : α → β₂} {g₃ : α → β₃} {g₄ : α → β₄}
    (hf : Primrec (fun p : β₁ × β₂ × β₃ × β₄ => f p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hg₁ : Primrec g₁) (hg₂ : Primrec g₂) (hg₃ : Primrec g₃) (hg₄ : Primrec g₄) :
    Primrec (fun a => f (g₁ a) (g₂ a) (g₃ a) (g₄ a)) :=
  (hf.comp (Primrec.pair hg₁ (Primrec.pair hg₂ (Primrec.pair hg₃ hg₄)))).of_eq fun _ => rfl

theorem primrec_graphData_mk : Primrec₂ GraphData.mk :=
  Primrec.of_equiv_symm

theorem primrec_sw_R : Primrec (fun s : SwitchData => s.R) :=
  Primrec.fst.comp Primrec.of_equiv

theorem primrec_sw_out41 : Primrec (fun s : SwitchData => s.out41) :=
  Primrec.fst.comp (Primrec.snd.comp Primrec.of_equiv)

theorem primrec_sw_inc41 : Primrec (fun s : SwitchData => s.inc41) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.of_equiv))

theorem primrec_sw_out53 : Primrec (fun s : SwitchData => s.out53) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.of_equiv)))

theorem primrec_sw_inc53 : Primrec (fun s : SwitchData => s.inc53) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.of_equiv))))

theorem primrec_sw_out71 : Primrec (fun s : SwitchData => s.out71) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp Primrec.of_equiv)))))

theorem primrec_sw_inc71 : Primrec (fun s : SwitchData => s.inc71) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.of_equiv))))))

theorem primrec_sw_out83 : Primrec (fun s : SwitchData => s.out83) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.of_equiv)))))))

theorem primrec_sw_inc83 : Primrec (fun s : SwitchData => s.inc83) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.of_equiv))))))))

theorem primrec_sw_outQ : Primrec (fun s : SwitchData => s.outQ) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp Primrec.of_equiv)))))))))

theorem primrec_sw_incQ : Primrec (fun s : SwitchData => s.incQ) :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp Primrec.of_equiv)))))))))

theorem primrec_siteColor : Primrec₂ siteColor := by
  unfold siteColor
  have htc : Primrec (fun p : PermTestData × ℕ => tagPrime p.1 + 2) :=
    Primrec.nat_add.comp (primrec_tagPrime.comp Primrec.fst) (Primrec.const 2)
  exact Primrec.nat_div.comp Primrec.snd (Primrec.nat_mul.comp htc htc)

theorem primrec_siteTagB : Primrec₂ siteTagB := by
  unfold siteTagB
  have htc : Primrec (fun p : PermTestData × ℕ => tagPrime p.1 + 2) :=
    Primrec.nat_add.comp (primrec_tagPrime.comp Primrec.fst) (Primrec.const 2)
  exact Primrec.nat_div.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.nat_mul.comp htc htc)) htc

theorem primrec_siteTagC : Primrec₂ siteTagC := by
  unfold siteTagC
  have htc : Primrec (fun p : PermTestData × ℕ => tagPrime p.1 + 2) :=
    Primrec.nat_add.comp (primrec_tagPrime.comp Primrec.fst) (Primrec.const 2)
  exact Primrec.nat_mod.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.nat_mul.comp htc htc)) htc

theorem primrec_logicalLabelAtIdx :
    Primrec (fun p : PermTestData × ℕ × ℕ => logicalLabelAtIdx p.1 p.2.1 p.2.2) := by
  unfold logicalLabelAtIdx
  have hS : Primrec (fun p : PermTestData × ℕ × ℕ => siteLabelCard p.1) :=
    primrec_siteLabelCard.comp Primrec.fst
  exact Primrec.nat_mod.comp
    (Primrec.nat_div.comp (Primrec.fst.comp Primrec.snd)
      (primrec_pow'.comp hS (Primrec.snd.comp Primrec.snd))) hS

theorem primrec_logicalLabelAtWord :
    Primrec (fun p : PermTestData × ℕ × Word => logicalLabelAtWord p.1 p.2.1 p.2.2) := by
  have hw6h1 : Primrec (fun p : PermTestData × ℕ × Word =>
      wordBallList p.1.nGen (6 * testRadius p.1 + 1)) :=
    primrec_wordBallList.comp (primrec_permTest_nGen.comp Primrec.fst)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 6) (primrec_testRadius.comp Primrec.fst)))
  have hidx := primrec_list_idxOf.comp hw6h1 (Primrec.snd.comp Primrec.snd)
  have heIdx := primrec_list_idxOf.comp hw6h1 (Primrec.const ([] : Word))
  exact (Primrec.ite (PrimrecRel.comp Primrec.nat_lt hidx (Primrec.list_length.comp hw6h1))
    (primrec_logicalLabelAtIdx.comp (Primrec.pair Primrec.fst (Primrec.pair (Primrec.fst.comp Primrec.snd) hidx)))
    (primrec_logicalLabelAtIdx.comp (Primrec.pair Primrec.fst (Primrec.pair (Primrec.fst.comp Primrec.snd) heIdx)))).of_eq
    fun _ => rfl

theorem primrec_permTest_eval : Primrec₂ PermTestData.eval := by
  unfold PermTestData.eval
  have hlit : Primrec₂ (fun (tc : (PermTestData × List Bool) × List (ℕ × Bool)) (lit : ℕ × Bool) =>
      tc.1.2.getD lit.1 false == lit.2) :=
    primrec_beq.comp
      (primrec_list_getD'.comp (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.const false))))
      (Primrec.snd.comp Primrec.snd)
  have hcl : Primrec₂ (fun (tb : PermTestData × List Bool) (c : List (ℕ × Bool)) =>
      c.any fun lit => tb.2.getD lit.1 false == lit.2) :=
    primrec_list_any Primrec.snd hlit
  exact (primrec_list_all (primrec_permTest_clauses.comp Primrec.fst) hcl).of_eq fun _ => rfl

theorem primrec_isLogicalCode : Primrec₂ isLogicalCode := by
  have hw6h1 : Primrec (fun p : PermTestData × ℕ => wordBallList p.1.nGen (6 * testRadius p.1 + 1)) :=
    primrec_wordBallList.comp (primrec_permTest_nGen.comp Primrec.fst)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 6) (primrec_testRadius.comp Primrec.fst)))
  have hlen := Primrec.list_length.comp hw6h1
  have heIdx := primrec_list_idxOf.comp hw6h1 (Primrec.const ([] : Word))
  have hv_pred : Primrec₂ (fun (pu : (PermTestData × ℕ) × ℕ) (v : ℕ) =>
      let lu := logicalLabelAtIdx pu.1.1 pu.1.2 pu.2
      let lv := logicalLabelAtIdx pu.1.1 pu.1.2 v
      !(siteColor pu.1.1 lu == siteColor pu.1.1 lv) ||
        (siteTagB pu.1.1 lu == siteTagB pu.1.1 lv && siteTagC pu.1.1 lu == siteTagC pu.1.1 lv)) := by
    have ht : Primrec (fun q : ((PermTestData × ℕ) × ℕ) × ℕ => q.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hL : Primrec (fun q : ((PermTestData × ℕ) × ℕ) × ℕ => q.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hu : Primrec (fun q : ((PermTestData × ℕ) × ℕ) × ℕ => q.1.2) :=
      Primrec.snd.comp Primrec.fst
    have hv : Primrec (fun q : ((PermTestData × ℕ) × ℕ) × ℕ => q.2) := Primrec.snd
    have hlu := primrec_logicalLabelAtIdx.comp (Primrec.pair ht (Primrec.pair hL hu))
    have hlv := primrec_logicalLabelAtIdx.comp (Primrec.pair ht (Primrec.pair hL hv))
    exact (primrec_bool_or.comp
      (primrec_bool_not.comp (primrec_beq.comp (primrec_siteColor.comp ht hlu) (primrec_siteColor.comp ht hlv)))
      (primrec_bool_and.comp
        (primrec_beq.comp (primrec_siteTagB.comp ht hlu) (primrec_siteTagB.comp ht hlv))
        (primrec_beq.comp (primrec_siteTagC.comp ht hlu) (primrec_siteTagC.comp ht hlv)))).of_eq fun _ => rfl
  have hu_pred : Primrec₂ (fun (p : PermTestData × ℕ) (u : ℕ) =>
      (List.range (wordBallList p.1.nGen (6 * testRadius p.1 + 1)).length).all fun v =>
        let lu := logicalLabelAtIdx p.1 p.2 u
        let lv := logicalLabelAtIdx p.1 p.2 v
        !(siteColor p.1 lu == siteColor p.1 lv) ||
          (siteTagB p.1 lu == siteTagB p.1 lv && siteTagC p.1 lu == siteTagC p.1 lv)) :=
    primrec_list_all (Primrec.list_range.comp (hlen.comp Primrec.fst)) hv_pred
  have heqCT : Primrec (fun p : PermTestData × ℕ =>
      (List.range (wordBallList p.1.nGen (6 * testRadius p.1 + 1)).length).all fun u =>
        (List.range (wordBallList p.1.nGen (6 * testRadius p.1 + 1)).length).all fun v =>
          let lu := logicalLabelAtIdx p.1 p.2 u
          let lv := logicalLabelAtIdx p.1 p.2 v
          !(siteColor p.1 lu == siteColor p.1 lv) ||
            (siteTagB p.1 lu == siteTagB p.1 lv && siteTagC p.1 lu == siteTagC p.1 lv)) :=
    primrec_list_all (Primrec.list_range.comp hlen) hu_pred
  have hbit : Primrec₂ (fun (p : PermTestData × ℕ) (w : Word) =>
      let w6h1 := wordBallList p.1.nGen (6 * testRadius p.1 + 1)
      let eIdx := w6h1.idxOf []
      let idx := w6h1.idxOf w
      if idx < w6h1.length then
        siteColor p.1 (logicalLabelAtIdx p.1 p.2 idx) ==
        siteColor p.1 (logicalLabelAtIdx p.1 p.2 eIdx)
      else false) := by
    have ht : Primrec (fun q : (PermTestData × ℕ) × Word => q.1.1) := Primrec.fst.comp Primrec.fst
    have hL : Primrec (fun q : (PermTestData × ℕ) × Word => q.1.2) := Primrec.snd.comp Primrec.fst
    have hw : Primrec (fun q : (PermTestData × ℕ) × Word => q.2) := Primrec.snd
    have hidx := primrec_list_idxOf.comp (hw6h1.comp Primrec.fst) hw
    have he : Primrec (fun q : (PermTestData × ℕ) × Word =>
        (wordBallList q.1.1.nGen (6 * testRadius q.1.1 + 1)).idxOf []) := heIdx.comp Primrec.fst
    exact (Primrec.ite (PrimrecRel.comp Primrec.nat_lt hidx (hlen.comp Primrec.fst))
      (primrec_beq.comp
        (primrec_siteColor.comp ht (primrec_logicalLabelAtIdx.comp (Primrec.pair ht (Primrec.pair hL hidx))))
        (primrec_siteColor.comp ht (primrec_logicalLabelAtIdx.comp (Primrec.pair ht (Primrec.pair hL he)))))
      (Primrec.const false)).of_eq fun _ => rfl
  have hbits := Primrec.list_map (primrec_permTest_testedWords.comp Primrec.fst) hbit
  exact (primrec_bool_and.comp heqCT (primrec_permTest_eval.comp Primrec.fst hbits)).of_eq fun _ => rfl

theorem primrec_logicalCodes : Primrec logicalCodes := by
  unfold logicalCodes
  exact primrec_list_filter
    (Primrec.list_range.comp (primrec_pow'.comp primrec_siteLabelCard
      (Primrec.list_length.comp
        (primrec_wordBallList.comp primrec_permTest_nGen
          (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 6) primrec_testRadius))))))
    primrec_isLogicalCode

theorem primrec_outRecordCode :
    Primrec (fun p : PermTestData × ℕ × ℕ => outRecordCode p.1 p.2.1 p.2.2) := by
  have hw6h : Primrec (fun p : PermTestData × ℕ × ℕ => wordBallList p.1.nGen (6 * testRadius p.1)) :=
    primrec_wordBallList.comp (primrec_permTest_nGen.comp Primrec.fst)
      (Primrec.nat_mul.comp (Primrec.const 6) (primrec_testRadius.comp Primrec.fst))
  have hS : Primrec (fun p : PermTestData × ℕ × ℕ => siteLabelCard p.1) :=
    primrec_siteLabelCard.comp Primrec.fst
  have hf1 : Primrec₂ (fun (p : PermTestData × ℕ × ℕ) (aj : ℕ × ℕ) =>
      aj.1 + logicalLabelAtWord p.1 p.2.1 ((wordBallList p.1.nGen (6 * testRadius p.1)).getD aj.2 []) *
        siteLabelCard p.1 ^ aj.2) := by
    have ht : Primrec (fun q : (PermTestData × ℕ × ℕ) × ℕ × ℕ => q.1.1) := Primrec.fst.comp Primrec.fst
    have hL : Primrec (fun q : (PermTestData × ℕ × ℕ) × ℕ × ℕ => q.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hacc : Primrec (fun q : (PermTestData × ℕ × ℕ) × ℕ × ℕ => q.2.1) := Primrec.fst.comp Primrec.snd
    have hj : Primrec (fun q : (PermTestData × ℕ × ℕ) × ℕ × ℕ => q.2.2) := Primrec.snd.comp Primrec.snd
    have hw := primrec_list_getD'.comp (Primrec.pair (hw6h.comp Primrec.fst) (Primrec.pair hj (Primrec.const ([] : Word))))
    have h1 := primrec_logicalLabelAtWord.comp (Primrec.pair ht (Primrec.pair hL hw))
    have h2 := primrec_pow'.comp (hS.comp Primrec.fst) hj
    have h3 := Primrec.nat_add.comp hacc (Primrec.nat_mul.comp h1 h2)
    exact h3.of_eq fun ⟨_, _⟩ => rfl
  have hf2 : Primrec₂ (fun (p : PermTestData × ℕ × ℕ) (aj : ℕ × ℕ) =>
      aj.1 + logicalLabelAtWord p.1 p.2.1
        (wordMul [(p.2.2, false)] ((wordBallList p.1.nGen (6 * testRadius p.1)).getD aj.2 [])) *
        siteLabelCard p.1 ^ aj.2) := by
    have ht : Primrec (fun q : (PermTestData × ℕ × ℕ) × ℕ × ℕ => q.1.1) := Primrec.fst.comp Primrec.fst
    have hL : Primrec (fun q : (PermTestData × ℕ × ℕ) × ℕ × ℕ => q.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hg : Primrec (fun q : (PermTestData × ℕ × ℕ) × ℕ × ℕ => q.1.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have hacc : Primrec (fun q : (PermTestData × ℕ × ℕ) × ℕ × ℕ => q.2.1) := Primrec.fst.comp Primrec.snd
    have hj : Primrec (fun q : (PermTestData × ℕ × ℕ) × ℕ × ℕ => q.2.2) := Primrec.snd.comp Primrec.snd
    have hw := primrec_list_getD'.comp (Primrec.pair (hw6h.comp Primrec.fst) (Primrec.pair hj (Primrec.const ([] : Word))))
    have hgw := primrec_wordMul.comp
      (Primrec.list_cons.comp (Primrec.pair hg (Primrec.const false)) (Primrec.const ([] : Word))) hw
    have h1 := primrec_logicalLabelAtWord.comp (Primrec.pair ht (Primrec.pair hL hgw))
    have h2 := primrec_pow'.comp (hS.comp Primrec.fst) hj
    have h3 := Primrec.nat_add.comp hacc (Primrec.nat_mul.comp h1 h2)
    exact h3.of_eq fun ⟨_, _⟩ => rfl
  have hn1 := Primrec.list_foldl (Primrec.list_range.comp (Primrec.list_length.comp hw6h)) (Primrec.const 0) hf1
  have hn2 := Primrec.list_foldl (Primrec.list_range.comp (Primrec.list_length.comp hw6h)) (Primrec.const 0) hf2
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp hn1 (primrec_portRecordHalfCard.comp Primrec.fst)) hn2).of_eq
    fun _ => rfl

theorem primrec_incRecordCode :
    Primrec (fun p : PermTestData × ℕ × ℕ => incRecordCode p.1 p.2.1 p.2.2) := by
  have hw6h : Primrec (fun p : PermTestData × ℕ × ℕ => wordBallList p.1.nGen (6 * testRadius p.1)) :=
    primrec_wordBallList.comp (primrec_permTest_nGen.comp Primrec.fst)
      (Primrec.nat_mul.comp (Primrec.const 6) (primrec_testRadius.comp Primrec.fst))
  have hS : Primrec (fun p : PermTestData × ℕ × ℕ => siteLabelCard p.1) :=
    primrec_siteLabelCard.comp Primrec.fst
  have hf1 : Primrec₂ (fun (p : PermTestData × ℕ × ℕ) (aj : ℕ × ℕ) =>
      aj.1 + logicalLabelAtWord p.1 p.2.1
        (wordMul [(p.2.2, true)] ((wordBallList p.1.nGen (6 * testRadius p.1)).getD aj.2 [])) *
        siteLabelCard p.1 ^ aj.2) := by
    have ht : Primrec (fun q : (PermTestData × ℕ × ℕ) × ℕ × ℕ => q.1.1) := Primrec.fst.comp Primrec.fst
    have hL : Primrec (fun q : (PermTestData × ℕ × ℕ) × ℕ × ℕ => q.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hg : Primrec (fun q : (PermTestData × ℕ × ℕ) × ℕ × ℕ => q.1.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have hacc : Primrec (fun q : (PermTestData × ℕ × ℕ) × ℕ × ℕ => q.2.1) := Primrec.fst.comp Primrec.snd
    have hj : Primrec (fun q : (PermTestData × ℕ × ℕ) × ℕ × ℕ => q.2.2) := Primrec.snd.comp Primrec.snd
    have hw := primrec_list_getD'.comp (Primrec.pair (hw6h.comp Primrec.fst) (Primrec.pair hj (Primrec.const ([] : Word))))
    have hgw := primrec_wordMul.comp
      (Primrec.list_cons.comp (Primrec.pair hg (Primrec.const true)) (Primrec.const ([] : Word))) hw
    have h1 := primrec_logicalLabelAtWord.comp (Primrec.pair ht (Primrec.pair hL hgw))
    have h2 := primrec_pow'.comp (hS.comp Primrec.fst) hj
    have h3 := Primrec.nat_add.comp hacc (Primrec.nat_mul.comp h1 h2)
    exact h3.of_eq fun ⟨_, _⟩ => rfl
  have hf2 : Primrec₂ (fun (p : PermTestData × ℕ × ℕ) (aj : ℕ × ℕ) =>
      aj.1 + logicalLabelAtWord p.1 p.2.1 ((wordBallList p.1.nGen (6 * testRadius p.1)).getD aj.2 []) *
        siteLabelCard p.1 ^ aj.2) := by
    have ht : Primrec (fun q : (PermTestData × ℕ × ℕ) × ℕ × ℕ => q.1.1) := Primrec.fst.comp Primrec.fst
    have hL : Primrec (fun q : (PermTestData × ℕ × ℕ) × ℕ × ℕ => q.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hacc : Primrec (fun q : (PermTestData × ℕ × ℕ) × ℕ × ℕ => q.2.1) := Primrec.fst.comp Primrec.snd
    have hj : Primrec (fun q : (PermTestData × ℕ × ℕ) × ℕ × ℕ => q.2.2) := Primrec.snd.comp Primrec.snd
    have hw := primrec_list_getD'.comp (Primrec.pair (hw6h.comp Primrec.fst) (Primrec.pair hj (Primrec.const ([] : Word))))
    have h1 := primrec_logicalLabelAtWord.comp (Primrec.pair ht (Primrec.pair hL hw))
    have h2 := primrec_pow'.comp (hS.comp Primrec.fst) hj
    have h3 := Primrec.nat_add.comp hacc (Primrec.nat_mul.comp h1 h2)
    exact h3.of_eq fun ⟨_, _⟩ => rfl
  have hn1 := Primrec.list_foldl (Primrec.list_range.comp (Primrec.list_length.comp hw6h)) (Primrec.const 0) hf1
  have hn2 := Primrec.list_foldl (Primrec.list_range.comp (Primrec.list_length.comp hw6h)) (Primrec.const 0) hf2
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp hn1 (primrec_portRecordHalfCard.comp Primrec.fst)) hn2).of_eq
    fun _ => rfl

theorem primrec_wgComp : Primrec₂ wgComp := by
  unfold wgComp
  have hh : Primrec₂ (fun (p : PermTestData × ℕ) (ao : ℕ × ℕ) =>
      ao.1 * nthPrime (p.2 * portRecordCard p.1 + ao.2)) :=
    Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
      (primrec_nthPrime.comp (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst)
          (primrec_portRecordCard.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.snd)))
  exact Primrec.list_foldl (Primrec.list_range.comp (primrec_portRecordCard.comp Primrec.fst))
    (Primrec.const 1) hh

theorem primrec_wgPrefixProd : Primrec₂ wgPrefixProd := by
  unfold wgPrefixProd
  have hh : Primrec₂ (fun (p : PermTestData × ℕ) (aj : ℕ × ℕ) =>
      aj.1 * wgComp p.1 aj.2) :=
    Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
      (primrec_wgComp.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_foldl (Primrec.list_range.comp Primrec.snd) (Primrec.const 1) hh

theorem primrec_prodWg : Primrec prodWg :=
  primrec_wgPrefixProd.comp Primrec.id primrec_permTest_nGen

theorem primrec_portZOffset : Primrec₂ portZOffset := by
  unfold portZOffset
  have hh : Primrec₂ (fun (p : PermTestData × ℕ) (aj : ℕ × ℕ) =>
      aj.1 + portRecordCard p.1 * wgComp p.1 aj.2) :=
    Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_mul.comp (primrec_portRecordCard.comp (Primrec.fst.comp Primrec.fst))
        (primrec_wgComp.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))
  exact Primrec.list_foldl (Primrec.list_range.comp Primrec.snd) (Primrec.const 0) hh

theorem primrec_cardPortZ : Primrec cardPortZ :=
  primrec_portZOffset.comp Primrec.id primrec_permTest_nGen

theorem primrec_portZCode :
    Primrec (fun p : PermTestData × ℕ × ℕ × ℕ => portZCode p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold portZCode
  have ht : Primrec (fun p : PermTestData × ℕ × ℕ × ℕ => p.1) := Primrec.fst
  have hg : Primrec (fun p : PermTestData × ℕ × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
  have ho : Primrec (fun p : PermTestData × ℕ × ℕ × ℕ => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have ha : Primrec (fun p : PermTestData × ℕ × ℕ × ℕ => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (primrec_portZOffset.comp ht hg)
      (Primrec.nat_mul.comp ho (primrec_wgComp.comp ht hg))) ha

theorem primrec_fullLetterCard : Primrec₂ fullLetterCard := by
  unfold fullLetterCard
  have hL : Primrec (fun p : PermTestData × ℕ => (logicalCodes p.1).length) :=
    Primrec.list_length.comp (primrec_logicalCodes.comp Primrec.fst)
  have hP : Primrec (fun p : PermTestData × ℕ => prodWg p.1) := primrec_prodWg.comp Primrec.fst
  have hRd : Primrec (fun p : PermTestData × ℕ => p.2 ^ p.1.nGen) :=
    primrec_pow'.comp Primrec.snd (primrec_permTest_nGen.comp Primrec.fst)
  exact Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp hL hP) hP) hRd) hRd

theorem primrec_unpackIncR :
    Primrec (fun p : PermTestData × ℕ × ℕ => unpackIncR p.1 p.2.1 p.2.2) := by
  unfold unpackIncR
  have hRd : Primrec (fun p : PermTestData × ℕ × ℕ => p.2.1 ^ p.1.nGen) :=
    primrec_pow'.comp (Primrec.fst.comp Primrec.snd) (primrec_permTest_nGen.comp Primrec.fst)
  exact Primrec.nat_mod.comp (Primrec.snd.comp Primrec.snd) hRd

theorem primrec_unpackOutR :
    Primrec (fun p : PermTestData × ℕ × ℕ => unpackOutR p.1 p.2.1 p.2.2) := by
  unfold unpackOutR
  have hRd : Primrec (fun p : PermTestData × ℕ × ℕ => p.2.1 ^ p.1.nGen) :=
    primrec_pow'.comp (Primrec.fst.comp Primrec.snd) (primrec_permTest_nGen.comp Primrec.fst)
  exact Primrec.nat_mod.comp (Primrec.nat_div.comp (Primrec.snd.comp Primrec.snd) hRd) hRd

theorem primrec_unpackIncA :
    Primrec (fun p : PermTestData × ℕ × ℕ => unpackIncA p.1 p.2.1 p.2.2) := by
  unfold unpackIncA
  have hRd : Primrec (fun p : PermTestData × ℕ × ℕ => p.2.1 ^ p.1.nGen) :=
    primrec_pow'.comp (Primrec.fst.comp Primrec.snd) (primrec_permTest_nGen.comp Primrec.fst)
  have hP : Primrec (fun p : PermTestData × ℕ × ℕ => prodWg p.1) := primrec_prodWg.comp Primrec.fst
  exact Primrec.nat_mod.comp
    (Primrec.nat_div.comp (Primrec.nat_div.comp (Primrec.snd.comp Primrec.snd) hRd) hRd) hP

theorem primrec_unpackOutA :
    Primrec (fun p : PermTestData × ℕ × ℕ => unpackOutA p.1 p.2.1 p.2.2) := by
  unfold unpackOutA
  have hRd : Primrec (fun p : PermTestData × ℕ × ℕ => p.2.1 ^ p.1.nGen) :=
    primrec_pow'.comp (Primrec.fst.comp Primrec.snd) (primrec_permTest_nGen.comp Primrec.fst)
  have hP : Primrec (fun p : PermTestData × ℕ × ℕ => prodWg p.1) := primrec_prodWg.comp Primrec.fst
  exact Primrec.nat_mod.comp
    (Primrec.nat_div.comp
      (Primrec.nat_div.comp (Primrec.nat_div.comp (Primrec.snd.comp Primrec.snd) hRd) hRd) hP) hP

theorem primrec_unpackIL :
    Primrec (fun p : PermTestData × ℕ × ℕ => unpackIL p.1 p.2.1 p.2.2) := by
  unfold unpackIL
  have hRd : Primrec (fun p : PermTestData × ℕ × ℕ => p.2.1 ^ p.1.nGen) :=
    primrec_pow'.comp (Primrec.fst.comp Primrec.snd) (primrec_permTest_nGen.comp Primrec.fst)
  have hP : Primrec (fun p : PermTestData × ℕ × ℕ => prodWg p.1) := primrec_prodWg.comp Primrec.fst
  exact Primrec.nat_div.comp
    (Primrec.nat_div.comp
      (Primrec.nat_div.comp (Primrec.nat_div.comp (Primrec.snd.comp Primrec.snd) hRd) hRd) hP) hP

theorem primrec_unpackLcode :
    Primrec (fun p : PermTestData × ℕ × ℕ => unpackLcode p.1 p.2.1 p.2.2) := by
  unfold unpackLcode
  exact primrec_list_getD'.comp (Primrec.pair (primrec_logicalCodes.comp Primrec.fst)
    (Primrec.pair primrec_unpackIL (Primrec.const 0)))

theorem primrec_pairLabelCode :
    Primrec (fun p : PermTestData × ℕ × ℕ => pairLabelCode p.1 p.2.1 p.2.2) := by
  have hq : Primrec (fun p : PermTestData × ℕ × ℕ => tagPrime p.1) := primrec_tagPrime.comp Primrec.fst
  have hw2h : Primrec (fun p : PermTestData × ℕ × ℕ => wordBallList p.1.nGen (2 * testRadius p.1)) :=
    primrec_wordBallList.comp (primrec_permTest_nGen.comp Primrec.fst)
      (Primrec.nat_mul.comp (Primrec.const 2) (primrec_testRadius.comp Primrec.fst))
  have hdxy := Primrec.nat_mod.comp
    (Primrec.nat_sub.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) hq) (Primrec.snd.comp Primrec.snd)) hq
  have hdyx := Primrec.nat_mod.comp
    (Primrec.nat_sub.comp (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) hq) (Primrec.fst.comp Primrec.snd)) hq
  have hp : Primrec₂ (fun (p : PermTestData × ℕ × ℕ) (m : ℕ) =>
      ((p.2.1 + tagPrime p.1 - p.2.2) % tagPrime p.1 == (m + 1) % tagPrime p.1) ||
      ((p.2.2 + tagPrime p.1 - p.2.1) % tagPrime p.1 == (m + 1) % tagPrime p.1)) := by
    have hm1 := Primrec.nat_mod.comp (Primrec.succ.comp Primrec.snd) (hq.comp Primrec.fst)
    exact primrec_bool_or.comp
      (primrec_beq.comp (hdxy.comp Primrec.fst) hm1)
      (primrec_beq.comp (hdyx.comp Primrec.fst) hm1)
  have hfind := primrec_list_find? (Primrec.list_range.comp (Primrec.list_length.comp hw2h)) hp
  have hsome : Primrec₂ (fun (p : PermTestData × ℕ × ℕ) (m : ℕ) =>
      (wordBallList p.1.nGen (2 * testRadius p.1)).getD m []) :=
    primrec_list_getD'.comp (Primrec.pair (hw2h.comp Primrec.fst) (Primrec.pair Primrec.snd (Primrec.const ([] : Word))))
  exact (Primrec.option_casesOn hfind (Primrec.const ([] : Word)) hsome).of_eq fun p => by
    unfold pairLabelCode
    dsimp only
    cases List.find? _ _ <;> rfl

private theorem primrec_uopNat {α : Type*} [Primcodable α]
    {a b x y : α → ℕ} (ha : Primrec a) (hb : Primrec b) (hx : Primrec x) (hy : Primrec y) :
    Primrec fun s => isUnorderedPair (a s) (b s) (x s) (y s) :=
  (primrec_bool_or.comp
    (primrec_bool_and.comp (primrec_beq.comp hx ha) (primrec_beq.comp hy hb))
    (primrec_bool_and.comp (primrec_beq.comp hx hb) (primrec_beq.comp hy ha))).of_eq fun _ => rfl

private theorem primrec_oppNat {α : Type*} [Primcodable α]
    {a b x1 y1 x2 y2 : α → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hx1 : Primrec x1) (hy1 : Primrec y1)
    (hx2 : Primrec x2) (hy2 : Primrec y2) :
    Primrec fun s =>
      (x1 s == 0 && y1 s == a s && x2 s == b s && y2 s == 0) ||
      (x1 s == a s && y1 s == 0 && x2 s == 0 && y2 s == b s) :=
  primrec_bool_or.comp
    (primrec_bool_and.comp
      (primrec_bool_and.comp
        (primrec_bool_and.comp (primrec_beq.comp hx1 (Primrec.const 0)) (primrec_beq.comp hy1 ha))
        (primrec_beq.comp hx2 hb))
      (primrec_beq.comp hy2 (Primrec.const 0)))
    (primrec_bool_and.comp
      (primrec_bool_and.comp
        (primrec_bool_and.comp (primrec_beq.comp hx1 ha) (primrec_beq.comp hy1 (Primrec.const 0)))
        (primrec_beq.comp hx2 (Primrec.const 0)))
      (primrec_beq.comp hy2 hb))

theorem primrec_hasDetectionCode :
    Primrec (fun p : PermTestData × ℕ × ℕ => hasDetectionCode p.1 p.2.1 p.2.2) := by
  have hq : Primrec (fun p : PermTestData × ℕ × ℕ => tagPrime p.1) := primrec_tagPrime.comp Primrec.fst
  have hw2h : Primrec (fun p : PermTestData × ℕ × ℕ => wordBallList p.1.nGen (2 * testRadius p.1)) :=
    primrec_wordBallList.comp (primrec_permTest_nGen.comp Primrec.fst)
      (Primrec.nat_mul.comp (Primrec.const 2) (primrec_testRadius.comp Primrec.fst))
  have hpairs : Primrec (fun p : PermTestData × ℕ × ℕ => indexPairsList p.1) :=
    primrec_indexPairsList.comp Primrec.fst
  let mkB : ∀ {α : Type} [Primcodable α] (ft : α → PermTestData) (fL : α → ℕ) (fw : α → Word),
      Primrec ft → Primrec fL → Primrec fw →
      Primrec fun s => siteTagB (ft s) (logicalLabelAtWord (ft s) (fL s) (fw s)) :=
    fun _ _ _ hft hfL hfw =>
      primrec_siteTagB.comp hft (primrec_comp3 primrec_logicalLabelAtWord hft hfL hfw)
  let mkC : ∀ {α : Type} [Primcodable α] (ft : α → PermTestData) (fL : α → ℕ) (fw : α → Word),
      Primrec ft → Primrec fL → Primrec fw →
      Primrec fun s => siteTagC (ft s) (logicalLabelAtWord (ft s) (fL s) (fw s)) :=
    fun _ _ _ hft hfL hfw =>
      primrec_siteTagC.comp hft (primrec_comp3 primrec_logicalLabelAtWord hft hfL hfw)
  -- r1
  have hr1_body : Primrec (fun q : (PermTestData × ℕ × ℕ) × Word =>
      let bXw := siteTagB q.1.1 (logicalLabelAtWord q.1.1 q.1.2.1 q.2)
      let bYw := siteTagB q.1.1 (logicalLabelAtWord q.1.1 q.1.2.2 q.2)
      let cXw := siteTagC q.1.1 (logicalLabelAtWord q.1.1 q.1.2.1 q.2)
      let cYw := siteTagC q.1.1 (logicalLabelAtWord q.1.1 q.1.2.2 q.2)
      (decide (2 ≤ bXw) && decide (2 ≤ bYw) && (bXw != bYw) && (pairLabelCode q.1.1 (bXw - 2) (bYw - 2) == q.2)) ||
      (decide (2 ≤ cXw) && decide (2 ≤ cYw) && (cXw != cYw) && (pairLabelCode q.1.1 (cXw - 2) (cYw - 2) == q.2))) := by
    have ht : Primrec (fun q : (PermTestData × ℕ × ℕ) × Word => q.1.1) := Primrec.fst.comp Primrec.fst
    have hLx : Primrec (fun q : (PermTestData × ℕ × ℕ) × Word => q.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hLy : Primrec (fun q : (PermTestData × ℕ × ℕ) × Word => q.1.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have hw : Primrec (fun q : (PermTestData × ℕ × ℕ) × Word => q.2) := Primrec.snd
    have hbX := mkB _ _ _ ht hLx hw
    have hbY := mkB _ _ _ ht hLy hw
    have hcX := mkC _ _ _ ht hLx hw
    have hcY := mkC _ _ _ ht hLy hw
    have mkR1 : ∀ {u v : (PermTestData × ℕ × ℕ) × Word → ℕ}, Primrec u → Primrec v →
        Primrec fun s => decide (2 ≤ u s) && decide (2 ≤ v s) && (u s != v s) &&
          (pairLabelCode s.1.1 (u s - 2) (v s - 2) == s.2) := fun hu hv =>
      primrec_bool_and.comp
        (primrec_bool_and.comp
          (primrec_bool_and.comp
            ((PrimrecRel.comp Primrec.nat_le (Primrec.const 2) hu).decide)
            ((PrimrecRel.comp Primrec.nat_le (Primrec.const 2) hv).decide))
          (primrec_bne.comp hu hv))
        (primrec_beq.comp
          (primrec_comp3 primrec_pairLabelCode ht
            (Primrec.nat_sub.comp hu (Primrec.const 2))
            (Primrec.nat_sub.comp hv (Primrec.const 2)))
          hw)
    exact primrec_bool_or.comp (mkR1 hbX hbY) (mkR1 hcX hcY)
  have hr1 := primrec_list_any' hw2h hr1_body
  -- r2
  have hr2_body : Primrec (fun q : (PermTestData × ℕ × ℕ) × ℕ =>
      let qA := tagPrime q.1.1
      let uv := (indexPairsList q.1.1).getD q.2 ([], [])
      let u := uv.1; let v := uv.2
      let s := wordMul (wordInv u) v; let sinv := wordInv s
      let a := (2 * q.2 + 1) % qA + 2; let b := (2 * q.2 + 2) % qA + 2
      let bX := fun w => siteTagB q.1.1 (logicalLabelAtWord q.1.1 q.1.2.1 w)
      let cX := fun w => siteTagC q.1.1 (logicalLabelAtWord q.1.1 q.1.2.1 w)
      let bY := fun w => siteTagB q.1.1 (logicalLabelAtWord q.1.1 q.1.2.2 w)
      let cY := fun w => siteTagC q.1.1 (logicalLabelAtWord q.1.1 q.1.2.2 w)
      let opp (a b x1 y1 x2 y2 : ℕ) : Bool :=
        (x1 == 0 && y1 == a && x2 == b && y2 == 0) ||
        (x1 == a && y1 == 0 && x2 == 0 && y2 == b)
      (isUnorderedPair 0 a (bX []) (bY []) && !opp a b (bX []) (bY []) (cX s) (cY s)) ||
      (isUnorderedPair 0 b (cX []) (cY []) && !opp b a (cX []) (cY []) (bX sinv) (bY sinv)) ||
      opp a b (bX u) (bY u) (cX v) (cY v)) := by
    have ht : Primrec (fun q : (PermTestData × ℕ × ℕ) × ℕ => q.1.1) := Primrec.fst.comp Primrec.fst
    have hLx : Primrec (fun q : (PermTestData × ℕ × ℕ) × ℕ => q.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hLy : Primrec (fun q : (PermTestData × ℕ × ℕ) × ℕ => q.1.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have hk : Primrec (fun q : (PermTestData × ℕ × ℕ) × ℕ => q.2) := Primrec.snd
    have hq' : Primrec (fun q : (PermTestData × ℕ × ℕ) × ℕ => tagPrime q.1.1) := primrec_tagPrime.comp ht
    have hpairs' : Primrec (fun q : (PermTestData × ℕ × ℕ) × ℕ => indexPairsList q.1.1) :=
      primrec_indexPairsList.comp ht
    have huv := primrec_comp3 primrec_list_getD' hpairs' hk
      (Primrec.const (([] : Word), ([] : Word)))
    have hu := Primrec.fst.comp huv
    have hv := Primrec.snd.comp huv
    have hs := primrec_wordMul.comp (primrec_wordInv.comp hu) hv
    have hsinv := primrec_wordInv.comp hs
    have ha := Primrec.nat_add.comp (Primrec.nat_mod.comp
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hk)) hq') (Primrec.const 2)
    have hb := Primrec.nat_add.comp (Primrec.nat_mod.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hk) (Primrec.const 2)) hq') (Primrec.const 2)
    have hbX0 := mkB _ _ _ ht hLx (Primrec.const [])
    have hbY0 := mkB _ _ _ ht hLy (Primrec.const [])
    have hcX0 := mkC _ _ _ ht hLx (Primrec.const [])
    have hcY0 := mkC _ _ _ ht hLy (Primrec.const [])
    have hcXs := mkC _ _ _ ht hLx hs
    have hcYs := mkC _ _ _ ht hLy hs
    have hbXsi := mkB _ _ _ ht hLx hsinv
    have hbYsi := mkB _ _ _ ht hLy hsinv
    have hbXu := mkB _ _ _ ht hLx hu
    have hbYu := mkB _ _ _ ht hLy hu
    have hcXv := mkC _ _ _ ht hLx hv
    have hcYv := mkC _ _ _ ht hLy hv
    have hpart1 := primrec_bool_and.comp (primrec_uopNat (Primrec.const 0) ha hbX0 hbY0)
      (primrec_bool_not.comp (primrec_oppNat ha hb hbX0 hbY0 hcXs hcYs))
    have hpart2 := primrec_bool_and.comp (primrec_uopNat (Primrec.const 0) hb hcX0 hcY0)
      (primrec_bool_not.comp (primrec_oppNat hb ha hcX0 hcY0 hbXsi hbYsi))
    have hpart3 := primrec_oppNat ha hb hbXu hbYu hcXv hcYv
    exact primrec_bool_or.comp (primrec_bool_or.comp hpart1 hpart2) hpart3
  have hr2 := primrec_list_any' (Primrec.list_range.comp (Primrec.list_length.comp hpairs)) hr2_body
  -- r3, r4B, r4C
  have ht0 : Primrec (fun p : PermTestData × ℕ × ℕ => p.1) := Primrec.fst
  have hLx0 : Primrec (fun p : PermTestData × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
  have hLy0 : Primrec (fun p : PermTestData × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
  have hbX0 := mkB _ _ _ ht0 hLx0 (Primrec.const [])
  have hbY0 := mkB _ _ _ ht0 hLy0 (Primrec.const [])
  have hcX0 := mkC _ _ _ ht0 hLx0 (Primrec.const [])
  have hcY0 := mkC _ _ _ ht0 hLy0 (Primrec.const [])
  have hbBlankL := primrec_uopNat (Primrec.const 0) (Primrec.const 1) hbX0 hbY0
  have hcBlankL := primrec_uopNat (Primrec.const 0) (Primrec.const 1) hcX0 hcY0
  have hbDL := primrec_uopNat (Primrec.const 2) (Primrec.const 1) hbX0 hbY0
  have hcDL := primrec_uopNat (Primrec.const 2) (Primrec.const 1) hcX0 hcY0
  have htw : Primrec (fun q : (PermTestData × ℕ × ℕ) × Word => q.1.1) := ht0.comp Primrec.fst
  have hLxw : Primrec (fun q : (PermTestData × ℕ × ℕ) × Word => q.1.2.1) := hLx0.comp Primrec.fst
  have hLyw : Primrec (fun q : (PermTestData × ℕ × ℕ) × Word => q.1.2.2) := hLy0.comp Primrec.fst
  have hww : Primrec (fun q : (PermTestData × ℕ × ℕ) × Word => q.2) := Primrec.snd
  have hcHasBlankD := primrec_list_any' hw2h
    (primrec_uopNat (Primrec.const 0) (Primrec.const 2) (mkC _ _ _ htw hLxw hww) (mkC _ _ _ htw hLyw hww))
  have hbHasBlankD := primrec_list_any' hw2h
    (primrec_uopNat (Primrec.const 0) (Primrec.const 2) (mkB _ _ _ htw hLxw hww) (mkB _ _ _ htw hLyw hww))
  have hcHasBN := primrec_list_any' hw2h
    (primrec_bne.comp
      (primrec_beq.comp (mkC _ _ _ htw hLxw hww) (Primrec.const 0))
      (primrec_beq.comp (mkC _ _ _ htw hLyw hww) (Primrec.const 0)))
  have hbHasBN := primrec_list_any' hw2h
    (primrec_bne.comp
      (primrec_beq.comp (mkB _ _ _ htw hLxw hww) (Primrec.const 0))
      (primrec_beq.comp (mkB _ _ _ htw hLyw hww) (Primrec.const 0)))
  have hr3 := primrec_bool_or.comp
    (primrec_bool_or.comp
      (primrec_bool_or.comp
        (primrec_bool_and.comp hbBlankL (primrec_bool_not.comp hcHasBlankD))
        (primrec_bool_and.comp hcBlankL (primrec_bool_not.comp hbHasBlankD)))
      (primrec_bool_and.comp hbDL (primrec_bool_not.comp hcHasBN)))
    (primrec_bool_and.comp hcDL (primrec_bool_not.comp hbHasBN))
  have hqk : Primrec (fun q : (PermTestData × ℕ × ℕ) × ℕ => tagPrime q.1.1) := hq.comp Primrec.fst
  have hkk : Primrec (fun q : (PermTestData × ℕ × ℕ) × ℕ => q.2) := Primrec.snd
  have hbX0k : Primrec (fun q : (PermTestData × ℕ × ℕ) × ℕ =>
      siteTagB q.1.1 (logicalLabelAtWord q.1.1 q.1.2.1 [])) := hbX0.comp Primrec.fst
  have hbY0k : Primrec (fun q : (PermTestData × ℕ × ℕ) × ℕ =>
      siteTagB q.1.1 (logicalLabelAtWord q.1.1 q.1.2.2 [])) := hbY0.comp Primrec.fst
  have hcX0k : Primrec (fun q : (PermTestData × ℕ × ℕ) × ℕ =>
      siteTagC q.1.1 (logicalLabelAtWord q.1.1 q.1.2.1 [])) := hcX0.comp Primrec.fst
  have hcY0k : Primrec (fun q : (PermTestData × ℕ × ℕ) × ℕ =>
      siteTagC q.1.1 (logicalLabelAtWord q.1.1 q.1.2.2 [])) := hcY0.comp Primrec.fst
  have hisR2B := primrec_list_any' (Primrec.list_range.comp (Primrec.list_length.comp hpairs))
    (primrec_uopNat (Primrec.const 0)
      (Primrec.nat_add.comp (Primrec.nat_mod.comp
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hkk)) hqk) (Primrec.const 2))
      hbX0k hbY0k)
  have hisR2C := primrec_list_any' (Primrec.list_range.comp (Primrec.list_length.comp hpairs))
    (primrec_uopNat (Primrec.const 0)
      (Primrec.nat_add.comp (Primrec.nat_mod.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hkk) (Primrec.const 2)) hqk) (Primrec.const 2))
      hcX0k hcY0k)
  have hbothB := primrec_bool_and.comp
    ((PrimrecRel.comp Primrec.nat_le (Primrec.const 2) hbX0).decide)
    ((PrimrecRel.comp Primrec.nat_le (Primrec.const 2) hbY0).decide)
  have hbothC := primrec_bool_and.comp
    ((PrimrecRel.comp Primrec.nat_le (Primrec.const 2) hcX0).decide)
    ((PrimrecRel.comp Primrec.nat_le (Primrec.const 2) hcY0).decide)
  have hr4B := primrec_bool_and.comp
    (primrec_bool_and.comp
      (primrec_bool_and.comp
        (primrec_bool_and.comp (primrec_bne.comp hbX0 hbY0) (primrec_bool_not.comp hbothB))
        (primrec_bool_not.comp hisR2B))
      (primrec_bool_not.comp hbBlankL))
    (primrec_bool_not.comp hbDL)
  have hr4C := primrec_bool_and.comp
    (primrec_bool_and.comp
      (primrec_bool_and.comp
        (primrec_bool_and.comp (primrec_bne.comp hcX0 hcY0) (primrec_bool_not.comp hbothC))
        (primrec_bool_not.comp hisR2C))
      (primrec_bool_not.comp hcBlankL))
    (primrec_bool_not.comp hcDL)
  have hres := primrec_bool_or.comp (primrec_bool_or.comp (primrec_bool_or.comp
    (primrec_bool_or.comp hr1 hr2) hr3) hr4B) hr4C
  exact hres.of_eq fun _ => rfl

theorem primrec_matPassBool (p : ℕ) :
    Primrec (fun q : MatData × ℕ × ℕ => matPassBool p q.1 q.2.1 q.2.2) := by
  unfold matPassBool
  have hrow := primrec_comp3 primrec_list_getD'
    (show Primrec (fun q : MatData × ℕ × ℕ => q.1) from Primrec.fst)
    (show Primrec (fun q : MatData × ℕ × ℕ => q.2.1) from Primrec.fst.comp Primrec.snd)
    (Primrec.const ([] : List ℕ))
  have hent := primrec_comp3 primrec_list_getD' hrow
    (show Primrec (fun q : MatData × ℕ × ℕ => q.2.2) from Primrec.snd.comp Primrec.snd)
    (Primrec.const 0)
  exact primrec_bne.comp (Primrec.nat_mod.comp hent (Primrec.const p)) (Primrec.const 0)

theorem primrec_ratPassBool :
    Primrec (fun q : List (List (ℤ × ℕ)) × ℕ × ℕ => ratPassBool q.1 q.2.1 q.2.2) := by
  unfold ratPassBool
  have hrow := primrec_comp3 primrec_list_getD'
    (show Primrec (fun q : List (List (ℤ × ℕ)) × ℕ × ℕ => q.1) from Primrec.fst)
    (show Primrec (fun q : List (List (ℤ × ℕ)) × ℕ × ℕ => q.2.1) from Primrec.fst.comp Primrec.snd)
    (Primrec.const ([] : List (ℤ × ℕ)))
  have hent := primrec_comp3 primrec_list_getD' hrow
    (show Primrec (fun q : List (List (ℤ × ℕ)) × ℕ × ℕ => q.2.2) from Primrec.snd.comp Primrec.snd)
    (Primrec.const ((0 : ℤ), (1 : ℕ)))
  have hres := primrec_bool_and.comp
    (primrec_bool_not.comp ((Primrec.eq.comp (Primrec.fst.comp hent) (Primrec.const (0 : ℤ))).decide))
    (primrec_bool_not.comp ((Primrec.eq.comp (Primrec.snd.comp hent) (Primrec.const 0)).decide))
  exact hres.of_eq fun _ => by simp [decide_not]

theorem primrec_eqCentralTagCode :
    Primrec (fun p : PermTestData × ℕ × ℕ × ℕ => eqCentralTagCode p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold eqCentralTagCode
  have ht : Primrec (fun p : PermTestData × ℕ × ℕ × ℕ => p.1) := Primrec.fst
  have hR : Primrec (fun p : PermTestData × ℕ × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
  have hu : Primrec (fun p : PermTestData × ℕ × ℕ × ℕ => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hv : Primrec (fun p : PermTestData × ℕ × ℕ × ℕ => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hlu := primrec_comp3 primrec_logicalLabelAtWord ht (primrec_comp3 primrec_unpackLcode ht hR hu) (Primrec.const [])
  have hlv := primrec_comp3 primrec_logicalLabelAtWord ht (primrec_comp3 primrec_unpackLcode ht hR hv) (Primrec.const [])
  exact primrec_bool_and.comp
    (primrec_beq.comp (primrec_siteTagB.comp ht hlu) (primrec_siteTagB.comp ht hlv))
    (primrec_beq.comp (primrec_siteTagC.comp ht hlu) (primrec_siteTagC.comp ht hlv))

theorem primrec_portsPassCode (k : ℕ) :
    Primrec (fun p : (PermTestData × SwitchData) × ℕ × ℕ => portsPassCode p.1.1 p.1.2 k p.2.1 p.2.2) := by
  have ht : Primrec (fun q : ((PermTestData × SwitchData) × ℕ × ℕ) × ℕ => q.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hsw : Primrec (fun q : ((PermTestData × SwitchData) × ℕ × ℕ) × ℕ => q.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hR := primrec_sw_R.comp hsw
  have hu : Primrec (fun q : ((PermTestData × SwitchData) × ℕ × ℕ) × ℕ => q.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hv : Primrec (fun q : ((PermTestData × SwitchData) × ℕ × ℕ) × ℕ => q.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hg : Primrec (fun q : ((PermTestData × SwitchData) × ℕ × ℕ) × ℕ => q.2) := Primrec.snd
  have hlu := primrec_comp3 primrec_unpackLcode ht hR hu
  have hlv := primrec_comp3 primrec_unpackLcode ht hR hv
  have hoaU := primrec_comp3 primrec_unpackOutA ht hR hu
  have hoaV := primrec_comp3 primrec_unpackOutA ht hR hv
  have hiaU := primrec_comp3 primrec_unpackIncA ht hR hu
  have hiaV := primrec_comp3 primrec_unpackIncA ht hR hv
  have horU := primrec_comp3 primrec_unpackOutR ht hR hu
  have horV := primrec_comp3 primrec_unpackOutR ht hR hv
  have hirU := primrec_comp3 primrec_unpackIncR ht hR hu
  have hirV := primrec_comp3 primrec_unpackIncR ht hR hv
  have hpp := primrec_wgPrefixProd.comp ht hg
  have hwg := primrec_wgComp.comp ht hg
  have hRg := primrec_pow'.comp hR hg
  have haOu := Primrec.nat_mod.comp (Primrec.nat_div.comp hoaU hpp) hwg
  have haOv := Primrec.nat_mod.comp (Primrec.nat_div.comp hoaV hpp) hwg
  have haIu := Primrec.nat_mod.comp (Primrec.nat_div.comp hiaU hpp) hwg
  have haIv := Primrec.nat_mod.comp (Primrec.nat_div.comp hiaV hpp) hwg
  have hrOu := Primrec.nat_mod.comp (Primrec.nat_div.comp horU hRg) hR
  have hrOv := Primrec.nat_mod.comp (Primrec.nat_div.comp horV hRg) hR
  have hrIu := Primrec.nat_mod.comp (Primrec.nat_div.comp hirU hRg) hR
  have hrIv := Primrec.nat_mod.comp (Primrec.nat_div.comp hirV hRg) hR
  have hixO := Primrec.nat_add.comp (Primrec.nat_mul.comp
    (primrec_comp4 primrec_portZCode ht hg (primrec_comp3 primrec_outRecordCode ht hlu hg) haOu) hR) hrOu
  have hiyO := Primrec.nat_add.comp (Primrec.nat_mul.comp
    (primrec_comp4 primrec_portZCode ht hg (primrec_comp3 primrec_outRecordCode ht hlv hg) haOv) hR) hrOv
  have hixI := Primrec.nat_add.comp (Primrec.nat_mul.comp
    (primrec_comp4 primrec_portZCode ht hg (primrec_comp3 primrec_incRecordCode ht hlu hg) haIu) hR) hrIu
  have hiyI := Primrec.nat_add.comp (Primrec.nat_mul.comp
    (primrec_comp4 primrec_portZCode ht hg (primrec_comp3 primrec_incRecordCode ht hlv hg) haIv) hR) hrIv
  have hrange : Primrec (fun p : (PermTestData × SwitchData) × ℕ × ℕ => List.range p.1.1.nGen) :=
    Primrec.list_range.comp (primrec_permTest_nGen.comp (Primrec.fst.comp Primrec.fst))
  match k with
  | 0 =>
    have hb := primrec_bool_and.comp
      (primrec_comp3 (primrec_matPassBool 41) (primrec_sw_out41.comp hsw) hixO hiyO)
      (primrec_comp3 (primrec_matPassBool 41) (primrec_sw_inc41.comp hsw) hixI hiyI)
    exact (primrec_list_all' hrange hb).of_eq fun _ => rfl
  | 1 =>
    have hb := primrec_bool_and.comp
      (primrec_comp3 (primrec_matPassBool 53) (primrec_sw_out53.comp hsw) hixO hiyO)
      (primrec_comp3 (primrec_matPassBool 53) (primrec_sw_inc53.comp hsw) hixI hiyI)
    exact (primrec_list_all' hrange hb).of_eq fun _ => rfl
  | 2 =>
    have hb := primrec_bool_and.comp
      (primrec_comp3 (primrec_matPassBool 71) (primrec_sw_out71.comp hsw) hixO hiyO)
      (primrec_comp3 (primrec_matPassBool 71) (primrec_sw_inc71.comp hsw) hixI hiyI)
    exact (primrec_list_all' hrange hb).of_eq fun _ => rfl
  | 3 =>
    have hb := primrec_bool_and.comp
      (primrec_comp3 (primrec_matPassBool 83) (primrec_sw_out83.comp hsw) hixO hiyO)
      (primrec_comp3 (primrec_matPassBool 83) (primrec_sw_inc83.comp hsw) hixI hiyI)
    exact (primrec_list_all' hrange hb).of_eq fun _ => rfl
  | _ + 4 =>
    have hb := primrec_bool_and.comp
      (primrec_comp3 primrec_ratPassBool (primrec_sw_outQ.comp hsw) hixO hiyO)
      (primrec_comp3 primrec_ratPassBool (primrec_sw_incQ.comp hsw) hixI hiyI)
    exact (primrec_list_all' hrange hb).of_eq fun _ => rfl

theorem primrec_anyTestCode :
    Primrec (fun p : (PermTestData × SwitchData) × ℕ × ℕ => anyTestCode p.1.1 p.1.2 p.2.1 p.2.2) := by
  have ht0 : Primrec (fun p : (PermTestData × SwitchData) × ℕ × ℕ => p.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hR0 : Primrec (fun p : (PermTestData × SwitchData) × ℕ × ℕ => p.1.2.R) :=
    primrec_sw_R.comp (Primrec.snd.comp Primrec.fst)
  have hu0 : Primrec (fun p : (PermTestData × SwitchData) × ℕ × ℕ => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hv0 : Primrec (fun p : (PermTestData × SwitchData) × ℕ × ℕ => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hlu0 := primrec_comp3 primrec_unpackLcode ht0 hR0 hu0
  have hlv0 := primrec_comp3 primrec_unpackLcode ht0 hR0 hv0
  have hoaU0 := primrec_comp3 primrec_unpackOutA ht0 hR0 hu0
  have hoaV0 := primrec_comp3 primrec_unpackOutA ht0 hR0 hv0
  have heqCT := primrec_comp4 primrec_eqCentralTagCode ht0 hR0 hu0 hv0
  have heqOA := primrec_beq.comp hoaU0 hoaV0
  have hrange := Primrec.list_range.comp (primrec_permTest_nGen.comp ht0)
  have ht : Primrec (fun q : ((PermTestData × SwitchData) × ℕ × ℕ) × ℕ => q.1.1.1) := ht0.comp Primrec.fst
  have hR : Primrec (fun q : ((PermTestData × SwitchData) × ℕ × ℕ) × ℕ => q.1.1.2.R) := hR0.comp Primrec.fst
  have hu : Primrec (fun q : ((PermTestData × SwitchData) × ℕ × ℕ) × ℕ => q.1.2.1) := hu0.comp Primrec.fst
  have hv : Primrec (fun q : ((PermTestData × SwitchData) × ℕ × ℕ) × ℕ => q.1.2.2) := hv0.comp Primrec.fst
  have hg : Primrec (fun q : ((PermTestData × SwitchData) × ℕ × ℕ) × ℕ => q.2) := Primrec.snd
  have hlu := primrec_comp3 primrec_unpackLcode ht hR hu
  have hlv := primrec_comp3 primrec_unpackLcode ht hR hv
  have hoaU := primrec_comp3 primrec_unpackOutA ht hR hu
  have hoaV := primrec_comp3 primrec_unpackOutA ht hR hv
  have hiaU := primrec_comp3 primrec_unpackIncA ht hR hu
  have hiaV := primrec_comp3 primrec_unpackIncA ht hR hv
  have hpp := primrec_wgPrefixProd.comp ht hg
  have hwg := primrec_wgComp.comp ht hg
  have haOu := Primrec.nat_mod.comp (Primrec.nat_div.comp hoaU hpp) hwg
  have haOv := Primrec.nat_mod.comp (Primrec.nat_div.comp hoaV hpp) hwg
  have haIu := Primrec.nat_mod.comp (Primrec.nat_div.comp hiaU hpp) hwg
  have haIv := Primrec.nat_mod.comp (Primrec.nat_div.comp hiaV hpp) hwg
  have hoOu := primrec_comp3 primrec_outRecordCode ht hlu hg
  have hoOv := primrec_comp3 primrec_outRecordCode ht hlv hg
  have hoIu := primrec_comp3 primrec_incRecordCode ht hlu hg
  have hoIv := primrec_comp3 primrec_incRecordCode ht hlv hg
  have hpO := primrec_nthPrime.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp hg (primrec_portRecordCard.comp ht)) hoOu)
  have hpI := primrec_nthPrime.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp hg (primrec_portRecordCard.comp ht)) hoIu)
  have ht3o := primrec_list_all' hrange
    (primrec_bool_or.comp (primrec_bool_not.comp (primrec_beq.comp hoOu hoOv))
      (primrec_beq.comp (Primrec.nat_mod.comp haOu hpO) (Primrec.nat_mod.comp haOv hpO)))
  have ht3i := primrec_list_all' hrange
    (primrec_bool_or.comp (primrec_bool_not.comp (primrec_beq.comp hoIu hoIv))
      (primrec_beq.comp (Primrec.nat_div.comp haIu hpI) (Primrec.nat_div.comp haIv hpI)))
  have ht4o := primrec_list_all' hrange
    (primrec_bool_or.comp (primrec_bool_not.comp (primrec_beq.comp hoOu hoOv))
      (primrec_beq.comp (Primrec.nat_div.comp haOu hpO) (Primrec.nat_div.comp haOv hpO)))
  have ht4i := primrec_list_all' hrange
    (primrec_bool_or.comp (primrec_bool_not.comp (primrec_beq.comp hoIu hoIv))
      (primrec_beq.comp (Primrec.nat_mod.comp haIu hpI) (Primrec.nat_mod.comp haIv hpI)))
  have ht1 := primrec_bool_and.comp (primrec_bool_and.comp (primrec_portsPassCode 0) heqCT) heqOA
  have ht2 := primrec_bool_and.comp (primrec_bool_and.comp (primrec_portsPassCode 3) heqCT) heqOA
  have ht3 := primrec_bool_and.comp (primrec_bool_and.comp
    (primrec_bool_and.comp (primrec_portsPassCode 1) heqCT) ht3o) ht3i
  have ht4 := primrec_bool_and.comp (primrec_bool_and.comp
    (primrec_bool_and.comp (primrec_portsPassCode 2) heqCT) ht4o) ht4i
  have ht5 := primrec_bool_and.comp (primrec_bool_and.comp (primrec_portsPassCode 4) heqOA)
    (primrec_bool_not.comp (primrec_comp3 primrec_hasDetectionCode ht0 hlu0 hlv0))
  have hres := primrec_bool_or.comp (primrec_bool_or.comp (primrec_bool_or.comp
    (primrec_bool_or.comp ht1 ht2) ht3) ht4) ht5
  exact hres.of_eq fun _ => rfl

theorem primrec_fitEntryCode (p : ℕ) (fOut fInc : SwitchData → MatData)
    (hfOut : Primrec fOut) (hfInc : Primrec fInc) :
    Primrec (fun q : (PermTestData × SwitchData) × ℕ × ℕ =>
      fitEntryCode p (fOut q.1.2) (fInc q.1.2) q.1.1 q.1.2 q.2.1 q.2.2) := by
  have ht0 : Primrec (fun q : (PermTestData × SwitchData) × ℕ × ℕ => q.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hR0 : Primrec (fun q : (PermTestData × SwitchData) × ℕ × ℕ => q.1.2.R) :=
    primrec_sw_R.comp (Primrec.snd.comp Primrec.fst)
  have hu0 : Primrec (fun q : (PermTestData × SwitchData) × ℕ × ℕ => q.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hv0 : Primrec (fun q : (PermTestData × SwitchData) × ℕ × ℕ => q.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hcond := primrec_bool_and.comp
    (primrec_comp4 primrec_eqCentralTagCode ht0 hR0 hu0 hv0)
    (primrec_beq.comp
      (primrec_comp3 primrec_unpackOutA ht0 hR0 hu0)
      (primrec_comp3 primrec_unpackOutA ht0 hR0 hv0))
  have ht : Primrec (fun q : ((PermTestData × SwitchData) × ℕ × ℕ) × ℕ × ℕ => q.1.1.1) := ht0.comp Primrec.fst
  have hsw : Primrec (fun q : ((PermTestData × SwitchData) × ℕ × ℕ) × ℕ × ℕ => q.1.1.2) :=
    (Primrec.snd.comp Primrec.fst).comp Primrec.fst
  have hR := primrec_sw_R.comp hsw
  have hu : Primrec (fun q : ((PermTestData × SwitchData) × ℕ × ℕ) × ℕ × ℕ => q.1.2.1) := hu0.comp Primrec.fst
  have hv : Primrec (fun q : ((PermTestData × SwitchData) × ℕ × ℕ) × ℕ × ℕ => q.1.2.2) := hv0.comp Primrec.fst
  have hacc : Primrec (fun q : ((PermTestData × SwitchData) × ℕ × ℕ) × ℕ × ℕ => q.2.1) := Primrec.fst.comp Primrec.snd
  have hg : Primrec (fun q : ((PermTestData × SwitchData) × ℕ × ℕ) × ℕ × ℕ => q.2.2) := Primrec.snd.comp Primrec.snd
  have hlu := primrec_comp3 primrec_unpackLcode ht hR hu
  have hlv := primrec_comp3 primrec_unpackLcode ht hR hv
  have hoaU := primrec_comp3 primrec_unpackOutA ht hR hu
  have hoaV := primrec_comp3 primrec_unpackOutA ht hR hv
  have hiaU := primrec_comp3 primrec_unpackIncA ht hR hu
  have hiaV := primrec_comp3 primrec_unpackIncA ht hR hv
  have horU := primrec_comp3 primrec_unpackOutR ht hR hu
  have horV := primrec_comp3 primrec_unpackOutR ht hR hv
  have hirU := primrec_comp3 primrec_unpackIncR ht hR hu
  have hirV := primrec_comp3 primrec_unpackIncR ht hR hv
  have hpp := primrec_wgPrefixProd.comp ht hg
  have hwg := primrec_wgComp.comp ht hg
  have hRg := primrec_pow'.comp hR hg
  have haOu := Primrec.nat_mod.comp (Primrec.nat_div.comp hoaU hpp) hwg
  have haOv := Primrec.nat_mod.comp (Primrec.nat_div.comp hoaV hpp) hwg
  have haIu := Primrec.nat_mod.comp (Primrec.nat_div.comp hiaU hpp) hwg
  have haIv := Primrec.nat_mod.comp (Primrec.nat_div.comp hiaV hpp) hwg
  have hrOu := Primrec.nat_mod.comp (Primrec.nat_div.comp horU hRg) hR
  have hrOv := Primrec.nat_mod.comp (Primrec.nat_div.comp horV hRg) hR
  have hrIu := Primrec.nat_mod.comp (Primrec.nat_div.comp hirU hRg) hR
  have hrIv := Primrec.nat_mod.comp (Primrec.nat_div.comp hirV hRg) hR
  have hixO := Primrec.nat_add.comp (Primrec.nat_mul.comp
    (primrec_comp4 primrec_portZCode ht hg (primrec_comp3 primrec_outRecordCode ht hlu hg) haOu) hR) hrOu
  have hiyO := Primrec.nat_add.comp (Primrec.nat_mul.comp
    (primrec_comp4 primrec_portZCode ht hg (primrec_comp3 primrec_outRecordCode ht hlv hg) haOv) hR) hrOv
  have hixI := Primrec.nat_add.comp (Primrec.nat_mul.comp
    (primrec_comp4 primrec_portZCode ht hg (primrec_comp3 primrec_incRecordCode ht hlu hg) haIu) hR) hrIu
  have hiyI := Primrec.nat_add.comp (Primrec.nat_mul.comp
    (primrec_comp4 primrec_portZCode ht hg (primrec_comp3 primrec_incRecordCode ht hlv hg) haIv) hR) hrIv
  have hrowO := primrec_comp3 primrec_list_getD' (hfOut.comp hsw) hixO (Primrec.const ([] : List ℕ))
  have heO := primrec_comp3 primrec_list_getD' hrowO hiyO (Primrec.const 0)
  have hrowI := primrec_comp3 primrec_list_getD' (hfInc.comp hsw) hixI (Primrec.const ([] : List ℕ))
  have heI := primrec_comp3 primrec_list_getD' hrowI hiyI (Primrec.const 0)
  have hstep_raw := Primrec.nat_mod.comp
    (Primrec.nat_mul.comp hacc
      (Primrec.nat_mod.comp (Primrec.nat_mul.comp heO heI) (Primrec.const p)))
    (Primrec.const p)
  have hprod := primrec_list_foldl'
    (Primrec.list_range.comp (primrec_permTest_nGen.comp ht0)) (Primrec.const 1) hstep_raw
  have hres := Primrec.ite (Primrec.eq.comp hcond (Primrec.const true)) hprod (Primrec.const 0)
  exact hres.of_eq fun _ => rfl

theorem primrec_buildFromSwitch : Primrec₂ buildFromSwitch := by
  have hnV : Primrec (fun p : PermTestData × SwitchData => fullLetterCard p.1 p.2.R) :=
    primrec_fullLetterCard.comp Primrec.fst (primrec_sw_R.comp Primrec.snd)
  have hrange := Primrec.list_range.comp hnV
  have hfm_raw := Primrec.ite
    (Primrec.eq.comp
      (primrec_bool_and.comp
        (primrec_bne.comp
          (show Primrec (fun q : ((PermTestData × SwitchData) × ℕ) × ℕ => q.1.2) from Primrec.snd.comp Primrec.fst)
          Primrec.snd)
        (primrec_anyTestCode.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
          (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))))
      (Primrec.const true))
    (Primrec.option_some.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
    (Primrec.const none)
  have hedges_row := primrec_list_filterMap' (hrange.comp Primrec.fst) hfm_raw
  have hedges := primrec_list_flatMap' hrange hedges_row
  have hG := primrec_graphData_mk.comp hnV hedges
  have htc : Primrec (fun p : PermTestData × SwitchData => tagPrime p.1 + 2) :=
    Primrec.nat_add.comp (primrec_tagPrime.comp Primrec.fst) (Primrec.const 2)
  have hQ := Primrec.nat_mul.comp (Primrec.nat_mul.comp htc htc)
    (Primrec.nat_mul.comp
      (primrec_pow'.comp (primrec_sw_R.comp Primrec.snd) (primrec_permTest_nGen.comp Primrec.fst))
      (primrec_prodWg.comp Primrec.fst))
  have hM41_f := (primrec_fitEntryCode 41 _ _ primrec_sw_out41 primrec_sw_inc41).comp
    (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
  have hM41_row := primrec_list_map' (hrange.comp Primrec.fst) hM41_f
  have hM41 := primrec_list_map' hrange hM41_row
  have hM83_f := (primrec_fitEntryCode 83 _ _ primrec_sw_out83 primrec_sw_inc83).comp
    (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
  have hM83_row := primrec_list_map' (hrange.comp Primrec.fst) hM83_f
  have hM83 := primrec_list_map' hrange hM83_row
  have hmain := Primrec.pair hG (Primrec.pair hQ (Primrec.pair hM41 hM83))
  have hcond : PrimrecPred (fun p : PermTestData × SwitchData => (logicalCodes p.1).length = 0) :=
    Primrec.eq.comp (Primrec.list_length.comp (primrec_logicalCodes.comp Primrec.fst)) (Primrec.const 0)
  have hite := Primrec.ite hcond
    (Primrec.const (({ nV := 1, edges := [] } : GraphData), (5 : ℕ), ([[1]] : MatData), ([[1]] : MatData)))
    hmain
  exact Primrec.of_eq hite fun ⟨t, sw⟩ => by
    change _ = buildFromSwitch t sw
    unfold buildFromSwitch
    by_cases h0 : (logicalCodes t).length = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
    · have hb : ((logicalCodes t).length == 0) = false := beq_eq_false_iff_ne.mpr h0
      simp only [h0, hb, Bool.false_eq_true, ↓reduceIte]

/-- `permTestToGraphData swFn` is `Computable` whenever `swFn : ℕ → SwitchData` is `Computable`. -/
theorem computable_permTestToGraphData (swFn : ℕ → SwitchData) (hswComp : Computable swFn) :
    Computable (permTestToGraphData swFn) := by
  unfold permTestToGraphData
  have harg : Computable (fun t : PermTestData => max 1 (cardPortZ t)) :=
    (primrec_nat_max.comp (Primrec.const 1) primrec_cardPortZ).to_comp
  exact Computable₂.comp (Primrec₂.to_comp primrec_buildFromSwitch)
    Computable.id (Computable.comp hswComp harg)

end
end ShannonAttain.Prop4
