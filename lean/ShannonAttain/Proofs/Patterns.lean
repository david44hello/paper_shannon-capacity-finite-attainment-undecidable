-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Proofs.Maximum
public import Mathlib.Data.Nat.Choose.Sum

namespace ShannonAttain
public section

variable {V W U T : Type*} {X : SimpleGraph V} {Y : SimpleGraph W}
variable {n : ℕ}

/-- For a fixed pattern, pair each left position with a different right
position. At the remaining positions use the one-letter code on the right. -/
theorem paired_pattern (s : Finset (Fin n)) (hs : s.card ≤ n - s.card)
    (f : U → T → V × W) (g : T → W)
    (pair : ∀ u t u' t', Confusable X (f u t).1 (f u' t').1 →
      Confusable Y (f u t).2 (f u' t').2 → u = u' ∧ t = t')
    (single : ∀ t t', Confusable Y (g t) (g t') → t = t') :
    ∃ F : ((↥s → U) × (↥(sᶜ) → T)) → Fin n → V ⊕ W, Separates (sumGraph X Y) F ∧
      ∀ x i, (F x i).isLeft = true ↔ i ∈ s := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa [Finset.card_compl] using hs : Fintype.card (↥s) ≤ Fintype.card (↥(sᶜ)))
  let M := (↥s → U) × (↥(sᶜ) → T)
  let L (x : M) (i : ↥s) := (f (x.1 i) (x.2 (e i))).1
  let R (x : M) := Function.extend e (fun i ↦ (f (x.1 i) (x.2 (e i))).2) (fun j ↦ g (x.2 j))
  let F (x : M) (i : Fin n) : V ⊕ W :=
    if hi : i ∈ s then .inl (L x ⟨i,hi⟩) else .inr (R x ⟨i,Finset.mem_compl.mpr hi⟩)
  refine ⟨F, ?_, ?_⟩
  · intro x y h
    have hL (i : ↥s) : Confusable X (L x i) (L y i) := by
      simpa [F, i.property, Confusable, sumGraph] using h i.val
    have hR (j : ↥(sᶜ)) : Confusable Y (R x j) (R y j) := by
      simpa [F, Finset.mem_compl.mp j.property, Confusable, sumGraph] using h j.val
    have hp (i : ↥s) : x.1 i = y.1 i ∧ x.2 (e i) = y.2 (e i) := by
      apply pair _ _ _ _ (hL i)
      simpa only [R, e.injective.extend_apply] using hR (e i)
    refine Prod.ext (funext fun i ↦ (hp i).1) (funext fun j ↦ ?_)
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      exact (hp i).2
    · apply single
      simpa only [R, Function.extend_apply' _ _ _ hj] using hR j
  · intro x i
    by_cases hi : i ∈ s <;> simp [F, hi]

/-- Combine all good patterns. Two different patterns are already separated
by the graph sum, independently of the words chosen inside them. -/
theorem pattern_sum [Fintype V] [Fintype W] [Fintype U] [Fintype T]
    (f : U → T → V × W) (g : T → W)
    (pair : ∀ u t u' t', Confusable X (f u t).1 (f u' t').1 →
      Confusable Y (f u t).2 (f u' t').2 → u = u' ∧ t = t')
    (single : ∀ t t', Confusable Y (g t) (g t') → t = t') (n : ℕ) :
    (∑ j ∈ Finset.range (n+1) with j ≤ n-j,
      n.choose j * Fintype.card U ^ j * Fintype.card T ^ (n-j)) ≤ alpha (sumGraph X Y) n := by
  classical
  let S := (Finset.univ : Finset (Fin n)).powerset.filter (fun s ↦ s.card ≤ n - s.card)
  let D := fun s : ↥S ↦ (↥s.val → U) × (↥(s.valᶜ) → T)
  choose F hF htag using fun s : ↥S ↦
    paired_pattern s.val (Finset.mem_filter.mp s.property).2 f g pair single
  let H : (Σ s : ↥S, D s) → Fin n → V ⊕ W := fun x ↦ F x.1 x.2
  have hH : Separates (sumGraph X Y) H := by
    rintro ⟨s, x⟩ ⟨t, y⟩ he
    have same (i : Fin n) : i ∈ s.val ↔ i ∈ t.val := by
      rw [← htag s x i, ← htag t y i]
      have hi : Confusable (sumGraph X Y) (F s x i) (F t y i) := he i
      generalize F s x i = a, F t y i = b at hi ⊢
      cases a <;> cases b <;> simp_all only [Confusable, sumGraph, Sum.isLeft, reduceCtorEq,
        or_self]
    have st : s = t := Subtype.ext (Finset.ext same)
    subst t
    exact congrArg (Sigma.mk s) (hF s x y he)
  let w := fun j ↦ Fintype.card U ^ j * Fintype.card T ^ (n-j)
  have count : Fintype.card (Σ s : ↥S, D s) = ∑ s ∈ S, w s.card := by
    rw [Fintype.card_sigma, ← Finset.sum_attach S (fun s ↦ w s.card)]
    exact Finset.sum_congr rfl (fun s _ ↦ by simp [D,w])
  refine le_trans (le_of_eq ?_) hH.le_alpha
  rw [count]
  unfold S
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_powerset_apply_card
    (fun j ↦ if j ≤ n-j then w j else 0), Finset.card_univ, Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro j _
  simp [w, mul_ite, mul_assoc]

end
end ShannonAttain
