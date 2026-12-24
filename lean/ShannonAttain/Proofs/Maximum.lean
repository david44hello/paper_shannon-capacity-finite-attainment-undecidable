-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Proofs.Codes

namespace ShannonAttain
public section
variable {V W I K : Type*} [Fintype V] [Fintype W] [Field K] {n : ℕ}
variable {X : SimpleGraph V} {Y : SimpleGraph W}

theorem alpha_witness (X : SimpleGraph V) (n : ℕ) :
    ∃ S : Finset (Fin n → V), IsCode X n S ∧ S.card = alpha X n := by
  classical
  let t := (Finset.univ : Finset (Finset (Fin n → V))).filter
    (fun S : Finset (Fin n → V) ↦ IsCode X n S)
  have ht : t.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simp [IsCode]⟩⟩
  obtain ⟨S, hS, he⟩ := Finset.exists_mem_eq_sup t ht Finset.card
  exact ⟨S, (Finset.mem_filter.mp hS).2, he.symm⟩

theorem Separates.le_alpha [Fintype I] {f : I → Fin n → V} (h : Separates X f) :
    Fintype.card I ≤ alpha X n := by
  classical
  obtain ⟨S, hS, he⟩ := h.image_code
  rw [← he]
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)

theorem alpha_le_fit (X : SimpleGraph V) (n : ℕ) {A : Matrix V V K} (h : IsFitting X A) :
    alpha X n ≤ A.rank ^ n := by
  obtain ⟨S, hS, he⟩ := alpha_witness X n
  simpa only [Fintype.card_coe, he, Fintype.card_fin] using (Separates.of_code hS).rank_le h

theorem FitRankLE.bound {r : ℕ} (h : FitRankLE K X r) (n : ℕ) : alpha X n ≤ r ^ n := by
  obtain ⟨A, hA, ha⟩ := h
  exact (alpha_le_fit X n hA).trans (Nat.pow_le_pow_left ha n)

theorem copies_upper {m : ℕ} (X : SimpleGraph V) (n : ℕ) :
    alpha (copies m X) n ≤ m ^ n * alpha X n := by
  classical
  obtain ⟨S, hS, he⟩ := alpha_witness (copies m X) n
  let p : ↥S → Fin n → Fin m := fun x i ↦ (x.val i).1
  let s := fun u ↦ Finset.univ.filter (fun x : ↥S ↦ p x = u)
  have hf (u : Fin n → Fin m) : (s u).card ≤ alpha X n := by
    let g : ↥(s u) → Fin n → V := fun x i ↦ (x.val.val i).2
    have hg : Separates X g := by
      intro x y hc
      apply Subtype.ext
      apply Separates.of_code hS
      have ex : p x.val = u := (Finset.mem_filter.mp x.property).2
      have ey : p y.val = u := (Finset.mem_filter.mp y.property).2
      intro i
      have hi := congrFun (ex.trans ey.symm) i
      rcases hc i with eq | adj
      · exact Or.inl (Prod.ext hi eq)
      · exact Or.inr ⟨hi,adj⟩
    simpa using hg.le_alpha
  calc
    alpha (copies m X) n = Fintype.card (↥S) := by simp [he]
    _ = ∑ u, (s u).card := by
      simpa [s] using Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (↥S))) (t := Finset.univ) (f := p)
        (fun x _ ↦ Finset.mem_univ _)
    _ ≤ ∑ _u : Fin n → Fin m, alpha X n := Finset.sum_le_sum (fun u _ ↦ hf u)
    _ = _ := by simp

/-- Disjoint copies give independent choices of copy indices at each position. -/
theorem copies_lower {m : ℕ} (X : SimpleGraph V) (n : ℕ) :
    m ^ n * alpha X n ≤ alpha (copies m X) n := by
  classical
  obtain ⟨S, hS, he⟩ := alpha_witness X n
  let f : (Fin n → Fin m) × ↥S → Fin n → Fin m × V := fun x i ↦ (x.1 i, x.2.val i)
  have hh : Separates (copies m X) f := by
    intro x y h
    have hi (i : Fin n) : x.1 i = y.1 i ∧ Confusable X (x.2.val i) (y.2.val i) := by
      rcases h i with e | a
      · exact ⟨congrArg Prod.fst e, Or.inl (congrArg Prod.snd e)⟩
      · exact ⟨a.1, Or.inr a.2⟩
    exact Prod.ext (funext fun i ↦ (hi i).1) (Separates.of_code hS _ _ (fun i ↦ (hi i).2))
  simpa [he,Fintype.card_fun] using hh.le_alpha

end
end ShannonAttain
