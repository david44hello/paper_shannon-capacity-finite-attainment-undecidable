-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Proofs.Maximum

namespace ShannonAttain
public section
variable {V W I K : Type*} [Fintype V] [Fintype W] [Fintype I] [Field K]

theorem fit_of_factors (X : SimpleGraph V) (r : ℕ) (L R : V → I → K)
    (hc : Fintype.card I ≤ r)
    (hd : ∀ x, ∑ t, L x t * R x t = 1)
    (hz : ∀ x y, ¬ Confusable X x y → ∑ t, L x t * R y t = 0) :
    FitRankLE K X r := by
  let A : Matrix V I K := Matrix.of L
  let B : Matrix I V K := Matrix.of (fun i y ↦ R y i)
  exact ⟨A * B, ⟨hd, hz⟩, (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans hc)⟩

theorem sec6_sum_fitRank_proved {F : Type*} [Field F] {V W : Type*} [Fintype V] [Fintype W]
    (X : SimpleGraph V) (Y : SimpleGraph W) (u v : ℕ) (hX : FitRankLE F X u)
    (hY : FitRankLE F Y v) : FitRankLE F (sumGraph X Y) (u + v) := by
  obtain ⟨A, hA, ha⟩ := hX
  obtain ⟨B, hB, hb⟩ := hY
  obtain ⟨L, R, hLR, _⟩ := supported_factor A (Finset.univ : Finset (Fin u)) (by simpa)
  obtain ⟨P, Q, hPQ, _⟩ := supported_factor B (Finset.univ : Finset (Fin v)) (by simpa)
  let l : V ⊕ W → Fin u ⊕ Fin v → F :=
    Sum.elim (fun x ↦ Sum.elim (L x) 0) (fun y ↦ Sum.elim 0 (P y))
  let r : V ⊕ W → Fin u ⊕ Fin v → F :=
    Sum.elim (fun x ↦ Sum.elim (R x) 0) (fun y ↦ Sum.elim 0 (Q y))
  apply fit_of_factors _ _ l r (by simp)
  · rintro (x|x) <;> simp [l,r,Fintype.sum_sum_type,hLR,hPQ,hA.1,hB.1]
  · rintro (x|x) (y|y) he <;> simp [l,r,Fintype.sum_sum_type,hLR,hPQ]
    · exact hA.2 _ _ (by simpa [Confusable, sumGraph] using he)
    · exact hB.2 _ _ (by simpa [Confusable, sumGraph] using he)

theorem sec6_join_fitRank_proved {F : Type*} [Field F] {V W : Type*} [Fintype V] [Fintype W]
    (X : SimpleGraph V) (Y : SimpleGraph W) (u v : ℕ) (hX : FitRankLE F X u)
    (hY : FitRankLE F Y v) : FitRankLE F (joinGraph X Y) (max u v) := by
  obtain ⟨A, hA, ha⟩ := hX
  obtain ⟨B, hB, hb⟩ := hY
  let t : Finset (Fin (max u v)) := Finset.univ
  obtain ⟨L, R, hLR, _⟩ := supported_factor A t (by simpa [t] using ha.trans (le_max_left u v))
  obtain ⟨P, Q, hPQ, _⟩ := supported_factor B t (by simpa [t] using hb.trans (le_max_right u v))
  apply fit_of_factors _ _ (Sum.elim L P) (Sum.elim R Q) (by simp)
  · rintro (x|x)
    · exact (hLR _ _).trans (hA.1 _)
    · exact (hPQ _ _).trans (hB.1 _)
  · rintro (x|x) (y|y) he
    · exact (hLR _ _).trans (hA.2 _ _ (by simpa [Confusable,joinGraph] using he))
    · exact (he (Or.inr trivial)).elim
    · exact (he (Or.inr trivial)).elim
    · exact (hPQ _ _).trans (hB.2 _ _ (by simpa [Confusable,joinGraph] using he))

theorem FitRankLE.on_copies {X : SimpleGraph V} {r : ℕ} (h : FitRankLE K X r) (j : ℕ) :
    FitRankLE K (copies j X) (j*r) := by
  obtain ⟨A, hA, ha⟩ := h
  obtain ⟨L, R, hLR, _⟩ := supported_factor A (Finset.univ : Finset (Fin r)) (by simpa)
  let l : Fin j × V → Fin j × Fin r → K := fun x t ↦ if t.1 = x.1 then L x.2 t.2 else 0
  let p : Fin j × V → Fin j × Fin r → K := fun y t ↦ if t.1 = y.1 then R y.2 t.2 else 0
  have he (x y : Fin j × V) :
      (∑ t, l x t * p y t) = if x.1 = y.1 then A x.2 y.2 else 0 := by
    rw [Fintype.sum_prod_type]
    simp [l, p, ite_mul, Finset.sum_ite_irrel, mul_ite, hLR, eq_comm]
  apply fit_of_factors _ _ l p (by simp)
  · intro x
    simp [he, hA.1]
  · intro x y hxy
    rw [he]
    split
    · rename_i heq
      apply hA.2
      rintro (hy|hy)
      · exact hxy (Or.inl (Prod.ext heq hy))
      · exact hxy (Or.inr ⟨heq,hy⟩)
    · rfl

theorem alpha_of_letter_map {X : SimpleGraph V} {Y : SimpleGraph W} (f : V → W)
    (hf : ∀ x y, Confusable Y (f x) (f y) → Confusable X x y) (n : ℕ) :
    alpha X n ≤ alpha Y n := by
  obtain ⟨S, hS, he⟩ := alpha_witness X n
  have h : Separates Y (fun x : ↥S ↦ f ∘ x.val) := fun x y hxy ↦
    Separates.of_code hS x y (fun i ↦ hf _ _ (hxy i))
  simpa [he] using h.le_alpha

theorem sec6_addUniversal_alpha_proved {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (n : ℕ) : alpha (addUniversal G) n = alpha G n := by
  obtain ⟨v⟩ := ‹Nonempty V›
  apply le_antisymm
  · apply alpha_of_letter_map (fun o : Option V ↦ o.getD v)
    rintro (_|x) (_|y) <;> simp [Confusable,addUniversal]
  · apply alpha_of_letter_map some
    simp [Confusable,addUniversal]

theorem sec6_addUniversal_fitRank_proved {F : Type*} [Field F] {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (r : ℕ) (h : FitRankLE F G r) : FitRankLE F (addUniversal G) r := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨A,hA,ha⟩ := h
  let f (o : Option V) := o.getD v
  refine ⟨A.submatrix f f, ⟨fun x ↦ hA.1 _, ?_⟩, (A.rank_submatrix_le f f).trans ha⟩
  rintro (_|x) (_|y) he <;> simp [Confusable,addUniversal] at he
  exact hA.2 _ _ (by simpa [Confusable,f] using he)

theorem sec6_copies_alpha_proved {V : Type*} [Fintype V] [DecidableEq V] (A : SimpleGraph V)
    (j n : ℕ) : alpha (copies j A) n = j ^ n * alpha A n := le_antisymm (copies_upper A n) (copies_lower A n)

theorem lemma5_proper_proved {F : Type*} [Field F] {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (X : SimpleGraph V) (Y : SimpleGraph W) (l : ℕ)
    (hX : FitRankLE F X l) (hY : ∃ M : Matrix W W F, IsFitting Y M ∧ M.rank < l) (n : ℕ)
    (S : Finset (Fin n → V ⊕ W)) (hS : IsCode (joinGraph X Y) n (S : Set (Fin n → V ⊕ W)))
    (hcard : S.card = l ^ n) : ∀ w ∈ S, ∀ i, ∃ x, w i = Sum.inl x := by
  obtain ⟨A,hA,ha⟩ := hX
  obtain ⟨B,hB,hb⟩ := hY
  intro w hw
  exact (Separates.of_code hS).proper_join hA hB ha hb (by simpa using hcard) ⟨w, hw⟩

theorem sec1_code_card_le_rank_proved {F : Type*} [Field F] {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (M : Matrix V V F) (hM : IsFitting G M) (n : ℕ)
    (S : Finset (Fin n → V)) (hS : IsCode G n (S : Set (Fin n → V))) :
    S.card ≤ M.rank ^ n := by
  simpa using (Separates.of_code hS).rank_le hM

theorem sec1_alpha_le_rank_pow_proved {F : Type*} [Field F] {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (M : Matrix V V F) (hM : IsFitting G M) (n : ℕ) :
    alpha G n ≤ M.rank ^ n := alpha_le_fit G n hM

end
end ShannonAttain
