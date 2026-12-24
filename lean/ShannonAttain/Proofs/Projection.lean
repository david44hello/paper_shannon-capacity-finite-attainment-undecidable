-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Proofs.Codes

namespace ShannonAttain
public section
variable {K I J V W T U : Type*} [Field K] [Fintype I] [Fintype J] [Fintype T]
variable {X : SimpleGraph V} {Y : SimpleGraph W}

/-- At equality, every collection of tensor coordinates requires at least as
many codewords in its support. Restrict the reverse product to those coordinates. -/
theorem full_support [Fintype U] (L R : I → J → T → K)
    (hd : ∀ x j, ∑ t, L x j t * R x j t = 1)
    (hs : ∀ x y, x ≠ y → ∃ j, ∑ t, L x j t * R y j t = 0)
    (hc : Fintype.card I = Fintype.card T ^ Fintype.card J)
    (p : U → J → T) (hp : Function.Injective p) (s : Finset I)
    (hz : ∀ x ∉ s, ∀ u, ∃ j, R x j (p u j) = 0) :
    Fintype.card U ≤ s.card := by
  classical
  let A : Matrix I (J → T) K := .of fun x t ↦ ∏ j, L x j (t j)
  let B : Matrix (J → T) I K := .of fun t x ↦ ∏ j, R x j (t j)
  have hab : A * B = 1 := by
    ext x y
    simp only [Matrix.mul_apply, A, B, Matrix.of_apply, ← Finset.prod_mul_distrib,
      Matrix.one_apply]
    rw [← Fintype.prod_sum (fun j t ↦ L x j t * R y j t)]
    split
    · subst y
      simp [hd]
    · rename_i hne
      obtain ⟨j, hj⟩ := hs x y hne
      exact Finset.prod_eq_zero (Finset.mem_univ j) hj
  have hba := (Matrix.mul_eq_one_comm_of_equiv
    (Fintype.equivOfCardEq (by rwa [Fintype.card_fun] : Fintype.card I =
      Fintype.card (J → T)))).mp hab
  let B' := B.submatrix p (Subtype.val : ↥s → I)
  let A' := A.submatrix (Subtype.val : ↥s → I) p
  have he : B' * A' = 1 := by
    ext u v
    calc
      _ = (B * A) (p u) (p v) := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ ↦ rfl)
        intro x hx
        obtain ⟨j, hj⟩ := hz x (fun h ↦ hx ⟨⟨x,h⟩,rfl⟩) u
        have h0 : B (p u) x = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hj
        rw [h0, zero_mul]
      _ = _ := by simp only [hba, Matrix.one_apply, hp.eq_iff]
  calc
    Fintype.card U = (B' * A').rank := by rw [he, Matrix.rank_one]
    _ ≤ B'.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (↥s) := Matrix.rank_le_card_width _
    _ = _ := Fintype.card_coe s

/-- A full code on a disjoint sum has a full subcode on the first side. -/
theorem Separates.full_left [Fintype V] [Fintype W]
    {f : I → J → V ⊕ W} (h : Separates (sumGraph X Y) f)
    {A : Matrix V V K} {B : Matrix W W K}
    (hA : IsFitting X A) (hB : IsFitting Y B)
    {a b : ℕ} (ha : A.rank ≤ a) (hb : B.rank ≤ b)
    (hc : Fintype.card I = (a+b) ^ Fintype.card J) :
    ∃ (s : Finset I) (g : ↥s → J → V), Separates X g ∧ a ^ Fintype.card J ≤ s.card := by
  classical
  obtain ⟨L, R, hLR, _⟩ := supported_factor A (Finset.univ : Finset (Fin a)) (by simpa)
  obtain ⟨P, Q, hPQ, _⟩ := supported_factor B (Finset.univ : Finset (Fin b)) (by simpa)
  let l : V ⊕ W → Fin a ⊕ Fin b → K :=
    Sum.elim (fun x ↦ Sum.elim (L x) 0) (fun y ↦ Sum.elim 0 (P y))
  let r : V ⊕ W → Fin a ⊕ Fin b → K :=
    Sum.elim (fun x ↦ Sum.elim (R x) 0) (fun y ↦ Sum.elim 0 (Q y))
  have hd (x : V ⊕ W) : ∑ t, l x t * r x t = 1 := by
    cases x <;> simp [l,r,Fintype.sum_sum_type,hLR,hPQ,hA.1,hB.1]
  have hs (x y : V ⊕ W) (he : ¬ Confusable (sumGraph X Y) x y) :
      ∑ t, l x t * r y t = 0 := by
    cases x <;> cases y <;> simp [l,r,Fintype.sum_sum_type,hLR,hPQ]
    · exact hA.2 _ _ (by simpa [Confusable, sumGraph] using he)
    · exact hB.2 _ _ (by simpa [Confusable, sumGraph] using he)
  let s := Finset.univ.filter (fun x : I ↦ ∀ j, ∃ v, f x j = .inl v)
  have hsx (x : ↥s) : ∀ j, ∃ v, f x.val j = .inl v := (Finset.mem_filter.mp x.property).2
  choose g hg using hsx
  refine ⟨s, g, ?_, ?_⟩
  · intro x y he
    apply Subtype.ext
    apply h
    intro j
    rw [hg x j, hg y j]
    simpa [Confusable, sumGraph] using he j
  let p : (J → Fin a) → J → Fin a ⊕ Fin b := fun u j ↦ .inl (u j)
  have hp : Function.Injective p := fun x y he ↦ funext fun j ↦ Sum.inl.inj (congrFun he j)
  have bound := full_support (fun x j ↦ l (f x j)) (fun x j ↦ r (f x j))
    (fun _ _ ↦ hd _) (by
      intro x y hne
      obtain ⟨j,hj⟩ := h.witness hne
      exact ⟨j, hs _ _ hj⟩)
    (by simpa using hc) p hp s (by
      intro x hx u
      have hn : ¬ ∀ j, ∃ v, f x j = .inl v := fun he ↦ hx
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
      obtain ⟨j,hj⟩ := not_forall.mp hn
      refine ⟨j, ?_⟩
      cases hh : f x j with
      | inl v => exact (hj ⟨v, hh⟩).elim
      | inr w => rfl)
  simpa [Fintype.card_fun] using bound

end
end ShannonAttain
