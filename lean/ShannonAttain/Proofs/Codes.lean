-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Defs.Ops
public import ShannonAttain.Proofs.Proper

namespace ShannonAttain
@[expose] public section
variable {K I J V W : Type*} [Field K] {n : ℕ}
variable {X : SimpleGraph V} {Y : SimpleGraph W}

/-- Codes indexed by messages, so the number of messages gives a lower bound directly. -/
def Separates (X : SimpleGraph V) (f : I → J → V) : Prop :=
  ∀ x y, (∀ i, Confusable X (f x i) (f y i)) → x = y

theorem Separates.witness {f : I → J → V} (h : Separates X f) {x y : I} (hne : x ≠ y) :
    ∃ i, ¬ Confusable X (f x i) (f y i) :=
  not_forall.mp (fun he ↦ hne (h x y he))

theorem Separates.of_code {S : Finset (Fin n → V)} (h : IsCode X n S) :
    Separates X (fun x : ↥S ↦ x.val) := by
  intro x y he
  apply Subtype.ext
  by_contra hne
  obtain ⟨j, hj⟩ := h x.val x.property y.val y.property hne
  exact hj (he j)

theorem Separates.image_code [Fintype I] {f : I → Fin n → V} (h : Separates X f) :
    ∃ S : Finset (Fin n → V), IsCode X n S ∧ S.card = Fintype.card I := by
  classical
  have hinj : Function.Injective f := fun x y e ↦ h x y (fun j ↦ Or.inl (congrFun e j))
  refine ⟨Finset.univ.image f, ?_, by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]⟩
  intro u hu v hv hne
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hv
  exact h.witness (fun he ↦ hne (congrArg f he))

theorem Separates.rank_le [Fintype I] [Fintype J] [Fintype V]
    {f : I → J → V} (h : Separates X f) {A : Matrix V V K} (hA : IsFitting X A) :
    Fintype.card I ≤ A.rank ^ Fintype.card J := by
  obtain ⟨L, R, hLR, _⟩ := supported_factor A (Finset.univ : Finset (Fin A.rank)) (by simp)
  have bound := tensor_bound (D := fun _ : J ↦ Fin A.rank)
    (fun x j ↦ L (f x j)) (fun x j ↦ R (f x j))
    (fun x j ↦ (hLR _ _).trans (hA.1 _)) (by
      intro x y hne
      obtain ⟨j, hj⟩ := h.witness hne
      exact ⟨j, (hLR _ _).trans (hA.2 _ _ hj)⟩)
  simpa using bound

theorem Separates.proper_join [Fintype I] [Fintype J] [Fintype V] [Fintype W]
    {f : I → J → V ⊕ W} (h : Separates (joinGraph X Y) f)
    {A : Matrix V V K} {B : Matrix W W K}
    (hA : IsFitting X A) (hB : IsFitting Y B)
    {m : ℕ} (ha : A.rank ≤ m) (hb : B.rank < m)
    (hc : Fintype.card I = m ^ Fintype.card J) :
    ∀ x j, ∃ v, f x j = .inl v := by
  let k : Fin m := ⟨B.rank, hb⟩
  obtain ⟨L, R, hLR, _⟩ := supported_factor A (Finset.univ : Finset (Fin m)) (by simpa)
  obtain ⟨P, Q, hPQ, hz⟩ := supported_factor B (Finset.univ.erase k) (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega)
  let l : V ⊕ W → Fin m → K := Sum.elim L P
  let r : V ⊕ W → Fin m → K := Sum.elim R Q
  let mark : V ⊕ W → Prop := Sum.elim (fun _ ↦ False) (fun _ ↦ True)
  have hd (x : V ⊕ W) : ∑ t, l x t * r x t = 1 := by
    cases x
    · exact (hLR _ _).trans (hA.1 _)
    · exact (hPQ _ _).trans (hB.1 _)
  have hs (x y : V ⊕ W) (he : ¬ Confusable (joinGraph X Y) x y) :
      (mark x ↔ mark y) ∧ ∑ t, l x t * r y t = 0 := by
    cases x <;> cases y
    · exact ⟨Iff.rfl, (hLR _ _).trans (hA.2 _ _ (by simpa [Confusable,joinGraph] using he))⟩
    · exact (he (Or.inr trivial)).elim
    · exact (he (Or.inr trivial)).elim
    · exact ⟨Iff.rfl, (hPQ _ _).trans (hB.2 _ _ (by simpa [Confusable,joinGraph] using he))⟩
  have hzero (x : V ⊕ W) : mark x → l x k = 0 ∧ r x k = 0 := by
    cases x
    · exact False.elim
    · exact fun _ ↦ hz _ _ (by simp)
  have hu := unused_slot (fun x j ↦ l (f x j)) (fun x j ↦ r (f x j))
    (fun x j ↦ mark (f x j)) (fun _ _ ↦ hd _) (by
      intro x y hne
      obtain ⟨j,hj⟩ := h.witness hne
      exact ⟨j, hs _ _ hj⟩)
    (by simpa using hc) k (fun x j ↦ hzero _)
  intro x j
  have hn : ¬ mark (f x j) := hu x j
  generalize f x j = z at hn ⊢
  cases z with
  | inl v => exact ⟨v, rfl⟩
  | inr w => exact (hn trivial).elim

end
end ShannonAttain
