-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Proofs.Factor

namespace ShannonAttain

public section

variable {K I J T X Y : Type*} [Field K] [Fintype I] [Fintype J] [Fintype T]

/-- One more pair of tensors would contradict fullness. -/
theorem no_extra (L R : I → J → T → K)
    (hd : ∀ x j, ∑ t, L x j t * R x j t = 1)
    (hs : ∀ x y, x ≠ y → ∃ j, ∑ t, L x j t * R y j t = 0)
    (hc : Fintype.card I = Fintype.card T ^ Fintype.card J)
    (l r : J → T → K) (h : ∀ j, ∑ t, l j t * r j t = 1)
    (hl : ∀ x, ∃ j, ∑ t, l j t * R x j t = 0)
    (hr : ∀ x, ∃ j, ∑ t, L x j t * r j t = 0) : False := by
  let A : Option I → J → T → K := fun x ↦ x.elim l L
  let B : Option I → J → T → K := fun x ↦ x.elim r R
  have bound : Fintype.card (Option I) ≤ ∏ _ : J, Fintype.card T := by
    apply tensor_bound (D := fun _ ↦ T) A B
    · rintro (_ | x)
      · exact h
      · exact hd x
    · rintro (_ | x) (_ | y) hne
      · exact (hne rfl).elim
      · exact hl y
      · exact hr x
      · exact hs x y (fun hxy ↦ hne (congrArg some hxy))
  simp [hc] at bound

/-- If the letters on one side of a join leave an unused coordinate,
replace such a letter at a single site by the corresponding unit vector.
This gives another formal word separated in both directions from the code. -/
theorem unused_slot (L R : I → J → T → K) (side : I → J → Prop)
    (hd : ∀ x j, ∑ t, L x j t * R x j t = 1)
    (hs : ∀ x y, x ≠ y → ∃ j, (side x j ↔ side y j) ∧ ∑ t, L x j t * R y j t = 0)
    (hc : Fintype.card I = Fintype.card T ^ Fintype.card J)
    (k : T) (hz : ∀ x j, side x j → L x j k = 0 ∧ R x j k = 0) :
    ∀ w i, ¬side w i := by
  classical
  intro w i hw
  let e : T → K := fun t ↦ if t = k then 1 else 0
  let l : J → T → K := fun j ↦ if j = i then e else L w j
  let r : J → T → K := fun j ↦ if j = i then e else R w j
  apply no_extra L R hd (fun x y h ↦ (hs x y h).imp fun _ hj ↦ hj.2) hc l r
  · intro j
    by_cases h : j = i
    · simp [l, r, h, e]
    · simpa only [l, r, ite_eq_right h] using hd w j
  · intro x
    by_cases hx : side x i
    · exact ⟨i, by simp [l, e, ite_mul, (hz x i hx).2]⟩
    obtain ⟨j, hj, hsep⟩ := hs w x (fun he ↦ hx (he ▸ hw))
    have hji : j ≠ i := fun he ↦ hx ((he ▸ hj : side w i ↔ side x i).mp hw)
    exact ⟨j, by simpa only [l, ite_eq_right hji] using hsep⟩
  · intro x
    by_cases hx : side x i
    · exact ⟨i, by simp [r, e, mul_ite, (hz x i hx).1]⟩
    obtain ⟨j, hj, hsep⟩ := hs x w (fun he ↦ hx (he.symm ▸ hw))
    have hji : j ≠ i := fun he ↦ hx ((he ▸ hj : side x i ↔ side w i).mpr hw)
    exact ⟨j, by simpa only [r, ite_eq_right hji] using hsep⟩

end
end ShannonAttain
