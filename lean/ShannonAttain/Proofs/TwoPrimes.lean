-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Proofs.PrimeCode

namespace ShannonAttain
public section
open TwoPrimes

theorem TwoPrimes.double_pos (m p : ℕ) : 0 < Fintype.card (Double m p) := by
  have he : (0 : Word m) ∈ ball m p := by simp [ball]
  exact Fintype.card_pos_iff.mpr ⟨(⟨0,he⟩,⟨0,he⟩)⟩

/-- Two odd primes in the matrix construction. Disjoint translates of the
sums of the two small balls suffice for the decoding step. -/
theorem TwoPrimes.with_sizes (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : 41 ≤ p) (hq : 41 ≤ q)
    (hpq : p ≠ q) :
    ∃ (A B : ℕ) (P : Matrix (Bool × Fin A × Fin B) (Bool × Fin A × Fin B) (ZMod p))
      (V : Matrix (Bool × Fin A × Fin B) (Bool × Fin A × Fin B) (ZMod q)),
      A = Fintype.card (Double (p*q) p) ∧ B = Fintype.card (Double (p*q) q) ∧
      0 < A ∧ 0 < B ∧ P.IsSymm ∧ V.IsSymm ∧ (∀ x, P x x = 1) ∧ (∀ x, V x x = 1) ∧
      P.rank ≤ A ∧ V.rank ≤ B ∧
      (∀ x y, P x y ≠ 0 → V x y ≠ 0 → x = y) ∧
      (∀ z a a' b, P (z, a, b) (z, a', b) ≠ 0 → a = a') ∧
      (∀ z a b b', V (z, a, b) (z, a, b') ≠ 0 → b = b') := by
  let m := p*q
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  obtain ⟨s,hs⟩ := centers (I := Bool × Letter m q) hp hq (by
    simp only [Letter,m,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe]
    exact Nat.mul_le_mul_left 2 (le_max_right _ _))
  obtain ⟨t,ht⟩ := centers (I := Letter m p) hp hq (by
    simp only [Letter,m,Fintype.card_coe]
    exact (le_max_left _ _).trans (Nat.le_mul_of_pos_left _ (by decide)))
  let A := Fintype.card (Double m p)
  let B := Fintype.card (Double m q)
  let a : Fin A ≃ Double m p := (Fintype.equivFin _).symm
  let b : Fin B ≃ Double m q := (Fintype.equivFin _).symm
  let e : (Bool × Fin A × Fin B) ≃ Input m p q :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr a b)
  let f := encode s t ∘ e
  refine ⟨A,B,pairTest p f,pairTest q f,rfl,rfl,double_pos _ _,double_pos _ _,
    pairTest_symm _ _,pairTest_symm _ _,pairTest_diag _ _,pairTest_diag _ _,?_,?_,?_,?_,?_⟩
  · simpa only [A,Double,Letter,Fintype.card_prod,Fintype.card_coe] using
      pairTest_rank hp2 (dvd_mul_right p q) f
  · simpa only [B,Double,Letter,Fintype.card_prod,Fintype.card_coe] using
      pairTest_rank hq2 (dvd_mul_left q p) f
  · intro x y hP hV
    obtain ⟨hp1,hp2'⟩ := pairTest_pass hP
    obtain ⟨hq1,hq2'⟩ := pairTest_pass hV
    have hf : Function.Injective f := (encode_injective s t hs ht).comp e.injective
    exact hf (Prod.ext (dist_both hp2 hq2 hpq _ _ hp1 hq1)
      (dist_both hp2 hq2 hpq _ _ hp2' hq2'))
  · intro z i i' j h
    exact a.injective (recover_left s t hp2 z (a i) (a i') (b j) h)
  · intro z i j j' h
    exact b.injective (recover_right s t hq2 z (a i) (b j) (b j') h)

theorem lemma3_two_primes_proved (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : 41 ≤ p) (hq : 41 ≤ q)
    (hpq : p ≠ q) :
    ∃ (A B : ℕ) (P : Matrix (Bool × Fin A × Fin B) (Bool × Fin A × Fin B) (ZMod p))
      (V : Matrix (Bool × Fin A × Fin B) (Bool × Fin A × Fin B) (ZMod q)),
      0 < A ∧ 0 < B ∧ P.IsSymm ∧ V.IsSymm ∧ (∀ x, P x x = 1) ∧ (∀ x, V x x = 1) ∧
      P.rank ≤ A ∧ V.rank ≤ B ∧
      (∀ x y, P x y ≠ 0 → V x y ≠ 0 → x = y) ∧
      (∀ z a a' b, P (z, a, b) (z, a', b) ≠ 0 → a = a') ∧
      (∀ z a b b', V (z, a, b) (z, a, b') ≠ 0 → b = b') := by
  obtain ⟨A,B,P,V,_,_,h⟩ := TwoPrimes.with_sizes p q hp hq hpq
  exact ⟨A,B,P,V,h⟩

end
end ShannonAttain
