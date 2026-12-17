-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Proofs.URank
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace ShannonAttain.TwoPrimes
@[expose] public section
open Finset

variable {m : ℕ}

/-- Place disjoint translates of the image of `a` with centers in `E`.
There are at most `|D|²` forbidden offsets for each previous center. -/
theorem translates {D I G : Type*} [Fintype D] [Fintype I] [AddCommGroup G]
    (E : Finset G) (a : D → G) (h : Fintype.card I * Fintype.card D ^ 2 < E.card) :
    ∃ f : I → G, (∀ i, f i ∈ E) ∧
      ∀ i j x y, a x + f i = a y + f j → i = j := by
  classical
  suffices aux : ∀ s : Finset I, ∃ f : I → G, (∀ i ∈ s, f i ∈ E) ∧
      ∀ i ∈ s, ∀ j ∈ s, ∀ x y, a x + f i = a y + f j → i = j by
    simpa using aux univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨f,hf,hsep⟩ := ih
    let bad := fun t : ↥s × D × D ↦ a t.2.2 + f t.1.val - a t.2.1
    have hbad : (univ.image bad).card < E.card := by
      refine lt_of_le_of_lt card_image_le ?_
      simp only [card_univ,Fintype.card_prod,Fintype.card_coe]
      exact (Nat.mul_le_mul_right _ (card_le_univ s)).trans_lt (by simpa only [sq] using h)
    obtain ⟨c, hc, hc'⟩ := exists_mem_notMem_of_card_lt_card hbad
    have fresh (j : I) (hj : j ∈ s) (x y : D) : a x + c ≠ a y + f j := by
      intro he
      apply hc'
      refine mem_image.mpr ⟨(⟨j,hj⟩,x,y), mem_univ _, ?_⟩
      change a y + f j - a x = c
      rw [← he, add_sub_cancel_left]
    refine ⟨Function.update f i c, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa using hc
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
        exact hf j hj
    · intro j hj' k hk' x y he
      rcases mem_insert.mp hj' with rfl | hj <;> rcases mem_insert.mp hk' with rfl | hk
      · rfl
      · rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hk hi)] at he
        exact (fresh _ hk x y he).elim
      · rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hj hi)] at he
        exact (fresh _ hj y x he.symm).elim
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi),
          Function.update_of_ne (ne_of_mem_of_not_mem hk hi)] at he
        exact hsep _ hj _ hk x y he

abbrev Word (m : ℕ) := Fin m → ZMod 2

def evenWords (m : ℕ) := univ.filter fun x : Word m ↦ Even (hammingNorm x)
def ball (m p : ℕ) := univ.filter fun x : Word m ↦ Even (hammingNorm x) ∧ hammingNorm x ≤ p - 1

theorem parity (x : Word m) : Even (hammingNorm x) ↔ ∑ i, x i = 0 := by
  have hs : (hammingNorm x : ZMod 2) = ∑ i, x i := by
    rw [hammingNorm, ← sum_boole]
    apply sum_congr rfl
    intro i _
    have bits : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases bits (x i) with he | he <;> simp [he]
  rw [← hs, ZMod.natCast_eq_zero_iff_even]

theorem even_card (hm : 0 < m) : 2 ^ m ≤ 2 * (evenWords m).card := by
  let j : Fin m := ⟨0, hm⟩
  let f := fun t : ZMod 2 × ↥(evenWords m) ↦ t.2.val + Pi.single j t.1
  have hf : Function.Surjective f := by
    intro x
    let c := ∑ i, x i
    have he : x - Pi.single j c ∈ evenWords m := by
      apply mem_filter.mpr
      refine ⟨mem_univ _, (parity _).mpr ?_⟩
      simp [Pi.single_apply, sum_sub_distrib, c]
    exact ⟨(c,⟨_,he⟩), sub_add_cancel _ _⟩
  simpa [Word,Fintype.card_fun,ZMod.card] using Fintype.card_le_of_surjective f hf

/-- Give a zero coordinate weight 16 and a one coordinate weight 1.
The total weight is `17^m`, and the ball requires fewer than `p` ones. -/
theorem weighted_ball (m p : ℕ) : (ball m p).card * 16^m ≤ 17^m * 16^p := by
  let w := fun a : ZMod 2 ↦ if a = 0 then (16:ℕ) else 1
  let weight := fun x : Word m ↦ ∏ i, w (x i)
  have htot : ∑ x, weight x = 17^m := by
    have hw : ∑ a : ZMod 2, w a = 17 := by decide
    unfold weight
    rw [← Fintype.prod_sum (fun _ : Fin m ↦ w)]
    simp [hw]
  have hprod (x : Word m) : weight x * 16^hammingNorm x = 16^m := by
    have hh : 16^hammingNorm x = ∏ i, if x i ≠ 0 then (16:ℕ) else 1 := by
      rw [← prod_filter, prod_const, hammingNorm]
    rw [hh]
    unfold weight
    rw [← prod_mul_distrib]
    have ht (i : Fin m) : w (x i) * (if x i ≠ 0 then 16 else 1) = 16 := by
      by_cases h : x i = 0 <;> simp [w,h]
    simp only [ht, prod_const, card_univ, Fintype.card_fin]
  calc
    _ = ∑ _ ∈ ball m p, 16^m := by simp
    _ ≤ ∑ x ∈ ball m p, weight x * 16^p := by
      apply sum_le_sum
      intro x hx
      rw [← hprod x]
      exact Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by decide)
        ((mem_filter.mp hx).2.2.trans (Nat.sub_le _ _)))
    _ ≤ ∑ x, weight x * 16^p := sum_le_sum_of_subset (subset_univ _)
    _ = _ := by rw [← sum_mul, htot]

theorem ball_bound {p : ℕ} (h : 41*p ≤ m) : (ball m p).card ^ 41 ≤ 2^(8*m) := by
  have hw := Nat.pow_le_pow_left (weighted_ball m p) 41
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (16^m)^41)
  rw [← mul_pow]
  refine hw.trans ?_
  calc
    _ = (17^41)^m * 16^(41*p) := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m, mul_comm p, pow_mul 17 41 m]
    _ ≤ (17^41)^m * 16^m := Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by decide) h)
    _ = (17^41 * 16)^m := (mul_pow _ _ _).symm
    _ ≤ (2^8 * 16^41)^m := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 41 m, pow_mul 16 m 41]

theorem space {N : ℕ} (hm : 83 ≤ m) (hn : N^41 ≤ 2^(8*m)) :
    2 * N * (N*N)^2 < (evenWords m).card := by
  have h : 4 * N^5 < 2^m := by
    by_contra! he
    have hu := Nat.pow_le_pow_left he 41
    rw [mul_pow, ← pow_mul N, mul_comm 5, pow_mul N 41] at hu
    have hh := hu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 5))
    rw [show (4:ℕ)^41 = 2^82 by decide, ← pow_mul 2 m, ← pow_mul 2 (8*m), ← pow_add] at hh
    exact (pow_lt_pow_right₀ (by decide : (1:ℕ) < 2) (by omega : 82 + 8*m*5 < m*41)).not_ge hh
  apply Nat.lt_of_mul_lt_mul_left
  exact lt_of_eq_of_lt (by ring : 2 * (2 * N * (N*N)^2) = 4 * N^5)
    (h.trans_le (even_card (by omega)))

end
end ShannonAttain.TwoPrimes
