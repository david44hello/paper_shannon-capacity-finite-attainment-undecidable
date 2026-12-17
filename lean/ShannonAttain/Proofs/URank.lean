-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.InformationTheory.Hamming
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Rank of the modular distance test

The columns lie in the span of the binary characters of even weight at most
`p - 1`. Multiplication by a single sign toggles its position in the character,
so the parity and degree bounds can be tracked without counting multiplicities.
-/

namespace ShannonAttain

open Finset Matrix
public section

namespace DistanceTest

variable {m p : ℕ} {I : Type*}

def sign (p : ℕ) (a : ZMod 2) : ZMod p := if a = 0 then 1 else -1

theorem sign_mul (p : ℕ) (a b : ZMod 2) :
    sign p a * sign p b = 1 - (if a ≠ b then 2 else 0) := by
  have bits : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases bits a with rfl | rfl <;> rcases bits b with rfl | rfl <;> simp [sign] <;> ring

theorem test_eq [Fact p.Prime] (hp2 : p ≠ 2) (hpm : p ∣ m) (x y : Fin m → ZMod 2) :
    (if p ∣ hammingDist x y then (1 : ZMod p) else 0) =
      1 - (∑ i, sign p (x i) * sign p (y i)) ^ (p-1) := by
  have hp := (Fact.out : p.Prime)
  have hpgt : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_two, ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hpgt
  have hs : (∑ i, sign p (x i) * sign p (y i)) =
      -((hammingDist x y : ZMod p) * 2) := by
    simp only [sign_mul, sum_sub_distrib, ← sum_filter, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, (ZMod.natCast_eq_zero_iff m p).mpr hpm, zero_sub, hammingDist]
  rw [hs, ZMod.pow_card_sub_one]
  by_cases hd : p ∣ hammingDist x y <;>
    simp [neg_eq_zero, mul_eq_zero, h2, ZMod.natCast_eq_zero_iff, hd]

def character (p : ℕ) (s : Finset (Fin m)) (x : Fin m → ZMod 2) : ZMod p :=
  ∏ i ∈ s, sign p (x i)

def toggle (s : Finset (Fin m)) (i : Fin m) : Finset (Fin m) :=
  if i ∈ s then s.erase i else insert i s

theorem character_toggle (p : ℕ) (s : Finset (Fin m)) (i : Fin m) (x : Fin m → ZMod 2) :
    character p (toggle s i) x = character p s x * sign p (x i) := by
  unfold character toggle
  split
  · rename_i hi
    have hsq : sign p (x i) * sign p (x i) = 1 := by simp [sign_mul]
    rw [← prod_erase_mul _ _ hi, mul_assoc, hsq, mul_one]
  · rename_i hi
    rw [prod_insert hi, mul_comm]

/-- Induction with a current character and a remaining number of factors.
The sum of the two degrees either stays fixed or decreases by two. -/
theorem power_mem [Fact p.Prime] (z : I → Fin m → ZMod 2) (y : Fin m → ZMod 2)
    (S : Submodule (ZMod p) (I → ZMod p))
    (incl : ∀ s : Finset (Fin m), Even s.card → s.card ≤ p-1 →
      (fun x ↦ character p s (z x)) ∈ S)
    (k : ℕ) (s : Finset (Fin m)) (he : Even (s.card + k)) (hle : s.card + k ≤ p-1) :
    (fun x ↦ character p s (z x) * (∑ i, sign p (z x i) * sign p (y i)) ^ k) ∈ S := by
  induction k generalizing s with
  | zero => simpa using incl s (by simpa using he) (by simpa using hle)
  | succ k ih =>
    have hnext (i : Fin m) : Even ((toggle s i).card + k) ∧ (toggle s i).card + k ≤ p-1 := by
      rw [Nat.even_iff] at he ⊢
      unfold toggle
      split
      · rename_i hi
        have hs := card_pos.mpr ⟨i,hi⟩
        rw [card_erase_of_mem hi]
        omega
      · rename_i hi
        rw [card_insert_of_notMem hi]
        omega
    let term := fun i x ↦ character p (toggle s i) (z x) *
      (∑ j, sign p (z x j) * sign p (y j)) ^ k
    have hsum : (∑ i, sign p (y i) • term i) ∈ S :=
      S.sum_mem (fun i _ ↦ S.smul_mem _ (ih _ (hnext i).1 (hnext i).2))
    refine Eq.mp (congrArg (· ∈ S) ?_) hsum
    funext x
    rw [Finset.sum_apply, pow_succ, ← mul_assoc, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [Pi.smul_apply, term, character_toggle, smul_eq_mul]
    ring

end DistanceTest
open DistanceTest

theorem sec7_U_rank_proved (p m : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hpm : p ∣ m) :
    (Matrix.of fun x y : {x : Fin m → ZMod 2 // Even (hammingNorm x)} =>
        if p ∣ hammingDist x.1 y.1 then (1 : ZMod p) else 0).rank ≤
      (univ.filter fun x : Fin m → ZMod 2 => Even (hammingNorm x) ∧ hammingNorm x ≤ p - 1).card := by
  let I := {x : Fin m → ZMod 2 // Even (hammingNorm x)}
  let z : I → Fin m → ZMod 2 := Subtype.val
  let ball := univ.filter fun x : Fin m → ZMod 2 =>
    Even (hammingNorm x) ∧ hammingNorm x ≤ p - 1
  let basis (t : ↥ball) (x : I) := character p (univ.filter fun i ↦ t.val i ≠ 0) (z x)
  let S := Submodule.span (ZMod p) (Set.range basis)
  have incl (s : Finset (Fin m)) (he : Even s.card) (hle : s.card ≤ p-1) :
      (fun x ↦ character p s (z x)) ∈ S := by
    let t : Fin m → ZMod 2 := fun i ↦ if i ∈ s then 1 else 0
    have hs : (univ.filter fun i ↦ t i ≠ 0) = s := by
      ext i
      by_cases hi : i ∈ s <;> simp [t, hi]
    have hw : hammingNorm t = s.card := congrArg Finset.card hs
    have ht : t ∈ ball := mem_filter.mpr ⟨mem_univ _, by rw [hw]; exact ⟨he, hle⟩⟩
    apply Submodule.subset_span
    exact ⟨⟨t, ht⟩, by simp only [basis, hs]⟩
  rw [Matrix.rank_eq_finrank_span_cols]
  refine le_trans (b := Module.finrank (ZMod p) S) (Submodule.finrank_mono ?_)
    ((finrank_range_le_card basis).trans (Fintype.card_coe ball).le)
  apply Submodule.span_le.mpr
  rintro _ ⟨y,rfl⟩
  have hconst := incl ∅ (by simp) (by simp)
  have hpow := power_mem z y.val S incl (p-1) ∅
    (by simpa using (Fact.out : p.Prime).even_sub_one hp2) (by simp)
  change (fun x : I ↦ if p ∣ hammingDist x.val y.val then (1 : ZMod p) else 0) ∈ S
  simp only [test_eq hp2 hpm]
  simp only [character, prod_empty, one_mul, z] at hconst hpow
  exact S.sub_mem hconst hpow

end
end ShannonAttain
