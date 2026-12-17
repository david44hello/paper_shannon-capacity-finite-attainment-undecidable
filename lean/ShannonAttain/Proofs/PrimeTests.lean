-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Proofs.Packing
public import ShannonAttain.Proofs.Factor
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Kronecker

namespace ShannonAttain.TwoPrimes
@[expose] public section
open Finset Matrix
open scoped Kronecker

variable {m p q : ℕ} {I : Type*}

abbrev E (m : ℕ) := {x : Word m // Even (hammingNorm x)}
abbrev Letter (m p : ℕ) := ↥(ball m p)

theorem even_add {x y : Word m} (hx : Even (hammingNorm x)) (hy : Even (hammingNorm y)) :
    Even (hammingNorm (x+y)) := by
  rw [parity] at *
  simp [sum_add_distrib,hx,hy]

theorem even_dist {x y : Word m} (hx : Even (hammingNorm x)) (hy : Even (hammingNorm y)) :
    Even (hammingDist x y) := by
  rw [hammingDist_eq_hammingNorm]
  apply even_add _ hy
  rw [parity] at hx ⊢
  simp [hx]

theorem dist_both [Fact p.Prime] [Fact q.Prime] (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q)
    (x y : E (p*q)) (hdp : p ∣ hammingDist x.val y.val) (hdq : q ∣ hammingDist x.val y.val) :
    x = y := by
  have hprod := ((Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr hpq).mul_dvd_of_dvd_of_dvd hdp hdq
  have ho := ((Fact.out : p.Prime).odd_of_ne_two hp).mul ((Fact.out : q.Prime).odd_of_ne_two hq)
  have hle : hammingDist x.val y.val ≤ p*q := by simpa using hammingDist_le_card_fintype (x := x.val) (y := y.val)
  have hlt := lt_of_le_of_ne hle (fun he ↦ (Nat.not_even_iff_odd.mpr ho)
    (he ▸ even_dist x.property y.property))
  exact Subtype.ext (eq_of_hammingDist_eq_zero (Nat.eq_zero_of_dvd_of_lt hprod hlt))

theorem letter_even (x : Letter m p) : Even (hammingNorm x.val) :=
  (mem_filter.mp x.property).2.1

/-- At fixed offset, the test separates any two distinct small letters. -/
theorem recover [Fact p.Prime] (hp : p ≠ 2) (x y : Letter m p) (c : Word m)
    (h : p ∣ hammingDist (x.val + c) (y.val + c)) : x = y := by
  have hd : p ∣ hammingDist x.val y.val := by simpa [hammingDist] using h
  have ho := (Fact.out : p.Prime).odd_of_ne_two hp
  have hmul := ho.coprime_two_left.mul_dvd_of_dvd_of_dvd
    (even_iff_two_dvd.mp (even_dist (letter_even x) (letter_even y))) hd
  have hle := hammingDist_triangle x.val 0 y.val
  rw [hammingDist_zero_right, hammingDist_comm (0 : Word m), hammingDist_zero_right] at hle
  have hx := (mem_filter.mp x.property).2.2
  have hy := (mem_filter.mp y.property).2.2
  have hp' := (Fact.out : p.Prime).pos
  exact Subtype.ext (eq_of_hammingDist_eq_zero (Nat.eq_zero_of_dvd_of_lt hmul (by omega)))

theorem rank_tensor_square {X K : Type*} [Fintype X] [Field K] (M : Matrix X X K)
    (k : ℕ) (h : M.rank ≤ k) : (M ⊗ₖ M).rank ≤ k*k := by
  obtain ⟨l,r,hlr,_⟩ := supported_factor M (univ : Finset (Fin k)) (by simpa)
  let A : Matrix X (Fin k) K := .of l
  let B : Matrix (Fin k) X K := .of (fun i x ↦ r x i)
  have he : A * B = M := Matrix.ext hlr
  rw [← he, Matrix.mul_kronecker_mul]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans (by simp))

def test (p m : ℕ) : Matrix (E m) (E m) (ZMod p) :=
  Matrix.of fun x y ↦ if p ∣ hammingDist x.val y.val then 1 else 0

def pairTest (p : ℕ) (f : I → E m × E m) : Matrix I I (ZMod p) :=
  ((test p m) ⊗ₖ (test p m)).submatrix f f

theorem pairTest_entry (p : ℕ) (f : I → E m × E m) (x y : I) :
    pairTest p f x y = (if p ∣ hammingDist (f x).1.val (f y).1.val then 1 else 0) *
      (if p ∣ hammingDist (f x).2.val (f y).2.val then 1 else 0) := rfl

theorem pairTest_symm (p : ℕ) (f : I → E m × E m) : (pairTest p f).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  rw [pairTest_entry,pairTest_entry,hammingDist_comm (f j).1.val,
    hammingDist_comm (f j).2.val]

theorem pairTest_diag (p : ℕ) (f : I → E m × E m) (x : I) : pairTest p f x x = 1 := by
  simp [pairTest_entry]

theorem pairTest_rank [Fintype I] [Fact p.Prime] (hp : p ≠ 2) (hpm : p ∣ m)
    (f : I → E m × E m) : (pairTest p f).rank ≤ (ball m p).card * (ball m p).card :=
  (Matrix.rank_submatrix_le _ _ _).trans (rank_tensor_square (test p m) _
    (sec7_U_rank_proved p m hp hpm))

theorem pairTest_pass {f : I → E m × E m} {x y : I} (h : pairTest p f x y ≠ 0) :
    p ∣ hammingDist (f x).1.val (f y).1.val ∧ p ∣ hammingDist (f x).2.val (f y).2.val := by
  rw [pairTest_entry] at h
  constructor
  · by_contra he
    simp [he] at h
  · by_contra he
    simp [he] at h

end
end ShannonAttain.TwoPrimes
