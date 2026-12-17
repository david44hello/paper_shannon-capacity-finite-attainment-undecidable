-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Defs.Paley
public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option

/-!
# Section 7: the Paley matrices and the Fermat form of the test `U`

* `sec7_paley_proved`: `Hᵀ = -H`, `H 𝟏 = 0`, `H Hᵀ = t I - J` for a prime `t ≡ 3 (mod 4)`.
* `sec7_paley_bordered_proved`: the bordered matrix is a `±1` matrix with first column `+1`,
  orthogonal rows (`B Bᵀ = (t+1) I`) and an even number of `-1` entries in each row.
* `sec7_U_entry_proved`: `1 - (∑_i (-1)^{x_i + y_i})^{p-1} = [p ∣ d(x,y)]` over `𝔽_p`, for an odd prime `p` with `p ∣ m`.
-/

public section

namespace ShannonAttain

open Finset Matrix

/-! ## A counting identity for `±1` sums -/

/-- A sum of `±1` values is the number of terms minus twice the number of `-1` terms. -/
lemma h3_sum_pm {ι R : Type*} [Fintype ι] [CommRing R] (Q : ι → Prop) [DecidablePred Q] :
    ∑ i, (if Q i then (-1 : R) else 1) =
      (Fintype.card ι : R) - 2 * ((univ.filter Q).card : R) := by
  have h : ∀ i, (if Q i then (-1 : R) else 1) = 1 - 2 * (if Q i then 1 else 0) := by
    intro i
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-! ## The quadratic character of `𝔽_t`, `t ≡ 3 (mod 4)` -/

section Chi

variable {t : ℕ} [Fact t.Prime]

lemma h3_ringChar_ne_two (ht : t % 4 = 3) : ringChar (ZMod t) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  omega

lemma h3_chi_neg_one (ht : t % 4 = 3) : quadraticChar (ZMod t) (-1) = -1 := by
  rw [quadraticChar_neg_one_iff_not_isSquare, ZMod.exists_sq_eq_neg_one_iff]
  exact fun h => h ht

lemma h3_chi_neg (ht : t % 4 = 3) (a : ZMod t) :
    quadraticChar (ZMod t) (-a) = -quadraticChar (ZMod t) a := by
  rw [neg_eq_neg_one_mul a, map_mul, h3_chi_neg_one ht, neg_one_mul]

lemma h3_chi_sq (a : ZMod t) (ha : a ≠ 0) :
    quadraticChar (ZMod t) a * quadraticChar (ZMod t) a = 1 := by
  rw [← sq]
  exact quadraticChar_sq_one ha

/-- `∑_k χ(i - k) = 0`. -/
lemma h3_sum_chi_sub (ht : t % 4 = 3) (i : ZMod t) :
    ∑ k, quadraticChar (ZMod t) (i - k) = 0 := by
  rw [Fintype.sum_equiv (Equiv.subLeft i) (fun k => quadraticChar (ZMod t) (i - k))
    (fun k => quadraticChar (ZMod t) k) (fun k => rfl)]
  exact quadraticChar_sum_zero (h3_ringChar_ne_two ht)

/-- The Jacobi sum `J(χ, χ) = ∑_x χ(x) χ(1 - x) = -χ(-1) = 1`. -/
lemma h3_jacobi (ht : t % 4 = 3) :
    ∑ x : ZMod t, quadraticChar (ZMod t) x * quadraticChar (ZMod t) (1 - x) = 1 := by
  have hne := quadraticChar_ne_one (h3_ringChar_ne_two ht)
  have h := jacobiSum_nontrivial_inv hne
  rw [(quadraticChar_isQuadratic (ZMod t)).inv, h3_chi_neg_one ht, neg_neg] at h
  simpa only [jacobiSum] using h

/-- For `c ≠ 0`, `∑_k χ(k) χ(k + c) = -1` (substitute `k = -c x`). -/
lemma h3_shift_sum (ht : t % 4 = 3) (c : ZMod t) (hc : c ≠ 0) :
    ∑ k, quadraticChar (ZMod t) k * quadraticChar (ZMod t) (k + c) = -1 := by
  have hbij := mulLeft_bijective₀ (-c) (neg_ne_zero.mpr hc)
  have hpt : ∀ x : ZMod t, -(quadraticChar (ZMod t) x * quadraticChar (ZMod t) (1 - x)) =
      quadraticChar (ZMod t) (-c * x) * quadraticChar (ZMod t) (-c * x + c) := by
    intro x
    have h1 : -c * x + c = c * (1 - x) := by ring
    rw [h1, map_mul, map_mul, h3_chi_neg ht c]
    have h2 := h3_chi_sq c hc
    linear_combination (quadraticChar (ZMod t) x * quadraticChar (ZMod t) (1 - x)) * h2
  have key : ∑ x : ZMod t, -(quadraticChar (ZMod t) x * quadraticChar (ZMod t) (1 - x)) =
      ∑ k, quadraticChar (ZMod t) k * quadraticChar (ZMod t) (k + c) :=
    Fintype.sum_bijective (fun x => -c * x) hbij
      (fun x => -(quadraticChar (ZMod t) x * quadraticChar (ZMod t) (1 - x)))
      (fun k => quadraticChar (ZMod t) k * quadraticChar (ZMod t) (k + c)) hpt
  rw [← key, Finset.sum_neg_distrib, h3_jacobi ht]

/-- `∑_k χ(k)^2 = t - 1`. -/
lemma h3_sum_sq (t : ℕ) [Fact t.Prime] :
    ∑ k : ZMod t, quadraticChar (ZMod t) k * quadraticChar (ZMod t) k = (t : ℤ) - 1 := by
  rw [Finset.sum_eq_sum_sdiff_singleton_add (mem_univ (0 : ZMod t)),
    Finset.sum_congr rfl (fun k hk => h3_chi_sq k (by simpa using hk))]
  have hcard : (univ \ {(0 : ZMod t)}).card = t - 1 := by
    rw [Finset.card_univ_sdiff, ZMod.card, Finset.card_singleton]
  have ht1 : 1 ≤ t := (Fact.out : t.Prime).one_lt.le
  rw [quadraticChar_zero, mul_zero, add_zero, Finset.sum_const, hcard, nsmul_eq_mul, mul_one,
    Nat.cast_sub ht1, Nat.cast_one]

/-- `(H Hᵀ)_{ij} = ∑_k χ(i - k) χ(j - k)`. -/
lemma h3_paley_entry_sum (ht : t % 4 = 3) (i j : ZMod t) :
    ∑ k, quadraticChar (ZMod t) (i - k) * quadraticChar (ZMod t) (j - k) =
      if i = j then (t : ℤ) - 1 else -1 := by
  rw [Fintype.sum_equiv (Equiv.subLeft i)
    (fun k => quadraticChar (ZMod t) (i - k) * quadraticChar (ZMod t) (j - k))
    (fun k => quadraticChar (ZMod t) k * quadraticChar (ZMod t) (k + (j - i)))
    (fun k => by
      show _ = quadraticChar (ZMod t) (i - k) * quadraticChar (ZMod t) (i - k + (j - i))
      rw [show i - k + (j - i) = j - k by ring])]
  split_ifs with hij
  · subst hij
    simp only [sub_self, add_zero]
    exact h3_sum_sq t
  · exact h3_shift_sum ht (j - i) (sub_ne_zero.mpr (Ne.symm hij))

end Chi

/-! ## The Paley matrix -/

section PaleyMatrix

variable {t : ℕ} [Fact t.Prime]

lemma h3_paley_transpose (ht : t % 4 = 3) : (paley t)ᵀ = -paley t := by
  ext i j
  simp only [paley, transpose_apply, Matrix.neg_apply, of_apply]
  rw [show j - i = -(i - j) by ring, h3_chi_neg ht]

lemma h3_paley_mulVec_one (ht : t % 4 = 3) : (paley t).mulVec (fun _ => 1) = 0 := by
  ext i
  simp only [mulVec, dotProduct, paley, of_apply, mul_one, Pi.zero_apply]
  exact h3_sum_chi_sub ht i

lemma h3_paley_mul_transpose (ht : t % 4 = 3) :
    paley t * (paley t)ᵀ =
      (t : ℤ) • (1 : Matrix (ZMod t) (ZMod t) ℤ) - Matrix.of (fun _ _ => 1) := by
  ext i j
  rw [mul_apply]
  simp only [paley, transpose_apply, of_apply]
  rw [h3_paley_entry_sum ht, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, of_apply,
    smul_eq_mul]
  split_ifs <;> ring

theorem sec7_paley_proved (t : ℕ) [Fact t.Prime] (ht : t % 4 = 3) :
    (paley t)ᵀ = -paley t ∧ (paley t).mulVec (fun _ => 1) = 0 ∧
      paley t * (paley t)ᵀ = (t : ℤ) • (1 : Matrix (ZMod t) (ZMod t) ℤ) - Matrix.of (fun _ _ => 1) :=
  ⟨h3_paley_transpose ht, h3_paley_mulVec_one ht, h3_paley_mul_transpose ht⟩

/-! ## The bordered Paley matrix -/

lemma h3_pb_none (b : Option (ZMod t)) : paleyBordered t none b = 1 := rfl

lemma h3_pb_some_none (i : ZMod t) : paleyBordered t (some i) none = 1 := rfl

lemma h3_pb_some_some (i j : ZMod t) :
    paleyBordered t (some i) (some j) = paley t i j - if i = j then 1 else 0 := rfl

/-- `(H - I)(H - I)ᵀ = (t + 1) I - J`. -/
lemma h3_inner (ht : t % 4 = 3) :
    (paley t - 1) * (paley t - 1)ᵀ =
      ((t : ℤ) + 1) • (1 : Matrix (ZMod t) (ZMod t) ℤ) - Matrix.of (fun _ _ => 1) := by
  have e1 : (paley t - 1) * (paley t - 1)ᵀ = paley t * (paley t)ᵀ - paley t - (paley t)ᵀ + 1 := by
    simp only [transpose_sub, transpose_one, sub_mul, mul_sub, mul_one, one_mul]
    abel
  rw [e1, h3_paley_mul_transpose ht, h3_paley_transpose ht, add_smul, one_smul]
  abel

/-- Entry form of `h3_inner`. -/
lemma h3_inner_entry (ht : t % 4 = 3) (i j : ZMod t) :
    ∑ k, (paley t i k - if i = k then 1 else 0) * (paley t j k - if j = k then 1 else 0) =
      ((t : ℤ) + 1) * (if i = j then 1 else 0) - 1 := by
  have h := congrArg (fun M : Matrix (ZMod t) (ZMod t) ℤ => M i j) (h3_inner ht)
  simp only [mul_apply, transpose_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, of_apply] at h
  exact h

/-- Row sums of `H - I` are `-1`. -/
lemma h3_row_sum (ht : t % 4 = 3) (i : ZMod t) :
    ∑ k, (paley t i k - if i = k then 1 else 0) = -1 := by
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left (mem_univ i)]
  have h := h3_sum_chi_sub ht i
  simp only [paley, of_apply]
  rw [h]
  ring

lemma h3_bordered_pm (a b : Option (ZMod t)) :
    paleyBordered t a b = 1 ∨ paleyBordered t a b = -1 := by
  cases a with
  | none => exact Or.inl rfl
  | some i =>
    cases b with
    | none => exact Or.inl rfl
    | some j =>
      rw [h3_pb_some_some]
      simp only [paley, of_apply]
      by_cases hij : i = j
      · subst hij
        right
        simp
      · rw [ite_eq_right hij, sub_zero]
        exact quadraticChar_dichotomy (sub_ne_zero.mpr hij)

lemma h3_bordered_mul (ht : t % 4 = 3) :
    paleyBordered t * (paleyBordered t)ᵀ =
      ((t : ℤ) + 1) • (1 : Matrix (Option (ZMod t)) (Option (ZMod t)) ℤ) := by
  ext a b
  rw [mul_apply, Fintype.sum_option, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [transpose_apply]
  cases a with
  | none =>
    cases b with
    | none =>
      simp only [h3_pb_none, mul_one, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul, ↓reduceIte]
      ring
    | some j =>
      simp only [h3_pb_none, h3_pb_some_none, h3_pb_some_some, one_mul]
      rw [h3_row_sum ht j, ite_eq_right (Option.some_ne_none j).symm]
      ring
  | some i =>
    cases b with
    | none =>
      simp only [h3_pb_none, h3_pb_some_none, h3_pb_some_some, mul_one]
      rw [h3_row_sum ht i, ite_eq_right (Option.some_ne_none i)]
      ring
    | some j =>
      simp only [h3_pb_some_none, h3_pb_some_some, one_mul]
      rw [h3_inner_entry ht i j]
      by_cases hij : i = j
      · rw [ite_eq_left hij, ite_eq_left (congrArg some hij)]
        ring
      · rw [ite_eq_right hij, ite_eq_right (fun h => hij (Option.some_injective _ h))]
        ring

lemma h3_bordered_even (ht : t % 4 = 3) (a : Option (ZMod t)) :
    Even (univ.filter (fun b => paleyBordered t a b = -1)).card := by
  have hsum : ∑ b, paleyBordered t a b = ((t : ℤ) + 1) * (if a = none then 1 else 0) := by
    have h := congrArg (fun M : Matrix (Option (ZMod t)) (Option (ZMod t)) ℤ => M a none)
      (h3_bordered_mul ht)
    simp only [mul_apply, transpose_apply, h3_pb_none, mul_one, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul] at h
    exact h
  have hrw : ∑ b, paleyBordered t a b =
      ∑ b, (if paleyBordered t a b = -1 then (-1 : ℤ) else 1) := by
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rcases h3_bordered_pm a b with h | h <;> simp [h]
  rw [hrw, h3_sum_pm, Fintype.card_option, ZMod.card] at hsum
  rw [Nat.even_iff]
  cases a with
  | none =>
    rw [ite_eq_left rfl] at hsum
    push_cast at hsum
    omega
  | some i =>
    rw [ite_eq_right (Option.some_ne_none i)] at hsum
    push_cast at hsum
    omega

theorem sec7_paley_bordered_proved (t : ℕ) [Fact t.Prime] (ht : t % 4 = 3) :
    (∀ a b, paleyBordered t a b = 1 ∨ paleyBordered t a b = -1) ∧
      (∀ a, paleyBordered t a none = 1) ∧
      paleyBordered t * (paleyBordered t)ᵀ =
        ((t : ℤ) + 1) • (1 : Matrix (Option (ZMod t)) (Option (ZMod t)) ℤ) ∧
      ∀ a, Even (univ.filter (fun b => paleyBordered t a b = -1)).card := by
  refine ⟨h3_bordered_pm, fun a => ?_, h3_bordered_mul ht, h3_bordered_even ht⟩
  cases a with
  | none => rfl
  | some i => rfl

end PaleyMatrix

/-! ## The Fermat form of the test `U` -/

lemma h3_two_ne_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp h')

/-- Over `𝔽_p` with `p ∣ m`: `∑_i (-1)^{x_i + y_i} = -2 d(x, y)`. -/
lemma h3_sign_sum (p m : ℕ) [Fact p.Prime] (hpm : p ∣ m) (x y : Fin m → Bool) :
    ∑ i, (if x i = y i then (1 : ZMod p) else -1) = -2 * (hammingDist x y : ZMod p) := by
  have h1 : ∀ i, (if x i = y i then (1 : ZMod p) else -1) = if x i ≠ y i then -1 else 1 := by
    intro i
    by_cases h : x i = y i <;> simp [h]
  rw [Finset.sum_congr rfl (fun i _ => h1 i), h3_sum_pm, Fintype.card_fin,
    (ZMod.natCast_eq_zero_iff m p).mpr hpm, hammingDist]
  ring

theorem sec7_U_entry_proved (p m : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hpm : p ∣ m)
    (x y : Fin m → Bool) :
    1 - (∑ i, (if x i = y i then (1 : ZMod p) else -1)) ^ (p - 1) =
      if p ∣ hammingDist x y then 1 else 0 := by
  rw [h3_sign_sum p m hpm x y]
  have hp1 : p - 1 ≠ 0 := by
    have := (Fact.out : p.Prime).two_le
    omega
  split_ifs with hd
  · rw [(ZMod.natCast_eq_zero_iff _ p).mpr hd, mul_zero, zero_pow hp1, sub_zero]
  · have hd' : (hammingDist x y : ZMod p) ≠ 0 := fun h => hd ((ZMod.natCast_eq_zero_iff _ p).mp h)
    rw [ZMod.pow_card_sub_one_eq_one
      (mul_ne_zero (neg_ne_zero.mpr (h3_two_ne_zero p hp2)) hd'), sub_self]

end ShannonAttain
