-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Defs.Codes
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.NormNum.Prime

/-!
# Section 7: the numerics

Proofs of the rows `sec7_primes`, `sec7_length_radius`, `sec7_A0_card_bound`, `sec7_greedy_ineq`,
`sec7_entropy_values` and `sec7_ball_entropy`.
-/

public section

namespace ShannonAttain

open Finset Matrix

/-! ## Primes and the radius -/

theorem sec7_primes_proved :
    (∀ p ∈ ({41, 53, 71, 83} : Finset ℕ), p.Prime ∧ (4 * p - 1).Prime ∧ (4 * p - 1) % 4 = 3) ∧
      (4 * 41 - 1, 4 * 53 - 1, 4 * 71 - 1, 4 * 83 - 1) = (163, 211, 283, 331) := by
  refine ⟨?_, by norm_num⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num

theorem sec7_length_radius_proved : 83 * 41 = 3403 ∧ (2 : ℚ) / 83 + 2 / 41 < 4 / 41 := by
  norm_num

/-! ## The binomial bound on `|A_0|` -/

/-- For `i ≤ p`, `1 ≤ 2^p (1/2)^i`. -/
theorem h2_one_le_two_pow_mul_half_pow {p i : ℕ} (hi : i ≤ p) :
    (1 : ℝ) ≤ 2 ^ p * (1 / 2 : ℝ) ^ i := by
  rw [← Nat.sub_add_cancel hi, pow_add, mul_assoc, ← mul_pow]
  norm_num
  exact one_le_pow₀ (by norm_num)

theorem sec7_A0_card_bound_proved (p : ℕ) :
    (∑ i ∈ range (p + 1), ((4 * p).choose i : ℝ)) ≤ (81 / 8 : ℝ) ^ p := by
  have key : ∀ i ∈ range (p + 1), ((4 * p).choose i : ℝ) ≤
      2 ^ p * ((1 / 2 : ℝ) ^ i * 1 ^ (4 * p - i) * ((4 * p).choose i : ℝ)) := by
    intro i hi
    have hi' : i ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := h2_one_le_two_pow_mul_half_pow (p := p) hi'
    have h0 : (0 : ℝ) ≤ (4 * p).choose i := Nat.cast_nonneg _
    calc ((4 * p).choose i : ℝ) = 1 * ((4 * p).choose i : ℝ) := (one_mul _).symm
      _ ≤ (2 ^ p * (1 / 2 : ℝ) ^ i) * ((4 * p).choose i : ℝ) := mul_le_mul_of_nonneg_right h1 h0
      _ = _ := by ring
  calc (∑ i ∈ range (p + 1), ((4 * p).choose i : ℝ))
      ≤ ∑ i ∈ range (p + 1), 2 ^ p * ((1 / 2 : ℝ) ^ i * 1 ^ (4 * p - i) *
          ((4 * p).choose i : ℝ)) := Finset.sum_le_sum key
    _ ≤ ∑ i ∈ range (4 * p + 1), 2 ^ p * ((1 / 2 : ℝ) ^ i * 1 ^ (4 * p - i) *
          ((4 * p).choose i : ℝ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        intros
        positivity
    _ = 2 ^ p * (1 / 2 + 1 : ℝ) ^ (4 * p) := by rw [← Finset.mul_sum, add_pow]
    _ = (81 / 8 : ℝ) ^ p := by rw [pow_mul, ← mul_pow]; norm_num

/-! ## The greedy inequality -/

theorem sec7_greedy_ineq_proved (p : ℕ) (hp : 41 ≤ p) :
    2 * (81 / 8 : ℝ) ^ p * (4 * p : ℝ) ^ 2 < 2 ^ (4 * p - 2) := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hexp : 4 * (n + 1) - 2 = (4 * n - 2) + 4 := by omega
    rw [hexp, pow_add (2 : ℝ) (4 * n - 2) 4, pow_succ (81 / 8 : ℝ) n]
    have hn' : (41 : ℝ) ≤ n := by exact_mod_cast hn
    have hq : (81 / 8 : ℝ) * ((n : ℝ) + 1) ^ 2 ≤ 16 * (n : ℝ) ^ 2 := by nlinarith
    have hA : (0 : ℝ) ≤ (81 / 8 : ℝ) ^ n := by positivity
    have hprod := mul_le_mul_of_nonneg_left hq hA
    push_cast
    nlinarith

/-! ## The two entropy values -/

/-- The binary entropy in the `-p log p - (1-p) log (1-p)` form. -/
theorem h2_binEntropy_eq (p : ℝ) :
    Real.binEntropy p = -p * Real.log p - (1 - p) * Real.log (1 - p) := by
  simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  ring

/-- `log (41/32) ≤ 9/32`. -/
theorem h2_log_41_32 : Real.log (41 / 32 : ℝ) ≤ 9 / 32 := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 41 / 32 by norm_num)
  linarith

theorem sec7_entropy_values_proved :
    Real.binEntropy (4 / 41) / Real.log 2 < 1 / 2 ∧
      Real.binEntropy (1 / 41) / Real.log 2 < 1 / 5 := by
  have hl := Real.log_two_gt_d9
  have hl0 : 0 < Real.log 2 := by linarith
  have b32 := h2_log_41_32
  constructor
  · have h1 : -Real.log (4 / 41 : ℝ) ≤ 9 / 32 + 3 * Real.log 2 := by
      rw [← Real.log_inv, show ((4 : ℝ) / 41)⁻¹ = (41 / 32) * 2 ^ 3 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      push_cast
      linarith
    have h2 : -Real.log (1 - 4 / 41 : ℝ) ≤ 4 / 37 := by
      rw [← Real.log_inv, show (1 - (4 : ℝ) / 41)⁻¹ = 41 / 37 by norm_num]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 41 / 37 by norm_num)
      linarith
    rw [div_lt_iff₀ hl0, h2_binEntropy_eq]
    norm_num at hl ⊢
    linarith
  · have h1 : -Real.log (1 / 41 : ℝ) ≤ 9 / 32 + 5 * Real.log 2 := by
      rw [← Real.log_inv, show ((1 : ℝ) / 41)⁻¹ = (41 / 32) * 2 ^ 5 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      push_cast
      linarith
    have h2 : -Real.log (1 - 1 / 41 : ℝ) ≤ 1 / 40 := by
      rw [← Real.log_inv, show (1 - (1 : ℝ) / 41)⁻¹ = 41 / 40 by norm_num]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 41 / 40 by norm_num)
      linarith
    rw [div_lt_iff₀ hl0, h2_binEntropy_eq]
    norm_num at hl ⊢
    linarith

/-! ## The binomial tail (Chernoff weighting) -/

/-- `t^i (1-t)^(m-i)` as an exponential. -/
theorem h2_pow_mul_pow_eq_exp {t : ℝ} (ht0 : 0 < t) (hs0 : 0 < 1 - t) {m i : ℕ} (him : i ≤ m) :
    t ^ i * (1 - t) ^ (m - i) =
      Real.exp ((i : ℝ) * Real.log t + ((m : ℝ) - i) * Real.log (1 - t)) := by
  have hc : ((m - i : ℕ) : ℝ) = (m : ℝ) - i := Nat.cast_sub him
  rw [Real.exp_add, ← hc, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log ht0, Real.exp_log hs0]

/-- `2^(m H_2(t)) = exp (m H(t))` with `H` in nats. -/
theorem h2_two_rpow_eq (m : ℕ) (t : ℝ) :
    (2 : ℝ) ^ ((m : ℝ) * (Real.binEntropy t / Real.log 2)) =
      Real.exp (-((m : ℝ) * t * Real.log t + ((m : ℝ) - m * t) * Real.log (1 - t))) := by
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [Real.rpow_def_of_pos (by norm_num)]
  congr 1
  rw [mul_comm (Real.log 2), mul_assoc, div_mul_cancel₀ _ hl2, h2_binEntropy_eq]
  ring

theorem sec7_ball_entropy_proved (m : ℕ) (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 1 / 2) :
    (∑ i ∈ (range (m + 1)).filter (fun i : ℕ => (i : ℝ) ≤ m * t), (m.choose i : ℝ)) ≤
      (2 : ℝ) ^ ((m : ℝ) * (Real.binEntropy t / Real.log 2)) := by
  have hs0 : 0 < 1 - t := by linarith
  have hlog : Real.log t ≤ Real.log (1 - t) := Real.log_le_log ht0 (by linarith)
  obtain ⟨c, hc⟩ : ∃ c : ℝ,
      c = (m : ℝ) * t * Real.log t + ((m : ℝ) - m * t) * Real.log (1 - t) := ⟨_, rfl⟩
  have hterm : ∀ i ∈ (range (m + 1)).filter (fun i : ℕ => (i : ℝ) ≤ m * t),
      Real.exp c ≤ t ^ i * (1 - t) ^ (m - i) := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨him, hit⟩ := hi
    rw [h2_pow_mul_pow_eq_exp ht0 hs0 (by omega : i ≤ m)]
    apply Real.exp_le_exp.mpr
    rw [hc]
    have h1 : 0 ≤ (m : ℝ) * t - i := by linarith
    nlinarith [mul_nonneg h1 (sub_nonneg.mpr hlog)]
  have hsum1 : (∑ i ∈ (range (m + 1)).filter (fun i : ℕ => (i : ℝ) ≤ m * t),
      (m.choose i : ℝ)) * Real.exp c ≤ 1 := by
    rw [Finset.sum_mul]
    calc ∑ i ∈ (range (m + 1)).filter (fun i : ℕ => (i : ℝ) ≤ m * t),
          (m.choose i : ℝ) * Real.exp c
        ≤ ∑ i ∈ (range (m + 1)).filter (fun i : ℕ => (i : ℝ) ≤ m * t),
            t ^ i * (1 - t) ^ (m - i) * (m.choose i : ℝ) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (hterm i hi) (Nat.cast_nonneg _)
      _ ≤ ∑ i ∈ range (m + 1), t ^ i * (1 - t) ^ (m - i) * (m.choose i : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro i _ _
          exact mul_nonneg (mul_nonneg (pow_nonneg ht0.le _) (pow_nonneg hs0.le _))
            (Nat.cast_nonneg _)
      _ = (t + (1 - t)) ^ m := (add_pow t (1 - t) m).symm
      _ = 1 := by simp
  rw [h2_two_rpow_eq, ← hc, Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos c)]
  exact hsum1

end ShannonAttain
