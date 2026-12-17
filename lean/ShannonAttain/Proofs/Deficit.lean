-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ShannonAttain.Amplification
public section

open Finset

/-- The tail estimate in integer arithmetic. For each discarded pattern
the factor `(2*C)^n` can be absorbed in its left positions, since there
are at least half as many such positions as the total length. -/
theorem weighted_tail (a b C n : ℕ) (hC : 2 ≤ C) (h : (2*C)^2*a ≤ a+b) :
    C^n * (∑ j ∈ range (n+1) with ¬ j ≤ n-j, n.choose j * a^j * b^(n-j)) ≤ (a+b)^n := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^n)
  rw [← mul_assoc, ← mul_pow, mul_sum]
  calc
    _ ≤ ∑ j ∈ range (n+1) with ¬ j ≤ n-j, n.choose j * (a+b)^n := by
      refine sum_le_sum fun j hj ↦ ?_
      obtain ⟨hj1,hj2⟩ := mem_filter.mp hj
      have hjn := Nat.le_of_lt_succ (mem_range.mp hj1)
      calc
        _ = n.choose j * ((2*C)^n * a^j * b^(n-j)) := by ring
        _ ≤ n.choose j * (((2*C)^2*a)^j * b^(n-j)) := by
          rw [mul_pow ((2*C)^2) a, ← pow_mul]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (pow_le_pow_right₀ (by omega : 1 ≤ 2*C) (by omega))))
        _ ≤ n.choose j * ((a+b)^j * (a+b)^(n-j)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul
          (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_left (Nat.le_add_left b a) _))
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le hjn]
    _ ≤ ∑ j ∈ range (n+1), n.choose j * (a+b)^n :=
      sum_le_sum_of_subset (filter_subset _ _)
    _ = _ := by rw [← sum_mul, Nat.sum_range_choose]

theorem lower_of_good (a b C n d : ℕ) (hC : 2 ≤ C) (h : (2*C)^2*a ≤ a+b)
    (hd : (∑ j ∈ range (n+1) with j ≤ n-j, n.choose j * a^j * b^(n-j)) ≤ d) :
    (1 - ((C:ℝ)^n)⁻¹) * ((a+b:ℕ):ℝ)^n ≤ d := by
  let f := fun j ↦ n.choose j * a^j * b^(n-j)
  have hsum : ∑ j ∈ range (n+1), f j = (a+b)^n := by
    rw [add_pow]
    exact sum_congr rfl (fun _ _ ↦ by simp only [f, Nat.cast_id]; ring)
  have hi : C^n * (a+b)^n ≤ C^n * d + (a+b)^n := by
    conv_lhs =>
      rw [← hsum, ← sum_filter_add_sum_filter_not (range (n+1)) (fun j ↦ j ≤ n-j) f, mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hd) (weighted_tail a b C n hC h)
  have hr : (C:ℝ)^n * ((a+b:ℕ):ℝ)^n ≤ (C:ℝ)^n * d + ((a+b:ℕ):ℝ)^n := by
    exact_mod_cast hi
  have hc : 0 < (C:ℝ)^n := by
    have : 0 < C := by omega
    positivity
  rw [sub_mul, one_mul, sub_le_comm, ← div_eq_inv_mul, le_div_iff₀ hc]
  linarith

end
end ShannonAttain.Amplification
