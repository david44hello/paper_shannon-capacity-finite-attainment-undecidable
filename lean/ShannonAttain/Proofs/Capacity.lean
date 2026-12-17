-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Proofs.Maximum
import Mathlib.Tactic.Linarith

namespace ShannonAttain
public section

variable {V : Type*} [Fintype V]

theorem root_upper (G : SimpleGraph V) (Q : ℕ)
    (h : ∀ n, 1 ≤ n → alpha G n ≤ Q ^ n) (k : ℕ) :
    (alpha G (k+1) : ℝ) ^ ((1:ℝ) / ((k : ℝ)+1)) ≤ Q := by
  rw [one_div, ← Nat.cast_succ]
  have hup : (alpha G (k+1) : ℝ) ≤ (Q : ℝ) ^ (k+1) := by exact_mod_cast h _ (Nat.succ_pos k)
  exact (Real.rpow_le_rpow (by positivity) hup (by positivity)).trans_eq
    (Real.pow_rpow_inv_natCast (by positivity) (Nat.succ_ne_zero k))

theorem sec1_theta_le_rank_proved {F : Type*} [Field F] {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (M : Matrix V V F) (hM : IsFitting G M) :
    theta G ≤ M.rank := by
  exact ciSup_le (root_upper G M.rank (fun n _ ↦ alpha_le_fit G n hM))

theorem alpha_le_theta_pow (G : SimpleGraph V) (Q : ℕ)
    (h : ∀ n, 1 ≤ n → alpha G n ≤ Q ^ n) {n : ℕ} (hn : 1 ≤ n) :
    (alpha G n : ℝ) ≤ theta G ^ n := by
  cases n with
  | zero => omega
  | succ k =>
    have hb : BddAbove (Set.range (fun k : ℕ ↦
        (alpha G (k+1) : ℝ) ^ ((1:ℝ) / ((k : ℝ)+1)))) :=
      ⟨(Q : ℝ), by rintro _ ⟨j, rfl⟩; exact root_upper G Q h j⟩
    have hk := le_ciSup hb k
    rw [one_div, ← Nat.cast_succ] at hk
    have he := pow_le_pow_left₀ (by positivity) hk (k+1)
    rwa [Real.rpow_inv_natCast_pow (by positivity) (Nat.succ_ne_zero k)] at he

/-- A constant fraction of the full power already suffices to force the
capacity. Here the uniform fraction is at least one half. -/
theorem sec6_theta_eq_of_bounds_proved {V : Type*} [Fintype V] (G : SimpleGraph V) (Q' C : ℕ)
    (hC : 2 ≤ C)
    (hb : ∀ n, 1 ≤ n → (1 - ((C : ℝ) ^ n)⁻¹) * (Q' : ℝ) ^ n ≤ (alpha G n : ℝ) ∧
      alpha G n ≤ Q' ^ n) :
    theta G = Q' := by
  have hu := fun n hn ↦ (hb n hn).2
  refine le_antisymm (ciSup_le (root_upper G Q' hu)) ?_
  have ht : 0 ≤ theta G := by
    have ht1 := alpha_le_theta_pow G Q' hu (n := 1) le_rfl
    rw [pow_one] at ht1
    exact (Nat.cast_nonneg _).trans ht1
  by_contra! hlt
  have hp : 0 < (Q' : ℝ) := ht.trans_lt hlt
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1 / 2)
    ((div_lt_one hp).mpr hlt)
  have hn1 : 1 ≤ n := by
    cases n
    · norm_num at hn
    · omega
  have hC2 : (2:ℝ) ≤ C := by exact_mod_cast hC
  have hc : (2:ℝ) ≤ (C:ℝ) ^ n := hC2.trans
    (le_self_pow₀ (by linarith) (Nat.ne_of_gt hn1))
  have hi : ((C:ℝ)^n)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hc
  rw [div_pow, div_lt_iff₀ (pow_pos hp _)] at hn
  exact hn.not_ge ((mul_le_mul_of_nonneg_right (by linarith : (1:ℝ)/2 ≤ 1 - ((C:ℝ)^n)⁻¹)
    (pow_pos hp _).le).trans ((hb n hn1).1.trans (alpha_le_theta_pow G Q' hu hn1)))

end
end ShannonAttain
