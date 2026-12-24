-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Defs.Codes
public import ShannonAttain.Defs.Ops
public import Mathlib.Computability.Halting
public import Mathlib.Computability.Reduce
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
# Elementary steps: the singleton case, Section 4, the Section 6 sums and the undecidability step

Proofs of the rows `sec4_weights_force_one`, `sec4_exponents_zero`, `sec4_counts_full`,
`sec6_pattern_sum`, `sec6_binomial_tail`, `thm1_singleton_case`, `thm1_undecidable_of_map`.
Each `<row>_proved` has the type of the official statement verbatim.
-/

@[expose] public section

namespace ShannonAttain

open Finset Matrix

/-! ## Section 3: the singleton case -/

/-- The `1 × 1` identity matrix fits `⊥` on `Unit` and has rank `1 ≤ 5`. -/
theorem h1_fitRank_unit (F : Type*) [Field F] : FitRankLE F (⊥ : SimpleGraph Unit) 5 := by
  refine ⟨1, ⟨fun x => Matrix.one_apply_eq x,
    fun x y h => absurd (Or.inl (Subsingleton.elim x y)) h⟩, ?_⟩
  rw [Matrix.rank_one, Fintype.card_unit]
  norm_num

/-- `Fin n → Unit` has a single word, so `α(K_1^{⊠ n}) = 1`. -/
theorem h1_alpha_unit (n : ℕ) : alpha (⊥ : SimpleGraph Unit) n = 1 := by
  unfold alpha
  apply le_antisymm
  · apply Finset.sup_le
    intro S _
    calc S.card ≤ Fintype.card (Fin n → Unit) := Finset.card_le_univ S
      _ = 1 := Fintype.card_unique
  · have hcode : IsCode (⊥ : SimpleGraph Unit) n
        ((Finset.univ : Finset (Fin n → Unit)) : Set (Fin n → Unit)) := by
      intro X _ Y _ hXY
      exact absurd (Subsingleton.elim X Y) hXY
    classical
    refine le_trans ?_ (Finset.le_sup (f := Finset.card) (b := Finset.univ) ?_)
    · rw [Finset.card_univ, Fintype.card_unique]
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcode⟩

theorem thm1_singleton_case_proved :
    FitRankLE (ZMod 41) (⊥ : SimpleGraph Unit) 5 ∧ FitRankLE (ZMod 83) (⊥ : SimpleGraph Unit) 5 ∧
    ∀ n, 1 ≤ n → alpha (⊥ : SimpleGraph Unit) n = 1 ∧ 1 < 5 ^ n :=
  ⟨h1_fitRank_unit _, h1_fitRank_unit _,
    fun n hn => ⟨h1_alpha_unit n, Nat.one_lt_pow (by omega) (by norm_num)⟩⟩

/-! ## Section 4: elementary steps -/

/-- `t + t⁻¹ - 2 = t⁻¹ (t - 1)^2` for `t ≠ 0`. -/
theorem h1_add_inv_sub_two {t : ℝ} (ht : t ≠ 0) : t + t⁻¹ - 2 = t⁻¹ * (t - 1) ^ 2 := by
  have h := mul_inv_cancel₀ ht
  linear_combination (2 - t) * h

theorem sec4_weights_force_one_proved {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i)
    (h1 : ∑ i, (f i)⁻¹ ≤ Fintype.card ι) (h2 : ∑ i, f i ≤ Fintype.card ι) :
    ∀ i, f i = 1 := by
  have hnn : ∀ i ∈ (univ : Finset ι), 0 ≤ f i + (f i)⁻¹ - 2 := by
    intro i _
    rw [h1_add_inv_sub_two (hf i).ne']
    exact mul_nonneg (inv_nonneg.mpr (hf i).le) (sq_nonneg _)
  have hsum : ∑ i, (f i + (f i)⁻¹ - 2) = 0 := by
    apply le_antisymm
    · rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linarith
    · exact Finset.sum_nonneg hnn
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn] at hsum
  intro i
  have hi := hsum i (mem_univ i)
  rw [h1_add_inv_sub_two (hf i).ne'] at hi
  rcases mul_eq_zero.mp hi with h | h
  · exact absurd h (inv_ne_zero (hf i).ne')
  · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
    linarith

/-- `padicValRat` turns a finite product of nonzero rationals into a sum. -/
theorem h1_padicValRat_prod {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (g : ι → ℚ)
    (hg : ∀ i ∈ s, g i ≠ 0) :
    padicValRat p (∏ i ∈ s, g i) = ∑ i ∈ s, padicValRat p (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [padicValRat.one]
  | insert a s ha ih =>
    have hgs : ∀ i ∈ s, g i ≠ 0 := fun i hi => hg i (mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValRat.mul (hg a (mem_insert_self a s)) (prod_ne_zero_iff.mpr hgs), ih hgs]

theorem sec4_exponents_zero_proved {ι : Type*} [Fintype ι] (p : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (d : ι → ℤ) (h : ∏ i, ((p i : ℚ) ^ d i) = 1) :
    ∀ i, d i = 0 := by
  intro j
  have : Fact (p j).Prime := ⟨hp j⟩
  have hne : ∀ i ∈ (univ : Finset ι), ((p i : ℚ) ^ d i) ≠ 0 :=
    fun i _ => zpow_ne_zero _ (Nat.cast_ne_zero.mpr (hp i).ne_zero)
  have hv := congrArg (padicValRat (p j)) h
  rw [h1_padicValRat_prod _ _ hne, padicValRat.one] at hv
  simp only [padicValRat.zpow, padicValRat.of_nat] at hv
  rw [Finset.sum_eq_single j] at hv
  · rw [padicValNat_self] at hv
    simpa using hv
  · intro i _ hij
    have : Fact (p i).Prime := ⟨hp i⟩
    rw [padicValNat_primes (fun heq => hij (hinj heq).symm)]
    simp
  · intro hj
    exact absurd (mem_univ j) hj

theorem sec4_counts_full_proved {ι : Type*} [Fintype ι] (m : ι → ℕ) (ell : ℕ)
    (hle : ∀ a, m a ≤ ell)
    (hsum : ∑ a, m a = Fintype.card ι * ell) : ∀ a, m a = ell := by
  intro a
  by_contra hne
  have hlt : ∑ b, m b < ∑ _b : ι, ell :=
    Finset.sum_lt_sum (fun i _ => hle i) ⟨a, mem_univ a, lt_of_le_of_ne (hle a) hne⟩
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
  rw [hsum] at hlt
  exact lt_irrefl _ hlt

/-! ## Section 6: the pattern sum and the binomial tail -/

theorem sec6_pattern_sum_proved (n u v b Q : ℕ) :
    ∑ j ∈ range (n + 1), n.choose j * b ^ (n - j) * (u * Q) ^ j * (v * Q) ^ (n - j) =
      (Q * (u + b * v)) ^ n := by
  have hsplit : Q * (u + b * v) = u * Q + b * (v * Q) := by ring
  rw [hsplit, add_pow]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [mul_pow, Nat.cast_id]
  ring

/-- For `n < 2 j` and `0 ≤ λ ≤ 1`: `λ^j ≤ (√λ)^n`. -/
theorem h1_pow_le_sqrt_pow {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {n j : ℕ} (hj : n < 2 * j) :
    lam ^ j ≤ Real.sqrt lam ^ n := by
  have hs0 : 0 ≤ Real.sqrt lam := Real.sqrt_nonneg lam
  have hs1 : Real.sqrt lam ≤ 1 := by simpa using Real.sqrt_le_sqrt h1
  calc lam ^ j = (Real.sqrt lam ^ 2) ^ j := by rw [Real.sq_sqrt h0]
    _ = Real.sqrt lam ^ (2 * j) := by rw [← pow_mul]
    _ ≤ Real.sqrt lam ^ n := pow_le_pow_of_le_one hs0 hs1 (by omega)

/-- One tail term is at most `C(n,j) (√λ)^n`. -/
theorem h1_tail_term_le {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {n j : ℕ} (hj : n < 2 * j) :
    (n.choose j : ℝ) * lam ^ j * (1 - lam) ^ (n - j) ≤ (n.choose j : ℝ) * Real.sqrt lam ^ n := by
  have h1l : (1 - lam) ^ (n - j) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hc : (0 : ℝ) ≤ n.choose j := Nat.cast_nonneg _
  calc (n.choose j : ℝ) * lam ^ j * (1 - lam) ^ (n - j) ≤ (n.choose j : ℝ) * lam ^ j * 1 :=
        mul_le_mul_of_nonneg_left h1l (mul_nonneg hc (pow_nonneg h0 _))
    _ ≤ (n.choose j : ℝ) * Real.sqrt lam ^ n := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left (h1_pow_le_sqrt_pow h0 h1 hj) hc

/-- `2 √λ ≤ C⁻¹` when `λ ≤ 1/(4 C^2)`. -/
theorem h1_two_sqrt_le {lam C : ℝ} (hC : 0 < C) (hlam : lam ≤ 1 / (4 * C ^ 2)) :
    2 * Real.sqrt lam ≤ C⁻¹ := by
  have hhalf : Real.sqrt lam ≤ 1 / (2 * C) := by
    rw [Real.sqrt_le_left (by positivity)]
    calc lam ≤ 1 / (4 * C ^ 2) := hlam
      _ = (1 / (2 * C)) ^ 2 := by rw [div_pow, one_pow, mul_pow]; norm_num
  calc 2 * Real.sqrt lam ≤ 2 * (1 / (2 * C)) := by linarith
    _ = C⁻¹ := by field_simp

theorem sec6_binomial_tail_proved (n : ℕ) (lam C : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hC : 0 < C)
    (hlam : lam ≤ 1 / (4 * C ^ 2)) :
    (∑ j ∈ (range (n + 1)).filter (fun j => n < 2 * j),
        (n.choose j : ℝ) * lam ^ j * (1 - lam) ^ (n - j)) ≤ 2 ^ n * Real.sqrt lam ^ n ∧
      2 ^ n * Real.sqrt lam ^ n ≤ (C ^ n)⁻¹ := by
  constructor
  · calc (∑ j ∈ (range (n + 1)).filter (fun j => n < 2 * j),
          (n.choose j : ℝ) * lam ^ j * (1 - lam) ^ (n - j))
        ≤ ∑ j ∈ (range (n + 1)).filter (fun j => n < 2 * j),
            (n.choose j : ℝ) * Real.sqrt lam ^ n :=
          Finset.sum_le_sum fun j hj => h1_tail_term_le h0 h1 (Finset.mem_filter.mp hj).2
      _ ≤ ∑ j ∈ range (n + 1), (n.choose j : ℝ) * Real.sqrt lam ^ n := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro j _ _
          exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _)
      _ = 2 ^ n * Real.sqrt lam ^ n := by
          rw [← Finset.sum_mul]
          congr 1
          exact_mod_cast Nat.sum_range_choose n
  · rw [← mul_pow, ← inv_pow]
    exact pow_le_pow_left₀ (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
      (h1_two_sqrt_le hC hlam) n

/-! ## Theorem 1, "In particular": the undecidability skeleton -/

theorem thm1_undecidable_of_map_proved {α : Type*} [Primcodable α] (P : α → Prop)
    (f : Nat.Partrec.Code → α) (hf : Computable f)
    (hP : ∀ c, P (f c) ↔ (c.eval 0).Dom) : ¬ ComputablePred P := fun hPc =>
  ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible ⟨f, hf, fun c => (hP c).symm⟩ hPc)

end ShannonAttain
