-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.BigOperators.Ring.Finset

open Matrix

namespace ShannonAttain

public section
variable {K V T I J : Type*} [Field K]
variable [Fintype T] [Fintype I] [Fintype J]

/-- A rank factorization with both factors supported on any prescribed
set of coordinates large enough to hold a basis of the column space. -/
theorem supported_factor [Fintype V] (A : Matrix V V K) (s : Finset T)
    (h : A.rank ≤ s.card) :
    ∃ L R : V → T → K,
      (∀ x y, ∑ t, L x t * R y t = A x y) ∧
      ∀ x t, t ∉ s → L x t = 0 ∧ R x t = 0 := by
  classical
  let S := Submodule.span K (Set.range A.col)
  let b := Module.finBasis K S
  let c : V → S := fun y ↦ ⟨A.col y, Submodule.subset_span (Set.mem_range_self y)⟩
  have hc : Fintype.card (Fin (Module.finrank K S)) ≤ Fintype.card (↥s) := by
    rw [Fintype.card_fin, Fintype.card_coe]
    rwa [Matrix.rank_eq_finrank_span_cols] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let f : Fin (Module.finrank K S) → T := fun i ↦ (e i).val
  have hf : Function.Injective f := fun _ _ he ↦ e.injective (Subtype.ext he)
  let L : V → T → K := fun x ↦ Function.extend f (fun i ↦ (b i).val x) 0
  let R : V → T → K := fun y ↦ Function.extend f (fun i ↦ b.repr (c y) i) 0
  refine ⟨L, R, ?_, ?_⟩
  · intro x y
    have hs := congrArg (fun v : S ↦ v.val x) (b.sum_repr (c y))
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul] at hs
    refine Eq.trans ?_ hs
    symm
    refine Fintype.sum_of_injective f hf _ _ ?_ ?_
    · intro t ht
      simp [L, Function.extend_apply' _ _ _ ht]
    · intro i
      simp [L, R, hf.extend_apply, mul_comm]
  · intro x t ht
    have hn : ¬ ∃ i, f i = t := by
      rintro ⟨i, rfl⟩
      exact ht (e i).property
    simp [L, R, Function.extend_apply' _ _ _ hn]

/-- Tensoring the local factorizations gives an identity matrix on the
message set. Each position may have its own alphabet and dimension. -/
theorem tensor_bound {D : J → Type*} [∀ j, Fintype (D j)]
    (L R : I → (j : J) → D j → K)
    (hd : ∀ x j, ∑ t, L x j t * R x j t = 1)
    (hs : ∀ x y, x ≠ y → ∃ j, ∑ t, L x j t * R y j t = 0) :
    Fintype.card I ≤ ∏ j, Fintype.card (D j) := by
  classical
  let A : Matrix I ((j : J) → D j) K := .of fun x p ↦ ∏ j, L x j (p j)
  let B : Matrix ((j : J) → D j) I K := .of fun p y ↦ ∏ j, R y j (p j)
  have hab : A * B = 1 := by
    ext x y
    simp only [Matrix.mul_apply, A, B, Matrix.of_apply, ← Finset.prod_mul_distrib,
      Matrix.one_apply]
    rw [← Fintype.prod_sum (fun j t ↦ L x j t * R y j t)]
    split
    · subst y
      simp [hd]
    · rename_i hne
      obtain ⟨j, hj⟩ := hs x y hne
      exact Finset.prod_eq_zero (Finset.mem_univ j) hj
  calc
    Fintype.card I = (A * B).rank := by rw [hab, Matrix.rank_one]
    _ ≤ A.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card ((j : J) → D j) := Matrix.rank_le_card_width A
    _ = _ := Fintype.card_pi

end
end ShannonAttain
