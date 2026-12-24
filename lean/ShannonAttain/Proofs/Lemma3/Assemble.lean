-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Defs.Core
public import ShannonAttain.Proofs.TwoPrimes
public import ShannonAttain.Proofs.Lemma3.RealPrime
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Nat.Log

/-!
# Section 7 (Assembly of Lemma 3): 20 Ordered Field Pairs and Computable Bit-Encoding

1. `exists_base_switchData`: constructs a single fixed `base : SwitchData` satisfying
   `base.Valid 2` (for one bit `z : Fin 2`) by tensoring the 20 ordered pairs of distinct fields
   from `{𝔽_41, 𝔽_53, 𝔽_71, 𝔽_83, ℝ}` using `TwoPrimes.with_sizes` (12 prime-prime pairs) and
   `RealPrime.lemma3_prime_real` (8 prime-real and real-prime pairs).
2. `tensorPowRestrict`: computably forms the `b`-fold Kronecker power of a fixed `SwitchData`
   (with `b = Nat.clog 2 nZ`, so `nZ ≤ 2^b`) restricted to `Fin nZ`, yielding a `Computable`
   function `f : ℕ → SwitchData` proving `lemma3_switch_proved`.
-/

namespace ShannonAttain.Lemma3
@[expose] public section

open Finset Matrix TwoPrimes RealPrime
open scoped Kronecker

/-! ## Helper: one-bit pair factors over all 20 ordered distinct pairs of fields -/

structure BitFactor where
  R : ℕ
  R_pos : 0 < R
  o41 : Matrix (Bool × Fin R) (Bool × Fin R) (ZMod 41)
  i41 : Matrix (Bool × Fin R) (Bool × Fin R) (ZMod 41)
  o53 : Matrix (Bool × Fin R) (Bool × Fin R) (ZMod 53)
  i53 : Matrix (Bool × Fin R) (Bool × Fin R) (ZMod 53)
  o71 : Matrix (Bool × Fin R) (Bool × Fin R) (ZMod 71)
  i71 : Matrix (Bool × Fin R) (Bool × Fin R) (ZMod 71)
  o83 : Matrix (Bool × Fin R) (Bool × Fin R) (ZMod 83)
  i83 : Matrix (Bool × Fin R) (Bool × Fin R) (ZMod 83)
  oQ : Matrix (Bool × Fin R) (Bool × Fin R) ℚ
  iQ : Matrix (Bool × Fin R) (Bool × Fin R) ℚ
  symm : o41.IsSymm ∧ i41.IsSymm ∧ o53.IsSymm ∧ i53.IsSymm ∧
         o71.IsSymm ∧ i71.IsSymm ∧ o83.IsSymm ∧ i83.IsSymm ∧
         oQ.IsSymm ∧ iQ.IsSymm
  diag : ∀ x, o41 x x = 1 ∧ i41 x x = 1 ∧ o53 x x = 1 ∧ i53 x x = 1 ∧
              o71 x x = 1 ∧ i71 x x = 1 ∧ o83 x x = 1 ∧ i83 x x = 1 ∧
              oQ x x = 1 ∧ iQ x x = 1
  ranks : o41.rank * i41.rank ≤ R ∧ o53.rank * i53.rank ≤ R ∧
          o71.rank * i71.rank ≤ R ∧ o83.rank * i83.rank ≤ R ∧
          (oQ.map (Rat.cast : ℚ → ℝ)).rank * (iQ.map (Rat.cast : ℚ → ℝ)).rank ≤ R
  psd : (oQ.map (Rat.cast : ℚ → ℝ)).PosSemidef ∧ (iQ.map (Rat.cast : ℚ → ℝ)).PosSemidef

def BitFactor.outP (F : BitFactor) (k : Fin 5) (x y : Bool × Fin F.R) : Prop :=
  match k with
  | ⟨0, _⟩ => F.o41 x y ≠ 0
  | ⟨1, _⟩ => F.o53 x y ≠ 0
  | ⟨2, _⟩ => F.o71 x y ≠ 0
  | ⟨3, _⟩ => F.o83 x y ≠ 0
  | ⟨4, _⟩ => F.oQ x y ≠ 0

def BitFactor.incP (F : BitFactor) (k : Fin 5) (x y : Bool × Fin F.R) : Prop :=
  match k with
  | ⟨0, _⟩ => F.i41 x y ≠ 0
  | ⟨1, _⟩ => F.i53 x y ≠ 0
  | ⟨2, _⟩ => F.i71 x y ≠ 0
  | ⟨3, _⟩ => F.i83 x y ≠ 0
  | ⟨4, _⟩ => F.iQ x y ≠ 0

/-- Trivial all-1s `BitFactor` with `R = 1` (rank 1 over every field, PSD over `ℝ`). -/
def BitFactor.one : BitFactor where
  R := 1
  R_pos := by decide
  o41 := Matrix.of fun _ _ => 1
  i41 := Matrix.of fun _ _ => 1
  o53 := Matrix.of fun _ _ => 1
  i53 := Matrix.of fun _ _ => 1
  o71 := Matrix.of fun _ _ => 1
  i71 := Matrix.of fun _ _ => 1
  o83 := Matrix.of fun _ _ => 1
  i83 := Matrix.of fun _ _ => 1
  oQ := Matrix.of fun _ _ => 1
  iQ := Matrix.of fun _ _ => 1
  symm := by
    have hs : ∀ {K : Type} [One K], (Matrix.of fun (_ _ : Bool × Fin 1) => (1 : K)).IsSymm :=
      fun {_} _ => Matrix.IsSymm.ext fun _ _ => rfl
    exact ⟨hs, hs, hs, hs, hs, hs, hs, hs, hs, hs⟩
  diag := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  ranks := by
    have hr : ∀ {K : Type} [Field K],
        (Matrix.of fun (_ _ : Bool × Fin 1) => (1 : K)).rank ≤ 1 := by
      intro K _
      let u : Matrix (Bool × Fin 1) (Fin 1) K := Matrix.of fun _ _ => 1
      let v : Matrix (Fin 1) (Bool × Fin 1) K := Matrix.of fun _ _ => 1
      have huv : Matrix.of (fun (_ _ : Bool × Fin 1) => (1 : K)) = u * v := by
        ext x y; simp [u, v, Matrix.mul_apply]
      rw [huv]
      exact (rank_mul_le_left u v).trans ((rank_le_card_width u).trans (by simp))
    have hmap : (Matrix.of fun (_ _ : Bool × Fin 1) => (1 : ℚ)).map (Rat.cast : ℚ → ℝ) =
        Matrix.of fun (_ _ : Bool × Fin 1) => (1 : ℝ) := by ext x y; simp
    refine ⟨by simpa using Nat.mul_le_mul (hr (K := ZMod 41)) (hr (K := ZMod 41)),
            by simpa using Nat.mul_le_mul (hr (K := ZMod 53)) (hr (K := ZMod 53)),
            by simpa using Nat.mul_le_mul (hr (K := ZMod 71)) (hr (K := ZMod 71)),
            by simpa using Nat.mul_le_mul (hr (K := ZMod 83)) (hr (K := ZMod 83)), ?_⟩
    rw [hmap]
    simpa using Nat.mul_le_mul (hr (K := ℝ)) (hr (K := ℝ))
  psd := by
    have hmap : (Matrix.of fun (_ _ : Bool × Fin 1) => (1 : ℚ)).map (Rat.cast : ℚ → ℝ) =
        Matrix.of fun (_ _ : Bool × Fin 1) => (1 : ℝ) := by ext x y; simp
    have hp : (Matrix.of fun (_ _ : Bool × Fin 1) => (1 : ℝ)).PosSemidef := by
      let u : Matrix (Fin 1) (Bool × Fin 1) ℝ := Matrix.of fun _ _ => 1
      have hu : Matrix.of (fun (_ _ : Bool × Fin 1) => (1 : ℝ)) = uᴴ * u := by
        ext x y; simp [u, Matrix.mul_apply]
      rw [hu]
      exact Matrix.posSemidef_conjTranspose_mul_self u
    rw [hmap]
    exact ⟨hp, hp⟩

/-- Kronecker product of two `BitFactor`s on the same bit `z : Bool`. -/
noncomputable def BitFactor.mul (F G : BitFactor) : BitFactor := by
  let R := F.R * G.R
  let e : Fin R ≃ Fin F.R × Fin G.R := finProdFinEquiv.symm
  let prodM : ∀ {K : Type} [CommRing K],
      Matrix (Bool × Fin F.R) (Bool × Fin F.R) K →
      Matrix (Bool × Fin G.R) (Bool × Fin G.R) K →
      Matrix (Bool × Fin R) (Bool × Fin R) K :=
    fun M N => Matrix.of fun x y => M (x.1, (e x.2).1) (y.1, (e y.2).1) *
                                    N (x.1, (e x.2).2) (y.1, (e y.2).2)
  have prodM_sub : ∀ {K : Type} [CommRing K]
      (M : Matrix (Bool × Fin F.R) (Bool × Fin F.R) K)
      (N : Matrix (Bool × Fin G.R) (Bool × Fin G.R) K),
      prodM M N = (M ⊗ₖ N).submatrix
        (fun x : Bool × Fin R => ((x.1, (e x.2).1), (x.1, (e x.2).2)))
        (fun x : Bool × Fin R => ((x.1, (e x.2).1), (x.1, (e x.2).2))) := by
    intro K _ M N; ext x y; rfl
  have prodM_symm : ∀ {K : Type} [CommRing K]
      {M : Matrix (Bool × Fin F.R) (Bool × Fin F.R) K}
      {N : Matrix (Bool × Fin G.R) (Bool × Fin G.R) K},
      M.IsSymm → N.IsSymm → (prodM M N).IsSymm := by
    intro K _ M N hM hN
    apply Matrix.IsSymm.ext; intro x y
    simp only [prodM, Matrix.of_apply]; rw [hM.apply, hN.apply]
  have prodM_diag : ∀ {K : Type} [CommRing K]
      {M : Matrix (Bool × Fin F.R) (Bool × Fin F.R) K}
      {N : Matrix (Bool × Fin G.R) (Bool × Fin G.R) K},
      (∀ x, M x x = 1) → (∀ y, N y y = 1) → ∀ x, prodM M N x x = 1 := by
    intro K _ M N hM hN x; simp only [prodM, Matrix.of_apply, hM, hN, mul_one]
  have prodM_rank : ∀ {K : Type} [Field K]
      (M : Matrix (Bool × Fin F.R) (Bool × Fin F.R) K)
      (N : Matrix (Bool × Fin G.R) (Bool × Fin G.R) K),
      (prodM M N).rank ≤ M.rank * N.rank := by
    intro K _ M N; rw [prodM_sub]
    exact (Matrix.rank_submatrix_le _ _ _).trans (rank_kronecker_le M N)
  have prodM_map : ∀ (M : Matrix (Bool × Fin F.R) (Bool × Fin F.R) ℚ)
      (N : Matrix (Bool × Fin G.R) (Bool × Fin G.R) ℚ),
      (prodM M N).map (Rat.cast : ℚ → ℝ) = prodM (M.map Rat.cast) (N.map Rat.cast) := by
    intro M N; ext x y; simp [prodM]
  refine
    { R := R
      R_pos := Nat.mul_pos F.R_pos G.R_pos
      o41 := prodM F.o41 G.o41, i41 := prodM F.i41 G.i41
      o53 := prodM F.o53 G.o53, i53 := prodM F.i53 G.i53
      o71 := prodM F.o71 G.o71, i71 := prodM F.i71 G.i71
      o83 := prodM F.o83 G.o83, i83 := prodM F.i83 G.i83
      oQ := prodM F.oQ G.oQ, iQ := prodM F.iQ G.iQ
      symm := ⟨prodM_symm F.symm.1 G.symm.1, prodM_symm F.symm.2.1 G.symm.2.1,
               prodM_symm F.symm.2.2.1 G.symm.2.2.1, prodM_symm F.symm.2.2.2.1 G.symm.2.2.2.1,
               prodM_symm F.symm.2.2.2.2.1 G.symm.2.2.2.2.1,
               prodM_symm F.symm.2.2.2.2.2.1 G.symm.2.2.2.2.2.1,
               prodM_symm F.symm.2.2.2.2.2.2.1 G.symm.2.2.2.2.2.2.1,
               prodM_symm F.symm.2.2.2.2.2.2.2.1 G.symm.2.2.2.2.2.2.2.1,
               prodM_symm F.symm.2.2.2.2.2.2.2.2.1 G.symm.2.2.2.2.2.2.2.2.1,
               prodM_symm F.symm.2.2.2.2.2.2.2.2.2 G.symm.2.2.2.2.2.2.2.2.2⟩
      diag := fun x =>
        ⟨prodM_diag (fun a => (F.diag a).1) (fun a => (G.diag a).1) x,
         prodM_diag (fun a => (F.diag a).2.1) (fun a => (G.diag a).2.1) x,
         prodM_diag (fun a => (F.diag a).2.2.1) (fun a => (G.diag a).2.2.1) x,
         prodM_diag (fun a => (F.diag a).2.2.2.1) (fun a => (G.diag a).2.2.2.1) x,
         prodM_diag (fun a => (F.diag a).2.2.2.2.1) (fun a => (G.diag a).2.2.2.2.1) x,
         prodM_diag (fun a => (F.diag a).2.2.2.2.2.1) (fun a => (G.diag a).2.2.2.2.2.1) x,
         prodM_diag (fun a => (F.diag a).2.2.2.2.2.2.1) (fun a => (G.diag a).2.2.2.2.2.2.1) x,
         prodM_diag (fun a => (F.diag a).2.2.2.2.2.2.2.1) (fun a => (G.diag a).2.2.2.2.2.2.2.1) x,
         prodM_diag (fun a => (F.diag a).2.2.2.2.2.2.2.2.1) (fun a => (G.diag a).2.2.2.2.2.2.2.2.1) x,
         prodM_diag (fun a => (F.diag a).2.2.2.2.2.2.2.2.2) (fun a => (G.diag a).2.2.2.2.2.2.2.2.2) x⟩
      ranks := ?_
      psd := ?_ }
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · calc (prodM F.o41 G.o41).rank * (prodM F.i41 G.i41).rank
          ≤ (F.o41.rank * G.o41.rank) * (F.i41.rank * G.i41.rank) :=
            Nat.mul_le_mul (prodM_rank _ _) (prodM_rank _ _)
        _ = (F.o41.rank * F.i41.rank) * (G.o41.rank * G.i41.rank) := by ring
        _ ≤ F.R * G.R := Nat.mul_le_mul F.ranks.1 G.ranks.1
    · calc (prodM F.o53 G.o53).rank * (prodM F.i53 G.i53).rank
          ≤ (F.o53.rank * G.o53.rank) * (F.i53.rank * G.i53.rank) :=
            Nat.mul_le_mul (prodM_rank _ _) (prodM_rank _ _)
        _ = (F.o53.rank * F.i53.rank) * (G.o53.rank * G.i53.rank) := by ring
        _ ≤ F.R * G.R := Nat.mul_le_mul F.ranks.2.1 G.ranks.2.1
    · calc (prodM F.o71 G.o71).rank * (prodM F.i71 G.i71).rank
          ≤ (F.o71.rank * G.o71.rank) * (F.i71.rank * G.i71.rank) :=
            Nat.mul_le_mul (prodM_rank _ _) (prodM_rank _ _)
        _ = (F.o71.rank * F.i71.rank) * (G.o71.rank * G.i71.rank) := by ring
        _ ≤ F.R * G.R := Nat.mul_le_mul F.ranks.2.2.1 G.ranks.2.2.1
    · calc (prodM F.o83 G.o83).rank * (prodM F.i83 G.i83).rank
          ≤ (F.o83.rank * G.o83.rank) * (F.i83.rank * G.i83.rank) :=
            Nat.mul_le_mul (prodM_rank _ _) (prodM_rank _ _)
        _ = (F.o83.rank * F.i83.rank) * (G.o83.rank * G.i83.rank) := by ring
        _ ≤ F.R * G.R := Nat.mul_le_mul F.ranks.2.2.2.1 G.ranks.2.2.2.1
    · rw [prodM_map, prodM_map]
      calc (prodM (F.oQ.map Rat.cast) (G.oQ.map Rat.cast)).rank *
            (prodM (F.iQ.map Rat.cast) (G.iQ.map Rat.cast)).rank
          ≤ ((F.oQ.map Rat.cast).rank * (G.oQ.map Rat.cast).rank) *
            ((F.iQ.map Rat.cast).rank * (G.iQ.map Rat.cast).rank) :=
            Nat.mul_le_mul (prodM_rank _ _) (prodM_rank _ _)
        _ = ((F.oQ.map Rat.cast).rank * (F.iQ.map Rat.cast).rank) *
            ((G.oQ.map Rat.cast).rank * (G.iQ.map Rat.cast).rank) := by ring
        _ ≤ F.R * G.R := Nat.mul_le_mul F.ranks.2.2.2.2 G.ranks.2.2.2.2
  · rw [prodM_map, prodM_map, prodM_sub, prodM_sub]
    exact ⟨(F.psd.1.kronecker G.psd.1).submatrix _, (F.psd.2.kronecker G.psd.2).submatrix _⟩

theorem BitFactor.mul_outP (F G : BitFactor) (k : Fin 5) (x y : Bool × Fin (F.mul G).R) :
    (F.mul G).outP k x y ↔
      F.outP k (x.1, (finProdFinEquiv.symm x.2).1) (y.1, (finProdFinEquiv.symm y.2).1) ∧
      G.outP k (x.1, (finProdFinEquiv.symm x.2).2) (y.1, (finProdFinEquiv.symm y.2).2) := by
  fin_cases k <;> exact mul_ne_zero_iff

theorem BitFactor.mul_incP (F G : BitFactor) (k : Fin 5) (x y : Bool × Fin (F.mul G).R) :
    (F.mul G).incP k x y ↔
      F.incP k (x.1, (finProdFinEquiv.symm x.2).1) (y.1, (finProdFinEquiv.symm y.2).1) ∧
      G.incP k (x.1, (finProdFinEquiv.symm x.2).2) (y.1, (finProdFinEquiv.symm y.2).2) := by
  fin_cases k <;> exact mul_ne_zero_iff

def eqFirstMat (K : Type*) [Zero K] [One K] (A B : ℕ) :
    Matrix (Bool × Fin A × Fin B) (Bool × Fin A × Fin B) K :=
  Matrix.of fun x y => if x.2.1 = y.2.1 then 1 else 0

def eqSecondMat (K : Type*) [Zero K] [One K] (A B : ℕ) :
    Matrix (Bool × Fin A × Fin B) (Bool × Fin A × Fin B) K :=
  Matrix.of fun x y => if x.2.2 = y.2.2 then 1 else 0

theorem eqFirstMat_rank {K : Type*} [Field K] (A B : ℕ) : (eqFirstMat K A B).rank ≤ A := by
  have hsub : eqFirstMat K A B =
      (1 : Matrix (Fin A) (Fin A) K).submatrix (fun x => x.2.1) (fun x => x.2.1) := by
    ext x y; simp [eqFirstMat, Matrix.one_apply]
  rw [hsub]
  exact (Matrix.rank_submatrix_le _ _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))

theorem eqSecondMat_rank {K : Type*} [Field K] (A B : ℕ) : (eqSecondMat K A B).rank ≤ B := by
  have hsub : eqSecondMat K A B =
      (1 : Matrix (Fin B) (Fin B) K).submatrix (fun x => x.2.2) (fun x => x.2.2) := by
    ext x y; simp [eqSecondMat, Matrix.one_apply]
  rw [hsub]
  exact (Matrix.rank_submatrix_le _ _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))

theorem eqFirstMat_psd (A B : ℕ) : ((eqFirstMat ℚ A B).map (Rat.cast : ℚ → ℝ)).PosSemidef := by
  have hsub : (eqFirstMat ℚ A B).map (Rat.cast : ℚ → ℝ) =
      (1 : Matrix (Fin A) (Fin A) ℝ).submatrix (fun x : Bool × Fin A × Fin B => x.2.1)
        (fun x : Bool × Fin A × Fin B => x.2.1) := by
    ext x y; simp only [Matrix.map_apply, eqFirstMat, Matrix.of_apply, Matrix.submatrix_apply,
      Matrix.one_apply]; split_ifs <;> simp
  rw [hsub]; exact (Matrix.PosSemidef.one (n := Fin A) (R := ℝ)).submatrix _

theorem eqSecondMat_psd (A B : ℕ) : ((eqSecondMat ℚ A B).map (Rat.cast : ℚ → ℝ)).PosSemidef := by
  have hsub : (eqSecondMat ℚ A B).map (Rat.cast : ℚ → ℝ) =
      (1 : Matrix (Fin B) (Fin B) ℝ).submatrix (fun x : Bool × Fin A × Fin B => x.2.2)
        (fun x : Bool × Fin A × Fin B => x.2.2) := by
    ext x y; simp only [Matrix.map_apply, eqSecondMat, Matrix.of_apply, Matrix.submatrix_apply,
      Matrix.one_apply]; split_ifs <;> simp
  rw [hsub]; exact (Matrix.PosSemidef.one (n := Fin B) (R := ℝ)).submatrix _

/-- Compact field type selector for the five fields of Lemma 3. -/
abbrev FieldOf : Fin 5 → Type
  | ⟨0, _⟩ => ZMod 41
  | ⟨1, _⟩ => ZMod 53
  | ⟨2, _⟩ => ZMod 71
  | ⟨3, _⟩ => ZMod 83
  | ⟨4, _⟩ => ℚ

/-- Nonzero predicate for `FieldOf k`. -/
def fieldNeZero : (k : Fin 5) → FieldOf k → Prop
  | ⟨0, _⟩, x => (x : ZMod 41) ≠ 0
  | ⟨1, _⟩, x => (x : ZMod 53) ≠ 0
  | ⟨2, _⟩, x => (x : ZMod 71) ≠ 0
  | ⟨3, _⟩, x => (x : ZMod 83) ≠ 0
  | ⟨4, _⟩, x => (x : ℚ) ≠ 0

/-- Diagonal-1, rank-bound (and PSD for `ℝ`) property of a matrix over `FieldOf k`. -/
def fieldMatGood {ι : Type} [Fintype ι] (r : ℕ) :
    (k : Fin 5) → Matrix ι ι (FieldOf k) → Prop
  | ⟨0, _⟩, M => (∀ x, M x x = (1 : ZMod 41)) ∧ M.rank ≤ r
  | ⟨1, _⟩, M => (∀ x, M x x = (1 : ZMod 53)) ∧ M.rank ≤ r
  | ⟨2, _⟩, M => (∀ x, M x x = (1 : ZMod 71)) ∧ M.rank ≤ r
  | ⟨3, _⟩, M => (∀ x, M x x = (1 : ZMod 83)) ∧ M.rank ≤ r
  | ⟨4, _⟩, M => (∀ x, M x x = (1 : ℚ)) ∧ (M.map (Rat.cast : ℚ → ℝ)).rank ≤ r ∧
                 (M.map (Rat.cast : ℚ → ℝ)).PosSemidef

/-- Uniform pair existence for every ordered distinct pair `(k₁, k₂) : Fin 5 × Fin 5`. -/
theorem exists_ordered_pair_matrices (k₁ k₂ : Fin 5) (hne : k₁ ≠ k₂) :
    ∃ (A B : ℕ)
      (P : Matrix (Bool × Fin A × Fin B) (Bool × Fin A × Fin B) (FieldOf k₁))
      (V : Matrix (Bool × Fin A × Fin B) (Bool × Fin A × Fin B) (FieldOf k₂)),
      0 < A ∧ 0 < B ∧
      (∀ x y, P x y = P y x) ∧ (∀ x y, V x y = V y x) ∧
      fieldMatGood A k₁ P ∧ fieldMatGood B k₂ V ∧
      (∀ x y, fieldNeZero k₁ (P x y) → fieldNeZero k₂ (V x y) → x = y) ∧
      (∀ z a a' b, fieldNeZero k₁ (P (z, a, b) (z, a', b)) → a = a') ∧
      (∀ z a b b', fieldNeZero k₂ (V (z, a, b) (z, a, b')) → b = b') := by
  have hp41_t : Fact (4 * 41 - 1).Prime := ⟨by norm_num⟩
  have hp53_t : Fact (4 * 53 - 1).Prime := ⟨by norm_num⟩
  have hp71_t : Fact (4 * 71 - 1).Prime := ⟨by norm_num⟩
  have hp83_t : Fact (4 * 83 - 1).Prime := ⟨by norm_num⟩
  let swapMat : ∀ {K : Type} {A B : ℕ},
      Matrix (Bool × Fin A × Fin B) (Bool × Fin A × Fin B) K →
      Matrix (Bool × Fin B × Fin A) (Bool × Fin B × Fin A) K :=
    fun M => M.submatrix (fun x => (x.1, x.2.2, x.2.1)) (fun x => (x.1, x.2.2, x.2.1))
  have doPrimePrime : ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime], 41 ≤ p → 41 ≤ q → p ≠ q →
      ∃ (A B : ℕ) (P : Matrix (Bool × Fin A × Fin B) (Bool × Fin A × Fin B) (ZMod p))
        (V : Matrix (Bool × Fin A × Fin B) (Bool × Fin A × Fin B) (ZMod q)),
        0 < A ∧ 0 < B ∧ (∀ x y, P x y = P y x) ∧ (∀ x y, V x y = V y x) ∧
        ((∀ x, P x x = 1) ∧ P.rank ≤ A) ∧ ((∀ x, V x x = 1) ∧ V.rank ≤ B) ∧
        (∀ x y, P x y ≠ 0 → V x y ≠ 0 → x = y) ∧
        (∀ z a a' b, P (z, a, b) (z, a', b) ≠ 0 → a = a') ∧
        (∀ z a b b', V (z, a, b) (z, a, b') ≠ 0 → b = b') := by
    intro p q _ _ hp hq hpq
    obtain ⟨A, B, P, V, hA, hB, sP, sV, dP, dV, rP, rV, hboth, hL, hR⟩ :=
      lemma3_two_primes_proved p q hp hq hpq
    exact ⟨A, B, P, V, hA, hB, fun x y => (sP.apply x y).symm, fun x y => (sV.apply x y).symm,
      ⟨dP, rP⟩, ⟨dV, rV⟩, hboth, hL, hR⟩
  have doPrimeReal : ∀ (p : ℕ) [Fact p.Prime] [Fact (4 * p - 1).Prime], 41 ≤ p → (4 * p - 1) % 4 = 3 →
      ∃ (A B : ℕ) (P : Matrix (Bool × Fin A × Fin B) (Bool × Fin A × Fin B) (ZMod p))
        (V : Matrix (Bool × Fin A × Fin B) (Bool × Fin A × Fin B) ℚ),
        0 < A ∧ 0 < B ∧ (∀ x y, P x y = P y x) ∧ (∀ x y, V x y = V y x) ∧
        ((∀ x, P x x = 1) ∧ P.rank ≤ A) ∧
        ((∀ x, V x x = 1) ∧ (V.map (Rat.cast : ℚ → ℝ)).rank ≤ B ∧
          (V.map (Rat.cast : ℚ → ℝ)).PosSemidef) ∧
        (∀ x y, P x y ≠ 0 → V x y ≠ 0 → x = y) ∧
        (∀ z a a' b, P (z, a, b) (z, a', b) ≠ 0 → a = a') ∧
        (∀ z a b b', V (z, a, b) (z, a, b') ≠ 0 → b = b') := by
    intro p _ _ hp ht3
    obtain ⟨A, B, P, V, hA, hB, sP, sV, dP, dV, rP, rV, psdV, hboth, hL, hR⟩ :=
      lemma3_prime_real p hp ht3
    exact ⟨A, B, P, V, hA, hB, fun x y => (sP.apply x y).symm, fun x y => (sV.apply x y).symm,
      ⟨dP, rP⟩, ⟨dV, rV, psdV⟩, hboth, hL, hR⟩
  have doRealPrime : ∀ (p : ℕ) [Fact p.Prime] [Fact (4 * p - 1).Prime], 41 ≤ p → (4 * p - 1) % 4 = 3 →
      ∃ (B A : ℕ) (V : Matrix (Bool × Fin B × Fin A) (Bool × Fin B × Fin A) ℚ)
        (P : Matrix (Bool × Fin B × Fin A) (Bool × Fin B × Fin A) (ZMod p)),
        0 < B ∧ 0 < A ∧ (∀ x y, V x y = V y x) ∧ (∀ x y, P x y = P y x) ∧
        ((∀ x, V x x = 1) ∧ (V.map (Rat.cast : ℚ → ℝ)).rank ≤ B ∧
          (V.map (Rat.cast : ℚ → ℝ)).PosSemidef) ∧
        ((∀ x, P x x = 1) ∧ P.rank ≤ A) ∧
        (∀ x y, V x y ≠ 0 → P x y ≠ 0 → x = y) ∧
        (∀ z b b' a, V (z, b, a) (z, b', a) ≠ 0 → b = b') ∧
        (∀ z b a a', P (z, b, a) (z, b, a') ≠ 0 → a = a') := by
    intro p _ _ hp ht3
    obtain ⟨A, B, P, V, hA, hB, sP, sV, dP, dV, rP, rV, psdV, hboth, hL, hR⟩ :=
      lemma3_prime_real p hp ht3
    refine ⟨B, A, swapMat V, swapMat P, hB, hA,
      fun x y => ((sV.submatrix _).apply x y).symm,
      fun x y => ((sP.submatrix _).apply x y).symm,
      ⟨fun x => dV _,
       by simpa [swapMat, Matrix.submatrix_map] using (Matrix.rank_submatrix_le (V.map Rat.cast) _ _).trans rV,
       by simpa [swapMat, Matrix.submatrix_map] using psdV.submatrix _⟩,
      ⟨fun x => dP _, (Matrix.rank_submatrix_le _ _ _).trans rP⟩,
      fun ⟨zx, bx, ax⟩ ⟨zy, by_, ay⟩ hV hP => by
        have h := hboth (zx, ax, bx) (zy, ay, by_) hP hV
        obtain ⟨rz, h2⟩ := Prod.mk.inj h
        obtain ⟨ra, rb⟩ := Prod.mk.inj h2
        rw [rz, ra, rb],
      fun z b b' a hV => hR z a b b' hV,
      fun z b a a' hP => hL z a a' b hP⟩
  fin_cases k₁ <;> fin_cases k₂
  · exact absurd rfl hne
  · exact doPrimePrime 41 53 (by decide) (by decide) (by decide)
  · exact doPrimePrime 41 71 (by decide) (by decide) (by decide)
  · exact doPrimePrime 41 83 (by decide) (by decide) (by decide)
  · exact doPrimeReal 41 (by decide) (by decide)
  · exact doPrimePrime 53 41 (by decide) (by decide) (by decide)
  · exact absurd rfl hne
  · exact doPrimePrime 53 71 (by decide) (by decide) (by decide)
  · exact doPrimePrime 53 83 (by decide) (by decide) (by decide)
  · exact doPrimeReal 53 (by decide) (by decide)
  · exact doPrimePrime 71 41 (by decide) (by decide) (by decide)
  · exact doPrimePrime 71 53 (by decide) (by decide) (by decide)
  · exact absurd rfl hne
  · exact doPrimePrime 71 83 (by decide) (by decide) (by decide)
  · exact doPrimeReal 71 (by decide) (by decide)
  · exact doPrimePrime 83 41 (by decide) (by decide) (by decide)
  · exact doPrimePrime 83 53 (by decide) (by decide) (by decide)
  · exact doPrimePrime 83 71 (by decide) (by decide) (by decide)
  · exact absurd rfl hne
  · exact doPrimeReal 83 (by decide) (by decide)
  · exact doRealPrime 41 (by decide) (by decide)
  · exact doRealPrime 53 (by decide) (by decide)
  · exact doRealPrime 71 (by decide) (by decide)
  · exact doRealPrime 83 (by decide) (by decide)
  · exact absurd rfl hne

/-- Build a single-pair `BitFactor` for any ordered distinct pair `(k₁, k₂)` of fields! -/
theorem exists_pair_bitFactor (k₁ k₂ : Fin 5) (hne : k₁ ≠ k₂) :
    ∃ F : BitFactor,
      (∀ x y, F.outP k₁ x y → F.incP k₂ x y → x.1 = y.1) ∧
      (∀ j₁ j₂ : Fin 5, ∀ z r r', F.outP j₁ (z, r) (z, r') → F.incP j₂ (z, r) (z, r') → r = r') := by
  obtain ⟨A, B, P, V, hA, hB, sP, sV, hP, hV, hboth, hL, hR⟩ :=
    exists_ordered_pair_matrices k₁ k₂ hne
  let e : Bool × Fin (A * B) ≃ Bool × Fin A × Fin B :=
    Equiv.prodCongr (Equiv.refl Bool) finProdFinEquiv.symm
  let getOut (j : Fin 5) : Matrix (Bool × Fin A × Fin B) (Bool × Fin A × Fin B) (FieldOf j) :=
    if h : j = k₁ then h ▸ P
    else match j with
      | ⟨0, _⟩ => eqFirstMat (ZMod 41) A B
      | ⟨1, _⟩ => eqFirstMat (ZMod 53) A B
      | ⟨2, _⟩ => eqFirstMat (ZMod 71) A B
      | ⟨3, _⟩ => eqFirstMat (ZMod 83) A B
      | ⟨4, _⟩ => eqFirstMat ℚ A B
  let getInc (j : Fin 5) : Matrix (Bool × Fin A × Fin B) (Bool × Fin A × Fin B) (FieldOf j) :=
    if h : j = k₂ then h ▸ V
    else match j with
      | ⟨0, _⟩ => eqSecondMat (ZMod 41) A B
      | ⟨1, _⟩ => eqSecondMat (ZMod 53) A B
      | ⟨2, _⟩ => eqSecondMat (ZMod 71) A B
      | ⟨3, _⟩ => eqSecondMat (ZMod 83) A B
      | ⟨4, _⟩ => eqSecondMat ℚ A B
  have hO_symm : ∀ j : Fin 5, ∀ x y, getOut j x y = getOut j y x := by
    intro j x y
    dsimp only [getOut]
    split_ifs with h
    · subst h; exact sP x y
    · fin_cases j <;> simp [eqFirstMat, eq_comm]
  have hI_symm : ∀ j : Fin 5, ∀ x y, getInc j x y = getInc j y x := by
    intro j x y
    dsimp only [getInc]
    split_ifs with h
    · subst h; exact sV x y
    · fin_cases j <;> simp [eqSecondMat, eq_comm]
  have hO_0 : (∀ x, getOut 0 x x = 1) ∧ (getOut 0).rank ≤ A := by
    dsimp only [getOut]; split_ifs with h
    · subst h; exact hP
    · exact ⟨fun _ => by simp [eqFirstMat], eqFirstMat_rank A B⟩
  have hO_1 : (∀ x, getOut 1 x x = 1) ∧ (getOut 1).rank ≤ A := by
    dsimp only [getOut]; split_ifs with h
    · subst h; exact hP
    · exact ⟨fun _ => by simp [eqFirstMat], eqFirstMat_rank A B⟩
  have hO_2 : (∀ x, getOut 2 x x = 1) ∧ (getOut 2).rank ≤ A := by
    dsimp only [getOut]; split_ifs with h
    · subst h; exact hP
    · exact ⟨fun _ => by simp [eqFirstMat], eqFirstMat_rank A B⟩
  have hO_3 : (∀ x, getOut 3 x x = 1) ∧ (getOut 3).rank ≤ A := by
    dsimp only [getOut]; split_ifs with h
    · subst h; exact hP
    · exact ⟨fun _ => by simp [eqFirstMat], eqFirstMat_rank A B⟩
  have hO_4 : (∀ x, getOut 4 x x = 1) ∧ ((getOut 4).map (Rat.cast : ℚ → ℝ)).rank ≤ A ∧
      ((getOut 4).map (Rat.cast : ℚ → ℝ)).PosSemidef := by
    dsimp only [getOut]; split_ifs with h
    · subst h; exact hP
    · have hmap : (eqFirstMat ℚ A B).map (Rat.cast : ℚ → ℝ) = eqFirstMat ℝ A B := by
        ext x y; simp only [Matrix.map_apply, eqFirstMat, Matrix.of_apply]; split_ifs <;> simp
      exact ⟨fun _ => by simp [eqFirstMat], by rw [hmap]; exact eqFirstMat_rank A B, eqFirstMat_psd A B⟩
  have hI_0 : (∀ x, getInc 0 x x = 1) ∧ (getInc 0).rank ≤ B := by
    dsimp only [getInc]; split_ifs with h
    · subst h; exact hV
    · exact ⟨fun _ => by simp [eqSecondMat], eqSecondMat_rank A B⟩
  have hI_1 : (∀ x, getInc 1 x x = 1) ∧ (getInc 1).rank ≤ B := by
    dsimp only [getInc]; split_ifs with h
    · subst h; exact hV
    · exact ⟨fun _ => by simp [eqSecondMat], eqSecondMat_rank A B⟩
  have hI_2 : (∀ x, getInc 2 x x = 1) ∧ (getInc 2).rank ≤ B := by
    dsimp only [getInc]; split_ifs with h
    · subst h; exact hV
    · exact ⟨fun _ => by simp [eqSecondMat], eqSecondMat_rank A B⟩
  have hI_3 : (∀ x, getInc 3 x x = 1) ∧ (getInc 3).rank ≤ B := by
    dsimp only [getInc]; split_ifs with h
    · subst h; exact hV
    · exact ⟨fun _ => by simp [eqSecondMat], eqSecondMat_rank A B⟩
  have hI_4 : (∀ x, getInc 4 x x = 1) ∧ ((getInc 4).map (Rat.cast : ℚ → ℝ)).rank ≤ B ∧
      ((getInc 4).map (Rat.cast : ℚ → ℝ)).PosSemidef := by
    dsimp only [getInc]; split_ifs with h
    · subst h; exact hV
    · have hmap : (eqSecondMat ℚ A B).map (Rat.cast : ℚ → ℝ) = eqSecondMat ℝ A B := by
        ext x y; simp only [Matrix.map_apply, eqSecondMat, Matrix.of_apply]; split_ifs <;> simp
      exact ⟨fun _ => by simp [eqSecondMat], by rw [hmap]; exact eqSecondMat_rank A B, eqSecondMat_psd A B⟩
  let F : BitFactor :=
    { R := A * B
      R_pos := Nat.mul_pos hA hB
      o41 := (getOut 0).submatrix e e, i41 := (getInc 0).submatrix e e
      o53 := (getOut 1).submatrix e e, i53 := (getInc 1).submatrix e e
      o71 := (getOut 2).submatrix e e, i71 := (getInc 2).submatrix e e
      o83 := (getOut 3).submatrix e e, i83 := (getInc 3).submatrix e e
      oQ := (getOut 4).submatrix e e, iQ := (getInc 4).submatrix e e
      symm := ⟨Matrix.IsSymm.ext fun x y => (hO_symm 0 (e x) (e y)).symm,
               Matrix.IsSymm.ext fun x y => (hI_symm 0 (e x) (e y)).symm,
               Matrix.IsSymm.ext fun x y => (hO_symm 1 (e x) (e y)).symm,
               Matrix.IsSymm.ext fun x y => (hI_symm 1 (e x) (e y)).symm,
               Matrix.IsSymm.ext fun x y => (hO_symm 2 (e x) (e y)).symm,
               Matrix.IsSymm.ext fun x y => (hI_symm 2 (e x) (e y)).symm,
               Matrix.IsSymm.ext fun x y => (hO_symm 3 (e x) (e y)).symm,
               Matrix.IsSymm.ext fun x y => (hI_symm 3 (e x) (e y)).symm,
               Matrix.IsSymm.ext fun x y => (hO_symm 4 (e x) (e y)).symm,
               Matrix.IsSymm.ext fun x y => (hI_symm 4 (e x) (e y)).symm⟩
      diag := fun x => ⟨hO_0.1 (e x), hI_0.1 (e x), hO_1.1 (e x), hI_1.1 (e x),
                        hO_2.1 (e x), hI_2.1 (e x), hO_3.1 (e x), hI_3.1 (e x),
                        hO_4.1 (e x), hI_4.1 (e x)⟩
      ranks := ⟨Nat.mul_le_mul ((Matrix.rank_submatrix_le _ _ _).trans hO_0.2)
                  ((Matrix.rank_submatrix_le _ _ _).trans hI_0.2),
                Nat.mul_le_mul ((Matrix.rank_submatrix_le _ _ _).trans hO_1.2)
                  ((Matrix.rank_submatrix_le _ _ _).trans hI_1.2),
                Nat.mul_le_mul ((Matrix.rank_submatrix_le _ _ _).trans hO_2.2)
                  ((Matrix.rank_submatrix_le _ _ _).trans hI_2.2),
                Nat.mul_le_mul ((Matrix.rank_submatrix_le _ _ _).trans hO_3.2)
                  ((Matrix.rank_submatrix_le _ _ _).trans hI_3.2),
                Nat.mul_le_mul (by simpa [Matrix.submatrix_map] using
                    (Matrix.rank_submatrix_le ((getOut 4).map (Rat.cast : ℚ → ℝ)) e e).trans hO_4.2.1)
                  (by simpa [Matrix.submatrix_map] using
                    (Matrix.rank_submatrix_le ((getInc 4).map (Rat.cast : ℚ → ℝ)) e e).trans hI_4.2.1)⟩
      psd := ⟨by simpa [Matrix.submatrix_map] using hO_4.2.2.submatrix e,
              by simpa [Matrix.submatrix_map] using hI_4.2.2.submatrix e⟩ }
  have hOut_iff : ∀ (j : Fin 5) (x y : Bool × Fin (A * B)),
      F.outP j x y ↔ fieldNeZero j (getOut j (e x) (e y)) := by
    intro j x y; fin_cases j <;> rfl
  have hInc_iff : ∀ (j : Fin 5) (x y : Bool × Fin (A * B)),
      F.incP j x y ↔ fieldNeZero j (getInc j (e x) (e y)) := by
    intro j x y; fin_cases j <;> rfl
  have hOut_k1 : ∀ x y, F.outP k₁ x y → fieldNeZero k₁ (P (e x) (e y)) := by
    intro x y h; rw [hOut_iff] at h
    fin_cases k₁ <;> simpa [getOut, fieldNeZero] using h
  have hInc_k2 : ∀ x y, F.incP k₂ x y → fieldNeZero k₂ (V (e x) (e y)) := by
    intro x y h; rw [hInc_iff] at h
    fin_cases k₂ <;> simpa [getInc, fieldNeZero] using h
  have hOut_ne : ∀ j : Fin 5, j ≠ k₁ → ∀ x y, F.outP j x y → (e x).2.1 = (e y).2.1 := by
    intro j hj x y h; rw [hOut_iff] at h
    dsimp only [getOut] at h
    rw [dite_eq_right hj] at h
    fin_cases j <;> (simp only [fieldNeZero, eqFirstMat, Matrix.of_apply] at h; by_contra hc; simp [hc] at h)
  have hInc_ne : ∀ j : Fin 5, j ≠ k₂ → ∀ x y, F.incP j x y → (e x).2.2 = (e y).2.2 := by
    intro j hj x y h; rw [hInc_iff] at h
    dsimp only [getInc] at h
    rw [dite_eq_right hj] at h
    fin_cases j <;> (simp only [fieldNeZero, eqSecondMat, Matrix.of_apply] at h; by_contra hc; simp [hc] at h)
  refine ⟨F, ?_, ?_⟩
  · intro x y ho hi
    exact congrArg Prod.fst (e.injective (hboth (e x) (e y) (hOut_k1 x y ho) (hInc_k2 x y hi)))
  · intro j₁ j₂ z r r' ho hi
    set a := (finProdFinEquiv.symm r).1; set b := (finProdFinEquiv.symm r).2
    set a' := (finProdFinEquiv.symm r').1; set b' := (finProdFinEquiv.symm r').2
    have hab : a = a' ∧ b = b' := by
      by_cases h1 : j₁ = k₁
      · subst h1
        by_cases h2 : j₂ = k₂
        · subst h2
          have heq := hboth (e (z, r)) (e (z, r')) (hOut_k1 _ _ ho) (hInc_k2 _ _ hi)
          exact ⟨congrArg (fun t => t.2.1) heq, congrArg (fun t => t.2.2) heq⟩
        · have hb : b = b' := hInc_ne j₂ h2 (z, r) (z, r') hi
          have ho' : fieldNeZero j₁ (P (z, a, b) (z, a', b')) := hOut_k1 (z, r) (z, r') ho
          rw [← hb] at ho'
          exact ⟨hL z a a' b ho', hb⟩
      · have ha : a = a' := hOut_ne j₁ h1 (z, r) (z, r') ho
        by_cases h2 : j₂ = k₂
        · subst h2
          have hi' : fieldNeZero j₂ (V (z, a, b) (z, a', b')) := hInc_k2 (z, r) (z, r') hi
          rw [← ha] at hi'
          exact ⟨ha, hR z a b b' hi'⟩
        · exact ⟨ha, hInc_ne j₂ h2 (z, r) (z, r') hi⟩
    exact finProdFinEquiv.symm.injective (Prod.ext hab.1 hab.2)

/-- Serialize a `ZMod p` matrix on `Bool × Fin R` into `MatData` matching `toPairMatrix p 2 R`. -/
def matToData {p R : ℕ} [NeZero p] (hR : 0 < R)
    (M : Matrix (Bool × Fin R) (Bool × Fin R) (ZMod p)) : MatData :=
  List.ofFn fun i : Fin (2 * R) =>
    List.ofFn fun j : Fin (2 * R) =>
      (M (decide (i.val / R = 1), ⟨i.val % R, Nat.mod_lt _ hR⟩)
         (decide (j.val / R = 1), ⟨j.val % R, Nat.mod_lt _ hR⟩)).val

/-- Serialize a `ℚ` matrix on `Bool × Fin R` into `List (List (ℤ × ℕ))` matching `toPairRatMatrix 2 R`. -/
def ratMatToData {R : ℕ} (hR : 0 < R)
    (M : Matrix (Bool × Fin R) (Bool × Fin R) ℚ) : List (List (ℤ × ℕ)) :=
  List.ofFn fun i : Fin (2 * R) =>
    List.ofFn fun j : Fin (2 * R) =>
      let q := M (decide (i.val / R = 1), ⟨i.val % R, Nat.mod_lt _ hR⟩)
                 (decide (j.val / R = 1), ⟨j.val % R, Nat.mod_lt _ hR⟩)
      (q.num, q.den)

theorem toPairMatrix_matToData {p R : ℕ} [NeZero p] (hR : 0 < R)
    (M : Matrix (Bool × Fin R) (Bool × Fin R) (ZMod p)) (x y : Fin 2 × Fin R) :
    (matToData hR M).toPairMatrix p 2 R x y =
      M (decide (x.1.val = 1), x.2) (decide (y.1.val = 1), y.2) := by
  have hx : x.1.val * R + x.2.val < 2 * R := by
    have := x.1.isLt; have := x.2.isLt; nlinarith
  have hy : y.1.val * R + y.2.val < 2 * R := by
    have := y.1.isLt; have := y.2.isLt; nlinarith
  have hdivx : (x.1.val * R + x.2.val) / R = x.1.val := by
    rw [mul_comm, Nat.mul_add_div hR, Nat.div_eq_of_lt x.2.isLt, add_zero]
  have hmodx : (x.1.val * R + x.2.val) % R = x.2.val := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt x.2.isLt]
  have hdivy : (y.1.val * R + y.2.val) / R = y.1.val := by
    rw [mul_comm, Nat.mul_add_div hR, Nat.div_eq_of_lt y.2.isLt, add_zero]
  have hmody : (y.1.val * R + y.2.val) % R = y.2.val := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt y.2.isLt]
  simp only [MatData.toPairMatrix, Matrix.of_apply, matToData,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, hx, hy, ↓reduceDIte, Option.getD_some,
    hdivx, hdivy, ZMod.natCast_zmod_val]
  congr 1
  · exact Prod.ext rfl (Fin.ext hmodx)
  · exact Prod.ext rfl (Fin.ext hmody)

theorem toPairRatMatrix_ratMatToData {R : ℕ} (hR : 0 < R)
    (M : Matrix (Bool × Fin R) (Bool × Fin R) ℚ) (x y : Fin 2 × Fin R) :
    toPairRatMatrix 2 R (ratMatToData hR M) x y =
      M (decide (x.1.val = 1), x.2) (decide (y.1.val = 1), y.2) := by
  have hx : x.1.val * R + x.2.val < 2 * R := by
    have := x.1.isLt; have := x.2.isLt; nlinarith
  have hy : y.1.val * R + y.2.val < 2 * R := by
    have := y.1.isLt; have := y.2.isLt; nlinarith
  have hdivx : (x.1.val * R + x.2.val) / R = x.1.val := by
    rw [mul_comm, Nat.mul_add_div hR, Nat.div_eq_of_lt x.2.isLt, add_zero]
  have hmodx : (x.1.val * R + x.2.val) % R = x.2.val := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt x.2.isLt]
  have hdivy : (y.1.val * R + y.2.val) / R = y.1.val := by
    rw [mul_comm, Nat.mul_add_div hR, Nat.div_eq_of_lt y.2.isLt, add_zero]
  have hmody : (y.1.val * R + y.2.val) % R = y.2.val := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt y.2.isLt]
  simp only [toPairRatMatrix, Matrix.of_apply, ratMatToData,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, hx, hy, ↓reduceDIte, Option.getD_some,
    hdivx, hdivy]
  have hq : ∀ q : ℚ, (q.num : ℚ) / (q.den : ℚ) = q := fun q => Rat.num_div_den q
  rw [hq]
  congr 1
  · exact Prod.ext rfl (Fin.ext hmodx)
  · exact Prod.ext rfl (Fin.ext hmody)

/-- Existence of a single one-bit `base : SwitchData` satisfying `base.Valid 2` (and also
strong cross-field same-bit separation `∀ j₁ j₂ z r r', outPass j₁ (z, r) (z, r') →
incPass j₂ (z, r) (z, r') → r = r'`). -/
theorem exists_base_switchData :
    ∃ base : SwitchData, base.Valid 2 ∧
      ∀ j₁ j₂ : Fin 5, ∀ z r r',
        base.outPass 2 j₁ (z, r) (z, r') → base.incPass 2 j₂ (z, r) (z, r') → r = r' := by
  classical
  let pairs : List (Fin 5 × Fin 5) :=
    (List.finRange 5).flatMap fun k₁ =>
      ((List.finRange 5).filter (fun k₂ => k₁ ≠ k₂)).map fun k₂ => (k₁, k₂)
  have hpairs_ne : ∀ p ∈ pairs, p.1 ≠ p.2 := by
    intro p hp
    simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq] at hp
    rcases hp with ⟨k₁, k₂, hne, rfl⟩; exact hne
  have hpairs_mem : ∀ k₁ k₂ : Fin 5, k₁ ≠ k₂ → (k₁, k₂) ∈ pairs := by
    intro k₁ k₂ hne
    simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq]
    exact ⟨k₁, k₂, hne, rfl⟩
  have buildList : ∀ L : List (Fin 5 × Fin 5), (∀ p ∈ L, p.1 ≠ p.2) →
      ∃ F : BitFactor,
        (∀ p ∈ L, ∀ x y, F.outP p.1 x y → F.incP p.2 x y → x.1 = y.1) ∧
        (∀ j₁ j₂ : Fin 5, ∀ z r r', F.outP j₁ (z, r) (z, r') → F.incP j₂ (z, r) (z, r') → r = r') := by
    intro L hL
    induction L with
    | nil =>
      refine ⟨BitFactor.one, (fun _ hp => by cases hp), (fun _ _ _ r r' _ _ =>
        Fin.ext (by have hr : r.val < 1 := r.isLt; have hr' : r'.val < 1 := r'.isLt; omega))⟩
    | cons hd tl ih =>
      obtain ⟨F1, hF1_bit, hF1_r⟩ := exists_pair_bitFactor hd.1 hd.2 (hL hd (by simp))
      obtain ⟨F2, hF2_bit, hF2_r⟩ := ih (fun p hp => hL p (by simp [hp]))
      refine ⟨F1.mul F2, ?_, ?_⟩
      · intro p hp x y ho hi
        rw [BitFactor.mul_outP] at ho; rw [BitFactor.mul_incP] at hi
        rcases List.mem_cons.mp hp with rfl | htl
        · exact hF1_bit _ _ ho.1 hi.1
        · exact hF2_bit p htl _ _ ho.2 hi.2
      · intro j₁ j₂ z r r' ho hi
        rw [BitFactor.mul_outP] at ho; rw [BitFactor.mul_incP] at hi
        exact finProdFinEquiv.symm.injective (Prod.ext
          (hF1_r j₁ j₂ z _ _ ho.1 hi.1) (hF2_r j₁ j₂ z _ _ ho.2 hi.2))
  obtain ⟨F, hF_bit, hF_r⟩ := buildList pairs hpairs_ne
  let eBit : Fin 2 × Fin F.R ≃ Bool × Fin F.R :=
    { toFun := fun x => (decide (x.1.val = 1), x.2)
      invFun := fun y => (if y.1 then ⟨1, by decide⟩ else ⟨0, by decide⟩, y.2)
      left_inv := fun ⟨⟨z, hz⟩, r⟩ => by
        refine Prod.ext (Fin.ext ?_) rfl
        have : z = 0 ∨ z = 1 := by omega
        rcases this with rfl | rfl <;> rfl
      right_inv := fun ⟨b, r⟩ => by cases b <;> rfl }
  let base : SwitchData :=
    { R := F.R
      out41 := matToData F.R_pos F.o41, inc41 := matToData F.R_pos F.i41
      out53 := matToData F.R_pos F.o53, inc53 := matToData F.R_pos F.i53
      out71 := matToData F.R_pos F.o71, inc71 := matToData F.R_pos F.i71
      out83 := matToData F.R_pos F.o83, inc83 := matToData F.R_pos F.i83
      outQ := ratMatToData F.R_pos F.oQ, incQ := ratMatToData F.R_pos F.iQ }
  have ho41 : base.out41.toPairMatrix 41 2 base.R = F.o41.submatrix eBit eBit := by
    ext x y; exact toPairMatrix_matToData F.R_pos F.o41 x y
  have hi41 : base.inc41.toPairMatrix 41 2 base.R = F.i41.submatrix eBit eBit := by
    ext x y; exact toPairMatrix_matToData F.R_pos F.i41 x y
  have ho53 : base.out53.toPairMatrix 53 2 base.R = F.o53.submatrix eBit eBit := by
    ext x y; exact toPairMatrix_matToData F.R_pos F.o53 x y
  have hi53 : base.inc53.toPairMatrix 53 2 base.R = F.i53.submatrix eBit eBit := by
    ext x y; exact toPairMatrix_matToData F.R_pos F.i53 x y
  have ho71 : base.out71.toPairMatrix 71 2 base.R = F.o71.submatrix eBit eBit := by
    ext x y; exact toPairMatrix_matToData F.R_pos F.o71 x y
  have hi71 : base.inc71.toPairMatrix 71 2 base.R = F.i71.submatrix eBit eBit := by
    ext x y; exact toPairMatrix_matToData F.R_pos F.i71 x y
  have ho83 : base.out83.toPairMatrix 83 2 base.R = F.o83.submatrix eBit eBit := by
    ext x y; exact toPairMatrix_matToData F.R_pos F.o83 x y
  have hi83 : base.inc83.toPairMatrix 83 2 base.R = F.i83.submatrix eBit eBit := by
    ext x y; exact toPairMatrix_matToData F.R_pos F.i83 x y
  have hoQ : toPairRatMatrix 2 base.R base.outQ = F.oQ.submatrix eBit eBit := by
    ext x y; exact toPairRatMatrix_ratMatToData F.R_pos F.oQ x y
  have hiQ : toPairRatMatrix 2 base.R base.incQ = F.iQ.submatrix eBit eBit := by
    ext x y; exact toPairRatMatrix_ratMatToData F.R_pos F.iQ x y
  have houtP : ∀ k x y, base.outPass 2 k x y ↔ F.outP k (eBit x) (eBit y) := by
    intro k x y; fin_cases k <;>
      simp [SwitchData.outPass, BitFactor.outP, ho41, ho53, ho71, ho83, hoQ]
  have hincP : ∀ k x y, base.incPass 2 k x y ↔ F.incP k (eBit x) (eBit y) := by
    intro k x y; fin_cases k <;>
      simp [SwitchData.incPass, BitFactor.incP, hi41, hi53, hi71, hi83, hiQ]
  have hstrong : ∀ j₁ j₂ : Fin 5, ∀ z r r',
      base.outPass 2 j₁ (z, r) (z, r') → base.incPass 2 j₂ (z, r) (z, r') → r = r' := by
    intro j₁ j₂ z r r' ho hi
    rw [houtP] at ho; rw [hincP] at hi
    exact hF_r j₁ j₂ _ r r' ho hi
  refine ⟨base, ?_, hstrong⟩
  dsimp only [SwitchData.Valid]
  rw [ho41, hi41, ho53, hi53, ho71, hi71, ho83, hi83, hoQ, hiQ]
  refine ⟨F.R_pos,
    F.symm.1.submatrix eBit, F.symm.2.1.submatrix eBit,
    F.symm.2.2.1.submatrix eBit, F.symm.2.2.2.1.submatrix eBit,
    F.symm.2.2.2.2.1.submatrix eBit, F.symm.2.2.2.2.2.1.submatrix eBit,
    F.symm.2.2.2.2.2.2.1.submatrix eBit, F.symm.2.2.2.2.2.2.2.1.submatrix eBit,
    by simpa [Matrix.submatrix_map] using (F.symm.2.2.2.2.2.2.2.2.1.map Rat.cast).submatrix eBit,
    by simpa [Matrix.submatrix_map] using (F.symm.2.2.2.2.2.2.2.2.2.map Rat.cast).submatrix eBit,
    fun x => ⟨(F.diag (eBit x)).1, (F.diag (eBit x)).2.1, (F.diag (eBit x)).2.2.1,
              (F.diag (eBit x)).2.2.2.1, (F.diag (eBit x)).2.2.2.2.1,
              (F.diag (eBit x)).2.2.2.2.2.1, (F.diag (eBit x)).2.2.2.2.2.2.1,
              (F.diag (eBit x)).2.2.2.2.2.2.2.1,
              by simp [(F.diag (eBit x)).2.2.2.2.2.2.2.2.1],
              by simp [(F.diag (eBit x)).2.2.2.2.2.2.2.2.2]⟩,
    (Nat.mul_le_mul (Matrix.rank_submatrix_le _ _ _) (Matrix.rank_submatrix_le _ _ _)).trans F.ranks.1,
    (Nat.mul_le_mul (Matrix.rank_submatrix_le _ _ _) (Matrix.rank_submatrix_le _ _ _)).trans F.ranks.2.1,
    (Nat.mul_le_mul (Matrix.rank_submatrix_le _ _ _) (Matrix.rank_submatrix_le _ _ _)).trans F.ranks.2.2.1,
    (Nat.mul_le_mul (Matrix.rank_submatrix_le _ _ _) (Matrix.rank_submatrix_le _ _ _)).trans F.ranks.2.2.2.1,
    by simpa [Matrix.submatrix_map] using
      (Nat.mul_le_mul (Matrix.rank_submatrix_le (F.oQ.map Rat.cast) eBit eBit)
        (Matrix.rank_submatrix_le (F.iQ.map Rat.cast) eBit eBit)).trans F.ranks.2.2.2.2,
    by simpa [Matrix.submatrix_map] using F.psd.1.submatrix eBit,
    by simpa [Matrix.submatrix_map] using F.psd.2.submatrix eBit,
    ?_, fun k z r r' ho hi => hstrong k k z r r' ho hi⟩
  intro k₁ k₂ hne x y ho hi
  rw [houtP] at ho; rw [hincP] at hi
  have hbit : (eBit x).1 = (eBit y).1 := hF_bit (k₁, k₂) (hpairs_mem k₁ k₂ hne) (eBit x) (eBit y) ho hi
  have hx1 : x.1 = y.1 := by
    have hxlt : x.1.val < 2 := x.1.isLt
    have hylt : y.1.val < 2 := y.1.isLt
    have hdec : decide (x.1.val = 1) = decide (y.1.val = 1) := hbit
    apply Fin.ext
    have h1 : x.1.val = 0 ∨ x.1.val = 1 := by omega
    have h2 : y.1.val = 0 ∨ y.1.val = 1 := by omega
    rcases h1 with hx | hx <;> rcases h2 with hy | hy <;> simp [hx, hy] at hdec ⊢
  have hy' : eBit y = ((eBit x).1, y.2) := Prod.ext hbit.symm rfl
  have hr : x.2 = y.2 := hF_r k₁ k₂ (eBit x).1 x.2 y.2 (by rwa [hy'] at ho) (by rwa [hy'] at hi)
  exact Prod.ext hx1 hr

/-! ## Computable `b`-fold tensor power of a fixed constant `base : SwitchData` -/

/-- Entry lookup in `MatData` mod `p`. -/
def matEntry (p : ℕ) (M : MatData) (i j : ℕ) : ℕ :=
  ((M.getD i []).getD j 0) % p

/-- Entry lookup in rational `List (List (ℤ × ℕ))`. -/
def ratEntry (M : List (List (ℤ × ℕ))) (i j : ℕ) : ℤ × ℕ :=
  (M.getD i []).getD j (0, 1)

/-- Multiply `b` entries of a `MatData` mod `p` along binary bits of `z₁, z₂` and base-`R₀`
digits of `r₁, r₂`. -/
def tensorMatEntry (p R₀ : ℕ) (M : MatData) (b z₁ r₁ z₂ r₂ : ℕ) : ℕ :=
  (List.range b).foldl (fun acc k =>
    let b₁ := (z₁ / 2 ^ k) % 2
    let b₂ := (z₂ / 2 ^ k) % 2
    let d₁ := (r₁ / R₀ ^ k) % R₀
    let d₂ := (r₂ / R₀ ^ k) % R₀
    (acc * matEntry p M (b₁ * R₀ + d₁) (b₂ * R₀ + d₂)) % p) 1

/-- Multiply `b` rational entries `(num, den)` along binary bits of `z₁, z₂` and base-`R₀`
digits of `r₁, r₂`. -/
def tensorRatEntry (R₀ : ℕ) (M : List (List (ℤ × ℕ))) (b z₁ r₁ z₂ r₂ : ℕ) : ℤ × ℕ :=
  (List.range b).foldl (fun (acc : ℤ × ℕ) k =>
    let b₁ := (z₁ / 2 ^ k) % 2
    let b₂ := (z₂ / 2 ^ k) % 2
    let d₁ := (r₁ / R₀ ^ k) % R₀
    let d₂ := (r₂ / R₀ ^ k) % R₀
    let q := ratEntry M (b₁ * R₀ + d₁) (b₂ * R₀ + d₂)
    (acc.1 * q.1, acc.2 * q.2)) (1, 1)

/-- Build the concrete `MatData` for the `b`-fold tensor power restricted to `Fin nZ × Fin (R₀^b)`. -/
def buildTensorMat (p R₀ : ℕ) (M : MatData) (b nZ : ℕ) : MatData :=
  let R := R₀ ^ b
  (List.range (nZ * R)).map fun ix =>
    let z₁ := ix / R; let r₁ := ix % R
    (List.range (nZ * R)).map fun iy =>
      let z₂ := iy / R; let r₂ := iy % R
      tensorMatEntry p R₀ M b z₁ r₁ z₂ r₂

/-- Build the concrete rational matrix for the `b`-fold tensor power restricted to `Fin nZ × Fin (R₀^b)`. -/
def buildTensorRat (R₀ : ℕ) (M : List (List (ℤ × ℕ))) (b nZ : ℕ) : List (List (ℤ × ℕ)) :=
  let R := R₀ ^ b
  (List.range (nZ * R)).map fun ix =>
    let z₁ := ix / R; let r₁ := ix % R
    (List.range (nZ * R)).map fun iy =>
      let z₂ := iy / R; let r₂ := iy % R
      tensorRatEntry R₀ M b z₁ r₁ z₂ r₂

/-- Given fixed `base : SwitchData`, computably produce `SwitchData` for any `nZ : ℕ`. -/
def tensorPowRestrict (base : SwitchData) (nZ : ℕ) : SwitchData :=
  let b := Nat.clog 2 nZ
  { R := base.R ^ b
    out41 := buildTensorMat 41 base.R base.out41 b nZ
    inc41 := buildTensorMat 41 base.R base.inc41 b nZ
    out53 := buildTensorMat 53 base.R base.out53 b nZ
    inc53 := buildTensorMat 53 base.R base.inc53 b nZ
    out71 := buildTensorMat 71 base.R base.out71 b nZ
    inc71 := buildTensorMat 71 base.R base.inc71 b nZ
    out83 := buildTensorMat 83 base.R base.out83 b nZ
    inc83 := buildTensorMat 83 base.R base.inc83 b nZ
    outQ := buildTensorRat base.R base.outQ b nZ
    incQ := buildTensorRat base.R base.incQ b nZ }

/-! ## Primrec / Computable proof for `tensorPowRestrict base` -/

theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec.nat_iff.mpr Nat.Primrec.pow

theorem primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  let encMul (n m : ℕ) : ℕ :=
    let a := n / 2; let b := m / 2
    if n % 2 = 0 then
      if m % 2 = 0 then 2 * (a * b)
      else if a = 0 then 0 else 2 * (a * (b + 1) - 1) + 1
    else
      if m % 2 = 0 then (if b = 0 then 0 else 2 * ((a + 1) * b - 1) + 1)
      else 2 * ((a + 1) * (b + 1))
  have henc_ofNat : ∀ k : ℕ, Encodable.encode (Int.ofNat k) = 2 * k := fun k => by
    change Equiv.intEquivNat (Int.ofNat k) = 2 * k
    change Nat.bit false k = 2 * k
    simp [Nat.bit]
  have henc_negSucc : ∀ k : ℕ, Encodable.encode (Int.negSucc k) = 2 * k + 1 := fun k => by
    change Equiv.intEquivNat (Int.negSucc k) = 2 * k + 1
    change Nat.bit true k = 2 * k + 1
    simp [Nat.bit]
  have hmul_code : ∀ x y : ℤ,
      encMul (Encodable.encode x) (Encodable.encode y) = Encodable.encode (x * y) := by
    intro x y
    cases x with
    | ofNat a =>
      cases y with
      | ofNat b =>
        rw [henc_ofNat, henc_ofNat]
        have h1 : (2 * a) % 2 = 0 := by omega
        have h2 : (2 * b) % 2 = 0 := by omega
        have h3 : (2 * a) / 2 = a := by omega
        have h4 : (2 * b) / 2 = b := by omega
        simp only [encMul, h1, h2, h3, h4, ↓reduceIte]
        exact (henc_ofNat (a * b)).symm
      | negSucc b =>
        rw [henc_ofNat, henc_negSucc]
        have h1 : (2 * a) % 2 = 0 := by omega
        have h2 : (2 * b + 1) % 2 ≠ 0 := by omega
        have h3 : (2 * a) / 2 = a := by omega
        have h4 : (2 * b + 1) / 2 = b := by omega
        simp only [encMul, h1, h2, h3, h4, ↓reduceIte]
        cases a with
        | zero =>
          simp only [↓reduceIte, Int.ofNat_eq_natCast, Nat.cast_zero, zero_mul]
          exact (henc_ofNat 0).symm
        | succ a =>
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          have hm : Int.ofNat (a + 1) * Int.negSucc b = Int.negSucc ((a + 1) * (b + 1) - 1) := by
            rw [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.negSucc_eq]
            have hge : 1 ≤ (a + 1) * (b + 1) := Nat.mul_pos (by omega) (by omega)
            rw [Nat.cast_sub hge]; push_cast; ring
          rw [hm, henc_negSucc]
    | negSucc a =>
      cases y with
      | ofNat b =>
        rw [henc_negSucc, henc_ofNat]
        have h1 : (2 * a + 1) % 2 ≠ 0 := by omega
        have h2 : (2 * b) % 2 = 0 := by omega
        have h3 : (2 * a + 1) / 2 = a := by omega
        have h4 : (2 * b) / 2 = b := by omega
        simp only [encMul, h1, h2, h3, h4, ↓reduceIte]
        cases b with
        | zero =>
          simp only [↓reduceIte, Int.ofNat_eq_natCast, Nat.cast_zero, mul_zero]
          exact (henc_ofNat 0).symm
        | succ b =>
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          have hm : Int.negSucc a * Int.ofNat (b + 1) = Int.negSucc ((a + 1) * (b + 1) - 1) := by
            rw [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.negSucc_eq]
            have hge : 1 ≤ (a + 1) * (b + 1) := Nat.mul_pos (by omega) (by omega)
            rw [Nat.cast_sub hge]; push_cast; ring
          rw [hm, henc_negSucc]
      | negSucc b =>
        rw [henc_negSucc, henc_negSucc]
        have h1 : (2 * a + 1) % 2 ≠ 0 := by omega
        have h2 : (2 * b + 1) % 2 ≠ 0 := by omega
        have h3 : (2 * a + 1) / 2 = a := by omega
        have h4 : (2 * b + 1) / 2 = b := by omega
        simp only [encMul, h1, h2, h3, h4, ↓reduceIte]
        have hm : Int.negSucc a * Int.negSucc b = Int.ofNat ((a + 1) * (b + 1)) := by
          rw [Int.negSucc_mul_negSucc, Int.ofNat_eq_natCast, Nat.cast_mul]
        rw [hm, henc_ofNat]
  have hencMul : Primrec₂ encMul := by
    change Primrec (fun p : ℕ × ℕ => encMul p.1 p.2)
    have ha : Primrec (fun p : ℕ × ℕ => p.1 / 2) := Primrec.nat_div.comp Primrec.fst (Primrec.const 2)
    have hb : Primrec (fun p : ℕ × ℕ => p.2 / 2) := Primrec.nat_div.comp Primrec.snd (Primrec.const 2)
    have hm1 : PrimrecPred (fun p : ℕ × ℕ => p.1 % 2 = 0) :=
      Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2)) (Primrec.const 0)
    have hm2 : PrimrecPred (fun p : ℕ × ℕ => p.2 % 2 = 0) :=
      Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)
    refine Primrec.ite hm1
      (Primrec.ite hm2
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp ha hb))
        (Primrec.ite (Primrec.eq.comp ha (Primrec.const 0)) (Primrec.const 0)
          (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
            (Primrec.nat_sub.comp (Primrec.nat_mul.comp ha (Primrec.succ.comp hb)) (Primrec.const 1))))))
      (Primrec.ite hm2
        (Primrec.ite (Primrec.eq.comp hb (Primrec.const 0)) (Primrec.const 0)
          (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
            (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.succ.comp ha) hb) (Primrec.const 1)))))
        (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec.nat_mul.comp (Primrec.succ.comp ha) (Primrec.succ.comp hb))))
  refine (Primrec.option_getD.comp
    ((Primrec.decode₂ (α := ℤ)).comp (hencMul.comp
      ((Primrec.encode (α := ℤ)).comp Primrec.fst)
      ((Primrec.encode (α := ℤ)).comp Primrec.snd)))
    (Primrec.const (0 : ℤ))).of_eq fun ⟨x, y⟩ => ?_
  dsimp only
  rw [hmul_code, Encodable.decode₂_encode]
  rfl

theorem primrec_list_getD {α : Type*} [Primcodable α] :
    Primrec (fun p : List α × ℕ × α => p.1.getD p.2.1 p.2.2) := by
  have heq : (fun p : List α × ℕ × α => p.1.getD p.2.1 p.2.2) =
      (fun p => (p.1[p.2.1]?).getD p.2.2) := by
    ext p; exact List.getD_eq_getElem?_getD
  rw [heq]
  exact Primrec.option_getD.comp
    (Primrec.list_getElem?.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)

theorem primrec_clog2 : Primrec (Nat.clog 2) := by
  -- Nat.clog 2 n = (List.range (n + 1)).findIdx (fun k => decide (n ≤ 2 ^ k))
  have hspec : ∀ n : ℕ, Nat.clog 2 n =
      (List.range (n + 1)).findIdx (fun k => decide (n ≤ 2 ^ k)) := by
    intro n
    have hex : ∃ k ∈ List.range (n + 1), decide (n ≤ 2 ^ k) = true :=
      ⟨n, List.mem_range.mpr (by omega), decide_eq_true (le_of_lt (Nat.lt_two_pow_self (n := n)))⟩
    have hlt := List.findIdx_lt_length_of_exists hex
    have hsat := List.findIdx_getElem (w := hlt)
    rw [List.getElem_range] at hsat
    simp only [decide_eq_true_eq] at hsat
    apply le_antisymm
    · exact (Nat.clog_le_iff_le_pow (by decide)).mpr hsat
    · by_contra hgt
      push Not at hgt
      have hclog_lt : Nat.clog 2 n < (List.range (n + 1)).findIdx (fun k => decide (n ≤ 2 ^ k)) := hgt
      have hfalse := List.not_of_lt_findIdx hclog_lt
      rw [List.getElem_range] at hfalse
      rw [decide_eq_true (Nat.le_pow_clog (by decide) n)] at hfalse
      exact Bool.noConfusion hfalse
  have hpred : Primrec₂ (fun (n k : ℕ) => decide (n ≤ 2 ^ k)) :=
    (PrimrecRel.comp Primrec.nat_le Primrec.fst (primrec_pow.comp (Primrec.const 2) Primrec.snd)).decide
  exact (Primrec.list_findIdx (Primrec.list_range.comp Primrec.succ) hpred).of_eq
    fun n => (hspec n).symm

theorem primrec_matEntry (p : ℕ) (M : MatData) :
    Primrec (fun q : ℕ × ℕ => matEntry p M q.1 q.2) := by
  unfold matEntry
  have hrow : Primrec (fun q : ℕ × ℕ => M.getD q.1 []) :=
    primrec_list_getD.comp ((Primrec.const M).pair (Primrec.fst.pair (Primrec.const [])))
  have hent : Primrec (fun q : ℕ × ℕ => (M.getD q.1 []).getD q.2 0) :=
    primrec_list_getD.comp (hrow.pair (Primrec.snd.pair (Primrec.const 0)))
  exact Primrec.nat_mod.comp hent (Primrec.const p)

theorem primrec_ratEntry (M : List (List (ℤ × ℕ))) :
    Primrec (fun q : ℕ × ℕ => ratEntry M q.1 q.2) := by
  unfold ratEntry
  have hrow : Primrec (fun q : ℕ × ℕ => M.getD q.1 []) :=
    primrec_list_getD.comp ((Primrec.const M).pair (Primrec.fst.pair (Primrec.const [])))
  exact primrec_list_getD.comp (hrow.pair (Primrec.snd.pair (Primrec.const ((0 : ℤ), (1 : ℕ)))))

theorem primrec_buildTensorMat (p R₀ : ℕ) (M : MatData) :
    Primrec (fun q : ℕ × ℕ => buildTensorMat p R₀ M q.1 q.2) := by
  unfold buildTensorMat tensorMatEntry
  have hR : Primrec (fun q : ℕ × ℕ => R₀ ^ q.1) :=
    primrec_pow.comp (Primrec.const R₀) Primrec.fst
  have hN : Primrec (fun q : ℕ × ℕ => q.2 * R₀ ^ q.1) :=
    Primrec.nat_mul.comp Primrec.snd hR
  have hstep : Primrec₂ (fun (t : ((ℕ × ℕ) × ℕ) × ℕ) (sk : ℕ × ℕ) =>
      let b := t.1.1.1; let R := R₀ ^ b
      let z₁ := t.1.2 / R; let r₁ := t.1.2 % R
      let z₂ := t.2 / R; let r₂ := t.2 % R
      let b₁ := (z₁ / 2 ^ sk.2) % 2; let b₂ := (z₂ / 2 ^ sk.2) % 2
      let d₁ := (r₁ / R₀ ^ sk.2) % R₀; let d₂ := (r₂ / R₀ ^ sk.2) % R₀
      (sk.1 * matEntry p M (b₁ * R₀ + d₁) (b₂ * R₀ + d₂)) % p) := by
    change Primrec (fun s : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => _)
    have hb : Primrec (fun s : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => s.1.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hRs := primrec_pow.comp (Primrec.const R₀) hb
    have hix : Primrec (fun s : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => s.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hiy : Primrec (fun s : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => s.1.2) :=
      Primrec.snd.comp Primrec.fst
    have hacc : Primrec (fun s : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => s.2.1) :=
      Primrec.fst.comp Primrec.snd
    have hk : Primrec (fun s : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => s.2.2) :=
      Primrec.snd.comp Primrec.snd
    have hz₁ := Primrec.nat_div.comp hix hRs
    have hr₁ := Primrec.nat_mod.comp hix hRs
    have hz₂ := Primrec.nat_div.comp hiy hRs
    have hr₂ := Primrec.nat_mod.comp hiy hRs
    have h2k := primrec_pow.comp (Primrec.const 2) hk
    have hR0k := primrec_pow.comp (Primrec.const R₀) hk
    have hb₁ := Primrec.nat_mod.comp (Primrec.nat_div.comp hz₁ h2k) (Primrec.const 2)
    have hb₂ := Primrec.nat_mod.comp (Primrec.nat_div.comp hz₂ h2k) (Primrec.const 2)
    have hd₁ := Primrec.nat_mod.comp (Primrec.nat_div.comp hr₁ hR0k) (Primrec.const R₀)
    have hd₂ := Primrec.nat_mod.comp (Primrec.nat_div.comp hr₂ hR0k) (Primrec.const R₀)
    have hi1 := Primrec.nat_add.comp (Primrec.nat_mul.comp hb₁ (Primrec.const R₀)) hd₁
    have hi2 := Primrec.nat_add.comp (Primrec.nat_mul.comp hb₂ (Primrec.const R₀)) hd₂
    have hme := (primrec_matEntry p M).comp (hi1.pair hi2)
    exact Primrec.nat_mod.comp (Primrec.nat_mul.comp hacc hme) (Primrec.const p)
  have hinner : Primrec₂ (fun (u : (ℕ × ℕ) × ℕ) (iy : ℕ) =>
      (List.range u.1.1).foldl (fun acc k =>
        let R := R₀ ^ u.1.1
        let z₁ := u.2 / R; let r₁ := u.2 % R
        let z₂ := iy / R; let r₂ := iy % R
        let b₁ := (z₁ / 2 ^ k) % 2; let b₂ := (z₂ / 2 ^ k) % 2
        let d₁ := (r₁ / R₀ ^ k) % R₀; let d₂ := (r₂ / R₀ ^ k) % R₀
        (acc * matEntry p M (b₁ * R₀ + d₁) (b₂ * R₀ + d₂)) % p) 1) :=
    Primrec.list_foldl
      (Primrec.list_range.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.const 1) hstep
  have hrow : Primrec₂ (fun (q : ℕ × ℕ) (ix : ℕ) =>
      (List.range (q.2 * R₀ ^ q.1)).map fun iy =>
        (List.range q.1).foldl (fun acc k =>
          let R := R₀ ^ q.1
          let z₁ := ix / R; let r₁ := ix % R
          let z₂ := iy / R; let r₂ := iy % R
          let b₁ := (z₁ / 2 ^ k) % 2; let b₂ := (z₂ / 2 ^ k) % 2
          let d₁ := (r₁ / R₀ ^ k) % R₀; let d₂ := (r₂ / R₀ ^ k) % R₀
          (acc * matEntry p M (b₁ * R₀ + d₁) (b₂ * R₀ + d₂)) % p) 1) :=
    Primrec.list_map (Primrec.list_range.comp (hN.comp Primrec.fst)) hinner
  exact Primrec.list_map (Primrec.list_range.comp hN) hrow

theorem primrec_buildTensorRat (R₀ : ℕ) (M : List (List (ℤ × ℕ))) :
    Primrec (fun q : ℕ × ℕ => buildTensorRat R₀ M q.1 q.2) := by
  unfold buildTensorRat tensorRatEntry
  have hR : Primrec (fun q : ℕ × ℕ => R₀ ^ q.1) :=
    primrec_pow.comp (Primrec.const R₀) Primrec.fst
  have hN : Primrec (fun q : ℕ × ℕ => q.2 * R₀ ^ q.1) :=
    Primrec.nat_mul.comp Primrec.snd hR
  have hstep : Primrec₂ (fun (t : ((ℕ × ℕ) × ℕ) × ℕ) (sk : (ℤ × ℕ) × ℕ) =>
      let b := t.1.1.1; let R := R₀ ^ b
      let z₁ := t.1.2 / R; let r₁ := t.1.2 % R
      let z₂ := t.2 / R; let r₂ := t.2 % R
      let b₁ := (z₁ / 2 ^ sk.2) % 2; let b₂ := (z₂ / 2 ^ sk.2) % 2
      let d₁ := (r₁ / R₀ ^ sk.2) % R₀; let d₂ := (r₂ / R₀ ^ sk.2) % R₀
      let q := ratEntry M (b₁ * R₀ + d₁) (b₂ * R₀ + d₂)
      (sk.1.1 * q.1, sk.1.2 * q.2)) := by
    change Primrec (fun s : (((ℕ × ℕ) × ℕ) × ℕ) × ((ℤ × ℕ) × ℕ) => _)
    have hb : Primrec (fun s : (((ℕ × ℕ) × ℕ) × ℕ) × ((ℤ × ℕ) × ℕ) => s.1.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hRs := primrec_pow.comp (Primrec.const R₀) hb
    have hix : Primrec (fun s : (((ℕ × ℕ) × ℕ) × ℕ) × ((ℤ × ℕ) × ℕ) => s.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hiy : Primrec (fun s : (((ℕ × ℕ) × ℕ) × ℕ) × ((ℤ × ℕ) × ℕ) => s.1.2) :=
      Primrec.snd.comp Primrec.fst
    have hacc : Primrec (fun s : (((ℕ × ℕ) × ℕ) × ℕ) × ((ℤ × ℕ) × ℕ) => s.2.1) :=
      Primrec.fst.comp Primrec.snd
    have hk : Primrec (fun s : (((ℕ × ℕ) × ℕ) × ℕ) × ((ℤ × ℕ) × ℕ) => s.2.2) :=
      Primrec.snd.comp Primrec.snd
    have hz₁ := Primrec.nat_div.comp hix hRs
    have hr₁ := Primrec.nat_mod.comp hix hRs
    have hz₂ := Primrec.nat_div.comp hiy hRs
    have hr₂ := Primrec.nat_mod.comp hiy hRs
    have h2k := primrec_pow.comp (Primrec.const 2) hk
    have hR0k := primrec_pow.comp (Primrec.const R₀) hk
    have hb₁ := Primrec.nat_mod.comp (Primrec.nat_div.comp hz₁ h2k) (Primrec.const 2)
    have hb₂ := Primrec.nat_mod.comp (Primrec.nat_div.comp hz₂ h2k) (Primrec.const 2)
    have hd₁ := Primrec.nat_mod.comp (Primrec.nat_div.comp hr₁ hR0k) (Primrec.const R₀)
    have hd₂ := Primrec.nat_mod.comp (Primrec.nat_div.comp hr₂ hR0k) (Primrec.const R₀)
    have hi1 := Primrec.nat_add.comp (Primrec.nat_mul.comp hb₁ (Primrec.const R₀)) hd₁
    have hi2 := Primrec.nat_add.comp (Primrec.nat_mul.comp hb₂ (Primrec.const R₀)) hd₂
    have hq := (primrec_ratEntry M).comp (hi1.pair hi2)
    exact (primrec_int_mul.comp (Primrec.fst.comp hacc) (Primrec.fst.comp hq)).pair
      (Primrec.nat_mul.comp (Primrec.snd.comp hacc) (Primrec.snd.comp hq))
  have hinner : Primrec₂ (fun (u : (ℕ × ℕ) × ℕ) (iy : ℕ) =>
      (List.range u.1.1).foldl (fun (acc : ℤ × ℕ) k =>
        let R := R₀ ^ u.1.1
        let z₁ := u.2 / R; let r₁ := u.2 % R
        let z₂ := iy / R; let r₂ := iy % R
        let b₁ := (z₁ / 2 ^ k) % 2; let b₂ := (z₂ / 2 ^ k) % 2
        let d₁ := (r₁ / R₀ ^ k) % R₀; let d₂ := (r₂ / R₀ ^ k) % R₀
        let q := ratEntry M (b₁ * R₀ + d₁) (b₂ * R₀ + d₂)
        (acc.1 * q.1, acc.2 * q.2)) (1, 1)) :=
    Primrec.list_foldl
      (Primrec.list_range.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.const ((1 : ℤ), (1 : ℕ))) hstep
  have hrow : Primrec₂ (fun (q : ℕ × ℕ) (ix : ℕ) =>
      (List.range (q.2 * R₀ ^ q.1)).map fun iy =>
        (List.range q.1).foldl (fun (acc : ℤ × ℕ) k =>
          let R := R₀ ^ q.1
          let z₁ := ix / R; let r₁ := ix % R
          let z₂ := iy / R; let r₂ := iy % R
          let b₁ := (z₁ / 2 ^ k) % 2; let b₂ := (z₂ / 2 ^ k) % 2
          let d₁ := (r₁ / R₀ ^ k) % R₀; let d₂ := (r₂ / R₀ ^ k) % R₀
          let q := ratEntry M (b₁ * R₀ + d₁) (b₂ * R₀ + d₂)
          (acc.1 * q.1, acc.2 * q.2)) (1, 1)) :=
    Primrec.list_map (Primrec.list_range.comp (hN.comp Primrec.fst)) hinner
  exact Primrec.list_map (Primrec.list_range.comp hN) hrow

theorem computable_tensorPowRestrict (base : SwitchData) :
    Computable (tensorPowRestrict base) := by
  have hpair : Primrec (fun nZ : ℕ => (Nat.clog 2 nZ, nZ)) :=
    primrec_clog2.pair Primrec.id
  have hR : Primrec (fun nZ : ℕ => base.R ^ Nat.clog 2 nZ) :=
    (primrec_pow.comp (Primrec.const base.R) Primrec.fst).comp hpair
  have ho41 := (primrec_buildTensorMat 41 base.R base.out41).comp hpair
  have hi41 := (primrec_buildTensorMat 41 base.R base.inc41).comp hpair
  have ho53 := (primrec_buildTensorMat 53 base.R base.out53).comp hpair
  have hi53 := (primrec_buildTensorMat 53 base.R base.inc53).comp hpair
  have ho71 := (primrec_buildTensorMat 71 base.R base.out71).comp hpair
  have hi71 := (primrec_buildTensorMat 71 base.R base.inc71).comp hpair
  have ho83 := (primrec_buildTensorMat 83 base.R base.out83).comp hpair
  have hi83 := (primrec_buildTensorMat 83 base.R base.inc83).comp hpair
  have hoQ := (primrec_buildTensorRat base.R base.outQ).comp hpair
  have hiQ := (primrec_buildTensorRat base.R base.incQ).comp hpair
  have hinv : Primrec SwitchData.equivProd.symm := Primrec.of_equiv_symm
  exact (hinv.comp
    (hR.pair (ho41.pair (hi41.pair (ho53.pair (hi53.pair (ho71.pair (hi71.pair
      (ho83.pair (hi83.pair (hoQ.pair hiQ))))))))))).to_comp

/-! ## Correctness of `tensorPowRestrict`: `powPullback` identification and `Valid nZ` -/

theorem foldl_range_mul_zmod {p : ℕ} (f : ℕ → ℕ) (b : ℕ) :
    (((List.range b).foldl (fun acc k => (acc * (f k % p)) % p) 1 : ℕ) : ZMod p) =
      ∏ k : Fin b, (f k.val : ZMod p) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Fin.prod_univ_castSucc, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, ih]
    rfl

theorem foldl_range_mul_rat (f : ℕ → ℤ × ℕ) (b : ℕ) :
    let q := (List.range b).foldl (fun (acc : ℤ × ℕ) k => (acc.1 * (f k).1, acc.2 * (f k).2)) (1, 1)
    (q.1 : ℚ) / (q.2 : ℚ) = ∏ k : Fin b, ((f k.val).1 : ℚ) / ((f k.val).2 : ℚ) := by
  induction b with
  | zero => simp
  | succ b ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Fin.prod_univ_castSucc]
    dsimp only at ih ⊢
    push_cast
    rw [mul_div_mul_comm, ih]
    rfl

theorem nat_eq_of_digits_eq {B b x y : ℕ} (_hB : 0 < B) (hx : x < B ^ b) (hy : y < B ^ b)
    (h : ∀ k : Fin b, (x / B ^ k.val) % B = (y / B ^ k.val) % B) : x = y := by
  induction b generalizing x y with
  | zero => simp at hx hy; omega
  | succ b ih =>
    have h0 : x % B = y % B := by simpa using h ⟨0, by omega⟩
    have hx' : x / B < B ^ b := Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hx)
    have hy' : y / B < B ^ b := Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hy)
    have hdiv : x / B = y / B := ih hx' hy' fun k => by
      have hk := h ⟨k.val + 1, by omega⟩
      simp only [pow_succ', ← Nat.div_div_eq_div_mul] at hk
      exact hk
    rw [← Nat.div_add_mod x B, ← Nat.div_add_mod y B, hdiv, h0]

theorem tensorPowRestrict_valid (base : SwitchData) (hvalid : base.Valid 2)
    (hstrong : ∀ j₁ j₂ : Fin 5, ∀ z r r',
      base.outPass 2 j₁ (z, r) (z, r') → base.incPass 2 j₂ (z, r) (z, r') → r = r')
    (nZ : ℕ) (_hnZ : 0 < nZ) : (tensorPowRestrict base nZ).Valid nZ := by
  set b := Nat.clog 2 nZ
  have hR0 : 0 < base.R := hvalid.1
  have hR : 0 < base.R ^ b := pow_pos hR0 b
  have hnZ_le : nZ ≤ 2 ^ b := Nat.le_pow_clog (by decide) nZ
  let coord : Fin nZ × Fin (base.R ^ b) → Fin b → Fin 2 × Fin base.R := fun x k =>
    (⟨(x.1.val / 2 ^ k.val) % 2, Nat.mod_lt _ (by decide)⟩,
     ⟨(x.2.val / base.R ^ k.val) % base.R, Nat.mod_lt _ hR0⟩)
  have hcoord_mat : ∀ (p : ℕ) (M : MatData),
      (buildTensorMat p base.R M b nZ).toPairMatrix p nZ (base.R ^ b) =
        powPullback (M.toPairMatrix p 2 base.R) b coord := by
    intro p M
    ext x y
    have hx : x.1.val * base.R ^ b + x.2.val < nZ * base.R ^ b := by
      have := x.1.isLt; have := x.2.isLt; nlinarith
    have hy : y.1.val * base.R ^ b + y.2.val < nZ * base.R ^ b := by
      have := y.1.isLt; have := y.2.isLt; nlinarith
    have hdivx : (x.1.val * base.R ^ b + x.2.val) / base.R ^ b = x.1.val := by
      rw [mul_comm, Nat.mul_add_div hR, Nat.div_eq_of_lt x.2.isLt, add_zero]
    have hmodx : (x.1.val * base.R ^ b + x.2.val) % base.R ^ b = x.2.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt x.2.isLt]
    have hdivy : (y.1.val * base.R ^ b + y.2.val) / base.R ^ b = y.1.val := by
      rw [mul_comm, Nat.mul_add_div hR, Nat.div_eq_of_lt y.2.isLt, add_zero]
    have hmody : (y.1.val * base.R ^ b + y.2.val) % base.R ^ b = y.2.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt y.2.isLt]
    simp only [MatData.toPairMatrix, Matrix.of_apply, buildTensorMat, tensorMatEntry, matEntry,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, hx, hy,
      Option.map_some, Option.getD_some, hdivx, hmodx, hdivy, hmody, powPullback]
    exact foldl_range_mul_zmod (fun k =>
      (M.getD ((x.1.val / 2 ^ k) % 2 * base.R + (x.2.val / base.R ^ k) % base.R) []).getD
        ((y.1.val / 2 ^ k) % 2 * base.R + (y.2.val / base.R ^ k) % base.R) 0) b
  have hcoord_rat : ∀ (M : List (List (ℤ × ℕ))),
      toPairRatMatrix nZ (base.R ^ b) (buildTensorRat base.R M b nZ) =
        powPullback (toPairRatMatrix 2 base.R M) b coord := by
    intro M
    ext x y
    have hx : x.1.val * base.R ^ b + x.2.val < nZ * base.R ^ b := by
      have := x.1.isLt; have := x.2.isLt; nlinarith
    have hy : y.1.val * base.R ^ b + y.2.val < nZ * base.R ^ b := by
      have := y.1.isLt; have := y.2.isLt; nlinarith
    have hdivx : (x.1.val * base.R ^ b + x.2.val) / base.R ^ b = x.1.val := by
      rw [mul_comm, Nat.mul_add_div hR, Nat.div_eq_of_lt x.2.isLt, add_zero]
    have hmodx : (x.1.val * base.R ^ b + x.2.val) % base.R ^ b = x.2.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt x.2.isLt]
    have hdivy : (y.1.val * base.R ^ b + y.2.val) / base.R ^ b = y.1.val := by
      rw [mul_comm, Nat.mul_add_div hR, Nat.div_eq_of_lt y.2.isLt, add_zero]
    have hmody : (y.1.val * base.R ^ b + y.2.val) % base.R ^ b = y.2.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt y.2.isLt]
    simp only [toPairRatMatrix, Matrix.of_apply, buildTensorRat, tensorRatEntry, ratEntry,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, hx, hy,
      Option.map_some, Option.getD_some, hdivx, hmodx, hdivy, hmody, powPullback]
    exact foldl_range_mul_rat (fun k =>
      (M.getD ((x.1.val / 2 ^ k) % 2 * base.R + (x.2.val / base.R ^ k) % base.R) []).getD
        ((y.1.val / 2 ^ k) % 2 * base.R + (y.2.val / base.R ^ k) % base.R) (0, 1)) b
  have hsymm_pb : ∀ {K : Type} [CommSemiring K] {M : Matrix (Fin 2 × Fin base.R) (Fin 2 × Fin base.R) K},
      M.IsSymm → (powPullback M b coord).IsSymm := by
    intro K _ M hM; apply Matrix.IsSymm.ext; intro x y
    simp only [powPullback, Matrix.of_apply]
    exact Finset.prod_congr rfl fun k _ => hM.apply _ _
  have hdiag_pb : ∀ {K : Type} [CommSemiring K] {M : Matrix (Fin 2 × Fin base.R) (Fin 2 × Fin base.R) K},
      (∀ u, M u u = 1) → ∀ x, powPullback M b coord x x = 1 := by
    intro K _ M hM x; simp [powPullback, hM]
  have hrat_map : ∀ M : List (List (ℤ × ℕ)),
      (powPullback (toPairRatMatrix 2 base.R M) b coord).map (Rat.cast : ℚ → ℝ) =
        powPullback ((toPairRatMatrix 2 base.R M).map Rat.cast) b coord := by
    intro M; ext x y; simp [powPullback]
  rcases hvalid with ⟨_, so41, si41, so53, si53, so71, si71, so83, si83, soR, siR, hdiag,
    r41, r53, r71, r83, rR, pO, pI, hdiff, hsame⟩
  have hOutPass : ∀ (k : Fin 5) (x y : Fin nZ × Fin (base.R ^ b)),
      (tensorPowRestrict base nZ).outPass nZ k x y →
        ∀ j : Fin b, base.outPass 2 k (coord x j) (coord y j) := by
    intro k x y h j
    fin_cases k
    · change (buildTensorMat 41 base.R base.out41 b nZ).toPairMatrix 41 nZ (base.R ^ b) x y ≠ 0 at h
      rw [hcoord_mat] at h; intro h0; exact h (Finset.prod_eq_zero (mem_univ j) h0)
    · change (buildTensorMat 53 base.R base.out53 b nZ).toPairMatrix 53 nZ (base.R ^ b) x y ≠ 0 at h
      rw [hcoord_mat] at h; intro h0; exact h (Finset.prod_eq_zero (mem_univ j) h0)
    · change (buildTensorMat 71 base.R base.out71 b nZ).toPairMatrix 71 nZ (base.R ^ b) x y ≠ 0 at h
      rw [hcoord_mat] at h; intro h0; exact h (Finset.prod_eq_zero (mem_univ j) h0)
    · change (buildTensorMat 83 base.R base.out83 b nZ).toPairMatrix 83 nZ (base.R ^ b) x y ≠ 0 at h
      rw [hcoord_mat] at h; intro h0; exact h (Finset.prod_eq_zero (mem_univ j) h0)
    · change toPairRatMatrix nZ (base.R ^ b) (buildTensorRat base.R base.outQ b nZ) x y ≠ 0 at h
      rw [hcoord_rat] at h; intro h0; exact h (Finset.prod_eq_zero (mem_univ j) h0)
  have hIncPass : ∀ (k : Fin 5) (x y : Fin nZ × Fin (base.R ^ b)),
      (tensorPowRestrict base nZ).incPass nZ k x y →
        ∀ j : Fin b, base.incPass 2 k (coord x j) (coord y j) := by
    intro k x y h j
    fin_cases k
    · change (buildTensorMat 41 base.R base.inc41 b nZ).toPairMatrix 41 nZ (base.R ^ b) x y ≠ 0 at h
      rw [hcoord_mat] at h; intro h0; exact h (Finset.prod_eq_zero (mem_univ j) h0)
    · change (buildTensorMat 53 base.R base.inc53 b nZ).toPairMatrix 53 nZ (base.R ^ b) x y ≠ 0 at h
      rw [hcoord_mat] at h; intro h0; exact h (Finset.prod_eq_zero (mem_univ j) h0)
    · change (buildTensorMat 71 base.R base.inc71 b nZ).toPairMatrix 71 nZ (base.R ^ b) x y ≠ 0 at h
      rw [hcoord_mat] at h; intro h0; exact h (Finset.prod_eq_zero (mem_univ j) h0)
    · change (buildTensorMat 83 base.R base.inc83 b nZ).toPairMatrix 83 nZ (base.R ^ b) x y ≠ 0 at h
      rw [hcoord_mat] at h; intro h0; exact h (Finset.prod_eq_zero (mem_univ j) h0)
    · change toPairRatMatrix nZ (base.R ^ b) (buildTensorRat base.R base.incQ b nZ) x y ≠ 0 at h
      rw [hcoord_rat] at h; intro h0; exact h (Finset.prod_eq_zero (mem_univ j) h0)
  dsimp only [SwitchData.Valid, tensorPowRestrict]
  rw [hcoord_mat 41, hcoord_mat 41, hcoord_mat 53, hcoord_mat 53,
      hcoord_mat 71, hcoord_mat 71, hcoord_mat 83, hcoord_mat 83,
      hcoord_rat, hcoord_rat, hrat_map, hrat_map]
  refine ⟨hR,
    hsymm_pb so41, hsymm_pb si41, hsymm_pb so53, hsymm_pb si53,
    hsymm_pb so71, hsymm_pb si71, hsymm_pb so83, hsymm_pb si83,
    hsymm_pb soR, hsymm_pb siR,
    fun x => ⟨hdiag_pb (fun u => (hdiag u).1) x, hdiag_pb (fun u => (hdiag u).2.1) x,
              hdiag_pb (fun u => (hdiag u).2.2.1) x, hdiag_pb (fun u => (hdiag u).2.2.2.1) x,
              hdiag_pb (fun u => (hdiag u).2.2.2.2.1) x, hdiag_pb (fun u => (hdiag u).2.2.2.2.2.1) x,
              hdiag_pb (fun u => (hdiag u).2.2.2.2.2.2.1) x,
              hdiag_pb (fun u => (hdiag u).2.2.2.2.2.2.2.1) x,
              hdiag_pb (fun u => (hdiag u).2.2.2.2.2.2.2.2.1) x,
              hdiag_pb (fun u => (hdiag u).2.2.2.2.2.2.2.2.2) x⟩,
    (Nat.mul_le_mul (powPullback_rank_le _ b coord) (powPullback_rank_le _ b coord)).trans
      (by rw [← mul_pow]; exact Nat.pow_le_pow_left r41 b),
    (Nat.mul_le_mul (powPullback_rank_le _ b coord) (powPullback_rank_le _ b coord)).trans
      (by rw [← mul_pow]; exact Nat.pow_le_pow_left r53 b),
    (Nat.mul_le_mul (powPullback_rank_le _ b coord) (powPullback_rank_le _ b coord)).trans
      (by rw [← mul_pow]; exact Nat.pow_le_pow_left r71 b),
    (Nat.mul_le_mul (powPullback_rank_le _ b coord) (powPullback_rank_le _ b coord)).trans
      (by rw [← mul_pow]; exact Nat.pow_le_pow_left r83 b),
    (Nat.mul_le_mul (powPullback_rank_le _ b coord) (powPullback_rank_le _ b coord)).trans
      (by rw [← mul_pow]; exact Nat.pow_le_pow_left rR b),
    powPullback_posSemidef _ pO b coord, powPullback_posSemidef _ pI b coord,
    ?_, ?_⟩
  · intro k₁ k₂ hne x y ho hi
    have hce : ∀ j : Fin b, coord x j = coord y j := fun j =>
      hdiff k₁ k₂ hne _ _ (hOutPass k₁ x y ho j) (hIncPass k₂ x y hi j)
    have hx1 : x.1 = y.1 := Fin.ext (nat_eq_of_digits_eq (by decide)
      (x.1.isLt.trans_le hnZ_le) (y.1.isLt.trans_le hnZ_le) fun j =>
      congrArg (fun p => p.1.val) (hce j))
    have hx2 : x.2 = y.2 := Fin.ext (nat_eq_of_digits_eq hR0 x.2.isLt y.2.isLt fun j =>
      congrArg (fun p => p.2.val) (hce j))
    exact Prod.ext hx1 hx2
  · intro k z r r' ho hi
    have hre : ∀ j : Fin b, (coord (z, r) j).2 = (coord (z, r') j).2 := fun j =>
      hstrong k k (coord (z, r) j).1 _ _ (hOutPass k (z, r) (z, r') ho j)
        (hIncPass k (z, r) (z, r') hi j)
    exact Fin.ext (nat_eq_of_digits_eq hR0 r.isLt r'.isLt fun j =>
      congrArg Fin.val (hre j))

/-- **Lemma 3** (`lemma3_switch_proved`):
computable construction of outgoing and incoming switching matrices over `𝔽_41, 𝔽_53, 𝔽_71, 𝔽_83`
and `ℝ` (with rational entries). -/
theorem lemma3_switch_proved :
    ∃ f : ℕ → SwitchData, Computable f ∧
      ∀ nZ : ℕ, 0 < nZ → (f nZ).Valid nZ := by
  obtain ⟨base, hvalid, hstrong⟩ := exists_base_switchData
  exact ⟨tensorPowRestrict base, computable_tensorPowRestrict base,
    fun nZ hnZ => tensorPowRestrict_valid base hvalid hstrong nZ hnZ⟩

end
end ShannonAttain.Lemma3

