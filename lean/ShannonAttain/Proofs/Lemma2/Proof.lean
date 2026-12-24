-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Proofs.Lemma2.Translate
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.BigOperators.Fin
public import MIPRE.Tactics

/-!
# Proof of Lemma 2 (operator-obstruction permutation test from `TMIP* = RE`)

Proves `ShannonAttain.lemma2_of_tailored_halting_reduction`, combining:
1. Generic Fourier projections of commuting involutions in any `ℂ`-algebra;
2. Parity evaluation of controlled linear constraints (`Satisfies`);
3. Completeness: any `PermStrategy g` with `S.value = 1` yields a perfect right action on
   `2 * S.m` points passing `tailoredToPermTest g`;
4. Soundness: any unitary model passing `tailoredToPermTest g` on a nonzero finite-dimensional
   complex Hilbert space yields a `SyncStrategy g.toGame` of value `1`, hence `1 ≤ gameValue`.
-/

@[expose] public section

open scoped MatrixOrder ComplexOrder

namespace ShannonAttain.Lemma2

open HaltingGameValue TailoredGameValue Matrix

/-! ## Section 1: Generic Fourier projections of commuting involutions -/

section FourierProj

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- Single Fourier factor `(1 + (-1)^a X) / 2` for a bit `a : Bool` and involution `X`. -/
noncomputable def fourierFactor (a : Bool) (X : R) : R :=
  (1 / 2 : ℂ) • (1 + (if a then (-1 : ℂ) else 1) • X)

/-- Product of Fourier factors `∏_{i : Fin n} (1 + (-1)^{a i} A i) / 2`. -/
noncomputable def fourierProj {n : ℕ} (A : Fin n → R) (a : Fin n → Bool) : R :=
  ((List.finRange n).map fun i => fourierFactor (a i) (A i)).prod

theorem fourierFactor_comm {X Y : R} (h : X * Y = Y * X) (a b : Bool) :
    fourierFactor a X * fourierFactor b Y = fourierFactor b Y * fourierFactor a X := by
  unfold fourierFactor
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  congr 1
  cases a <;> cases b <;> simp [mul_add, add_mul, h] <;> abel

theorem fourierFactor_comm_elem {X Y : R} (h : X * Y = Y * X) (a : Bool) :
    X * fourierFactor a Y = fourierFactor a Y * X := by
  unfold fourierFactor
  simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_add, add_mul, mul_one, one_mul]
  rw [h]

theorem fourierFactor_mul_self {X : R} (hinv : X * X = 1) (a : Bool) :
    fourierFactor a X * fourierFactor a X = fourierFactor a X := by
  unfold fourierFactor
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  cases a
  · simp only [Bool.false_eq_true, ↓reduceIte, one_smul, mul_add, add_mul, one_mul, mul_one, hinv]
    have h2 : (1 + X) + (X + 1) = (2 : ℂ) • (1 + X) := by
      rw [two_smul]
      abel
    rw [h2, smul_smul]
    norm_num
  · simp only [↓reduceIte, neg_smul, one_smul, mul_add, add_mul, one_mul, mul_one, mul_neg,
      neg_mul, hinv]
    have h2 : (1 + -X) + -(X + -1) = (2 : ℂ) • (1 + -X) := by
      rw [two_smul]
      abel
    rw [h2, smul_smul]
    norm_num

theorem fourierFactor_mul_ne {X : R} (hinv : X * X = 1) {a b : Bool} (hne : a ≠ b) :
    fourierFactor a X * fourierFactor b X = 0 := by
  unfold fourierFactor
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  cases a <;> cases b
  · exact absurd rfl hne
  · simp only [Bool.false_eq_true, ↓reduceIte, one_smul, neg_smul, mul_add, add_mul, one_mul,
      mul_one, mul_neg, hinv]
    have h0 : (1 + X) + -(X + 1) = 0 := by abel
    rw [h0, smul_zero]
  · simp only [Bool.false_eq_true, ↓reduceIte, one_smul, neg_smul, mul_add, add_mul, one_mul,
      mul_one, neg_mul, hinv]
    have h0 : (1 + -X) + (X + -1) = 0 := by abel
    rw [h0, smul_zero]
  · exact absurd rfl hne

theorem fourierFactor_add (X : R) : fourierFactor false X + fourierFactor true X = 1 := by
  unfold fourierFactor
  simp only [Bool.false_eq_true, ↓reduceIte, one_smul, neg_smul]
  rw [← smul_add]
  have h2 : (1 + X) + (1 + -X) = (2 : ℂ) • (1 : R) := by
    rw [two_smul]
    abel
  rw [h2, smul_smul]
  norm_num

theorem mul_fourierFactor {X : R} (hinv : X * X = 1) (a : Bool) :
    X * fourierFactor a X = (if a then (-1 : ℂ) else 1) • fourierFactor a X := by
  unfold fourierFactor
  cases a
  · simp only [Bool.false_eq_true, ↓reduceIte, one_smul, Algebra.mul_smul_comm, mul_add, mul_one,
      hinv, add_comm]
  · simp only [↓reduceIte, neg_smul, one_smul, Algebra.mul_smul_comm, mul_add, mul_one, mul_neg,
      hinv, ← smul_neg]
    congr 1
    abel

theorem fourierFactor_one_true : fourierFactor true (1 : R) = 0 := by
  unfold fourierFactor
  simp

omit [Algebra ℂ R] in
private theorem list_prod_comm {l : List R} {y : R} (h : ∀ x ∈ l, x * y = y * x) :
    l.prod * y = y * l.prod := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.prod_cons, mul_assoc]
      rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), ← mul_assoc,
          h a List.mem_cons_self, mul_assoc]

omit [Algebra ℂ R] in
private theorem list_prod_mul_prod_of_comm : ∀ (l₁ l₂ : List R),
    l₁.length = l₂.length →
    (∀ x ∈ l₁, ∀ y ∈ l₂, x * y = y * x) →
    l₁.prod * l₂.prod = (List.zipWith (· * ·) l₁ l₂).prod
  | [], [], _, _ => by simp
  | a :: tl₁, b :: tl₂, hlen, hcomm => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.prod_cons, List.zipWith_cons_cons]
      have hmid : tl₁.prod * b = b * tl₁.prod :=
        list_prod_comm fun x hx => hcomm x (List.mem_cons_of_mem _ hx) b List.mem_cons_self
      calc
        a * tl₁.prod * (b * tl₂.prod) = a * (tl₁.prod * b) * tl₂.prod := by simp [mul_assoc]
        _ = a * (b * tl₁.prod) * tl₂.prod := by rw [hmid]
        _ = (a * b) * (tl₁.prod * tl₂.prod) := by simp [mul_assoc]
        _ = (a * b) * (List.zipWith (· * ·) tl₁ tl₂).prod := by
            rw [list_prod_mul_prod_of_comm tl₁ tl₂ hlen
              (fun x hx y hy => hcomm x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))]

theorem fourierProj_comm_elem {n : ℕ} {A : Fin n → R} {X : R}
    (h : ∀ i, X * A i = A i * X) (a : Fin n → Bool) :
    X * fourierProj A a = fourierProj A a * X := by
  unfold fourierProj
  symm
  refine list_prod_comm fun y hy => ?_
  simp only [List.mem_map] at hy
  rcases hy with ⟨i, _, rfl⟩
  exact (fourierFactor_comm_elem (h i) (a i)).symm

theorem fourierProj_comm {n m : ℕ} {A : Fin n → R} {B : Fin m → R}
    (h : ∀ i j, A i * B j = B j * A i) (a : Fin n → Bool) (b : Fin m → Bool) :
    fourierProj A a * fourierProj B b = fourierProj B b * fourierProj A a := by
  unfold fourierProj
  refine list_prod_comm fun x hx => ?_
  simp only [List.mem_map] at hx
  rcases hx with ⟨i, _, rfl⟩
  symm
  refine list_prod_comm fun y hy => ?_
  simp only [List.mem_map] at hy
  rcases hy with ⟨j, _, rfl⟩
  exact (fourierFactor_comm (h i j) (a i) (b j)).symm

theorem fourierProj_mul_self {n : ℕ} {A : Fin n → R}
    (hinv : ∀ i, A i * A i = 1) (hcomm : ∀ i j, A i * A j = A j * A i)
    (a : Fin n → Bool) :
    fourierProj A a * fourierProj A a = fourierProj A a := by
  unfold fourierProj
  rw [list_prod_mul_prod_of_comm _ _ (by simp)]
  · congr 1
    rw [List.zipWith_map_left, List.zipWith_map_right]
    have hzip : ∀ (l : List (Fin n)),
        List.zipWith (fun x y => fourierFactor (a x) (A x) * fourierFactor (a y) (A y)) l l =
          l.map fun i => fourierFactor (a i) (A i) := by
      intro l
      induction l with
      | nil => rfl
      | cons i tl ih =>
          simp only [List.zipWith_cons_cons, List.map_cons, fourierFactor_mul_self (hinv i), ih]
    exact hzip (List.finRange n)
  · intro x hx y hy
    simp only [List.mem_map] at hx hy
    rcases hx with ⟨i, _, rfl⟩
    rcases hy with ⟨j, _, rfl⟩
    exact fourierFactor_comm (hcomm i j) (a i) (a j)

omit [Algebra ℂ R] in
theorem list_prod_eq_zero_of_mem {l : List R} (h0 : (0 : R) ∈ l) : l.prod = 0 := by
  induction l with
  | nil => cases h0
  | cons a tl ih =>
      rcases List.mem_cons.mp h0 with rfl | htl
      · simp
      · simp [ih htl]

theorem fourierProj_mul_ne {n : ℕ} {A : Fin n → R}
    (hinv : ∀ i, A i * A i = 1) (hcomm : ∀ i j, A i * A j = A j * A i)
    {a b : Fin n → Bool} (hne : a ≠ b) :
    fourierProj A a * fourierProj A b = 0 := by
  have hex : ∃ i, a i ≠ b i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨i₀, hi₀⟩
  unfold fourierProj
  rw [list_prod_mul_prod_of_comm _ _ (by simp)]
  · refine list_prod_eq_zero_of_mem ?_
    rw [List.zipWith_map_left, List.zipWith_map_right]
    have hmem : ∀ (l : List (Fin n)), i₀ ∈ l →
        (0 : R) ∈ List.zipWith (fun x y => fourierFactor (a x) (A x) * fourierFactor (b y) (A y)) l l := by
      intro l hl
      induction l with
      | nil => cases hl
      | cons j tl ih =>
          rcases List.mem_cons.mp hl with rfl | htl
          · simp only [List.zipWith_cons_cons, fourierFactor_mul_ne (hinv i₀) hi₀]
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih htl)
    exact hmem (List.finRange n) (List.mem_finRange i₀)
  · intro x hx y hy
    simp only [List.mem_map] at hx hy
    rcases hx with ⟨i, _, rfl⟩
    rcases hy with ⟨j, _, rfl⟩
    exact fourierFactor_comm (hcomm i j) (a i) (b j)

theorem mul_fourierProj {n : ℕ} {A : Fin n → R}
    (hinv : ∀ i, A i * A i = 1) (hcomm : ∀ i j, A i * A j = A j * A i)
    (a : Fin n → Bool) (i : Fin n) :
    A i * fourierProj A a = (if a i then (-1 : ℂ) else 1) • fourierProj A a := by
  unfold fourierProj
  have hgen : ∀ (l : List (Fin n)), i ∈ l →
      A i * (l.map fun j => fourierFactor (a j) (A j)).prod =
        (if a i then (-1 : ℂ) else 1) • (l.map fun j => fourierFactor (a j) (A j)).prod := by
    intro l hl
    induction l with
    | nil => cases hl
    | cons j tl ih =>
        simp only [List.map_cons, List.prod_cons]
        rcases List.mem_cons.mp hl with rfl | htl
        · rw [← mul_assoc, mul_fourierFactor (hinv i), Algebra.smul_mul_assoc]
        · rw [← mul_assoc, fourierFactor_comm_elem (hcomm i j), mul_assoc, ih htl,
              Algebra.mul_smul_comm]
  exact hgen (List.finRange n) (List.mem_finRange i)

theorem fourierProj_eq_zero_of_one {n : ℕ} {A : Fin n → R}
    {a : Fin n → Bool} {i : Fin n} (h1 : A i = 1) (ha : a i = true) :
    fourierProj A a = 0 := by
  unfold fourierProj
  refine list_prod_eq_zero_of_mem ?_
  refine List.mem_map.mpr ⟨i, List.mem_finRange i, ?_⟩
  rw [h1, ha, fourierFactor_one_true]

theorem sum_fourierProj : ∀ {n : ℕ} (A : Fin n → R),
    ∑ a : Fin n → Bool, fourierProj A a = 1
  | 0, A => by
      have huniq : Unique (Fin 0 → Bool) := inferInstance
      simp [fourierProj]
  | n + 1, A => by
      let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
        { toFun := fun a => (a 0, fun i => a i.succ)
          invFun := fun p => Fin.cases p.1 p.2
          left_inv := fun a => by ext i; refine Fin.cases rfl (fun _ => rfl) i
          right_inv := fun ⟨b, f⟩ => rfl }
      rw [← Equiv.sum_comp e.symm]
      rw [Fintype.sum_prod_type]
      have hstep : ∀ (b : Bool) (f : Fin n → Bool),
          fourierProj A (e.symm (b, f)) =
            fourierFactor b (A 0) * fourierProj (fun i => A i.succ) f := by
        intro b f
        unfold fourierProj
        rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
        rfl
      simp_rw [hstep, ← Finset.mul_sum, sum_fourierProj (fun i => A i.succ), mul_one]
      rw [Fintype.sum_bool, add_comm]
      exact fourierFactor_add (A 0)

end FourierProj

/-! ## Section 2: Parity evaluation of `Satisfies` and constraint words -/

theorem wordProd_append (u v : List ℕ) :
    wordProd (u ++ v) = wordProd u ++ wordProd v :=
  List.map_append

/-- Sign `(-1 : ℂ)` for `true`, `1` for `false`. -/
def boolSign (b : Bool) : ℂ := if b then (-1 : ℂ) else 1

theorem boolSign_mul_boolSign (a b : Bool) :
    boolSign a * boolSign b = boolSign (xor a b) := by
  cases a <;> cases b <;> simp [boolSign]

theorem neg_one_pow_count_zipWith_and : ∀ (c v : List Bool), c.length = v.length →
    ((-1 : ℂ) ^ ((List.zipWith (· && ·) c v).count true)) =
      ((List.range c.length).map fun k => boolSign (c.getD k false && v.getD k false)).prod
  | [], [], _ => by simp
  | a :: cs, b :: vs, hlen => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.zipWith_cons_cons, List.count_cons, List.length_cons, List.range_succ_eq_map,
          List.map_cons, List.prod_cons, List.map_map]
      have ih := neg_one_pow_count_zipWith_and cs vs hlen
      simp only [List.getD_cons_zero, Function.comp_def, List.getD_cons_succ]
      rw [← ih]
      cases a <;> cases b <;> simp [boolSign, pow_succ, mul_comm]

theorem prod_range_filter_boolSign (f : ℕ → Bool) (v : ℕ → Bool) : ∀ n : ℕ,
    (((List.range n).filter f).map fun i => boolSign (v i)).prod =
      ((List.range n).map fun i => boolSign (f i && v i)).prod
  | 0 => by simp
  | n + 1 => by
      rw [List.range_succ, List.filter_append, List.map_append, List.prod_append,
          List.map_append, List.prod_append, prod_range_filter_boolSign f v n]
      congr 1
      simp only [List.filter_cons, List.filter_nil]
      cases h : f n <;> simp [boolSign, h]

theorem list_prod_map_range_add (f : ℕ → ℂ) (m n : ℕ) :
    ((List.range (m + n)).map f).prod =
      ((List.range m).map f).prod * ((List.range n).map fun j => f (m + j)).prod := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [← add_assoc, List.range_succ, List.map_append, List.prod_append,
          List.map_singleton, List.prod_singleton, ih,
          List.range_succ, List.map_append, List.prod_append,
          List.map_singleton, List.prod_singleton, mul_assoc]

theorem getD_full_append_full_true (g : TailoredGameData)
    (x y : Fin (g.nV + 1)) (a b : Fin g.ansLen → Bool) :
    let v := g.full x a ++ g.full y b ++ [true]
    (∀ i < g.lenAt x.val, v.getD i false = TailoredGameData.bit a i) ∧
    (∀ j < g.lenAt y.val, v.getD (g.lenAt x.val + j) false = TailoredGameData.bit b j) ∧
    v.getD (g.lenAt x.val + g.lenAt y.val) false = true := by
  intro v
  have hlx : (g.full x a).length = g.lenAt x.val := by simp [TailoredGameData.full]
  have hly : (g.full y b).length = g.lenAt y.val := by simp [TailoredGameData.full]
  have hvlen : v.length = g.lenAt x.val + g.lenAt y.val + 1 := by
    simp [v, hlx, hly, add_assoc]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < v.length := by omega
    rw [list_getD_eq_getElem _ _ _ hi']
    simp only [v, List.append_assoc]
    rw [List.getElem_append_left (by omega)]
    simp [TailoredGameData.full]
  · intro j hj
    have hj' : g.lenAt x.val + j < v.length := by omega
    rw [list_getD_eq_getElem _ _ _ hj']
    simp only [v, List.append_assoc]
    rw [List.getElem_append_right (by omega)]
    have hsub : g.lenAt x.val + j - (g.full x a).length = j := by omega
    simp only [hsub]
    rw [List.getElem_append_left (by omega)]
    simp [TailoredGameData.full]
  · have hk' : g.lenAt x.val + g.lenAt y.val < v.length := by omega
    rw [list_getD_eq_getElem _ _ _ hk']
    simp only [v]
    rw [List.getElem_append_right (by simp [hlx, hly])]
    simp [hlx, hly]

theorem loopConstraint_sign (g : TailoredGameData) (x : Fin (g.nV + 1))
    (a : Fin g.ansLen → Bool) (c : List Bool)
    (hlen : c.length = g.lenAt x.val + g.lenAt x.val + 1) :
    let lx := g.lenAt x.val
    ((((List.range lx).filter fun i => xor (c.getD i false) (c.getD (lx + i) false)).map
        fun i => boolSign (TailoredGameData.bit a i)).prod *
      (if c.getD (lx + lx) false then (-1 : ℂ) else 1)) =
      (-1 : ℂ) ^ ((List.zipWith (· && ·) c (g.full x a ++ g.full x a ++ [true])).count true) := by
  intro lx
  have hvlen : c.length = (g.full x a ++ g.full x a ++ [true]).length := by
    simp [TailoredGameData.full, hlen, add_assoc]
  rw [neg_one_pow_count_zipWith_and c _ hvlen, hlen]
  rw [list_prod_map_range_add _ (lx + lx) 1, list_prod_map_range_add _ lx lx]
  obtain ⟨hv1, hv2, hv3⟩ := getD_full_append_full_true g x x a a
  rw [prod_range_filter_boolSign]
  have h1 : ((List.range 1).map fun j =>
      boolSign (c.getD (lx + lx + j) false &&
        (g.full x a ++ g.full x a ++ [true]).getD (lx + lx + j) false)).prod =
      (if c.getD (lx + lx) false then (-1 : ℂ) else 1) := by
    simp only [List.range_one, List.map_singleton, List.prod_singleton, add_zero]
    change boolSign (c.getD (lx + lx) false &&
      (g.full x a ++ g.full x a ++ [true]).getD (g.lenAt x.val + g.lenAt x.val) false) = _
    rw [hv3]
    simp [boolSign]
  rw [h1]
  congr 1
  have hzip : ∀ n : ℕ, n ≤ lx →
      ((List.range n).map fun i =>
        boolSign ((xor (c.getD i false) (c.getD (lx + i) false)) && TailoredGameData.bit a i)).prod =
      ((List.range n).map fun i =>
        boolSign (c.getD i false && (g.full x a ++ g.full x a ++ [true]).getD i false)).prod *
      ((List.range n).map fun i =>
        boolSign (c.getD (lx + i) false &&
          (g.full x a ++ g.full x a ++ [true]).getD (lx + i) false)).prod := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
        have hk : k < lx := by omega
        rw [List.range_succ, List.map_append, List.prod_append,
            List.map_append, List.prod_append, List.map_append, List.prod_append,
            ih (by omega)]
        simp only [List.map_singleton, List.prod_singleton]
        rw [hv1 k hk, hv2 k hk]
        have hpt : boolSign (xor (c.getD k false) (c.getD (lx + k) false) &&
              TailoredGameData.bit a k) =
            boolSign (c.getD k false && TailoredGameData.bit a k) *
            boolSign (c.getD (lx + k) false && TailoredGameData.bit a k) := by
          rw [boolSign_mul_boolSign]
          cases c.getD k false <;> cases c.getD (lx + k) false <;>
            cases TailoredGameData.bit a k <;> rfl
        rw [hpt]
        ring
  exact hzip lx le_rfl

theorem edgeConstraint_sign (g : TailoredGameData) (x y : Fin (g.nV + 1))
    (a b : Fin g.ansLen → Bool) (c : List Bool)
    (hlen : c.length = g.lenAt x.val + g.lenAt y.val + 1) :
    let lx := g.lenAt x.val
    let ly := g.lenAt y.val
    ((((List.range lx).filter fun i => c.getD i false).map
        fun i => boolSign (TailoredGameData.bit a i)).prod *
     (((List.range ly).filter fun j => c.getD (lx + j) false).map
        fun j => boolSign (TailoredGameData.bit b j)).prod *
      (if c.getD (lx + ly) false then (-1 : ℂ) else 1)) =
      (-1 : ℂ) ^ ((List.zipWith (· && ·) c (g.full x a ++ g.full y b ++ [true])).count true) := by
  intro lx ly
  have hvlen : c.length = (g.full x a ++ g.full y b ++ [true]).length := by
    simp [TailoredGameData.full, hlen, add_assoc]
  rw [neg_one_pow_count_zipWith_and c _ hvlen, hlen]
  rw [list_prod_map_range_add _ (lx + ly) 1, list_prod_map_range_add _ lx ly]
  obtain ⟨hv1, hv2, hv3⟩ := getD_full_append_full_true g x y a b
  rw [prod_range_filter_boolSign, prod_range_filter_boolSign]
  have h1 : ((List.range 1).map fun j =>
      boolSign (c.getD (lx + ly + j) false &&
        (g.full x a ++ g.full y b ++ [true]).getD (lx + ly + j) false)).prod =
      (if c.getD (lx + ly) false then (-1 : ℂ) else 1) := by
    simp only [List.range_one, List.map_singleton, List.prod_singleton, add_zero]
    change boolSign (c.getD (lx + ly) false &&
      (g.full x a ++ g.full y b ++ [true]).getD (g.lenAt x.val + g.lenAt y.val) false) = _
    rw [hv3]
    simp [boolSign]
  have h2 : ((List.range lx).map fun i => boolSign (c.getD i false && TailoredGameData.bit a i)) =
      ((List.range lx).map fun i =>
        boolSign (c.getD i false && (g.full x a ++ g.full y b ++ [true]).getD i false)) := by
    refine List.map_congr_left fun i hi => ?_
    rw [hv1 i (List.mem_range.mp hi)]
  have h3 : ((List.range ly).map fun j =>
        boolSign (c.getD (lx + j) false && TailoredGameData.bit b j)) =
      ((List.range ly).map fun j =>
        boolSign (c.getD (lx + j) false &&
          (g.full x a ++ g.full y b ++ [true]).getD (lx + j) false)) := by
    refine List.map_congr_left fun j hj => ?_
    rw [hv2 j (List.mem_range.mp hj)]
  rw [h1, h2, h3]

theorem neg_one_pow_eq_one_of_even {n : ℕ} (h : Even n) : (-1 : ℂ) ^ n = 1 :=
  h.neg_one_pow

theorem neg_one_pow_eq_neg_one_of_not_even {n : ℕ} (h : ¬ Even n) : (-1 : ℂ) ^ n = -1 :=
  (Nat.not_even_iff_odd.mp h).neg_one_pow

/-! ## Section 3: Matrix trace helpers (used in both Completeness and Soundness) -/

theorem trace_conjTranspose_mul_self_re_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ (Aᴴ * A).trace.re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  have h : (star (A j i) * A j i).re = (A j i).re * (A j i).re + (A j i).im * (A j i).im := by
    simp [Complex.mul_re]
  rw [h]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem trace_mul_re_nonneg_of_herm_idem {d : ℕ} {P Q : Matrix (Fin d) (Fin d) ℂ}
    (hPh : Pᴴ = P) (hPi : P * P = P) (hQh : Qᴴ = Q) (hQi : Q * Q = Q) :
    0 ≤ (P * Q).trace.re := by
  have heq : (P * Q).trace = ((P * Q)ᴴ * (P * Q)).trace := by
    calc
      (P * Q).trace = (P * P * (Q * Q)).trace := by rw [hPi, hQi]
      _ = ((P * P * Q) * Q).trace := by rw [Matrix.mul_assoc (P * P) Q Q]
      _ = (Q * (P * P * Q)).trace := Matrix.trace_mul_comm _ _
      _ = ((P * Q)ᴴ * (P * Q)).trace := by
          rw [Matrix.conjTranspose_mul, hPh, hQh]
          simp [Matrix.mul_assoc]
  rw [heq]
  exact trace_conjTranspose_mul_self_re_nonneg (P * Q)

theorem eq_zero_of_herm_idem_trace_re_eq_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hAh : Aᴴ = A) (hAi : A * A = A) (htr : A.trace.re = 0) : A = 0 := by
  have htr' : (Aᴴ * A).trace.re = 0 := by
    rw [hAh, hAi]
    exact htr
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum] at htr'
  ext j i
  have hnonneg : ∀ r ∈ (Finset.univ : Finset (Fin d)),
      0 ≤ ∑ k : Fin d, (star (A k r) * A k r).re := fun r _ =>
    Finset.sum_nonneg fun k _ => by
      have h : (star (A k r) * A k r).re = (A k r).re * (A k r).re + (A k r).im * (A k r).im := by
        simp [Complex.mul_re]
      rw [h]; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp htr' i (Finset.mem_univ i)
  have hnonneg2 : ∀ k ∈ (Finset.univ : Finset (Fin d)),
      0 ≤ (star (A k i) * A k i).re := fun k _ => by
    have h : (star (A k i) * A k i).re = (A k i).re * (A k i).re + (A k i).im * (A k i).im := by
      simp [Complex.mul_re]
    rw [h]; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg2).mp hi0 j (Finset.mem_univ j)
  have hsq : (A j i).re * (A j i).re + (A j i).im * (A j i).im = 0 := by
    simpa [Complex.mul_re] using hj0
  have hre : (A j i).re = 0 := by nlinarith
  have him : (A j i).im = 0 := by nlinarith
  exact Complex.ext hre him

/-! ## Section 4: Completeness (`HasPerfectZPC → ∃ N, HasPerfectAction N`) -/

section Completeness

/-- Bijection between `Bool × Fin m` and `Fin (2 * m)`. -/
def boolFinEquiv (m : ℕ) : Bool × Fin m ≃ Fin (2 * m) where
  toFun p := ⟨(if p.1 then m else 0) + p.2.val, by have := p.2.isLt; cases p.1 <;> simp <;> omega⟩
  invFun k := if h : k.val < m then (false, ⟨k.val, h⟩) else (true, ⟨k.val - m, by have := k.isLt; omega⟩)
  left_inv p := by
    rcases p with ⟨b, j⟩
    cases b
    · simp [j.isLt]
    · have h : ¬ (m + j.val < m) := by omega
      simp [h]
  right_inv k := by
    ext
    dsimp only
    have hk := k.isLt
    by_cases h : k.val < m
    · simp [h]
    · simp only [h, ↓reduceDIte, ↓reduceIte]
      omega

/-- Left permutation of `Bool × Fin m` induced by a signed permutation `(σ, s)`. -/
def signedPermToPerm {m : ℕ} (σ : Equiv.Perm (Fin m)) (s : Fin m → Bool) :
    Equiv.Perm (Bool × Fin m) where
  toFun p := (xor p.1 (s p.2), σ p.2)
  invFun p := (xor p.1 (s (σ⁻¹ p.2)), σ⁻¹ p.2)
  left_inv p := by
    rcases p with ⟨b, j⟩
    dsimp only
    have hinv : σ⁻¹ (σ j) = j := σ.symm_apply_apply j
    rw [hinv]
    ext
    · cases b <;> cases s j <;> rfl
    · rfl
  right_inv p := by
    rcases p with ⟨b, j⟩
    dsimp only
    have hinv : σ (σ⁻¹ j) = j := σ.apply_symm_apply j
    rw [hinv]
    ext
    · cases b <;> cases s (σ⁻¹ j) <;> rfl
    · rfl

theorem signedPermMatrix_one (m : ℕ) :
    signedPermMatrix (1 : Equiv.Perm (Fin m)) (fun _ => false) = 1 := by
  ext i j
  simp only [signedPermMatrix, Equiv.Perm.coe_one, id_eq, Bool.false_eq_true, ↓reduceIte,
    Matrix.one_apply]
  by_cases h : i = j <;> simp [h, eq_comm]

theorem signedPermMatrix_neg_one (m : ℕ) :
    signedPermMatrix (1 : Equiv.Perm (Fin m)) (fun _ => true) = -1 := by
  ext i j
  simp only [signedPermMatrix, Equiv.Perm.coe_one, id_eq, ↓reduceIte,
    Matrix.neg_apply, Matrix.one_apply]
  by_cases h : i = j <;> simp [h, eq_comm]

theorem signedPermMatrix_mul {m : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin m)) (s₁ s₂ : Fin m → Bool) :
    signedPermMatrix σ₁ s₁ * signedPermMatrix σ₂ s₂ =
      signedPermMatrix (σ₁ * σ₂) (fun k => xor (s₁ (σ₂ k)) (s₂ k)) := by
  ext i k
  simp only [Matrix.mul_apply, signedPermMatrix, Equiv.Perm.coe_mul, Function.comp_apply]
  rw [Finset.sum_eq_single (σ₂ k)]
  · simp only [↓reduceIte]
    by_cases h : σ₁ (σ₂ k) = i
    · simp only [h, ↓reduceIte]
      rcases Bool.eq_false_or_eq_true (s₁ (σ₂ k)) with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true (s₂ k) with h2 | h2 <;>
        simp [h1, h2]
    · simp [h]
  · intro j _ hne
    have hne' : σ₂ k ≠ j := hne.symm
    simp [hne']
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

theorem signedPermMatrix_injective {m : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin m)} {s₁ s₂ : Fin m → Bool}
    (h : signedPermMatrix σ₁ s₁ = signedPermMatrix σ₂ s₂) : σ₁ = σ₂ ∧ s₁ = s₂ := by
  have hσ : ∀ j, σ₂ j = σ₁ j := by
    intro j
    have hij := congrFun (congrFun h (σ₁ j)) j
    simp only [signedPermMatrix, ↓reduceIte] at hij
    by_contra hne
    simp only [hne, ↓reduceIte] at hij
    cases h1 : s₁ j <;> simp [h1] at hij
  have hσeq : σ₁ = σ₂ := Equiv.ext fun j => (hσ j).symm
  subst hσeq
  refine ⟨rfl, funext fun j => ?_⟩
  have hij := congrFun (congrFun h (σ₁ j)) j
  simp only [signedPermMatrix, ↓reduceIte] at hij
  cases h1 : s₁ j <;> cases h2 : s₂ j <;> simp [h1, h2] at hij ⊢ <;> norm_num at hij

theorem signedPermMatrix_invol_props {m : ℕ} {σ : Equiv.Perm (Fin m)} {s : Fin m → Bool}
    (hinv : signedPermMatrix σ s * signedPermMatrix σ s = 1) :
    σ * σ = 1 ∧ (∀ j, s (σ j) = s j) ∧ (signedPermMatrix σ s)ᴴ = signedPermMatrix σ s := by
  rw [signedPermMatrix_mul, ← signedPermMatrix_one] at hinv
  obtain ⟨hσ, hs⟩ := signedPermMatrix_injective hinv
  have hs' : ∀ j, s (σ j) = s j := by
    intro j
    have hj := congrFun hs j
    cases h1 : s (σ j) <;> cases h2 : s j <;> simp [h1, h2] at hj ⊢
  refine ⟨hσ, hs', ?_⟩
  ext i j
  simp only [Matrix.conjTranspose_apply, signedPermMatrix]
  have hiff : σ i = j ↔ σ j = i := by
    constructor
    · intro hij
      calc
        σ j = σ (σ i) := by rw [hij]
        _ = (σ * σ) i := rfl
        _ = i := by rw [hσ]; rfl
    · intro hji
      calc
        σ i = σ (σ j) := by rw [hji]
        _ = (σ * σ) j := rfl
        _ = j := by rw [hσ]; rfl
  by_cases h1 : σ i = j
  · have h2 : σ j = i := hiff.mp h1
    simp only [h1, h2, ↓reduceIte]
    rw [← h1, hs' i]
    cases s i <;> simp
  · have h2 : σ j ≠ i := fun h => h1 (hiff.mpr h)
    simp [h1, h2]

theorem signedPermToPerm_mul {m : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin m)) (s₁ s₂ : Fin m → Bool) :
    signedPermToPerm (σ₁ * σ₂) (fun k => xor (s₁ (σ₂ k)) (s₂ k)) =
      signedPermToPerm σ₁ s₁ * signedPermToPerm σ₂ s₂ := by
  ext ⟨b, j⟩
  · simp only [signedPermToPerm, Equiv.Perm.coe_mul, Equiv.coe_fn_mk, Function.comp_apply]
    cases b <;> cases s₁ (σ₂ j) <;> cases s₂ j <;> rfl
  · rfl

theorem signedPermToPerm_one (m : ℕ) :
    signedPermToPerm (1 : Equiv.Perm (Fin m)) (fun _ => false) = 1 := by
  ext ⟨b, j⟩
  · simp [signedPermToPerm]
  · rfl

theorem signedPermToPerm_invol {m : ℕ} {σ : Equiv.Perm (Fin m)} {s : Fin m → Bool}
    (hinv : signedPermMatrix σ s * signedPermMatrix σ s = 1) :
    (signedPermToPerm σ s)⁻¹ = signedPermToPerm σ s := by
  obtain ⟨hσ, hs, _⟩ := signedPermMatrix_invol_props hinv
  have hmul : signedPermToPerm σ s * signedPermToPerm σ s = 1 := by
    rw [← signedPermToPerm_mul, hσ]
    have hs0 : (fun k => xor (s (σ k)) (s k)) = fun _ => false := by
      ext k; rw [hs k]; cases s k <;> rfl
    rw [hs0, signedPermToPerm_one]
  exact inv_eq_of_mul_eq_one_right hmul

theorem signedPermMatrix_mulVec_single {m : ℕ} (σ : Equiv.Perm (Fin m)) (s : Fin m → Bool)
    (j : Fin m) :
    signedPermMatrix σ s *ᵥ Pi.single j (1 : ℂ) =
      boolSign (s j) • Pi.single (σ j) (1 : ℂ) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
    signedPermMatrix, boolSign]
  by_cases h : i = σ j
  · subst h; simp
  · have h' : σ j ≠ i := fun h1 => h h1.symm
    simp [h, h']

theorem signedPermToPerm_fix_iff {m : ℕ} (σ : Equiv.Perm (Fin m)) (s : Fin m → Bool)
    (p : Bool × Fin m) :
    signedPermToPerm σ s p = p ↔
      signedPermMatrix σ s *ᵥ Pi.single p.2 (1 : ℂ) = Pi.single p.2 (1 : ℂ) := by
  rcases p with ⟨b, j⟩
  rw [signedPermMatrix_mulVec_single]
  constructor
  · intro hfix
    have h1 : xor b (s j) = b := congrArg Prod.fst hfix
    have h2 : σ j = j := congrArg Prod.snd hfix
    have hs : s j = false := by cases b <;> cases hsj : s j <;> simp [hsj] at h1 ⊢
    rw [h2, hs]
    simp [boolSign]
  · intro hvec
    have hj := congrFun hvec (σ j)
    simp only [Pi.smul_apply, Pi.single_apply, ↓reduceIte, smul_eq_mul, mul_one, boolSign] at hj
    have hσ : σ j = j := by
      by_contra hne
      simp only [hne, ↓reduceIte] at hj
      cases hsj : s j <;> simp [hsj] at hj
    simp only [hσ, ↓reduceIte] at hj
    have hs : s j = false := by
      cases hsj : s j
      · rfl
      · simp [hsj] at hj; norm_num at hj
    ext
    · simp [signedPermToPerm, hs]
    · simp [signedPermToPerm, hσ]

/-- Matrix assigned to each generator index `k : ℕ` from a `PermStrategy g`. -/
noncomputable def genMat {g : TailoredGameData} (S : PermStrategy g) (k : ℕ) :
    Matrix (Fin S.m) (Fin S.m) ℂ :=
  if k = 0 then -1
  else if h1 : 0 < g.ansLen then
    if h2 : (k - 1) / g.ansLen < g.nV + 1 then
      S.U ⟨(k - 1) / g.ansLen, h2⟩ ⟨(k - 1) % g.ansLen, Nat.mod_lt _ h1⟩
    else 1
  else 1

theorem genMat_zero {g : TailoredGameData} (S : PermStrategy g) : genMat S 0 = -1 := by
  simp [genMat]

theorem genMat_genIdx {g : TailoredGameData} (S : PermStrategy g)
    (x : Fin (g.nV + 1)) (i : Fin g.ansLen) :
    genMat S (genIdx g x.val i.val) = S.U x i := by
  have hne : genIdx g x.val i.val ≠ 0 := genIdx_ne_zero g x.val i.val
  have hpos : 0 < g.ansLen := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hsub : genIdx g x.val i.val - 1 = g.ansLen * x.val + i.val := by
    unfold genIdx
    rw [ansLenList_eq, mul_comm x.val g.ansLen]
    omega
  have hdiv : (genIdx g x.val i.val - 1) / g.ansLen = x.val := by
    rw [hsub, Nat.mul_add_div hpos, Nat.div_eq_of_lt i.isLt, add_zero]
  have hmod : (genIdx g x.val i.val - 1) % g.ansLen = i.val := by
    rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  unfold genMat
  have h2 : (genIdx g x.val i.val - 1) / g.ansLen < g.nV + 1 := by rw [hdiv]; exact x.isLt
  simp only [hne, ↓reduceIte, hpos, ↓reduceDIte, h2]
  congr 1
  · exact Fin.ext hdiv
  · exact Fin.ext hmod

theorem genMat_signedPerm {g : TailoredGameData} (S : PermStrategy g) (k : ℕ) :
    ∃ σ s, genMat S k = signedPermMatrix σ s := by
  unfold genMat
  split_ifs
  · exact ⟨1, fun _ => true, (signedPermMatrix_neg_one S.m).symm⟩
  · exact S.signedPerm _ _
  · exact ⟨1, fun _ => false, (signedPermMatrix_one S.m).symm⟩
  · exact ⟨1, fun _ => false, (signedPermMatrix_one S.m).symm⟩

theorem genMat_invol {g : TailoredGameData} (S : PermStrategy g) (k : ℕ) :
    genMat S k * genMat S k = 1 := by
  unfold genMat
  split_ifs
  · simp
  · exact S.invol _ _
  · simp
  · simp

/-- Matrix product corresponding to a word `w` under `genMat S` (valid for involutive
generators). -/
noncomputable def matWord {g : TailoredGameData} (S : PermStrategy g) :
    Word → Matrix (Fin S.m) (Fin S.m) ℂ
  | [] => 1
  | (k, _) :: ws => (if k < nGen g then genMat S k else 1) * matWord S ws

theorem matWord_append {g : TailoredGameData} (S : PermStrategy g) (u v : Word) :
    matWord S (u ++ v) = matWord S u * matWord S v := by
  induction u with
  | nil => simp [matWord]
  | cons x xs ih =>
      rcases x with ⟨k, b⟩
      simp [matWord, ih, Matrix.mul_assoc]

/-- Right permutation action on `Fin (2 * S.m)` constructed from `S : PermStrategy g`. -/
noncomputable def permAct {g : TailoredGameData} (S : PermStrategy g) :
    Fin (nGen g) → Equiv.Perm (Fin (2 * S.m)) := fun k =>
  let h := genMat_signedPerm S k.val
  let σ := Classical.choose h
  let s := Classical.choose (Classical.choose_spec h)
  (boolFinEquiv S.m).permCongr (signedPermToPerm σ s)

theorem permAct_inv {g : TailoredGameData} (S : PermStrategy g) (k : Fin (nGen g)) :
    (permAct S k)⁻¹ = permAct S k := by
  have hspec := Classical.choose_spec (Classical.choose_spec (genMat_signedPerm S k.val))
  have hinv := genMat_invol S k.val
  rw [hspec] at hinv
  have hpi := signedPermToPerm_invol hinv
  apply inv_eq_of_mul_eq_one_right
  ext j
  simp only [permAct, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.permCongr_apply,
    Equiv.symm_apply_apply, Equiv.Perm.coe_one, id_eq]
  have h1 : signedPermToPerm (Classical.choose (genMat_signedPerm S k.val))
      (Classical.choose (Classical.choose_spec (genMat_signedPerm S k.val)))
      (signedPermToPerm (Classical.choose (genMat_signedPerm S k.val))
        (Classical.choose (Classical.choose_spec (genMat_signedPerm S k.val)))
        ((boolFinEquiv S.m).symm j)) = (boolFinEquiv S.m).symm j := by
    have hmul : signedPermToPerm (Classical.choose (genMat_signedPerm S k.val))
        (Classical.choose (Classical.choose_spec (genMat_signedPerm S k.val))) *
        signedPermToPerm (Classical.choose (genMat_signedPerm S k.val))
          (Classical.choose (Classical.choose_spec (genMat_signedPerm S k.val))) = 1 := by
      conv_lhs => arg 1; rw [← hpi]
      exact inv_mul_cancel _
    exact congrArg (fun f : Equiv.Perm (Bool × Fin S.m) => f ((boolFinEquiv S.m).symm j)) hmul
  rw [h1, Equiv.apply_symm_apply]

theorem matWord_signedPerm_and_actWord {g : TailoredGameData} (S : PermStrategy g) :
    ∀ (w : Word), ∃ σ s, matWord S w = signedPermMatrix σ s ∧
      ∀ p : Bool × Fin S.m,
        actWord (permAct S) (boolFinEquiv S.m p) w =
          boolFinEquiv S.m ((signedPermToPerm σ s)⁻¹ p)
  | [] => ⟨1, fun _ => false, (signedPermMatrix_one S.m).symm, fun p => by
      simp [actWord, signedPermToPerm_one]⟩
  | (k, inv) :: ws => by
      obtain ⟨σ₂, s₂, hmat₂, hact₂⟩ := matWord_signedPerm_and_actWord S ws
      by_cases hk : k < nGen g
      · let h := genMat_signedPerm S k
        let σ₁ := Classical.choose h
        let s₁ := Classical.choose (Classical.choose_spec h)
        have hmat₁ : genMat S k = signedPermMatrix σ₁ s₁ :=
          Classical.choose_spec (Classical.choose_spec h)
        have hinv₁ : signedPermMatrix σ₁ s₁ * signedPermMatrix σ₁ s₁ = 1 := by
          rw [← hmat₁]; exact genMat_invol S k
        have hpi₁ : (signedPermToPerm σ₁ s₁)⁻¹ = signedPermToPerm σ₁ s₁ :=
          signedPermToPerm_invol hinv₁
        refine ⟨σ₁ * σ₂, fun j => xor (s₁ (σ₂ j)) (s₂ j), ?_, ?_⟩
        · simp only [matWord, hk, ↓reduceIte, hmat₁, hmat₂, signedPermMatrix_mul]
        · intro p
          simp only [actWord, hk, ↓reduceDIte]
          have hstep : (if inv then (permAct S ⟨k, hk⟩)⁻¹ (boolFinEquiv S.m p)
              else permAct S ⟨k, hk⟩ (boolFinEquiv S.m p)) =
              boolFinEquiv S.m ((signedPermToPerm σ₁ s₁)⁻¹ p) := by
            have hinvk := permAct_inv S ⟨k, hk⟩
            have hactk : permAct S ⟨k, hk⟩ (boolFinEquiv S.m p) =
                boolFinEquiv S.m (signedPermToPerm σ₁ s₁ p) := by
              simp [permAct, σ₁, s₁]
            cases inv <;> simp [hinvk, hactk, hpi₁]
          rw [hstep, hact₂, signedPermToPerm_mul, _root_.mul_inv_rev]
          rfl
      · refine ⟨σ₂, s₂, ?_, ?_⟩
        · simp [matWord, hk, hmat₂]
        · intro p
          simp only [actWord, hk, ↓reduceDIte]
          exact hact₂ p

theorem actWord_fix_iff_matWord {g : TailoredGameData} (S : PermStrategy g)
    (p : Bool × Fin S.m) (w : Word) :
    actWord (permAct S) (boolFinEquiv S.m p) w = boolFinEquiv S.m p ↔
      matWord S w *ᵥ Pi.single p.2 (1 : ℂ) = Pi.single p.2 (1 : ℂ) := by
  obtain ⟨σ, s, hmat, hact⟩ := matWord_signedPerm_and_actWord S w
  rw [hact p, (boolFinEquiv S.m).injective.eq_iff, hmat, ← signedPermToPerm_fix_iff]
  constructor
  · intro h
    have := congrArg (signedPermToPerm σ s) h
    simpa using this.symm
  · intro h
    have := congrArg (⇑(signedPermToPerm σ s)⁻¹) h
    simpa using this.symm

theorem permStrategy_U_hermitian {g : TailoredGameData} (S : PermStrategy g)
    (x : Fin (g.nV + 1)) (i : Fin g.ansLen) :
    (S.U x i)ᴴ = S.U x i := by
  obtain ⟨σ, s, hU⟩ := S.signedPerm x i
  have hinv := S.invol x i
  rw [hU] at hinv ⊢
  exact (signedPermMatrix_invol_props hinv).2.2

theorem permStrategy_proj_hermitian {g : TailoredGameData} (S : PermStrategy g)
    (x : Fin (g.nV + 1)) (a : Fin g.ansLen → Bool) :
    (S.proj x a)ᴴ = S.proj x a := by
  have hgen : ∀ (l : List (Fin g.ansLen)),
      ((l.map fun i => fourierFactor (R := Matrix (Fin S.m) (Fin S.m) ℂ) (a i) (S.U x i)).prod)ᴴ =
        (l.map fun i => fourierFactor (R := Matrix (Fin S.m) (Fin S.m) ℂ) (a i) (S.U x i)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons i tl ih =>
        simp only [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul, ih]
        have hf : (fourierFactor (R := Matrix (Fin S.m) (Fin S.m) ℂ) (a i) (S.U x i))ᴴ =
            fourierFactor (R := Matrix (Fin S.m) (Fin S.m) ℂ) (a i) (S.U x i) := by
          unfold fourierFactor
          rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
              Matrix.conjTranspose_smul, permStrategy_U_hermitian]
          cases a i <;> simp
        rw [hf]
        refine list_prod_comm (R := Matrix (Fin S.m) (Fin S.m) ℂ) fun y hy => ?_
        simp only [List.mem_map] at hy
        rcases hy with ⟨j, _, rfl⟩
        exact fourierFactor_comm (R := Matrix (Fin S.m) (Fin S.m) ℂ) (S.comm x j i) (a j) (a i)
  exact hgen (List.finRange g.ansLen)

theorem permStrategy_proj_mul_eq_zero_of_not_accepts {g : TailoredGameData} (S : PermStrategy g)
    (hval : S.value = 1) {x y : Fin (g.nV + 1)} (hμ : 0 < g.toGame.μ x y)
    {a b : Fin g.ansLen → Bool} (hnot : ¬ g.Accepts x y a b) :
    S.proj x a * S.proj y b = 0 := by
  have hcomm_proj : S.proj x a * S.proj y b = S.proj y b * S.proj x a :=
    fourierProj_comm (S.commEdges x y hμ) a b
  have hP_herm : ∀ u c, (S.proj u c)ᴴ = S.proj u c := permStrategy_proj_hermitian S
  have hP_idem : ∀ u c, S.proj u c * S.proj u c = S.proj u c :=
    fun u c => fourierProj_mul_self (S.invol u) (S.comm u) c
  have hQ_herm : (S.proj x a * S.proj y b)ᴴ = S.proj x a * S.proj y b := by
    rw [Matrix.conjTranspose_mul, hP_herm, hP_herm, hcomm_proj]
  have hQ_idem : (S.proj x a * S.proj y b) * (S.proj x a * S.proj y b) =
      S.proj x a * S.proj y b := by
    calc
      (S.proj x a * S.proj y b) * (S.proj x a * S.proj y b)
          = S.proj x a * (S.proj y b * S.proj x a) * S.proj y b := by simp [Matrix.mul_assoc]
      _ = S.proj x a * (S.proj x a * S.proj y b) * S.proj y b := by rw [← hcomm_proj]
      _ = (S.proj x a * S.proj x a) * (S.proj y b * S.proj y b) := by simp [Matrix.mul_assoc]
      _ = S.proj x a * S.proj y b := by rw [hP_idem, hP_idem]
  have hm_pos : (0 : ℝ) < (S.m : ℝ) := Nat.cast_pos.mpr S.m_pos
  have htot :
      ∑ u : Fin (g.nV + 1), ∑ v : Fin (g.nV + 1), ∑ c : Fin g.ansLen → Bool,
        ∑ d : Fin g.ansLen → Bool,
        g.toGame.μ u v * ((S.proj u c * S.proj v d).trace.re / (S.m : ℝ)) = 1 := by
    have hinner : ∀ u v,
        ∑ c : Fin g.ansLen → Bool, ∑ d : Fin g.ansLen → Bool,
          g.toGame.μ u v * ((S.proj u c * S.proj v d).trace.re / (S.m : ℝ)) =
        g.toGame.μ u v := by
      intro u v
      simp_rw [← Finset.mul_sum, ← Finset.sum_div, ← Complex.re_sum, ← Matrix.trace_sum,
        ← Finset.mul_sum, ← Finset.sum_mul,
        show ∀ u c, S.proj u c = fourierProj (S.U u) c from fun _ _ => rfl, sum_fourierProj]
      simp [Matrix.trace_one, Complex.natCast_re, div_self hm_pos.ne']
    simp_rw [hinner]
    exact g.toGame.μ_sum_one
  have hdiff :
      ∑ u : Fin (g.nV + 1), ∑ v : Fin (g.nV + 1), ∑ c : Fin g.ansLen → Bool,
        ∑ d : Fin g.ansLen → Bool,
        g.toGame.μ u v * (if g.toGame.D u v c d then (0 : ℝ) else 1) *
          ((S.proj u c * S.proj v d).trace.re / (S.m : ℝ)) = 0 := by
    have hsub :
        (∑ u, ∑ v, ∑ c, ∑ d,
          g.toGame.μ u v * ((S.proj u c * S.proj v d).trace.re / (S.m : ℝ))) - S.value =
        ∑ u, ∑ v, ∑ c, ∑ d,
          g.toGame.μ u v * (if g.toGame.D u v c d then (0 : ℝ) else 1) *
            ((S.proj u c * S.proj v d).trace.re / (S.m : ℝ)) := by
      unfold PermStrategy.value
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      split_ifs <;> ring
    rw [← hsub, htot, hval, sub_self]
  have hterm_nonneg : ∀ u v c d,
      0 ≤ g.toGame.μ u v * (if g.toGame.D u v c d then (0 : ℝ) else 1) *
        ((S.proj u c * S.proj v d).trace.re / (S.m : ℝ)) := by
    intro u v c d
    have hμnn := g.toGame.μ_nonneg u v
    have htr := trace_mul_re_nonneg_of_herm_idem (hP_herm u c) (hP_idem u c) (hP_herm v d)
      (hP_idem v d)
    have h1 : 0 ≤ (if g.toGame.D u v c d then (0 : ℝ) else 1) := by split_ifs <;> norm_num
    positivity
  have hzero_x := (Finset.sum_eq_zero_iff_of_nonneg fun u _ =>
    Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ =>
      hterm_nonneg u v c d).mp hdiff x (Finset.mem_univ x)
  have hzero_y := (Finset.sum_eq_zero_iff_of_nonneg fun v _ =>
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ =>
      hterm_nonneg x v c d).mp hzero_x y (Finset.mem_univ y)
  have hzero_a := (Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
    Finset.sum_nonneg fun d _ => hterm_nonneg x y c d).mp hzero_y a (Finset.mem_univ a)
  have hzero_b := (Finset.sum_eq_zero_iff_of_nonneg fun d _ =>
    hterm_nonneg x y a d).mp hzero_a b (Finset.mem_univ b)
  have hD : g.toGame.D x y a b = false := by
    change decide (g.Accepts x y a b) = false
    exact decide_eq_false hnot
  rw [hD] at hzero_b
  simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at hzero_b
  have htr0 : (S.proj x a * S.proj y b).trace.re = 0 := by
    rcases mul_eq_zero.mp hzero_b with hμ0 | hdiv0
    · linarith
    · exact (div_eq_zero_iff.mp hdiv0).resolve_right hm_pos.ne'
  exact eq_zero_of_herm_idem_trace_re_eq_zero hQ_herm hQ_idem htr0

theorem zAligned_eigen {g : TailoredGameData} (S : PermStrategy g)
    (x : Fin (g.nV + 1)) (i : Fin g.ansLen) (hi : i.val < g.lenRAt x.val) (j : Fin S.m) :
    ∃ b : Bool, S.U x i *ᵥ Pi.single j (1 : ℂ) = boolSign b • Pi.single j (1 : ℂ) := by
  obtain ⟨σ, s, hU⟩ := S.signedPerm x i
  have hdiag := S.zAligned x i hi
  have hσj : σ j = j := by
    by_contra hne
    have h0 := hdiag hne
    rw [hU] at h0
    simp only [signedPermMatrix, ↓reduceIte] at h0
    cases hsj : s j <;> simp [hsj] at h0
  refine ⟨s j, ?_⟩
  rw [hU, signedPermMatrix_mulVec_single, hσj]

theorem matWord_wordProd_mul_proj_loop {g : TailoredGameData} (S : PermStrategy g)
    (x : Fin (g.nV + 1)) (a : Fin g.ansLen → Bool) (c : List Bool)
    (hlen : c.length = g.lenAt x.val + g.lenAt x.val + 1) :
    matWord S (loopConstraintWord g x.val c) * S.proj x a =
      ((-1 : ℂ) ^ ((List.zipWith (· && ·) c (g.full x a ++ g.full x a ++ [true])).count true)) •
        S.proj x a := by
  unfold loopConstraintWord
  rw [ite_eq_left_iff.mpr (fun h => absurd hlen h)]
  have h1 : matWord S (wordProd
      (((List.range (g.lenAt x.val)).filter fun i =>
          xor (c.getD i false) (c.getD (g.lenAt x.val + i) false)).map
        (fun i => genIdx g x.val i))) * S.proj x a =
      (((List.range (g.lenAt x.val)).filter fun i =>
          xor (c.getD i false) (c.getD (g.lenAt x.val + i) false)).map
        fun i => boolSign (TailoredGameData.bit a i)).prod • S.proj x a := by
    have haux : ∀ (l : List ℕ), (∀ i ∈ l, i < g.lenAt x.val) →
        matWord S (wordProd (l.map fun i => genIdx g x.val i)) * S.proj x a =
          (l.map fun i => boolSign (TailoredGameData.bit a i)).prod • S.proj x a := by
      intro l
      induction l with
      | nil => intro _; simp [wordProd, matWord]
      | cons i tl ih =>
          intro hlt
          have hi : i < g.lenAt x.val := hlt i List.mem_cons_self
          have hiA : i < g.ansLen := lt_of_lt_of_le hi (lenAt_le_ansLen g x.isLt)
          have hgi : genIdx g x.val i < nGen g := genIdx_lt_nGen g x.isLt hiA
          rw [List.map_cons, wordProd, List.map_cons, matWord,
              ite_eq_left_iff.mpr (fun h => absurd hgi h), Matrix.mul_assoc]
          change genMat S (genIdx g x.val i) *
              (matWord S (wordProd (tl.map fun i => genIdx g x.val i)) * S.proj x a) = _
          rw [ih (fun k hk => hlt k (List.mem_cons_of_mem _ hk)), Matrix.mul_smul]
          have hgen : genMat S (genIdx g x.val i) = S.U x ⟨i, hiA⟩ := genMat_genIdx S x ⟨i, hiA⟩
          rw [hgen, show S.proj x a = fourierProj (S.U x) a from rfl,
              mul_fourierProj (S.invol x) (S.comm x) a ⟨i, hiA⟩, smul_smul,
              List.map_cons, List.prod_cons]
          congr 1
          simp [boolSign, TailoredGameData.bit, hiA, mul_comm]
    exact haux _ fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1
  rw [wordProd_append, matWord_append, Matrix.mul_assoc]
  have htail : matWord S (wordProd (if c.getD (g.lenAt x.val + g.lenAt x.val) false then [0] else [])) *
      S.proj x a =
      (if c.getD (g.lenAt x.val + g.lenAt x.val) false then (-1 : ℂ) else 1) • S.proj x a := by
    split_ifs <;> simp [wordProd, matWord, nGen_pos, genMat_zero]
  rw [htail, Matrix.mul_smul, h1, smul_smul, mul_comm]
  rw [loopConstraint_sign g x a c hlen]

theorem matWord_wordProd_mul_proj_edge {g : TailoredGameData} (S : PermStrategy g)
    {x y : Fin (g.nV + 1)} (hμ : 0 < g.toGame.μ x y)
    (a b : Fin g.ansLen → Bool) (c : List Bool)
    (hlen : c.length = g.lenAt x.val + g.lenAt y.val + 1) :
    matWord S (edgeConstraintWord g x.val y.val c) * (S.proj x a * S.proj y b) =
      ((-1 : ℂ) ^ ((List.zipWith (· && ·) c (g.full x a ++ g.full y b ++ [true])).count true)) •
        (S.proj x a * S.proj y b) := by
  unfold edgeConstraintWord
  rw [ite_eq_left_iff.mpr (fun h => absurd hlen h)]
  have hcomm_xy : S.proj x a * S.proj y b = S.proj y b * S.proj x a :=
    fourierProj_comm (S.commEdges x y hμ) a b
  have hauxX : ∀ (l : List ℕ), (∀ i ∈ l, i < g.lenAt x.val) →
      matWord S (wordProd (l.map fun i => genIdx g x.val i)) * (S.proj x a * S.proj y b) =
        (l.map fun i => boolSign (TailoredGameData.bit a i)).prod • (S.proj x a * S.proj y b) := by
    intro l
    induction l with
    | nil => intro _; simp [wordProd, matWord]
    | cons i tl ih =>
        intro hlt
        have hi : i < g.lenAt x.val := hlt i List.mem_cons_self
        have hiA : i < g.ansLen := lt_of_lt_of_le hi (lenAt_le_ansLen g x.isLt)
        have hgi : genIdx g x.val i < nGen g := genIdx_lt_nGen g x.isLt hiA
        rw [List.map_cons, wordProd, List.map_cons, matWord,
            ite_eq_left_iff.mpr (fun h => absurd hgi h), Matrix.mul_assoc]
        change genMat S (genIdx g x.val i) *
            (matWord S (wordProd (tl.map fun i => genIdx g x.val i)) *
              (S.proj x a * S.proj y b)) = _
        rw [ih (fun k hk => hlt k (List.mem_cons_of_mem _ hk)), Matrix.mul_smul, ← Matrix.mul_assoc]
        have hgen : genMat S (genIdx g x.val i) = S.U x ⟨i, hiA⟩ := genMat_genIdx S x ⟨i, hiA⟩
        rw [hgen, show S.proj x a = fourierProj (S.U x) a from rfl,
            mul_fourierProj (S.invol x) (S.comm x) a ⟨i, hiA⟩, Matrix.smul_mul, smul_smul,
            List.map_cons, List.prod_cons]
        congr 1
        simp [boolSign, TailoredGameData.bit, hiA, mul_comm]
  have hauxY : ∀ (l : List ℕ), (∀ j ∈ l, j < g.lenAt y.val) →
      matWord S (wordProd (l.map fun j => genIdx g y.val j)) * (S.proj x a * S.proj y b) =
        (l.map fun j => boolSign (TailoredGameData.bit b j)).prod • (S.proj x a * S.proj y b) := by
    intro l
    induction l with
    | nil => intro _; simp [wordProd, matWord]
    | cons j tl ih =>
        intro hlt
        have hj : j < g.lenAt y.val := hlt j List.mem_cons_self
        have hjA : j < g.ansLen := lt_of_lt_of_le hj (lenAt_le_ansLen g y.isLt)
        have hgj : genIdx g y.val j < nGen g := genIdx_lt_nGen g y.isLt hjA
        rw [List.map_cons, wordProd, List.map_cons, matWord,
            ite_eq_left_iff.mpr (fun h => absurd hgj h), Matrix.mul_assoc]
        change genMat S (genIdx g y.val j) *
            (matWord S (wordProd (tl.map fun j => genIdx g y.val j)) *
              (S.proj x a * S.proj y b)) = _
        rw [ih (fun k hk => hlt k (List.mem_cons_of_mem _ hk)), Matrix.mul_smul,
            hcomm_xy, ← Matrix.mul_assoc]
        have hgen : genMat S (genIdx g y.val j) = S.U y ⟨j, hjA⟩ := genMat_genIdx S y ⟨j, hjA⟩
        rw [hgen, show S.proj y b = fourierProj (S.U y) b from rfl,
            mul_fourierProj (S.invol y) (S.comm y) b ⟨j, hjA⟩, Matrix.smul_mul]
        change (List.map (fun j => boolSign (TailoredGameData.bit b j)) tl).prod •
            (if b ⟨j, hjA⟩ = true then (-1 : ℂ) else 1) • (S.proj y b * S.proj x a) = _
        rw [← hcomm_xy, smul_smul, List.map_cons, List.prod_cons]
        congr 1
        simp [boolSign, TailoredGameData.bit, hjA, mul_comm]
  rw [wordProd_append, wordProd_append, matWord_append, matWord_append, Matrix.mul_assoc,
      Matrix.mul_assoc]
  have htail : matWord S (wordProd (if c.getD (g.lenAt x.val + g.lenAt y.val) false = true then [0] else [])) *
      (S.proj x a * S.proj y b) =
      (if c.getD (g.lenAt x.val + g.lenAt y.val) false then (-1 : ℂ) else 1) •
        (S.proj x a * S.proj y b) := by
    split_ifs <;> simp [wordProd, matWord, nGen_pos, genMat_zero]
  rw [htail, Matrix.mul_smul,
      hauxY _ (fun j hj => List.mem_range.mp (List.mem_filter.mp hj).1),
      Matrix.mul_smul, Matrix.mul_smul,
      hauxX _ (fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1),
      smul_smul, smul_smul]
  rw [← edgeConstraint_sign g x y a b c hlen]
  congr 1
  ring

theorem completeness_of_hasPerfectZPC (g : TailoredGameData) (h : g.HasPerfectZPC) :
    ∃ N, (tailoredToPermTest g).HasPerfectAction N := by
  rcases h with ⟨S, hval⟩
  refine ⟨2 * S.m, by have := S.m_pos; omega, permAct S, fun idx => ?_⟩
  have hidx : idx = boolFinEquiv S.m ((boolFinEquiv S.m).symm idx) := by simp
  rw [hidx]
  set p := (boolFinEquiv S.m).symm idx
  change (ofSymClauses (nGen g) (allSymClauses g)).eval
    ((ofSymClauses (nGen g) (allSymClauses g)).testedWords.map
      (fun w => decide (actWord (nGen := nGen g) (permAct S) (boolFinEquiv S.m p) w =
        boolFinEquiv S.m p))) = true
  rw [eval_ofSymClauses]
  intro cl hcl
  simp only [allSymClauses, List.mem_append] at hcl
  rcases hcl with (hcl1 | hcl2) | hcl3
  · -- Rule 1
    simp only [rule1Clauses, withinVertexClauses, edgeCommClauses, List.mem_append,
      List.mem_singleton, List.mem_flatMap, List.mem_range, List.mem_map] at hcl1
    rcases hcl1 with ((rfl | ⟨s, hs, hscl⟩) | ⟨x, hx, i, hi, j, hj, rfl⟩) |
        ⟨q, hq, i, hi, j, hj, rfl⟩
    · -- wordJ does not return
      refine ⟨(wordJ, false), List.mem_singleton_self _, ?_⟩
      dsimp only
      simp only [decide_eq_false_iff_not, actWord_fix_iff_matWord, wordJ, matWord,
        nGen_pos g, ↓reduceIte, genMat_zero, Matrix.mul_one, Matrix.neg_mulVec, Matrix.one_mulVec]
      intro heq
      have h1 := congrFun heq p.2
      simp only [Pi.neg_apply, Pi.single_eq_same] at h1
      norm_num at h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hscl
      rcases hscl with rfl | rfl
      · -- wordSq s returns
        refine ⟨(wordSq s, true), List.mem_singleton_self _, ?_⟩
        dsimp only
        simp only [decide_eq_true_iff, actWord_fix_iff_matWord, wordSq, matWord, hs, ↓reduceIte,
          Matrix.mul_one, genMat_invol, Matrix.one_mulVec]
      · -- wordComm s 0 returns
        refine ⟨(wordComm s 0, true), List.mem_singleton_self _, ?_⟩
        dsimp only
        simp only [decide_eq_true_iff, wordComm, actWord_freeReduce, actWord_fix_iff_matWord,
          matWord, hs, nGen_pos g, ↓reduceIte, genMat_zero, Matrix.mul_one]
        have h1 : genMat S s * (-1 * (genMat S s * -1)) = 1 := by
          simp [genMat_invol]
        rw [h1, Matrix.one_mulVec]
    · -- within-question commutator returns
      refine ⟨(wordComm (genIdx g x i) (genIdx g x j), true), List.mem_singleton_self _, ?_⟩
      dsimp only
      have hiA := lt_of_lt_of_le hi (lenAt_le_ansLen g hx)
      have hjA := lt_of_lt_of_le hj (lenAt_le_ansLen g hx)
      have hsi := genIdx_lt_nGen g hx hiA
      have hsj := genIdx_lt_nGen g hx hjA
      simp only [decide_eq_true_iff, wordComm, actWord_freeReduce, actWord_fix_iff_matWord,
        matWord, hsi, hsj, ↓reduceIte, Matrix.mul_one]
      rw [genMat_genIdx S ⟨x, hx⟩ ⟨i, hiA⟩, genMat_genIdx S ⟨x, hx⟩ ⟨j, hjA⟩]
      have h1 : S.U ⟨x, hx⟩ ⟨i, hiA⟩ * (S.U ⟨x, hx⟩ ⟨j, hjA⟩ *
          (S.U ⟨x, hx⟩ ⟨i, hiA⟩ * S.U ⟨x, hx⟩ ⟨j, hjA⟩)) = 1 := by
        calc
          S.U ⟨x, hx⟩ ⟨i, hiA⟩ * (S.U ⟨x, hx⟩ ⟨j, hjA⟩ *
              (S.U ⟨x, hx⟩ ⟨i, hiA⟩ * S.U ⟨x, hx⟩ ⟨j, hjA⟩))
              = S.U ⟨x, hx⟩ ⟨i, hiA⟩ * ((S.U ⟨x, hx⟩ ⟨j, hjA⟩ * S.U ⟨x, hx⟩ ⟨i, hiA⟩) *
                  S.U ⟨x, hx⟩ ⟨j, hjA⟩) := by rw [Matrix.mul_assoc (S.U ⟨x, hx⟩ ⟨j, hjA⟩)]
          _ = S.U ⟨x, hx⟩ ⟨i, hiA⟩ * ((S.U ⟨x, hx⟩ ⟨i, hiA⟩ * S.U ⟨x, hx⟩ ⟨j, hjA⟩) *
                  S.U ⟨x, hx⟩ ⟨j, hjA⟩) := by rw [S.comm ⟨x, hx⟩ ⟨j, hjA⟩ ⟨i, hiA⟩]
          _ = (S.U ⟨x, hx⟩ ⟨i, hiA⟩ * S.U ⟨x, hx⟩ ⟨i, hiA⟩) *
              (S.U ⟨x, hx⟩ ⟨j, hjA⟩ * S.U ⟨x, hx⟩ ⟨j, hjA⟩) := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [S.invol, S.invol, Matrix.mul_one]
      rw [h1, Matrix.one_mulVec]
    · -- across-edge commutator returns
      refine ⟨(wordComm (genIdx g q.1 i) (genIdx g q.2 j), true), List.mem_singleton_self _, ?_⟩
      dsimp only
      have ⟨hq1, hq2⟩ := mem_supportedEdges_bounds g hq
      have hμ : 0 < g.toGame.μ ⟨q.1, hq1⟩ ⟨q.2, hq2⟩ :=
        (mem_supportedEdges_iff g ⟨q.1, hq1⟩ ⟨q.2, hq2⟩).mp hq
      have hiA := lt_of_lt_of_le hi (lenAt_le_ansLen g hq1)
      have hjA := lt_of_lt_of_le hj (lenAt_le_ansLen g hq2)
      have hsi := genIdx_lt_nGen g hq1 hiA
      have hsj := genIdx_lt_nGen g hq2 hjA
      simp only [decide_eq_true_iff, wordComm, actWord_freeReduce, actWord_fix_iff_matWord,
        matWord, hsi, hsj, ↓reduceIte, Matrix.mul_one]
      rw [genMat_genIdx S ⟨q.1, hq1⟩ ⟨i, hiA⟩, genMat_genIdx S ⟨q.2, hq2⟩ ⟨j, hjA⟩]
      have h1 : S.U ⟨q.1, hq1⟩ ⟨i, hiA⟩ * (S.U ⟨q.2, hq2⟩ ⟨j, hjA⟩ *
          (S.U ⟨q.1, hq1⟩ ⟨i, hiA⟩ * S.U ⟨q.2, hq2⟩ ⟨j, hjA⟩)) = 1 := by
        calc
          S.U ⟨q.1, hq1⟩ ⟨i, hiA⟩ * (S.U ⟨q.2, hq2⟩ ⟨j, hjA⟩ *
              (S.U ⟨q.1, hq1⟩ ⟨i, hiA⟩ * S.U ⟨q.2, hq2⟩ ⟨j, hjA⟩))
              = S.U ⟨q.1, hq1⟩ ⟨i, hiA⟩ * ((S.U ⟨q.2, hq2⟩ ⟨j, hjA⟩ * S.U ⟨q.1, hq1⟩ ⟨i, hiA⟩) *
                  S.U ⟨q.2, hq2⟩ ⟨j, hjA⟩) := by rw [Matrix.mul_assoc (S.U ⟨q.2, hq2⟩ ⟨j, hjA⟩)]
          _ = S.U ⟨q.1, hq1⟩ ⟨i, hiA⟩ * ((S.U ⟨q.1, hq1⟩ ⟨i, hiA⟩ * S.U ⟨q.2, hq2⟩ ⟨j, hjA⟩) *
                  S.U ⟨q.2, hq2⟩ ⟨j, hjA⟩) := by
                rw [← S.commEdges ⟨q.1, hq1⟩ ⟨q.2, hq2⟩ hμ ⟨i, hiA⟩ ⟨j, hjA⟩]
          _ = (S.U ⟨q.1, hq1⟩ ⟨i, hiA⟩ * S.U ⟨q.1, hq1⟩ ⟨i, hiA⟩) *
              (S.U ⟨q.2, hq2⟩ ⟨j, hjA⟩ * S.U ⟨q.2, hq2⟩ ⟨j, hjA⟩) := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [S.invol, S.invol, Matrix.mul_one]
      rw [h1, Matrix.one_mulVec]
  · -- Rule 2
    simp only [rule2Clauses, List.mem_flatMap, List.mem_range] at hcl2
    rcases hcl2 with ⟨x, hx, i, hi, hcl⟩
    have hiA := lt_of_lt_of_le (lt_of_lt_of_le hi (lenRAt_le_lenAt g x)) (lenAt_le_ansLen g hx)
    have hsi := genIdx_lt_nGen g hx hiA
    obtain ⟨b, hb⟩ := zAligned_eigen S ⟨x, hx⟩ ⟨i, hiA⟩ hi p.2
    have hX : actWord (permAct S) (boolFinEquiv S.m p) (wordGen (genIdx g x i)) =
        boolFinEquiv S.m p ↔ b = false := by
      rw [actWord_fix_iff_matWord]
      simp only [wordGen, matWord, hsi, ↓reduceIte, Matrix.mul_one,
        genMat_genIdx S ⟨x, hx⟩ ⟨i, hiA⟩, hb]
      cases b
      · simp [boolSign]
      · simp only [boolSign, ↓reduceIte, neg_smul, one_smul, Bool.true_eq_false, iff_false]
        intro heq; have h1 := congrFun heq p.2
        simp only [Pi.neg_apply, Pi.single_eq_same] at h1; norm_num at h1
    have hJX : actWord (permAct S) (boolFinEquiv S.m p) (wordJGen (genIdx g x i)) =
        boolFinEquiv S.m p ↔ b = true := by
      rw [actWord_fix_iff_matWord]
      simp only [wordJGen, matWord, nGen_pos g, hsi, ↓reduceIte, genMat_zero, Matrix.mul_one,
        genMat_genIdx S ⟨x, hx⟩ ⟨i, hiA⟩, Matrix.neg_mul, Matrix.one_mul, Matrix.neg_mulVec, hb]
      cases b
      · simp only [boolSign, Bool.false_eq_true, ↓reduceIte, one_smul, iff_false]
        intro heq; have h1 := congrFun heq p.2
        simp only [Pi.neg_apply, Pi.single_eq_same] at h1; norm_num at h1
      · simp [boolSign]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl
    · cases hbval : b
      · exact ⟨(wordGen (genIdx g x i), true), List.mem_cons_self,
          decide_eq_true (hX.mpr hbval)⟩
      · exact ⟨(wordJGen (genIdx g x i), true), List.mem_cons_of_mem _ List.mem_cons_self,
          decide_eq_true (hJX.mpr hbval)⟩
    · cases hbval : b
      · refine ⟨(wordJGen (genIdx g x i), false), List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        dsimp only
        exact decide_eq_false (fun h => by rw [hJX] at h; cases h.symm.trans hbval)
      · refine ⟨(wordGen (genIdx g x i), false), List.mem_cons_self, ?_⟩
        dsimp only
        exact decide_eq_false (fun h => by rw [hX] at h; cases h.symm.trans hbval)
  · -- Rule 3
    simp only [rule3Clauses, List.mem_flatMap] at hcl3
    rcases hcl3 with ⟨q, hq, e, he, hcl⟩
    have ⟨hq1, hq2⟩ := mem_supportedEdges_bounds g hq
    let x : Fin (g.nV + 1) := ⟨q.1, hq1⟩
    let y : Fin (g.nV + 1) := ⟨q.2, hq2⟩
    have hμ : 0 < g.toGame.μ x y := (mem_supportedEdges_iff g x y).mp hq
    -- Helper: if readable bit at (v, i) matches γbit then proj v a *ᵥ e_{p.2} = 0 whenever a i ≠ γbit
    have hproj_kill : ∀ (v : Fin (g.nV + 1)) (a : Fin g.ansLen → Bool) (i : ℕ)
        (hi : i < g.lenRAt v.val) (γbit : Bool),
        decide (actWord (permAct S) (boolFinEquiv S.m p) (wordJGen (genIdx g v.val i)) =
          boolFinEquiv S.m p) = γbit →
        TailoredGameData.bit a i ≠ γbit →
        S.proj v a *ᵥ Pi.single p.2 (1 : ℂ) = 0 := by
      intro v a i hi γbit hret hne
      have hiA := lt_of_lt_of_le (lt_of_lt_of_le hi (lenRAt_le_lenAt g v.val)) (lenAt_le_ansLen g v.isLt)
      have hsi := genIdx_lt_nGen g v.isLt hiA
      obtain ⟨b, hb⟩ := zAligned_eigen S v ⟨i, hiA⟩ hi p.2
      have hb_eq : b = γbit := by
        have hJX : actWord (permAct S) (boolFinEquiv S.m p) (wordJGen (genIdx g v.val i)) =
            boolFinEquiv S.m p ↔ b = true := by
          rw [actWord_fix_iff_matWord]
          simp only [wordJGen, matWord, nGen_pos g, hsi, ↓reduceIte, genMat_zero,
            Matrix.mul_one, genMat_genIdx S v ⟨i, hiA⟩, Matrix.neg_mul, Matrix.one_mul,
            Matrix.neg_mulVec, hb]
          cases b
          · simp only [boolSign, Bool.false_eq_true, ↓reduceIte, one_smul, iff_false]
            intro heq; have h1 := congrFun heq p.2
            simp only [Pi.neg_apply, Pi.single_eq_same] at h1; norm_num at h1
          · simp [boolSign]
        rw [← hret]
        cases b <;> simp [hJX]
      subst hb_eq
      have hne' : a ⟨i, hiA⟩ ≠ b := by
        simpa [TailoredGameData.bit, hiA] using hne
      have h1 : S.U v ⟨i, hiA⟩ *ᵥ (S.proj v a *ᵥ Pi.single p.2 (1 : ℂ)) =
          boolSign (a ⟨i, hiA⟩) • (S.proj v a *ᵥ Pi.single p.2 (1 : ℂ)) := by
        rw [Matrix.mulVec_mulVec, show S.proj v a = fourierProj (S.U v) a from rfl,
            mul_fourierProj (S.invol v) (S.comm v) a ⟨i, hiA⟩, Matrix.smul_mulVec]
        rfl
      have h2 : S.U v ⟨i, hiA⟩ *ᵥ (S.proj v a *ᵥ Pi.single p.2 (1 : ℂ)) =
          boolSign b • (S.proj v a *ᵥ Pi.single p.2 (1 : ℂ)) := by
        rw [Matrix.mulVec_mulVec,
            show S.proj v a = fourierProj (S.U v) a from rfl,
            fourierProj_comm_elem (S.comm v ⟨i, hiA⟩) a,
            ← Matrix.mulVec_mulVec, hb, Matrix.mulVec_smul]
      have h3 : boolSign (a ⟨i, hiA⟩) • (S.proj v a *ᵥ Pi.single p.2 (1 : ℂ)) =
          boolSign b • (S.proj v a *ᵥ Pi.single p.2 (1 : ℂ)) := h1.symm.trans h2
      have hneg : boolSign (a ⟨i, hiA⟩) = - boolSign b := by
        cases hbi : a ⟨i, hiA⟩ <;> cases hb' : b <;> simp [boolSign, hbi, hb'] at hne' ⊢
      rw [hneg, neg_smul] at h3
      have hzero : (2 : ℂ) • (boolSign b • (S.proj v a *ᵥ Pi.single p.2 (1 : ℂ))) = 0 := by
        rw [two_smul]
        calc
          boolSign b • (S.proj v a *ᵥ Pi.single p.2 1) +
              boolSign b • (S.proj v a *ᵥ Pi.single p.2 1)
              = -(boolSign b • (S.proj v a *ᵥ Pi.single p.2 1)) +
                  boolSign b • (S.proj v a *ᵥ Pi.single p.2 1) := by rw [h3]
          _ = 0 := neg_add_cancel _
      have h2ne : (2 : ℂ) ≠ 0 := by norm_num
      have hbsne : boolSign b ≠ 0 := by cases b <;> simp [boolSign]
      have hinner := (smul_eq_zero.mp hzero).resolve_left h2ne
      exact (smul_eq_zero.mp hinner).resolve_left hbsne
    unfold constraintClauses at hcl
    split_ifs at hcl with hmatch hxy hrep
    · -- Loop case: q.1 = q.2
      simp only [List.mem_singleton] at hcl
      subst hcl
      rcases hmatch with ⟨he1, he2, hγlen⟩
      -- Either some premise literal is satisfied, or all readable bits match
      by_cases hprem : ∃ i < g.lenRAt q.1,
          decide (actWord (permAct S) (boolFinEquiv S.m p) (wordJGen (genIdx g q.1 i)) =
            boolFinEquiv S.m p) = !(e.2.2.1.getD i false)
      · rcases hprem with ⟨i, hi, hret⟩
        refine ⟨(wordJGen (genIdx g q.1 i), !(e.2.2.1.getD i false)), ?_, hret⟩
        exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, by simp⟩)
      · push Not at hprem
        have hbits : ∀ i < g.lenRAt q.1,
            decide (actWord (permAct S) (boolFinEquiv S.m p) (wordJGen (genIdx g q.1 i)) =
              boolFinEquiv S.m p) = e.2.2.1.getD i false := by
          intro i hi
          have h := hprem i hi
          cases h1 : decide (actWord (permAct S) (boolFinEquiv S.m p) (wordJGen (genIdx g q.1 i)) =
              boolFinEquiv S.m p) <;> cases h2 : e.2.2.1.getD i false <;> simp_all
        refine ⟨(loopConstraintWord g q.1 e.2.2.2, true),
          List.mem_append_right _ List.mem_cons_self, ?_⟩
        dsimp only
        rw [decide_eq_true_iff, actWord_fix_iff_matWord]
        have heq_xy : y = x := Fin.ext hxy.symm
        have hμxx : 0 < g.toGame.μ x x := heq_xy ▸ hμ
        have hsum_e : (∑ a : Fin g.ansLen → Bool, S.proj x a *ᵥ Pi.single p.2 (1 : ℂ)) =
            Pi.single p.2 (1 : ℂ) := by
          rw [← Matrix.sum_mulVec]
          simp_rw [show ∀ a, S.proj x a = fourierProj (S.U x) a from fun _ => rfl]
          rw [sum_fourierProj, Matrix.one_mulVec]
        -- Show every nonzero term a satisfies readable x a ++ readable x a = e.2.2.1 and Accepts x x a a
        have hterm : ∀ a : Fin g.ansLen → Bool,
            matWord S (loopConstraintWord g x.val e.2.2.2) *ᵥ (S.proj x a *ᵥ Pi.single p.2 (1 : ℂ)) =
              S.proj x a *ᵥ Pi.single p.2 (1 : ℂ) := by
          intro a
          by_cases hread : e.2.2.1 = g.readable x a ++ g.readable x a
          · by_cases hacc : g.Accepts x x a a
            · have hsat : TailoredGameData.Satisfies e.2.2.2 (g.full x a ++ g.full x a ++ [true]) :=
                hacc.2.2.2 e he he1 (he2.trans hxy.symm) hread
              have hlen : e.2.2.2.length = g.lenAt x.val + g.lenAt x.val + 1 := by
                simpa [TailoredGameData.full, add_assoc] using hsat.1
              rw [Matrix.mulVec_mulVec, matWord_wordProd_mul_proj_loop S x a e.2.2.2 hlen,
                  neg_one_pow_eq_one_of_even hsat.2, one_smul]
            · have h0 := permStrategy_proj_mul_eq_zero_of_not_accepts S hval hμxx hacc
              have h0' : S.proj x a = 0 := by
                have hidem : S.proj x a * S.proj x a = S.proj x a :=
                  fourierProj_mul_self (S.invol x) (S.comm x) a
                rw [hidem] at h0
                exact h0
              rw [h0', Matrix.zero_mulVec, Matrix.mulVec_zero]
          · -- Readable bits of a disagree with e.2.2.1
            have hex : ∃ i < g.lenRAt x.val, TailoredGameData.bit a i ≠ e.2.2.1.getD i false := by
              by_contra hall
              push Not at hall
              apply hread
              have htake : e.2.2.1.take (g.lenRAt x.val) = g.readable x a := by
                have hlen_le : g.lenRAt x.val ≤ e.2.2.1.length := by
                  change g.lenRAt q.1 ≤ e.2.2.1.length
                  omega
                refine List.ext_getElem ?_ fun i h1 h2 => ?_
                · simp only [List.length_take, TailoredGameData.readable, List.length_map,
                    List.length_range]
                  exact Nat.min_eq_left hlen_le
                · have hi : i < g.lenRAt x.val := by simp [TailoredGameData.readable] at h2; exact h2
                  simp only [List.getElem_take, TailoredGameData.readable, List.getElem_map,
                    List.getElem_range]
                  rw [← list_getD_eq_getElem e.2.2.1 i false (lt_of_lt_of_le hi hlen_le), hall i hi]
              calc
                e.2.2.1 = e.2.2.1.take (g.lenRAt x.val) ++ e.2.2.1.drop (g.lenRAt x.val) :=
                  (List.take_append_drop _ _).symm
                _ = e.2.2.1.take (g.lenRAt x.val) ++ e.2.2.1.take (g.lenRAt x.val) := by
                  rw [← hrep]
                _ = g.readable x a ++ g.readable x a := by rw [htake]
            rcases hex with ⟨i, hi, hne⟩
            have hkill := hproj_kill x a i hi (e.2.2.1.getD i false) (hbits i hi) hne
            simp [hkill]
        calc
          matWord S (loopConstraintWord g q.1 e.2.2.2) *ᵥ Pi.single p.2 (1 : ℂ)
              = matWord S (loopConstraintWord g x.val e.2.2.2) *ᵥ
                  (∑ a : Fin g.ansLen → Bool, S.proj x a *ᵥ Pi.single p.2 (1 : ℂ)) := by
                rw [hsum_e]
          _ = ∑ a : Fin g.ansLen → Bool,
                matWord S (loopConstraintWord g x.val e.2.2.2) *ᵥ (S.proj x a *ᵥ Pi.single p.2 (1 : ℂ)) := by
                rw [Matrix.mulVec_sum]
          _ = ∑ a : Fin g.ansLen → Bool, S.proj x a *ᵥ Pi.single p.2 (1 : ℂ) :=
                Finset.sum_congr rfl fun a _ => hterm a
          _ = Pi.single p.2 (1 : ℂ) := hsum_e
    · cases hcl
    · -- Non-loop case: q.1 ≠ q.2
      simp only [List.mem_singleton] at hcl
      subst hcl
      rcases hmatch with ⟨he1, he2, hγlen⟩
      by_cases hpremX : ∃ i < g.lenRAt q.1,
          decide (actWord (permAct S) (boolFinEquiv S.m p) (wordJGen (genIdx g q.1 i)) =
            boolFinEquiv S.m p) = !(e.2.2.1.getD i false)
      · rcases hpremX with ⟨i, hi, hret⟩
        refine ⟨(wordJGen (genIdx g q.1 i), !(e.2.2.1.getD i false)), ?_, hret⟩
        exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, by simp⟩))
      · by_cases hpremY : ∃ j < g.lenRAt q.2,
            decide (actWord (permAct S) (boolFinEquiv S.m p) (wordJGen (genIdx g q.2 j)) =
              boolFinEquiv S.m p) = !(e.2.2.1.getD (g.lenRAt q.1 + j) false)
        · rcases hpremY with ⟨j, hj, hret⟩
          refine ⟨(wordJGen (genIdx g q.2 j), !(e.2.2.1.getD (g.lenRAt q.1 + j) false)), ?_, hret⟩
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
        · push Not at hpremX hpremY
          have hbitsX : ∀ i < g.lenRAt q.1,
              decide (actWord (permAct S) (boolFinEquiv S.m p) (wordJGen (genIdx g q.1 i)) =
                boolFinEquiv S.m p) = e.2.2.1.getD i false := by
            intro i hi
            have h := hpremX i hi
            cases h1 : decide (actWord (permAct S) (boolFinEquiv S.m p)
                (wordJGen (genIdx g q.1 i)) = boolFinEquiv S.m p) <;>
              cases h2 : e.2.2.1.getD i false <;> simp_all
          have hbitsY : ∀ j < g.lenRAt q.2,
              decide (actWord (permAct S) (boolFinEquiv S.m p) (wordJGen (genIdx g q.2 j)) =
                boolFinEquiv S.m p) = e.2.2.1.getD (g.lenRAt q.1 + j) false := by
            intro j hj
            have h := hpremY j hj
            cases h1 : decide (actWord (permAct S) (boolFinEquiv S.m p)
                (wordJGen (genIdx g q.2 j)) = boolFinEquiv S.m p) <;>
              cases h2 : e.2.2.1.getD (g.lenRAt q.1 + j) false <;> simp_all
          refine ⟨(edgeConstraintWord g q.1 q.2 e.2.2.2, true),
            List.mem_append_right _ List.mem_cons_self, ?_⟩
          dsimp only
          rw [decide_eq_true_iff, actWord_fix_iff_matWord]
          have hsum_e : (∑ a : Fin g.ansLen → Bool, ∑ b : Fin g.ansLen → Bool,
              (S.proj x a * S.proj y b) *ᵥ Pi.single p.2 (1 : ℂ)) = Pi.single p.2 (1 : ℂ) := by
            simp_rw [← Matrix.sum_mulVec, ← Finset.mul_sum, ← Finset.sum_mul,
              show ∀ u c, S.proj u c = fourierProj (S.U u) c from fun _ _ => rfl,
              sum_fourierProj, Matrix.mul_one, Matrix.one_mulVec]
          have hterm : ∀ (a b : Fin g.ansLen → Bool),
              matWord S (edgeConstraintWord g x.val y.val e.2.2.2) *ᵥ
                ((S.proj x a * S.proj y b) *ᵥ Pi.single p.2 (1 : ℂ)) =
              (S.proj x a * S.proj y b) *ᵥ Pi.single p.2 (1 : ℂ) := by
            intro a b
            by_cases hread : e.2.2.1 = g.readable x a ++ g.readable y b
            · by_cases hacc : g.Accepts x y a b
              · have hsat : TailoredGameData.Satisfies e.2.2.2 (g.full x a ++ g.full y b ++ [true]) :=
                  hacc.2.2.2 e he he1 he2 hread
                have hlen : e.2.2.2.length = g.lenAt x.val + g.lenAt y.val + 1 := by
                  simpa [TailoredGameData.full, add_assoc] using hsat.1
                rw [Matrix.mulVec_mulVec, matWord_wordProd_mul_proj_edge S hμ a b e.2.2.2 hlen,
                    neg_one_pow_eq_one_of_even hsat.2, one_smul]
              · have h0 := permStrategy_proj_mul_eq_zero_of_not_accepts S hval hμ hacc
                rw [h0, Matrix.zero_mulVec, Matrix.mulVec_zero]
            · have hex : (∃ i < g.lenRAt x.val, TailoredGameData.bit a i ≠ e.2.2.1.getD i false) ∨
                  (∃ j < g.lenRAt y.val,
                    TailoredGameData.bit b j ≠ e.2.2.1.getD (g.lenRAt x.val + j) false) := by
                by_contra hall
                push Not at hall
                apply hread
                refine List.ext_getElem ?_ fun k h1 h2 => ?_
                · simp only [List.length_append, TailoredGameData.readable, List.length_map,
                    List.length_range]
                  exact hγlen
                · have hk_lt : k < g.lenRAt x.val + g.lenRAt y.val := by
                    change k < g.lenRAt q.1 + g.lenRAt q.2
                    omega
                  by_cases hk : k < g.lenRAt x.val
                  · rw [List.getElem_append_left (by simp [TailoredGameData.readable, hk])]
                    simp only [TailoredGameData.readable, List.getElem_map, List.getElem_range]
                    rw [hall.1 k hk, list_getD_eq_getElem _ _ _ h1]
                  · have hj : k - g.lenRAt x.val < g.lenRAt y.val := by omega
                    rw [List.getElem_append_right (by simp [TailoredGameData.readable]; omega)]
                    simp only [TailoredGameData.readable, List.length_map, List.length_range,
                      List.getElem_map, List.getElem_range]
                    rw [hall.2 (k - g.lenRAt x.val) hj,
                        show g.lenRAt x.val + (k - g.lenRAt x.val) = k by omega,
                        list_getD_eq_getElem _ _ _ h1]
              rcases hex with ⟨i, hi, hne⟩ | ⟨j, hj, hne⟩
              · have hkill := hproj_kill x a i hi (e.2.2.1.getD i false) (hbitsX i hi) hne
                have hcomm_xy : S.proj x a * S.proj y b = S.proj y b * S.proj x a :=
                  fourierProj_comm (S.commEdges x y hμ) a b
                rw [hcomm_xy, ← Matrix.mulVec_mulVec, hkill]
                simp
              · have hkill := hproj_kill y b j hj (e.2.2.1.getD (g.lenRAt x.val + j) false)
                  (hbitsY j hj) hne
                rw [← Matrix.mulVec_mulVec, hkill]
                simp
          calc
            matWord S (edgeConstraintWord g q.1 q.2 e.2.2.2) *ᵥ Pi.single p.2 (1 : ℂ)
                = matWord S (edgeConstraintWord g x.val y.val e.2.2.2) *ᵥ
                    (∑ a, ∑ b, (S.proj x a * S.proj y b) *ᵥ Pi.single p.2 (1 : ℂ)) := by
                  rw [hsum_e]
            _ = ∑ a, ∑ b, matWord S (edgeConstraintWord g x.val y.val e.2.2.2) *ᵥ
                  ((S.proj x a * S.proj y b) *ᵥ Pi.single p.2 (1 : ℂ)) := by
                  simp_rw [Matrix.mulVec_sum]
            _ = ∑ a, ∑ b, (S.proj x a * S.proj y b) *ᵥ Pi.single p.2 (1 : ℂ) :=
                  Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm a b
            _ = Pi.single p.2 (1 : ℂ) := hsum_e
    · cases hcl

end Completeness

/-! ## Section 5: Soundness (`PassesUnitaryModel → 1 ≤ gameValue`) -/

section Soundness

open Classical in
theorem strategyValue_le_one {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]
    (G : SynchronousGame X A) (S : SyncStrategy G) :
    strategyValue G S ≤ 1 := by
  have hd_pos : (0 : ℝ) < (S.d : ℝ) := Nat.cast_pos.mpr S.d_pos
  have hterm_le : ∀ x y a b,
      G.μ x y * (if G.D x y a b then (1 : ℝ) else 0) *
        ((((S.povm x).mats a).val * ((S.povm y).mats b).val).trace.re / (S.d : ℝ)) ≤
      G.μ x y *
        ((((S.povm x).mats a).val * ((S.povm y).mats b).val).trace.re / (S.d : ℝ)) := by
    intro x y a b
    have htr : 0 ≤ (((S.povm x).mats a).val * ((S.povm y).mats b).val).trace.re :=
      trace_mul_re_nonneg_of_herm_idem
        ((S.povm x).mats a).prop (S.projective x a)
        ((S.povm y).mats b).prop (S.projective y b)
    have hμ := G.μ_nonneg x y
    have hdiv : 0 ≤ (((S.povm x).mats a).val * ((S.povm y).mats b).val).trace.re / (S.d : ℝ) :=
      div_nonneg htr hd_pos.le
    split_ifs
    · simp
    · simp only [mul_zero, zero_mul]
      exact mul_nonneg hμ hdiv
  calc
    strategyValue G S
        ≤ ∑ x, ∑ y, ∑ a, ∑ b,
            G.μ x y *
              ((((S.povm x).mats a).val * ((S.povm y).mats b).val).trace.re / (S.d : ℝ)) := by
          unfold strategyValue
          exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm_le x y a b
    _ = ∑ x, ∑ y, G.μ x y := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          simp_rw [← Finset.mul_sum, ← Finset.sum_div, ← Complex.re_sum, ← Matrix.trace_sum,
            ← Finset.mul_sum, ← Finset.sum_mul]
          have hsumX : ∑ a : A, ((S.povm x).mats a).val = 1 := by
            simpa using congrArg Subtype.val (S.povm x).normalized
          have hsumY : ∑ b : A, ((S.povm y).mats b).val = 1 := by
            simpa using congrArg Subtype.val (S.povm y).normalized
          rw [hsumX, hsumY, Matrix.mul_one, Matrix.trace_one]
          simp [div_self hd_pos.ne']
    _ = 1 := G.μ_sum_one

theorem bddAbove_strategyValue {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]
    (G : SynchronousGame X A) :
    BddAbove (Set.range (strategyValue G)) :=
  ⟨1, by rintro _ ⟨S, rfl⟩; exact strategyValue_le_one G S⟩

theorem le_gameValue_of_strategy {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]
    (G : SynchronousGame X A) (S : SyncStrategy G) :
    strategyValue G S ≤ gameValue G :=
  le_ciSup (bddAbove_strategyValue G) S

open Classical in
/-- Soundness core: a unitary model passing `tailoredToPermTest g` yields a synchronous strategy
for `g.toGame` of value `1`. -/
theorem soundness_syncStrategy_of_unitary (g : TailoredGameData)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Nontrivial H]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (z : OrthonormalBasis ι ℂ H)
    (U : Fin (tailoredToPermTest g).nGen → (H ≃ₗᵢ[ℂ] H))
    (hpass : (tailoredToPermTest g).PassesUnitaryModel z U) :
    ∃ S : SyncStrategy g.toGame, strategyValue g.toGame S = 1 := by
  have hcl : ∀ k : ι, ∀ c ∈ allSymClauses g,
      ∃ lit ∈ c, decide (unitaryWord U lit.1 (z k) = z k) = lit.2 := by
    intro k
    exact (eval_ofSymClauses (nGen g) (allSymClauses g)
      (fun w => decide (unitaryWord U w (z k) = z k))).mp (hpass k).2
  -- Rule 1a: J does not return and is orthogonal on every basis vector z k
  have hJ_ne : ∀ k : ι, U ⟨0, nGen_pos g⟩ (z k) ≠ z k := by
    intro k
    have h0lt : 0 < (tailoredToPermTest g).nGen := nGen_pos g
    obtain ⟨lit, hlit, hval⟩ := hcl k _ (mem_allSymClauses_wordJ g)
    simp only [List.mem_singleton] at hlit
    subst hlit
    simpa [wordJ, unitaryWord, h0lt] using hval
  have hJ_orth : ∀ k : ι, inner ℂ (U ⟨0, nGen_pos g⟩ (z k)) (z k) = 0 := by
    intro k
    have h0lt : 0 < (tailoredToPermTest g).nGen := nGen_pos g
    have hmem : wordJ ∈ (tailoredToPermTest g).testedWords :=
      (mem_testedWords_ofSymClauses _ _ _).mpr ⟨[(wordJ, false)], mem_allSymClauses_wordJ g, false,
        List.mem_singleton_self _⟩
    rcases (hpass k).1 wordJ hmem with heq | horth
    · exact absurd (by simpa [wordJ, unitaryWord, h0lt] using heq) (hJ_ne k)
    · simpa [wordJ, unitaryWord, h0lt] using horth
  -- Rule 1b: every generator squares to identity on H, hence symm = self and self-adjoint
  have hU_sq : ∀ (s : Fin (tailoredToPermTest g).nGen) (v : H), U s (U s v) = v := by
    intro s
    have hbasis : ∀ k : ι, U s (U s (z k)) = z k := by
      intro k
      obtain ⟨lit, hlit, hval⟩ := hcl k _ (mem_allSymClauses_wordSq g s.isLt)
      simp only [List.mem_singleton] at hlit
      subst hlit
      simpa [wordSq, unitaryWord, s.isLt] using hval
    have hlin : (U s).toLinearMap.comp (U s).toLinearMap = LinearMap.id :=
      z.toBasis.ext fun k => hbasis k
    intro v
    exact LinearMap.congr_fun hlin v
  have hU_symm : ∀ (s : Fin (tailoredToPermTest g).nGen) (v : H), (U s).symm v = U s v := by
    intro s v
    apply (U s).injective
    rw [LinearIsometryEquiv.apply_symm_apply, hU_sq]
  have hU_selfAdj : ∀ (s : Fin (tailoredToPermTest g).nGen) (v w : H),
      inner ℂ (U s v) w = inner ℂ v (U s w) := by
    intro s v w
    calc
      inner ℂ (U s v) w = inner ℂ (U s (U s v)) (U s w) := ((U s).inner_map_map _ _).symm
      _ = inner ℂ v (U s w) := by rw [hU_sq]
  -- Helper: wordComm s t returning on all z k implies U s and U t commute on H
  have hcomm_of_clause : ∀ (s t : Fin (tailoredToPermTest g).nGen),
      [(wordComm s.val t.val, true)] ∈ allSymClauses g →
      ∀ v : H, U s (U t v) = U t (U s v) := by
    intro s t hmem
    have hbasis : ∀ k : ι, U s (U t (U s (U t (z k)))) = z k := by
      intro k
      obtain ⟨lit, hlit, hval⟩ := hcl k _ hmem
      simp only [List.mem_singleton] at hlit
      subst hlit
      simpa [wordComm, unitaryWord_freeReduce, unitaryWord, s.isLt, t.isLt,
        hU_symm] using hval
    have hlin :
        ((U s).toLinearMap.comp ((U t).toLinearMap.comp
          ((U s).toLinearMap.comp (U t).toLinearMap))) = LinearMap.id :=
      z.toBasis.ext fun k => hbasis k
    intro v
    have hv := LinearMap.congr_fun hlin (U t (U s v))
    change U s (U t (U s (U t (U t (U s v))))) = U t (U s v) at hv
    simpa only [hU_sq] using hv
  have hcomm_J : ∀ (s : Fin (tailoredToPermTest g).nGen) (v : H),
      U s (U ⟨0, nGen_pos g⟩ v) = U ⟨0, nGen_pos g⟩ (U s v) :=
    fun s => hcomm_of_clause s ⟨0, nGen_pos g⟩ (mem_allSymClauses_wordComm_J g s.isLt)
  -- Define F = (I - U_J) / 2 and its range W
  let UJ : H →ₗ[ℂ] H := (U ⟨0, nGen_pos g⟩).toLinearMap
  let F : H →ₗ[ℂ] H := (1 / 2 : ℂ) • (LinearMap.id - UJ)
  have hUJ_sq : ∀ v : H, UJ (UJ v) = v := hU_sq ⟨0, nGen_pos g⟩
  have hUJ_F : ∀ v : H, UJ (F v) = - F v := by
    intro v
    simp only [F, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      map_smul, map_sub, hUJ_sq, ← smul_neg, neg_sub]
  have hF_idem : ∀ v : H, F (F v) = F v := by
    intro v
    simp only [F, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
      map_smul, map_sub, hUJ_sq]
    rw [← smul_sub, smul_smul]
    have h2 : v - UJ v - (UJ v - v) = (2 : ℂ) • (v - UJ v) := by
      rw [two_smul]; abel
    rw [h2, smul_smul]
    norm_num
  have hF_comm_U : ∀ (s : Fin (tailoredToPermTest g).nGen) (v : H), U s (F v) = F (U s v) := by
    intro s v
    change U s ((1 / 2 : ℂ) • (v - U ⟨0, nGen_pos g⟩ v)) =
      (1 / 2 : ℂ) • (U s v - U ⟨0, nGen_pos g⟩ (U s v))
    rw [map_smul, map_sub, hcomm_J]
  -- W = range F is nontrivial because ι is nonempty and ⟪F (z k), z k⟫ = 1/2 ≠ 0
  let W : Submodule ℂ H := LinearMap.range F
  have hι_ne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hsub : Subsingleton H := by
      refine ⟨fun v w => ?_⟩
      rw [← z.sum_repr' v, ← z.sum_repr' w]
      simp
    exact not_subsingleton H hsub
  have hW_nontriv : Nontrivial W := by
    obtain ⟨k₀⟩ := hι_ne
    refine ⟨⟨F (z k₀), ⟨z k₀, rfl⟩⟩, 0, ?_⟩
    intro heq
    have h0 : F (z k₀) = 0 := congrArg Subtype.val heq
    have hinner : inner ℂ (F (z k₀)) (z k₀) = (1 / 2 : ℂ) := by
      change inner ℂ ((1 / 2 : ℂ) • (z k₀ - U ⟨0, nGen_pos g⟩ (z k₀))) (z k₀) = (1 / 2 : ℂ)
      rw [inner_smul_left, inner_sub_left, inner_self_eq_norm_sq_to_K, z.orthonormal.1 k₀,
          hJ_orth k₀]
      simp [map_ofNat]
    rw [h0, inner_zero_left] at hinner
    norm_num at hinner
  let d' : ℕ := Module.finrank ℂ W
  have hd'_pos : 0 < d' := Module.finrank_pos_iff.mpr hW_nontriv
  let bW : OrthonormalBasis (Fin d') ℂ W := stdOrthonormalBasis ℂ W
  -- Define observables op x i : H →ₗ[ℂ] H
  let op : Fin (g.nV + 1) → Fin g.ansLen → (H →ₗ[ℂ] H) := fun x i =>
    if h : i.val < g.lenAt x.val then
      (U ⟨genIdx g x.val i.val, genIdx_lt_nGen_of_lt_lenAt g x.isLt h⟩).toLinearMap
    else LinearMap.id
  have hop_invol : ∀ x i, op x i * op x i = 1 := by
    intro x i
    ext v
    simp only [op, Module.End.mul_apply, Module.End.one_apply]
    split_ifs
    · exact hU_sq _ v
    · rfl
  have hop_selfAdj : ∀ x i (v w : H), inner ℂ (op x i v) w = inner ℂ v (op x i w) := by
    intro x i v w
    simp only [op]
    split_ifs
    · exact hU_selfAdj _ v w
    · rfl
  have hop_comm_F : ∀ x i (v : H), op x i (F v) = F (op x i v) := by
    intro x i v
    simp only [op]
    split_ifs
    · exact hF_comm_U _ v
    · rfl
  have hop_comm : ∀ x i j, op x i * op x j = op x j * op x i := by
    intro x i j
    ext v
    simp only [op, Module.End.mul_apply]
    split_ifs with hi hj
    · exact hcomm_of_clause
        ⟨genIdx g x.val i.val, genIdx_lt_nGen_of_lt_lenAt g x.isLt hi⟩
        ⟨genIdx g x.val j.val, genIdx_lt_nGen_of_lt_lenAt g x.isLt hj⟩
        (mem_allSymClauses_wordComm_within g x.isLt hi hj) v
    · rfl
    · rfl
    · rfl
  have hop_commEdges : ∀ x y, 0 < g.toGame.μ x y → ∀ i j, op x i * op y j = op y j * op x i := by
    intro x y hμ i j
    have hsup : (x.val, y.val) ∈ supportedEdges g := (mem_supportedEdges_iff g x y).mpr hμ
    ext v
    simp only [op, Module.End.mul_apply]
    split_ifs with hi hj
    · exact hcomm_of_clause
        ⟨genIdx g x.val i.val, genIdx_lt_nGen_of_lt_lenAt g x.isLt hi⟩
        ⟨genIdx g y.val j.val, genIdx_lt_nGen_of_lt_lenAt g y.isLt hj⟩
        (mem_allSymClauses_wordComm_edge g hsup hi hj) v
    · rfl
    · rfl
    · rfl
  -- Projections on H
  let projOp : Fin (g.nV + 1) → (Fin g.ansLen → Bool) → (H →ₗ[ℂ] H) :=
    fun x a => fourierProj (op x) a
  have hproj_comm_F : ∀ x a (v : H), projOp x a (F v) = F (projOp x a v) := by
    intro x a v
    have h := fourierProj_comm_elem (A := op x) (X := F)
      (fun i => by ext u; exact (hop_comm_F x i u).symm) a
    exact (LinearMap.congr_fun h v).symm
  have hproj_selfAdj : ∀ x a (v w : H), inner ℂ (projOp x a v) w = inner ℂ v (projOp x a w) := by
    intro x a
    have hgen : ∀ (l : List (Fin g.ansLen)) (v w : H),
        inner ℂ ((l.map fun i => fourierFactor (a i) (op x i)).prod v) w =
          inner ℂ v ((l.map fun i => fourierFactor (a i) (op x i)).prod w) := by
      intro l
      induction l with
      | nil => intro v w; rfl
      | cons i tl ih =>
          intro v w
          have hfac : ∀ u₁ u₂ : H,
              inner ℂ (fourierFactor (a i) (op x i) u₁) u₂ =
                inner ℂ u₁ (fourierFactor (a i) (op x i) u₂) := by
            intro u₁ u₂
            unfold fourierFactor
            simp only [LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply,
              inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, hop_selfAdj]
            cases a i <;> simp [map_ofNat]
          have hcomm_tl : fourierFactor (a i) (op x i) *
              (tl.map fun j => fourierFactor (a j) (op x j)).prod =
              (tl.map fun j => fourierFactor (a j) (op x j)).prod *
              fourierFactor (a i) (op x i) := by
            symm
            refine list_prod_comm fun y hy => ?_
            simp only [List.mem_map] at hy
            rcases hy with ⟨j, _, rfl⟩
            exact fourierFactor_comm (hop_comm x j i) (a j) (a i)
          calc
            inner ℂ ((fourierFactor (a i) (op x i) *
                (tl.map fun j => fourierFactor (a j) (op x j)).prod) v) w
                = inner ℂ (fourierFactor (a i) (op x i)
                    ((tl.map fun j => fourierFactor (a j) (op x j)).prod v)) w := rfl
            _ = inner ℂ ((tl.map fun j => fourierFactor (a j) (op x j)).prod v)
                  (fourierFactor (a i) (op x i) w) := hfac _ _
            _ = inner ℂ v ((tl.map fun j => fourierFactor (a j) (op x j)).prod
                  (fourierFactor (a i) (op x i) w)) := ih _ _
            _ = inner ℂ v (((tl.map fun j => fourierFactor (a j) (op x j)).prod *
                  fourierFactor (a i) (op x i)) w) := rfl
            _ = inner ℂ v ((fourierFactor (a i) (op x i) *
                  (tl.map fun j => fourierFactor (a j) (op x j)).prod) w) := by rw [hcomm_tl]
    exact hgen (List.finRange g.ansLen)
  -- Restriction of F-commuting linear maps to W and matrix representation in basis bW
  let restrictW : ∀ (T : H →ₗ[ℂ] H), (∀ v, T (F v) = F (T v)) → (W →ₗ[ℂ] W) := fun T hT =>
    { toFun := fun w => ⟨T w.val, by rcases w.prop with ⟨v, hv⟩; exact ⟨T v, by rw [← hT v, hv]⟩⟩
      map_add' := fun u v => Subtype.ext (map_add T u.val v.val)
      map_smul' := fun c u => Subtype.ext (map_smul T c u.val) }
  let matW : ∀ (T : H →ₗ[ℂ] H), (∀ v, T (F v) = F (T v)) → Matrix (Fin d') (Fin d') ℂ :=
    fun T hT => LinearMap.toMatrix bW.toBasis bW.toBasis (restrictW T hT)
  have hmatW_apply : ∀ (T : H →ₗ[ℂ] H) (hT : ∀ v, T (F v) = F (T v)) (i j : Fin d'),
      matW T hT i j = inner ℂ (bW i : H) (T (bW j : H)) := by
    intro T hT i j
    simp only [matW, LinearMap.toMatrix_apply, bW.coe_toBasis, bW.coe_toBasis_repr_apply]
    exact bW.repr_apply_apply (restrictW T hT (bW j)) i
  have hmatW_herm : ∀ (T : H →ₗ[ℂ] H) (hT : ∀ v, T (F v) = F (T v)),
      (∀ v w, inner ℂ (T v) w = inner ℂ v (T w)) → (matW T hT)ᴴ = matW T hT := by
    intro T hT hSA
    ext i j
    rw [Matrix.conjTranspose_apply, hmatW_apply T hT, hmatW_apply T hT, Complex.star_def,
        inner_conj_symm, hSA]
  have hmatW_mul : ∀ (T₁ T₂ : H →ₗ[ℂ] H) (hT₁ : ∀ v, T₁ (F v) = F (T₁ v))
      (hT₂ : ∀ v, T₂ (F v) = F (T₂ v)),
      matW (T₁ * T₂) (fun v => by simp [Module.End.mul_apply, hT₁, hT₂]) =
        matW T₁ hT₁ * matW T₂ hT₂ := by
    intro T₁ T₂ hT₁ hT₂
    have hcomp : restrictW (T₁ * T₂) (fun v => by simp [Module.End.mul_apply, hT₁, hT₂]) =
        (restrictW T₁ hT₁).comp (restrictW T₂ hT₂) := by
      ext w; rfl
    change LinearMap.toMatrix bW.toBasis bW.toBasis
      (restrictW (T₁ * T₂) (fun v => by simp [Module.End.mul_apply, hT₁, hT₂])) = _
    rw [hcomp]
    exact LinearMap.toMatrix_comp bW.toBasis bW.toBasis bW.toBasis (restrictW T₁ hT₁)
      (restrictW T₂ hT₂)
  -- Build SyncStrategy S
  let M : Fin (g.nV + 1) → (Fin g.ansLen → Bool) → Matrix (Fin d') (Fin d') ℂ :=
    fun x a => matW (projOp x a) (hproj_comm_F x a)
  have hM_herm : ∀ x a, (M x a)ᴴ = M x a :=
    fun x a => hmatW_herm (projOp x a) (hproj_comm_F x a) (hproj_selfAdj x a)
  have hM_idem : ∀ x a, M x a * M x a = M x a := by
    intro x a
    have hsq : projOp x a * projOp x a = projOp x a :=
      fourierProj_mul_self (hop_invol x) (hop_comm x) a
    ext i j
    dsimp only [M]
    rw [← hmatW_mul (projOp x a) (projOp x a) (hproj_comm_F x a) (hproj_comm_F x a),
        hmatW_apply _ (fun v => by simp [Module.End.mul_apply, hproj_comm_F]),
        hmatW_apply _ (hproj_comm_F x a), hsq]
  have hM_sum : ∀ x, ∑ a : Fin g.ansLen → Bool, M x a = 1 := by
    intro x
    have hsum_res : ∑ a : Fin g.ansLen → Bool, restrictW (projOp x a) (hproj_comm_F x a) =
        LinearMap.id := by
      ext w
      simp only [LinearMap.sum_apply, LinearMap.id_apply, AddSubmonoidClass.coe_finsetSum]
      have hval : ∑ a : Fin g.ansLen → Bool, projOp x a w.val =
          (∑ a : Fin g.ansLen → Bool, projOp x a) w.val := (LinearMap.sum_apply _ _ _).symm
      change ∑ a : Fin g.ansLen → Bool, projOp x a w.val = w.val
      rw [hval, show (∑ a : Fin g.ansLen → Bool, projOp x a) = 1 from sum_fourierProj (op x)]
      rfl
    calc
      ∑ a : Fin g.ansLen → Bool, M x a
          = LinearMap.toMatrix bW.toBasis bW.toBasis
              (∑ a : Fin g.ansLen → Bool, restrictW (projOp x a) (hproj_comm_F x a)) := by
            rw [map_sum]
      _ = LinearMap.toMatrix bW.toBasis bW.toBasis LinearMap.id := by rw [hsum_res]
      _ = 1 := LinearMap.toMatrix_id bW.toBasis
  let S : SyncStrategy g.toGame :=
    { d := d'
      d_pos := hd'_pos
      povm := fun x =>
        { mats := fun a => ⟨M x a, hM_herm x a⟩
          nonneg := fun a => by
            change (0 : Matrix (Fin d') (Fin d') ℂ) ≤ M x a
            rw [Matrix.nonneg_iff_posSemidef]
            have hsq : M x a = (M x a)ᴴ * M x a := by rw [hM_herm, hM_idem]
            rw [hsq]
            exact Matrix.posSemidef_conjTranspose_mul_self (M x a)
          normalized := by
            apply Subtype.ext
            simpa using hM_sum x }
      projective := hM_idem }
  -- Key vanishing property: if 0 < μ x y and ¬ Accepts x y a b, then M x a * M y b = 0
  have hvanish : ∀ (x y : Fin (g.nV + 1)) (a b : Fin g.ansLen → Bool),
      0 < g.toGame.μ x y → ¬ g.Accepts x y a b → M x a * M y b = 0 := by
    intro x y a b hμ hnot
    -- Enough to show projOp x a (projOp y b (F (z k))) = 0 for all k : ι
    have hbasis_zero : ∀ k : ι, projOp x a (projOp y b (F (z k))) = 0 := by
      intro k
      by_cases hloop_ne : x = y ∧ a ≠ b
      · rcases hloop_ne with ⟨rfl, hne⟩
        have h0 := fourierProj_mul_ne (hop_invol x) (hop_comm x) hne
        exact LinearMap.congr_fun h0 (F (z k))
      · by_cases hwfA : ¬ g.WellFormatted x a
        · simp only [TailoredGameData.WellFormatted, not_forall] at hwfA
          rcases hwfA with ⟨i, hge, hne⟩
          have ha : a i = true := by cases h1 : a i <;> simp_all
          have hop1 : op x i = 1 := by
            simp only [op, not_lt.mpr hge, ↓reduceDIte]; rfl
          have h0 : projOp x a = 0 := fourierProj_eq_zero_of_one hop1 ha
          simp [h0]
        · by_cases hwfB : ¬ g.WellFormatted y b
          · simp only [TailoredGameData.WellFormatted, not_forall] at hwfB
            rcases hwfB with ⟨j, hge, hne⟩
            have hb : b j = true := by cases h1 : b j <;> simp_all
            have hop1 : op y j = 1 := by
              simp only [op, not_lt.mpr hge, ↓reduceDIte]; rfl
            have h0 : projOp y b = 0 := fourierProj_eq_zero_of_one hop1 hb
            simp [h0]
          · push Not at hwfA hwfB
            have hxy_ab : x = y → a = b := fun hxy => by
              by_contra hne; exact hloop_ne ⟨hxy, hne⟩
            -- Must fail some constraint e ∈ g.cons
            have hex_e : ∃ e ∈ g.cons, e.1 = x.val ∧ e.2.1 = y.val ∧
                e.2.2.1 = g.readable x a ++ g.readable y b ∧
                ¬ TailoredGameData.Satisfies e.2.2.2 (g.full x a ++ g.full y b ++ [true]) := by
              unfold TailoredGameData.Accepts at hnot
              push Not at hnot
              exact hnot hxy_ab hwfA hwfB
            rcases hex_e with ⟨e, he, he1, he2, hread, hunsat⟩
            have hsup : (x.val, y.val) ∈ supportedEdges g :=
              (mem_supportedEdges_iff g x y).mpr hμ
            -- Rule 2 gives the exact eigenvalue of op v i on F (z k) for every readable (v, i)
            have hread_eig : ∀ (v : Fin (g.nV + 1)) (i : ℕ) (hi : i < g.lenRAt v.val),
                let hiA : i < g.ansLen :=
                  lt_of_lt_of_le (lt_of_lt_of_le hi (lenRAt_le_lenAt g v.val))
                    (lenAt_le_ansLen g v.isLt)
                op v ⟨i, hiA⟩ (F (z k)) =
                  boolSign (decide (unitaryWord U (wordJGen (genIdx g v.val i)) (z k) = z k)) •
                    F (z k) := by
              intro v i hi hiA
              have hiL : i < g.lenAt v.val := lt_of_lt_of_le hi (lenRAt_le_lenAt g v.val)
              have hsi := genIdx_lt_nGen_of_lt_lenAt g v.isLt hiL
              obtain ⟨lit, hlit, hval⟩ := hcl k _ (mem_allSymClauses_rule2_or g v.isLt hi)
              have h0lt : 0 < (tailoredToPermTest g).nGen := nGen_pos g
              have hsi' : genIdx g v.val i < (tailoredToPermTest g).nGen := hsi
              have hJX_eq : unitaryWord U (wordJGen (genIdx g v.val i)) (z k) =
                  UJ (U ⟨genIdx g v.val i, hsi⟩ (z k)) := by
                simp [wordJGen, unitaryWord, h0lt, hsi', UJ]
              have hop_eq : op v ⟨i, hiA⟩ (F (z k)) = F (U ⟨genIdx g v.val i, hsi⟩ (z k)) := by
                simp only [op, hiL, ↓reduceDIte]
                exact hF_comm_U ⟨genIdx g v.val i, hsi⟩ (z k)
              rw [hop_eq]
              by_cases hJX : unitaryWord U (wordJGen (genIdx g v.val i)) (z k) = z k
              · rw [decide_eq_true hJX, boolSign, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
                rw [hJX_eq] at hJX
                have hUs : U ⟨genIdx g v.val i, hsi⟩ (z k) = UJ (z k) := by
                  have := congrArg UJ hJX
                  simpa [hUJ_sq] using this
                rw [hUs]
                change F (U ⟨0, nGen_pos g⟩ (z k)) = (-1 : ℂ) • F (z k)
                rw [← hF_comm_U ⟨0, nGen_pos g⟩ (z k)]
                simpa [UJ] using hUJ_F (z k)
              · rw [decide_eq_false hJX, boolSign,
                    ite_eq_right_iff.mpr (fun h => absurd h Bool.false_ne_true), one_smul]
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
                rcases hlit with rfl | rfl
                · have hval' : U ⟨genIdx g v.val i, hsi⟩ (z k) = z k := by
                    simpa [wordGen, unitaryWord, hsi'] using hval
                  rw [hval']
                · exact absurd (decide_eq_true_iff.mp hval) hJX
            -- Helper: if readable bit at (v, i) differs from c i, then projOp v c (F (z k)) = 0
            have hkill_read : ∀ (v : Fin (g.nV + 1)) (c : Fin g.ansLen → Bool) (i : ℕ)
                (hi : i < g.lenRAt v.val),
                decide (unitaryWord U (wordJGen (genIdx g v.val i)) (z k) = z k) ≠
                  TailoredGameData.bit c i →
                projOp v c (F (z k)) = 0 := by
              intro v c i hi hne
              have hiA := lt_of_lt_of_le (lt_of_lt_of_le hi (lenRAt_le_lenAt g v.val))
                (lenAt_le_ansLen g v.isLt)
              have heig := hread_eig v i hi
              set rbit := decide (unitaryWord U (wordJGen (genIdx g v.val i)) (z k) = z k)
              have hne' : c ⟨i, hiA⟩ ≠ rbit := by
                simpa [TailoredGameData.bit, hiA] using hne.symm
              have h1 : op v ⟨i, hiA⟩ (projOp v c (F (z k))) =
                  boolSign (c ⟨i, hiA⟩) • projOp v c (F (z k)) := by
                have hmul := LinearMap.congr_fun
                  (mul_fourierProj (hop_invol v) (hop_comm v) c ⟨i, hiA⟩) (F (z k))
                rw [LinearMap.smul_apply] at hmul
                exact hmul
              have h2 : op v ⟨i, hiA⟩ (projOp v c (F (z k))) =
                  boolSign rbit • projOp v c (F (z k)) := by
                have hc := LinearMap.congr_fun
                  (fourierProj_comm_elem (A := op v) (X := op v ⟨i, hiA⟩)
                    (hop_comm v ⟨i, hiA⟩) c) (F (z k))
                change (op v ⟨i, hiA⟩ * projOp v c) (F (z k)) = _
                rw [hc]
                change projOp v c (op v ⟨i, hiA⟩ (F (z k))) = _
                rw [heig, map_smul]
              have h3 := h1.symm.trans h2
              have hneg : boolSign (c ⟨i, hiA⟩) = - boolSign rbit := by
                cases hc : c ⟨i, hiA⟩ <;> cases hr : rbit <;> simp [boolSign, hc, hr] at hne' ⊢
              rw [hneg, neg_smul] at h3
              have hzero : (2 : ℂ) • (boolSign rbit • projOp v c (F (z k))) = 0 := by
                rw [two_smul]
                calc
                  boolSign rbit • projOp v c (F (z k)) + boolSign rbit • projOp v c (F (z k))
                      = -(boolSign rbit • projOp v c (F (z k))) +
                          boolSign rbit • projOp v c (F (z k)) := by rw [h3]
                  _ = 0 := neg_add_cancel _
              have h2ne : (2 : ℂ) ≠ 0 := by norm_num
              have hbsne : boolSign rbit ≠ 0 := by cases rbit <;> simp [boolSign]
              exact (smul_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left h2ne)).resolve_left hbsne
            -- Split on whether readable bits of z k match (a, b)
            by_cases hmatchX : ∃ i < g.lenRAt x.val,
                decide (unitaryWord U (wordJGen (genIdx g x.val i)) (z k) = z k) ≠
                  TailoredGameData.bit a i
            · rcases hmatchX with ⟨i, hi, hne⟩
              have hcomm := LinearMap.congr_fun
                (fourierProj_comm (hop_commEdges x y hμ) a b) (F (z k))
              change (projOp x a * projOp y b) (F (z k)) = 0
              rw [hcomm]
              change projOp y b (projOp x a (F (z k))) = 0
              rw [hkill_read x a i hi hne, map_zero]
            · by_cases hmatchY : ∃ j < g.lenRAt y.val,
                  decide (unitaryWord U (wordJGen (genIdx g y.val j)) (z k) = z k) ≠
                    TailoredGameData.bit b j
              · rcases hmatchY with ⟨j, hj, hne⟩
                rw [hkill_read y b j hj hne, map_zero]
              · push Not at hmatchX hmatchY
                -- Readable bits of z k match e.2.2.1 = g.readable x a ++ g.readable y b!
                have hγlen : e.2.2.1.length = g.lenRAt x.val + g.lenRAt y.val := by
                  simp [hread, TailoredGameData.readable]
                have hγX : ∀ i < g.lenRAt x.val,
                    e.2.2.1.getD i false = TailoredGameData.bit a i := by
                  intro i hi
                  rw [list_getD_eq_getElem _ _ _ (by omega)]
                  simp only [hread]
                  rw [List.getElem_append_left (by simp [TailoredGameData.readable, hi])]
                  simp [TailoredGameData.readable]
                have hγY : ∀ j < g.lenRAt y.val,
                    e.2.2.1.getD (g.lenRAt x.val + j) false = TailoredGameData.bit b j := by
                  intro j hj
                  rw [list_getD_eq_getElem _ _ _ (by omega)]
                  simp only [hread]
                  rw [List.getElem_append_right (by simp [TailoredGameData.readable])]
                  simp [TailoredGameData.readable]
                -- Evaluate unitaryWord U on the conclusion word
                set u : H := projOp x a (projOp y b (F (z k)))
                have hu_F : UJ u = - u := by
                  change UJ (projOp x a (projOp y b (F (z k)))) = - projOp x a (projOp y b (F (z k)))
                  rw [hproj_comm_F y b (z k), hproj_comm_F x a (projOp y b (z k)), hUJ_F,
                      ← hproj_comm_F x a, ← hproj_comm_F y b]
                have hu_X : ∀ i : Fin g.ansLen, op x i u = boolSign (a i) • u := by
                  intro i
                  have hmul := LinearMap.congr_fun
                    (mul_fourierProj (hop_invol x) (hop_comm x) a i) (projOp y b (F (z k)))
                  rw [LinearMap.smul_apply] at hmul
                  exact hmul
                have hu_Y : ∀ j : Fin g.ansLen, op y j u = boolSign (b j) • u := by
                  intro j
                  have hcomm := LinearMap.congr_fun
                    (fourierProj_comm (hop_commEdges x y hμ) a b) (F (z k))
                  have hu_swap : u = projOp y b (projOp x a (F (z k))) := hcomm
                  have hmul := LinearMap.congr_fun
                    (mul_fourierProj (hop_invol y) (hop_comm y) b j) (projOp x a (F (z k)))
                  rw [LinearMap.smul_apply] at hmul
                  rw [hu_swap]
                  exact hmul
                -- Helper: unitaryWord U (wordProd gs) acts on u via eigenvalues and fixes u if it fixes z k
                have hwordProd_comm : ∀ (gs : List ℕ),
                    (∀ s ∈ gs, ∃ hs : s < (tailoredToPermTest g).nGen,
                      (∀ v, U ⟨s, hs⟩ (projOp x a v) = projOp x a (U ⟨s, hs⟩ v)) ∧
                      (∀ v, U ⟨s, hs⟩ (projOp y b v) = projOp y b (U ⟨s, hs⟩ v))) →
                    unitaryWord U (wordProd gs) (z k) = z k →
                    unitaryWord U (wordProd gs) u = u := by
                  intro gs hgs hfix
                  have hcomm_all : ∀ (l : List ℕ),
                      (∀ s ∈ l, ∃ hs : s < (tailoredToPermTest g).nGen,
                        (∀ v, U ⟨s, hs⟩ (projOp x a v) = projOp x a (U ⟨s, hs⟩ v)) ∧
                        (∀ v, U ⟨s, hs⟩ (projOp y b v) = projOp y b (U ⟨s, hs⟩ v))) →
                      ∀ v : H, unitaryWord U (wordProd l) (projOp x a (projOp y b (F v))) =
                        projOp x a (projOp y b (F (unitaryWord U (wordProd l) v))) := by
                    intro l
                    induction l with
                    | nil => intro _ v; simp [wordProd, unitaryWord]
                    | cons s tl ih =>
                        intro hl v
                        obtain ⟨hs, hcx, hcy⟩ := hl s List.mem_cons_self
                        rw [wordProd, List.map_cons, unitaryWord]
                        simp only [hs, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte,
                          LinearIsometryEquiv.trans_apply]
                        change U ⟨s, hs⟩ (unitaryWord U (wordProd tl) (projOp x a (projOp y b (F v)))) =
                          projOp x a (projOp y b (F (U ⟨s, hs⟩ (unitaryWord U (wordProd tl) v))))
                        rw [ih (fun t ht => hl t (List.mem_cons_of_mem _ ht)) v,
                            hcx, hcy, hF_comm_U ⟨s, hs⟩]
                  rw [hcomm_all gs hgs (z k), hfix]
                -- Split on loop vs non-loop
                by_cases hxy : x.val = y.val
                · have hxy' : x = y := Fin.ext hxy
                  subst hxy'
                  have hab : a = b := hxy_ab rfl
                  subst hab
                  have hrep : e.2.2.1.take (g.lenRAt x.val) = e.2.2.1.drop (g.lenRAt x.val) := by
                    simp [hread, TailoredGameData.readable]
                  have hcl_mem :
                      premLits g x.val 0 e.2.2.1 ++
                        [(loopConstraintWord g x.val e.2.2.2, true)] ∈ allSymClauses g := by
                    refine mem_allSymClauses_rule3 g hsup he ?_
                    unfold constraintClauses
                    rw [ite_eq_left_iff.mpr (fun h => absurd ⟨he1, he2, hγlen⟩ h),
                        ite_eq_left_iff.mpr (fun h => absurd rfl h),
                        ite_eq_left_iff.mpr (fun h => absurd hrep h)]
                    exact List.mem_singleton_self _
                  obtain ⟨lit, hlit, hval⟩ := hcl k _ hcl_mem
                  rcases List.mem_append.mp hlit with hprem | hconcl
                  · simp only [premLits, List.mem_map, List.mem_range] at hprem
                    rcases hprem with ⟨i, hi, rfl⟩
                    dsimp only at hval
                    rw [zero_add, hmatchX i hi, hγX i hi] at hval
                    cases TailoredGameData.bit a i <;> simp at hval
                  · simp only [List.mem_singleton] at hconcl
                    subst hconcl
                    have hfix : unitaryWord U (loopConstraintWord g x.val e.2.2.2) (z k) = z k :=
                      decide_eq_true_iff.mp hval
                    by_cases hlen : e.2.2.2.length = g.lenAt x.val + g.lenAt x.val + 1
                    · have hodd : ¬ Even ((List.zipWith (· && ·) e.2.2.2
                          (g.full x a ++ g.full x a ++ [true])).count true) := by
                        intro hev
                        apply hunsat
                        exact ⟨by simpa [TailoredGameData.full, add_assoc] using hlen, hev⟩
                      unfold loopConstraintWord at hfix
                      rw [ite_eq_left_iff.mpr (fun h => absurd hlen h)] at hfix
                      set gs := ((List.range (g.lenAt x.val)).filter fun i =>
                          xor (e.2.2.2.getD i false) (e.2.2.2.getD (g.lenAt x.val + i) false)).map
                            (fun i => genIdx g x.val i) ++
                          if e.2.2.2.getD (g.lenAt x.val + g.lenAt x.val) false = true then [0] else []
                      have hfix_u : unitaryWord U (wordProd gs) u = u := by
                        refine hwordProd_comm gs (fun s hs => ?_) hfix
                        simp only [gs, List.mem_append, List.mem_map, List.mem_filter,
                          List.mem_range] at hs
                        rcases hs with ⟨i, ⟨hi, _⟩, rfl⟩ | hs0
                        · have hsi : genIdx g x.val i < (tailoredToPermTest g).nGen :=
                            genIdx_lt_nGen_of_lt_lenAt g x.isLt hi
                          have hiA := lt_of_lt_of_le hi (lenAt_le_ansLen g x.isLt)
                          refine ⟨hsi, ?_, ?_⟩ <;> intro v
                          · have h1 := LinearMap.congr_fun
                              (fourierProj_comm_elem (A := op x) (X := op x ⟨i, hiA⟩)
                                (hop_comm x ⟨i, hiA⟩) a) v
                            simpa [projOp, op, hi] using h1
                          · have h1 := LinearMap.congr_fun
                              (fourierProj_comm_elem (A := op x) (X := op x ⟨i, hiA⟩)
                                (hop_comm x ⟨i, hiA⟩) a) v
                            simpa [projOp, op, hi] using h1
                        · split_ifs at hs0
                          · simp only [List.mem_singleton] at hs0; subst hs0
                            refine ⟨nGen_pos g, ?_, ?_⟩ <;> intro v
                            · have h1 := LinearMap.congr_fun
                                (fourierProj_comm_elem (A := op x) (X := UJ)
                                  (fun j => by
                                    ext w; simp only [op, UJ, Module.End.mul_apply]; split_ifs
                                    · exact (hcomm_J _ w).symm
                                    · rfl) a) v
                              simpa [projOp, UJ] using h1
                            · have h1 := LinearMap.congr_fun
                                (fourierProj_comm_elem (A := op x) (X := UJ)
                                  (fun j => by
                                    ext w; simp only [op, UJ, Module.End.mul_apply]; split_ifs
                                    · exact (hcomm_J _ w).symm
                                    · rfl) a) v
                              simpa [projOp, UJ] using h1
                          · cases hs0
                      have heig_u : unitaryWord U (wordProd gs) u =
                          ((-1 : ℂ) ^ ((List.zipWith (· && ·) e.2.2.2
                            (g.full x a ++ g.full x a ++ [true])).count true)) • u := by
                        have haux : ∀ (l : List ℕ), (∀ i ∈ l, i < g.lenAt x.val) →
                            unitaryWord U (wordProd (l.map fun i => genIdx g x.val i)) u =
                              (l.map fun i => boolSign (TailoredGameData.bit a i)).prod • u := by
                          intro l
                          induction l with
                          | nil => intro _; simp [wordProd, unitaryWord]
                          | cons i tl ih =>
                              intro hlt
                              have hi := hlt i List.mem_cons_self
                              have hiA := lt_of_lt_of_le hi (lenAt_le_ansLen g x.isLt)
                              have hsi : genIdx g x.val i < (tailoredToPermTest g).nGen :=
                                genIdx_lt_nGen_of_lt_lenAt g x.isLt hi
                              rw [List.map_cons, wordProd, List.map_cons, unitaryWord]
                              simp only [hsi, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte,
                                LinearIsometryEquiv.trans_apply]
                              change U ⟨genIdx g x.val i, hsi⟩
                                (unitaryWord U (wordProd (tl.map fun i => genIdx g x.val i)) u) = _
                              rw [ih (fun r hr => hlt r (List.mem_cons_of_mem _ hr)), map_smul]
                              have hUop : U ⟨genIdx g x.val i, hsi⟩ u = op x ⟨i, hiA⟩ u := by
                                simp [op, hi]
                              rw [hUop, hu_X ⟨i, hiA⟩, smul_smul, List.map_cons, List.prod_cons]
                              congr 1
                              simp [TailoredGameData.bit, hiA, mul_comm]
                        have htail : unitaryWord U
                            (wordProd (if e.2.2.2.getD (g.lenAt x.val + g.lenAt x.val) false = true
                              then [0] else [])) u =
                            (if e.2.2.2.getD (g.lenAt x.val + g.lenAt x.val) false
                              then (-1 : ℂ) else 1) • u := by
                          have h0lt : 0 < (tailoredToPermTest g).nGen := nGen_pos g
                          by_cases hJ : e.2.2.2.getD (g.lenAt x.val + g.lenAt x.val) false = true
                          · simp only [hJ, ↓reduceIte]
                            have hU0 : unitaryWord U (wordProd [0]) u = UJ u := by
                              simp [wordProd, unitaryWord, h0lt, UJ]
                            rw [hU0, hu_F, neg_smul, one_smul]
                          · rw [ite_eq_right_iff.mpr (fun h => absurd h hJ),
                                ite_eq_right_iff.mpr (fun h => absurd h hJ)]
                            simp [wordProd, unitaryWord]
                        have hsplit : wordProd gs =
                            wordProd (((List.range (g.lenAt x.val)).filter fun i =>
                              xor (e.2.2.2.getD i false) (e.2.2.2.getD (g.lenAt x.val + i) false)).map
                              (fun i => genIdx g x.val i)) ++
                            wordProd (if e.2.2.2.getD (g.lenAt x.val + g.lenAt x.val) false = true
                              then [0] else []) := wordProd_append _ _
                        rw [hsplit,
                            unitaryWord_append, LinearIsometryEquiv.trans_apply, htail, map_smul,
                            haux _ (fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1),
                            smul_smul, mul_comm, loopConstraint_sign g x a e.2.2.2 hlen]
                      rw [neg_one_pow_eq_neg_one_of_not_even hodd, neg_smul, one_smul] at heig_u
                      have hneg : u = - u := hfix_u.symm.trans heig_u
                      have h2u : (2 : ℂ) • u = 0 := by
                        rw [two_smul]
                        calc u + u = -u + u := by rw [← hneg]
                          _ = 0 := neg_add_cancel u
                      exact (smul_eq_zero.mp h2u).resolve_left (by norm_num)
                    · -- Malformed length: loopConstraintWord = wordJ, contradicts hJ_ne k
                      have h0lt : 0 < (tailoredToPermTest g).nGen := nGen_pos g
                      unfold loopConstraintWord at hfix
                      rw [ite_eq_right_iff.mpr (fun h => absurd h hlen)] at hfix
                      have hJfix : U ⟨0, nGen_pos g⟩ (z k) = z k := by
                        simpa [wordJ, unitaryWord, h0lt] using hfix
                      exact absurd hJfix (hJ_ne k)
                · -- Non-loop case: x.val ≠ y.val
                  have hcl_mem :
                      (premLits g x.val 0 e.2.2.1 ++ premLits g y.val (g.lenRAt x.val) e.2.2.1) ++
                        [(edgeConstraintWord g x.val y.val e.2.2.2, true)] ∈ allSymClauses g := by
                    refine mem_allSymClauses_rule3 g hsup he ?_
                    unfold constraintClauses
                    rw [ite_eq_left_iff.mpr (fun h => absurd ⟨he1, he2, hγlen⟩ h),
                        ite_eq_right_iff.mpr (fun h => absurd h hxy)]
                    exact List.mem_singleton_self _
                  obtain ⟨lit, hlit, hval⟩ := hcl k _ hcl_mem
                  rcases List.mem_append.mp hlit with hprem | hconcl
                  · rcases List.mem_append.mp hprem with hpremX | hpremY
                    · simp only [premLits, List.mem_map, List.mem_range] at hpremX
                      rcases hpremX with ⟨i, hi, rfl⟩
                      dsimp only at hval
                      rw [zero_add, hmatchX i hi, hγX i hi] at hval
                      cases TailoredGameData.bit a i <;> simp at hval
                    · simp only [premLits, List.mem_map, List.mem_range] at hpremY
                      rcases hpremY with ⟨j, hj, rfl⟩
                      dsimp only at hval
                      rw [hmatchY j hj, hγY j hj] at hval
                      cases TailoredGameData.bit b j <;> simp at hval
                  · simp only [List.mem_singleton] at hconcl
                    subst hconcl
                    have hfix : unitaryWord U (edgeConstraintWord g x.val y.val e.2.2.2) (z k) =
                        z k := decide_eq_true_iff.mp hval
                    by_cases hlen : e.2.2.2.length = g.lenAt x.val + g.lenAt y.val + 1
                    · have hodd : ¬ Even ((List.zipWith (· && ·) e.2.2.2
                          (g.full x a ++ g.full y b ++ [true])).count true) := by
                        intro hev
                        apply hunsat
                        exact ⟨by simpa [TailoredGameData.full, add_assoc] using hlen, hev⟩
                      unfold edgeConstraintWord at hfix
                      rw [ite_eq_left_iff.mpr (fun h => absurd hlen h)] at hfix
                      set gs :=
                        ((List.range (g.lenAt x.val)).filter fun i => e.2.2.2.getD i false).map
                          (fun i => genIdx g x.val i) ++
                        ((List.range (g.lenAt y.val)).filter fun j =>
                          e.2.2.2.getD (g.lenAt x.val + j) false).map (fun j => genIdx g y.val j) ++
                        if e.2.2.2.getD (g.lenAt x.val + g.lenAt y.val) false = true then [0] else []
                      have hfix_u : unitaryWord U (wordProd gs) u = u := by
                        refine hwordProd_comm gs (fun s hs => ?_) hfix
                        simp only [gs, List.mem_append, List.mem_map, List.mem_filter,
                          List.mem_range] at hs
                        rcases hs with (⟨i, ⟨hi, _⟩, rfl⟩ | ⟨j, ⟨hj, _⟩, rfl⟩) | hs0
                        · have hsi : genIdx g x.val i < (tailoredToPermTest g).nGen :=
                            genIdx_lt_nGen_of_lt_lenAt g x.isLt hi
                          have hiA := lt_of_lt_of_le hi (lenAt_le_ansLen g x.isLt)
                          refine ⟨hsi, ?_, ?_⟩ <;> intro v
                          · have h1 := LinearMap.congr_fun
                              (fourierProj_comm_elem (A := op x) (X := op x ⟨i, hiA⟩)
                                (hop_comm x ⟨i, hiA⟩) a) v
                            simpa [projOp, op, hi] using h1
                          · have h1 := LinearMap.congr_fun
                              (fourierProj_comm_elem (A := op y) (X := op x ⟨i, hiA⟩)
                                (fun r => hop_commEdges x y hμ ⟨i, hiA⟩ r) b) v
                            simpa [projOp, op, hi] using h1
                        · have hsj : genIdx g y.val j < (tailoredToPermTest g).nGen :=
                            genIdx_lt_nGen_of_lt_lenAt g y.isLt hj
                          have hjA := lt_of_lt_of_le hj (lenAt_le_ansLen g y.isLt)
                          refine ⟨hsj, ?_, ?_⟩ <;> intro v
                          · have h1 := LinearMap.congr_fun
                              (fourierProj_comm_elem (A := op x) (X := op y ⟨j, hjA⟩)
                                (fun r => (hop_commEdges x y hμ r ⟨j, hjA⟩).symm) a) v
                            simpa [projOp, op, hj] using h1
                          · have h1 := LinearMap.congr_fun
                              (fourierProj_comm_elem (A := op y) (X := op y ⟨j, hjA⟩)
                                (hop_comm y ⟨j, hjA⟩) b) v
                            simpa [projOp, op, hj] using h1
                        · split_ifs at hs0
                          · simp only [List.mem_singleton] at hs0; subst hs0
                            refine ⟨nGen_pos g, ?_, ?_⟩ <;> intro v
                            · have h1 := LinearMap.congr_fun
                                (fourierProj_comm_elem (A := op x) (X := UJ)
                                  (fun r => by
                                    ext w; simp only [op, UJ, Module.End.mul_apply]; split_ifs
                                    · exact (hcomm_J _ w).symm
                                    · rfl) a) v
                              simpa [projOp, UJ] using h1
                            · have h1 := LinearMap.congr_fun
                                (fourierProj_comm_elem (A := op y) (X := UJ)
                                  (fun r => by
                                    ext w; simp only [op, UJ, Module.End.mul_apply]; split_ifs
                                    · exact (hcomm_J _ w).symm
                                    · rfl) b) v
                              simpa [projOp, UJ] using h1
                          · cases hs0
                      have heig_u : unitaryWord U (wordProd gs) u =
                          ((-1 : ℂ) ^ ((List.zipWith (· && ·) e.2.2.2
                            (g.full x a ++ g.full y b ++ [true])).count true)) • u := by
                        have hauxX : ∀ (l : List ℕ), (∀ i ∈ l, i < g.lenAt x.val) →
                            unitaryWord U (wordProd (l.map fun i => genIdx g x.val i)) u =
                              (l.map fun i => boolSign (TailoredGameData.bit a i)).prod • u := by
                          intro l
                          induction l with
                          | nil => intro _; simp [wordProd, unitaryWord]
                          | cons i tl ih =>
                              intro hlt
                              have hi := hlt i List.mem_cons_self
                              have hiA := lt_of_lt_of_le hi (lenAt_le_ansLen g x.isLt)
                              have hsi : genIdx g x.val i < (tailoredToPermTest g).nGen :=
                                genIdx_lt_nGen_of_lt_lenAt g x.isLt hi
                              rw [List.map_cons, wordProd, List.map_cons, unitaryWord]
                              simp only [hsi, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte,
                                LinearIsometryEquiv.trans_apply]
                              change U ⟨genIdx g x.val i, hsi⟩
                                (unitaryWord U (wordProd (tl.map fun i => genIdx g x.val i)) u) = _
                              rw [ih (fun r hr => hlt r (List.mem_cons_of_mem _ hr)), map_smul]
                              have hUop : U ⟨genIdx g x.val i, hsi⟩ u = op x ⟨i, hiA⟩ u := by
                                simp [op, hi]
                              rw [hUop, hu_X ⟨i, hiA⟩, smul_smul, List.map_cons, List.prod_cons]
                              congr 1
                              simp [TailoredGameData.bit, hiA, mul_comm]
                        have hauxY : ∀ (l : List ℕ), (∀ j ∈ l, j < g.lenAt y.val) →
                            unitaryWord U (wordProd (l.map fun j => genIdx g y.val j)) u =
                              (l.map fun j => boolSign (TailoredGameData.bit b j)).prod • u := by
                          intro l
                          induction l with
                          | nil => intro _; simp [wordProd, unitaryWord]
                          | cons j tl ih =>
                              intro hlt
                              have hj := hlt j List.mem_cons_self
                              have hjA := lt_of_lt_of_le hj (lenAt_le_ansLen g y.isLt)
                              have hsj : genIdx g y.val j < (tailoredToPermTest g).nGen :=
                                genIdx_lt_nGen_of_lt_lenAt g y.isLt hj
                              rw [List.map_cons, wordProd, List.map_cons, unitaryWord]
                              simp only [hsj, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte,
                                LinearIsometryEquiv.trans_apply]
                              change U ⟨genIdx g y.val j, hsj⟩
                                (unitaryWord U (wordProd (tl.map fun j => genIdx g y.val j)) u) = _
                              rw [ih (fun r hr => hlt r (List.mem_cons_of_mem _ hr)), map_smul]
                              have hUop : U ⟨genIdx g y.val j, hsj⟩ u = op y ⟨j, hjA⟩ u := by
                                simp [op, hj]
                              rw [hUop, hu_Y ⟨j, hjA⟩, smul_smul, List.map_cons, List.prod_cons]
                              congr 1
                              simp [TailoredGameData.bit, hjA, mul_comm]
                        have htail : unitaryWord U
                            (wordProd (if e.2.2.2.getD (g.lenAt x.val + g.lenAt y.val) false = true
                              then [0] else [])) u =
                            (if e.2.2.2.getD (g.lenAt x.val + g.lenAt y.val) false
                              then (-1 : ℂ) else 1) • u := by
                          have h0lt : 0 < (tailoredToPermTest g).nGen := nGen_pos g
                          by_cases hJ : e.2.2.2.getD (g.lenAt x.val + g.lenAt y.val) false = true
                          · simp only [hJ, ↓reduceIte]
                            have hU0 : unitaryWord U (wordProd [0]) u = UJ u := by
                              simp [wordProd, unitaryWord, h0lt, UJ]
                            rw [hU0, hu_F, neg_smul, one_smul]
                          · rw [ite_eq_right_iff.mpr (fun h => absurd h hJ),
                                ite_eq_right_iff.mpr (fun h => absurd h hJ)]
                            simp [wordProd, unitaryWord]
                        have hsplit : wordProd gs =
                            (wordProd (((List.range (g.lenAt x.val)).filter fun i =>
                                e.2.2.2.getD i false).map (fun i => genIdx g x.val i)) ++
                             wordProd (((List.range (g.lenAt y.val)).filter fun j =>
                                e.2.2.2.getD (g.lenAt x.val + j) false).map
                                (fun j => genIdx g y.val j))) ++
                            wordProd (if e.2.2.2.getD (g.lenAt x.val + g.lenAt y.val) false = true
                              then [0] else []) := by
                          dsimp only [gs]
                          rw [wordProd_append, wordProd_append]
                        rw [hsplit,
                            unitaryWord_append, unitaryWord_append,
                            LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
                            htail, map_smul, map_smul,
                            hauxY _ (fun j hj => List.mem_range.mp (List.mem_filter.mp hj).1),
                            map_smul,
                            hauxX _ (fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1),
                            smul_smul, smul_smul, ← edgeConstraint_sign g x y a b e.2.2.2 hlen]
                        congr 1; ring
                      rw [neg_one_pow_eq_neg_one_of_not_even hodd, neg_smul, one_smul] at heig_u
                      have hneg : u = - u := hfix_u.symm.trans heig_u
                      have h2u : (2 : ℂ) • u = 0 := by
                        rw [two_smul]
                        calc u + u = -u + u := by rw [← hneg]
                          _ = 0 := neg_add_cancel u
                      exact (smul_eq_zero.mp h2u).resolve_left (by norm_num)
                    · have h0lt : 0 < (tailoredToPermTest g).nGen := nGen_pos g
                      unfold edgeConstraintWord at hfix
                      rw [ite_eq_right_iff.mpr (fun h => absurd h hlen)] at hfix
                      have hJfix : U ⟨0, nGen_pos g⟩ (z k) = z k := by
                        simpa [wordJ, unitaryWord, h0lt] using hfix
                      exact absurd hJfix (hJ_ne k)
    -- From hbasis_zero, conclude projOp x a (projOp y b w) = 0 for all w ∈ W, hence M x a * M y b = 0
    have hW_zero : ∀ w : W, projOp x a (projOp y b w.val) = 0 := by
      rintro ⟨w0, v, hv⟩
      change projOp x a (projOp y b w0) = 0
      rw [← hv, ← z.sum_repr' v, map_sum, map_sum, map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [map_smul, map_smul, map_smul, hbasis_zero k, smul_zero]
    rw [← hmatW_mul (projOp x a) (projOp y b) (hproj_comm_F x a) (hproj_comm_F y b)]
    ext i j
    rw [hmatW_apply _ (fun v => by simp [Module.End.mul_apply, hproj_comm_F])]
    change inner ℂ (bW i : H) (projOp x a (projOp y b (bW j : H))) = 0
    rw [hW_zero (bW j), inner_zero_right]
  -- Compute strategyValue g.toGame S = 1
  refine ⟨S, ?_⟩
  have hd'_posR : (0 : ℝ) < (d' : ℝ) := Nat.cast_pos.mpr hd'_pos
  unfold strategyValue
  have hreplace : ∀ x y a b,
      g.toGame.μ x y * (if g.toGame.D x y a b then (1 : ℝ) else 0) *
        ((M x a * M y b).trace.re / (d' : ℝ)) =
      g.toGame.μ x y * ((M x a * M y b).trace.re / (d' : ℝ)) := by
    intro x y a b
    by_cases hμ : 0 < g.toGame.μ x y
    · by_cases hacc : g.Accepts x y a b
      · have hD : g.toGame.D x y a b = true := decide_eq_true hacc
        simp [hD]
      · have h0 := hvanish x y a b hμ hacc
        simp [h0]
    · have hμ0 : g.toGame.μ x y = 0 := le_antisymm (not_lt.mp hμ) (g.toGame.μ_nonneg x y)
      simp [hμ0]
  calc
    ∑ x, ∑ y, ∑ a, ∑ b,
        g.toGame.μ x y * (if g.toGame.D x y a b then (1 : ℝ) else 0) *
          ((((S.povm x).mats a).val * ((S.povm y).mats b).val).trace.re / (S.d : ℝ))
        = ∑ x, ∑ y, ∑ a, ∑ b, g.toGame.μ x y * ((M x a * M y b).trace.re / (d' : ℝ)) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hreplace x y a b
    _ = ∑ x, ∑ y, g.toGame.μ x y := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          simp_rw [← Finset.mul_sum, ← Finset.sum_div, ← Complex.re_sum, ← Matrix.trace_sum,
            ← Finset.mul_sum, ← Finset.sum_mul, hM_sum, Matrix.mul_one, Matrix.trace_one]
          simp [div_self hd'_posR.ne']
    _ = 1 := g.toGame.μ_sum_one

end Soundness

end ShannonAttain.Lemma2

/-! ## Section 6: Final Theorem (`lemma2_of_tailored_halting_reduction`) -/

namespace ShannonAttain

open HaltingGameValue TailoredGameValue Lemma2

/-- **Lemma 2** (Section 2 of the paper), conditional on `TailoredGameValue.TailoredHaltingReduction`
(`TMIP* = RE`): there is a computable map `f : Nat.Partrec.Code → PermTestData` producing valid
finite permutation tests such that halting programs have a perfect finite right permutation action
and any finite-dimensional complex unitary model passing `f c` forces halting. -/
theorem lemma2_of_tailored_halting_reduction
    (hred : TailoredGameValue.TailoredHaltingReduction) :
    ∃ f : Nat.Partrec.Code → PermTestData, Computable f ∧
      ∀ c : Nat.Partrec.Code,
        (f c).Valid ∧
        (HaltsOnEmpty c → ∃ N, (f c).HasPerfectAction N) ∧
        (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
           [FiniteDimensional ℂ H] [Nontrivial H]
           {ι : Type} [Fintype ι] [DecidableEq ι]
           (z : OrthonormalBasis ι ℂ H) (U : Fin (f c).nGen → (H ≃ₗᵢ[ℂ] H)),
           (f c).PassesUnitaryModel z U → HaltsOnEmpty c) := by
  rcases hred with ⟨g, hg_comp, hg_spec⟩
  refine ⟨fun c => tailoredToPermTest (g c),
    computable_tailoredToPermTest.comp hg_comp, fun c => ?_⟩
  refine ⟨tailoredToPermTest_valid (g c), ?_, ?_⟩
  · intro hhalt
    exact completeness_of_hasPerfectZPC (g c) ((hg_spec c).1 hhalt)
  · intro H _ _ _ _ ι _ _ z U hpass
    by_contra hnhalt
    obtain ⟨S, hval⟩ := soundness_syncStrategy_of_unitary (g c) z U hpass
    have hge : (1 : ℝ) ≤ gameValue (g c).toGame := hval ▸ le_gameValue_of_strategy (g c).toGame S
    have hle : gameValue (g c).toGame ≤ 1 / 2 := (hg_spec c).2 hnhalt
    linarith

end ShannonAttain
