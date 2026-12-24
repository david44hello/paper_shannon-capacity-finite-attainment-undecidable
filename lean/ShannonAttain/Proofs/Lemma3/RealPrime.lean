-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Proofs.PrimeTests
public import ShannonAttain.Proofs.PaleyProofs
public import ShannonAttain.Proofs.Sec7Numerics
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Section 7 ("One odd prime and the reals") for Lemma 3

For every prime `p ≥ 41` such that `t = 4p - 1` is prime and `t ≡ 3 (mod 4)` (in particular
`p ∈ {41, 53, 71, 83}`), constructs nonempty finite alphabets `Fin A` and `Fin B` and symmetric
diagonal-1 matrices `P` over `𝔽_p` and `V` over `ℚ` (whose cast to `ℝ` is positive semidefinite)
on `Bool × Fin A × Fin B` satisfying the three separation properties and rank bounds
`P.rank ≤ A`, `(V.map Rat.cast : Matrix _ _ ℝ).rank ≤ B`.
-/

namespace ShannonAttain.RealPrime
@[expose] public section

open Finset Matrix TwoPrimes
open scoped Kronecker

/-! ## Rank of a Kronecker product -/

/-- The rank of a Kronecker product of square matrices is at most the product of the ranks. -/
theorem rank_kronecker_le {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    (A : Matrix m m K) (B : Matrix n n K) : (A ⊗ₖ B).rank ≤ A.rank * B.rank := by
  classical
  obtain ⟨lA, rA, hA, _⟩ := supported_factor A (univ : Finset (Fin A.rank)) (by simp)
  obtain ⟨lB, rB, hB, _⟩ := supported_factor B (univ : Finset (Fin B.rank)) (by simp)
  let CA : Matrix m (Fin A.rank) K := .of lA
  let DA : Matrix (Fin A.rank) m K := .of fun i x => rA x i
  let CB : Matrix n (Fin B.rank) K := .of lB
  let DB : Matrix (Fin B.rank) n K := .of fun i x => rB x i
  have hCA : CA * DA = A := Matrix.ext hA
  have hCB : CB * DB = B := Matrix.ext hB
  conv_lhs => rw [← hCA, ← hCB, Matrix.mul_kronecker_mul]
  exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans (by simp [Fintype.card_prod]))

/-- Pullback of an `n`-fold tensor power of a matrix `M` along `f : I → Fin n → X`. -/
def powPullback {K I X : Type*} [CommSemiring K] (M : Matrix X X K) (n : ℕ)
    (f : I → Fin n → X) : Matrix I I K :=
  Matrix.of fun x y => ∏ k : Fin n, M (f x k) (f y k)

theorem powPullback_rank_le {K I X : Type*} [Field K] [Fintype I] [Fintype X]
    (M : Matrix X X K) (n : ℕ) (f : I → Fin n → X) :
    (powPullback M n f).rank ≤ M.rank ^ n := by
  induction n with
  | zero =>
    have h1 : powPullback M 0 f = Matrix.of (fun _ _ => (1 : K)) := by
      ext x y; simp [powPullback]
    rw [h1, pow_zero]
    let u : Matrix I (Fin 1) K := Matrix.of fun _ _ => 1
    let v : Matrix (Fin 1) I K := Matrix.of fun _ _ => 1
    have huv : Matrix.of (fun (_ _ : I) => (1 : K)) = u * v := by
      ext x y; simp [u, v, Matrix.mul_apply]
    rw [huv]
    exact (rank_mul_le_left u v).trans ((rank_le_card_width u).trans (by simp))
  | succ n ih =>
    let tail : I → Fin n → X := fun x k => f x k.succ
    let head : I → X := fun x => f x 0
    have hsub : powPullback M (n + 1) f =
        (M ⊗ₖ powPullback M n tail).submatrix (fun x => (head x, x)) (fun y => (head y, y)) := by
      ext x y
      simp only [powPullback, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.of_apply,
        Fin.prod_univ_succ, head, tail]
    rw [hsub]
    calc ((M ⊗ₖ powPullback M n tail).submatrix _ _).rank
        ≤ (M ⊗ₖ powPullback M n tail).rank := rank_submatrix_le _ _ _
      _ ≤ M.rank * (powPullback M n tail).rank := rank_kronecker_le _ _
      _ ≤ M.rank * M.rank ^ n := Nat.mul_le_mul_left _ (ih tail)
      _ = M.rank ^ (n + 1) := by rw [pow_succ']

theorem powPullback_posSemidef {I X : Type*} [Fintype I] [Fintype X]
    (M : Matrix X X ℝ) (hM : M.PosSemidef) (n : ℕ) (f : I → Fin n → X) :
    (powPullback M n f).PosSemidef := by
  induction n with
  | zero =>
    have h1 : powPullback M 0 f = Matrix.of (fun _ _ => (1 : ℝ)) := by
      ext x y; simp [powPullback]
    rw [h1]
    let u : Matrix (Fin 1) I ℝ := Matrix.of fun _ _ => 1
    have hu : Matrix.of (fun (_ _ : I) => (1 : ℝ)) = uᴴ * u := by
      ext x y; simp [u, Matrix.mul_apply]
    rw [hu]
    exact Matrix.posSemidef_conjTranspose_mul_self u
  | succ n ih =>
    let tail : I → Fin n → X := fun x k => f x k.succ
    let head : I → X := fun x => f x 0
    have hsub : powPullback M (n + 1) f =
        (M ⊗ₖ powPullback M n tail).submatrix (fun x => (head x, x)) (fun y => (head y, y)) := by
      ext x y
      simp only [powPullback, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.of_apply,
        Fin.prod_univ_succ, head, tail]
    rw [hsub]
    exact (hM.kronecker (ih tail)).submatrix _

/-! ## The quotient group `Γ` of normalized even binary vectors of length `4p` -/

/-- `Γ p`: even-weight binary vectors of length `4p` with first coordinate `0`, as an
`AddSubgroup` of `TwoPrimes.Word (4 * p)`. -/
def gammaSubgroup (p : ℕ) (hp : 0 < p) : AddSubgroup (TwoPrimes.Word (4 * p)) where
  carrier := {x | Even (hammingNorm x) ∧ x ⟨0, by omega⟩ = 0}
  add_mem' hx hy := ⟨even_add hx.1 hy.1, by simp [hx.2, hy.2]⟩
  zero_mem' := ⟨by simp, rfl⟩
  neg_mem' hx := by
    have hneg : ∀ w : TwoPrimes.Word (4 * p), -w = w := fun w => by
      ext i; exact CharTwo.neg_eq (w i)
    rwa [hneg]

abbrev Gamma (p : ℕ) (hp : 0 < p) := gammaSubgroup p hp

instance instFintypeGamma (p : ℕ) (hp : 0 < p) : Fintype (Gamma p hp) :=
  Subtype.fintype (fun x : TwoPrimes.Word (4 * p) => Even (hammingNorm x) ∧ x ⟨0, by omega⟩ = 0)

instance instDecidableEqGamma (p : ℕ) (hp : 0 < p) : DecidableEq (Gamma p hp) := by
  infer_instance

theorem card_gamma (p : ℕ) (hp : 1 ≤ p) :
    Fintype.card (Gamma p (by omega)) = 2 ^ (4 * p - 2) := by
  let toFree : Gamma p (by omega) → (Fin (4 * p - 2) → ZMod 2) :=
    fun x i => x.1 ⟨i.val + 2, by omega⟩
  let ofFree : (Fin (4 * p - 2) → ZMod 2) → Gamma p (by omega) := fun v =>
    ⟨fun j =>
      if h0 : j.val = 0 then 0
      else if h1 : j.val = 1 then ∑ i, v i
      else v ⟨j.val - 2, by omega⟩,
     by
       rw [parity]
       have hsplit : ∑ j : Fin (4 * p),
           (if h0 : j.val = 0 then (0 : ZMod 2)
            else if h1 : j.val = 1 then ∑ i, v i
            else v ⟨j.val - 2, by omega⟩) =
           (∑ i, v i) + ∑ i, v i := by
         have h01 : (⟨0, by omega⟩ : Fin (4 * p)) ≠ ⟨1, by omega⟩ := by
           intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
         rw [Finset.sum_eq_sum_sdiff_singleton_add (mem_univ (⟨0, by omega⟩ : Fin (4 * p)))]
         simp only [↓reduceDIte, add_zero]
         have hmem1 : (⟨1, by omega⟩ : Fin (4 * p)) ∈ univ \ {⟨0, by omega⟩} := by
           simp [h01.symm]
         rw [Finset.sum_eq_sum_sdiff_singleton_add hmem1]
         simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceDIte]
         rw [add_comm]
         congr 1
         refine Finset.sum_bij (fun (j : Fin (4 * p)) hj => ⟨j.val - 2, by
           simp only [mem_sdiff, mem_univ, mem_singleton, true_and] at hj
           have hne0 : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
           have hne1 : j.val ≠ 1 := fun h => hj.2 (Fin.ext h)
           omega⟩) ?_ ?_ ?_ ?_
         · intro _ _; exact mem_univ _
         · intro a ha b hb hab
           simp only [mem_sdiff, mem_univ, mem_singleton, true_and] at ha hb
           have ha0 : a.val ≠ 0 := fun h => ha.1 (Fin.ext h)
           have ha1 : a.val ≠ 1 := fun h => ha.2 (Fin.ext h)
           have hb0 : b.val ≠ 0 := fun h => hb.1 (Fin.ext h)
           have hb1 : b.val ≠ 1 := fun h => hb.2 (Fin.ext h)
           have hval : a.val - 2 = b.val - 2 := congrArg Fin.val hab
           exact Fin.ext (by omega)
         · intro i _
           refine ⟨⟨i.val + 2, by omega⟩, ?_, Fin.ext (by simp)⟩
           simp only [mem_sdiff, mem_univ, mem_singleton, true_and]
           constructor <;> (intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)
         · intro j hj
           simp only [mem_sdiff, mem_univ, mem_singleton, true_and] at hj
           have hj0 : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
           have hj1 : j.val ≠ 1 := fun h => hj.2 (Fin.ext h)
           simp [hj0, hj1]
       rw [hsplit]
       exact CharTwo.add_self_eq_zero _,
     by simp⟩
  have hleft : Function.LeftInverse ofFree toFree := by
    intro x
    apply Subtype.ext
    ext j
    simp only [ofFree, toFree]
    split_ifs with h0 h1
    · have hj : j = ⟨0, by omega⟩ := Fin.ext h0
      rw [hj, x.2.2]
    · have hj : j = ⟨1, by omega⟩ := Fin.ext h1
      have hpar := (parity x.1).mp x.2.1
      have h01 : (⟨0, by omega⟩ : Fin (4 * p)) ≠ ⟨1, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      rw [Finset.sum_eq_sum_sdiff_singleton_add (mem_univ (⟨0, by omega⟩ : Fin (4 * p))),
        x.2.2, add_zero] at hpar
      have hmem1 : (⟨1, by omega⟩ : Fin (4 * p)) ∈ univ \ {⟨0, by omega⟩} := by
        simp [h01.symm]
      rw [Finset.sum_eq_sum_sdiff_singleton_add hmem1] at hpar
      have htail : ∑ i : Fin (4 * p - 2), x.1 ⟨i.val + 2, by omega⟩ =
          ∑ k ∈ (univ \ {⟨0, by omega⟩}) \ {⟨1, by omega⟩}, x.1 k := by
        refine Finset.sum_bij (fun i _ => ⟨i.val + 2, by omega⟩) ?_ ?_ ?_ ?_
        · intro i _
          simp only [mem_sdiff, mem_univ, mem_singleton, true_and]
          constructor <;> (intro h; have hv := congrArg Fin.val h; dsimp at hv; omega)
        · intro a _ b _ hab
          have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)
        · intro k hk
          simp only [mem_sdiff, mem_univ, mem_singleton, true_and] at hk
          have hk0 : k.val ≠ 0 := fun h => hk.1 (Fin.ext h)
          have hk1 : k.val ≠ 1 := fun h => hk.2 (Fin.ext h)
          exact ⟨⟨k.val - 2, by omega⟩, mem_univ _, Fin.ext (by dsimp; omega)⟩
        · intro _ _; rfl
      rw [htail, hj]
      exact CharTwo.add_eq_zero.mp hpar
    · have hj2 : j.val - 2 + 2 = j.val := by omega
      exact congrArg x.1 (Fin.ext hj2)
  have hright : Function.RightInverse ofFree toFree := by
    intro v
    ext i
    simp only [toFree, ofFree]
    have h0 : i.val + 2 ≠ 0 := by omega
    have h1 : i.val + 2 ≠ 1 := by omega
    simp [h1]
  have heq : Gamma p (by omega) ≃ (Fin (4 * p - 2) → ZMod 2) :=
    ⟨toFree, ofFree, hleft, hright⟩
  rw [Fintype.card_congr heq, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-! ## Normalization of `A_0` into `Γ` and the Paley basis `B_0` -/

/-- Complementing a binary word of length `4p` flips every bit. -/
def flipAll {w : ℕ} (x : TwoPrimes.Word w) : TwoPrimes.Word w := x + fun _ => 1

theorem zmod2_dichotomy : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

theorem hammingNorm_flipAll {w : ℕ} (x : TwoPrimes.Word w) :
    hammingNorm (flipAll x) + hammingNorm x = w := by
  rw [hammingNorm, hammingNorm, ← Finset.card_union_of_disjoint]
  · convert Finset.card_fin w
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    rcases zmod2_dichotomy (x i) with h | h
    · left; show x i + 1 ≠ 0; rw [h]; decide
    · right; rw [h]; decide
  · rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [mem_filter, mem_univ, true_and] at hi1 hi2
    rcases zmod2_dichotomy (x i) with h | h
    · exact hi2 h
    · apply hi1; show x i + 1 = 0; rw [h]; decide

theorem hammingDist_flipAll_left {w : ℕ} (x y : TwoPrimes.Word w) :
    hammingDist (flipAll x) y + hammingDist x y = w := by
  rw [hammingDist_eq_hammingNorm, hammingDist_eq_hammingNorm]
  have hneg : ∀ u : TwoPrimes.Word w, -u = u := fun u => by ext i; exact CharTwo.neg_eq (u i)
  rw [hneg, hneg]
  have h : flipAll x + y = flipAll (x + y) := by
    ext i; simp [flipAll, add_right_comm]
  rw [h]
  exact hammingNorm_flipAll (x + y)

/-- Normalize an even-weight word of length `4p` into `Γ` by flipping if bit 0 is 1. -/
def normGamma (p : ℕ) (hp : 0 < p) (x : TwoPrimes.Word (4 * p)) (hx : Even (hammingNorm x)) :
    Gamma p hp :=
  if h0 : x ⟨0, by omega⟩ = 0 then ⟨x, hx, h0⟩
  else ⟨flipAll x, by
    have hsum := hammingNorm_flipAll x
    rcases hx with ⟨k, hk⟩
    exact ⟨2 * p - k, by omega⟩, by
    simp only [flipAll, Pi.add_apply]
    have h1 : x ⟨0, by omega⟩ = 1 := (zmod2_dichotomy _).resolve_left h0
    rw [h1]; decide⟩

theorem normGamma_injective_on_ball (p : ℕ) (hp : 1 ≤ p) :
    Function.Injective (fun a : Letter (4 * p) p =>
      normGamma p (by omega) a.1 (letter_even a)) := by
  intro a b hab
  have ha_le : hammingNorm a.1 ≤ p - 1 := (mem_filter.mp a.2).2.2
  have hb_le : hammingNorm b.1 ≤ p - 1 := (mem_filter.mp b.2).2.2
  have hval := congrArg Subtype.val hab
  dsimp only [normGamma] at hval
  split_ifs at hval with ha0 hb0 hb0
  · exact Subtype.ext hval
  · dsimp only at hval
    have hsum := hammingNorm_flipAll b.1
    rw [← hval] at hsum; omega
  · dsimp only at hval
    have hsum := hammingNorm_flipAll a.1
    rw [hval] at hsum; omega
  · apply Subtype.ext
    ext i
    have hi := congrFun hval i
    simp only [flipAll, Pi.add_apply] at hi
    exact add_right_cancel hi

theorem normGamma_ball_dist_dvd_p (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp : 1 ≤ p)
    (a b : Letter (4 * p) p)
    (h : p ∣ hammingDist (normGamma p (by omega) a.1 (letter_even a)).1
                         (normGamma p (by omega) b.1 (letter_even b)).1) : a = b := by
  have hd : p ∣ hammingDist a.1 b.1 := by
    unfold normGamma at h
    split_ifs at h with ha0 hb0 hb0
    · exact h
    · have hsum := hammingDist_flipAll_left b.1 a.1
      rw [hammingDist_comm b.1 a.1] at hsum
      rw [hammingDist_comm a.1 (flipAll b.1)] at h
      have h4p : p ∣ 4 * p := dvd_mul_left p 4
      have hsub : hammingDist a.1 b.1 = 4 * p - hammingDist (flipAll b.1) a.1 := by omega
      rw [hsub]
      exact Nat.dvd_sub h4p h
    · have hsum := hammingDist_flipAll_left a.1 b.1
      have h4p : p ∣ 4 * p := dvd_mul_left p 4
      have hsub : hammingDist a.1 b.1 = 4 * p - hammingDist (flipAll a.1) b.1 := by omega
      rw [hsub]
      exact Nat.dvd_sub h4p h
    · have hflip : hammingDist (flipAll a.1) (flipAll b.1) = hammingDist a.1 b.1 := by
        rw [hammingDist_eq_hammingNorm, hammingDist_eq_hammingNorm]
        congr 1; ext i
        simp only [Pi.add_apply, Pi.neg_apply, flipAll, CharTwo.neg_eq]
        have h2 : (1 : ZMod 2) + 1 = 0 := by decide
        calc a.1 i + 1 + (b.1 i + 1) = a.1 i + b.1 i + (1 + 1) := by abel
          _ = a.1 i + b.1 i := by rw [h2, add_zero]
      rwa [hflip] at h
  exact recover hp2 a b 0 (by simpa using hd)

theorem normGamma_ball_dist_ne_2p (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp : 1 ≤ p)
    (a b : Letter (4 * p) p) :
    hammingDist (normGamma p (by omega) a.1 (letter_even a)).1
                (normGamma p (by omega) b.1 (letter_even b)).1 ≠ 2 * p := by
  intro h
  have hdvd : p ∣ hammingDist (normGamma p (by omega) a.1 (letter_even a)).1
                              (normGamma p (by omega) b.1 (letter_even b)).1 := by
    rw [h]; exact dvd_mul_left p 2
  have hab := normGamma_ball_dist_dvd_p p hp2 hp a b hdvd
  subst hab
  simp at h
  omega

/-- The Paley basis `B_0` in `Γ p`, indexed by `Option (ZMod (4p - 1))`. -/
def paleyWord (p : ℕ) [Fact (4 * p - 1).Prime] (hp : 1 ≤ p) (ht3 : (4 * p - 1) % 4 = 3)
    (e : Fin (4 * p) ≃ Option (ZMod (4 * p - 1))) (he0 : e ⟨0, by omega⟩ = none)
    (r : Option (ZMod (4 * p - 1))) : Gamma p (by omega) :=
  ⟨fun i => if paleyBordered (4 * p - 1) r (e i) = -1 then 1 else 0,
   by
     have hpb := sec7_paley_bordered_proved (4 * p - 1) ht3
     have hcard : hammingNorm (fun i : Fin (4 * p) =>
         if paleyBordered (4 * p - 1) r (e i) = -1 then (1 : ZMod 2) else 0) =
         (univ.filter (fun b => paleyBordered (4 * p - 1) r b = -1)).card := by
       simp only [hammingNorm]
       refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
       · intro i hi
         simp only [mem_filter, mem_univ, true_and] at hi ⊢
         by_contra hne
         simp [hne] at hi
       · intro a _ b _ hab; exact e.injective hab
       · intro b hb
         simp only [mem_filter, mem_univ, true_and] at hb
         exact ⟨e.symm b, by simp [hb], e.apply_symm_apply b⟩
     rw [hcard]
     exact hpb.2.2.2 r,
   by
     have hpb := sec7_paley_bordered_proved (4 * p - 1) ht3
     dsimp only
     rw [he0, hpb.2.1 r]
     decide⟩

theorem paleyWord_dist (p : ℕ) [Fact (4 * p - 1).Prime] (hp : 1 ≤ p) (ht3 : (4 * p - 1) % 4 = 3)
    (e : Fin (4 * p) ≃ Option (ZMod (4 * p - 1))) (he0 : e ⟨0, by omega⟩ = none)
    (r r' : Option (ZMod (4 * p - 1))) (hne : r ≠ r') :
    hammingDist (paleyWord p hp ht3 e he0 r).1 (paleyWord p hp ht3 e he0 r').1 = 2 * p := by
  have hpb := sec7_paley_bordered_proved (4 * p - 1) ht3
  have hmul := congrArg (fun M => M r r') hpb.2.2.1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    ite_eq_right hne, smul_eq_mul, mul_zero] at hmul
  have hsum : ∑ i : Fin (4 * p),
      (if (paleyWord p hp ht3 e he0 r).1 i ≠ (paleyWord p hp ht3 e he0 r').1 i
       then (-1 : ℤ) else 1) = 0 := by
    rw [← hmul]
    rw [Fintype.sum_equiv e _ (fun b => paleyBordered (4 * p - 1) r b *
        paleyBordered (4 * p - 1) r' b)]
    intro i
    simp only [paleyWord]
    rcases hpb.1 r (e i) with h1 | h1 <;> rcases hpb.1 r' (e i) with h2 | h2 <;>
      simp [h1, h2]
  rw [h3_sum_pm, Fintype.card_fin] at hsum
  have hdist : (univ.filter fun i : Fin (4 * p) =>
      (paleyWord p hp ht3 e he0 r).1 i ≠ (paleyWord p hp ht3 e he0 r').1 i).card =
      hammingDist (paleyWord p hp ht3 e he0 r).1 (paleyWord p hp ht3 e he0 r').1 := rfl
  rw [hdist] at hsum
  omega

/-- Construct the coordinate bijection `Fin (4p) ≃ Option (ZMod (4p - 1))` sending `0 ↦ none`. -/
theorem exists_paley_equiv (p : ℕ) (hp : 1 ≤ p) :
    ∃ e : Fin (4 * p) ≃ Option (ZMod (4 * p - 1)), e ⟨0, by omega⟩ = none := by
  have : NeZero (4 * p - 1) := ⟨by omega⟩
  let e1 : Fin (4 * p - 1) ≃ ZMod (4 * p - 1) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, ZMod.card])
  let e0 : Fin (4 * p) ≃ Option (Fin (4 * p - 1)) :=
    { toFun := fun i => if h : i.val = 0 then none else some ⟨i.val - 1, by omega⟩
      invFun := fun o => match o with
        | none => ⟨0, by omega⟩
        | some j => ⟨j.val + 1, by omega⟩
      left_inv := fun i => by
        by_cases h : i.val = 0
        · simp [h]; exact Fin.ext h.symm
        · simp [h]; apply Fin.ext; dsimp; omega
      right_inv := fun o => by
        cases o with
        | none => simp
        | some j => simp }
  exact ⟨e0.trans (Equiv.optionCongr e1), by simp [e0]⟩

/-! ## The two tests `U_gamma` (over `𝔽_p`) and `V0_Q` (over `ℚ`, PSD over `ℝ`) -/

def signQ (b : ZMod 2) : ℚ := if b = 0 then 1 else -1

def UGamma (p : ℕ) (hp : 0 < p) : Matrix (Gamma p hp) (Gamma p hp) (ZMod p) :=
  Matrix.of fun x y => if p ∣ hammingDist x.1 y.1 then 1 else 0

def V0Q (p : ℕ) (hp : 0 < p) : Matrix (Gamma p hp) (Gamma p hp) ℚ :=
  Matrix.of fun x y => 1 - (hammingDist x.1 y.1 : ℚ) / (2 * p : ℚ)

theorem V0Q_eq_gram (p : ℕ) (hp : 0 < p) (x y : Gamma p hp) :
    V0Q p hp x y = (1 / (4 * p : ℚ)) * ∑ i : Fin (4 * p), signQ (x.1 i) * signQ (y.1 i) := by
  have hpt : ∀ i : Fin (4 * p),
      signQ (x.1 i) * signQ (y.1 i) = if x.1 i ≠ y.1 i then (-1 : ℚ) else 1 := by
    intro i
    rcases zmod2_dichotomy (x.1 i) with hx | hx <;> rcases zmod2_dichotomy (y.1 i) with hy | hy <;>
      simp [signQ, hx, hy]
  rw [Finset.sum_congr rfl (fun i _ => hpt i), h3_sum_pm, Fintype.card_fin]
  have hd : (univ.filter fun i : Fin (4 * p) => x.1 i ≠ y.1 i).card = hammingDist x.1 y.1 := rfl
  rw [hd]
  simp only [V0Q, Matrix.of_apply]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp
  ring

theorem V0R_posSemidef_and_rank (p : ℕ) (hp : 0 < p) :
    let V0R : Matrix (Gamma p hp) (Gamma p hp) ℝ := (V0Q p hp).map Rat.cast
    V0R.PosSemidef ∧ V0R.rank ≤ 4 * p := by
  intro V0R
  let c : ℝ := 1 / Real.sqrt (4 * p : ℝ)
  let S : Matrix (Gamma p hp) (Fin (4 * p)) ℝ :=
    Matrix.of fun x i => c * (signQ (x.1 i) : ℝ)
  have hS : V0R = S * Sᴴ := by
    ext x y
    simp only [V0R, Matrix.map_apply, V0Q_eq_gram, Matrix.mul_apply, Matrix.conjTranspose_apply,
      star_trivial, S, Matrix.of_apply]
    push_cast
    have hc2 : c * c = 1 / (4 * (p : ℝ)) := by
      simp only [c, one_div, ← mul_inv, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 4 * p)]
    calc (1 / (4 * (p : ℝ))) * ∑ i : Fin (4 * p), (signQ (x.1 i) : ℝ) * (signQ (y.1 i) : ℝ)
        = (c * c) * ∑ i : Fin (4 * p), (signQ (x.1 i) : ℝ) * (signQ (y.1 i) : ℝ) := by rw [hc2]
      _ = ∑ i : Fin (4 * p), c * (signQ (x.1 i) : ℝ) * (c * (signQ (y.1 i) : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [hS]
  refine ⟨?_, (rank_mul_le_left S Sᴴ).trans ((rank_le_card_width S).trans (by simp))⟩
  simpa using Matrix.posSemidef_conjTranspose_mul_self Sᴴ

theorem UGamma_V0Q_both_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp : 0 < p)
    (x y : Gamma p hp) (hU : UGamma p hp x y ≠ 0) (hV : V0Q p hp x y ≠ 0) : x = y := by
  have hp_dvd : p ∣ hammingDist x.1 y.1 := by
    simp only [UGamma, Matrix.of_apply] at hU
    by_contra hnd; simp [hnd] at hU
  have heven : 2 ∣ hammingDist x.1 y.1 := even_iff_two_dvd.mp (even_dist x.2.1 y.2.1)
  have h2p_dvd : 2 * p ∣ hammingDist x.1 y.1 :=
    ((Fact.out : p.Prime).odd_of_ne_two hp2).coprime_two_left.mul_dvd_of_dvd_of_dvd heven hp_dvd
  have hlt : hammingDist x.1 y.1 < 4 * p := by
    have hsub : univ.filter (fun i : Fin (4 * p) => x.1 i ≠ y.1 i) ⊆
        univ.erase ⟨0, by omega⟩ := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      refine mem_erase.mpr ⟨?_, mem_univ i⟩
      intro h0; subst h0; exact hi (by rw [x.2.2, y.2.2])
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
    change (univ.filter fun i : Fin (4 * p) => x.1 i ≠ y.1 i).card < 4 * p
    omega
  have hne2p : hammingDist x.1 y.1 ≠ 2 * p := by
    intro h2p
    apply hV
    simp only [V0Q, Matrix.of_apply, h2p]
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp; ring
  rcases h2p_dvd with ⟨k, hk⟩
  have hk2 : k < 2 := by nlinarith
  have hk0 : k = 0 := by
    by_cases h1 : k = 1
    · rw [h1, mul_one] at hk; exact absurd hk hne2p
    · omega
  rw [hk0, mul_zero] at hk
  exact Subtype.ext (eq_of_hammingDist_eq_zero hk)

theorem UGamma_rank_le (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp : 0 < p) :
    (UGamma p hp).rank ≤ (ball (4 * p) p).card := by
  let emb : Gamma p hp → TwoPrimes.E (4 * p) := fun x => ⟨x.1, x.2.1⟩
  have hsub : UGamma p hp = (TwoPrimes.test p (4 * p)).submatrix emb emb := by
    ext x y; rfl
  rw [hsub]
  exact (Matrix.rank_submatrix_le _ _ _).trans (sec7_U_rank_proved p (4 * p) hp2 (dvd_mul_left p 4))

/-! ## Card bound `|A_0| ≤ ∑_{i ≤ p} C(4p, i)` -/

theorem ball_card_le_sum_choose (p : ℕ) :
    ((ball (4 * p) p).card : ℝ) ≤ ∑ i ∈ range (p + 1), ((4 * p).choose i : ℝ) := by
  have hnat : (ball (4 * p) p).card ≤ ∑ i ∈ range (p + 1), (4 * p).choose i := by
    have hsub : ball (4 * p) p ⊆
        (range (p + 1)).biUnion (fun i =>
          univ.filter (fun x : TwoPrimes.Word (4 * p) => hammingNorm x = i)) := by
      intro x hx
      simp only [ball, mem_filter, mem_univ, true_and] at hx
      refine mem_biUnion.mpr ⟨hammingNorm x, mem_range.mpr (by omega),
        mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine Finset.sum_le_sum (fun i _ => ?_)
    have heq : (univ.filter (fun x : TwoPrimes.Word (4 * p) => hammingNorm x = i)).card =
        (powersetCard i (univ : Finset (Fin (4 * p)))).card := by
      refine Finset.card_bij (fun x _ => univ.filter (fun j => x j ≠ 0)) ?_ ?_ ?_
      · intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx
        exact mem_powersetCard.mpr ⟨subset_univ _, hx⟩
      · intro x _ y _ hxy
        ext j
        have hj : (x j ≠ 0) ↔ (y j ≠ 0) := by
          have := Finset.ext_iff.mp hxy j
          simpa using this
        rcases zmod2_dichotomy (x j) with hx | hx <;> rcases zmod2_dichotomy (y j) with hy | hy <;>
          simp [hx, hy] at hj ⊢
      · intro s hs
        rw [mem_powersetCard] at hs
        refine ⟨fun j => if j ∈ s then 1 else 0, ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and, hammingNorm]
          convert hs.2
          ext j; simp
        · ext j; simp
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact_mod_cast hnat

/-! ## Main Theorem: One odd prime and the reals (Lemma 3 real-prime factor) -/

/-- Section 7 ("One odd prime and the reals"): for any prime `p ≥ 41` with `4p - 1` prime and
`≡ 3 (mod 4)`, there exist `A, B > 0` and symmetric diagonal-1 matrices `P` over `𝔽_p` and `V`
over `ℚ` (whose cast to `ℝ` is PSD) on `Bool × Fin A × Fin B` with ranks ≤ `A, B` and all three
separation properties. -/
theorem lemma3_prime_real (p : ℕ) [Fact p.Prime] [Fact (4 * p - 1).Prime]
    (hp41 : 41 ≤ p) (ht3 : (4 * p - 1) % 4 = 3) :
    ∃ (A B : ℕ)
      (P : Matrix (Bool × Fin A × Fin B) (Bool × Fin A × Fin B) (ZMod p))
      (V : Matrix (Bool × Fin A × Fin B) (Bool × Fin A × Fin B) ℚ),
      0 < A ∧ 0 < B ∧
      P.IsSymm ∧ V.IsSymm ∧
      (∀ x, P x x = 1) ∧ (∀ x, V x x = 1) ∧
      P.rank ≤ A ∧
      ((V.map (Rat.cast : ℚ → ℝ)).rank ≤ B) ∧
      (V.map (Rat.cast : ℚ → ℝ)).PosSemidef ∧
      (∀ x y, P x y ≠ 0 → V x y ≠ 0 → x = y) ∧
      (∀ z a a' b, P (z, a, b) (z, a', b) ≠ 0 → a = a') ∧
      (∀ z a b b', V (z, a, b) (z, a, b') ≠ 0 → b = b') := by
  classical
  have hp0 : 0 < p := by omega
  have hp1 : 1 ≤ p := by omega
  have hp2 : p ≠ 2 := by omega
  obtain ⟨ePaley, he0⟩ := exists_paley_equiv p hp1
  let B0 := Option (ZMod (4 * p - 1))
  let A0 := Letter (4 * p) p
  let aEmb : A0 → Gamma p hp0 := fun a => normGamma p hp0 a.1 (letter_even a)
  let bEmb : B0 → Gamma p hp0 := fun b => paleyWord p hp1 ht3 ePaley he0 b
  -- Unique sums in A0 + B0
  have huniq : ∀ (a a' : A0) (b b' : B0), aEmb a + bEmb b = aEmb a' + bEmb b' → a = a' ∧ b = b' := by
    intro a a' b b' hsum
    have hbb : b = b' := by
      by_contra hne
      have hdiff : aEmb a + aEmb a' = bEmb b + bEmb b' := by
        have h1 : (aEmb a + bEmb b) + (aEmb a' + bEmb b) =
            (aEmb a' + bEmb b') + (aEmb a' + bEmb b) := congrArg (· + (aEmb a' + bEmb b)) hsum
        have hself : ∀ u : Gamma p hp0, u + u = 0 := fun u =>
          Subtype.ext (by ext i; exact CharTwo.add_self_eq_zero (u.1 i))
        calc aEmb a + aEmb a'
            = (aEmb a + bEmb b) + (aEmb a' + bEmb b) := by
                rw [add_add_add_comm, hself (bEmb b), add_zero]
          _ = (aEmb a' + bEmb b') + (aEmb a' + bEmb b) := h1
          _ = bEmb b + bEmb b' := by
                rw [add_add_add_comm, hself (aEmb a'), zero_add, add_comm]
      have hdist_eq : hammingDist (aEmb a).1 (aEmb a').1 = hammingDist (bEmb b).1 (bEmb b').1 := by
        rw [hammingDist_eq_hammingNorm, hammingDist_eq_hammingNorm]
        have hneg : ∀ u : TwoPrimes.Word (4 * p), -u = u := fun u => by
          ext i; exact CharTwo.neg_eq (u i)
        rw [hneg, hneg]
        exact congrArg (fun g : Gamma p hp0 => hammingNorm g.1) hdiff
      rw [paleyWord_dist p hp1 ht3 ePaley he0 b b' hne] at hdist_eq
      exact normGamma_ball_dist_ne_2p p hp2 hp1 a a' hdist_eq
    subst hbb
    exact ⟨normGamma_injective_on_ball p hp1 (add_right_cancel hsum), rfl⟩
  -- Greedy choice of F0 : Bool × A0 → Gamma p hp0
  have : NeZero (4 * p - 1) := ⟨by omega⟩
  have hcardB0 : Fintype.card B0 = 4 * p := by
    simp [B0, ZMod.card]; omega
  have hgreedy : Fintype.card (Bool × A0) * Fintype.card B0 ^ 2 <
      (univ : Finset (Gamma p hp0)).card := by
    rw [Finset.card_univ, card_gamma p hp1, Fintype.card_prod, Fintype.card_bool, hcardB0]
    have hA0_real : (Fintype.card A0 : ℝ) ≤ (81 / 8 : ℝ) ^ p := by
      have h1 : (Fintype.card A0 : ℝ) = ((ball (4 * p) p).card : ℝ) := by
        simp [A0, Letter]
      rw [h1]
      exact (ball_card_le_sum_choose p).trans (sec7_A0_card_bound_proved p)
    have hineq := sec7_greedy_ineq_proved p hp41
    have hlt_real : ((2 * Fintype.card A0 * (4 * p) ^ 2 : ℕ) : ℝ) < ((2 ^ (4 * p - 2) : ℕ) : ℝ) := by
      push_cast
      have h4p2 : (0 : ℝ) ≤ (4 * (p : ℝ)) ^ 2 := by positivity
      calc 2 * (Fintype.card A0 : ℝ) * (4 * (p : ℝ)) ^ 2
          ≤ 2 * (81 / 8 : ℝ) ^ p * (4 * (p : ℝ)) ^ 2 := by nlinarith
        _ < (2 : ℝ) ^ (4 * p - 2) := hineq
    exact_mod_cast hlt_real
  obtain ⟨F0, _, hF0⟩ := translates (univ : Finset (Gamma p hp0)) bEmb hgreedy
  -- Equal-fiber map S0 : (Fin j → B0) → Gamma p hp0 with j = 2p - 1
  let j := 2 * p - 1
  have hcardFib : Fintype.card (Fin j → B0) = Fintype.card (Gamma p hp0 × Fin (p ^ j)) := by
    rw [Fintype.card_fun, Fintype.card_fin, hcardB0, Fintype.card_prod, card_gamma p hp1,
      Fintype.card_fin]
    have h4 : (4 * p) ^ j = 2 ^ (2 * j) * p ^ j := by
      rw [mul_pow, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    rw [h4, show 2 * j = 4 * p - 2 by omega]
  let eS : (Fin j → B0) ≃ Gamma p hp0 × Fin (p ^ j) := Fintype.equivOfCardEq hcardFib
  let S0 : (Fin j → B0) → Gamma p hp0 := fun d => (eS d).1
  let piShift (δ : Gamma p hp0) : Equiv.Perm (Fin j → B0) :=
    { toFun := fun d => eS.symm ((eS d).1 + δ, (eS d).2)
      invFun := fun d => eS.symm ((eS d).1 + δ, (eS d).2)
      left_inv := fun d => by
        simp only [Equiv.apply_symm_apply]
        have hself : ∀ u : Gamma p hp0, u + u = 0 := fun u =>
          Subtype.ext (by ext i; exact CharTwo.add_self_eq_zero (u.1 i))
        have hadd : (eS d).1 + δ + δ = (eS d).1 := by rw [add_assoc, hself, add_zero]
        rw [hadd, Prod.mk.eta, Equiv.symm_apply_apply]
      right_inv := fun d => by
        simp only [Equiv.apply_symm_apply]
        have hself : ∀ u : Gamma p hp0, u + u = 0 := fun u =>
          Subtype.ext (by ext i; exact CharTwo.add_self_eq_zero (u.1 i))
        have hadd : (eS d).1 + δ + δ = (eS d).1 := by rw [add_assoc, hself, add_zero]
        rw [hadd, Prod.mk.eta, Equiv.symm_apply_apply] }
  have hS0_pi (δ : Gamma p hp0) (d : Fin j → B0) : S0 (piShift δ d) = S0 d + δ := by
    simp [S0, piShift]
  -- Alphabets A_tot = A0 × (Fin j → A0), B_tot = B0 × (Fin j → B0)
  let AT := A0 × (Fin j → A0)
  let BT := B0 × (Fin j → B0)
  let A := Fintype.card AT
  let B := Fintype.card BT
  have hApos : 0 < A := by
    have h0 : (0 : TwoPrimes.Word (4 * p)) ∈ ball (4 * p) p := by simp [ball]
    exact Fintype.card_pos_iff.mpr ⟨(⟨0, h0⟩, fun _ => ⟨0, h0⟩)⟩
  have hBpos : 0 < B := Fintype.card_pos_iff.mpr ⟨(none, fun _ => none)⟩
  let eA : Fin A ≃ AT := (Fintype.equivFin AT).symm
  let eB : Fin B ≃ BT := (Fintype.equivFin BT).symm
  let enc : Bool × Fin A × Fin B → Fin (j + 1) → Gamma p hp0 := fun ⟨z, ia, ib⟩ =>
    let ac := eA ia
    let bd := eB ib
    let πd := piShift (aEmb ac.1 + F0 (z, ac.1)) bd.2
    Fin.cases (aEmb ac.1 + bEmb bd.1 + S0 bd.2) (fun k => aEmb (ac.2 k) + bEmb (πd k))
  let P : Matrix (Bool × Fin A × Fin B) (Bool × Fin A × Fin B) (ZMod p) :=
    powPullback (UGamma p hp0) (j + 1) enc
  let V : Matrix (Bool × Fin A × Fin B) (Bool × Fin A × Fin B) ℚ :=
    powPullback (V0Q p hp0) (j + 1) enc
  have hVR : V.map (Rat.cast : ℚ → ℝ) = powPullback ((V0Q p hp0).map Rat.cast) (j + 1) enc := by
    ext x y; simp [V, powPullback]
  refine ⟨A, B, P, V, hApos, hBpos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- P.IsSymm
    apply Matrix.IsSymm.ext; intro x y
    simp only [P, powPullback, Matrix.of_apply, UGamma]
    refine Finset.prod_congr rfl (fun k _ => by rw [hammingDist_comm])
  · -- V.IsSymm
    apply Matrix.IsSymm.ext; intro x y
    simp only [V, powPullback, Matrix.of_apply, V0Q]
    refine Finset.prod_congr rfl (fun k _ => by rw [hammingDist_comm])
  · -- P x x = 1
    intro x
    simp [P, powPullback, UGamma]
  · -- V x x = 1
    intro x
    simp [V, powPullback, V0Q]
  · -- P.rank ≤ A
    calc P.rank ≤ (UGamma p hp0).rank ^ (j + 1) := powPullback_rank_le _ _ _
      _ ≤ (ball (4 * p) p).card ^ (j + 1) := Nat.pow_le_pow_left (UGamma_rank_le p hp2 hp0) _
      _ = A := by simp [A, AT, A0, Letter, pow_succ']
  · -- V_R.rank ≤ B
    rw [hVR]
    calc (powPullback ((V0Q p hp0).map Rat.cast) (j + 1) enc).rank
        ≤ ((V0Q p hp0).map Rat.cast).rank ^ (j + 1) := powPullback_rank_le _ _ _
      _ ≤ (4 * p) ^ (j + 1) := Nat.pow_le_pow_left (V0R_posSemidef_and_rank p hp0).2 _
      _ = B := by simp [B, BT, hcardB0, pow_succ']
  · -- V_R.PosSemidef
    rw [hVR]
    exact powPullback_posSemidef _ (V0R_posSemidef_and_rank p hp0).1 _ _
  · -- (1) simultaneous passage forces equality
    rintro ⟨z, ia, ib⟩ ⟨z', ia', ib'⟩ hP hV
    have hcoord : ∀ k : Fin (j + 1), enc (z, ia, ib) k = enc (z', ia', ib') k := by
      intro k
      have hUk : UGamma p hp0 (enc (z, ia, ib) k) (enc (z', ia', ib') k) ≠ 0 := by
        intro h0; apply hP; exact Finset.prod_eq_zero (mem_univ k) h0
      have hVk : V0Q p hp0 (enc (z, ia, ib) k) (enc (z', ia', ib') k) ≠ 0 := by
        intro h0; apply hV; exact Finset.prod_eq_zero (mem_univ k) h0
      exact UGamma_V0Q_both_eq p hp2 hp0 _ _ hUk hVk
    set ac := eA ia; set ac' := eA ia'
    set bd := eB ib; set bd' := eB ib'
    set πd := piShift (aEmb ac.1 + F0 (z, ac.1)) bd.2
    set πd' := piShift (aEmb ac'.1 + F0 (z', ac'.1)) bd'.2
    have htail : ∀ k : Fin j, ac.2 k = ac'.2 k ∧ πd k = πd' k := fun k =>
      huniq (ac.2 k) (ac'.2 k) (πd k) (πd' k) (by simpa [enc, ac, ac', bd, bd', πd, πd'] using hcoord k.succ)
    have hc_eq : ac.2 = ac'.2 := funext fun k => (htail k).1
    have hπ_eq : πd = πd' := funext fun k => (htail k).2
    have hS_eq : S0 bd.2 + (aEmb ac.1 + F0 (z, ac.1)) = S0 bd'.2 + (aEmb ac'.1 + F0 (z', ac'.1)) := by
      rw [← hS0_pi, ← hS0_pi]; exact congrArg S0 hπ_eq
    have h0 : aEmb ac.1 + bEmb bd.1 + S0 bd.2 = aEmb ac'.1 + bEmb bd'.1 + S0 bd'.2 := by
      simpa [enc, ac, ac', bd, bd'] using hcoord 0
    have hself : ∀ u : Gamma p hp0, u + u = 0 := fun u =>
      Subtype.ext (by ext i; exact CharTwo.add_self_eq_zero (u.1 i))
    have hF_eq : bEmb bd.1 + F0 (z, ac.1) = bEmb bd'.1 + F0 (z', ac'.1) := by
      have hadd := congrArg₂ (· + ·) h0 hS_eq
      have hlhs : (aEmb ac.1 + bEmb bd.1 + S0 bd.2) + (S0 bd.2 + (aEmb ac.1 + F0 (z, ac.1))) =
          bEmb bd.1 + F0 (z, ac.1) := by
        calc (aEmb ac.1 + bEmb bd.1 + S0 bd.2) + (S0 bd.2 + (aEmb ac.1 + F0 (z, ac.1)))
            = (aEmb ac.1 + aEmb ac.1) + (S0 bd.2 + S0 bd.2) + (bEmb bd.1 + F0 (z, ac.1)) := by abel
          _ = bEmb bd.1 + F0 (z, ac.1) := by rw [hself, hself, zero_add, zero_add]
      have hrhs : (aEmb ac'.1 + bEmb bd'.1 + S0 bd'.2) + (S0 bd'.2 + (aEmb ac'.1 + F0 (z', ac'.1))) =
          bEmb bd'.1 + F0 (z', ac'.1) := by
        calc (aEmb ac'.1 + bEmb bd'.1 + S0 bd'.2) + (S0 bd'.2 + (aEmb ac'.1 + F0 (z', ac'.1)))
            = (aEmb ac'.1 + aEmb ac'.1) + (S0 bd'.2 + S0 bd'.2) + (bEmb bd'.1 + F0 (z', ac'.1)) := by abel
          _ = bEmb bd'.1 + F0 (z', ac'.1) := by rw [hself, hself, zero_add, zero_add]
      rw [hlhs, hrhs] at hadd; exact hadd
    have hza : (z, ac.1) = (z', ac'.1) := hF0 (z, ac.1) (z', ac'.1) bd.1 bd'.1 hF_eq
    obtain ⟨rz, ra⟩ := Prod.mk.inj hza
    subst rz
    have hb1 : bd.1 = bd'.1 := by
      rw [ra] at hF_eq
      exact (huniq ac.1 ac.1 bd.1 bd'.1 (by rw [add_right_cancel hF_eq])).2
    have hd2 : bd.2 = bd'.2 := by
      dsimp only [πd, πd'] at hπ_eq
      rw [ra] at hπ_eq
      exact (piShift (aEmb ac'.1 + F0 (z, ac'.1))).injective hπ_eq
    have hia : ia = ia' := eA.injective (Prod.ext ra hc_eq)
    have hib : ib = ib' := eB.injective (Prod.ext hb1 hd2)
    rw [hia, hib]
  · -- (2) at fixed z, b passage of P forces a = a'
    intro z ia ia' ib hP
    have hadd_r : ∀ u v c : Gamma p hp0, hammingDist (u + c).1 (v + c).1 = hammingDist u.1 v.1 := by
      intro u v c; simp [hammingDist]
    have hU0 : UGamma p hp0 (enc (z, ia, ib) 0) (enc (z, ia', ib) 0) ≠ 0 :=
      fun h0 => hP (Finset.prod_eq_zero (mem_univ (0 : Fin (j + 1))) h0)
    have hd0 : p ∣ hammingDist (aEmb (eA ia).1).1 (aEmb (eA ia').1).1 := by
      have hdvd : p ∣ hammingDist (aEmb (eA ia).1 + bEmb (eB ib).1 + S0 (eB ib).2).1
                                  (aEmb (eA ia').1 + bEmb (eB ib).1 + S0 (eB ib).2).1 := by
        by_contra hnd
        apply hU0
        simp only [UGamma, Matrix.of_apply, enc, Fin.cases_zero]
        exact ite_eq_right hnd
      rwa [add_assoc, add_assoc, hadd_r] at hdvd
    have ha1 : (eA ia).1 = (eA ia').1 := normGamma_ball_dist_dvd_p p hp2 hp1 _ _ hd0
    have hc_eq : (eA ia).2 = (eA ia').2 := funext fun k => by
      have hUk : UGamma p hp0 (enc (z, ia, ib) k.succ) (enc (z, ia', ib) k.succ) ≠ 0 :=
        fun h0 => hP (Finset.prod_eq_zero (mem_univ (k.succ : Fin (j + 1))) h0)
      have hdvd : p ∣ hammingDist
          (aEmb ((eA ia).2 k) + bEmb (piShift (aEmb (eA ia).1 + F0 (z, (eA ia).1)) (eB ib).2 k)).1
          (aEmb ((eA ia').2 k) + bEmb (piShift (aEmb (eA ia').1 + F0 (z, (eA ia').1)) (eB ib).2 k)).1 := by
        by_contra hnd
        apply hUk
        simp only [UGamma, Matrix.of_apply, enc, Fin.cases_succ]
        exact ite_eq_right hnd
      rw [ha1, hadd_r] at hdvd
      exact normGamma_ball_dist_dvd_p p hp2 hp1 _ _ hdvd
    exact eA.injective (Prod.ext ha1 hc_eq)
  · -- (3) at fixed z, a passage of V forces b = b'
    intro z ia ib ib' hV
    have hadd_l : ∀ c u v : Gamma p hp0, hammingDist (c + u).1 (c + v).1 = hammingDist u.1 v.1 := by
      intro c u v; simp [hammingDist]
    have hadd_r : ∀ u v c : Gamma p hp0, hammingDist (u + c).1 (v + c).1 = hammingDist u.1 v.1 := by
      intro u v c; simp [hammingDist]
    let δ := aEmb (eA ia).1 + F0 (z, (eA ia).1)
    have hπ_eq : piShift δ (eB ib).2 = piShift δ (eB ib').2 := funext fun k => by
      have hVk : V0Q p hp0 (enc (z, ia, ib) k.succ) (enc (z, ia, ib') k.succ) ≠ 0 :=
        fun h0 => hV (Finset.prod_eq_zero (mem_univ (k.succ : Fin (j + 1))) h0)
      by_contra hne
      apply hVk
      change 1 - (hammingDist (aEmb ((eA ia).2 k) + bEmb (piShift δ (eB ib).2 k)).1
          (aEmb ((eA ia).2 k) + bEmb (piShift δ (eB ib').2 k)).1 : ℚ) / (2 * p : ℚ) = 0
      rw [hadd_l, paleyWord_dist p hp1 ht3 ePaley he0 _ _ hne]
      have hp0q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp; ring
    have hd2 : (eB ib).2 = (eB ib').2 := (piShift δ).injective hπ_eq
    have hb1 : (eB ib).1 = (eB ib').1 := by
      have hV0 : V0Q p hp0 (enc (z, ia, ib) 0) (enc (z, ia, ib') 0) ≠ 0 :=
        fun h0 => hV (Finset.prod_eq_zero (mem_univ (0 : Fin (j + 1))) h0)
      by_contra hne
      apply hV0
      change 1 - (hammingDist (aEmb (eA ia).1 + bEmb (eB ib).1 + S0 (eB ib).2).1
          (aEmb (eA ia).1 + bEmb (eB ib').1 + S0 (eB ib').2).1 : ℚ) / (2 * p : ℚ) = 0
      rw [hd2, hadd_r, hadd_l, paleyWord_dist p hp1 ht3 ePaley he0 _ _ hne]
      have hp0q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp; ring
    exact eB.injective (Prod.ext hb1 hd2)

end
end ShannonAttain.RealPrime
