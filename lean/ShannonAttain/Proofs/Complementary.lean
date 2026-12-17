-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Proofs.TwoPrimes
public import ShannonAttain.Proofs.Maximum

/-!
# The complementary graphs

Use the two tests for primes 83 and 41. The nonzero off-diagonal
entries of the second test define the edges of B. The first test fits
the complement, as a pair of different vertices cannot pass both tests.
-/

namespace ShannonAttain
public section
namespace TwoPrimes

/-- The zero word and the word supported on the first two positions
give four different ordered pairs of small words. -/
theorem double_lower {m p : ℕ} (hm : 2 ≤ m) (hp : 3 ≤ p) :
    4 ≤ Fintype.card (Double m p) := by
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i,j]
  let x : Word m := fun t ↦ if t ∈ ({i,j} : Finset (Fin m)) then 1 else 0
  have hx : hammingNorm x = 2 := by
    have he : (Finset.univ.filter fun t ↦ x t ≠ 0) = {i,j} := by
      ext t
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
      unfold x
      split <;> simp_all only [ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false]
    rw [hammingNorm,he]
    simp [hij]
  have h0 : (0 : Word m) ∈ ball m p := by simp [ball]
  have hb : x ∈ ball m p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [hx]
    exact ⟨by decide, by omega⟩⟩
  have hn : 0 ≠ x := by
    intro he
    rw [← he, hammingNorm_zero] at hx
    contradiction
  have hcard : 2 ≤ (ball m p).card := Finset.one_lt_card_iff.mpr ⟨0, x, h0, hb, hn⟩
  simpa only [Double, Letter, Fintype.card_prod, Fintype.card_coe] using Nat.mul_le_mul hcard hcard

variable {A B : ℕ}
abbrev Triple (A B : ℕ) := Bool × Fin A × Fin B

/-- At a fixed bit and fixed first symbol the second test sees an
independent set. These fibers are the cliques of the complement. -/
theorem triple_pair (ha : 0 < A)
    (P : Matrix (Triple A B) (Triple A B) (ZMod 83))
    (V : Matrix (Triple A B) (Triple A B) (ZMod 41))
    (hsym : V.IsSymm) (hdP : ∀ x, P x x = 1) (hdV : ∀ x, V x x = 1)
    (hrP : P.rank ≤ A) (hrV : V.rank ≤ B)
    (both : ∀ x y, P x y ≠ 0 → V x y ≠ 0 → x = y)
    (fiber : ∀ z a b b', V (z, a, b) (z, a, b') ≠ 0 → b = b') :
    Nonempty (ComplementaryPair (2*A) B) := by
  let J := Fin (2*A*B)
  let e : J ≃ Triple A B := Fintype.equivOfCardEq (by simp [J,Triple,mul_assoc])
  let G : SimpleGraph J := {
    Adj := fun x y ↦ x ≠ y ∧ V (e x) (e y) ≠ 0
    symm := ⟨fun x y h ↦ ⟨h.1.symm, by rw [hsym.apply]; exact h.2⟩⟩
    loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let D : SimpleGraph J := Gᶜ
  have hB : FitRankLE (ZMod 41) G B := by
    refine ⟨V.submatrix e e, ⟨fun x ↦ hdV _, ?_⟩, (V.rank_submatrix_le e e).trans hrV⟩
    intro x y h
    by_contra hne
    exact h (Or.inr ⟨fun he ↦ h (Or.inl he),hne⟩)
  have cross (x y : J) (h : ¬ Confusable D x y) : G.Adj x y := by
    by_contra hn
    exact h (Or.inr ⟨fun he ↦ h (Or.inl he), hn⟩)
  have hD83 : IsFitting D (P.submatrix e e) := by
    refine ⟨fun x ↦ hdP _, ?_⟩
    intro x y h
    obtain ⟨hne,hV⟩ := cross x y h
    by_contra hP
    exact hne (e.injective (both _ _ hP hV))
  let c (x : J) := ((e x).1,(e x).2.1)
  let M := (1 : Matrix (Bool × Fin A) (Bool × Fin A) (ZMod 41))
  have hD41 : FitRankLE (ZMod 41) D (2*A) := by
    refine ⟨M.submatrix c c, ⟨fun x ↦ Matrix.one_apply_eq _, ?_⟩,
      (M.rank_submatrix_le c c).trans (by simp [M])⟩
    intro x y h
    obtain ⟨hne,hV⟩ := cross x y h
    apply Matrix.one_apply_ne
    intro hc
    apply hne
    apply e.injective
    change V (e x) (e y) ≠ 0 at hV
    unfold c at hc
    generalize e x = X, e y = Y at hc hV ⊢
    rcases X with ⟨z,a,b⟩
    rcases Y with ⟨z',a',b'⟩
    change (z,a) = (z',a') at hc
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hc
    rw [fiber z a b b' hV]
  have halpha : alpha G 1 = B := by
    refine le_antisymm (by simpa using hB.bound 1) ?_
    let a : Fin A := ⟨0,ha⟩
    let f : Fin B → Fin 1 → J := fun b _ ↦ e.symm (false,a,b)
    have hf : Separates G f := by
      intro b b' h
      rcases h 0 with he | he
      · exact congrArg (fun t : Triple A B ↦ t.2.2) (e.symm.injective he)
      · apply fiber false a
        simpa only [f,e.apply_symm_apply] using he.2
    simpa using hf.le_alpha
  refine ⟨⟨D,G,hD41,hB,halpha,⟨P.submatrix e e,hD83,
    (P.rank_submatrix_le _ _).trans_lt (hrP.trans_lt (by omega))⟩,?_⟩⟩
  intro x y hne
  by_cases h : G.Adj x y
  · exact Or.inl (fun he ↦ he.elim hne fun hd ↦ hd.2 h)
  · exact Or.inr (fun he ↦ he.elim hne h)

end TwoPrimes

theorem sec7_complementaryPair_exists_proved :
    ∃ u v : ℕ, 5 ≤ u ∧ 0 < v ∧ Nonempty (ComplementaryPair u v) := by
  obtain ⟨A,B,P,V,hA,_,ha,hb,_,hs,hdP,hdV,hrP,hrV,hboth,_,hf⟩ :=
    TwoPrimes.with_sizes 83 41 (by decide) (by decide) (by decide)
  have h4 : 4 ≤ A := by
    rw [hA]
    exact TwoPrimes.double_lower (by decide) (by decide)
  exact ⟨2*A,B,by omega,hb,TwoPrimes.triple_pair ha P V hs hdP hdV hrP hrV hboth hf⟩

end
end ShannonAttain
