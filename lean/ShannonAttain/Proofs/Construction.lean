-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Proofs.Patterns
public import ShannonAttain.Proofs.Projection
public import ShannonAttain.Proofs.Fitting
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

namespace ShannonAttain.Amplification
@[expose] public section

variable {V : Type*} {u v : ℕ}
variable (P : ComplementaryPair u v) (A : SimpleGraph V) (Q b : ℕ)

/-- Left summand of the amplification. -/
def left := joinGraph (copies u A) (copies Q P.D)

/-- The disjoint union of the right summands. -/
def right := copies b (joinGraph (copies v A) (copies Q P.B))

/-- Graph before adjoining the universal vertex. -/
def base := sumGraph (left P A Q) (right P A Q b)

variable [Fintype V]

theorem left_fit (h : FitRankLE (ZMod 41) A Q) :
    FitRankLE (ZMod 41) (left P A Q) (u * Q) := by
  have hD : FitRankLE (ZMod 41) (copies Q P.D) (u*Q) := by
    rw [mul_comm u Q]
    exact P.fitD41.on_copies Q
  simpa [left] using sec6_join_fitRank_proved _ _ _ _ (h.on_copies u) hD

theorem right_fit (h : FitRankLE (ZMod 41) A Q) :
    FitRankLE (ZMod 41) (right P A Q b) (b * v * Q) := by
  have hB : FitRankLE (ZMod 41) (copies Q P.B) (v*Q) := by
    rw [mul_comm v Q]
    exact P.fitB41.on_copies _
  simpa [right, mul_assoc] using
    (sec6_join_fitRank_proved _ _ _ _ (h.on_copies v) hB).on_copies b

theorem base_fit (h : FitRankLE (ZMod 41) A Q) :
    FitRankLE (ZMod 41) (base P A Q b) (u * Q + b * v * Q) :=
  sec6_sum_fitRank_proved _ _ _ _ (left_fit P A Q h) (right_fit P A Q b h)

theorem copies_conf {W : Type*} {Y : SimpleGraph W} {j : ℕ}
    {x y : Fin j × W} (h : Confusable (copies j Y) x y) :
    x.1 = y.1 ∧ Confusable Y x.2 y.2 := by
  rcases h with he | he
  · exact ⟨congrArg Prod.fst he, Or.inl (congrArg Prod.snd he)⟩
  · exact ⟨he.1, Or.inr he.2⟩

theorem side_conf {W Z : Type*} {X : SimpleGraph W} {Y : SimpleGraph Z} {j : ℕ}
    {x y : Fin j × Z}
    (h : Confusable (joinGraph X (copies j Y)) (.inr x) (.inr y)) :
    x.1 = y.1 ∧ Confusable Y x.2 y.2 := by
  rcases h with he | he
  · exact ⟨congrArg Prod.fst (Sum.inr.inj he), Or.inl (congrArg Prod.snd (Sum.inr.inj he))⟩
  · exact ⟨he.1, Or.inr he.2⟩

/-- The complementary diagonal code on each matched pair, together with
the independent code for every unpaired right position. -/
theorem base_many (n : ℕ) :
    (∑ j ∈ Finset.range (n+1) with j ≤ n-j,
      n.choose j * (u * Q) ^ j * (b*v*Q) ^ (n-j)) ≤ alpha (base P A Q b) n := by
  classical
  obtain ⟨S,hS,he⟩ := alpha_witness P.B 1
  let eqv : Fin v ≃ ↥S := Fintype.equivOfCardEq (by simp [he,P.alphaB])
  let w (x : Fin u) (y : Fin v) := finProdFinEquiv (x,y)
  let f (x : Fin Q × Fin u) (y : (Fin b × Fin Q) × Fin v) :
      ((Fin u × V) ⊕ (Fin Q × Fin (u*v))) × (Fin b × ((Fin v × V) ⊕ (Fin Q × Fin (u*v)))) :=
    (.inr (x.1, w x.2 y.2), (y.1.1, .inr (y.1.2, w x.2 y.2)))
  let g (y : (Fin b × Fin Q) × Fin v) : Fin b × ((Fin v × V) ⊕ (Fin Q × Fin (u*v))) :=
    (y.1.1, .inr (y.1.2, (eqv y.2).val 0))
  have bound := pattern_sum (X := left P A Q) (Y := right P A Q b) f g (by
    intro x y x' y' hx hy
    obtain ⟨hx1,hD⟩ := side_conf hx
    obtain ⟨hy11,hy'⟩ := copies_conf hy
    obtain ⟨hy12,hB⟩ := side_conf hy'
    have hy1 : y.1 = y'.1 := Prod.ext hy11 hy12
    have hw : w x.2 y.2 = w x'.2 y'.2 := by
      by_contra hne
      exact (P.diag _ _ hne).elim (fun he ↦ he hD) (fun he ↦ he hB)
    have heq := finProdFinEquiv.injective hw
    exact ⟨Prod.ext hx1 (Prod.mk.inj heq).1, Prod.ext hy1 (Prod.mk.inj heq).2⟩) (by
    intro y y' hy
    obtain ⟨hy11,hy'⟩ := copies_conf hy
    obtain ⟨hy12,hB⟩ := side_conf hy'
    have hy1 : y.1 = y'.1 := Prod.ext hy11 hy12
    refine Prod.ext hy1 (eqv.injective (Separates.of_code hS _ _ ?_))
    intro i
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact hB) n
  simpa only [base,Fintype.card_prod, Fintype.card_fin, mul_comm Q u, mul_right_comm b Q v] using bound

/-- A full code of the input graph can be sent with an independent copy
choice in either summand at every site. -/
theorem base_lower (n : ℕ) :
    (u + b*v) ^ n * alpha A n ≤ alpha (base P A Q b) n := by
  classical
  obtain ⟨S,hS,he⟩ := alpha_witness A n
  let enc (j : Fin u ⊕ (Fin b × Fin v)) (a : V) :
      ((Fin u × V) ⊕ (Fin Q × Fin (u*v))) ⊕ (Fin b × ((Fin v × V) ⊕ (Fin Q × Fin (u*v)))) :=
    Sum.elim (fun i ↦ .inl (.inl (i,a))) (fun i ↦ .inr (i.1,.inl (i.2,a))) j
  have hd (j k : Fin u ⊕ (Fin b × Fin v)) (x y : V)
      (hh : Confusable (base P A Q b) (enc j x) (enc k y)) : j = k ∧ Confusable A x y := by
    rcases j with (i|⟨i,l⟩) <;> rcases k with (j|⟨j,m⟩) <;>
      simp [Confusable,base,left,right,enc,sumGraph,joinGraph,copies, ← and_or_left,
        and_assoc] at hh ⊢ <;> exact hh
  let g := fun x : (Fin n → Fin u ⊕ (Fin b × Fin v)) × ↥S ↦ fun i ↦ enc (x.1 i) (x.2.val i)
  have hg : Separates (base P A Q b) g := by
    intro x y he
    exact Prod.ext (funext fun i ↦ (hd _ _ _ _ (he i)).1)
      (Separates.of_code hS _ _ (fun i ↦ (hd _ _ _ _ (he i)).2))
  simpa [he] using hg.le_alpha

theorem base_full_iff (hQ : 1 ≤ Q) (h41 : FitRankLE (ZMod 41) A Q)
    (h83 : FitRankLE (ZMod 83) A Q) (n : ℕ) :
    alpha (base P A Q b) n = (u * Q + b * v * Q) ^ n ↔ alpha A n = Q ^ n := by
  classical
  constructor
  · intro he
    obtain ⟨M,hM,hm⟩ := left_fit P A Q h41
    obtain ⟨N,hN,hn⟩ := right_fit P A Q b h41
    obtain ⟨S,hS,heS⟩ := alpha_witness (base P A Q b) n
    obtain ⟨s, g, hg, hs⟩ := (Separates.of_code hS).full_left hM hN hm hn
      (by simpa [heS] using he)
    obtain ⟨D,hD,hd⟩ := P.fitD83
    have hu : 0 < u := Nat.zero_lt_of_lt hd
    obtain ⟨R,hR,hr⟩ := h83.on_copies u
    obtain ⟨T,hT,ht⟩ := (FitRankLE.on_copies (K := ZMod 83)
      (X := P.D) (r := D.rank) ⟨D,hD,le_rfl⟩ Q)
    have hlt : T.rank < u * Q := ht.trans_lt
      (by rw [mul_comm u Q]; exact Nat.mul_lt_mul_of_pos_left hd hQ)
    have heq : Fintype.card (↥s) = (u*Q) ^ Fintype.card (Fin n) := by
      refine le_antisymm ((hg.rank_le hM).trans (Nat.pow_le_pow_left hm _)) ?_
      simpa using hs
    choose k hk using hg.proper_join hR hT hr hlt heq
    have hk' : Separates (copies u A) k := by
      intro x y h
      apply hg
      intro j
      rw [hk x j, hk y j]
      simpa [left,Confusable,joinGraph] using h j
    have hh := hk'.le_alpha.trans (copies_upper A n)
    rw [heq, Fintype.card_fin, mul_pow] at hh
    exact le_antisymm (h41.bound _) (Nat.le_of_mul_le_mul_left hh (pow_pos hu n))
  · intro h
    refine le_antisymm ((base_fit P A Q b h41).bound n) ?_
    have hl := base_lower P A Q b n
    rwa [h, ← mul_pow, add_mul] at hl

end
end ShannonAttain.Amplification
