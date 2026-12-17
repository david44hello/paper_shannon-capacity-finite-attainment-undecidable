-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Proofs.Amplify

namespace ShannonAttain
public section

theorem prop6_amplify_from_exists
    (hp : ∃ u v : ℕ, 5 ≤ u ∧ 0 < v ∧ Nonempty (ComplementaryPair u v))
    {VA : Type} [Fintype VA] [DecidableEq VA] [Nonempty VA]
    (A : SimpleGraph VA) (Q : ℕ) (hQ : 1 ≤ Q) (h41 : FitRankLE (ZMod 41) A Q)
    (h83 : FitRankLE (ZMod 83) A Q) (C : ℕ) (hC : 2 ≤ C) :
    ∃ (k Q' : ℕ) (G : SimpleGraph (Fin k)) (M : Matrix (Fin k) (Fin k) (ZMod 41)),
      G.Connected ∧ IsFitting G M ∧ M.rank = Q' ∧ 5 ≤ Q' ∧
      (∀ n, 1 ≤ n → (1 - ((C : ℝ) ^ n)⁻¹) * (Q' : ℝ) ^ n ≤ (alpha G n : ℝ) ∧
        alpha G n ≤ Q' ^ n) ∧
      (∀ n, 1 ≤ n → (alpha G n = Q' ^ n ↔ alpha A n = Q ^ n)) := by
  obtain ⟨u,v,hu,hv,⟨P⟩⟩ := hp
  obtain ⟨k,q,G,M,hG,hM,hr,hsize,hb,he⟩ :=
    prop6_amplify_of_pair_proved P hv A Q hQ h41 h83 C hC
  exact ⟨k,q,G,M,hG,hM,hr,hu.trans ((Nat.le_mul_of_pos_left u hQ).trans hsize),hb,he⟩

theorem thm1_pointwise_from_exists
    (hp : ∃ u v : ℕ, 5 ≤ u ∧ 0 < v ∧ Nonempty (ComplementaryPair u v))
    (C : ℕ) (hC : 2 ≤ C) (Halts : Prop)
    {VA : Type} [Fintype VA] [DecidableEq VA] [Nonempty VA] (A : SimpleGraph VA) (Q : ℕ)
    (hQ : 1 ≤ Q) (h41 : FitRankLE (ZMod 41) A Q) (h83 : FitRankLE (ZMod 83) A Q)
    (hA : (∃ n, 1 ≤ n ∧ alpha A n = Q ^ n) ↔ Halts) :
    ∃ (k Q' : ℕ) (G : SimpleGraph (Fin k)) (M : Matrix (Fin k) (Fin k) (ZMod 41)),
      G.Connected ∧ 5 ≤ Q' ∧ IsFitting G M ∧ M.rank = Q' ∧ theta G = Q' ∧
      ((attainSet G).Nonempty ↔ Halts) ∧
      ∀ n, 1 ≤ n → 0 ≤ 1 - (alpha G n : ℝ) / (Q' : ℝ) ^ n ∧
        1 - (alpha G n : ℝ) / (Q' : ℝ) ^ n ≤ ((C : ℝ) ^ n)⁻¹ := by
  obtain ⟨u,v,hu,hv,⟨P⟩⟩ := hp
  exact thm1_pointwise_of_pair_proved P hu hv C hC Halts A Q hQ h41 h83 hA

end
end ShannonAttain
