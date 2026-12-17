-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Proofs.Construction
public import ShannonAttain.Proofs.Capacity
public import ShannonAttain.Proofs.Deficit
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ShannonAttain
public section

open Amplification

/-- Add the universal vertex, and relabel with a finite ordinal. -/
theorem connected_extension {V K : Type*} [Fintype V] [Nonempty V] [Field K]
    (G : SimpleGraph V) (q : ℕ) (h : FitRankLE K G q) :
    ∃ (k : ℕ) (H : SimpleGraph (Fin k)), H.Connected ∧ FitRankLE K H q ∧
      ∀ n, alpha H n = alpha G n := by
  classical
  let e := (Fintype.equivFin (Option V)).symm
  let H := (addUniversal G).comap e
  have hc : (addUniversal G).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨none, ?_⟩
    rintro (_ | v)
    · exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable (by trivial)
  have he (x y) : Confusable H x y ↔ Confusable (addUniversal G) (e x) (e y) := by
    simp [Confusable,H]
  refine ⟨_, H, (SimpleGraph.Iso.comap e _).connected_iff.mpr hc, ?_, ?_⟩
  · obtain ⟨M,hM,hm⟩ := sec6_addUniversal_fitRank_proved G q h
    exact ⟨M.submatrix e e,
      ⟨fun x ↦ hM.1 _, fun x y hxy ↦ hM.2 _ _ (fun ha ↦ hxy ((he x y).mpr ha))⟩,
      (M.rank_submatrix_le _ _).trans hm⟩
  · intro n
    rw [← sec6_addUniversal_alpha_proved G n]
    refine le_antisymm (alpha_of_letter_map e (fun x y ↦ (he x y).mpr) n)
      (alpha_of_letter_map e.symm ?_ n)
    intro x y hxy
    simpa only [e.apply_symm_apply] using (he _ _).mp hxy

theorem prop6_amplify_of_pair_proved {u v : ℕ} (P : ComplementaryPair u v) (hv : 0 < v)
    {VA : Type} [Fintype VA] [DecidableEq VA] [Nonempty VA] (A : SimpleGraph VA) (Q : ℕ)
    (hQ : 1 ≤ Q) (h41 : FitRankLE (ZMod 41) A Q) (h83 : FitRankLE (ZMod 83) A Q) (C : ℕ)
    (hC : 2 ≤ C) :
    ∃ (k Q' : ℕ) (G : SimpleGraph (Fin k)) (M : Matrix (Fin k) (Fin k) (ZMod 41)),
      G.Connected ∧ IsFitting G M ∧ M.rank = Q' ∧ Q * u ≤ Q' ∧
      (∀ n, 1 ≤ n → (1 - ((C : ℝ) ^ n)⁻¹) * (Q' : ℝ) ^ n ≤ (alpha G n : ℝ) ∧
        alpha G n ≤ Q' ^ n) ∧
      (∀ n, 1 ≤ n → (alpha G n = Q' ^ n ↔ alpha A n = Q ^ n)) := by
  classical
  obtain ⟨D,_,hd⟩ := P.fitD83
  have hu : 0 < u := Nat.zero_lt_of_lt hd
  let : NeZero u := ⟨hu.ne'⟩
  let b := (2*C)^2 * u
  let q := u * Q + b * v * Q
  have hsize : Q * u ≤ q := by rw [mul_comm Q u]; exact Nat.le_add_right _ _
  have hb : (2*C)^2 * (u*Q) ≤ q := by
    calc
      _ = b * Q := by unfold b; ring
      _ ≤ b * v * Q := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hv)
      _ ≤ q := Nat.le_add_left _ _
  obtain ⟨k,G,hG,⟨M,hM,hm⟩,he⟩ := connected_extension (base P A Q b) q
    (base_fit P A Q b h41)
  have hbounds (n : ℕ) (_ : 1 ≤ n) :
      (1 - ((C:ℝ)^n)⁻¹) * (q:ℝ)^n ≤ (alpha G n:ℝ) ∧ alpha G n ≤ q^n := by
    rw [he]
    exact ⟨lower_of_good _ _ _ _ _ hC hb (base_many P A Q b n),
      (base_fit P A Q b h41).bound n⟩
  have hr : M.rank = q := by
    have hh := sec1_theta_le_rank_proved G M hM
    rw [sec6_theta_eq_of_bounds_proved G q C hC hbounds] at hh
    exact le_antisymm hm (by exact_mod_cast hh)
  refine ⟨k,q,G,M,hG,hM,hr,hsize,hbounds,?_⟩
  intro n _
  rw [he]
  exact base_full_iff P A Q b hQ h41 h83 n

theorem thm1_pointwise_of_pair_proved {u v : ℕ} (P : ComplementaryPair u v) (hu : 5 ≤ u) (hv : 0 < v)
    (C : ℕ) (hC : 2 ≤ C) (Halts : Prop)
    {VA : Type} [Fintype VA] [DecidableEq VA] [Nonempty VA] (A : SimpleGraph VA) (Q : ℕ)
    (hQ : 1 ≤ Q) (h41 : FitRankLE (ZMod 41) A Q) (h83 : FitRankLE (ZMod 83) A Q)
    (hA : (∃ n, 1 ≤ n ∧ alpha A n = Q ^ n) ↔ Halts) :
    ∃ (k Q' : ℕ) (G : SimpleGraph (Fin k)) (M : Matrix (Fin k) (Fin k) (ZMod 41)),
      G.Connected ∧ 5 ≤ Q' ∧ IsFitting G M ∧ M.rank = Q' ∧ theta G = Q' ∧
      ((attainSet G).Nonempty ↔ Halts) ∧
      ∀ n, 1 ≤ n → 0 ≤ 1 - (alpha G n : ℝ) / (Q' : ℝ) ^ n ∧
        1 - (alpha G n : ℝ) / (Q' : ℝ) ^ n ≤ ((C : ℝ) ^ n)⁻¹ := by
  obtain ⟨k,q,G,M,hG,hM,hr,hsize,hb,he⟩ :=
    prop6_amplify_of_pair_proved P hv A Q hQ h41 h83 C hC
  have hq : 5 ≤ q := hu.trans ((Nat.le_mul_of_pos_left u hQ).trans hsize)
  have ht := sec6_theta_eq_of_bounds_proved G q C hC hb
  refine ⟨k,q,G,M,hG,hq,hM,hr,ht,?_,?_⟩
  · rw [← hA]
    change (∃ n, 1 ≤ n ∧ (alpha G n : ℝ) = theta G ^ n) ↔ _
    rw [ht]
    refine exists_congr fun n ↦ and_congr_right fun hn ↦ ?_
    exact_mod_cast he n hn
  · intro n hn
    obtain ⟨lo,up⟩ := hb n hn
    have hpos : 0 < q := by omega
    have hp : 0 < (q:ℝ)^n := by positivity
    have hu' : (alpha G n:ℝ) ≤ (q:ℝ)^n := by exact_mod_cast up
    exact ⟨sub_nonneg.mpr ((div_le_one hp).mpr hu'),
      sub_le_comm.mpr ((le_div_iff₀ hp).mpr lo)⟩

end
end ShannonAttain
