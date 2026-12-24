-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Defs.Core
public import ShannonAttain.Defs.GraphA
public import ShannonAttain.Proofs.Lemma3.Assemble
public import ShannonAttain.Proofs.Prop4.RanksAndForward
public import ShannonAttain.Proofs.Converse.MarkerProjections

@[expose] public section

namespace ShannonAttain

open Matrix GraphA Prop4 Converse Lemma3

private theorem confusable_iso_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {u v : V} : Confusable H (e u) (e v) ↔ Confusable G u v := by
  simp only [Confusable, e.injective.eq_iff, e.map_rel_iff]

private theorem alpha_le_of_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (n : ℕ) : alpha G n ≤ alpha H n := by
  classical
  unfold alpha
  refine Finset.sup_le fun S hS => ?_
  have hS_code : IsCode G n (S : Set (Fin n → V)) := (Finset.mem_filter.mp hS).2
  let f : (Fin n → V) → (Fin n → W) := fun w i => e (w i)
  have hf_inj : Function.Injective f := by
    intro w₁ w₂ h
    funext i
    exact e.injective (congrFun h i)
  let T : Finset (Fin n → W) := S.image f
  have hT_code : IsCode H n (T : Set (Fin n → W)) := by
    intro x hx y hy hxy
    simp only [T, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
    rcases hx with ⟨w₁, hw₁, rfl⟩
    rcases hy with ⟨w₂, hw₂, rfl⟩
    have hwne : w₁ ≠ w₂ := fun h => hxy (congrArg f h)
    obtain ⟨i, hi⟩ := hS_code w₁ hw₁ w₂ hw₂ hwne
    exact ⟨i, fun hc => hi ((confusable_iso_iff e).mp hc)⟩
  have hmem : T ∈ (Finset.univ : Finset (Finset (Fin n → W))).filter
      (fun U : Finset (Fin n → W) => IsCode H n (U : Set (Fin n → W))) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT_code⟩
  have hle : T.card ≤ _ := Finset.le_sup (f := Finset.card) hmem
  rwa [Finset.card_image_of_injective S hf_inj] at hle

private theorem alpha_eq_of_iso {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (n : ℕ) : alpha G n = alpha H n :=
  le_antisymm (alpha_le_of_iso e n) (alpha_le_of_iso e.symm n)

private theorem isFitting_one_k1 (p : ℕ) :
    IsFitting ({ nV := 1, edges := [] } : GraphData).toGraph
      (MatData.toMatrix p 1 [[1]]) := by
  constructor
  · intro i
    fin_cases i
    simp [MatData.toMatrix]
  · intro i j hnc
    exfalso
    apply hnc
    left
    exact Subsingleton.elim i j

private theorem rank_one_k1_le_five (p : ℕ) [Fact p.Prime] :
    (MatData.toMatrix p 1 [[1]]).rank ≤ 5 := by
  have hle : (MatData.toMatrix p 1 [[1]]).rank ≤ Fintype.card (Fin 1) :=
    Matrix.rank_le_width _
  simp only [Fintype.card_fin] at hle
  omega

private theorem alpha_k1_le_one (n : ℕ) :
    alpha ({ nV := 1, edges := [] } : GraphData).toGraph n ≤ 1 := by
  classical
  unfold alpha
  refine Finset.sup_le fun S _ => ?_
  have hle : S.card ≤ Fintype.card (Fin n → Fin ({ nV := 1, edges := [] } : GraphData).nV) :=
    Finset.card_le_univ S
  simpa using hle

private theorem qParam_pos (t : PermTestData) (R : ℕ) (hR : 0 < R) : 0 < QParam t R := by
  unfold QParam D0
  have h1 : 0 < Fintype.card (TagPair (tagPrime t)) :=
    Fintype.card_pos_iff.mpr ⟨(TagVal.blank, TagVal.blank)⟩
  have h2 : 0 < R ^ t.nGen := Nat.pow_pos hR
  have h3 : 0 < ∏ g : Fin t.nGen, Wg t g := Finset.prod_pos fun g _ => Wg_pos t g
  exact Nat.mul_pos h1 (Nat.mul_pos h2 h3)

/-- **Proposition 4** (Section 3) and **Sections 4–5 Converse** assembled unconditionally from
`lemma3_switch_proved`, `RanksAndForward`, and `sec45_converse_proved`. -/
theorem prop4_and_converse_proved :
    ∃ f : PermTestData → GraphData × ℕ × MatData × MatData, Computable f ∧
      ∀ t : PermTestData, t.Valid →
        let r := f t
        let gA := r.1
        let Q := r.2.1
        let M41 := r.2.2.1
        let M83 := r.2.2.2
        0 < gA.nV ∧ 1 ≤ Q ∧
        IsFitting gA.toGraph (M41.toMatrix 41 gA.nV) ∧ (M41.toMatrix 41 gA.nV).rank ≤ Q ∧
        IsFitting gA.toGraph (M83.toMatrix 83 gA.nV) ∧ (M83.toMatrix 83 gA.nV).rank ≤ Q ∧
        (∀ n, t.HasPerfectAction n → alpha gA.toGraph n = Q ^ n) ∧
        ((∃ n, 1 ≤ n ∧ alpha gA.toGraph n = Q ^ n) → t.HasUnitaryModel) := by
  obtain ⟨swFn, hswComp, hswValid⟩ := Lemma3.lemma3_switch_proved
  refine ⟨permTestToGraphData swFn, computable_permTestToGraphData swFn hswComp, ?_⟩
  intro t ht
  dsimp only
  set sw := swFn (max 1 (Fintype.card (PortZ t)))
  have hsw : sw.Valid (max 1 (Fintype.card (PortZ t))) :=
    hswValid _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  by_cases hne : Nonempty (LogicalLetter t)
  · obtain ⟨⟨e⟩, hQ, hM41, hr41, hM83, hr83⟩ :=
      permTestToGraphData_spec swFn hswValid t hne
    have hR : 0 < sw.R := hsw.1
    have hFL_ne : Nonempty (FullLetter t sw.R) := by
      obtain ⟨L⟩ := hne
      exact ⟨⟨L, fun g => ⟨0, Wg_pos t g⟩, fun g => ⟨0, Wg_pos t g⟩,
        fun _ => ⟨0, hR⟩, fun _ => ⟨0, hR⟩⟩⟩
    have hnV : 0 < (permTestToGraphData swFn t).1.nV := by
      obtain ⟨x⟩ := hFL_ne
      exact Nat.zero_lt_of_lt (e.symm x).isLt
    have hQpos : 1 ≤ (permTestToGraphData swFn t).2.1 := by
      rw [hQ]
      exact qParam_pos t sw.R hR
    refine ⟨hnV, hQpos, hM41, hr41, hM83, hr83, ?_, ?_⟩
    · intro n hact
      rw [alpha_eq_of_iso e n, hQ]
      exact (prop4_forward_code t ht sw hsw (eZComp t) n hact).2
    · rintro ⟨n, hn, halpha⟩
      rw [alpha_eq_of_iso e n, hQ] at halpha
      exact sec45_converse_proved t ht sw hsw (eZComp t) n hn halpha
  · have hemp : IsEmpty (LogicalLetter t) := not_nonempty_iff.mp hne
    have hempty := permTestToGraphData_empty_spec swFn t hemp
    rw [hempty]
    dsimp only
    have : Fact (Nat.Prime 41) := ⟨by decide⟩
    have : Fact (Nat.Prime 83) := ⟨by decide⟩
    refine ⟨by omega, by omega, isFitting_one_k1 41, rank_one_k1_le_five 41,
      isFitting_one_k1 83, rank_one_k1_le_five 83, ?_, ?_⟩
    · intro n hact
      exfalso
      exact hne (prop4_forward_code t ht sw hsw (eZComp t) n hact).1
    · rintro ⟨n, hn, halpha⟩
      exfalso
      have h1 : alpha ({ nV := 1, edges := [] } : GraphData).toGraph n ≤ 1 :=
        alpha_k1_le_one n
      have h5 : 5 ≤ 5 ^ n := by
        calc 5 = 5 ^ 1 := (pow_one 5).symm
          _ ≤ 5 ^ n := Nat.pow_le_pow_right (by omega) hn
      omega

end ShannonAttain
