-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Proofs.Converse.Balance
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod

/-!
# Section 5 Converse: Marker Projections, Unitary Block Matrices, and `sec45_converse_proved`

Proves Section 5 of the paper on top of `ShannonAttain.Proofs.Converse.Balance`:
1. Two-basis nonorthogonal-pair projection equality (`projOf_eq_of_nonorth` and the restricted
   version `projOf_comp_eq_of_nonorth` on `ran E`).
2. Value independence of marker projections `P_B^a(w, i, x) = P_B(w, i, x)` and
   `P_C^a(w, i, y) = P_C(w, i, y)` via Rule 1 and Cayley-graph connectivity mod `tagPrime t`.
3. Displacement reversal `eq. (2)`: `P_B(w, y, x) = P_C(wordInv w, x, y)` via Rule 3 through
   `(D, L)` and `(D, D)` double-marker bases.
4. Multiplication `eq. (3)` on `ran E`: `P_B(u, i, x) ∘ E = P_C(v, i, y) ∘ E` via Rule 2,
   yielding `P_B = P_C` on `W_{2h}` and `M_u M_{u⁻¹ v} = M_v` for `u, v ∈ W_h`.
5. Complexification of the orthogonal block matrices `M_w` into a finite-dimensional complex
   unitary model `t.HasUnitaryModel`, proving `sec45_converse_proved`.
-/

namespace ShannonAttain.Converse
@[expose] public section

open Finset Matrix ShannonAttain ShannonAttain.GraphA
open scoped RealInnerProductSpace

/-! ## Part 1: Orthogonal projections `projOf` and Two-Basis Lemmas (`paper.tex:212, 233`) -/

section ProjOf

variable {ℓ : ℕ}
local notation "ℋ" => EuclideanSpace ℝ (Fin ℓ)

/-- Orthogonal projection onto the span of `{b a | p a}` for an orthonormal basis `b` of `ℋ`. -/
noncomputable def projOf {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ ℋ)
    (p : ι → Prop) : ℋ →ₗ[ℝ] ℋ := by
  classical
  exact ∑ a : ι, if p a then LinearMap.smulRight (innerSL ℝ (b a)).toLinearMap (b a) else 0

theorem projOf_apply {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ ℋ)
    (p : ι → Prop) [DecidablePred p] (v : ℋ) :
    projOf b p v = ∑ a : ι, if p a then inner ℝ (b a) (v) • b a else 0 := by
  classical
  simp only [projOf, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : p a <;> simp [ha]

theorem projOf_apply_basis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ ℋ)
    (p : ι → Prop) [DecidablePred p] (a : ι) :
    projOf b p (b a) = if p a then b a else 0 := by
  classical
  rw [projOf_apply]
  rw [Finset.sum_eq_single a]
  · simp [b.orthonormal.1 a]
  · intro c _ hca
    have h0 : inner ℝ (b c) (b a) = 0 := b.orthonormal.2 hca
    by_cases hc : p c <;> simp [hc, h0]
  · intro h; exact absurd (mem_univ a) h

theorem projOf_congr {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ ℋ)
    {p q : ι → Prop} (h : ∀ a, p a ↔ q a) : projOf b p = projOf b q := by
  classical
  apply b.toBasis.ext
  intro a
  simp only [OrthonormalBasis.coe_toBasis, projOf_apply_basis, h a]

theorem projOf_comp_projOf {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ ℋ)
    (p q : ι → Prop) :
    projOf b p ∘ₗ projOf b q = projOf b (fun a => p a ∧ q a) := by
  classical
  apply b.toBasis.ext
  intro a
  simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, projOf_apply_basis]
  by_cases hq : q a
  · simp [hq, projOf_apply_basis]
  · simp [hq]

theorem projOf_true {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ ℋ) :
    projOf b (fun _ => True) = LinearMap.id := by
  classical
  apply b.toBasis.ext
  intro a
  simp [projOf_apply_basis]

theorem projOf_false {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ ℋ) :
    projOf b (fun _ => False) = 0 := by
  classical
  apply b.toBasis.ext
  intro a
  simp [projOf_apply_basis]

theorem projOf_sum_partition {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis ι ℝ ℋ) (f : ι → κ) :
    ∑ k : κ, projOf b (fun a => f a = k) = LinearMap.id := by
  classical
  apply b.toBasis.ext
  intro a
  simp only [OrthonormalBasis.coe_toBasis, LinearMap.sum_apply, LinearMap.id_apply,
    projOf_apply_basis]
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (mem_univ _) h

theorem projOf_inner_left {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ ℋ)
    (p : ι → Prop) (u v : ℋ) :
    inner ℝ (projOf b p u) (v) = inner ℝ (u) (projOf b p v) := by
  classical
  rw [projOf_apply, projOf_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : p a
  · simp only [ha, ↓reduceIte, real_inner_smul_left, real_inner_smul_right, real_inner_comm (b a) u]
    ring
  · simp [ha]

/-- **Restricted two-basis nonorthogonal-pair lemma:** if `E` is diagonal in both
orthonormal bases `u` (predicate `r₁`) and `v` (predicate `r₂`), and predicates `p, q` agree on
every nonorthogonal pair `(u a, v b)` with `r₁ a` and `r₂ b`, then
`projOf u p ∘ₗ E = projOf v q ∘ₗ E`. -/
theorem projOf_comp_eq_of_nonorth {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (u : OrthonormalBasis ι₁ ℝ ℋ) (v : OrthonormalBasis ι₂ ℝ ℋ)
    (E : ℋ →ₗ[ℝ] ℋ) (r₁ : ι₁ → Prop) (r₂ : ι₂ → Prop)
    (hEu : E = projOf u r₁) (hEv : E = projOf v r₂)
    (p : ι₁ → Prop) (q : ι₂ → Prop)
    (hagree : ∀ a b, r₁ a → r₂ b → inner ℝ (u a) (v b) ≠ 0 → (p a ↔ q b)) :
    projOf u p ∘ₗ E = projOf v q ∘ₗ E := by
  classical
  apply u.toBasis.ext
  intro a
  simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply]
  by_cases hr₁ : r₁ a
  · have hEa : E (u a) = u a := by simp [hEu, projOf_apply_basis, hr₁]
    rw [hEa, projOf_apply_basis]
    have hexp : u a = ∑ b : ι₂, inner ℝ (v b) (u a) • v b := (v.sum_repr' (u a)).symm
    conv_rhs => rw [hexp, map_sum]
    have hterm : ∀ b : ι₂, projOf v q (inner ℝ (v b) (u a) • v b) =
        if p a then inner ℝ (v b) (u a) • v b else 0 := by
      intro b
      rw [map_smul, projOf_apply_basis]
      by_cases hinner : inner ℝ (v b) (u a) = 0
      · simp [hinner]
      · have hr₂ : r₂ b := by
          by_contra hnr₂
          have hEvb : E (v b) = 0 := by simp [hEv, projOf_apply_basis, hnr₂]
          have h0 : inner ℝ (v b) (u a) = 0 := by
            calc inner ℝ (v b) (u a) = inner ℝ (v b) (E (u a)) := by rw [hEa]
              _ = inner ℝ (E (v b)) (u a) := by rw [hEu, ← projOf_inner_left, ← hEu]
              _ = inner ℝ ((0 : ℋ)) (u a) := by rw [hEvb]
              _ = 0 := inner_zero_left _
          exact hinner h0
        have hinner' : inner ℝ (u a) (v b) ≠ 0 := by rwa [real_inner_comm]
        have hiff := hagree a b hr₁ hr₂ hinner'
        by_cases hpa : p a
        · simp [hpa, hiff.mp hpa]
        · simp [hpa, mt hiff.mpr hpa]
    simp_rw [hterm]
    by_cases hpa : p a
    · simp only [hpa, ↓reduceIte, ← hexp]
    · simp [hpa]
  · have hEa : E (u a) = 0 := by simp [hEu, projOf_apply_basis, hr₁]
    simp [hEa]

/-- **Unrestricted two-basis nonorthogonal-pair lemma:** if predicates `p, q`
agree on every nonorthogonal pair across orthonormal bases `u, v`, then `projOf u p = projOf v q`. -/
theorem projOf_eq_of_nonorth {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (u : OrthonormalBasis ι₁ ℝ ℋ) (v : OrthonormalBasis ι₂ ℝ ℋ)
    (p : ι₁ → Prop) (q : ι₂ → Prop)
    (hagree : ∀ a b, inner ℝ (u a) (v b) ≠ 0 → (p a ↔ q b)) :
    projOf u p = projOf v q := by
  have h := projOf_comp_eq_of_nonorth u v LinearMap.id (fun _ => True) (fun _ => True)
    (projOf_true u).symm (projOf_true v).symm p q (fun a b _ _ hne => hagree a b hne)
  simpa using h

end ProjOf

/-! ## Part 2: Modular connectivity helper mod a prime `q` -/

theorem const_of_add_step_eq {q : ℕ} [Fact q.Prime] {α : Type*} (F : Fin q → α)
    (δ : ℕ) (hδ_pos : 0 < δ) (hδ_lt : δ < q)
    (hstep : ∀ a : Fin q, F a = F ⟨(a.val + δ) % q, Nat.mod_lt _ (Fact.out : q.Prime).pos⟩) :
    ∀ a₁ a₂ : Fin q, F a₁ = F a₂ := by
  have hiter : ∀ (k : ℕ) (a : Fin q),
      F a = F ⟨(a.val + k * δ) % q, Nat.mod_lt _ (Fact.out : q.Prime).pos⟩ := by
    intro k
    induction k with
    | zero =>
      intro a
      have : (a.val + 0 * δ) % q = a.val := by simp [Nat.mod_eq_of_lt a.isLt]
      exact congrArg F (Fin.ext this.symm)
    | succ k ih =>
      intro a
      rw [ih a, hstep]
      apply congrArg F
      apply Fin.ext
      change ((a.val + k * δ) % q + δ) % q = (a.val + (k + 1) * δ) % q
      rw [Nat.mod_add_mod, add_mul, one_mul, ← add_assoc]
  intro a₁ a₂
  have hδ_ne : (δ : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    exact absurd (Nat.le_of_dvd hδ_pos hdvd) (not_le_of_gt hδ_lt)
  let diff : ZMod q := (a₂.val : ZMod q) - (a₁.val : ZMod q)
  let c : ZMod q := diff * (δ : ZMod q)⁻¹
  have hc_mul : (a₁.val : ZMod q) + (c.val : ZMod q) * (δ : ZMod q) = (a₂.val : ZMod q) := by
    rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hδ_ne, mul_one]
    simp [diff]
  have hval : (a₁.val + c.val * δ) % q = a₂.val := by
    have hcast : ((a₁.val + c.val * δ : ℕ) : ZMod q) = ((a₂.val : ℕ) : ZMod q) := by
      push_cast; exact hc_mul
    have hmod := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt a₂.isLt] at hmod
    exact hmod
  rw [hiter c.val a₁]
  exact congrArg F (Fin.ext hval)

/-! ## Part 3: Section 5 Marker Projections -/

section MarkerProjections

@[simp] theorem singleTagB_fst {t : PermTestData} {n : ℕ} (a : Fin (tagPrime t)) (x j : Fin n) :
    (singleTagB a x j).1 = if j = x then .elem a else .blank := by
  unfold singleTagB; split_ifs <;> rfl

@[simp] theorem singleTagB_snd {t : PermTestData} {n : ℕ} (a : Fin (tagPrime t)) (x j : Fin n) :
    (singleTagB a x j).2 = .blank := by
  unfold singleTagB; split_ifs <;> rfl

@[simp] theorem singleTagC_fst {t : PermTestData} {n : ℕ} (a : Fin (tagPrime t)) (y j : Fin n) :
    (singleTagC a y j).1 = .blank := by
  unfold singleTagC; split_ifs <;> rfl

@[simp] theorem singleTagC_snd {t : PermTestData} {n : ℕ} (a : Fin (tagPrime t)) (y j : Fin n) :
    (singleTagC a y j).2 = if j = y then .elem a else .blank := by
  unfold singleTagC; split_ifs <;> rfl

@[simp] theorem doubleTag_fst {t : PermTestData} {n : ℕ} (b c : TagVal (tagPrime t)) (x y j : Fin n) :
    (doubleTag b c x y j).1 = if j = x then b else .blank := rfl

@[simp] theorem doubleTag_snd {t : PermTestData} {n : ℕ} (b c : TagVal (tagPrime t)) (x y j : Fin n) :
    (doubleTag b c x y j).2 = if j = y then c else .blank := rfl

variable {t : PermTestData} {sw : SwitchData}
variable (hsw : sw.Valid (max 1 (Fintype.card (PortZ t))))
variable {eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))} {n : ℕ}
variable (𝒞 : Finset (Fin n → FullLetter t sw.R))
variable (h𝒞 : IsCode (graphA t sw eZ) n 𝒞)
variable (hcard : 𝒞.card = (QParam t sw.R) ^ n)
variable (G : RealGramData t sw eZ n)

local notation "ℋ" => EuclideanSpace ℝ (Fin (hilbDim t sw.R n))
local notation "aSet0" => defaultOutASetting t n

/-- Nonorthogonal words in distinct fibers at the same setting `aSet0` must trigger a real detection
at some site `j : Fin n`. -/
theorem detection_of_nonorth (𝒞 : Finset (Fin n → FullLetter t sw.R))
    (h𝒞 : IsCode (graphA t sw eZ) n 𝒞) (G : RealGramData t sw eZ n)
    {τ₁ τ₂ : Fin n → TagPair (tagPrime t)} (hneτ : τ₁ ≠ τ₂)
    {X Y : Fin n → FullLetter t sw.R}
    (hX : X ∈ codeFiber 𝒞 τ₁ aSet0) (hY : Y ∈ codeFiber 𝒞 τ₂ aSet0)
    (hinner : inner ℝ (G.vec X) (G.vec Y) ≠ 0) :
    ∃ j : Fin n,
      hasDetection t (fun w => ((X j).L.atWord w).2.1) (fun w => ((X j).L.atWord w).2.2)
                     (fun w => ((Y j).L.atWord w).2.1) (fun w => ((Y j).L.atWord w).2.2) = true := by
  have hX_mem : X ∈ 𝒞 := (Finset.mem_filter.mp hX).1
  have hY_mem : Y ∈ 𝒞 := (Finset.mem_filter.mp hY).1
  have hX_τ := (Finset.mem_filter.mp hX).2.1
  have hY_τ := (Finset.mem_filter.mp hY).2.1
  have hX_a := (Finset.mem_filter.mp hX).2.2
  have hY_a := (Finset.mem_filter.mp hY).2.2
  have hXY : X ≠ Y := by
    intro h; subst h; exact hneτ (hX_τ.symm.trans hY_τ)
  obtain ⟨j, hj⟩ := h𝒞 X hX_mem Y hY_mem hXY
  refine ⟨j, ?_⟩
  by_contra hfalse
  have hdet : hasDetection t (fun w => ((X j).L.atWord w).2.1) (fun w => ((X j).L.atWord w).2.2)
      (fun w => ((Y j).L.atWord w).2.1) (fun w => ((Y j).L.atWord w).2.2) = false := by
    cases hd : hasDetection t (fun w => ((X j).L.atWord w).2.1) (fun w => ((X j).L.atWord w).2.2)
        (fun w => ((Y j).L.atWord w).2.1) (fun w => ((Y j).L.atWord w).2.2) <;> simp_all
  apply hj
  by_cases heq : X j = Y j
  · exact Or.inl heq
  · refine Or.inr ⟨heq, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ?_))))⟩
    exact ⟨G.portsPass_of_inner_ne_zero X Y hinner j,
      (congrFun hX_a j).trans (congrFun hY_a j).symm, hdet⟩

/-- Marker projection `P_B^a(w, i, x)` in the singleton `B`-basis of value `a` at `x`. -/
noncomputable def PBVal (a : Fin (tagPrime t)) (w : Word) (i x : Fin n) : ℋ →ₗ[ℝ] ℋ :=
  projOf (codeFiberONB hsw 𝒞 h𝒞 hcard G (allowed_singleTagB a x) aSet0)
    (fun X => ((X.1 i).L.atWord w).2.1 = .elem a)

/-- Marker projection `P_C^a(w, i, y)` in the singleton `C`-basis of value `a` at `y`. -/
noncomputable def PCVal (a : Fin (tagPrime t)) (w : Word) (i y : Fin n) : ℋ →ₗ[ℝ] ℋ :=
  projOf (codeFiberONB hsw 𝒞 h𝒞 hcard G (allowed_singleTagC a y) aSet0)
    (fun X => ((X.1 i).L.atWord w).2.2 = .elem a)

theorem PBVal_nil (a : Fin (tagPrime t)) (i x : Fin n) :
    PBVal hsw 𝒞 h𝒞 hcard G a [] i x = if i = x then LinearMap.id else 0 := by
  unfold PBVal
  have hpred : ∀ X : ↥(codeFiber 𝒞 (singleTagB a x) aSet0),
      (((X.1 i).L.atWord []).2.1 = .elem a) ↔ (i = x) := by
    intro X
    have hτ := congrFun (Finset.mem_filter.mp X.2).2.1 i
    have hat : ((X.1 i).L.atWord []).2 = (X.1 i).L.centralTag := by
      simp [LogicalLetter.atWord, LogicalLetter.centralTag, nil_mem_wordBallList]
    rw [hat, hτ]
    simp only [singleTagB]
    by_cases hix : i = x <;> simp [hix]
  by_cases hix : i = x
  · subst hix
    simp only [↓reduceIte]
    exact (projOf_congr _ fun X => (hpred X).trans (iff_true_intro rfl)).trans (projOf_true _)
  · simp only [hix, ↓reduceIte]
    exact (projOf_congr _ fun X => (hpred X).trans (iff_false_intro hix)).trans (projOf_false _)

theorem PCVal_nil (a : Fin (tagPrime t)) (i y : Fin n) :
    PCVal hsw 𝒞 h𝒞 hcard G a [] i y = if i = y then LinearMap.id else 0 := by
  unfold PCVal
  have hpred : ∀ X : ↥(codeFiber 𝒞 (singleTagC a y) aSet0),
      (((X.1 i).L.atWord []).2.2 = .elem a) ↔ (i = y) := by
    intro X
    have hτ := congrFun (Finset.mem_filter.mp X.2).2.1 i
    have hat : ((X.1 i).L.atWord []).2 = (X.1 i).L.centralTag := by
      simp [LogicalLetter.atWord, LogicalLetter.centralTag, nil_mem_wordBallList]
    rw [hat, hτ]
    simp only [singleTagC]
    by_cases hiy : i = y <;> simp [hiy]
  by_cases hiy : i = y
  · subst hiy
    simp only [↓reduceIte]
    exact (projOf_congr _ fun X => (hpred X).trans (iff_true_intro rfl)).trans (projOf_true _)
  · simp only [hiy, ↓reduceIte]
    exact (projOf_congr _ fun X => (hpred X).trans (iff_false_intro hiy)).trans (projOf_false _)

/-- For a balanced word in `codeFiber 𝒞 (singleTagB a x) aSet0` with matched permutation `σ`,
seeing `B = a` at `w ∈ W_{2h}` from `i` happens iff `i = actWord σ x (wordInv w)`. -/
theorem singleTagB_atWord_iff {a : Fin (tagPrime t)} {x : Fin n}
    {X : Fin n → FullLetter t sw.R}
    (hX : X ∈ codeFiber 𝒞 (singleTagB a x) aSet0)
    {σ : Fin t.nGen → Equiv.Perm (Fin n)}
    (hm : ∀ g i, (X i).L.outRecord g = (X (σ g i)).L.incRecord g)
    {w : Word} (hw : w ∈ wordBallList t.nGen (2 * testRadius t)) (i : Fin n) :
    ((X i).L.atWord w).2.1 = .elem a ↔ i = actWord σ x (wordInv w) := by
  have h26 : 2 * testRadius t ≤ 6 * testRadius t := by omega
  have hτ := congrFun (Finset.mem_filter.mp hX).2.1
  rw [matched_atWord_tag_eq hm (wordBallList_mono h26 hw) i, hτ]
  simp only [singleTagB_fst]
  by_cases h : actWord σ i w = x
  · have h' : i = actWord σ x (wordInv w) := ((actWord_eq_iff_wordInv σ i x w).mp h).symm
    simp only [h, ↓reduceIte]
    simp [h']
  · have h' : i ≠ actWord σ x (wordInv w) := fun he => h ((actWord_eq_iff_wordInv σ i x w).mpr he.symm)
    simp only [h, ↓reduceIte, h', iff_false]
    simp

theorem singleTagC_atWord_iff {a : Fin (tagPrime t)} {y : Fin n}
    {X : Fin n → FullLetter t sw.R}
    (hX : X ∈ codeFiber 𝒞 (singleTagC a y) aSet0)
    {σ : Fin t.nGen → Equiv.Perm (Fin n)}
    (hm : ∀ g i, (X i).L.outRecord g = (X (σ g i)).L.incRecord g)
    {w : Word} (hw : w ∈ wordBallList t.nGen (2 * testRadius t)) (i : Fin n) :
    ((X i).L.atWord w).2.2 = .elem a ↔ i = actWord σ y (wordInv w) := by
  have h26 : 2 * testRadius t ≤ 6 * testRadius t := by omega
  have hτ := congrFun (Finset.mem_filter.mp hX).2.1
  rw [matched_atWord_tag_eq hm (wordBallList_mono h26 hw) i, hτ]
  simp only [singleTagC_snd]
  by_cases h : actWord σ i w = y
  · have h' : i = actWord σ y (wordInv w) := ((actWord_eq_iff_wordInv σ i y w).mp h).symm
    simp only [h, ↓reduceIte]
    simp [h']
  · have h' : i ≠ actWord σ y (wordInv w) := fun he => h ((actWord_eq_iff_wordInv σ i y w).mpr he.symm)
    simp only [h, ↓reduceIte, h', iff_false]
    simp

/-- Column resolution of identity: `∑_i P_B^a(w, i, x) = Id` for `w ∈ W_{2h}`. -/
theorem PBVal_sum_eq_id (a : Fin (tagPrime t)) {w : Word}
    (hw : w ∈ wordBallList t.nGen (2 * testRadius t)) (x : Fin n) :
    ∑ i : Fin n, PBVal hsw 𝒞 h𝒞 hcard G a w i x = LinearMap.id := by
  have hbal := full_code_record_balanced hsw 𝒞 h𝒞 hcard
  let loc : ↥(codeFiber 𝒞 (singleTagB a x) aSet0) → Fin n := fun X =>
    let σ := Classical.choose (exists_matched_perm (hbal X.1 (Finset.mem_filter.mp X.2).1))
    actWord σ x (wordInv w)
  have hcongr : ∀ i : Fin n, PBVal hsw 𝒞 h𝒞 hcard G a w i x =
      projOf (codeFiberONB hsw 𝒞 h𝒞 hcard G (allowed_singleTagB a x) aSet0) (fun X => loc X = i) := by
    intro i
    apply projOf_congr
    intro X
    have hm := Classical.choose_spec (exists_matched_perm (hbal X.1 (Finset.mem_filter.mp X.2).1))
    rw [singleTagB_atWord_iff 𝒞 X.2 hm hw i, eq_comm]
  simp_rw [hcongr]
  exact projOf_sum_partition _ loc

/-- Orthogonality of distinct sites in the same singleton `B`-basis:
`P_B^a(w, i₁, x) ∘ P_B^a(w, i₂, x) = 0` for `i₁ ≠ i₂`. -/
theorem PBVal_comp_ne (a : Fin (tagPrime t)) {w : Word}
    (hw : w ∈ wordBallList t.nGen (2 * testRadius t)) {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) (x : Fin n) :
    PBVal hsw 𝒞 h𝒞 hcard G a w i₁ x ∘ₗ PBVal hsw 𝒞 h𝒞 hcard G a w i₂ x = 0 := by
  have hbal := full_code_record_balanced hsw 𝒞 h𝒞 hcard
  rw [PBVal, PBVal, projOf_comp_projOf]
  refine (projOf_congr _ fun X => ?_).trans (projOf_false _)
  obtain ⟨σ, hm⟩ := exists_matched_perm (hbal X.1 (Finset.mem_filter.mp X.2).1)
  rw [singleTagB_atWord_iff 𝒞 X.2 hm hw i₁, singleTagB_atWord_iff 𝒞 X.2 hm hw i₂]
  simp only [iff_false, not_and]
  rintro rfl h2
  exact hne h2.symm

/-! ### Step 5.1: Value independence -/

theorem PBVal_eq_of_pairLabel {a b : Fin (tagPrime t)} (hab : a ≠ b)
    {w : Word} (hw : w ∈ wordBallList t.nGen (2 * testRadius t))
    (hpl : pairLabel t a b = w) (i x : Fin n) :
    PBVal hsw 𝒞 h𝒞 hcard G a w i x = PBVal hsw 𝒞 h𝒞 hcard G b w i x := by
  apply projOf_eq_of_nonorth
  intro X Y hinner
  simp only [codeFiberONB_apply] at hinner
  have hneτ : singleTagB a x ≠ singleTagB b x := by
    intro h
    have hx := congrFun h x
    simp [singleTagB] at hx
    exact hab hx
  obtain ⟨j, hj⟩ := detection_of_nonorth 𝒞 h𝒞 G hneτ X.2 Y.2 hinner
  have hbal := full_code_record_balanced hsw 𝒞 h𝒞 hcard
  obtain ⟨σX, hmX⟩ := exists_matched_perm (hbal X.1 (Finset.mem_filter.mp X.2).1)
  obtain ⟨σY, hmY⟩ := exists_matched_perm (hbal Y.1 (Finset.mem_filter.mp Y.2).1)
  have h26 : 2 * testRadius t ≤ 6 * testRadius t := by omega
  have hXτ := congrFun (Finset.mem_filter.mp X.2).2.1
  have hYτ := congrFun (Finset.mem_filter.mp Y.2).2.1
  have hXval : ∀ u ∈ wordBallList t.nGen (2 * testRadius t),
      ((X.1 j).L.atWord u).2 = singleTagB a x (actWord σX j u) := fun u hu => by
    rw [matched_atWord_tag_eq hmX (wordBallList_mono h26 hu) j, hXτ]
  have hYval : ∀ u ∈ wordBallList t.nGen (2 * testRadius t),
      ((Y.1 j).L.atWord u).2 = singleTagB b x (actWord σY j u) := fun u hu => by
    rw [matched_atWord_tag_eq hmY (wordBallList_mono h26 hu) j, hYτ]
  have hXc : ∀ u ∈ wordBallList t.nGen (2 * testRadius t),
      ((X.1 j).L.atWord u).2.2 = .blank := fun u hu => by
    rw [hXval u hu]; simp only [singleTagB]; split_ifs <;> rfl
  have hYc : ∀ u ∈ wordBallList t.nGen (2 * testRadius t),
      ((Y.1 j).L.atWord u).2.2 = .blank := fun u hu => by
    rw [hYval u hu]; simp only [singleTagB]; split_ifs <;> rfl
  have hXnil := hXval [] (nil_mem_wordBallList _ _)
  have hYnil := hYval [] (nil_mem_wordBallList _ _)
  have hr1 : ∃ u ∈ wordBallList t.nGen (2 * testRadius t),
      rule1Pair t u ((X.1 j).L.atWord u).2.1 ((Y.1 j).L.atWord u).2.1 = true := by
    unfold hasDetection at hj
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range] at hj
    rcases hj with (((hr1 | hr2) | hr3) | hr4B) | hr4C
    · obtain ⟨u, hu, h1 | h2⟩ := hr1
      · exact ⟨u, hu, h1⟩
      · rw [hXc u hu, hYc u hu] at h2; simp [rule1Pair] at h2
    · obtain ⟨k, hk, h2⟩ := hr2
      have hget : (indexPairsList t).getD k ([], []) = (indexPairsList t)[k] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      have huv : (indexPairsList t)[k] ∈ indexPairsList t := List.getElem_mem hk
      rw [hget] at h2
      rcases hpair : (indexPairsList t)[k] with ⟨u', v'⟩
      rw [hpair] at huv h2
      obtain ⟨_, hv', _⟩ := indexPairsList_mem_w2h huv
      have hXcv := hXc v' hv'
      have hYcv := hYc v' hv'
      simp only [hXnil, hYnil, hXcv, hYcv, actWord, singleTagB_fst, singleTagB_snd] at h2
      by_cases hjx : j = x <;> simp [hjx, isUnorderedPair] at h2
    · simp only [hXnil, hYnil, actWord, singleTagB_fst] at hr3
      by_cases hjx : j = x <;> simp [hjx, isUnorderedPair] at hr3
    · simp only [hXnil, hYnil, actWord, singleTagB_fst] at hr4B
      by_cases hjx : j = x <;> simp [hjx] at hr4B
    · simp only [hXnil, hYnil, actWord, singleTagB_snd] at hr4C
      simp at hr4C
  obtain ⟨u, hu, hru⟩ := hr1
  rw [hXval u hu, hYval u hu] at hru
  simp only [singleTagB_fst] at hru
  split_ifs at hru with h1 h2 h3
  · simp only [rule1Pair, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hru
    have huw : u = w := hru.2.symm.trans hpl
    subst huw
    have hXi : ((X.1 i).L.atWord u).2.1 = .elem a ↔ i = j := by
      rw [singleTagB_atWord_iff 𝒞 X.2 hmX hu i]
      have hj_eq : j = actWord σX x (wordInv u) := ((actWord_eq_iff_wordInv σX j x u).mp h1).symm
      rw [← hj_eq]
    have hYi : ((Y.1 i).L.atWord u).2.1 = .elem b ↔ i = j := by
      rw [singleTagB_atWord_iff 𝒞 Y.2 hmY hu i]
      have hj_eq : j = actWord σY x (wordInv u) := ((actWord_eq_iff_wordInv σY j x u).mp h2).symm
      rw [← hj_eq]
    exact hXi.trans hYi.symm
  · simp [rule1Pair] at hru
  · simp [rule1Pair] at hru
  · simp [rule1Pair] at hru

theorem PCVal_eq_of_pairLabel {a b : Fin (tagPrime t)} (hab : a ≠ b)
    {w : Word} (hw : w ∈ wordBallList t.nGen (2 * testRadius t))
    (hpl : pairLabel t a b = w) (i y : Fin n) :
    PCVal hsw 𝒞 h𝒞 hcard G a w i y = PCVal hsw 𝒞 h𝒞 hcard G b w i y := by
  apply projOf_eq_of_nonorth
  intro X Y hinner
  simp only [codeFiberONB_apply] at hinner
  have hneτ : singleTagC a y ≠ singleTagC b y := by
    intro h
    have hy := congrFun h y
    simp [singleTagC] at hy
    exact hab hy
  obtain ⟨j, hj⟩ := detection_of_nonorth 𝒞 h𝒞 G hneτ X.2 Y.2 hinner
  have hbal := full_code_record_balanced hsw 𝒞 h𝒞 hcard
  obtain ⟨σX, hmX⟩ := exists_matched_perm (hbal X.1 (Finset.mem_filter.mp X.2).1)
  obtain ⟨σY, hmY⟩ := exists_matched_perm (hbal Y.1 (Finset.mem_filter.mp Y.2).1)
  have h26 : 2 * testRadius t ≤ 6 * testRadius t := by omega
  have hXτ := congrFun (Finset.mem_filter.mp X.2).2.1
  have hYτ := congrFun (Finset.mem_filter.mp Y.2).2.1
  have hXval : ∀ u ∈ wordBallList t.nGen (2 * testRadius t),
      ((X.1 j).L.atWord u).2 = singleTagC a y (actWord σX j u) := fun u hu => by
    rw [matched_atWord_tag_eq hmX (wordBallList_mono h26 hu) j, hXτ]
  have hYval : ∀ u ∈ wordBallList t.nGen (2 * testRadius t),
      ((Y.1 j).L.atWord u).2 = singleTagC b y (actWord σY j u) := fun u hu => by
    rw [matched_atWord_tag_eq hmY (wordBallList_mono h26 hu) j, hYτ]
  have hXb : ∀ u ∈ wordBallList t.nGen (2 * testRadius t),
      ((X.1 j).L.atWord u).2.1 = .blank := fun u hu => by
    rw [hXval u hu]; simp only [singleTagC]; split_ifs <;> rfl
  have hYb : ∀ u ∈ wordBallList t.nGen (2 * testRadius t),
      ((Y.1 j).L.atWord u).2.1 = .blank := fun u hu => by
    rw [hYval u hu]; simp only [singleTagC]; split_ifs <;> rfl
  have hXnil := hXval [] (nil_mem_wordBallList _ _)
  have hYnil := hYval [] (nil_mem_wordBallList _ _)
  have hr1 : ∃ u ∈ wordBallList t.nGen (2 * testRadius t),
      rule1Pair t u ((X.1 j).L.atWord u).2.2 ((Y.1 j).L.atWord u).2.2 = true := by
    unfold hasDetection at hj
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range] at hj
    rcases hj with (((hr1 | hr2) | hr3) | hr4B) | hr4C
    · obtain ⟨u, hu, h1 | h2⟩ := hr1
      · rw [hXb u hu, hYb u hu] at h1; simp [rule1Pair] at h1
      · exact ⟨u, hu, h2⟩
    · obtain ⟨k, hk, h2⟩ := hr2
      have hget : (indexPairsList t).getD k ([], []) = (indexPairsList t)[k] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      have huv : (indexPairsList t)[k] ∈ indexPairsList t := List.getElem_mem hk
      rw [hget] at h2
      rcases hpair : (indexPairsList t)[k] with ⟨u', v'⟩
      rw [hpair] at huv h2
      obtain ⟨hu', _, _⟩ := indexPairsList_mem_w2h huv
      have hXbu := hXb u' hu'
      have hYbu := hYb u' hu'
      simp only [hXnil, hYnil, hXbu, hYbu, actWord, singleTagC_fst, singleTagC_snd] at h2
      by_cases hjy : j = y <;> simp [hjy, isUnorderedPair] at h2
    · simp only [hXnil, hYnil, actWord, singleTagC_snd] at hr3
      by_cases hjy : j = y <;> simp [hjy, isUnorderedPair] at hr3
    · simp only [hXnil, hYnil, actWord, singleTagC_fst] at hr4B
      simp at hr4B
    · simp only [hXnil, hYnil, actWord, singleTagC_snd] at hr4C
      by_cases hjy : j = y <;> simp [hjy] at hr4C
  obtain ⟨u, hu, hru⟩ := hr1
  rw [hXval u hu, hYval u hu] at hru
  simp only [singleTagC_snd] at hru
  split_ifs at hru with h1 h2 h3
  · simp only [rule1Pair, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hru
    have huw : u = w := hru.2.symm.trans hpl
    subst huw
    have hXi : ((X.1 i).L.atWord u).2.2 = .elem a ↔ i = j := by
      rw [singleTagC_atWord_iff 𝒞 X.2 hmX hu i]
      have hj_eq : j = actWord σX y (wordInv u) := ((actWord_eq_iff_wordInv σX j y u).mp h1).symm
      rw [← hj_eq]
    have hYi : ((Y.1 i).L.atWord u).2.2 = .elem b ↔ i = j := by
      rw [singleTagC_atWord_iff 𝒞 Y.2 hmY hu i]
      have hj_eq : j = actWord σY y (wordInv u) := ((actWord_eq_iff_wordInv σY j y u).mp h2).symm
      rw [← hj_eq]
    exact hXi.trans hYi.symm
  · simp [rule1Pair] at hru
  · simp [rule1Pair] at hru
  · simp [rule1Pair] at hru

/-- Value independence for `P_B^a(w, i, x)` across all `a ∈ Fin (tagPrime t)`. -/
theorem PBVal_indep {w : Word} (hw : w ∈ wordBallList t.nGen (2 * testRadius t))
    (i x : Fin n) (a₁ a₂ : Fin (tagPrime t)) :
    PBVal hsw 𝒞 h𝒞 hcard G a₁ w i x = PBVal hsw 𝒞 h𝒞 hcard G a₂ w i x := by
  obtain ⟨m₀, hm₀, hm₀_eq⟩ := List.mem_iff_getElem.mp hw
  have hgt := tagPrime_gt t
  apply const_of_add_step_eq (fun a => PBVal hsw 𝒞 h𝒞 hcard G a w i x) (m₀ + 1)
    (Nat.succ_pos _) (by omega)
  intro a
  obtain ⟨hne, hpl⟩ := pairLabel_add_step hm₀ a
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm₀, Option.getD_some, hm₀_eq] at hpl
  exact PBVal_eq_of_pairLabel hsw 𝒞 h𝒞 hcard G hne hw hpl i x

/-- Value independence for `P_C^a(w, i, y)` across all `a ∈ Fin (tagPrime t)`. -/
theorem PCVal_indep {w : Word} (hw : w ∈ wordBallList t.nGen (2 * testRadius t))
    (i y : Fin n) (a₁ a₂ : Fin (tagPrime t)) :
    PCVal hsw 𝒞 h𝒞 hcard G a₁ w i y = PCVal hsw 𝒞 h𝒞 hcard G a₂ w i y := by
  obtain ⟨m₀, hm₀, hm₀_eq⟩ := List.mem_iff_getElem.mp hw
  have hgt := tagPrime_gt t
  apply const_of_add_step_eq (fun a => PCVal hsw 𝒞 h𝒞 hcard G a w i y) (m₀ + 1)
    (Nat.succ_pos _) (by omega)
  intro a
  obtain ⟨hne, hpl⟩ := pairLabel_add_step hm₀ a
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm₀, Option.getD_some, hm₀_eq] at hpl
  exact PCVal_eq_of_pairLabel hsw 𝒞 h𝒞 hcard G hne hw hpl i y

/-- Canonical value-independent marker projections `P_B(w, i, x)` and `P_C(w, i, y)`. -/
noncomputable def PB (w : Word) (i x : Fin n) : ℋ →ₗ[ℝ] ℋ :=
  PBVal hsw 𝒞 h𝒞 hcard G (tagD t) w i x

noncomputable def PC (w : Word) (i y : Fin n) : ℋ →ₗ[ℝ] ℋ :=
  PCVal hsw 𝒞 h𝒞 hcard G (tagD t) w i y

/-! ### Step 5.2: Displacement reversal `eq. (2)` -/

theorem PB_eq_double_DL {w : Word} (hw : w ∈ wordBallList t.nGen (2 * testRadius t))
    (x y : Fin n) :
    PB hsw 𝒞 h𝒞 hcard G w y x =
      projOf (codeFiberONB hsw 𝒞 h𝒞 hcard G (allowed_doubleTag_DL x y) aSet0)
        (fun Y => ((Y.1 y).L.atWord w).2.1 = .elem (tagD t)) := by
  unfold PB PBVal
  apply projOf_eq_of_nonorth
  intro X Y hinner
  simp only [codeFiberONB_apply] at hinner
  have hneτ : singleTagB (tagD t) x ≠ doubleTag (.elem (tagD t)) .markL x y := by
    intro h
    have hy := congrFun h y
    simp only [singleTagB, doubleTag] at hy
    split_ifs at hy <;> cases hy
  obtain ⟨j, hj⟩ := detection_of_nonorth 𝒞 h𝒞 G hneτ X.2 Y.2 hinner
  have hbal := full_code_record_balanced hsw 𝒞 h𝒞 hcard
  obtain ⟨σX, hmX⟩ := exists_matched_perm (hbal X.1 (Finset.mem_filter.mp X.2).1)
  obtain ⟨σY, hmY⟩ := exists_matched_perm (hbal Y.1 (Finset.mem_filter.mp Y.2).1)
  have h26 : 2 * testRadius t ≤ 6 * testRadius t := by omega
  have hXτ := congrFun (Finset.mem_filter.mp X.2).2.1
  have hYτ := congrFun (Finset.mem_filter.mp Y.2).2.1
  have hXval : ∀ u ∈ wordBallList t.nGen (2 * testRadius t),
      ((X.1 j).L.atWord u).2 = singleTagB (tagD t) x (actWord σX j u) := fun u hu => by
    rw [matched_atWord_tag_eq hmX (wordBallList_mono h26 hu) j, hXτ]
  have hYval : ∀ u ∈ wordBallList t.nGen (2 * testRadius t),
      ((Y.1 j).L.atWord u).2 = doubleTag (.elem (tagD t)) .markL x y (actWord σY j u) := fun u hu => by
    rw [matched_atWord_tag_eq hmY (wordBallList_mono h26 hu) j, hYτ]
  have hXnil := hXval [] (nil_mem_wordBallList _ _)
  have hYnil := hYval [] (nil_mem_wordBallList _ _)
  have hBe : ((X.1 j).L.atWord []).2.1 = ((Y.1 j).L.atWord []).2.1 := by
    rw [hXnil, hYnil]; simp [actWord]
  have hr3 : j = y ∧ ∀ u ∈ wordBallList t.nGen (2 * testRadius t),
      isUnorderedPair .blank (.elem (tagD t)) ((X.1 j).L.atWord u).2.1 ((Y.1 j).L.atWord u).2.1 = false := by
    unfold hasDetection at hj
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range] at hj
    rcases hj with (((hr1 | hr2) | hr3) | hr4B) | hr4C
    · obtain ⟨u, hu, h1 | h2⟩ := hr1
      · rw [hXval u hu, hYval u hu] at h1
        simp only [singleTagB_fst, doubleTag_fst] at h1
        split_ifs at h1 <;> simp [rule1Pair] at h1
      · rw [hXval u hu, hYval u hu] at h2
        simp only [singleTagB_snd, doubleTag_snd] at h2
        split_ifs at h2 <;> simp [rule1Pair] at h2
    · obtain ⟨k, hk, h2⟩ := hr2
      have hget : (indexPairsList t).getD k ([], []) = (indexPairsList t)[k] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      have huv : (indexPairsList t)[k] ∈ indexPairsList t := List.getElem_mem hk
      rw [hget] at h2
      rcases hpair : (indexPairsList t)[k] with ⟨u', v'⟩
      rw [hpair] at huv h2
      obtain ⟨_, hv', _⟩ := indexPairsList_mem_w2h huv
      have hXcv := hXval v' hv'
      have hYcv := hYval v' hv'
      simp only [hXnil, hYnil, hXcv, hYcv, actWord, singleTagB_fst, singleTagB_snd,
        doubleTag_fst, doubleTag_snd] at h2
      split_ifs at h2 <;> simp [isUnorderedPair] at h2
    · rcases hr3 with ((h1 | h2) | h3) | h4
      · simp only [hXnil, hYnil, actWord, singleTagB_fst, doubleTag_fst] at h1
        split_ifs at h1 <;> simp [isUnorderedPair] at h1
      · simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
          Bool.not_eq_true] at h2
        have hjy : j = y := by
          by_contra hne
          simp [hXnil, hYnil, actWord, hne, isUnorderedPair] at h2
        exact ⟨hjy, h2.2⟩
      · simp only [hXnil, hYnil, actWord, singleTagB_fst, doubleTag_fst] at h3
        split_ifs at h3 <;> simp [isUnorderedPair] at h3
      · simp only [hXnil, hYnil, actWord, singleTagB_snd, doubleTag_snd] at h4
        split_ifs at h4 <;> simp [isUnorderedPair] at h4
    · rw [hBe] at hr4B; simp at hr4B
    · simp only [hXnil, hYnil, actWord, singleTagB_snd, doubleTag_snd] at hr4C
      by_cases hjy : j = y <;> simp [hjy, isUnorderedPair] at hr4C
  obtain ⟨rfl, hall⟩ := hr3
  have hwu := hall w hw
  rw [hXval w hw, hYval w hw] at hwu ⊢
  simp only [singleTagB_fst, doubleTag_fst] at hwu ⊢
  split_ifs at hwu ⊢ <;> simp [isUnorderedPair] at hwu ⊢

theorem double_DL_eq_DD {w : Word} (hw : w ∈ wordBallList t.nGen (2 * testRadius t))
    (x y : Fin n) :
    projOf (codeFiberONB hsw 𝒞 h𝒞 hcard G (allowed_doubleTag_DL x y) aSet0)
        (fun X => ((X.1 y).L.atWord w).2.1 = .elem (tagD t)) =
      projOf (codeFiberONB hsw 𝒞 h𝒞 hcard G (allowed_doubleTag_DD x y) aSet0)
        (fun Y => ((Y.1 y).L.atWord w).2.1 = .elem (tagD t)) := by
  apply projOf_eq_of_nonorth
  intro X Y hinner
  simp only [codeFiberONB_apply] at hinner
  have hneτ : doubleTag (.elem (tagD t)) .markL x y ≠
      doubleTag (.elem (tagD t)) (.elem (tagD t)) x y := by
    intro h
    have hy := congrFun h y
    simp [doubleTag] at hy
  obtain ⟨j, hj⟩ := detection_of_nonorth 𝒞 h𝒞 G hneτ X.2 Y.2 hinner
  have hbal := full_code_record_balanced hsw 𝒞 h𝒞 hcard
  obtain ⟨σX, hmX⟩ := exists_matched_perm (hbal X.1 (Finset.mem_filter.mp X.2).1)
  obtain ⟨σY, hmY⟩ := exists_matched_perm (hbal Y.1 (Finset.mem_filter.mp Y.2).1)
  have h26 : 2 * testRadius t ≤ 6 * testRadius t := by omega
  have hXτ := congrFun (Finset.mem_filter.mp X.2).2.1
  have hYτ := congrFun (Finset.mem_filter.mp Y.2).2.1
  have hXval : ∀ u ∈ wordBallList t.nGen (2 * testRadius t),
      ((X.1 j).L.atWord u).2 = doubleTag (.elem (tagD t)) .markL x y (actWord σX j u) := fun u hu => by
    rw [matched_atWord_tag_eq hmX (wordBallList_mono h26 hu) j, hXτ]
  have hYval : ∀ u ∈ wordBallList t.nGen (2 * testRadius t),
      ((Y.1 j).L.atWord u).2 = doubleTag (.elem (tagD t)) (.elem (tagD t)) x y (actWord σY j u) := fun u hu => by
    rw [matched_atWord_tag_eq hmY (wordBallList_mono h26 hu) j, hYτ]
  have hXnil := hXval [] (nil_mem_wordBallList _ _)
  have hYnil := hYval [] (nil_mem_wordBallList _ _)
  have hBe : ((X.1 j).L.atWord []).2.1 = ((Y.1 j).L.atWord []).2.1 := by
    rw [hXnil, hYnil]; simp [actWord]
  have hr3 : j = y ∧ ∀ u ∈ wordBallList t.nGen (2 * testRadius t),
      isBlank ((X.1 j).L.atWord u).2.1 = isBlank ((Y.1 j).L.atWord u).2.1 := by
    unfold hasDetection at hj
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range] at hj
    rcases hj with (((hr1 | hr2) | hr3) | hr4B) | hr4C
    · obtain ⟨u, hu, h1 | h2⟩ := hr1
      · rw [hXval u hu, hYval u hu] at h1
        simp only [doubleTag_fst] at h1
        split_ifs at h1 <;> simp [rule1Pair] at h1
      · rw [hXval u hu, hYval u hu] at h2
        simp only [doubleTag_snd] at h2
        split_ifs at h2 <;> simp [rule1Pair] at h2
    · obtain ⟨k, hk, h2⟩ := hr2
      have hget : (indexPairsList t).getD k ([], []) = (indexPairsList t)[k] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      have huv : (indexPairsList t)[k] ∈ indexPairsList t := List.getElem_mem hk
      rw [hget] at h2
      rcases hpair : (indexPairsList t)[k] with ⟨u', v'⟩
      rw [hpair] at huv h2
      obtain ⟨hu', _, _⟩ := indexPairsList_mem_w2h huv
      have hXbu := hXval u' hu'
      have hYbu := hYval u' hu'
      have hneA : tagD t ≠ tagA t k := (tagA_ne_tagD hk).symm
      have hneB : tagD t ≠ tagB t k := (tagB_ne_tagD hk).symm
      simp only [hXnil, hYnil, hXbu, hYbu, actWord, doubleTag_fst, doubleTag_snd] at h2
      split_ifs at h2 <;> simp [isUnorderedPair, hneA, hneB] at h2
    · rcases hr3 with ((h1 | h2) | h3) | h4
      · simp only [hXnil, hYnil, actWord, doubleTag_fst] at h1
        split_ifs at h1 <;> simp [isUnorderedPair] at h1
      · simp only [hXnil, hYnil, actWord, doubleTag_snd] at h2
        split_ifs at h2 <;> simp [isUnorderedPair] at h2
      · simp only [hXnil, hYnil, actWord, doubleTag_fst] at h3
        split_ifs at h3 <;> simp [isUnorderedPair] at h3
      · simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
          Bool.not_eq_true, bne_eq_false_iff_eq] at h4
        have hjy : j = y := by
          by_contra hne
          simp [hXnil, hYnil, actWord, hne, isUnorderedPair] at h4
        exact ⟨hjy, h4.2⟩
    · rw [hBe] at hr4B; simp at hr4B
    · simp only [hXnil, hYnil, actWord, doubleTag_snd] at hr4C
      by_cases hjy : j = y <;> simp [hjy, isUnorderedPair] at hr4C
  obtain ⟨rfl, hall⟩ := hr3
  have hwu := hall w hw
  rw [hXval w hw, hYval w hw] at hwu ⊢
  simp only [doubleTag_fst] at hwu ⊢
  split_ifs at hwu ⊢ <;> simp [isBlank] at hwu ⊢

theorem PC_eq_double_LD {w : Word} (hw : w ∈ wordBallList t.nGen (2 * testRadius t))
    (x y : Fin n) :
    PC hsw 𝒞 h𝒞 hcard G w x y =
      projOf (codeFiberONB hsw 𝒞 h𝒞 hcard G (allowed_doubleTag_LD x y) aSet0)
        (fun Y => ((Y.1 x).L.atWord w).2.2 = .elem (tagD t)) := by
  unfold PC PCVal
  apply projOf_eq_of_nonorth
  intro X Y hinner
  simp only [codeFiberONB_apply] at hinner
  have hneτ : singleTagC (tagD t) y ≠ doubleTag .markL (.elem (tagD t)) x y := by
    intro h
    have hx := congrFun h x
    simp only [singleTagC, doubleTag] at hx
    split_ifs at hx <;> cases hx
  obtain ⟨j, hj⟩ := detection_of_nonorth 𝒞 h𝒞 G hneτ X.2 Y.2 hinner
  have hbal := full_code_record_balanced hsw 𝒞 h𝒞 hcard
  obtain ⟨σX, hmX⟩ := exists_matched_perm (hbal X.1 (Finset.mem_filter.mp X.2).1)
  obtain ⟨σY, hmY⟩ := exists_matched_perm (hbal Y.1 (Finset.mem_filter.mp Y.2).1)
  have h26 : 2 * testRadius t ≤ 6 * testRadius t := by omega
  have hXτ := congrFun (Finset.mem_filter.mp X.2).2.1
  have hYτ := congrFun (Finset.mem_filter.mp Y.2).2.1
  have hXval : ∀ u ∈ wordBallList t.nGen (2 * testRadius t),
      ((X.1 j).L.atWord u).2 = singleTagC (tagD t) y (actWord σX j u) := fun u hu => by
    rw [matched_atWord_tag_eq hmX (wordBallList_mono h26 hu) j, hXτ]
  have hYval : ∀ u ∈ wordBallList t.nGen (2 * testRadius t),
      ((Y.1 j).L.atWord u).2 = doubleTag .markL (.elem (tagD t)) x y (actWord σY j u) := fun u hu => by
    rw [matched_atWord_tag_eq hmY (wordBallList_mono h26 hu) j, hYτ]
  have hXnil := hXval [] (nil_mem_wordBallList _ _)
  have hYnil := hYval [] (nil_mem_wordBallList _ _)
  have hCe : ((X.1 j).L.atWord []).2.2 = ((Y.1 j).L.atWord []).2.2 := by
    rw [hXnil, hYnil]; simp [actWord]
  have hr3 : j = x ∧ ∀ u ∈ wordBallList t.nGen (2 * testRadius t),
      isUnorderedPair .blank (.elem (tagD t)) ((X.1 j).L.atWord u).2.2 ((Y.1 j).L.atWord u).2.2 = false := by
    unfold hasDetection at hj
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range] at hj
    rcases hj with (((hr1 | hr2) | hr3) | hr4B) | hr4C
    · obtain ⟨u, hu, h1 | h2⟩ := hr1
      · rw [hXval u hu, hYval u hu] at h1
        simp only [singleTagC_fst, doubleTag_fst] at h1
        split_ifs at h1 <;> simp [rule1Pair] at h1
      · rw [hXval u hu, hYval u hu] at h2
        simp only [singleTagC_snd, doubleTag_snd] at h2
        split_ifs at h2 <;> simp [rule1Pair] at h2
    · obtain ⟨k, hk, h2⟩ := hr2
      have hget : (indexPairsList t).getD k ([], []) = (indexPairsList t)[k] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      have huv : (indexPairsList t)[k] ∈ indexPairsList t := List.getElem_mem hk
      rw [hget] at h2
      rcases hpair : (indexPairsList t)[k] with ⟨u', v'⟩
      rw [hpair] at huv h2
      obtain ⟨hu', _, _⟩ := indexPairsList_mem_w2h huv
      have hXbu := hXval u' hu'
      have hYbu := hYval u' hu'
      simp only [hXnil, hYnil, hXbu, hYbu, actWord, singleTagC_fst, singleTagC_snd,
        doubleTag_fst, doubleTag_snd] at h2
      split_ifs at h2 <;> simp [isUnorderedPair] at h2
    · rcases hr3 with ((h1 | h2) | h3) | h4
      · simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
          Bool.not_eq_true] at h1
        have hjx : j = x := by
          by_contra hne
          simp [hXnil, hYnil, actWord, hne, isUnorderedPair] at h1
        exact ⟨hjx, h1.2⟩
      · simp only [hXnil, hYnil, actWord, singleTagC_snd, doubleTag_snd] at h2
        split_ifs at h2 <;> simp [isUnorderedPair] at h2
      · simp only [hXnil, hYnil, actWord, singleTagC_fst, doubleTag_fst] at h3
        split_ifs at h3 <;> simp [isUnorderedPair] at h3
      · simp only [hXnil, hYnil, actWord, singleTagC_snd, doubleTag_snd] at h4
        split_ifs at h4 <;> simp [isUnorderedPair] at h4
    · simp only [hXnil, hYnil, actWord, singleTagC_fst, doubleTag_fst] at hr4B
      by_cases hjx : j = x <;> simp [hjx, isUnorderedPair] at hr4B
    · rw [hCe] at hr4C; simp at hr4C
  obtain ⟨rfl, hall⟩ := hr3
  have hwu := hall w hw
  rw [hXval w hw, hYval w hw] at hwu ⊢
  simp only [singleTagC_snd, doubleTag_snd] at hwu ⊢
  split_ifs at hwu ⊢ <;> simp [isUnorderedPair] at hwu ⊢

theorem double_LD_eq_DD {w : Word} (hw : w ∈ wordBallList t.nGen (2 * testRadius t))
    (x y : Fin n) :
    projOf (codeFiberONB hsw 𝒞 h𝒞 hcard G (allowed_doubleTag_LD x y) aSet0)
        (fun X => ((X.1 x).L.atWord w).2.2 = .elem (tagD t)) =
      projOf (codeFiberONB hsw 𝒞 h𝒞 hcard G (allowed_doubleTag_DD x y) aSet0)
        (fun Y => ((Y.1 x).L.atWord w).2.2 = .elem (tagD t)) := by
  apply projOf_eq_of_nonorth
  intro X Y hinner
  simp only [codeFiberONB_apply] at hinner
  have hneτ : doubleTag .markL (.elem (tagD t)) x y ≠
      doubleTag (.elem (tagD t)) (.elem (tagD t)) x y := by
    intro h
    have hx := congrFun h x
    simp [doubleTag] at hx
  obtain ⟨j, hj⟩ := detection_of_nonorth 𝒞 h𝒞 G hneτ X.2 Y.2 hinner
  have hbal := full_code_record_balanced hsw 𝒞 h𝒞 hcard
  obtain ⟨σX, hmX⟩ := exists_matched_perm (hbal X.1 (Finset.mem_filter.mp X.2).1)
  obtain ⟨σY, hmY⟩ := exists_matched_perm (hbal Y.1 (Finset.mem_filter.mp Y.2).1)
  have h26 : 2 * testRadius t ≤ 6 * testRadius t := by omega
  have hXτ := congrFun (Finset.mem_filter.mp X.2).2.1
  have hYτ := congrFun (Finset.mem_filter.mp Y.2).2.1
  have hXval : ∀ u ∈ wordBallList t.nGen (2 * testRadius t),
      ((X.1 j).L.atWord u).2 = doubleTag .markL (.elem (tagD t)) x y (actWord σX j u) := fun u hu => by
    rw [matched_atWord_tag_eq hmX (wordBallList_mono h26 hu) j, hXτ]
  have hYval : ∀ u ∈ wordBallList t.nGen (2 * testRadius t),
      ((Y.1 j).L.atWord u).2 = doubleTag (.elem (tagD t)) (.elem (tagD t)) x y (actWord σY j u) := fun u hu => by
    rw [matched_atWord_tag_eq hmY (wordBallList_mono h26 hu) j, hYτ]
  have hXnil := hXval [] (nil_mem_wordBallList _ _)
  have hYnil := hYval [] (nil_mem_wordBallList _ _)
  have hCe : ((X.1 j).L.atWord []).2.2 = ((Y.1 j).L.atWord []).2.2 := by
    rw [hXnil, hYnil]; simp [actWord]
  have hr3 : j = x ∧ ∀ u ∈ wordBallList t.nGen (2 * testRadius t),
      isBlank ((X.1 j).L.atWord u).2.2 = isBlank ((Y.1 j).L.atWord u).2.2 := by
    unfold hasDetection at hj
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range] at hj
    rcases hj with (((hr1 | hr2) | hr3) | hr4B) | hr4C
    · obtain ⟨u, hu, h1 | h2⟩ := hr1
      · rw [hXval u hu, hYval u hu] at h1
        simp only [doubleTag_fst] at h1
        split_ifs at h1 <;> simp [rule1Pair] at h1
      · rw [hXval u hu, hYval u hu] at h2
        simp only [doubleTag_snd] at h2
        split_ifs at h2 <;> simp [rule1Pair] at h2
    · obtain ⟨k, hk, h2⟩ := hr2
      have hget : (indexPairsList t).getD k ([], []) = (indexPairsList t)[k] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      have huv : (indexPairsList t)[k] ∈ indexPairsList t := List.getElem_mem hk
      rw [hget] at h2
      rcases hpair : (indexPairsList t)[k] with ⟨u', v'⟩
      rw [hpair] at huv h2
      obtain ⟨_, hv', _⟩ := indexPairsList_mem_w2h huv
      have hXcv := hXval v' hv'
      have hYcv := hYval v' hv'
      have hneA : tagD t ≠ tagA t k := (tagA_ne_tagD hk).symm
      have hneB : tagD t ≠ tagB t k := (tagB_ne_tagD hk).symm
      simp only [hXnil, hYnil, hXcv, hYcv, actWord, doubleTag_fst, doubleTag_snd] at h2
      split_ifs at h2 <;> simp [isUnorderedPair, hneA, hneB] at h2
    · rcases hr3 with ((h1 | h2) | h3) | h4
      · simp only [hXnil, hYnil, actWord, doubleTag_fst] at h1
        split_ifs at h1 <;> simp [isUnorderedPair] at h1
      · simp only [hXnil, hYnil, actWord, doubleTag_snd] at h2
        split_ifs at h2 <;> simp [isUnorderedPair] at h2
      · simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
          Bool.not_eq_true, bne_eq_false_iff_eq] at h3
        have hjx : j = x := by
          by_contra hne
          simp [hXnil, hYnil, actWord, hne, isUnorderedPair] at h3
        exact ⟨hjx, h3.2⟩
      · simp only [hXnil, hYnil, actWord, doubleTag_snd] at h4
        split_ifs at h4 <;> simp [isUnorderedPair] at h4
    · simp only [hXnil, hYnil, actWord, doubleTag_fst] at hr4B
      by_cases hjx : j = x <;> simp [hjx, isUnorderedPair] at hr4B
    · rw [hCe] at hr4C; simp at hr4C
  obtain ⟨rfl, hall⟩ := hr3
  have hwu := hall w hw
  rw [hXval w hw, hYval w hw] at hwu ⊢
  simp only [doubleTag_snd] at hwu ⊢
  split_ifs at hwu ⊢ <;> simp [isBlank] at hwu ⊢

/-- **Displacement reversal `eq. (2)`:**
`P_B(w, y, x) = P_C(wordInv w, x, y)` for every `w ∈ W_{2h}` and `x, y : Fin n`. -/
theorem PB_eq_PC_inv {w : Word} (hw : w ∈ wordBallList t.nGen (2 * testRadius t)) (x y : Fin n) :
    PB hsw 𝒞 h𝒞 hcard G w y x = PC hsw 𝒞 h𝒞 hcard G (wordInv w) x y := by
  have hwinv : wordInv w ∈ wordBallList t.nGen (2 * testRadius t) := wordInv_mem_wordBallList hw
  rw [PB_eq_double_DL hsw 𝒞 h𝒞 hcard G hw x y, double_DL_eq_DD hsw 𝒞 h𝒞 hcard G hw x y,
      PC_eq_double_LD hsw 𝒞 h𝒞 hcard G hwinv x y, double_LD_eq_DD hsw 𝒞 h𝒞 hcard G hwinv x y]
  apply projOf_congr
  intro Y
  have hbal := full_code_record_balanced hsw 𝒞 h𝒞 hcard
  obtain ⟨σ, hm⟩ := exists_matched_perm (hbal Y.1 (Finset.mem_filter.mp Y.2).1)
  have h26 : 2 * testRadius t ≤ 6 * testRadius t := by omega
  have hYτ := congrFun (Finset.mem_filter.mp Y.2).2.1
  rw [matched_atWord_tag_eq hm (wordBallList_mono h26 hw) y, hYτ,
      matched_atWord_tag_eq hm (wordBallList_mono h26 hwinv) x, hYτ]
  simp only [doubleTag]
  by_cases h : actWord σ y w = x
  · have h' : actWord σ x (wordInv w) = y := (actWord_eq_iff_wordInv σ y x w).mp h
    simp [h, h']
  · have h' : actWord σ x (wordInv w) ≠ y := fun he => h ((actWord_eq_iff_wordInv σ y x w).mpr he)
    simp [h, h']

/-! ### Step 5.3: Multiplication `eq. (3)` on `ran E` -/

/-- **Multiplication `eq. (3)`:** for `(u, v) ∈ ℐ`, `s = u⁻¹ v`, and
`E = P_C(s, x, y) = P_B(s⁻¹, y, x)`, we have `P_B(u, i, x) ∘ E = P_C(v, i, y) ∘ E`. -/
theorem PB_comp_eq_PC_comp {u v : Word} (huv : (u, v) ∈ indexPairsList t) (i x y : Fin n) :
    let s := wordMul (wordInv u) v
    let E := PC hsw 𝒞 h𝒞 hcard G s x y
    PB hsw 𝒞 h𝒞 hcard G u i x ∘ₗ E = PC hsw 𝒞 h𝒞 hcard G v i y ∘ₗ E := by
  intro s E
  obtain ⟨hu, hv, hs⟩ := indexPairsList_mem_w2h huv
  have hsinv : wordInv s ∈ wordBallList t.nGen (2 * testRadius t) := wordInv_mem_wordBallList hs
  obtain ⟨k₀, hk₀, hk₀_eq⟩ := List.mem_iff_getElem.mp huv
  let a := tagA t k₀
  let b := tagB t k₀
  have hEu : E = projOf (codeFiberONB hsw 𝒞 h𝒞 hcard G (allowed_singleTagB a x) aSet0)
      (fun X => ((X.1 y).L.atWord (wordInv s)).2.1 = .elem a) := by
    calc E = PC hsw 𝒞 h𝒞 hcard G s x y := rfl
      _ = PC hsw 𝒞 h𝒞 hcard G (wordInv (wordInv s)) x y := by rw [wordInv_wordInv]
      _ = PB hsw 𝒞 h𝒞 hcard G (wordInv s) y x := (PB_eq_PC_inv hsw 𝒞 h𝒞 hcard G hsinv x y).symm
      _ = PBVal hsw 𝒞 h𝒞 hcard G a (wordInv s) y x :=
          PBVal_indep hsw 𝒞 h𝒞 hcard G hsinv y x (tagD t) a
  have hEv : E = projOf (codeFiberONB hsw 𝒞 h𝒞 hcard G (allowed_singleTagC b y) aSet0)
      (fun Y => ((Y.1 x).L.atWord s).2.2 = .elem b) := by
    exact PCVal_indep hsw 𝒞 h𝒞 hcard G hs x y (tagD t) b
  rw [PB, PBVal_indep hsw 𝒞 h𝒞 hcard G hu i x (tagD t) a,
      PC, PCVal_indep hsw 𝒞 h𝒞 hcard G hv i y (tagD t) b]
  apply projOf_comp_eq_of_nonorth _ _ E _ _ hEu hEv
  intro X Y hr₁ hr₂ hinner
  simp only [codeFiberONB_apply] at hinner
  have hneτ : singleTagB a x ≠ singleTagC b y := by
    intro h
    have hx := congrFun h x
    simp only [singleTagB, singleTagC] at hx
    split_ifs at hx <;> cases hx
  obtain ⟨j, hj⟩ := detection_of_nonorth 𝒞 h𝒞 G hneτ X.2 Y.2 hinner
  have hbal := full_code_record_balanced hsw 𝒞 h𝒞 hcard
  obtain ⟨σX, hmX⟩ := exists_matched_perm (hbal X.1 (Finset.mem_filter.mp X.2).1)
  obtain ⟨σY, hmY⟩ := exists_matched_perm (hbal Y.1 (Finset.mem_filter.mp Y.2).1)
  have h26 : 2 * testRadius t ≤ 6 * testRadius t := by omega
  have hXτ := congrFun (Finset.mem_filter.mp X.2).2.1
  have hYτ := congrFun (Finset.mem_filter.mp Y.2).2.1
  have hXval : ∀ w ∈ wordBallList t.nGen (2 * testRadius t),
      ((X.1 j).L.atWord w).2 = singleTagB a x (actWord σX j w) := fun w hw => by
    rw [matched_atWord_tag_eq hmX (wordBallList_mono h26 hw) j, hXτ]
  have hYval : ∀ w ∈ wordBallList t.nGen (2 * testRadius t),
      ((Y.1 j).L.atWord w).2 = singleTagC b y (actWord σY j w) := fun w hw => by
    rw [matched_atWord_tag_eq hmY (wordBallList_mono h26 hw) j, hYτ]
  have hXc : ∀ w ∈ wordBallList t.nGen (2 * testRadius t),
      ((X.1 j).L.atWord w).2.2 = .blank := fun w hw => by
    rw [hXval w hw]; simp only [singleTagB]; split_ifs <;> rfl
  have hYb : ∀ w ∈ wordBallList t.nGen (2 * testRadius t),
      ((Y.1 j).L.atWord w).2.1 = .blank := fun w hw => by
    rw [hYval w hw]; simp only [singleTagC]; split_ifs <;> rfl
  have hXnil := hXval [] (nil_mem_wordBallList _ _)
  have hYnil := hYval [] (nil_mem_wordBallList _ _)
  have hjoint : ((X.1 j).L.atWord u).2.1 = .elem a ∧ ((Y.1 j).L.atWord v).2.2 = .elem b := by
    unfold hasDetection at hj
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range] at hj
    rcases hj with (((hr1 | hr2) | hr3) | hr4B) | hr4C
    · obtain ⟨w, hw, h1 | h2⟩ := hr1
      · rw [hYb w hw] at h1; cases ((X.1 j).L.atWord w).2.1 <;> simp [rule1Pair] at h1
      · rw [hXc w hw] at h2; simp [rule1Pair] at h2
    · obtain ⟨k, hk, h2⟩ := hr2
      by_cases hkk : k = k₀
      · subst hkk
        have hgetD : (indexPairsList t).getD k ([], []) = (u, v) := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, hk₀_eq]
        simp only [hgetD, Bool.and_eq_true, Bool.not_eq_true'] at h2
        rcases h2 with (⟨hbChg, hncMatch⟩ | ⟨hcChg, hnbMatch⟩) | hjointUV
        · -- bChgE forces j = x, contradicting hncMatch via hr₂
          have hjx : j = x := by
            by_contra hne
            simp [hXnil, hYnil, actWord, hne, isUnorderedPair] at hbChg
          subst hjx
          exfalso
          have hXcs : ((X.1 j).L.atWord s).2.2 = .blank := hXc s hs
          simp [hXnil, hYnil, actWord, hXcs, hr₂, a, b, s] at hncMatch
        · -- cChgE forces j = y, contradicting hnbMatch via hr₁
          have hjy : j = y := by
            by_contra hne
            simp [hXnil, hYnil, actWord, hne, isUnorderedPair] at hcChg
          subst hjy
          exfalso
          have hYbs : ((Y.1 j).L.atWord (wordInv s)).2.1 = .blank := hYb (wordInv s) hsinv
          simp [hXnil, hYnil, actWord, hYbs, hr₁, a, b, s] at hnbMatch
        · -- jointUV gives the desired conjunction
          have hYbu : ((Y.1 j).L.atWord u).2.1 = .blank := hYb u hu
          have hXcv : ((X.1 j).L.atWord v).2.2 = .blank := hXc v hv
          simp only [hYbu, hXcv, beq_iff_eq] at hjointUV
          rcases hjointUV with ⟨⟨⟨_, hbad⟩, _⟩, _⟩ | ⟨⟨⟨h1, _⟩, _⟩, h2⟩
          · cases hbad
          · exact ⟨h1, h2⟩
      · exfalso
        have hneA : a ≠ tagA t k := fun h => hkk (tagA_inj hk₀ hk h).symm
        have hneB : b ≠ tagB t k := fun h => hkk (tagB_inj hk₀ hk h).symm
        have hget : (indexPairsList t).getD k ([], []) = (indexPairsList t)[k] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
        have huv' : (indexPairsList t)[k] ∈ indexPairsList t := List.getElem_mem hk
        rw [hget] at h2
        rcases hpair : (indexPairsList t)[k] with ⟨u', v'⟩
        rw [hpair] at huv' h2
        obtain ⟨hu', hv', _⟩ := indexPairsList_mem_w2h huv'
        have hXbu' := hXval u' hu'
        have hYbu' := hYb u' hu'
        have hXcv' := hXc v' hv'
        have hYcv' := hYval v' hv'
        simp only [hXnil, hYnil, hXbu', hYbu', hXcv', hYcv', actWord,
          singleTagB_fst, singleTagB_snd, singleTagC_fst, singleTagC_snd] at h2
        split_ifs at h2 <;> simp [isUnorderedPair, hneA, hneB] at h2
    · simp only [hXnil, hYnil, actWord, singleTagB_fst, singleTagB_snd,
        singleTagC_fst, singleTagC_snd] at hr3
      split_ifs at hr3 <;> simp [isUnorderedPair] at hr3
    · simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.mem_range] at hr4B
      obtain ⟨⟨⟨⟨hne, _⟩, hno2B⟩, _⟩, _⟩ := hr4B
      have hjx : j = x := by
        by_contra hne'
        simp [hXnil, hYnil, actWord, hne'] at hne
      subst hjx
      have hbad := hno2B k₀ hk₀
      simp [hXnil, hYnil, actWord, a, isUnorderedPair] at hbad
    · simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.mem_range] at hr4C
      obtain ⟨⟨⟨⟨hne, _⟩, hno2C⟩, _⟩, _⟩ := hr4C
      have hjy : j = y := by
        by_contra hne'
        simp [hXnil, hYnil, actWord, hne'] at hne
      subst hjy
      have hbad := hno2C k₀ hk₀
      simp [hXnil, hYnil, actWord, b, isUnorderedPair] at hbad
  have hXj : j = actWord σX x (wordInv u) := (singleTagB_atWord_iff 𝒞 X.2 hmX hu j).mp hjoint.1
  have hYj : j = actWord σY y (wordInv v) := (singleTagC_atWord_iff 𝒞 Y.2 hmY hv j).mp hjoint.2
  rw [singleTagB_atWord_iff 𝒞 X.2 hmX hu i, singleTagC_atWord_iff 𝒞 Y.2 hmY hv i, ← hXj, ← hYj]

/-- For every `w ∈ W_{2h}`, `P_B(w, i, x) = P_C(w, i, x)`. -/
theorem PB_eq_PC {w : Word} (hw : w ∈ wordBallList t.nGen (2 * testRadius t)) (i x : Fin n) :
    PB hsw 𝒞 h𝒞 hcard G w i x = PC hsw 𝒞 h𝒞 hcard G w i x := by
  have h := PB_comp_eq_PC_comp hsw 𝒞 h𝒞 hcard G (mem_indexPairsList_diag hw) i x x
  simpa [wordMul_wordInv_self, PC, PCVal_nil] using h

/-- Reversal in `P_B` alone: `P_B(w, y, x) = P_B(wordInv w, x, y)` for `w ∈ W_{2h}`. -/
theorem PB_rev {w : Word} (hw : w ∈ wordBallList t.nGen (2 * testRadius t)) (x y : Fin n) :
    PB hsw 𝒞 h𝒞 hcard G w y x = PB hsw 𝒞 h𝒞 hcard G (wordInv w) x y := by
  rw [PB_eq_PC_inv hsw 𝒞 h𝒞 hcard G hw x y,
      ← PB_eq_PC hsw 𝒞 h𝒞 hcard G (wordInv_mem_wordBallList hw) x y]

/-- Block multiplication identity: for `u, v ∈ W_h`,
`∑ x, P_B(u, i, x) ∘ P_B(u⁻¹ v, x, y) = P_B(v, i, y)`. -/
theorem PB_mul_sum {u v : Word}
    (hu : u ∈ wordBallList t.nGen (testRadius t))
    (hv : v ∈ wordBallList t.nGen (testRadius t)) (i y : Fin n) :
    ∑ x : Fin n, PB hsw 𝒞 h𝒞 hcard G u i x ∘ₗ PB hsw 𝒞 h𝒞 hcard G (wordMul (wordInv u) v) x y =
      PB hsw 𝒞 h𝒞 hcard G v i y := by
  have huv := mem_indexPairsList_of_wh hu hv
  obtain ⟨_, hv2, hs⟩ := indexPairsList_mem_w2h huv
  have hstep : ∀ x : Fin n,
      PB hsw 𝒞 h𝒞 hcard G u i x ∘ₗ PB hsw 𝒞 h𝒞 hcard G (wordMul (wordInv u) v) x y =
      PB hsw 𝒞 h𝒞 hcard G v i y ∘ₗ PB hsw 𝒞 h𝒞 hcard G (wordMul (wordInv u) v) x y := by
    intro x
    have h := PB_comp_eq_PC_comp hsw 𝒞 h𝒞 hcard G huv i x y
    dsimp only at h
    rw [← PB_eq_PC hsw 𝒞 h𝒞 hcard G hs x y, ← PB_eq_PC hsw 𝒞 h𝒞 hcard G hv2 i y] at h
    exact h
  simp_rw [hstep]
  ext wv
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, ← map_sum]
  have hsum : ∑ x : Fin n, PB hsw 𝒞 h𝒞 hcard G (wordMul (wordInv u) v) x y wv = wv := by
    have := congrArg (fun f : ℋ →ₗ[ℝ] ℋ => f wv)
      (PBVal_sum_eq_id hsw 𝒞 h𝒞 hcard G (tagD t) hs y)
    simpa [PB, LinearMap.sum_apply] using this
  rw [hsum]

end MarkerProjections

/-! ## Part 4: Real Block Matrices `M_w`, Complexification, and `sec45_converse_proved` -/

section BlockMatrices

/-- Matrix of a linear map on `EuclideanSpace ℝ (Fin ℓ)` in the standard basis. -/
noncomputable def realLinToMat {ℓ : ℕ} (T : EuclideanSpace ℝ (Fin ℓ) →ₗ[ℝ] EuclideanSpace ℝ (Fin ℓ)) :
    Matrix (Fin ℓ) (Fin ℓ) ℝ :=
  Matrix.of fun a b => (T (EuclideanSpace.basisFun (Fin ℓ) ℝ b)).ofLp a

theorem realLinToMat_apply_vec {ℓ : ℕ}
    (T : EuclideanSpace ℝ (Fin ℓ) →ₗ[ℝ] EuclideanSpace ℝ (Fin ℓ))
    (v : EuclideanSpace ℝ (Fin ℓ)) (a : Fin ℓ) :
    (T v).ofLp a = ∑ b : Fin ℓ, realLinToMat T a b * v.ofLp b := by
  have hv : v = ∑ b : Fin ℓ, v.ofLp b • EuclideanSpace.basisFun (Fin ℓ) ℝ b := by
    ext c
    simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  simp [realLinToMat, mul_comm]

theorem realLinToMat_id {ℓ : ℕ} :
    realLinToMat (LinearMap.id : EuclideanSpace ℝ (Fin ℓ) →ₗ[ℝ] EuclideanSpace ℝ (Fin ℓ)) = 1 := by
  ext a b
  simp [realLinToMat, EuclideanSpace.basisFun_apply, Matrix.one_apply, PiLp.single_apply]

theorem realLinToMat_zero {ℓ : ℕ} :
    realLinToMat (0 : EuclideanSpace ℝ (Fin ℓ) →ₗ[ℝ] EuclideanSpace ℝ (Fin ℓ)) = 0 := by
  ext a b; simp [realLinToMat]

theorem realLinToMat_add {ℓ : ℕ}
    (S T : EuclideanSpace ℝ (Fin ℓ) →ₗ[ℝ] EuclideanSpace ℝ (Fin ℓ)) :
    realLinToMat (S + T) = realLinToMat S + realLinToMat T := by
  ext a b; simp [realLinToMat]

theorem realLinToMat_sum {ι : Type*} {ℓ : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin ℓ) →ₗ[ℝ] EuclideanSpace ℝ (Fin ℓ)) :
    realLinToMat (∑ i ∈ s, f i) = ∑ i ∈ s, realLinToMat (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [realLinToMat_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, realLinToMat_add, ih]

theorem realLinToMat_comp {ℓ : ℕ}
    (S T : EuclideanSpace ℝ (Fin ℓ) →ₗ[ℝ] EuclideanSpace ℝ (Fin ℓ)) :
    realLinToMat (S ∘ₗ T) = realLinToMat S * realLinToMat T := by
  ext a c
  simp only [realLinToMat, Matrix.of_apply, LinearMap.comp_apply, Matrix.mul_apply]
  rw [realLinToMat_apply_vec S (T (EuclideanSpace.basisFun (Fin ℓ) ℝ c)) a]
  rfl

theorem realLinToMat_transpose_of_symm {ℓ : ℕ}
    (T : EuclideanSpace ℝ (Fin ℓ) →ₗ[ℝ] EuclideanSpace ℝ (Fin ℓ))
    (hsym : ∀ u v, inner ℝ (T u) (v) = inner ℝ (u) (T v)) :
    (realLinToMat T)ᵀ = realLinToMat T := by
  ext a b
  have h := hsym (EuclideanSpace.basisFun (Fin ℓ) ℝ a) (EuclideanSpace.basisFun (Fin ℓ) ℝ b)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
    EuclideanSpace.basisFun_apply, PiLp.single_apply, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  simpa [realLinToMat, Matrix.transpose_apply] using h

/-- Build a complex `LinearIsometryEquiv` on `EuclideanSpace ℂ α` from a unitary matrix `A`. -/
noncomputable def unitaryOfMat {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hAH : Aᴴ * A = 1) (hAA : A * Aᴴ = 1) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α where
  toFun v := WithLp.toLp 2 (A.mulVec v.ofLp)
  invFun v := WithLp.toLp 2 (Aᴴ.mulVec v.ofLp)
  map_add' u v := by
    ext i; simp [Matrix.mulVec_add]
  map_smul' c v := by
    ext i; simp [Matrix.mulVec_smul]
  left_inv v := by
    ext i
    simp [Matrix.mulVec_mulVec, hAH]
  right_inv v := by
    ext i
    simp [Matrix.mulVec_mulVec, hAA]
  norm_map' v := by
    have hinner : inner ℂ (WithLp.toLp 2 (A.mulVec v.ofLp)) (WithLp.toLp 2 (A.mulVec v.ofLp)) =
        inner ℂ v v := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct]
      rw [Matrix.star_mulVec, dotProduct_comm (A *ᵥ v.ofLp), ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec, hAH, Matrix.one_mulVec, dotProduct_comm]
    have hsq : ‖WithLp.toLp 2 (A.mulVec v.ofLp)‖ ^ 2 = ‖v‖ ^ 2 := by
      have h1 := congrArg Complex.re hinner
      simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using h1
    change ‖WithLp.toLp 2 (A.mulVec v.ofLp)‖ = ‖v‖
    nlinarith [norm_nonneg (WithLp.toLp 2 (A.mulVec v.ofLp)), norm_nonneg v]

theorem unitaryOfMat_apply {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hAH : Aᴴ * A = 1) (hAA : A * Aᴴ = 1)
    (v : EuclideanSpace ℂ α) (i : α) :
    (unitaryOfMat A hAH hAA v).ofLp i = (A.mulVec v.ofLp) i := rfl

theorem unitaryOfMat_one {α : Type*} [Fintype α] [DecidableEq α] :
    unitaryOfMat (1 : Matrix α α ℂ) (by simp) (by simp) =
      LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ α) := by
  ext v i; simp [unitaryOfMat_apply]

theorem unitaryOfMat_symm {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (hAH : Aᴴ * A = 1) (hAA : A * Aᴴ = 1) :
    (unitaryOfMat A hAH hAA).symm = unitaryOfMat Aᴴ (by simpa using hAA) (by simpa using hAH) := by
  ext v i; rfl

theorem unitaryOfMat_trans {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix α α ℂ) (hAH : Aᴴ * A = 1) (hAA : A * Aᴴ = 1)
    (hBH : Bᴴ * B = 1) (hBB : B * Bᴴ = 1) :
    (unitaryOfMat B hBH hBB).trans (unitaryOfMat A hAH hAA) =
      unitaryOfMat (A * B)
        (by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hAH,
                Matrix.one_mul, hBH])
        (by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B, hBB,
                Matrix.one_mul, hAA]) := by
  ext v i
  change (A *ᵥ (B *ᵥ v.ofLp)) i = ((A * B) *ᵥ v.ofLp) i
  rw [Matrix.mulVec_mulVec]

end BlockMatrices

/-! ## Part 5: Main Theorem `sec45_converse_proved` -/

/-- **Sections 4–5 Converse:** if `α(graphA(t, sw, eZ)^{⊠ n}) = Q^n` for
some `n ≥ 1`, then `t` admits a finite-dimensional complex unitary model `t.HasUnitaryModel`. -/
theorem sec45_converse_proved (t : PermTestData) (ht : t.Valid) (sw : SwitchData)
    (hsw : sw.Valid (max 1 (Fintype.card (PortZ t))))
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t)))
    (n : ℕ) (hn : 1 ≤ n)
    (hfull : alpha (graphA t sw eZ) n = (QParam t sw.R) ^ n) :
    t.HasUnitaryModel := by
  classical
  obtain ⟨𝒞, h𝒞, hcard₀⟩ := alpha_witness (graphA t sw eZ) n
  have hcard : 𝒞.card = (QParam t sw.R) ^ n := hcard₀.trans hfull
  let G := mkRealGramData t sw hsw eZ n
  let ℓ := hilbDim t sw.R n
  have hℓ_pos : 0 < ℓ := hilbDim_pos hsw.1
  let aSet0 := defaultOutASetting t n
  -- Block matrix M_w over ℝ on Fin n × Fin ℓ
  let matPB : Word → Fin n → Fin n → Matrix (Fin ℓ) (Fin ℓ) ℝ := fun w i x =>
    realLinToMat (PB hsw 𝒞 h𝒞 hcard G w i x)
  let MMat : Word → Matrix (Fin n × Fin ℓ) (Fin n × Fin ℓ) ℝ := fun w =>
    Matrix.of fun p q => matPB w p.1 q.1 p.2 q.2
  have hmatPB_symm : ∀ w i x, (matPB w i x)ᵀ = matPB w i x := fun w i x =>
    realLinToMat_transpose_of_symm _ (projOf_inner_left _ _)
  have hMMat_nil : MMat [] = 1 := by
    ext ⟨i, a⟩ ⟨x, b⟩
    simp only [MMat, matPB, Matrix.of_apply, PB, PBVal_nil, Matrix.one_apply, Prod.mk.injEq]
    by_cases hix : i = x
    · subst hix; simp [realLinToMat_id, Matrix.one_apply]
    · simp [hix, realLinToMat_zero]
  have hMMat_transpose : ∀ {w : Word}, w ∈ wordBallList t.nGen (2 * testRadius t) →
      (MMat w)ᵀ = MMat (wordInv w) := by
    intro w hw
    ext ⟨x, b⟩ ⟨i, a⟩
    simp only [Matrix.transpose_apply, MMat, Matrix.of_apply]
    rw [← Matrix.transpose_apply (matPB w i x), hmatPB_symm w i x]
    simp only [matPB, PB_rev hsw 𝒞 h𝒞 hcard G hw x i]
  have hMMat_mul_wh : ∀ {u v : Word},
      u ∈ wordBallList t.nGen (testRadius t) →
      v ∈ wordBallList t.nGen (testRadius t) →
      MMat u * MMat (wordMul (wordInv u) v) = MMat v := by
    intro u v hu hv
    ext ⟨i, a⟩ ⟨y, c⟩
    simp only [Matrix.mul_apply, MMat, Matrix.of_apply, Fintype.sum_prod_type]
    have h1 : ∀ x : Fin n, ∑ b : Fin ℓ, matPB u i x a b * matPB (wordMul (wordInv u) v) x y b c =
        realLinToMat (PB hsw 𝒞 h𝒞 hcard G u i x ∘ₗ
          PB hsw 𝒞 h𝒞 hcard G (wordMul (wordInv u) v) x y) a c := by
      intro x
      rw [realLinToMat_comp, Matrix.mul_apply]
    simp_rw [h1, ← Matrix.sum_apply, ← realLinToMat_sum,
      PB_mul_sum hsw 𝒞 h𝒞 hcard G hu hv i y]
    rfl
  have hMMat_orth_left : ∀ {w : Word}, w ∈ wordBallList t.nGen (2 * testRadius t) →
      (MMat w)ᵀ * MMat w = 1 := by
    intro w hw
    have hwinv := wordInv_mem_wordBallList hw
    ext ⟨x, a⟩ ⟨y, c⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, MMat, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    have hterm : ∀ i : Fin n,
        ∑ b : Fin ℓ, matPB w i x b a * matPB w i y b c =
        realLinToMat (PB hsw 𝒞 h𝒞 hcard G (wordInv w) x i ∘ₗ
          PB hsw 𝒞 h𝒞 hcard G (wordInv w) y i) a c := by
      intro i
      rw [realLinToMat_comp, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      have h1 : matPB w i x b a = matPB (wordInv w) x i a b := by
        rw [← Matrix.transpose_apply (matPB w i x), hmatPB_symm w i x]
        simp only [matPB, PB_rev hsw 𝒞 h𝒞 hcard G hw x i]
      have h2 : matPB w i y b c = matPB (wordInv w) y i b c := by
        simp only [matPB, PB_rev hsw 𝒞 h𝒞 hcard G hw y i]
      rw [h1, h2]
    simp_rw [hterm, ← Matrix.sum_apply, ← realLinToMat_sum]
    by_cases hxy : x = y
    · subst hxy
      have hcomp : ∀ i : Fin n,
          PB hsw 𝒞 h𝒞 hcard G (wordInv w) x i ∘ₗ PB hsw 𝒞 h𝒞 hcard G (wordInv w) x i =
          PB hsw 𝒞 h𝒞 hcard G w i x := by
        intro i
        rw [PB, PBVal, projOf_comp_projOf]
        refine (projOf_congr _ fun _ => and_self_iff).trans ?_
        exact (PB_rev hsw 𝒞 h𝒞 hcard G hw x i).symm
      simp_rw [hcomp, PB]
      rw [PBVal_sum_eq_id hsw 𝒞 h𝒞 hcard G (tagD t) hw x, realLinToMat_id, Matrix.one_apply]
      simp
    · have hcomp : ∀ i : Fin n,
          PB hsw 𝒞 h𝒞 hcard G (wordInv w) x i ∘ₗ PB hsw 𝒞 h𝒞 hcard G (wordInv w) y i = 0 := by
        intro i
        exact PBVal_comp_ne hsw 𝒞 h𝒞 hcard G (tagD t) hwinv hxy i
      simp_rw [hcomp]
      simp [hxy, realLinToMat_zero]
  have hMMat_orth_right : ∀ {w : Word}, w ∈ wordBallList t.nGen (2 * testRadius t) →
      MMat w * (MMat w)ᵀ = 1 := by
    intro w hw
    have hwinv := wordInv_mem_wordBallList hw
    have h := hMMat_orth_left hwinv
    rwa [hMMat_transpose hwinv, wordInv_wordInv, ← hMMat_transpose hw] at h
  -- Complexify M_w
  let MMatC : Word → Matrix (Fin n × Fin ℓ) (Fin n × Fin ℓ) ℂ := fun w =>
    (MMat w).map Complex.ofRealHom
  have hMMatC_conj : ∀ {w : Word}, w ∈ wordBallList t.nGen (2 * testRadius t) →
      (MMatC w)ᴴ = MMatC (wordInv w) := by
    intro w hw
    ext p q
    simp only [MMatC, Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
      Complex.ofRealHom_eq_coe, Complex.conj_ofReal]
    rw [← Matrix.transpose_apply (MMat w), hMMat_transpose hw]
  have hMMatC_unit_left : ∀ {w : Word}, w ∈ wordBallList t.nGen (2 * testRadius t) →
      (MMatC w)ᴴ * MMatC w = 1 := by
    intro w hw
    have h := congrArg (Matrix.map · Complex.ofRealHom) (hMMat_orth_left hw)
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h
    convert h using 2
    ext p q
    simp [MMatC, Matrix.conjTranspose_apply]
  have hMMatC_unit_right : ∀ {w : Word}, w ∈ wordBallList t.nGen (2 * testRadius t) →
      MMatC w * (MMatC w)ᴴ = 1 := by
    intro w hw
    have h := congrArg (Matrix.map · Complex.ofRealHom) (hMMat_orth_right hw)
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h
    convert h using 2
    ext p q
    simp [MMatC, Matrix.conjTranspose_apply]
  -- Unitary operators for each generator on EuclideanSpace ℂ (Fin n × Fin ℓ)
  have h12 : testRadius t ≤ 2 * testRadius t := by omega
  let U0 : Fin t.nGen → (EuclideanSpace ℂ (Fin n × Fin ℓ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n × Fin ℓ)) :=
    fun g =>
      have hg2 : [(g.val, false)] ∈ wordBallList t.nGen (2 * testRadius t) :=
        wordBallList_mono h12 (single_gen_mem_wordBallList t g false)
      unitaryOfMat (MMatC [(g.val, false)]) (hMMatC_unit_left hg2) (hMMatC_unit_right hg2)
  have hU0_word : ∀ {w : Word}, (hw : w ∈ wordBallList t.nGen (testRadius t)) →
      unitaryWord U0 w =
        unitaryOfMat (MMatC w)
          (hMMatC_unit_left (wordBallList_mono h12 hw))
          (hMMatC_unit_right (wordBallList_mono h12 hw)) := by
    intro w
    induction w with
    | nil =>
      intro _
      simp only [unitaryWord]
      have h1 : MMatC [] = 1 := by
        simpa [MMatC] using congrArg (Matrix.map · Complex.ofRealHom) hMMat_nil
      ext v i
      simp [unitaryOfMat_apply, h1]
    | cons l ws ih =>
      intro hw
      rcases l with ⟨g, inv⟩
      have hw' := (mem_wordBallList_iff _ _ _).mp hw
      have hg : g < t.nGen := hw'.2.2 (g, inv) (List.mem_cons_self ..)
      have hws : ws ∈ wordBallList t.nGen (testRadius t) := by
        rw [mem_wordBallList_iff]
        refine ⟨isReducedWord_tail hw'.1, ?_, fun x hx => hw'.2.2 x (List.mem_cons_of_mem _ hx)⟩
        have := hw'.2.1; simp at this; omega
      have hih := ih hws
      have hmul_real : MMat [(g, inv)] * MMat ws = MMat ((g, inv) :: ws) := by
        have hstep := hMMat_mul_wh (single_gen_mem_wordBallList t ⟨g, hg⟩ inv) hw
        have hred : wordMul (wordInv [(g, inv)]) ((g, inv) :: ws) = ws := by
          simpa [wordInv] using wordMul_inv_cons_of_reduced hw'.1
        rwa [hred] at hstep
      have hmul_C : MMatC [(g, inv)] * MMatC ws = MMatC ((g, inv) :: ws) := by
        have h := congrArg (Matrix.map · Complex.ofRealHom) hmul_real
        rwa [Matrix.map_mul] at h
      simp only [unitaryWord, hg, ↓reduceDIte, hih]
      cases inv
      · simp only [Bool.false_eq_true, ↓reduceIte, U0]
        rw [unitaryOfMat_trans]
        ext v p
        simp [unitaryOfMat_apply, hmul_C]
      · simp only [↓reduceIte, U0]
        rw [unitaryOfMat_symm, unitaryOfMat_trans]
        have hconj : (MMatC [(g, false)])ᴴ = MMatC [(g, true)] := by
          have hg2 := wordBallList_mono h12 (single_gen_mem_wordBallList t ⟨g, hg⟩ false)
          simpa [wordInv] using hMMatC_conj hg2
        ext v p
        simp [unitaryOfMat_apply, hconj, hmul_C]
  -- Orthonormal basis z0 of EuclideanSpace ℂ (Fin n × Fin ℓ) from singleTagB (tagD t) i
  let fibEquiv : (i : Fin n) → Fin ℓ ≃ ↥(codeFiber 𝒞 (singleTagB (tagD t) i) aSet0) := fun i =>
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe, codeFiber_card hsw 𝒞 h𝒞 hcard G (allowed_singleTagB (tagD t) i) aSet0])).symm
  let z0Vec : Fin n × Fin ℓ → EuclideanSpace ℂ (Fin n × Fin ℓ) := fun ⟨i, a⟩ =>
    WithLp.toLp 2 fun ⟨j, b⟩ => if j = i then ((G.vec (fibEquiv i a).1).ofLp b : ℂ) else 0
  have hz0_orth : Orthonormal ℂ z0Vec := by
    rw [orthonormal_iff_ite]
    intro ⟨i, a⟩ ⟨j, c⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [z0Vec, dotProduct, Fintype.sum_prod_type, Pi.star_apply, Complex.star_def]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, Complex.conj_ofReal, Prod.mk.injEq, true_and]
        have horth := (codeFiberONB hsw 𝒞 h𝒞 hcard G (allowed_singleTagB (tagD t) i) aSet0).orthonormal
        have hreal : inner ℝ (G.vec (fibEquiv i c).1) (G.vec (fibEquiv i a).1) =
            if c = a then 1 else 0 := by
          have h := (orthonormal_iff_ite.mp horth) (fibEquiv i c) (fibEquiv i a)
          simpa [Equiv.apply_eq_iff_eq] using h
        rw [EuclideanSpace.inner_eq_star_dotProduct] at hreal
        simp only [dotProduct, star_trivial] at hreal
        have hcast : (∑ b : Fin ℓ, ((G.vec (fibEquiv i c).1).ofLp b : ℂ) *
            ((G.vec (fibEquiv i a).1).ofLp b : ℂ)) =
            ((∑ b : Fin ℓ, (G.vec (fibEquiv i a).1).ofLp b *
              (G.vec (fibEquiv i c).1).ofLp b : ℝ) : ℂ) := by
          push_cast
          refine Finset.sum_congr rfl fun b _ => mul_comm _ _
        rw [hcast, hreal]
        by_cases hac : a = c <;> simp [hac, eq_comm]
      · intro k _ hki; simp [hki]
      · intro h; exact absurd (mem_univ i) h
    · simp only [Prod.mk.injEq, hij, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hki]
  have : Nonempty (Fin n × Fin ℓ) := ⟨⟨⟨0, by omega⟩, ⟨0, hℓ_pos⟩⟩⟩
  have hfin0 : Fintype.card (Fin n × Fin ℓ) =
      Module.finrank ℂ (EuclideanSpace ℂ (Fin n × Fin ℓ)) := by
    rw [finrank_euclideanSpace]
  let z0 : OrthonormalBasis (Fin n × Fin ℓ) ℂ (EuclideanSpace ℂ (Fin n × Fin ℓ)) :=
    (basisOfOrthonormalOfCardEqFinrank hz0_orth hfin0).toOrthonormalBasis
      (by simpa [coe_basisOfOrthonormalOfCardEqFinrank] using hz0_orth)
  have hz0_apply : ∀ k, z0 k = z0Vec k := fun k => by simp [z0]
  -- Verify PassesUnitaryModel for (z0, U0)
  have hpass0 : t.PassesUnitaryModel z0 U0 := by
    intro ⟨i, a⟩
    let X : ↥(codeFiber 𝒞 (singleTagB (tagD t) i) aSet0) := fibEquiv i a
    have hbal := full_code_record_balanced hsw 𝒞 h𝒞 hcard
    obtain ⟨σ, hm⟩ := exists_matched_perm (hbal X.1 (Finset.mem_filter.mp X.2).1)
    have hblock : ∀ {w : Word}, (hw : w ∈ wordBallList t.nGen (testRadius t)) →
        ∀ j b, (unitaryWord U0 w (z0 (i, a))).ofLp (j, b) =
          (((PB hsw 𝒞 h𝒞 hcard G w j i) (G.vec X.1)).ofLp b : ℂ) := by
      intro w hw j b
      rw [hU0_word hw, hz0_apply, unitaryOfMat_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · simp only [MMatC, MMat, Matrix.map_apply, Matrix.of_apply, z0Vec, ↓reduceIte]
        rw [realLinToMat_apply_vec (PB hsw 𝒞 h𝒞 hcard G w j i) (G.vec X.1) b]
        push_cast; rfl
      · intro k _ hki; simp [z0Vec, hki]
      · intro h; exact absurd (mem_univ i) h
    have hfix_iff : ∀ {w : Word}, (hw : w ∈ wordBallList t.nGen (testRadius t)) →
        (unitaryWord U0 w (z0 (i, a)) = z0 (i, a) ∨
          inner ℂ (unitaryWord U0 w (z0 (i, a))) (z0 (i, a)) = 0) ∧
        (unitaryWord U0 w (z0 (i, a)) = z0 (i, a) ↔
          ((X.1 i).L.atWord w).2.1 = .elem (tagD t)) := by
      intro w hw
      have hw2 : w ∈ wordBallList t.nGen (2 * testRadius t) := wordBallList_mono h12 hw
      have hdiag_val : PB hsw 𝒞 h𝒞 hcard G w i i (G.vec X.1) =
          if ((X.1 i).L.atWord w).2.1 = .elem (tagD t) then G.vec X.1 else 0 := by
        have h := projOf_apply_basis
          (codeFiberONB hsw 𝒞 h𝒞 hcard G (allowed_singleTagB (tagD t) i) aSet0)
          (fun Y => ((Y.1 i).L.atWord w).2.1 = .elem (tagD t)) X
        simpa [PB, PBVal] using h
      by_cases hmark : ((X.1 i).L.atWord w).2.1 = .elem (tagD t)
      · have hfix : unitaryWord U0 w (z0 (i, a)) = z0 (i, a) := by
          ext ⟨j, b⟩
          rw [hblock hw j b, hz0_apply]
          simp only [z0Vec]
          by_cases hji : j = i
          · subst hji; simp [hdiag_val, hmark]; rfl
          · simp only [hji, ↓reduceIte]
            have h0 : PB hsw 𝒞 h𝒞 hcard G w j i (G.vec X.1) = 0 := by
              have hcomp := PBVal_comp_ne hsw 𝒞 h𝒞 hcard G (tagD t) hw2 hji i
              have h1 : (PB hsw 𝒞 h𝒞 hcard G w j i ∘ₗ PB hsw 𝒞 h𝒞 hcard G w i i) (G.vec X.1) = 0 := by
                change (PBVal hsw 𝒞 h𝒞 hcard G (tagD t) w j i ∘ₗ
                  PBVal hsw 𝒞 h𝒞 hcard G (tagD t) w i i) (G.vec X.1) = 0
                rw [hcomp]; rfl
              simpa [LinearMap.comp_apply, hdiag_val, hmark] using h1
            simp [h0]
        exact ⟨Or.inl hfix, ⟨fun _ => hmark, fun _ => hfix⟩⟩
      · have horth_w : inner ℂ (unitaryWord U0 w (z0 (i, a))) (z0 (i, a)) = 0 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp only [dotProduct, Fintype.sum_prod_type]
          refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun b _ => ?_
          by_cases hji : j = i
          · rw [hji, Pi.star_apply, hblock hw i b, hdiag_val]
            simp [hmark]
          · rw [hz0_apply]
            simp [z0Vec, hji]
        have hne_w : unitaryWord U0 w (z0 (i, a)) ≠ z0 (i, a) := by
          intro heq
          rw [heq, inner_self_eq_norm_sq_to_K, z0.orthonormal.1 (i, a)] at horth_w
          norm_num at horth_w
        exact ⟨Or.inr horth_w, ⟨fun h => absurd h hne_w, fun h => absurd h hmark⟩⟩
    constructor
    · intro w hw
      exact (hfix_iff (testedWord_mem_wordBallList ht hw)).1
    · have hroot := (X.1 i).L.root_pass
      have h16 : testRadius t ≤ 6 * testRadius t + 1 := by omega
      have hmap : ∀ (inst : ∀ w, Decidable (unitaryWord U0 w (z0 (i, a)) = z0 (i, a))),
          t.testedWords.map (fun w => @decide _ (inst w)) =
          t.testedWords.map (fun w =>
            if hw : w ∈ wordBallList t.nGen (6 * testRadius t + 1)
            then decide (((X.1 i).L.label ⟨w, hw⟩).1 =
              ((X.1 i).L.label ⟨[], nil_mem_wordBallList _ _⟩).1)
            else false) := by
        intro inst
        refine List.map_congr_left fun w hw => ?_
        have hwh : w ∈ wordBallList t.nGen (testRadius t) := testedWord_mem_wordBallList ht hw
        have hw61 : w ∈ wordBallList t.nGen (6 * testRadius t + 1) := wordBallList_mono h16 hwh
        have hw6 : w ∈ wordBallList t.nGen (6 * testRadius t) :=
          wordBallList_mono (by omega) hwh
        simp only [hw61, ↓reduceDIte]
        have hiff : unitaryWord U0 w (z0 (i, a)) = z0 (i, a) ↔
            ((X.1 i).L.label ⟨w, hw61⟩).1 = ((X.1 i).L.label ⟨[], nil_mem_wordBallList _ _⟩).1 := by
          rw [(hfix_iff hwh).2]
          constructor
          · intro htag
            have hact : actWord σ i w = i := by
              have h2 := singleTagB_atWord_iff 𝒞 X.2 hm (wordBallList_mono h12 hwh) i |>.mp htag
              exact (actWord_eq_iff_wordInv σ i i w).mpr h2.symm
            have heq := matched_atWord_eq hm hw6 i
            rw [hact] at heq
            have hcol := congrArg Prod.fst heq
            simpa [LogicalLetter.atWord, hw61, nil_mem_wordBallList] using hcol
          · intro hcol
            have htag := (X.1 i).L.eq_color_tag ⟨w, hw61⟩ ⟨[], nil_mem_wordBallList _ _⟩ hcol
            have hXτ := congrFun (Finset.mem_filter.mp X.2).2.1 i
            have hval : ((X.1 i).L.atWord w).2 = singleTagB (tagD t) i i := by
              simpa [LogicalLetter.atWord, hw61, LogicalLetter.centralTag] using htag.trans hXτ
            simp [hval, singleTagB]
        by_cases h1 : unitaryWord U0 w (z0 (i, a)) = z0 (i, a)
        · simp [h1, hiff.mp h1]
        · simp [h1, mt hiff.mpr h1]
      exact (congrArg t.eval (hmap _)).trans hroot
  -- Reindex from Fin n × Fin ℓ to Fin (n * ℓ)
  let e : Fin n × Fin ℓ ≃ Fin (n * ℓ) := finProdFinEquiv
  let iso : EuclideanSpace ℂ (Fin n × Fin ℓ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n * ℓ)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  let z : OrthonormalBasis (Fin (n * ℓ)) ℂ (EuclideanSpace ℂ (Fin (n * ℓ))) :=
    (z0.reindex e).map iso
  let U : Fin t.nGen → (EuclideanSpace ℂ (Fin (n * ℓ)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n * ℓ))) :=
    fun g => iso.symm.trans ((U0 g).trans iso)
  have hU_word : ∀ w : Word, unitaryWord U w = iso.symm.trans ((unitaryWord U0 w).trans iso) := by
    intro w
    induction w with
    | nil =>
      ext v k; simp [unitaryWord]
    | cons l ws ih =>
      rcases l with ⟨g, inv⟩
      ext v k
      simp only [unitaryWord, ih, LinearIsometryEquiv.trans_apply]
      by_cases hg : g < t.nGen
      · cases inv <;> simp [U, hg]
      · simp [hg]
  refine ⟨n * ℓ, Nat.mul_pos (by omega) hℓ_pos, z, U, ?_⟩
  intro k
  have hz_k : z k = iso (z0 (e.symm k)) := by
    simp [z, OrthonormalBasis.map_apply, OrthonormalBasis.reindex_apply]
  have hU_apply : ∀ w : Word, unitaryWord U w (z k) = iso (unitaryWord U0 w (z0 (e.symm k))) := by
    intro w
    rw [hU_word w, hz_k]
    simp
  have hfix_eq : ∀ w : Word,
      (unitaryWord U w (z k) = z k) ↔ (unitaryWord U0 w (z0 (e.symm k)) = z0 (e.symm k)) := by
    intro w
    rw [hU_apply w, hz_k]
    exact iso.injective.eq_iff
  obtain ⟨hcases, heval⟩ := hpass0 (e.symm k)
  constructor
  · intro w hw
    rcases hcases w hw with hfix | horth
    · exact Or.inl ((hfix_eq w).mpr hfix)
    · right
      rw [hU_apply w, hz_k, iso.inner_map_map]
      exact horth
  · have hmap : ∀ (inst1 : ∀ w, Decidable (unitaryWord U w (z k) = z k))
        (inst2 : ∀ w, Decidable (unitaryWord U0 w (z0 (e.symm k)) = z0 (e.symm k))),
        t.testedWords.map (fun w => @decide _ (inst1 w)) =
        t.testedWords.map (fun w => @decide _ (inst2 w)) := by
      intro inst1 inst2
      refine List.map_congr_left fun w _ => ?_
      by_cases h1 : unitaryWord U w (z k) = z k
      · simp [h1, (hfix_eq w).mp h1]
      · simp [h1, mt (hfix_eq w).mpr h1]
    exact (congrArg t.eval (hmap _ _)).trans heval

end
end ShannonAttain.Converse
