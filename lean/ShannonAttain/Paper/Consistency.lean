-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Defs.Core
public import ShannonAttain.Proofs.Codes
public import ShannonAttain.Proofs.Capacity
public import Mathlib.Analysis.Matrix.Order

/-!
# Consistency witnesses for the public definitions and theorem hypotheses of the paper

Constructs explicit complete inhabitants for every public input/output predicate appearing in
Theorem 1 (`HaltsOnEmpty`, `PromiseInstance C` for all `C ≥ 2`), Lemma 2 (`PermTestData.Valid`,
`HasPerfectAction`, `HasUnitaryModel`), Lemma 3 (`SwitchData.Valid 1`), Lemma 5
(`X = E_2, Y = K_1, l = 2, n = 1`), and Proposition 6 (`0 < nV`, `1 ≤ Q`, fitting ranks over
`𝔽_41` and `𝔽_83`).
-/

@[expose] public section

namespace ShannonAttain.Consistency

open Finset Matrix

/-- Witness 1: `Nat.Partrec.Code.zero` halts on empty input (`HaltsOnEmpty`). -/
theorem witness_halts_zero : HaltsOnEmpty Nat.Partrec.Code.zero := by
  exact trivial

/-- Witness 2: a trivial valid `PermTestData` with 1 generator `g_0` requiring `g_0` to return
(`testedWords = [[(0, false)]]`, `clauses = [[(0, true)]]`) is valid, has a 1-point perfect
right action, and has a 1-dimensional complex unitary model. -/
def trivialPermTest : PermTestData where
  nGen := 1
  testedWords := [[(0, false)]]
  clauses := [[(0, true)]]

theorem witness_permTest_valid : trivialPermTest.Valid := by
  intro w hw
  simp only [trivialPermTest, List.mem_singleton] at hw
  subst hw
  refine ⟨trivial, ?_⟩
  intro l hl
  simp only [List.mem_singleton] at hl
  subst hl
  decide

theorem witness_permTest_perfectAction : trivialPermTest.HasPerfectAction 1 := by
  refine ⟨by omega, fun _ => Equiv.refl _, fun i => ?_⟩
  simp [trivialPermTest, PermTestData.eval, actWord]

theorem witness_permTest_unitaryModel : trivialPermTest.HasUnitaryModel := by
  refine ⟨1, by omega, EuclideanSpace.basisFun (Fin 1) ℂ,
    fun _ => LinearIsometryEquiv.refl ℂ _, fun k => ?_⟩
  refine ⟨fun w hw => ?_, ?_⟩
  · simp only [trivialPermTest, List.mem_singleton] at hw
    subst hw
    left
    simp [unitaryWord]
  · simp [trivialPermTest, PermTestData.eval, unitaryWord]

/-- Witness 3: `SwitchData.Valid 1` inhabited by `R = 1` and all ten `1 × 1` identity matrices. -/
def trivialSwitchData : SwitchData where
  R := 1
  out41 := [[1]]
  inc41 := [[1]]
  out53 := [[1]]
  inc53 := [[1]]
  out71 := [[1]]
  inc71 := [[1]]
  out83 := [[1]]
  inc83 := [[1]]
  outQ := [[(1, 1)]]
  incQ := [[(1, 1)]]

theorem witness_switchData_valid : trivialSwitchData.Valid 1 := by
  have h1p : ∀ (p : ℕ) [Fact p.Prime],
      (MatData.toPairMatrix p 1 1 [[1]]).IsSymm ∧
      (∀ x, MatData.toPairMatrix p 1 1 [[1]] x x = 1) ∧
      (MatData.toPairMatrix p 1 1 [[1]]).rank ≤ 1 := by
    intro p _
    refine ⟨?_, ?_, ?_⟩
    · apply Matrix.IsSymm.ext; intro x y
      have hx : x = (0, 0) := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      have hy : y = (0, 0) := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      subst hx; subst hy; rfl
    · intro x
      have hx : x = (0, 0) := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      subst hx; simp [MatData.toPairMatrix]
    · exact (Matrix.rank_le_card_width _).trans (by simp)
  have h1R : let M : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ :=
        (toPairRatMatrix 1 1 [[(1, 1)]]).map Rat.cast
      M.IsSymm ∧ (∀ x, M x x = 1) ∧ M.rank ≤ 1 ∧ M.PosSemidef := by
    intro M
    have hMeq : M = 1 := by
      ext x y
      have hx : x = (0, 0) := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      have hy : y = (0, 0) := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      subst hx; subst hy; simp [M, toPairRatMatrix]
    rw [hMeq]
    refine ⟨Matrix.isSymm_one, fun x => Matrix.one_apply_eq x,
      (Matrix.rank_le_card_width _).trans (by simp), Matrix.PosSemidef.one⟩
  refine ⟨by decide,
    (h1p 41).1, (h1p 41).1, (h1p 53).1, (h1p 53).1,
    (h1p 71).1, (h1p 71).1, (h1p 83).1, (h1p 83).1,
    h1R.1, h1R.1,
    fun x => ⟨(h1p 41).2.1 x, (h1p 41).2.1 x, (h1p 53).2.1 x, (h1p 53).2.1 x,
              (h1p 71).2.1 x, (h1p 71).2.1 x, (h1p 83).2.1 x, (h1p 83).2.1 x,
              h1R.2.1 x, h1R.2.1 x⟩,
    Nat.mul_le_mul (h1p 41).2.2 (h1p 41).2.2,
    Nat.mul_le_mul (h1p 53).2.2 (h1p 53).2.2,
    Nat.mul_le_mul (h1p 71).2.2 (h1p 71).2.2,
    Nat.mul_le_mul (h1p 83).2.2 (h1p 83).2.2,
    Nat.mul_le_mul h1R.2.2.1 h1R.2.2.1,
    h1R.2.2.2, h1R.2.2.2,
    fun _ _ _ x y _ _ => by
      have hx2 : x.2.val < 1 := x.2.isLt
      have hy2 : y.2.val < 1 := y.2.isLt
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)),
    fun _ _ r r' _ _ => by
      have hr : r.val < 1 := r.isLt
      have hr' : r'.val < 1 := r'.isLt
      exact Fin.ext (by omega)⟩

/-- Witness 4: non-degenerate Lemma 5 premises (`X = E_2`, `Y = K_1`, `l = 2`, `n = 1`, code of
size `2` on `X ∨ Y`). -/
theorem witness_lemma5_input :
    FitRankLE (ZMod 41) (⊥ : SimpleGraph (Fin 2)) 2 ∧
    (∃ M : Matrix Unit Unit (ZMod 41), IsFitting (⊥ : SimpleGraph Unit) M ∧ M.rank < 2) ∧
    ∃ S : Finset (Fin 1 → Fin 2 ⊕ Unit),
      IsCode (joinGraph (⊥ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph Unit)) 1 (S : Set _) ∧
      S.card = 2 ^ 1 := by
  refine ⟨⟨1, ⟨fun x => Matrix.one_apply_eq x,
      fun x y h => Matrix.one_apply_ne (fun hxy => h (Or.inl hxy))⟩,
      (Matrix.rank_le_card_width _).trans (by simp)⟩,
    ⟨1, ⟨fun x => Matrix.one_apply_eq x, fun x y h => absurd (Or.inl (Subsingleton.elim x y)) h⟩,
      (Matrix.rank_le_card_width _).trans_lt (by simp)⟩,
    {fun _ => Sum.inl 0, fun _ => Sum.inl 1}, ?_, ?_⟩
  · intro X hX Y hY hXY
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hX hY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    · exact absurd rfl hXY
    · exact ⟨0, by simp [Confusable, joinGraph]⟩
    · exact ⟨0, by simp [Confusable, joinGraph]⟩
    · exact absurd rfl hXY
  · rw [Finset.card_pair]
    · norm_num
    · intro h
      have := congrFun h 0
      simp at this

/-- Witness 5: the 1-vertex graph `K_1` encoded as `GraphData` with `MatData = [[1]]` satisfies
the inputs of Proposition 6 (`0 < nV`, `1 ≤ Q`, `IsFitting`, `rank ≤ Q` over `𝔽_41` and `𝔽_83`). -/
def singletonGraphData : GraphData := ⟨1, []⟩
def singletonMatData : MatData := [[1]]

theorem witness_prop6_input :
    0 < singletonGraphData.nV ∧ 1 ≤ (5 : ℕ) ∧
    IsFitting singletonGraphData.toGraph (singletonMatData.toMatrix 41 1) ∧
    (singletonMatData.toMatrix 41 1).rank ≤ 5 ∧
    IsFitting singletonGraphData.toGraph (singletonMatData.toMatrix 83 1) ∧
    (singletonMatData.toMatrix 83 1).rank ≤ 5 := by
  have hfit : ∀ (p : ℕ) [Fact p.Prime],
      IsFitting singletonGraphData.toGraph (singletonMatData.toMatrix p 1) ∧
      (singletonMatData.toMatrix p 1).rank ≤ 5 := by
    intro p _
    refine ⟨⟨fun x => ?_, fun x y h => ?_⟩, ?_⟩
    · fin_cases x; simp [singletonMatData, MatData.toMatrix]; rfl
    · have hx : x.val < 1 := x.isLt
      have hy : y.val < 1 := y.isLt
      exact absurd (Or.inl (Fin.ext (by omega))) h
    · exact (Matrix.rank_le_card_width _).trans (by simp)
  exact ⟨by decide, by decide, (hfit 41).1, (hfit 41).2, (hfit 83).1, (hfit 83).2⟩

/-- Witness 6: full `PromiseInstance C` inhabitant for every `C ≥ 2` — the 6-vertex star
`E_5 ∨ K_1` with `Q = 5` and explicit rank-5 `𝔽_41` fitting matrix. -/
def star5GraphData : GraphData :=
  ⟨6, [(0, 5), (1, 5), (2, 5), (3, 5), (4, 5)]⟩

def star5MatData : MatData :=
  [ [1, 0, 0, 0, 0, 1],
    [0, 1, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0],
    [0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 1, 0],
    [1, 0, 0, 0, 0, 1] ]

theorem witness_star5_promise (C : ℕ) (hC : 2 ≤ C) :
    PromiseInstance C (star5GraphData, 5, star5MatData) := by
  have hconn : star5GraphData.toGraph.Connected := by
    have : Nonempty (Fin star5GraphData.nV) := ⟨⟨0, by decide⟩⟩
    refine ⟨fun u v => ?_⟩
    have h5 : ∀ x : Fin 6, star5GraphData.toGraph.Reachable x ⟨5, by decide⟩ := by
      intro x
      fin_cases x
      · exact SimpleGraph.Adj.reachable ⟨(fun h => by cases h), Or.inl (by decide)⟩
      · exact SimpleGraph.Adj.reachable ⟨(fun h => by cases h), Or.inl (by decide)⟩
      · exact SimpleGraph.Adj.reachable ⟨(fun h => by cases h), Or.inl (by decide)⟩
      · exact SimpleGraph.Adj.reachable ⟨(fun h => by cases h), Or.inl (by decide)⟩
      · exact SimpleGraph.Adj.reachable ⟨(fun h => by cases h), Or.inl (by decide)⟩
      · exact SimpleGraph.Reachable.refl _
    exact (h5 u).trans (h5 v).symm
  let M : Matrix (Fin 6) (Fin 6) (ZMod 41) := star5MatData.toMatrix 41 6
  have hfit : IsFitting star5GraphData.toGraph M := by
    refine ⟨fun x => ?_, fun x y hnc => ?_⟩
    · fin_cases x <;> decide
    · fin_cases x <;> fin_cases y <;>
        first
        | exact absurd (Or.inl rfl) hnc
        | exact absurd (Or.inr ⟨by decide, Or.inl (by decide)⟩) hnc
        | exact absurd (Or.inr ⟨by decide, Or.inr (by decide)⟩) hnc
        | decide
  have hrank_le : M.rank ≤ 5 := by
    let p : Fin 6 → Fin 5 := fun x => if h : x.val < 5 then ⟨x.val, h⟩ else ⟨0, by omega⟩
    have hM : M = (1 : Matrix (Fin 5) (Fin 5) (ZMod 41)).submatrix p p := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [M, p, star5MatData, MatData.toMatrix, Matrix.one_apply]
    rw [hM]
    exact (Matrix.rank_submatrix_le _ _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))
  have hfit5 : FitRankLE (ZMod 41) star5GraphData.toGraph 5 := ⟨M, hfit, hrank_le⟩
  have halpha : ∀ n : ℕ, alpha star5GraphData.toGraph n = 5 ^ n := by
    intro n
    apply le_antisymm
    · exact hfit5.bound n
    · let f : (Fin n → Fin 5) → Fin n → Fin 6 := fun w i => ⟨(w i).val, by omega⟩
      have hf : Separates star5GraphData.toGraph f := by
        intro u v huv
        ext i
        rcases huv i with heq | hadj
        · exact show (f u i).val = (f v i).val from congrArg Fin.val heq
        · have hu : (u i).val < 5 := (u i).isLt
          have hv : (v i).val < 5 := (v i).isLt
          rcases hadj.2 with hmem | hmem <;>
            simp [star5GraphData, f] at hmem <;> omega
      simpa using hf.le_alpha
  have hbounds : ∀ n, 1 ≤ n →
      (1 - ((C : ℝ) ^ n)⁻¹) * (5 : ℝ) ^ n ≤ (alpha star5GraphData.toGraph n : ℝ) ∧
      alpha star5GraphData.toGraph n ≤ 5 ^ n := by
    intro n _
    rw [halpha n]
    refine ⟨?_, le_rfl⟩
    push_cast
    have hpos : (0 : ℝ) ≤ (5 : ℝ) ^ n := by positivity
    have hinv : (0 : ℝ) ≤ ((C : ℝ) ^ n)⁻¹ := by positivity
    nlinarith
  have htheta : theta star5GraphData.toGraph = (5 : ℝ) :=
    sec6_theta_eq_of_bounds_proved star5GraphData.toGraph 5 C hC hbounds
  have hrank_eq : M.rank = 5 := by
    have hge := sec1_theta_le_rank_proved star5GraphData.toGraph M hfit
    rw [htheta] at hge
    exact le_antisymm hrank_le (by exact_mod_cast hge)
  refine ⟨hconn, le_rfl, hfit, hrank_eq, htheta, fun n _ => ?_⟩
  rw [halpha n]
  push_cast
  rw [div_self (by positivity : (5 : ℝ) ^ n ≠ 0), sub_self]
  exact ⟨le_rfl, by positivity⟩

end ShannonAttain.Consistency
