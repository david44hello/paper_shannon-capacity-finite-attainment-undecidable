-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Defs.Core
public import MIPRE.TailoredGameValue
public import Mathlib.Computability.Primrec.List
public import MIPRE.Tactics

/-!
# Translation from tailored games to finite permutation tests (Lemma 2)

Defines `tailoredToPermTest : TailoredGameData → PermTestData`, proves it is primitive recursive
(hence `Computable`) and produces valid (`PermTestData.Valid`) permutation tests, and provides
semantic characterizations of `freeReduce`, `ofSymClauses`, and the Rules 1–3 clauses.
-/

@[expose] public section

namespace ShannonAttain.Lemma2

open HaltingGameValue TailoredGameValue

/-! ## Small list helpers -/

theorem list_getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [List.flatMap_cons, List.sum_append, ih]

/-! ## Free reduction properties -/

/-- Single stack step of `freeReduceAux`. -/
def freeReduceStep (acc : Word) (x : ℕ × Bool) : Word :=
  match acc with
  | (g', b') :: rest =>
      if x.1 = g' ∧ x.2 = !b' then rest
      else x :: (g', b') :: rest
  | [] => [x]

theorem freeReduceAux_eq_foldl : ∀ (ws acc : Word),
    freeReduceAux ws acc = (ws.foldl freeReduceStep acc).reverse
  | [], _ => rfl
  | (g, b) :: ws, [] => by
      simp [freeReduceAux, freeReduceStep, freeReduceAux_eq_foldl]
  | (g, b) :: ws, (g', b') :: acc => by
      simp only [freeReduceAux, List.foldl_cons, freeReduceStep]
      split_ifs <;> exact freeReduceAux_eq_foldl _ _

theorem freeReduce_eq_foldl (w : Word) :
    freeReduce w = (w.foldl freeReduceStep []).reverse :=
  freeReduceAux_eq_foldl w []

theorem primrec_freeReduceStep : Primrec₂ freeReduceStep := by
  have hcond : PrimrecPred (fun q : (Word × (ℕ × Bool)) × ((ℕ × Bool) × Word) =>
      q.1.2.1 = q.2.1.1 ∧ q.1.2.2 = !q.2.1.2) :=
    (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))).and
    (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.not.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
  have hcons : Primrec₂ (fun (p : Word × (ℕ × Bool)) (r : (ℕ × Bool) × Word) =>
      if p.2.1 = r.1.1 ∧ p.2.2 = !r.1.2 then r.2 else p.2 :: r.1 :: r.2) :=
    (Primrec.ite hcond (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp Primrec.snd)))).to₂
  let h := Primrec.list_casesOn (f := fun p : Word × (ℕ × Bool) => p.1) Primrec.fst
    (Primrec.list_cons.comp Primrec.snd (Primrec.const ([] : Word))) hcons
  exact h.to₂.of_eq fun acc x => by
    cases acc with
    | nil => rfl
    | cons hd tl =>
        rcases hd with ⟨g', b'⟩
        rfl

theorem primrec_freeReduce : Primrec freeReduce := by
  have hstep : Primrec₂ (fun (_ : Word) (p : Word × (ℕ × Bool)) => freeReduceStep p.1 p.2) :=
    (primrec_freeReduceStep.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂
  refine (Primrec.list_reverse.comp
    (Primrec.list_foldl Primrec.id (Primrec.const ([] : Word)) hstep)).of_eq fun w => ?_
  exact (freeReduce_eq_foldl w).symm

theorem isReducedWord_cons_cons {x y : ℕ × Bool} {ws : Word} :
    IsReducedWord (x :: y :: ws) ↔ ¬ (x.1 = y.1 ∧ x.2 = !y.2) ∧ IsReducedWord (y :: ws) := by
  rcases x with ⟨g, b⟩
  rcases y with ⟨g', b'⟩
  rfl

theorem isReducedWord_tail {x : ℕ × Bool} {ws : Word} (h : IsReducedWord (x :: ws)) :
    IsReducedWord ws := by
  cases ws with
  | nil => trivial
  | cons y ys => exact (isReducedWord_cons_cons.mp h).2

theorem isReducedWord_append_singleton {ws : Word} {x : ℕ × Bool}
    (hws : IsReducedWord ws)
    (hlast : ∀ y, ws.getLast? = some y → ¬ (y.1 = x.1 ∧ y.2 = !x.2)) :
    IsReducedWord (ws ++ [x]) := by
  induction ws with
  | nil => trivial
  | cons a tl ih =>
      cases tl with
      | nil =>
          simp only [List.cons_append, List.nil_append, isReducedWord_cons_cons]
          refine ⟨hlast a (by simp), trivial⟩
      | cons b rest =>
          simp only [List.cons_append, isReducedWord_cons_cons] at hws ⊢
          refine ⟨hws.1, ih hws.2 ?_⟩
          intro y hy
          exact hlast y (by simpa using hy)

theorem isReducedWord_reverse : ∀ {ws : Word}, IsReducedWord ws → IsReducedWord ws.reverse
  | [], _ => trivial
  | [x], _ => trivial
  | (g, b) :: (g', b') :: ws, h => by
      have h1 : ¬ (g = g' ∧ b = !b') := h.1
      have h2 : IsReducedWord ((g', b') :: ws).reverse := isReducedWord_reverse h.2
      rw [List.reverse_cons]
      refine isReducedWord_append_singleton h2 ?_
      intro y hy
      rw [List.reverse_cons, List.getLast?_concat] at hy
      injection hy with hy
      subst hy
      intro ⟨heq, hneg⟩
      apply h1
      refine ⟨heq.symm, ?_⟩
      cases b <;> cases b' <;> simp_all

theorem isReducedWord_freeReduceAux : ∀ (ws acc : Word),
    IsReducedWord acc → IsReducedWord (freeReduceAux ws acc)
  | [], acc, hacc => isReducedWord_reverse hacc
  | (g, b) :: ws, [], _ => isReducedWord_freeReduceAux ws [(g, b)] trivial
  | (g, b) :: ws, (g', b') :: acc, hacc => by
      simp only [freeReduceAux]
      split_ifs with h
      · exact isReducedWord_freeReduceAux ws acc (isReducedWord_tail hacc)
      · exact isReducedWord_freeReduceAux ws ((g, b) :: (g', b') :: acc) ⟨h, hacc⟩

theorem isReducedWord_freeReduce (w : Word) : IsReducedWord (freeReduce w) :=
  isReducedWord_freeReduceAux w [] trivial

theorem mem_freeReduceAux : ∀ (ws acc : Word) {l : ℕ × Bool},
    l ∈ freeReduceAux ws acc → l ∈ ws ∨ l ∈ acc
  | [], acc, l, hl => Or.inr (List.mem_reverse.mp hl)
  | (g, b) :: ws, [], l, hl => by
      rcases mem_freeReduceAux ws [(g, b)] hl with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · simp only [List.mem_singleton] at h
        exact Or.inl (h ▸ List.mem_cons_self)
  | (g, b) :: ws, (g', b') :: acc, l, hl => by
      simp only [freeReduceAux] at hl
      split_ifs at hl
      · rcases mem_freeReduceAux ws acc hl with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rcases mem_freeReduceAux ws ((g, b) :: (g', b') :: acc) hl with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · rcases List.mem_cons.mp h with rfl | h'
          · exact Or.inl List.mem_cons_self
          · exact Or.inr h'

theorem mem_freeReduce {w : Word} {l : ℕ × Bool} (hl : l ∈ freeReduce w) : l ∈ w := by
  rcases mem_freeReduceAux w [] hl with h | h
  · exact h
  · cases h

theorem isReducedWord_map_false : ∀ (gs : List ℕ), IsReducedWord (gs.map fun s => (s, false))
  | [] => trivial
  | [_] => trivial
  | _ :: _ :: gs => ⟨by simp, isReducedWord_map_false (_ :: gs)⟩

/-! ## Action and unitary evaluation on words -/

theorem actWord_append {N nGen : ℕ} (act : Fin nGen → Equiv.Perm (Fin N)) (i : Fin N)
    (u v : Word) :
    actWord act i (u ++ v) = actWord act (actWord act i u) v := by
  induction u generalizing i with
  | nil => rfl
  | cons x xs ih =>
      rcases x with ⟨g, inv⟩
      exact ih _

theorem actWord_cancel {N nGen : ℕ} (act : Fin nGen → Equiv.Perm (Fin N)) (i : Fin N)
    (g : ℕ) (b : Bool) :
    actWord act i [(g, b), (g, !b)] = i := by
  by_cases h : g < nGen
  · cases b <;> simp [actWord, h]
  · cases b <;> simp [actWord, h]

theorem actWord_freeReduceAux {N nGen : ℕ} (act : Fin nGen → Equiv.Perm (Fin N)) :
    ∀ (ws acc : Word) (i : Fin N),
      actWord act i (freeReduceAux ws acc) = actWord act i (acc.reverse ++ ws)
  | [], acc, i => by simp [freeReduceAux]
  | (g, b) :: ws, [], i => by
      simp [freeReduceAux, actWord_freeReduceAux]
  | (g, b) :: ws, (g', b') :: acc, i => by
      simp only [freeReduceAux]
      split_ifs with h
      · rw [actWord_freeReduceAux]
        rcases h with ⟨rfl, rfl⟩
        have hsplit : ((g, b') :: acc).reverse ++ (g, !b') :: ws =
            acc.reverse ++ ([(g, b'), (g, !b')] ++ ws) := by
          simp [List.reverse_cons, List.append_assoc]
        rw [hsplit]
        simp only [actWord_append, actWord_cancel]
      · rw [actWord_freeReduceAux]
        simp [List.reverse_cons, List.append_assoc]

theorem actWord_freeReduce {N nGen : ℕ} (act : Fin nGen → Equiv.Perm (Fin N))
    (i : Fin N) (w : Word) :
    actWord act i (freeReduce w) = actWord act i w := by
  simpa [freeReduce] using actWord_freeReduceAux act w [] i

theorem unitaryWord_append {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {nGen : ℕ} (U : Fin nGen → (H ≃ₗᵢ[ℂ] H)) (u v : Word) :
    unitaryWord U (u ++ v) = (unitaryWord U v).trans (unitaryWord U u) := by
  induction u with
  | nil =>
      ext x
      simp [unitaryWord]
  | cons x xs ih =>
      rcases x with ⟨g, inv⟩
      ext v0
      simp only [List.cons_append, unitaryWord, ih, LinearIsometryEquiv.trans_apply]

theorem unitaryWord_cancel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {nGen : ℕ} (U : Fin nGen → (H ≃ₗᵢ[ℂ] H)) (g : ℕ) (b : Bool) :
    unitaryWord U [(g, b), (g, !b)] = LinearIsometryEquiv.refl ℂ H := by
  ext v
  by_cases h : g < nGen
  · cases b <;> simp [unitaryWord, h]
  · cases b <;> simp [unitaryWord, h]

theorem unitaryWord_freeReduceAux {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {nGen : ℕ} (U : Fin nGen → (H ≃ₗᵢ[ℂ] H)) :
    ∀ (ws acc : Word),
      unitaryWord U (freeReduceAux ws acc) = unitaryWord U (acc.reverse ++ ws)
  | [], acc => by simp [freeReduceAux]
  | (g, b) :: ws, [] => by
      simp [freeReduceAux, unitaryWord_freeReduceAux]
  | (g, b) :: ws, (g', b') :: acc => by
      simp only [freeReduceAux]
      split_ifs with h
      · rw [unitaryWord_freeReduceAux]
        rcases h with ⟨rfl, rfl⟩
        have hsplit : ((g, b') :: acc).reverse ++ (g, !b') :: ws =
            acc.reverse ++ ([(g, b'), (g, !b')] ++ ws) := by
          simp [List.reverse_cons, List.append_assoc]
        rw [hsplit, unitaryWord_append, unitaryWord_append, unitaryWord_append,
            unitaryWord_cancel]
        ext v
        simp
      · rw [unitaryWord_freeReduceAux]
        simp [List.reverse_cons, List.append_assoc]

theorem unitaryWord_freeReduce {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {nGen : ℕ} (U : Fin nGen → (H ≃ₗᵢ[ℂ] H)) (w : Word) :
    unitaryWord U (freeReduce w) = unitaryWord U w := by
  simpa [freeReduce] using unitaryWord_freeReduceAux U w []

/-! ## Symbolic CNF compilation (`ofSymClauses`) -/

/-- Compile a list of symbolic clauses (disjunctions of `(word, expectedBit)`) into a
`PermTestData` by listing all words and referencing each word via `List.idxOf`. -/
def ofSymClauses (nGen : ℕ) (symClauses : List (List (Word × Bool))) : PermTestData :=
  let words := symClauses.flatMap (List.map Prod.fst)
  ⟨nGen, words, symClauses.map (List.map fun lit => (words.idxOf lit.1, lit.2))⟩

theorem mem_testedWords_ofSymClauses (nGen : ℕ) (symClauses : List (List (Word × Bool)))
    (w : Word) :
    w ∈ (ofSymClauses nGen symClauses).testedWords ↔ ∃ c ∈ symClauses, ∃ b, (w, b) ∈ c := by
  simp only [ofSymClauses, List.mem_flatMap, List.mem_map, Prod.exists]
  constructor
  · rintro ⟨c, hc, w', b, hmem, rfl⟩
    exact ⟨c, hc, b, hmem⟩
  · rintro ⟨c, hc, b, hmem⟩
    exact ⟨c, hc, w, b, hmem, rfl⟩

theorem eval_ofSymClauses (nGen : ℕ) (symClauses : List (List (Word × Bool)))
    (P : Word → Bool) :
    (ofSymClauses nGen symClauses).eval ((ofSymClauses nGen symClauses).testedWords.map P) = true ↔
      ∀ c ∈ symClauses, ∃ lit ∈ c, P lit.1 = lit.2 := by
  simp only [PermTestData.eval, ofSymClauses, List.all_eq_true, List.any_eq_true]
  set words := symClauses.flatMap (List.map Prod.fst)
  constructor
  · intro h c hc
    have hcl : c.map (fun lit => (words.idxOf lit.1, lit.2)) ∈
        symClauses.map (List.map fun lit => (words.idxOf lit.1, lit.2)) :=
      List.mem_map.mpr ⟨c, hc, rfl⟩
    obtain ⟨lit', hlit', hbeq⟩ := h _ hcl
    rcases List.mem_map.mp hlit' with ⟨lit, hlit, rfl⟩
    have hmem : lit.1 ∈ words :=
      List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨lit, hlit, rfl⟩⟩
    have hlt : words.idxOf lit.1 < words.length := List.idxOf_lt_length_of_mem hmem
    have hget : (words.map P).getD (words.idxOf lit.1) false = P lit.1 := by
      rw [list_getD_eq_getElem _ _ _ (by simpa using hlt)]
      simp [List.getElem_idxOf]
    rw [hget] at hbeq
    exact ⟨lit, hlit, beq_iff_eq.mp hbeq⟩
  · intro h cl hcl
    rcases List.mem_map.mp hcl with ⟨c, hc, rfl⟩
    obtain ⟨lit, hlit, hP⟩ := h c hc
    refine ⟨(words.idxOf lit.1, lit.2), List.mem_map.mpr ⟨lit, hlit, rfl⟩, ?_⟩
    have hmem : lit.1 ∈ words :=
      List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨lit, hlit, rfl⟩⟩
    have hlt : words.idxOf lit.1 < words.length := List.idxOf_lt_length_of_mem hmem
    have hget : (words.map P).getD (words.idxOf lit.1) false = P lit.1 := by
      rw [list_getD_eq_getElem _ _ _ (by simpa using hlt)]
      simp [List.getElem_idxOf]
    rw [hget]
    exact beq_iff_eq.mpr hP

theorem valid_ofSymClauses {nGen : ℕ} {symClauses : List (List (Word × Bool))}
    (h : ∀ c ∈ symClauses, ∀ lit ∈ c, IsReducedWord lit.1 ∧ ∀ l ∈ lit.1, l.1 < nGen) :
    (ofSymClauses nGen symClauses).Valid := by
  intro w hw
  rw [mem_testedWords_ofSymClauses] at hw
  rcases hw with ⟨c, hc, b, hmem⟩
  exact h c hc (w, b) hmem

theorem primrec₂_ofSymClauses : Primrec₂ ofSymClauses := by
  have hwords : Primrec (fun symClauses : List (List (Word × Bool)) =>
      symClauses.flatMap (List.map Prod.fst)) :=
    Primrec.list_flatMap Primrec.id
      (Primrec.list_map Primrec.snd (Primrec.fst.comp Primrec.snd))
  have hlit_raw : Primrec (fun q : (List (List (Word × Bool)) × List (Word × Bool)) × (Word × Bool) =>
      (@List.idxOf Word instBEqOfDecidableEq q.2.1 (q.1.1.flatMap (List.map Prod.fst)), q.2.2)) :=
    Primrec.pair
      (Primrec.list_idxOf.comp (Primrec.fst.comp Primrec.snd)
        (hwords.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.snd.comp Primrec.snd)
  have hidx_eq : ∀ (w : Word) (l : List Word),
      @List.idxOf Word instBEqOfDecidableEq w l = List.idxOf w l := by
    intro w l
    have hbeq : (instBEqOfDecidableEq : BEq Word) = List.instBEq := by
      cases h1 : (instBEqOfDecidableEq : BEq Word)
      cases h2 : (List.instBEq : BEq Word)
      congr 1
      funext x y
      have ha : (@BEq.beq Word instBEqOfDecidableEq x y = true) ↔ x = y := by
        simp [BEq.beq]
      have hb : (@BEq.beq Word List.instBEq x y = true) ↔ x = y := beq_iff_eq
      rw [h1] at ha
      rw [h2] at hb
      exact Bool.eq_iff_iff.mpr (ha.trans hb.symm)
    rw [hbeq]
  have hlit : Primrec₂ (fun (p : List (List (Word × Bool)) × List (Word × Bool))
      (lit : Word × Bool) =>
      ((p.1.flatMap (List.map Prod.fst)).idxOf lit.1, lit.2)) :=
    hlit_raw.to₂.of_eq fun p lit => by simp [hidx_eq]
  have hclauses : Primrec (fun symClauses : List (List (Word × Bool)) =>
      let words := symClauses.flatMap (List.map Prod.fst)
      symClauses.map (List.map fun lit => (words.idxOf lit.1, lit.2))) :=
    Primrec.list_map Primrec.id (Primrec.list_map Primrec.snd hlit)
  have hprod : Primrec (fun p : ℕ × List (List (Word × Bool)) =>
      (p.1, p.2.flatMap (List.map Prod.fst),
        let words := p.2.flatMap (List.map Prod.fst)
        p.2.map (List.map fun lit => (words.idxOf lit.1, lit.2)))) :=
    Primrec.pair Primrec.fst
      (Primrec.pair (hwords.comp Primrec.snd) (hclauses.comp Primrec.snd))
  exact (Primrec.of_equiv_symm (e := PermTestData.equivProd)).comp hprod

/-! ## Computable helpers on `TailoredGameData` -/

/-- List-based computation of `g.ansLen`. -/
def ansLenList (g : TailoredGameData) : ℕ :=
  (List.range (g.nV + 1)).foldl (fun acc x => max acc (g.lenAt x)) 0

theorem foldl_max_eq_sup (f : ℕ → ℕ) : ∀ (n init : ℕ),
    (List.range n).foldl (fun acc x => max acc (f x)) init =
      max init ((Finset.univ : Finset (Fin n)).sup fun x => f x.val)
  | 0, init => by simp
  | n + 1, init => by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          foldl_max_eq_sup f n init, max_assoc]
      congr 1
      apply le_antisymm
      · refine max_le ?_ ?_
        · refine Finset.sup_le fun x _ => ?_
          exact Finset.le_sup (f := fun y : Fin (n + 1) => f y.val) (Finset.mem_univ x.castSucc)
        · exact Finset.le_sup (f := fun y : Fin (n + 1) => f y.val) (Finset.mem_univ (Fin.last n))
      · refine Finset.sup_le fun x _ => ?_
        by_cases hx : x.val < n
        · exact le_max_of_le_left
            (Finset.le_sup (f := fun z : Fin n => f z.val) (Finset.mem_univ ⟨x.val, hx⟩))
        · have hxn : x.val = n := by omega
          rw [hxn]
          exact le_max_right _ _

theorem ansLenList_eq (g : TailoredGameData) : ansLenList g = g.ansLen := by
  unfold ansLenList TailoredGameData.ansLen
  rw [foldl_max_eq_sup]
  simp

theorem lenAt_le_ansLen (g : TailoredGameData) {x : ℕ} (hx : x < g.nV + 1) :
    g.lenAt x ≤ g.ansLen :=
  Finset.le_sup (f := fun y : Fin (g.nV + 1) => g.lenAt y.val) (Finset.mem_univ ⟨x, hx⟩)

theorem lenRAt_le_lenAt (g : TailoredGameData) (x : ℕ) : g.lenRAt x ≤ g.lenAt x :=
  Nat.le_add_right _ _

/-- Number of generators: `0` is `J`, and `1 + x * g.ansLen + i` is variable `i` at vertex `x`. -/
def nGen (g : TailoredGameData) : ℕ := 1 + (g.nV + 1) * ansLenList g

/-- Generator index for variable `i` at vertex `x`. -/
def genIdx (g : TailoredGameData) (x i : ℕ) : ℕ := 1 + x * ansLenList g + i

theorem nGen_pos (g : TailoredGameData) : 0 < nGen g := by
  unfold nGen; omega

theorem genIdx_pos (g : TailoredGameData) (x i : ℕ) : 0 < genIdx g x i := by
  unfold genIdx; omega

theorem genIdx_ne_zero (g : TailoredGameData) (x i : ℕ) : genIdx g x i ≠ 0 :=
  (genIdx_pos g x i).ne'

theorem genIdx_lt_nGen (g : TailoredGameData) {x i : ℕ}
    (hx : x < g.nV + 1) (hi : i < g.ansLen) : genIdx g x i < nGen g := by
  unfold genIdx nGen
  rw [ansLenList_eq]
  have h1 : x * g.ansLen + i < (x + 1) * g.ansLen := by
    rw [Nat.add_mul, one_mul]
    omega
  have h2 : (x + 1) * g.ansLen ≤ (g.nV + 1) * g.ansLen :=
    Nat.mul_le_mul_right _ hx
  omega

theorem genIdx_lt_nGen_of_lt_lenAt (g : TailoredGameData) {x i : ℕ}
    (hx : x < g.nV + 1) (hi : i < g.lenAt x) : genIdx g x i < nGen g :=
  genIdx_lt_nGen g hx (lt_of_lt_of_le hi (lenAt_le_ansLen g hx))

theorem genIdx_lt_nGen_of_lt_lenRAt (g : TailoredGameData) {x i : ℕ}
    (hx : x < g.nV + 1) (hi : i < g.lenRAt x) : genIdx g x i < nGen g :=
  genIdx_lt_nGen_of_lt_lenAt g hx (lt_of_lt_of_le hi (lenRAt_le_lenAt g x))

theorem genIdx_inj (g : TailoredGameData) {x₁ x₂ i₁ i₂ : ℕ}
    (hi₁ : i₁ < g.ansLen) (hi₂ : i₂ < g.ansLen)
    (h : genIdx g x₁ i₁ = genIdx g x₂ i₂) : x₁ = x₂ ∧ i₁ = i₂ := by
  unfold genIdx at h
  rw [ansLenList_eq] at h
  have heq : g.ansLen * x₁ + i₁ = g.ansLen * x₂ + i₂ := by
    rw [mul_comm g.ansLen x₁, mul_comm g.ansLen x₂]; omega
  have hdiv : (g.ansLen * x₁ + i₁) / g.ansLen = (g.ansLen * x₂ + i₂) / g.ansLen :=
    congrArg (· / g.ansLen) heq
  have hmod : (g.ansLen * x₁ + i₁) % g.ansLen = (g.ansLen * x₂ + i₂) % g.ansLen :=
    congrArg (· % g.ansLen) heq
  have hpos : 0 < g.ansLen := Nat.lt_of_le_of_lt (Nat.zero_le _) hi₁
  rw [Nat.mul_add_div hpos, Nat.mul_add_div hpos,
      Nat.div_eq_of_lt hi₁, Nat.div_eq_of_lt hi₂] at hdiv
  rw [Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hi₁, Nat.mod_eq_of_lt hi₂] at hmod
  exact ⟨by omega, hmod⟩

/-- Edge weight for `(x, y)` from `g.w`, matching `g.weights.questionWeight x y`. -/
def edgeWeight (g : TailoredGameData) (x y : ℕ) : ℕ :=
  ((g.w.filter fun t => decide (t.1 = x ∧ t.2.1 = y)).map fun t => t.2.2).sum

theorem edgeWeight_eq (g : TailoredGameData) (x y : ℕ) :
    edgeWeight g x y = g.weights.questionWeight x y := rfl

/-- List-based total weight over valid question pairs, matching `g.weights.totalWeight`. -/
def totalWeightList (g : TailoredGameData) : ℕ :=
  ((List.range (g.nV + 1)).flatMap fun x =>
    (List.range (g.nV + 1)).map fun y => edgeWeight g x y).sum

theorem list_sum_map_range (f : ℕ → ℕ) : ∀ n : ℕ,
    ((List.range n).map f).sum = ∑ x : Fin n, f x.val
  | 0 => by simp
  | n + 1 => by
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, list_sum_map_range f n, Fin.sum_univ_castSucc]
      rfl

theorem totalWeightList_eq (g : TailoredGameData) :
    totalWeightList g = g.weights.totalWeight := by
  unfold totalWeightList GameData.totalWeight
  rw [list_sum_flatMap, list_sum_map_range]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [list_sum_map_range]
  rfl

/-- Positive-probability ordered question pairs `(x, y)`, including the `(0, 0)` fallback when
`totalWeight = 0`. -/
def supportedEdges (g : TailoredGameData) : List (ℕ × ℕ) :=
  if totalWeightList g = 0 then [(0, 0)]
  else
    ((List.range (g.nV + 1)).flatMap fun x =>
      (List.range (g.nV + 1)).map fun y => (x, y)).filter
        fun p => decide (0 < edgeWeight g p.1 p.2)

theorem mem_supportedEdges_bounds (g : TailoredGameData) {p : ℕ × ℕ}
    (hp : p ∈ supportedEdges g) : p.1 < g.nV + 1 ∧ p.2 < g.nV + 1 := by
  unfold supportedEdges at hp
  split_ifs at hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨Nat.succ_pos _, Nat.succ_pos _⟩
  · simp only [List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map] at hp
    rcases hp.1 with ⟨x, hx, y, hy, rfl⟩
    exact ⟨hx, hy⟩

theorem mem_supportedEdges_iff (g : TailoredGameData) (x y : Fin (g.nV + 1)) :
    (x.val, y.val) ∈ supportedEdges g ↔ 0 < g.toGame.μ x y := by
  unfold supportedEdges
  rw [totalWeightList_eq]
  change (x.val, y.val) ∈ (if g.weights.totalWeight = 0 then _ else _) ↔ 0 < g.weights.toGame.μ x y
  unfold GameData.toGame
  dsimp only
  by_cases h0 : g.weights.totalWeight = 0
  · simp only [h0, ↓reduceIte, List.mem_singleton, Prod.mk.injEq]
    by_cases hxy : x = 0 ∧ y = 0
    · rcases hxy with ⟨rfl, rfl⟩
      simp only [Fin.val_zero, and_self, true_iff]
      split_ifs <;> [norm_num; tauto]
    · have hne : ¬ (x.val = 0 ∧ y.val = 0) := fun ⟨hx, hy⟩ =>
        hxy ⟨Fin.ext hx, Fin.ext hy⟩
      simp only [hne, false_iff, not_lt]
      split_ifs <;> [tauto; norm_num]
  · simp only [h0, ↓reduceIte, List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map,
      decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨_, hpos⟩
      have hT : (0 : ℝ) < (g.weights.totalWeight : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      exact div_pos (Nat.cast_pos.mpr hpos) hT
    · intro hpos
      have hT : (0 : ℝ) < (g.weights.totalWeight : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      have hq : 0 < g.weights.questionWeight x.val y.val := by
        have hqR : (0 : ℝ) < (g.weights.questionWeight x.val y.val : ℝ) :=
          (div_pos_iff_of_pos_right hT).mp hpos
        exact Nat.cast_pos.mp hqR
      exact ⟨⟨x.val, x.isLt, y.val, y.isLt, rfl, rfl⟩, hq⟩

/-! ## Word constructors and Rules 1–3 symbolic clauses -/

def wordJ : Word := [(0, false)]
def wordGen (s : ℕ) : Word := [(s, false)]
def wordSq (s : ℕ) : Word := [(s, false), (s, false)]
def wordJGen (s : ℕ) : Word := [(0, false), (s, false)]
def wordComm (s t : ℕ) : Word := freeReduce [(s, false), (t, false), (s, true), (t, true)]
def wordProd (gs : List ℕ) : Word := gs.map fun s => (s, false)

/-- Within-vertex commutator clauses for vertex `x`. -/
def withinVertexClauses (g : TailoredGameData) (x : ℕ) : List (List (Word × Bool)) :=
  (List.range (g.lenAt x)).flatMap fun i =>
    (List.range (g.lenAt x)).map fun j =>
      [(wordComm (genIdx g x i) (genIdx g x j), true)]

/-- Across-edge commutator clauses for edge `p = (x, y)`. -/
def edgeCommClauses (g : TailoredGameData) (p : ℕ × ℕ) : List (List (Word × Bool)) :=
  (List.range (g.lenAt p.1)).flatMap fun i =>
    (List.range (g.lenAt p.2)).map fun j =>
      [(wordComm (genIdx g p.1 i) (genIdx g p.2 j), true)]

/-- Rule 1: `J` does not return; every generator squares to identity and commutes with `J`;
generators commute within each vertex and across every supported edge. -/
def rule1Clauses (g : TailoredGameData) : List (List (Word × Bool)) :=
  [[(wordJ, false)]] ++
  ((List.range (nGen g)).flatMap fun s =>
    [[(wordSq s, true)], [(wordComm s 0, true)]]) ++
  ((List.range (g.nV + 1)).flatMap (withinVertexClauses g)) ++
  ((supportedEdges g).flatMap (edgeCommClauses g))

/-- Rule 2: for every readable variable `X` at every vertex, exactly one of `X`, `JX` returns. -/
def rule2Clauses (g : TailoredGameData) : List (List (Word × Bool)) :=
  (List.range (g.nV + 1)).flatMap fun x =>
    (List.range (g.lenRAt x)).flatMap fun i =>
      let s := genIdx g x i
      [[(wordGen s, true), (wordJGen s, true)],
       [(wordGen s, false), (wordJGen s, false)]]

/-- Conclusion word for a loop constraint `c` on vertex `x` (XOR-folding the two copies of `S_x`,
or emitting the contradiction word `J` if `c` has malformed length). -/
def loopConstraintWord (g : TailoredGameData) (x : ℕ) (c : List Bool) : Word :=
  if c.length = g.lenAt x + g.lenAt x + 1 then
    wordProd
      (((List.range (g.lenAt x)).filter fun i =>
          xor (c.getD i false) (c.getD (g.lenAt x + i) false)).map (fun i => genIdx g x i) ++
        if c.getD (g.lenAt x + g.lenAt x) false = true then [0] else [])
  else wordJ

/-- Conclusion word for a non-loop constraint `c` on `(x, y)` (or `J` if malformed length). -/
def edgeConstraintWord (g : TailoredGameData) (x y : ℕ) (c : List Bool) : Word :=
  if c.length = g.lenAt x + g.lenAt y + 1 then
    wordProd
      (((List.range (g.lenAt x)).filter fun i => c.getD i false).map (fun i => genIdx g x i) ++
       ((List.range (g.lenAt y)).filter fun j => c.getD (g.lenAt x + j) false).map
          (fun j => genIdx g y j) ++
       if c.getD (g.lenAt x + g.lenAt y) false = true then [0] else [])
  else wordJ

/-- Premise literals for readable variables at vertex `x` matching `γR` from offset `off`. -/
def premLits (g : TailoredGameData) (x off : ℕ) (γR : List Bool) : List (Word × Bool) :=
  (List.range (g.lenRAt x)).map fun i => (wordJGen (genIdx g x i), !(γR.getD (off + i) false))

/-- Rule 3 symbolic clause(s) for a single edge `(x, y)` and single constraint entry `e ∈ g.cons`. -/
def constraintClauses (g : TailoredGameData) (x y : ℕ)
    (e : ℕ × ℕ × List Bool × List Bool) : List (List (Word × Bool)) :=
  if e.1 = x ∧ e.2.1 = y ∧ e.2.2.1.length = g.lenRAt x + g.lenRAt y then
    if x = y then
      if e.2.2.1.take (g.lenRAt x) = e.2.2.1.drop (g.lenRAt x) then
        [premLits g x 0 e.2.2.1 ++ [(loopConstraintWord g x e.2.2.2, true)]]
      else []
    else
      [(premLits g x 0 e.2.2.1 ++ premLits g y (g.lenRAt x) e.2.2.1) ++
        [(edgeConstraintWord g x y e.2.2.2, true)]]
  else []

/-- Rule 3: for every supported edge `(x, y)` and matching constraint `e ∈ g.cons`, the controlled
linear equation holds whenever the readable pattern matches. -/
def rule3Clauses (g : TailoredGameData) : List (List (Word × Bool)) :=
  (supportedEdges g).flatMap fun p =>
    g.cons.flatMap fun e => constraintClauses g p.1 p.2 e

/-- All symbolic CNF clauses of the permutation test for `g`. -/
def allSymClauses (g : TailoredGameData) : List (List (Word × Bool)) :=
  rule1Clauses g ++ rule2Clauses g ++ rule3Clauses g

/-- The finite permutation test associated to a tailored game `g`. -/
def tailoredToPermTest (g : TailoredGameData) : PermTestData :=
  ofSymClauses (nGen g) (allSymClauses g)

/-! ## Validity (`PermTestData.Valid`) -/

private theorem valid_wordJ (g : TailoredGameData) :
    IsReducedWord wordJ ∧ ∀ l ∈ wordJ, l.1 < nGen g := by
  refine ⟨trivial, ?_⟩
  intro l hl
  simp only [wordJ, List.mem_singleton] at hl
  subst hl
  exact nGen_pos g

private theorem valid_wordGen (g : TailoredGameData) {s : ℕ} (hs : s < nGen g) :
    IsReducedWord (wordGen s) ∧ ∀ l ∈ wordGen s, l.1 < nGen g := by
  refine ⟨trivial, ?_⟩
  intro l hl
  simp only [wordGen, List.mem_singleton] at hl
  subst hl
  exact hs

private theorem valid_wordSq (g : TailoredGameData) {s : ℕ} (hs : s < nGen g) :
    IsReducedWord (wordSq s) ∧ ∀ l ∈ wordSq s, l.1 < nGen g := by
  refine ⟨by simp [wordSq, IsReducedWord], ?_⟩
  intro l hl
  simp only [wordSq, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> exact hs

private theorem valid_wordJGen (g : TailoredGameData) {s : ℕ} (hs : s < nGen g) :
    IsReducedWord (wordJGen s) ∧ ∀ l ∈ wordJGen s, l.1 < nGen g := by
  refine ⟨by simp [wordJGen, IsReducedWord], ?_⟩
  intro l hl
  simp only [wordJGen, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact nGen_pos g
  · exact hs

private theorem valid_wordComm (g : TailoredGameData) {s t : ℕ}
    (hs : s < nGen g) (ht : t < nGen g) :
    IsReducedWord (wordComm s t) ∧ ∀ l ∈ wordComm s t, l.1 < nGen g := by
  refine ⟨isReducedWord_freeReduce _, ?_⟩
  intro l hl
  have hmem := mem_freeReduce hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;> assumption

private theorem valid_wordProd (g : TailoredGameData) {gs : List ℕ}
    (hgs : ∀ s ∈ gs, s < nGen g) :
    IsReducedWord (wordProd gs) ∧ ∀ l ∈ wordProd gs, l.1 < nGen g := by
  refine ⟨isReducedWord_map_false gs, ?_⟩
  intro l hl
  simp only [wordProd, List.mem_map] at hl
  rcases hl with ⟨s, hs, rfl⟩
  exact hgs s hs

private theorem valid_loopConstraintWord (g : TailoredGameData) {x : ℕ}
    (hx : x < g.nV + 1) (c : List Bool) :
    IsReducedWord (loopConstraintWord g x c) ∧ ∀ l ∈ loopConstraintWord g x c, l.1 < nGen g := by
  unfold loopConstraintWord
  by_cases hlen : c.length = g.lenAt x + g.lenAt x + 1
  · simp only [hlen, ↓reduceIte]
    refine valid_wordProd g fun s hs => ?_
    simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range] at hs
    rcases hs with ⟨i, ⟨hi, _⟩, rfl⟩ | hs0
    · exact genIdx_lt_nGen_of_lt_lenAt g hx hi
    · by_cases hJ : c.getD (g.lenAt x + g.lenAt x) false = true
      · simp only [hJ, ↓reduceIte, List.mem_singleton] at hs0
        subst hs0
        exact nGen_pos g
      · simp only [hJ] at hs0
        cases hs0
  · simp only [hlen, ↓reduceIte]
    exact valid_wordJ g

private theorem valid_edgeConstraintWord (g : TailoredGameData) {x y : ℕ}
    (hx : x < g.nV + 1) (hy : y < g.nV + 1) (c : List Bool) :
    IsReducedWord (edgeConstraintWord g x y c) ∧
      ∀ l ∈ edgeConstraintWord g x y c, l.1 < nGen g := by
  unfold edgeConstraintWord
  by_cases hlen : c.length = g.lenAt x + g.lenAt y + 1
  · simp only [hlen, ↓reduceIte]
    refine valid_wordProd g fun s hs => ?_
    simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range] at hs
    rcases hs with (⟨i, ⟨hi, _⟩, rfl⟩ | ⟨j, ⟨hj, _⟩, rfl⟩) | hs0
    · exact genIdx_lt_nGen_of_lt_lenAt g hx hi
    · exact genIdx_lt_nGen_of_lt_lenAt g hy hj
    · by_cases hJ : c.getD (g.lenAt x + g.lenAt y) false = true
      · simp only [hJ, ↓reduceIte, List.mem_singleton] at hs0
        subst hs0
        exact nGen_pos g
      · simp only [hJ] at hs0
        cases hs0
  · simp only [hlen, ↓reduceIte]
    exact valid_wordJ g

theorem tailoredToPermTest_valid (g : TailoredGameData) : (tailoredToPermTest g).Valid := by
  refine valid_ofSymClauses fun c hc lit hlit => ?_
  simp only [allSymClauses, List.mem_append] at hc
  rcases hc with (hc1 | hc2) | hc3
  · -- Rule 1
    simp only [rule1Clauses, withinVertexClauses, edgeCommClauses, List.mem_append,
      List.mem_singleton, List.mem_flatMap, List.mem_range, List.mem_map] at hc1
    rcases hc1 with ((rfl | ⟨s, hs, hscl⟩) | ⟨x, hx, i, hi, j, hj, rfl⟩) |
        ⟨p, hp, i, hi, j, hj, rfl⟩
    · simp only [List.mem_singleton] at hlit; subst hlit; exact valid_wordJ g
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hscl
      rcases hscl with rfl | rfl
      · simp only [List.mem_singleton] at hlit; subst hlit; exact valid_wordSq g hs
      · simp only [List.mem_singleton] at hlit; subst hlit
        exact valid_wordComm g hs (nGen_pos g)
    · simp only [List.mem_singleton] at hlit; subst hlit
      exact valid_wordComm g (genIdx_lt_nGen_of_lt_lenAt g hx hi)
        (genIdx_lt_nGen_of_lt_lenAt g hx hj)
    · simp only [List.mem_singleton] at hlit; subst hlit
      have ⟨hp1, hp2⟩ := mem_supportedEdges_bounds g hp
      exact valid_wordComm g (genIdx_lt_nGen_of_lt_lenAt g hp1 hi)
        (genIdx_lt_nGen_of_lt_lenAt g hp2 hj)
  · -- Rule 2
    simp only [rule2Clauses, List.mem_flatMap, List.mem_range] at hc2
    rcases hc2 with ⟨x, hx, i, hi, hcl⟩
    have hs := genIdx_lt_nGen_of_lt_lenRAt g hx hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit <;>
      rcases hlit with rfl | rfl
    · exact valid_wordGen g hs
    · exact valid_wordJGen g hs
    · exact valid_wordGen g hs
    · exact valid_wordJGen g hs
  · -- Rule 3
    simp only [rule3Clauses, List.mem_flatMap] at hc3
    rcases hc3 with ⟨p, hp, e, _, hcl⟩
    have ⟨hp1, hp2⟩ := mem_supportedEdges_bounds g hp
    unfold constraintClauses at hcl
    by_cases hmatch : e.1 = p.1 ∧ e.2.1 = p.2 ∧ e.2.2.1.length = g.lenRAt p.1 + g.lenRAt p.2
    · rw [ite_eq_left_iff.mpr (fun h => absurd hmatch h)] at hcl
      by_cases hxy : p.1 = p.2
      · rw [ite_eq_left_iff.mpr (fun h => absurd hxy h)] at hcl
        by_cases hrep : e.2.2.1.take (g.lenRAt p.1) = e.2.2.1.drop (g.lenRAt p.1)
        · rw [ite_eq_left_iff.mpr (fun h => absurd hrep h)] at hcl
          simp only [List.mem_singleton] at hcl
          subst hcl
          simp only [premLits, List.mem_append, List.mem_map, List.mem_range,
            List.mem_singleton] at hlit
          rcases hlit with ⟨i, hi, rfl⟩ | rfl
          · exact valid_wordJGen g (genIdx_lt_nGen_of_lt_lenRAt g hp1 hi)
          · exact valid_loopConstraintWord g hp1 e.2.2.2
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hrep)] at hcl; cases hcl
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hxy)] at hcl
        simp only [List.mem_singleton] at hcl
        subst hcl
        simp only [premLits, List.mem_append, List.mem_map, List.mem_range,
          List.mem_singleton] at hlit
        rcases hlit with (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) | rfl
        · exact valid_wordJGen g (genIdx_lt_nGen_of_lt_lenRAt g hp1 hi)
        · exact valid_wordJGen g (genIdx_lt_nGen_of_lt_lenRAt g hp2 hj)
        · exact valid_edgeConstraintWord g hp1 hp2 e.2.2.2
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hmatch)] at hcl; cases hcl

/-! ## Primitivity and computability (`Computable tailoredToPermTest`) -/

private theorem primrec_list_filter_param {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).filter (p a) := by
  let step : α → β × List β → List β := fun a q => if p a q.1 = true then q.1 :: q.2 else q.2
  have hstep : Primrec₂ step :=
    (Primrec.ite (Primrec.eq.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.const true))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  refine (Primrec.list_foldr hf (Primrec.const ([] : List β)) hstep).of_eq fun a => ?_
  generalize f a = l
  induction l with
  | nil => rfl
  | cons b tl ih =>
      simp only [List.foldr_cons, List.filter_cons]
      rw [ih]

private theorem primrec_nV : Primrec TailoredGameData.nV :=
  Primrec.fst.comp (Primrec.of_equiv (e := TailoredGameData.equivTuple))

private theorem primrec_lenR : Primrec TailoredGameData.lenR :=
  (Primrec.fst.comp Primrec.snd).comp (Primrec.of_equiv (e := TailoredGameData.equivTuple))

private theorem primrec_lenL : Primrec TailoredGameData.lenL :=
  (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp
    (Primrec.of_equiv (e := TailoredGameData.equivTuple))

private theorem primrec_w : Primrec TailoredGameData.w :=
  (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp
    (Primrec.of_equiv (e := TailoredGameData.equivTuple))

private theorem primrec_cons : Primrec TailoredGameData.cons :=
  (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp
    (Primrec.of_equiv (e := TailoredGameData.equivTuple))

private theorem primrec₂_lenRAt : Primrec₂ TailoredGameData.lenRAt :=
  (Primrec.list_getD 0).comp (primrec_lenR.comp Primrec.fst) Primrec.snd

private theorem primrec₂_lenLAt : Primrec₂ TailoredGameData.lenLAt :=
  (Primrec.list_getD 0).comp (primrec_lenL.comp Primrec.fst) Primrec.snd

private theorem primrec₂_lenAt : Primrec₂ TailoredGameData.lenAt :=
  Primrec.nat_add.comp primrec₂_lenRAt primrec₂_lenLAt

private theorem primrec_ansLenList : Primrec ansLenList := by
  have hstep : Primrec₂ (fun (g : TailoredGameData) (q : ℕ × ℕ) => max q.1 (g.lenAt q.2)) :=
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
      (primrec₂_lenAt.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂
  exact Primrec.list_foldl
    (Primrec.list_range.comp (Primrec.succ.comp primrec_nV))
    (Primrec.const 0) hstep

private theorem primrec_nGen : Primrec nGen :=
  Primrec.nat_add.comp (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.succ.comp primrec_nV) primrec_ansLenList)

private theorem primrec_genIdx : Primrec (fun p : TailoredGameData × ℕ × ℕ => genIdx p.1 p.2.1 p.2.2) :=
  Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
        (primrec_ansLenList.comp Primrec.fst)))
    (Primrec.snd.comp Primrec.snd)

private theorem primrec_list_sum : Primrec (List.sum : List ℕ → ℕ) := by
  have hstep : Primrec₂ (fun (_ : List ℕ) (q : ℕ × ℕ) => q.1 + q.2) :=
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂
  refine (Primrec.list_foldl Primrec.id (Primrec.const 0) hstep).of_eq fun l => ?_
  have h : ∀ (l : List ℕ) (init : ℕ), l.foldl (· + ·) init = init + l.sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a tl ih => intro init; simp [ih, add_assoc]
  simpa using h l 0

private theorem primrec_edgeWeight :
    Primrec (fun p : TailoredGameData × ℕ × ℕ => edgeWeight p.1 p.2.1 p.2.2) := by
  have hp : Primrec₂ (fun (p : TailoredGameData × ℕ × ℕ) (t : ℕ × ℕ × ℕ) =>
      decide (t.1 = p.2.1 ∧ t.2.1 = p.2.2)) :=
    ((Primrec.eq.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).and
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).decide.to₂
  have hfilt : Primrec (fun p : TailoredGameData × ℕ × ℕ =>
      p.1.w.filter fun t => decide (t.1 = p.2.1 ∧ t.2.1 = p.2.2)) :=
    primrec_list_filter_param (primrec_w.comp Primrec.fst) hp
  exact primrec_list_sum.comp
    (Primrec.list_map hfilt (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))

private theorem primrec_totalWeightList : Primrec totalWeightList := by
  refine primrec_list_sum.comp (Primrec.list_flatMap
    (Primrec.list_range.comp (Primrec.succ.comp primrec_nV)) ?_)
  refine Primrec.list_map
    (Primrec.list_range.comp (Primrec.succ.comp (primrec_nV.comp Primrec.fst))) ?_
  exact primrec_edgeWeight.comp
    (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))

private theorem primrec_supportedEdges : Primrec supportedEdges := by
  have hall : Primrec (fun g : TailoredGameData =>
      (List.range (g.nV + 1)).flatMap fun x =>
        (List.range (g.nV + 1)).map fun y => (x, y)) := by
    refine Primrec.list_flatMap
      (Primrec.list_range.comp (Primrec.succ.comp primrec_nV)) ?_
    refine Primrec.list_map
      (Primrec.list_range.comp (Primrec.succ.comp (primrec_nV.comp Primrec.fst))) ?_
    exact Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hp : Primrec₂ (fun (g : TailoredGameData) (p : ℕ × ℕ) =>
      decide (0 < edgeWeight g p.1 p.2)) :=
    (Primrec.nat_lt.comp (Primrec.const 0)
      (primrec_edgeWeight.comp (Primrec.pair Primrec.fst Primrec.snd))).decide.to₂
  have hfilt : Primrec (fun g : TailoredGameData =>
      ((List.range (g.nV + 1)).flatMap fun x =>
        (List.range (g.nV + 1)).map fun y => (x, y)).filter
          fun p => decide (0 < edgeWeight g p.1 p.2)) :=
    primrec_list_filter_param hall hp
  exact Primrec.ite (Primrec.eq.comp primrec_totalWeightList (Primrec.const 0))
    (Primrec.const [(0, 0)]) hfilt

private theorem primrec_wordGen : Primrec wordGen :=
  Primrec.list_cons.comp (Primrec.pair Primrec.id (Primrec.const false)) (Primrec.const [])

private theorem primrec_wordSq : Primrec wordSq :=
  Primrec.list_cons.comp (Primrec.pair Primrec.id (Primrec.const false))
    (Primrec.list_cons.comp (Primrec.pair Primrec.id (Primrec.const false)) (Primrec.const []))

private theorem primrec_wordJGen : Primrec wordJGen :=
  Primrec.list_cons.comp (Primrec.const (0, false))
    (Primrec.list_cons.comp (Primrec.pair Primrec.id (Primrec.const false)) (Primrec.const []))

private theorem primrec_wordComm : Primrec₂ wordComm := by
  refine primrec_freeReduce.comp ?_
  refine Primrec.list_cons.comp (Primrec.pair Primrec.fst (Primrec.const false)) ?_
  refine Primrec.list_cons.comp (Primrec.pair Primrec.snd (Primrec.const false)) ?_
  refine Primrec.list_cons.comp (Primrec.pair Primrec.fst (Primrec.const true)) ?_
  exact Primrec.list_cons.comp (Primrec.pair Primrec.snd (Primrec.const true)) (Primrec.const [])

private theorem primrec_wordProd : Primrec wordProd :=
  Primrec.list_map Primrec.id (Primrec.pair Primrec.snd (Primrec.const false))

private theorem primrec_singleCommClause : Primrec₂ (fun s t : ℕ => [(wordComm s t, true)]) :=
  (Primrec.list_cons.comp
    (Primrec.pair (primrec_wordComm.comp Primrec.fst Primrec.snd) (Primrec.const true))
    (Primrec.const [])).to₂

/-- Commutator grid over `[base1, base1 + len1) × [base2, base2 + len2)`. -/
def commGridClauses (base1 len1 base2 len2 : ℕ) : List (List (Word × Bool)) :=
  (List.range len1).flatMap fun i =>
    (List.range len2).map fun j =>
      [(wordComm (base1 + i) (base2 + j), true)]

private theorem primrec_commGridClauses :
    Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => commGridClauses p.1.1 p.1.2 p.2.1 p.2.2) := by
  have hb1 : Primrec (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => q.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hb2 : Primrec (fun q : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => q.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hinner : Primrec₂ (fun (q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) (j : ℕ) =>
      [(wordComm (q.1.1.1 + q.2) (q.1.2.1 + j), true)]) :=
    primrec_singleCommClause.comp
      (Primrec.nat_add.comp hb1 (Primrec.snd.comp Primrec.fst))
      (Primrec.nat_add.comp hb2 Primrec.snd)
  have hmid : Primrec₂ (fun (p : (ℕ × ℕ) × (ℕ × ℕ)) (i : ℕ) =>
      (List.range p.2.2).map fun j => [(wordComm (p.1.1 + i) (p.2.1 + j), true)]) :=
    Primrec.list_map
      (Primrec.list_range.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      hinner
  exact Primrec.list_flatMap
    (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst)) hmid

private theorem primrec₂_withinVertexClauses : Primrec₂ withinVertexClauses := by
  have hbase : Primrec (fun p : TailoredGameData × ℕ => 1 + p.2 * ansLenList p.1) :=
    Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_mul.comp Primrec.snd (primrec_ansLenList.comp Primrec.fst))
  have hlen : Primrec (fun p : TailoredGameData × ℕ => p.1.lenAt p.2) := primrec₂_lenAt
  exact (primrec_commGridClauses.comp
    (Primrec.pair (Primrec.pair hbase hlen) (Primrec.pair hbase hlen))).of_eq fun _ => rfl

private theorem primrec₂_edgeCommClauses : Primrec₂ edgeCommClauses := by
  have hb1 : Primrec (fun p : TailoredGameData × (ℕ × ℕ) => 1 + p.2.1 * ansLenList p.1) :=
    Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (primrec_ansLenList.comp Primrec.fst))
  have hl1 : Primrec (fun p : TailoredGameData × (ℕ × ℕ) => p.1.lenAt p.2.1) :=
    primrec₂_lenAt.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hb2 : Primrec (fun p : TailoredGameData × (ℕ × ℕ) => 1 + p.2.2 * ansLenList p.1) :=
    Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (primrec_ansLenList.comp Primrec.fst))
  have hl2 : Primrec (fun p : TailoredGameData × (ℕ × ℕ) => p.1.lenAt p.2.2) :=
    primrec₂_lenAt.comp Primrec.fst (Primrec.snd.comp Primrec.snd)
  exact (primrec_commGridClauses.comp
    (Primrec.pair (Primrec.pair hb1 hl1) (Primrec.pair hb2 hl2))).of_eq fun _ => rfl

private theorem primrec_rule1Clauses : Primrec rule1Clauses := by
  have h1 : Primrec (fun _ : TailoredGameData => [[(wordJ, false)]]) := Primrec.const _
  have h2 : Primrec (fun g : TailoredGameData =>
      (List.range (nGen g)).flatMap fun s =>
        [[(wordSq s, true)], [(wordComm s 0, true)]]) := by
    refine Primrec.list_flatMap (Primrec.list_range.comp primrec_nGen) ?_
    refine (Primrec.list_cons.comp
      (Primrec.list_cons.comp
        (Primrec.pair (primrec_wordSq.comp Primrec.snd) (Primrec.const true))
        (Primrec.const []))
      (Primrec.list_cons.comp
        (primrec_singleCommClause.comp Primrec.snd (Primrec.const 0))
        (Primrec.const []))).to₂
  have h3 : Primrec (fun g : TailoredGameData =>
      (List.range (g.nV + 1)).flatMap (withinVertexClauses g)) :=
    Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp primrec_nV))
      primrec₂_withinVertexClauses
  have h4 : Primrec (fun g : TailoredGameData =>
      (supportedEdges g).flatMap (edgeCommClauses g)) :=
    Primrec.list_flatMap primrec_supportedEdges primrec₂_edgeCommClauses
  exact Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.list_append.comp h1 h2) h3) h4

private theorem primrec_rule2Clauses : Primrec rule2Clauses := by
  refine Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp primrec_nV)) ?_
  refine Primrec.list_flatMap (Primrec.list_range.comp primrec₂_lenRAt) ?_
  have hs : Primrec (fun q : (TailoredGameData × ℕ) × ℕ => genIdx q.1.1 q.1.2 q.2) :=
    primrec_genIdx.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
  exact (Primrec.list_cons.comp
    (Primrec.list_cons.comp
      (Primrec.pair (primrec_wordGen.comp hs) (Primrec.const true))
      (Primrec.list_cons.comp
        (Primrec.pair (primrec_wordJGen.comp hs) (Primrec.const true))
        (Primrec.const [])))
    (Primrec.list_cons.comp
      (Primrec.list_cons.comp
        (Primrec.pair (primrec_wordGen.comp hs) (Primrec.const false))
        (Primrec.list_cons.comp
          (Primrec.pair (primrec_wordJGen.comp hs) (Primrec.const false))
          (Primrec.const [])))
      (Primrec.const []))).to₂

private theorem primrec_loopConstraintWord :
    Primrec (fun q : TailoredGameData × ℕ × List Bool => loopConstraintWord q.1 q.2.1 q.2.2) := by
  have hlx : Primrec (fun q : TailoredGameData × ℕ × List Bool => q.1.lenAt q.2.1) :=
    primrec₂_lenAt.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hc : Primrec (fun q : TailoredGameData × ℕ × List Bool => q.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hcond : PrimrecPred (fun q : TailoredGameData × ℕ × List Bool =>
      q.2.2.length = q.1.lenAt q.2.1 + q.1.lenAt q.2.1 + 1) :=
    Primrec.eq.comp (Primrec.list_length.comp hc)
      (Primrec.nat_add.comp (Primrec.nat_add.comp hlx hlx) (Primrec.const 1))
  have hxor : Primrec₂ xor := Primrec.dom_bool₂ xor
  have hfilt : Primrec (fun q : TailoredGameData × ℕ × List Bool =>
      (List.range (q.1.lenAt q.2.1)).filter fun i =>
        xor (q.2.2.getD i false) (q.2.2.getD (q.1.lenAt q.2.1 + i) false)) := by
    refine primrec_list_filter_param (Primrec.list_range.comp hlx) ?_
    exact (hxor.comp
      ((Primrec.list_getD false).comp (hc.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD false).comp (hc.comp Primrec.fst)
        (Primrec.nat_add.comp (hlx.comp Primrec.fst) Primrec.snd))).to₂
  have hmap : Primrec (fun q : TailoredGameData × ℕ × List Bool =>
      ((List.range (q.1.lenAt q.2.1)).filter fun i =>
        xor (q.2.2.getD i false) (q.2.2.getD (q.1.lenAt q.2.1 + i) false)).map
          (fun i => genIdx q.1 q.2.1 i)) :=
    Primrec.list_map hfilt
      (primrec_genIdx.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)))
  have hcJ : Primrec (fun q : TailoredGameData × ℕ × List Bool =>
      if q.2.2.getD (q.1.lenAt q.2.1 + q.1.lenAt q.2.1) false = true then [0] else []) :=
    Primrec.ite
      (Primrec.eq.comp ((Primrec.list_getD false).comp hc (Primrec.nat_add.comp hlx hlx))
        (Primrec.const true))
      (Primrec.const [0]) (Primrec.const [])
  exact Primrec.ite hcond (primrec_wordProd.comp (Primrec.list_append.comp hmap hcJ))
    (Primrec.const wordJ)

private theorem primrec_edgeConstraintWord :
    Primrec (fun q : TailoredGameData × (ℕ × ℕ) × List Bool =>
      edgeConstraintWord q.1 q.2.1.1 q.2.1.2 q.2.2) := by
  have hlx : Primrec (fun q : TailoredGameData × (ℕ × ℕ) × List Bool => q.1.lenAt q.2.1.1) :=
    primrec₂_lenAt.comp Primrec.fst (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
  have hly : Primrec (fun q : TailoredGameData × (ℕ × ℕ) × List Bool => q.1.lenAt q.2.1.2) :=
    primrec₂_lenAt.comp Primrec.fst (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hc : Primrec (fun q : TailoredGameData × (ℕ × ℕ) × List Bool => q.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hcond : PrimrecPred (fun q : TailoredGameData × (ℕ × ℕ) × List Bool =>
      q.2.2.length = q.1.lenAt q.2.1.1 + q.1.lenAt q.2.1.2 + 1) :=
    Primrec.eq.comp (Primrec.list_length.comp hc)
      (Primrec.nat_add.comp (Primrec.nat_add.comp hlx hly) (Primrec.const 1))
  have hfilt1 : Primrec (fun q : TailoredGameData × (ℕ × ℕ) × List Bool =>
      (List.range (q.1.lenAt q.2.1.1)).filter fun i => q.2.2.getD i false) :=
    primrec_list_filter_param (Primrec.list_range.comp hlx)
      (((Primrec.list_getD false).comp (hc.comp Primrec.fst) Primrec.snd).to₂)
  have hmap1 : Primrec (fun q : TailoredGameData × (ℕ × ℕ) × List Bool =>
      ((List.range (q.1.lenAt q.2.1.1)).filter fun i => q.2.2.getD i false).map
        (fun i => genIdx q.1 q.2.1.1 i)) :=
    Primrec.list_map hfilt1
      (primrec_genIdx.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
          Primrec.snd)))
  have hfilt2 : Primrec (fun q : TailoredGameData × (ℕ × ℕ) × List Bool =>
      (List.range (q.1.lenAt q.2.1.2)).filter fun j => q.2.2.getD (q.1.lenAt q.2.1.1 + j) false) :=
    primrec_list_filter_param (Primrec.list_range.comp hly)
      (((Primrec.list_getD false).comp (hc.comp Primrec.fst)
        (Primrec.nat_add.comp (hlx.comp Primrec.fst) Primrec.snd)).to₂)
  have hmap2 : Primrec (fun q : TailoredGameData × (ℕ × ℕ) × List Bool =>
      ((List.range (q.1.lenAt q.2.1.2)).filter fun j =>
        q.2.2.getD (q.1.lenAt q.2.1.1 + j) false).map (fun j => genIdx q.1 q.2.1.2 j)) :=
    Primrec.list_map hfilt2
      (primrec_genIdx.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
          Primrec.snd)))
  have hcJ : Primrec (fun q : TailoredGameData × (ℕ × ℕ) × List Bool =>
      if q.2.2.getD (q.1.lenAt q.2.1.1 + q.1.lenAt q.2.1.2) false = true then [0] else []) :=
    Primrec.ite
      (Primrec.eq.comp ((Primrec.list_getD false).comp hc (Primrec.nat_add.comp hlx hly))
        (Primrec.const true))
      (Primrec.const [0]) (Primrec.const [])
  exact Primrec.ite hcond
    (primrec_wordProd.comp (Primrec.list_append.comp (Primrec.list_append.comp hmap1 hmap2) hcJ))
    (Primrec.const wordJ)

private theorem primrec_premLits :
    Primrec (fun q : (TailoredGameData × ℕ) × (ℕ × List Bool) =>
      premLits q.1.1 q.1.2 q.2.1 q.2.2) := by
  have hrx : Primrec (fun q : (TailoredGameData × ℕ) × (ℕ × List Bool) => q.1.1.lenRAt q.1.2) :=
    primrec₂_lenRAt.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
  refine Primrec.list_map (Primrec.list_range.comp hrx) ?_
  have hg : Primrec (fun r : ((TailoredGameData × ℕ) × (ℕ × List Bool)) × ℕ => r.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hx : Primrec (fun r : ((TailoredGameData × ℕ) × (ℕ × List Bool)) × ℕ => r.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hoff : Primrec (fun r : ((TailoredGameData × ℕ) × (ℕ × List Bool)) × ℕ => r.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hγ : Primrec (fun r : ((TailoredGameData × ℕ) × (ℕ × List Bool)) × ℕ => r.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  exact (Primrec.pair
    (primrec_wordJGen.comp (primrec_genIdx.comp (Primrec.pair hg (Primrec.pair hx Primrec.snd))))
    (Primrec.not.comp ((Primrec.list_getD false).comp hγ
      (Primrec.nat_add.comp hoff Primrec.snd)))).to₂

private theorem primrec_constraintClauses :
    Primrec (fun q : (TailoredGameData × (ℕ × ℕ)) × (ℕ × ℕ × List Bool × List Bool) =>
      constraintClauses q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  let Q := (TailoredGameData × (ℕ × ℕ)) × (ℕ × ℕ × List Bool × List Bool)
  have hg : Primrec (fun q : Q => q.1.1) := Primrec.fst.comp Primrec.fst
  have hx : Primrec (fun q : Q => q.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hy : Primrec (fun q : Q => q.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have he1 : Primrec (fun q : Q => q.2.1) := Primrec.fst.comp Primrec.snd
  have he2 : Primrec (fun q : Q => q.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hγ : Primrec (fun q : Q => q.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hc : Primrec (fun q : Q => q.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hrx : Primrec (fun q : Q => q.1.1.lenRAt q.1.2.1) := primrec₂_lenRAt.comp hg hx
  have hry : Primrec (fun q : Q => q.1.1.lenRAt q.1.2.2) := primrec₂_lenRAt.comp hg hy
  have hmatch : PrimrecPred (fun q : Q =>
      q.2.1 = q.1.2.1 ∧ q.2.2.1 = q.1.2.2 ∧
        q.2.2.2.1.length = q.1.1.lenRAt q.1.2.1 + q.1.1.lenRAt q.1.2.2) :=
    (Primrec.eq.comp he1 hx).and
      ((Primrec.eq.comp he2 hy).and
        (Primrec.eq.comp (Primrec.list_length.comp hγ) (Primrec.nat_add.comp hrx hry)))
  have hxy : PrimrecPred (fun q : Q => q.1.2.1 = q.1.2.2) := Primrec.eq.comp hx hy
  have hrep : PrimrecPred (fun q : Q =>
      q.2.2.2.1.take (q.1.1.lenRAt q.1.2.1) = q.2.2.2.1.drop (q.1.1.lenRAt q.1.2.1)) :=
    Primrec.eq.comp (Primrec.list_take.comp hrx hγ) (Primrec.list_drop.comp hrx hγ)
  have hpremX : Primrec (fun q : Q => premLits q.1.1 q.1.2.1 0 q.2.2.2.1) :=
    primrec_premLits.comp (Primrec.pair (Primrec.pair hg hx) (Primrec.pair (Primrec.const 0) hγ))
  have hpremY : Primrec (fun q : Q => premLits q.1.1 q.1.2.2 (q.1.1.lenRAt q.1.2.1) q.2.2.2.1) :=
    primrec_premLits.comp (Primrec.pair (Primrec.pair hg hy) (Primrec.pair hrx hγ))
  have hloop : Primrec (fun q : Q =>
      [premLits q.1.1 q.1.2.1 0 q.2.2.2.1 ++ [(loopConstraintWord q.1.1 q.1.2.1 q.2.2.2.2, true)]]) :=
    Primrec.list_cons.comp
      (Primrec.list_append.comp hpremX
        (Primrec.list_cons.comp
          (Primrec.pair
            (primrec_loopConstraintWord.comp (Primrec.pair hg (Primrec.pair hx hc)))
            (Primrec.const true))
          (Primrec.const [])))
      (Primrec.const [])
  have hedge : Primrec (fun q : Q =>
      [(premLits q.1.1 q.1.2.1 0 q.2.2.2.1 ++
          premLits q.1.1 q.1.2.2 (q.1.1.lenRAt q.1.2.1) q.2.2.2.1) ++
        [(edgeConstraintWord q.1.1 q.1.2.1 q.1.2.2 q.2.2.2.2, true)]]) :=
    Primrec.list_cons.comp
      (Primrec.list_append.comp (Primrec.list_append.comp hpremX hpremY)
        (Primrec.list_cons.comp
          (Primrec.pair
            (primrec_edgeConstraintWord.comp
              (Primrec.pair hg (Primrec.pair (Primrec.pair hx hy) hc)))
            (Primrec.const true))
          (Primrec.const [])))
      (Primrec.const [])
  exact Primrec.ite hmatch
    (Primrec.ite hxy (Primrec.ite hrep hloop (Primrec.const [])) hedge)
    (Primrec.const [])

private theorem primrec_rule3Clauses : Primrec rule3Clauses := by
  refine Primrec.list_flatMap primrec_supportedEdges ?_
  exact Primrec.list_flatMap (primrec_cons.comp Primrec.fst) primrec_constraintClauses

theorem primrec_tailoredToPermTest : Primrec tailoredToPermTest :=
  primrec₂_ofSymClauses.comp primrec_nGen
    (Primrec.list_append.comp
      (Primrec.list_append.comp primrec_rule1Clauses primrec_rule2Clauses)
      primrec_rule3Clauses)

theorem computable_tailoredToPermTest : Computable tailoredToPermTest :=
  primrec_tailoredToPermTest.to_comp

/-! ## Convenient clause-membership lemmas for `Proof.lean` -/

theorem mem_allSymClauses_wordJ (g : TailoredGameData) :
    [(wordJ, false)] ∈ allSymClauses g := by
  simp [allSymClauses, rule1Clauses]

theorem mem_allSymClauses_wordSq (g : TailoredGameData) {s : ℕ} (hs : s < nGen g) :
    [(wordSq s, true)] ∈ allSymClauses g := by
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
  exact List.mem_flatMap.mpr ⟨s, List.mem_range.mpr hs, List.mem_cons_self⟩

theorem mem_allSymClauses_wordComm_J (g : TailoredGameData) {s : ℕ} (hs : s < nGen g) :
    [(wordComm s 0, true)] ∈ allSymClauses g := by
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
  exact List.mem_flatMap.mpr ⟨s, List.mem_range.mpr hs, List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem mem_allSymClauses_wordComm_within (g : TailoredGameData) {x i j : ℕ}
    (hx : x < g.nV + 1) (hi : i < g.lenAt x) (hj : j < g.lenAt x) :
    [(wordComm (genIdx g x i) (genIdx g x j), true)] ∈ allSymClauses g := by
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  refine List.mem_flatMap.mpr ⟨x, List.mem_range.mpr hx, ?_⟩
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩

theorem mem_allSymClauses_wordComm_edge (g : TailoredGameData) {x y i j : ℕ}
    (hxy : (x, y) ∈ supportedEdges g) (hi : i < g.lenAt x) (hj : j < g.lenAt y) :
    [(wordComm (genIdx g x i) (genIdx g y j), true)] ∈ allSymClauses g := by
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  refine List.mem_append_right _ ?_
  refine List.mem_flatMap.mpr ⟨(x, y), hxy, ?_⟩
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩

theorem mem_allSymClauses_rule2_or (g : TailoredGameData) {x i : ℕ}
    (hx : x < g.nV + 1) (hi : i < g.lenRAt x) :
    [(wordGen (genIdx g x i), true), (wordJGen (genIdx g x i), true)] ∈ allSymClauses g := by
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  refine List.mem_flatMap.mpr ⟨x, List.mem_range.mpr hx, ?_⟩
  exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩

theorem mem_allSymClauses_rule2_nand (g : TailoredGameData) {x i : ℕ}
    (hx : x < g.nV + 1) (hi : i < g.lenRAt x) :
    [(wordGen (genIdx g x i), false), (wordJGen (genIdx g x i), false)] ∈ allSymClauses g := by
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  refine List.mem_flatMap.mpr ⟨x, List.mem_range.mpr hx, ?_⟩
  exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem mem_allSymClauses_rule3 (g : TailoredGameData) {x y : ℕ}
    (hxy : (x, y) ∈ supportedEdges g) {e : ℕ × ℕ × List Bool × List Bool} (he : e ∈ g.cons)
    {cl : List (Word × Bool)} (hcl : cl ∈ constraintClauses g x y e) :
    cl ∈ allSymClauses g := by
  refine List.mem_append_right _ ?_
  exact List.mem_flatMap.mpr ⟨(x, y), hxy, List.mem_flatMap.mpr ⟨e, he, hcl⟩⟩

end ShannonAttain.Lemma2
