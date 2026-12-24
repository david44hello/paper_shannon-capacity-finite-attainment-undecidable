-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Defs.GraphA
public import ShannonAttain.Proofs.Codes
public import ShannonAttain.Proofs.Maximum
public import ShannonAttain.Proofs.Elementary
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod

/-!
# Section 4 Converse: Local-Record Balance, Matched Permutations, and Real Gram Bases

Proves the Section 4 steps of the paper on top of `ShannonAttain.Defs.GraphA`:
1. Word-ball membership, free reduction / `wordMul` / `wordInv` / `actWord` identities, and
   tag-alphabet / pair-label / index-pair combinatorics.
2. Real PSD Gram vector factorization and tensoring into `ℋ = EuclideanSpace ℝ (Fin ℓ)`
   where `ℓ = sw.R ^ (t.nGen * n)`.
3. Local-record balance `eq. (1)` via uniform coordinate guessing for Test 3 (`𝔽_53`) and
   Test 4 (`𝔽_71`), applying `sec4_weights_force_one_proved` and `sec4_exponents_zero_proved`.
4. Per-word matched permutations `σ_X` satisfying `Λ_i(w) = Λ_{actWord σ_X i w}(e)` for all
   `w ∈ W_{6h}`.
5. Exact fiber cardinalities `|𝒞_τ| = D_0^n` and `|𝒞_{τ, 𝐚}| = ℓ` (via Test 1 over `𝔽_41`,
   Test 5 over `ℝ`, and `sec4_counts_full_proved`), yielding orthonormal bases `{h_X}` of `ℋ`
   for every allowed central tag array `τ` and outgoing `a`-setting `𝐚`.
-/

namespace ShannonAttain.Converse
@[expose] public section

open Finset Matrix ShannonAttain ShannonAttain.GraphA
open scoped RealInnerProductSpace

/-! ## Part 1: Reduced words, word balls `W_r`, `wordInv`, `wordMul`, and `actWord` -/

theorem isReducedWord_tail {l : ℕ × Bool} {w : Word} (h : IsReducedWord (l :: w)) :
    IsReducedWord w := by
  cases w with
  | nil => trivial
  | cons y ys => exact h.2

theorem isReducedWord_append_right {u v : Word} (h : IsReducedWord (u ++ v)) :
    IsReducedWord v := by
  induction u with
  | nil => exact h
  | cons x xs ih => exact ih (isReducedWord_tail h)

theorem mem_wordBallList_iff (d r : ℕ) (w : Word) :
    w ∈ wordBallList d r ↔ InWordBall d r w := by
  induction r generalizing w with
  | zero =>
    simp only [wordBallList, List.mem_singleton, InWordBall]
    constructor
    · rintro rfl; exact ⟨trivial, le_rfl, fun _ h => nomatch h⟩
    · rintro ⟨_, hlen, _⟩; exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
  | succ r ih =>
    simp only [wordBallList, List.mem_eraseDups, List.mem_append, List.mem_flatMap,
      List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq]
    constructor
    · rintro (hprev | ⟨w₀, hw₀, l, hl, hred, rfl⟩)
      · obtain ⟨hr, hlen, hlt⟩ := (ih w).mp hprev
        exact ⟨hr, Nat.le_succ_of_le hlen, hlt⟩
      · obtain ⟨_, hlen, hlt⟩ := (ih w₀).mp hw₀
        have hl_lt : l.1 < d := by
          simp only [List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with ⟨g, hg, rfl | rfl⟩ <;> exact hg
        refine ⟨(isReducedBool_iff _).mp hred, Nat.succ_le_succ hlen, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hl_lt
        · exact hlt x hx'
    · rintro ⟨hred, hlen, hlt⟩
      by_cases hle : w.length ≤ r
      · exact Or.inl ((ih w).mpr ⟨hred, hle, hlt⟩)
      · cases w with
        | nil => simp at hle
        | cons l ws =>
          right
          have hws_len : ws.length ≤ r := by simp at hlen; omega
          have hws_mem : ws ∈ wordBallList d r :=
            (ih ws).mpr ⟨isReducedWord_tail hred, hws_len, fun x hx => hlt x (List.mem_cons_of_mem _ hx)⟩
          have hl_mem : ∃ g ∈ List.range d, l ∈ [(g, false), (g, true)] := by
            refine ⟨l.1, List.mem_range.mpr (hlt l (List.mem_cons_self ..)), ?_⟩
            rcases l with ⟨g, b⟩
            cases b <;> simp
          exact ⟨ws, hws_mem, l, hl_mem, (isReducedBool_iff _).mpr hred, rfl⟩

theorem wordBallList_mono {d r₁ r₂ : ℕ} (h : r₁ ≤ r₂) {w : Word}
    (hw : w ∈ wordBallList d r₁) : w ∈ wordBallList d r₂ := by
  rw [mem_wordBallList_iff] at hw ⊢
  exact ⟨hw.1, hw.2.1.trans h, hw.2.2⟩

theorem wordInv_nil : wordInv [] = [] := rfl

theorem wordInv_cons (l : ℕ × Bool) (w : Word) :
    wordInv (l :: w) = wordInv w ++ [(l.1, !l.2)] := by
  simp [wordInv]

theorem wordInv_append (u v : Word) :
    wordInv (u ++ v) = wordInv v ++ wordInv u := by
  simp [wordInv, List.reverse_append, List.map_append]

theorem wordInv_length (w : Word) : (wordInv w).length = w.length := by
  simp [wordInv]

theorem wordInv_wordInv (w : Word) : wordInv (wordInv w) = w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [wordInv_cons, wordInv_append, ih]
    simp [wordInv]

theorem isReducedWord_append_of_join {u : Word} {l₁ l₂ : ℕ × Bool} {v : Word}
    (hu : IsReducedWord (u ++ [l₁])) (hv : IsReducedWord (l₂ :: v))
    (hjoin : ¬ (l₁.1 = l₂.1 ∧ l₁.2 = !l₂.2)) :
    IsReducedWord (u ++ l₁ :: l₂ :: v) := by
  induction u with
  | nil => exact ⟨hjoin, hv⟩
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨hu.1, ⟨hjoin, hv⟩⟩
    | cons y ys => exact ⟨hu.1, ih hu.2⟩

theorem isReducedWord_wordInv {w : Word} (h : IsReducedWord w) : IsReducedWord (wordInv w) := by
  induction w with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => simp [wordInv, IsReducedWord]
    | cons y ys =>
      have hxs : IsReducedWord (wordInv (y :: ys)) := ih h.2
      rw [wordInv_cons] at hxs
      rw [wordInv_cons, wordInv_cons]
      have hjoin : ¬ (y.1 = x.1 ∧ (!y.2) = !(!x.2)) := by
        intro ⟨h1, h2⟩
        apply h.1
        refine ⟨h1.symm, ?_⟩
        cases hx : x.2 <;> cases hy : y.2 <;> simp_all
      simpa only [List.append_assoc, List.singleton_append] using
        isReducedWord_append_of_join hxs (by trivial : IsReducedWord [(x.1, !x.2)]) hjoin

theorem wordInv_mem_wordBallList {d r : ℕ} {w : Word} (hw : w ∈ wordBallList d r) :
    wordInv w ∈ wordBallList d r := by
  rw [mem_wordBallList_iff] at hw ⊢
  refine ⟨isReducedWord_wordInv hw.1, by rw [wordInv_length]; exact hw.2.1, ?_⟩
  intro l hl
  simp only [wordInv, List.mem_map, List.mem_reverse] at hl
  rcases hl with ⟨l', hl', rfl⟩
  exact hw.2.2 l' hl'

/-- Map a `Word` into `FreeGroup ℕ` (`FreeGroup.mk w`). -/
def wordToFG (w : Word) : FreeGroup ℕ := FreeGroup.mk w

theorem wordToFG_append (u v : Word) : wordToFG (u ++ v) = wordToFG u * wordToFG v := rfl

theorem wordToFG_cancel (g : ℕ) (b : Bool) :
    wordToFG [(g, !b), (g, b)] = 1 := by
  change FreeGroup.mk ([(g, !b), (g, b)]) = FreeGroup.mk []
  exact Quot.sound FreeGroup.Red.Step.cons_not_rev

theorem wordToFG_freeReduceAux (w acc : Word) :
    wordToFG (freeReduceAux w acc) = wordToFG (acc.reverse ++ w) := by
  induction w generalizing acc with
  | nil => simp [freeReduceAux]
  | cons x xs ih =>
    rcases x with ⟨g, b⟩
    cases acc with
    | nil =>
      rw [freeReduceAux, ih]
      simp
    | cons y ys =>
      rcases y with ⟨g', b'⟩
      simp only [freeReduceAux]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        rw [ih]
        have hstep : wordToFG (ys.reverse ++ [(g, b'), (g, !b')] ++ xs) =
            wordToFG (ys.reverse ++ xs) := by
          rw [wordToFG_append, wordToFG_append, wordToFG_append]
          have h1 : wordToFG [(g, b'), (g, !b')] = 1 := by
            simpa using wordToFG_cancel g (!b')
          rw [h1, mul_one]
        simpa [List.append_assoc] using hstep.symm
      · rw [ih]
        simp [List.append_assoc]

theorem wordToFG_freeReduce (w : Word) : wordToFG (freeReduce w) = wordToFG w := by
  unfold freeReduce
  simpa using wordToFG_freeReduceAux w []

theorem wordToFG_wordInv (w : Word) : wordToFG (wordInv w) = (wordToFG w)⁻¹ := by
  induction w with
  | nil => simp [wordInv, wordToFG]
  | cons x xs ih =>
    rcases x with ⟨g, b⟩
    rw [wordInv_cons, wordToFG_append, ih]
    have hcons : wordToFG ((g, b) :: xs) = wordToFG [(g, b)] * wordToFG xs := rfl
    rw [hcons, _root_.mul_inv_rev]
    congr 1

theorem freeGroup_reduce_eq_self {w : Word} (hw : IsReducedWord w) :
    FreeGroup.reduce w = w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hih := ih hw.2
      rw [FreeGroup.reduce.cons, hih]
      rcases x with ⟨g, b⟩; rcases y with ⟨g', b'⟩
      have hne : ¬ (g = g' ∧ b = !b') := hw.1
      simp only [hne, ↓reduceIte]

theorem eq_of_wordToFG_eq {u v : Word} (hu : IsReducedWord u) (hv : IsReducedWord v)
    (heq : wordToFG u = wordToFG v) : u = v := by
  have h1 : (wordToFG u).toWord = u := by
    rw [wordToFG, FreeGroup.toWord_mk, freeGroup_reduce_eq_self hu]
  have h2 : (wordToFG v).toWord = v := by
    rw [wordToFG, FreeGroup.toWord_mk, freeGroup_reduce_eq_self hv]
  rw [← h1, ← h2]
  exact congrArg FreeGroup.toWord heq

theorem isReducedWord_append_left {u v : Word} (h : IsReducedWord (u ++ v)) :
    IsReducedWord u := by
  induction u with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => trivial
    | cons y ys => exact ⟨h.1, ih h.2⟩

theorem isReducedWord_freeReduceAux (w acc : Word)
    (hacc : IsReducedWord acc.reverse) : IsReducedWord (freeReduceAux w acc) := by
  induction w generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    rcases x with ⟨g, b⟩
    cases acc with
    | nil => exact ih [(g, b)] (by simp [IsReducedWord])
    | cons y ys =>
      rcases y with ⟨g', b'⟩
      simp only [freeReduceAux]
      split_ifs with h
      · apply ih
        have hsub : IsReducedWord (ys.reverse ++ [(g', b')]) := by
          simpa only [List.reverse_cons] using hacc
        exact isReducedWord_append_left hsub
      · apply ih
        have hacc' : IsReducedWord (ys.reverse ++ [(g', b')]) := by
          simpa only [List.reverse_cons] using hacc
        have hjoin : ¬ (g' = g ∧ b' = !b) := by
          intro ⟨h1, h2⟩
          apply h
          refine ⟨h1.symm, ?_⟩
          cases b <;> cases b' <;> simp at h2 ⊢
        have hres := isReducedWord_append_of_join hacc' (by trivial : IsReducedWord [(g, b)]) hjoin
        simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hres

theorem isReducedWord_freeReduce (w : Word) : IsReducedWord (freeReduce w) :=
  isReducedWord_freeReduceAux w [] trivial

theorem freeReduce_eq_self {w : Word} (hw : IsReducedWord w) : freeReduce w = w :=
  eq_of_wordToFG_eq (isReducedWord_freeReduce w) hw (wordToFG_freeReduce w)

theorem freeReduceAux_length_le (w acc : Word) :
    (freeReduceAux w acc).length ≤ w.length + acc.length := by
  induction w generalizing acc with
  | nil => simp [freeReduceAux]
  | cons x xs ih =>
    rcases x with ⟨g, b⟩
    cases acc with
    | nil =>
      have := ih [(g, b)]
      simp only [freeReduceAux, List.length_cons, List.length_nil] at this ⊢
      omega
    | cons y ys =>
      rcases y with ⟨g', b'⟩
      simp only [freeReduceAux]
      split_ifs
      · have := ih ys; simp at this ⊢; omega
      · have := ih ((g, b) :: (g', b') :: ys); simp at this ⊢; omega

theorem freeReduce_length_le (w : Word) : (freeReduce w).length ≤ w.length := by
  unfold freeReduce
  simpa using freeReduceAux_length_le w []

theorem mem_freeReduceAux_sub {w acc : Word} {l : ℕ × Bool}
    (hl : l ∈ freeReduceAux w acc) : l ∈ w ∨ l ∈ acc := by
  induction w generalizing acc with
  | nil =>
    simp only [freeReduceAux, List.mem_reverse] at hl
    exact Or.inr hl
  | cons x xs ih =>
    rcases x with ⟨g, b⟩
    cases acc with
    | nil =>
      rcases ih hl with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · simp only [List.mem_singleton] at h; exact Or.inl (h ▸ List.mem_cons_self ..)
    | cons y ys =>
      rcases y with ⟨g', b'⟩
      simp only [freeReduceAux] at hl
      split_ifs at hl
      · rcases ih hl with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rcases ih hl with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · rcases List.mem_cons.mp h with rfl | h'
          · exact Or.inl (List.mem_cons_self ..)
          · exact Or.inr h'

theorem mem_freeReduce_sub {w : Word} {l : ℕ × Bool} (hl : l ∈ freeReduce w) : l ∈ w := by
  rcases mem_freeReduceAux_sub hl with h | h
  · exact h
  · nomatch h

theorem wordMul_mem_wordBallList {d r₁ r₂ : ℕ} {u v : Word}
    (hu : u ∈ wordBallList d r₁) (hv : v ∈ wordBallList d r₂) :
    wordMul u v ∈ wordBallList d (r₁ + r₂) := by
  rw [mem_wordBallList_iff] at hu hv ⊢
  refine ⟨isReducedWord_freeReduce _, ?_, ?_⟩
  · calc (freeReduce (u ++ v)).length ≤ (u ++ v).length := freeReduce_length_le _
      _ = u.length + v.length := List.length_append
      _ ≤ r₁ + r₂ := Nat.add_le_add hu.2.1 hv.2.1
  · intro l hl
    rcases List.mem_append.mp (mem_freeReduce_sub hl) with h | h
    · exact hu.2.2 l h
    · exact hv.2.2 l h

theorem wordMul_nil_left {w : Word} (hw : IsReducedWord w) : wordMul [] w = w :=
  freeReduce_eq_self hw

theorem wordMul_nil_right {w : Word} (hw : IsReducedWord w) : wordMul w [] = w := by
  simpa [wordMul] using freeReduce_eq_self hw

theorem wordMul_wordInv_self (w : Word) : wordMul (wordInv w) w = [] := by
  apply eq_of_wordToFG_eq (isReducedWord_freeReduce _) (by trivial : IsReducedWord [])
  rw [wordToFG_freeReduce, wordToFG_append, wordToFG_wordInv, inv_mul_cancel]
  rfl

theorem wordMul_self_wordInv (w : Word) : wordMul w (wordInv w) = [] := by
  apply eq_of_wordToFG_eq (isReducedWord_freeReduce _) (by trivial : IsReducedWord [])
  rw [wordToFG_freeReduce, wordToFG_append, wordToFG_wordInv, mul_inv_cancel]
  rfl

theorem wordMul_cons_of_reduced {l : ℕ × Bool} {w : Word} (h : IsReducedWord (l :: w)) :
    wordMul [l] w = l :: w :=
  freeReduce_eq_self h

theorem wordMul_inv_cons_of_reduced {g : ℕ} {b : Bool} {w : Word} (h : IsReducedWord ((g, b) :: w)) :
    wordMul [(g, !b)] ((g, b) :: w) = w := by
  apply eq_of_wordToFG_eq (isReducedWord_freeReduce _) (isReducedWord_tail h)
  rw [wordToFG_freeReduce]
  have h1 : wordToFG ([(g, !b)] ++ (g, b) :: w) = wordToFG [(g, !b), (g, b)] * wordToFG w := rfl
  rw [h1, wordToFG_cancel, one_mul]

/-! ### `actWord` identities -/

theorem actWord_append {N d : ℕ} (σ : Fin d → Equiv.Perm (Fin N)) (i : Fin N) (u v : Word) :
    actWord σ i (u ++ v) = actWord σ (actWord σ i u) v := by
  induction u generalizing i with
  | nil => rfl
  | cons l ws ih =>
    rcases l with ⟨g, inv⟩
    exact ih _

theorem actWord_cancel_step {N d : ℕ} (σ : Fin d → Equiv.Perm (Fin N)) (i : Fin N)
    (g : ℕ) (b : Bool) :
    actWord σ i [(g, b), (g, !b)] = i := by
  by_cases h : g < d
  · cases b <;> simp [actWord, h]
  · simp [actWord, h]

theorem actWord_freeReduceAux {N d : ℕ} (σ : Fin d → Equiv.Perm (Fin N)) (i : Fin N)
    (w acc : Word) :
    actWord σ i (freeReduceAux w acc) = actWord σ i (acc.reverse ++ w) := by
  induction w generalizing acc with
  | nil => simp [freeReduceAux]
  | cons x xs ih =>
    rcases x with ⟨g, b⟩
    cases acc with
    | nil => rw [freeReduceAux, ih]; simp
    | cons y ys =>
      rcases y with ⟨g', b'⟩
      simp only [freeReduceAux]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        rw [ih]
        have hstep : actWord σ i (ys.reverse ++ ([(g, b'), (g, !b')] ++ xs)) =
            actWord σ i (ys.reverse ++ xs) := by
          rw [actWord_append, actWord_append, actWord_cancel_step, ← actWord_append]
        simpa [List.append_assoc] using hstep.symm
      · rw [ih]; simp [List.append_assoc]

theorem actWord_freeReduce {N d : ℕ} (σ : Fin d → Equiv.Perm (Fin N)) (i : Fin N) (w : Word) :
    actWord σ i (freeReduce w) = actWord σ i w := by
  unfold freeReduce
  simpa using actWord_freeReduceAux σ i w []

theorem actWord_wordMul {N d : ℕ} (σ : Fin d → Equiv.Perm (Fin N)) (i : Fin N) (u v : Word) :
    actWord σ i (wordMul u v) = actWord σ (actWord σ i u) v := by
  rw [wordMul, actWord_freeReduce, actWord_append]

theorem actWord_wordInv_cancel_right {N d : ℕ} (σ : Fin d → Equiv.Perm (Fin N))
    (i : Fin N) (w : Word) :
    actWord σ (actWord σ i w) (wordInv w) = i := by
  rw [← actWord_wordMul, wordMul_self_wordInv]; rfl

theorem actWord_wordInv_cancel_left {N d : ℕ} (σ : Fin d → Equiv.Perm (Fin N))
    (i : Fin N) (w : Word) :
    actWord σ (actWord σ i (wordInv w)) w = i := by
  rw [← actWord_wordMul, wordMul_wordInv_self]; rfl

theorem actWord_eq_iff_wordInv {N d : ℕ} (σ : Fin d → Equiv.Perm (Fin N))
    (i j : Fin N) (w : Word) :
    actWord σ i w = j ↔ actWord σ j (wordInv w) = i := by
  constructor
  · rintro rfl; exact actWord_wordInv_cancel_right σ i w
  · rintro rfl; exact actWord_wordInv_cancel_left σ j w

/-! ### `testRadius`, `indexPairsList`, `tagA`/`tagB`/`tagD`, and `pairLabel` -/

theorem one_le_testRadius (t : PermTestData) : 1 ≤ testRadius t := le_max_left 1 _

theorem foldl_max_ge_init (l : List Word) (init : ℕ) :
    init ≤ l.foldl (fun acc w => max acc w.length) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons x xs ih =>
    exact le_trans (le_max_left init x.length) (ih (max init x.length))

theorem length_le_foldl_max {l : List Word} {w : Word} (hw : w ∈ l) (init : ℕ) :
    w.length ≤ l.foldl (fun acc w => max acc w.length) init := by
  induction l generalizing init with
  | nil => nomatch hw
  | cons x xs ih =>
    rcases List.mem_cons.mp hw with rfl | hxs
    · exact le_trans (le_max_right init w.length) (foldl_max_ge_init xs _)
    · exact ih hxs _

theorem testedWord_mem_wordBallList {t : PermTestData} (ht : t.Valid) {w : Word}
    (hw : w ∈ t.testedWords) : w ∈ wordBallList t.nGen (testRadius t) := by
  rw [mem_wordBallList_iff]
  obtain ⟨hred, hlt⟩ := ht w hw
  exact ⟨hred, le_trans (length_le_foldl_max hw 0) (le_max_right 1 _), hlt⟩

theorem single_gen_mem_wordBallList (t : PermTestData) (g : Fin t.nGen) (inv : Bool) :
    [(g.val, inv)] ∈ wordBallList t.nGen (testRadius t) := by
  rw [mem_wordBallList_iff]
  refine ⟨trivial, by simpa using one_le_testRadius t, ?_⟩
  intro l hl
  simp only [List.mem_singleton] at hl
  subst hl
  exact g.isLt

theorem mem_indexPairsList_of_wh {t : PermTestData} {u v : Word}
    (hu : u ∈ wordBallList t.nGen (testRadius t))
    (hv : v ∈ wordBallList t.nGen (testRadius t)) :
    (u, v) ∈ indexPairsList t := by
  simp only [indexPairsList, List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_map]
  exact Or.inl ⟨u, hu, v, hv, rfl⟩

theorem mem_indexPairsList_diag {t : PermTestData} {w : Word}
    (hw : w ∈ wordBallList t.nGen (2 * testRadius t)) :
    (w, w) ∈ indexPairsList t := by
  simp only [indexPairsList, List.mem_eraseDups, List.mem_append, List.mem_map]
  exact Or.inr ⟨w, hw, rfl⟩

theorem indexPairsList_mem_w2h {t : PermTestData} {u v : Word}
    (huv : (u, v) ∈ indexPairsList t) :
    u ∈ wordBallList t.nGen (2 * testRadius t) ∧
    v ∈ wordBallList t.nGen (2 * testRadius t) ∧
    wordMul (wordInv u) v ∈ wordBallList t.nGen (2 * testRadius t) := by
  simp only [indexPairsList, List.mem_eraseDups, List.mem_append, List.mem_flatMap,
    List.mem_map] at huv
  rcases huv with ⟨u', hu', v', hv', heq⟩ | ⟨w, hw, heq⟩
  · cases heq
    have h2 : testRadius t ≤ 2 * testRadius t := by omega
    refine ⟨wordBallList_mono h2 hu', wordBallList_mono h2 hv', ?_⟩
    have hsum := wordMul_mem_wordBallList (wordInv_mem_wordBallList hu') hv'
    rwa [← two_mul] at hsum
  · cases heq
    refine ⟨hw, hw, ?_⟩
    rw [wordMul_wordInv_self]
    exact nil_mem_wordBallList _ _

theorem tagA_val {t : PermTestData} {k : ℕ} (hk : k < (indexPairsList t).length) :
    (tagA t k).val = 2 * k + 1 := by
  have hgt := tagPrime_gt t
  simp only [tagA]
  exact Nat.mod_eq_of_lt (by omega)

theorem tagB_val {t : PermTestData} {k : ℕ} (hk : k < (indexPairsList t).length) :
    (tagB t k).val = 2 * k + 2 := by
  have hgt := tagPrime_gt t
  simp only [tagB]
  exact Nat.mod_eq_of_lt (by omega)

theorem tagA_ne_tagD {t : PermTestData} {k : ℕ} (hk : k < (indexPairsList t).length) :
    tagA t k ≠ tagD t := by
  intro h
  have := congrArg Fin.val h
  rw [tagA_val hk] at this
  simp [tagD] at this

theorem tagB_ne_tagD {t : PermTestData} {k : ℕ} (hk : k < (indexPairsList t).length) :
    tagB t k ≠ tagD t := by
  intro h
  have := congrArg Fin.val h
  rw [tagB_val hk] at this
  simp [tagD] at this

theorem tagA_inj {t : PermTestData} {k₁ k₂ : ℕ}
    (hk₁ : k₁ < (indexPairsList t).length) (hk₂ : k₂ < (indexPairsList t).length)
    (h : tagA t k₁ = tagA t k₂) : k₁ = k₂ := by
  have := congrArg Fin.val h
  rw [tagA_val hk₁, tagA_val hk₂] at this
  omega

theorem tagB_inj {t : PermTestData} {k₁ k₂ : ℕ}
    (hk₁ : k₁ < (indexPairsList t).length) (hk₂ : k₂ < (indexPairsList t).length)
    (h : tagB t k₁ = tagB t k₂) : k₁ = k₂ := by
  have := congrArg Fin.val h
  rw [tagB_val hk₁, tagB_val hk₂] at this
  omega

theorem pairLabel_add_step_aux {q L m₀ : ℕ} (hm₀ : m₀ < L) (hq : 2 * L < q) (a : Fin q) :
    let δ := m₀ + 1
    let b : Fin q := ⟨(a.val + δ) % q, Nat.mod_lt _ (by omega)⟩
    a ≠ b ∧
    (List.range L).find? (fun m =>
      ((a.val + q - b.val) % q == (m + 1) % q) || ((b.val + q - a.val) % q == (m + 1) % q)) =
      some m₀ := by
  set δ := m₀ + 1
  set b : Fin q := ⟨(a.val + δ) % q, Nat.mod_lt _ (by omega)⟩
  have hδ_lt : 2 * δ < q := by omega
  have hne : a ≠ b := by
    intro h
    have hv : a.val = (a.val + δ) % q := congrArg Fin.val h
    have hlt : a.val < q := a.isLt
    by_cases hsum : a.val + δ < q
    · rw [Nat.mod_eq_of_lt hsum] at hv; omega
    · have hmod : (a.val + δ) % q = a.val + δ - q := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hv; omega
  have hdba : (b.val + q - a.val) % q = δ := by
    have hlt : a.val < q := a.isLt
    by_cases hsum : a.val + δ < q
    · have hb : b.val = a.val + δ := Nat.mod_eq_of_lt hsum
      rw [hb]
      have : a.val + δ + q - a.val = δ + q := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hb : b.val = a.val + δ - q := by
        show (a.val + δ) % q = _
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hb]
      have : a.val + δ - q + q - a.val = δ := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
  have hdab : (a.val + q - b.val) % q = q - δ := by
    have hlt : a.val < q := a.isLt
    by_cases hsum : a.val + δ < q
    · have hb : b.val = a.val + δ := Nat.mod_eq_of_lt hsum
      rw [hb]
      have : a.val + q - (a.val + δ) = q - δ := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    · have hb : b.val = a.val + δ - q := by
        show (a.val + δ) % q = _
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hb]
      have : a.val + q - (a.val + δ - q) = q - δ + q := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hne, ?_⟩
  set p : ℕ → Bool := fun m =>
    ((a.val + q - b.val) % q == (m + 1) % q) || ((b.val + q - a.val) % q == (m + 1) % q)
  have hp_iff : ∀ m < L, p m = true ↔ m = m₀ := by
    intro m hm
    simp only [p, hdab, hdba, Bool.or_eq_true, beq_iff_eq]
    rw [Nat.mod_eq_of_lt (by omega)]
    constructor
    · rintro (h1 | h2) <;> omega
    · rintro rfl; exact Or.inr rfl
  rw [List.find?_eq_some_iff_append]
  refine ⟨(hp_iff m₀ hm₀).mpr rfl, List.range m₀,
    (List.range (L - (m₀ + 1))).map (· + (m₀ + 1)), ?_, ?_⟩
  · apply List.ext_getElem
    · simp; omega
    · intro i hi₁ hi₂
      simp only [List.getElem_range]
      by_cases h1 : i < m₀
      · rw [List.getElem_append_left (by simpa using h1)]; simp
      · rw [List.getElem_append_right (by simpa using h1)]
        simp only [List.length_range]
        by_cases h2 : i = m₀
        · subst h2; simp
        · obtain ⟨k, hk⟩ : ∃ k, i - m₀ = k + 1 := ⟨i - m₀ - 1, by omega⟩
          simp only [hk, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
          omega
  · intro k hk
    simp only [List.mem_range] at hk
    by_contra hpk
    have hpk' : p k = true := by cases h : p k <;> simp_all
    have := (hp_iff k (by omega)).mp hpk'
    omega

theorem pairLabel_add_step {t : PermTestData} {m₀ : ℕ}
    (hm₀ : m₀ < (wordBallList t.nGen (2 * testRadius t)).length)
    (a : Fin (tagPrime t)) :
    let q := tagPrime t
    let δ := m₀ + 1
    let b : Fin q := ⟨(a.val + δ) % q, Nat.mod_lt _ (tagPrime_prime t).pos⟩
    a ≠ b ∧ pairLabel t a b = (wordBallList t.nGen (2 * testRadius t)).getD m₀ [] := by
  have hgt := tagPrime_gt t
  obtain ⟨hne, hfind⟩ := pairLabel_add_step_aux hm₀ (by omega) a
  refine ⟨hne, ?_⟩
  unfold pairLabel
  dsimp only
  rw [hfind]

/-! ## Part 2: Real PSD Gram vectors and tensor vector `hVec` -/

/-- Rank of a diagonal matrix over a field equals the number of nonzero diagonal entries. -/
theorem rank_diagonal_eq_card {α K : Type*} [Fintype α] [DecidableEq α] [Field K] [DecidableEq K]
    (d : α → K) :
    (Matrix.diagonal d).rank = (Finset.univ.filter fun i => d i ≠ 0).card := by
  let S := Finset.univ.filter (fun i => d i ≠ 0)
  rw [Matrix.rank_eq_finrank_span_cols]
  let b : S → (α → K) := fun i => Pi.single i.1 (1 : K)
  have hspan : Submodule.span K (Set.range (Matrix.diagonal d).col) =
      Submodule.span K (Set.range b) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hj : d j = 0
      · have hzero : (Matrix.diagonal d).col j = 0 := by
          ext i
          by_cases hij : i = j
          · subst hij; simp [Matrix.col, hj]
          · simp [Matrix.col, hij]
        rw [hzero]; exact Submodule.zero_mem _
      · have hcol : (Matrix.diagonal d).col j = d j • b ⟨j, Finset.mem_filter.mpr ⟨mem_univ _, hj⟩⟩ := by
          ext i
          simp only [Matrix.col, Pi.smul_apply, smul_eq_mul, b, Pi.single_apply]
          by_cases h : i = j <;> simp [h]
        rw [hcol]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
    · rw [Submodule.span_le]
      rintro _ ⟨⟨j, hj⟩, rfl⟩
      have hjne : d j ≠ 0 := (Finset.mem_filter.mp hj).2
      have hvec : b ⟨j, hj⟩ = (d j)⁻¹ • (Matrix.diagonal d).col j := by
        ext i
        simp only [Matrix.col, Pi.smul_apply, smul_eq_mul, b, Pi.single_apply]
        by_cases h : i = j
        · subst h; simp [inv_mul_cancel₀ hjne]
        · simp [h]
      rw [hvec]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  rw [hspan]
  have hli : LinearIndependent K b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi := congrFun hg i.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, b, Pi.single_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro j _ hji
      have hne : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
      simp [hne]
    · intro h; exact absurd (mem_univ i) h
  rw [finrank_span_eq_card hli, Fintype.card_coe]

/-- Multiplying a matrix on the left by an invertible matrix preserves rank. -/
theorem rank_mul_of_isUnit_left {α K : Type*} [Fintype α] [DecidableEq α] [Field K]
    (U A : Matrix α α K) (hU : IsUnit U) : (U * A).rank = A.rank := by
  obtain ⟨u, rfl⟩ := hU
  apply le_antisymm (Matrix.rank_mul_le_right _ _)
  calc A.rank = (((u⁻¹ : (Matrix α α K)ˣ) : Matrix α α K) * ((u : Matrix α α K) * A)).rank := by
        rw [← Matrix.mul_assoc]; simp
    _ ≤ ((u : Matrix α α K) * A).rank := Matrix.rank_mul_le_right _ _

/-- Multiplying a matrix on the right by an invertible matrix preserves rank. -/
theorem rank_mul_of_isUnit_right {α K : Type*} [Fintype α] [DecidableEq α] [Field K]
    (A U : Matrix α α K) (hU : IsUnit U) : (A * U).rank = A.rank := by
  obtain ⟨u, rfl⟩ := hU
  apply le_antisymm (Matrix.rank_mul_le_left _ _)
  calc A.rank = ((A * (u : Matrix α α K)) * ((u⁻¹ : (Matrix α α K)ˣ) : Matrix α α K)).rank := by
        rw [Matrix.mul_assoc]; simp
    _ ≤ (A * (u : Matrix α α K)).rank := Matrix.rank_mul_le_left _ _

/-- Every real positive-semidefinite matrix `M` admits Gram vectors of dimension `M.rank`. -/
theorem psd_gram_vectors {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (hM : M.PosSemidef) :
    ∃ v : α → Fin M.rank → ℝ, ∀ x y, ∑ r : Fin M.rank, v x r * v y r = M x y := by
  classical
  have hH : M.IsHermitian := hM.isHermitian
  let U : Matrix α α ℝ := (hH.eigenvectorUnitary : Matrix α α ℝ)
  let D : Matrix α α ℝ := Matrix.diagonal hH.eigenvalues
  have hspec : M = U * D * Uᴴ := by
    have hs := hH.spectral_theorem
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hs
  have hU_unit : IsUnit U := by
    refine ⟨⟨U, Uᴴ, ?_, ?_⟩, rfl⟩
    · simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
    · simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUstar_unit : IsUnit Uᴴ := by
    refine ⟨⟨Uᴴ, U, ?_, ?_⟩, rfl⟩
    · simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
    · simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hrank : M.rank = (Finset.univ.filter fun k : α => hH.eigenvalues k ≠ 0).card := by
    conv_lhs => rw [hspec]
    rw [rank_mul_of_isUnit_right _ _ hUstar_unit, rank_mul_of_isUnit_left _ _ hU_unit]
    exact rank_diagonal_eq_card hH.eigenvalues
  let S := Finset.univ.filter fun k : α => hH.eigenvalues k ≠ 0
  have hcard : Fintype.card S = M.rank := by rw [Fintype.card_coe, hrank]
  let e : Fin M.rank ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  let v : α → Fin M.rank → ℝ := fun x r =>
    Real.sqrt (hH.eigenvalues (e r).1) * U x (e r).1
  refine ⟨v, fun x y => ?_⟩
  have hsum_e : ∑ r : Fin M.rank, v x r * v y r =
      ∑ k ∈ S, hH.eigenvalues k * (U x k * U y k) := by
    rw [← Equiv.sum_comp e.symm]
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hnn : 0 ≤ hH.eigenvalues k.1 := hM.eigenvalues_nonneg k.1
    change Real.sqrt (hH.eigenvalues (e (e.symm k)).1) * U x (e (e.symm k)).1 *
      (Real.sqrt (hH.eigenvalues (e (e.symm k)).1) * U y (e (e.symm k)).1) = _
    rw [Equiv.apply_symm_apply]
    calc Real.sqrt (hH.eigenvalues k.1) * U x k.1 * (Real.sqrt (hH.eigenvalues k.1) * U y k.1)
        = (Real.sqrt (hH.eigenvalues k.1) * Real.sqrt (hH.eigenvalues k.1)) * (U x k.1 * U y k.1) := by
          ring
      _ = hH.eigenvalues k.1 * (U x k.1 * U y k.1) := by rw [Real.mul_self_sqrt hnn]
  rw [hsum_e]
  have hsum_all : ∑ k ∈ S, hH.eigenvalues k * (U x k * U y k) =
      ∑ k : α, hH.eigenvalues k * (U x k * U y k) := by
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro k _ hk
    have h0 : hH.eigenvalues k = 0 := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
      exact hk
    simp [h0]
  rw [hsum_all]
  have hxy := congrFun (congrFun hspec x) y
  rw [hxy]
  simp only [Matrix.mul_apply, D, Matrix.diagonal_apply, Matrix.conjTranspose_apply, star_trivial]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Concrete real outgoing/incoming matrix for `SwitchData` on `Fin nZ × Fin sw.R`. -/
def realOutMat (nZ : ℕ) (sw : SwitchData) :
    Matrix (Fin nZ × Fin sw.R) (Fin nZ × Fin sw.R) ℝ :=
  (toPairRatMatrix nZ sw.R sw.outQ).map Rat.cast

def realIncMat (nZ : ℕ) (sw : SwitchData) :
    Matrix (Fin nZ × Fin sw.R) (Fin nZ × Fin sw.R) ℝ :=
  (toPairRatMatrix nZ sw.R sw.incQ).map Rat.cast

/-- Port index `zOut` and `zInc` in `Fin (max 1 (Fintype.card (PortZ t)))`. -/
noncomputable def zOutIdx {t : PermTestData} {R : ℕ}
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t)))
    (x : FullLetter t R) (g : Fin t.nGen) : Fin (max 1 (Fintype.card (PortZ t))) :=
  ⟨(eZ ⟨g, x.L.outRecord g, x.outA g⟩).val,
    lt_of_lt_of_le (eZ _).isLt (le_max_right _ _)⟩

noncomputable def zIncIdx {t : PermTestData} {R : ℕ}
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t)))
    (x : FullLetter t R) (g : Fin t.nGen) : Fin (max 1 (Fintype.card (PortZ t))) :=
  ⟨(eZ ⟨g, x.L.incRecord g, x.incA g⟩).val,
    lt_of_lt_of_le (eZ _).isLt (le_max_right _ _)⟩

/-- Dimension `ℓ = R^{d n}` of the real Hilbert space `ℋ`. -/
def hilbDim (t : PermTestData) (R n : ℕ) : ℕ := R ^ (t.nGen * n)

theorem hilbDim_pos {t : PermTestData} {R n : ℕ} (hR : 0 < R) : 0 < hilbDim t R n :=
  Nat.pow_pos hR

/-- Real tensor Gram vector `h_X ∈ EuclideanSpace ℝ (Fin ℓ)` associated to a word `X`. -/
structure RealGramData (t : PermTestData) (sw : SwitchData)
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))) (n : ℕ) where
  vec : (Fin n → FullLetter t sw.R) → EuclideanSpace ℝ (Fin (hilbDim t sw.R n))
  inner_eq : ∀ X Y,
    inner ℝ (vec X) (vec Y) =
      ∏ i : Fin n, ∏ g : Fin t.nGen,
        (realOutMat (max 1 (Fintype.card (PortZ t))) sw
            (zOutIdx eZ (X i) g, (X i).outR g) (zOutIdx eZ (Y i) g, (Y i).outR g) *
         realIncMat (max 1 (Fintype.card (PortZ t))) sw
            (zIncIdx eZ (X i) g, (X i).incR g) (zIncIdx eZ (Y i) g, (Y i).incR g))
  norm_eq_one : ∀ X, ‖vec X‖ = 1
  portsPass_of_inner_ne_zero : ∀ X Y, inner ℝ (vec X) (vec Y) ≠ 0 →
    ∀ i : Fin n, portsPass t sw eZ 4 (X i) (Y i)

/-- Construct the real Gram vector assignment `h_X ∈ EuclideanSpace ℝ (Fin ℓ)` from `hsw`. -/
noncomputable def mkRealGramData (t : PermTestData) (sw : SwitchData)
    (hsw : sw.Valid (max 1 (Fintype.card (PortZ t))))
    (eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))) (n : ℕ) :
    RealGramData t sw eZ n := by
  classical
  let nZ := max 1 (Fintype.card (PortZ t))
  let oR := realOutMat nZ sw
  let iR := realIncMat nZ sw
  have hoR_psd : oR.PosSemidef := hsw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hiR_psd : iR.PosSemidef := hsw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrank : oR.rank * iR.rank ≤ sw.R := hsw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdiag : ∀ x, oR x x = 1 ∧ iR x x = 1 := fun x =>
    ⟨(hsw.2.2.2.2.2.2.2.2.2.2.2.1 x).2.2.2.2.2.2.2.2.1,
     (hsw.2.2.2.2.2.2.2.2.2.2.2.1 x).2.2.2.2.2.2.2.2.2⟩
  let vOut := Classical.choose (psd_gram_vectors oR hoR_psd)
  have hvOut : ∀ x y, ∑ r : Fin oR.rank, vOut x r * vOut y r = oR x y :=
    Classical.choose_spec (psd_gram_vectors oR hoR_psd)
  let vInc := Classical.choose (psd_gram_vectors iR hiR_psd)
  have hvInc : ∀ x y, ∑ r : Fin iR.rank, vInc x r * vInc y r = iR x y :=
    Classical.choose_spec (psd_gram_vectors iR hiR_psd)
  let Idx := Fin n → Fin t.nGen → Fin oR.rank × Fin iR.rank
  have hcard_le : Fintype.card Idx ≤ Fintype.card (Fin (hilbDim t sw.R n)) := by
    rw [Fintype.card_fin]
    simp only [Idx, Fintype.card_pi, Fintype.card_prod, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ, hilbDim]
    rw [← pow_mul]
    exact Nat.pow_le_pow_left hrank (t.nGen * n)
  let emb : Idx ↪ Fin (hilbDim t sw.R n) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le hcard_le)
  let raw : (Fin n → FullLetter t sw.R) → Idx → ℝ := fun X p =>
    ∏ i : Fin n, ∏ g : Fin t.nGen,
      vOut (zOutIdx eZ (X i) g, (X i).outR g) (p i g).1 *
      vInc (zIncIdx eZ (X i) g, (X i).incR g) (p i g).2
  let vec : (Fin n → FullLetter t sw.R) → EuclideanSpace ℝ (Fin (hilbDim t sw.R n)) := fun X =>
    WithLp.toLp 2 (Function.extend emb (raw X) 0)
  have hinner : ∀ X Y,
      inner ℝ (vec X) (vec Y) =
        ∏ i : Fin n, ∏ g : Fin t.nGen,
          (oR (zOutIdx eZ (X i) g, (X i).outR g) (zOutIdx eZ (Y i) g, (Y i).outR g) *
           iR (zIncIdx eZ (X i) g, (X i).incR g) (zIncIdx eZ (Y i) g, (Y i).incR g)) := by
    intro X Y
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [vec, dotProduct, star_trivial]
    have hsum_emb : ∑ k : Fin (hilbDim t sw.R n),
        Function.extend emb (raw Y) 0 k * Function.extend emb (raw X) 0 k =
        ∑ p : Idx, raw X p * raw Y p := by
      have hsub : ∑ k ∈ Finset.univ.image emb,
          Function.extend emb (raw Y) 0 k * Function.extend emb (raw X) 0 k =
          ∑ k : Fin (hilbDim t sw.R n),
            Function.extend emb (raw Y) 0 k * Function.extend emb (raw X) 0 k := by
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
        have hnot : ¬ ∃ p, emb p = k := by
          intro ⟨p, hp⟩
          exact hk (Finset.mem_image.mpr ⟨p, mem_univ p, hp⟩)
        simp [Function.extend_apply' _ _ _ hnot]
      rw [← hsub, Finset.sum_image (fun _ _ _ _ h => emb.injective h)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [emb.injective.extend_apply, emb.injective.extend_apply, mul_comm]
    rw [hsum_emb]
    have hprod_sum : ∑ p : Idx, raw X p * raw Y p =
        ∏ i : Fin n, ∑ q : Fin t.nGen → Fin oR.rank × Fin iR.rank,
          ∏ g : Fin t.nGen,
            (vOut (zOutIdx eZ (X i) g, (X i).outR g) (q g).1 *
             vOut (zOutIdx eZ (Y i) g, (Y i).outR g) (q g).1) *
            (vInc (zIncIdx eZ (X i) g, (X i).incR g) (q g).2 *
             vInc (zIncIdx eZ (Y i) g, (Y i).incR g) (q g).2) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [raw, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      refine Finset.prod_congr rfl fun g _ => by ring
    rw [hprod_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hinner_g :
        (∑ q : Fin t.nGen → Fin oR.rank × Fin iR.rank,
          ∏ g : Fin t.nGen,
            (vOut (zOutIdx eZ (X i) g, (X i).outR g) (q g).1 *
             vOut (zOutIdx eZ (Y i) g, (Y i).outR g) (q g).1) *
            (vInc (zIncIdx eZ (X i) g, (X i).incR g) (q g).2 *
             vInc (zIncIdx eZ (Y i) g, (Y i).incR g) (q g).2)) =
        ∏ g : Fin t.nGen, ∑ r : Fin oR.rank × Fin iR.rank,
          (vOut (zOutIdx eZ (X i) g, (X i).outR g) r.1 *
           vOut (zOutIdx eZ (Y i) g, (Y i).outR g) r.1) *
          (vInc (zIncIdx eZ (X i) g, (X i).incR g) r.2 *
           vInc (zIncIdx eZ (Y i) g, (Y i).incR g) r.2) :=
      (Fintype.prod_sum (fun (g : Fin t.nGen) (r : Fin oR.rank × Fin iR.rank) =>
          (vOut (zOutIdx eZ (X i) g, (X i).outR g) r.1 *
           vOut (zOutIdx eZ (Y i) g, (Y i).outR g) r.1) *
          (vInc (zIncIdx eZ (X i) g, (X i).incR g) r.2 *
           vInc (zIncIdx eZ (Y i) g, (Y i).incR g) r.2))).symm
    rw [hinner_g]
    refine Finset.prod_congr rfl fun g _ => ?_
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum, hvOut, hvInc]
  refine ⟨vec, hinner, ?_, ?_⟩
  · intro X
    have hsq : inner ℝ (vec X) (vec X) = 1 := by
      rw [hinner]
      refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun g _ => ?_
      rw [(hdiag _).1, (hdiag _).2, mul_one]
    have hnsq : ‖vec X‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hsq]
    nlinarith [norm_nonneg (vec X)]
  · intro X Y hne i g
    rw [hinner] at hne
    have h1 := Finset.prod_ne_zero_iff.mp hne i (mem_univ i)
    have h2 := Finset.prod_ne_zero_iff.mp h1 g (mem_univ g)
    have h3 : oR (zOutIdx eZ (X i) g, (X i).outR g) (zOutIdx eZ (Y i) g, (Y i).outR g) ≠ 0 :=
      left_ne_zero_of_mul h2
    have h4 : iR (zIncIdx eZ (X i) g, (X i).incR g) (zIncIdx eZ (Y i) g, (Y i).incR g) ≠ 0 :=
      right_ne_zero_of_mul h2
    constructor
    · change toPairRatMatrix nZ sw.R sw.outQ (zOutIdx eZ (X i) g, (X i).outR g)
        (zOutIdx eZ (Y i) g, (Y i).outR g) ≠ 0
      intro h0
      apply h3
      simp [oR, realOutMat, h0]
    · change toPairRatMatrix nZ sw.R sw.incQ (zIncIdx eZ (X i) g, (X i).incR g)
        (zIncIdx eZ (Y i) g, (Y i).incR g) ≠ 0
      intro h0
      apply h4
      simp [iR, realIncMat, h0]

/-! ## Part 3: Local-record balance `eq. (1)` via Tests 3 (`𝔽_53`) and 4 (`𝔽_71`) -/

/-- Number of outgoing ports of type `(g, o)` in word `X`. -/
noncomputable def outCount {t : PermTestData} {R n : ℕ}
    (X : Fin n → FullLetter t R) (g : Fin t.nGen) (o : PortRecord t) : ℕ :=
  (Finset.univ.filter fun i : Fin n => (X i).L.outRecord g = o).card

/-- Number of incoming ports of type `(g, o)` in word `X`. -/
noncomputable def incCount {t : PermTestData} {R n : ℕ}
    (X : Fin n → FullLetter t R) (g : Fin t.nGen) (o : PortRecord t) : ℕ :=
  (Finset.univ.filter fun i : Fin n => (X i).L.incRecord g = o).card

/-- Local record discrepancy `d_{g,o}(X) = outCount - incCount`. -/
noncomputable def dExp {t : PermTestData} {R n : ℕ}
    (X : Fin n → FullLetter t R) (g : Fin t.nGen) (o : PortRecord t) : ℤ :=
  (outCount X g o : ℤ) - (incCount X g o : ℤ)

/-- Rational weight `f(X) = ∏_{g, o} p_{g, o}^{d_{g, o}(X)}`. -/
noncomputable def weightRat {t : PermTestData} {R n : ℕ}
    (X : Fin n → FullLetter t R) : ℚ :=
  ∏ g : Fin t.nGen, ∏ o : PortRecord t, (portPrime t g o : ℚ) ^ (dExp X g o)

/-- Real weight `f(X) ∈ ℝ`. -/
noncomputable def weightReal {t : PermTestData} {R n : ℕ}
    (X : Fin n → FullLetter t R) : ℝ :=
  (weightRat X : ℝ)

theorem weightRat_pos {t : PermTestData} {R n : ℕ} (X : Fin n → FullLetter t R) :
    0 < weightRat X := by
  refine Finset.prod_pos fun g _ => Finset.prod_pos fun o _ => ?_
  exact zpow_pos (Nat.cast_pos.mpr (portPrime_prime t g o).pos) _

theorem weightReal_pos {t : PermTestData} {R n : ℕ} (X : Fin n → FullLetter t R) :
    0 < weightReal X := by
  unfold weightReal
  exact Rat.cast_pos.mpr (weightRat_pos X)

theorem prod_portPrime_outRecord {t : PermTestData} {R n : ℕ}
    (X : Fin n → FullLetter t R) (g : Fin t.nGen) :
    ∏ i : Fin n, (portPrime t g ((X i).L.outRecord g) : ℝ) =
      ∏ o : PortRecord t, (portPrime t g o : ℝ) ^ (outCount X g o) := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun i => (X i).L.outRecord g)
    (t := Finset.univ) (fun _ _ => mem_univ _)]
  refine Finset.prod_congr rfl fun o _ => ?_
  rw [Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])]
  rw [Finset.prod_const, outCount]

theorem prod_portPrime_incRecord {t : PermTestData} {R n : ℕ}
    (X : Fin n → FullLetter t R) (g : Fin t.nGen) :
    ∏ i : Fin n, (portPrime t g ((X i).L.incRecord g) : ℝ) =
      ∏ o : PortRecord t, (portPrime t g o : ℝ) ^ (incCount X g o) := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun i => (X i).L.incRecord g)
    (t := Finset.univ) (fun _ _ => mem_univ _)]
  refine Finset.prod_congr rfl fun o _ => ?_
  rw [Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])]
  rw [Finset.prod_const, incCount]

theorem weightReal_eq_ratio {t : PermTestData} {R n : ℕ} (X : Fin n → FullLetter t R) :
    weightReal X =
      (∏ i : Fin n, ∏ g : Fin t.nGen, (portPrime t g ((X i).L.outRecord g) : ℝ)) /
      (∏ i : Fin n, ∏ g : Fin t.nGen, (portPrime t g ((X i).L.incRecord g) : ℝ)) := by
  rw [Finset.prod_comm, Finset.prod_comm (f := fun i g => (portPrime t g ((X i).L.incRecord g) : ℝ))]
  simp only [prod_portPrime_outRecord, prod_portPrime_incRecord]
  rw [← Finset.prod_div_distrib]
  simp only [weightReal, weightRat, Rat.cast_prod, Rat.cast_zpow, Rat.cast_natCast]
  refine Finset.prod_congr rfl fun g _ => ?_
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun o _ => ?_
  have hp : (portPrime t g o : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (portPrime_prime t g o).ne_zero
  rw [dExp, zpow_sub₀ hp, zpow_natCast, zpow_natCast]

theorem secondCoord_lt {t : PermTestData} (g : Fin t.nGen) (o : PortRecord t)
    (a : Fin (Wg t g)) :
    secondCoord t g o a < Wg t g / portPrime t g o := by
  unfold secondCoord
  have hdvd : portPrime t g o ∣ Wg t g := portPrime_dvd_Wg t g o
  have hmul : portPrime t g o * (Wg t g / portPrime t g o) = Wg t g := Nat.mul_div_cancel' hdvd
  exact Nat.div_lt_of_lt_mul (hmul.symm ▸ a.isLt)

theorem firstCoord_lt {t : PermTestData} (g : Fin t.nGen) (o : PortRecord t)
    (a : Fin (Wg t g)) :
    firstCoord t g o a < portPrime t g o :=
  Nat.mod_lt a.val (portPrime_prime t g o).pos

theorem Wg_div_portPrime_pos {t : PermTestData} (g : Fin t.nGen) (o : PortRecord t) :
    0 < Wg t g / portPrime t g o := by
  have hdvd := portPrime_dvd_Wg t g o
  have hpos := Wg_pos t g
  have hmul := Nat.mul_div_cancel' hdvd
  by_contra h
  push Not at h
  have h0 : Wg t g / portPrime t g o = 0 := Nat.eq_zero_of_le_zero h
  rw [h0, mul_zero] at hmul
  omega

/-- Generic finite-field port rank bound: if any two distinct elements of `S` fail `portsPass` at
field `k` (with prime `p`), then `S.card ≤ (sw.R ^ t.nGen) ^ n`. -/
theorem card_le_R_pow_of_ports_sep {t : PermTestData} {sw : SwitchData}
    {eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))} {n : ℕ}
    {p : ℕ} [Fact p.Prime]
    (oM iM : Matrix (Fin (max 1 (Fintype.card (PortZ t))) × Fin sw.R)
                    (Fin (max 1 (Fintype.card (PortZ t))) × Fin sw.R) (ZMod p))
    (hoDiag : ∀ x, oM x x = 1) (hiDiag : ∀ x, iM x x = 1)
    (hrank : oM.rank * iM.rank ≤ sw.R)
    (S : Finset (Fin n → FullLetter t sw.R))
    (hsep : ∀ X ∈ S, ∀ Y ∈ S, X ≠ Y →
      ∃ (i : Fin n) (g : Fin t.nGen),
        oM (zOutIdx eZ (X i) g, (X i).outR g) (zOutIdx eZ (Y i) g, (Y i).outR g) = 0 ∨
        iM (zIncIdx eZ (X i) g, (X i).incR g) (zIncIdx eZ (Y i) g, (Y i).incR g) = 0) :
    S.card ≤ (sw.R ^ t.nGen) ^ n := by
  classical
  obtain ⟨Lo, Ro, hLRo, _⟩ := supported_factor oM (Finset.univ : Finset (Fin oM.rank)) (by simp)
  obtain ⟨Li, Ri, hLRi, _⟩ := supported_factor iM (Finset.univ : Finset (Fin iM.rank)) (by simp)
  let J := Fin n × Fin t.nGen × Bool
  let D : J → Type := fun j => Fin (if j.2.2 then iM.rank else oM.rank)
  let L : ↥S → (j : J) → D j → ZMod p := fun X j =>
    match j with
    | (i, g, false) => Lo (zOutIdx eZ (X.1 i) g, (X.1 i).outR g)
    | (i, g, true) => Li (zIncIdx eZ (X.1 i) g, (X.1 i).incR g)
  let R : ↥S → (j : J) → D j → ZMod p := fun X j =>
    match j with
    | (i, g, false) => Ro (zOutIdx eZ (X.1 i) g, (X.1 i).outR g)
    | (i, g, true) => Ri (zIncIdx eZ (X.1 i) g, (X.1 i).incR g)
  have hd : ∀ (X : ↥S) (j : J), ∑ r : D j, L X j r * R X j r = 1 := by
    intro X ⟨i, g, b⟩
    cases b
    · exact (hLRo _ _).trans (hoDiag _)
    · exact (hLRi _ _).trans (hiDiag _)
  have hs : ∀ (X Y : ↥S), X ≠ Y → ∃ j : J, ∑ r : D j, L X j r * R Y j r = 0 := by
    intro X Y hne
    obtain ⟨i, g, h0 | h0⟩ := hsep X.1 X.2 Y.1 Y.2 (fun h => hne (Subtype.ext h))
    · exact ⟨(i, g, false), (hLRo _ _).trans h0⟩
    · exact ⟨(i, g, true), (hLRi _ _).trans h0⟩
  have hbound := tensor_bound (K := ZMod p) (D := D) L R hd hs
  rw [Fintype.card_coe] at hbound
  have hprod : ∏ j : J, Fintype.card (D j) = ((oM.rank * iM.rank) ^ t.nGen) ^ n := by
    simp [J, D, Fintype.prod_prod_type, mul_comm iM.rank oM.rank]
  rw [hprod] at hbound
  exact hbound.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left hrank _) _)

noncomputable instance instDecidableEqPortRecord (t : PermTestData) :
    DecidableEq (PortRecord t) := Classical.decEq _

/-- Exact count of guesses in `((i : Fin n) → (g : Fin t.nGen) → (o : PortRecord t) → Fin (A g o) × Fin (B g o))`
matching a prescribed value at one outgoing record and one incoming record per `(i, g)`. -/
theorem card_matching_guesses {t : PermTestData} {n : ℕ}
    (A B : Fin t.nGen → PortRecord t → ℕ)
    (hA : ∀ g o, 0 < A g o) (hB : ∀ g o, 0 < B g o)
    (oOut oInc : Fin n → Fin t.nGen → PortRecord t)
    (vOut : ∀ i g, Fin (A g (oOut i g)))
    (vInc : ∀ i g, Fin (B g (oInc i g))) :
    let Guess := (i : Fin n) → (g : Fin t.nGen) → (o : PortRecord t) → Fin (A g o) × Fin (B g o)
    ((Finset.univ.filter fun G : Guess =>
      ∀ i g, (G i g (oOut i g)).1 = vOut i g ∧ (G i g (oInc i g)).2 = vInc i g).card : ℝ) /
      (Fintype.card Guess : ℝ) =
      (∏ i : Fin n, ∏ g : Fin t.nGen, (A g (oOut i g) : ℝ) * (B g (oInc i g) : ℝ))⁻¹ := by
  classical
  intro Guess
  let PredA : (i : Fin n) → (g : Fin t.nGen) → (o : PortRecord t) → Fin (A g o) → Prop :=
    fun i g o x => ∀ h : o = oOut i g, h ▸ x = vOut i g
  let PredB : (i : Fin n) → (g : Fin t.nGen) → (o : PortRecord t) → Fin (B g o) → Prop :=
    fun i g o y => ∀ h : o = oInc i g, h ▸ y = vInc i g
  let F := Finset.univ.filter fun G : Guess =>
    ∀ i g, (G i g (oOut i g)).1 = vOut i g ∧ (G i g (oInc i g)).2 = vInc i g
  let eMatch : ↥F ≃
      ((i : Fin n) → (g : Fin t.nGen) → (o : PortRecord t) →
        {x : Fin (A g o) // PredA i g o x} × {y : Fin (B g o) // PredB i g o y}) :=
    { toFun := fun G i g o =>
        (⟨(G.1 i g o).1, fun h => by subst h; exact ((Finset.mem_filter.mp G.2).2 i g).1⟩,
         ⟨(G.1 i g o).2, fun h => by subst h; exact ((Finset.mem_filter.mp G.2).2 i g).2⟩)
      invFun := fun H =>
        ⟨fun i g o => ((H i g o).1.1, (H i g o).2.1), Finset.mem_filter.mpr ⟨mem_univ _,
          fun i g => ⟨(H i g (oOut i g)).1.2 rfl, (H i g (oInc i g)).2.2 rfl⟩⟩⟩
      left_inv := fun G => by ext i g o <;> rfl
      right_inv := fun H => by ext i g o <;> rfl }
  have hcardF : F.card =
      ∏ i : Fin n, ∏ g : Fin t.nGen, ∏ o : PortRecord t,
        ((if o = oOut i g then 1 else A g o) * (if o = oInc i g then 1 else B g o)) := by
    rw [← Fintype.card_coe, Fintype.card_congr eMatch]
    simp only [Fintype.card_pi, Fintype.card_prod]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun g _ =>
      Finset.prod_congr rfl fun o _ => ?_
    congr 1
    · by_cases h : o = oOut i g
      · subst h
        simp only [↓reduceIte]
        have : Unique {x : Fin (A g (oOut i g)) // PredA i g (oOut i g) x} :=
          { default := ⟨vOut i g, fun _ => rfl⟩
            uniq := fun ⟨x, hx⟩ => Subtype.ext (hx rfl) }
        exact Fintype.card_unique
      · simp only [h, ↓reduceIte]
        have heq : {x : Fin (A g o) // PredA i g o x} ≃ Fin (A g o) :=
          { toFun := Subtype.val
            invFun := fun x => ⟨x, fun h' => absurd h' h⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr heq, Fintype.card_fin]
    · by_cases h : o = oInc i g
      · subst h
        simp only [↓reduceIte]
        have : Unique {y : Fin (B g (oInc i g)) // PredB i g (oInc i g) y} :=
          { default := ⟨vInc i g, fun _ => rfl⟩
            uniq := fun ⟨y, hy⟩ => Subtype.ext (hy rfl) }
        exact Fintype.card_unique
      · simp only [h, ↓reduceIte]
        have heq : {y : Fin (B g o) // PredB i g o y} ≃ Fin (B g o) :=
          { toFun := Subtype.val
            invFun := fun y => ⟨y, fun h' => absurd h' h⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr heq, Fintype.card_fin]
  have hcardG : Fintype.card Guess =
      ∏ i : Fin n, ∏ g : Fin t.nGen, ∏ o : PortRecord t, (A g o * B g o) := by
    simp only [Guess, Fintype.card_pi, Fintype.card_prod, Fintype.card_fin]
  have hG_pos : (0 : ℝ) < (Fintype.card Guess : ℝ) := by
    rw [hcardG]
    exact Nat.cast_pos.mpr (Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ =>
      Finset.prod_pos fun o _ => Nat.mul_pos (hA _ o) (hB _ o))
  have hmul : (F.card : ℝ) * (∏ i : Fin n, ∏ g : Fin t.nGen, (A g (oOut i g) : ℝ) * (B g (oInc i g) : ℝ)) =
      (Fintype.card Guess : ℝ) := by
    rw [hcardF, hcardG]
    push_cast
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun g _ => ?_
    have hA_prod : (∏ o : PortRecord t, (if o = oOut i g then (1 : ℝ) else (A g o : ℝ))) *
        (A g (oOut i g) : ℝ) = ∏ o : PortRecord t, (A g o : ℝ) := by
      rw [← Finset.mul_prod_erase _ _ (mem_univ (oOut i g)),
          ← Finset.mul_prod_erase _ (fun o => (A g o : ℝ)) (mem_univ (oOut i g))]
      simp only [↓reduceIte, one_mul, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun o ho => ?_
      simp [Finset.ne_of_mem_erase ho]
    have hB_prod : (∏ o : PortRecord t, (if o = oInc i g then (1 : ℝ) else (B g o : ℝ))) *
        (B g (oInc i g) : ℝ) = ∏ o : PortRecord t, (B g o : ℝ) := by
      rw [← Finset.mul_prod_erase _ _ (mem_univ (oInc i g)),
          ← Finset.mul_prod_erase _ (fun o => (B g o : ℝ)) (mem_univ (oInc i g))]
      simp only [↓reduceIte, one_mul, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun o ho => ?_
      simp [Finset.ne_of_mem_erase ho]
    simp only [Finset.prod_mul_distrib]
    calc (∏ x : PortRecord t, if x = oOut i g then (1 : ℝ) else (A g x : ℝ)) *
         (∏ x : PortRecord t, if x = oInc i g then (1 : ℝ) else (B g x : ℝ)) *
         ((A g (oOut i g) : ℝ) * (B g (oInc i g) : ℝ))
        = ((∏ x : PortRecord t, if x = oOut i g then (1 : ℝ) else (A g x : ℝ)) * (A g (oOut i g) : ℝ)) *
          ((∏ x : PortRecord t, if x = oInc i g then (1 : ℝ) else (B g x : ℝ)) * (B g (oInc i g) : ℝ)) := by
          ring
      _ = (∏ x : PortRecord t, (A g x : ℝ)) * (∏ x : PortRecord t, (B g x : ℝ)) := by
          rw [hA_prod, hB_prod]
  have hden_pos : (0 : ℝ) < ∏ i : Fin n, ∏ g : Fin t.nGen, (A g (oOut i g) : ℝ) * (B g (oInc i g) : ℝ) :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun g _ =>
      mul_pos (Nat.cast_pos.mpr (hA g _)) (Nat.cast_pos.mpr (hB g _))
  rw [div_eq_iff hG_pos.ne', ← hmul]
  change (F.card : ℝ) = _
  rw [mul_left_comm, inv_mul_cancel₀ hden_pos.ne', mul_one]

/-- First inequality of `eq. (1)`: Test 3 (`𝔽_53`) averaging gives
`∑_{X ∈ 𝒞} f(X)⁻¹ ≤ Q^n`. -/
theorem test3_sum_inv_le {t : PermTestData} {sw : SwitchData}
    (hsw : sw.Valid (max 1 (Fintype.card (PortZ t))))
    {eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))} {n : ℕ}
    (𝒞 : Finset (Fin n → FullLetter t sw.R))
    (h𝒞 : IsCode (graphA t sw eZ) n 𝒞) :
    ∑ X ∈ 𝒞, (weightReal X)⁻¹ ≤ (QParam t sw.R : ℝ) ^ n := by
  classical
  let nZ := max 1 (Fintype.card (PortZ t))
  let A : Fin t.nGen → PortRecord t → ℕ := fun g o => portPrime t g o
  let B : Fin t.nGen → PortRecord t → ℕ := fun g o => Wg t g / portPrime t g o
  let Guess := (i : Fin n) → (g : Fin t.nGen) → (o : PortRecord t) → Fin (A g o) × Fin (B g o)
  have hA : ∀ g o, 0 < A g o := fun g o => (portPrime_prime t g o).pos
  have hB : ∀ g o, 0 < B g o := fun g o => Wg_div_portPrime_pos g o
  have hG_pos : (0 : ℝ) < (Fintype.card Guess : ℝ) := by
    have : 0 < Fintype.card Guess := by
      simp only [Guess, Fintype.card_pi, Fintype.card_prod, Fintype.card_fin]
      exact Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ =>
        Finset.prod_pos fun o _ => Nat.mul_pos (hA _ o) (hB _ o)
    exact Nat.cast_pos.mpr this
  let surv : Guess → (Fin n → FullLetter t sw.R) → Prop := fun G X =>
    ∀ i g, (G i g ((X i).L.outRecord g)).1 = ⟨firstCoord t g ((X i).L.outRecord g) ((X i).outA g),
              firstCoord_lt g _ _⟩ ∧
           (G i g ((X i).L.incRecord g)).2 = ⟨secondCoord t g ((X i).L.incRecord g) ((X i).incA g),
              secondCoord_lt g _ _⟩
  have hfiber : ∀ τ : Fin n → TagPair (tagPrime t),
      ∑ X ∈ 𝒞.filter (fun X => (fun i => (X i).L.centralTag) = τ), (weightReal X)⁻¹ ≤
        ((D0 t sw.R : ℝ) ^ n) := by
    intro τ
    let 𝒞τ := 𝒞.filter (fun X => (fun i => (X i).L.centralTag) = τ)
    have hsurv_bound : ∀ G : Guess, (𝒞τ.filter (fun X => surv G X)).card ≤ (sw.R ^ t.nGen) ^ n := by
      intro G
      apply card_le_R_pow_of_ports_sep (p := 53)
        (sw.out53.toPairMatrix 53 nZ sw.R) (sw.inc53.toPairMatrix 53 nZ sw.R)
        (fun x => (hsw.2.2.2.2.2.2.2.2.2.2.2.1 x).2.2.1)
        (fun x => (hsw.2.2.2.2.2.2.2.2.2.2.2.1 x).2.2.2.1)
        hsw.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      intro X hX Y hY hne
      have hX_mem : X ∈ 𝒞 := (Finset.mem_filter.mp (Finset.mem_filter.mp hX).1).1
      have hY_mem : Y ∈ 𝒞 := (Finset.mem_filter.mp (Finset.mem_filter.mp hY).1).1
      have hX_τ := (Finset.mem_filter.mp (Finset.mem_filter.mp hX).1).2
      have hY_τ := (Finset.mem_filter.mp (Finset.mem_filter.mp hY).1).2
      have hX_s : surv G X := (Finset.mem_filter.mp hX).2
      have hY_s : surv G Y := (Finset.mem_filter.mp hY).2
      obtain ⟨i, hi⟩ := h𝒞 X hX_mem Y hY_mem hne
      have hnt3 : ¬ test3 t sw eZ (X i) (Y i) := by
        intro ht3
        apply hi
        by_cases heq : X i = Y i
        · exact Or.inl heq
        · exact Or.inr ⟨heq, Or.inl (Or.inr (Or.inr (Or.inl ht3)))⟩
      have hnot_ports : ¬ portsPass t sw eZ 1 (X i) (Y i) := by
        intro hp
        apply hnt3
        refine ⟨hp, ?_, ?_, ?_⟩
        · exact (congrFun hX_τ i).trans (congrFun hY_τ i).symm
        · intro g ho
          have hx1 : (G i g ((X i).L.outRecord g)).1.val =
              firstCoord t g ((X i).L.outRecord g) ((X i).outA g) := congrArg Fin.val (hX_s i g).1
          have hy1 : (G i g ((Y i).L.outRecord g)).1.val =
              firstCoord t g ((Y i).L.outRecord g) ((Y i).outA g) := congrArg Fin.val (hY_s i g).1
          have hG : (G i g ((X i).L.outRecord g)).1.val = (G i g ((Y i).L.outRecord g)).1.val := by
            rw [ho]
          exact hx1.symm.trans (hG.trans hy1)
        · intro g ho
          have hx2 : (G i g ((X i).L.incRecord g)).2.val =
              secondCoord t g ((X i).L.incRecord g) ((X i).incA g) := congrArg Fin.val (hX_s i g).2
          have hy2 : (G i g ((Y i).L.incRecord g)).2.val =
              secondCoord t g ((Y i).L.incRecord g) ((Y i).incA g) := congrArg Fin.val (hY_s i g).2
          have hG : (G i g ((X i).L.incRecord g)).2.val = (G i g ((Y i).L.incRecord g)).2.val := by
            rw [ho]
          exact hx2.symm.trans (hG.trans hy2)
      simp only [portsPass, not_forall, not_and_or, SwitchData.outPass, SwitchData.incPass,
        not_ne_iff] at hnot_ports
      obtain ⟨g, h0 | h0⟩ := hnot_ports
      · exact ⟨i, g, Or.inl h0⟩
      · exact ⟨i, g, Or.inr h0⟩
    have hdouble : ∑ X ∈ 𝒞τ, ((Finset.univ.filter fun G : Guess => surv G X).card : ℝ) =
        ∑ G : Guess, ((𝒞τ.filter fun X => surv G X).card : ℝ) := by
      simp only [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_comm
    have hdouble_le : ∑ X ∈ 𝒞τ, ((Finset.univ.filter fun G : Guess => surv G X).card : ℝ) ≤
        (Fintype.card Guess : ℝ) * ((sw.R ^ t.nGen : ℝ) ^ n) := by
      rw [hdouble]
      calc ∑ G : Guess, ((𝒞τ.filter fun X => surv G X).card : ℝ)
          ≤ ∑ _G : Guess, ((sw.R ^ t.nGen : ℝ) ^ n) :=
            Finset.sum_le_sum fun G _ => by exact_mod_cast hsurv_bound G
        _ = (Fintype.card Guess : ℝ) * ((sw.R ^ t.nGen : ℝ) ^ n) := by
            simp [Finset.sum_const]
    have hdiv : ∑ X ∈ 𝒞τ, (((Finset.univ.filter fun G : Guess => surv G X).card : ℝ) /
        (Fintype.card Guess : ℝ)) ≤ (sw.R ^ t.nGen : ℝ) ^ n := by
      rw [← Finset.sum_div, div_le_iff₀ hG_pos, mul_comm]
      exact hdouble_le
    have hterm : ∀ X ∈ 𝒞τ,
        (((Finset.univ.filter fun G : Guess => surv G X).card : ℝ) / (Fintype.card Guess : ℝ)) =
          (((∏ g : Fin t.nGen, (Wg t g : ℝ)) ^ n)⁻¹) * (weightReal X)⁻¹ := by
      intro X _
      rw [card_matching_guesses A B hA hB
        (fun i g => (X i).L.outRecord g) (fun i g => (X i).L.incRecord g)
        (fun i g => ⟨firstCoord t g _ ((X i).outA g), firstCoord_lt g _ _⟩)
        (fun i g => ⟨secondCoord t g _ ((X i).incA g), secondCoord_lt g _ _⟩)]
      rw [weightReal_eq_ratio, inv_div]
      have hBcast : ∀ (i : Fin n) (g : Fin t.nGen),
          (B g ((X i).L.incRecord g) : ℝ) =
            (Wg t g : ℝ) / (portPrime t g ((X i).L.incRecord g) : ℝ) := by
        intro i g
        have hdvd := portPrime_dvd_Wg t g ((X i).L.incRecord g)
        have hpos : (portPrime t g ((X i).L.incRecord g) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (portPrime_prime t g _).ne_zero
        rw [eq_div_iff hpos]
        exact_mod_cast Nat.div_mul_cancel hdvd
      simp only [A, hBcast, Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      have hW_ne : (∏ g : Fin t.nGen, (Wg t g : ℝ)) ^ n ≠ 0 :=
        pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun g _ => Nat.cast_ne_zero.mpr (Wg_pos t g).ne')
      have hOut_ne : (∏ i : Fin n, ∏ g : Fin t.nGen, (portPrime t g ((X i).L.outRecord g) : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun _ _ => Finset.prod_ne_zero_iff.mpr fun g _ =>
          Nat.cast_ne_zero.mpr (portPrime_prime t g _).ne_zero
      have hInc_ne : (∏ i : Fin n, ∏ g : Fin t.nGen, (portPrime t g ((X i).L.incRecord g) : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun _ _ => Finset.prod_ne_zero_iff.mpr fun g _ =>
          Nat.cast_ne_zero.mpr (portPrime_prime t g _).ne_zero
      field_simp
    have hW_pos : (0 : ℝ) < (∏ g : Fin t.nGen, (Wg t g : ℝ)) ^ n :=
      pow_pos (Finset.prod_pos fun g _ => Nat.cast_pos.mpr (Wg_pos t g)) n
    have hrew : ∑ X ∈ 𝒞τ, (((∏ g : Fin t.nGen, (Wg t g : ℝ)) ^ n)⁻¹) * (weightReal X)⁻¹ ≤
        (sw.R ^ t.nGen : ℝ) ^ n := by
      simpa [Finset.sum_congr rfl hterm] using hdiv
    rw [← Finset.mul_sum] at hrew
    calc ∑ X ∈ 𝒞τ, (weightReal X)⁻¹
        ≤ (∏ g : Fin t.nGen, (Wg t g : ℝ)) ^ n * (sw.R ^ t.nGen : ℝ) ^ n := by
          have := mul_le_mul_of_nonneg_left hrew hW_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hW_pos.ne', one_mul] at this
      _ = ((D0 t sw.R : ℝ) ^ n) := by
          simp only [D0, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, mul_pow, mul_comm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun X i => (X i).L.centralTag)
    (t := Finset.univ) (fun _ _ => mem_univ _)]
  calc ∑ τ : Fin n → TagPair (tagPrime t),
        ∑ X ∈ 𝒞.filter (fun X => (fun i => (X i).L.centralTag) = τ), (weightReal X)⁻¹
      ≤ ∑ _τ : Fin n → TagPair (tagPrime t), ((D0 t sw.R : ℝ) ^ n) :=
        Finset.sum_le_sum fun τ _ => hfiber τ
    _ = (Fintype.card (Fin n → TagPair (tagPrime t)) : ℝ) * ((D0 t sw.R : ℝ) ^ n) := by
        simp [Finset.sum_const]
    _ = (QParam t sw.R : ℝ) ^ n := by
        simp only [QParam, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, mul_pow]

/-- Second inequality of `eq. (1)`: Test 4 (`𝔽_71`) averaging gives
`∑_{X ∈ 𝒞} f(X) ≤ Q^n`. -/
theorem test4_sum_le {t : PermTestData} {sw : SwitchData}
    (hsw : sw.Valid (max 1 (Fintype.card (PortZ t))))
    {eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))} {n : ℕ}
    (𝒞 : Finset (Fin n → FullLetter t sw.R))
    (h𝒞 : IsCode (graphA t sw eZ) n 𝒞) :
    ∑ X ∈ 𝒞, weightReal X ≤ (QParam t sw.R : ℝ) ^ n := by
  classical
  let nZ := max 1 (Fintype.card (PortZ t))
  let A : Fin t.nGen → PortRecord t → ℕ := fun g o => Wg t g / portPrime t g o
  let B : Fin t.nGen → PortRecord t → ℕ := fun g o => portPrime t g o
  let Guess := (i : Fin n) → (g : Fin t.nGen) → (o : PortRecord t) → Fin (A g o) × Fin (B g o)
  have hA : ∀ g o, 0 < A g o := fun g o => Wg_div_portPrime_pos g o
  have hB : ∀ g o, 0 < B g o := fun g o => (portPrime_prime t g o).pos
  have hG_pos : (0 : ℝ) < (Fintype.card Guess : ℝ) := by
    have : 0 < Fintype.card Guess := by
      simp only [Guess, Fintype.card_pi, Fintype.card_prod, Fintype.card_fin]
      exact Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ =>
        Finset.prod_pos fun o _ => Nat.mul_pos (hA _ o) (hB _ o)
    exact Nat.cast_pos.mpr this
  let surv : Guess → (Fin n → FullLetter t sw.R) → Prop := fun G X =>
    ∀ i g, (G i g ((X i).L.outRecord g)).1 = ⟨secondCoord t g ((X i).L.outRecord g) ((X i).outA g),
              secondCoord_lt g _ _⟩ ∧
           (G i g ((X i).L.incRecord g)).2 = ⟨firstCoord t g ((X i).L.incRecord g) ((X i).incA g),
              firstCoord_lt g _ _⟩
  have hfiber : ∀ τ : Fin n → TagPair (tagPrime t),
      ∑ X ∈ 𝒞.filter (fun X => (fun i => (X i).L.centralTag) = τ), weightReal X ≤
        ((D0 t sw.R : ℝ) ^ n) := by
    intro τ
    let 𝒞τ := 𝒞.filter (fun X => (fun i => (X i).L.centralTag) = τ)
    have hsurv_bound : ∀ G : Guess, (𝒞τ.filter (fun X => surv G X)).card ≤ (sw.R ^ t.nGen) ^ n := by
      intro G
      apply card_le_R_pow_of_ports_sep (p := 71)
        (sw.out71.toPairMatrix 71 nZ sw.R) (sw.inc71.toPairMatrix 71 nZ sw.R)
        (fun x => (hsw.2.2.2.2.2.2.2.2.2.2.2.1 x).2.2.2.2.1)
        (fun x => (hsw.2.2.2.2.2.2.2.2.2.2.2.1 x).2.2.2.2.2.1)
        hsw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      intro X hX Y hY hne
      have hX_mem : X ∈ 𝒞 := (Finset.mem_filter.mp (Finset.mem_filter.mp hX).1).1
      have hY_mem : Y ∈ 𝒞 := (Finset.mem_filter.mp (Finset.mem_filter.mp hY).1).1
      have hX_τ := (Finset.mem_filter.mp (Finset.mem_filter.mp hX).1).2
      have hY_τ := (Finset.mem_filter.mp (Finset.mem_filter.mp hY).1).2
      have hX_s : surv G X := (Finset.mem_filter.mp hX).2
      have hY_s : surv G Y := (Finset.mem_filter.mp hY).2
      obtain ⟨i, hi⟩ := h𝒞 X hX_mem Y hY_mem hne
      have hnt4 : ¬ test4 t sw eZ (X i) (Y i) := by
        intro ht4
        apply hi
        by_cases heq : X i = Y i
        · exact Or.inl heq
        · exact Or.inr ⟨heq, Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ht4))))⟩
      have hnot_ports : ¬ portsPass t sw eZ 2 (X i) (Y i) := by
        intro hp
        apply hnt4
        refine ⟨hp, ?_, ?_, ?_⟩
        · exact (congrFun hX_τ i).trans (congrFun hY_τ i).symm
        · intro g ho
          have hx1 : (G i g ((X i).L.outRecord g)).1.val =
              secondCoord t g ((X i).L.outRecord g) ((X i).outA g) := congrArg Fin.val (hX_s i g).1
          have hy1 : (G i g ((Y i).L.outRecord g)).1.val =
              secondCoord t g ((Y i).L.outRecord g) ((Y i).outA g) := congrArg Fin.val (hY_s i g).1
          have hG : (G i g ((X i).L.outRecord g)).1.val = (G i g ((Y i).L.outRecord g)).1.val := by
            rw [ho]
          exact hx1.symm.trans (hG.trans hy1)
        · intro g ho
          have hx2 : (G i g ((X i).L.incRecord g)).2.val =
              firstCoord t g ((X i).L.incRecord g) ((X i).incA g) := congrArg Fin.val (hX_s i g).2
          have hy2 : (G i g ((Y i).L.incRecord g)).2.val =
              firstCoord t g ((Y i).L.incRecord g) ((Y i).incA g) := congrArg Fin.val (hY_s i g).2
          have hG : (G i g ((X i).L.incRecord g)).2.val = (G i g ((Y i).L.incRecord g)).2.val := by
            rw [ho]
          exact hx2.symm.trans (hG.trans hy2)
      simp only [portsPass, not_forall, not_and_or, SwitchData.outPass, SwitchData.incPass,
        not_ne_iff] at hnot_ports
      obtain ⟨g, h0 | h0⟩ := hnot_ports
      · exact ⟨i, g, Or.inl h0⟩
      · exact ⟨i, g, Or.inr h0⟩
    have hdouble : ∑ X ∈ 𝒞τ, ((Finset.univ.filter fun G : Guess => surv G X).card : ℝ) =
        ∑ G : Guess, ((𝒞τ.filter fun X => surv G X).card : ℝ) := by
      simp only [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_comm
    have hdouble_le : ∑ X ∈ 𝒞τ, ((Finset.univ.filter fun G : Guess => surv G X).card : ℝ) ≤
        (Fintype.card Guess : ℝ) * ((sw.R ^ t.nGen : ℝ) ^ n) := by
      rw [hdouble]
      calc ∑ G : Guess, ((𝒞τ.filter fun X => surv G X).card : ℝ)
          ≤ ∑ _G : Guess, ((sw.R ^ t.nGen : ℝ) ^ n) :=
            Finset.sum_le_sum fun G _ => by exact_mod_cast hsurv_bound G
        _ = (Fintype.card Guess : ℝ) * ((sw.R ^ t.nGen : ℝ) ^ n) := by
            simp [Finset.sum_const]
    have hdiv : ∑ X ∈ 𝒞τ, (((Finset.univ.filter fun G : Guess => surv G X).card : ℝ) /
        (Fintype.card Guess : ℝ)) ≤ (sw.R ^ t.nGen : ℝ) ^ n := by
      rw [← Finset.sum_div, div_le_iff₀ hG_pos, mul_comm]
      exact hdouble_le
    have hterm : ∀ X ∈ 𝒞τ,
        (((Finset.univ.filter fun G : Guess => surv G X).card : ℝ) / (Fintype.card Guess : ℝ)) =
          (((∏ g : Fin t.nGen, (Wg t g : ℝ)) ^ n)⁻¹) * weightReal X := by
      intro X _
      rw [card_matching_guesses A B hA hB
        (fun i g => (X i).L.outRecord g) (fun i g => (X i).L.incRecord g)
        (fun i g => ⟨secondCoord t g _ ((X i).outA g), secondCoord_lt g _ _⟩)
        (fun i g => ⟨firstCoord t g _ ((X i).incA g), firstCoord_lt g _ _⟩)]
      rw [weightReal_eq_ratio]
      have hAcast : ∀ (i : Fin n) (g : Fin t.nGen),
          (A g ((X i).L.outRecord g) : ℝ) =
            (Wg t g : ℝ) / (portPrime t g ((X i).L.outRecord g) : ℝ) := by
        intro i g
        have hdvd := portPrime_dvd_Wg t g ((X i).L.outRecord g)
        have hpos : (portPrime t g ((X i).L.outRecord g) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (portPrime_prime t g _).ne_zero
        rw [eq_div_iff hpos]
        exact_mod_cast Nat.div_mul_cancel hdvd
      simp only [B, hAcast, Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      have hW_ne : (∏ g : Fin t.nGen, (Wg t g : ℝ)) ^ n ≠ 0 :=
        pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun g _ => Nat.cast_ne_zero.mpr (Wg_pos t g).ne')
      have hOut_ne : (∏ i : Fin n, ∏ g : Fin t.nGen, (portPrime t g ((X i).L.outRecord g) : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun _ _ => Finset.prod_ne_zero_iff.mpr fun g _ =>
          Nat.cast_ne_zero.mpr (portPrime_prime t g _).ne_zero
      have hInc_ne : (∏ i : Fin n, ∏ g : Fin t.nGen, (portPrime t g ((X i).L.incRecord g) : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun _ _ => Finset.prod_ne_zero_iff.mpr fun g _ =>
          Nat.cast_ne_zero.mpr (portPrime_prime t g _).ne_zero
      field_simp
    have hW_pos : (0 : ℝ) < (∏ g : Fin t.nGen, (Wg t g : ℝ)) ^ n :=
      pow_pos (Finset.prod_pos fun g _ => Nat.cast_pos.mpr (Wg_pos t g)) n
    have hrew : ∑ X ∈ 𝒞τ, (((∏ g : Fin t.nGen, (Wg t g : ℝ)) ^ n)⁻¹) * weightReal X ≤
        (sw.R ^ t.nGen : ℝ) ^ n := by
      simpa [Finset.sum_congr rfl hterm] using hdiv
    rw [← Finset.mul_sum] at hrew
    calc ∑ X ∈ 𝒞τ, weightReal X
        ≤ (∏ g : Fin t.nGen, (Wg t g : ℝ)) ^ n * (sw.R ^ t.nGen : ℝ) ^ n := by
          have := mul_le_mul_of_nonneg_left hrew hW_pos.le
          rwa [← mul_assoc, mul_inv_cancel₀ hW_pos.ne', one_mul] at this
      _ = ((D0 t sw.R : ℝ) ^ n) := by
          simp only [D0, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, mul_pow, mul_comm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun X i => (X i).L.centralTag)
    (t := Finset.univ) (fun _ _ => mem_univ _)]
  calc ∑ τ : Fin n → TagPair (tagPrime t),
        ∑ X ∈ 𝒞.filter (fun X => (fun i => (X i).L.centralTag) = τ), weightReal X
      ≤ ∑ _τ : Fin n → TagPair (tagPrime t), ((D0 t sw.R : ℝ) ^ n) :=
        Finset.sum_le_sum fun τ _ => hfiber τ
    _ = (Fintype.card (Fin n → TagPair (tagPrime t)) : ℝ) * ((D0 t sw.R : ℝ) ^ n) := by
        simp [Finset.sum_const]
    _ = (QParam t sw.R : ℝ) ^ n := by
        simp only [QParam, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, mul_pow]

/-- In any full code `𝒞` of size `Q^n`, every word `X ∈ 𝒞` has exact local-record balance
`outCount X g o = incCount X g o`. -/
theorem full_code_record_balanced {t : PermTestData} {sw : SwitchData}
    (hsw : sw.Valid (max 1 (Fintype.card (PortZ t))))
    {eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))} {n : ℕ}
    (𝒞 : Finset (Fin n → FullLetter t sw.R))
    (h𝒞 : IsCode (graphA t sw eZ) n 𝒞)
    (hcard : 𝒞.card = (QParam t sw.R) ^ n) :
    ∀ X ∈ 𝒞, ∀ (g : Fin t.nGen) (o : PortRecord t), outCount X g o = incCount X g o := by
  have h1 : ∑ X : ↥𝒞, (weightReal X.1)⁻¹ ≤ Fintype.card (↥𝒞) := by
    rw [Fintype.card_coe, hcard, Finset.sum_coe_sort 𝒞 (fun X => (weightReal X)⁻¹)]
    simpa using test3_sum_inv_le hsw 𝒞 h𝒞
  have h2 : ∑ X : ↥𝒞, weightReal X.1 ≤ Fintype.card (↥𝒞) := by
    rw [Fintype.card_coe, hcard, Finset.sum_coe_sort 𝒞 (fun X => weightReal X)]
    simpa using test4_sum_le hsw 𝒞 h𝒞
  have hone := sec4_weights_force_one_proved (fun X : ↥𝒞 => weightReal X.1)
    (fun X => weightReal_pos X.1) h1 h2
  intro X hX g o
  have hwr : weightRat X = 1 := by
    have hreal : (weightRat X : ℝ) = ((1 : ℚ) : ℝ) := by simpa [weightReal] using hone ⟨X, hX⟩
    exact Rat.cast_injective hreal
  have hprod : ∏ p : Fin t.nGen × PortRecord t,
      ((portPrime t p.1 p.2 : ℚ) ^ dExp X p.1 p.2) = 1 := by
    simpa [weightRat, Fintype.prod_prod_type] using hwr
  have hzero := sec4_exponents_zero_proved
    (fun p : Fin t.nGen × PortRecord t => portPrime t p.1 p.2)
    (fun p => portPrime_prime t p.1 p.2)
    (portPrime_injective t)
    (fun p => dExp X p.1 p.2)
    hprod (g, o)
  dsimp only at hzero
  unfold dExp at hzero
  omega

/-! ## Part 4: Per-word matched permutations -/

/-- From exact local-record balance, construct matched permutations `σ_X : Fin d → Perm (Fin n)`. -/
theorem exists_matched_perm {t : PermTestData} {R n : ℕ}
    {X : Fin n → FullLetter t R}
    (hbal : ∀ (g : Fin t.nGen) (o : PortRecord t), outCount X g o = incCount X g o) :
    ∃ σ : Fin t.nGen → Equiv.Perm (Fin n),
      ∀ (g : Fin t.nGen) (i : Fin n), (X i).L.outRecord g = (X (σ g i)).L.incRecord g := by
  classical
  have hg : ∀ g : Fin t.nGen,
      ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n, (X i).L.outRecord g = (X (π i)).L.incRecord g := by
    intro g
    have hfiber_eq : ∀ o : PortRecord t,
        Fintype.card {i : Fin n // (X i).L.outRecord g = o} =
        Fintype.card {j : Fin n // (X j).L.incRecord g = o} := by
      intro o
      have h := hbal g o
      unfold outCount incCount at h
      simp only [Fintype.card_subtype]
      convert h
    let eFib : (o : PortRecord t) →
        {i : Fin n // (X i).L.outRecord g = o} ≃ {j : Fin n // (X j).L.incRecord g = o} :=
      fun o => Fintype.equivOfCardEq (hfiber_eq o)
    let π : Equiv.Perm (Fin n) :=
      (Equiv.sigmaFiberEquiv (fun i : Fin n => (X i).L.outRecord g)).symm.trans
        ((Equiv.sigmaCongrRight eFib).trans
          (Equiv.sigmaFiberEquiv (fun j : Fin n => (X j).L.incRecord g)))
    refine ⟨π, fun i => ?_⟩
    have h1 : (X (π i)).L.incRecord g = (X i).L.outRecord g :=
      (eFib ((X i).L.outRecord g) ⟨i, rfl⟩).2
    exact h1.symm
  exact ⟨fun g => Classical.choose (hg g), fun g => Classical.choose_spec (hg g)⟩

/-- Along matched permutations `σ`, every displayed label in `W_{6h}` equals the central label at
the endpoint `actWord σ i w`. -/
theorem matched_atWord_eq {t : PermTestData} {R n : ℕ}
    {X : Fin n → FullLetter t R} {σ : Fin t.nGen → Equiv.Perm (Fin n)}
    (hmatch : ∀ (g : Fin t.nGen) (i : Fin n), (X i).L.outRecord g = (X (σ g i)).L.incRecord g) :
    ∀ {w : Word}, w ∈ wordBallList t.nGen (6 * testRadius t) →
      ∀ i : Fin n, (X i).L.atWord w = (X (actWord σ i w)).L.atWord [] := by
  intro w hw
  induction w with
  | nil => intro i; rfl
  | cons l ws ih =>
    intro i
    rcases l with ⟨g, inv⟩
    have hw' := (mem_wordBallList_iff _ _ _).mp hw
    have hg : g < t.nGen := hw'.2.2 (g, inv) (List.mem_cons_self ..)
    have hws : ws ∈ wordBallList t.nGen (6 * testRadius t) := by
      rw [mem_wordBallList_iff]
      refine ⟨isReducedWord_tail hw'.1, ?_, fun x hx => hw'.2.2 x (List.mem_cons_of_mem _ hx)⟩
      have := hw'.2.1; simp at this; omega
    have hmul : wordMul [(g, inv)] ws = (g, inv) :: ws := wordMul_cons_of_reduced hw'.1
    let g' : Fin t.nGen := ⟨g, hg⟩
    cases inv
    · have hm := congrFun (congrArg Prod.snd (hmatch g' i)) ⟨ws, hws⟩
      simp only [LogicalLetter.outRecord, LogicalLetter.incRecord] at hm
      conv_lhs => rw [← hmul]
      rw [hm, ih hws (σ g' i)]
      simp [actWord, hg, g']
    · have hm := congrFun (congrArg Prod.fst (hmatch g' ((σ g')⁻¹ i))) ⟨ws, hws⟩
      have hm' : (X ((σ g')⁻¹ i)).L.atWord ws = (X i).L.atWord (wordMul [(g, true)] ws) := by
        simpa [LogicalLetter.outRecord, LogicalLetter.incRecord, g'] using hm
      conv_lhs => rw [← hmul]
      rw [← hm', ih hws ((σ g')⁻¹ i)]
      simp [actWord, hg, g']

theorem matched_atWord_tag_eq {t : PermTestData} {R n : ℕ}
    {X : Fin n → FullLetter t R} {σ : Fin t.nGen → Equiv.Perm (Fin n)}
    (hmatch : ∀ (g : Fin t.nGen) (i : Fin n), (X i).L.outRecord g = (X (σ g i)).L.incRecord g)
    {w : Word} (hw : w ∈ wordBallList t.nGen (6 * testRadius t)) (i : Fin n) :
    ((X i).L.atWord w).2 = (X (actWord σ i w)).L.centralTag := by
  rw [matched_atWord_eq hmatch hw i]
  simp [LogicalLetter.atWord, LogicalLetter.centralTag, nil_mem_wordBallList]

/-! ## Part 5: Tag-fiber fullness (`𝔽_41`), allowed tag arrays, and orthonormal bases (`ℝ`) -/

/-- Upper bound `|𝒞_τ| ≤ D_0^n` for any central tag array `τ`, via Test 1 (`𝔽_41`). -/
theorem test1_tag_fiber_card_le {t : PermTestData} {sw : SwitchData}
    (hsw : sw.Valid (max 1 (Fintype.card (PortZ t))))
    {eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))} {n : ℕ}
    (𝒞 : Finset (Fin n → FullLetter t sw.R))
    (h𝒞 : IsCode (graphA t sw eZ) n 𝒞)
    (τ : Fin n → TagPair (tagPrime t)) :
    (𝒞.filter (fun X => (fun i => (X i).L.centralTag) = τ)).card ≤ (D0 t sw.R) ^ n := by
  classical
  let nZ := max 1 (Fintype.card (PortZ t))
  let o41 := sw.out41.toPairMatrix 41 nZ sw.R
  let i41 := sw.inc41.toPairMatrix 41 nZ sw.R
  have hoDiag : ∀ x, o41 x x = 1 := fun x => (hsw.2.2.2.2.2.2.2.2.2.2.2.1 x).1
  have hiDiag : ∀ x, i41 x x = 1 := fun x => (hsw.2.2.2.2.2.2.2.2.2.2.2.1 x).2.1
  have hrank : o41.rank * i41.rank ≤ sw.R := hsw.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨Lo, Ro, hLRo, _⟩ := supported_factor o41 (Finset.univ : Finset (Fin o41.rank)) (by simp)
  obtain ⟨Li, Ri, hLRi, _⟩ := supported_factor i41 (Finset.univ : Finset (Fin i41.rank)) (by simp)
  let 𝒞τ := 𝒞.filter (fun X => (fun i => (X i).L.centralTag) = τ)
  let J := (Fin n × Fin t.nGen × Bool) ⊕ (Fin n × Fin t.nGen)
  let D : J → Type := fun j =>
    Fin (match j with
      | Sum.inl (_, _, false) => o41.rank
      | Sum.inl (_, _, true) => i41.rank
      | Sum.inr (_, g) => Wg t g)
  let L : ↥𝒞τ → (j : J) → D j → ZMod 41 := fun X j =>
    match j with
    | Sum.inl (i, g, false) => Lo (zOutIdx eZ (X.1 i) g, (X.1 i).outR g)
    | Sum.inl (i, g, true) => Li (zIncIdx eZ (X.1 i) g, (X.1 i).incR g)
    | Sum.inr (i, g) => fun a => if a = (X.1 i).outA g then 1 else 0
  let R : ↥𝒞τ → (j : J) → D j → ZMod 41 := fun X j =>
    match j with
    | Sum.inl (i, g, false) => Ro (zOutIdx eZ (X.1 i) g, (X.1 i).outR g)
    | Sum.inl (i, g, true) => Ri (zIncIdx eZ (X.1 i) g, (X.1 i).incR g)
    | Sum.inr (i, g) => fun a => if a = (X.1 i).outA g then 1 else 0
  have hd : ∀ (X : ↥𝒞τ) (j : J), ∑ r : D j, L X j r * R X j r = 1 := by
    intro X j
    rcases j with ⟨i, g, b⟩ | ⟨i, g⟩
    · cases b
      · exact (hLRo _ _).trans (hoDiag _)
      · exact (hLRi _ _).trans (hiDiag _)
    · simp only [L, R]
      rw [Finset.sum_eq_single ((X.1 i).outA g)]
      · simp
      · intro b _ hne; simp [hne]
      · intro h; exact absurd (mem_univ _) h
  have hs : ∀ (X Y : ↥𝒞τ), X ≠ Y → ∃ j : J, ∑ r : D j, L X j r * R Y j r = 0 := by
    intro X Y hne
    have hX_mem : X.1 ∈ 𝒞 := (Finset.mem_filter.mp X.2).1
    have hY_mem : Y.1 ∈ 𝒞 := (Finset.mem_filter.mp Y.2).1
    have hX_τ := (Finset.mem_filter.mp X.2).2
    have hY_τ := (Finset.mem_filter.mp Y.2).2
    obtain ⟨i, hi⟩ := h𝒞 X.1 hX_mem Y.1 hY_mem (fun h => hne (Subtype.ext h))
    have hnt1 : ¬ test1 t sw eZ (X.1 i) (Y.1 i) := by
      intro ht1
      apply hi
      by_cases heq : X.1 i = Y.1 i
      · exact Or.inl heq
      · exact Or.inr ⟨heq, Or.inl (Or.inl ht1)⟩
    have htag : (X.1 i).L.centralTag = (Y.1 i).L.centralTag :=
      (congrFun hX_τ i).trans (congrFun hY_τ i).symm
    by_cases hout : (X.1 i).outA = (Y.1 i).outA
    · have hnot_ports : ¬ portsPass t sw eZ 0 (X.1 i) (Y.1 i) := fun hp => hnt1 ⟨hp, htag, hout⟩
      simp only [portsPass, not_forall, not_and_or, SwitchData.outPass, SwitchData.incPass,
        not_ne_iff] at hnot_ports
      obtain ⟨g, h0 | h0⟩ := hnot_ports
      · exact ⟨Sum.inl (i, g, false), (hLRo _ _).trans h0⟩
      · exact ⟨Sum.inl (i, g, true), (hLRi _ _).trans h0⟩
    · have hex : ∃ g : Fin t.nGen, (X.1 i).outA g ≠ (Y.1 i).outA g := by
        by_contra hall; push Not at hall; exact hout (funext hall)
      obtain ⟨g, hne_g⟩ := hex
      refine ⟨Sum.inr (i, g), ?_⟩
      simp only [L, R]
      rw [Finset.sum_eq_single ((Y.1 i).outA g)]
      · simp [hne_g.symm]
      · intro b _ hne; simp [hne]
      · intro h; exact absurd (mem_univ _) h
  have hbound := tensor_bound (K := ZMod 41) (D := D) L R hd hs
  rw [Fintype.card_coe] at hbound
  have hprod : ∏ j : J, Fintype.card (D j) =
      ((o41.rank * i41.rank) ^ t.nGen * ∏ g : Fin t.nGen, Wg t g) ^ n := by
    simp only [J, D, Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool,
      Fintype.card_fin, Finset.prod_const, Finset.card_univ, mul_comm i41.rank o41.rank, mul_pow]
  rw [hprod] at hbound
  exact hbound.trans (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hrank _)) _)

/-- Every central tag array `τ` has exact fiber cardinality `|𝒞_τ| = D_0^n`. -/
theorem full_code_tag_fiber_card {t : PermTestData} {sw : SwitchData}
    (hsw : sw.Valid (max 1 (Fintype.card (PortZ t))))
    {eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))} {n : ℕ}
    (𝒞 : Finset (Fin n → FullLetter t sw.R))
    (h𝒞 : IsCode (graphA t sw eZ) n 𝒞)
    (hcard : 𝒞.card = (QParam t sw.R) ^ n) :
    ∀ τ : Fin n → TagPair (tagPrime t),
      (𝒞.filter (fun X => (fun i => (X i).L.centralTag) = τ)).card = (D0 t sw.R) ^ n := by
  classical
  apply sec4_counts_full_proved
    (fun τ : Fin n → TagPair (tagPrime t) =>
      (𝒞.filter (fun X => (fun i => (X i).L.centralTag) = τ)).card)
    ((D0 t sw.R) ^ n)
  · exact test1_tag_fiber_card_le hsw 𝒞 h𝒞
  · rw [← Finset.card_eq_sum_card_fiberwise (s := 𝒞) (t := Finset.univ)
      (f := fun X : Fin n → FullLetter t sw.R => fun i => (X i).L.centralTag)
      (fun _ _ => mem_univ _), hcard]
    simp only [QParam, Fintype.card_fun, Fintype.card_fin, mul_pow]

/-- Sufficient condition on a central tag array `τ` ensuring that two words with the same `τ`
trigger no real detection (`hasDetection = false`) at any site. -/
def AllowedTagArray {t : PermTestData} {n : ℕ} (τ : Fin n → TagPair (tagPrime t)) : Prop :=
  (∀ j₁ j₂ a₁ a₂, (τ j₁).1 = .elem a₁ → (τ j₂).1 = .elem a₂ → a₁ = a₂) ∧
  (∀ j₁ j₂ a₁ a₂, (τ j₁).2 = .elem a₁ → (τ j₂).2 = .elem a₂ → a₁ = a₂) ∧
  (∀ k < (indexPairsList t).length,
    (∀ j, (τ j).1 ≠ .elem (tagA t k)) ∨ (∀ j, (τ j).2 ≠ .elem (tagB t k)))

/-- Standard singleton and double-marker central tag arrays of Section 4. -/
def singleTagB {t : PermTestData} {n : ℕ} (a : Fin (tagPrime t)) (x : Fin n) :
    Fin n → TagPair (tagPrime t) :=
  fun i => if i = x then (.elem a, .blank) else (.blank, .blank)

def singleTagC {t : PermTestData} {n : ℕ} (a : Fin (tagPrime t)) (y : Fin n) :
    Fin n → TagPair (tagPrime t) :=
  fun i => if i = y then (.blank, .elem a) else (.blank, .blank)

def doubleTag {t : PermTestData} {n : ℕ} (bVal cVal : TagVal (tagPrime t)) (x y : Fin n) :
    Fin n → TagPair (tagPrime t) :=
  fun i => (if i = x then bVal else .blank, if i = y then cVal else .blank)

theorem allowed_singleTagB {t : PermTestData} {n : ℕ} (a : Fin (tagPrime t)) (x : Fin n) :
    AllowedTagArray (singleTagB a x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j₁ j₂ a₁ a₂ h₁ h₂
    simp only [singleTagB] at h₁ h₂
    split_ifs at h₁ h₂
    simp_all
  · intro j₁ j₂ a₁ a₂ h₁ _
    simp only [singleTagB] at h₁
    split_ifs at h₁
  · intro k _
    right
    intro j
    simp only [singleTagB]
    split_ifs <;> simp

theorem allowed_singleTagC {t : PermTestData} {n : ℕ} (a : Fin (tagPrime t)) (y : Fin n) :
    AllowedTagArray (singleTagC a y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j₁ j₂ a₁ a₂ h₁ _
    simp only [singleTagC] at h₁
    split_ifs at h₁
  · intro j₁ j₂ a₁ a₂ h₁ h₂
    simp only [singleTagC] at h₁ h₂
    split_ifs at h₁ h₂
    simp_all
  · intro k _
    left
    intro j
    simp only [singleTagC]
    split_ifs <;> simp

theorem allowed_doubleTag_DD {t : PermTestData} {n : ℕ} (x y : Fin n) :
    AllowedTagArray (doubleTag (.elem (tagD t)) (.elem (tagD t)) x y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j₁ j₂ a₁ a₂ h₁ h₂
    simp only [doubleTag] at h₁ h₂
    split_ifs at h₁ h₂
    simp_all
  · intro j₁ j₂ a₁ a₂ h₁ h₂
    simp only [doubleTag] at h₁ h₂
    split_ifs at h₁ h₂
    simp_all
  · intro k hk
    left
    intro j
    simp only [doubleTag]
    split_ifs
    · intro h; exact tagA_ne_tagD hk (TagVal.elem.inj h).symm
    · simp

theorem allowed_doubleTag_DL {t : PermTestData} {n : ℕ} (x y : Fin n) :
    AllowedTagArray (doubleTag (.elem (tagD t)) .markL x y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j₁ j₂ a₁ a₂ h₁ h₂
    simp only [doubleTag] at h₁ h₂
    split_ifs at h₁ h₂
    simp_all
  · intro j₁ j₂ a₁ a₂ h₁ _
    simp only [doubleTag] at h₁
    split_ifs at h₁
  · intro k _
    right
    intro j
    simp only [doubleTag]
    split_ifs <;> simp

theorem allowed_doubleTag_LD {t : PermTestData} {n : ℕ} (x y : Fin n) :
    AllowedTagArray (doubleTag .markL (.elem (tagD t)) x y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j₁ j₂ a₁ a₂ h₁ _
    simp only [doubleTag] at h₁
    split_ifs at h₁
  · intro j₁ j₂ a₁ a₂ h₁ h₂
    simp only [doubleTag] at h₁ h₂
    split_ifs at h₁ h₂
    simp_all
  · intro k _
    left
    intro j
    simp only [doubleTag]
    split_ifs <;> simp

theorem isUnorderedPair_self_eq_false {α : Type*} [DecidableEq α] {a b x : α} (hab : a ≠ b) :
    isUnorderedPair a b x x = false := by
  simp only [isUnorderedPair, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  constructor
  · by_cases h : x = a
    · exact Or.inr (h ▸ hab)
    · exact Or.inl h
  · by_cases h : x = b
    · exact Or.inr (h ▸ hab.symm)
    · exact Or.inl h

/-- Two balanced words with the same allowed central tag array `τ` trigger no detection anywhere. -/
theorem no_detection_same_allowed_tag {t : PermTestData} {R n : ℕ}
    {τ : Fin n → TagPair (tagPrime t)} (hτ : AllowedTagArray τ)
    {X Y : Fin n → FullLetter t R}
    {σX σY : Fin t.nGen → Equiv.Perm (Fin n)}
    (hmX : ∀ g i, (X i).L.outRecord g = (X (σX g i)).L.incRecord g)
    (hmY : ∀ g i, (Y i).L.outRecord g = (Y (σY g i)).L.incRecord g)
    (hXτ : ∀ i, (X i).L.centralTag = τ i)
    (hYτ : ∀ i, (Y i).L.centralTag = τ i) (i : Fin n) :
    hasDetection t (fun w => ((X i).L.atWord w).2.1) (fun w => ((X i).L.atWord w).2.2)
                   (fun w => ((Y i).L.atWord w).2.1) (fun w => ((Y i).L.atWord w).2.2) = false := by
  have h26 : 2 * testRadius t ≤ 6 * testRadius t := by omega
  have hXval : ∀ w ∈ wordBallList t.nGen (2 * testRadius t),
      ((X i).L.atWord w).2 = τ (actWord σX i w) := fun w hw => by
    rw [matched_atWord_tag_eq hmX (wordBallList_mono h26 hw) i, hXτ]
  have hYval : ∀ w ∈ wordBallList t.nGen (2 * testRadius t),
      ((Y i).L.atWord w).2 = τ (actWord σY i w) := fun w hw => by
    rw [matched_atWord_tag_eq hmY (wordBallList_mono h26 hw) i, hYτ]
  have hnilX : ((X i).L.atWord []).2 = τ i := hXval [] (nil_mem_wordBallList _ _)
  have hnilY : ((Y i).L.atWord []).2 = τ i := hYval [] (nil_mem_wordBallList _ _)
  have hBe : ((X i).L.atWord []).2.1 = ((Y i).L.atWord []).2.1 := by rw [hnilX, hnilY]
  have hCe : ((X i).L.atWord []).2.2 = ((Y i).L.atWord []).2.2 := by rw [hnilX, hnilY]
  unfold hasDetection
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, List.any_eq_false, List.mem_range]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- r1
    intro w hw
    simp only [Bool.or_eq_false_iff, Bool.not_eq_true]
    rw [hXval w hw, hYval w hw]
    constructor
    · unfold rule1Pair
      cases h1 : (τ (actWord σX i w)).1 <;> cases h2 : (τ (actWord σY i w)).1 <;> try rfl
      have heq := hτ.1 _ _ _ _ h1 h2
      simp [heq]
    · unfold rule1Pair
      cases h1 : (τ (actWord σX i w)).2 <;> cases h2 : (τ (actWord σY i w)).2 <;> try rfl
      have heq := hτ.2.1 _ _ _ _ h1 h2
      simp [heq]
  · -- r2
    intro k hk
    simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.and_eq_false_iff]
    refine ⟨⟨Or.inl ?_, Or.inl ?_⟩, ?_⟩
    · rw [hBe]; exact isUnorderedPair_self_eq_false (by simp)
    · rw [hCe]; exact isUnorderedPair_self_eq_false (by simp)
    · have hget : (indexPairsList t).getD k ([], []) = (indexPairsList t)[k] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      have huv : (indexPairsList t)[k] ∈ indexPairsList t := List.getElem_mem hk
      rw [hget]
      rcases hpair : (indexPairsList t)[k] with ⟨u, v⟩
      rw [hpair] at huv
      obtain ⟨hu, hv, _⟩ := indexPairsList_mem_w2h huv
      rw [hXval u hu, hYval u hu, hXval v hv, hYval v hv]
      rcases hτ.2.2 k hk with hnoA | hnoB
      · simp [beq_eq_false_iff_ne, hnoA]
      · simp [beq_eq_false_iff_ne, hnoB]
  · -- r3
    rw [hBe, hCe]
    exact ⟨⟨⟨Or.inl (isUnorderedPair_self_eq_false (by simp)),
             Or.inl (isUnorderedPair_self_eq_false (by simp))⟩,
            Or.inl (isUnorderedPair_self_eq_false (by simp))⟩,
           Or.inl (isUnorderedPair_self_eq_false (by simp))⟩
  · -- r4B
    left; left; left; left
    rw [hBe]; simp
  · -- r4C
    left; left; left; left
    rw [hCe]; simp

/-- An outgoing `a`-setting at all `n` sites. -/
abbrev OutASetting (t : PermTestData) (n : ℕ) := Fin n → ∀ g : Fin t.nGen, Fin (Wg t g)

/-- Canonical default outgoing `a`-setting (all zeros). -/
noncomputable def defaultOutASetting (t : PermTestData) (n : ℕ) : OutASetting t n :=
  fun _ g => ⟨0, Wg_pos t g⟩

/-- Fiber of `𝒞` at central tag array `τ` and outgoing `a`-setting `aSet`. -/
noncomputable def codeFiber {t : PermTestData} {R n : ℕ}
    (𝒞 : Finset (Fin n → FullLetter t R))
    (τ : Fin n → TagPair (tagPrime t)) (aSet : OutASetting t n) :
    Finset (Fin n → FullLetter t R) :=
  𝒞.filter fun X => (fun i => (X i).L.centralTag) = τ ∧ (fun i => (X i).outA) = aSet

/-- For any allowed central tag array `τ` and outgoing setting `aSet`, the vectors `h_X`
for `X ∈ codeFiber 𝒞 τ aSet` are orthonormal. -/
theorem codeFiber_orthonormal {t : PermTestData} {sw : SwitchData}
    (hsw : sw.Valid (max 1 (Fintype.card (PortZ t))))
    {eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))} {n : ℕ}
    (𝒞 : Finset (Fin n → FullLetter t sw.R))
    (h𝒞 : IsCode (graphA t sw eZ) n 𝒞)
    (hcard : 𝒞.card = (QParam t sw.R) ^ n)
    (G : RealGramData t sw eZ n)
    {τ : Fin n → TagPair (tagPrime t)} (hτ : AllowedTagArray τ) (aSet : OutASetting t n) :
    Orthonormal ℝ (fun X : ↥(codeFiber 𝒞 τ aSet) => G.vec X.1) := by
  rw [orthonormal_iff_ite]
  intro X Y
  by_cases hXY : X = Y
  · subst hXY
    simp only [↓reduceIte, real_inner_self_eq_norm_sq, G.norm_eq_one, one_pow]
  · simp only [hXY, ↓reduceIte]
    by_contra hne
    have hX_mem : X.1 ∈ 𝒞 := (Finset.mem_filter.mp X.2).1
    have hY_mem : Y.1 ∈ 𝒞 := (Finset.mem_filter.mp Y.2).1
    have hX_τ := (Finset.mem_filter.mp X.2).2.1
    have hY_τ := (Finset.mem_filter.mp Y.2).2.1
    have hX_a := (Finset.mem_filter.mp X.2).2.2
    have hY_a := (Finset.mem_filter.mp Y.2).2.2
    have hbal := full_code_record_balanced hsw 𝒞 h𝒞 hcard
    obtain ⟨σX, hmX⟩ := exists_matched_perm (hbal X.1 hX_mem)
    obtain ⟨σY, hmY⟩ := exists_matched_perm (hbal Y.1 hY_mem)
    obtain ⟨i, hi⟩ := h𝒞 X.1 hX_mem Y.1 hY_mem (fun h => hXY (Subtype.ext h))
    apply hi
    by_cases heq : X.1 i = Y.1 i
    · exact Or.inl heq
    · refine Or.inr ⟨heq, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ?_))))⟩
      refine ⟨G.portsPass_of_inner_ne_zero X.1 Y.1 hne i,
        (congrFun hX_a i).trans (congrFun hY_a i).symm, ?_⟩
      exact no_detection_same_allowed_tag hτ hmX hmY (congrFun hX_τ) (congrFun hY_τ) i

/-- Every `(τ, aSet)` fiber with `AllowedTagArray τ` has exact cardinality `ℓ = R^{d n}`. -/
theorem codeFiber_card {t : PermTestData} {sw : SwitchData}
    (hsw : sw.Valid (max 1 (Fintype.card (PortZ t))))
    {eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))} {n : ℕ}
    (𝒞 : Finset (Fin n → FullLetter t sw.R))
    (h𝒞 : IsCode (graphA t sw eZ) n 𝒞)
    (hcard : 𝒞.card = (QParam t sw.R) ^ n)
    (G : RealGramData t sw eZ n)
    {τ : Fin n → TagPair (tagPrime t)} (hτ : AllowedTagArray τ) (aSet : OutASetting t n) :
    (codeFiber 𝒞 τ aSet).card = hilbDim t sw.R n := by
  classical
  have hle : ∀ a : OutASetting t n, (codeFiber 𝒞 τ a).card ≤ hilbDim t sw.R n := by
    intro a
    have horth := codeFiber_orthonormal hsw 𝒞 h𝒞 hcard G hτ a
    have hli := horth.linearIndependent
    have hfin := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, finrank_euclideanSpace_fin] at hfin
    exact hfin
  have hsum : ∑ a : OutASetting t n, (codeFiber 𝒞 τ a).card =
      Fintype.card (OutASetting t n) * hilbDim t sw.R n := by
    let 𝒞τ := 𝒞.filter (fun X => (fun i => (X i).L.centralTag) = τ)
    have hfib : ∀ a : OutASetting t n,
        codeFiber 𝒞 τ a = 𝒞τ.filter (fun X => (fun i => (X i).outA) = a) := by
      intro a; ext X; simp [codeFiber, 𝒞τ, and_assoc]
    simp_rw [hfib]
    rw [← Finset.card_eq_sum_card_fiberwise (s := 𝒞τ) (t := Finset.univ)
      (f := fun X : Fin n → FullLetter t sw.R => fun i => (X i).outA)
      (fun _ _ => mem_univ _)]
    rw [full_code_tag_fiber_card hsw 𝒞 h𝒞 hcard τ]
    simp only [D0, OutASetting, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ, hilbDim, mul_pow]
    rw [← pow_mul, mul_comm, mul_comm t.nGen n]
  exact sec4_counts_full_proved (fun a => (codeFiber 𝒞 τ a).card) (hilbDim t sw.R n) hle hsum aSet

/-- The orthonormal basis of `ℋ = EuclideanSpace ℝ (Fin ℓ)` given by `{h_X : X ∈ codeFiber 𝒞 τ aSet}`
for any allowed central tag array `τ` and outgoing `a`-setting `aSet`. -/
noncomputable def codeFiberONB {t : PermTestData} {sw : SwitchData}
    (hsw : sw.Valid (max 1 (Fintype.card (PortZ t))))
    {eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))} {n : ℕ}
    (𝒞 : Finset (Fin n → FullLetter t sw.R))
    (h𝒞 : IsCode (graphA t sw eZ) n 𝒞)
    (hcard : 𝒞.card = (QParam t sw.R) ^ n)
    (G : RealGramData t sw eZ n)
    {τ : Fin n → TagPair (tagPrime t)} (hτ : AllowedTagArray τ) (aSet : OutASetting t n) :
    OrthonormalBasis (↥(codeFiber 𝒞 τ aSet)) ℝ (EuclideanSpace ℝ (Fin (hilbDim t sw.R n))) := by
  have horth := codeFiber_orthonormal hsw 𝒞 h𝒞 hcard G hτ aSet
  have hcf := codeFiber_card hsw 𝒞 h𝒞 hcard G hτ aSet
  have hpos : 0 < (codeFiber 𝒞 τ aSet).card := hcf ▸ hilbDim_pos hsw.1
  haveI : Nonempty ↥(codeFiber 𝒞 τ aSet) := Finset.card_pos.mp hpos |>.coe_sort
  have hfin : Fintype.card ↥(codeFiber 𝒞 τ aSet) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (hilbDim t sw.R n))) := by
    rw [Fintype.card_coe, finrank_euclideanSpace_fin, hcf]
  exact (basisOfOrthonormalOfCardEqFinrank horth hfin).toOrthonormalBasis
    (by simpa [coe_basisOfOrthonormalOfCardEqFinrank] using horth)

@[simp]
theorem codeFiberONB_apply {t : PermTestData} {sw : SwitchData}
    (hsw : sw.Valid (max 1 (Fintype.card (PortZ t))))
    {eZ : PortZ t ≃ Fin (Fintype.card (PortZ t))} {n : ℕ}
    (𝒞 : Finset (Fin n → FullLetter t sw.R))
    (h𝒞 : IsCode (graphA t sw eZ) n 𝒞)
    (hcard : 𝒞.card = (QParam t sw.R) ^ n)
    (G : RealGramData t sw eZ n)
    {τ : Fin n → TagPair (tagPrime t)} (hτ : AllowedTagArray τ) (aSet : OutASetting t n)
    (X : ↥(codeFiber 𝒞 τ aSet)) :
    codeFiberONB hsw 𝒞 h𝒞 hcard G hτ aSet X = G.vec X.1 := by
  simp [codeFiberONB]

end
end ShannonAttain.Converse
