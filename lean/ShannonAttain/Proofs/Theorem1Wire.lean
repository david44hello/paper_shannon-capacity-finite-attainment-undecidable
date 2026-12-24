-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Defs.Core
public import ShannonAttain.Proofs.Codes
public import ShannonAttain.Proofs.Prop6Effective
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Halting
import Mathlib.Computability.RE
import Mathlib.Computability.Reduce
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Theorem 1 Wiring (Section 1)

Proves all four Theorem 1 declarations from `FullStatements.lean`, parameterized on the three
main ingredients (`lemma2_test`, `prop4_and_converse`, `prop6_amplify_effective`):
- `theorem1_main_of_parts`
- `theorem1_undecidable_of_main`
- `theorem1_re_complete_of_main`
- `theorem1_no_computable_bound_of_main`
-/

@[expose] public section

namespace ShannonAttain
namespace Theorem1Wire

open Prop6Effective

/-! ## Base-`b` encoding and decidable bounded code-existence predicate -/

def encodeBase (b : ℕ) (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => d 0 + b * encodeBase b (fun t => d (t + 1)) k

theorem encodeBase_lt (b : ℕ) (_hb : 0 < b) (d : ℕ → ℕ) (K : ℕ) (hd : ∀ t < K, d t < b) :
    encodeBase b d K < b ^ K := by
  induction K generalizing d with
  | zero => simp [encodeBase]
  | succ k ih =>
    have h0 : d 0 < b := hd 0 (Nat.zero_lt_succ k)
    have hrest : encodeBase b (fun t => d (t + 1)) k < b ^ k :=
      ih (fun t => d (t + 1)) (fun t ht => hd (t + 1) (Nat.succ_lt_succ ht))
    simp only [encodeBase, pow_succ']
    have hle : encodeBase b (fun t => d (t + 1)) k + 1 ≤ b ^ k := hrest
    calc d 0 + b * encodeBase b (fun t => d (t + 1)) k
        < b + b * encodeBase b (fun t => d (t + 1)) k := Nat.add_lt_add_right h0 _
      _ = b * (encodeBase b (fun t => d (t + 1)) k + 1) := by ring
      _ ≤ b * b ^ k := Nat.mul_le_mul_left b hle

theorem digitBase_encodeBase (b : ℕ) (hb : 0 < b) (d : ℕ → ℕ) (K : ℕ) (hd : ∀ t < K, d t < b) :
    ∀ pos < K, (encodeBase b d K / b ^ pos) % b = d pos := by
  induction K generalizing d with
  | zero => intro pos hpos; omega
  | succ k ih =>
    intro pos hpos
    have h0 : d 0 < b := hd 0 (Nat.zero_lt_succ k)
    cases pos with
    | zero =>
      simp only [encodeBase, pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ pos' =>
      simp only [encodeBase, pow_succ', ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt h0, zero_add]
      exact ih (fun t => d (t + 1)) (fun t ht => hd (t + 1) (Nat.succ_lt_succ ht))
        pos' (Nat.lt_of_succ_lt_succ hpos)

/-- Decidable confusability test on `ℕ × ℕ` for a `GraphData`. -/
def confusableBool (g : GraphData) (x y : ℕ) : Bool :=
  decide (x = y) || g.edges.any fun e => decide (e = (x, y) ∨ e = (y, x))

theorem confusableBool_iff (g : GraphData) (x y : Fin g.nV) :
    confusableBool g x.val y.val = true ↔ Confusable g.toGraph x y := by
  simp only [confusableBool, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Confusable,
    GraphData.toGraph]
  constructor
  · rintro (heq | ⟨e, he, rfl | rfl⟩)
    · exact Or.inl (Fin.ext heq)
    · by_cases hxy : x = y
      · exact Or.inl hxy
      · exact Or.inr ⟨hxy, Or.inl he⟩
    · by_cases hxy : x = y
      · exact Or.inl hxy
      · exact Or.inr ⟨hxy, Or.inr he⟩
  · rintro (rfl | ⟨_, h | h⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨(x.val, y.val), h, Or.inl rfl⟩
    · exact Or.inr ⟨(y.val, x.val), h, Or.inr rfl⟩

/-- Decidable test whether two base-`g.nV` encoded length-`n` words are separated in `g`. -/
def separatedWordBool (g : GraphData) (n a b : ℕ) : Bool :=
  (List.range n).any fun k =>
    !confusableBool g ((a / g.nV ^ k) % g.nV) ((b / g.nV ^ k) % g.nV)

/-- Decidable test whether `g.toGraph` has a length-`n` code of size `m`. -/
def hasCodeOfSize (g : GraphData) (n m : ℕ) : Bool :=
  let N := g.nV ^ n
  (List.range (2 ^ N)).any fun mask =>
    let words := (List.range N).filter fun a => decide ((mask / 2 ^ a) % 2 = 1)
    decide (words.length = m) &&
    words.all fun a => words.all fun b =>
      decide (a = b) || separatedWordBool g n a b

/-! ## Primrec proof for `hasCodeOfSize` -/

theorem primrec_confusableBool {α : Type*} [Primcodable α]
    {fg : α → GraphData} {fx fy : α → ℕ}
    (hg : Primrec fg) (hx : Primrec fx) (hy : Primrec fy) :
    Primrec fun a => confusableBool (fg a) (fx a) (fy a) := by
  unfold confusableBool
  refine Primrec.or.comp (Primrec.eq.decide.comp hx hy) ?_
  refine primrec_list_any (primrec_graphData_edges.comp hg) ?_
  have h1 : PrimrecPred fun p : α × (ℕ × ℕ) => p.2 = (fx p.1, fy p.1) :=
    Primrec.eq.comp Primrec.snd ((hx.comp Primrec.fst).pair (hy.comp Primrec.fst))
  have h2 : PrimrecPred fun p : α × (ℕ × ℕ) => p.2 = (fy p.1, fx p.1) :=
    Primrec.eq.comp Primrec.snd ((hy.comp Primrec.fst).pair (hx.comp Primrec.fst))
  exact (h1.or h2).decide.to₂

theorem primrec_separatedWordBool :
    Primrec fun p : (GraphData × ℕ) × (ℕ × ℕ) =>
      separatedWordBool p.1.1 p.1.2 p.2.1 p.2.2 := by
  unfold separatedWordBool
  have hg : Primrec fun p : (GraphData × ℕ) × (ℕ × ℕ) => p.1.1 := Primrec.fst.comp Primrec.fst
  have hnV : Primrec fun p : (GraphData × ℕ) × (ℕ × ℕ) => p.1.1.nV :=
    primrec_graphData_nV.comp hg
  have hn : Primrec fun p : (GraphData × ℕ) × (ℕ × ℕ) => p.1.2 := Primrec.snd.comp Primrec.fst
  have ha : Primrec fun p : (GraphData × ℕ) × (ℕ × ℕ) => p.2.1 := Primrec.fst.comp Primrec.snd
  have hb : Primrec fun p : (GraphData × ℕ) × (ℕ × ℕ) => p.2.2 := Primrec.snd.comp Primrec.snd
  refine primrec_list_any (Primrec.list_range.comp hn) ?_
  have hpow : Primrec fun q : ((GraphData × ℕ) × (ℕ × ℕ)) × ℕ => q.1.1.1.nV ^ q.2 :=
    primrec₂_pow.comp (hnV.comp Primrec.fst) Primrec.snd
  have hda : Primrec fun q : ((GraphData × ℕ) × (ℕ × ℕ)) × ℕ =>
      (q.1.2.1 / q.1.1.1.nV ^ q.2) % q.1.1.1.nV :=
    Primrec.nat_mod.comp (Primrec.nat_div.comp (ha.comp Primrec.fst) hpow) (hnV.comp Primrec.fst)
  have hdb : Primrec fun q : ((GraphData × ℕ) × (ℕ × ℕ)) × ℕ =>
      (q.1.2.2 / q.1.1.1.nV ^ q.2) % q.1.1.1.nV :=
    Primrec.nat_mod.comp (Primrec.nat_div.comp (hb.comp Primrec.fst) hpow) (hnV.comp Primrec.fst)
  exact (Primrec.not.comp (primrec_confusableBool (hg.comp Primrec.fst) hda hdb)).to₂

theorem primrec_hasCodeOfSize :
    Primrec fun p : GraphData × ℕ × ℕ => hasCodeOfSize p.1 p.2.1 p.2.2 := by
  unfold hasCodeOfSize
  let T := GraphData × ℕ × ℕ
  have hg : Primrec fun p : T => p.1 := Primrec.fst
  have hnV : Primrec fun p : T => p.1.nV := primrec_graphData_nV.comp hg
  have hn : Primrec fun p : T => p.2.1 := Primrec.fst.comp Primrec.snd
  have hm : Primrec fun p : T => p.2.2 := Primrec.snd.comp Primrec.snd
  have hN : Primrec fun p : T => p.1.nV ^ p.2.1 := primrec₂_pow.comp hnV hn
  have h2N : Primrec fun p : T => 2 ^ (p.1.nV ^ p.2.1) :=
    primrec₂_pow.comp (Primrec.const 2) hN
  refine primrec_list_any (Primrec.list_range.comp h2N) ?_
  have hwords : Primrec fun q : T × ℕ =>
      (List.range (q.1.1.nV ^ q.1.2.1)).filter fun a => decide ((q.2 / 2 ^ a) % 2 = 1) := by
    refine primrec_list_filter₂ (Primrec.list_range.comp (hN.comp Primrec.fst)) ?_
    have hbit : Primrec fun r : (T × ℕ) × ℕ => (r.1.2 / 2 ^ r.2) % 2 :=
      Primrec.nat_mod.comp
        (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst)
          (primrec₂_pow.comp (Primrec.const 2) Primrec.snd))
        (Primrec.const 2)
    exact ((Primrec.eq (α := ℕ)).decide.comp hbit (Primrec.const 1)).to₂
  have hlen : Primrec fun q : T × ℕ =>
      decide (((List.range (q.1.1.nV ^ q.1.2.1)).filter fun a =>
        decide ((q.2 / 2 ^ a) % 2 = 1)).length = q.1.2.2) :=
    (Primrec.eq (α := ℕ)).decide.comp (Primrec.list_length.comp hwords) (hm.comp Primrec.fst)
  have hsep : Primrec fun q : T × ℕ =>
      ((List.range (q.1.1.nV ^ q.1.2.1)).filter fun a =>
        decide ((q.2 / 2 ^ a) % 2 = 1)).all fun a =>
      ((List.range (q.1.1.nV ^ q.1.2.1)).filter fun a =>
        decide ((q.2 / 2 ^ a) % 2 = 1)).all fun b =>
        decide (a = b) || separatedWordBool q.1.1 q.1.2.1 a b := by
    have hinner : Primrec fun s : (T × ℕ) × ℕ =>
        ((List.range (s.1.1.1.nV ^ s.1.1.2.1)).filter fun a =>
          decide ((s.1.2 / 2 ^ a) % 2 = 1)).all fun b =>
          decide (s.2 = b) || separatedWordBool s.1.1.1 s.1.1.2.1 s.2 b := by
      refine primrec_list_all (hwords.comp Primrec.fst) ?_
      have heq : Primrec fun r : ((T × ℕ) × ℕ) × ℕ => decide (r.1.2 = r.2) :=
        (Primrec.eq (α := ℕ)).decide.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
      have hs : Primrec fun r : ((T × ℕ) × ℕ) × ℕ =>
          separatedWordBool r.1.1.1.1 r.1.1.1.2.1 r.1.2 r.2 :=
        primrec_separatedWordBool.comp
          (((hg.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
            (hn.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).pair
            ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
      exact (Primrec.or.comp heq hs).to₂
    exact primrec_list_all hwords hinner.to₂
  exact (Primrec.and.comp hlen hsep).to₂

/-! ## Correctness of `hasCodeOfSize` -/

theorem hasCodeOfSize_iff (g : GraphData) (hnV : 0 < g.nV) (n m : ℕ) :
    hasCodeOfSize g n m = true ↔ m ≤ alpha g.toGraph n := by
  unfold hasCodeOfSize
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true]
  constructor
  · rintro ⟨mask, _, hlen, hpair⟩
    set words := (List.range (g.nV ^ n)).filter fun a => decide ((mask / 2 ^ a) % 2 = 1)
    have hnodup : words.Nodup := List.Nodup.filter _ List.nodup_range
    let f : Fin words.length → (Fin n → Fin g.nV) :=
      fun i k => ⟨(words[i] / g.nV ^ k.val) % g.nV, Nat.mod_lt _ hnV⟩
    have hsep : Separates g.toGraph f := by
      intro i j hconf
      by_contra hne
      have hvalne : words[i] ≠ words[j] := by
        intro heq
        exact hne (Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq))
      have hi_mem : words[i] ∈ words := List.getElem_mem _
      have hj_mem : words[j] ∈ words := List.getElem_mem _
      rcases hpair words[i] hi_mem words[j] hj_mem with heq | hsepBool
      · exact hvalne heq
      · simp only [separatedWordBool, List.any_eq_true, List.mem_range, Bool.not_eq_true'] at hsepBool
        obtain ⟨k, hk, hnc⟩ := hsepBool
        have hc : Confusable g.toGraph (f i ⟨k, hk⟩) (f j ⟨k, hk⟩) := hconf ⟨k, hk⟩
        rw [← confusableBool_iff] at hc
        change confusableBool g (words[i] / g.nV ^ k % g.nV) (words[j] / g.nV ^ k % g.nV) = true at hc
        rw [hnc] at hc
        exact Bool.false_ne_true hc
    have hcard := hsep.le_alpha
    simpa [Fintype.card_fin, hlen] using hcard
  · intro hle
    obtain ⟨S0, hS0, hcard0⟩ := alpha_witness g.toGraph n
    have hle' : m ≤ S0.card := hcard0 ▸ hle
    obtain ⟨S, hSub, hcard⟩ := Finset.exists_subset_card_eq hle'
    have hS : IsCode g.toGraph n (S : Set (Fin n → Fin g.nV)) := fun x hx y hy hxy =>
      hS0 x (hSub hx) y (hSub hy) hxy
    let enc : (Fin n → Fin g.nV) → ℕ :=
      fun w => encodeBase g.nV (fun k => if hk : k < n then (w ⟨k, hk⟩).val else 0) n
    have henc_lt : ∀ w, enc w < g.nV ^ n := by
      intro w
      apply encodeBase_lt g.nV hnV _ n
      intro t ht; simp [ht]
    have henc_digit : ∀ w (k : Fin n), (enc w / g.nV ^ k.val) % g.nV = (w k).val := by
      intro w k
      have h := digitBase_encodeBase g.nV hnV
        (fun t => if ht : t < n then (w ⟨t, ht⟩).val else 0) n
        (fun t ht => by simp [ht]) k.val k.isLt
      simpa [enc, k.isLt] using h
    have henc_inj : Function.Injective enc := by
      intro w₁ w₂ heq
      ext k
      have h1 := henc_digit w₁ k
      have h2 := henc_digit w₂ k
      rw [heq] at h1
      omega
    classical
    let T : Finset ℕ := S.image enc
    have hTcard : T.card = m := by rw [Finset.card_image_of_injective S henc_inj, hcard]
    let mask := encodeBase 2 (fun a => if a ∈ T then 1 else 0) (g.nV ^ n)
    have hmask_lt : mask < 2 ^ (g.nV ^ n) :=
      encodeBase_lt 2 (by omega) _ (g.nV ^ n) (fun t _ => by split_ifs <;> omega)
    have hmask_bit : ∀ a < g.nV ^ n, ((mask / 2 ^ a) % 2 = 1) ↔ a ∈ T := by
      intro a ha
      rw [digitBase_encodeBase 2 (by omega) _ (g.nV ^ n)
        (fun t _ => by split_ifs <;> omega) a ha]
      split_ifs <;> simp_all
    set words := (List.range (g.nV ^ n)).filter fun a => decide ((mask / 2 ^ a) % 2 = 1)
    have hmem_words : ∀ a, a ∈ words ↔ a ∈ T := by
      intro a
      simp only [words, List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨ha, hbit⟩
        exact (hmask_bit a ha).mp hbit
      · intro haT
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp haT
        exact ⟨henc_lt w, (hmask_bit (enc w) (henc_lt w)).mpr haT⟩
    have hnodup : words.Nodup := List.Nodup.filter _ List.nodup_range
    have htoFinset : words.toFinset = T := by
      ext a
      simp [List.mem_toFinset, hmem_words]
    have hlen : words.length = m := by
      rw [← List.toFinset_card_of_nodup hnodup, htoFinset, hTcard]
    refine ⟨mask, hmask_lt, hlen, ?_⟩
    intro a ha b hb
    by_cases hab : a = b
    · exact Or.inl hab
    · right
      rw [hmem_words] at ha hb
      obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp hb
      have hwne : w₁ ≠ w₂ := fun h => hab (congrArg enc h)
      obtain ⟨k, hk⟩ := hS w₁ hw₁ w₂ hw₂ hwne
      simp only [separatedWordBool, List.any_eq_true, List.mem_range, Bool.not_eq_true']
      refine ⟨k.val, k.isLt, ?_⟩
      rw [henc_digit w₁ k, henc_digit w₂ k]
      cases hcb : confusableBool g (w₁ k).val (w₂ k).val
      · rfl
      · exfalso; exact hk ((confusableBool_iff g (w₁ k) (w₂ k)).mp hcb)

/-! ## Helper: `PromiseInstance` implies `alpha G n ≤ Q^n` and `0 < g.nV` -/

theorem promise_alpha_le {C : ℕ} {x : GraphData × ℕ × MatData} (hx : PromiseInstance C x) :
    ∀ n, 1 ≤ n → alpha x.1.toGraph n ≤ x.2.1 ^ n := by
  intro n hn
  obtain ⟨_, hQ5, _, _, _, hbounds⟩ := hx
  have h0 := (hbounds n hn).1
  have hQpos : (0 : ℝ) < (x.2.1 : ℝ) ^ n := by
    have : (0 : ℝ) < (x.2.1 : ℝ) := by exact_mod_cast (by omega : 0 < x.2.1)
    positivity
  have hdiv : (alpha x.1.toGraph n : ℝ) / (x.2.1 : ℝ) ^ n ≤ 1 := by linarith
  have hmul : (alpha x.1.toGraph n : ℝ) ≤ (x.2.1 : ℝ) ^ n := by
    rwa [div_le_one hQpos] at hdiv
  exact_mod_cast hmul

theorem promise_nV_pos {C : ℕ} {x : GraphData × ℕ × MatData} (hx : PromiseInstance C x) :
    0 < x.1.nV := by
  have hne : Nonempty (Fin x.1.nV) := hx.1.nonempty
  exact Fin.pos_iff_nonempty.mpr hne

theorem promise_attain_iff {C : ℕ} {x : GraphData × ℕ × MatData} (hx : PromiseInstance C x)
    {n : ℕ} (hn : 1 ≤ n) :
    n ∈ attainSet x.1.toGraph ↔ hasCodeOfSize x.1 n (x.2.1 ^ n) = true := by
  rw [hasCodeOfSize_iff x.1 (promise_nV_pos hx) n (x.2.1 ^ n)]
  have htheta : theta x.1.toGraph = (x.2.1 : ℝ) := hx.2.2.2.2.1
  have hle : alpha x.1.toGraph n ≤ x.2.1 ^ n := promise_alpha_le hx n hn
  simp only [attainSet, Set.mem_ofPred_eq, hn, true_and, htheta]
  constructor
  · intro heq
    have heq' : alpha x.1.toGraph n = x.2.1 ^ n := by exact_mod_cast heq
    omega
  · intro hge
    have heq : alpha x.1.toGraph n = x.2.1 ^ n := le_antisymm hle hge
    exact_mod_cast heq

end Theorem1Wire

open Prop6Effective Theorem1Wire

/-! ## Theorem 1: Main Reduction from the Three Parts -/

theorem theorem1_main_of_parts
    (hL2 : ∃ f : Nat.Partrec.Code → PermTestData, Computable f ∧
      ∀ c : Nat.Partrec.Code,
        (f c).Valid ∧
        (HaltsOnEmpty c → ∃ N, (f c).HasPerfectAction N) ∧
        (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
           [FiniteDimensional ℂ H] [Nontrivial H]
           {ι : Type} [Fintype ι] [DecidableEq ι]
           (z : OrthonormalBasis ι ℂ H) (U : Fin (f c).nGen → (H ≃ₗᵢ[ℂ] H)),
           (f c).PassesUnitaryModel z U → HaltsOnEmpty c))
    (hP4 : ∃ f : PermTestData → GraphData × ℕ × MatData × MatData, Computable f ∧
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
        ((∃ n, 1 ≤ n ∧ alpha gA.toGraph n = Q ^ n) → t.HasUnitaryModel))
    (hP6 : ∃ f : ℕ × (GraphData × ℕ × MatData × MatData) → GraphData × ℕ × MatData, Computable f ∧
      ∀ (C : ℕ) (gA : GraphData) (Q : ℕ) (M41 M83 : MatData),
        2 ≤ C → 0 < gA.nV → 1 ≤ Q →
        IsFitting gA.toGraph (M41.toMatrix 41 gA.nV) → (M41.toMatrix 41 gA.nV).rank ≤ Q →
        IsFitting gA.toGraph (M83.toMatrix 83 gA.nV) → (M83.toMatrix 83 gA.nV).rank ≤ Q →
        let r := f (C, (gA, Q, M41, M83))
        let gG := r.1
        let Q' := r.2.1
        let M41' := r.2.2
        gG.toGraph.Connected ∧ 5 ≤ Q' ∧
        IsFitting gG.toGraph (M41'.toMatrix 41 gG.nV) ∧
        (M41'.toMatrix 41 gG.nV).rank = Q' ∧
        theta gG.toGraph = (Q' : ℝ) ∧
        (∀ n, 1 ≤ n →
          (1 - ((C : ℝ) ^ n)⁻¹) * (Q' : ℝ) ^ n ≤ (alpha gG.toGraph n : ℝ) ∧
          alpha gG.toGraph n ≤ Q' ^ n) ∧
        (∀ n, 1 ≤ n → (alpha gG.toGraph n = Q' ^ n ↔ alpha gA.toGraph n = Q ^ n)))
    (C : ℕ) (hC : 2 ≤ C) :
    ∃ f : Nat.Partrec.Code → GraphData × ℕ × MatData, Computable f ∧
      ∀ c : Nat.Partrec.Code,
        PromiseInstance C (f c) ∧
        ((attainSet (f c).1.toGraph).Nonempty ↔ HaltsOnEmpty c) := by
  obtain ⟨f2, hf2, h2⟩ := hL2
  obtain ⟨f4, hf4, h4⟩ := hP4
  obtain ⟨f6, hf6, h6⟩ := hP6
  refine ⟨fun c => f6 (C, f4 (f2 c)),
    hf6.comp ((Computable.const C).pair (hf4.comp hf2)), ?_⟩
  intro c
  obtain ⟨hvalid, hcomp2, hsound2⟩ := h2 c
  obtain ⟨hnA, hQ, hM41fit, hM41r, hM83fit, hM83r, hfwd4, hconv4⟩ := h4 (f2 c) hvalid
  set r4 := f4 (f2 c)
  set gA := r4.1
  set Q := r4.2.1
  set M41 := r4.2.2.1
  set M83 := r4.2.2.2
  have h6c := h6 C gA Q M41 M83 hC hnA hQ hM41fit hM41r hM83fit hM83r
  obtain ⟨hConn, hQ'5, hM41'fit, hM41'r, hTheta, hBounds, hFullIff⟩ := h6c
  set r6 := f6 (C, (gA, Q, M41, M83))
  have hPromise : PromiseInstance C r6 := by
    refine ⟨hConn, hQ'5, hM41'fit, hM41'r, hTheta, ?_⟩
    intro n hn
    obtain ⟨hlo, hhi⟩ := hBounds n hn
    have hQ'pos : (0 : ℝ) < (r6.2.1 : ℝ) ^ n := by
      have : (0 : ℝ) < (r6.2.1 : ℝ) := by exact_mod_cast (by omega : 0 < r6.2.1)
      positivity
    have hhiR : (alpha r6.1.toGraph n : ℝ) ≤ (r6.2.1 : ℝ) ^ n := by exact_mod_cast hhi
    constructor
    · have : (alpha r6.1.toGraph n : ℝ) / (r6.2.1 : ℝ) ^ n ≤ 1 := (div_le_one hQ'pos).mpr hhiR
      linarith
    · have : 1 - ((C : ℝ) ^ n)⁻¹ ≤ (alpha r6.1.toGraph n : ℝ) / (r6.2.1 : ℝ) ^ n :=
        (le_div_iff₀ hQ'pos).mpr hlo
      linarith
  have hAttain : (attainSet r6.1.toGraph).Nonempty ↔ HaltsOnEmpty c := by
    constructor
    · rintro ⟨n, hn1, hna⟩
      rw [hTheta] at hna
      have hna' : alpha r6.1.toGraph n = r6.2.1 ^ n := by exact_mod_cast hna
      have hAeq : alpha gA.toGraph n = Q ^ n := (hFullIff n hn1).mp hna'
      obtain ⟨d, hd, z, U, hpass⟩ := hconv4 ⟨n, hn1, hAeq⟩
      have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      have : Nontrivial (EuclideanSpace ℂ (Fin d)) := by
        refine ⟨0, (WithLp.equiv 2 (Fin d → ℂ)).symm (fun _ => 1), ?_⟩
        intro heq
        have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin d) => v ⟨0, hd⟩) heq
        simp at h0
      exact hsound2 z U hpass
    · intro hhalts
      obtain ⟨N, hNact⟩ := hcomp2 hhalts
      have hN1 : 1 ≤ N := hNact.1
      have hAeq : alpha gA.toGraph N = Q ^ N := hfwd4 N hNact
      have hGeq : alpha r6.1.toGraph N = r6.2.1 ^ N := (hFullIff N hN1).mpr hAeq
      refine ⟨N, hN1, ?_⟩
      rw [hTheta]
      exact_mod_cast hGeq
  exact ⟨hPromise, hAttain⟩

/-! ## Theorem 1: Undecidability -/

theorem theorem1_undecidable_of_main (C : ℕ) (_hC : 2 ≤ C)
    (hmain : ∃ f : Nat.Partrec.Code → GraphData × ℕ × MatData, Computable f ∧
      ∀ c : Nat.Partrec.Code,
        PromiseInstance C (f c) ∧
        ((attainSet (f c).1.toGraph).Nonempty ↔ HaltsOnEmpty c))
    (P : GraphData × ℕ × MatData → Prop)
    (hP : ∀ x, PromiseInstance C x → (P x ↔ (attainSet x.1.toGraph).Nonempty)) :
    ¬ ComputablePred P := by
  intro hcompP
  obtain ⟨f, hf, hspec⟩ := hmain
  obtain ⟨gP, hgP, hPeq⟩ := ComputablePred.computable_iff.mp hcompP
  have hcompH : ComputablePred HaltsOnEmpty := by
    refine ComputablePred.computable_iff.mpr ⟨fun c => gP (f c), hgP.comp hf, ?_⟩
    funext c
    apply propext
    have h1 : P (f c) ↔ (gP (f c) : Prop) := by rw [hPeq]
    exact (((hspec c).2.symm.trans (hP (f c) (hspec c).1).symm).trans h1)
  exact ComputablePred.halting_problem 0 hcompH

/-! ## Theorem 1: Promise RE-Completeness (Membership + Hardness) -/

theorem theorem1_re_complete_of_main (C : ℕ) (_hC : 2 ≤ C)
    (hmain : ∃ f : Nat.Partrec.Code → GraphData × ℕ × MatData, Computable f ∧
      ∀ c : Nat.Partrec.Code,
        PromiseInstance C (f c) ∧
        ((attainSet (f c).1.toGraph).Nonempty ↔ HaltsOnEmpty c)) :
    (∃ P : GraphData × ℕ × MatData → Prop, REPred P ∧
      ∀ x, PromiseInstance C x → (P x ↔ (attainSet x.1.toGraph).Nonempty)) ∧
    (∀ L : ℕ → Prop, REPred L →
      ∃ r : ℕ → GraphData × ℕ × MatData, Computable r ∧
        ∀ k : ℕ, PromiseInstance C (r k) ∧
          (L k ↔ (attainSet (r k).1.toGraph).Nonempty)) := by
  constructor
  · -- Part 1: RE-membership
    let test : (GraphData × ℕ × MatData) → ℕ → Bool :=
      fun x n => decide (1 ≤ n) && hasCodeOfSize x.1 n (x.2.1 ^ n)
    have htest_prim : Primrec₂ test := by
      unfold test
      have hx1 : Primrec fun p : (GraphData × ℕ × MatData) × ℕ => p.1.1 :=
        Primrec.fst.comp Primrec.fst
      have hxQ : Primrec fun p : (GraphData × ℕ × MatData) × ℕ => p.1.2.1 :=
        Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
      have hn : Primrec fun p : (GraphData × ℕ × MatData) × ℕ => p.2 := Primrec.snd
      have h1 : Primrec fun p : (GraphData × ℕ × MatData) × ℕ => decide (1 ≤ p.2) :=
        Primrec.nat_le.decide.comp (Primrec.const 1) hn
      have h2 : Primrec fun p : (GraphData × ℕ × MatData) × ℕ =>
          hasCodeOfSize p.1.1 p.2 (p.1.2.1 ^ p.2) :=
        primrec_hasCodeOfSize.comp (hx1.pair (hn.pair (primrec₂_pow.comp hxQ hn)))
      exact (Primrec.and.comp h1 h2).to₂
    let P : GraphData × ℕ × MatData → Prop := fun x => ∃ n : ℕ, test x n = true
    have hPre : REPred P := by
      have hpart : Partrec (fun x : GraphData × ℕ × MatData =>
          Nat.rfind fun n => Part.some (test x n)) :=
        Partrec.rfind htest_prim.to_comp.partrec₂
      refine hpart.dom_re.of_eq fun x => ?_
      exact (Nat.rfind_dom (p := fun n => Part.some (test x n))).trans (by simp [P])
    refine ⟨P, hPre, fun x hx => ?_⟩
    simp only [P, test, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨n, hn1, hcode⟩
      exact ⟨n, (promise_attain_iff hx hn1).mpr hcode⟩
    · rintro ⟨n, hnmem⟩
      exact ⟨n, hnmem.1, (promise_attain_iff hx hnmem.1).mp hnmem⟩
  · -- Part 2: RE-hardness
    obtain ⟨f, hf, hspec⟩ := hmain
    intro L hL
    have hpartNat : Nat.Partrec (fun k : ℕ =>
        (Part.assert (L k) fun _ => Part.some ()).map (Encodable.encode (α := Unit))) := by
      simpa [REPred, Partrec, Encodable.decode_nat] using hL
    obtain ⟨cL, hcL⟩ := Nat.Partrec.Code.exists_code.mp hpartNat
    let codeOf : ℕ → Nat.Partrec.Code :=
      fun k => Nat.Partrec.Code.comp cL (Nat.Partrec.Code.const k)
    have hcodeOf_comp : Computable codeOf :=
      (Nat.Partrec.Code.primrec₂_comp.comp
        (Primrec.const cL) Nat.Partrec.Code.primrec_const).to_comp
    refine ⟨fun k => f (codeOf k), hf.comp hcodeOf_comp, fun k => ?_⟩
    refine ⟨(hspec (codeOf k)).1, ?_⟩
    rw [(hspec (codeOf k)).2]
    unfold HaltsOnEmpty codeOf
    simp only [Nat.Partrec.Code.eval, Nat.Partrec.Code.eval_const]
    change L k ↔ ((Part.some k).bind (fun n => cL.eval n)).Dom
    rw [Part.bind_some, hcL]
    simp [Part.assert]

/-! ## Theorem 1: No Computable Bound on the First Attaining Length -/

theorem no_computable_bound_of_key (C : ℕ) (hC : 2 ≤ C)
    (hmain : ∃ f : Nat.Partrec.Code → GraphData × ℕ × MatData, Computable f ∧
      ∀ c : Nat.Partrec.Code,
        PromiseInstance C (f c) ∧
        ((attainSet (f c).1.toGraph).Nonempty ↔ HaltsOnEmpty c))
    (key : GraphData × ℕ × MatData → ℕ) (hkey : Computable key)
    (B : ℕ → ℕ) (hB : Computable B)
    (hbound : ∀ x, PromiseInstance C x → (attainSet x.1.toGraph).Nonempty →
      ∃ n ∈ attainSet x.1.toGraph, n ≤ B (key x)) : False := by
  let checkBounded : (GraphData × ℕ × MatData) × ℕ → Bool :=
    fun p => (List.range (p.2 + 1)).any fun n =>
      decide (1 ≤ n) && hasCodeOfSize p.1.1 n (p.1.2.1 ^ n)
  have hcb_prim : Primrec checkBounded := by
    unfold checkBounded
    let T := (GraphData × ℕ × MatData) × ℕ
    have hg : Primrec fun p : T => p.1.1 := Primrec.fst.comp Primrec.fst
    have hQ : Primrec fun p : T => p.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hlim : Primrec fun p : T => p.2 + 1 := Primrec.succ.comp Primrec.snd
    refine primrec_list_any (Primrec.list_range.comp hlim) ?_
    have h1 : Primrec fun q : T × ℕ => decide (1 ≤ q.2) :=
      Primrec.nat_le.decide.comp (Primrec.const 1) Primrec.snd
    have h2 : Primrec fun q : T × ℕ => hasCodeOfSize q.1.1.1 q.2 (q.1.1.2.1 ^ q.2) :=
      primrec_hasCodeOfSize.comp
        ((hg.comp Primrec.fst).pair
          (Primrec.snd.pair (primrec₂_pow.comp (hQ.comp Primrec.fst) Primrec.snd)))
    exact (Primrec.and.comp h1 h2).to₂
  let decFun : GraphData × ℕ × MatData → Bool := fun x => checkBounded (x, B (key x))
  have hdec_comp : Computable decFun :=
    hcb_prim.to_comp.comp (Computable.id.pair (hB.comp hkey))
  let P : GraphData × ℕ × MatData → Prop := fun x => decFun x = true
  have hP_comp : ComputablePred P :=
    ComputablePred.computable_iff.mpr ⟨decFun, hdec_comp, rfl⟩
  have hP_agree : ∀ x, PromiseInstance C x → (P x ↔ (attainSet x.1.toGraph).Nonempty) := by
    intro x hx
    simp only [P, decFun, checkBounded, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨n, _, hn1, hcode⟩
      exact ⟨n, (promise_attain_iff hx hn1).mpr hcode⟩
    · intro hne
      obtain ⟨n, hnmem, hnle⟩ := hbound x hx hne
      exact ⟨n, Nat.lt_succ_of_le hnle, hnmem.1, (promise_attain_iff hx hnmem.1).mp hnmem⟩
  exact theorem1_undecidable_of_main C hC hmain P hP_agree hP_comp

theorem theorem1_no_computable_bound_of_main (C : ℕ) (hC : 2 ≤ C)
    (hmain : ∃ f : Nat.Partrec.Code → GraphData × ℕ × MatData, Computable f ∧
      ∀ c : Nat.Partrec.Code,
        PromiseInstance C (f c) ∧
        ((attainSet (f c).1.toGraph).Nonempty ↔ HaltsOnEmpty c)) :
    (¬ ∃ B : ℕ → ℕ, Computable B ∧
      ∀ x, PromiseInstance C x → (attainSet x.1.toGraph).Nonempty →
        ∃ n ∈ attainSet x.1.toGraph, n ≤ B x.2.1) ∧
    (¬ ∃ B : ℕ → ℕ, Computable B ∧
      ∀ x, PromiseInstance C x → (attainSet x.1.toGraph).Nonempty →
        ∃ n ∈ attainSet x.1.toGraph, n ≤ B (Encodable.encode x)) := by
  constructor
  · rintro ⟨B, hB, hbound⟩
    exact no_computable_bound_of_key C hC hmain (fun x => x.2.1)
      (Computable.fst.comp Computable.snd) B hB hbound
  · rintro ⟨B, hB, hbound⟩
    exact no_computable_bound_of_key C hC hmain Encodable.encode Computable.encode B hB hbound

end ShannonAttain
