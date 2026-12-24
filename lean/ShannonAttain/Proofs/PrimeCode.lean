-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Proofs.PrimeTests

namespace ShannonAttain.TwoPrimes
@[expose] public section

variable {m p q : ℕ} {I : Type*}

/-- Each center has a separate translate of the sum of the two balls. -/
def Separated (p q : ℕ) (f : I → E m) : Prop :=
  ∀ (i j : I) (x x' : Letter m p) (y y' : Letter m q),
    x.val + y.val + (f i).val = x'.val + y'.val + (f j).val → i = j

theorem centers [Fintype I] (hp : 41 ≤ p) (hq : 41 ≤ q)
    (hi : Fintype.card I ≤ 2 * max (ball (p*q) p).card (ball (p*q) q).card) :
    ∃ f : I → E (p*q), Separated p q f := by
  let N := max (ball (p*q) p).card (ball (p*q) q).card
  have hn : N^41 ≤ 2^(8*(p*q)) := by
    rcases le_total (ball (p*q) p).card (ball (p*q) q).card with h | h
    · rw [show N = _ from max_eq_right h]
      exact ball_bound (Nat.mul_le_mul_right q hp)
    · rw [show N = _ from max_eq_left h]
      exact ball_bound (by rw [mul_comm p q]; exact Nat.mul_le_mul_right p hq)
  have hm : 83 ≤ p*q := le_trans (by decide : 83 ≤ 41*41) (Nat.mul_le_mul hp hq)
  let D := Letter (p*q) p × Letter (p*q) q
  have hd : Fintype.card D ≤ N * N := by
    simp only [D,Letter,Fintype.card_prod,Fintype.card_coe]
    exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
  obtain ⟨f,hf,hs⟩ := translates (I := I) (evenWords (p*q)) (fun d : D ↦ d.1.val + d.2.val)
    ((Nat.mul_le_mul hi (Nat.pow_le_pow_left hd 2)).trans_lt (space hm hn))
  exact ⟨fun i ↦ ⟨f i,(Finset.mem_filter.mp (hf i)).2⟩,
    fun i j x x' y y' ↦ hs i j (x,y) (x',y')⟩

abbrev Double (m p : ℕ) := Letter m p × Letter m p
abbrev Input (m p q : ℕ) := Bool × Double m p × Double m q

variable (s : Bool × Letter m q → E m) (t : Letter m p → E m)

/-- The two coordinates use different centers, with the second free
letter of one alphabet and the first of the other as indices. -/
def encode (x : Input m p q) : E m × E m :=
  let a := x.2.1
  let b := x.2.2
  let c := s (x.1,b.2)
  let d := t a.1
  (⟨a.1.val + b.1.val + c.val, even_add (even_add (letter_even _) (letter_even _)) c.property⟩,
   ⟨a.2.val + b.2.val + d.val, even_add (even_add (letter_even _) (letter_even _)) d.property⟩)

theorem encode_injective (hs : Separated p q s) (ht : Separated p q t) :
    Function.Injective (encode s t) := by
  rintro ⟨z,⟨a,c⟩,b,d⟩ ⟨z',⟨a',c'⟩,b',d'⟩ h
  have h1 : a.val + b.val + (s (z,d)).val = a'.val + b'.val + (s (z',d')).val :=
    congrArg (fun u ↦ u.1.val) h
  have h2 : c.val + d.val + (t a).val = c'.val + d'.val + (t a').val :=
    congrArg (fun u ↦ u.2.val) h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (hs (z,d) (z',d') a a' b b' h1)
  have ha := ht a a' c c' d d h2
  subst a'
  have hb : b = b' := Subtype.ext (add_left_cancel (add_right_cancel h1))
  have hc : c = c' := Subtype.ext (add_right_cancel (add_right_cancel h2))
  rw [hb,hc]

theorem recover_left [Fact p.Prime] (hp : p ≠ 2) (z : Bool)
    (a a' : Double m p) (b : Double m q)
    (h : pairTest p (encode s t) (z,a,b) (z,a',b) ≠ 0) : a = a' := by
  obtain ⟨h1,h2⟩ := pairTest_pass h
  simp only [encode] at h1 h2
  have he : a.1 = a'.1 := recover hp _ _ (b.1.val + (s (z,b.2)).val) (by
    simpa only [add_assoc] using h1)
  rw [he] at h2
  exact Prod.ext he (recover hp _ _ (b.2.val + (t a'.1).val)
    (by simpa only [add_assoc] using h2))

theorem recover_right [Fact q.Prime] (hq : q ≠ 2) (z : Bool)
    (a : Double m p) (b b' : Double m q)
    (h : pairTest q (encode s t) (z,a,b) (z,a,b') ≠ 0) : b = b' := by
  obtain ⟨h1,h2⟩ := pairTest_pass h
  simp only [encode] at h1 h2
  have he : b.2 = b'.2 := recover hq _ _ (a.2.val + (t a.1).val) (by
    rw [add_comm a.2.val b.2.val, add_comm a.2.val b'.2.val] at h2
    simpa only [add_assoc] using h2)
  rw [he] at h1
  apply Prod.ext _ he
  apply recover hq _ _ (a.1.val + (s (z,b'.2)).val)
  rw [add_comm a.1.val b.1.val, add_comm a.1.val b'.1.val] at h1
  simpa only [add_assoc] using h1

end
end ShannonAttain.TwoPrimes
