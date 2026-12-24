-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ShannonAttain.Defs.Core
public import ShannonAttain.Proofs.Lemma2.Proof
public import MIPRE.Background.Tailored.Main
public import MIPRE.Background.Tailored.AnswerReduction.ArContract

@[expose] public section

namespace ShannonAttain

/-- Unconditional **Lemma 2** (Section 2 of the paper): instantiates
`lemma2_of_tailored_halting_reduction` with the verified tailored halting reduction
(`MIPRE.Tailored.tailored_halting_reduction_of_answerReduction` applied to
`MIPRE.Tailored.AnsRed.Typed.tailoredAnswerReduction`), leaving zero external hypotheses. -/
theorem lemma2_perm_test_proved :
    ∃ f : Nat.Partrec.Code → PermTestData, Computable f ∧
      ∀ c : Nat.Partrec.Code,
        (f c).Valid ∧
        (HaltsOnEmpty c → ∃ N, (f c).HasPerfectAction N) ∧
        (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
           [FiniteDimensional ℂ H] [Nontrivial H]
           {ι : Type} [Fintype ι] [DecidableEq ι]
           (z : OrthonormalBasis ι ℂ H) (U : Fin (f c).nGen → (H ≃ₗᵢ[ℂ] H)),
           (f c).PassesUnitaryModel z U → HaltsOnEmpty c) :=
  lemma2_of_tailored_halting_reduction
    (MIPRE.Tailored.tailored_halting_reduction_of_answerReduction
      MIPRE.Tailored.AnsRed.Typed.tailoredAnswerReduction)

end ShannonAttain
