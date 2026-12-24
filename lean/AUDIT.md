# Kernel axiom audit

Lean reported dependencies for 42 distinct declarations in 41 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 3.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `ShannonAttain.lemma2_test` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.lemma3_switch` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.lemma3_two_primes` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.lemma5_proper` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.lemma5_proper_stmt` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.prop4_and_converse` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.prop6_amplify` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.prop6_amplify_effective` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.prop6_amplify_of_pair` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec1_alpha_le_rank_pow` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec1_code_card_le_rank` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec1_theta_le_rank` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec4_counts_full` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec4_exponents_zero` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec4_weights_force_one` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec6_addUniversal_alpha` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec6_addUniversal_fitRank` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec6_binomial_tail` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec6_copies_alpha` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec6_join_fitRank` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec6_pattern_sum` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec6_sum_fitRank` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec6_theta_eq_of_bounds` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec7_A0_card_bound` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec7_U_entry` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec7_U_rank` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec7_ball_entropy` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec7_complementaryPair_exists` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec7_entropy_values` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec7_greedy_ineq` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec7_length_radius` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec7_paley` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec7_paley_bordered` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec7_primes` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.theorem1_main` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.theorem1_no_computable_bound` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.theorem1_re_complete` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.theorem1_undecidable` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.thm1_pointwise` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.thm1_pointwise_of_pair` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.thm1_singleton_case` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.thm1_undecidable_of_map` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
