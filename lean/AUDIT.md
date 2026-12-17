# Kernel axiom audit

Lean reported dependencies for 33 distinct declarations in 34 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 22.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `ShannonAttain.lemma3_two_primes` | 57 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.lemma5_proper` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.prop6_amplify` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.prop6_amplify_of_pair` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec1_alpha_le_rank_pow` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec1_code_card_le_rank` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec1_theta_le_rank` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec4_counts_full` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec4_exponents_zero` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec4_weights_force_one` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec6_addUniversal_alpha` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec6_addUniversal_fitRank` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec6_binomial_tail` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec6_copies_alpha` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec6_join_fitRank` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec6_pattern_sum` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec6_sum_fitRank` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec6_theta_eq_of_bounds` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec7_A0_card_bound` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec7_U_entry` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec7_U_rank` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec7_ball_entropy` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec7_complementaryPair_exists` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec7_entropy_values` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec7_greedy_ineq` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec7_length_radius` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec7_paley` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec7_paley_bordered` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.sec7_primes` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.thm1_pointwise` | 8, 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.thm1_pointwise_of_pair` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.thm1_singleton_case` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `ShannonAttain.thm1_undecidable_of_map` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
