# Kernel axiom audit

Lean reported dependencies for 24 distinct declarations in 24 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 12.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `LarsenRank.eq_13` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `LarsenRank.eq_3_open_subgroup` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `LarsenRank.lemma_2_1_chi` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `LarsenRank.lemma_2_1_theta` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `LarsenRank.lemma_2_3_step` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `LarsenRank.lemma_4_1_comp` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `LarsenRank.lemma_4_1_scalar` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `LarsenRank.lemma_4_1_witt` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `LarsenRank.lemma_4_2` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `LarsenRank.lemma_4_2_cube` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `LarsenRank.lemma_5_1_choice` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `LarsenRank.prop_3_1_char_p` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `LarsenRank.prop_3_1_char_zero` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `LarsenRank.prop_3_1_char_zero_kummer` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `LarsenRank.sec_4_3_identities` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `LarsenRank.sec_6_2_block_sums` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `LarsenRank.sec_6_2_independent` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `LarsenRank.sec_6_2_sequence` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `LarsenRank.sec_7_1_independent_set` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `LarsenRank.sec_7_2_invariant` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `LarsenRank.sec_7_3_choice` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `LarsenRank.sec_7_3_quadratic` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `LarsenRank.sec_7_character_count` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `LarsenRank.sec_8_2_three_vectors` | 37 | `propext` |
