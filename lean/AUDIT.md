# Kernel axiom audit

Lean reported dependencies for 15 distinct declarations in 17 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `CriticalFlow.concentration_and_count` | 6, 7, 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalFlow.corollary_5_2` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalFlow.corollary_6_2` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalFlow.count_from_gradient` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalFlow.count_from_weak_norm` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalFlow.density_neighborhood` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalFlow.finite_scales` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalFlow.initial_cubic_epoch` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalFlow.lemma_3_1` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalFlow.lemma_A_1` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalFlow.proposition_2_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalFlow.proposition_7_1` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalFlow.theorem_5_1` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalFlow.theorem_6_1` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalFlow.transfer_estimate` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
