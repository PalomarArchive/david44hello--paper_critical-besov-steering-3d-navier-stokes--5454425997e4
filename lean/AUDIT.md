# Kernel axiom audit

Lean reported dependencies for 14 distinct declarations in 14 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `CriticalBesovNS.lem_2_1_pulse` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalBesovNS.lem_4_1_continuous_correction` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalBesovNS.nonvacuity_dyadic_partition` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalBesovNS.thm_1_1a_density_extensions` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalBesovNS.thm_1_1a_global_density` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalBesovNS.thm_1_1a_global_density_symm` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalBesovNS.thm_1_1b_density_extensions` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalBesovNS.thm_1_1b_prescribed_lifespan` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalBesovNS.thm_1_1b_prescribed_lifespan_symm` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalBesovNS.thm_1_1c_ellq_criterion` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalBesovNS.thm_1_1c_regular_threshold` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalBesovNS.thm_1_2_uniform_steering` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalBesovNS.thm_1_2_uniform_steering_symm_and_mean` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalBesovNS.thm_3_1_smooth_mild_equivalence` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
