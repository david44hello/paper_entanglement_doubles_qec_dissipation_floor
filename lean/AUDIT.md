# Kernel axiom audit

Lean reported dependencies for 54 distinct declarations in 52 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 8.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `MemoryThermodynamics.ancilla_tracing` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.anticommuting_check` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.biased_ratio` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.binary_check_bound` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.check_floor` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.check_floor_independent` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.classical_eigenBasis` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.classical_separable` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.code422_distTwo` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.code422_eigenBasis` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.code422_noWeightOne` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.code422_sector_ne_zero` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.code_condEntropy` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.coherence_excess` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.collapse_hypotheses` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.continuity_floor` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.continuity_threshold` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.cooling_overhead` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.damping_code` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.damping_heat` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.damping_low_temperature` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.depolarizing_split` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.entanglementPart_le_entProd` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.forward_divergence` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.jeffreys` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.lifetime_scaling` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.local_cooling` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.local_cooling_floor` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.mlsi_collapse` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.mlsi_le_gap` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.passive_decay` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.passive_decay_coherent` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.pauliNoise_thermal` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.pauli_identity` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.proper_support_infinite` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.quantum_cooling` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.reference_decoupling` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.reference_tradeoff` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.resetNoise_thermal` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.reversible_limit` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.sector_bound` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.sector_bound_equality` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.sector_jump_infinite` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.separable_ceiling` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.slope_limit` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.slope_ratio` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.spectator_invariance` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.spohn` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.stabilizer_forward_maximum` | 15, 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.stabilizer_marginals` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.thermal_reset_floor` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.total_depolarizing_floor` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.uniform_floor` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `MemoryThermodynamics.universal_maximum` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
