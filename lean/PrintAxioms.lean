-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MemoryThermodynamics

#check @MemoryThermodynamics.spohn
#print axioms MemoryThermodynamics.spohn
#check @MemoryThermodynamics.ancilla_tracing
#print axioms MemoryThermodynamics.ancilla_tracing
#check @MemoryThermodynamics.jeffreys
#print axioms MemoryThermodynamics.jeffreys
#check @MemoryThermodynamics.resetNoise_thermal
#print axioms MemoryThermodynamics.resetNoise_thermal
#check @MemoryThermodynamics.pauli_identity
#print axioms MemoryThermodynamics.pauli_identity
#check @MemoryThermodynamics.pauliNoise_thermal
#print axioms MemoryThermodynamics.pauliNoise_thermal
#check @MemoryThermodynamics.depolarizing_split
#print axioms MemoryThermodynamics.depolarizing_split
#check @MemoryThermodynamics.separable_ceiling
#print axioms MemoryThermodynamics.separable_ceiling
#check @MemoryThermodynamics.classical_separable
#print axioms MemoryThermodynamics.classical_separable
#check @MemoryThermodynamics.code_condEntropy
#print axioms MemoryThermodynamics.code_condEntropy
#check @MemoryThermodynamics.reference_decoupling
#print axioms MemoryThermodynamics.reference_decoupling
#check @MemoryThermodynamics.universal_maximum
#print axioms MemoryThermodynamics.universal_maximum
#check @MemoryThermodynamics.stabilizer_marginals
#print axioms MemoryThermodynamics.stabilizer_marginals
#check @MemoryThermodynamics.stabilizer_forward_maximum
#print axioms MemoryThermodynamics.stabilizer_forward_maximum
#check @MemoryThermodynamics.continuity_floor
#print axioms MemoryThermodynamics.continuity_floor
#check @MemoryThermodynamics.continuity_threshold
#print axioms MemoryThermodynamics.continuity_threshold
#check @MemoryThermodynamics.forward_divergence
#print axioms MemoryThermodynamics.forward_divergence
#check @MemoryThermodynamics.thermal_reset_floor
#print axioms MemoryThermodynamics.thermal_reset_floor
#check @MemoryThermodynamics.entanglementPart_le_entProd
#print axioms MemoryThermodynamics.entanglementPart_le_entProd
#check @MemoryThermodynamics.sector_bound
#print axioms MemoryThermodynamics.sector_bound
#check @MemoryThermodynamics.anticommuting_check
#print axioms MemoryThermodynamics.anticommuting_check
#check @MemoryThermodynamics.binary_check_bound
#print axioms MemoryThermodynamics.binary_check_bound
#check @MemoryThermodynamics.sector_bound_equality
#print axioms MemoryThermodynamics.sector_bound_equality
#check @MemoryThermodynamics.sector_jump_infinite
#print axioms MemoryThermodynamics.sector_jump_infinite
#check @MemoryThermodynamics.proper_support_infinite
#print axioms MemoryThermodynamics.proper_support_infinite
#check @MemoryThermodynamics.slope_limit
#print axioms MemoryThermodynamics.slope_limit
#check @MemoryThermodynamics.slope_ratio
#print axioms MemoryThermodynamics.slope_ratio
#check @MemoryThermodynamics.classical_eigenBasis
#print axioms MemoryThermodynamics.classical_eigenBasis
#check @MemoryThermodynamics.biased_ratio
#print axioms MemoryThermodynamics.biased_ratio
#check @MemoryThermodynamics.damping_heat
#print axioms MemoryThermodynamics.damping_heat
#check @MemoryThermodynamics.damping_code
#print axioms MemoryThermodynamics.damping_code
#check @MemoryThermodynamics.damping_low_temperature
#print axioms MemoryThermodynamics.damping_low_temperature
#check @MemoryThermodynamics.reference_tradeoff
#print axioms MemoryThermodynamics.reference_tradeoff
#check @MemoryThermodynamics.check_floor
#print axioms MemoryThermodynamics.check_floor
#check @MemoryThermodynamics.check_floor_independent
#print axioms MemoryThermodynamics.check_floor_independent
#check @MemoryThermodynamics.spectator_invariance
#print axioms MemoryThermodynamics.spectator_invariance
#check @MemoryThermodynamics.passive_decay
#print axioms MemoryThermodynamics.passive_decay
#check @MemoryThermodynamics.passive_decay_coherent
#print axioms MemoryThermodynamics.passive_decay_coherent
#check @MemoryThermodynamics.cooling_overhead
#print axioms MemoryThermodynamics.cooling_overhead
#check @MemoryThermodynamics.reversible_limit
#print axioms MemoryThermodynamics.reversible_limit
#check @MemoryThermodynamics.local_cooling
#print axioms MemoryThermodynamics.local_cooling
#check @MemoryThermodynamics.quantum_cooling
#print axioms MemoryThermodynamics.quantum_cooling
#check @MemoryThermodynamics.coherence_excess
#print axioms MemoryThermodynamics.coherence_excess
#check @MemoryThermodynamics.total_depolarizing_floor
#print axioms MemoryThermodynamics.total_depolarizing_floor
#check @MemoryThermodynamics.local_cooling_floor
#print axioms MemoryThermodynamics.local_cooling_floor
#check @MemoryThermodynamics.lifetime_scaling
#print axioms MemoryThermodynamics.lifetime_scaling
#check @MemoryThermodynamics.uniform_floor
#print axioms MemoryThermodynamics.uniform_floor
#check @MemoryThermodynamics.mlsi_le_gap
#print axioms MemoryThermodynamics.mlsi_le_gap
#check @MemoryThermodynamics.mlsi_collapse
#print axioms MemoryThermodynamics.mlsi_collapse
#check @MemoryThermodynamics.collapse_hypotheses
#print axioms MemoryThermodynamics.collapse_hypotheses
#check @MemoryThermodynamics.code422_sector_ne_zero
#print axioms MemoryThermodynamics.code422_sector_ne_zero
#check @MemoryThermodynamics.code422_distTwo
#print axioms MemoryThermodynamics.code422_distTwo
#check @MemoryThermodynamics.code422_noWeightOne
#print axioms MemoryThermodynamics.code422_noWeightOne
#check @MemoryThermodynamics.code422_eigenBasis
#print axioms MemoryThermodynamics.code422_eigenBasis
