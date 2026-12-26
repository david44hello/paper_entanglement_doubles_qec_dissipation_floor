# What to read

This guide explains what the Lean files prove about *Entanglement Doubles the Forward-Divergence Component of Depolarizing Dissipation in Quantum Error Correction* and where to look.

## The short version

1. All definitions that the main statements use are in one file, `MemoryThermodynamics/Defs.lean`: states, entropies, generators, noise models, codes, divergences and the recovery model.
2. The main statements are repeated in `MemoryThermodynamicsChallenge.lean`, after the definitions, with open proofs. The library proves them under the same names. To trust the compared statements, read this one file. Lean checks the rest.
3. **Partial formalization.** The 49 compared statements include Spohn’s inequality and selected results from Theorems 3.1, 3.2, 3.4, 3.5 and 3.6 (1)–(2) under their Lean hypotheses. For Theorem 3.2 (3), Lean gives finite formulas and the error bound `N exp(−βω)`. The joint low-temperature limit and comparison of quantum and classical growth rates remain outside Lean. Part 3.6 (3) follows without a separate statement. There is no custom axiom. One short step of the paper is a hypothesis in `slope_limit` and `biased_ratio`. The one-qubit Pauli operators must permute the chosen joint eigenbasis up to phases. Lean verifies this for the computational basis with Z checks and for the [[4,2,2]] example.
4. The next section explains five groups of hypotheses. The claim map summarizes the main conditions. Each Lean statement gives its full hypotheses.

The main claim of the paper is `stabilizer_forward_maximum`: every logical state, pure or mixed, of a stabilizer code of distance at least two without a stabilizer of weight one has $S(i\,|\,Q\setminus i) = -\ln 2$ at every qubit, and the forward part of the entropy production of depolarizing noise at rate $\gamma > 0$ is $2N\gamma\ln 2$. By `separable_ceiling` a fully separable state has at most $N\gamma\ln 2$, and by `universal_maximum` no state has more than $2N\gamma\ln 2$. The forward part is $\sum_i\gamma(\ln 2 - S(i\,|\,Q\setminus i))$. It is defined for every state, also without full rank, where the entropy production itself can be infinite.

## What is a hypothesis

- **The constants of the two Sobolev inequalities** (Theorems 3.4 and 3.6). `IsMLSI` and `IsCLSI` say that a given number is such a constant for a given generator (a condition on the noise). The theorems start from there. In `uniform_floor` the uniform constant of a family is a hypothesis. That two-dimensional toric and surface codes and Abelian quantum doubles have one under the size-independent coupling and mixing hypotheses of the cited results is external to Lean. Passive relative-entropy decay (`passive_decay` and the passive clause of `uniform_floor`) holds for every initial state when the Hamiltonian commutes with the invariant state. Coherent-information decay and its retention bound (`passive_decay_coherent`) hold for every initial joint state, including a pure Bell pair or a state with a singular reference marginal. The instantaneous entropy-production bounds still require full rank.
- **The lower bound for the logical failure rate** (Theorem 3.5 (2)): `hfail` in `lifetime_scaling`.
- **The decay of the spectral gap** (Theorem 3.6 (2)): `hgap` in `mlsi_collapse`. There the gap is any rate with which a traceless Hermitian matrix that is not zero decays. The paper gets it from a free-energy bottleneck, which is not formalized. The theorem is for families whose number of qubits and norm of the Hamiltonian grow at most like a power of the size. For positive β, c and κ the explicit upper estimate on the lower bound tends to zero for every family of states.
- **The entropy of the state does not fall under the noise**, only where the heat of amplitude damping, times $\beta$, becomes a floor for the entropy production (the last part of `damping_heat`, Theorem 3.2 (3)).
- **The family of states in the limit of small error probability** (`slope_limit`, `biased_ratio`, Theorem 3.2 (2)): full rank, diagonal in one fixed eigenbasis of the checks, with the three conditions of the paper on the populations. The one-qubit Pauli operators permute this basis up to phases. In `biased_ratio` the memories have separate bases but share the same fixed number of qubits and error parameter. A Pauli operator that triggers no check leaves the states unchanged. In the paper this is $[Z_i, \rho_{\rm cl}] = 0$ for the classical memory.

The noise reference uses a full-rank factor `τ_A` and `reference_tradeoff` also requires full-rank `τ_RA`. In the theorems with ancillas the recovery enters as a finite family of linear maps with reference states of full rank, with one more hypothesis: the sum of their trace expressions `entProd` in the given state is not negative. For generators in GKLS form with invariant states of full rank this sum is their entropy production, and `spohn` proves the hypothesis. For other linear maps it is only a number with this sign.

## The main theorems

| Paper | Lean | File in `MemoryThermodynamics/Main` |
| --- | --- | --- |
| Section 2: Spohn's inequality | `spohn` | `Tracing` |
| Theorem 3.1 (1): tracing out the ancilla | `ancilla_tracing` | `Tracing` |
| Theorem 3.1 (2), (3): reset noise, Pauli noise, depolarizing noise | `jeffreys`, `pauli_identity`, `depolarizing_split`, `resetNoise_thermal`, `pauliNoise_thermal` | `Identities` |
| Theorem 3.2 (1): the separable ceiling | `separable_ceiling`, `classical_separable` | `Separation` |
| Theorem 3.2 (1): codes of distance at least two | `code_condEntropy`, `reference_decoupling`, `universal_maximum`, `stabilizer_marginals`, `stabilizer_forward_maximum` | `Separation` |
| Theorem 3.2 (1): near the code, and the floor | `continuity_floor`, `continuity_threshold`, `forward_divergence`, `thermal_reset_floor`, `entanglementPart_le_entProd` | `Separation`, `Threshold` |
| Theorem 3.2 (2): sectors and checks | `sector_bound`, `anticommuting_check`, `binary_check_bound`, `sector_bound_equality`, `sector_jump_infinite`, `proper_support_infinite` | `Sectors` |
| Theorem 3.2 (2): biased noise, including the limit of the quotient from the two slopes | `slope_limit`, `slope_ratio`, `classical_eigenBasis`, `biased_ratio` | `Slope` |
| Theorem 3.2 (3): finite amplitude-damping identities and error estimate | `damping_heat`, `damping_code`, `damping_low_temperature` | `Damping` |
| Theorem 3.4 (1): the trade-off with a reference | `reference_tradeoff` | `Davies` |
| Theorem 3.4 (2): the floor from the checks | `check_floor`, `check_floor_independent` | `Davies`, `IndependentChecks` |
| Theorem 3.4 (3): spectators and passive decay | `spectator_invariance`, `passive_decay`, `passive_decay_coherent` | `Davies` |
| Theorem 3.5 (1): the cost of cooling | `cooling_overhead`, `reversible_limit`, `local_cooling`, `quantum_cooling`, `coherence_excess` | `Cooling`, `QuantumCooling` |
| Theorem 3.5 (2): distance and lifetime | `total_depolarizing_floor`, `local_cooling_floor`, `lifetime_scaling` | `Davies`, `Cooling` |
| Theorem 3.6 (1): families with one constant | `uniform_floor` | `Escape` |
| Theorem 3.6 (2): the gap and the collapse | `mlsi_le_gap`, `mlsi_collapse` | `Escape` |

Theorem 3.6 (3) has no statement of its own. It says that Theorems 3.1 and 3.2 (1), (2) hold in every dimension, and these theorems have no hypothesis on geometry.

The quadratic scaling of the abstract is a chain of three theorems. `total_depolarizing_floor` gives the floor for the entropy production of the noise plus the trace expressions of the recovery, `local_cooling_floor` the floor for the defect density under local cooling, and `lifetime_scaling` combines them with the hypothesis on the failure rate. The total bound uses full rank, and the local cooling bound needs a finite nonempty family of defect probabilities strictly between zero and one. The scaling step requires `d ≥ 1`, positive `γ, τ, c₁, p` and the thresholds in the claim map.

The floor under a Davies bath with $d^2 - 1$ checks in Theorem 3.5 (2) has no statement of its own. It uses the active part of `uniform_floor` with $|A| = d^2 - 1$. The extensive positive bound needs full rank, independent checks, equal couplings on a nonempty set and a positive lower bound `c₀` on the binary divergence of the mean defect probability from its thermal value.

`CLAIM_MAP.tsv` records the formalized declarations, their principal hypotheses and selected omissions.

## How the proof is organized

| Step | Main result | Files |
| --- | --- | --- |
| Trace inequalities in eigenbases | Klein’s inequality and product-state additivity in `Entropy/Basic`, subadditivity for full-rank marginals in `Main/Davies/ArakiLieb` | `Entropy/Basic`, `Main/Davies/ArakiLieb` |
| Concavity of the conditional entropy, relative entropy cannot increase under projective measurement of full-rank inputs | `separable_ceiling`, `check_floor` use them | `Entropy/Convex`, `Entropy/Mixing` |
| The entropy production is not negative, and tracing out a system lowers it | `ep_core`, `ep_spohn` | `Entropy/Production` |
| Operators on single qubits, reset and Pauli noise in GKLS form | `twirl`, `isGKLS_resetNoise` | `Qubit/Site` |
| Knill–Laflamme condition and conditional entropy | `condEntropy_of_isLogical` | `Code/KnillLaflamme` |
| Stabilizer checks, sectors, syndromes | `pauliAt_sector` | `Code/Stabilizer` |

## Where the Lean proof differs from the paper

1. **Spohn's inequality and data processing.** The library proves Spohn’s inequality for the stated full-rank states. It proves data processing for full-rank channel inputs and outputs, and for projective measurements on full-rank inputs. A generator in GKLS form is the derivative of explicit channels, and one trace inequality gives both that the entropy production is not negative and that it falls when a system is traced out.
2. **Separable states.** That $S(i\,|\,Q\setminus i) \ge 0$ for fully separable states is proved from the concavity of the conditional entropy.
3. **Winter's continuity bound** is proved in the form in which Theorem 3.2 (1) uses it.
4. **Theorem 3.6 (2).** The inequality of Kastoryano and Temme is proved by comparing two rates of decay along one evolution. "Gap" means a rate with which a traceless Hermitian matrix that is not zero decays. For the dissipative part of a Davies generator, which is self-adjoint for a weighted inner product, the spectral gap is such a rate. Lean assumes a decay mode and does not formalize this identification. For other generators the gap can belong to a complex eigenvalue, and then the theorem does not speak about it.

## What is not here

These parts of the printed theorems lie outside the stated Lean conclusions.

| Theorem | What |
| --- | --- |
| 3.2 (2) | the examples $[[5,1,3]]$, Steane, $[[4,2,2]]$ and rotated $[[9,1,3]]$ with their numbers of syndromes, and the value $-\frac34\ln 4$ per qubit; that syndrome-reset steady states satisfy the condition on the ratios; the remarks on equality when some rates vanish and on the steady states of Suite 1 |
| 3.2 (3) | the joint low-temperature limit and comparison of growth rates for quantum and classical codes (Lean gives a finite error bound), the numbers of Suite 2, the DualRail examples, idle bits as equilibrium spectators, and the window $2^N e^{-\Delta} \ll 1$ for a global syndrome reset |
| 3.4 (1) | the cited remark that finite-dimensional GNS-symmetric semigroups have a positive constant of the complete inequality |
| 3.4 (2) | that open-boundary surface codes, $[[5,1,3]]$ and the Steane code have independent checks |
| 3.4 (3) | the estimates $O(N)$ and $O(\ln N)$ for lattice Hamiltonians |
| 3.5 (2) | the area law, and whether the recovery jumps are local on the lattice |
| 3.6 (1) | that the named two-dimensional codes have a uniform constant under the size-independent coupling and mixing hypotheses of the cited results |
| 3.6 (2) | that a bottleneck closes the gap, the lifetimes of the 4D and 3D memories, the critical temperature of the 4D toric code (cited), and the remarks on slow relaxation between sectors |

The simulations of the paper and its Remark 3.3 are not formalized either.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
