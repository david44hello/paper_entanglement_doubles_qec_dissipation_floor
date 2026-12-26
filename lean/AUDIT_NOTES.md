# Notes on scope

## Results of others

The library declares no axiom, and no published theorem stands as a hypothesis. Spohn's inequality, the monotonicity under a partial trace, Winter's continuity bound in the form used here, and the inequality of Kastoryano and Temme are proved.

Seven theorems start from a constant of a Sobolev inequality: the ordinary one in `check_floor`, `passive_decay`, `uniform_floor`, `mlsi_le_gap` and `mlsi_collapse`, the complete one in `reference_tradeoff` and `passive_decay_coherent`. In `uniform_floor` the constant is the same for the whole family. `mlsi_collapse` also assumes the decay of the gap. Cited results give such properties for special systems. The cited results themselves are not stated in Lean.

## The conditions of the theorems

1. **`entProd` and full rank.** `entProd` is the trace expression $-\mathrm{Tr}\,\mathcal L(\rho)(\ln\rho - \ln\sigma)$ for any linear map $\mathcal L$. It is the entropy production rate of the paper if $\mathcal L$ is a generator in GKLS form with the invariant state $\sigma$, and the state and $\sigma$ have full rank. Every theorem about `entProd` itself asks for full rank. In addition, in Lean, passive relative-entropy decay (`passive_decay`) and its uniform version (`uniform_floor`) require full-rank initial data, coherent-information decay and the retention bound (`passive_decay_coherent`) require a full-rank initial joint state (excluding rank-one pure Bell pairs even when both marginals have full rank), and the collapse estimate for the lower bound (`mlsi_collapse`) applies to full-rank state families; this makes coverage of Theorems 3.4(3), 3.6(1), and 3.6(2) partial relative to rank-deficient preparations in the paper. By contrast, `stabilizer_forward_maximum`, `forward_divergence`, `thermal_reset_floor`, `sector_jump_infinite` and `proper_support_infinite` cover pure and mixed states without full rank and use the divergence `relEntropy`, which can be $+\infty$. Local reset noise and Pauli noise are GKLS generators for rates that are not negative (`resetNoise_thermal`, `pauliNoise_thermal`). The identities `jeffreys`, `pauli_identity`, `depolarizing_split`, `sector_bound_equality` and the limit `slope_limit` hold for `entProd` with all real rates.
2. **The recovery.** In `ancilla_tracing`, `reference_tradeoff`, `check_floor`, `total_depolarizing_floor` and `uniform_floor` the recovery is a finite family of linear maps on system and ancilla, each with a reference state of full rank. The only assumption is that the sum of their trace expressions `entProd` in the given state is not negative. That they are generators in GKLS form with these invariant states is not assumed. If they are, the sum is the entropy production of the recovery, and `spohn` gives the assumption. For other linear maps, for example maps that do not preserve the trace, the sum has no physical meaning.
3. **Codes.** A code is a projector that is not zero, so a code space of dimension one is allowed. For it the condition on the distance always holds. The theorems are true there, too.
4. **The binary-check bound.** The assignment of a check to each one-qubit Pauli operator is given, and each check anticommutes with its operator. `anticommuting_check` proves that this is possible for every stabilizer code of distance at least two without a stabilizer of weight one.
5. **Small error probability.** `slope_limit` asks that every basis state in a triggered sector has a population $c\,p\,(1+o(1))$ with $c > 0$, that the populations outside the code space sum to $O(p)$, and that the logarithms of the ratios of connected populations are $O(\ln(1/p))$. These are the conditions of the paper. A Pauli operator that triggers no check leaves the states unchanged. In the paper this is $[Z_i, \rho_{\rm cl}] = 0$ for the classical memory. The basis is an `EigenBasis`. In `biased_ratio` each memory has its own basis. Every joint eigenbasis of the checks and of a complete set of commuting logical Pauli operators is one. Lean proves that there is such a basis for checks made of $Z$ only (`classical_eigenBasis`) and for the code $[[4,2,2]]$ (`code422_eigenBasis`).
6. **Theorem 3.4.** The noise is any generator in GKLS form that leaves the Gibbs state invariant, so in particular a Davies generator. Only `spectator_invariance` does not ask for the invariance. The construction of Davies generators from a bath is not formalized. As noted in item 1, `passive_decay` requires full-rank initial data and `passive_decay_coherent` requires a full-rank initial joint state (and `check_floor`, `check_floor_independent`, and `spectator_invariance` likewise carry full-rank hypotheses on their stated applications).
7. **Theorem 3.5 (2).** `X` in `lifetime_scaling` is a real number with the floor `hX`. This floor is the conclusion of `total_depolarizing_floor` for $N = d^2$. The surface code itself does not enter.
8. **Theorem 3.6 (2).** The bounds on the number of qubits and on the norm of the Hamiltonian are asked for linear sizes $L \ge 1$. "Gap" means any rate with which a traceless Hermitian matrix that is not zero decays. The upper estimate of $2\alpha_L D(\rho\,\|\,\rho_{\rm th})$ tends to zero for full-rank state families (`IsFullState`). Nothing is said about the entropy production itself, as in the paper.

9. **Hypotheses that a proof does not use.** Some statements ask for more than their proof needs, to stay close to the paper: the full rank of the reference states of the recovery (`ancilla_tracing`, `reference_tradeoff`), a positive constant (`check_floor`), generators in GKLS form (`spectator_invariance`), a code space that is not zero (`sector_bound_equality`), and a limit along a proper filter (`slope_limit`).

## Conventions

- All systems are finite-dimensional. States are matrices over $\mathbb C$, and $N$ qubits are matrices indexed by `Fin N → Fin 2`.
- Logarithms are natural. `matLog` puts $\ln 0 = 0$ on the kernel, so that $\rho\ln\rho$ has the usual value.
- `entropy` and `condEntropy` are the von Neumann entropy and $S(i\,|\,Q\setminus i) = S(Q) - S(Q\setminus i)$.
- `entanglementPart` is the forward part $\sum_i\gamma(\ln 2 - S(i\,|\,Q\setminus i))$. The name is that of the paper. It can be positive for separable states, up to $N\gamma\ln 2$.
- `DistTwo` is the Knill–Laflamme condition for one-qubit operators, that is distance at least two.
- `traceNorm` is the trace norm of a Hermitian matrix. The trace distance is half of it.
- Derivatives along an evolution are at time zero. `IsEvolution` says that each matrix entry solves the linear differential equation at all times.

## The hypotheses can hold together

`collapse_hypotheses` gives a family with $L + 1$ qubits and positive constants that satisfies all hypotheses of `mlsi_collapse`. The example is simple: no checks, Hamiltonian zero, and a noise whose rate decays with $L$. The four theorems `code422_…` show that the code $[[4,2,2]]$ satisfies the hypotheses on codes in Theorem 3.2 (1) and (2). These theorems are not compared.

## Lean's default values

- A quotient with denominator $0$ is $0$, and so is $\ln 0$. The theorems on means over qubits ask for $N > 0$, and those on ratios for positive populations or for full rank.
- `klDivergence` is the usual divergence if `p i = 0` wherever `q i = 0`. This holds in all theorems, because an outcome with probability zero in the Gibbs state has a projector that is zero.
- `relEnt` is the relative entropy if the support of the first state lies in that of the second one. In `quantum_cooling` the logical states of the sectors have the same support.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
