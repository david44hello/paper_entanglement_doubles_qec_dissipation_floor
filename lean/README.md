<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-23-000131](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000131&version=1).**

The formalized theorems are proved under their stated hypotheses using only Lean's three standard axioms, with no step of the paper assumed; formal coverage of Theorems 3.4(3), 3.6(1), and 3.6(2) is partial relative to the paper's rank-deficient cases due to full-rank state hypotheses listed below (zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 23, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_entanglement_doubles_qec_dissipation_floor/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Entanglement Doubles the Forward-Divergence Component of Depolarizing Dissipation in Quantum Error Correction

Theorem numbers as in version 3 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_entanglement_doubles_qec_dissipation_floor).

This folder proves the numbered parts of the five theorems of the paper under their stated Lean hypotheses (partial coverage of Theorems 3.4(3), 3.6(1), and 3.6(2) where Lean requires full-rank initial states or state families). Examples, numerical results and cited remarks inside the theorems are not here, and [WHAT_TO_READ.md](WHAT_TO_READ.md) lists them at its end. The subject is the entropy production of noise and recovery in a memory of $N$ qubits, on finite-dimensional systems. The noise is a generator in GKLS form. In the theorems with ancillas the recovery is a finite family of linear maps, in Theorem 3.5 (1) it is a concrete generator in GKLS form. All statements about the entropy production itself are for states of full rank. In Lean, passive relative-entropy decay and its uniform version require full-rank initial data. Coherent-information decay and the retention bound require a full-rank initial joint state. The collapse estimate for the lower bound applies to full-rank state families. The forward-divergence doubling theorem covers pure and mixed logical states. In Lean `entProd` is the trace expression $-\mathrm{Tr}\,\mathcal L(\rho)(\ln\rho - \ln\sigma)$ for any linear map $\mathcal L$. It is the entropy production if $\mathcal L$ is a generator in GKLS form with the invariant state $\sigma$ of full rank.

- **Theorem 3.1.** Tracing out the ancilla can only lower the entropy production of the noise, and the difference is the rate at which the mutual information decreases. For local reset noise the entropy production is a sum of two relative entropies per qubit, for Pauli noise a sum of one relative entropy per Pauli operator, each weighted with its rate.
- **Theorem 3.2 (1).** For depolarizing noise at rate $\gamma > 0$ the forward part of the entropy production, $\sum_i\gamma(\ln 2 - S(i\,|\,Q\setminus i))$, is defined for every state. It is at most $N\gamma\ln 2$ in every fully separable state. In every state it is at most $2N\gamma\ln 2$. Every logical state, pure or mixed, of a stabilizer code of distance at least two without a stabilizer of weight one attains this upper bound.
- **Theorem 3.2 (2).** For states of full rank the populations of the syndrome sectors, and the defect probabilities of single checks, give lower bounds for the entropy production of Pauli noise. For biased noise and two families of states of full rank, each diagonal in a fixed eigenbasis of its own checks and with the conditions of the paper on the populations, the ratio of the entropy productions of the noise in a quantum and a classical memory tends to $1 + \eta/2$ as the error probability goes to zero. The rates are $g, g, \eta g$ for $X, Y, Z$ with $g > 0$ and $\eta \ge 0$. The quantum memory is a stabilizer code of distance at least two without a stabilizer of weight one, the classical memory has checks made of $Z$ only that touch every qubit, and the one-qubit Pauli operators permute each eigenbasis up to phases.
- **Theorem 3.2 (3).** For generalized amplitude damping the entropy flux into the bath, that is $\beta$ times the heat, is an exact function of the mean excitation. It is a floor for the entropy production of states of full rank if the noise does not lower the entropy of the state.
- **Theorem 3.4.** If the noise satisfies a complete modified logarithmic Sobolev inequality with a positive constant, entropy production plus the loss of correlation with a reference system pays for the stored coherent information. If it satisfies the ordinary inequality with a positive constant, the measured checks give a floor for the entropy production. Without recovery, passive relative-entropy decay (ordinary inequality) requires full-rank initial data, and coherent-information decay and the retention bound (complete inequality) require a full-rank initial joint state; both have upper bounds that decay like $e^{-2\alpha t}$.
- **Theorem 3.5.** Cooling a syndrome sector needs an affinity above a logarithm of populations, and it has a cost. For depolarizing noise on $N = d^2$ qubits, if the logical failure rate has the lower bound of the paper at distance $d$ and the mean defect density $p$ satisfies $0 < p_{\min} \le p < p_c < 1/2$, the entropy production of the noise plus the trace expressions of the recovery grows at least like the square of the logarithm of the lifetime.
- **Theorem 3.6.** If a family of stabilizer Hamiltonians has one positive constant in the ordinary inequality, all members have the floor of Theorem 3.4 (with passive decay in `uniform_floor` requiring full-rank initial data). The constant is at most every rate with which a traceless Hermitian matrix that is not zero decays. For generators that are self-adjoint for a weighted inner product the spectral gap is such a rate. So if it falls exponentially in a power of the size, the lower bound collapses for full-rank state families whose number of qubits and norm of the Hamiltonian grow at most like a power of the size.

**What is assumed.** No custom axiom, no step of the paper, and no result of others stands as a hypothesis for all systems. Five properties of the given noise, code or states are hypotheses of the theorems that use them, as in the paper: the constants of the two Sobolev inequalities (3.4 and 3.6), the lower bound for the logical failure rate (3.5 (2)), the decay of the spectral gap (3.6 (2)), that the noise does not lower the entropy of the state where the heat becomes a floor (3.2 (3)), and the form of the family of states in the limit of small error probability (3.2 (2)). In addition, Lean requires full-rank initial data in `passive_decay` and `uniform_floor`, a full-rank initial joint state in `passive_decay_coherent`, and full-rank state families in the collapse estimate of `mlsi_collapse` (narrower than the paper's rank-deficient cases; `stabilizer_forward_maximum` covers pure and mixed logical states). Some parts also ask for independent checks (3.4 (2), 3.6 (1)) or for a Hamiltonian that commutes with the invariant state (3.4 (3)). In the theorems with ancillas the recovery enters as a finite family of linear maps with reference states of full rank, with one more hypothesis: the sum of their trace expressions `entProd` in the given state is not negative. For generators in GKLS form with invariant states of full rank this sum is their entropy production, and `spohn` proves the hypothesis. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) lists the conditions of each theorem, and [WHAT_TO_READ.md](WHAT_TO_READ.md) explains them.

All proofs use only Lean's three standard axioms. The one file with open proofs is `MemoryThermodynamicsChallenge.lean`. It states the compared theorems for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The last line must be `PASS Build, source scan and mapped declaration audit.` The script scans the sources, builds the library and `MemoryThermodynamicsSolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `MemoryThermodynamicsChallenge`. The comparator checks that file separately.

The library depends on Mathlib only.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
