# Lean 4 formalization: Entanglement Doubles the Forward-Divergence Component of Depolarizing Dissipation in Quantum Error Correction

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_entanglement_doubles_qec_dissipation_floor).

This folder proves the numbered parts of the five theorems of the paper. Examples, numerical results and cited remarks inside the theorems are not here, and [WHAT_TO_READ.md](WHAT_TO_READ.md) lists them at its end. The subject is the entropy production of noise and recovery in a memory of $N$ qubits, for generators in GKLS form on finite-dimensional systems. All statements about the entropy production itself are for states of full rank.

- **Theorem 3.1.** Tracing out the ancilla can only lower the entropy production of the noise, and the difference is the rate at which the mutual information decreases. For local reset noise the entropy production is a sum of two relative entropies per qubit, for Pauli noise a sum of one relative entropy per Pauli operator.
- **Theorem 3.2 (1).** For depolarizing noise at rate $\gamma > 0$ the forward part of the entropy production is at most $N\gamma\ln 2$ in every fully separable state. In every logical state, pure or mixed, of a stabilizer code of distance at least two without a stabilizer of weight one it is $2N\gamma\ln 2$, the maximum over all states.
- **Theorem 3.2 (2).** For states of full rank the populations of the syndrome sectors, and the defect probabilities of single checks, give lower bounds for the entropy production of Pauli noise. For biased noise and two families of states of full rank, each diagonal in a fixed eigenbasis of its own checks and with the conditions of the paper on the populations, the ratio of the entropy productions of the noise in a quantum and a classical memory tends to $1 + \eta/2$ as the error probability goes to zero.
- **Theorem 3.2 (3).** The heat of generalized amplitude damping is an exact function of the mean excitation. The heat into the bath, times $\beta$, is a floor for the entropy production of states of full rank if the noise does not lower the entropy of the state.
- **Theorem 3.4.** If the noise satisfies a complete modified logarithmic Sobolev inequality with a positive constant, entropy production plus the loss of correlation with a reference system pays for the stored coherent information. If it satisfies the ordinary inequality with a positive constant, the measured checks give a floor for the entropy production, and passive storage decays exponentially.
- **Theorem 3.5.** Cooling a syndrome sector needs an affinity above a logarithm of populations, and it has a cost. If the logical failure rate has the lower bound of the paper, a floor for the defect density makes the entropy production grow at least like the square of the logarithm of the lifetime.
- **Theorem 3.6.** If a family of stabilizer Hamiltonians has one positive constant in the ordinary inequality, all members have the floor of Theorem 3.4. The constant is at most the spectral gap. So if the gap decays exponentially in a power of the size, the lower bound collapses, for families whose number of qubits and norm of the Hamiltonian grow at most like a power of the size.

**What is assumed.** No custom axiom, and no result of others stands as a hypothesis for all systems. Five properties of the given noise, code or states are hypotheses of the theorems that use them, as in the paper: the constants of the two Sobolev inequalities (3.4 and 3.6), the lower bound for the logical failure rate (3.5 (2)), the decay of the spectral gap (3.6 (2)), that the noise does not lower the entropy of the state where the heat becomes a floor (3.2 (3)), and the form of the family of states in the limit of small error probability (3.2 (2)). The recovery enters with one more hypothesis: its total entropy production in the given state is not negative. `spohn` proves this for generators in GKLS form with invariant states of full rank. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) lists the conditions of each theorem, and [AUDIT_NOTES.md](AUDIT_NOTES.md) explains them.

All proofs use only Lean's three standard axioms. The one file with open proofs is `MemoryThermodynamicsChallenge.lean`. It states the compared theorems for an independent check with `lake comparator`. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The last line must be `PASS Build, source scan and mapped declaration audit.` The script scans the sources, builds the library and `MemoryThermodynamicsSolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `MemoryThermodynamicsChallenge`. The comparator checks that file separately.

The library depends on Mathlib only.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
