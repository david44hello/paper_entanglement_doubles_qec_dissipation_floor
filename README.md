# Entanglement Doubles the Forward-Divergence Component of Depolarizing Dissipation in Quantum Error Correction

Dave Goel · [Paper, version 3](https://doi.org/10.5281/zenodo.25561010) · [Lean 4 proofs and verification instructions](lean/README.md)

## Lean 4 Verification

The [proofs in this snapshot](lean/) are fixed. For the current version on the main branch, see the repository's Lean 4 source: https://github.com/david44hello/paper_entanglement_doubles_qec_dissipation_floor/tree/main/lean

**Lean coverage is partial.** The 49 statements checked with `lake comparator` and nanoda 0.4.32 include Spohn’s inequality and selected identities and bounds from Theorems 3.1, 3.2, 3.4, 3.5 and 3.6(1)–(2). For Theorem 3.2(3), Lean proves finite heat formulas and bounds the error in the normalized heat current by `N exp(−βω)`. The joint low-temperature limit and the comparison of quantum and classical growth rates remain outside Lean. The [claim map](lean/CLAIM_MAP.tsv) records the principal hypotheses and selected omissions. Part 3.6(3) follows from the dimension-independent results and has no separate statement.

When the Hamiltonian commutes with the invariant state, passive relative-entropy decay and its uniform version hold for every initial state. The coherent-information and retention bounds allow every initial joint state, including pure states. The collapse estimate for the lower bound applies to every family of states. The active entropy-production bounds, check measurements and spectator identity retain full-rank conditions. The noise reference uses a full-rank ancilla factor and the reference trade-off also uses a full-rank reference–ancilla factor. The [earlier Palomar entry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000131&version=1) records the [proof at the v3 tag](https://github.com/david44hello/paper_entanglement_doubles_qec_dissipation_floor/tree/v3/lean), which required full rank in all four statements.

One short step of the paper is a hypothesis in `slope_limit` and `biased_ratio`. The one-qubit Pauli operators must permute the chosen joint eigenbasis up to phases. Other explicit inputs include the constants of the two logarithmic Sobolev inequalities, the lower bound on the logical failure rate and the decay of the spectral gap. The cited results of Stengele et al. giving a uniform constant for the named two-dimensional codes under the size-independent coupling and mixing hypotheses of the cited results are not formalized here. The [Lean guide](lean/README.md) details the hypotheses and links to the list of examples, numerical results and remarks outside the formalization.

Copyright (C) Dave Goel 2026–now. Licensed under the [Apache License 2.0](LICENSE).
