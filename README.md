# Entanglement Doubles the Forward-Divergence Component of Depolarizing Dissipation in Quantum Error Correction

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/FCOLI.VYDJG  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25663440  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25472447  
**Hexagon Math:** https://hexagonmath.org/2612.06701

## Abstract

Two-dimensional topological commuting stabilizer Hamiltonians lack macroscopic energy barriers by the Bravyi–Terhal no-go theorem, and standard translation-invariant 2D topological CSS and Abelian quantum-double Hamiltonians under local Davies baths exhibit rapid thermal mixing, forcing scalable low-dimensional quantum memories at nonzero temperature to rely on continuous active or autonomous error correction. We establish non-perturbative continuous-time entropy-production bounds directly from the Gorini–Kossakowski–Sudarshan–Lindblad (GKLS) master equation for arbitrary N-qubit quantum error-correcting codes coupled to local depolarizing, biased-Pauli, generalized amplitude-damping, or finite-temperature Davies baths alongside arbitrary thermally consistent recovery and ancillas. First, combining Spohn's entropy production, ancilla-tracing monotonicity, and Knill–Laflamme decoupling, we prove an exact local-reset Quantum Jeffreys identity on the reduced data state and show that every weight-1-stabilizer-free [[N,K,d >= 2]] stabilizer code satisfies S(i | Q\i) = −ln 2 across all pure and mixed logical states, saturating the forward-divergence component of depolarizing noise dissipation at its universal maximum 2Nγ ln 2 — strictly twice the Nγ ln 2 ceiling of every separable or classical state (with an explicit Winter-continuity lower bound near the codespace). Second, for stabilizer codes of distance d >= 2 without weight-1 stabilizers, syndrome data processing yields an exact non-asymptotic syndrome-sector Pauli bound and a uniform-in-N binary-check bound; under Z-biased Pauli noise of bias η = γ_Z / γ_⊥ with adjacent-sector regularity, these codes incur an exact (1 + η/2)× steeper logarithmic noise-dissipation slope than computational-Z-diagonal classical memories, while under non-unital generalized amplitude damping (βω > 0) they incur extensive Θ(Nβω) entropy flux versus Θ(βω) for unbiased constant-weight classical codes of bounded weight w = O(1) in the joint regime βω ≫ ln N. Third, for stabilizer codes under finite-temperature Davies baths we prove an exact hardware-plus-information-loss trade-off (conditional on uniform complete MLSI) alongside active-patch bounds in terms of the ordinary MLSI constant, derive conditional quadratic [ln(γτ_L)]² scaling for local depolarizing noise in 2D under local per-check cooling, and show that the MLSI lower-bound obstruction collapses if a Peierls bottleneck makes the spectral gap decay exponentially, as assumed here for 4D toric and 3D macroscopic-barrier codes. Double-precision simulations across five-qubit, Steane, rotated surface, and 2D/4D toric Glauber sweeps (up to N = 3,750 qubits) together with independent CPU cross-checks confirm every exact identity and corroborate the finite-size 2D-versus-4D thermal transition.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_entanglement_doubles_qec_dissipation_floor/tree/main/lean

**Lean coverage is partial.** The 49 statements checked with `lake comparator` and nanoda 0.4.32 include Spohn’s inequality and selected identities and bounds from Theorems 3.1, 3.2, 3.4, 3.5 and 3.6(1)–(2). For Theorem 3.2(3), Lean proves finite heat formulas and bounds the error in the normalized heat current by `N exp(−βω)`. The joint low-temperature limit and the comparison of quantum and classical growth rates remain outside Lean. See the [Lean guide](lean/README.md) for the precise scope. Part 3.6(3) follows from the dimension-independent results and has no separate statement. The proofs use Lean's three standard axioms and no custom axioms. One short step of the paper is a hypothesis in `slope_limit` and `biased_ratio`. The one-qubit Pauli operators must permute the chosen joint eigenbasis up to phases. Lean verifies this for the computational basis with Z checks and for the [[4,2,2]] example.

The biased-noise ratio compares memories with the same number of qubits and the same error parameter. Classical states must be invariant under Pauli operators that trigger no check, as they are in the computational Z basis. As in the text, the constants of the two Sobolev inequalities, the lower bound for the logical failure rate in Theorem 3.5(2), and the decay of the spectral gap in Theorem 3.6(2) are hypotheses. The active entropy-production bounds, check measurements and spectator identity retain full-rank conditions. The noise reference uses a full-rank ancilla factor and the reference trade-off also uses a full-rank reference–ancilla factor. For a general recovery the sum of the `entProd` terms with full-rank reference states must be nonnegative in the given state. When the Hamiltonian commutes with the invariant state, passive relative-entropy decay and its uniform version hold for every initial state. The coherent-information and retention bounds allow every initial joint state, including pure states. Under the decay and growth hypotheses, an upper estimate on the lower bound tends to zero for every family of states. The forward-divergence doubling theorem applies to pure and mixed logical states of stabilizer codes of distance at least two without a stabilizer of weight one.

The [earlier Palomar entry](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000131&version=1) corresponds to the [proof at the v3 tag](https://github.com/david44hello/paper_entanglement_doubles_qec_dissipation_floor/tree/v3/lean). That proof required full rank in the passive, coherent and collapse estimates.

References [11, 12] give a uniform constant for the two-dimensional codes named in Theorem 3.6(1) under their size-independent coupling and mixing hypotheses. This result remains outside Lean. Also not formalized are the results for the example codes (Lean only checks that [[4,2,2]] satisfies the hypotheses on codes in Theorem 3.2(1) and (2)), further remarks inside the theorems that no proof uses (for example, that syndrome-reset steady states satisfy the condition on the ratios in Theorem 3.2(2)), the numerical results, the link from a free-energy bottleneck to the gap, and the lifetimes of the 4D and 3D memories.

Theorem numbers as in version 4 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_entanglement_doubles_qec_dissipation_floor/

## Contents

- `paper/entanglement_doubles_qec_dissipation_floor_v4.pdf`: the paper (v4, 22 pages).
- `paper/entanglement_doubles_qec_dissipation_floor_v4.tex`: its LaTeX source.
- `paper/figures/fig1_depol_biased.pdf, paper/figures/fig2_gad_cooling.pdf, paper/figures/fig3_davies_mlsi_clsi.pdf, paper/figures/fig4_dimensional_escape.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_entanglement_doubles_qec_dissipation_floor/tree/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_entanglement_doubles_qec_dissipation_floor/tree/main/timestamps/v1/SHA256SUMS.txt) (9 files: PDF, source archive, supplemental files) | RFC 3161 (DigiCert): `2026-12-21 05:26:52 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981025** (`2026-12-21 05:30:19 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_entanglement_doubles_qec_dissipation_floor/tree/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_entanglement_doubles_qec_dissipation_floor/tree/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 03:42:26 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981135** (`2026-12-22 05:14:42 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_entanglement_doubles_qec_dissipation_floor/tree/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_entanglement_doubles_qec_dissipation_floor/tree/main/timestamps/v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 12:16:37 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_entanglement_doubles_qec_dissipation_floor/tree/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_entanglement_doubles_qec_dissipation_floor/tree/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 18:55:47 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981721** (`2026-12-26 19:09:45 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
