# Entanglement Doubles the Dissipation Floor of Quantum Error Correction

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

- **Current public version:** v1 (December 21, 2026)
- **Zenodo Concept DOI (all versions):** https://doi.org/10.5281/zenodo.25472447
- **Zenodo v1 DOI:** https://doi.org/10.5281/zenodo.25472448
- **Cryptographic timestamp proofs:** [`timestamps/`](https://github.com/david44hello/paper_entanglement_doubles_qec_dissipation_floor/tree/main/timestamps)

## Abstract

Two-dimensional topological commuting stabilizer Hamiltonians lack macroscopic energy barriers by the Bravyi–Terhal no-go theorem, and standard translation-invariant 2D topological CSS and Abelian quantum-double Hamiltonians under local Davies baths exhibit rapid thermal mixing, forcing scalable low-dimensional quantum memories at nonzero temperature to rely on continuous active or autonomous error correction. We establish non-perturbative continuous-time entropy-production bounds directly from the Gorini–Kossakowski–Sudarshan–Lindblad (GKLS) master equation for arbitrary N-qubit quantum error-correcting codes coupled to local depolarizing, biased-Pauli, generalized amplitude-damping, or finite-temperature Davies baths alongside arbitrary thermally consistent recovery and ancillas. First, combining Spohn's entropy production, ancilla-tracing monotonicity, and Knill–Laflamme decoupling, we prove an exact local-reset Quantum Jeffreys identity on the reduced data state and show that every weight-1-stabilizer-free [[N,K,d >= 2]] stabilizer code satisfies S(i | Q\i) = -ln 2 across all pure and mixed logical states, fixing the forward-divergence depolarizing dissipation floor at 2N gamma ln 2 — strictly twice the N gamma ln 2 ceiling of every separable or classical state. Second, syndrome data processing yields an exact non-asymptotic syndrome-sector Pauli bound and a uniform-in-N binary-check bound; under Z-biased Pauli noise of bias eta = gamma_Z / gamma_perp with adjacent-sector regularity, quantum codes incur an exact (1 + eta/2)x steeper logarithmic noise-dissipation slope than computational-Z-diagonal classical memories, while under non-unital generalized amplitude damping (beta omega > 0) they incur extensive Theta(N beta omega) entropy flux versus Theta(beta omega) for unbiased constant-weight classical codes in the joint regime beta omega >> ln N. Third, for finite-temperature Davies baths we prove an exact hardware-plus-information-loss trade-off (conditional on uniform complete MLSI) alongside unconditional active-patch ordinary-MLSI bounds, derive conditional quadratic [ln(gamma tau_L)]^2 scaling in 2D under local per-check cooling, and show how Peierls-barrier spectral-gap suppression collapses the MLSI lower-bound obstruction in 4D toric and 3D macroscopic-barrier codes. Double-precision simulations across five-qubit, Steane, rotated surface, and 2D/4D toric Glauber sweeps (up to N = 3,750 qubits) together with independent CPU cross-checks confirm every exact identity and corroborate the finite-size 2D-versus-4D thermal transition.

## Files

- `entanglement_doubles_qec_dissipation_floor_v1.pdf` — Compiled preprint (22 pages, 4 vector figures, 38 references)
- `entanglement_doubles_qec_dissipation_floor.tex`, `refs.bib`, `figures/` — LaTeX source, bibliography, and vector PDF figures

## Rights

All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (9 files: PDF, source archive, supplemental files) | RFC 3161 (DigiCert): `2026-12-21 05:26:52 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981025** (`2026-12-21 05:30:19 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
