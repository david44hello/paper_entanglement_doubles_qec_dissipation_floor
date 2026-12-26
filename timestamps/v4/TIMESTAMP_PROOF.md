# Cryptographic Timestamp Proof — paper_entanglement_doubles_qec_dissipation_floor (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_entanglement_doubles_qec_dissipation_floor (v4)`
- **Proof Package Generated:** `2026-12-26 18:55:53 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `4ea3d20acb7f95cfb33c0e11aec79fbc8f0b6f8198e1ff898623dc3332627dff`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 18:55:47 UTC** (signed by DigiCert, serial `0xB3F3B87B4C24E07EC07B286CE5891F7A`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #981721 at 2026-12-26 19:09:45 UTC** (block hash `00000000000000000001d8567ff59345f47c3343a76201f23d40611f2af3e4bf`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `entanglement_doubles_qec_dissipation_floor_v4.pdf` | 754,132 | `49f0d352d15c4c8372eed51160b2ca7545c7342eff376559fa544e0f0c4140fd` |
| `entanglement_doubles_qec_dissipation_floor_v4.tex` | 113,584 | `8c44acdda66f157b224df923ff1ed28e105cb5d3853da68178eb010d464e44c9` |
| `entanglement_doubles_qec_dissipation_floor_v4_source.zip` | 178,499 | `1867fd2bb280553be17e9b961574433b63b804e77af53abf662c464da084b4b7` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `4ea3d20acb7f95cfb33c0e11aec79fbc8f0b6f8198e1ff898623dc3332627dff`) at **`2026-12-26 18:55:47 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `entanglement_doubles_qec_dissipation_floor_v4.pdf.tsr` certifies `entanglement_doubles_qec_dissipation_floor_v4.pdf` (SHA-256 `49f0d352d15c4c8372eed51160b2ca7545c7342eff376559fa544e0f0c4140fd`) at **`2026-12-26 18:55:47 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `4ea3d20acb7f95cfb33c0e11aec79fbc8f0b6f8198e1ff898623dc3332627dff`) — **Confirmed in Bitcoin block #981721 at `2026-12-26 19:09:45 UTC`** (block `00000000000000000001d8567ff59345f47c3343a76201f23d40611f2af3e4bf`).
- **OpenTimestamps (`.ots`):** `entanglement_doubles_qec_dissipation_floor_v4.pdf.ots` certifies `entanglement_doubles_qec_dissipation_floor_v4.pdf` (SHA-256 `49f0d352d15c4c8372eed51160b2ca7545c7342eff376559fa544e0f0c4140fd`) — **Confirmed in Bitcoin block #981721 at `2026-12-26 19:09:45 UTC`** (block `00000000000000000001d8567ff59345f47c3343a76201f23d40611f2af3e4bf`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25663440
- **GitHub:** https://github.com/david44hello/paper_entanglement_doubles_qec_dissipation_floor/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25663440`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_entanglement_doubles_qec_dissipation_floor/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_entanglement_doubles_qec_dissipation_floor`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_entanglement_doubles_qec_dissipation_floor (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `entanglement_doubles_qec_dissipation_floor_v4.pdf` and `entanglement_doubles_qec_dissipation_floor_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
