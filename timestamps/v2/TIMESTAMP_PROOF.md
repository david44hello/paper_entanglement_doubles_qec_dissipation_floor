# Cryptographic Timestamp Proof — paper_entanglement_doubles_qec_dissipation_floor (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_entanglement_doubles_qec_dissipation_floor (v2)`
- **Proof Package Generated:** `2026-12-22 03:42:32 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `e9e33140c6b3dca47bebc9a3fbc97fc896beb256f1a05c2dbb06cf59dc896782`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 03:42:26 UTC** (signed by DigiCert, serial `0xD98D907F63EC4EB06EF2332534C0113D`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #981135 at 2026-12-22 05:14:42 UTC** (block hash `000000000000000000005780d4541de703d996e1040e71c23c80f8c291e5973f`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `entanglement_doubles_qec_dissipation_floor_v2.pdf` | 776,478 | `5fe682797f4159efc0efda87b54d94644e07f92f7f7c0bae208cb2a514620e4a` |
| `entanglement_doubles_qec_dissipation_floor.tex` | 102,613 | `3434c5f25f11aa5949bebcbb78015651475731d2e06a6f8d9db2f48ac430e745` |
| `entanglement_doubles_qec_dissipation_floor_v2_source.zip` | 182,475 | `2ecfa5084facd5b725d8ca981eea4cdc18d4711fa8077b223b99a9258bb5300d` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `e9e33140c6b3dca47bebc9a3fbc97fc896beb256f1a05c2dbb06cf59dc896782`) at **`2026-12-22 03:42:26 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `entanglement_doubles_qec_dissipation_floor_v2.pdf.tsr` certifies `entanglement_doubles_qec_dissipation_floor_v2.pdf` (SHA-256 `5fe682797f4159efc0efda87b54d94644e07f92f7f7c0bae208cb2a514620e4a`) at **`2026-12-22 03:42:26 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `e9e33140c6b3dca47bebc9a3fbc97fc896beb256f1a05c2dbb06cf59dc896782`) — **Confirmed in Bitcoin block #981135 at `2026-12-22 05:14:42 UTC`** (block `000000000000000000005780d4541de703d996e1040e71c23c80f8c291e5973f`).
- **OpenTimestamps (`.ots`):** `entanglement_doubles_qec_dissipation_floor_v2.pdf.ots` certifies `entanglement_doubles_qec_dissipation_floor_v2.pdf` (SHA-256 `5fe682797f4159efc0efda87b54d94644e07f92f7f7c0bae208cb2a514620e4a`) — **Confirmed in Bitcoin block #981135 at `2026-12-22 05:14:42 UTC`** (block `000000000000000000005780d4541de703d996e1040e71c23c80f8c291e5973f`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25511964
- **GitHub:** https://github.com/david44hello/paper_entanglement_doubles_qec_dissipation_floor/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25511964`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_entanglement_doubles_qec_dissipation_floor/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_entanglement_doubles_qec_dissipation_floor`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_entanglement_doubles_qec_dissipation_floor (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `entanglement_doubles_qec_dissipation_floor_v2.pdf` and `entanglement_doubles_qec_dissipation_floor_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
