# Cryptographic Timestamp Proof — paper_entanglement_doubles_qec_dissipation_floor (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_entanglement_doubles_qec_dissipation_floor (v3)`
- **Proof Package Generated:** `2026-12-23 12:16:39 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `250d64ef04e10e157d8b0316e85196b9609e29235b42fcf6c6d308f77c75015b`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 12:16:37 UTC** (signed by DigiCert, serial `0x0DDAB61CBF7325ABC4CA7D1646DD69BD`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 12:16 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `entanglement_doubles_qec_dissipation_floor_v3.pdf` | 780,785 | `c53676230469ed6b5f205cc6fab00725f78b3b7fc1146cdee34030c0411d35e3` |
| `entanglement_doubles_qec_dissipation_floor_v3_source.zip` | 178,956 | `5f69a7d3f0508db3e8074652249e1c1b74c9ec4025e31c94d26669e15547da33` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `250d64ef04e10e157d8b0316e85196b9609e29235b42fcf6c6d308f77c75015b`) at **`2026-12-23 12:16:37 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `entanglement_doubles_qec_dissipation_floor_v3.pdf.tsr` certifies `entanglement_doubles_qec_dissipation_floor_v3.pdf` (SHA-256 `c53676230469ed6b5f205cc6fab00725f78b3b7fc1146cdee34030c0411d35e3`) at **`2026-12-23 12:16:37 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `250d64ef04e10e157d8b0316e85196b9609e29235b42fcf6c6d308f77c75015b`) — **Pending Bitcoin confirmation — submitted 2026-12-23 12:16 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `entanglement_doubles_qec_dissipation_floor_v3.pdf.ots` certifies `entanglement_doubles_qec_dissipation_floor_v3.pdf` (SHA-256 `c53676230469ed6b5f205cc6fab00725f78b3b7fc1146cdee34030c0411d35e3`) — **Pending Bitcoin confirmation — submitted 2026-12-23 12:16 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25561010
- **GitHub:** https://github.com/david44hello/paper_entanglement_doubles_qec_dissipation_floor/tree/v3
- **Wayback Machine** (`https://zenodo.org/records/25561010`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_entanglement_doubles_qec_dissipation_floor/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_entanglement_doubles_qec_dissipation_floor`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_entanglement_doubles_qec_dissipation_floor (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `entanglement_doubles_qec_dissipation_floor_v3.pdf` and `entanglement_doubles_qec_dissipation_floor_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
