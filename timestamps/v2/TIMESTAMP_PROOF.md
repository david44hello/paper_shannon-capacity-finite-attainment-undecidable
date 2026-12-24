# Cryptographic Timestamp Proof — paper_shannon-capacity-finite-attainment-undecidable (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_shannon-capacity-finite-attainment-undecidable (v2)`
- **Proof Package Generated:** `2026-12-24 13:27:36 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `35fcb61f59558fc092aa6938c99f6c750a606c45e9381320125f1fe76d00e887`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 13:27:30 UTC** (signed by DigiCert, serial `0xF9FDE243B85291DA37BA340B8D51C996`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 13:27 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `shannon_capacity_finite_attainment_undecidable_v2.pdf` | 436,738 | `432274a688a2f03eaa851ac5eb580f56c078c36b06ce8fe1eadfdd2a56d829b7` |
| `shannon_capacity_finite_attainment_undecidable_v2.tex` | 40,971 | `5673846da15d8332c2547a94c56ab5401484bd28e8840d70f76fec39be09da02` |
| `shannon_capacity_finite_attainment_undecidable_v2_source.zip` | 15,541 | `a1ede68f21b5656841c74573edb6e27c5c611185ca00a9fd2d25af53df040f3b` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `35fcb61f59558fc092aa6938c99f6c750a606c45e9381320125f1fe76d00e887`) at **`2026-12-24 13:27:30 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `shannon_capacity_finite_attainment_undecidable_v2.pdf.tsr` certifies `shannon_capacity_finite_attainment_undecidable_v2.pdf` (SHA-256 `432274a688a2f03eaa851ac5eb580f56c078c36b06ce8fe1eadfdd2a56d829b7`) at **`2026-12-24 13:27:30 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `35fcb61f59558fc092aa6938c99f6c750a606c45e9381320125f1fe76d00e887`) — **Pending Bitcoin confirmation — submitted 2026-12-24 13:27 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `shannon_capacity_finite_attainment_undecidable_v2.pdf.ots` certifies `shannon_capacity_finite_attainment_undecidable_v2.pdf` (SHA-256 `432274a688a2f03eaa851ac5eb580f56c078c36b06ce8fe1eadfdd2a56d829b7`) — **Pending Bitcoin confirmation — submitted 2026-12-24 13:27 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25601804
- **GitHub:** https://github.com/david44hello/paper_shannon-capacity-finite-attainment-undecidable/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25601804`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_shannon-capacity-finite-attainment-undecidable/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_shannon-capacity-finite-attainment-undecidable`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_shannon-capacity-finite-attainment-undecidable (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `shannon_capacity_finite_attainment_undecidable_v2.pdf` and `shannon_capacity_finite_attainment_undecidable_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
