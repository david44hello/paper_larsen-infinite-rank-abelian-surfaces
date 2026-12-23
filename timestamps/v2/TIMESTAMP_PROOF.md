# Cryptographic Timestamp Proof — paper_larsen-infinite-rank-abelian-surfaces (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_larsen-infinite-rank-abelian-surfaces (v2)`
- **Proof Package Generated:** `2026-12-23 11:00:20 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `a2de4563a58b328e9e43a271850a28b41616bc13cd670801122495f6b7697983`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 11:00:19 UTC** (signed by DigiCert, serial `0x9445DBD30AC32827B96A19EBEB4F9F81`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 11:00 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `larsen_infinite_rank_abelian_surfaces_v2_frozen.pdf` | 490,308 | `44f89cfae54faab23a313e7a5aaf7be2fc109b99e52b355217f3af54bd16c061` |
| `larsen_infinite_rank_abelian_surfaces_v2.tex` | 62,377 | `17b30d0a9ce39e84a1082e966a9fe5f49b842d701ccf2f818a3aa67906a80173` |
| `larsen_infinite_rank_abelian_surfaces_v2_source.zip` | 22,011 | `b47181f0e596b3cd6a1ed01d4f710632572a100f890090a7bcc434b5d6fcdfce` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `a2de4563a58b328e9e43a271850a28b41616bc13cd670801122495f6b7697983`) at **`2026-12-23 11:00:19 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `larsen_infinite_rank_abelian_surfaces_v2_frozen.pdf.tsr` certifies `larsen_infinite_rank_abelian_surfaces_v2_frozen.pdf` (SHA-256 `44f89cfae54faab23a313e7a5aaf7be2fc109b99e52b355217f3af54bd16c061`) at **`2026-12-23 11:00:19 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `a2de4563a58b328e9e43a271850a28b41616bc13cd670801122495f6b7697983`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `larsen_infinite_rank_abelian_surfaces_v2_frozen.pdf.ots` certifies `larsen_infinite_rank_abelian_surfaces_v2_frozen.pdf` (SHA-256 `44f89cfae54faab23a313e7a5aaf7be2fc109b99e52b355217f3af54bd16c061`) — **Pending Bitcoin confirmation — submitted 2026-12-23 11:00 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25561999
- **GitHub:** https://github.com/david44hello/paper_larsen-infinite-rank-abelian-surfaces/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25561999`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_larsen-infinite-rank-abelian-surfaces/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_larsen-infinite-rank-abelian-surfaces`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `larsen_infinite_rank_abelian_surfaces_v2_frozen.pdf` and `larsen_infinite_rank_abelian_surfaces_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
