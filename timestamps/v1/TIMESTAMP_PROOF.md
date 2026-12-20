# Cryptographic Timestamp Proof — paper_critical-besov-steering-3d-navier-stokes (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_critical-besov-steering-3d-navier-stokes (v1)`
- **Proof Package Generated:** `2026-12-20 16:07:25 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `894e127683e0583583397be1961c6beadc8f596620212039273fde7085ca743c`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 16:07:19 UTC** (signed by DigiCert, serial `0x93660A661A5A145250AD571D4C736C77`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 16:07 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `critical_besov_steering_3d_navier_stokes_v1.pdf` | 486,330 | `afb9a571d9982834525fc968a08502a4baa0f41d254ce41723728e768dbe5c7c` |
| `critical_besov_steering_3d_navier_stokes_v1.tex` | 31,777 | `10f688358e419629021e24221183938b32c2dc0e30baec3dd18975229e6ca827` |
| `critical_besov_steering_3d_navier_stokes_v1_source.zip` | 12,642 | `30ecdd0323e188d9f1ad18d8c98dab2fe6140ce17514c8c53dfc539d05e697e4` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `894e127683e0583583397be1961c6beadc8f596620212039273fde7085ca743c`) at **`2026-12-20 16:07:19 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `critical_besov_steering_3d_navier_stokes_v1.pdf.tsr` certifies `critical_besov_steering_3d_navier_stokes_v1.pdf` (SHA-256 `afb9a571d9982834525fc968a08502a4baa0f41d254ce41723728e768dbe5c7c`) at **`2026-12-20 16:07:19 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `894e127683e0583583397be1961c6beadc8f596620212039273fde7085ca743c`) — **Pending Bitcoin confirmation — submitted 2026-12-20 16:07 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `critical_besov_steering_3d_navier_stokes_v1.pdf.ots` certifies `critical_besov_steering_3d_navier_stokes_v1.pdf` (SHA-256 `afb9a571d9982834525fc968a08502a4baa0f41d254ce41723728e768dbe5c7c`) — **Pending Bitcoin confirmation — submitted 2026-12-20 16:07 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25456572
- **GitHub:** https://github.com/david44hello/paper_critical-besov-steering-3d-navier-stokes/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25456572`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_critical-besov-steering-3d-navier-stokes/tree/v1`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_critical-besov-steering-3d-navier-stokes`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `critical_besov_steering_3d_navier_stokes_v1.pdf` and `critical_besov_steering_3d_navier_stokes_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
