# Tiny Critical Besov Changes Steer 3D Navier–Stokes Flows Anywhere and Trigger Prescribed Self-Similar Blow-Up

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v2` (December 20, 2026 UTC — added Lean 4 formalization, mathematics unchanged; first version December 20, 2026)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25460043](https://doi.org/10.5281/zenodo.25460043) · [Latest version (Zenodo): 10.5281/zenodo.25456571](https://doi.org/10.5281/zenodo.25456571)  
**GitHub release tag:** [`v2`](https://github.com/david44hello/paper_critical-besov-steering-3d-navier-stokes/tree/v2) · **Cryptographic timestamp proofs:** [`timestamps/` on `main`](https://github.com/david44hello/paper_critical-besov-steering-3d-navier-stokes/tree/main/timestamps)

[Read the `v2` paper](paper/critical_besov_steering_3d_navier_stokes_v2.pdf) · [`v2` LaTeX source](paper/critical_besov_steering_3d_navier_stokes_v2.tex)

## Summary

For the unforced three-dimensional periodic Navier–Stokes equations, arbitrarily small smooth perturbations of the initial velocity in the critical Besov space `Ḃ⁻¹_{∞,q}` (`2 < q ≤ ∞`) can steer a smooth flow arbitrarily close in `H¹` to any smooth divergence-free target of the same mean in arbitrarily short time, uniformly and continuously over compact families while preserving any finite set of initial Fourier coefficients. In particular, smooth initial data yielding global smooth solutions are unconditionally dense in these norms. Assuming the stated nonzero backward discretely self-similar profile of Alpöge and Buckmaster, smooth initial data with any prescribed sufficiently short smooth lifespan are also dense. The threshold `q = 2` is sharp by small-data regularity (more generally, the dividing condition for symmetric dyadic sequence norms is control of the square sum). These results are verified in Lean.

## Lean 4 Verification Scope

These results are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) given the stated hypotheses described below, checked with `lake comparator` using `nanoda 0.4.32` (`14` declarations across `lean/`, zero custom axioms — only `propext`, `Classical.choice`, `Quot.sound`):
- Theorem `1.2`, Lemma `2.1`, and the `ℓ^q` criterion use only Mathlib.
- The global and regularity results in Theorem `1.1` use the Koch–Tataru and Jaswal estimates and dyadic heat bounds as explicit hypotheses.
- Lemma `4.1` and the prescribed-lifespan result in Theorem `1.1` assume the nonzero backward discretely self-similar profile in Section `4` and the analytic results of Alpöge and Buckmaster; prescribing the lifespan also uses Brouwer's fixed-point theorem and Fourier continuity for smooth families.
- Both finite-`q` density extensions use a uniform multiplier bound.
- The numerical profile certificate was not checked.

See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem cross-references.

## Contents

- `paper/critical_besov_steering_3d_navier_stokes_v2.pdf` — Preprint PDF (`v2`, 9 pages; MD5 `807f011c147ce3f5a9849b3bac552e96`)
- `paper/critical_besov_steering_3d_navier_stokes_v2.tex` — Complete standalone LaTeX source (`v2`; MD5 `5a5b7bc6805fd637bfd75e17f271b144`)
- `lean/` — Lean 4 (`v4.35.0`) formalization with explicit mathematical hypotheses where indicated (`14` declarations, `0` custom axioms)
- `comparator/` — Sandboxed `lake comparator` challenge (`Challenge.lean`), configuration (`comparator.json`), and guide (`nanoda 0.4.32`)
- `CITATION.cff` — Citation metadata
- `SHA256SUMS` — SHA-256 checksums for the `v2` release files (excluding `timestamps/`)

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–present. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–present. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release (archived on `main` under [`timestamps/`](https://github.com/david44hello/paper_critical-besov-steering-3d-navier-stokes/tree/main/timestamps)):

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_critical-besov-steering-3d-navier-stokes/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_critical-besov-steering-3d-navier-stokes/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 16:07:19 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980952** (`2026-12-20 16:21:22 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
