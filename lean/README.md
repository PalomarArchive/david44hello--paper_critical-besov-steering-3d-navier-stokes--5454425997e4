# Lean 4 Formalization: Critical Besov Steering and Prescribed Blow-Up for 3D Periodic Navier–Stokes

The paper's link is on the [front page of this repository](../README.md).

This directory formalizes the main theorems and lemmas of *Tiny Critical Besov Changes Steer 3D Navier–Stokes Flows Anywhere and Trigger Prescribed Self-Similar Blow-Up*.
Lemma 2.1, Section 3.1 (smooth–mild equivalence), Theorem 1.2 (including symmetric sequence norms and nonzero-mean Galilean steering), the Section 1.1 `ℓ^q` square-sum criterion (`q ≤ 2`), and dyadic-partition non-vacuity are proved unconditionally from Mathlib.
Theorem 1.1(a), Theorem 1.1(c), and the global smooth density extensions are proved given explicit Koch–Tataru / Jaswal small-data and annular heat-decay hypotheses (`KochTataruJaswalInput`), with the finite-`q` (`2 < q < ∞`) density extension additionally assuming a uniform dyadic multiplier bound (`HasUniformMultiplierBound P`).
Lemma 4.1 is proved explicitly conditional on the Section 4 Alpöge–Buckmaster backward discretely self-similar profile hypothesis (`AlpoegeBuckmasterProfileHypothesis`) and the Alpöge–Buckmaster Sections 2–6 analytic torus package (`AlpoegeBuckmasterAnalyticInput`).
Theorem 1.1(b) and the prescribed-lifespan density extensions are proved explicitly conditional on `AlpoegeBuckmasterProfileHypothesis` and `AlpoegeBuckmasterAnalyticInput`, together with Brouwer's fixed-point theorem (`BrouwerFixedPointInput`) and periodic Fourier continuity for jointly smooth compactly supported families (`SmoothCompactFourierInput`) — and `HasUniformMultiplierBound P` for the finite-`q` (`2 < q < ∞`) density extension; no unconditional blow-up and no verification of any numerical profile certificate are claimed.

For a full guide to definitions, proofs, explicit external hypotheses, and verification checks, see [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean 4 via `elan` (which reads `lean/lean-toolchain`).
2. From `lean/`, run:

```bash
./scripts/check.sh
```

A successful run ends with:

```text
PASS Build, source scan and mapped declaration audit.
```

To print the exact statement types and axioms (`propext`, `Classical.choice`, `Quot.sound`) of all 14 mapped declarations directly:

```bash
lake env lean PrintAxioms.lean
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
