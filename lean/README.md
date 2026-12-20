# Lean 4 Formalization: Critical Besov Steering and Prescribed Blow-Up for 3D Periodic Navier–Stokes

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_critical-besov-steering-3d-navier-stokes).

This directory contains the Lean 4 formalization for *Tiny Critical Besov Changes Steer 3D Navier–Stokes Flows Anywhere and Trigger Prescribed Self-Similar Blow-Up* (v2, Zenodo `25460043`, concept DOI `10.5281/zenodo.25456571`).

- **Standalone registry comparison (`comparator.json`, `formalization.yaml`, `RegistryChallenge.lean`, `RegistrySolution.lean`):** Compares **Theorem 1.2 alone** (`CriticalBesovNS.Registry.thm_1_2_uniform_steering`) unconditionally from Mathlib `v4.35.0`, retaining both alternatives (a common finite perturbation-support bound disjoint from `F`, where individual supports may differ; and trigonometric polynomial initial data), both smooth Fréchet continuity statements, and a single common positive time `0 < s < τ` per alternative (each alternative may use its own time and data). `RegistryChallenge.lean` imports Mathlib only, uses no `ExternalInputs` module, and contains a single intentional placeholder checked by Comparator against `RegistrySolution.lean` (which privately imports `CriticalBesovNS` and contains zero placeholders). This standalone steering comparison does not cover the full paper and excludes prescribed-lifespan results, finite-time blow-up, Section 4 profile hypotheses or numerical certificates, global density corollaries, and separate symmetric-norm or nonzero-mean extensions.
- **Full 14-target proof library (`CriticalBesovNS/`, `CLAIM_MAP.tsv`, `../comparator/`):** Proves Lemma 2.1, Section 3.1 (smooth–mild equivalence), Theorem 1.2 (and its symmetric-norm and nonzero-mean Galilean extensions), the Section 1.1 `ℓ^q` square-sum criterion (`q ≤ 2`), and dyadic-partition non-vacuity unconditionally from Mathlib. For the three conclusions of the paper's unlettered Theorem 1.1 (tracked in the library under declaration prefixes `thm_1_1a_*`, `thm_1_1b_*`, and `thm_1_1c_*`): global smooth density (`thm_1_1a_*`), regular-side threshold (`thm_1_1c_*`), and global smooth density extensions are proved given explicit `KochTataruJaswalInput` (plus `HasUniformMultiplierBound P` for finite-`q` density); Lemma 4.1, prescribed-lifespan blow-up (`thm_1_1b_*`), and prescribed-lifespan density extensions are proved explicitly conditional on `AlpoegeBuckmasterProfileHypothesis` and `AlpoegeBuckmasterAnalyticInput` (plus `BrouwerFixedPointInput`, `SmoothCompactFourierInput`, and `HasUniformMultiplierBound P` for finite-`q` density), with no unconditional blow-up and no verification of any numerical profile certificate claimed.

For a full guide to definitions, proofs, explicit external hypotheses, and verification checks, see [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

Install [elan](https://github.com/leanprover/elan) (which reads `lean/lean-toolchain`) and run from `lean/`:

1. **Standalone Theorem 1.2 registry comparison (Mathlib-only Challenge, `comparator.json`):**

```bash
lake build RegistryChallenge RegistrySolution
lake comparator --config=comparator.json
```

2. **Full 14-target library build, hygiene scan, and axiom audit:**

```bash
./scripts/check.sh
```

A successful run ends with:

```text
PASS Build, source scan and mapped declaration audit.
```

To print the exact statement types and axioms (`propext`, `Classical.choice`, `Quot.sound`) of all 14 library declarations directly:

```bash
lake env lean PrintAxioms.lean
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
