# Critical Besov Steering and Prescribed Blow-Up for 3D Periodic Navier–Stokes

What is in this repository:

- [lean/](lean/README.md): Lean 4 formal statements, proofs, and comparison files, including:
  - the standalone Mathlib-only registry comparison for **Theorem 1.2 alone** (unconditional uniform continuous `H¹` steering over compact metric target families in `Ḃ^{-1}_{∞,q}(𝕋³)`, `2 < q ≤ ∞`, retaining both alternatives and both smooth Fréchet continuity statements: `lean/RegistryChallenge.lean`, `lean/RegistrySolution.lean`, `lean/comparator.json`, `lean/formalization.yaml`); this steering-only comparison excludes prescribed-lifespan, finite-time blow-up, Section 4 profile hypotheses, external analytic packages, and separate symmetric-norm or nonzero-mean extensions, and does not cover the full paper; and
  - the full 14-target proof library (`lean/CriticalBesovNS/`, `lean/CLAIM_MAP.tsv`, `lean/scripts/check.sh`, and `comparator/`).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
