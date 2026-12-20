# Audit Notes

## 1. Manuscript and Challenge Alignment

- **Paper:** *Tiny Critical Besov Changes Steer 3D Navier–Stokes Flows Anywhere and Trigger Prescribed Self-Similar Blow-Up* (source TeX `sha256:10f688358e419629021e24221183938b32c2dc0e30baec3dd18975229e6ca827`, PDF `sha256:afb9a571d9982834525fc968a08502a4baa0f41d254ce41723728e768dbe5c7c`).
- **Declaration alignment:** All 14 mapped declarations in `CriticalBesovNS/Paper/Statements.lean` match `comparator/Challenge.lean` (zero removed, zero added, zero changed types) and are tracked in `CLAIM_MAP.tsv` and `FROZEN_STATEMENTS_SHA256SUMS`.

## 2. Explicit Scope and External-Input Accounting

- **Zero custom axioms:** `PrintAxioms.lean` and `scripts/audit.py` verify that every mapped declaration depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Unconditional results:** `lem_2_1_pulse`, `thm_3_1_smooth_mild_equivalence`, `thm_1_2_uniform_steering`, `thm_1_2_uniform_steering_symm_and_mean`, `thm_1_1c_ellq_criterion`, and `nonvacuity_dyadic_partition` depend on no external mathematical hypotheses.
- **Explicit Section 4 profile condition:** `lem_4_1_continuous_correction` takes `prof : AlpoegeBuckmasterProfileHypothesis` and `hAB : AlpoegeBuckmasterAnalyticInput prof` explicitly; the three prescribed-lifespan theorems (`thm_1_1b_prescribed_lifespan`, `thm_1_1b_prescribed_lifespan_symm`, `thm_1_1b_density_extensions`) additionally take `BrouwerFixedPointInput` and `SmoothCompactFourierInput`. No unconditional blow-up and no verification of any numerical profile certificate are claimed.
- **Separate uniform multiplier bound for finite-`q` density extensions:** Both finite-`q` (`2 < q < ∞`) density extensions in `thm_1_1a_density_extensions` and `thm_1_1b_density_extensions` take `HasUniformMultiplierBound P` as a separate explicit hypothesis (outside `KochTataruJaswalInput`), corresponding to Danchin (2005), §1.2.3, pp. 10–11.
- **External references:**
  - `KochTataruJaswalInput`: Koch–Tataru (2001), Theorem 2, p. 3; Jaswal (2026), Proposition 1.3, p. 3; Danchin (2005), Lemma 2.2.2, pp. 41–42 (annular heat decay).
  - `HasUniformMultiplierBound P`: Danchin (2005), §1.2.3, pp. 10–11 (uniform `L^∞` multiplier bound for dyadic blocks).
  - `BrouwerFixedPointInput`: Brouwer (1911), Math. Ann. 71 (checked absent from pinned Mathlib `v4.35.0`).
  - `SmoothCompactFourierInput`: Salo (2013), Theorem 2.3.6 & Lemma 2.3.7, pp. 23–24.
  - `AlpoegeBuckmasterProfileHypothesis` & `AlpoegeBuckmasterAnalyticInput`: Alpöge–Buckmaster (2026), Eqs. (1.2)–(1.3) and Sections 2–6.

## 3. Technical Notes

- **Cube volume factor `8 R³` in `bmoBallAvg`:** On `Fin 3 → ℝ`, `Metric.ball x R` is the `ℓ^∞` cube of side `2 R` and volume `8 R³` (`Real.volume_pi_ball`), equivalent up to a universal constant to Euclidean balls `(4π/3) R³`. The internal proof `bmoBallAvg_le_eight_mul_integral` uses this exact factor `8`.
- **Comparator staging:** See `comparator/README.md` for single-project staging of `Challenge.lean`, `comparator.json`, and `comparator/lakefile.toml` alongside `CriticalBesovNS.lean` and `lean/lake-manifest.json`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
