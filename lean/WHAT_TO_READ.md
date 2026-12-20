# What to Read

This guide explains the structure of the `CriticalBesovNS` Lean 4 formalization, what is proved unconditionally, what external hypotheses appear explicitly as function parameters, where Lean takes a different technical route from the printed proof, and how the release was checked.

## 1. Repository Layout

- `CriticalBesovNS/Defs/SequenceNorms.lean`: symmetric sequence norms `SymmetricSeqNorm`, square-sum control `ControlsL2` (Eq. (2)), finite-support `ℓ^q` values `ellQVal`, and truncation-supremum sequence norms `seqNormX` / `ellQSeqNorm`.
- `CriticalBesovNS/Defs/FourierTorus.lean`: Littlewood–Paley partitions `DyadicPartition`, real solenoidal mean-zero Fourier fields on `𝕋³` (`RawSolenoidalField`), the Wiener algebra `WienerField` (`A(𝕋³)`), smooth fields `SmoothField` (`𝒱`), `H¹` / `Ḣ^{1/2}` / `‖∇·‖₂` norms, critical Besov distances `besovXDist` / `besovQDist`, full finite-`q` Besov membership `InBesovQ`, smooth closure `InSmoothClosureInfty`, and smooth Fréchet continuity `IsSmoothContinuous`.
- `CriticalBesovNS/Defs/NavierStokesFlow.lean`: Leray projection `lerayProj`, heat semigroup `heatHat`, bilinear nonlinearity `divTensorHat`, Duhamel operator `duhamelHat`, mild and smooth solutions (`IsMildSolOn`, `IsSmoothSolOn`), maximal smooth lifespan `lifespan`, pulse wave data/output (`pulseDataHat`, `pulseOutputHat`, `pulseTime`, `IsPulseTriple`), and Galilean shift `galileanShiftHat`.
- `CriticalBesovNS/Defs/ExternalInputs.lean`: explicit named hypothesis structures (zero custom axioms) for all cited external results.
- `CriticalBesovNS/Paper/Statements.lean`: all 14 mapped paper declarations (13 mathematical theorems/lemmas plus dyadic-partition non-vacuity).
- `CriticalBesovNS/Proofs/`: nine proof modules (`WienerCore`, `LocalFlow`, `SmoothFlow`, `SequenceNorms`, `Landing`, `PulseAlgebra`, `PulseLemma`, `Steering`, `PrescribedBlowup`).
- `RegistryChallenge.lean`, `RegistrySolution.lean`, `comparator.json`, `formalization.yaml`: standalone Mathlib-only registry comparison for **Theorem 1.2 alone** (`CriticalBesovNS.Registry.thm_1_2_uniform_steering`, unconditional, zero `ExternalInputs`, retaining both alternatives and both smooth Fréchet continuity statements, with a single intentional placeholder in `RegistryChallenge.lean` discharged by `RegistrySolution.lean` via a private import of `CriticalBesovNS`). This standalone entry covers only Theorem 1.2 and excludes prescribed-lifespan, blow-up, Section 4 profile hypotheses, global density corollaries, and separate symmetric-norm or nonzero-mean extensions.

## 2. Mapped Declarations and Proof Status

All 14 declarations in `CriticalBesovNS/Paper/Statements.lean` depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero custom axioms.

### Proved unconditionally (pure Mathlib)
- `CriticalBesovNS.lem_2_1_pulse` (Lemma 2.1): single high-frequency pair pulse lemma in `A(𝕋³)` with absolute amplitude threshold `η > 0`, uniform over totally bounded (in particular, compact) background families.
- `CriticalBesovNS.thm_3_1_smooth_mild_equivalence` (Section 3.1): local smooth existence `0 < T_*(u₀)`, unique smooth lift and strict extension past `[0, T]` of every Wiener mild solution from smooth data, summable `H¹` regularity, and uniqueness of smooth solutions.
- `CriticalBesovNS.thm_1_2_uniform_steering` (Theorem 1.2): uniform continuous `H¹` steering over compact families in `Ḃ^{-1}_{∞,q}` (`2 < q ≤ ∞`), in both variants (common finite-support perturbation disjoint from `F`, and trigonometric polynomial initial data).
- `CriticalBesovNS.thm_1_2_uniform_steering_symm_and_mean` (Sections 1.1 & 3.3): symmetric sequence norm extension (`¬ ControlsL2 X`) and nonzero-mean Galilean reduction (`m ∈ ℝ³`) of Theorem 1.2.
- `CriticalBesovNS.thm_1_1c_ellq_criterion` (Section 1.1): for every `1 ≤ q ≤ ∞`, `ellQVal q` defines a `SymmetricSeqNorm` satisfying `ControlsL2` iff `q ≤ 2`.
- `CriticalBesovNS.nonvacuity_dyadic_partition`: constructive witness inhabiting `DyadicPartition`.

### Proved given `KochTataruJaswalInput`
*(Note: the paper's Theorem 1.1 is unlettered; `thm_1_1a_*`, `thm_1_1b_*`, and `thm_1_1c_*` are library labels for its three conclusions — global smooth density, conditional prescribed-lifespan blow-up, and the `q ≤ 2` regular threshold.)*
- `CriticalBesovNS.thm_1_1a_global_density`, `CriticalBesovNS.thm_1_1a_global_density_symm`, `CriticalBesovNS.thm_1_1a_density_extensions` (global smooth density conclusion of Theorem 1.1, Section 1.1, and full-space / smooth-closure density extensions; the finite-`q` (`2 < q < ∞`) density extension additionally takes `HasUniformMultiplierBound P`).
- `CriticalBesovNS.thm_1_1c_regular_threshold` (`q ≤ 2` regular-threshold conclusion of Theorem 1.1 and Section 1.1 regular-side global smoothness and pre-lifespan stability).

### Proved explicitly conditional on the Section 4 Alpöge–Buckmaster profile hypothesis
- `CriticalBesovNS.lem_4_1_continuous_correction` (Lemma 4.1): given `AlpoegeBuckmasterProfileHypothesis` and `AlpoegeBuckmasterAnalyticInput prof`.
- `CriticalBesovNS.thm_1_1b_prescribed_lifespan`, `CriticalBesovNS.thm_1_1b_prescribed_lifespan_symm`, `CriticalBesovNS.thm_1_1b_density_extensions` (conditional prescribed-lifespan conclusion of Theorem 1.1, Section 4.2, and density extensions): given `AlpoegeBuckmasterProfileHypothesis`, `AlpoegeBuckmasterAnalyticInput prof`, `BrouwerFixedPointInput`, and `SmoothCompactFourierInput` (with the finite-`q` (`2 < q < ∞`) density extension additionally taking `HasUniformMultiplierBound P`).

**Explicit scope qualification:** Every finite-time blow-up and prescribed-lifespan result is strictly conditional on `AlpoegeBuckmasterProfileHypothesis`. No unconditional blow-up and no verification of any numerical or interval-arithmetic profile certificate is claimed.

## 3. Explicit External Hypotheses and Sources

Every cited external input is packaged as a named structure in `CriticalBesovNS/Defs/ExternalInputs.lean`:

1. **`KochTataruJaswalInput P`:**
   - Small-`Ḣ^{1/2}` global regularity (`small_h1half_global`) and `BMO⁻¹` heat-cube Carleson global regularity (`small_bmo_global`) and pre-lifespan stability (`small_bmo_stability`), formulated over `ℓ^∞` cubes `Metric.ball x R` on `Fin 3 → ℝ` (volume `8 R³`, equivalent up to a fixed universal constant to Euclidean balls): H. Koch and D. Tataru, *Well-posedness for the Navier–Stokes equations*, Adv. Math. 157 (2001), Theorem 2, p. 3; periodic form on `𝕋³` in M. Jaswal, *A remark on the density of blow-up data for the Navier–Stokes equations*, preprint (21 Nov 2026), Proposition 1.3, p. 3.
   - Smooth annular heat-kernel decay (`dyadic_heat_decay`): R. Danchin, *Fourier Analysis Methods for PDE's* (2005), Lemma 2.2.2, pp. 41–42 (and Bahouri–Chemin–Danchin, Lemma 2.4). The uniform multiplier bound `HasUniformMultiplierBound P` used in the finite-`q` density extension corresponds to Danchin (2005), §1.2.3, pp. 10–11.
   - The spatial-average-to-supremum bound, `Ḣ^{1/2} ≤ H¹` comparison, infinite dyadic Schur convolution bound (`schur_dyadic_sum`), and `ℓ^q` criterion are all proved internally in Lean (`Proofs/SequenceNorms.lean`, `Proofs/Steering.lean`).
2. **`BrouwerFixedPointInput`:**
   - Classical Brouwer fixed-point theorem on a closed ball in a finite-dimensional real normed space: L. E. J. Brouwer, *Über Abbildung von Mannigfaltigkeiten*, Math. Ann. 71 (1911). Checked absent from pinned Mathlib `v4.35.0`.
3. **`SmoothCompactFourierInput`:**
   - Generic textbook periodic Fourier continuity in the smooth Fréchet topology for jointly `C^∞` compactly supported families on `[-1/2, 1/2]³` (via integration by parts for `k^α f̂(p, k)`): M. Salo, *Fourier analysis and distribution theory* (2013), Theorem 2.3.6 and Lemma 2.3.7, pp. 23–24. Independent of Navier–Stokes and of any blow-up profile; instantiated internally in `Proofs/Landing.lean` on the explicit AB (5.1) base curl formula and on `L a(L x)` for `a ∈ E`.
4. **`AlpoegeBuckmasterProfileHypothesis` and `AlpoegeBuckmasterAnalyticInput prof`:**
   - Section 4 backward discretely self-similar profile `(W, P)` (Eqs. (1.2)–(1.3)) and Sections 2–6 analytic torus construction (Proposition 4.3, Eqs. (3.15)–(3.21), Eqs. (4.16)–(4.17), Lemma 4.7, Section 5.1, Eq. (6.1), Section 6.2, Lemmas 6.2–6.3, Section 6.4, Lemma 2.3) of L. Alpöge and T. Buckmaster, *Finite-time blow-up for the Navier–Stokes equations*, preprint (20 Nov 2026). All Lipschitz landing bounds, actual mild equations, and two-sided `(1 - t)^{-1/4}` blow-up estimates in Lemma 4.1 are proved internally in `Proofs/Landing.lean`.

## 4. Proof Methods

- **Sup-norm cube factor `8 R³` in `bmoBallAvg`:** `bmoBallAvg` and `bmoBallAvgDiff` integrate over `Metric.ball x R` in the product metric (`sup` norm) on `Fin 3 → ℝ`, whose Lebesgue volume is `(2 R)³ = 8 R³` (`Real.volume_pi_ball`). This differs from the Euclidean ball `(4π/3) R³` only by a fixed universal constant, so the resulting `BMO⁻¹` Carleson seminorms are equivalent and `Proofs/SequenceNorms.lean` proves `bmoBallAvg v x R ≤ 8 * ∫_0^∞ (heatSupNorm t v)² dt` directly.
- **Polynomial and Gevrey weight reductions in `SmoothFlow.lean`:** Instead of constructing separate Banach spaces for each polynomial weight `(1 + |k|)^m` or Gevrey weight `e^{2π√t |k|}`, `Proofs/SmoothFlow.lean` maps both weighted mild equations into the existing Banach path space `PathSpace T = C([0, T], WienerField)` via `polyScale`/`polyUnscale` and `gevreyUnscale`.
- **Single-pulse exact calculation in `PulseAlgebra.lean` and `PulseLemma.lean`:** Eq. (6) (`pulse_duhamel_exact`) and the mixed-kernel integral bound `J(z) ≤ 3 √2 z^{-1/2}` (`mixed_integral_J_bound`) are proved directly in Fourier coordinates, yielding the uniform contraction and error bounds of Lemma 2.1 on `PathSpace (pulseTime n N)`.
- **Uniform steering and Galilean drift in `Steering.lean`:** The nonzero-mean Galilean shift `galileanShiftHat m s` is a pointwise Fourier isometry in `H¹`, so shrinking the time budget `τ` makes the Galilean drift on the compact target family `V(Λ)` smaller than `δ / 2` in `H¹` via `‖polyScale 2 (V λ)‖`, reducing nonzero-mean steering directly to zero-mean steering with tolerance `δ / 2`.

## 5. Verification Runs

All checks below ran on Lean `v4.35.0` (Mathlib `v4.35.0`) against the 14 mapped declarations in `CriticalBesovNS/Paper/Statements.lean` and the frozen challenge file `comparator/Challenge.lean`:

- **Cold build and audit (`./scripts/check.sh`):** Full build from an empty `.lake/build` (`2889` Lake jobs), SHA-256 verification of `FROZEN_STATEMENTS_SHA256SUMS`, source hygiene scan, and `AUDIT.md` comparison passed (`14` distinct mapped declarations, `0` unmapped).
- **Direct axiom probe (`lake env lean PrintAxioms.lean`):** All `14` mapped declarations depend only on `[propext, Classical.choice, Quot.sound]`, with zero `sorry` and zero custom axioms.
- **Native module replay:** Both native `leanchecker` and native `leanchecker-paranoid` replayed the full `CriticalBesovNS` library (`14` nonempty modules plus the empty root module; `1,386` safe entries, `1,378` distinct names, `0` skipped `unsafe`/`partial` entries).
- **Full-library export checks:** All seven checker runs passed on the all-module declaration export (`47,401` records): Lean default kernel (`leanchecker --from-export`), Lean paranoid kernel (`leanchecker-paranoid --from-export`), `lean4lean`, `con-leche`, `con-ron`, bundled `nanoda`, and standalone `nanoda 0.4.32` (bundled and standalone `nanoda` are two runs of one implementation).
- **Lake Comparator checks against `comparator/Challenge.lean` (`comparator/comparator.json`):**
  1. Standard mode (`lake comparator`): bundled `nanoda` and Lean default kernel both accepted — `Your solution is okay!`.
  2. Paranoid mode (`lake comparator --paranoid`): bundled `nanoda`, Lean paranoid kernel (`leanchecker-paranoid --silent --from-export`), `lean4lean`, `con-leche`, `con-ron`, and Lean default kernel all accepted — `Your solution is okay!`.
  3. Standalone `nanoda 0.4.32` external kernel (`lake comparator --config <nanoda-config>.json` with `"enable_nanoda": false` and `external_kernels.nanoda` pointing to standalone `nanoda 0.4.32`): standalone `nanoda 0.4.32` and Lean default kernel both accepted — `Your solution is okay!`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
