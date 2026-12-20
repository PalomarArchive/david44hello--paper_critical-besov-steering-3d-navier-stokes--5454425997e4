-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalBesovNS.Defs.NavierStokesFlow
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

namespace CriticalBesovNS

open scoped BigOperators ContDiff
open MeasureTheory

/-! ## Explicit External Hypotheses (Koch--Tataru / Jaswal, Brouwer, Smooth Fourier, Alpöge--Buckmaster) -/

/-- Weighted curve space `Y_L = { z ∈ C([0, 1); X) : sup_{0 ≤ t < 1} (1 - t)^{1/4 - κ} ‖z(t)‖ < ∞ }`
from Alpöge--Buckmaster (Section 4.1) and Section 4.1 of the paper.
Distinct from general continuous paths `C([0, 1); X)` so `U^a, U` (which blow up like `(1-t)^{-1/4}`)
live in continuous paths while `z, F^a, ℋ_L χ` live in `Y_L`. -/
structure WeightedCurve (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (κ : ℝ) where
  /-- Underlying curve `z : ℝ → X` (evaluated on `[0, 1)`). -/
  val : ℝ → X
  /-- Continuity on `[0, 1)`. -/
  cont : ContinuousOn val (Set.Ico (0 : ℝ) 1)
  /-- Uniform boundedness of `(1 - t)^{1/4 - κ} ‖z(t)‖` on `[0, 1)`. -/
  bdd : BddAbove (Set.range (fun t : Set.Ico (0 : ℝ) 1 =>
    (1 - (t : ℝ)) ^ ((1 : ℝ) / 4 - κ) * ‖val t‖))

/-- Weighted supremum norm `‖z‖_{Y_L} = sup_{0 ≤ t < 1} (1 - t)^{1/4 - κ} ‖z(t)‖`. -/
noncomputable def yNorm {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : ℝ}
    (z : WeightedCurve X κ) : ℝ :=
  ⨆ t : Set.Ico (0 : ℝ) 1, (1 - (t : ℝ)) ^ ((1 : ℝ) / 4 - κ) * ‖z.val t‖

/-- Weighted distance `‖z₁ - z₂‖_{Y_L}` between two curves in `WeightedCurve X κ`. -/
noncomputable def yDist {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : ℝ}
    (z₁ z₂ : WeightedCurve X κ) : ℝ :=
  ⨆ t : Set.Ico (0 : ℝ) 1, (1 - (t : ℝ)) ^ ((1 : ℝ) / 4 - κ) * ‖z₁.val t - z₂.val t‖

/-- Literal Koch--Tataru `BMO⁻¹` heat-ball Carleson average (Koch--Tataru (2001), Section 1, p. 3;
periodic extension as in Jaswal (2026), Proposition 1.3, p. 3):
`R^{-3} ∫_0^{R²} ∫_{B(x, R)} |e^{tΔ} v(y)|² dy dt`. -/
noncomputable def bmoBallAvg (v : WienerField) (x : Fin 3 → ℝ) (R : ℝ) : ℝ :=
  R ^ (-3 : ℤ) *
    ∫ t in Set.Ioc (0 : ℝ) (R ^ 2),
      ∫ y in Metric.ball x R, ‖evalHeat t v y‖ ^ 2

/-- Literal Koch--Tataru `BMO⁻¹` heat-ball Carleson average for a difference `a - b`. -/
noncomputable def bmoBallAvgDiff (a b : WienerField) (x : Fin 3 → ℝ) (R : ℝ) : ℝ :=
  R ^ (-3 : ℤ) *
    ∫ t in Set.Ioc (0 : ℝ) (R ^ 2),
      ∫ y in Metric.ball x R, ‖evalHeatDiff t a b y‖ ^ 2

/-- External small-data global regularity and stability inputs stated at exact source level:
- H. Koch and D. Tataru, *Well-posedness for the Navier--Stokes equations*, Adv. Math. 157 (2001),
  Theorem 2, p. 3 (heat-ball Carleson characterization of `BMO⁻¹` and global well-posedness);
- M. Jaswal, *A remark on the density of blow-up data for the Navier--Stokes equations*,
  preprint (21 Nov 2026), Proposition 1.3, p. 3 (periodic form on `𝕋³` in `Ḣ^{1/2}` and `BMO⁻¹`);
- Standard textbook Fourier-analysis heat-kernel decay on a smooth dyadic annulus (§1.1,
  e.g. Bahouri--Chemin--Danchin, Lemma 2.4).
The spatial-average-to-supremum bound, `Ḣ^{1/2} ≤ H¹` bound, and dyadic Schur double-sum bound
are all proved internally in Lean. -/
structure KochTataruJaswalInput (P : DyadicPartition) where
  /-- Jaswal Prop. 1.3 at `b = 0`: sufficiently small homogeneous `Ḣ^{1/2}` norm gives `T_*(v) = ∞`. -/
  small_h1half_global : ∃ δ_glob : ℝ, 0 < δ_glob ∧
    ∀ v : SmoothField, h1HalfNorm v.toRawSolenoidalField < δ_glob → lifespan v = ⊤
  /-- Koch--Tataru Thm. 2 / Jaswal Prop. 1.3 in literal `BMO⁻¹`: uniform smallness of all
  Carleson heat-ball averages `R^{-3} ∫_0^{R²} ∫_{B(x,R)} |e^{tΔ} v(y)|² dy dt < δ²` gives
  global smoothness `T_*(v) = ∞`. -/
  small_bmo_global : ∃ δ_bmo : ℝ, 0 < δ_bmo ∧
    ∀ v : SmoothField,
      (∀ (x : Fin 3 → ℝ) (R : ℝ), 0 < R → bmoBallAvg v.toWienerField x R < δ_bmo ^ 2) →
      lifespan v = ⊤
  /-- Jaswal Prop. 1.3 (first statement) in literal `BMO⁻¹`: stability up to any `τ < T_*(b)`
  under uniformly small Carleson heat-ball averages of `a - b`. -/
  small_bmo_stability : ∀ (b : SmoothField) (τ : ℝ),
    0 ≤ τ → ENNReal.ofReal τ < lifespan b →
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : SmoothField,
      (∀ (x : Fin 3 → ℝ) (R : ℝ), 0 < R →
        bmoBallAvgDiff a.toWienerField b.toWienerField x R < δ ^ 2) →
      ENNReal.ofReal τ < lifespan a
  /-- Standard textbook smooth annular heat-kernel decay (Bahouri--Chemin--Danchin, Lemma 2.4;
  §1.1, four integrations by parts on the smooth annulus `1/2 ≤ |ξ| ≤ 2`):
  `‖e^{tΔ} Δ_j v‖_∞ ≤ C_h exp(-c_h 2^{2j} t) ‖Δ_j v‖_∞`. -/
  dyadic_heat_decay : ∃ C_h c_h : ℝ, 0 < C_h ∧ 0 < c_h ∧
    ∀ (j : ℤ) (v : RawSolenoidalField) (t : ℝ), 0 ≤ t →
      heatDyadicSupNorm P j t v ≤
        C_h * Real.exp (-c_h * (2 : ℝ) ^ (2 * j) * t) *
          sSup (Set.range (fun x : Fin 3 → ℝ => ‖evalDyadicBlock P j v x‖))

/-- Classical Brouwer fixed-point theorem on a closed ball in a finite-dimensional real normed
space (L. E. J. Brouwer, Math. Ann. 71 (1911); verified absent from pinned Mathlib v4.35.0). -/
structure BrouwerFixedPointInput where
  /-- Every continuous self-map of a closed ball `B̄(0, R)` in a finite-dimensional real normed
  space has a fixed point. -/
  fixed_point : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (R : ℝ), 0 ≤ R →
    ∀ f : E → E,
      ContinuousOn f (Metric.closedBall (0 : E) R) →
      Set.MapsTo f (Metric.closedBall (0 : E) R) (Metric.closedBall (0 : E) R) →
      ∃ a ∈ Metric.closedBall (0 : E) R, f a = a

/-- Generic textbook periodic Fourier continuity for smooth compactly supported families
(integration by parts in `x ∈ [-1/2, 1/2]³` for `k^α f̂(p, k)`):
any jointly `C^∞` family `F : ℝ → ℝ³ → ℝ³` vanishing for `‖x‖ > 1/4` whose periodic Fourier
realization `G : {L // L_min ≤ L} → 𝒱` agrees with `F` on the open unit cell `(-1/2, 1/2)³`
is continuous in the smooth Fréchet topology `IsSmoothContinuous`.
Independent of Navier--Stokes and of the Alpöge--Buckmaster profile; instantiated in Lean on
the explicit AB (5.1) base curl formula and on `L a(L x)` for `a ∈ E`. -/
structure SmoothCompactFourierInput where
  /-- Jointly `C^∞` compactly supported family on `[L_min, ∞) × ℝ³` gives a smooth-continuous
  periodic Fourier family in `𝒱`. -/
  cont_of_smooth_compact :
    ∀ (L_min : ℝ) (F : ℝ → Vec3R → Vec3R) (G : {L : ℝ // L_min ≤ L} → SmoothField),
      ContDiff ℝ ∞ (fun p : ℝ × Vec3R => F p.1 p.2) →
      (∀ (L : ℝ), L_min ≤ L → ∀ x : Vec3R, (1 / 4 : ℝ) < ‖x‖ → F L x = 0) →
      (∀ (L : {L : ℝ // L_min ≤ L}) (x : Fin 3 → ℝ),
        (∀ i : Fin 3, |x i| < (1 / 2 : ℝ)) →
        evalTorus (G L).toRawSolenoidalField x = realToVec3C (F L.1 (WithLp.toLp 2 x))) →
      IsSmoothContinuous G

/-- Standard Euclidean divergence `∑_i ∂_i F_i(y)` of a vector field `F : ℝ³ → ℝ³`. -/
noncomputable def euclidDiv (F : Vec3R → Vec3R) (y : Vec3R) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun z : Vec3R => F z i) y (EuclideanSpace.single i (1 : ℝ))

/-- Standard Euclidean Laplacian `∑_i ∂_i² F_j(y)` of a vector field `F : ℝ³ → ℝ³`. -/
noncomputable def euclidLaplacian (F : Vec3R → Vec3R) (y : Vec3R) : Vec3R :=
  WithLp.toLp 2 (fun j : Fin 3 =>
    ∑ i : Fin 3,
      fderiv ℝ (fun z : Vec3R => fderiv ℝ (fun w : Vec3R => F w j) z
        (EuclideanSpace.single i (1 : ℝ))) y (EuclideanSpace.single i (1 : ℝ)))

/-- Standard Euclidean gradient `∇p(y)` of a scalar field `p : ℝ³ → ℝ`. -/
noncomputable def euclidGrad (p : Vec3R → ℝ) (y : Vec3R) : Vec3R :=
  WithLp.toLp 2 (fun i : Fin 3 => fderiv ℝ p y (EuclideanSpace.single i (1 : ℝ)))

/-- Directional advection `(G · ∇) F(y)`. -/
noncomputable def euclidAdvect (G : Vec3R) (F : Vec3R → Vec3R) (y : Vec3R) : Vec3R :=
  fderiv ℝ F y G

/-- Standard 3D cross product `u × v` on `Vec3R`. -/
def euclidCross (u v : Vec3R) : Vec3R :=
  WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Standard 3D curl `∇ × F` on `Vec3R`. -/
noncomputable def euclidCurl (F : Vec3R → Vec3R) (x : Vec3R) : Vec3R :=
  let d : Fin 3 → Fin 3 → ℝ := fun i j =>
    fderiv ℝ (fun z : Vec3R => F z j) x (EuclideanSpace.single i (1 : ℝ))
  WithLp.toLp 2 ![d 1 2 - d 2 1, d 2 0 - d 0 2, d 0 1 - d 1 0]

/-- **Section 4 Profile Hypothesis** of Alpöge and Buckmaster (2026), Eqs. (1.2)--(1.3):
existence of a nonzero smooth backward discretely self-similar profile `(W, P)` on `ℝ × ℝ³`
with period `S > 0`, orthogonal isometry `R ∈ O(3)`, and uniform Type-I spatial decay.
All finite-time blow-up and prescribed-lifespan results in this paper are explicitly conditional
on this hypothesis; no verification of any numerical profile certificate is claimed. -/
structure AlpoegeBuckmasterProfileHypothesis where
  /-- Discrete self-similarity period `S > 0`. -/
  S : ℝ
  /-- Positivity of `S`. -/
  hS : 0 < S
  /-- Spatial orthogonal linear isometry `R ∈ O(3)`. -/
  R : Vec3R ≃ₗᵢ[ℝ] Vec3R
  /-- Backward self-similar velocity profile `W(s, y)`. -/
  W : ℝ → Vec3R → Vec3R
  /-- Backward self-similar pressure profile `P(s, y)`. -/
  P : ℝ → Vec3R → ℝ
  /-- Smoothness of `W` (`C^∞`, i.e., `ContDiff ℝ ∞`). -/
  W_smooth : ContDiff ℝ ∞ (fun p : ℝ × Vec3R => W p.1 p.2)
  /-- Smoothness of `P` (`C^∞`, i.e., `ContDiff ℝ ∞`). -/
  P_smooth : ContDiff ℝ ∞ (fun p : ℝ × Vec3R => P p.1 p.2)
  /-- `W` is not identically zero. -/
  W_nontrivial : ∃ s : ℝ, ∃ y : Vec3R, W s y ≠ 0
  /-- Discrete self-similarity `W(s + S, y) = R W(s, R⁻¹ y)`. -/
  W_dss : ∀ s : ℝ, ∀ y : Vec3R, W (s + S) y = R (W s (R.symm y))
  /-- Incompressibility `div W(s, ·) = 0`. -/
  W_div_free : ∀ s : ℝ, ∀ y : Vec3R, euclidDiv (W s) y = 0
  /-- Backward self-similar Navier--Stokes equation:
  `∂_s W + (1/2) W + (1/2)(y·∇)W - ΔW + (W·∇)W + ∇P = 0`. -/
  W_pde : ∀ s : ℝ, ∀ y : Vec3R,
    deriv (fun τ => W τ y) s + ((1 / 2 : ℝ) • W s y) +
      ((1 / 2 : ℝ) • euclidAdvect y (W s) y) - euclidLaplacian (W s) y +
      euclidAdvect (W s y) (W s) y + euclidGrad (P s) y = 0
  /-- Uniform Type-I spatial decay `|W(s,y)| + (1+|y|)|∇W(s,y)| ≤ C_W (1+|y|)⁻¹`. -/
  W_decay : ∃ C_W : ℝ, 0 < C_W ∧ ∀ s : ℝ, ∀ y : Vec3R,
    ‖W s y‖ + (1 + ‖y‖) * ‖fderiv ℝ (W s) y‖ ≤ C_W * (1 + ‖y‖)⁻¹

/-- Analytic torus construction of L. Alpöge and T. Buckmaster, *Finite-time blow-up for the
Navier--Stokes equations* (preprint, 20 Nov 2026), Sections 2--6 (Proposition 4.3, Eqs. (3.15)--(3.21),
Eqs. (4.16)--(4.17), Lemma 4.7, Section 5.1, Eq. (6.1), Section 6.2, Lemma 6.2, Lemma 6.3,
Section 6.4, Lemma 2.3), explicitly conditional on a Section 4 profile `prof`.
Every cited ingredient is stated separately at its AB source level:
- `XL L` is identified as the completion of smooth fields via dense additive `invRescale` (AB (3.15), (3.21));
- `E` is realized concretely as smooth compactly supported divergence-free fields on `ℝ³` (AB Prop. 4.3);
- `U^a` and solutions `U` live in continuous paths `C([0,1); X_L)` (NOT in `Y_L`);
- `F^a` and `linOp_Ua` carry their exact defining identities (AB (4.16)--(4.17));
- `baseRescaled` and `corrRescaled` carry the explicit AB (5.1) curl formula and `L a(L x)` formula
  (continuity in `L` and joint continuity in `(L, a)` are proved in Lean, not assumed);
- General mild-to-smooth (AB Lemma 2.3) and general scaling (AB (3.21)) apply to arbitrary smooth data. -/
structure AlpoegeBuckmasterAnalyticInput (prof : AlpoegeBuckmasterProfileHypothesis) where
  /-- Finite-dimensional real correction space `E` (AB Prop. 4.3). -/
  E : Type
  [instNormedE : NormedAddCommGroup E]
  [instSpaceE : NormedSpace ℝ E]
  [instFinDimE : FiniteDimensional ℝ E]
  /-- Weighted-space exponent `0 < κ < 1/4` (AB Prop. 4.3). -/
  κ : ℝ
  hκ_pos : 0 < κ
  hκ_lt : κ < 1 / 4
  /-- Minimum torus period `L_min ≥ 1` above which supports in `E` lie in `B_{L/8}`. -/
  L_min : ℝ
  hL_min : 1 ≤ L_min
  /-- Concrete realization of `E` as smooth compactly supported divergence-free fields on `ℝ³`
  vanishing outside `B̄_{L_min / 8}` (AB Prop. 4.3 & Sec. 6.3). -/
  realizeE : E → Vec3R → Vec3R
  realizeE_add : ∀ (a b : E) (y : Vec3R), realizeE (a + b) y = realizeE a y + realizeE b y
  realizeE_smul : ∀ (c : ℝ) (a : E) (y : Vec3R), realizeE (c • a) y = c • realizeE a y
  realizeE_smooth : ∀ a : E, ContDiff ℝ ∞ (realizeE a)
  realizeE_div_free : ∀ (a : E) (y : Vec3R), euclidDiv (realizeE a) y = 0
  realizeE_support : ∀ (a : E) (y : Vec3R), L_min / 8 < ‖y‖ → realizeE a y = 0
  /-- Torus spaces `X_L = Ḣ¹_div(𝕋_L³)` with norm `‖∇·‖_{L²(Q_L)}` (AB (3.15)), identified as
  the completion of smooth fields via dense `invRescale` below. -/
  XL : ℝ → Type
  [instNormedXL : ∀ L, NormedAddCommGroup (XL L)]
  [instSpaceXL : ∀ L, NormedSpace ℝ (XL L)]
  [instCompleteXL : ∀ L, CompleteSpace (XL L)]
  /-- Inverse spatial rescaling `𝒟_L⁻¹ : 𝒱 → X_L` (`f ↦ L⁻¹ f(L⁻¹ ·)`) satisfying
  `‖𝒟_L⁻¹ v‖_{X_L} = L^{-1/2} ‖∇v‖₂` (AB (3.21)), injective, additive, and with dense range. -/
  invRescale : ∀ L : ℝ, L_min ≤ L → SmoothField → XL L
  invRescale_add : ∀ L hL (u v w : SmoothField),
    (∀ k, w.hat k = u.hat k + v.hat k) →
    invRescale L hL w = invRescale L hL u + invRescale L hL v
  invRescale_smul : ∀ L hL (c : ℝ) (u w : SmoothField),
    (∀ k, w.hat k = (c : ℂ) • u.hat k) →
    invRescale L hL w = c • invRescale L hL u
  invRescale_norm : ∀ L hL (v : SmoothField),
    ‖invRescale L hL v‖ = L ^ (-(1 / 2 : ℝ)) * gradL2Norm v.toRawSolenoidalField
  invRescale_inj : ∀ L hL (u v : SmoothField),
    invRescale L hL u = invRescale L hL v → u = v
  invRescale_dense : ∀ L hL, DenseRange (invRescale L hL)
  /-- Periodization linear isometry `Π_L : E →ₗᵢ[ℝ] X_L` for `L ≥ L_min` (AB (6.1)). -/
  Pi_L : ∀ L : ℝ, L_min ≤ L → E →ₗᵢ[ℝ] XL L
  /-- Smooth cutoff `η_cut ∈ C^∞(ℝ³)` supported in the closed unit ball `‖y‖ ≤ 1` and smooth
  vector potential `𝒜(y) = ∫_0^1 σ (W(0, σ y) × y) dσ` of `W(0, ·)` (AB (5.1)). -/
  η_cut : Vec3R → ℝ
  η_cut_smooth : ContDiff ℝ ∞ η_cut
  η_cut_support : ∀ y : Vec3R, 1 < ‖y‖ → η_cut y = 0
  vecPot : Vec3R → Vec3R
  vecPot_smooth : ContDiff ℝ ∞ vecPot
  vecPot_formula : ∀ y : Vec3R,
    vecPot y = ∫ σ in (0 : ℝ)..1, σ • euclidCross (prof.W 0 (σ • y)) y
  /-- Smooth rescaled base field `𝒟_L A_L ∈ 𝒱` matching the explicit AB (5.1) & Sec. 6.2 curl
  formula `∇_x × (η_cut(8 x) 𝒜(L x))` on the centered unit cell `(-1/2, 1/2)³`. -/
  baseRescaled : ∀ L : ℝ, L_min ≤ L → SmoothField
  baseRescaled_eval : ∀ L hL (x : Fin 3 → ℝ),
    (∀ i : Fin 3, |x i| < (1 / 2 : ℝ)) →
    evalTorus (baseRescaled L hL).toRawSolenoidalField x =
      realToVec3C (euclidCurl (fun z : Vec3R => η_cut ((8 : ℝ) • z) • vecPot (L • z))
        (WithLp.toLp 2 x))
  /-- Smooth rescaled periodization `𝒟_L(Π_L a) ∈ 𝒱` matching `L (realizeE a)(L x)` on the
  centered unit cell `(-1/2, 1/2)³` and `𝒟_L⁻¹(𝒟_L Π_L a) = Π_L a` (AB (6.1)). -/
  corrRescaled : ∀ L : ℝ, L_min ≤ L → E → SmoothField
  corrRescaled_inv : ∀ L hL (a : E), invRescale L hL (corrRescaled L hL a) = Pi_L L hL a
  corrRescaled_add : ∀ L hL (a b : E) (k : Freq),
    (corrRescaled L hL (a + b)).hat k = (corrRescaled L hL a).hat k + (corrRescaled L hL b).hat k
  corrRescaled_smul : ∀ L hL (c : ℝ) (a : E) (k : Freq),
    (corrRescaled L hL (c • a)).hat k = (c : ℂ) • (corrRescaled L hL a).hat k
  corrRescaled_eval : ∀ L hL (a : E) (x : Fin 3 → ℝ),
    (∀ i : Fin 3, |x i| < (1 / 2 : ℝ)) →
    evalTorus (corrRescaled L hL a).toRawSolenoidalField x =
      realToVec3C (L • realizeE a (L • WithLp.toLp 2 x))
  /-- Uniform bilinear, approximate-solution, and right-inverse constants (AB Lemmas 4.7, 6.2, 6.3). -/
  C_B : ℝ
  hCB : 0 < C_B
  C_1 : ℝ
  hC1 : 0 < C_1
  c_star : ℝ
  hc_star : 0 < c_star
  C_R : ℝ
  hCR : 0 < C_R
  /-- Heat evolution `ℋ_L : X_L → Y_L` (`‖ℋ_L χ‖_{Y_L} ≤ ‖χ‖_{X_L}`, `(ℋ_L χ)(0) = χ`, AB Lemma 4.7). -/
  H_L : ∀ L : ℝ, L_min ≤ L → XL L → WeightedCurve (XL L) κ
  H_L_add : ∀ L hL χ₁ χ₂ t, (H_L L hL (χ₁ + χ₂)).val t = (H_L L hL χ₁).val t + (H_L L hL χ₂).val t
  H_L_sub : ∀ L hL χ₁ χ₂ t, (H_L L hL (χ₁ - χ₂)).val t = (H_L L hL χ₁).val t - (H_L L hL χ₂).val t
  H_L_zero_t : ∀ L hL χ, (H_L L hL χ).val 0 = χ
  H_L_bound : ∀ L hL χ, yNorm (H_L L hL χ) ≤ ‖χ‖
  /-- Symmetric bilinear Duhamel map `ℬ_L` on continuous paths `[0, 1) → X_L` (AB (4.6) & Sec. 6.4),
  together with its restriction `B_L : Y_L × Y_L → Y_L` on `Y_L` (AB Lemma 4.7). -/
  B_L_path : ∀ L : ℝ, L_min ≤ L → (ℝ → XL L) → (ℝ → XL L) → (ℝ → XL L)
  B_L : ∀ L : ℝ, L_min ≤ L →
    WeightedCurve (XL L) κ → WeightedCurve (XL L) κ → WeightedCurve (XL L) κ
  B_L_agrees : ∀ L hL z₁ z₂, ∀ t ∈ Set.Ico (0 : ℝ) 1,
    (B_L L hL z₁ z₂).val t = B_L_path L hL z₁.val z₂.val t
  B_L_symm : ∀ L hL z₁ z₂ t, (B_L L hL z₁ z₂).val t = (B_L L hL z₂ z₁).val t
  B_L_diff : ∀ L hL z₁ z₂,
    yDist (B_L L hL z₁ z₁) (B_L L hL z₂ z₂) ≤ C_B * (yNorm z₁ + yNorm z₂) * yDist z₁ z₂
  B_L_bound : ∀ L hL z₁ z₂, yNorm (B_L L hL z₁ z₂) ≤ C_B * yNorm z₁ * yNorm z₂
  B_L_zero_t : ∀ L hL z₁ z₂, (B_L L hL z₁ z₂).val 0 = 0
  /-- Approximate blow-up solution `U^a_L ∈ C([0, 1); X_L)` (AB Sec. 6.2 & Lemma 6.2), tied at
  `t = 0` to `A_L = 𝒟_L⁻¹(baseRescaled L)`. -/
  U_a : ∀ L : ℝ, L_min ≤ L → ℝ → XL L
  U_a_cont : ∀ L hL, ContinuousOn (U_a L hL) (Set.Ico (0 : ℝ) 1)
  U_a_zero : ∀ L hL, U_a L hL 0 = invRescale L hL (baseRescaled L hL)
  /-- Residual `F^a_L ∈ Y_L` with its EXACT defining identity `F^a_L = U^a_L - ℋ_L A_L - ℬ_L(U^a_L, U^a_L)`
  (AB (4.16)), `F^a_L(0) = 0`, and `‖F^a_L‖_{Y_L} ≤ C_1 L^{-1/2}` (AB Lemma 6.2). -/
  F_a : ∀ L : ℝ, L_min ≤ L → WeightedCurve (XL L) κ
  F_a_def : ∀ L hL, ∀ t ∈ Set.Ico (0 : ℝ) 1,
    (F_a L hL).val t = U_a L hL t - (H_L L hL (U_a L hL 0)).val t - B_L_path L hL (U_a L hL) (U_a L hL) t
  F_a_zero_t : ∀ L hL, (F_a L hL).val 0 = 0
  F_a_bound : ∀ L hL, yNorm (F_a L hL) ≤ C_1 * L ^ (-(1 / 2 : ℝ))
  /-- Two-sided blow-up bounds for `U^a_L` (AB Lemma 6.2). -/
  U_a_bounds : ∀ L hL, ∀ t ∈ Set.Ico (0 : ℝ) 1,
    c_star - C_1 * L ^ (-(1 / 2 : ℝ)) ≤ (1 - t) ^ ((1 : ℝ) / 4) * ‖U_a L hL t‖ ∧
    (1 - t) ^ ((1 : ℝ) / 4) * ‖U_a L hL t‖ ≤ C_1
  /-- Linearized interaction `2 ℬ_L(U^a_L, z) ∈ Y_L` with its EXACT quadratic expansion identity
  `ℬ_L(U^a + z, U^a + z) = ℬ_L(U^a, U^a) + linOp_Ua z + ℬ_L(z, z)` (AB (4.17)). -/
  linOp_Ua : ∀ L : ℝ, L_min ≤ L → WeightedCurve (XL L) κ → WeightedCurve (XL L) κ
  linOp_Ua_def : ∀ L hL z, ∀ t ∈ Set.Ico (0 : ℝ) 1,
    B_L_path L hL (fun s => U_a L hL s + z.val s) (fun s => U_a L hL s + z.val s) t =
      B_L_path L hL (U_a L hL) (U_a L hL) t + (linOp_Ua L hL z).val t + (B_L L hL z z).val t
  linOp_Ua_zero_t : ∀ L hL z, (linOp_Ua L hL z).val 0 = 0
  /-- Uniform linear right inverse `ℛ_L : Y_L → E × Y_L` constructed by Neumann series
  (AB Lemma 6.3 & Sec. 6.4), satisfying `z - 2ℬ_L(U^a_L, z) - ℋ_L(Π_L γ) = g` and
  `‖z‖_{Y_L} ≤ C_R ‖g‖_{Y_L}`. -/
  R_L : ∀ L : ℝ, L_min ≤ L → WeightedCurve (XL L) κ → E × WeightedCurve (XL L) κ
  R_L_right_inv : ∀ L hL g, ∀ t ∈ Set.Ico (0 : ℝ) 1,
    ((R_L L hL g).2.val t) - (linOp_Ua L hL (R_L L hL g).2).val t -
      (H_L L hL (Pi_L L hL (R_L L hL g).1)).val t = g.val t
  R_L_bound : ∀ L hL g, yNorm (R_L L hL g).2 ≤ C_R * yNorm g
  R_L_lip : ∀ L hL g₁ g₂, yDist (R_L L hL g₁).2 (R_L L hL g₂).2 ≤ C_R * yDist g₁ g₂
  /-- General scaling & mild-to-smooth regularity (AB (3.21), Lemma 2.3 & Sec. 6.4):
  for ANY `L ≥ L_min`, ANY smooth unit-torus datum `v₀ ∈ 𝒱`, and ANY continuous mild solution
  `U ∈ C([0, 1); X_L)` on `𝕋_L³` with datum `𝒟_L⁻¹ v₀` (`U = ℋ_L(𝒟_L⁻¹ v₀) + ℬ_L(U, U)`),
  the rescaled flow `u(t, x) = L U(L² t, L x)` is a smooth solution on `[0, t]` for every
  `0 ≤ t < L^{-2}` with datum `v₀` and gradient norm `‖∇u(t)‖₂ = L^{1/2} ‖U(L² t)‖_{X_L}`. -/
  general_scaling_smooth : ∀ (L : ℝ) (hL : L_min ≤ L) (v₀ : SmoothField) (U : ℝ → XL L),
    ContinuousOn U (Set.Ico (0 : ℝ) 1) →
    (∀ t ∈ Set.Ico (0 : ℝ) 1,
      U t = (H_L L hL (invRescale L hL v₀)).val t + B_L_path L hL U U t) →
    ∀ t : ℝ, 0 ≤ t → t < L ^ (-2 : ℝ) →
      ∃ u : ℝ → SmoothField,
        IsSmoothSolOn v₀ t u ∧
        gradL2Norm (u t).toRawSolenoidalField = L ^ ((1 : ℝ) / 2) * ‖U (L ^ 2 * t)‖

attribute [instance]
  AlpoegeBuckmasterAnalyticInput.instNormedE
  AlpoegeBuckmasterAnalyticInput.instSpaceE
  AlpoegeBuckmasterAnalyticInput.instFinDimE
  AlpoegeBuckmasterAnalyticInput.instNormedXL
  AlpoegeBuckmasterAnalyticInput.instSpaceXL
  AlpoegeBuckmasterAnalyticInput.instCompleteXL

end CriticalBesovNS
