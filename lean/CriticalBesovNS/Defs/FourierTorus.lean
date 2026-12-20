-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalBesovNS.Defs.SequenceNorms
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace CriticalBesovNS

open scoped BigOperators ComplexConjugate ContDiff

/-! ## Concrete 3D Periodic Fourier Spaces, Wiener Algebra `A`, `H¹`, Smooth Fields `𝒱`, and Besov Norms -/

/-- Integer wavevectors `k ∈ ℤ³`. -/
abbrev Freq := Fin 3 → ℤ

/-- Complex 3-vectors with standard Euclidean norm `|v| = (∑ |v_i|²)^{1/2}`. -/
abbrev Vec3C := EuclideanSpace ℂ (Fin 3)

/-- Real 3-vectors with standard Euclidean norm. -/
abbrev Vec3R := EuclideanSpace ℝ (Fin 3)

/-- Squared Euclidean norm `|k|²` of an integer wavevector `k ∈ ℤ³`. -/
def freqNormSq (k : Freq) : ℝ :=
  ∑ i : Fin 3, ((k i : ℝ) ^ 2)

/-- Euclidean norm `|k|` of an integer wavevector `k ∈ ℤ³`. -/
noncomputable def freqNorm (k : Freq) : ℝ :=
  Real.sqrt (freqNormSq k)

/-- Complex dot product `k · v = ∑_i k_i v_i` for `k ∈ ℤ³`, `v ∈ ℂ³`. -/
def kDot (k : Freq) (v : Vec3C) : ℂ :=
  ∑ i : Fin 3, (k i : ℂ) * v i

/-- Real dot product `k · x = ∑_i k_i x_i` for `k ∈ ℤ³`, `x ∈ ℝ³`. -/
def kDotR (k : Freq) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, (k i : ℝ) * x i

/-- Componentwise complex conjugation on `ℂ³`. -/
def conjVec (v : Vec3C) : Vec3C :=
  WithLp.toLp 2 (fun i : Fin 3 => starRingEnd ℂ (v i))

/-- Real embedding `ℝ³ → ℂ³`. -/
def realToVec3C (v : Vec3R) : Vec3C :=
  WithLp.toLp 2 (fun i : Fin 3 => (v i : ℂ))

/-- Integer wavevector embedded in `ℂ³`. -/
def freqToVec3C (k : Freq) : Vec3C :=
  WithLp.toLp 2 (fun i : Fin 3 => (k i : ℂ))

/-- Integer wavevector embedded in `ℝ³`. -/
def freqToVec3R (k : Freq) : Vec3R :=
  WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ))

/-- Raw real, mean-zero, divergence-free periodic distribution on `𝕋³` given by its Fourier
coefficients `k ↦ f̂(k) ∈ ℂ³` (no summability restriction yet, so the full mean-zero solenoidal
Besov spaces `Ḃ^{-1}_{∞,q}` for `1 ≤ q ≤ ∞` are represented directly). -/
structure RawSolenoidalField where
  /-- Fourier coefficient `f̂(k)` at wavevector `k ∈ ℤ³`. -/
  hat : Freq → Vec3C
  /-- Reality condition `f̂(-k) = conj(f̂(k))`. -/
  real_symm : ∀ k : Freq, hat (-k) = conjVec (hat k)
  /-- Zero spatial mean `f̂(0) = 0`. -/
  mean_zero : hat 0 = 0
  /-- Incompressibility `k · f̂(k) = 0`. -/
  div_free : ∀ k : Freq, kDot k (hat k) = 0

/-- Real, mean-zero, divergence-free periodic fields in the Wiener algebra `A(𝕋³)`
represented concretely by their absolutely summable Fourier coefficients `k ↦ û(k) ∈ ℂ³`. -/
structure WienerField extends RawSolenoidalField where
  /-- Absolute summability `∑_k |û(k)| < ∞`. -/
  summable_norm : Summable (fun k : Freq => ‖hat k‖)

/-- Real, mean-zero, divergence-free `H¹(𝕋³)` fields `Ḣ¹_div(𝕋³)` represented by their
square-summable gradient Fourier coefficients `∑_k (2π|k|)² |v̂(k)|² < ∞`. -/
structure H1Field extends RawSolenoidalField where
  /-- Finite `Ḣ¹` energy `∑_k (2π|k|)² |v̂(k)|² < ∞`. -/
  summable_grad_sq : Summable (fun k : Freq => (2 * Real.pi * freqNorm k) ^ 2 * ‖hat k‖ ^ 2)

/-- The Wiener algebra norm `‖v‖_A = ∑_{k ∈ ℤ³} |v̂(k)|`. -/
noncomputable def wienerNorm (v : WienerField) : ℝ :=
  ∑' k : Freq, ‖v.hat k‖

/-- Wiener-algebra distance `‖u - v‖_A`. -/
noncomputable def wienerDist (u v : WienerField) : ℝ :=
  ∑' k : Freq, ‖u.hat k - v.hat k‖

/-- Real smooth divergence-free mean-zero vector fields `𝒱` on `𝕋³ = ℝ³/ℤ³`,
characterized by rapid decay of Fourier coefficients `(1 + |k|)^m |v̂(k)| ∈ ℓ¹(ℤ³)` for all `m`. -/
structure SmoothField extends WienerField where
  /-- Rapid Fourier decay for every Sobolev/polynomial order `m`. -/
  rapid_decay : ∀ m : ℕ, Summable (fun k : Freq => (1 + freqNorm k) ^ m * ‖hat k‖)

/-- Pointwise Fourier sum of two smooth fields (defined directly to avoid tactic terms in types). -/
noncomputable def smoothAddHat (u v : SmoothField) : Freq → Vec3C :=
  fun k => u.hat k + v.hat k

/-- The `m`-th smooth Fréchet seminorm distance `∑_k (1 + |k|)^m |û(k) - v̂(k)|`. -/
noncomputable def smoothDist (m : ℕ) (u v : SmoothField) : ℝ :=
  ∑' k : Freq, (1 + freqNorm k) ^ m * ‖u.hat k - v.hat k‖

/-- Continuity of a parameterized family `λ ↦ V_λ ∈ 𝒱` in the smooth Fréchet topology on `𝒱`. -/
def IsSmoothContinuous {Λ : Type*} [TopologicalSpace Λ] (V : Λ → SmoothField) : Prop :=
  ∀ m : ℕ, ∀ lam₀ : Λ, ∀ ε : ℝ, 0 < ε →
    ∃ U ∈ nhds lam₀, ∀ lam ∈ U, smoothDist m (V lam) (V lam₀) < ε

/-- Squared `L²` norm of the gradient `‖∇v‖₂² = ∑_k (2π|k|)² |v̂(k)|²` (Parseval on `𝕋³`). -/
noncomputable def gradL2Sq (v : RawSolenoidalField) : ℝ :=
  ∑' k : Freq, (2 * Real.pi * freqNorm k) ^ 2 * ‖v.hat k‖ ^ 2

/-- Gradient `L²` norm `‖∇v‖₂` on `𝕋³`. -/
noncomputable def gradL2Norm (v : RawSolenoidalField) : ℝ :=
  Real.sqrt (gradL2Sq v)

/-- Homogeneous `Ḣ^{1/2}(𝕋³)` norm `‖v‖_{Ḣ^{1/2}} = (∑_k (2π|k|) |v̂(k)|²)^{1/2}`
(used in Jaswal Proposition 1.3). -/
noncomputable def h1HalfNorm (v : RawSolenoidalField) : ℝ :=
  Real.sqrt (∑' k : Freq, (2 * Real.pi * freqNorm k) * ‖v.hat k‖ ^ 2)

/-- `H¹(𝕋³)` norm `‖v‖_{H¹} = (∑_k (1 + (2π|k|)²) |v̂(k)|²)^{1/2}`. -/
noncomputable def h1Norm (v : RawSolenoidalField) : ℝ :=
  Real.sqrt (∑' k : Freq, (1 + (2 * Real.pi * freqNorm k) ^ 2) * ‖v.hat k‖ ^ 2)

/-- `H¹(𝕋³)` distance `‖u - v‖_{H¹}`. -/
noncomputable def h1Dist (u v : RawSolenoidalField) : ℝ :=
  Real.sqrt (∑' k : Freq, (1 + (2 * Real.pi * freqNorm k) ^ 2) * ‖u.hat k - v.hat k‖ ^ 2)

/-- A field is a trigonometric polynomial iff its Fourier support is finite. -/
def IsTrigPoly (v : RawSolenoidalField) : Prop :=
  (Function.support v.hat).Finite

/-- Agreement of two fields on a finite set `F ⊂ ℤ³` of Fourier modes. -/
def MatchesOn (F : Finset Freq) (u b : RawSolenoidalField) : Prop :=
  ∀ k ∈ F, u.hat k = b.hat k

/-- Spatial evaluation `v(x) = ∑_{k ∈ ℤ³} v̂(k) exp(2πi k·x)` of a Fourier field on `𝕋³`. -/
noncomputable def evalTorus (v : RawSolenoidalField) (x : Fin 3 → ℝ) : Vec3C :=
  ∑' k : Freq, Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) • v.hat k

/-- Spatial supremum norm `‖v‖_∞ = sup_{x ∈ ℝ³} |v(x)|` on `𝕋³`. -/
noncomputable def supNorm (v : RawSolenoidalField) : ℝ :=
  sSup (Set.range (fun x : Fin 3 → ℝ => ‖evalTorus v x‖))

/-- A Littlewood--Paley dyadic partition of unity `φ : ℝ³ → ℝ` supported in `1/2 ≤ |ξ| ≤ 2`
and satisfying `∑_{j ∈ ℤ} φ(2^{-j} ξ) = 1` for all `ξ ≠ 0` (even in `ξ`, so real fields map
to real fields). -/
structure DyadicPartition where
  /-- Dyadic cutoff symbol `φ`. -/
  φ : Vec3R → ℝ
  /-- Smoothness `φ ∈ C^∞(ℝ³)` (`ContDiff ℝ ∞`). -/
  smooth : ContDiff ℝ ∞ φ
  /-- Evenness `φ(-ξ) = φ(ξ)` (preserves real-valued fields). -/
  even : ∀ ξ : Vec3R, φ (-ξ) = φ ξ
  /-- Nonnegativity. -/
  nonneg : ∀ ξ : Vec3R, 0 ≤ φ ξ
  /-- Upper bound by `1`. -/
  le_one : ∀ ξ : Vec3R, φ ξ ≤ 1
  /-- Annular support `1/2 ≤ ‖ξ‖ ≤ 2`. -/
  support_annulus : ∀ ξ : Vec3R, φ ξ ≠ 0 → (1 / 2 : ℝ) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2
  /-- Partition of unity for all nonzero `ξ`. -/
  partition_unity : ∀ ξ : Vec3R, ξ ≠ 0 → ∑' j : ℤ, φ ((2 : ℝ) ^ (-j) • ξ) = 1

/-- Raw dyadic block Fourier coefficients `Δ_j v` with multiplier `φ(2^{-j} k)`. -/
noncomputable def dyadicBlockHat (P : DyadicPartition) (j : ℤ) (v : RawSolenoidalField) :
    Freq → Vec3C :=
  fun k => (P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) : ℂ) • v.hat k

/-- Spatial evaluation of the `j`-th dyadic block `Δ_j v` (a finite trigonometric sum since
`φ(2^{-j} k)` vanishes outside `2^{j-1} ≤ |k| ≤ 2^{j+1}`). -/
noncomputable def evalDyadicBlock (P : DyadicPartition) (j : ℤ) (v : RawSolenoidalField)
    (x : Fin 3 → ℝ) : Vec3C :=
  ∑' k : Freq, Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) • dyadicBlockHat P j v k

/-- Weighted dyadic amplitude `d_j(v) = 2^{-j} ‖Δ_j v‖_∞`. -/
noncomputable def dyadicAmp (P : DyadicPartition) (v : RawSolenoidalField) (j : ℤ) : ℝ :=
  (2 : ℝ) ^ (-j) * sSup (Set.range (fun x : Fin 3 → ℝ => ‖evalDyadicBlock P j v x‖))

/-- Weighted dyadic amplitude of a difference `u - v`: `d_j(u - v) = 2^{-j} ‖Δ_j(u - v)‖_∞`. -/
noncomputable def dyadicAmpDiff (P : DyadicPartition) (u v : RawSolenoidalField) (j : ℤ) : ℝ :=
  (2 : ℝ) ^ (-j) * sSup (Set.range (fun x : Fin 3 → ℝ =>
    ‖∑' k : Freq, Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
      ((P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) : ℂ) • (u.hat k - v.hat k))‖))

/-- General symmetric-sequence Besov norm `‖v‖_{ℬ_X} = ‖d(v)‖_X`. -/
noncomputable def besovXNorm (P : DyadicPartition) (X : SymmetricSeqNorm)
    (v : RawSolenoidalField) : ℝ :=
  seqNormX X (dyadicAmp P v)

/-- General symmetric-sequence Besov distance `‖u - v‖_{ℬ_X}`. -/
noncomputable def besovXDist (P : DyadicPartition) (X : SymmetricSeqNorm)
    (u v : RawSolenoidalField) : ℝ :=
  seqNormX X (dyadicAmpDiff P u v)

/-- Critical Besov norm `‖v‖_{\dot B^{-1}_{∞,q}}`. -/
noncomputable def besovQNorm (P : DyadicPartition) (q : ENNReal)
    (v : RawSolenoidalField) : ℝ :=
  ellQSeqNorm q (dyadicAmp P v)

/-- Critical Besov distance `‖u - v‖_{\dot B^{-1}_{∞,q}}`. -/
noncomputable def besovQDist (P : DyadicPartition) (q : ENNReal)
    (u v : RawSolenoidalField) : ℝ :=
  ellQSeqNorm q (dyadicAmpDiff P u v)

/-- Membership in the full mean-zero solenoidal critical Besov space `Ḃ^{-1}_{∞,q}(𝕋³)`
(for `1 ≤ q < ∞`, summability of `d_j(f)^q`; for `q = ∞`, boundedness of `d_j(f)`). -/
def InBesovQ (P : DyadicPartition) (q : ENNReal) (f : RawSolenoidalField) : Prop :=
  if q = ⊤ then
    BddAbove (Set.range (dyadicAmp P f))
  else
    Summable (fun j : ℤ => (dyadicAmp P f j) ^ q.toReal)

/-- Membership in the `Ḃ^{-1}_{∞,∞}` norm closure of smooth mean-zero solenoidal fields `𝒱`
within `Ḃ^{-1}_{∞,∞}` (explicitly requiring `InBesovQ P ⊤ f` so unbounded sequences are excluded). -/
def InSmoothClosureInfty (P : DyadicPartition) (f : RawSolenoidalField) : Prop :=
  InBesovQ P ⊤ f ∧
    ∀ ε : ℝ, 0 < ε → ∃ b : SmoothField, besovQDist P ⊤ f b.toRawSolenoidalField < ε

/-- Uniform `L^∞ → L^∞` multiplier bound for a smooth dyadic partition `P` (Section 1.1:
`‖Δ_m f‖_∞ ≤ C_φ ‖f‖_∞` uniformly in `m ∈ ℤ`, since the rescaled convolution kernels have
uniformly bounded `L¹` norm). -/
def HasUniformMultiplierBound (P : DyadicPartition) : Prop :=
  ∃ C_φ : ℝ, 0 < C_φ ∧
    ∀ (m : ℤ) (v : RawSolenoidalField),
      IsTrigPoly v →
      sSup (Set.range (fun x : Fin 3 → ℝ => ‖evalDyadicBlock P m v x‖)) ≤
        C_φ * supNorm v

/-- Spatial evaluation of the heat evolution `e^{tΔ} v` of a difference `u - v`. -/
noncomputable def evalHeatDiff (t : ℝ) (u v : WienerField) (x : Fin 3 → ℝ) : Vec3C :=
  ∑' k : Freq, Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
    ((Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) : ℂ) • (u.hat k - v.hat k))

/-- Spatial evaluation of `e^{tΔ} v`. -/
noncomputable def evalHeat (t : ℝ) (v : WienerField) (x : Fin 3 → ℝ) : Vec3C :=
  ∑' k : Freq, Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
    ((Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) : ℂ) • v.hat k)

/-- Spatial supremum norm `‖e^{tΔ} v‖_∞`. -/
noncomputable def heatSupNorm (t : ℝ) (v : WienerField) : ℝ :=
  sSup (Set.range (fun x : Fin 3 → ℝ => ‖evalHeat t v x‖))

/-- Spatial supremum norm `‖e^{tΔ}(u - v)‖_∞`. -/
noncomputable def heatSupNormDiff (t : ℝ) (u v : WienerField) : ℝ :=
  sSup (Set.range (fun x : Fin 3 → ℝ => ‖evalHeatDiff t u v x‖))

/-- Spatial supremum norm of the heat-evolved dyadic block `‖e^{tΔ} Δ_j v‖_∞`. -/
noncomputable def heatDyadicSupNorm (P : DyadicPartition) (j : ℤ) (t : ℝ)
    (v : RawSolenoidalField) : ℝ :=
  sSup (Set.range (fun x : Fin 3 → ℝ =>
    ‖∑' k : Freq, Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
      ((Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) : ℂ) • dyadicBlockHat P j v k)‖))

end CriticalBesovNS
