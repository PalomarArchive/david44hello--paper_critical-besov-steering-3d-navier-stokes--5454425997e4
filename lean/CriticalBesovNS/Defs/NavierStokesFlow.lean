-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalBesovNS.Defs.FourierTorus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace CriticalBesovNS

open scoped BigOperators

/-! ## Concrete 3D Periodic Navier--Stokes Mild & Smooth Flow, Maximal Smooth Lifespan, and Pulse Waves -/

/-- Orthogonal Leray projection `ℙ_k : ℂ³ → ℂ³` onto `k^⊥` for `k ≠ 0`, and `0` at `k = 0`. -/
noncomputable def lerayProj (k : Freq) (v : Vec3C) : Vec3C :=
  if k = 0 then 0 else v - (kDot k v / (freqNormSq k : ℂ)) • freqToVec3C k

/-- Heat semigroup action on Fourier mode `k`: `e^{-4π²|k|² t} v̂(k)`. -/
noncomputable def heatHat (t : ℝ) (v : WienerField) (k : Freq) : Vec3C :=
  (Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) : ℂ) • v.hat k

/-- Fourier coefficient of `div(f ⊗ g)` (contracting the second index, for solenoidal `g`):
`2πi ∑_{p ∈ ℤ³} (k · ĝ(k - p)) f̂(p)`. -/
noncomputable def divTensorHat (f g : WienerField) (k : Freq) : Vec3C :=
  (2 * Real.pi * Complex.I) • ∑' p : Freq, (kDot k (g.hat (k - p))) • f.hat p

/-- Signed bilinear Duhamel operator `ℬ(f, g)(t)` on Fourier mode `k`:
`- ∫_0^t e^{-4π²|k|² (t - s)} ℙ_k (div(f(s) ⊗ g(s)))^(k) ds`. -/
noncomputable def duhamelHat (f g : ℝ → WienerField) (t : ℝ) (k : Freq) : Vec3C :=
  -(∫ s in (0 : ℝ)..t,
    (Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) •
      lerayProj k (divTensorHat (f s) (g s) k))

/-- Concrete mild solution of the unforced 3D periodic incompressible Navier--Stokes equations
on `[0, T]` in `C([0, T]; A(𝕋³))` with initial datum `u0`. -/
def IsMildSolOn (u0 : WienerField) (T : ℝ) (u : ℝ → WienerField) : Prop :=
  0 ≤ T ∧
  (∀ t₀ ∈ Set.Icc (0 : ℝ) T, ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, |t - t₀| < δ → wienerDist (u t) (u t₀) < ε) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : Freq,
    (u t).hat k = heatHat t u0 k + duhamelHat u u t k)

/-- Concrete smooth solution of the unforced 3D periodic incompressible Navier--Stokes equations
on `[0, T]` in `C([0, T]; 𝒱)` (continuous in every smooth Fréchet seminorm `p_m`, and satisfying
the Fourier mild/Duhamel equation with datum `u0 ∈ 𝒱`). -/
def IsSmoothSolOn (u0 : SmoothField) (T : ℝ) (u : ℝ → SmoothField) : Prop :=
  IsMildSolOn u0.toWienerField T (fun t => (u t).toWienerField) ∧
  (∀ m : ℕ, ∀ t₀ ∈ Set.Icc (0 : ℝ) T, ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, |t - t₀| < δ → smoothDist m (u t) (u t₀) < ε)

/-- Maximal smooth lifespan `T_*(u0) ∈ [0, ∞]` of a smooth divergence-free mean-zero datum
`u0 ∈ 𝒱`, defined directly as the supremum of times `T ≥ 0` admitting a smooth solution
`IsSmoothSolOn u0 T u` on `[0, T]`. (In Section 3.1 we prove that every Wiener mild solution
from smooth data is smooth on `[0, T]` and extends past `T`.) -/
noncomputable def lifespan (u0 : SmoothField) : ENNReal :=
  ⨆ (T : ℝ) (_ : ∃ u : ℝ → SmoothField, IsSmoothSolOn u0 T u), ENNReal.ofReal T

/-- Fourier coefficients of the high-frequency pulse perturbation `h_N(x)` in Lemma 2.1 Eq. (3):
`M [a (k/|k|) cos(2π N n·x) + e (b cos(2π(Nn+k)·x) + c sin(2π(Nn+k)·x))]`. -/
noncomputable def pulseDataHat (k n : Freq) (e : Vec3R) (N : ℕ) (a b c : ℝ) (ℓ : Freq) : Vec3C :=
  let M : ℝ := 2 * Real.pi * (N : ℝ) * freqNorm n
  let m1 : Freq := (N : ℤ) • n
  let m2 : Freq := m1 + k
  let c1 : Vec3C := ((M * a / (2 * freqNorm k) : ℝ) : ℂ) • freqToVec3C k
  let c2 : Vec3C := ((M / 2 : ℝ) : ℂ) • (((b : ℂ) - Complex.I * (c : ℂ)) • realToVec3C e)
  let c2bar : Vec3C := ((M / 2 : ℝ) : ℂ) • (((b : ℂ) + Complex.I * (c : ℂ)) • realToVec3C e)
  (if ℓ = m1 then c1 else 0) + (if ℓ = -m1 then c1 else 0) +
  (if ℓ = m2 then c2 else 0) + (if ℓ = -m2 then c2bar else 0)

/-- Fourier coefficients of the prescribed pulse output `D(x)` in Lemma 2.1 Eq. (4):
`(K a / 4) e (b sin(2π k·x) - c cos(2π k·x))`, where `K = 2π|k|`. -/
noncomputable def pulseOutputHat (k : Freq) (e : Vec3R) (a b c : ℝ) (ℓ : Freq) : Vec3C :=
  let K : ℝ := 2 * Real.pi * freqNorm k
  let dpos : Vec3C := ((K * a / 8 : ℝ) : ℂ) • ((-(c : ℂ) - Complex.I * (b : ℂ)) • realToVec3C e)
  let dneg : Vec3C := ((K * a / 8 : ℝ) : ℂ) • ((-(c : ℂ) + Complex.I * (b : ℂ)) • realToVec3C e)
  (if ℓ = k then dpos else 0) + (if ℓ = -k then dneg else 0)

/-- Time scale `t_N = 2 M^{-2} log M` in Lemma 2.1, where `M = 2π N |n|`. -/
noncomputable def pulseTime (n : Freq) (N : ℕ) : ℝ :=
  let M : ℝ := 2 * Real.pi * (N : ℝ) * freqNorm n
  2 * (M ^ 2)⁻¹ * Real.log M

/-- Galilean translation operator `(G_{m, t} v)(x) = v(x - m t)` on Fourier coefficients,
used in Section 3.3 for smooth divergence-free fields of common nonzero mean `m ∈ ℝ³`. -/
noncomputable def galileanShiftHat (m : Fin 3 → ℝ) (t : ℝ) (v : RawSolenoidalField) (k : Freq) :
    Vec3C :=
  Complex.exp (-2 * Real.pi * Complex.I * ((kDotR k m * t : ℝ) : ℂ)) • v.hat k

/-- Real dot product of `k ∈ ℤ³` with `e ∈ ℝ³`. -/
def kDotVecR (k : Freq) (e : Vec3R) : ℝ :=
  ∑ i : Fin 3, (k i : ℝ) * e i

/-- Real dot product of two integer wavevectors `k, n ∈ ℤ³`. -/
def freqDot (k n : Freq) : ℝ :=
  ∑ i : Fin 3, (k i : ℝ) * (n i : ℝ)

/-- Geometric admissibility of a pulse triple `(k, e, n)` in Lemma 2.1:
`k ≠ 0`, `‖e‖ = 1`, `e ⊥ k`, `e` proportional to an integer vector, `n ≠ 0`, `n ⊥ k`, `n ⊥ e`. -/
def IsPulseTriple (k : Freq) (e : Vec3R) (n : Freq) : Prop :=
  k ≠ 0 ∧ ‖e‖ = 1 ∧ kDotVecR k e = 0 ∧
  (∃ (m : Freq) (r : ℝ), r ≠ 0 ∧ e = r • freqToVec3R m) ∧
  n ≠ 0 ∧ freqDot k n = 0 ∧ kDotVecR n e = 0

end CriticalBesovNS
