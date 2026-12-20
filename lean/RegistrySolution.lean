-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CriticalBesovNS

@[expose] public section

namespace CriticalBesovNS.Registry

open scoped BigOperators ContDiff

/-- Finite truncation of a sequence `d : ℤ → ℝ` to the integer window `[-N, N]`. -/
noncomputable def truncZ (N : ℕ) (d : ℤ → ℝ) : ℤ →₀ ℝ :=
  ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Finsupp.single j (d j)

/-- The `ℓ^q` norm value on finitely supported sequences `z : ℤ →₀ ℝ` for `q : ENNReal`
(`q = ⊤` gives `ℓ^∞`; finite `q` gives `(∑ |z_j|^q)^(1/q)`). -/
noncomputable def ellQVal (q : ENNReal) (z : ℤ →₀ ℝ) : ℝ :=
  if q = ⊤ then
    ((z.support.sup (fun j => ‖z j‖₊) : NNReal) : ℝ)
  else
    (∑ j ∈ z.support, |z j| ^ q.toReal) ^ (1 / q.toReal)

/-- Extension of `ellQVal q` to `ℤ`-indexed sequences via the supremum of finite truncations. -/
noncomputable def ellQSeqNorm (q : ENNReal) (d : ℤ → ℝ) : ℝ :=
  ⨆ N : ℕ, ellQVal q (truncZ N d)

/-- Integer wavevectors `k ∈ ℤ³`. -/
abbrev Freq := Fin 3 → ℤ

/-- Complex 3-vectors with standard Euclidean norm `|v| = (∑ |v_i|²)^{1/2}`. -/
abbrev Vec3C := EuclideanSpace ℂ (Fin 3)

/-- Real 3-vectors with standard Euclidean norm. -/
abbrev Vec3R := EuclideanSpace ℝ (Fin 3)

/-- Squared Euclidean norm `|k|²` of `k ∈ ℤ³`. -/
def freqNormSq (k : Freq) : ℝ :=
  ∑ i : Fin 3, ((k i : ℝ) ^ 2)

/-- Euclidean norm `|k|` of `k ∈ ℤ³`. -/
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

/-- Integer wavevector embedded in `ℂ³`. -/
def freqToVec3C (k : Freq) : Vec3C :=
  WithLp.toLp 2 (fun i : Fin 3 => (k i : ℂ))

/-- Integer wavevector embedded in `ℝ³`. -/
def freqToVec3R (k : Freq) : Vec3R :=
  WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ))

/-- Real, mean-zero, divergence-free periodic distribution on `𝕋³ = ℝ³/ℤ³` represented by its
Fourier coefficients `k ↦ f̂(k) ∈ ℂ³` (`f̂(-k) = conj(f̂(k))`, `f̂(0) = 0`, `k · f̂(k) = 0`). -/
structure RawSolenoidalField where
  /-- Fourier coefficient `f̂(k)` at wavevector `k ∈ ℤ³`. -/
  hat : Freq → Vec3C
  /-- Reality condition `f̂(-k) = conj(f̂(k))`. -/
  real_symm : ∀ k : Freq, hat (-k) = conjVec (hat k)
  /-- Zero spatial mean `f̂(0) = 0`. -/
  mean_zero : hat 0 = 0
  /-- Incompressibility `k · f̂(k) = 0`. -/
  div_free : ∀ k : Freq, kDot k (hat k) = 0

/-- Real, mean-zero, divergence-free periodic fields in the Wiener algebra `A(𝕋³)`,
characterized by absolute summability `∑_k |û(k)| < ∞`. -/
structure WienerField extends RawSolenoidalField where
  /-- Absolute summability `∑_k |û(k)| < ∞`. -/
  summable_norm : Summable (fun k : Freq => ‖hat k‖)

/-- Wiener-algebra distance `‖u - v‖_A = ∑_{k ∈ ℤ³} |û(k) - v̂(k)|`. -/
noncomputable def wienerDist (u v : WienerField) : ℝ :=
  ∑' k : Freq, ‖u.hat k - v.hat k‖

/-- Real smooth divergence-free mean-zero vector fields `𝒱` on `𝕋³`, characterized by rapid
Fourier decay `(1 + |k|)^m |v̂(k)| ∈ ℓ¹(ℤ³)` for every `m ∈ ℕ`. -/
structure SmoothField extends WienerField where
  /-- Rapid Fourier decay for every polynomial order `m`. -/
  rapid_decay : ∀ m : ℕ, Summable (fun k : Freq => (1 + freqNorm k) ^ m * ‖hat k‖)

/-- The `m`-th smooth Fréchet seminorm distance `∑_k (1 + |k|)^m |û(k) - v̂(k)|` on `𝒱`. -/
noncomputable def smoothDist (m : ℕ) (u v : SmoothField) : ℝ :=
  ∑' k : Freq, (1 + freqNorm k) ^ m * ‖u.hat k - v.hat k‖

/-- Continuity of a parameterized family `λ ↦ V_λ ∈ 𝒱` in the smooth Fréchet topology generated
by the seminorms `smoothDist m` (`m ∈ ℕ`). -/
def IsSmoothContinuous {Λ : Type*} [TopologicalSpace Λ] (V : Λ → SmoothField) : Prop :=
  ∀ m : ℕ, ∀ lam₀ : Λ, ∀ ε : ℝ, 0 < ε →
    ∃ U ∈ nhds lam₀, ∀ lam ∈ U, smoothDist m (V lam) (V lam₀) < ε

/-- `H¹(𝕋³)` distance `‖u - v‖_{H¹} = (∑_k (1 + (2π|k|)²) |û(k) - v̂(k)|²)^{1/2}`. -/
noncomputable def h1Dist (u v : RawSolenoidalField) : ℝ :=
  Real.sqrt (∑' k : Freq, (1 + (2 * Real.pi * freqNorm k) ^ 2) * ‖u.hat k - v.hat k‖ ^ 2)

/-- A field is a trigonometric polynomial iff its Fourier support is finite. -/
def IsTrigPoly (v : RawSolenoidalField) : Prop :=
  (Function.support v.hat).Finite

/-- Agreement of two fields on a finite set `F ⊂ ℤ³` of Fourier modes. -/
def MatchesOn (F : Finset Freq) (u b : RawSolenoidalField) : Prop :=
  ∀ k ∈ F, u.hat k = b.hat k

/-- Smooth even Littlewood–Paley dyadic partition of unity `φ : ℝ³ → [0, 1]` supported in the
annulus `1/2 ≤ |ξ| ≤ 2` and satisfying `∑_{j ∈ ℤ} φ(2^{-j} ξ) = 1` for all `ξ ≠ 0`. -/
structure DyadicPartition where
  /-- Smooth dyadic cutoff symbol `φ`. -/
  φ : Vec3R → ℝ
  /-- Smoothness `φ ∈ C^∞(ℝ³)`. -/
  smooth : ContDiff ℝ ∞ φ
  /-- Evenness `φ(-ξ) = φ(ξ)`. -/
  even : ∀ ξ : Vec3R, φ (-ξ) = φ ξ
  /-- Nonnegativity. -/
  nonneg : ∀ ξ : Vec3R, 0 ≤ φ ξ
  /-- Upper bound by `1`. -/
  le_one : ∀ ξ : Vec3R, φ ξ ≤ 1
  /-- Annular support `1/2 ≤ ‖ξ‖ ≤ 2`. -/
  support_annulus : ∀ ξ : Vec3R, φ ξ ≠ 0 → (1 / 2 : ℝ) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2
  /-- Partition of unity for all nonzero `ξ`. -/
  partition_unity : ∀ ξ : Vec3R, ξ ≠ 0 → ∑' j : ℤ, φ ((2 : ℝ) ^ (-j) • ξ) = 1

/-- Weighted dyadic amplitude `d_j(u - v) = 2^{-j} ‖Δ_j(u - v)‖_∞` of a difference `u - v`. -/
noncomputable def dyadicAmpDiff (P : DyadicPartition) (u v : RawSolenoidalField) (j : ℤ) : ℝ :=
  (2 : ℝ) ^ (-j) * sSup (Set.range (fun x : Fin 3 → ℝ =>
    ‖∑' k : Freq, Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
      ((P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) : ℂ) • (u.hat k - v.hat k))‖))

/-- Critical Besov distance `‖u - v‖_{\dot B^{-1}_{∞,q}} = ‖(d_j(u - v))_{j ∈ ℤ}‖_{ℓ^q}` for
`q : ENNReal` (`q = ⊤` is `ℓ^∞`). -/
noncomputable def besovQDist (P : DyadicPartition) (q : ENNReal)
    (u v : RawSolenoidalField) : ℝ :=
  ellQSeqNorm q (dyadicAmpDiff P u v)

/-- Orthogonal Leray projection `ℙ_k : ℂ³ → ℂ³` onto `k^⊥` for `k ≠ 0`, and `0` at `k = 0`. -/
noncomputable def lerayProj (k : Freq) (v : Vec3C) : Vec3C :=
  if k = 0 then 0 else v - (kDot k v / (freqNormSq k : ℂ)) • freqToVec3C k

/-- Heat semigroup action on Fourier mode `k`: `e^{-4π²|k|² t} v̂(k)`. -/
noncomputable def heatHat (t : ℝ) (v : WienerField) (k : Freq) : Vec3C :=
  (Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) : ℂ) • v.hat k

/-- Fourier coefficient of `div(f ⊗ g)` for solenoidal `g`:
`2πi ∑_{p ∈ ℤ³} (k · ĝ(k - p)) f̂(p)`. -/
noncomputable def divTensorHat (f g : WienerField) (k : Freq) : Vec3C :=
  (2 * Real.pi * Complex.I) • ∑' p : Freq, (kDot k (g.hat (k - p))) • f.hat p

/-- Signed bilinear Duhamel operator `ℬ(f, g)(t)` on Fourier mode `k`:
`- ∫_0^t e^{-4π²|k|² (t - s)} ℙ_k (div(f(s) ⊗ g(s)))^(k) ds`. -/
noncomputable def duhamelHat (f g : ℝ → WienerField) (t : ℝ) (k : Freq) : Vec3C :=
  -(∫ s in (0 : ℝ)..t,
    (Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) •
      lerayProj k (divTensorHat (f s) (g s) k))

/-- Concrete mild solution of the unforced 3D periodic incompressible Navier–Stokes equations
on `[0, T]` in `C([0, T]; A(𝕋³))` with initial datum `u0`. -/
def IsMildSolOn (u0 : WienerField) (T : ℝ) (u : ℝ → WienerField) : Prop :=
  0 ≤ T ∧
  (∀ t₀ ∈ Set.Icc (0 : ℝ) T, ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, |t - t₀| < δ → wienerDist (u t) (u t₀) < ε) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : Freq,
    (u t).hat k = heatHat t u0 k + duhamelHat u u t k)

/-- Concrete smooth solution of the unforced 3D periodic incompressible Navier–Stokes equations
on `[0, T]` in `C([0, T]; 𝒱)`, continuous in every smooth Fréchet seminorm `smoothDist m`. -/
def IsSmoothSolOn (u0 : SmoothField) (T : ℝ) (u : ℝ → SmoothField) : Prop :=
  IsMildSolOn u0.toWienerField T (fun t => (u t).toWienerField) ∧
  (∀ m : ℕ, ∀ t₀ ∈ Set.Icc (0 : ℝ) T, ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, |t - t₀| < δ → smoothDist m (u t) (u t₀) < ε)

/-- Maximal smooth lifespan `T_*(u0) ∈ [0, ∞]` of `u0 ∈ 𝒱`, defined as the supremum of times
`T ≥ 0` admitting a smooth solution `IsSmoothSolOn u0 T u` on `[0, T]`. -/
noncomputable def lifespan (u0 : SmoothField) : ENNReal :=
  ⨆ (T : ℝ) (_ : ∃ u : ℝ → SmoothField, IsSmoothSolOn u0 T u), ENNReal.ofReal T

private def RawSolenoidalField.toInternal (v : RawSolenoidalField) :
    CriticalBesovNS.RawSolenoidalField where
  hat := v.hat
  real_symm := v.real_symm
  mean_zero := v.mean_zero
  div_free := v.div_free

private def RawSolenoidalField.ofInternal (v : CriticalBesovNS.RawSolenoidalField) :
    RawSolenoidalField where
  hat := v.hat
  real_symm := v.real_symm
  mean_zero := v.mean_zero
  div_free := v.div_free

private def WienerField.toInternal (v : WienerField) : CriticalBesovNS.WienerField where
  toRawSolenoidalField := v.toRawSolenoidalField.toInternal
  summable_norm := v.summable_norm

private def WienerField.ofInternal (v : CriticalBesovNS.WienerField) : WienerField where
  toRawSolenoidalField := RawSolenoidalField.ofInternal v.toRawSolenoidalField
  summable_norm := v.summable_norm

private def SmoothField.toInternal (v : SmoothField) : CriticalBesovNS.SmoothField where
  toWienerField := v.toWienerField.toInternal
  rapid_decay := v.rapid_decay

private def SmoothField.ofInternal (v : CriticalBesovNS.SmoothField) : SmoothField where
  toWienerField := WienerField.ofInternal v.toWienerField
  rapid_decay := v.rapid_decay

private def DyadicPartition.toInternal (P : DyadicPartition) : CriticalBesovNS.DyadicPartition where
  φ := P.φ
  smooth := P.smooth
  even := P.even
  nonneg := P.nonneg
  le_one := P.le_one
  support_annulus := P.support_annulus
  partition_unity := P.partition_unity

private lemma exists_smoothSol_iff (u0 : CriticalBesovNS.SmoothField) (T : ℝ) :
    (∃ u : ℝ → SmoothField, IsSmoothSolOn (SmoothField.ofInternal u0) T u) ↔
      (∃ u : ℝ → CriticalBesovNS.SmoothField, CriticalBesovNS.IsSmoothSolOn u0 T u) := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨fun t => (u t).toInternal, hu⟩
  · rintro ⟨u, hu⟩
    exact ⟨fun t => SmoothField.ofInternal (u t), hu⟩

private lemma lifespan_ofInternal (u0 : CriticalBesovNS.SmoothField) :
    lifespan (SmoothField.ofInternal u0) = CriticalBesovNS.lifespan u0 := by
  unfold lifespan CriticalBesovNS.lifespan
  refine iSup_congr fun T => ?_
  exact iSup_congr_Prop (exists_smoothSol_iff u0 T) (fun _ => rfl)

/-- **Theorem 1.2** (Unconditional uniform continuous `H¹` steering over compact metric families
in `Ḃ^{-1}_{∞,q}(𝕋³)` for `2 < q ≤ ∞`):
Both alternatives are stated as a conjunction. Each alternative produces a single common time
`0 < s < τ` and a smooth-Fréchet-continuous family `u0 : Λ → SmoothField` (each alternative may
use its own time and initial data) with `s < T_*(u0 lam)`, matching `b` on `F`, within `ε` of `b`
in `Ḃ^{-1}_{∞,q}`, and steering within `δ` of `V lam` in `H¹` at time `s`:
1. One finite set `S_supp` disjoint from `F` contains all perturbation supports `u0 lam - b`
   (individual supports may differ).
2. The initial fields `u0 lam` themselves are all trigonometric polynomials. -/
theorem thm_1_2_uniform_steering
    (P : DyadicPartition) (q : ENNReal) (hq : 2 < q)
    (b : SmoothField)
    {Λ : Type*} [MetricSpace Λ] [CompactSpace Λ]
    (V : Λ → SmoothField) (hV : IsSmoothContinuous V)
    (ε δ τ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hτ : 0 < τ)
    (F : Finset Freq) :
    (∃ (s : ℝ) (S_supp : Finset Freq) (u0 : Λ → SmoothField),
      0 < s ∧ s < τ ∧ Disjoint S_supp F ∧ IsSmoothContinuous u0 ∧
      ∀ lam : Λ,
        ENNReal.ofReal s < lifespan (u0 lam) ∧
        MatchesOn F (u0 lam).toRawSolenoidalField b.toRawSolenoidalField ∧
        (∀ k : Freq, (u0 lam).hat k ≠ b.hat k → k ∈ S_supp) ∧
        besovQDist P q (u0 lam).toRawSolenoidalField b.toRawSolenoidalField < ε ∧
        ∃ u : ℝ → SmoothField, IsSmoothSolOn (u0 lam) s u ∧
          h1Dist (u s).toRawSolenoidalField (V lam).toRawSolenoidalField < δ) ∧
    (∃ (s : ℝ) (u0 : Λ → SmoothField),
      0 < s ∧ s < τ ∧ IsSmoothContinuous u0 ∧
      ∀ lam : Λ,
        IsTrigPoly (u0 lam).toRawSolenoidalField ∧
        ENNReal.ofReal s < lifespan (u0 lam) ∧
        MatchesOn F (u0 lam).toRawSolenoidalField b.toRawSolenoidalField ∧
        besovQDist P q (u0 lam).toRawSolenoidalField b.toRawSolenoidalField < ε ∧
        ∃ u : ℝ → SmoothField, IsSmoothSolOn (u0 lam) s u ∧
          h1Dist (u s).toRawSolenoidalField (V lam).toRawSolenoidalField < δ) := by
  have hmain := CriticalBesovNS.thm_1_2_uniform_steering
    P.toInternal q hq b.toInternal (fun lam => (V lam).toInternal) hV ε δ τ hε hδ hτ F
  rcases hmain with ⟨⟨s₁, S_supp, u0₁, hs₁_pos, hs₁_lt, hdisj, hu0₁_cont, h1⟩,
    ⟨s₂, u0₂, hs₂_pos, hs₂_lt, hu0₂_cont, h2⟩⟩
  refine ⟨⟨s₁, S_supp, fun lam => SmoothField.ofInternal (u0₁ lam),
      hs₁_pos, hs₁_lt, hdisj, hu0₁_cont, fun lam => ?_⟩,
    ⟨s₂, fun lam => SmoothField.ofInternal (u0₂ lam),
      hs₂_pos, hs₂_lt, hu0₂_cont, fun lam => ?_⟩⟩
  · rcases h1 lam with ⟨hlife, hmatch, hsupp, hbesov, u, husol, hh1⟩
    refine ⟨?_, hmatch, hsupp, hbesov, fun t => SmoothField.ofInternal (u t), husol, hh1⟩
    simpa [lifespan_ofInternal] using hlife
  · rcases h2 lam with ⟨htrig, hlife, hmatch, hbesov, u, husol, hh1⟩
    refine ⟨htrig, ?_, hmatch, hbesov, fun t => SmoothField.ofInternal (u t), husol, hh1⟩
    simpa [lifespan_ofInternal] using hlife

end CriticalBesovNS.Registry
