-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalBesovNS.Defs.SequenceNorms
public import CriticalBesovNS.Defs.FourierTorus
public import CriticalBesovNS.Defs.NavierStokesFlow
public import CriticalBesovNS.Defs.ExternalInputs
import CriticalBesovNS.Proofs.SmoothFlow
import CriticalBesovNS.Proofs.SequenceNorms
import CriticalBesovNS.Proofs.Landing
import CriticalBesovNS.Proofs.PulseLemma
import CriticalBesovNS.Proofs.Steering
import CriticalBesovNS.Proofs.PrescribedBlowup

@[expose] public section

namespace CriticalBesovNS

open scoped BigOperators

/-! ## Paper Statements (Theorems 1.1, 1.2, Lemmas 2.1, 4.1, Section 3.1 & extensions) -/

/-- Total boundedness in the Wiener algebra `(A, ‖·‖_A)`: every compact subset of `A` satisfies this
condition, and it suffices for the uniform strong continuity of the heat semigroup in Lemma 2.1. -/
def IsWienerTotallyBounded (K : Set WienerField) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ S : Finset WienerField,
    (∀ w ∈ S, w ∈ K) ∧ ∀ v ∈ K, ∃ w ∈ S, wienerDist v w < ε

/-- **Lemma 2.1** (A pair of high frequencies produces one prescribed mode):
There exists an absolute constant `η > 0` such that for any admissible pulse triple `(k, e, n)`,
any totally bounded (in particular, compact) family `K` of real mean-zero divergence-free fields in
the Wiener algebra `A`, and any `ε > 0`, there is `N₀` such that for all `N ≥ N₀`, all
`|a| + |b| + |c| ≤ η`, and all `v ∈ K`, the mild solution `u_N` from datum `v + h_N` exists on
`[0, t_N]` (`t_N = 2 M^{-2} log M`) and satisfies `‖u_N(t_N) - v - D‖_A < ε`. -/
theorem lem_2_1_pulse :
    ∃ η : ℝ, 0 < η ∧
      ∀ (k : Freq) (e : Vec3R) (n : Freq), IsPulseTriple k e n →
      ∀ (K : Set WienerField), IsWienerTotallyBounded K →
      ∀ ε : ℝ, 0 < ε →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ (a b c : ℝ), |a| + |b| + |c| ≤ η →
          ∀ v ∈ K,
            ∃ (u0 : WienerField) (u : ℝ → WienerField),
              (∀ ℓ : Freq, u0.hat ℓ = v.hat ℓ + pulseDataHat k n e N a b c ℓ) ∧
              IsMildSolOn u0 (pulseTime n N) u ∧
              (∑' ℓ : Freq, ‖(u (pulseTime n N)).hat ℓ -
                (v.hat ℓ + pulseOutputHat k e a b c ℓ)‖) < ε := by
  exact lem_2_1_pulse_proof

/-- **Section 3.1** (Smooth-mild equivalence, endpoint `H¹` regularity, and extension past `[0, T]`):
For every smooth datum `u0 ∈ 𝒱`:
(1) `0 < T_*(u0)` (local smooth existence);
(2) every continuous Wiener mild solution `u` on `[0, T]` lifts uniquely to a smooth solution
`u_sm` on `[0, T]` (`IsSmoothSolOn u0 T u_sm`) with summable `H¹` series at every `t ∈ [0, T]`,
and extends strictly past `T` to `[0, T + δ]` for some `δ > 0` (so `ENNReal.ofReal T < lifespan u0`);
(3) smooth solutions on `[0, T]` with the same datum are unique. -/
theorem thm_3_1_smooth_mild_equivalence (u0 : SmoothField) :
    0 < lifespan u0 ∧
    (∀ (T : ℝ) (u : ℝ → WienerField), IsMildSolOn u0.toWienerField T u →
      ∃ (δ : ℝ) (u_sm : ℝ → SmoothField),
        0 < δ ∧
        IsSmoothSolOn u0 (T + δ) u_sm ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, (u_sm t).toWienerField = u t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T,
          Summable (fun k : Freq => (1 + (2 * Real.pi * freqNorm k) ^ 2) * ‖(u_sm t).hat k‖ ^ 2)) ∧
        ENNReal.ofReal T < lifespan u0) ∧
    (∀ (T : ℝ) (u₁ u₂ : ℝ → SmoothField),
      IsSmoothSolOn u0 T u₁ → IsSmoothSolOn u0 T u₂ →
      ∀ t ∈ Set.Icc (0 : ℝ) T, u₁ t = u₂ t) := by
  exact thm_3_1_smooth_mild_equivalence_proof u0

/-- **Theorem 1.2** (Unconditional uniform continuous `H¹` steering over compact families in
`Ḃ^{-1}_{∞,q}`, `2 < q ≤ ∞`):
Both variants from the statement:
(1) `u_{0,λ} - b` is a trigonometric polynomial with frequencies in a common finite set `S_supp`
disjoint from `F`;
(2) `u_{0,λ}` themselves are all trigonometric polynomials preserving `F`. -/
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
  exact thm_1_2_uniform_steering_of lem_2_1_pulse_proof P q hq b V hV ε δ τ hε hδ hτ F

/-- **Section 1.1 & Section 3.3 extension of Theorem 1.2**:
Uniform continuous `H¹` steering for any symmetric sequence norm `X` failing the square-sum
criterion (Eq. (2)), together with the Galilean reduction for any common nonzero mean `m ∈ ℝ³`
(`u(t, x) = m + v(t, x - m t)`). -/
theorem thm_1_2_uniform_steering_symm_and_mean
    (P : DyadicPartition) (X : SymmetricSeqNorm) (hX : ¬ ControlsL2 X)
    (b : SmoothField)
    {Λ : Type*} [MetricSpace Λ] [CompactSpace Λ]
    (V : Λ → SmoothField) (hV : IsSmoothContinuous V)
    (m : Fin 3 → ℝ)
    (ε δ τ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hτ : 0 < τ)
    (F : Finset Freq) :
    (∃ (s : ℝ) (S_supp : Finset Freq) (u0 : Λ → SmoothField),
      0 < s ∧ s < τ ∧ Disjoint S_supp F ∧ IsSmoothContinuous u0 ∧
      ∀ lam : Λ,
        ENNReal.ofReal s < lifespan (u0 lam) ∧
        MatchesOn F (u0 lam).toRawSolenoidalField b.toRawSolenoidalField ∧
        (∀ k : Freq, (u0 lam).hat k ≠ b.hat k → k ∈ S_supp) ∧
        besovXDist P X (u0 lam).toRawSolenoidalField b.toRawSolenoidalField < ε ∧
        ∃ u : ℝ → SmoothField, IsSmoothSolOn (u0 lam) s u ∧
          Real.sqrt (∑' k : Freq, (1 + (2 * Real.pi * freqNorm k) ^ 2) *
            ‖galileanShiftHat m s (u s).toRawSolenoidalField k - (V lam).hat k‖ ^ 2) < δ) ∧
    (∃ (s : ℝ) (u0 : Λ → SmoothField),
      0 < s ∧ s < τ ∧ IsSmoothContinuous u0 ∧
      ∀ lam : Λ,
        IsTrigPoly (u0 lam).toRawSolenoidalField ∧
        ENNReal.ofReal s < lifespan (u0 lam) ∧
        MatchesOn F (u0 lam).toRawSolenoidalField b.toRawSolenoidalField ∧
        besovXDist P X (u0 lam).toRawSolenoidalField b.toRawSolenoidalField < ε ∧
        ∃ u : ℝ → SmoothField, IsSmoothSolOn (u0 lam) s u ∧
          Real.sqrt (∑' k : Freq, (1 + (2 * Real.pi * freqNorm k) ^ 2) *
            ‖galileanShiftHat m s (u s).toRawSolenoidalField k - (V lam).hat k‖ ^ 2) < δ) := by
  exact thm_1_2_uniform_steering_symm_and_mean_of lem_2_1_pulse_proof P X hX b V hV m ε δ τ hε hδ hτ F

/-- **Theorem 1.1(a)** (Unconditional global smooth density in `Ḃ^{-1}_{∞,q}`, `2 < q ≤ ∞`):
For any `b ∈ 𝒱`, `ε > 0`, and finite `F ⊂ ℤ³`, there exists a trigonometric polynomial datum
`u0 ∈ 𝒱` with `‖u0 - b‖_{\dot B^{-1}_{∞,q}} < ε`, `û0|_F = b̂|_F`, and `T_*(u0) = ∞`. -/
theorem thm_1_1a_global_density
    (P : DyadicPartition) (hKT : KochTataruJaswalInput P)
    (q : ENNReal) (hq : 2 < q)
    (b : SmoothField) (ε : ℝ) (hε : 0 < ε) (F : Finset Freq) :
    ∃ u0 : SmoothField,
      IsTrigPoly u0.toRawSolenoidalField ∧
      besovQDist P q u0.toRawSolenoidalField b.toRawSolenoidalField < ε ∧
      MatchesOn F u0.toRawSolenoidalField b.toRawSolenoidalField ∧
      lifespan u0 = ⊤ := by
  exact thm_1_1a_global_density_of lem_2_1_pulse_proof P hKT q hq b ε hε F

/-- **Section 1.1 / Theorem 1.1(a) (Symmetric sequence norm extension)**:
Unconditional global smooth density for any symmetric sequence norm `X` failing the square-sum
criterion `ControlsL2 X` (Eq. (2)). -/
theorem thm_1_1a_global_density_symm
    (P : DyadicPartition) (hKT : KochTataruJaswalInput P)
    (X : SymmetricSeqNorm) (hX : ¬ ControlsL2 X)
    (b : SmoothField) (ε : ℝ) (hε : 0 < ε) (F : Finset Freq) :
    ∃ u0 : SmoothField,
      IsTrigPoly u0.toRawSolenoidalField ∧
      besovXDist P X u0.toRawSolenoidalField b.toRawSolenoidalField < ε ∧
      MatchesOn F u0.toRawSolenoidalField b.toRawSolenoidalField ∧
      lifespan u0 = ⊤ := by
  exact thm_1_1a_global_density_symm_of lem_2_1_pulse_proof P hKT X hX b ε hε F

/-- **Section 1 (Unconditional density extensions for global smooth data)**:
(1) For finite `2 < q < ∞` (with a dyadic partition having uniformly bounded multiplier norm),
smooth trigonometric polynomial data yielding global smooth solutions are dense in the whole
mean-zero solenoidal Besov space `Ḃ^{-1}_{∞,q}`.
(2) For `q = ∞`, smooth trigonometric polynomial data yielding global smooth solutions are dense
in the `Ḃ^{-1}_{∞,∞}` norm closure of smooth mean-zero solenoidal fields `𝒱`. -/
theorem thm_1_1a_density_extensions
    (P : DyadicPartition) (hKT : KochTataruJaswalInput P) :
    (HasUniformMultiplierBound P →
      ∀ (q : ENNReal), 2 < q → q ≠ ⊤ →
      ∀ (f : RawSolenoidalField), InBesovQ P q f →
      ∀ ε : ℝ, 0 < ε →
        ∃ u0 : SmoothField,
          IsTrigPoly u0.toRawSolenoidalField ∧
          besovQDist P q u0.toRawSolenoidalField f < ε ∧
          lifespan u0 = ⊤) ∧
    (∀ (f : RawSolenoidalField), InSmoothClosureInfty P f →
      ∀ ε : ℝ, 0 < ε →
        ∃ u0 : SmoothField,
          IsTrigPoly u0.toRawSolenoidalField ∧
          besovQDist P ⊤ u0.toRawSolenoidalField f < ε ∧
          lifespan u0 = ⊤) := by
  exact thm_1_1a_density_extensions_of lem_2_1_pulse_proof P hKT

/-- **Section 1.1 (Unconditional square-sum criterion for `ℓ^q`)**:
For every `1 ≤ q ≤ ∞`, `ellQVal q` defines a symmetric sequence norm satisfying the square-sum
control inequality `ControlsL2` (Eq. (2)) if and only if `q ≤ 2` (so failure is equivalent to
`2 < q ≤ ∞`). Pure Mathlib theorem with zero external hypotheses. -/
theorem thm_1_1c_ellq_criterion (q : ENNReal) (hq : 1 ≤ q) :
    ∃ X : SymmetricSeqNorm,
      (∀ z : ℤ →₀ ℝ, X.norm z = ellQVal q z) ∧
      (ControlsL2 X ↔ q ≤ 2) := by
  exact thm_1_1c_ellq_criterion_proof q hq

/-- **Theorem 1.1(c) & Section 1.1** (Sharpness at `q = 2` and regular-side global regularity
and pre-lifespan stability):
(1) For any symmetric sequence norm `X` satisfying `ControlsL2 X`, all sufficiently small smooth
data in `ℬ_X` are global (`T_*(u0) = ∞`), and smooth lifespans are stable up to any `τ < T_*(b)`
under sufficiently small `ℬ_X` perturbations.
(2) In particular, for `1 ≤ q ≤ 2`, all sufficiently small smooth data in `Ḃ^{-1}_{∞,q}` have
`T_*(u0) = ∞`. -/
theorem thm_1_1c_regular_threshold
    (P : DyadicPartition) (hKT : KochTataruJaswalInput P) :
    (∀ X : SymmetricSeqNorm, ControlsL2 X →
      (∃ δ : ℝ, 0 < δ ∧
        ∀ u0 : SmoothField, besovXNorm P X u0.toRawSolenoidalField < δ → lifespan u0 = ⊤) ∧
      (∀ (b : SmoothField) (τ : ℝ), 0 ≤ τ → ENNReal.ofReal τ < lifespan b →
        ∃ δ : ℝ, 0 < δ ∧ ∀ a : SmoothField,
          besovXDist P X a.toRawSolenoidalField b.toRawSolenoidalField < δ →
            ENNReal.ofReal τ < lifespan a)) ∧
    (∀ q : ENNReal, 1 ≤ q → q ≤ 2 →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ u0 : SmoothField, besovQNorm P q u0.toRawSolenoidalField < δ → lifespan u0 = ⊤) := by
  exact thm_1_1c_regular_threshold_proof P hKT

/-- **Lemma 4.1** (Continuous Lipschitz choice of finite-dimensional correction, **EXPLICITLY
CONDITIONAL** on the Section 4 Alpöge--Buckmaster profile hypothesis `prof` and AB Sections 2--6
analytic package):
There exist `L₀ ≥ L_min`, `ε₀ > 0`, `C₀ > 0`, and positive blow-up constants `c, C` (independent of
`L` and `χ`) such that for every `L ≥ L₀` there is a Lipschitz map `Γ_L : {χ ∈ X_L : ‖χ‖ ≤ ε₀} →
{a ∈ E : ‖a‖ ≤ C₀}` (with Lipschitz constant `2 C_R + 1`) and a continuous solution
`U_χ(t) = U^a_L(t) + z_χ(t)` on `[0, 1)` satisfying the actual mild equation with datum
`A_L + χ + Π_L (Γ_L χ)` and uniform two-sided blow-up bounds
`c (1 - t)^{-1/4} ≤ ‖U_χ(t)‖_{X_L} ≤ C (1 - t)^{-1/4}` for all `0 ≤ t < 1`.
Moreover, for every smooth perturbation `χ_sm ∈ 𝒱` with `‖𝒟_L⁻¹ χ_sm‖_{X_L} ≤ ε₀`, the corrected
smooth datum `v₀ = 𝒟_L(A_L + 𝒟_L⁻¹ χ_sm + Π_L Γ_L(𝒟_L⁻¹ χ_sm)) ∈ 𝒱` yields a smooth solution on
`[0, L^{-2})` with `‖∇u(t)‖₂ = L^{1/2} ‖U_χ(L² t)‖_{X_L}`. -/
theorem lem_4_1_continuous_correction
    (prof : AlpoegeBuckmasterProfileHypothesis)
    (hAB : AlpoegeBuckmasterAnalyticInput prof) :
    ∃ (L₀ ε₀ C₀ c C : ℝ) (hL₀ : hAB.L_min ≤ L₀),
      0 < ε₀ ∧ 0 < C₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ (L : ℝ) (hL : L₀ ≤ L),
        ∃ (Γ_L : hAB.XL L → hAB.E)
          (z_of : hAB.XL L → WeightedCurve (hAB.XL L) hAB.κ),
          (∀ χ : hAB.XL L, ‖χ‖ ≤ ε₀ → ‖Γ_L χ‖ ≤ C₀) ∧
          (∀ χ₁ χ₂ : hAB.XL L, ‖χ₁‖ ≤ ε₀ → ‖χ₂‖ ≤ ε₀ →
            ‖Γ_L χ₁ - Γ_L χ₂‖ ≤ (2 * hAB.C_R + 1) * ‖χ₁ - χ₂‖) ∧
          (∀ χ : hAB.XL L, ‖χ‖ ≤ ε₀ →
            let U : ℝ → hAB.XL L := fun t => hAB.U_a L (le_trans hL₀ hL) t + (z_of χ).val t
            ContinuousOn U (Set.Ico (0 : ℝ) 1) ∧
            (∀ t ∈ Set.Ico (0 : ℝ) 1,
              U t = (hAB.H_L L (le_trans hL₀ hL)
                (hAB.U_a L (le_trans hL₀ hL) 0 + χ +
                  hAB.Pi_L L (le_trans hL₀ hL) (Γ_L χ))).val t +
                hAB.B_L_path L (le_trans hL₀ hL) U U t) ∧
            (∀ t ∈ Set.Ico (0 : ℝ) 1,
              c * (1 - t) ^ (-(1 / 4 : ℝ)) ≤ ‖U t‖ ∧
              ‖U t‖ ≤ C * (1 - t) ^ (-(1 / 4 : ℝ)))) ∧
          (∀ (χ_sm v₀ : SmoothField),
            let χ := hAB.invRescale L (le_trans hL₀ hL) χ_sm
            ‖χ‖ ≤ ε₀ →
            (∀ k : Freq, v₀.hat k =
              (hAB.baseRescaled L (le_trans hL₀ hL)).hat k + χ_sm.hat k +
                (hAB.corrRescaled L (le_trans hL₀ hL) (Γ_L χ)).hat k) →
            ∀ t : ℝ, 0 ≤ t → t < L ^ (-2 : ℝ) →
              ∃ u : ℝ → SmoothField,
                IsSmoothSolOn v₀ t u ∧
                gradL2Norm (u t).toRawSolenoidalField =
                  L ^ ((1 : ℝ) / 2) *
                    ‖hAB.U_a L (le_trans hL₀ hL) (L ^ 2 * t) + (z_of χ).val (L ^ 2 * t)‖) := by
  exact lem_4_1_continuous_correction_proof prof hAB

/-- **Theorem 1.1(b)** (Prescribed short smooth lifespan and blow-up rate in `Ḃ^{-1}_{∞,q}`,
`2 < q ≤ ∞`, **EXPLICITLY CONDITIONAL** on the Section 4 Alpöge--Buckmaster profile hypothesis
`prof`, the AB Sections 2--6 analytic construction `hAB`, and Brouwer's fixed-point theorem):
There exist `T₀ > 0` and positive constants `c, C` depending ONLY on the profile construction
(uniform over all dyadic partitions `P`, exponents `2 < q ≤ ∞`, backgrounds `b ∈ 𝒱`, tolerances
`ε > 0`, finite mode sets `F`, and prescribed times `0 < T < T₀`) such that there is a
trigonometric polynomial datum `u0 ∈ 𝒱` with `‖u0 - b‖_{\dot B^{-1}_{∞,q}} < ε`,
`û0|_F = b̂|_F`, maximal smooth lifespan `T_*(u0) = T`, and two-sided gradient blow-up rate
`c (T - t)^{-1/4} ≤ ‖∇u(t)‖₂ ≤ C (T - t)^{-1/4}` near `T`. -/
theorem thm_1_1b_prescribed_lifespan
    (prof : AlpoegeBuckmasterProfileHypothesis)
    (hAB : AlpoegeBuckmasterAnalyticInput prof)
    (hBrouwer : BrouwerFixedPointInput)
    (hFourier : SmoothCompactFourierInput) :
    ∃ (T₀ c C : ℝ), 0 < T₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ (P : DyadicPartition) (q : ENNReal), 2 < q →
      ∀ (b : SmoothField) (ε : ℝ), 0 < ε →
      ∀ (F : Finset Freq) (T : ℝ), 0 < T → T < T₀ →
        ∃ u0 : SmoothField,
          IsTrigPoly u0.toRawSolenoidalField ∧
          besovQDist P q u0.toRawSolenoidalField b.toRawSolenoidalField < ε ∧
          MatchesOn F u0.toRawSolenoidalField b.toRawSolenoidalField ∧
          lifespan u0 = ENNReal.ofReal T ∧
          ∃ s ∈ Set.Ioo (0 : ℝ) T,
            ∀ t ∈ Set.Ico s T, ∃ u : ℝ → SmoothField, IsSmoothSolOn u0 t u ∧
              c * (T - t) ^ (-(1 / 4 : ℝ)) ≤ gradL2Norm (u t).toRawSolenoidalField ∧
              gradL2Norm (u t).toRawSolenoidalField ≤ C * (T - t) ^ (-(1 / 4 : ℝ)) := by
  exact thm_1_1b_prescribed_lifespan_of
    (fun P X hX b {_} _ _ V hV ε δ τ hε hδ hτ F =>
      steering_variant2_zero_mean_of lem_2_1_pulse_proof P X hX b V hV ε δ τ hε hδ hτ F)
    prof hAB hBrouwer hFourier

/-- **Section 4.2 / Theorem 1.1(b) (Symmetric sequence norm extension, EXPLICITLY CONDITIONAL
on the Section 4 Alpöge--Buckmaster profile hypothesis `prof`)**:
Prescribed short smooth lifespan `T_*(u0) = T` and gradient blow-up rate `(T - t)^{-1/4}` for
any symmetric sequence norm `X` failing the square-sum criterion `ControlsL2 X` (Eq. (2)),
with `T₀, c, C` depending only on the profile construction. -/
theorem thm_1_1b_prescribed_lifespan_symm
    (prof : AlpoegeBuckmasterProfileHypothesis)
    (hAB : AlpoegeBuckmasterAnalyticInput prof)
    (hBrouwer : BrouwerFixedPointInput)
    (hFourier : SmoothCompactFourierInput) :
    ∃ (T₀ c C : ℝ), 0 < T₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ (P : DyadicPartition) (X : SymmetricSeqNorm), ¬ ControlsL2 X →
      ∀ (b : SmoothField) (ε : ℝ), 0 < ε →
      ∀ (F : Finset Freq) (T : ℝ), 0 < T → T < T₀ →
        ∃ u0 : SmoothField,
          IsTrigPoly u0.toRawSolenoidalField ∧
          besovXDist P X u0.toRawSolenoidalField b.toRawSolenoidalField < ε ∧
          MatchesOn F u0.toRawSolenoidalField b.toRawSolenoidalField ∧
          lifespan u0 = ENNReal.ofReal T ∧
          ∃ s ∈ Set.Ioo (0 : ℝ) T,
            ∀ t ∈ Set.Ico s T, ∃ u : ℝ → SmoothField, IsSmoothSolOn u0 t u ∧
              c * (T - t) ^ (-(1 / 4 : ℝ)) ≤ gradL2Norm (u t).toRawSolenoidalField ∧
              gradL2Norm (u t).toRawSolenoidalField ≤ C * (T - t) ^ (-(1 / 4 : ℝ)) := by
  exact thm_1_1b_prescribed_lifespan_symm_of
    (fun P X hX b {_} _ _ V hV ε δ τ hε hδ hτ F =>
      steering_variant2_zero_mean_of lem_2_1_pulse_proof P X hX b V hV ε δ τ hε hδ hτ F)
    prof hAB hBrouwer hFourier

/-- **Section 1 (Profile-conditional density extensions for prescribed short lifespans,
EXPLICITLY CONDITIONAL on `prof`)**:
Given the Section 4 profile `prof`, AB analytic package `hAB`, and Brouwer's fixed-point theorem,
there exist `T₀, c, C > 0` depending only on the profile construction such that for every
`0 < T < T₀`:
(1) for finite `2 < q < ∞` (with a dyadic partition having uniformly bounded multiplier norm),
trigonometric polynomial data with `T_*(u0) = T` and gradient rate `(T - t)^{-1/4}` are dense in
the whole mean-zero solenoidal Besov space `Ḃ^{-1}_{∞,q}`;
(2) for `q = ∞`, such data are dense in the `Ḃ^{-1}_{∞,∞}` norm closure of smooth fields `𝒱`. -/
theorem thm_1_1b_density_extensions
    (prof : AlpoegeBuckmasterProfileHypothesis)
    (hAB : AlpoegeBuckmasterAnalyticInput prof)
    (hBrouwer : BrouwerFixedPointInput)
    (hFourier : SmoothCompactFourierInput) :
    ∃ (T₀ c C : ℝ), 0 < T₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ (P : DyadicPartition) (T : ℝ), 0 < T → T < T₀ →
        (HasUniformMultiplierBound P →
          ∀ (q : ENNReal), 2 < q → q ≠ ⊤ →
          ∀ (f : RawSolenoidalField), InBesovQ P q f →
          ∀ ε : ℝ, 0 < ε →
            ∃ u0 : SmoothField,
              IsTrigPoly u0.toRawSolenoidalField ∧
              besovQDist P q u0.toRawSolenoidalField f < ε ∧
              lifespan u0 = ENNReal.ofReal T ∧
              ∃ s ∈ Set.Ioo (0 : ℝ) T,
                ∀ t ∈ Set.Ico s T, ∃ u : ℝ → SmoothField, IsSmoothSolOn u0 t u ∧
                  c * (T - t) ^ (-(1 / 4 : ℝ)) ≤ gradL2Norm (u t).toRawSolenoidalField ∧
                  gradL2Norm (u t).toRawSolenoidalField ≤ C * (T - t) ^ (-(1 / 4 : ℝ))) ∧
        (∀ (f : RawSolenoidalField), InSmoothClosureInfty P f →
          ∀ ε : ℝ, 0 < ε →
            ∃ u0 : SmoothField,
              IsTrigPoly u0.toRawSolenoidalField ∧
              besovQDist P ⊤ u0.toRawSolenoidalField f < ε ∧
              lifespan u0 = ENNReal.ofReal T ∧
              ∃ s ∈ Set.Ioo (0 : ℝ) T,
                ∀ t ∈ Set.Ico s T, ∃ u : ℝ → SmoothField, IsSmoothSolOn u0 t u ∧
                  c * (T - t) ^ (-(1 / 4 : ℝ)) ≤ gradL2Norm (u t).toRawSolenoidalField ∧
                  gradL2Norm (u t).toRawSolenoidalField ≤ C * (T - t) ^ (-(1 / 4 : ℝ))) := by
  exact thm_1_1b_density_extensions_of
    (fun P X hX b {_} _ _ V hV ε δ τ hε hδ hτ F =>
      steering_variant2_zero_mean_of lem_2_1_pulse_proof P X hX b V hV ε δ τ hε hδ hτ F)
    prof hAB hBrouwer hFourier

/-- Non-vacuity witness: there exists a valid Littlewood--Paley `DyadicPartition` (and hence the
statements above are non-vacuous over `P : DyadicPartition`). -/
theorem nonvacuity_dyadic_partition : Nonempty DyadicPartition := by
  exact nonvacuity_dyadic_partition_proof

end CriticalBesovNS
