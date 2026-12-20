-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalBesovNS.Defs.SequenceNorms
public import CriticalBesovNS.Defs.FourierTorus
public import CriticalBesovNS.Defs.NavierStokesFlow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

namespace CriticalBesovNS

open scoped BigOperators ComplexConjugate
open MeasureTheory intervalIntegral Filter Topology

/-! ## Section 2 & 3: Pulse Algebra, Multiplier & Kernel Bounds, Leray Projection, and Reverse Composition -/

/-! ### 1. Sharp Multiplier & Gevrey-Weight Inequalities (§2 & §3.1) -/

/-- Sharp heat-gradient multiplier bound:
`ρ * exp(-a * ρ²) ≤ (2 * e)^{-1/2} * a^{-1/2}` for `a > 0`, `ρ ≥ 0`. -/
theorem rho_exp_neg_sq_le (a ρ : ℝ) (ha : 0 < a) (hρ : 0 ≤ ρ) :
    ρ * Real.exp (-a * ρ ^ 2) ≤
      (2 * Real.exp 1) ^ (-(1 / 2 : ℝ)) * a ^ (-(1 / 2 : ℝ)) := by
  set u := Real.sqrt (2 * a) * ρ
  have hu : 0 ≤ u := mul_nonneg (Real.sqrt_nonneg _) hρ
  have hu2 : 2 * a * ρ ^ 2 = u ^ 2 := by
    dsimp [u]; rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * a)]
  have h1 : u ^ 2 ≤ Real.exp (u ^ 2 - 1) := by
    linarith [Real.add_one_le_exp (u ^ 2 - 1)]
  have h2 : u ^ 2 * Real.exp 1 ≤ Real.exp (u ^ 2) := by
    rw [Real.exp_sub] at h1
    exact (le_div_iff₀ (Real.exp_pos 1)).mp h1
  have h3 : (u * Real.exp (-(u ^ 2 / 2))) ^ 2 ≤ (Real.exp 1)⁻¹ := by
    have hsq : (u * Real.exp (-(u ^ 2 / 2))) ^ 2 = u ^ 2 * Real.exp (-(u ^ 2)) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    rw [hsq, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
      inv_mul_eq_div, le_div_iff₀ (Real.exp_pos 1)]
    exact h2
  have h4 : u * Real.exp (-(u ^ 2 / 2)) ≤ (Real.exp 1) ^ (-(1 / 2 : ℝ)) := by
    have hsqrt := Real.sqrt_le_sqrt h3
    rw [Real.sqrt_sq (mul_nonneg hu (Real.exp_pos _).le)] at hsqrt
    have hrhs : Real.sqrt (Real.exp 1)⁻¹ = (Real.exp 1) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_inv, Real.sqrt_eq_rpow, Real.rpow_neg (Real.exp_pos 1).le]
    rwa [hrhs] at hsqrt
  have hpow_eq : -(u ^ 2 / 2) = -a * ρ ^ 2 := by linarith [hu2]
  rw [hpow_eq] at h4
  have hsqrt2a : 0 < Real.sqrt (2 * a) := Real.sqrt_pos.mpr (by positivity)
  have hdiv : ρ * Real.exp (-a * ρ ^ 2) ≤ (Real.sqrt (2 * a))⁻¹ * (Real.exp 1) ^ (-(1 / 2 : ℝ)) := by
    have hrew : ρ * Real.exp (-a * ρ ^ 2) = (Real.sqrt (2 * a))⁻¹ * (u * Real.exp (-a * ρ ^ 2)) := by
      dsimp [u]; field_simp [hsqrt2a.ne']
    rw [hrew]
    exact mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr hsqrt2a.le)
  have hrhs_eq : (Real.sqrt (2 * a))⁻¹ * (Real.exp 1) ^ (-(1 / 2 : ℝ))
      = (2 * Real.exp 1) ^ (-(1 / 2 : ℝ)) * a ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity : 0 ≤ 2 * a),
      Real.mul_rpow (by norm_num) ha.le,
      Real.mul_rpow (by norm_num) (Real.exp_pos 1).le]
    ring
  rwa [hrhs_eq] at hdiv

/-- Sharp Gevrey-weight multiplier bound (§3.1): `u * exp(u - u²) ≤ 1` for all `u ≥ 0`. -/
theorem u_exp_sub_sq_le_one (u : ℝ) (_hu : 0 ≤ u) : u * Real.exp (u - u ^ 2) ≤ 1 := by
  have h1 : u ≤ Real.exp (u ^ 2 - u) := by
    have h2 := Real.add_one_le_exp (u ^ 2 - u)
    nlinarith [sq_nonneg (u - 1)]
  have hneg : u - u ^ 2 = -(u ^ 2 - u) := by ring
  rw [hneg, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  exact h1

/-- Gevrey-weight exponential bound (§3.1): `exp(√t * ρ - t * ρ²) ≤ exp(1/4)` for `t ≥ 0`. -/
theorem exp_sqrt_sub_sq_le {t ρ : ℝ} (ht : 0 ≤ t) :
    Real.exp (Real.sqrt t * ρ - t * ρ ^ 2) ≤ Real.exp (1 / 4) := by
  apply Real.exp_le_exp.mpr
  have hsq : t * ρ ^ 2 = (Real.sqrt t * ρ) ^ 2 := by rw [mul_pow, Real.sq_sqrt ht]
  rw [hsq]; nlinarith [sq_nonneg (Real.sqrt t * ρ - 1 / 2)]

/-- Subadditivity of square root (§3.1): `√t ≤ √s + √(t - s)` for `0 ≤ s ≤ t`. -/
theorem sqrt_le_sqrt_add_sqrt {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Real.sqrt t ≤ Real.sqrt s + Real.sqrt (t - s) := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h2 : (Real.sqrt s + Real.sqrt (t - s)) ^ 2 =
      s + (t - s) + 2 * Real.sqrt s * Real.sqrt (t - s) := by
    rw [add_sq, Real.sq_sqrt hs, Real.sq_sqrt (sub_nonneg.mpr hst)]; ring
  rw [h2]
  have : 0 ≤ 2 * Real.sqrt s * Real.sqrt (t - s) := by positivity
  linarith

/-! ### 2. Mixed-Term Integral Kernel `J(z) = ∫₀ᶻ e⁻ʳ / √(z - r) dr` (§2 Eq. (5)) -/

private lemma integrable_inv_sqrt_sub (a b z : ℝ) (hab : a ≤ b) (hbz : b ≤ z) :
    IntervalIntegrable (fun r => (Real.sqrt (z - r))⁻¹) volume a b := by
  have heq : Set.EqOn (fun r => (Real.sqrt (z - r))⁻¹)
      (fun r => (z - r) ^ (-(1 / 2 : ℝ))) (Set.Icc a b) := by
    intro r hr; dsimp only
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (sub_nonneg.mpr (le_trans hr.2 hbz))]
  rw [intervalIntegrable_congr (by rw [Set.uIoc_of_le hab]; exact fun r hr => heq ⟨hr.1.le, hr.2⟩)]
  have h1 : IntervalIntegrable (fun u => u ^ (-(1 / 2 : ℝ))) volume (z - b) (z - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  simpa using (h1.comp_sub_left z).symm

private lemma integral_inv_sqrt_sub (a b z : ℝ) (hab : a ≤ b) (hbz : b ≤ z) :
    ∫ r in a..b, (Real.sqrt (z - r))⁻¹ = 2 * (Real.sqrt (z - a) - Real.sqrt (z - b)) := by
  have heq : Set.EqOn (fun r => (Real.sqrt (z - r))⁻¹)
      (fun r => (z - r) ^ (-(1 / 2 : ℝ))) (Set.Icc a b) := by
    intro r hr; dsimp only
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (sub_nonneg.mpr (le_trans hr.2 hbz))]
  rw [intervalIntegral.integral_congr (by rw [Set.uIcc_of_le hab]; exact heq)]
  rw [intervalIntegral.integral_comp_sub_left (fun u => u ^ (-(1 / 2 : ℝ))) z]
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
  have h1 : (-(1 / 2 : ℝ) + 1) = 1 / 2 := by norm_num
  rw [h1, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]; ring

private lemma integrable_mixedKernel (a b z : ℝ) (hab : a ≤ b) (hbz : b ≤ z) :
    IntervalIntegrable (fun r => Real.exp (-r) / Real.sqrt (z - r)) volume a b := by
  have hcont : ContinuousOn (fun r => Real.exp (-r)) (Set.uIcc a b) := by fun_prop
  have hmul := (integrable_inv_sqrt_sub a b z hab hbz).continuousOn_mul hcont
  simpa only [div_eq_mul_inv, mul_comm] using hmul

/-- Nonnegativity of the mixed-term kernel `J(z)`. -/
theorem mixed_integral_J_nonneg {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ ∫ r in (0 : ℝ)..z, Real.exp (-r) / Real.sqrt (z - r) :=
  intervalIntegral.integral_nonneg hz (fun _ _ => by positivity)

/-- Complete uniform and decay bound on the mixed-term kernel `J(z)` (§2 Eq. (5)):
`∫₀ᶻ e⁻ʳ / √(z - r) dr ≤ min (2 √z) (C_J z^{-1/2})` for all `z > 0`. -/
theorem mixed_integral_J_bound :
    ∃ C_J : ℝ, 0 < C_J ∧ ∀ z : ℝ, 0 < z →
      (∫ r in (0 : ℝ)..z, Real.exp (-r) / Real.sqrt (z - r)) ≤
        min (2 * Real.sqrt z) (C_J * z ^ (-(1 / 2 : ℝ))) := by
  refine ⟨3 * Real.sqrt 2, by positivity, fun z hz => le_min ?_ ?_⟩
  · calc ∫ r in (0 : ℝ)..z, Real.exp (-r) / Real.sqrt (z - r)
        ≤ ∫ r in (0 : ℝ)..z, (Real.sqrt (z - r))⁻¹ := by
          apply intervalIntegral.integral_mono_on hz.le
            (integrable_mixedKernel 0 z z hz.le le_rfl)
            (integrable_inv_sqrt_sub 0 z z hz.le le_rfl)
          intro r hr
          rw [div_eq_mul_inv]
          have h1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hr.1])
          have h2 : 0 ≤ (Real.sqrt (z - r))⁻¹ := by positivity
          nlinarith
      _ = 2 * Real.sqrt z := by rw [integral_inv_sqrt_sub 0 z z hz.le le_rfl]; simp
  · have h1 := integrable_mixedKernel 0 (z / 2) z (by linarith) (by linarith)
    have h2 := integrable_mixedKernel (z / 2) z z (by linarith) le_rfl
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hpart1 : ∫ r in (0 : ℝ)..(z / 2), Real.exp (-r) / Real.sqrt (z - r)
        ≤ Real.sqrt 2 / Real.sqrt z := by
      have hle : ∫ r in (0 : ℝ)..(z / 2), Real.exp (-r) / Real.sqrt (z - r)
          ≤ ∫ r in (0 : ℝ)..(z / 2), Real.exp (-r) * (Real.sqrt (z / 2))⁻¹ := by
        apply intervalIntegral.integral_mono_on (by linarith) h1
          (Continuous.intervalIntegrable (by continuity) _ _)
        intro r hr
        rw [div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt (by linarith [hr.2]))
      have heval : ∫ r in (0 : ℝ)..(z / 2), Real.exp (-r) * (Real.sqrt (z / 2))⁻¹
          = (1 - Real.exp (-(z / 2))) * (Real.sqrt (z / 2))⁻¹ := by
        rw [intervalIntegral.integral_mul_const]
        congr 1
        have hd : ∀ r ∈ Set.uIcc (0 : ℝ) (z / 2),
            HasDerivAt (fun x => -Real.exp (-x)) (Real.exp (-r)) r := by
          intro r _
          have hder : HasDerivAt (fun x => -Real.exp (-x)) (-(Real.exp (-r) * (-1))) r :=
            ((hasDerivAt_id r).neg.exp).neg
          convert hder using 1; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (Continuous.intervalIntegrable (by continuity) _ _)]
        simp; ring
      have hsqrt : (Real.sqrt (z / 2))⁻¹ = Real.sqrt 2 / Real.sqrt z := by
        rw [Real.sqrt_div hz.le 2, inv_div]
      rw [heval, hsqrt] at hle
      have hsub : 1 - Real.exp (-(z / 2)) ≤ 1 := by linarith [Real.exp_pos (-(z / 2))]
      nlinarith [show 0 ≤ Real.sqrt 2 / Real.sqrt z by positivity]
    have hpart2 : ∫ r in (z / 2)..z, Real.exp (-r) / Real.sqrt (z - r)
        ≤ 2 * Real.sqrt 2 / Real.sqrt z := by
      have hle : ∫ r in (z / 2)..z, Real.exp (-r) / Real.sqrt (z - r)
          ≤ ∫ r in (z / 2)..z, Real.exp (-(z / 2)) * (Real.sqrt (z - r))⁻¹ := by
        apply intervalIntegral.integral_mono_on (by linarith) h2
          ((integrable_inv_sqrt_sub (z / 2) z z (by linarith) le_rfl).const_mul _)
        intro r hr
        rw [div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact Real.exp_le_exp.mpr (by linarith [hr.1])
      rw [intervalIntegral.integral_const_mul, integral_inv_sqrt_sub (z / 2) z z (by linarith) le_rfl]
        at hle
      simp only [sub_self, Real.sqrt_zero, sub_zero] at hle
      have hsub : z - z / 2 = z / 2 := by ring
      rw [hsub] at hle
      have hexp_bound : z * Real.exp (-(z / 2)) ≤ 2 := by
        have h3 : z / 2 ≤ Real.exp (z / 2) := by linarith [Real.add_one_le_exp (z / 2)]
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
      have hst : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz
      have hrewrite : Real.exp (-(z / 2)) * (2 * Real.sqrt (z / 2))
          = (z * Real.exp (-(z / 2))) * (Real.sqrt 2 / Real.sqrt z) := by
        rw [Real.sqrt_div hz.le 2]
        have hsq : Real.sqrt z * Real.sqrt z = z := Real.mul_self_sqrt hz.le
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp; nlinarith
      rw [hrewrite] at hle
      have hmul := mul_le_mul_of_nonneg_right hexp_bound (show 0 ≤ Real.sqrt 2 / Real.sqrt z by positivity)
      have h2eq : 2 * (Real.sqrt 2 / Real.sqrt z) = 2 * Real.sqrt 2 / Real.sqrt z := by ring
      linarith
    have hrhs : 3 * Real.sqrt 2 * z ^ (-(1 / 2 : ℝ))
        = Real.sqrt 2 / Real.sqrt z + 2 * Real.sqrt 2 / Real.sqrt z := by
      rw [Real.rpow_neg hz.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]; ring
    linarith

/-! ### 3. Leray Projection Properties -/

private lemma kDot_freqToVec3C (k : Freq) : kDot k (freqToVec3C k) = (freqNormSq k : ℂ) := by
  unfold kDot freqToVec3C freqNormSq
  push_cast
  apply Finset.sum_congr rfl; intro i _
  simp [sq]

private lemma freqNormSq_pos_of_ne_zero {k : Freq} (hk : k ≠ 0) : 0 < freqNormSq k := by
  unfold freqNormSq
  have hex : ∃ i : Fin 3, k i ≠ 0 := by
    by_contra h; push Not at h; exact hk (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  have hpos : (0 : ℝ) < (k i₀ : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hi₀)
  calc (0 : ℝ) < (k i₀ : ℝ) ^ 2 := hpos
    _ ≤ ∑ i : Fin 3, (k i : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun i : Fin 3 => (k i : ℝ) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀)

/-- Leray projection is divergence-free: `k · ℙ_k v = 0`. -/
theorem pulse_lerayProj_div_free (k : Freq) (v : Vec3C) : kDot k (lerayProj k v) = 0 := by
  unfold lerayProj
  split_ifs with hk
  · rw [hk]; unfold kDot; exact Finset.sum_eq_zero (fun i _ => by simp)
  · have hnsq : (freqNormSq k : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (freqNormSq_pos_of_ne_zero hk).ne'
    set d : ℂ := kDot k v
    have hterm : ∀ i : Fin 3,
        (k i : ℂ) * (v - (d / (freqNormSq k : ℂ)) • freqToVec3C k) i =
        (k i : ℂ) * v i - (d / (freqNormSq k : ℂ)) * ((k i : ℂ) * (freqToVec3C k) i) := by
      intro i
      rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    change ∑ i : Fin 3, (k i : ℂ) * (v - (d / (freqNormSq k : ℂ)) • freqToVec3C k) i = 0
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_sub_distrib, ← Finset.mul_sum]
    change d - (d / (freqNormSq k : ℂ)) * kDot k (freqToVec3C k) = 0
    rw [kDot_freqToVec3C, div_mul_cancel₀ _ hnsq, sub_self]

/-- Leray projection leaves divergence-free vectors at nonzero modes unchanged. -/
theorem pulse_lerayProj_eq_self_of_kDot_zero (k : Freq) (hk : k ≠ 0) (v : Vec3C)
    (hv : kDot k v = 0) : lerayProj k v = v := by
  unfold lerayProj
  simp [hk, hv]

/-- Leray projection commutes with reality conjugation: `ℙ_{-k} (conj v) = conj (ℙ_k v)`. -/
theorem pulse_lerayProj_conj (k : Freq) (v : Vec3C) :
    lerayProj (-k) (conjVec v) = conjVec (lerayProj k v) := by
  unfold lerayProj
  by_cases hk : k = 0
  · subst hk; ext i; simp [conjVec]
  · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
    simp only [hk, hnk, ↓reduceIte]
    have hnsq : freqNormSq (-k) = freqNormSq k := by
      unfold freqNormSq; apply Finset.sum_congr rfl; intro i _; simp
    have hkdot : kDot (-k) (conjVec v) = -starRingEnd ℂ (kDot k v) := by
      unfold kDot conjVec
      rw [map_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro i _
      simp
    rw [hnsq, hkdot]
    ext i
    simp only [conjVec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      freqToVec3C, Pi.neg_apply, Int.cast_neg, map_sub, map_mul, map_div₀,
      Complex.conj_ofReal, map_intCast, WithLp.ofLp_toLp]
    ring

/-- Leray projection is a contraction in Euclidean norm: `‖ℙ_k v‖ ≤ ‖v‖`. -/
theorem pulse_lerayProj_norm_le (k : Freq) (v : Vec3C) : ‖lerayProj k v‖ ≤ ‖v‖ := by
  unfold lerayProj
  split_ifs with hk
  · simp
  · have hnsq_pos : 0 < freqNormSq k := freqNormSq_pos_of_ne_zero hk
    have hnsq_ne : (freqNormSq k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnsq_pos.ne'
    -- Compute ‖v - c • k‖² = ‖v‖² - |kDot k v|² / freqNormSq k ≤ ‖v‖²
    set c : ℂ := kDot k v / (freqNormSq k : ℂ)
    have hsq : ‖v - c • freqToVec3C k‖ ^ 2 = ‖v‖ ^ 2 - ‖kDot k v‖ ^ 2 / freqNormSq k := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hexp : ∀ i : Fin 3,
          ‖(v - c • freqToVec3C k) i‖ ^ 2 =
            ‖v i‖ ^ 2 - 2 * (starRingEnd ℂ (c * (k i : ℂ)) * v i).re +
              ‖c‖ ^ 2 * (k i : ℝ) ^ 2 := by
        intro i
        have hi : (v - c • freqToVec3C k) i = v i - c * (k i : ℂ) := by
          simp [freqToVec3C]
        rw [hi]
        have hre : ‖v i - c * (k i : ℂ)‖ ^ 2 =
            Complex.normSq (v i - c * (k i : ℂ)) := Complex.sq_norm _
        rw [hre, Complex.normSq_sub, Complex.sq_norm, Complex.normSq_mul,
          ← Complex.ofReal_intCast, Complex.normSq_ofReal, ← Complex.sq_norm c]
        rw [mul_comm (v i)]
        ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      have hre_sum : ∑ i : Fin 3, (starRingEnd ℂ (c * (k i : ℂ)) * v i).re
          = (starRingEnd ℂ c * kDot k v).re := by
        rw [← Complex.re_sum]
        congr 1
        unfold kDot
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        simp only [map_mul, map_intCast]; ring
      have hterm2 : (starRingEnd ℂ c * kDot k v).re = ‖kDot k v‖ ^ 2 / freqNormSq k := by
        dsimp [c]
        rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
          Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]
      have hterm3 : ‖c‖ ^ 2 * ∑ i : Fin 3, (k i : ℝ) ^ 2 = ‖kDot k v‖ ^ 2 / freqNormSq k := by
        change ‖c‖ ^ 2 * freqNormSq k = ‖kDot k v‖ ^ 2 / freqNormSq k
        dsimp [c]
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnsq_pos, div_pow]
        field_simp [hnsq_pos.ne']
      rw [hre_sum, hterm2, hterm3]
      ring
    have hle_sq : ‖v - c • freqToVec3C k‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [hsq]
      have hnn : 0 ≤ ‖kDot k v‖ ^ 2 / freqNormSq k := div_nonneg (sq_nonneg _) hnsq_pos.le
      linarith
    have hsqrt := Real.sqrt_le_sqrt hle_sq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-! ### 4. Constructive Integer Orthogonal Basis for `k^⊥` and Pulse Triples (§3.3) -/

def intCross (u v : Freq) : Freq
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

lemma freqDot_cross_left (u v : Freq) : freqDot u (intCross u v) = 0 := by
  unfold freqDot intCross
  rw [Fin.sum_univ_three]
  simp only [Int.cast_sub, Int.cast_mul]; ring

lemma freqDot_cross_right (u v : Freq) : freqDot v (intCross u v) = 0 := by
  unfold freqDot intCross
  rw [Fin.sum_univ_three]
  simp only [Int.cast_sub, Int.cast_mul]; ring

lemma intCross_ne_zero_of_orth {k u : Freq} (hk : k ≠ 0) (hu : u ≠ 0)
    (horth : freqDot k u = 0) : intCross k u ≠ 0 := by
  intro hzero
  have h0 : (intCross k u 0 : ℝ) = 0 := by rw [congrFun hzero 0]; simp
  have h1 : (intCross k u 1 : ℝ) = 0 := by rw [congrFun hzero 1]; simp
  have h2 : (intCross k u 2 : ℝ) = 0 := by rw [congrFun hzero 2]; simp
  unfold intCross at h0 h1 h2
  unfold freqDot at horth
  rw [Fin.sum_univ_three] at horth
  simp only [Int.cast_sub, Int.cast_mul] at h0 h1 h2
  have hlag : freqNormSq k * freqNormSq u = 0 := by
    unfold freqNormSq
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have hid : ((k 0 : ℝ) * u 0 + k 1 * u 1 + k 2 * u 2) ^ 2
        + ((k 1 : ℝ) * u 2 - k 2 * u 1) ^ 2
        + ((k 2 : ℝ) * u 0 - k 0 * u 2) ^ 2
        + ((k 0 : ℝ) * u 1 - k 1 * u 0) ^ 2
        = ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 + (k 2 : ℝ) ^ 2) *
          ((u 0 : ℝ) ^ 2 + (u 1 : ℝ) ^ 2 + (u 2 : ℝ) ^ 2) := by ring
    nlinarith
  have hkpos := freqNormSq_pos_of_ne_zero hk
  have hupos := freqNormSq_pos_of_ne_zero hu
  nlinarith

/-- Constructive basis of `k^⊥` consisting of unit vectors proportional to integer vectors,
paired with orthogonal nonzero integer vectors `n₁, n₂` forming admissible pulse triples (§3.3). -/
theorem exists_pulse_triple_basis {k : Freq} (hk : k ≠ 0) :
    ∃ (e₁ e₂ : Vec3R) (n₁ n₂ : Freq),
      IsPulseTriple k e₁ n₁ ∧ IsPulseTriple k e₂ n₂ ∧
      ∀ v : Vec3R, kDotVecR k v = 0 → ∃ c₁ c₂ : ℝ, v = c₁ • e₁ + c₂ • e₂ := by
  -- First construct nonzero integer basis u₁, u₂ of k^⊥
  have hint : ∃ u₁ u₂ : Freq,
      u₁ ≠ 0 ∧ u₂ ≠ 0 ∧ freqDot k u₁ = 0 ∧ freqDot k u₂ = 0 ∧
      ∀ v : Vec3R, kDotVecR k v = 0 →
        ∃ c₁ c₂ : ℝ, v = c₁ • freqToVec3R u₁ + c₂ • freqToVec3R u₂ := by
    by_cases h0 : k 0 ≠ 0
    · refine ⟨![-k 1, k 0, 0], ![-k 2, 0, k 0], ?_, ?_, ?_, ?_, ?_⟩
      · intro h; exact h0 (by simpa using congrFun h 1)
      · intro h; exact h0 (by simpa using congrFun h 2)
      · unfold freqDot; rw [Fin.sum_univ_three]; simp; ring
      · unfold freqDot; rw [Fin.sum_univ_three]; simp; ring
      · intro v hv
        unfold kDotVecR at hv; rw [Fin.sum_univ_three] at hv
        have hk0 : (k 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h0
        refine ⟨v 1 / (k 0 : ℝ), v 2 / (k 0 : ℝ), ?_⟩
        ext i; fin_cases i
        · simp [freqToVec3R]; field_simp; linarith
        · simp [freqToVec3R]; field_simp
        · simp [freqToVec3R]; field_simp
    · push Not at h0
      by_cases h1 : k 1 ≠ 0
      · refine ⟨![(1 : ℤ), 0, 0], ![0, -k 2, k 1], ?_, ?_, ?_, ?_, ?_⟩
        · intro h; exact (by decide : (1 : ℤ) ≠ 0) (by simpa using congrFun h 0)
        · intro h; exact h1 (by simpa using congrFun h 2)
        · unfold freqDot; rw [Fin.sum_univ_three]; simp [h0]
        · unfold freqDot; rw [Fin.sum_univ_three]; simp [h0]; ring
        · intro v hv
          unfold kDotVecR at hv; rw [Fin.sum_univ_three] at hv
          have hk1 : (k 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h1
          refine ⟨v 0, v 2 / (k 1 : ℝ), ?_⟩
          ext i; fin_cases i
          · simp [freqToVec3R]
          · simp [freqToVec3R]; rw [h0] at hv; push_cast at hv; field_simp; linarith
          · simp [freqToVec3R]; field_simp
      · push Not at h1
        have h2 : k 2 ≠ 0 := by
          intro h2; apply hk; ext i; fin_cases i <;> assumption
        refine ⟨![(1 : ℤ), 0, 0], ![0, (1 : ℤ), 0], ?_, ?_, ?_, ?_, ?_⟩
        · intro h; exact (by decide : (1 : ℤ) ≠ 0) (by simpa using congrFun h 0)
        · intro h; exact (by decide : (1 : ℤ) ≠ 0) (by simpa using congrFun h 1)
        · unfold freqDot; rw [Fin.sum_univ_three]; simp [h0, h1]
        · unfold freqDot; rw [Fin.sum_univ_three]; simp [h0, h1]
        · intro v hv
          unfold kDotVecR at hv; rw [Fin.sum_univ_three] at hv
          have hk2 : (k 2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h2
          refine ⟨v 0, v 1, ?_⟩
          ext i; fin_cases i
          · simp [freqToVec3R]
          · simp [freqToVec3R]
          · simp [freqToVec3R]
            rw [h0, h1] at hv; push_cast at hv
            have : (k 2 : ℝ) * v 2 = 0 := by linarith
            exact (mul_eq_zero.mp this).resolve_left hk2
  obtain ⟨u₁, u₂, hu₁, hu₂, hku₁, hku₂, hspan⟩ := hint
  have hnorm_vec : ∀ u : Freq, ‖freqToVec3R u‖ = freqNorm u := fun u => by
    unfold freqNorm freqNormSq freqToVec3R
    rw [EuclideanSpace.norm_eq]
    congr 1; apply Finset.sum_congr rfl; intro i _; simp
  have hfn_pos : ∀ u : Freq, u ≠ 0 → 0 < freqNorm u := fun u hu =>
    Real.sqrt_pos.mpr (freqNormSq_pos_of_ne_zero hu)
  let mkTriple : ∀ u : Freq, u ≠ 0 → freqDot k u = 0 →
      { p : Vec3R × Freq // IsPulseTriple k p.1 p.2 ∧ p.1 = (freqNorm u)⁻¹ • freqToVec3R u } :=
    fun u hu hku =>
      let e : Vec3R := (freqNorm u)⁻¹ • freqToVec3R u
      let n : Freq := intCross k u
      ⟨(e, n), ⟨⟨hk,
        by
          dsimp [e]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hfn_pos u hu)),
            hnorm_vec u, inv_mul_cancel₀ (hfn_pos u hu).ne'],
        by
          dsimp [e]; unfold kDotVecR
          have hterm : ∀ i : Fin 3, (k i : ℝ) * ((freqNorm u)⁻¹ • freqToVec3R u) i =
              (freqNorm u)⁻¹ * ((k i : ℝ) * (u i : ℝ)) := fun i => by
            simp [freqToVec3R]; ring
          simp_rw [hterm, ← Finset.mul_sum]
          change (freqNorm u)⁻¹ * freqDot k u = 0
          rw [hku, mul_zero],
        ⟨u, (freqNorm u)⁻¹, (inv_pos.mpr (hfn_pos u hu)).ne', rfl⟩,
        intCross_ne_zero_of_orth hk hu hku,
        freqDot_cross_left k u,
        by
          dsimp [e, n]; unfold kDotVecR
          have hterm : ∀ i : Fin 3, ((intCross k u) i : ℝ) * ((freqNorm u)⁻¹ • freqToVec3R u) i =
              (freqNorm u)⁻¹ * ((u i : ℝ) * ((intCross k u) i : ℝ)) := fun i => by
            simp [freqToVec3R]; ring
          simp_rw [hterm, ← Finset.mul_sum]
          change (freqNorm u)⁻¹ * freqDot u (intCross k u) = 0
          rw [freqDot_cross_right k u, mul_zero]⟩, rfl⟩⟩
  let t₁ := mkTriple u₁ hu₁ hku₁
  let t₂ := mkTriple u₂ hu₂ hku₂
  refine ⟨t₁.1.1, t₂.1.1, t₁.1.2, t₂.1.2, t₁.2.1, t₂.2.1, fun v hv => ?_⟩
  obtain ⟨c₁, c₂, hv_eq⟩ := hspan v hv
  refine ⟨c₁ * freqNorm u₁, c₂ * freqNorm u₂, ?_⟩
  rw [t₁.2.2, t₂.2.2, smul_smul, smul_smul,
    mul_inv_cancel_right₀ (hfn_pos u₁ hu₁).ne',
    mul_inv_cancel_right₀ (hfn_pos u₂ hu₂).ne']
  exact hv_eq

/-! ### 5. Exact Pulse Time-Integrals and Exact Pulse Bilinear Calculation Eq. (6) -/

/-- Fast output Fourier modes `G(2α + β)` at `±(2 N n + k)` in Section 2 Eq. (6). -/
noncomputable def pulseFastOutputHat (k n : Freq) (e : Vec3R) (N : ℕ) (a b c : ℝ) (ℓ : Freq) : Vec3C :=
  let K : ℝ := 2 * Real.pi * freqNorm k
  let m3 : Freq := (2 * (N : ℤ)) • n + k
  let dpos : Vec3C := ((K * a / 8 : ℝ) : ℂ) • ((-(c : ℂ) - Complex.I * (b : ℂ)) • realToVec3C e)
  let dneg : Vec3C := ((K * a / 8 : ℝ) : ℂ) • ((-(c : ℂ) + Complex.I * (b : ℂ)) • realToVec3C e)
  (if ℓ = m3 then dpos else 0) + (if ℓ = -m3 then dneg else 0)

theorem pulse_integral_main (K M t : ℝ) :
    ∫ s in (0 : ℝ)..t,
      Real.exp (-(t - s) * K ^ 2) * (2 * M ^ 2 * Real.exp (-(2 * M ^ 2 + K ^ 2) * s))
    = Real.exp (-K ^ 2 * t) * (1 - Real.exp (-2 * M ^ 2 * t)) := by
  by_cases hM : M = 0
  · simp [hM]
  · have hintegrand : ∀ s : ℝ,
        Real.exp (-(t - s) * K ^ 2) * (2 * M ^ 2 * Real.exp (-(2 * M ^ 2 + K ^ 2) * s))
        = Real.exp (-K ^ 2 * t) * (2 * M ^ 2 * Real.exp (-(2 * M ^ 2) * s)) := by
      intro s
      have hexp : Real.exp (-(t - s) * K ^ 2) * Real.exp (-(2 * M ^ 2 + K ^ 2) * s)
          = Real.exp (-K ^ 2 * t) * Real.exp (-(2 * M ^ 2) * s) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc Real.exp (-(t - s) * K ^ 2) * (2 * M ^ 2 * Real.exp (-(2 * M ^ 2 + K ^ 2) * s))
          = (2 * M ^ 2) * (Real.exp (-(t - s) * K ^ 2) * Real.exp (-(2 * M ^ 2 + K ^ 2) * s)) := by ring
        _ = (2 * M ^ 2) * (Real.exp (-K ^ 2 * t) * Real.exp (-(2 * M ^ 2) * s)) := by rw [hexp]
        _ = Real.exp (-K ^ 2 * t) * (2 * M ^ 2 * Real.exp (-(2 * M ^ 2) * s)) := by ring
    simp_rw [hintegrand]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun x => -Real.exp (-(2 * M ^ 2) * x))
          (2 * M ^ 2 * Real.exp (-(2 * M ^ 2) * s)) s := by
      intro s _
      have hd : HasDerivAt (fun x => -Real.exp (-(2 * M ^ 2) * x))
          (-(Real.exp (-(2 * M ^ 2) * s) * (-(2 * M ^ 2) * 1))) s :=
        ((hasDerivAt_id s).const_mul (-(2 * M ^ 2))).exp.neg
      convert hd using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by continuity) _ _)]
    simp; ring

theorem pulse_integral_fast (K M t : ℝ) :
    ∫ s in (0 : ℝ)..t,
      Real.exp (-(t - s) * (4 * M ^ 2 + K ^ 2)) * (2 * M ^ 2 * Real.exp (-(2 * M ^ 2 + K ^ 2) * s))
    = Real.exp (-K ^ 2 * t) * (1 - Real.exp (-2 * M ^ 2 * t)) * Real.exp (-2 * M ^ 2 * t) := by
  by_cases hM : M = 0
  · simp [hM]
  · have hintegrand : ∀ s : ℝ,
        Real.exp (-(t - s) * (4 * M ^ 2 + K ^ 2)) * (2 * M ^ 2 * Real.exp (-(2 * M ^ 2 + K ^ 2) * s))
        = Real.exp (-(4 * M ^ 2 + K ^ 2) * t) * (2 * M ^ 2 * Real.exp ((2 * M ^ 2) * s)) := by
      intro s
      have hexp : Real.exp (-(t - s) * (4 * M ^ 2 + K ^ 2)) * Real.exp (-(2 * M ^ 2 + K ^ 2) * s)
          = Real.exp (-(4 * M ^ 2 + K ^ 2) * t) * Real.exp ((2 * M ^ 2) * s) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc Real.exp (-(t - s) * (4 * M ^ 2 + K ^ 2)) * (2 * M ^ 2 * Real.exp (-(2 * M ^ 2 + K ^ 2) * s))
          = (2 * M ^ 2) * (Real.exp (-(t - s) * (4 * M ^ 2 + K ^ 2)) * Real.exp (-(2 * M ^ 2 + K ^ 2) * s)) := by ring
        _ = (2 * M ^ 2) * (Real.exp (-(4 * M ^ 2 + K ^ 2) * t) * Real.exp ((2 * M ^ 2) * s)) := by rw [hexp]
        _ = Real.exp (-(4 * M ^ 2 + K ^ 2) * t) * (2 * M ^ 2 * Real.exp ((2 * M ^ 2) * s)) := by ring
    simp_rw [hintegrand]
    rw [intervalIntegral.integral_const_mul]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun x => Real.exp ((2 * M ^ 2) * x))
          (2 * M ^ 2 * Real.exp ((2 * M ^ 2) * s)) s := by
      intro s _
      have hd : HasDerivAt (fun x => Real.exp ((2 * M ^ 2) * x))
          (Real.exp ((2 * M ^ 2) * s) * ((2 * M ^ 2) * 1)) s :=
        ((hasDerivAt_id s).const_mul (2 * M ^ 2)).exp
      convert hd using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by continuity) _ _)]
    simp only [mul_zero, Real.exp_zero]
    rw [mul_sub, mul_one, ← Real.exp_add]
    have h1 : Real.exp (-(4 * M ^ 2 + K ^ 2) * t + 2 * M ^ 2 * t)
        = Real.exp (-K ^ 2 * t) * Real.exp (-2 * M ^ 2 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(4 * M ^ 2 + K ^ 2) * t)
        = Real.exp (-K ^ 2 * t) * Real.exp (-2 * M ^ 2 * t) * Real.exp (-2 * M ^ 2 * t) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [h1, h2]; ring

/-! #### Orthogonal-triple frequency arithmetic for Eq. (6) -/

private lemma kDot_add (ℓ₁ ℓ₂ : Freq) (v : Vec3C) :
    kDot (ℓ₁ + ℓ₂) v = kDot ℓ₁ v + kDot ℓ₂ v := by
  unfold kDot
  simp_rw [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

private lemma kDot_neg (ℓ : Freq) (v : Vec3C) :
    kDot (-ℓ) v = -kDot ℓ v := by
  unfold kDot
  simp_rw [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]

private lemma kDot_zsmul (m : ℤ) (ℓ : Freq) (v : Vec3C) :
    kDot (m • ℓ) v = (m : ℂ) * kDot ℓ v := by
  unfold kDot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]; ring

private lemma kDot_smul (ℓ : Freq) (c : ℂ) (v : Vec3C) :
    kDot ℓ (c • v) = c * kDot ℓ v := by
  unfold kDot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [PiLp.smul_apply, smul_eq_mul]; ring

private lemma kDot_add_right (ℓ : Freq) (u v : Vec3C) :
    kDot ℓ (u + v) = kDot ℓ u + kDot ℓ v := by
  unfold kDot
  simp_rw [PiLp.add_apply, mul_add, Finset.sum_add_distrib]

private lemma kDot_realToVec3C (ℓ : Freq) (e : Vec3R) :
    kDot ℓ (realToVec3C e) = (kDotVecR ℓ e : ℂ) := by
  unfold kDot realToVec3C kDotVecR
  push_cast
  apply Finset.sum_congr rfl; intro i _; simp

private lemma kDot_freqToVec3C_eq_freqDot (ℓ₁ ℓ₂ : Freq) :
    kDot ℓ₁ (freqToVec3C ℓ₂) = (freqDot ℓ₁ ℓ₂ : ℂ) := by
  unfold kDot freqToVec3C freqDot
  push_cast
  apply Finset.sum_congr rfl; intro i _; simp

private lemma freqNormSq_pythag {ℓ₁ ℓ₂ : Freq} (horth : freqDot ℓ₁ ℓ₂ = 0) :
    freqNormSq (ℓ₁ + ℓ₂) = freqNormSq ℓ₁ + freqNormSq ℓ₂ := by
  unfold freqNormSq freqDot at *
  have hexp : ∀ i : Fin 3, ((ℓ₁ + ℓ₂) i : ℝ) ^ 2 =
      (ℓ₁ i : ℝ) ^ 2 + (ℓ₂ i : ℝ) ^ 2 + 2 * ((ℓ₁ i : ℝ) * (ℓ₂ i : ℝ)) := fun i => by
    simp only [Pi.add_apply, Int.cast_add]; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, horth, mul_zero, add_zero]

private lemma freqNormSq_zsmul (m : ℤ) (ℓ : Freq) :
    freqNormSq (m • ℓ) = (m : ℝ) ^ 2 * freqNormSq ℓ := by
  unfold freqNormSq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]; ring

private lemma freqNormSq_neg (ℓ : Freq) : freqNormSq (-ℓ) = freqNormSq ℓ := by
  unfold freqNormSq; apply Finset.sum_congr rfl; intro i _; simp

private lemma freqNorm_neg (ℓ : Freq) : freqNorm (-ℓ) = freqNorm ℓ := by
  unfold freqNorm; rw [freqNormSq_neg]

private lemma freq_orth_combo_eq_zero {k n : Freq} (hk : k ≠ 0) (hn : n ≠ 0)
    (horth : freqDot k n = 0) {α β : ℤ} (h : α • n + β • k = 0) : α = 0 ∧ β = 0 := by
  have h1 : freqNormSq (α • n + β • k) = 0 := by rw [h]; unfold freqNormSq; simp
  have horth_sc : freqDot (α • n) (β • k) = 0 := by
    unfold freqDot at horth ⊢
    have : ∀ i : Fin 3, ((α • n) i : ℝ) * ((β • k) i : ℝ) =
        (α : ℝ) * (β : ℝ) * ((k i : ℝ) * (n i : ℝ)) := fun i => by
      simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]; ring
    simp_rw [this, ← Finset.mul_sum, horth, mul_zero]
  rw [freqNormSq_pythag horth_sc, freqNormSq_zsmul, freqNormSq_zsmul] at h1
  have hkpos := freqNormSq_pos_of_ne_zero hk
  have hnpos := freqNormSq_pos_of_ne_zero hn
  have hα0 : (α : ℝ) = 0 := by
    by_contra hne
    have : 0 < (α : ℝ) ^ 2 * freqNormSq n := mul_pos (sq_pos_of_ne_zero hne) hnpos
    have : 0 ≤ (β : ℝ) ^ 2 * freqNormSq k := mul_nonneg (sq_nonneg _) hkpos.le
    linarith
  have hβ0 : (β : ℝ) = 0 := by
    by_contra hne
    have : 0 < (β : ℝ) ^ 2 * freqNormSq k := mul_pos (sq_pos_of_ne_zero hne) hkpos
    have : 0 ≤ (α : ℝ) ^ 2 * freqNormSq n := mul_nonneg (sq_nonneg _) hnpos.le
    linarith
  exact ⟨Int.cast_eq_zero.mp hα0, Int.cast_eq_zero.mp hβ0⟩


private lemma kDot_rsmul (ℓ : Freq) (r : ℝ) (v : Vec3C) :
    kDot ℓ (r • v) = (r : ℂ) * kDot ℓ v := by
  have h : r • v = ((r : ℝ) : ℂ) • v := by
    ext i; simp [PiLp.smul_apply, Complex.real_smul]
  rw [h, kDot_smul]

private lemma conjVec_add (u v : Vec3C) : conjVec (u + v) = conjVec u + conjVec v := by
  ext i; simp [conjVec]

private lemma conjVec_zero : conjVec 0 = 0 := by
  ext i; simp [conjVec]

private lemma conjVec_csmul (z : ℂ) (v : Vec3C) :
    conjVec (z • v) = starRingEnd ℂ z • conjVec v := by
  ext i; simp [conjVec]

private lemma conjVec_rsmul (r : ℝ) (v : Vec3C) :
    conjVec (r • v) = r • conjVec v := by
  ext i; simp [conjVec, PiLp.smul_apply, Complex.real_smul]

private lemma conjVec_freqToVec3C (k : Freq) : conjVec (freqToVec3C k) = freqToVec3C k := by
  ext i; simp [conjVec, freqToVec3C]

private lemma conjVec_realToVec3C (e : Vec3R) : conjVec (realToVec3C e) = realToVec3C e := by
  ext i; simp [conjVec, realToVec3C]

private lemma freqNorm_sq_eq (ℓ : Freq) : freqNorm ℓ ^ 2 = freqNormSq ℓ :=
  Real.sq_sqrt (by unfold freqNormSq; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- Construct `h_N` as a concrete `WienerField` for any admissible pulse triple and `N ≥ 1`. -/
noncomputable def pulseDataField (k n : Freq) (e : Vec3R) (N : ℕ) (a b c : ℝ)
    (htrip : IsPulseTriple k e n) (hN : 0 < N) : WienerField where
  hat := pulseDataHat k n e N a b c
  real_symm := fun ℓ => by
    unfold pulseDataHat
    set M : ℝ := 2 * Real.pi * (N : ℝ) * freqNorm n
    set m1 : Freq := (N : ℤ) • n
    set m2 : Freq := m1 + k
    set c1 : Vec3C := ((M * a / (2 * freqNorm k) : ℝ) : ℂ) • freqToVec3C k
    set c2 : Vec3C := ((M / 2 : ℝ) : ℂ) • (((b : ℂ) - Complex.I * (c : ℂ)) • realToVec3C e)
    set c2bar : Vec3C := ((M / 2 : ℝ) : ℂ) • (((b : ℂ) + Complex.I * (c : ℂ)) • realToVec3C e)
    have hconj_c1 : conjVec c1 = c1 := by
      dsimp [c1]; rw [conjVec_rsmul, conjVec_freqToVec3C]
    have hconj_c2 : conjVec c2 = c2bar := by
      dsimp [c2, c2bar]; rw [conjVec_rsmul, conjVec_csmul, conjVec_realToVec3C]
      congr 2; simp [Complex.conj_I]
    have hconj_c2b : conjVec c2bar = c2 := by
      dsimp [c2, c2bar]; rw [conjVec_rsmul, conjVec_csmul, conjVec_realToVec3C]
      congr 2; simp [Complex.conj_I, sub_eq_add_neg]
    have hite : ∀ (P : Prop) [Decidable P] (v : Vec3C),
        conjVec (if P then v else 0) = if P then conjVec v else 0 := by
      intro P _ v; split_ifs <;> simp [conjVec_zero]
    have h1 : (-ℓ = m1) ↔ (ℓ = -m1) := neg_eq_iff_eq_neg
    have h2 : (-ℓ = -m1) ↔ (ℓ = m1) := neg_inj
    have h3 : (-ℓ = m2) ↔ (ℓ = -m2) := neg_eq_iff_eq_neg
    have h4 : (-ℓ = -m2) ↔ (ℓ = m2) := neg_inj
    change (if -ℓ = m1 then c1 else 0) + (if -ℓ = -m1 then c1 else 0) +
        (if -ℓ = m2 then c2 else 0) + (if -ℓ = -m2 then c2bar else 0) =
      conjVec ((if ℓ = m1 then c1 else 0) + (if ℓ = -m1 then c1 else 0) +
        (if ℓ = m2 then c2 else 0) + (if ℓ = -m2 then c2bar else 0))
    simp only [conjVec_add, hite, hconj_c1, hconj_c2, hconj_c2b, h1, h2, h3, h4]
    abel
  mean_zero := by
    obtain ⟨hk, _, _, _, hn, hkn, _⟩ := htrip
    unfold pulseDataHat
    have hN0 : (N : ℤ) ≠ 0 := by omega
    have hm1 : (N : ℤ) • n ≠ 0 := fun h =>
      hN0 (freq_orth_combo_eq_zero hk hn hkn (show (N : ℤ) • n + (0 : ℤ) • k = 0 by
        rw [zero_smul, add_zero]; exact h)).1
    have hm2 : (N : ℤ) • n + k ≠ 0 := fun h =>
      hN0 (freq_orth_combo_eq_zero hk hn hkn (show (N : ℤ) • n + (1 : ℤ) • k = 0 by
        rw [one_smul]; exact h)).1
    have hnm1 : -((N : ℤ) • n) ≠ 0 := neg_ne_zero.mpr hm1
    have hnm2 : -((N : ℤ) • n + k) ≠ 0 := neg_ne_zero.mpr hm2
    simp only [hm1.symm, hm2.symm, hnm1.symm, hnm2.symm, ↓reduceIte, add_zero]
  div_free := fun ℓ => by
    obtain ⟨hk, _, hke, _, hn, hkn, hne⟩ := htrip
    unfold pulseDataHat
    simp only [kDot_add_right]
    have hnk : freqDot n k = 0 := by
      unfold freqDot at hkn ⊢; simpa only [mul_comm] using hkn
    have hterm1 : kDot ℓ (if ℓ = (N : ℤ) • n then
        ((2 * Real.pi * (N : ℝ) * freqNorm n * a / (2 * freqNorm k) : ℝ) : ℂ) • freqToVec3C k else 0) = 0 := by
      split_ifs with h
      · rw [h, kDot_zsmul, kDot_smul, kDot_freqToVec3C_eq_freqDot, hnk]; simp
      · unfold kDot; simp
    have hterm2 : kDot ℓ (if ℓ = -((N : ℤ) • n) then
        ((2 * Real.pi * (N : ℝ) * freqNorm n * a / (2 * freqNorm k) : ℝ) : ℂ) • freqToVec3C k else 0) = 0 := by
      split_ifs with h
      · rw [h, kDot_neg, kDot_zsmul, kDot_smul, kDot_freqToVec3C_eq_freqDot, hnk]; simp
      · unfold kDot; simp
    have hterm3 : kDot ℓ (if ℓ = (N : ℤ) • n + k then
        ((2 * Real.pi * (N : ℝ) * freqNorm n / 2 : ℝ) : ℂ) •
          (((b : ℂ) - Complex.I * (c : ℂ)) • realToVec3C e) else 0) = 0 := by
      split_ifs with h
      · rw [h, kDot_smul, kDot_smul, kDot_add, kDot_zsmul, kDot_realToVec3C, kDot_realToVec3C,
          hne, hke]; simp
      · unfold kDot; simp
    have hterm4 : kDot ℓ (if ℓ = -((N : ℤ) • n + k) then
        ((2 * Real.pi * (N : ℝ) * freqNorm n / 2 : ℝ) : ℂ) •
          (((b : ℂ) + Complex.I * (c : ℂ)) • realToVec3C e) else 0) = 0 := by
      split_ifs with h
      · rw [h, kDot_smul, kDot_smul, kDot_neg, kDot_add, kDot_zsmul, kDot_realToVec3C,
          kDot_realToVec3C, hne, hke]; simp
      · unfold kDot; simp
    rw [hterm1, hterm2, hterm3, hterm4]; simp
  summable_norm := by
    let m1 : Freq := (N : ℤ) • n
    let m2 : Freq := m1 + k
    refine summable_of_ne_finset_zero (s := ({m1, -m1, m2, -m2} : Finset Freq)) (fun ℓ hℓ => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hℓ
    have h0 : pulseDataHat k n e N a b c ℓ = 0 := by
      unfold pulseDataHat
      dsimp only
      simp only [show ℓ ≠ (N : ℤ) • n from hℓ.1, show ℓ ≠ -((N : ℤ) • n) from hℓ.2.1,
        show ℓ ≠ (N : ℤ) • n + k from hℓ.2.2.1, show ℓ ≠ -((N : ℤ) • n + k) from hℓ.2.2.2,
        ↓reduceIte, add_zero]
    rw [h0, norm_zero]

/-- Heat evolution `H(t) = e^{tΔ} h_N` as a `WienerField`. -/
noncomputable def pulseHeatField (k n : Freq) (e : Vec3R) (N : ℕ) (a b c : ℝ)
    (htrip : IsPulseTriple k e n) (hN : 0 < N) (t : ℝ) : WienerField where
  hat := heatHat t (pulseDataField k n e N a b c htrip hN)
  real_symm := fun ℓ => by
    unfold heatHat
    rw [freqNorm_neg, (pulseDataField k n e N a b c htrip hN).real_symm ℓ,
      conjVec_csmul, Complex.conj_ofReal]
  mean_zero := by
    unfold heatHat
    rw [(pulseDataField k n e N a b c htrip hN).mean_zero, smul_zero]
  div_free := fun ℓ => by
    unfold heatHat
    rw [kDot_smul, (pulseDataField k n e N a b c htrip hN).div_free ℓ, mul_zero]
  summable_norm := by
    let m1 : Freq := (N : ℤ) • n
    let m2 : Freq := m1 + k
    refine summable_of_ne_finset_zero (s := ({m1, -m1, m2, -m2} : Finset Freq)) (fun ℓ hℓ => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hℓ
    have h0 : pulseDataHat k n e N a b c ℓ = 0 := by
      unfold pulseDataHat
      dsimp only
      simp only [show ℓ ≠ (N : ℤ) • n from hℓ.1, show ℓ ≠ -((N : ℤ) • n) from hℓ.2.1,
        show ℓ ≠ (N : ℤ) • n + k from hℓ.2.2.1, show ℓ ≠ -((N : ℤ) • n + k) from hℓ.2.2.2,
        ↓reduceIte, add_zero]
    change ‖((Real.exp (-(2 * Real.pi * freqNorm ℓ) ^ 2 * t) : ℝ) : ℂ) •
        pulseDataHat k n e N a b c ℓ‖ = 0
    rw [h0, smul_zero, norm_zero]

/-- **Exact Pulse Bilinear Calculation (Section 2 Eq. (6)):**
For any admissible pulse triple `(k, e, n)` and `N ≥ 1`, let `H(t) = e^{tΔ} h_N`,
`K = 2π|k|`, and `M = 2π N |n|`. Then for every `t : ℝ` and every wavevector `ℓ : Freq`,
`duhamelHat H H t ℓ = exp(-K² t) (1 - exp(-2 M² t)) [D_hat(ℓ) + exp(-2 M² t) G_{2α+β}_hat(ℓ)]`. -/
theorem pulse_duhamel_exact (k n : Freq) (e : Vec3R) (N : ℕ) (a b c : ℝ)
    (htrip : IsPulseTriple k e n) (hN : 0 < N) (t : ℝ) (ℓ : Freq) :
    let H := pulseHeatField k n e N a b c htrip hN
    let K := 2 * Real.pi * freqNorm k
    let M := 2 * Real.pi * (N : ℝ) * freqNorm n
    duhamelHat H H t ℓ =
      ((Real.exp (-K ^ 2 * t) * (1 - Real.exp (-2 * M ^ 2 * t)) : ℝ) : ℂ) •
        (pulseOutputHat k e a b c ℓ +
          ((Real.exp (-2 * M ^ 2 * t) : ℝ) : ℂ) • pulseFastOutputHat k n e N a b c ℓ) := by
  dsimp only
  have htrip' := htrip
  obtain ⟨hk, he_norm, hke, _, hn, hkn, hne⟩ := htrip'
  set K : ℝ := 2 * Real.pi * freqNorm k
  set M : ℝ := 2 * Real.pi * (N : ℝ) * freqNorm n
  set m1 : Freq := (N : ℤ) • n
  set m2 : Freq := m1 + k
  set m3 : Freq := (2 * (N : ℤ)) • n + k
  have hN_ne : (N : ℤ) ≠ 0 := by omega
  have hfk_pos : 0 < freqNorm k := Real.sqrt_pos.mpr (freqNormSq_pos_of_ne_zero hk)
  have hfn_pos : 0 < freqNorm n := Real.sqrt_pos.mpr (freqNormSq_pos_of_ne_zero hn)
  -- Squared frequency identities
  have hsq_k : (2 * Real.pi * freqNorm k) ^ 2 = K ^ 2 := rfl
  have hsq_nk : (2 * Real.pi * freqNorm (-k)) ^ 2 = K ^ 2 := by rw [freqNorm_neg]
  have hsq_m1 : (2 * Real.pi * freqNorm m1) ^ 2 = M ^ 2 := by
    rw [mul_pow, freqNorm_sq_eq, freqNormSq_zsmul]
    dsimp [M]; rw [mul_pow, mul_pow, freqNorm_sq_eq]; push_cast; ring
  have hsq_nm1 : (2 * Real.pi * freqNorm (-m1)) ^ 2 = M ^ 2 := by rw [freqNorm_neg, hsq_m1]
  have horth_m1k : freqDot m1 k = 0 := by
    unfold freqDot at hkn ⊢
    have : ∀ i : Fin 3, (m1 i : ℝ) * (k i : ℝ) = (N : ℝ) * ((k i : ℝ) * (n i : ℝ)) := fun i => by
      dsimp [m1]; simp only [Int.cast_mul, Int.cast_natCast]; ring
    simp_rw [this, ← Finset.mul_sum, hkn, mul_zero]
  have hm1e : kDotVecR m1 e = 0 := by
    unfold kDotVecR at hne ⊢
    have : ∀ i : Fin 3, (m1 i : ℝ) * e i = (N : ℝ) * ((n i : ℝ) * e i) := fun i => by
      dsimp [m1]; simp only [Int.cast_mul, Int.cast_natCast]; ring
    simp_rw [this, ← Finset.mul_sum, hne, mul_zero]
  have hsq_k_expand : (2 * Real.pi) ^ 2 * freqNormSq k = K ^ 2 := by
    dsimp [K]; rw [← freqNorm_sq_eq k]; ring
  have hsq_m2 : (2 * Real.pi * freqNorm m2) ^ 2 = M ^ 2 + K ^ 2 := by
    rw [mul_pow, freqNorm_sq_eq, freqNormSq_pythag horth_m1k, mul_add]
    have h1 : (2 * Real.pi) ^ 2 * freqNormSq m1 = M ^ 2 := by
      have := hsq_m1; rwa [mul_pow, freqNorm_sq_eq] at this
    linarith [hsq_k_expand]
  have hsq_nm2 : (2 * Real.pi * freqNorm (-m2)) ^ 2 = M ^ 2 + K ^ 2 := by rw [freqNorm_neg, hsq_m2]
  have horth_2m1k : freqDot ((2 * (N : ℤ)) • n) k = 0 := by
    unfold freqDot at hkn ⊢
    have : ∀ i : Fin 3, (((2 * (N : ℤ)) • n) i : ℝ) * (k i : ℝ) =
        (2 * (N : ℝ)) * ((k i : ℝ) * (n i : ℝ)) := fun i => by
      simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]; ring
    simp_rw [this, ← Finset.mul_sum, hkn, mul_zero]
  have hsq_m3 : (2 * Real.pi * freqNorm m3) ^ 2 = 4 * M ^ 2 + K ^ 2 := by
    rw [mul_pow, freqNorm_sq_eq, freqNormSq_pythag horth_2m1k, freqNormSq_zsmul, mul_add]
    have h1 : (2 * Real.pi) ^ 2 * (((2 * (N : ℤ) : ℤ) : ℝ) ^ 2 * freqNormSq n) = 4 * M ^ 2 := by
      dsimp [M]; rw [← freqNorm_sq_eq n]; push_cast; ring
    linarith [hsq_k_expand]
  have hsq_nm3 : (2 * Real.pi * freqNorm (-m3)) ^ 2 = 4 * M ^ 2 + K ^ 2 := by rw [freqNorm_neg, hsq_m3]
  -- Pairwise distinctness
  have hcombo : ∀ α β : ℤ, α • n + β • k = 0 → α = 0 ∧ β = 0 :=
    fun α β h => freq_orth_combo_eq_zero hk hn hkn h
  have hdistinct_in : m1 ≠ -m1 ∧ m1 ≠ m2 ∧ m1 ≠ -m2 ∧ -m1 ≠ m2 ∧ -m1 ≠ -m2 ∧ m2 ≠ -m2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; have h0 := (hcombo (2 * (N : ℤ)) 0 (by
        ext i; have hi := congrFun h i
        simp only [m1, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        linarith)).1; omega
    · intro h; have h0 := (hcombo 0 (-1) (by
        ext i; have hi := congrFun h i
        simp only [m1, m2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        linarith)).2; omega
    · intro h; have h0 := (hcombo (2 * (N : ℤ)) 1 (by
        ext i; have hi := congrFun h i
        simp only [m1, m2, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        linarith)).1; omega
    · intro h; have h0 := (hcombo (2 * (N : ℤ)) 1 (by
        ext i; have hi := congrFun h i
        simp only [m1, m2, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        linarith)).1; omega
    · intro h; have h0 := (hcombo 0 1 (by
        ext i; have hi := congrFun h i
        simp only [m1, m2, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        linarith)).2; omega
    · intro h; have h0 := (hcombo (2 * (N : ℤ)) 2 (by
        ext i; have hi := congrFun h i
        simp only [m1, m2, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        linarith)).1; omega
  have hpair_disj : ∀ (h1 : ℓ = k ∨ ℓ = -k) (h2 : ℓ = m3 ∨ ℓ = -m3), False := by
    intro h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h
    · have := (hcombo (2 * (N : ℤ)) 0 (by
        ext i; have hi := congrFun h i
        simp only [m3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linarith)).1; omega
    · have := (hcombo (2 * (N : ℤ)) 2 (by
        ext i; have hi := congrFun h i
        simp only [m3, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linarith)).1; omega
    · have := (hcombo (2 * (N : ℤ)) 2 (by
        ext i; have hi := congrFun h i
        simp only [m3, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linarith)).1; omega
    · have := (hcombo (2 * (N : ℤ)) 0 (by
        ext i; have hi := congrFun h i
        simp only [m3, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linarith)).1; omega
  have hk_ne_nk : k ≠ -k := fun h => hk (by
    have := (hcombo 0 2 (by
      ext i; have hi := congrFun h i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linarith)).2
    omega)
  have hm3_ne_nm3 : m3 ≠ -m3 := fun h =>
    hN_ne (by
      have := (hcombo (4 * (N : ℤ)) 2 (by
        ext i; have hi := congrFun h i
        simp only [m3, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linarith)).1; omega)
  have hk_ne_m3 : k ≠ m3 := fun h =>
    hN_ne (by
      have := (hcombo (2 * (N : ℤ)) 0 (by
        ext i; have hi := congrFun h i
        simp only [m3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linarith)).1; omega)
  have hnk_ne_nm3 : -k ≠ -m3 := fun h => hk_ne_m3 (neg_inj.mp h)
  let H := pulseHeatField k n e N a b c htrip hN
  let c1 : Vec3C := ((M * a / (2 * freqNorm k) : ℝ) : ℂ) • freqToVec3C k
  let c2 : Vec3C := ((M / 2 : ℝ) : ℂ) • (((b : ℂ) - Complex.I * (c : ℂ)) • realToVec3C e)
  let c2bar : Vec3C := ((M / 2 : ℝ) : ℂ) • (((b : ℂ) + Complex.I * (c : ℂ)) • realToVec3C e)
  have hH_m1 : ∀ s, (H s).hat m1 = ((Real.exp (-M ^ 2 * s) : ℝ) : ℂ) • c1 := fun s => by
    change ((Real.exp (-(2 * Real.pi * freqNorm m1) ^ 2 * s) : ℝ) : ℂ) • pulseDataHat k n e N a b c m1 = _
    rw [hsq_m1]; unfold pulseDataHat
    change ((Real.exp (-M ^ 2 * s) : ℝ) : ℂ) •
        ((if m1 = m1 then c1 else 0) + (if m1 = -m1 then c1 else 0) +
         (if m1 = m2 then c2 else 0) + (if m1 = -m2 then c2bar else 0)) = _
    simp only [↓reduceIte, hdistinct_in.1, hdistinct_in.2.1, hdistinct_in.2.2.1, add_zero]
  have hH_nm1 : ∀ s, (H s).hat (-m1) = ((Real.exp (-M ^ 2 * s) : ℝ) : ℂ) • c1 := fun s => by
    change ((Real.exp (-(2 * Real.pi * freqNorm (-m1)) ^ 2 * s) : ℝ) : ℂ) • pulseDataHat k n e N a b c (-m1) = _
    rw [hsq_nm1]; unfold pulseDataHat
    change ((Real.exp (-M ^ 2 * s) : ℝ) : ℂ) •
        ((if -m1 = m1 then c1 else 0) + (if -m1 = -m1 then c1 else 0) +
         (if -m1 = m2 then c2 else 0) + (if -m1 = -m2 then c2bar else 0)) = _
    simp only [↓reduceIte, hdistinct_in.1.symm, hdistinct_in.2.2.2.1, hdistinct_in.2.2.2.2.1, zero_add, add_zero]
  have hH_m2 : ∀ s, (H s).hat m2 = ((Real.exp (-(M ^ 2 + K ^ 2) * s) : ℝ) : ℂ) • c2 := fun s => by
    change ((Real.exp (-(2 * Real.pi * freqNorm m2) ^ 2 * s) : ℝ) : ℂ) • pulseDataHat k n e N a b c m2 = _
    rw [hsq_m2]; unfold pulseDataHat
    change ((Real.exp (-(M ^ 2 + K ^ 2) * s) : ℝ) : ℂ) •
        ((if m2 = m1 then c1 else 0) + (if m2 = -m1 then c1 else 0) +
         (if m2 = m2 then c2 else 0) + (if m2 = -m2 then c2bar else 0)) = _
    simp only [↓reduceIte, hdistinct_in.2.1.symm, hdistinct_in.2.2.2.1.symm, hdistinct_in.2.2.2.2.2, zero_add, add_zero]
  have hH_nm2 : ∀ s, (H s).hat (-m2) = ((Real.exp (-(M ^ 2 + K ^ 2) * s) : ℝ) : ℂ) • c2bar := fun s => by
    change ((Real.exp (-(2 * Real.pi * freqNorm (-m2)) ^ 2 * s) : ℝ) : ℂ) • pulseDataHat k n e N a b c (-m2) = _
    rw [hsq_nm2]; unfold pulseDataHat
    change ((Real.exp (-(M ^ 2 + K ^ 2) * s) : ℝ) : ℂ) •
        ((if -m2 = m1 then c1 else 0) + (if -m2 = -m1 then c1 else 0) +
         (if -m2 = m2 then c2 else 0) + (if -m2 = -m2 then c2bar else 0)) = _
    simp only [↓reduceIte, hdistinct_in.2.2.1.symm, hdistinct_in.2.2.2.2.1.symm, hdistinct_in.2.2.2.2.2.symm, zero_add]
  have hH_other : ∀ s (p : Freq), p ∉ ({m1, -m1, m2, -m2} : Finset Freq) → (H s).hat p = 0 := by
    intro s p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    change ((Real.exp (-(2 * Real.pi * freqNorm p) ^ 2 * s) : ℝ) : ℂ) • pulseDataHat k n e N a b c p = 0
    unfold pulseDataHat
    have h0 : (if p = m1 then c1 else 0) + (if p = -m1 then c1 else 0) +
        (if p = m2 then c2 else 0) + (if p = -m2 then c2bar else 0) = 0 := by
      simp only [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, ↓reduceIte, add_zero]
    change ((Real.exp (-(2 * Real.pi * freqNorm p) ^ 2 * s) : ℝ) : ℂ) •
        ((if p = m1 then c1 else 0) + (if p = -m1 then c1 else 0) +
         (if p = m2 then c2 else 0) + (if p = -m2 then c2bar else 0)) = 0
    rw [h0, smul_zero]
  have hkm1 : kDot m1 (freqToVec3C k) = 0 := by
    rw [kDot_freqToVec3C_eq_freqDot, horth_m1k]; simp
  have hkm1_c1 : kDot m1 c1 = 0 := by
    dsimp [c1]; rw [kDot_rsmul, hkm1, mul_zero]
  have hkdot_c1 : kDot k c1 = ((M * a * freqNorm k / 2 : ℝ) : ℂ) := by
    dsimp [c1]
    rw [kDot_rsmul, kDot_freqToVec3C, ← Complex.ofReal_mul]
    congr 1; rw [← freqNorm_sq_eq k]; field_simp [hfk_pos.ne']
  have hm3_dot_c1 : kDot m3 c1 = kDot k c1 := by
    dsimp [m3, c1]
    rw [kDot_add, kDot_rsmul, kDot_rsmul, kDot_freqToVec3C_eq_freqDot, horth_2m1k]; simp
  have hkdot_c2 : ∀ (p : Freq), kDotVecR p e = 0 → kDot p c2 = 0 := fun p hp => by
    dsimp [c2]; rw [kDot_rsmul, kDot_smul, kDot_realToVec3C, hp]; simp
  have hkdot_c2bar : ∀ (p : Freq), kDotVecR p e = 0 → kDot p c2bar = 0 := fun p hp => by
    dsimp [c2bar]; rw [kDot_rsmul, kDot_smul, kDot_realToVec3C, hp]; simp
  have hkdot_m2_e : kDotVecR m2 e = 0 := by
    dsimp [m2]; unfold kDotVecR at hke hm1e ⊢
    simp_rw [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
    linarith
  have hdiv_exact : ∀ s : ℝ,
      -lerayProj ℓ (divTensorHat (H s) (H s) ℓ) =
        ((2 * M ^ 2 * Real.exp (-(2 * M ^ 2 + K ^ 2) * s) : ℝ) : ℂ) •
          (pulseOutputHat k e a b c ℓ + pulseFastOutputHat k n e N a b c ℓ) := by
    intro s
    have hsum4 : divTensorHat (H s) (H s) ℓ =
        (2 * Real.pi * Complex.I) •
          ((kDot ℓ ((H s).hat (ℓ - m1))) • (H s).hat m1 +
           (kDot ℓ ((H s).hat (ℓ - (-m1)))) • (H s).hat (-m1) +
           (kDot ℓ ((H s).hat (ℓ - m2))) • (H s).hat m2 +
           (kDot ℓ ((H s).hat (ℓ - (-m2)))) • (H s).hat (-m2)) := by
      unfold divTensorHat
      congr 1
      rw [tsum_eq_sum (s := ({m1, -m1, m2, -m2} : Finset Freq))
        (fun p hp => by rw [hH_other s p hp, smul_zero])]
      rw [Finset.sum_insert (by simp [hdistinct_in.1, hdistinct_in.2.1, hdistinct_in.2.2.1]),
        Finset.sum_insert (by simp [hdistinct_in.2.2.2.1, hdistinct_in.2.2.2.2.1]),
        Finset.sum_insert (by simp [hdistinct_in.2.2.2.2.2]),
        Finset.sum_singleton]
      abel
    have hkill_pm1 : ∀ (q_sign : Freq), (q_sign = m1 ∨ q_sign = -m1) →
        kDot ℓ ((H s).hat (ℓ - q_sign)) = 0 := by
      intro q_sign hq
      have hq_c1 : kDot q_sign c1 = 0 := by
        rcases hq with rfl | rfl
        · exact hkm1_c1
        · rw [kDot_neg, hkm1_c1, neg_zero]
      have hq_e : kDotVecR q_sign e = 0 := by
        rcases hq with rfl | rfl
        · exact hm1e
        · unfold kDotVecR at hm1e ⊢
          simp_rw [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]; linarith
      by_cases h1 : ℓ - q_sign = m1
      · have hℓ : ℓ = m1 + q_sign := eq_add_of_sub_eq h1
        rw [h1, hH_m1, kDot_smul, hℓ, kDot_add, hkm1_c1, hq_c1, add_zero, mul_zero]
      · by_cases h2 : ℓ - q_sign = -m1
        · have hℓ : ℓ = -m1 + q_sign := eq_add_of_sub_eq h2
          rw [h2, hH_nm1, kDot_smul, hℓ, kDot_add, kDot_neg, hkm1_c1, hq_c1]; simp
        · by_cases h3 : ℓ - q_sign = m2
          · have hℓ : ℓ = m2 + q_sign := eq_add_of_sub_eq h3
            rw [h3, hH_m2, kDot_smul, hℓ, kDot_add, hkdot_c2 m2 hkdot_m2_e,
              hkdot_c2 q_sign hq_e, add_zero, mul_zero]
          · by_cases h4 : ℓ - q_sign = -m2
            · have hℓ : ℓ = -m2 + q_sign := eq_add_of_sub_eq h4
              rw [h4, hH_nm2, kDot_smul, hℓ, kDot_add, kDot_neg, hkdot_c2bar m2 hkdot_m2_e,
                hkdot_c2bar q_sign hq_e]; simp
            · rw [hH_other s (ℓ - q_sign) (by simp [h1, h2, h3, h4])]; unfold kDot; simp
    have hcoeff_m2 : kDot ℓ ((H s).hat (ℓ - m2)) =
        (if ℓ = k then ((Real.exp (-M ^ 2 * s) * (M * a * freqNorm k / 2) : ℝ) : ℂ) else 0) +
        (if ℓ = m3 then ((Real.exp (-M ^ 2 * s) * (M * a * freqNorm k / 2) : ℝ) : ℂ) else 0) := by
      by_cases h1 : ℓ = k
      · rw [h1]
        have hsub : k - m2 = -m1 := by ext i; dsimp [m2]; simp
        rw [hsub, hH_nm1, kDot_smul, hkdot_c1, ← Complex.ofReal_mul]
        simp only [↓reduceIte, hk_ne_m3, add_zero]
      · by_cases h2 : ℓ = m3
        · rw [h2]
          have hsub : m3 - m2 = m1 := by ext i; dsimp [m3, m2, m1]; simp; ring
          rw [hsub, hH_m1, kDot_smul, hm3_dot_c1, hkdot_c1, ← Complex.ofReal_mul]
          simp only [↓reduceIte, hk_ne_m3.symm, zero_add]
        · simp only [h1, h2, ↓reduceIte, add_zero]
          have hne1 : ℓ - m2 ≠ m1 := fun h => h2 (by
            have h' := eq_add_of_sub_eq h
            ext i; have hi := congrFun h' i
            simp only [m3, m2, m1, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith)
          have hne2 : ℓ - m2 ≠ -m1 := fun h => h1 (by
            have h' := eq_add_of_sub_eq h
            ext i; have hi := congrFun h' i
            simp only [m2, m1, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith)
          by_cases h3 : ℓ - m2 = m2
          · have hℓ : ℓ = m2 + m2 := eq_add_of_sub_eq h3
            rw [h3, hH_m2, kDot_smul, hℓ, kDot_add, hkdot_c2 m2 hkdot_m2_e, add_zero, mul_zero]
          · by_cases h4 : ℓ - m2 = -m2
            · have hℓ : ℓ = 0 := by have := eq_add_of_sub_eq h4; simpa using this
              rw [hℓ]; unfold kDot; simp
            · rw [hH_other s (ℓ - m2) (by simp [hne1, hne2, h3, h4])]; unfold kDot; simp
    have hcoeff_nm2 : kDot ℓ ((H s).hat (ℓ - (-m2))) =
        (if ℓ = -k then -((Real.exp (-M ^ 2 * s) * (M * a * freqNorm k / 2) : ℝ) : ℂ) else 0) +
        (if ℓ = -m3 then -((Real.exp (-M ^ 2 * s) * (M * a * freqNorm k / 2) : ℝ) : ℂ) else 0) := by
      by_cases h1 : ℓ = -k
      · rw [h1]
        have hsub : -k - (-m2) = m1 := by ext i; dsimp [m2]; simp
        rw [hsub, hH_m1, kDot_smul, kDot_neg, hkdot_c1, mul_neg, ← Complex.ofReal_mul]
        simp only [↓reduceIte, hnk_ne_nm3, add_zero]
      · by_cases h2 : ℓ = -m3
        · rw [h2]
          have hsub : -m3 - (-m2) = -m1 := by ext i; dsimp [m3, m2, m1]; simp; ring
          rw [hsub, hH_nm1, kDot_smul, kDot_neg, hm3_dot_c1, hkdot_c1, mul_neg, ← Complex.ofReal_mul]
          simp only [↓reduceIte, hnk_ne_nm3.symm, zero_add]
        · simp only [h1, h2, ↓reduceIte, add_zero]
          have hne1 : ℓ - (-m2) ≠ m1 := fun h => h1 (by
            have h' := eq_add_of_sub_eq h
            ext i; have hi := congrFun h' i
            simp only [m2, m1, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith)
          have hne2 : ℓ - (-m2) ≠ -m1 := fun h => h2 (by
            have h' := eq_add_of_sub_eq h
            ext i; have hi := congrFun h' i
            simp only [m3, m2, m1, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith)
          by_cases h3 : ℓ - (-m2) = m2
          · have hℓ : ℓ = 0 := by have := eq_add_of_sub_eq h3; simpa using this
            rw [hℓ]; unfold kDot; simp
          · by_cases h4 : ℓ - (-m2) = -m2
            · have hℓ : ℓ = -m2 + (-m2) := eq_add_of_sub_eq h4
              rw [h4, hH_nm2, kDot_smul, hℓ, kDot_add, kDot_neg, hkdot_c2bar m2 hkdot_m2_e]; simp
            · have hnot : ℓ - (-m2) ∉ ({m1, -m1, m2, -m2} : Finset Freq) := by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨hne1, hne2, h3, h4⟩
              rw [hH_other s (ℓ - (-m2)) hnot]; unfold kDot; simp
    rw [hsum4, hkill_pm1 m1 (Or.inl rfl), hkill_pm1 (-m1) (Or.inr rfl), zero_smul, zero_smul,
      zero_add, zero_add, hcoeff_m2, hcoeff_nm2, hH_m2, hH_nm2]
    have hexp_mul : Real.exp (-M ^ 2 * s) * Real.exp (-(M ^ 2 + K ^ 2) * s)
        = Real.exp (-(2 * M ^ 2 + K ^ 2) * s) := by
      rw [← Real.exp_add]; congr 1; ring
    have hdpos_eq :
        (2 * Real.pi * Complex.I) •
          (((Real.exp (-M ^ 2 * s) * (M * a * freqNorm k / 2) : ℝ) : ℂ) •
            (((Real.exp (-(M ^ 2 + K ^ 2) * s) : ℝ) : ℂ) • c2))
        = -(((2 * M ^ 2 * Real.exp (-(2 * M ^ 2 + K ^ 2) * s) : ℝ) : ℂ) •
            (((K * a / 8 : ℝ) : ℂ) • ((-(c : ℂ) - Complex.I * (b : ℂ)) • realToVec3C e))) := by
      ext i
      simp only [c2, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, Complex.real_smul,
        Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      have hK : (K : ℂ) = 2 * (Real.pi : ℂ) * (freqNorm k : ℂ) := by
        dsimp [K]; push_cast; ring
      have hexpC : (Real.exp (-M ^ 2 * s) : ℂ) * (Real.exp (-(M ^ 2 + K ^ 2) * s) : ℂ)
          = (Real.exp (-(2 * M ^ 2 + K ^ 2) * s) : ℂ) := by
        rw [← Complex.ofReal_mul, hexp_mul]
      rw [hK, ← hexpC]
      linear_combination (-(Real.exp (-M ^ 2 * s) : ℂ) * (Real.exp (-(M ^ 2 + K ^ 2) * s) : ℂ) *
          ((M : ℂ) ^ 2 * (a : ℂ) * (Real.pi : ℂ) * (freqNorm k : ℂ) * (c : ℂ)) / 2 *
          (realToVec3C e) i) * hI2
    have hdneg_eq :
        (2 * Real.pi * Complex.I) •
          ((-((Real.exp (-M ^ 2 * s) * (M * a * freqNorm k / 2) : ℝ) : ℂ)) •
            (((Real.exp (-(M ^ 2 + K ^ 2) * s) : ℝ) : ℂ) • c2bar))
        = -(((2 * M ^ 2 * Real.exp (-(2 * M ^ 2 + K ^ 2) * s) : ℝ) : ℂ) •
            (((K * a / 8 : ℝ) : ℂ) • ((-(c : ℂ) + Complex.I * (b : ℂ)) • realToVec3C e))) := by
      ext i
      simp only [c2bar, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, Complex.real_smul,
        Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      have hK : (K : ℂ) = 2 * (Real.pi : ℂ) * (freqNorm k : ℂ) := by
        dsimp [K]; push_cast; ring
      have hexpC : (Real.exp (-M ^ 2 * s) : ℂ) * (Real.exp (-(M ^ 2 + K ^ 2) * s) : ℂ)
          = (Real.exp (-(2 * M ^ 2 + K ^ 2) * s) : ℂ) := by
        rw [← Complex.ofReal_mul, hexp_mul]
      rw [hK, ← hexpC]
      linear_combination (-(Real.exp (-M ^ 2 * s) : ℂ) * (Real.exp (-(M ^ 2 + K ^ 2) * s) : ℂ) *
          ((M : ℂ) ^ 2 * (a : ℂ) * (Real.pi : ℂ) * (freqNorm k : ℂ) * (c : ℂ)) / 2 *
          (realToVec3C e) i) * hI2
    have hval :
        (2 * Real.pi * Complex.I) •
          (((if ℓ = k then ((Real.exp (-M ^ 2 * s) * (M * a * freqNorm k / 2) : ℝ) : ℂ) else 0) +
            (if ℓ = m3 then ((Real.exp (-M ^ 2 * s) * (M * a * freqNorm k / 2) : ℝ) : ℂ) else 0)) •
              (((Real.exp (-(M ^ 2 + K ^ 2) * s) : ℝ) : ℂ) • c2) +
           ((if ℓ = -k then -((Real.exp (-M ^ 2 * s) * (M * a * freqNorm k / 2) : ℝ) : ℂ) else 0) +
            (if ℓ = -m3 then -((Real.exp (-M ^ 2 * s) * (M * a * freqNorm k / 2) : ℝ) : ℂ) else 0)) •
              (((Real.exp (-(M ^ 2 + K ^ 2) * s) : ℝ) : ℂ) • c2bar))
        = -(((2 * M ^ 2 * Real.exp (-(2 * M ^ 2 + K ^ 2) * s) : ℝ) : ℂ) •
            (pulseOutputHat k e a b c ℓ + pulseFastOutputHat k n e N a b c ℓ)) := by
      have hval_fold :
          pulseOutputHat k e a b c ℓ + pulseFastOutputHat k n e N a b c ℓ =
          ((if ℓ = k then ((K * a / 8 : ℝ) : ℂ) • ((-(c : ℂ) - Complex.I * (b : ℂ)) • realToVec3C e) else 0) +
           (if ℓ = -k then ((K * a / 8 : ℝ) : ℂ) • ((-(c : ℂ) + Complex.I * (b : ℂ)) • realToVec3C e) else 0)) +
          ((if ℓ = m3 then ((K * a / 8 : ℝ) : ℂ) • ((-(c : ℂ) - Complex.I * (b : ℂ)) • realToVec3C e) else 0) +
           (if ℓ = -m3 then ((K * a / 8 : ℝ) : ℂ) • ((-(c : ℂ) + Complex.I * (b : ℂ)) • realToVec3C e) else 0)) := rfl
      rw [hval_fold]
      by_cases h1 : ℓ = k
      · have h2 : ℓ ≠ -k := h1 ▸ hk_ne_nk
        have h3 : ℓ ≠ m3 := fun h => hpair_disj (Or.inl h1) (Or.inl h)
        have h4 : ℓ ≠ -m3 := fun h => hpair_disj (Or.inl h1) (Or.inr h)
        simp only [h2, h3, h4, ↓reduceIte]
        simp only [h1, ↓reduceIte, add_zero, zero_add, zero_smul]
        exact hdpos_eq
      · by_cases h2 : ℓ = -k
        · have h3 : ℓ ≠ m3 := fun h => hpair_disj (Or.inr h2) (Or.inl h)
          have h4 : ℓ ≠ -m3 := fun h => hpair_disj (Or.inr h2) (Or.inr h)
          simp only [h1, h3, h4, ↓reduceIte]
          simp only [h2, ↓reduceIte, add_zero, zero_add, zero_smul]
          exact hdneg_eq
        · by_cases h3 : ℓ = m3
          · have h4 : ℓ ≠ -m3 := h3 ▸ hm3_ne_nm3
            simp only [h1, h2, h4, ↓reduceIte]
            simp only [h3, ↓reduceIte, add_zero, zero_add, zero_smul]
            exact hdpos_eq
          · by_cases h4 : ℓ = -m3
            · simp only [h1, h2, h3, ↓reduceIte]
              simp only [h4, ↓reduceIte, add_zero, zero_add, zero_smul]
              exact hdneg_eq
            · simp only [h1, h2, h3, h4, ↓reduceIte, add_zero, zero_smul, smul_zero, neg_zero]
    rw [hval]
    have hleray_neg : ∀ v : Vec3C, lerayProj ℓ (-v) = -lerayProj ℓ v := fun v => by
      unfold lerayProj; split_ifs
      · simp
      · have hdot : kDot ℓ (-v) = -kDot ℓ v := by
          unfold kDot; simp_rw [PiLp.neg_apply, mul_neg, Finset.sum_neg_distrib]
        rw [hdot, neg_div, neg_smul]; abel
    have hleray_smul : ∀ (α : ℂ) (v : Vec3C), lerayProj ℓ (α • v) = α • lerayProj ℓ v := fun α v => by
      unfold lerayProj; split_ifs
      · simp
      · rw [kDot_smul, mul_div_assoc, smul_sub, smul_smul]
    rw [hleray_neg, neg_neg, hleray_smul]
    congr 1
    by_cases hℓ0 : ℓ = 0
    · rw [hℓ0]
      have hm3_ne : m3 ≠ 0 := fun h =>
        hN_ne (by
          have := (hcombo (2 * (N : ℤ)) 1 (by
            ext i; have hi := congrFun h i
            simp only [m3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
            linarith)).1; omega)
      unfold lerayProj pulseOutputHat pulseFastOutputHat
      have h0k : (0 : Freq) ≠ k := hk.symm
      have h0nk : (0 : Freq) ≠ -k := (neg_ne_zero.mpr hk).symm
      have h0m3 : (0 : Freq) ≠ m3 := hm3_ne.symm
      have h0nm3 : (0 : Freq) ≠ -m3 := (neg_ne_zero.mpr hm3_ne).symm
      change (0 : Vec3C) = ((if (0 : Freq) = k then _ else 0) + (if (0 : Freq) = -k then _ else 0)) +
        ((if (0 : Freq) = m3 then _ else 0) + (if (0 : Freq) = -m3 then _ else 0))
      simp only [h0k, h0nk, h0m3, h0nm3, ↓reduceIte, add_zero]
    · apply pulse_lerayProj_eq_self_of_kDot_zero ℓ hℓ0
      set dpos : Vec3C := ((K * a / 8 : ℝ) : ℂ) • ((-(c : ℂ) - Complex.I * (b : ℂ)) • realToVec3C e)
      set dneg : Vec3C := ((K * a / 8 : ℝ) : ℂ) • ((-(c : ℂ) + Complex.I * (b : ℂ)) • realToVec3C e)
      have hfold : pulseOutputHat k e a b c ℓ + pulseFastOutputHat k n e N a b c ℓ =
          ((if ℓ = k then dpos else 0) + (if ℓ = -k then dneg else 0)) +
          ((if ℓ = m3 then dpos else 0) + (if ℓ = -m3 then dneg else 0)) := rfl
      rw [hfold]
      simp only [kDot_add_right]
      have hm3_e : kDot m3 (realToVec3C e) = 0 := by
        dsimp [m3]; rw [kDot_add, kDot_zsmul, kDot_realToVec3C, kDot_realToVec3C, hne, hke]; simp
      have hk_e : kDot k (realToVec3C e) = 0 := by rw [kDot_realToVec3C, hke]; simp
      have h1 : kDot ℓ (if ℓ = k then dpos else 0) = 0 := by
        split_ifs with h; · rw [h]; dsimp [dpos]; simp [kDot_rsmul, kDot_smul, hk_e]
        · unfold kDot; simp
      have h2 : kDot ℓ (if ℓ = -k then dneg else 0) = 0 := by
        split_ifs with h; · rw [h]; dsimp [dneg]; simp [kDot_rsmul, kDot_smul, kDot_neg, hk_e]
        · unfold kDot; simp
      have h3 : kDot ℓ (if ℓ = m3 then dpos else 0) = 0 := by
        split_ifs with h; · rw [h]; dsimp [dpos]; simp [kDot_rsmul, kDot_smul, hm3_e]
        · unfold kDot; simp
      have h4 : kDot ℓ (if ℓ = -m3 then dneg else 0) = 0 := by
        split_ifs with h; · rw [h]; dsimp [dneg]; simp [kDot_rsmul, kDot_smul, kDot_neg, hm3_e]
        · unfold kDot; simp
      rw [h1, h2, h3, h4]; simp
  unfold duhamelHat
  rw [← intervalIntegral.integral_neg]
  have hneg_in : ∀ s : ℝ,
      -(((Real.exp (-(2 * Real.pi * freqNorm ℓ) ^ 2 * (t - s)) : ℝ) : ℂ) •
        lerayProj ℓ (divTensorHat (H s) (H s) ℓ))
      = ((Real.exp (-(2 * Real.pi * freqNorm ℓ) ^ 2 * (t - s)) *
          (2 * M ^ 2 * Real.exp (-(2 * M ^ 2 + K ^ 2) * s)) : ℝ) : ℂ) •
        (pulseOutputHat k e a b c ℓ + pulseFastOutputHat k n e N a b c ℓ) := by
    intro s
    rw [← smul_neg, hdiv_exact s, smul_smul, ← Complex.ofReal_mul]
  have hint_congr :
      (∫ s in (0 : ℝ)..t,
        -(((Real.exp (-(2 * Real.pi * freqNorm ℓ) ^ 2 * (t - s)) : ℝ) : ℂ) •
          lerayProj ℓ (divTensorHat (H s) (H s) ℓ)))
      = ∫ s in (0 : ℝ)..t,
        ((Real.exp (-(2 * Real.pi * freqNorm ℓ) ^ 2 * (t - s)) *
          (2 * M ^ 2 * Real.exp (-(2 * M ^ 2 + K ^ 2) * s)) : ℝ) : ℂ) •
        (pulseOutputHat k e a b c ℓ + pulseFastOutputHat k n e N a b c ℓ) :=
    intervalIntegral.integral_congr (fun s _ => hneg_in s)
  rw [hint_congr]
  have hreal_smul : ∀ (f : ℝ → ℝ) (v : Vec3C),
      (∫ s in (0 : ℝ)..t, ((f s : ℝ) : ℂ) • v) = ((∫ s in (0 : ℝ)..t, f s : ℝ) : ℂ) • v := by
    intro f v
    have h1 : (fun s => ((f s : ℝ) : ℂ) • v) = (fun s => f s • v) := by
      ext s i; simp [PiLp.smul_apply, Complex.real_smul]
    rw [h1, intervalIntegral.integral_smul_const]
    ext i; simp [PiLp.smul_apply, Complex.real_smul]
  rw [hreal_smul]
  by_cases hlow : ℓ = k ∨ ℓ = -k
  · have hfast0 : pulseFastOutputHat k n e N a b c ℓ = 0 := by
      unfold pulseFastOutputHat
      have h1 : ℓ ≠ m3 := fun h => hpair_disj hlow (Or.inl h)
      have h2 : ℓ ≠ -m3 := fun h => hpair_disj hlow (Or.inr h)
      change (if ℓ = m3 then _ else 0) + (if ℓ = -m3 then _ else 0) = 0
      simp only [h1, h2, ↓reduceIte, add_zero]
    have hfreq : (2 * Real.pi * freqNorm ℓ) ^ 2 = K ^ 2 := by
      rcases hlow with rfl | rfl; exact hsq_k; exact hsq_nk
    rw [hfast0, smul_zero, add_zero, hfreq]
    have hint_eq : (∫ s in (0 : ℝ)..t,
        Real.exp (-K ^ 2 * (t - s)) * (2 * M ^ 2 * Real.exp (-(2 * M ^ 2 + K ^ 2) * s)))
        = Real.exp (-K ^ 2 * t) * (1 - Real.exp (-2 * M ^ 2 * t)) := by
      convert pulse_integral_main K M t using 2
      ext s; congr 1; congr 1; ring
    rw [hint_eq]
  · by_cases hhi : ℓ = m3 ∨ ℓ = -m3
    · have hlow0 : pulseOutputHat k e a b c ℓ = 0 := by
        unfold pulseOutputHat
        have h1 : ℓ ≠ k := fun h => hlow (Or.inl h)
        have h2 : ℓ ≠ -k := fun h => hlow (Or.inr h)
        change (if ℓ = k then _ else 0) + (if ℓ = -k then _ else 0) = 0
        simp only [h1, h2, ↓reduceIte, add_zero]
      have hfreq : (2 * Real.pi * freqNorm ℓ) ^ 2 = 4 * M ^ 2 + K ^ 2 := by
        rcases hhi with rfl | rfl; exact hsq_m3; exact hsq_nm3
      rw [hlow0, zero_add, zero_add, hfreq, smul_smul, ← Complex.ofReal_mul]
      have hint_eq : (∫ s in (0 : ℝ)..t,
          Real.exp (-(4 * M ^ 2 + K ^ 2) * (t - s)) * (2 * M ^ 2 * Real.exp (-(2 * M ^ 2 + K ^ 2) * s)))
          = Real.exp (-K ^ 2 * t) * (1 - Real.exp (-2 * M ^ 2 * t)) * Real.exp (-2 * M ^ 2 * t) := by
        convert pulse_integral_fast K M t using 2
        ext s; congr 1; congr 1; ring
      rw [hint_eq]
    · have hlow0 : pulseOutputHat k e a b c ℓ = 0 := by
        unfold pulseOutputHat
        have h1 : ℓ ≠ k := fun h => hlow (Or.inl h)
        have h2 : ℓ ≠ -k := fun h => hlow (Or.inr h)
        change (if ℓ = k then _ else 0) + (if ℓ = -k then _ else 0) = 0
        simp only [h1, h2, ↓reduceIte, add_zero]
      have hfast0 : pulseFastOutputHat k n e N a b c ℓ = 0 := by
        unfold pulseFastOutputHat
        have h1 : ℓ ≠ m3 := fun h => hhi (Or.inl h)
        have h2 : ℓ ≠ -m3 := fun h => hhi (Or.inr h)
        change (if ℓ = m3 then _ else 0) + (if ℓ = -m3 then _ else 0) = 0
        simp only [h1, h2, ↓reduceIte, add_zero]
      rw [hlow0, hfast0, smul_zero, add_zero, smul_zero, smul_zero]

end CriticalBesovNS
