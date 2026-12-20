-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalBesovNS.Proofs.LocalFlow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

namespace CriticalBesovNS

open scoped BigOperators
open MeasureTheory Filter Topology

/-! ## Section 3.1 (Part 2): Polynomial-Weight & Gevrey Contractions, Smoothness, `H¹` Continuity, and `thm_3_1_smooth_mild_equivalence` -/

/-! ### Weight Scaling Helpers on `WienerField` -/

lemma one_add_freqNorm_pos (k : Freq) : 0 < 1 + freqNorm k := by
  linarith [freqNorm_nonneg k]

lemma one_add_freqNorm_pow_pos (m : ℕ) (k : Freq) : 0 < (1 + freqNorm k) ^ m :=
  pow_pos (one_add_freqNorm_pos k) m

lemma one_add_freqNorm_ge_one (k : Freq) : 1 ≤ 1 + freqNorm k := by
  linarith [freqNorm_nonneg k]

lemma one_add_freqNorm_pow_ge_one (m : ℕ) (k : Freq) : 1 ≤ (1 + freqNorm k) ^ m :=
  one_le_pow₀ (one_add_freqNorm_ge_one k)

lemma one_add_freqNorm_submul (p q : Freq) :
    1 + freqNorm (p + q) ≤ (1 + freqNorm p) * (1 + freqNorm q) := by
  have h1 := freqNorm_add_le p q
  have hp := freqNorm_nonneg p
  have hq := freqNorm_nonneg q
  nlinarith

lemma one_add_freqNorm_pow_submul (m : ℕ) (p q : Freq) :
    (1 + freqNorm (p + q)) ^ m ≤ (1 + freqNorm p) ^ m * (1 + freqNorm q) ^ m := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (one_add_freqNorm_pos _).le (one_add_freqNorm_submul p q) m

/-- Multiply Fourier modes by a real radial weight `w : Freq → ℝ` with `w (-k) = w k`
and `|w k| ≤ M` (for a `WienerField`, preserves summability, reality, mean-zero, div-free). -/
noncomputable def scaleField (w : Freq → ℝ) (hw_even : ∀ k, w (-k) = w k)
    (hw_bdd : ∃ M : ℝ, ∀ k, |w k| ≤ M) (v : WienerField) : WienerField where
  hat := fun k => (w k : ℂ) • v.hat k
  summable_norm := by
    obtain ⟨M, hM⟩ := hw_bdd
    refine (v.summable_norm.mul_left (max M 0)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hM k).trans (le_max_left M 0)) (norm_nonneg _)
  real_symm := fun k => by rw [hw_even, v.real_symm, conjVec_smul_real]
  mean_zero := by simp [v.mean_zero]
  div_free := fun k => by rw [kDot_smul_right, v.div_free, mul_zero]

/-- Unscale a `WienerField` by `(1 + |k|)^{-m}`. -/
noncomputable def polyUnscale (m : ℕ) (z : WienerField) : WienerField :=
  scaleField (fun k => ((1 + freqNorm k) ^ m)⁻¹)
    (fun k => by simp [freqNorm_neg])
    ⟨1, fun k => by
      rw [abs_of_pos (inv_pos.mpr (one_add_freqNorm_pow_pos m k))]
      exact inv_le_one_of_one_le₀ (one_add_freqNorm_pow_ge_one m k)⟩ z

/-- Scale a `SmoothField` by `(1 + |k|)^m` into `WienerField`. -/
noncomputable def polyScale (m : ℕ) (v : SmoothField) : WienerField where
  hat := fun k => (((1 + freqNorm k) ^ m : ℝ) : ℂ) • v.hat k
  summable_norm := by
    refine (v.rapid_decay m).congr (fun k => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (one_add_freqNorm_pow_pos m k)]
  real_symm := fun k => by rw [freqNorm_neg, v.real_symm, conjVec_smul_real]
  mean_zero := by simp [v.mean_zero]
  div_free := fun k => by rw [kDot_smul_right, v.div_free, mul_zero]

lemma polyUnscale_polyScale (m : ℕ) (v : SmoothField) :
    polyUnscale m (polyScale m v) = v.toWienerField := by
  apply WienerField.ext; intro k
  change ((((1 + freqNorm k) ^ m)⁻¹ : ℝ) : ℂ) • ((((1 + freqNorm k) ^ m : ℝ) : ℂ) • v.hat k) = v.hat k
  rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (one_add_freqNorm_pow_pos m k).ne']
  simp

lemma polyUnscale_norm_le (m : ℕ) (z : WienerField) : ‖polyUnscale m z‖ ≤ ‖z‖ := by
  change wienerNorm (polyUnscale m z) ≤ wienerNorm z
  unfold wienerNorm
  refine Summable.tsum_le_tsum (fun k => ?_) (polyUnscale m z).summable_norm z.summable_norm
  change ‖((((1 + freqNorm k) ^ m)⁻¹ : ℝ) : ℂ) • z.hat k‖ ≤ ‖z.hat k‖
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (one_add_freqNorm_pow_pos m k))]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (one_add_freqNorm_pow_ge_one m k))

lemma polyUnscale_sub (m : ℕ) (z₁ z₂ : WienerField) :
    polyUnscale m (z₁ - z₂) = polyUnscale m z₁ - polyUnscale m z₂ := by
  apply WienerField.ext; intro k
  change ((((1 + freqNorm k) ^ m)⁻¹ : ℝ) : ℂ) • (z₁.hat k - z₂.hat k) = _
  rw [smul_sub]; rfl

lemma polyUnscale_continuous (m : ℕ) : Continuous (polyUnscale m) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun z hz => ?_⟩
  rw [dist_eq_norm, ← polyUnscale_sub]
  exact lt_of_le_of_lt (polyUnscale_norm_le m (z - z₀)) hz

/-- Unscale a `WienerField` by `e^{-2π√t |k|}` for `t ≥ 0`. -/
noncomputable def gevreyUnscale (t : ℝ) (y : WienerField) : WienerField :=
  scaleField (fun k => Real.exp (-(2 * Real.pi * Real.sqrt (max 0 t) * freqNorm k)))
    (fun k => by simp [freqNorm_neg])
    ⟨1, fun k => by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have : 0 ≤ 2 * Real.pi * Real.sqrt (max 0 t) * freqNorm k :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (Real.sqrt_nonneg _))
          (freqNorm_nonneg k)
      linarith⟩ y

lemma gevreyUnscale_norm_le (t : ℝ) (y : WienerField) : ‖gevreyUnscale t y‖ ≤ ‖y‖ := by
  change wienerNorm (gevreyUnscale t y) ≤ wienerNorm y
  unfold wienerNorm
  refine Summable.tsum_le_tsum (fun k => ?_) (gevreyUnscale t y).summable_norm y.summable_norm
  change ‖((Real.exp (-(2 * Real.pi * Real.sqrt (max 0 t) * freqNorm k)) : ℝ) : ℂ) • y.hat k‖ ≤ ‖y.hat k‖
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-(2 * Real.pi * Real.sqrt (max 0 t) * freqNorm k)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ 2 * Real.pi * Real.sqrt (max 0 t) * freqNorm k :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (Real.sqrt_nonneg _))
        (freqNorm_nonneg k)
    linarith
  exact mul_le_of_le_one_left (norm_nonneg _) hexp

lemma gevreyUnscale_sub (t : ℝ) (y₁ y₂ : WienerField) :
    gevreyUnscale t (y₁ - y₂) = gevreyUnscale t y₁ - gevreyUnscale t y₂ := by
  apply WienerField.ext; intro k
  change ((Real.exp _ : ℝ) : ℂ) • (y₁.hat k - y₂.hat k) = _
  rw [smul_sub]; rfl

/-- Elementary exponential dominates polynomial: for `δ > 0` and `m : ℕ`, there exists `C > 0`
such that `(1 + r)^m ≤ C * exp (δ * r)` for all `r ≥ 0`. -/
lemma poly_le_const_mul_exp {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r → (1 + r) ^ m ≤ C * Real.exp (δ * r) := by
  let C : ℝ := (2 : ℝ) ^ m * (1 + (m.factorial : ℝ) / δ ^ m)
  have hC : 0 < C := by
    have : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    positivity
  refine ⟨C, hC, fun r hr => ?_⟩
  have h1 : (1 + r) ^ m ≤ (2 : ℝ) ^ m * (1 + r ^ m) := by
    have hmax : 1 + r ≤ 2 * max 1 r := by
      rcases le_total 1 r with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    have hpow := pow_le_pow_left₀ (by linarith) hmax m
    rw [mul_pow] at hpow
    have hmax_pow : (max 1 r) ^ m ≤ 1 + r ^ m := by
      rcases le_total 1 r with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; rw [one_pow]; linarith [pow_nonneg hr m]
    exact hpow.trans (mul_le_mul_of_nonneg_left hmax_pow (by positivity))
  have h2 : (δ * r) ^ m / (m.factorial : ℝ) ≤ Real.exp (δ * r) :=
    Real.pow_div_factorial_le_exp (δ * r) (mul_nonneg hδ.le hr) m
  have hrm : r ^ m ≤ ((m.factorial : ℝ) / δ ^ m) * Real.exp (δ * r) := by
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hdm : 0 < δ ^ m := pow_pos hδ m
    rw [mul_pow] at h2
    have h3 : δ ^ m * r ^ m ≤ (m.factorial : ℝ) * Real.exp (δ * r) := by
      rwa [div_le_iff₀ hfac, mul_comm (Real.exp _)] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ hdm, mul_comm (r ^ m)]
    exact h3
  have hexp1 : 1 ≤ Real.exp (δ * r) := Real.one_le_exp (mul_nonneg hδ.le hr)
  calc (1 + r) ^ m
      ≤ (2 : ℝ) ^ m * (1 + r ^ m) := h1
    _ ≤ (2 : ℝ) ^ m * (Real.exp (δ * r) + ((m.factorial : ℝ) / δ ^ m) * Real.exp (δ * r)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = C * Real.exp (δ * r) := by dsimp [C]; ring

/-- `H¹` norm and distance controlled by `Poly 1` Wiener norm. -/
lemma h1_summable_of_smooth (v : SmoothField) :
    Summable (fun k : Freq => (1 + (2 * Real.pi * freqNorm k) ^ 2) * ‖v.hat k‖ ^ 2) := by
  have h1 := v.rapid_decay 1
  have hbd : ∀ k : Freq, (1 + freqNorm k) * ‖v.hat k‖ ≤ ∑' j : Freq, (1 + freqNorm j) ^ 1 * ‖v.hat j‖ :=
    fun k => by
      have := Summable.le_tsum h1 k (fun j _ => mul_nonneg (pow_nonneg (one_add_freqNorm_pos j).le 1) (norm_nonneg _))
      simpa using this
  let M : ℝ := ∑' j : Freq, (1 + freqNorm j) ^ 1 * ‖v.hat j‖
  have hM : 0 ≤ M := tsum_nonneg (fun j => mul_nonneg (pow_nonneg (one_add_freqNorm_pos j).le 1) (norm_nonneg _))
  refine (h1.mul_left ((1 + (2 * Real.pi) ^ 2) * M)).of_nonneg_of_le
    (fun k => mul_nonneg (by positivity) (sq_nonneg _)) (fun k => ?_)
  have hcoef : 1 + (2 * Real.pi * freqNorm k) ^ 2 ≤ (1 + (2 * Real.pi) ^ 2) * (1 + freqNorm k) ^ 2 := by
    have hk := freqNorm_nonneg k
    have hpi := Real.pi_pos.le
    nlinarith [sq_nonneg (2 * Real.pi), sq_nonneg (freqNorm k)]
  have hmul : ((1 + freqNorm k) * ‖v.hat k‖) ^ 2 ≤ M * ((1 + freqNorm k) ^ 1 * ‖v.hat k‖) := by
    have hnonneg : 0 ≤ (1 + freqNorm k) * ‖v.hat k‖ := mul_nonneg (one_add_freqNorm_pos k).le (norm_nonneg _)
    calc ((1 + freqNorm k) * ‖v.hat k‖) ^ 2
        = ((1 + freqNorm k) * ‖v.hat k‖) * ((1 + freqNorm k) * ‖v.hat k‖) := sq _
      _ ≤ M * ((1 + freqNorm k) * ‖v.hat k‖) := mul_le_mul_of_nonneg_right (hbd k) hnonneg
      _ = M * ((1 + freqNorm k) ^ 1 * ‖v.hat k‖) := by simp
  calc (1 + (2 * Real.pi * freqNorm k) ^ 2) * ‖v.hat k‖ ^ 2
      ≤ (1 + (2 * Real.pi) ^ 2) * (1 + freqNorm k) ^ 2 * ‖v.hat k‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    _ = (1 + (2 * Real.pi) ^ 2) * ((1 + freqNorm k) * ‖v.hat k‖) ^ 2 := by ring
    _ ≤ (1 + (2 * Real.pi) ^ 2) * (M * ((1 + freqNorm k) ^ 1 * ‖v.hat k‖)) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = (1 + (2 * Real.pi) ^ 2) * M * ((1 + freqNorm k) ^ 1 * ‖v.hat k‖) := by ring

lemma h1Dist_le_const_mul_smoothDist_one (u v : SmoothField) :
    h1Dist u.toRawSolenoidalField v.toRawSolenoidalField ≤
      (1 + 2 * Real.pi) * smoothDist 1 u v := by
  have h1 : Summable (fun k : Freq => (1 + freqNorm k) ^ 1 * ‖u.hat k - v.hat k‖) :=
    ((u.rapid_decay 1).add (v.rapid_decay 1)).of_nonneg_of_le
      (fun k => mul_nonneg (pow_nonneg (one_add_freqNorm_pos k).le 1) (norm_nonneg _))
      (fun k => by
        have htri := norm_sub_le (u.hat k) (v.hat k)
        have hp := (one_add_freqNorm_pow_pos 1 k).le
        nlinarith)
  have hsd_nn : 0 ≤ smoothDist 1 u v :=
    tsum_nonneg (fun k => mul_nonneg (pow_nonneg (one_add_freqNorm_pos k).le 1) (norm_nonneg _))
  unfold h1Dist
  rw [Real.sqrt_le_iff]
  refine ⟨mul_nonneg (by positivity) hsd_nn, ?_⟩
  have hsum_le : ∀ S : Finset Freq,
      ∑ k ∈ S, (1 + (2 * Real.pi * freqNorm k) ^ 2) * ‖u.hat k - v.hat k‖ ^ 2 ≤
        ((1 + 2 * Real.pi) * smoothDist 1 u v) ^ 2 := by
    intro S
    have hstep : ∀ k : Freq,
        (1 + (2 * Real.pi * freqNorm k) ^ 2) * ‖u.hat k - v.hat k‖ ^ 2 ≤
          ((1 + 2 * Real.pi) * ((1 + freqNorm k) ^ 1 * ‖u.hat k - v.hat k‖)) ^ 2 := by
      intro k
      have hk := freqNorm_nonneg k
      have hpi := Real.pi_pos.le
      have hcoef : 1 + (2 * Real.pi * freqNorm k) ^ 2 ≤ ((1 + 2 * Real.pi) * (1 + freqNorm k)) ^ 2 := by
        nlinarith [sq_nonneg (2 * Real.pi), sq_nonneg (freqNorm k), mul_nonneg hpi hk]
      calc (1 + (2 * Real.pi * freqNorm k) ^ 2) * ‖u.hat k - v.hat k‖ ^ 2
          ≤ ((1 + 2 * Real.pi) * (1 + freqNorm k)) ^ 2 * ‖u.hat k - v.hat k‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
        _ = ((1 + 2 * Real.pi) * ((1 + freqNorm k) ^ 1 * ‖u.hat k - v.hat k‖)) ^ 2 := by ring
    have hsq_sum : ∀ {ι : Type} (T : Finset ι) (a : ι → ℝ), (∀ i ∈ T, 0 ≤ a i) →
        ∑ i ∈ T, (a i) ^ 2 ≤ (∑ i ∈ T, a i) ^ 2 := by
      intro ι T a ha
      induction T using Finset.cons_induction with
      | empty => simp
      | cons x s hx ih =>
        rw [Finset.sum_cons, Finset.sum_cons, add_sq]
        have hx0 : 0 ≤ a x := ha x (Finset.mem_cons_self x s)
        have hs0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg (fun i hi => ha i (Finset.mem_cons_of_mem hi))
        have hih := ih (fun i hi => ha i (Finset.mem_cons_of_mem hi))
        nlinarith [mul_nonneg hx0 hs0]
    have hterm_nn : ∀ k ∈ S, 0 ≤ (1 + 2 * Real.pi) * ((1 + freqNorm k) ^ 1 * ‖u.hat k - v.hat k‖) :=
      fun k _ => mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (one_add_freqNorm_pos k).le 1) (norm_nonneg _))
    calc ∑ k ∈ S, (1 + (2 * Real.pi * freqNorm k) ^ 2) * ‖u.hat k - v.hat k‖ ^ 2
        ≤ ∑ k ∈ S, ((1 + 2 * Real.pi) * ((1 + freqNorm k) ^ 1 * ‖u.hat k - v.hat k‖)) ^ 2 :=
          Finset.sum_le_sum (fun k _ => hstep k)
      _ ≤ (∑ k ∈ S, (1 + 2 * Real.pi) * ((1 + freqNorm k) ^ 1 * ‖u.hat k - v.hat k‖)) ^ 2 :=
          hsq_sum S _ hterm_nn
      _ = ((1 + 2 * Real.pi) * ∑ k ∈ S, (1 + freqNorm k) ^ 1 * ‖u.hat k - v.hat k‖) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ ((1 + 2 * Real.pi) * smoothDist 1 u v) ^ 2 := by
          apply pow_le_pow_left₀ (mul_nonneg (by positivity) (Finset.sum_nonneg (fun k _ =>
            mul_nonneg (pow_nonneg (one_add_freqNorm_pos k).le 1) (norm_nonneg _))))
          exact mul_le_mul_of_nonneg_left
            (Summable.sum_le_tsum S (fun k _ => mul_nonneg (pow_nonneg (one_add_freqNorm_pos k).le 1) (norm_nonneg _)) h1)
            (by positivity)
  have hsumm_lhs : Summable (fun k : Freq => (1 + (2 * Real.pi * freqNorm k) ^ 2) * ‖u.hat k - v.hat k‖ ^ 2) :=
    summable_of_sum_le (fun k => mul_nonneg (by positivity) (sq_nonneg _)) hsum_le
  exact hsumm_lhs.tsum_le_of_sum_le hsum_le

/-! ### Polynomial-Weight Contraction in `PathSpace T` (Change of Variables `z = (1 + |k|)^m u`) -/

/-- Weighted Duhamel operator for the `m`-th polynomial weight:
`ℬ_m(z₁, z₂)(t, k) = (1 + |k|)^m ℬ(polyUnscale m z₁, polyUnscale m z₂)(t, k)`. -/
noncomputable def polyDuhamelHat (m : ℕ) (z₁ z₂ : ℝ → WienerField) (t : ℝ) (k : Freq) : Vec3C :=
  (((1 + freqNorm k) ^ m : ℝ) : ℂ) • duhamelHat (fun s => polyUnscale m (z₁ s)) (fun s => polyUnscale m (z₂ s)) t k

lemma polyDuhamelHat_summable_and_bound (m : ℕ) {T : ℝ} (_hT : 0 ≤ T)
    {z₁ z₂ : ℝ → WienerField}
    (hz₁ : ContinuousOn z₁ (Set.Icc 0 T)) (hz₂ : ContinuousOn z₂ (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Summable (fun k : Freq => ‖polyDuhamelHat m z₁ z₂ t k‖) ∧
    (∑' k : Freq, ‖polyDuhamelHat m z₁ z₂ t k‖) ≤
      cB0 * ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * ‖z₁ s‖ * ‖z₂ s‖ := by
  have hu₁ : ContinuousOn (fun s => polyUnscale m (z₁ s)) (Set.Icc 0 T) :=
    (polyUnscale_continuous m).comp_continuousOn hz₁
  have hu₂ : ContinuousOn (fun s => polyUnscale m (z₂ s)) (Set.Icc 0 T) :=
    (polyUnscale_continuous m).comp_continuousOn hz₂
  have hIcc_sub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hcont_norm : ContinuousOn (fun s => ‖z₁ s‖ * ‖z₂ s‖) (Set.Icc 0 t) :=
    ContinuousOn.mul (hz₁.mono hIcc_sub).norm (hz₂.mono hIcc_sub).norm
  have hint_rhs : IntervalIntegrable
      (fun s => (t - s) ^ (-(1 / 2 : ℝ)) * (‖z₁ s‖ * ‖z₂ s‖)) volume 0 t := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_norm
    refine IntervalIntegrable.mono_fun' ((intervalIntegrable_rpow_neg_half ht.1).mul_const M) ?_ ?_
    · have hm1 : AEStronglyMeasurable (fun s => (t - s) ^ (-(1 / 2 : ℝ)))
          (volume.restrict (Set.uIoc 0 t)) := by
        rw [Set.uIoc_of_le ht.1]
        exact (intervalIntegrable_rpow_neg_half ht.1).1.aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun s => ‖z₁ s‖ * ‖z₂ s‖)
          (volume.restrict (Set.uIoc 0 t)) := by
        rw [Set.uIoc_of_le ht.1]
        exact (hcont_norm.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      exact hm1.mul hm2
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      rw [Set.uIoc_of_le ht.1] at hs
      have hts : 0 ≤ (t - s) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith [hs.2]) _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hts]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hM s ⟨hs.1.le, hs.2⟩) hts
  have hfin_bound : ∀ S : Finset Freq,
      ∑ k ∈ S, ‖polyDuhamelHat m z₁ z₂ t k‖ ≤
        cB0 * ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * ‖z₁ s‖ * ‖z₂ s‖ := by
    intro S
    have hcont_k := duhamelIntegrand_continuousOn hu₁ hu₂ ht
    have hnorm_k : ∀ k : Freq, ‖polyDuhamelHat m z₁ z₂ t k‖ ≤
        ∫ s in (0 : ℝ)..t, (1 + freqNorm k) ^ m *
          ‖(Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) •
            lerayProj k (divTensorHat (polyUnscale m (z₁ s)) (polyUnscale m (z₂ s)) k)‖ := by
      intro k
      unfold polyDuhamelHat duhamelHat
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_add_freqNorm_pow_pos m k),
        norm_neg, intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm ht.1)
        (one_add_freqNorm_pow_pos m k).le
    have hpt_ae : ∀ s ∈ Set.Ioo (0 : ℝ) t,
        ∑ k ∈ S, (1 + freqNorm k) ^ m *
            ‖(Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) •
              lerayProj k (divTensorHat (polyUnscale m (z₁ s)) (polyUnscale m (z₂ s)) k)‖ ≤
          cB0 * ((t - s) ^ (-(1 / 2 : ℝ)) * (‖z₁ s‖ * ‖z₂ s‖)) := by
      intro s hs
      have hts_pos : 0 < t - s := by linarith [hs.2]
      have hpt : ∀ k : Freq,
          (1 + freqNorm k) ^ m *
            ‖(Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) •
              lerayProj k (divTensorHat (polyUnscale m (z₁ s)) (polyUnscale m (z₂ s)) k)‖ ≤
          cB0 * (t - s) ^ (-(1 / 2 : ℝ)) *
            (∑' p : Freq, ‖(z₁ s).hat p‖ * ‖(z₂ s).hat (k - p)‖) := by
        intro k
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hL := lerayProj_norm_le k (divTensorHat (polyUnscale m (z₁ s)) (polyUnscale m (z₂ s)) k)
        have hD := norm_divTensorHat_le (polyUnscale m (z₁ s)) (polyUnscale m (z₂ s)) k
        have hker := rho_exp_neg_sq_le_core (a := t - s) (ρ := 2 * Real.pi * freqNorm k) hts_pos
          (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (freqNorm_nonneg k))
        have hconv_w : (1 + freqNorm k) ^ m *
            (∑' p : Freq, ‖(polyUnscale m (z₁ s)).hat p‖ * ‖(polyUnscale m (z₂ s)).hat (k - p)‖) ≤
            ∑' p : Freq, ‖(z₁ s).hat p‖ * ‖(z₂ s).hat (k - p)‖ := by
          rw [← tsum_mul_left]
          refine Summable.tsum_le_tsum (fun p => ?_)
            ((summable_conv_norm (polyUnscale m (z₁ s)) (polyUnscale m (z₂ s)) k).mul_left _)
            (summable_conv_norm (z₁ s) (z₂ s) k)
          change (1 + freqNorm k) ^ m *
            (‖((((1 + freqNorm p) ^ m)⁻¹ : ℝ) : ℂ) • (z₁ s).hat p‖ *
              ‖((((1 + freqNorm (k - p)) ^ m)⁻¹ : ℝ) : ℂ) • (z₂ s).hat (k - p)‖) ≤
            ‖(z₁ s).hat p‖ * ‖(z₂ s).hat (k - p)‖
          rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (one_add_freqNorm_pow_pos m p)),
            abs_of_pos (inv_pos.mpr (one_add_freqNorm_pow_pos m (k - p)))]
          have hsub : (1 + freqNorm k) ^ m ≤ (1 + freqNorm p) ^ m * (1 + freqNorm (k - p)) ^ m := by
            have hk_eq : k = p + (k - p) := by abel
            conv_lhs => rw [hk_eq]
            exact one_add_freqNorm_pow_submul m p (k - p)
          have hrat : (1 + freqNorm k) ^ m * (((1 + freqNorm p) ^ m)⁻¹ * ((1 + freqNorm (k - p)) ^ m)⁻¹) ≤ 1 := by
            rw [← mul_inv, mul_inv_le_iff₀ (mul_pos (one_add_freqNorm_pow_pos m p) (one_add_freqNorm_pow_pos m (k - p)))]
            simpa using hsub
          calc (1 + freqNorm k) ^ m * (((1 + freqNorm p) ^ m)⁻¹ * ‖(z₁ s).hat p‖ *
                (((1 + freqNorm (k - p)) ^ m)⁻¹ * ‖(z₂ s).hat (k - p)‖))
              = ((1 + freqNorm k) ^ m * (((1 + freqNorm p) ^ m)⁻¹ * ((1 + freqNorm (k - p)) ^ m)⁻¹)) *
                (‖(z₁ s).hat p‖ * ‖(z₂ s).hat (k - p)‖) := by ring
            _ ≤ 1 * (‖(z₁ s).hat p‖ * ‖(z₂ s).hat (k - p)‖) :=
                mul_le_mul_of_nonneg_right hrat (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            _ = ‖(z₁ s).hat p‖ * ‖(z₂ s).hat (k - p)‖ := one_mul _
        have hexp_eq : -(2 * Real.pi * freqNorm k) ^ 2 * (t - s) =
            -(t - s) * (2 * Real.pi * freqNorm k) ^ 2 := by ring
        rw [hexp_eq]
        have hconv_nn : 0 ≤ ∑' p : Freq, ‖(z₁ s).hat p‖ * ‖(z₂ s).hat (k - p)‖ :=
          tsum_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        calc (1 + freqNorm k) ^ m * (Real.exp (-(t - s) * (2 * Real.pi * freqNorm k) ^ 2) *
              ‖lerayProj k (divTensorHat (polyUnscale m (z₁ s)) (polyUnscale m (z₂ s)) k)‖)
            ≤ (1 + freqNorm k) ^ m * (Real.exp (-(t - s) * (2 * Real.pi * freqNorm k) ^ 2) *
              (2 * Real.pi * freqNorm k *
                ∑' p : Freq, ‖(polyUnscale m (z₁ s)).hat p‖ * ‖(polyUnscale m (z₂ s)).hat (k - p)‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hL.trans hD) (Real.exp_pos _).le)
                (one_add_freqNorm_pow_pos m k).le
          _ = (2 * Real.pi * freqNorm k * Real.exp (-(t - s) * (2 * Real.pi * freqNorm k) ^ 2)) *
              ((1 + freqNorm k) ^ m *
                ∑' p : Freq, ‖(polyUnscale m (z₁ s)).hat p‖ * ‖(polyUnscale m (z₂ s)).hat (k - p)‖) := by ring
          _ ≤ (cB0 * (t - s) ^ (-(1 / 2 : ℝ))) *
              (∑' p : Freq, ‖(z₁ s).hat p‖ * ‖(z₂ s).hat (k - p)‖) :=
              mul_le_mul hker hconv_w
                (mul_nonneg (one_add_freqNorm_pow_pos m k).le
                  (tsum_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))))
                (mul_nonneg cB0_pos.le (Real.rpow_nonneg hts_pos.le _))
      have hY := summable_and_tsum_conv_norm (z₁ s) (z₂ s)
      calc ∑ k ∈ S, (1 + freqNorm k) ^ m *
              ‖(Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) •
                lerayProj k (divTensorHat (polyUnscale m (z₁ s)) (polyUnscale m (z₂ s)) k)‖
          ≤ ∑ k ∈ S, cB0 * (t - s) ^ (-(1 / 2 : ℝ)) *
              (∑' p : Freq, ‖(z₁ s).hat p‖ * ‖(z₂ s).hat (k - p)‖) :=
            Finset.sum_le_sum (fun k _ => hpt k)
        _ = cB0 * (t - s) ^ (-(1 / 2 : ℝ)) *
              ∑ k ∈ S, (∑' p : Freq, ‖(z₁ s).hat p‖ * ‖(z₂ s).hat (k - p)‖) := by rw [← Finset.mul_sum]
        _ ≤ cB0 * (t - s) ^ (-(1 / 2 : ℝ)) *
              (∑' k : Freq, ∑' p : Freq, ‖(z₁ s).hat p‖ * ‖(z₂ s).hat (k - p)‖) :=
            mul_le_mul_of_nonneg_left
              (Summable.sum_le_tsum S (fun _ _ =>
                tsum_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))) hY.1)
              (mul_nonneg cB0_pos.le (Real.rpow_nonneg hts_pos.le _))
        _ = cB0 * ((t - s) ^ (-(1 / 2 : ℝ)) * (‖z₁ s‖ * ‖z₂ s‖)) := by
            rw [hY.2]; change cB0 * (t - s) ^ (-(1 / 2 : ℝ)) * (wienerNorm (z₁ s) * wienerNorm (z₂ s)) =
              cB0 * ((t - s) ^ (-(1 / 2 : ℝ)) * (wienerNorm (z₁ s) * wienerNorm (z₂ s))); ring
    calc ∑ k ∈ S, ‖polyDuhamelHat m z₁ z₂ t k‖
        ≤ ∑ k ∈ S, ∫ s in (0 : ℝ)..t, (1 + freqNorm k) ^ m *
            ‖(Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) •
              lerayProj k (divTensorHat (polyUnscale m (z₁ s)) (polyUnscale m (z₂ s)) k)‖ :=
          Finset.sum_le_sum (fun k _ => hnorm_k k)
      _ = ∫ s in (0 : ℝ)..t, ∑ k ∈ S, (1 + freqNorm k) ^ m *
            ‖(Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) •
              lerayProj k (divTensorHat (polyUnscale m (z₁ s)) (polyUnscale m (z₂ s)) k)‖ := by
          rw [intervalIntegral.integral_finsetSum]
          intro k _
          exact (continuousOn_const.mul (hcont_k k).norm).intervalIntegrable_of_Icc ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, cB0 * ((t - s) ^ (-(1 / 2 : ℝ)) * (‖z₁ s‖ * ‖z₂ s‖)) := by
          refine intervalIntegral.integral_mono_ae_restrict ht.1
            ((continuousOn_finsetSum S (fun k _ => continuousOn_const.mul (hcont_k k).norm)).intervalIntegrable_of_Icc ht.1)
            (hint_rhs.const_mul cB0) ?_
          have hne_pt : ∀ a : ℝ, ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) t)), s ≠ a := by
            intro a; rw [ae_iff]
            have hset : {s : ℝ | ¬ s ≠ a} = {a} := by ext s; simp
            rw [hset]
            exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) bot_le
          filter_upwards [ae_restrict_mem measurableSet_Icc, hne_pt 0, hne_pt t] with s hs hs0 hst
          exact hpt_ae s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hst⟩
      _ = cB0 * ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * ‖z₁ s‖ * ‖z₂ s‖ := by
          rw [intervalIntegral.integral_const_mul]
          congr 1; apply intervalIntegral.integral_congr; intro s _; ring
  have hsumm : Summable (fun k : Freq => ‖polyDuhamelHat m z₁ z₂ t k‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) hfin_bound
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hfin_bound⟩

noncomputable def polyDuhamelField (m : ℕ) {T : ℝ} (hT : 0 ≤ T)
    {z₁ z₂ : ℝ → WienerField}
    (hz₁ : ContinuousOn z₁ (Set.Icc 0 T)) (hz₂ : ContinuousOn z₂ (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : WienerField where
  hat := polyDuhamelHat m z₁ z₂ t
  summable_norm := (polyDuhamelHat_summable_and_bound m hT hz₁ hz₂ ht).1
  real_symm := fun k => by
    unfold polyDuhamelHat
    have hdu : duhamelHat (fun s => polyUnscale m (z₁ s)) (fun s => polyUnscale m (z₂ s)) t (-k) =
        conjVec (duhamelHat (fun s => polyUnscale m (z₁ s)) (fun s => polyUnscale m (z₂ s)) t k) :=
      (duhamelField hT ((polyUnscale_continuous m).comp_continuousOn hz₁)
        ((polyUnscale_continuous m).comp_continuousOn hz₂) ht).real_symm k
    change (((1 + freqNorm (-k)) ^ m : ℝ) : ℂ) • _ = conjVec ((((1 + freqNorm k) ^ m : ℝ) : ℂ) • _)
    rw [freqNorm_neg, hdu, conjVec_smul_real]
  mean_zero := by
    unfold polyDuhamelHat
    have hdu : duhamelHat (fun s => polyUnscale m (z₁ s)) (fun s => polyUnscale m (z₂ s)) t 0 = 0 :=
      (duhamelField hT ((polyUnscale_continuous m).comp_continuousOn hz₁)
        ((polyUnscale_continuous m).comp_continuousOn hz₂) ht).mean_zero
    change _ • duhamelHat _ _ t 0 = 0
    rw [hdu, smul_zero]
  div_free := fun k => by
    unfold polyDuhamelHat
    have hdu : kDot k (duhamelHat (fun s => polyUnscale m (z₁ s)) (fun s => polyUnscale m (z₂ s)) t k) = 0 :=
      (duhamelField hT ((polyUnscale_continuous m).comp_continuousOn hz₁)
        ((polyUnscale_continuous m).comp_continuousOn hz₂) ht).div_free k
    rw [kDot_smul_right, hdu, mul_zero]

lemma polyDuhamelField_norm_le_sup (m : ℕ) {T : ℝ} (hT : 0 ≤ T)
    {z₁ z₂ : ℝ → WienerField}
    (hz₁ : ContinuousOn z₁ (Set.Icc 0 T)) (hz₂ : ContinuousOn z₂ (Set.Icc 0 T))
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (_hM₂ : 0 ≤ M₂)
    (h1_bd : ∀ s ∈ Set.Icc 0 T, ‖z₁ s‖ ≤ M₁) (h2_bd : ∀ s ∈ Set.Icc 0 T, ‖z₂ s‖ ≤ M₂)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖polyDuhamelField m hT hz₁ hz₂ ht‖ ≤ 2 * cB0 * Real.sqrt t * M₁ * M₂ := by
  have h1 := (polyDuhamelHat_summable_and_bound m hT hz₁ hz₂ ht).2
  have hIcc_sub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hcont_norm : ContinuousOn (fun s => ‖z₁ s‖ * ‖z₂ s‖) (Set.Icc 0 t) :=
    ContinuousOn.mul (hz₁.mono hIcc_sub).norm (hz₂.mono hIcc_sub).norm
  have hint_const : IntervalIntegrable (fun s => (t - s) ^ (-(1 / 2 : ℝ)) * M₁ * M₂) volume 0 t :=
    ((intervalIntegrable_rpow_neg_half ht.1).mul_const M₁).mul_const M₂
  have hint_lhs : IntervalIntegrable (fun s => (t - s) ^ (-(1 / 2 : ℝ)) * ‖z₁ s‖ * ‖z₂ s‖) volume 0 t := by
    have : (fun s => (t - s) ^ (-(1 / 2 : ℝ)) * ‖z₁ s‖ * ‖z₂ s‖) =
        fun s => (t - s) ^ (-(1 / 2 : ℝ)) * (‖z₁ s‖ * ‖z₂ s‖) := by funext s; ring
    rw [this]
    refine IntervalIntegrable.mono_fun' ((intervalIntegrable_rpow_neg_half ht.1).mul_const (M₁ * M₂)) ?_ ?_
    · have hm1 : AEStronglyMeasurable (fun s => (t - s) ^ (-(1 / 2 : ℝ)))
          (volume.restrict (Set.uIoc 0 t)) := by
        rw [Set.uIoc_of_le ht.1]
        exact (intervalIntegrable_rpow_neg_half ht.1).1.aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun s => ‖z₁ s‖ * ‖z₂ s‖)
          (volume.restrict (Set.uIoc 0 t)) := by
        rw [Set.uIoc_of_le ht.1]
        exact (hcont_norm.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      exact hm1.mul hm2
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      rw [Set.uIoc_of_le ht.1] at hs
      have hts : 0 ≤ (t - s) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith [hs.2]) _
      have hfg_nn : 0 ≤ ‖z₁ s‖ * ‖z₂ s‖ := mul_nonneg (norm_nonneg (z₁ s)) (norm_nonneg (z₂ s))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hts, abs_of_nonneg hfg_nn]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (h1_bd s (hIcc_sub ⟨hs.1.le, hs.2⟩)) (h2_bd s (hIcc_sub ⟨hs.1.le, hs.2⟩))
          (norm_nonneg (z₂ s)) hM₁) hts
  have hmono : (∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * ‖z₁ s‖ * ‖z₂ s‖) ≤
      ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * M₁ * M₂ := by
    refine intervalIntegral.integral_mono_ae_restrict ht.1 hint_lhs hint_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hts : 0 ≤ (t - s) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith [hs.2]) _
    have hsT : s ∈ Set.Icc 0 T := hIcc_sub hs
    have hm := mul_le_mul (h1_bd s hsT) (h2_bd s hsT) (norm_nonneg (z₂ s)) hM₁
    calc (t - s) ^ (-(1 / 2 : ℝ)) * ‖z₁ s‖ * ‖z₂ s‖
        = (t - s) ^ (-(1 / 2 : ℝ)) * (‖z₁ s‖ * ‖z₂ s‖) := by ring
      _ ≤ (t - s) ^ (-(1 / 2 : ℝ)) * (M₁ * M₂) := mul_le_mul_of_nonneg_left hm hts
      _ = (t - s) ^ (-(1 / 2 : ℝ)) * M₁ * M₂ := by ring
  have heval : (∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * M₁ * M₂) =
      2 * Real.sqrt t * M₁ * M₂ := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral_rpow_neg_half ht.1]
  calc ‖polyDuhamelField m hT hz₁ hz₂ ht‖
      ≤ cB0 * ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * ‖z₁ s‖ * ‖z₂ s‖ := h1
    _ ≤ cB0 * (2 * Real.sqrt t * M₁ * M₂) := by
        rw [← heval]; exact mul_le_mul_of_nonneg_left hmono cB0_pos.le
    _ = 2 * cB0 * Real.sqrt t * M₁ * M₂ := by ring

lemma polyDuhamelField_continuousOn (m : ℕ) {T : ℝ} (hT : 0 ≤ T)
    {z₁ z₂ : ℝ → WienerField}
    (hz₁ : ContinuousOn z₁ (Set.Icc 0 T)) (hz₂ : ContinuousOn z₂ (Set.Icc 0 T)) :
    ContinuousOn (fun t : ℝ =>
      if ht : t ∈ Set.Icc 0 T then polyDuhamelField m hT hz₁ hz₂ ht else 0) (Set.Icc 0 T) := by
  obtain ⟨M₁, hM₁_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn hz₁
  obtain ⟨M₂, hM₂_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn hz₂
  let M : ℝ := max (max M₁ 0) (max M₂ 0) + 1
  have hM_pos : 0 < M := by positivity
  have h1_bd : ∀ s ∈ Set.Icc 0 T, ‖z₁ s‖ ≤ M := fun s hs => by
    have h1 := hM₁_bd s hs
    have h2 : M₁ ≤ max M₁ 0 := le_max_left M₁ 0
    have h3 : max M₁ 0 ≤ max (max M₁ 0) (max M₂ 0) := le_max_left _ _
    change ‖z₁ s‖ ≤ max (max M₁ 0) (max M₂ 0) + 1; linarith
  have h2_bd : ∀ s ∈ Set.Icc 0 T, ‖z₂ s‖ ≤ M := fun s hs => by
    have h1 := hM₂_bd s hs
    have h2 : M₂ ≤ max M₂ 0 := le_max_left M₂ 0
    have h3 : max M₂ 0 ≤ max (max M₁ 0) (max M₂ 0) := le_max_right _ _
    change ‖z₂ s‖ ≤ max (max M₁ 0) (max M₂ 0) + 1; linarith
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hheat⟩ := heatField_tendsto_zero (polyDuhamelField m hT hz₁ hz₂ ht₀) (ε / 2) (by linarith)
  let δ₂ : ℝ := (ε / (4 * cB0 * M * M)) ^ 2
  have hδ₂ : 0 < δ₂ := by have := cB0_pos; positivity
  let η : ℝ := min ((ε / (16 * cB0 * M * M)) ^ 2) (1 : ℝ)
  have hη_pos : 0 < η := by
    have : 0 < 16 * cB0 * M * M := by have := cB0_pos; positivity
    exact lt_min (by positivity) zero_lt_one
  let a : ℝ := max 0 (t₀ - η / 2)
  have ha_mem : a ∈ Set.Icc 0 T := ⟨le_max_left _ _, max_le hT (by linarith [ht₀.2])⟩
  have ha_le : a ≤ t₀ := max_le ht₀.1 (by linarith)
  have ht0_sub_a : t₀ - a ≤ η / 2 := by dsimp [a]; linarith [le_max_right (0 : ℝ) (t₀ - η / 2)]
  obtain ⟨δ_a, hδ_a, hheat_a⟩ := heatField_tendsto_zero (polyDuhamelField m hT hz₁ hz₂ ha_mem) (ε / 4) (by linarith)
  let δ : ℝ := min (min δ₁ δ₂) (min δ_a (η / 2))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ_a (by linarith))
  refine ⟨δ, hδ_pos, fun t ht hlt => ?_⟩
  simp only [ht, ht₀, ↓reduceDIte, dist_eq_norm]
  rw [Real.dist_eq] at hlt
  have hu₁ : ContinuousOn (fun s => polyUnscale m (z₁ s)) (Set.Icc 0 T) :=
    (polyUnscale_continuous m).comp_continuousOn hz₁
  have hu₂ : ContinuousOn (fun s => polyUnscale m (z₂ s)) (Set.Icc 0 T) :=
    (polyUnscale_continuous m).comp_continuousOn hz₂
  have htail_bd : ∀ {u₁ u₂ : ℝ} (hu₁m : u₁ ∈ Set.Icc 0 T) (hu₂m : u₂ ∈ Set.Icc 0 T) (hle : u₁ ≤ u₂),
      ‖polyDuhamelField m hT hz₁ hz₂ hu₂m -
        heatField (u₂ - u₁) (sub_nonneg.mpr hle) (polyDuhamelField m hT hz₁ hz₂ hu₁m)‖ ≤
      2 * cB0 * Real.sqrt (u₂ - u₁) * M * M := by
    intro u₁ u₂ hu₁m hu₂m hle
    have hshift₁ : ContinuousOn (fun s => z₁ (s + u₁)) (Set.Icc 0 (u₂ - u₁)) :=
      hz₁.comp (continuous_id.add continuous_const).continuousOn
        (fun s hs => ⟨by linarith [hs.1, hu₁m.1], by linarith [hs.2, hu₂m.2]⟩)
    have hshift₂ : ContinuousOn (fun s => z₂ (s + u₁)) (Set.Icc 0 (u₂ - u₁)) :=
      hz₂.comp (continuous_id.add continuous_const).continuousOn
        (fun s hs => ⟨by linarith [hs.1, hu₁m.1], by linarith [hs.2, hu₂m.2]⟩)
    have heq : polyDuhamelField m hT hz₁ hz₂ hu₂m -
        heatField (u₂ - u₁) (sub_nonneg.mpr hle) (polyDuhamelField m hT hz₁ hz₂ hu₁m) =
        polyDuhamelField m (sub_nonneg.mpr hle) hshift₁ hshift₂ ⟨sub_nonneg.mpr hle, le_refl _⟩ := by
      apply WienerField.ext; intro k
      change (((1 + freqNorm k) ^ m : ℝ) : ℂ) • duhamelHat (fun s => polyUnscale m (z₁ s))
          (fun s => polyUnscale m (z₂ s)) u₂ k -
        (Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (u₂ - u₁)) : ℂ) •
          ((((1 + freqNorm k) ^ m : ℝ) : ℂ) • duhamelHat (fun s => polyUnscale m (z₁ s))
            (fun s => polyUnscale m (z₂ s)) u₁ k) =
        (((1 + freqNorm k) ^ m : ℝ) : ℂ) • duhamelHat (fun s => polyUnscale m (z₁ (s + u₁)))
          (fun s => polyUnscale m (z₂ (s + u₁))) (u₂ - u₁) k
      rw [duhamelHat_split hu₁ hu₂ hu₁m hu₂m hle k, smul_add, smul_comm]
      abel
    rw [heq]
    exact polyDuhamelField_norm_le_sup m (sub_nonneg.mpr hle) hshift₁ hshift₂ hM_pos.le hM_pos.le
      (fun s hs => h1_bd (s + u₁) ⟨by linarith [hs.1, hu₁m.1], by linarith [hs.2, hu₂m.2]⟩)
      (fun s hs => h2_bd (s + u₁) ⟨by linarith [hs.1, hu₁m.1], by linarith [hs.2, hu₂m.2]⟩)
      ⟨sub_nonneg.mpr hle, le_refl _⟩
  rcases le_total t₀ t with hle | hle
  · have hlt1 : t - t₀ < δ₁ := by
      have := lt_of_lt_of_le hlt (le_trans (min_le_left _ _) (min_le_left _ _))
      rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at this
    have hlt2 : t - t₀ < δ₂ := by
      have := lt_of_lt_of_le hlt (le_trans (min_le_left _ _) (min_le_right _ _))
      rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at this
    have hsplit : polyDuhamelField m hT hz₁ hz₂ ht - polyDuhamelField m hT hz₁ hz₂ ht₀ =
        (polyDuhamelField m hT hz₁ hz₂ ht - heatField (t - t₀) (sub_nonneg.mpr hle) (polyDuhamelField m hT hz₁ hz₂ ht₀)) +
        (heatField (t - t₀) (sub_nonneg.mpr hle) (polyDuhamelField m hT hz₁ hz₂ ht₀) - polyDuhamelField m hT hz₁ hz₂ ht₀) := by abel
    rw [hsplit]
    have hA := htail_bd ht₀ ht hle
    have hB := hheat (t - t₀) (sub_nonneg.mpr hle) hlt1
    have hsqrt : Real.sqrt (t - t₀) < ε / (4 * cB0 * M * M) := by
      rw [Real.sqrt_lt' (by have := cB0_pos; positivity)]; exact hlt2
    have hA_lt : 2 * cB0 * Real.sqrt (t - t₀) * M * M < ε / 2 := by
      have hcoef : 0 < 2 * cB0 * M * M := by have := cB0_pos; positivity
      calc 2 * cB0 * Real.sqrt (t - t₀) * M * M
          = (2 * cB0 * M * M) * Real.sqrt (t - t₀) := by ring
        _ < (2 * cB0 * M * M) * (ε / (4 * cB0 * M * M)) := mul_lt_mul_of_pos_left hsqrt hcoef
        _ = ε / 2 := by field_simp [cB0_pos.ne', hM_pos.ne']; ring
    linarith [norm_add_le
      (polyDuhamelField m hT hz₁ hz₂ ht - heatField (t - t₀) (sub_nonneg.mpr hle) (polyDuhamelField m hT hz₁ hz₂ ht₀))
      (heatField (t - t₀) (sub_nonneg.mpr hle) (polyDuhamelField m hT hz₁ hz₂ ht₀) - polyDuhamelField m hT hz₁ hz₂ ht₀)]
  · have hsub_lt : t₀ - t < δ := by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hlt
    have ha_le_t : a ≤ t := by
      dsimp [a]; apply max_le ht.1
      have : t₀ - t < η / 2 := lt_of_lt_of_le hsub_lt (le_trans (min_le_right _ _) (min_le_right _ _))
      linarith
    have hsplit : polyDuhamelField m hT hz₁ hz₂ ht - polyDuhamelField m hT hz₁ hz₂ ht₀ =
        (polyDuhamelField m hT hz₁ hz₂ ht - heatField (t - a) (sub_nonneg.mpr ha_le_t) (polyDuhamelField m hT hz₁ hz₂ ha_mem)) -
        (polyDuhamelField m hT hz₁ hz₂ ht₀ - heatField (t₀ - a) (sub_nonneg.mpr ha_le) (polyDuhamelField m hT hz₁ hz₂ ha_mem)) +
        (heatField (t - a) (sub_nonneg.mpr ha_le_t) (polyDuhamelField m hT hz₁ hz₂ ha_mem) -
          heatField (t₀ - a) (sub_nonneg.mpr ha_le) (polyDuhamelField m hT hz₁ hz₂ ha_mem)) := by abel
    rw [hsplit]
    have h1 := htail_bd ha_mem ht ha_le_t
    have h2 := htail_bd ha_mem ht₀ ha_le
    have h3 : ‖heatField (t - a) (sub_nonneg.mpr ha_le_t) (polyDuhamelField m hT hz₁ hz₂ ha_mem) -
        heatField (t₀ - a) (sub_nonneg.mpr ha_le) (polyDuhamelField m hT hz₁ hz₂ ha_mem)‖ < ε / 4 := by
      have heq : heatField (t - a) (sub_nonneg.mpr ha_le_t) (polyDuhamelField m hT hz₁ hz₂ ha_mem) -
          heatField (t₀ - a) (sub_nonneg.mpr ha_le) (polyDuhamelField m hT hz₁ hz₂ ha_mem) =
          -(heatField (t - a) (sub_nonneg.mpr ha_le_t)
            (heatField (t₀ - t) (sub_nonneg.mpr hle) (polyDuhamelField m hT hz₁ hz₂ ha_mem) -
              polyDuhamelField m hT hz₁ hz₂ ha_mem)) := by
        apply WienerField.ext; intro k
        simp only [WienerField.sub_hat, WienerField.neg_hat, heatField, heatHat, smul_sub, smul_smul, neg_sub]
        congr 1; rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 1; congr 1; congr 1; ring
      rw [heq, norm_neg]
      calc ‖heatField (t - a) (sub_nonneg.mpr ha_le_t) _‖
          ≤ ‖heatField (t₀ - t) (sub_nonneg.mpr hle) (polyDuhamelField m hT hz₁ hz₂ ha_mem) -
              polyDuhamelField m hT hz₁ hz₂ ha_mem‖ := heatField_norm_le _ _
        _ < ε / 4 := hheat_a (t₀ - t) (sub_nonneg.mpr hle)
            (lt_of_lt_of_le hsub_lt (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hsqrt_le : ∀ {d : ℝ}, d ≤ η / 2 → 2 * cB0 * Real.sqrt d * M * M ≤ ε / 8 := by
      intro d hd
      have hsq : Real.sqrt d ≤ ε / (16 * cB0 * M * M) := by
        rw [Real.sqrt_le_iff]
        refine ⟨by have := cB0_pos; positivity, ?_⟩
        have hη_le : η ≤ (ε / (16 * cB0 * M * M)) ^ 2 := min_le_left _ _
        linarith
      have hcoef : 0 < 2 * cB0 * M * M := by have := cB0_pos; positivity
      calc 2 * cB0 * Real.sqrt d * M * M
          = (2 * cB0 * M * M) * Real.sqrt d := by ring
        _ ≤ (2 * cB0 * M * M) * (ε / (16 * cB0 * M * M)) := mul_le_mul_of_nonneg_left hsq hcoef.le
        _ = ε / 8 := by field_simp [cB0_pos.ne', hM_pos.ne']; ring
    have h1_le := h1.trans (hsqrt_le (by linarith))
    have h2_le := h2.trans (hsqrt_le ht0_sub_a)
    have htri := norm_add_le
      ((polyDuhamelField m hT hz₁ hz₂ ht - heatField (t - a) (sub_nonneg.mpr ha_le_t) (polyDuhamelField m hT hz₁ hz₂ ha_mem)) -
       (polyDuhamelField m hT hz₁ hz₂ ht₀ - heatField (t₀ - a) (sub_nonneg.mpr ha_le) (polyDuhamelField m hT hz₁ hz₂ ha_mem)))
      (heatField (t - a) (sub_nonneg.mpr ha_le_t) (polyDuhamelField m hT hz₁ hz₂ ha_mem) -
        heatField (t₀ - a) (sub_nonneg.mpr ha_le) (polyDuhamelField m hT hz₁ hz₂ ha_mem))
    have htri2 := norm_sub_le
      (polyDuhamelField m hT hz₁ hz₂ ht - heatField (t - a) (sub_nonneg.mpr ha_le_t) (polyDuhamelField m hT hz₁ hz₂ ha_mem))
      (polyDuhamelField m hT hz₁ hz₂ ht₀ - heatField (t₀ - a) (sub_nonneg.mpr ha_le) (polyDuhamelField m hT hz₁ hz₂ ha_mem))
    linarith

/-- Local polynomial-weight contraction in `PathSpace T`: for any `u0 : SmoothField`, `m : ℕ`,
`R > 0`, `T ≥ 0` with `‖polyScale m u0‖ ≤ R / 2` and `8 * cB0 * √T * R ≤ 1`, there exists
`z : PathSpace T` with `‖z‖ ≤ R` such that `u = polyUnscale m ∘ pathExtend z` is a mild solution
on `[0, T]` with `smoothDist m (u t) (u t₀) = ‖z t - z t₀‖`! -/
theorem local_poly_exists (m : ℕ) {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T)
    (hsmall : 8 * cB0 * Real.sqrt T * R ≤ 1)
    (u0 : SmoothField) (hu0 : ‖polyScale m u0‖ ≤ R / 2) :
    ∃ z : PathSpace T,
      ‖z‖ ≤ R ∧
      IsMildSolOn u0.toWienerField T (fun t => polyUnscale m (pathExtend z t)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : Freq,
        (pathExtend z t).hat k = (((1 + freqNorm k) ^ m : ℝ) : ℂ) •
          (polyUnscale m (pathExtend z t)).hat k) := by
  let polyBPath : PathSpace T → PathSpace T → PathSpace T := fun f g =>
    ⟨fun t => polyDuhamelField m hT (pathExtend_continuousOn f) (pathExtend_continuousOn g) t.2, by
      have hcont := polyDuhamelField_continuousOn m hT (pathExtend_continuousOn f) (pathExtend_continuousOn g)
      have heq : (fun t : Set.Icc (0 : ℝ) T =>
          polyDuhamelField m hT (pathExtend_continuousOn f) (pathExtend_continuousOn g) t.2) =
        fun t : Set.Icc (0 : ℝ) T =>
          if ht : t.1 ∈ Set.Icc 0 T then
            polyDuhamelField m hT (pathExtend_continuousOn f) (pathExtend_continuousOn g) ht
          else 0 := by funext t; simp [t.2]
      rw [heq]; exact hcont.domRestrict⟩
  have hB_norm : ∀ f g : PathSpace T, ‖polyBPath f g‖ ≤ 2 * cB0 * Real.sqrt T * ‖f‖ * ‖g‖ := by
    intro f g
    refine pathNorm_le _ (by have := cB0_pos; positivity) (fun t => ?_)
    have h1 := polyDuhamelField_norm_le_sup m hT (pathExtend_continuousOn f) (pathExtend_continuousOn g)
      (norm_nonneg f) (norm_nonneg g)
      (fun s hs => pathExtend_norm_le f hs) (fun s hs => pathExtend_norm_le g hs) t.2
    have hsq : Real.sqrt t.1 ≤ Real.sqrt T := Real.sqrt_le_sqrt t.2.2
    have hcoef : 0 ≤ 2 * cB0 * ‖f‖ * ‖g‖ := by have := cB0_pos; positivity
    calc ‖polyBPath f g t‖
        ≤ 2 * cB0 * Real.sqrt t.1 * ‖f‖ * ‖g‖ := h1
      _ = (2 * cB0 * ‖f‖ * ‖g‖) * Real.sqrt t.1 := by ring
      _ ≤ (2 * cB0 * ‖f‖ * ‖g‖) * Real.sqrt T := mul_le_mul_of_nonneg_left hsq hcoef
      _ = 2 * cB0 * Real.sqrt T * ‖f‖ * ‖g‖ := by ring
  have hB_diff : ∀ f₁ f₂ : PathSpace T,
      ‖polyBPath f₁ f₁ - polyBPath f₂ f₂‖ ≤ 2 * cB0 * Real.sqrt T * (‖f₁‖ + ‖f₂‖) * ‖f₁ - f₂‖ := by
    intro f₁ f₂
    have hsplit : polyBPath f₁ f₁ - polyBPath f₂ f₂ = polyBPath (f₁ - f₂) f₁ + polyBPath f₂ (f₁ - f₂) := by
      apply ContinuousMap.ext; intro t; apply WienerField.ext; intro k
      change polyDuhamelHat m (pathExtend f₁) (pathExtend f₁) t.1 k -
          polyDuhamelHat m (pathExtend f₂) (pathExtend f₂) t.1 k =
        polyDuhamelHat m (pathExtend (f₁ - f₂)) (pathExtend f₁) t.1 k +
          polyDuhamelHat m (pathExtend f₂) (pathExtend (f₁ - f₂)) t.1 k
      unfold polyDuhamelHat
      rw [← smul_sub, ← smul_add]
      congr 1
      have hsub1 : duhamelHat (fun s => polyUnscale m (pathExtend (f₁ - f₂) s))
            (fun s => polyUnscale m (pathExtend f₁ s)) t.1 k =
          duhamelHat (fun s => polyUnscale m (pathExtend f₁ s)) (fun s => polyUnscale m (pathExtend f₁ s)) t.1 k -
          duhamelHat (fun s => polyUnscale m (pathExtend f₂ s)) (fun s => polyUnscale m (pathExtend f₁ s)) t.1 k := by
        have heq : duhamelHat (fun s => polyUnscale m (pathExtend (f₁ - f₂) s))
              (fun s => polyUnscale m (pathExtend f₁ s)) t.1 k =
            duhamelHat (fun s => polyUnscale m (pathExtend f₁ s) - polyUnscale m (pathExtend f₂ s))
              (fun s => polyUnscale m (pathExtend f₁ s)) t.1 k := by
          unfold duhamelHat; congr 1; apply intervalIntegral.integral_congr; intro s hs
          rw [Set.uIcc_of_le t.2.1] at hs; dsimp only
          have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩
          have : pathExtend (f₁ - f₂) s = pathExtend f₁ s - pathExtend f₂ s := by simp [pathExtend, hsT]
          rw [this, polyUnscale_sub]
        rw [heq]
        exact duhamelHat_sub_left ((polyUnscale_continuous m).comp_continuousOn (pathExtend_continuousOn f₁))
          ((polyUnscale_continuous m).comp_continuousOn (pathExtend_continuousOn f₂))
          ((polyUnscale_continuous m).comp_continuousOn (pathExtend_continuousOn f₁)) t.2 k
      have hsub2 : duhamelHat (fun s => polyUnscale m (pathExtend f₂ s))
            (fun s => polyUnscale m (pathExtend (f₁ - f₂) s)) t.1 k =
          duhamelHat (fun s => polyUnscale m (pathExtend f₂ s)) (fun s => polyUnscale m (pathExtend f₁ s)) t.1 k -
          duhamelHat (fun s => polyUnscale m (pathExtend f₂ s)) (fun s => polyUnscale m (pathExtend f₂ s)) t.1 k := by
        have heq : duhamelHat (fun s => polyUnscale m (pathExtend f₂ s))
              (fun s => polyUnscale m (pathExtend (f₁ - f₂) s)) t.1 k =
            duhamelHat (fun s => polyUnscale m (pathExtend f₂ s))
              (fun s => polyUnscale m (pathExtend f₁ s) - polyUnscale m (pathExtend f₂ s)) t.1 k := by
          unfold duhamelHat; congr 1; apply intervalIntegral.integral_congr; intro s hs
          rw [Set.uIcc_of_le t.2.1] at hs; dsimp only
          have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩
          have : pathExtend (f₁ - f₂) s = pathExtend f₁ s - pathExtend f₂ s := by simp [pathExtend, hsT]
          rw [this, polyUnscale_sub]
        rw [heq]
        exact duhamelHat_sub_right ((polyUnscale_continuous m).comp_continuousOn (pathExtend_continuousOn f₂))
          ((polyUnscale_continuous m).comp_continuousOn (pathExtend_continuousOn f₁))
          ((polyUnscale_continuous m).comp_continuousOn (pathExtend_continuousOn f₂)) t.2 k
      rw [hsub1, hsub2]; abel
    rw [hsplit]
    have h1 := hB_norm (f₁ - f₂) f₁
    have h2 := hB_norm f₂ (f₁ - f₂)
    calc ‖polyBPath (f₁ - f₂) f₁ + polyBPath f₂ (f₁ - f₂)‖
        ≤ ‖polyBPath (f₁ - f₂) f₁‖ + ‖polyBPath f₂ (f₁ - f₂)‖ := norm_add_le _ _
      _ ≤ 2 * cB0 * Real.sqrt T * ‖f₁ - f₂‖ * ‖f₁‖ + 2 * cB0 * Real.sqrt T * ‖f₂‖ * ‖f₁ - f₂‖ := by linarith
      _ = 2 * cB0 * Real.sqrt T * (‖f₁‖ + ‖f₂‖) * ‖f₁ - f₂‖ := by ring
  let B : Set (PathSpace T) := Metric.closedBall 0 R
  have hB_closed : IsClosed B := Metric.isClosed_closedBall
  have : CompleteSpace B := hB_closed.completeSpace_coe
  let Φ_raw : PathSpace T → PathSpace T := fun z => heatPath hT (polyScale m u0) + polyBPath z z
  have hmaps : ∀ z ∈ B, Φ_raw z ∈ B := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
    have h1 := heatPath_norm_le hT (polyScale m u0)
    have h2 := hB_norm z z
    have h3 : 2 * cB0 * Real.sqrt T * ‖z‖ * ‖z‖ ≤ R / 4 := by
      have hcoef : 0 ≤ 2 * cB0 * Real.sqrt T := by have := cB0_pos; positivity
      have hz2 : ‖z‖ * ‖z‖ ≤ R * R := mul_le_mul hz hz (norm_nonneg z) hR.le
      calc 2 * cB0 * Real.sqrt T * ‖z‖ * ‖z‖
          = (2 * cB0 * Real.sqrt T) * (‖z‖ * ‖z‖) := by ring
        _ ≤ (2 * cB0 * Real.sqrt T) * (R * R) := mul_le_mul_of_nonneg_left hz2 hcoef
        _ = (8 * cB0 * Real.sqrt T * R) * (R / 4) := by ring
        _ ≤ 1 * (R / 4) := mul_le_mul_of_nonneg_right hsmall (by linarith)
        _ = R / 4 := one_mul _
    calc ‖Φ_raw z‖ ≤ ‖heatPath hT (polyScale m u0)‖ + ‖polyBPath z z‖ := norm_add_le _ _
      _ ≤ R / 2 + R / 4 := by linarith
      _ ≤ R := by linarith
  let Φ : B → B := fun z => ⟨Φ_raw z.1, hmaps z.1 z.2⟩
  have hcontr : ContractingWith (1 / 2 : NNReal) Φ := by
    refine ⟨by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro z₁ z₂
    change dist (Φ_raw z₁.1) (Φ_raw z₂.1) ≤ (1 / 2 : ℝ) * dist z₁.1 z₂.1
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : Φ_raw z₁.1 - Φ_raw z₂.1 = polyBPath z₁.1 z₁.1 - polyBPath z₂.1 z₂.1 := by
      dsimp [Φ_raw]; abel
    rw [hsub]
    have hz₁ : ‖z₁.1‖ ≤ R := by have h := Metric.mem_closedBall.mp z₁.2; rwa [dist_zero_right] at h
    have hz₂ : ‖z₂.1‖ ≤ R := by have h := Metric.mem_closedBall.mp z₂.2; rwa [dist_zero_right] at h
    have h2 : 2 * cB0 * Real.sqrt T * (‖z₁.1‖ + ‖z₂.1‖) ≤ 1 / 2 := by
      have hcoef : 0 ≤ 2 * cB0 * Real.sqrt T := by have := cB0_pos; positivity
      calc 2 * cB0 * Real.sqrt T * (‖z₁.1‖ + ‖z₂.1‖)
          ≤ 2 * cB0 * Real.sqrt T * (R + R) := mul_le_mul_of_nonneg_left (by linarith) hcoef
        _ = (8 * cB0 * Real.sqrt T * R) / 2 := by ring
        _ ≤ 1 / 2 := by linarith
    exact (hB_diff z₁.1 z₂.1).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  have h0_mem : (0 : PathSpace T) ∈ B := by rw [Metric.mem_closedBall, dist_self]; exact hR.le
  have : Nonempty B := ⟨⟨0, h0_mem⟩⟩
  let z_fix : B := hcontr.fixedPoint Φ
  have hfix : Φ_raw z_fix.1 = z_fix.1 := congrArg Subtype.val hcontr.fixedPoint_isFixedPt
  refine ⟨z_fix.1, ?_, ?_, ?_⟩
  · have h := Metric.mem_closedBall.mp z_fix.2; rwa [dist_zero_right] at h
  · refine isMildSolOn_of_continuousOn hT
      ((polyUnscale_continuous m).comp_continuousOn (pathExtend_continuousOn z_fix.1)) ?_
    intro t ht k
    have hval := congrArg (fun p : PathSpace T => (p ⟨t, ht⟩).hat k) hfix.symm
    change ((((1 + freqNorm k) ^ m)⁻¹ : ℝ) : ℂ) • (pathExtend z_fix.1 t).hat k = _
    rw [pathExtend_apply z_fix.1 ht]
    rw [hval]
    change ((((1 + freqNorm k) ^ m)⁻¹ : ℝ) : ℂ) •
      ((Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) : ℂ) •
          ((((1 + freqNorm k) ^ m : ℝ) : ℂ) • u0.hat k) +
        (((1 + freqNorm k) ^ m : ℝ) : ℂ) •
          duhamelHat (fun s => polyUnscale m (pathExtend z_fix.1 s))
            (fun s => polyUnscale m (pathExtend z_fix.1 s)) t k) = _
    rw [smul_add, smul_smul, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul]
    have hinv : ((1 + freqNorm k) ^ m)⁻¹ * (1 + freqNorm k) ^ m = 1 :=
      inv_mul_cancel₀ (one_add_freqNorm_pow_pos m k).ne'
    have h1 : ((1 + freqNorm k) ^ m)⁻¹ * Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) *
        (1 + freqNorm k) ^ m = Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) := by
      calc ((1 + freqNorm k) ^ m)⁻¹ * Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) * (1 + freqNorm k) ^ m
          = Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) * (((1 + freqNorm k) ^ m)⁻¹ * (1 + freqNorm k) ^ m) := by ring
        _ = Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) := by rw [hinv, mul_one]
    rw [h1, hinv]
    simp [heatHat]
  · intro t _ k
    change (pathExtend z_fix.1 t).hat k =
      (((1 + freqNorm k) ^ m : ℝ) : ℂ) •
        (((((1 + freqNorm k) ^ m)⁻¹ : ℝ) : ℂ) • (pathExtend z_fix.1 t).hat k)
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (one_add_freqNorm_pow_pos m k).ne']
    simp

/-! ### Gevrey Contraction in `PathSpace T` (Change of Variables `y(t) = e^{2π√t |k|} u(t)`) -/

/-- Gevrey-scaled heat evolution `e^{2π√t|k| - 4π²|k|² t} u0̂(k)` as a `WienerField` (`‖·‖ ≤ e^{1/4} ‖u0‖`). -/
noncomputable def gevreyHeatField (t : ℝ) (ht : 0 ≤ t) (u0 : WienerField) : WienerField where
  hat := fun k =>
    (Real.exp (2 * Real.pi * Real.sqrt t * freqNorm k - (2 * Real.pi * freqNorm k) ^ 2 * t) : ℂ) • u0.hat k
  summable_norm := by
    refine (u0.summable_norm.mul_left (Real.exp (1 / 4))).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (2 * Real.pi * Real.sqrt t * freqNorm k - (2 * Real.pi * freqNorm k) ^ 2 * t) ≤
        Real.exp (1 / 4) := by
      rw [Real.exp_le_exp]
      set x := 2 * Real.pi * Real.sqrt t * freqNorm k
      have hx2 : x ^ 2 = (2 * Real.pi * freqNorm k) ^ 2 * t := by
        dsimp [x]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt ht]; ring
      nlinarith [sq_nonneg (x - 1 / 2)]
    exact mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
  real_symm := fun k => by rw [freqNorm_neg, u0.real_symm, conjVec_smul_real]
  mean_zero := by simp [u0.mean_zero]
  div_free := fun k => by rw [kDot_smul_right, u0.div_free, mul_zero]

lemma gevreyHeatField_norm_le {t : ℝ} (ht : 0 ≤ t) (u0 : WienerField) :
    ‖gevreyHeatField t ht u0‖ ≤ Real.exp (1 / 4) * ‖u0‖ := by
  change wienerNorm (gevreyHeatField t ht u0) ≤ Real.exp (1 / 4) * wienerNorm u0
  unfold wienerNorm
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k => ?_) (gevreyHeatField t ht u0).summable_norm
    (u0.summable_norm.mul_left _)
  change ‖(Real.exp (2 * Real.pi * Real.sqrt t * freqNorm k - (2 * Real.pi * freqNorm k) ^ 2 * t) : ℂ) •
      u0.hat k‖ ≤ Real.exp (1 / 4) * ‖u0.hat k‖
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (2 * Real.pi * Real.sqrt t * freqNorm k - (2 * Real.pi * freqNorm k) ^ 2 * t) ≤
      Real.exp (1 / 4) := by
    rw [Real.exp_le_exp]
    set x := 2 * Real.pi * Real.sqrt t * freqNorm k
    have hx2 : x ^ 2 = (2 * Real.pi * freqNorm k) ^ 2 * t := by
      dsimp [x]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt ht]; ring
    nlinarith [sq_nonneg (x - 1 / 2)]
  exact mul_le_mul_of_nonneg_right hexp (norm_nonneg _)

lemma gevreyHeatField_continuousOn (u0 : WienerField) :
    ContinuousOn (fun t : ℝ => gevreyHeatField (max 0 t) (le_max_left 0 t) u0) (Set.Ici (0 : ℝ)) := by
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have htail : ∃ S : Finset Freq, ∑' k : ((S : Set Freq)ᶜ : Set Freq), ‖u0.hat k.1‖ <
      ε / (8 * Real.exp (1 / 4)) := by
    obtain ⟨S, hS'⟩ := Metric.tendsto_atTop.mp u0.summable_norm.hasSum
      (ε / (8 * Real.exp (1 / 4))) (by positivity)
    refine ⟨S, ?_⟩
    have hsplit : (∑ x ∈ S, ‖u0.hat x‖) + ∑' x : ((S : Set Freq)ᶜ : Set Freq), ‖u0.hat x.1‖ =
        ∑' x : Freq, ‖u0.hat x‖ := u0.summable_norm.sum_add_tsum_compl (s := S)
    have h1 := hS' S (Finset.Subset.refl S)
    rw [Real.dist_eq, abs_lt] at h1; linarith
  obtain ⟨S, hS⟩ := htail
  have hfin : ∀ k ∈ S, ∃ δ_k > 0, ∀ t : ℝ, 0 ≤ t → |t - t₀| < δ_k →
      |Real.exp (2 * Real.pi * Real.sqrt t * freqNorm k - (2 * Real.pi * freqNorm k) ^ 2 * t) -
       Real.exp (2 * Real.pi * Real.sqrt t₀ * freqNorm k - (2 * Real.pi * freqNorm k) ^ 2 * t₀)| *
        ‖u0.hat k‖ < ε / (2 * (S.card + 1 : ℝ)) := by
    intro k _
    let g : ℝ → ℝ := fun t =>
      Real.exp (2 * Real.pi * Real.sqrt t * freqNorm k - (2 * Real.pi * freqNorm k) ^ 2 * t)
    have hg : Continuous g := by
      dsimp [g]
      exact Real.continuous_exp.comp
        (((continuous_const.mul Real.continuous_sqrt).mul continuous_const).sub
          (continuous_const.mul continuous_id))
    have hcont : ContinuousAt (fun t => |g t - g t₀| * ‖u0.hat k‖) t₀ :=
      ((hg.continuousAt.sub continuousAt_const).abs).mul continuousAt_const
    obtain ⟨δ_k, hδk, hbd⟩ := Metric.continuousAt_iff.mp hcont (ε / (2 * (S.card + 1 : ℝ))) (by positivity)
    refine ⟨δ_k, hδk, fun t _ hlt => ?_⟩
    have := hbd (by simpa [Real.dist_eq] using hlt)
    simpa [g, Real.dist_eq, abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))] using this
  choose δf hδf_pos hδf_bd using hfin
  let δ : ℝ := if hne : S.Nonempty then S.inf' hne (fun k => if hk : k ∈ S then δf k hk else 1) else 1
  have hδ_pos : 0 < δ := by
    dsimp [δ]; split_ifs with hne
    · rw [Finset.lt_inf'_iff]; intro k hk; simp [hk, hδf_pos k hk]
    · norm_num
  refine ⟨δ, hδ_pos, fun t ht hlt => ?_⟩
  rw [dist_eq_norm]
  change wienerNorm (gevreyHeatField (max 0 t) (le_max_left 0 t) u0 -
    gevreyHeatField (max 0 t₀) (le_max_left 0 t₀) u0) < ε
  unfold wienerNorm
  rw [← (gevreyHeatField (max 0 t) (le_max_left 0 t) u0 -
    gevreyHeatField (max 0 t₀) (le_max_left 0 t₀) u0).summable_norm.sum_add_tsum_compl (s := S)]
  have hterm : ∀ k : Freq,
      ‖(gevreyHeatField (max 0 t) (le_max_left 0 t) u0 -
        gevreyHeatField (max 0 t₀) (le_max_left 0 t₀) u0).hat k‖ =
      |Real.exp (2 * Real.pi * Real.sqrt t * freqNorm k - (2 * Real.pi * freqNorm k) ^ 2 * t) -
       Real.exp (2 * Real.pi * Real.sqrt t₀ * freqNorm k - (2 * Real.pi * freqNorm k) ^ 2 * t₀)| *
        ‖u0.hat k‖ := by
    intro k
    have hmt : max 0 t = t := max_eq_right ht
    have hmt0 : max 0 t₀ = t₀ := max_eq_right ht₀
    simp only [WienerField.sub_hat, gevreyHeatField, hmt, hmt0]
    rw [← sub_smul, ← Complex.ofReal_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hsum_S : ∑ k ∈ S, ‖(gevreyHeatField (max 0 t) (le_max_left 0 t) u0 -
      gevreyHeatField (max 0 t₀) (le_max_left 0 t₀) u0).hat k‖ < ε / 2 := by
    by_cases hne : S.Nonempty
    · calc ∑ k ∈ S, ‖(gevreyHeatField (max 0 t) (le_max_left 0 t) u0 -
              gevreyHeatField (max 0 t₀) (le_max_left 0 t₀) u0).hat k‖
          < ∑ _k ∈ S, (ε / (2 * (S.card + 1 : ℝ))) := by
            refine Finset.sum_lt_sum_of_nonempty hne (fun k hk => ?_)
            rw [hterm]
            apply hδf_bd k hk t ht
            have hle : δ ≤ δf k hk := by
              have hδ_eq : δ = S.inf' hne (fun j => if hj : j ∈ S then δf j hj else 1) := by
                dsimp [δ]; split_ifs; rfl
              rw [hδ_eq]
              have h1 := Finset.inf'_le (f := fun j => if hj : j ∈ S then δf j hj else 1) hk
              have h2 : (if hj : k ∈ S then δf k hj else 1) = δf k hk := by split_ifs; rfl
              exact h2 ▸ h1
            rw [Real.dist_eq] at hlt; linarith
        _ = (S.card : ℝ) * (ε / (2 * (S.card + 1 : ℝ))) := by simp
        _ < ε / 2 := by
            have hcard : (S.card : ℝ) < (S.card : ℝ) + 1 := by linarith
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp; linarith
  have htail_le : ∑' k : ((S : Set Freq)ᶜ : Set Freq),
      ‖(gevreyHeatField (max 0 t) (le_max_left 0 t) u0 -
        gevreyHeatField (max 0 t₀) (le_max_left 0 t₀) u0).hat k.1‖ ≤
      2 * Real.exp (1 / 4) * ∑' k : ((S : Set Freq)ᶜ : Set Freq), ‖u0.hat k.1‖ := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k => ?_)
      ((gevreyHeatField (max 0 t) (le_max_left 0 t) u0 -
        gevreyHeatField (max 0 t₀) (le_max_left 0 t₀) u0).summable_norm.subtype _)
      ((u0.summable_norm.subtype _).mul_left _)
    rw [hterm]
    have hle_exp : ∀ s : ℝ, 0 ≤ s →
        Real.exp (2 * Real.pi * Real.sqrt s * freqNorm k.1 - (2 * Real.pi * freqNorm k.1) ^ 2 * s) ≤
          Real.exp (1 / 4) := by
      intro s hs; rw [Real.exp_le_exp]
      set x := 2 * Real.pi * Real.sqrt s * freqNorm k.1
      have hx2 : x ^ 2 = (2 * Real.pi * freqNorm k.1) ^ 2 * s := by
        dsimp [x]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hs]; ring
      nlinarith [sq_nonneg (x - 1 / 2)]
    have habs : |Real.exp (2 * Real.pi * Real.sqrt t * freqNorm k.1 - (2 * Real.pi * freqNorm k.1) ^ 2 * t) -
        Real.exp (2 * Real.pi * Real.sqrt t₀ * freqNorm k.1 - (2 * Real.pi * freqNorm k.1) ^ 2 * t₀)| ≤
        2 * Real.exp (1 / 4) := by
      have h1 := hle_exp t ht
      have h2 := hle_exp t₀ ht₀
      have hp1 := (Real.exp_pos (2 * Real.pi * Real.sqrt t * freqNorm k.1 - (2 * Real.pi * freqNorm k.1) ^ 2 * t)).le
      have hp2 := (Real.exp_pos (2 * Real.pi * Real.sqrt t₀ * freqNorm k.1 - (2 * Real.pi * freqNorm k.1) ^ 2 * t₀)).le
      rw [abs_le]; constructor <;> linarith
    exact mul_le_mul_of_nonneg_right habs (norm_nonneg _)
  have htail_lt : 2 * Real.exp (1 / 4) * ∑' k : ((S : Set Freq)ᶜ : Set Freq), ‖u0.hat k.1‖ < ε / 4 := by
    have hexp_pos : 0 < Real.exp (1 / 4) := Real.exp_pos _
    calc 2 * Real.exp (1 / 4) * ∑' k : ((S : Set Freq)ᶜ : Set Freq), ‖u0.hat k.1‖
        < 2 * Real.exp (1 / 4) * (ε / (8 * Real.exp (1 / 4))) :=
          mul_lt_mul_of_pos_left hS (by positivity)
      _ = ε / 4 := by field_simp [hexp_pos.ne']; ring
  linarith

/-- Continuity of `t ↦ gevreyUnscale t (y t)` on `[0, T]` when `y` is continuous on `[0, T]`. -/
lemma gevreyUnscale_comp_continuousOn {T : ℝ} {y : ℝ → WienerField}
    (hy : ContinuousOn y (Set.Icc 0 T)) :
    ContinuousOn (fun t : ℝ => gevreyUnscale t (y t)) (Set.Icc 0 T) := by
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have h1 : ∃ δ₁ > 0, ∀ t ∈ Set.Icc (0 : ℝ) T, |t - t₀| < δ₁ →
      ‖gevreyUnscale t (y t₀) - gevreyUnscale t₀ (y t₀)‖ < ε / 2 := by
    have htail : ∃ S : Finset Freq, ∑' k : ((S : Set Freq)ᶜ : Set Freq), ‖(y t₀).hat k.1‖ < ε / 8 := by
      obtain ⟨S, hS'⟩ := Metric.tendsto_atTop.mp (y t₀).summable_norm.hasSum (ε / 8) (by linarith)
      refine ⟨S, ?_⟩
      have hsplit : (∑ x ∈ S, ‖(y t₀).hat x‖) + ∑' x : ((S : Set Freq)ᶜ : Set Freq), ‖(y t₀).hat x.1‖ =
          ∑' x : Freq, ‖(y t₀).hat x‖ := (y t₀).summable_norm.sum_add_tsum_compl (s := S)
      have h := hS' S (Finset.Subset.refl S)
      rw [Real.dist_eq, abs_lt] at h; linarith
    obtain ⟨S, hS⟩ := htail
    have hfin : ∀ k ∈ S, ∃ δ_k > 0, ∀ t : ℝ, |t - t₀| < δ_k →
        |Real.exp (-(2 * Real.pi * Real.sqrt (max 0 t) * freqNorm k)) -
         Real.exp (-(2 * Real.pi * Real.sqrt (max 0 t₀) * freqNorm k))| * ‖(y t₀).hat k‖ <
          ε / (4 * (S.card + 1 : ℝ)) := by
      intro k _
      let g : ℝ → ℝ := fun t => Real.exp (-(2 * Real.pi * Real.sqrt (max 0 t) * freqNorm k))
      have hg : Continuous g := by
        dsimp [g]
        exact Real.continuous_exp.comp
          ((((continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.max continuous_id))).mul continuous_const)).neg)
      have hcont : ContinuousAt (fun t => |g t - g t₀| * ‖(y t₀).hat k‖) t₀ :=
        ((hg.continuousAt.sub continuousAt_const).abs).mul continuousAt_const
      obtain ⟨δ_k, hδk, hbd⟩ := Metric.continuousAt_iff.mp hcont (ε / (4 * (S.card + 1 : ℝ))) (by positivity)
      refine ⟨δ_k, hδk, fun t hlt => ?_⟩
      have := hbd (by simpa [Real.dist_eq] using hlt)
      simpa [g, Real.dist_eq, abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))] using this
    choose δf hδf_pos hδf_bd using hfin
    let δ₁ : ℝ := if hne : S.Nonempty then S.inf' hne (fun k => if hk : k ∈ S then δf k hk else 1) else 1
    have hδ₁ : 0 < δ₁ := by
      dsimp [δ₁]; split_ifs with hne
      · rw [Finset.lt_inf'_iff]; intro k hk; simp [hk, hδf_pos k hk]
      · norm_num
    refine ⟨δ₁, hδ₁, fun t _ hlt => ?_⟩
    change wienerNorm (gevreyUnscale t (y t₀) - gevreyUnscale t₀ (y t₀)) < ε / 2
    unfold wienerNorm
    rw [← (gevreyUnscale t (y t₀) - gevreyUnscale t₀ (y t₀)).summable_norm.sum_add_tsum_compl (s := S)]
    have hterm : ∀ k : Freq, ‖(gevreyUnscale t (y t₀) - gevreyUnscale t₀ (y t₀)).hat k‖ =
        |Real.exp (-(2 * Real.pi * Real.sqrt (max 0 t) * freqNorm k)) -
         Real.exp (-(2 * Real.pi * Real.sqrt (max 0 t₀) * freqNorm k))| * ‖(y t₀).hat k‖ := by
      intro k
      change ‖((Real.exp _ : ℝ) : ℂ) • (y t₀).hat k - ((Real.exp _ : ℝ) : ℂ) • (y t₀).hat k‖ = _
      rw [← sub_smul, ← Complex.ofReal_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hsum_S : ∑ k ∈ S, ‖(gevreyUnscale t (y t₀) - gevreyUnscale t₀ (y t₀)).hat k‖ < ε / 4 := by
      by_cases hne : S.Nonempty
      · calc ∑ k ∈ S, ‖(gevreyUnscale t (y t₀) - gevreyUnscale t₀ (y t₀)).hat k‖
            < ∑ _k ∈ S, (ε / (4 * (S.card + 1 : ℝ))) := by
              refine Finset.sum_lt_sum_of_nonempty hne (fun k hk => ?_)
              rw [hterm]
              apply hδf_bd k hk t
              have hle : δ₁ ≤ δf k hk := by
                have hδ_eq : δ₁ = S.inf' hne (fun j => if hj : j ∈ S then δf j hj else 1) := by
                  dsimp [δ₁]; split_ifs; rfl
                rw [hδ_eq]
                have h1 := Finset.inf'_le (f := fun j => if hj : j ∈ S then δf j hj else 1) hk
                have h2 : (if hj : k ∈ S then δf k hj else 1) = δf k hk := by split_ifs; rfl
                exact h2 ▸ h1
              linarith
          _ = (S.card : ℝ) * (ε / (4 * (S.card + 1 : ℝ))) := by simp
          _ < ε / 4 := by
              have hcard : (S.card : ℝ) < (S.card : ℝ) + 1 := by linarith
              rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp; linarith
    have htail_le : ∑' k : ((S : Set Freq)ᶜ : Set Freq),
        ‖(gevreyUnscale t (y t₀) - gevreyUnscale t₀ (y t₀)).hat k.1‖ ≤
        2 * ∑' k : ((S : Set Freq)ᶜ : Set Freq), ‖(y t₀).hat k.1‖ := by
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun k => ?_)
        ((gevreyUnscale t (y t₀) - gevreyUnscale t₀ (y t₀)).summable_norm.subtype _)
        (((y t₀).summable_norm.subtype _).mul_left 2)
      rw [hterm]
      have hle1 : ∀ s : ℝ, Real.exp (-(2 * Real.pi * Real.sqrt (max 0 s) * freqNorm k.1)) ≤ 1 := by
        intro s; rw [Real.exp_le_one_iff]
        have : 0 ≤ 2 * Real.pi * Real.sqrt (max 0 s) * freqNorm k.1 :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (Real.sqrt_nonneg _))
            (freqNorm_nonneg k.1)
        linarith
      have habs : |Real.exp (-(2 * Real.pi * Real.sqrt (max 0 t) * freqNorm k.1)) -
          Real.exp (-(2 * Real.pi * Real.sqrt (max 0 t₀) * freqNorm k.1))| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [hle1 t, hle1 t₀,
          Real.exp_pos (-(2 * Real.pi * Real.sqrt (max 0 t) * freqNorm k.1)),
          Real.exp_pos (-(2 * Real.pi * Real.sqrt (max 0 t₀) * freqNorm k.1))]
      exact mul_le_mul_of_nonneg_right habs (norm_nonneg _)
    linarith
  obtain ⟨δ₁, hδ₁, hbd₁⟩ := h1
  obtain ⟨δ₂, hδ₂, hbd₂⟩ := Metric.continuousWithinAt_iff.mp (hy t₀ ht₀) (ε / 2) (by linarith)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hlt => ?_⟩
  rw [dist_eq_norm]
  have hsplit : gevreyUnscale t (y t) - gevreyUnscale t₀ (y t₀) =
      gevreyUnscale t (y t - y t₀) + (gevreyUnscale t (y t₀) - gevreyUnscale t₀ (y t₀)) := by
    rw [gevreyUnscale_sub]; abel
  rw [hsplit]
  have ha : ‖gevreyUnscale t (y t - y t₀)‖ < ε / 2 :=
    lt_of_le_of_lt (gevreyUnscale_norm_le t _) (by
      have := hbd₂ ht (lt_of_lt_of_le hlt (min_le_right _ _))
      rwa [dist_eq_norm] at this)
  have hb : ‖gevreyUnscale t (y t₀) - gevreyUnscale t₀ (y t₀)‖ < ε / 2 :=
    hbd₁ t ht (by rw [← Real.dist_eq]; exact lt_of_lt_of_le hlt (min_le_left _ _))
  linarith [norm_add_le (gevreyUnscale t (y t - y t₀)) (gevreyUnscale t (y t₀) - gevreyUnscale t₀ (y t₀))]

/-- Gevrey-scaled Duhamel operator `e^{2π√t |k|} ℬ(u₁, u₂)(t, k)` where `u_i(s) = gevreyUnscale s (y_i s)`. -/
noncomputable def gevreyDuhamelHat (y₁ y₂ : ℝ → WienerField) (t : ℝ) (k : Freq) : Vec3C :=
  (Real.exp (2 * Real.pi * Real.sqrt (max 0 t) * freqNorm k) : ℂ) •
    duhamelHat (fun s => gevreyUnscale s (y₁ s)) (fun s => gevreyUnscale s (y₂ s)) t k

lemma gevreyDuhamelHat_summable_and_bound {T : ℝ} (_hT : 0 ≤ T)
    {y₁ y₂ : ℝ → WienerField}
    (hy₁ : ContinuousOn y₁ (Set.Icc 0 T)) (hy₂ : ContinuousOn y₂ (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Summable (fun k : Freq => ‖gevreyDuhamelHat y₁ y₂ t k‖) ∧
    (∑' k : Freq, ‖gevreyDuhamelHat y₁ y₂ t k‖) ≤
      ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * ‖y₁ s‖ * ‖y₂ s‖ := by
  have hu₁ : ContinuousOn (fun s => gevreyUnscale s (y₁ s)) (Set.Icc 0 T) :=
    gevreyUnscale_comp_continuousOn hy₁
  have hu₂ : ContinuousOn (fun s => gevreyUnscale s (y₂ s)) (Set.Icc 0 T) :=
    gevreyUnscale_comp_continuousOn hy₂
  have hIcc_sub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hcont_norm : ContinuousOn (fun s => ‖y₁ s‖ * ‖y₂ s‖) (Set.Icc 0 t) :=
    ContinuousOn.mul (hy₁.mono hIcc_sub).norm (hy₂.mono hIcc_sub).norm
  have hint_rhs : IntervalIntegrable
      (fun s => (t - s) ^ (-(1 / 2 : ℝ)) * (‖y₁ s‖ * ‖y₂ s‖)) volume 0 t := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_norm
    refine IntervalIntegrable.mono_fun' ((intervalIntegrable_rpow_neg_half ht.1).mul_const M) ?_ ?_
    · have hm1 : AEStronglyMeasurable (fun s => (t - s) ^ (-(1 / 2 : ℝ)))
          (volume.restrict (Set.uIoc 0 t)) := by
        rw [Set.uIoc_of_le ht.1]
        exact (intervalIntegrable_rpow_neg_half ht.1).1.aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun s => ‖y₁ s‖ * ‖y₂ s‖)
          (volume.restrict (Set.uIoc 0 t)) := by
        rw [Set.uIoc_of_le ht.1]
        exact (hcont_norm.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      exact hm1.mul hm2
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      rw [Set.uIoc_of_le ht.1] at hs
      have hts : 0 ≤ (t - s) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith [hs.2]) _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hts]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hM s ⟨hs.1.le, hs.2⟩) hts
  have hfin_bound : ∀ S : Finset Freq,
      ∑ k ∈ S, ‖gevreyDuhamelHat y₁ y₂ t k‖ ≤
        ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * ‖y₁ s‖ * ‖y₂ s‖ := by
    intro S
    have hcont_k := duhamelIntegrand_continuousOn hu₁ hu₂ ht
    have hmt : max 0 t = t := max_eq_right ht.1
    have hnorm_k : ∀ k : Freq, ‖gevreyDuhamelHat y₁ y₂ t k‖ ≤
        ∫ s in (0 : ℝ)..t, Real.exp (2 * Real.pi * Real.sqrt t * freqNorm k) *
          ‖(Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) •
            lerayProj k (divTensorHat (gevreyUnscale s (y₁ s)) (gevreyUnscale s (y₂ s)) k)‖ := by
      intro k
      unfold gevreyDuhamelHat duhamelHat
      rw [hmt, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        norm_neg, intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm ht.1) (Real.exp_pos _).le
    have hpt_ae : ∀ s ∈ Set.Ioo (0 : ℝ) t,
        ∑ k ∈ S, Real.exp (2 * Real.pi * Real.sqrt t * freqNorm k) *
            ‖(Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) •
              lerayProj k (divTensorHat (gevreyUnscale s (y₁ s)) (gevreyUnscale s (y₂ s)) k)‖ ≤
          (t - s) ^ (-(1 / 2 : ℝ)) * (‖y₁ s‖ * ‖y₂ s‖) := by
      intro s hs
      have hts_pos : 0 < t - s := by linarith [hs.2]
      have hs_nn : 0 ≤ s := hs.1.le
      have hms : max 0 s = s := max_eq_right hs_nn
      have hsqrt_tri : Real.sqrt t ≤ Real.sqrt (t - s) + Real.sqrt s := by
        have hsq : t ≤ (Real.sqrt (t - s) + Real.sqrt s) ^ 2 := by
          rw [add_sq, Real.sq_sqrt hts_pos.le, Real.sq_sqrt hs_nn]
          linarith [mul_nonneg (Real.sqrt_nonneg (t - s)) (Real.sqrt_nonneg s)]
        exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsq⟩
      have hpt : ∀ k : Freq,
          Real.exp (2 * Real.pi * Real.sqrt t * freqNorm k) *
            ‖(Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) •
              lerayProj k (divTensorHat (gevreyUnscale s (y₁ s)) (gevreyUnscale s (y₂ s)) k)‖ ≤
          (t - s) ^ (-(1 / 2 : ℝ)) *
            (∑' p : Freq, ‖(y₁ s).hat p‖ * ‖(y₂ s).hat (k - p)‖) := by
        intro k
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hL := lerayProj_norm_le k (divTensorHat (gevreyUnscale s (y₁ s)) (gevreyUnscale s (y₂ s)) k)
        have hD := norm_divTensorHat_le (gevreyUnscale s (y₁ s)) (gevreyUnscale s (y₂ s)) k
        have hker := rho_gevrey_kernel_le (a := t - s) (ρ := 2 * Real.pi * freqNorm k) hts_pos
          (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (freqNorm_nonneg k))
        have hconv_w : Real.exp (2 * Real.pi * Real.sqrt s * freqNorm k) *
            (∑' p : Freq, ‖(gevreyUnscale s (y₁ s)).hat p‖ * ‖(gevreyUnscale s (y₂ s)).hat (k - p)‖) ≤
            ∑' p : Freq, ‖(y₁ s).hat p‖ * ‖(y₂ s).hat (k - p)‖ := by
          rw [← tsum_mul_left]
          refine Summable.tsum_le_tsum (fun p => ?_)
            ((summable_conv_norm (gevreyUnscale s (y₁ s)) (gevreyUnscale s (y₂ s)) k).mul_left _)
            (summable_conv_norm (y₁ s) (y₂ s) k)
          change Real.exp (2 * Real.pi * Real.sqrt s * freqNorm k) *
            (‖((Real.exp (-(2 * Real.pi * Real.sqrt (max 0 s) * freqNorm p)) : ℝ) : ℂ) • (y₁ s).hat p‖ *
              ‖((Real.exp (-(2 * Real.pi * Real.sqrt (max 0 s) * freqNorm (k - p))) : ℝ) : ℂ) • (y₂ s).hat (k - p)‖) ≤
            ‖(y₁ s).hat p‖ * ‖(y₂ s).hat (k - p)‖
          rw [hms, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
          have hk_tri : freqNorm k ≤ freqNorm p + freqNorm (k - p) := by
            have hk_eq : k = p + (k - p) := by abel
            conv_lhs => rw [hk_eq]
            exact freqNorm_add_le p (k - p)
          have hexp_le : Real.exp (2 * Real.pi * Real.sqrt s * freqNorm k) *
              (Real.exp (-(2 * Real.pi * Real.sqrt s * freqNorm p)) *
               Real.exp (-(2 * Real.pi * Real.sqrt s * freqNorm (k - p)))) ≤ 1 := by
            rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
            have hcoef : 0 ≤ 2 * Real.pi * Real.sqrt s :=
              mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (Real.sqrt_nonneg s)
            nlinarith
          calc Real.exp (2 * Real.pi * Real.sqrt s * freqNorm k) *
                (Real.exp (-(2 * Real.pi * Real.sqrt s * freqNorm p)) * ‖(y₁ s).hat p‖ *
                 (Real.exp (-(2 * Real.pi * Real.sqrt s * freqNorm (k - p))) * ‖(y₂ s).hat (k - p)‖))
              = (Real.exp (2 * Real.pi * Real.sqrt s * freqNorm k) *
                  (Real.exp (-(2 * Real.pi * Real.sqrt s * freqNorm p)) *
                   Real.exp (-(2 * Real.pi * Real.sqrt s * freqNorm (k - p))))) *
                (‖(y₁ s).hat p‖ * ‖(y₂ s).hat (k - p)‖) := by ring
            _ ≤ 1 * (‖(y₁ s).hat p‖ * ‖(y₂ s).hat (k - p)‖) :=
                mul_le_mul_of_nonneg_right hexp_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            _ = ‖(y₁ s).hat p‖ * ‖(y₂ s).hat (k - p)‖ := one_mul _
        have hexp_split : Real.exp (2 * Real.pi * Real.sqrt t * freqNorm k) ≤
            Real.exp (2 * Real.pi * Real.sqrt (t - s) * freqNorm k) *
              Real.exp (2 * Real.pi * Real.sqrt s * freqNorm k) := by
          rw [← Real.exp_add, Real.exp_le_exp]
          have hcoef : 0 ≤ 2 * Real.pi * freqNorm k :=
            mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (freqNorm_nonneg k)
          nlinarith
        have hker' : 2 * Real.pi * freqNorm k *
            (Real.exp (2 * Real.pi * Real.sqrt (t - s) * freqNorm k) *
             Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s))) ≤ (t - s) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.exp_add]
          have heq : 2 * Real.pi * Real.sqrt (t - s) * freqNorm k + -(2 * Real.pi * freqNorm k) ^ 2 * (t - s) =
              Real.sqrt (t - s) * (2 * Real.pi * freqNorm k) - (t - s) * (2 * Real.pi * freqNorm k) ^ 2 := by ring
          rw [heq]; exact hker
        calc Real.exp (2 * Real.pi * Real.sqrt t * freqNorm k) *
              (Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) *
                ‖lerayProj k (divTensorHat (gevreyUnscale s (y₁ s)) (gevreyUnscale s (y₂ s)) k)‖)
            ≤ (Real.exp (2 * Real.pi * Real.sqrt (t - s) * freqNorm k) *
                Real.exp (2 * Real.pi * Real.sqrt s * freqNorm k)) *
              (Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) *
                (2 * Real.pi * freqNorm k *
                  ∑' p : Freq, ‖(gevreyUnscale s (y₁ s)).hat p‖ * ‖(gevreyUnscale s (y₂ s)).hat (k - p)‖)) :=
              mul_le_mul hexp_split
                (mul_le_mul_of_nonneg_left (hL.trans hD) (Real.exp_pos _).le)
                (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
                (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          _ = (2 * Real.pi * freqNorm k *
                (Real.exp (2 * Real.pi * Real.sqrt (t - s) * freqNorm k) *
                 Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)))) *
              (Real.exp (2 * Real.pi * Real.sqrt s * freqNorm k) *
                ∑' p : Freq, ‖(gevreyUnscale s (y₁ s)).hat p‖ * ‖(gevreyUnscale s (y₂ s)).hat (k - p)‖) := by ring
          _ ≤ (t - s) ^ (-(1 / 2 : ℝ)) *
              (∑' p : Freq, ‖(y₁ s).hat p‖ * ‖(y₂ s).hat (k - p)‖) :=
              mul_le_mul hker' hconv_w
                (mul_nonneg (Real.exp_pos _).le (tsum_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))))
                (Real.rpow_nonneg hts_pos.le _)
      have hY := summable_and_tsum_conv_norm (y₁ s) (y₂ s)
      calc ∑ k ∈ S, Real.exp (2 * Real.pi * Real.sqrt t * freqNorm k) *
              ‖(Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) •
                lerayProj k (divTensorHat (gevreyUnscale s (y₁ s)) (gevreyUnscale s (y₂ s)) k)‖
          ≤ ∑ k ∈ S, (t - s) ^ (-(1 / 2 : ℝ)) *
              (∑' p : Freq, ‖(y₁ s).hat p‖ * ‖(y₂ s).hat (k - p)‖) :=
            Finset.sum_le_sum (fun k _ => hpt k)
        _ = (t - s) ^ (-(1 / 2 : ℝ)) * ∑ k ∈ S, (∑' p : Freq, ‖(y₁ s).hat p‖ * ‖(y₂ s).hat (k - p)‖) := by
            rw [← Finset.mul_sum]
        _ ≤ (t - s) ^ (-(1 / 2 : ℝ)) * (∑' k : Freq, ∑' p : Freq, ‖(y₁ s).hat p‖ * ‖(y₂ s).hat (k - p)‖) :=
            mul_le_mul_of_nonneg_left
              (Summable.sum_le_tsum S (fun _ _ =>
                tsum_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))) hY.1)
              (Real.rpow_nonneg hts_pos.le _)
        _ = (t - s) ^ (-(1 / 2 : ℝ)) * (‖y₁ s‖ * ‖y₂ s‖) := by
            rw [hY.2]; rfl
    calc ∑ k ∈ S, ‖gevreyDuhamelHat y₁ y₂ t k‖
        ≤ ∑ k ∈ S, ∫ s in (0 : ℝ)..t, Real.exp (2 * Real.pi * Real.sqrt t * freqNorm k) *
            ‖(Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) •
              lerayProj k (divTensorHat (gevreyUnscale s (y₁ s)) (gevreyUnscale s (y₂ s)) k)‖ :=
          Finset.sum_le_sum (fun k _ => hnorm_k k)
      _ = ∫ s in (0 : ℝ)..t, ∑ k ∈ S, Real.exp (2 * Real.pi * Real.sqrt t * freqNorm k) *
            ‖(Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) •
              lerayProj k (divTensorHat (gevreyUnscale s (y₁ s)) (gevreyUnscale s (y₂ s)) k)‖ := by
          rw [intervalIntegral.integral_finsetSum]
          intro k _
          exact (continuousOn_const.mul (hcont_k k).norm).intervalIntegrable_of_Icc ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * (‖y₁ s‖ * ‖y₂ s‖) := by
          refine intervalIntegral.integral_mono_ae_restrict ht.1
            ((continuousOn_finsetSum S (fun k _ => continuousOn_const.mul (hcont_k k).norm)).intervalIntegrable_of_Icc ht.1)
            hint_rhs ?_
          have hne_pt : ∀ a : ℝ, ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) t)), s ≠ a := by
            intro a; rw [ae_iff]
            have hset : {s : ℝ | ¬ s ≠ a} = {a} := by ext s; simp
            rw [hset]
            exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) bot_le
          filter_upwards [ae_restrict_mem measurableSet_Icc, hne_pt 0, hne_pt t] with s hs hs0 hst
          exact hpt_ae s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hst⟩
      _ = ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * ‖y₁ s‖ * ‖y₂ s‖ := by
          apply intervalIntegral.integral_congr; intro s _; ring
  have hsumm : Summable (fun k : Freq => ‖gevreyDuhamelHat y₁ y₂ t k‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) hfin_bound
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hfin_bound⟩

/-- Construct `gevreyDuhamelField y₁ y₂ t : WienerField`. -/
noncomputable def gevreyDuhamelField {T : ℝ} (hT : 0 ≤ T)
    {y₁ y₂ : ℝ → WienerField}
    (hy₁ : ContinuousOn y₁ (Set.Icc 0 T)) (hy₂ : ContinuousOn y₂ (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : WienerField where
  hat := gevreyDuhamelHat y₁ y₂ t
  summable_norm := (gevreyDuhamelHat_summable_and_bound hT hy₁ hy₂ ht).1
  real_symm := fun k => by
    unfold gevreyDuhamelHat
    have hdu : duhamelHat (fun s => gevreyUnscale s (y₁ s)) (fun s => gevreyUnscale s (y₂ s)) t (-k) =
        conjVec (duhamelHat (fun s => gevreyUnscale s (y₁ s)) (fun s => gevreyUnscale s (y₂ s)) t k) :=
      (duhamelField hT (gevreyUnscale_comp_continuousOn hy₁)
        (gevreyUnscale_comp_continuousOn hy₂) ht).real_symm k
    change (Real.exp (2 * Real.pi * Real.sqrt (max 0 t) * freqNorm (-k)) : ℂ) • _ =
      conjVec ((Real.exp (2 * Real.pi * Real.sqrt (max 0 t) * freqNorm k) : ℂ) • _)
    rw [freqNorm_neg, hdu, conjVec_smul_real]
  mean_zero := by
    unfold gevreyDuhamelHat
    have hdu : duhamelHat (fun s => gevreyUnscale s (y₁ s)) (fun s => gevreyUnscale s (y₂ s)) t 0 = 0 :=
      (duhamelField hT (gevreyUnscale_comp_continuousOn hy₁)
        (gevreyUnscale_comp_continuousOn hy₂) ht).mean_zero
    change _ • duhamelHat _ _ t 0 = 0
    rw [hdu, smul_zero]
  div_free := fun k => by
    unfold gevreyDuhamelHat
    have hdu : kDot k (duhamelHat (fun s => gevreyUnscale s (y₁ s)) (fun s => gevreyUnscale s (y₂ s)) t k) = 0 :=
      (duhamelField hT (gevreyUnscale_comp_continuousOn hy₁)
        (gevreyUnscale_comp_continuousOn hy₂) ht).div_free k
    rw [kDot_smul_right, hdu, mul_zero]

lemma gevreyDuhamelField_norm_le_sup {T : ℝ} (hT : 0 ≤ T)
    {y₁ y₂ : ℝ → WienerField}
    (hy₁ : ContinuousOn y₁ (Set.Icc 0 T)) (hy₂ : ContinuousOn y₂ (Set.Icc 0 T))
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (_hM₂ : 0 ≤ M₂)
    (h1_bd : ∀ s ∈ Set.Icc 0 T, ‖y₁ s‖ ≤ M₁) (h2_bd : ∀ s ∈ Set.Icc 0 T, ‖y₂ s‖ ≤ M₂)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖gevreyDuhamelField hT hy₁ hy₂ ht‖ ≤ 2 * Real.sqrt t * M₁ * M₂ := by
  have h1 := (gevreyDuhamelHat_summable_and_bound hT hy₁ hy₂ ht).2
  have hIcc_sub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hcont_norm : ContinuousOn (fun s => ‖y₁ s‖ * ‖y₂ s‖) (Set.Icc 0 t) :=
    ContinuousOn.mul (hy₁.mono hIcc_sub).norm (hy₂.mono hIcc_sub).norm
  have hint_const : IntervalIntegrable (fun s => (t - s) ^ (-(1 / 2 : ℝ)) * M₁ * M₂) volume 0 t :=
    ((intervalIntegrable_rpow_neg_half ht.1).mul_const M₁).mul_const M₂
  have hint_lhs : IntervalIntegrable (fun s => (t - s) ^ (-(1 / 2 : ℝ)) * ‖y₁ s‖ * ‖y₂ s‖) volume 0 t := by
    have : (fun s => (t - s) ^ (-(1 / 2 : ℝ)) * ‖y₁ s‖ * ‖y₂ s‖) =
        fun s => (t - s) ^ (-(1 / 2 : ℝ)) * (‖y₁ s‖ * ‖y₂ s‖) := by funext s; ring
    rw [this]
    refine IntervalIntegrable.mono_fun' ((intervalIntegrable_rpow_neg_half ht.1).mul_const (M₁ * M₂)) ?_ ?_
    · have hm1 : AEStronglyMeasurable (fun s => (t - s) ^ (-(1 / 2 : ℝ)))
          (volume.restrict (Set.uIoc 0 t)) := by
        rw [Set.uIoc_of_le ht.1]
        exact (intervalIntegrable_rpow_neg_half ht.1).1.aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun s => ‖y₁ s‖ * ‖y₂ s‖)
          (volume.restrict (Set.uIoc 0 t)) := by
        rw [Set.uIoc_of_le ht.1]
        exact (hcont_norm.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      exact hm1.mul hm2
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      rw [Set.uIoc_of_le ht.1] at hs
      have hts : 0 ≤ (t - s) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith [hs.2]) _
      have hfg_nn : 0 ≤ ‖y₁ s‖ * ‖y₂ s‖ := mul_nonneg (norm_nonneg (y₁ s)) (norm_nonneg (y₂ s))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hts, abs_of_nonneg hfg_nn]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (h1_bd s (hIcc_sub ⟨hs.1.le, hs.2⟩)) (h2_bd s (hIcc_sub ⟨hs.1.le, hs.2⟩))
          (norm_nonneg (y₂ s)) hM₁) hts
  have hmono : (∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * ‖y₁ s‖ * ‖y₂ s‖) ≤
      ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * M₁ * M₂ := by
    refine intervalIntegral.integral_mono_ae_restrict ht.1 hint_lhs hint_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hts : 0 ≤ (t - s) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith [hs.2]) _
    have hsT : s ∈ Set.Icc 0 T := hIcc_sub hs
    have hm := mul_le_mul (h1_bd s hsT) (h2_bd s hsT) (norm_nonneg (y₂ s)) hM₁
    calc (t - s) ^ (-(1 / 2 : ℝ)) * ‖y₁ s‖ * ‖y₂ s‖
        = (t - s) ^ (-(1 / 2 : ℝ)) * (‖y₁ s‖ * ‖y₂ s‖) := by ring
      _ ≤ (t - s) ^ (-(1 / 2 : ℝ)) * (M₁ * M₂) := mul_le_mul_of_nonneg_left hm hts
      _ = (t - s) ^ (-(1 / 2 : ℝ)) * M₁ * M₂ := by ring
  have heval : (∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * M₁ * M₂) =
      2 * Real.sqrt t * M₁ * M₂ := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral_rpow_neg_half ht.1]
  exact h1.trans (hmono.trans heval.le)

/-- Continuity of the Gevrey transition operator `t ↦ e^{2π(√t - √a)|k| - 4π²|k|²(t - a)} v` on `[a, ∞)`. -/
private lemma gevreyShiftOp_continuousOn {a : ℝ} (ha : 0 ≤ a) (v : WienerField) :
    ContinuousOn (fun t : ℝ =>
      scaleField
        (fun k => Real.exp (2 * Real.pi * (Real.sqrt (max a t) - Real.sqrt a) * freqNorm k -
          (2 * Real.pi * freqNorm k) ^ 2 * (max a t - a)))
        (fun k => by simp [freqNorm_neg])
        ⟨Real.exp (1 / 4), fun k => by
          rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
          have hda : 0 ≤ max a t - a := sub_nonneg.mpr (le_max_left a t)
          have hsq : Real.sqrt (max a t) - Real.sqrt a ≤ Real.sqrt (max a t - a) := by
            have h1 : max a t ≤ (Real.sqrt (max a t - a) + Real.sqrt a) ^ 2 := by
              rw [add_sq, Real.sq_sqrt hda, Real.sq_sqrt ha]
              linarith [mul_nonneg (Real.sqrt_nonneg (max a t - a)) (Real.sqrt_nonneg a)]
            have h2 := Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), h1⟩
            linarith
          set x := 2 * Real.pi * Real.sqrt (max a t - a) * freqNorm k
          have hx2 : x ^ 2 = (2 * Real.pi * freqNorm k) ^ 2 * (max a t - a) := by
            dsimp [x]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hda]; ring
          have hcoef : 0 ≤ 2 * Real.pi * freqNorm k :=
            mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (freqNorm_nonneg k)
          nlinarith [sq_nonneg (x - 1 / 2)]⟩ v) (Set.Ici a) := by
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have htail : ∃ S : Finset Freq, ∑' k : ((S : Set Freq)ᶜ : Set Freq), ‖v.hat k.1‖ <
      ε / (8 * Real.exp (1 / 4)) := by
    obtain ⟨S, hS'⟩ := Metric.tendsto_atTop.mp v.summable_norm.hasSum
      (ε / (8 * Real.exp (1 / 4))) (by positivity)
    refine ⟨S, ?_⟩
    have hsplit : (∑ x ∈ S, ‖v.hat x‖) + ∑' x : ((S : Set Freq)ᶜ : Set Freq), ‖v.hat x.1‖ =
        ∑' x : Freq, ‖v.hat x‖ := v.summable_norm.sum_add_tsum_compl (s := S)
    have h1 := hS' S (Finset.Subset.refl S)
    rw [Real.dist_eq, abs_lt] at h1; linarith
  obtain ⟨S, hS⟩ := htail
  let g : Freq → ℝ → ℝ := fun k t =>
    Real.exp (2 * Real.pi * (Real.sqrt (max a t) - Real.sqrt a) * freqNorm k -
      (2 * Real.pi * freqNorm k) ^ 2 * (max a t - a))
  have hg_le : ∀ k t, g k t ≤ Real.exp (1 / 4) := by
    intro k t; dsimp [g]; rw [Real.exp_le_exp]
    have hda : 0 ≤ max a t - a := sub_nonneg.mpr (le_max_left a t)
    have hsq : Real.sqrt (max a t) - Real.sqrt a ≤ Real.sqrt (max a t - a) := by
      have h1 : max a t ≤ (Real.sqrt (max a t - a) + Real.sqrt a) ^ 2 := by
        rw [add_sq, Real.sq_sqrt hda, Real.sq_sqrt ha]
        linarith [mul_nonneg (Real.sqrt_nonneg (max a t - a)) (Real.sqrt_nonneg a)]
      have h2 := Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), h1⟩
      linarith
    set x := 2 * Real.pi * Real.sqrt (max a t - a) * freqNorm k
    have hx2 : x ^ 2 = (2 * Real.pi * freqNorm k) ^ 2 * (max a t - a) := by
      dsimp [x]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hda]; ring
    have hcoef : 0 ≤ 2 * Real.pi * freqNorm k :=
      mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (freqNorm_nonneg k)
    nlinarith [sq_nonneg (x - 1 / 2)]
  have hfin : ∀ k ∈ S, ∃ δ_k > 0, ∀ t : ℝ, |t - t₀| < δ_k →
      |g k t - g k t₀| * ‖v.hat k‖ < ε / (2 * (S.card + 1 : ℝ)) := by
    intro k _
    have hg_cont : Continuous (g k) := by
      dsimp [g]
      exact Real.continuous_exp.comp
        (((continuous_const.mul ((Real.continuous_sqrt.comp (continuous_const.max continuous_id)).sub continuous_const)).mul
          continuous_const).sub (continuous_const.mul ((continuous_const.max continuous_id).sub continuous_const)))
    have hcont : ContinuousAt (fun t => |g k t - g k t₀| * ‖v.hat k‖) t₀ :=
      ((hg_cont.continuousAt.sub continuousAt_const).abs).mul continuousAt_const
    obtain ⟨δ_k, hδk, hbd⟩ := Metric.continuousAt_iff.mp hcont (ε / (2 * (S.card + 1 : ℝ))) (by positivity)
    refine ⟨δ_k, hδk, fun t hlt => ?_⟩
    have := hbd (by simpa [Real.dist_eq] using hlt)
    simpa [Real.dist_eq, abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))] using this
  choose δf hδf_pos hδf_bd using hfin
  let δ : ℝ := if hne : S.Nonempty then S.inf' hne (fun k => if hk : k ∈ S then δf k hk else 1) else 1
  have hδ_pos : 0 < δ := by
    dsimp [δ]; split_ifs with hne
    · rw [Finset.lt_inf'_iff]; intro k hk; simp [hk, hδf_pos k hk]
    · norm_num
  let sf : ℝ → WienerField := fun t =>
    scaleField (fun k => g k t) (fun k => by dsimp [g]; simp [freqNorm_neg])
      ⟨Real.exp (1 / 4), fun k => by rw [abs_of_pos (Real.exp_pos _)]; exact hg_le k t⟩ v
  refine ⟨δ, hδ_pos, fun t _ hlt => ?_⟩
  rw [dist_eq_norm]
  change wienerNorm (sf t - sf t₀) < ε
  unfold wienerNorm
  rw [← (sf t - sf t₀).summable_norm.sum_add_tsum_compl (s := S)]
  have hterm : ∀ k : Freq,
      ‖(sf t - sf t₀).hat k‖ = |g k t - g k t₀| * ‖v.hat k‖ := by
    intro k
    change ‖((g k t : ℝ) : ℂ) • v.hat k - ((g k t₀ : ℝ) : ℂ) • v.hat k‖ = _
    rw [← sub_smul, ← Complex.ofReal_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hsum_S : ∑ k ∈ S, ‖(sf t - sf t₀).hat k‖ < ε / 2 := by
    by_cases hne : S.Nonempty
    · calc ∑ k ∈ S, ‖(sf t - sf t₀).hat k‖
          < ∑ _k ∈ S, (ε / (2 * (S.card + 1 : ℝ))) := by
            refine Finset.sum_lt_sum_of_nonempty hne (fun k hk => ?_)
            rw [hterm]
            apply hδf_bd k hk t
            have hle : δ ≤ δf k hk := by
              have hδ_eq : δ = S.inf' hne (fun j => if hj : j ∈ S then δf j hj else 1) := by
                dsimp [δ]; split_ifs; rfl
              rw [hδ_eq]
              have h1 := Finset.inf'_le (f := fun j => if hj : j ∈ S then δf j hj else 1) hk
              have h2 : (if hj : k ∈ S then δf k hj else 1) = δf k hk := by split_ifs; rfl
              exact h2 ▸ h1
            rw [Real.dist_eq] at hlt; linarith
        _ = (S.card : ℝ) * (ε / (2 * (S.card + 1 : ℝ))) := by simp
        _ < ε / 2 := by
            have hcard : (S.card : ℝ) < (S.card : ℝ) + 1 := by linarith
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp; linarith
  have htail_le : ∑' k : ((S : Set Freq)ᶜ : Set Freq),
      ‖(sf t - sf t₀).hat k.1‖ ≤
      2 * Real.exp (1 / 4) * ∑' k : ((S : Set Freq)ᶜ : Set Freq), ‖v.hat k.1‖ := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k => ?_)
      ((sf t - sf t₀).summable_norm.subtype _)
      ((v.summable_norm.subtype _).mul_left _)
    rw [hterm]
    have habs : |g k.1 t - g k.1 t₀| ≤ 2 * Real.exp (1 / 4) := by
      have hp1 : 0 ≤ g k.1 t := (Real.exp_pos _).le
      have hp2 : 0 ≤ g k.1 t₀ := (Real.exp_pos _).le
      rw [abs_le]; constructor <;> linarith [hg_le k.1 t, hg_le k.1 t₀]
    exact mul_le_mul_of_nonneg_right habs (norm_nonneg _)
  have htail_lt : 2 * Real.exp (1 / 4) * ∑' k : ((S : Set Freq)ᶜ : Set Freq), ‖v.hat k.1‖ < ε / 4 := by
    have hexp_pos : 0 < Real.exp (1 / 4) := Real.exp_pos _
    calc 2 * Real.exp (1 / 4) * ∑' k : ((S : Set Freq)ᶜ : Set Freq), ‖v.hat k.1‖
        < 2 * Real.exp (1 / 4) * (ε / (8 * Real.exp (1 / 4))) := mul_lt_mul_of_pos_left hS (by positivity)
      _ = ε / 4 := by field_simp [hexp_pos.ne']; ring
  linarith

/-- Continuity of `t ↦ gevreyDuhamelField y₁ y₂ t` on `[0, T]`. -/
lemma gevreyDuhamelField_continuousOn {T : ℝ} (hT : 0 ≤ T)
    {y₁ y₂ : ℝ → WienerField}
    (hy₁ : ContinuousOn y₁ (Set.Icc 0 T)) (hy₂ : ContinuousOn y₂ (Set.Icc 0 T)) :
    ContinuousOn (fun t : ℝ =>
      if ht : t ∈ Set.Icc 0 T then gevreyDuhamelField hT hy₁ hy₂ ht else 0) (Set.Icc 0 T) := by
  obtain ⟨M₁, hM₁_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn hy₁
  obtain ⟨M₂, hM₂_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn hy₂
  let M : ℝ := max (max M₁ 0) (max M₂ 0) + 1
  have hM_pos : 0 < M := by positivity
  have h1_bd : ∀ s ∈ Set.Icc 0 T, ‖y₁ s‖ ≤ M := fun s hs => by
    have h1 := hM₁_bd s hs
    have h2 : M₁ ≤ max M₁ 0 := le_max_left M₁ 0
    have h3 : max M₁ 0 ≤ max (max M₁ 0) (max M₂ 0) := le_max_left _ _
    change ‖y₁ s‖ ≤ max (max M₁ 0) (max M₂ 0) + 1; linarith
  have h2_bd : ∀ s ∈ Set.Icc 0 T, ‖y₂ s‖ ≤ M := fun s hs => by
    have h1 := hM₂_bd s hs
    have h2 : M₂ ≤ max M₂ 0 := le_max_left M₂ 0
    have h3 : max M₂ 0 ≤ max (max M₁ 0) (max M₂ 0) := le_max_right _ _
    change ‖y₂ s‖ ≤ max (max M₁ 0) (max M₂ 0) + 1; linarith
  have hu₁ := gevreyUnscale_comp_continuousOn hy₁
  have hu₂ := gevreyUnscale_comp_continuousOn hy₂
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let η : ℝ := min ((ε / (16 * M * M)) ^ 2) (1 : ℝ)
  have hη_pos : 0 < η := lt_min (by positivity) zero_lt_one
  let a : ℝ := max 0 (t₀ - η / 2)
  have ha_nn : 0 ≤ a := le_max_left _ _
  have ha_mem : a ∈ Set.Icc 0 T := ⟨ha_nn, max_le hT (by linarith [ht₀.2])⟩
  have ha_le : a ≤ t₀ := max_le ht₀.1 (by linarith)
  have ht0_sub_a : t₀ - a ≤ η / 2 := by dsimp [a]; linarith [le_max_right (0 : ℝ) (t₀ - η / 2)]
  let shiftOp : ℝ → WienerField := fun t =>
    scaleField
      (fun k => Real.exp (2 * Real.pi * (Real.sqrt (max a t) - Real.sqrt a) * freqNorm k -
        (2 * Real.pi * freqNorm k) ^ 2 * (max a t - a)))
      (fun k => by simp [freqNorm_neg])
      ⟨Real.exp (1 / 4), fun k => by
        rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
        have hda : 0 ≤ max a t - a := sub_nonneg.mpr (le_max_left a t)
        have hsq : Real.sqrt (max a t) - Real.sqrt a ≤ Real.sqrt (max a t - a) := by
          have h1 : max a t ≤ (Real.sqrt (max a t - a) + Real.sqrt a) ^ 2 := by
            rw [add_sq, Real.sq_sqrt hda, Real.sq_sqrt ha_nn]
            linarith [mul_nonneg (Real.sqrt_nonneg (max a t - a)) (Real.sqrt_nonneg a)]
          have h2 := Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), h1⟩
          linarith
        set x := 2 * Real.pi * Real.sqrt (max a t - a) * freqNorm k
        have hx2 : x ^ 2 = (2 * Real.pi * freqNorm k) ^ 2 * (max a t - a) := by
          dsimp [x]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hda]; ring
        have hcoef : 0 ≤ 2 * Real.pi * freqNorm k :=
          mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (freqNorm_nonneg k)
        nlinarith [sq_nonneg (x - 1 / 2)]⟩ (gevreyDuhamelField hT hy₁ hy₂ ha_mem)
  have hshift_cont : ContinuousOn shiftOp (Set.Ici a) :=
    gevreyShiftOp_continuousOn ha_nn (gevreyDuhamelField hT hy₁ hy₂ ha_mem)
  obtain ⟨δ_s, hδ_s, hshift_bd⟩ := Metric.continuousWithinAt_iff.mp (hshift_cont t₀ ha_le) (ε / 4) (by linarith)
  -- Bound for the short integral tail `gevreyDuhamelField(t) - shiftOp(t)` whenever `a ≤ t ≤ T`:
  have htail_bd : ∀ {t : ℝ} (ht : t ∈ Set.Icc 0 T), a ≤ t →
      ‖gevreyDuhamelField hT hy₁ hy₂ ht - shiftOp t‖ ≤ 2 * Real.sqrt (t - a) * M * M := by
    intro t ht hat
    have hta_nn : 0 ≤ t - a := sub_nonneg.mpr hat
    have hmt : max 0 t = t := max_eq_right ht.1
    have hma : max 0 a = a := max_eq_right ha_nn
    have hmat : max a t = t := max_eq_right hat
    have hhat_eq : ∀ k : Freq, (gevreyDuhamelField hT hy₁ hy₂ ht - shiftOp t).hat k =
        (Real.exp (2 * Real.pi * Real.sqrt t * freqNorm k) : ℂ) •
          duhamelHat (fun s => gevreyUnscale (s + a) (y₁ (s + a)))
            (fun s => gevreyUnscale (s + a) (y₂ (s + a))) (t - a) k := by
      intro k
      change (Real.exp (2 * Real.pi * Real.sqrt (max 0 t) * freqNorm k) : ℂ) •
          duhamelHat (fun s => gevreyUnscale s (y₁ s)) (fun s => gevreyUnscale s (y₂ s)) t k -
        (Real.exp (2 * Real.pi * (Real.sqrt (max a t) - Real.sqrt a) * freqNorm k -
            (2 * Real.pi * freqNorm k) ^ 2 * (max a t - a)) : ℂ) •
          ((Real.exp (2 * Real.pi * Real.sqrt (max 0 a) * freqNorm k) : ℂ) •
            duhamelHat (fun s => gevreyUnscale s (y₁ s)) (fun s => gevreyUnscale s (y₂ s)) a k) = _
      rw [hmt, hma, hmat, duhamelHat_split hu₁ hu₂ ha_mem ht hat k, smul_add, smul_smul, smul_smul,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
      have hexp_eq : 2 * Real.pi * Real.sqrt t * freqNorm k + -(2 * Real.pi * freqNorm k) ^ 2 * (t - a) =
          2 * Real.pi * (Real.sqrt t - Real.sqrt a) * freqNorm k - (2 * Real.pi * freqNorm k) ^ 2 * (t - a) +
          2 * Real.pi * Real.sqrt a * freqNorm k := by ring
      rw [hexp_eq]
      abel
    change wienerNorm (gevreyDuhamelField hT hy₁ hy₂ ht - shiftOp t) ≤ 2 * Real.sqrt (t - a) * M * M
    unfold wienerNorm
    refine (gevreyDuhamelField hT hy₁ hy₂ ht - shiftOp t).summable_norm.tsum_le_of_sum_le (fun S => ?_)
    have hshift_u₁ : ContinuousOn (fun s => gevreyUnscale (s + a) (y₁ (s + a))) (Set.Icc 0 (t - a)) :=
      hu₁.comp (continuous_id.add continuous_const).continuousOn
        (fun s hs => ⟨by linarith [hs.1, ha_nn], by linarith [hs.2, ht.2]⟩)
    have hshift_u₂ : ContinuousOn (fun s => gevreyUnscale (s + a) (y₂ (s + a))) (Set.Icc 0 (t - a)) :=
      hu₂.comp (continuous_id.add continuous_const).continuousOn
        (fun s hs => ⟨by linarith [hs.1, ha_nn], by linarith [hs.2, ht.2]⟩)
    have hcont_k := duhamelIntegrand_continuousOn hshift_u₁ hshift_u₂ ⟨hta_nn, le_refl _⟩
    have hnorm_k : ∀ k : Freq, ‖(gevreyDuhamelField hT hy₁ hy₂ ht - shiftOp t).hat k‖ ≤
        ∫ s in (0 : ℝ)..(t - a), Real.exp (2 * Real.pi * Real.sqrt t * freqNorm k) *
          ‖(Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * ((t - a) - s)) : ℂ) •
            lerayProj k (divTensorHat (gevreyUnscale (s + a) (y₁ (s + a)))
              (gevreyUnscale (s + a) (y₂ (s + a))) k)‖ := by
      intro k
      rw [hhat_eq k]
      unfold duhamelHat
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        norm_neg, intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hta_nn) (Real.exp_pos _).le
    have hpt_ae : ∀ s ∈ Set.Ioo (0 : ℝ) (t - a),
        ∑ k ∈ S, Real.exp (2 * Real.pi * Real.sqrt t * freqNorm k) *
            ‖(Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * ((t - a) - s)) : ℂ) •
              lerayProj k (divTensorHat (gevreyUnscale (s + a) (y₁ (s + a)))
                (gevreyUnscale (s + a) (y₂ (s + a))) k)‖ ≤
          ((t - a) - s) ^ (-(1 / 2 : ℝ)) * M * M := by
      intro s hs
      have hts_pos : 0 < (t - a) - s := by linarith [hs.2]
      have hsa_nn : 0 ≤ s + a := by linarith [hs.1, ha_nn]
      have hsa_mem : s + a ∈ Set.Icc 0 T := ⟨hsa_nn, by linarith [hs.2, ht.2]⟩
      have hmsa : max 0 (s + a) = s + a := max_eq_right hsa_nn
      have hsqrt_tri : Real.sqrt t ≤ Real.sqrt ((t - a) - s) + Real.sqrt (s + a) := by
        have hsq : t ≤ (Real.sqrt ((t - a) - s) + Real.sqrt (s + a)) ^ 2 := by
          rw [add_sq, Real.sq_sqrt hts_pos.le, Real.sq_sqrt hsa_nn]
          linarith [mul_nonneg (Real.sqrt_nonneg ((t - a) - s)) (Real.sqrt_nonneg (s + a))]
        exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsq⟩
      have hpt : ∀ k : Freq,
          Real.exp (2 * Real.pi * Real.sqrt t * freqNorm k) *
            ‖(Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * ((t - a) - s)) : ℂ) •
              lerayProj k (divTensorHat (gevreyUnscale (s + a) (y₁ (s + a)))
                (gevreyUnscale (s + a) (y₂ (s + a))) k)‖ ≤
          ((t - a) - s) ^ (-(1 / 2 : ℝ)) *
            (∑' p : Freq, ‖(y₁ (s + a)).hat p‖ * ‖(y₂ (s + a)).hat (k - p)‖) := by
        intro k
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hL := lerayProj_norm_le k (divTensorHat (gevreyUnscale (s + a) (y₁ (s + a)))
          (gevreyUnscale (s + a) (y₂ (s + a))) k)
        have hD := norm_divTensorHat_le (gevreyUnscale (s + a) (y₁ (s + a)))
          (gevreyUnscale (s + a) (y₂ (s + a))) k
        have hker := rho_gevrey_kernel_le (a := (t - a) - s) (ρ := 2 * Real.pi * freqNorm k) hts_pos
          (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (freqNorm_nonneg k))
        have hconv_w : Real.exp (2 * Real.pi * Real.sqrt (s + a) * freqNorm k) *
            (∑' p : Freq, ‖(gevreyUnscale (s + a) (y₁ (s + a))).hat p‖ *
              ‖(gevreyUnscale (s + a) (y₂ (s + a))).hat (k - p)‖) ≤
            ∑' p : Freq, ‖(y₁ (s + a)).hat p‖ * ‖(y₂ (s + a)).hat (k - p)‖ := by
          rw [← tsum_mul_left]
          refine Summable.tsum_le_tsum (fun p => ?_)
            ((summable_conv_norm (gevreyUnscale (s + a) (y₁ (s + a)))
              (gevreyUnscale (s + a) (y₂ (s + a))) k).mul_left _)
            (summable_conv_norm (y₁ (s + a)) (y₂ (s + a)) k)
          change Real.exp (2 * Real.pi * Real.sqrt (s + a) * freqNorm k) *
            (‖((Real.exp (-(2 * Real.pi * Real.sqrt (max 0 (s + a)) * freqNorm p)) : ℝ) : ℂ) • (y₁ (s + a)).hat p‖ *
              ‖((Real.exp (-(2 * Real.pi * Real.sqrt (max 0 (s + a)) * freqNorm (k - p))) : ℝ) : ℂ) •
                (y₂ (s + a)).hat (k - p)‖) ≤
            ‖(y₁ (s + a)).hat p‖ * ‖(y₂ (s + a)).hat (k - p)‖
          rw [hmsa, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
          have hk_tri : freqNorm k ≤ freqNorm p + freqNorm (k - p) := by
            have hk_eq : k = p + (k - p) := by abel
            conv_lhs => rw [hk_eq]
            exact freqNorm_add_le p (k - p)
          have hexp_le : Real.exp (2 * Real.pi * Real.sqrt (s + a) * freqNorm k) *
              (Real.exp (-(2 * Real.pi * Real.sqrt (s + a) * freqNorm p)) *
               Real.exp (-(2 * Real.pi * Real.sqrt (s + a) * freqNorm (k - p)))) ≤ 1 := by
            rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
            have hcoef : 0 ≤ 2 * Real.pi * Real.sqrt (s + a) :=
              mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (Real.sqrt_nonneg _)
            nlinarith
          calc Real.exp (2 * Real.pi * Real.sqrt (s + a) * freqNorm k) *
                (Real.exp (-(2 * Real.pi * Real.sqrt (s + a) * freqNorm p)) * ‖(y₁ (s + a)).hat p‖ *
                 (Real.exp (-(2 * Real.pi * Real.sqrt (s + a) * freqNorm (k - p))) * ‖(y₂ (s + a)).hat (k - p)‖))
              = (Real.exp (2 * Real.pi * Real.sqrt (s + a) * freqNorm k) *
                  (Real.exp (-(2 * Real.pi * Real.sqrt (s + a) * freqNorm p)) *
                   Real.exp (-(2 * Real.pi * Real.sqrt (s + a) * freqNorm (k - p))))) *
                (‖(y₁ (s + a)).hat p‖ * ‖(y₂ (s + a)).hat (k - p)‖) := by ring
            _ ≤ 1 * (‖(y₁ (s + a)).hat p‖ * ‖(y₂ (s + a)).hat (k - p)‖) :=
                mul_le_mul_of_nonneg_right hexp_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            _ = ‖(y₁ (s + a)).hat p‖ * ‖(y₂ (s + a)).hat (k - p)‖ := one_mul _
        have hexp_split : Real.exp (2 * Real.pi * Real.sqrt t * freqNorm k) ≤
            Real.exp (2 * Real.pi * Real.sqrt ((t - a) - s) * freqNorm k) *
              Real.exp (2 * Real.pi * Real.sqrt (s + a) * freqNorm k) := by
          rw [← Real.exp_add, Real.exp_le_exp]
          have hcoef : 0 ≤ 2 * Real.pi * freqNorm k :=
            mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (freqNorm_nonneg k)
          nlinarith
        have hker' : 2 * Real.pi * freqNorm k *
            (Real.exp (2 * Real.pi * Real.sqrt ((t - a) - s) * freqNorm k) *
             Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * ((t - a) - s))) ≤ ((t - a) - s) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.exp_add]
          have heq : 2 * Real.pi * Real.sqrt ((t - a) - s) * freqNorm k +
              -(2 * Real.pi * freqNorm k) ^ 2 * ((t - a) - s) =
              Real.sqrt ((t - a) - s) * (2 * Real.pi * freqNorm k) -
              ((t - a) - s) * (2 * Real.pi * freqNorm k) ^ 2 := by ring
          rw [heq]; exact hker
        calc Real.exp (2 * Real.pi * Real.sqrt t * freqNorm k) *
              (Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * ((t - a) - s)) *
                ‖lerayProj k (divTensorHat (gevreyUnscale (s + a) (y₁ (s + a)))
                  (gevreyUnscale (s + a) (y₂ (s + a))) k)‖)
            ≤ (Real.exp (2 * Real.pi * Real.sqrt ((t - a) - s) * freqNorm k) *
                Real.exp (2 * Real.pi * Real.sqrt (s + a) * freqNorm k)) *
              (Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * ((t - a) - s)) *
                (2 * Real.pi * freqNorm k *
                  ∑' p : Freq, ‖(gevreyUnscale (s + a) (y₁ (s + a))).hat p‖ *
                    ‖(gevreyUnscale (s + a) (y₂ (s + a))).hat (k - p)‖)) :=
              mul_le_mul hexp_split (mul_le_mul_of_nonneg_left (hL.trans hD) (Real.exp_pos _).le)
                (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          _ = (2 * Real.pi * freqNorm k *
                (Real.exp (2 * Real.pi * Real.sqrt ((t - a) - s) * freqNorm k) *
                 Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * ((t - a) - s)))) *
              (Real.exp (2 * Real.pi * Real.sqrt (s + a) * freqNorm k) *
                ∑' p : Freq, ‖(gevreyUnscale (s + a) (y₁ (s + a))).hat p‖ *
                  ‖(gevreyUnscale (s + a) (y₂ (s + a))).hat (k - p)‖) := by ring
          _ ≤ ((t - a) - s) ^ (-(1 / 2 : ℝ)) *
              (∑' p : Freq, ‖(y₁ (s + a)).hat p‖ * ‖(y₂ (s + a)).hat (k - p)‖) :=
              mul_le_mul hker' hconv_w
                (mul_nonneg (Real.exp_pos _).le (tsum_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))))
                (Real.rpow_nonneg hts_pos.le _)
      have hY := summable_and_tsum_conv_norm (y₁ (s + a)) (y₂ (s + a))
      have hM_mul : ‖y₁ (s + a)‖ * ‖y₂ (s + a)‖ ≤ M * M :=
        mul_le_mul (h1_bd (s + a) hsa_mem) (h2_bd (s + a) hsa_mem) (norm_nonneg _) hM_pos.le
      calc ∑ k ∈ S, Real.exp (2 * Real.pi * Real.sqrt t * freqNorm k) *
              ‖(Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * ((t - a) - s)) : ℂ) •
                lerayProj k (divTensorHat (gevreyUnscale (s + a) (y₁ (s + a)))
                  (gevreyUnscale (s + a) (y₂ (s + a))) k)‖
          ≤ ∑ k ∈ S, ((t - a) - s) ^ (-(1 / 2 : ℝ)) *
              (∑' p : Freq, ‖(y₁ (s + a)).hat p‖ * ‖(y₂ (s + a)).hat (k - p)‖) :=
            Finset.sum_le_sum (fun k _ => hpt k)
        _ = ((t - a) - s) ^ (-(1 / 2 : ℝ)) *
              ∑ k ∈ S, (∑' p : Freq, ‖(y₁ (s + a)).hat p‖ * ‖(y₂ (s + a)).hat (k - p)‖) := by rw [← Finset.mul_sum]
        _ ≤ ((t - a) - s) ^ (-(1 / 2 : ℝ)) *
              (∑' k : Freq, ∑' p : Freq, ‖(y₁ (s + a)).hat p‖ * ‖(y₂ (s + a)).hat (k - p)‖) :=
            mul_le_mul_of_nonneg_left
              (Summable.sum_le_tsum S (fun _ _ =>
                tsum_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))) hY.1)
              (Real.rpow_nonneg hts_pos.le _)
        _ = ((t - a) - s) ^ (-(1 / 2 : ℝ)) * (‖y₁ (s + a)‖ * ‖y₂ (s + a)‖) := by rw [hY.2]; rfl
        _ ≤ ((t - a) - s) ^ (-(1 / 2 : ℝ)) * (M * M) :=
            mul_le_mul_of_nonneg_left hM_mul (Real.rpow_nonneg hts_pos.le _)
        _ = ((t - a) - s) ^ (-(1 / 2 : ℝ)) * M * M := by ring
    calc ∑ k ∈ S, ‖(gevreyDuhamelField hT hy₁ hy₂ ht - shiftOp t).hat k‖
        ≤ ∑ k ∈ S, ∫ s in (0 : ℝ)..(t - a), Real.exp (2 * Real.pi * Real.sqrt t * freqNorm k) *
            ‖(Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * ((t - a) - s)) : ℂ) •
              lerayProj k (divTensorHat (gevreyUnscale (s + a) (y₁ (s + a)))
                (gevreyUnscale (s + a) (y₂ (s + a))) k)‖ :=
          Finset.sum_le_sum (fun k _ => hnorm_k k)
      _ = ∫ s in (0 : ℝ)..(t - a), ∑ k ∈ S, Real.exp (2 * Real.pi * Real.sqrt t * freqNorm k) *
            ‖(Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * ((t - a) - s)) : ℂ) •
              lerayProj k (divTensorHat (gevreyUnscale (s + a) (y₁ (s + a)))
                (gevreyUnscale (s + a) (y₂ (s + a))) k)‖ := by
          rw [intervalIntegral.integral_finsetSum]
          intro k _
          exact (continuousOn_const.mul (hcont_k k).norm).intervalIntegrable_of_Icc hta_nn
      _ ≤ ∫ s in (0 : ℝ)..(t - a), ((t - a) - s) ^ (-(1 / 2 : ℝ)) * M * M := by
          refine intervalIntegral.integral_mono_ae_restrict hta_nn
            ((continuousOn_finsetSum S (fun k _ => continuousOn_const.mul (hcont_k k).norm)).intervalIntegrable_of_Icc hta_nn)
            (((intervalIntegrable_rpow_neg_half hta_nn).mul_const M).mul_const M) ?_
          have hne_pt : ∀ c : ℝ, ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) (t - a))), s ≠ c := by
            intro c; rw [ae_iff]
            have hset : {s : ℝ | ¬ s ≠ c} = {c} := by ext s; simp
            rw [hset]
            exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) bot_le
          filter_upwards [ae_restrict_mem measurableSet_Icc, hne_pt 0, hne_pt (t - a)] with s hs hs0 hst
          exact hpt_ae s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hst⟩
      _ = 2 * Real.sqrt (t - a) * M * M := by
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
            intervalIntegral_rpow_neg_half hta_nn]
  refine ⟨min δ_s (η / 2), lt_min hδ_s (by linarith), fun t ht hlt => ?_⟩
  simp only [ht, ht₀, ↓reduceDIte, dist_eq_norm]
  rw [Real.dist_eq] at hlt
  have ha_le_t : a ≤ t := by
    dsimp [a]; apply max_le ht.1
    have : |t - t₀| < η / 2 := lt_of_lt_of_le hlt (min_le_right _ _)
    rw [abs_lt] at this; linarith
  have hta_le : t - a ≤ η := by
    have : |t - t₀| < η / 2 := lt_of_lt_of_le hlt (min_le_right _ _)
    rw [abs_lt] at this; linarith
  have hsqrt_le : ∀ {d : ℝ}, d ≤ η → 2 * Real.sqrt d * M * M ≤ ε / 8 := by
    intro d hd
    have hsq : Real.sqrt d ≤ ε / (16 * M * M) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hη_le : η ≤ (ε / (16 * M * M)) ^ 2 := min_le_left _ _
      linarith
    have hcoef : 0 < 2 * M * M := by positivity
    calc 2 * Real.sqrt d * M * M = (2 * M * M) * Real.sqrt d := by ring
      _ ≤ (2 * M * M) * (ε / (16 * M * M)) := mul_le_mul_of_nonneg_left hsq hcoef.le
      _ = ε / 8 := by field_simp [hM_pos.ne']; ring
  have h1 := (htail_bd ht ha_le_t).trans (hsqrt_le hta_le)
  have h2 := (htail_bd ht₀ ha_le).trans (hsqrt_le (by linarith))
  have h3 : ‖shiftOp t - shiftOp t₀‖ < ε / 4 := by
    have := hshift_bd ha_le_t (lt_of_lt_of_le hlt (min_le_left _ _))
    rwa [dist_eq_norm] at this
  have hsplit : gevreyDuhamelField hT hy₁ hy₂ ht - gevreyDuhamelField hT hy₁ hy₂ ht₀ =
      (gevreyDuhamelField hT hy₁ hy₂ ht - shiftOp t) -
      (gevreyDuhamelField hT hy₁ hy₂ ht₀ - shiftOp t₀) + (shiftOp t - shiftOp t₀) := by abel
  rw [hsplit]
  have htri := norm_add_le
    ((gevreyDuhamelField hT hy₁ hy₂ ht - shiftOp t) - (gevreyDuhamelField hT hy₁ hy₂ ht₀ - shiftOp t₀))
    (shiftOp t - shiftOp t₀)
  have htri2 := norm_sub_le
    (gevreyDuhamelField hT hy₁ hy₂ ht - shiftOp t)
    (gevreyDuhamelField hT hy₁ hy₂ ht₀ - shiftOp t₀)
  linarith

/-- Local Gevrey contraction in `PathSpace T`: for `R > 0`, `T ≥ 0` with `8 * √T * R ≤ 1` and
`‖u0‖ ≤ R / (2 * e^{1/4})`, there exists `y : PathSpace T` with `‖y‖ ≤ R` such that
`u(t) = gevreyUnscale t (pathExtend y t)` solves `IsMildSolOn u0 T u`!
Moreover, two such Gevrey solutions satisfy `‖y₁ - y₂‖ ≤ 2 * e^{1/4} * ‖u0 - v0‖`. -/
theorem local_gevrey_exists_and_lip {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T)
    (hsmall : 8 * Real.sqrt T * R ≤ 1) :
    (∀ u0 : WienerField, Real.exp (1 / 4) * ‖u0‖ ≤ R / 2 →
      ∃ y : PathSpace T, ‖y‖ ≤ R ∧
        IsMildSolOn u0 T (fun t => gevreyUnscale t (pathExtend y t)) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : Freq,
          (pathExtend y t).hat k =
            (Real.exp (2 * Real.pi * Real.sqrt t * freqNorm k) : ℂ) •
              (gevreyUnscale t (pathExtend y t)).hat k) ∧
    (∀ {u0 v0 : WienerField} {y₁ y₂ : PathSpace T},
      ‖y₁‖ ≤ R → ‖y₂‖ ≤ R →
      IsMildSolOn u0 T (fun t => gevreyUnscale t (pathExtend y₁ t)) →
      IsMildSolOn v0 T (fun t => gevreyUnscale t (pathExtend y₂ t)) →
      ‖y₁ - y₂‖ ≤ 2 * Real.exp (1 / 4) * ‖u0 - v0‖) := by
  let gHeatPath : WienerField → PathSpace T := fun u0 =>
    ⟨fun t => gevreyHeatField t.1 t.2.1 u0, by
      have hcont := (gevreyHeatField_continuousOn u0).mono (fun (_ : ℝ) (ht : _ ∈ Set.Icc 0 T) => ht.1)
      have heq : (fun t : Set.Icc (0 : ℝ) T => gevreyHeatField t.1 t.2.1 u0) =
          fun t : Set.Icc (0 : ℝ) T => gevreyHeatField (max 0 t.1) (le_max_left 0 t.1) u0 := by
        funext t; apply WienerField.ext; intro k; simp [gevreyHeatField, max_eq_right t.2.1]
      rw [heq]; exact hcont.domRestrict⟩
  have hgHeat_norm : ∀ u0 : WienerField, ‖gHeatPath u0‖ ≤ Real.exp (1 / 4) * ‖u0‖ := fun u0 =>
    pathNorm_le _ (mul_nonneg (Real.exp_pos _).le (norm_nonneg u0)) (fun t => gevreyHeatField_norm_le t.2.1 u0)
  let gBPath : PathSpace T → PathSpace T → PathSpace T := fun f g =>
    ⟨fun t => gevreyDuhamelField hT (pathExtend_continuousOn f) (pathExtend_continuousOn g) t.2, by
      have hcont := gevreyDuhamelField_continuousOn hT (pathExtend_continuousOn f) (pathExtend_continuousOn g)
      have heq : (fun t : Set.Icc (0 : ℝ) T =>
          gevreyDuhamelField hT (pathExtend_continuousOn f) (pathExtend_continuousOn g) t.2) =
        fun t : Set.Icc (0 : ℝ) T =>
          if ht : t.1 ∈ Set.Icc 0 T then
            gevreyDuhamelField hT (pathExtend_continuousOn f) (pathExtend_continuousOn g) ht
          else 0 := by funext t; simp [t.2]
      rw [heq]; exact hcont.domRestrict⟩
  have hgB_norm : ∀ f g : PathSpace T, ‖gBPath f g‖ ≤ 2 * Real.sqrt T * ‖f‖ * ‖g‖ := by
    intro f g
    refine pathNorm_le _ (by positivity) (fun t => ?_)
    have h1 := gevreyDuhamelField_norm_le_sup hT (pathExtend_continuousOn f) (pathExtend_continuousOn g)
      (norm_nonneg f) (norm_nonneg g)
      (fun s hs => pathExtend_norm_le f hs) (fun s hs => pathExtend_norm_le g hs) t.2
    have hsq : Real.sqrt t.1 ≤ Real.sqrt T := Real.sqrt_le_sqrt t.2.2
    have hcoef : 0 ≤ 2 * ‖f‖ * ‖g‖ := by positivity
    calc ‖gBPath f g t‖ ≤ 2 * Real.sqrt t.1 * ‖f‖ * ‖g‖ := h1
      _ = (2 * ‖f‖ * ‖g‖) * Real.sqrt t.1 := by ring
      _ ≤ (2 * ‖f‖ * ‖g‖) * Real.sqrt T := mul_le_mul_of_nonneg_left hsq hcoef
      _ = 2 * Real.sqrt T * ‖f‖ * ‖g‖ := by ring
  have hgB_diff : ∀ f₁ f₂ : PathSpace T,
      ‖gBPath f₁ f₁ - gBPath f₂ f₂‖ ≤ 2 * Real.sqrt T * (‖f₁‖ + ‖f₂‖) * ‖f₁ - f₂‖ := by
    intro f₁ f₂
    have hsplit : gBPath f₁ f₁ - gBPath f₂ f₂ = gBPath (f₁ - f₂) f₁ + gBPath f₂ (f₁ - f₂) := by
      apply ContinuousMap.ext; intro t; apply WienerField.ext; intro k
      change gevreyDuhamelHat (pathExtend f₁) (pathExtend f₁) t.1 k -
          gevreyDuhamelHat (pathExtend f₂) (pathExtend f₂) t.1 k =
        gevreyDuhamelHat (pathExtend (f₁ - f₂)) (pathExtend f₁) t.1 k +
          gevreyDuhamelHat (pathExtend f₂) (pathExtend (f₁ - f₂)) t.1 k
      unfold gevreyDuhamelHat
      rw [← smul_sub, ← smul_add]; congr 1
      have hsub1 : duhamelHat (fun s => gevreyUnscale s (pathExtend (f₁ - f₂) s))
            (fun s => gevreyUnscale s (pathExtend f₁ s)) t.1 k =
          duhamelHat (fun s => gevreyUnscale s (pathExtend f₁ s)) (fun s => gevreyUnscale s (pathExtend f₁ s)) t.1 k -
          duhamelHat (fun s => gevreyUnscale s (pathExtend f₂ s)) (fun s => gevreyUnscale s (pathExtend f₁ s)) t.1 k := by
        have heq : duhamelHat (fun s => gevreyUnscale s (pathExtend (f₁ - f₂) s))
              (fun s => gevreyUnscale s (pathExtend f₁ s)) t.1 k =
            duhamelHat (fun s => gevreyUnscale s (pathExtend f₁ s) - gevreyUnscale s (pathExtend f₂ s))
              (fun s => gevreyUnscale s (pathExtend f₁ s)) t.1 k := by
          unfold duhamelHat; congr 1; apply intervalIntegral.integral_congr; intro s hs
          rw [Set.uIcc_of_le t.2.1] at hs; dsimp only
          have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩
          have : pathExtend (f₁ - f₂) s = pathExtend f₁ s - pathExtend f₂ s := by simp [pathExtend, hsT]
          rw [this, gevreyUnscale_sub]
        rw [heq]
        exact duhamelHat_sub_left (gevreyUnscale_comp_continuousOn (pathExtend_continuousOn f₁))
          (gevreyUnscale_comp_continuousOn (pathExtend_continuousOn f₂))
          (gevreyUnscale_comp_continuousOn (pathExtend_continuousOn f₁)) t.2 k
      have hsub2 : duhamelHat (fun s => gevreyUnscale s (pathExtend f₂ s))
            (fun s => gevreyUnscale s (pathExtend (f₁ - f₂) s)) t.1 k =
          duhamelHat (fun s => gevreyUnscale s (pathExtend f₂ s)) (fun s => gevreyUnscale s (pathExtend f₁ s)) t.1 k -
          duhamelHat (fun s => gevreyUnscale s (pathExtend f₂ s)) (fun s => gevreyUnscale s (pathExtend f₂ s)) t.1 k := by
        have heq : duhamelHat (fun s => gevreyUnscale s (pathExtend f₂ s))
              (fun s => gevreyUnscale s (pathExtend (f₁ - f₂) s)) t.1 k =
            duhamelHat (fun s => gevreyUnscale s (pathExtend f₂ s))
              (fun s => gevreyUnscale s (pathExtend f₁ s) - gevreyUnscale s (pathExtend f₂ s)) t.1 k := by
          unfold duhamelHat; congr 1; apply intervalIntegral.integral_congr; intro s hs
          rw [Set.uIcc_of_le t.2.1] at hs; dsimp only
          have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩
          have : pathExtend (f₁ - f₂) s = pathExtend f₁ s - pathExtend f₂ s := by simp [pathExtend, hsT]
          rw [this, gevreyUnscale_sub]
        rw [heq]
        exact duhamelHat_sub_right (gevreyUnscale_comp_continuousOn (pathExtend_continuousOn f₂))
          (gevreyUnscale_comp_continuousOn (pathExtend_continuousOn f₁))
          (gevreyUnscale_comp_continuousOn (pathExtend_continuousOn f₂)) t.2 k
      rw [hsub1, hsub2]; abel
    rw [hsplit]
    have h1 := hgB_norm (f₁ - f₂) f₁
    have h2 := hgB_norm f₂ (f₁ - f₂)
    calc ‖gBPath (f₁ - f₂) f₁ + gBPath f₂ (f₁ - f₂)‖
        ≤ ‖gBPath (f₁ - f₂) f₁‖ + ‖gBPath f₂ (f₁ - f₂)‖ := norm_add_le _ _
      _ ≤ 2 * Real.sqrt T * ‖f₁ - f₂‖ * ‖f₁‖ + 2 * Real.sqrt T * ‖f₂‖ * ‖f₁ - f₂‖ := by linarith
      _ = 2 * Real.sqrt T * (‖f₁‖ + ‖f₂‖) * ‖f₁ - f₂‖ := by ring
  constructor
  · intro u0 hu0
    let B : Set (PathSpace T) := Metric.closedBall 0 R
    have hB_closed : IsClosed B := Metric.isClosed_closedBall
    have : CompleteSpace B := hB_closed.completeSpace_coe
    let Φ_raw : PathSpace T → PathSpace T := fun y => gHeatPath u0 + gBPath y y
    have hmaps : ∀ y ∈ B, Φ_raw y ∈ B := by
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
      have h1 := hgHeat_norm u0
      have h2 := hgB_norm y y
      have h3 : 2 * Real.sqrt T * ‖y‖ * ‖y‖ ≤ R / 4 := by
        have hcoef : 0 ≤ 2 * Real.sqrt T := by positivity
        have hy2 : ‖y‖ * ‖y‖ ≤ R * R := mul_le_mul hy hy (norm_nonneg y) hR.le
        calc 2 * Real.sqrt T * ‖y‖ * ‖y‖ = (2 * Real.sqrt T) * (‖y‖ * ‖y‖) := by ring
          _ ≤ (2 * Real.sqrt T) * (R * R) := mul_le_mul_of_nonneg_left hy2 hcoef
          _ = (8 * Real.sqrt T * R) * (R / 4) := by ring
          _ ≤ 1 * (R / 4) := mul_le_mul_of_nonneg_right hsmall (by linarith)
          _ = R / 4 := one_mul _
      calc ‖Φ_raw y‖ ≤ ‖gHeatPath u0‖ + ‖gBPath y y‖ := norm_add_le _ _
        _ ≤ R / 2 + R / 4 := by linarith
        _ ≤ R := by linarith
    let Φ : B → B := fun y => ⟨Φ_raw y.1, hmaps y.1 y.2⟩
    have hcontr : ContractingWith (1 / 2 : NNReal) Φ := by
      refine ⟨by norm_num, ?_⟩
      rw [lipschitzWith_iff_dist_le_mul]
      intro y₁ y₂
      change dist (Φ_raw y₁.1) (Φ_raw y₂.1) ≤ (1 / 2 : ℝ) * dist y₁.1 y₂.1
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : Φ_raw y₁.1 - Φ_raw y₂.1 = gBPath y₁.1 y₁.1 - gBPath y₂.1 y₂.1 := by
        dsimp [Φ_raw]; abel
      rw [hsub]
      have hy₁ : ‖y₁.1‖ ≤ R := by have h := Metric.mem_closedBall.mp y₁.2; rwa [dist_zero_right] at h
      have hy₂ : ‖y₂.1‖ ≤ R := by have h := Metric.mem_closedBall.mp y₂.2; rwa [dist_zero_right] at h
      have h2 : 2 * Real.sqrt T * (‖y₁.1‖ + ‖y₂.1‖) ≤ 1 / 2 := by
        have hcoef : 0 ≤ 2 * Real.sqrt T := by positivity
        calc 2 * Real.sqrt T * (‖y₁.1‖ + ‖y₂.1‖)
            ≤ 2 * Real.sqrt T * (R + R) := mul_le_mul_of_nonneg_left (by linarith) hcoef
          _ = (8 * Real.sqrt T * R) / 2 := by ring
          _ ≤ 1 / 2 := by linarith
      exact (hgB_diff y₁.1 y₂.1).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have h0_mem : (0 : PathSpace T) ∈ B := by rw [Metric.mem_closedBall, dist_self]; exact hR.le
    have : Nonempty B := ⟨⟨0, h0_mem⟩⟩
    let y_fix : B := hcontr.fixedPoint Φ
    have hfix : Φ_raw y_fix.1 = y_fix.1 := congrArg Subtype.val hcontr.fixedPoint_isFixedPt
    refine ⟨y_fix.1, ?_, ?_, ?_⟩
    · have h := Metric.mem_closedBall.mp y_fix.2; rwa [dist_zero_right] at h
    · refine isMildSolOn_of_continuousOn hT (gevreyUnscale_comp_continuousOn (pathExtend_continuousOn y_fix.1)) ?_
      intro t ht k
      have hval := congrArg (fun p : PathSpace T => (p ⟨t, ht⟩).hat k) hfix.symm
      have hmt : max 0 t = t := max_eq_right ht.1
      change (Real.exp (-(2 * Real.pi * Real.sqrt (max 0 t) * freqNorm k)) : ℂ) • (pathExtend y_fix.1 t).hat k = _
      rw [hmt, pathExtend_apply y_fix.1 ht, hval]
      change (Real.exp (-(2 * Real.pi * Real.sqrt t * freqNorm k)) : ℂ) •
        ((Real.exp (2 * Real.pi * Real.sqrt t * freqNorm k - (2 * Real.pi * freqNorm k) ^ 2 * t) : ℂ) • u0.hat k +
          (Real.exp (2 * Real.pi * Real.sqrt (max 0 t) * freqNorm k) : ℂ) •
            duhamelHat (fun s => gevreyUnscale s (pathExtend y_fix.1 s))
              (fun s => gevreyUnscale s (pathExtend y_fix.1 s)) t k) = _
      rw [hmt, smul_add, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Real.exp_add, ← Real.exp_add]
      have h1 : -(2 * Real.pi * Real.sqrt t * freqNorm k) +
          (2 * Real.pi * Real.sqrt t * freqNorm k - (2 * Real.pi * freqNorm k) ^ 2 * t) =
          -(2 * Real.pi * freqNorm k) ^ 2 * t := by ring
      have h2 : -(2 * Real.pi * Real.sqrt t * freqNorm k) + 2 * Real.pi * Real.sqrt t * freqNorm k = 0 := by ring
      rw [h1, h2, Real.exp_zero, Complex.ofReal_one, one_smul]
      rfl
    · intro t ht k
      have hmt : max 0 t = t := max_eq_right ht.1
      change (pathExtend y_fix.1 t).hat k =
        (Real.exp (2 * Real.pi * Real.sqrt t * freqNorm k) : ℂ) •
          ((Real.exp (-(2 * Real.pi * Real.sqrt (max 0 t) * freqNorm k)) : ℂ) • (pathExtend y_fix.1 t).hat k)
      rw [hmt, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
      have : 2 * Real.pi * Real.sqrt t * freqNorm k + -(2 * Real.pi * Real.sqrt t * freqNorm k) = 0 := by ring
      rw [this, Real.exp_zero, Complex.ofReal_one, one_smul]
  · intro u0 v0 y₁ y₂ hy₁ hy₂ hsol₁ hsol₂
    have heq_y : ∀ (w0 : WienerField) (y : PathSpace T),
        IsMildSolOn w0 T (fun t => gevreyUnscale t (pathExtend y t)) →
        y = gHeatPath w0 + gBPath y y := by
      intro w0 y hsol
      apply ContinuousMap.ext; intro t; apply WienerField.ext; intro k
      have hmt : max 0 t.1 = t.1 := max_eq_right t.2.1
      have h1 := hsol.2.2 t.1 t.2 k
      change (Real.exp (-(2 * Real.pi * Real.sqrt (max 0 t.1) * freqNorm k)) : ℂ) • (pathExtend y t.1).hat k = _ at h1
      rw [hmt, pathExtend_apply y t.2] at h1
      have hmul := congrArg (fun z : Vec3C => (Real.exp (2 * Real.pi * Real.sqrt t.1 * freqNorm k) : ℂ) • z) h1
      rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add] at hmul
      have h0 : 2 * Real.pi * Real.sqrt t.1 * freqNorm k + -(2 * Real.pi * Real.sqrt t.1 * freqNorm k) = 0 := by ring
      rw [h0, Real.exp_zero, Complex.ofReal_one, one_smul] at hmul
      rw [hmul]
      change (Real.exp (2 * Real.pi * Real.sqrt t.1 * freqNorm k) : ℂ) •
          ((Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t.1) : ℂ) • w0.hat k +
            duhamelHat (fun s => gevreyUnscale s (pathExtend y s))
              (fun s => gevreyUnscale s (pathExtend y s)) t.1 k) =
        (Real.exp (2 * Real.pi * Real.sqrt t.1 * freqNorm k - (2 * Real.pi * freqNorm k) ^ 2 * t.1) : ℂ) • w0.hat k +
          (Real.exp (2 * Real.pi * Real.sqrt (max 0 t.1) * freqNorm k) : ℂ) •
            duhamelHat (fun s => gevreyUnscale s (pathExtend y s))
              (fun s => gevreyUnscale s (pathExtend y s)) t.1 k
      rw [hmt, smul_add, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 1; congr 1; congr 1; congr 1; ring
    have hp1 := heq_y u0 y₁ hsol₁
    have hp2 := heq_y v0 y₂ hsol₂
    have hheat_sub : gHeatPath u0 - gHeatPath v0 = gHeatPath (u0 - v0) := by
      apply ContinuousMap.ext; intro t; apply WienerField.ext; intro k
      change _ • u0.hat k - _ • v0.hat k = _ • (u0.hat k - v0.hat k); rw [smul_sub]
    have hdiff : y₁ - y₂ = gHeatPath (u0 - v0) + (gBPath y₁ y₁ - gBPath y₂ y₂) := by
      calc y₁ - y₂ = (gHeatPath u0 + gBPath y₁ y₁) - (gHeatPath v0 + gBPath y₂ y₂) := by rw [← hp1, ← hp2]
        _ = (gHeatPath u0 - gHeatPath v0) + (gBPath y₁ y₁ - gBPath y₂ y₂) := by abel
        _ = gHeatPath (u0 - v0) + (gBPath y₁ y₁ - gBPath y₂ y₂) := by rw [hheat_sub]
    have h2 : 2 * Real.sqrt T * (‖y₁‖ + ‖y₂‖) ≤ 1 / 2 := by
      have hcoef : 0 ≤ 2 * Real.sqrt T := by positivity
      calc 2 * Real.sqrt T * (‖y₁‖ + ‖y₂‖) ≤ 2 * Real.sqrt T * (R + R) := mul_le_mul_of_nonneg_left (by linarith) hcoef
        _ = (8 * Real.sqrt T * R) / 2 := by ring
        _ ≤ 1 / 2 := by linarith
    have hnorm : ‖y₁ - y₂‖ ≤ Real.exp (1 / 4) * ‖u0 - v0‖ + (1 / 2 : ℝ) * ‖y₁ - y₂‖ := by
      calc ‖y₁ - y₂‖ = ‖gHeatPath (u0 - v0) + (gBPath y₁ y₁ - gBPath y₂ y₂)‖ := by rw [hdiff]
        _ ≤ ‖gHeatPath (u0 - v0)‖ + ‖gBPath y₁ y₁ - gBPath y₂ y₂‖ := norm_add_le _ _
        _ ≤ Real.exp (1 / 4) * ‖u0 - v0‖ + (1 / 2 : ℝ) * ‖y₁ - y₂‖ := by
            linarith [hgHeat_norm (u0 - v0), (hgB_diff y₁ y₂).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))]
    linarith

/-! ### Section 3.1 Main Equivalence: Smooth-Mild Lift, Extension, Uniqueness, and Blow-Up Lifespan Criterion -/

/-- Lift a Wiener mild solution `u` on `[0, T]` from smooth datum `u0 ∈ 𝒱` to a smooth solution
`IsSmoothSolOn u0 T u_sm` with `(u_sm t).toWienerField = u t` on `[0, T]`. -/
theorem smooth_lift_of_mild {u0 : SmoothField} {T : ℝ} {u : ℝ → WienerField}
    (hu : IsMildSolOn u0.toWienerField T u) :
    ∃ u_sm : ℝ → SmoothField,
      IsSmoothSolOn u0 T u_sm ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, (u_sm t).toWienerField = u t := by
  have hcont_u := continuousOn_of_isMildSolOn hu
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_u
  let B : ℝ := max Mu 0 + 1
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hu_bd : ∀ t ∈ Set.Icc 0 T, ‖u t‖ ≤ B := fun t ht => by
    have := hMu t ht; dsimp [B]; linarith [le_max_left Mu 0]
  let R_G : ℝ := 2 * Real.exp (1 / 4) * B
  have hRG_pos : 0 < R_G := by dsimp [R_G]; positivity
  let h_G : ℝ := (1 / (8 * R_G)) ^ 2
  have hhG_pos : 0 < h_G := by positivity
  have hsmall_G : 8 * Real.sqrt h_G * R_G ≤ 1 := by
    have hsq : Real.sqrt h_G = 1 / (8 * R_G) := by dsimp [h_G]; rw [Real.sqrt_sq (by positivity)]
    have hne : 8 * R_G ≠ 0 := by positivity
    calc 8 * Real.sqrt h_G * R_G = (8 * R_G) * (1 / (8 * R_G)) := by rw [hsq]; ring
      _ = 1 := mul_one_div_cancel hne
      _ ≤ 1 := le_refl 1
  -- For every t > 0 in [0, T], Gevrey smoothing from `s = max 0 (t - h_G / 2)` shows `u t` has rapid decay!
  have hgev_on : ∀ s ∈ Set.Icc (0 : ℝ) T, ∃ y : PathSpace (min h_G (T - s)),
      ∀ r ∈ Set.Icc (0 : ℝ) (min h_G (T - s)),
        gevreyUnscale r (pathExtend y r) = u (r + s) ∧
        ∀ k : Freq, (pathExtend y r).hat k =
          (Real.exp (2 * Real.pi * Real.sqrt r * freqNorm k) : ℂ) • (u (r + s)).hat k := by
    intro s hs
    let d : ℝ := min h_G (T - s)
    have hd_nn : 0 ≤ d := le_min hhG_pos.le (sub_nonneg.mpr hs.2)
    have hsmall_d : 8 * Real.sqrt d * R_G ≤ 1 := by
      have hle := Real.sqrt_le_sqrt (min_le_left h_G (T - s))
      calc 8 * Real.sqrt d * R_G = (8 * R_G) * Real.sqrt d := by ring
        _ ≤ (8 * R_G) * Real.sqrt h_G := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 8 * Real.sqrt h_G * R_G := by ring
        _ ≤ 1 := hsmall_G
    have hus_le : Real.exp (1 / 4) * ‖u s‖ ≤ R_G / 2 := by
      have h1 := hu_bd s hs
      dsimp [R_G]
      nlinarith [Real.exp_pos (1 / 4)]
    obtain ⟨y, _, hy_sol, hy_hat⟩ := (local_gevrey_exists_and_lip hRG_pos hd_nn hsmall_d).1 (u s) hus_le
    have hu_sh : IsMildSolOn (u s) d (fun r => u (r + s)) :=
      mild_sol_restrict (mild_sol_shift hu hs) hd_nn (min_le_right _ _)
    have huniq := mild_sol_unique hy_sol hu_sh
    refine ⟨y, fun r hr => ⟨huniq r hr, fun k => ?_⟩⟩
    rw [← huniq r hr]
    exact hy_hat r hr k
  -- Every `u t` for `t ∈ [0, T]` has rapid Fourier decay:
  have hrapid : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ m : ℕ,
      Summable (fun k : Freq => (1 + freqNorm k) ^ m * ‖(u t).hat k‖) := by
    intro t ht m
    by_cases ht0 : t = 0
    · subst ht0
      rw [mild_sol_zero hu]
      exact u0.rapid_decay m
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      let s : ℝ := max 0 (t - h_G / 2)
      have hs_mem : s ∈ Set.Icc 0 T := ⟨le_max_left _ _, max_le hu.1 (by linarith [ht.2])⟩
      have hts_pos : 0 < t - s := by
        dsimp [s]; rcases max_cases (0 : ℝ) (t - h_G / 2) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      have hts_le : t - s ≤ min h_G (T - s) := by
        refine le_min ?_ (sub_le_sub_right ht.2 s)
        dsimp [s]; linarith [le_max_right (0 : ℝ) (t - h_G / 2)]
      obtain ⟨y, hy⟩ := hgev_on s hs_mem
      have hy_t := (hy (t - s) ⟨hts_pos.le, hts_le⟩).2
      simp only [sub_add_cancel] at hy_t
      have hδ_pos : 0 < 2 * Real.pi * Real.sqrt (t - s) :=
        mul_pos (mul_pos (by norm_num) Real.pi_pos) (Real.sqrt_pos.mpr hts_pos)
      obtain ⟨C, hC_pos, hpoly⟩ := poly_le_const_mul_exp hδ_pos m
      refine ((pathExtend y (t - s)).summable_norm.mul_left C).of_nonneg_of_le
        (fun k => mul_nonneg (one_add_freqNorm_pow_pos m k).le (norm_nonneg _)) (fun k => ?_)
      rw [hy_t k, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hpk := hpoly (freqNorm k) (freqNorm_nonneg k)
      calc (1 + freqNorm k) ^ m * ‖(u t).hat k‖
          ≤ (C * Real.exp (2 * Real.pi * Real.sqrt (t - s) * freqNorm k)) * ‖(u t).hat k‖ :=
            mul_le_mul_of_nonneg_right hpk (norm_nonneg _)
        _ = C * (Real.exp (2 * Real.pi * Real.sqrt (t - s) * freqNorm k) * ‖(u t).hat k‖) := by ring
  let u_sm : ℝ → SmoothField := fun t =>
    if ht : t ∈ Set.Icc (0 : ℝ) T then
      { toWienerField := u t, rapid_decay := hrapid t ht }
    else u0
  have hu_sm_eq : ∀ t ∈ Set.Icc (0 : ℝ) T, (u_sm t).toWienerField = u t := fun t ht => by
    dsimp [u_sm]; split_ifs; rfl
  refine ⟨u_sm, ⟨?_, ?_⟩, hu_sm_eq⟩
  · -- IsMildSolOn
    refine isMildSolOn_of_continuousOn hu.1 (hcont_u.congr (fun t ht => hu_sm_eq t ht)) ?_
    intro t ht k
    rw [hu_sm_eq t ht]
    have hdu : duhamelHat (fun s => (u_sm s).toWienerField) (fun s => (u_sm s).toWienerField) t k =
        duhamelHat u u t k := by
      unfold duhamelHat; congr 1; apply intervalIntegral.integral_congr; intro s hs
      rw [Set.uIcc_of_le ht.1] at hs; dsimp only
      rw [hu_sm_eq s ⟨hs.1, hs.2.trans ht.2⟩]
    rw [hdu]
    exact hu.2.2 t ht k
  · -- Smooth continuity on [0, T] for every m : ℕ
    intro m t₀ ht₀ ε hε
    by_cases ht0_zero : t₀ = 0
    · -- Near t₀ = 0: use local_poly_exists m!
      subst ht0_zero
      let R_m : ℝ := 2 * (‖polyScale m u0‖ + 1)
      have hRm_pos : 0 < R_m := by dsimp [R_m]; linarith [norm_nonneg (polyScale m u0)]
      let t_m : ℝ := min T ((1 / (8 * cB0 * R_m)) ^ 2)
      have htm_nn : 0 ≤ t_m := le_min hu.1 (sq_nonneg _)
      have hsmall_m : 8 * cB0 * Real.sqrt t_m * R_m ≤ 1 := by
        have h1 : Real.sqrt t_m ≤ 1 / (8 * cB0 * R_m) := by
          have := Real.sqrt_le_sqrt (min_le_right T ((1 / (8 * cB0 * R_m)) ^ 2))
          rwa [Real.sqrt_sq (by have := cB0_pos; positivity)] at this
        have hcoef : 0 < 8 * cB0 * R_m := by have := cB0_pos; positivity
        calc 8 * cB0 * Real.sqrt t_m * R_m = (8 * cB0 * R_m) * Real.sqrt t_m := by ring
          _ ≤ (8 * cB0 * R_m) * (1 / (8 * cB0 * R_m)) := mul_le_mul_of_nonneg_left h1 hcoef.le
          _ = 1 := mul_one_div_cancel hcoef.ne'
      obtain ⟨z, _, hz_sol, hz_hat⟩ := local_poly_exists m hRm_pos htm_nn hsmall_m u0 (by dsimp [R_m]; linarith)
      have huniq := mild_sol_unique hz_sol (mild_sol_restrict hu htm_nn (min_le_left _ _))
      have hz_cont := pathExtend_continuousOn z 0 ⟨le_refl 0, htm_nn⟩
      obtain ⟨δ₁, hδ₁, hz_bd⟩ := Metric.continuousWithinAt_iff.mp hz_cont ε hε
      let δ_pos : ℝ := (1 / (8 * cB0 * R_m)) ^ 2
      have hδ_pos : 0 < δ_pos := by have := cB0_pos; positivity
      refine ⟨min δ₁ δ_pos, lt_min hδ₁ hδ_pos, fun t ht hlt => ?_⟩
      have ht_tm : t ∈ Set.Icc 0 t_m := by
        refine ⟨ht.1, le_min ht.2 ?_⟩
        have : |t - 0| < δ_pos := lt_of_lt_of_le hlt (min_le_right _ _)
        rw [sub_zero, abs_of_nonneg ht.1] at this; exact this.le
      have hdist_eq : smoothDist m (u_sm t) (u_sm 0) = ‖pathExtend z t - pathExtend z 0‖ := by
        unfold smoothDist
        change _ = ∑' k : Freq, ‖(pathExtend z t).hat k - (pathExtend z 0).hat k‖
        congr 1; funext k
        have h1 : (u_sm t).hat k = (u t).hat k := congrArg (fun v : WienerField => v.hat k) (hu_sm_eq t ht)
        have h0 : (u_sm 0).hat k = (u 0).hat k := congrArg (fun v : WienerField => v.hat k) (hu_sm_eq 0 ht₀)
        rw [h1, h0, ← huniq t ht_tm, ← huniq 0 ⟨le_refl 0, htm_nn⟩, hz_hat t ht_tm k, hz_hat 0 ⟨le_refl 0, htm_nn⟩ k]
        rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_add_freqNorm_pow_pos m k)]
      rw [hdist_eq]
      exact hz_bd ht_tm (lt_of_lt_of_le hlt (min_le_left _ _))
    · -- At t₀ > 0: use Gevrey smoothing on [s, min T (s + h_G)] where s = max 0 (t₀ - h_G / 2) < t₀!
      have ht0_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1 (Ne.symm ht0_zero)
      let s : ℝ := max 0 (t₀ - h_G / 2)
      have hs_mem : s ∈ Set.Icc 0 T := ⟨le_max_left _ _, max_le hu.1 (by linarith [ht₀.2])⟩
      have ht0s_pos : 0 < t₀ - s := by
        dsimp [s]; rcases max_cases (0 : ℝ) (t₀ - h_G / 2) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      let d : ℝ := min h_G (T - s)
      have ht0s_le : t₀ - s ≤ d := le_min (by dsimp [s]; linarith [le_max_right (0 : ℝ) (t₀ - h_G / 2)])
        (sub_le_sub_right ht₀.2 s)
      obtain ⟨y, hy⟩ := hgev_on s hs_mem
      let r₀ : ℝ := t₀ - s
      have hr0_mem : r₀ ∈ Set.Icc 0 d := ⟨ht0s_pos.le, ht0s_le⟩
      have hδ_exp : 0 < 2 * Real.pi * Real.sqrt (r₀ / 2) :=
        mul_pos (mul_pos (by norm_num) Real.pi_pos) (Real.sqrt_pos.mpr (by linarith))
      obtain ⟨C, hC_pos, hpoly⟩ := poly_le_const_mul_exp hδ_exp m
      -- Continuity of `r ↦ (1 + |k|)^m e^{-2π√r|k|} (pathExtend y r)` at r₀ in Wiener norm!
      let wFun : ℝ → WienerField := fun r =>
        scaleField (fun k => (1 + freqNorm k) ^ m * Real.exp (-(2 * Real.pi * Real.sqrt (max (r₀ / 2) r) * freqNorm k)))
          (fun k => by simp [freqNorm_neg])
          ⟨C, fun k => by
            have hnn : 0 ≤ (1 + freqNorm k) ^ m * Real.exp (-(2 * Real.pi * Real.sqrt (max (r₀ / 2) r) * freqNorm k)) :=
              mul_nonneg (one_add_freqNorm_pow_pos m k).le (Real.exp_pos _).le
            rw [abs_of_nonneg hnn]
            have h1 := hpoly (freqNorm k) (freqNorm_nonneg k)
            have h2 : Real.exp (2 * Real.pi * Real.sqrt (r₀ / 2) * freqNorm k) *
                Real.exp (-(2 * Real.pi * Real.sqrt (max (r₀ / 2) r) * freqNorm k)) ≤ 1 := by
              rw [← Real.exp_add, Real.exp_le_one_iff]
              have hsq := Real.sqrt_le_sqrt (le_max_left (r₀ / 2) r)
              have hcoef : 0 ≤ 2 * Real.pi * freqNorm k :=
                mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (freqNorm_nonneg k)
              nlinarith
            calc (1 + freqNorm k) ^ m * Real.exp (-(2 * Real.pi * Real.sqrt (max (r₀ / 2) r) * freqNorm k))
                ≤ (C * Real.exp (2 * Real.pi * Real.sqrt (r₀ / 2) * freqNorm k)) *
                  Real.exp (-(2 * Real.pi * Real.sqrt (max (r₀ / 2) r) * freqNorm k)) :=
                  mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
              _ = C * (Real.exp (2 * Real.pi * Real.sqrt (r₀ / 2) * freqNorm k) *
                  Real.exp (-(2 * Real.pi * Real.sqrt (max (r₀ / 2) r) * freqNorm k))) := by ring
              _ ≤ C * 1 := mul_le_mul_of_nonneg_left h2 hC_pos.le
              _ = C := mul_one _⟩ (pathExtend y r)
      have hw_cont : ContinuousWithinAt wFun (Set.Icc 0 d) r₀ := by
        rw [Metric.continuousWithinAt_iff]
        intro η hη
        -- Split `wFun r - wFun r₀ = scale_r(y r - y r₀) + (scale_r - scale_{r₀})(y r₀)`!
        obtain ⟨δ₁, hδ₁, hy_bd⟩ := Metric.continuousWithinAt_iff.mp
          (pathExtend_continuousOn y r₀ hr0_mem) (η / (2 * C)) (div_pos hη (by linarith))
        have htail : ∃ S : Finset Freq, ∑' k : ((S : Set Freq)ᶜ : Set Freq), ‖(pathExtend y r₀).hat k.1‖ <
            η / (8 * C) := by
          obtain ⟨S, hS'⟩ := Metric.tendsto_atTop.mp (pathExtend y r₀).summable_norm.hasSum
            (η / (8 * C)) (div_pos hη (by linarith))
          refine ⟨S, ?_⟩
          have hsplit : (∑ x ∈ S, ‖(pathExtend y r₀).hat x‖) +
              ∑' x : ((S : Set Freq)ᶜ : Set Freq), ‖(pathExtend y r₀).hat x.1‖ =
              ∑' x : Freq, ‖(pathExtend y r₀).hat x‖ := (pathExtend y r₀).summable_norm.sum_add_tsum_compl (s := S)
          have h1 := hS' S (Finset.Subset.refl S)
          rw [Real.dist_eq, abs_lt] at h1; linarith
        obtain ⟨S, hS⟩ := htail
        let sc : Freq → ℝ → ℝ := fun k r =>
          (1 + freqNorm k) ^ m * Real.exp (-(2 * Real.pi * Real.sqrt (max (r₀ / 2) r) * freqNorm k))
        have hsc_le : ∀ k r, 0 ≤ sc k r ∧ sc k r ≤ C := fun k r => by
          refine ⟨mul_nonneg (one_add_freqNorm_pow_pos m k).le (Real.exp_pos _).le, ?_⟩
          have h1 := hpoly (freqNorm k) (freqNorm_nonneg k)
          have h2 : Real.exp (2 * Real.pi * Real.sqrt (r₀ / 2) * freqNorm k) *
              Real.exp (-(2 * Real.pi * Real.sqrt (max (r₀ / 2) r) * freqNorm k)) ≤ 1 := by
            rw [← Real.exp_add, Real.exp_le_one_iff]
            have hsq := Real.sqrt_le_sqrt (le_max_left (r₀ / 2) r)
            have hcoef : 0 ≤ 2 * Real.pi * freqNorm k :=
              mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (freqNorm_nonneg k)
            nlinarith
          calc sc k r ≤ (C * Real.exp (2 * Real.pi * Real.sqrt (r₀ / 2) * freqNorm k)) *
                Real.exp (-(2 * Real.pi * Real.sqrt (max (r₀ / 2) r) * freqNorm k)) :=
                mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
            _ = C * (Real.exp (2 * Real.pi * Real.sqrt (r₀ / 2) * freqNorm k) *
                Real.exp (-(2 * Real.pi * Real.sqrt (max (r₀ / 2) r) * freqNorm k))) := by ring
            _ ≤ C * 1 := mul_le_mul_of_nonneg_left h2 hC_pos.le
            _ = C := mul_one _
        have hfin : ∀ k ∈ S, ∃ δ_k > 0, ∀ r : ℝ, |r - r₀| < δ_k →
            |sc k r - sc k r₀| * ‖(pathExtend y r₀).hat k‖ < η / (4 * (S.card + 1 : ℝ)) := by
          intro k _
          have hsc_cont : Continuous (sc k) := by
            dsimp [sc]
            exact continuous_const.mul (Real.continuous_exp.comp
              (((continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.max continuous_id))).mul
                continuous_const).neg))
          have hcont : ContinuousAt (fun r => |sc k r - sc k r₀| * ‖(pathExtend y r₀).hat k‖) r₀ :=
            ((hsc_cont.continuousAt.sub continuousAt_const).abs).mul continuousAt_const
          obtain ⟨δ_k, hδk, hbd⟩ := Metric.continuousAt_iff.mp hcont (η / (4 * (S.card + 1 : ℝ))) (by positivity)
          refine ⟨δ_k, hδk, fun r hlt => ?_⟩
          have := hbd (by simpa [Real.dist_eq] using hlt)
          simpa [Real.dist_eq, abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))] using this
        choose δf hδf_pos hδf_bd using hfin
        let δ₂ : ℝ := if hne : S.Nonempty then S.inf' hne (fun k => if hk : k ∈ S then δf k hk else 1) else 1
        have hδ₂ : 0 < δ₂ := by
          dsimp [δ₂]; split_ifs with hne
          · rw [Finset.lt_inf'_iff]; intro k hk; simp [hk, hδf_pos k hk]
          · norm_num
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r hr hlt => ?_⟩
        rw [dist_eq_norm]
        have hterm_le : ∀ k : Freq, ‖(wFun r - wFun r₀).hat k‖ ≤
            C * ‖(pathExtend y r - pathExtend y r₀).hat k‖ +
            |sc k r - sc k r₀| * ‖(pathExtend y r₀).hat k‖ := by
          intro k
          change ‖((sc k r : ℝ) : ℂ) • (pathExtend y r).hat k -
              ((sc k r₀ : ℝ) : ℂ) • (pathExtend y r₀).hat k‖ ≤ _
          have hsplit : ((sc k r : ℝ) : ℂ) • (pathExtend y r).hat k -
              ((sc k r₀ : ℝ) : ℂ) • (pathExtend y r₀).hat k =
              ((sc k r : ℝ) : ℂ) • ((pathExtend y r).hat k - (pathExtend y r₀).hat k) +
              (((sc k r - sc k r₀ : ℝ) : ℂ) • (pathExtend y r₀).hat k) := by
            rw [Complex.ofReal_sub, smul_sub, sub_smul]; abel
          rw [hsplit]
          have h1 : ‖((sc k r : ℝ) : ℂ) • ((pathExtend y r).hat k - (pathExtend y r₀).hat k)‖ ≤
              C * ‖(pathExtend y r - pathExtend y r₀).hat k‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hsc_le k r).1]
            exact mul_le_mul_of_nonneg_right (hsc_le k r).2 (norm_nonneg _)
          have h2 : ‖(((sc k r - sc k r₀ : ℝ) : ℂ) • (pathExtend y r₀).hat k)‖ =
              |sc k r - sc k r₀| * ‖(pathExtend y r₀).hat k‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          linarith [norm_add_le
            (((sc k r : ℝ) : ℂ) • ((pathExtend y r).hat k - (pathExtend y r₀).hat k))
            (((sc k r - sc k r₀ : ℝ) : ℂ) • (pathExtend y r₀).hat k)]
        have hsumm_sc : Summable (fun k : Freq => |sc k r - sc k r₀| * ‖(pathExtend y r₀).hat k‖) := by
          refine ((pathExtend y r₀).summable_norm.mul_left (2 * C)).of_nonneg_of_le
            (fun _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)) (fun k => ?_)
          have habs : |sc k r - sc k r₀| ≤ 2 * C := by
            rw [abs_le]; constructor <;> linarith [(hsc_le k r).1, (hsc_le k r).2, (hsc_le k r₀).1, (hsc_le k r₀).2]
          exact mul_le_mul_of_nonneg_right habs (norm_nonneg _)
        have hnorm_sum : ‖wFun r - wFun r₀‖ ≤
            C * ‖pathExtend y r - pathExtend y r₀‖ +
            ∑' k : Freq, |sc k r - sc k r₀| * ‖(pathExtend y r₀).hat k‖ := by
          change ∑' k : Freq, ‖(wFun r - wFun r₀).hat k‖ ≤
            C * (∑' k : Freq, ‖(pathExtend y r - pathExtend y r₀).hat k‖) +
            ∑' k : Freq, |sc k r - sc k r₀| * ‖(pathExtend y r₀).hat k‖
          have hadd := ((pathExtend y r - pathExtend y r₀).summable_norm.mul_left C).tsum_add hsumm_sc
          rw [tsum_mul_left] at hadd
          rw [← hadd]
          exact Summable.tsum_le_tsum hterm_le (wFun r - wFun r₀).summable_norm
            (((pathExtend y r - pathExtend y r₀).summable_norm.mul_left C).add hsumm_sc)
        have hpart1 : C * ‖pathExtend y r - pathExtend y r₀‖ < η / 2 := by
          have hy_lt := hy_bd hr (lt_of_lt_of_le hlt (min_le_left _ _))
          rw [dist_eq_norm] at hy_lt
          calc C * ‖pathExtend y r - pathExtend y r₀‖ < C * (η / (2 * C)) := mul_lt_mul_of_pos_left hy_lt hC_pos
            _ = η / 2 := by field_simp [hC_pos.ne']
        have hpart2 : ∑' k : Freq, |sc k r - sc k r₀| * ‖(pathExtend y r₀).hat k‖ < η / 2 := by
          rw [← hsumm_sc.sum_add_tsum_compl (s := S)]
          have hS_lt : ∑ k ∈ S, |sc k r - sc k r₀| * ‖(pathExtend y r₀).hat k‖ < η / 4 := by
            by_cases hne : S.Nonempty
            · calc ∑ k ∈ S, |sc k r - sc k r₀| * ‖(pathExtend y r₀).hat k‖
                  < ∑ _k ∈ S, (η / (4 * (S.card + 1 : ℝ))) := by
                    refine Finset.sum_lt_sum_of_nonempty hne (fun k hk => ?_)
                    apply hδf_bd k hk r
                    have hle : δ₂ ≤ δf k hk := by
                      have hδ_eq : δ₂ = S.inf' hne (fun j => if hj : j ∈ S then δf j hj else 1) := by
                        dsimp [δ₂]; split_ifs; rfl
                      rw [hδ_eq]
                      have h1 := Finset.inf'_le (f := fun j => if hj : j ∈ S then δf j hj else 1) hk
                      have h2 : (if hj : k ∈ S then δf k hj else 1) = δf k hk := by split_ifs; rfl
                      exact h2 ▸ h1
                    rw [Real.dist_eq] at hlt; linarith [lt_of_lt_of_le hlt (min_le_right _ _)]
                _ = (S.card : ℝ) * (η / (4 * (S.card + 1 : ℝ))) := by simp
                _ < η / 4 := by
                    have hcard : (S.card : ℝ) < (S.card : ℝ) + 1 := by linarith
                    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp; linarith
          have hT_le : ∑' k : ((S : Set Freq)ᶜ : Set Freq),
              |sc k.1 r - sc k.1 r₀| * ‖(pathExtend y r₀).hat k.1‖ ≤
              2 * C * ∑' k : ((S : Set Freq)ᶜ : Set Freq), ‖(pathExtend y r₀).hat k.1‖ := by
            rw [← tsum_mul_left]
            refine Summable.tsum_le_tsum (fun k => ?_) (hsumm_sc.subtype _)
              (((pathExtend y r₀).summable_norm.subtype _).mul_left _)
            have habs : |sc k.1 r - sc k.1 r₀| ≤ 2 * C := by
              rw [abs_le]; constructor <;> linarith [(hsc_le k.1 r).1, (hsc_le k.1 r).2, (hsc_le k.1 r₀).1, (hsc_le k.1 r₀).2]
            exact mul_le_mul_of_nonneg_right habs (norm_nonneg _)
          have hT_lt : 2 * C * ∑' k : ((S : Set Freq)ᶜ : Set Freq), ‖(pathExtend y r₀).hat k.1‖ < η / 4 := by
            calc 2 * C * ∑' k : ((S : Set Freq)ᶜ : Set Freq), ‖(pathExtend y r₀).hat k.1‖
                < 2 * C * (η / (8 * C)) := mul_lt_mul_of_pos_left hS (by positivity)
              _ = η / 4 := by field_simp [hC_pos.ne']; ring
          linarith
        linarith
      obtain ⟨δ_w, hδ_w, hw_bd⟩ := Metric.continuousWithinAt_iff.mp hw_cont ε hε
      let δ_lim : ℝ := min δ_w (min (r₀ / 2) (h_G / 2))
      have hδ_lim : 0 < δ_lim := lt_min hδ_w (lt_min (by linarith) (by linarith))
      refine ⟨δ_lim, hδ_lim, fun t ht hlt => ?_⟩
      have hr_ge : r₀ / 2 ≤ t - s := by
        have : |t - t₀| < r₀ / 2 := lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_left _ _))
        rw [abs_lt] at this; dsimp [r₀] at *; linarith
      have hr_le : t - s ≤ d := by
        refine le_min ?_ (sub_le_sub_right ht.2 s)
        have h1 : |t - t₀| < h_G / 2 := lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (min_le_right _ _))
        rw [abs_lt] at h1
        have h2 : t₀ - s ≤ h_G / 2 := by dsimp [s]; linarith [le_max_right (0 : ℝ) (t₀ - h_G / 2)]
        linarith
      have hr_mem : t - s ∈ Set.Icc 0 d := ⟨by linarith, hr_le⟩
      have hdist_eq : smoothDist m (u_sm t) (u_sm t₀) = ‖wFun (t - s) - wFun r₀‖ := by
        unfold smoothDist
        change _ = ∑' k : Freq, ‖(wFun (t - s)).hat k - (wFun r₀).hat k‖
        congr 1; funext k
        have h1 : (u_sm t).hat k = (u t).hat k := congrArg (fun v : WienerField => v.hat k) (hu_sm_eq t ht)
        have h0 : (u_sm t₀).hat k = (u t₀).hat k := congrArg (fun v : WienerField => v.hat k) (hu_sm_eq t₀ ht₀)
        have hyt := (hy (t - s) hr_mem).2 k
        have hyt0 := (hy r₀ hr0_mem).2 k
        simp only [sub_add_cancel, r₀] at hyt hyt0
        have hm1 : max (r₀ / 2) (t - s) = t - s := max_eq_right hr_ge
        have hm0 : max (r₀ / 2) r₀ = r₀ := max_eq_right (by linarith)
        have hw1 : (wFun (t - s)).hat k = (((1 + freqNorm k) ^ m : ℝ) : ℂ) • (u t).hat k := by
          change (((1 + freqNorm k) ^ m * Real.exp (-(2 * Real.pi * Real.sqrt (max (r₀ / 2) (t - s)) * freqNorm k)) : ℝ) : ℂ) •
            (pathExtend y (t - s)).hat k = _
          rw [hm1, hyt, smul_smul, ← Complex.ofReal_mul, mul_assoc, ← Real.exp_add]
          have : -(2 * Real.pi * Real.sqrt (t - s) * freqNorm k) + 2 * Real.pi * Real.sqrt (t - s) * freqNorm k = 0 := by ring
          rw [this, Real.exp_zero, mul_one]
        have hw0 : (wFun r₀).hat k = (((1 + freqNorm k) ^ m : ℝ) : ℂ) • (u t₀).hat k := by
          change (((1 + freqNorm k) ^ m * Real.exp (-(2 * Real.pi * Real.sqrt (max (r₀ / 2) r₀) * freqNorm k)) : ℝ) : ℂ) •
            (pathExtend y r₀).hat k = _
          rw [hm0, show (pathExtend y r₀).hat k = (Real.exp (2 * Real.pi * Real.sqrt r₀ * freqNorm k) : ℂ) • (u t₀).hat k from hyt0,
            smul_smul, ← Complex.ofReal_mul, mul_assoc, ← Real.exp_add]
          have : -(2 * Real.pi * Real.sqrt r₀ * freqNorm k) + 2 * Real.pi * Real.sqrt r₀ * freqNorm k = 0 := by ring
          rw [this, Real.exp_zero, mul_one]
        rw [h1, h0, hw1, hw0, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (one_add_freqNorm_pow_pos m k)]
      rw [hdist_eq]
      have hsub_dist : dist (t - s) r₀ < δ_w := by
        rw [Real.dist_eq]
        have : (t - s) - r₀ = t - t₀ := by dsimp [r₀]; ring
        rw [this]
        exact lt_of_lt_of_le hlt (min_le_left _ _)
      exact hw_bd hr_mem hsub_dist

/-- **Section 3.1 Main Theorem (`thm_3_1_smooth_mild_equivalence`)**:
Local smooth existence, unique smooth lift & strict extension past `[0, T]` of every Wiener mild
solution from smooth data, summable `H¹` endpoint regularity, and uniqueness of smooth solutions. -/
theorem thm_3_1_smooth_mild_equivalence_proof (u0 : SmoothField) :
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
  have hpart2 : ∀ (T : ℝ) (u : ℝ → WienerField), IsMildSolOn u0.toWienerField T u →
      ∃ (δ : ℝ) (u_sm : ℝ → SmoothField),
        0 < δ ∧
        IsSmoothSolOn u0 (T + δ) u_sm ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T, (u_sm t).toWienerField = u t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) T,
          Summable (fun k : Freq => (1 + (2 * Real.pi * freqNorm k) ^ 2) * ‖(u_sm t).hat k‖ ^ 2)) ∧
        ENNReal.ofReal T < lifespan u0 := by
    intro T u hu
    obtain ⟨δ, u_ext, hδ_pos, hu_ext, hu_eq⟩ := mild_sol_extend hu
    obtain ⟨u_sm, hsm, hsm_eq⟩ := smooth_lift_of_mild hu_ext
    refine ⟨δ, u_sm, hδ_pos, hsm,
      fun t ht => (hsm_eq t ⟨ht.1, by linarith [ht.2]⟩).trans (hu_eq t ht),
      fun t _ => h1_summable_of_smooth (u_sm t), ?_⟩
    have hlt : ENNReal.ofReal T < ENNReal.ofReal (T + δ) :=
      ENNReal.ofReal_lt_ofReal_iff (by linarith [hu.1]) |>.mpr (by linarith)
    have hle : ENNReal.ofReal (T + δ) ≤ lifespan u0 := by
      unfold lifespan
      exact le_iSup₂_of_le (T + δ) ⟨u_sm, hsm⟩ (le_refl _)
    exact lt_of_lt_of_le hlt hle
  refine ⟨?_, hpart2, ?_⟩
  · -- 0 < lifespan u0: apply part 2 at T = 0!
    have htriv : IsMildSolOn u0.toWienerField 0 (fun _ => u0.toWienerField) :=
      isMildSolOn_of_continuousOn (le_refl 0) continuousOn_const (fun t ht k => by
        have ht0 : t = 0 := le_antisymm ht.2 ht.1; subst ht0; simp [heatHat, duhamelHat])
    obtain ⟨_, _, _, _, _, _, hlt⟩ := hpart2 0 _ htriv
    simpa using hlt
  · -- Uniqueness of smooth solutions
    intro T u₁ u₂ h1 h2 t ht
    have huniq := mild_sol_unique h1.1 h2.1 t ht
    apply SmoothField.ext; intro k
    exact congrArg (fun v : WienerField => v.hat k) huniq

/-- Semigroup concatenation of smooth solutions on `[0, s]` and `[0, r]`. -/
theorem smooth_sol_concat {u0 : SmoothField} {s r : ℝ} {u₁ u₂ : ℝ → SmoothField}
    (hu₁ : IsSmoothSolOn u0 s u₁) (hu₂ : IsSmoothSolOn (u₁ s) r u₂) :
    ∃ u : ℝ → SmoothField,
      IsSmoothSolOn u0 (s + r) u ∧
      (∀ t ∈ Set.Icc (0 : ℝ) s, u t = u₁ t) ∧
      (∀ t ∈ Set.Icc s (s + r), u t = u₂ (t - s)) := by
  have hm := mild_sol_concat hu₁.1 hu₂.1
  obtain ⟨u_sm, hsm, hsm_eq⟩ := smooth_lift_of_mild hm
  refine ⟨u_sm, hsm, ?_, ?_⟩
  · intro t ht
    apply SmoothField.ext; intro k
    have h1 := hsm_eq t ⟨ht.1, by linarith [ht.2, hu₂.1.1]⟩
    simp only [ht.2, ↓reduceIte] at h1
    exact congrArg (fun v : WienerField => v.hat k) h1
  · intro t ht
    apply SmoothField.ext; intro k
    have h1 := hsm_eq t ⟨by linarith [hu₁.1.1, ht.1], ht.2⟩
    by_cases hts : t ≤ s
    · have hteq : t = s := le_antisymm hts ht.1
      subst hteq
      simp only [le_refl, ↓reduceIte, sub_self] at h1 ⊢
      have h0 : (u₂ 0).toWienerField = (u₁ t).toWienerField := mild_sol_zero hu₂.1
      exact congrArg (fun v : WienerField => v.hat k) (h1.trans h0.symm)
    · simp only [hts, ↓reduceIte] at h1
      exact congrArg (fun v : WienerField => v.hat k) h1

/-- Blow-up lifespan criterion: if `u0 : SmoothField` has smooth solutions on `[0, t]` for all
`t ∈ [s, T)` (with `0 < s < T`) whose gradient `L²` norm satisfies `c (T - t)^{-1/4} ≤ ‖∇u(t)‖₂`
for some `c > 0`, then `lifespan u0 = ENNReal.ofReal T`. -/
theorem lifespan_eq_of_blowup_rate {u0 : SmoothField} {s T c : ℝ}
    (hs_pos : 0 < s) (hs_lt : s < T) (hc : 0 < c)
    (hsol : ∀ t ∈ Set.Ico s T, ∃ u : ℝ → SmoothField, IsSmoothSolOn u0 t u ∧
      c * (T - t) ^ (-(1 / 4 : ℝ)) ≤ gradL2Norm (u t).toRawSolenoidalField) :
    lifespan u0 = ENNReal.ofReal T := by
  apply le_antisymm
  · -- lifespan u0 ≤ ENNReal.ofReal T
    unfold lifespan
    refine iSup₂_le (fun T' hT' => ?_)
    obtain ⟨u', hu'⟩ := hT'
    by_contra hnot
    have hlt_enn : ENNReal.ofReal T < ENNReal.ofReal T' := not_le.mp hnot
    have hT_lt_T' : T < T' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).mp hlt_enn
    -- On [0, T], `t ↦ polyScale 1 (u' t)` is continuous, hence bounded by some M!
    have hcont1 : ContinuousOn (fun t => polyScale 1 (u' t)) (Set.Icc 0 T) := by
      intro t₀ ht₀
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hbd⟩ := hu'.2 1 t₀ ⟨ht₀.1, ht₀.2.trans hT_lt_T'.le⟩ ε hε
      refine ⟨δ, hδ, fun t ht hlt => ?_⟩
      have h1 := hbd t ⟨ht.1, ht.2.trans hT_lt_T'.le⟩ (by simpa [Real.dist_eq] using hlt)
      change ∑' k : Freq, ‖(polyScale 1 (u' t)).hat k - (polyScale 1 (u' t₀)).hat k‖ < ε
      have heq : (∑' k : Freq, ‖(polyScale 1 (u' t)).hat k - (polyScale 1 (u' t₀)).hat k‖) =
          smoothDist 1 (u' t) (u' t₀) := by
        unfold smoothDist; congr 1; funext k
        change ‖(((1 + freqNorm k) ^ 1 : ℝ) : ℂ) • (u' t).hat k -
            (((1 + freqNorm k) ^ 1 : ℝ) : ℂ) • (u' t₀).hat k‖ = _
        rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_add_freqNorm_pow_pos 1 k)]
      rwa [heq]
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont1
    let Mpos : ℝ := max M 0 + 1
    have hMpos : 0 < Mpos := by dsimp [Mpos]; positivity
    have hgrad_bd : ∀ t ∈ Set.Icc (0 : ℝ) T, gradL2Norm (u' t).toRawSolenoidalField ≤ (1 + 2 * Real.pi) * Mpos := by
      intro t ht
      have h1 : gradL2Norm (u' t).toRawSolenoidalField ≤ h1Norm (u' t).toRawSolenoidalField := by
        unfold gradL2Norm gradL2Sq h1Norm
        apply Real.sqrt_le_sqrt
        refine Summable.tsum_le_tsum (fun k => ?_) ?_ (h1_summable_of_smooth (u' t))
        · nlinarith [sq_nonneg ‖(u' t).hat k‖]
        · exact (h1_summable_of_smooth (u' t)).of_nonneg_of_le
            (fun k => mul_nonneg (sq_nonneg _) (sq_nonneg _))
            (fun k => by nlinarith [sq_nonneg ‖(u' t).hat k‖])
      have h2 : h1Norm (u' t).toRawSolenoidalField ≤ (1 + 2 * Real.pi) * ‖polyScale 1 (u' t)‖ := by
        let z0 : SmoothField := { toWienerField := 0, rapid_decay := fun _ => by simp [summable_zero] }
        have hd := h1Dist_le_const_mul_smoothDist_one (u' t) z0
        have heq1 : h1Dist (u' t).toRawSolenoidalField z0.toRawSolenoidalField =
            h1Norm (u' t).toRawSolenoidalField := by
          unfold h1Dist h1Norm; congr 1; congr 1; funext k; simp [z0]
        have heq2 : smoothDist 1 (u' t) z0 = ‖polyScale 1 (u' t)‖ := by
          unfold smoothDist; change _ = ∑' k : Freq, ‖(polyScale 1 (u' t)).hat k‖
          congr 1; funext k
          change _ = ‖(((1 + freqNorm k) ^ 1 : ℝ) : ℂ) • (u' t).hat k‖
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_add_freqNorm_pow_pos 1 k)]
          simp [z0]
        rwa [heq1, heq2] at hd
      have h3 : ‖polyScale 1 (u' t)‖ ≤ Mpos := by
        have := hM t ht; dsimp [Mpos]; linarith [le_max_left M 0]
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
    -- Pick t ∈ [s, T) so close to T that c (T - t)^{-1/4} > (1 + 2π) Mpos!
    let B_val : ℝ := (1 + 2 * Real.pi) * Mpos + 1
    have hB_val : 0 < B_val := by positivity
    let δ : ℝ := min ((T - s) / 2) ((c / B_val) ^ 4)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
    let t : ℝ := T - δ
    have ht_mem : t ∈ Set.Ico s T := ⟨by dsimp [t]; linarith [min_le_left ((T - s) / 2) ((c / B_val) ^ 4)],
      by dsimp [t]; linarith⟩
    obtain ⟨u, hu, hlow⟩ := hsol t ht_mem
    have huniq := mild_sol_unique hu.1 (mild_sol_restrict hu'.1 (by linarith [ht_mem.1]) (ht_mem.2.le.trans hT_lt_T'.le))
      t ⟨by linarith [ht_mem.1], le_refl t⟩
    have hgrad_eq : gradL2Norm (u t).toRawSolenoidalField = gradL2Norm (u' t).toRawSolenoidalField := by
      unfold gradL2Norm gradL2Sq; congr 1; congr 1; funext k
      rw [show (u t).hat k = (u' t).hat k from congrArg (fun v : WienerField => v.hat k) huniq]
    have hup := hgrad_bd t ⟨by linarith [ht_mem.1], ht_mem.2.le⟩
    rw [hgrad_eq] at hlow
    have hTt : T - t = δ := by dsimp [t]; ring
    rw [hTt] at hlow
    have hpow_ge : B_val ≤ c * δ ^ (-(1 / 4 : ℝ)) := by
      have hδ_le : δ ≤ (c / B_val) ^ 4 := min_le_right _ _
      have hr : δ ^ ((1 : ℝ) / 4) ≤ c / B_val := by
        have h1 := Real.rpow_le_rpow hδ_pos.le hδ_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast (c / B_val) 4, ← Real.rpow_mul (div_nonneg hc.le hB_val.le)] at h1
        norm_num at h1; exact h1
      rw [Real.rpow_neg hδ_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hδ_pos _)]
      have h2 := mul_le_mul_of_nonneg_left hr hB_val.le
      rw [mul_div_cancel₀ c hB_val.ne'] at h2
      linarith
    linarith
  · -- ENNReal.ofReal T ≤ lifespan u0: since for every t ∈ [s, T), ENNReal.ofReal t ≤ lifespan u0!
    by_contra hlt_not
    have hlt : lifespan u0 < ENNReal.ofReal T := not_le.mp hlt_not
    have hfin : lifespan u0 ≠ ⊤ := ne_top_of_lt hlt
    have htoReal : (lifespan u0).toReal < T :=
      (ENNReal.toReal_lt_of_lt_ofReal hlt)
    let t : ℝ := max s (((lifespan u0).toReal + T) / 2)
    have ht_mem : t ∈ Set.Ico s T := ⟨le_max_left _ _, max_lt hs_lt (by linarith)⟩
    obtain ⟨u, hu, _⟩ := hsol t ht_mem
    have hle : ENNReal.ofReal t ≤ lifespan u0 := by
      unfold lifespan
      exact le_iSup₂_of_le t ⟨u, hu⟩ (le_refl _)
    have ht_le : t ≤ (lifespan u0).toReal := by
      rw [← ENNReal.ofReal_le_iff_le_toReal hfin]
      exact hle
    have : ((lifespan u0).toReal + T) / 2 ≤ t := le_max_right _ _
    linarith

end CriticalBesovNS

