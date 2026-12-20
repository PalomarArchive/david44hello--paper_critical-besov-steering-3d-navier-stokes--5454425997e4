-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalBesovNS.Proofs.SmoothFlow
public import CriticalBesovNS.Proofs.SequenceNorms
public import CriticalBesovNS.Proofs.Landing

@[expose] public section

namespace CriticalBesovNS

open scoped BigOperators
open Filter Topology

/-! ## Section 4.2: Prescribed Short Smooth Lifespan (`thm_1_1b_*`) from Steering + Lemma 4.1 + Brouwer -/

/-- Smooth sum of two `SmoothField`s. -/
noncomputable def smoothAdd (u v : SmoothField) : SmoothField where
  toWienerField := u.toWienerField + v.toWienerField
  rapid_decay := fun m =>
    ((u.rapid_decay m).add (v.rapid_decay m)).of_nonneg_of_le
      (fun k => mul_nonneg (one_add_freqNorm_pow_pos m k).le (norm_nonneg _))
      (fun k => by
        have htri := norm_add_le (u.hat k) (v.hat k)
        have hp := (one_add_freqNorm_pow_pos m k).le
        change (1 + freqNorm k) ^ m * ‖u.hat k + v.hat k‖ ≤
          (1 + freqNorm k) ^ m * ‖u.hat k‖ + (1 + freqNorm k) ^ m * ‖v.hat k‖
        nlinarith)

/-- Smooth difference of two `SmoothField`s. -/
noncomputable def smoothSub (u v : SmoothField) : SmoothField where
  toWienerField := u.toWienerField - v.toWienerField
  rapid_decay := fun m =>
    ((u.rapid_decay m).add (v.rapid_decay m)).of_nonneg_of_le
      (fun k => mul_nonneg (one_add_freqNorm_pow_pos m k).le (norm_nonneg _))
      (fun k => by
        have htri := norm_sub_le (u.hat k) (v.hat k)
        have hp := (one_add_freqNorm_pow_pos m k).le
        change (1 + freqNorm k) ^ m * ‖u.hat k - v.hat k‖ ≤
          (1 + freqNorm k) ^ m * ‖u.hat k‖ + (1 + freqNorm k) ^ m * ‖v.hat k‖
        nlinarith)

lemma gradL2Norm_le_h1Norm (v : SmoothField) :
    gradL2Norm v.toRawSolenoidalField ≤ h1Norm v.toRawSolenoidalField := by
  unfold gradL2Norm gradL2Sq h1Norm
  apply Real.sqrt_le_sqrt
  refine Summable.tsum_le_tsum (fun k => ?_) ?_ (h1_summable_of_smooth v)
  · nlinarith [sq_nonneg ‖v.hat k‖]
  · exact (h1_summable_of_smooth v).of_nonneg_of_le
      (fun k => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun k => by nlinarith [sq_nonneg ‖v.hat k‖])

lemma gradL2Norm_smoothSub_eq_h1Dist_le (u v : SmoothField) :
    gradL2Norm (smoothSub u v).toRawSolenoidalField ≤
      h1Dist u.toRawSolenoidalField v.toRawSolenoidalField := by
  have h := gradL2Norm_le_h1Norm (smoothSub u v)
  have heq : h1Norm (smoothSub u v).toRawSolenoidalField =
      h1Dist u.toRawSolenoidalField v.toRawSolenoidalField := by
    unfold h1Norm h1Dist; rfl
  rwa [heq] at h

/-- Continuity in `H¹` at positive time `s > 0` for a smooth-continuous family of solutions
existing on `[0, s]`: uses `mild_sol_continuous_dep` up to `s - δ` and `local_gevrey_exists_and_lip`
on `[s - δ, s]`. -/
lemma endpoint_h1_continuous_of_smooth_family
    {Λ : Type*} [TopologicalSpace Λ]
    {s : ℝ} (hs_pos : 0 < s)
    {u0 : Λ → SmoothField} (hu0_cont : IsSmoothContinuous u0)
    {u_sol : Λ → ℝ → SmoothField}
    (hu_sol : ∀ lam : Λ, IsSmoothSolOn (u0 lam) s (u_sol lam))
    (lam₀ : Λ) (ε : ℝ) (hε : 0 < ε) :
    ∃ U ∈ nhds lam₀, ∀ lam ∈ U,
      h1Dist (u_sol lam s).toRawSolenoidalField (u_sol lam₀ s).toRawSolenoidalField < ε := by
  have hcont0 := continuousOn_of_isMildSolOn (hu_sol lam₀).1
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont0
  let B : ℝ := max Mu 0 + 1
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hu0_bd : ∀ t ∈ Set.Icc 0 s, ‖(u_sol lam₀ t).toWienerField‖ ≤ B := fun t ht => by
    have := hMu t ht; dsimp [B]; linarith [le_max_left Mu 0]
  -- Choose short Gevrey smoothing step `δ ∈ (0, s / 2]` for radius `R_G = 2 e^{1/4} (B + 1)`
  let R_G : ℝ := 2 * Real.exp (1 / 4) * (B + 1)
  have hRG_pos : 0 < R_G := by dsimp [R_G]; positivity
  let δ : ℝ := min (s / 2) ((1 / (8 * R_G)) ^ 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ_le_s : δ ≤ s := (min_le_left _ _).trans (by linarith)
  have hsmall_G : 8 * Real.sqrt δ * R_G ≤ 1 := by
    have h1 : Real.sqrt δ ≤ 1 / (8 * R_G) := by
      have := Real.sqrt_le_sqrt (min_le_right (s / 2) ((1 / (8 * R_G)) ^ 2))
      rwa [Real.sqrt_sq (by positivity)] at this
    have hcoef : 0 < 8 * R_G := by positivity
    calc 8 * Real.sqrt δ * R_G = (8 * R_G) * Real.sqrt δ := by ring
      _ ≤ (8 * R_G) * (1 / (8 * R_G)) := mul_le_mul_of_nonneg_left h1 hcoef.le
      _ = 1 := mul_one_div_cancel hcoef.ne'
  -- Bound `h1Dist` at `t = δ` by Gevrey norm `(1 + 1 / √δ) * ‖y₁ δ - y₂ δ‖`:
  let C_h1 : ℝ := (1 + 1 / Real.sqrt δ) * (2 * Real.exp (1 / 4))
  have hCh1_pos : 0 < C_h1 := by
    have : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
    dsimp [C_h1]; positivity
  let η : ℝ := min (1 : ℝ) (ε / C_h1)
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hε hCh1_pos)
  -- Continuous dependence in `A` on `[0, s - δ]` with target error `η`:
  obtain ⟨δ_init, hδ_init, hdep⟩ := mild_sol_continuous_dep hB_pos.le (sub_nonneg.mpr hδ_le_s) hη_pos
  -- Smooth continuity `m = 0` of `u0` at `lam₀` gives `‖u0 lam - u0 lam₀‖_A < δ_init`:
  obtain ⟨U, hU_nhds, hU_bd⟩ := hu0_cont 0 lam₀ δ_init hδ_init
  refine ⟨U, hU_nhds, fun lam hlam => ?_⟩
  have hinit_lt : ‖(u0 lam).toWienerField - (u0 lam₀).toWienerField‖ < δ_init := by
    have h1 := hU_bd lam hlam
    have heq : smoothDist 0 (u0 lam) (u0 lam₀) = ‖(u0 lam).toWienerField - (u0 lam₀).toWienerField‖ := by
      unfold smoothDist; change _ = ∑' k : Freq, ‖(u0 lam).hat k - (u0 lam₀).hat k‖
      simp
    rwa [heq] at h1
  have hu0_rest : IsMildSolOn (u0 lam₀).toWienerField (s - δ) (fun t => (u_sol lam₀ t).toWienerField) :=
    mild_sol_restrict (hu_sol lam₀).1 (sub_nonneg.mpr hδ_le_s) (by linarith)
  obtain ⟨v, hv_sol, hv_err⟩ := hdep hu0_rest
    (fun t ht => hu0_bd t ⟨ht.1, by linarith [ht.2]⟩) hinit_lt
  have huniq_lam := mild_sol_unique hv_sol
    (mild_sol_restrict (hu_sol lam).1 (sub_nonneg.mpr hδ_le_s) (by linarith))
  have hmid_err : ‖(u_sol lam (s - δ)).toWienerField - (u_sol lam₀ (s - δ)).toWienerField‖ < η := by
    have h1 := hv_err (s - δ) ⟨sub_nonneg.mpr hδ_le_s, le_refl _⟩
    have h2 := huniq_lam (s - δ) ⟨sub_nonneg.mpr hδ_le_s, le_refl _⟩
    rwa [h2] at h1
  -- Now run Gevrey contraction on `[0, δ]` from both `u_sol lam (s - δ)` and `u_sol lam₀ (s - δ)`!
  have hw0_le : Real.exp (1 / 4) * ‖(u_sol lam₀ (s - δ)).toWienerField‖ ≤ R_G / 2 := by
    have h1 := hu0_bd (s - δ) ⟨sub_nonneg.mpr hδ_le_s, by linarith⟩
    dsimp [R_G]; nlinarith [Real.exp_pos (1 / 4)]
  have hw1_le : Real.exp (1 / 4) * ‖(u_sol lam (s - δ)).toWienerField‖ ≤ R_G / 2 := by
    have h1 := hu0_bd (s - δ) ⟨sub_nonneg.mpr hδ_le_s, by linarith⟩
    have htri := norm_sub_norm_le (u_sol lam (s - δ)).toWienerField (u_sol lam₀ (s - δ)).toWienerField
    have hlt1 : ‖(u_sol lam (s - δ)).toWienerField - (u_sol lam₀ (s - δ)).toWienerField‖ ≤ 1 :=
      le_trans hmid_err.le (min_le_left _ _)
    dsimp [R_G]; nlinarith [Real.exp_pos (1 / 4)]
  obtain ⟨y₀, hy₀_norm, hy₀_sol, hy₀_hat⟩ :=
    (local_gevrey_exists_and_lip hRG_pos hδ_pos.le hsmall_G).1 (u_sol lam₀ (s - δ)).toWienerField hw0_le
  obtain ⟨y₁, hy₁_norm, hy₁_sol, hy₁_hat⟩ :=
    (local_gevrey_exists_and_lip hRG_pos hδ_pos.le hsmall_G).1 (u_sol lam (s - δ)).toWienerField hw1_le
  have hlip := (local_gevrey_exists_and_lip hRG_pos hδ_pos.le hsmall_G).2 hy₁_norm hy₀_norm hy₁_sol hy₀_sol
  have hs_shift0 : IsMildSolOn (u_sol lam₀ (s - δ)).toWienerField δ
      (fun r => (u_sol lam₀ (r + (s - δ))).toWienerField) := by
    have := mild_sol_shift (hu_sol lam₀).1 ⟨sub_nonneg.mpr hδ_le_s, by linarith⟩
    have heq : s - (s - δ) = δ := by ring
    rwa [heq] at this
  have hs_shift1 : IsMildSolOn (u_sol lam (s - δ)).toWienerField δ
      (fun r => (u_sol lam (r + (s - δ))).toWienerField) := by
    have := mild_sol_shift (hu_sol lam).1 ⟨sub_nonneg.mpr hδ_le_s, by linarith⟩
    have heq : s - (s - δ) = δ := by ring
    rwa [heq] at this
  have hu0_eq : gevreyUnscale δ (pathExtend y₀ δ) = (u_sol lam₀ s).toWienerField := by
    have := mild_sol_unique hy₀_sol hs_shift0 δ ⟨hδ_pos.le, le_refl δ⟩
    simpa [add_sub_cancel] using this
  have hu1_eq : gevreyUnscale δ (pathExtend y₁ δ) = (u_sol lam s).toWienerField := by
    have := mild_sol_unique hy₁_sol hs_shift1 δ ⟨hδ_pos.le, le_refl δ⟩
    simpa [add_sub_cancel] using this
  -- Bound `h1Dist (u_sol lam s) (u_sol lam₀ s) ≤ (1 + 1 / √δ) * ‖y₁ δ - y₀ δ‖`:
  have hh1_le : h1Dist (u_sol lam s).toRawSolenoidalField (u_sol lam₀ s).toRawSolenoidalField ≤
      (1 + 1 / Real.sqrt δ) * ‖pathExtend y₁ δ - pathExtend y₀ δ‖ := by
    have hsq_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
    unfold h1Dist
    rw [Real.sqrt_le_iff]
    refine ⟨mul_nonneg (by positivity) (norm_nonneg _), ?_⟩
    have hsum_le : ∀ S : Finset Freq,
        ∑ k ∈ S, (1 + (2 * Real.pi * freqNorm k) ^ 2) * ‖(u_sol lam s).hat k - (u_sol lam₀ s).hat k‖ ^ 2 ≤
          ((1 + 1 / Real.sqrt δ) * ‖pathExtend y₁ δ - pathExtend y₀ δ‖) ^ 2 := by
      intro S
      have hterm : ∀ k : Freq,
          (1 + (2 * Real.pi * freqNorm k) ^ 2) * ‖(u_sol lam s).hat k - (u_sol lam₀ s).hat k‖ ^ 2 ≤
            ((1 + 1 / Real.sqrt δ) * ‖(pathExtend y₁ δ - pathExtend y₀ δ).hat k‖) ^ 2 := by
        intro k
        have hhat1 := hy₁_hat δ ⟨hδ_pos.le, le_refl δ⟩ k
        have hhat0 := hy₀_hat δ ⟨hδ_pos.le, le_refl δ⟩ k
        rw [hu1_eq] at hhat1; rw [hu0_eq] at hhat0
        have hdiff_k : ‖(pathExtend y₁ δ - pathExtend y₀ δ).hat k‖ =
            Real.exp (2 * Real.pi * Real.sqrt δ * freqNorm k) *
              ‖(u_sol lam s).hat k - (u_sol lam₀ s).hat k‖ := by
          change ‖(pathExtend y₁ δ).hat k - (pathExtend y₀ δ).hat k‖ = _
          rw [hhat1, hhat0, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _)]
        have hx_nn : 0 ≤ 2 * Real.pi * Real.sqrt δ * freqNorm k :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hsq_pos.le) (freqNorm_nonneg k)
        have h1_le_exp : 1 ≤ Real.exp (2 * Real.pi * Real.sqrt δ * freqNorm k) := Real.one_le_exp hx_nn
        have hx_le_exp : 2 * Real.pi * Real.sqrt δ * freqNorm k ≤
            Real.exp (2 * Real.pi * Real.sqrt δ * freqNorm k) := by
          linarith [Real.add_one_le_exp (2 * Real.pi * Real.sqrt δ * freqNorm k)]
        have h2pi_le : 2 * Real.pi * freqNorm k ≤
            (1 / Real.sqrt δ) * Real.exp (2 * Real.pi * Real.sqrt δ * freqNorm k) := by
          rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hsq_pos]
          linarith
        have hsq_coef : 1 + (2 * Real.pi * freqNorm k) ^ 2 ≤
            ((1 + 1 / Real.sqrt δ) * Real.exp (2 * Real.pi * Real.sqrt δ * freqNorm k)) ^ 2 := by
          have hA : 0 ≤ 1 := zero_le_one
          have hB : 0 ≤ 2 * Real.pi * freqNorm k :=
            mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (freqNorm_nonneg k)
          have hsum_AB : 1 + 2 * Real.pi * freqNorm k ≤
              (1 + 1 / Real.sqrt δ) * Real.exp (2 * Real.pi * Real.sqrt δ * freqNorm k) := by
            linarith
          have hsq1 : 1 + (2 * Real.pi * freqNorm k) ^ 2 ≤ (1 + 2 * Real.pi * freqNorm k) ^ 2 := by
            nlinarith
          exact hsq1.trans (pow_le_pow_left₀ (by linarith) hsum_AB 2)
        rw [hdiff_k]
        calc (1 + (2 * Real.pi * freqNorm k) ^ 2) * ‖(u_sol lam s).hat k - (u_sol lam₀ s).hat k‖ ^ 2
            ≤ ((1 + 1 / Real.sqrt δ) * Real.exp (2 * Real.pi * Real.sqrt δ * freqNorm k)) ^ 2 *
              ‖(u_sol lam s).hat k - (u_sol lam₀ s).hat k‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hsq_coef (sq_nonneg _)
          _ = ((1 + 1 / Real.sqrt δ) * (Real.exp (2 * Real.pi * Real.sqrt δ * freqNorm k) *
              ‖(u_sol lam s).hat k - (u_sol lam₀ s).hat k‖)) ^ 2 := by ring
      have hsq_sum : ∀ {ι : Type} (T : Finset ι) (a : ι → ℝ), (∀ i ∈ T, 0 ≤ a i) →
          ∑ i ∈ T, (a i) ^ 2 ≤ (∑ i ∈ T, a i) ^ 2 := by
        intro ι T a ha
        induction T using Finset.cons_induction with
        | empty => simp
        | cons x s hx ih =>
          rw [Finset.sum_cons, Finset.sum_cons, add_sq]
          have hx0 : 0 ≤ a x := ha x (Finset.mem_cons_self x s)
          have hs0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg (fun i hi => ha i (Finset.mem_cons_of_mem hi))
          nlinarith [ih (fun i hi => ha i (Finset.mem_cons_of_mem hi)), mul_nonneg hx0 hs0]
      calc ∑ k ∈ S, (1 + (2 * Real.pi * freqNorm k) ^ 2) * ‖(u_sol lam s).hat k - (u_sol lam₀ s).hat k‖ ^ 2
          ≤ ∑ k ∈ S, ((1 + 1 / Real.sqrt δ) * ‖(pathExtend y₁ δ - pathExtend y₀ δ).hat k‖) ^ 2 :=
            Finset.sum_le_sum (fun k _ => hterm k)
        _ ≤ (∑ k ∈ S, (1 + 1 / Real.sqrt δ) * ‖(pathExtend y₁ δ - pathExtend y₀ δ).hat k‖) ^ 2 :=
            hsq_sum S _ (fun k _ => mul_nonneg (by positivity) (norm_nonneg _))
        _ = ((1 + 1 / Real.sqrt δ) * ∑ k ∈ S, ‖(pathExtend y₁ δ - pathExtend y₀ δ).hat k‖) ^ 2 := by
            rw [← Finset.mul_sum]
        _ ≤ ((1 + 1 / Real.sqrt δ) * ‖pathExtend y₁ δ - pathExtend y₀ δ‖) ^ 2 := by
            apply pow_le_pow_left₀ (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
            exact mul_le_mul_of_nonneg_left
              (Summable.sum_le_tsum S (fun _ _ => norm_nonneg _)
                (pathExtend y₁ δ - pathExtend y₀ δ).summable_norm) (by positivity)
    have hsumm : Summable (fun k : Freq => (1 + (2 * Real.pi * freqNorm k) ^ 2) *
        ‖(u_sol lam s).hat k - (u_sol lam₀ s).hat k‖ ^ 2) :=
      summable_of_sum_le (fun k => mul_nonneg (by positivity) (sq_nonneg _)) hsum_le
    exact hsumm.tsum_le_of_sum_le hsum_le
  have hy_pt : ‖pathExtend y₁ δ - pathExtend y₀ δ‖ ≤ ‖y₁ - y₀‖ := by
    rw [pathExtend_apply y₁ ⟨hδ_pos.le, le_refl δ⟩, pathExtend_apply y₀ ⟨hδ_pos.le, le_refl δ⟩]
    exact norm_eval_le_pathNorm (y₁ - y₀) ⟨δ, ⟨hδ_pos.le, le_refl δ⟩⟩
  calc h1Dist (u_sol lam s).toRawSolenoidalField (u_sol lam₀ s).toRawSolenoidalField
      ≤ (1 + 1 / Real.sqrt δ) * ‖pathExtend y₁ δ - pathExtend y₀ δ‖ := hh1_le
    _ ≤ (1 + 1 / Real.sqrt δ) * ‖y₁ - y₀‖ := mul_le_mul_of_nonneg_left hy_pt (by positivity)
    _ ≤ (1 + 1 / Real.sqrt δ) * (2 * Real.exp (1 / 4) *
          ‖(u_sol lam (s - δ)).toWienerField - (u_sol lam₀ (s - δ)).toWienerField‖) :=
        mul_le_mul_of_nonneg_left hlip (by positivity)
    _ = C_h1 * ‖(u_sol lam (s - δ)).toWienerField - (u_sol lam₀ (s - δ)).toWienerField‖ := by dsimp [C_h1]; ring
    _ < C_h1 * η := mul_lt_mul_of_pos_left hmid_err hCh1_pos
    _ ≤ C_h1 * (ε / C_h1) := mul_le_mul_of_nonneg_left (min_le_right _ _) hCh1_pos.le
    _ = ε := mul_div_cancel₀ ε hCh1_pos.ne'

/-- Hypothesis-parametrized proof of **Section 4.2 / Theorem 1.1(b) (symmetric norm)** given
uniform polynomial steering (`thm_1_2_uniform_steering_symm_and_mean`). -/
theorem thm_1_1b_prescribed_lifespan_symm_of
    (hSteer : ∀ (P : DyadicPartition) (X : SymmetricSeqNorm), ¬ ControlsL2 X →
      ∀ (b : SmoothField) {Λ : Type} [MetricSpace Λ] [CompactSpace Λ]
      (V : Λ → SmoothField), IsSmoothContinuous V →
      ∀ (ε δ τ : ℝ), 0 < ε → 0 < δ → 0 < τ → ∀ (F : Finset Freq),
      ∃ (s : ℝ) (u0 : Λ → SmoothField),
        0 < s ∧ s < τ ∧ IsSmoothContinuous u0 ∧
        ∀ lam : Λ,
          IsTrigPoly (u0 lam).toRawSolenoidalField ∧
          ENNReal.ofReal s < lifespan (u0 lam) ∧
          MatchesOn F (u0 lam).toRawSolenoidalField b.toRawSolenoidalField ∧
          besovXDist P X (u0 lam).toRawSolenoidalField b.toRawSolenoidalField < ε ∧
          ∃ u : ℝ → SmoothField, IsSmoothSolOn (u0 lam) s u ∧
            h1Dist (u s).toRawSolenoidalField (V lam).toRawSolenoidalField < δ)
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
  obtain ⟨L₀, ε₀, C₀, c, C, hL₀, hε₀, hC₀, hc, hC, hland⟩ :=
    lem_4_1_continuous_correction_proof prof hAB
  have hL₀_ge_one : 1 ≤ L₀ := le_trans hAB.hL_min hL₀
  have hL₀_pos : 0 < L₀ := by linarith
  let T₀ : ℝ := L₀ ^ (-2 : ℝ)
  have hT₀_pos : 0 < T₀ := Real.rpow_pos_of_pos hL₀_pos _
  refine ⟨T₀, c, C, hT₀_pos, hc, hC, ?_⟩
  intro P X hX b ε hε F T hT_pos hT_lt
  -- Compact parameter space `Λ = I × K` where `I = [T^{-1/2}, (2/T)^{1/2}]`, `K = closedBall 0 C₀`
  let L_lo : ℝ := T ^ (-(1 / 2 : ℝ))
  let L_hi : ℝ := (2 / T) ^ ((1 : ℝ) / 2)
  have hL_lo_ge : L₀ ≤ L_lo := by
    have h1 : T < L₀ ^ (-2 : ℝ) := hT_lt
    have h2 : L₀ ^ (2 : ℝ) < T⁻¹ := by
      rw [Real.rpow_neg hL₀_pos.le] at h1
      have hpos : 0 < L₀ ^ (2 : ℝ) := Real.rpow_pos_of_pos hL₀_pos _
      rw [lt_inv_comm₀ hpos hT_pos]
      exact h1
    have h3 := Real.rpow_le_rpow (Real.rpow_pos_of_pos hL₀_pos _).le h2.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_mul hL₀_pos.le] at h3
    norm_num at h3
    have h4 : (T⁻¹) ^ ((1 : ℝ) / 2) = T ^ (-(1 / 2 : ℝ)) := by
      rw [Real.inv_rpow hT_pos.le, Real.rpow_neg hT_pos.le]
    rwa [h4] at h3
  have hI_nonempty : L_lo ≤ L_hi := by
    have h1 : T⁻¹ ≤ 2 / T := by
      rw [inv_eq_one_div, div_le_div_iff_of_pos_right hT_pos]; norm_num
    have h2 := Real.rpow_le_rpow (inv_nonneg.mpr hT_pos.le) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h3 : (T⁻¹) ^ ((1 : ℝ) / 2) = L_lo := by
      dsimp [L_lo]; rw [Real.inv_rpow hT_pos.le, Real.rpow_neg hT_pos.le]
    rwa [h3] at h2
  let I : Set ℝ := Set.Icc L_lo L_hi
  let K : Set hAB.E := Metric.closedBall (0 : hAB.E) C₀
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : hAB.E) C₀)
  -- Target family `V : (I × K) → SmoothField` via `smoothAdd (baseRescaled L) (corrRescaled L a)`
  let toLmin : I → {L : ℝ // hAB.L_min ≤ L} := fun L => ⟨L.1, le_trans hL₀ (le_trans hL_lo_ge L.2.1)⟩
  let V_full : {L : ℝ // hAB.L_min ≤ L} × hAB.E → SmoothField :=
    fun p => smoothAdd (hAB.baseRescaled p.1.1 p.1.2) (hAB.corrRescaled p.1.1 p.1.2 p.2)
  have hV_full_cont : IsSmoothContinuous V_full :=
    joint_target_smooth_continuous prof hAB hFourier V_full (fun _ _ => rfl)
  let emb : I × K → {L : ℝ // hAB.L_min ≤ L} × hAB.E := fun p => (toLmin p.1, p.2.1)
  have hemb_cont : Continuous emb :=
    ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
      (continuous_subtype_val.comp continuous_snd)
  let V : I × K → SmoothField := fun p => V_full (emb p)
  have hV_cont : IsSmoothContinuous V := by
    intro m p₀ η hη
    obtain ⟨U, hU_nhds, hU_bd⟩ := hV_full_cont m (emb p₀) η hη
    refine ⟨emb ⁻¹' U, hemb_cont.continuousAt.preimage_mem_nhds hU_nhds, fun p hp => hU_bd (emb p) hp⟩
  -- Apply polynomial uniform steering with time budget `T / 2` and `H¹` tolerance `ε₀`!
  obtain ⟨s, u0_fam, hs_pos, hs_lt, hu0_cont, hsteer_all⟩ :=
    hSteer P X hX b V hV_cont ε ε₀ (T / 2) hε hε₀ (by linarith) F
  have hs_lt_T : s < T := by linarith
  have hTs_pos : 0 < T - s := by linarith
  -- Fix `L = (T - s)^{-1/2} ∈ I`!
  let L : ℝ := (T - s) ^ (-(1 / 2 : ℝ))
  have hL_pos : 0 < L := Real.rpow_pos_of_pos hTs_pos _
  have hL_sq : L ^ (-2 : ℝ) = T - s := by
    dsimp [L]; rw [← Real.rpow_mul hTs_pos.le]; norm_num
  have hL_sq_pos : L ^ (2 : ℝ) = (T - s)⁻¹ := by
    dsimp [L]; rw [← Real.rpow_mul hTs_pos.le]; norm_num
    rw [Real.rpow_neg_one]
  have hL_mem_I : L ∈ I := by
    constructor
    · -- L_lo = T^{-1/2} ≤ (T - s)^{-1/2} = L
      dsimp [L_lo, L]
      rw [Real.rpow_neg hT_pos.le, Real.rpow_neg hTs_pos.le]
      rw [inv_le_inv₀ (Real.rpow_pos_of_pos hT_pos _) (Real.rpow_pos_of_pos hTs_pos _)]
      exact Real.rpow_le_rpow hTs_pos.le (by linarith) (by norm_num)
    · -- L = (T - s)^{-1/2} ≤ (2 / T)^{1/2} = L_hi
      dsimp [L, L_hi]
      have h1 : (T - s)⁻¹ ≤ 2 / T := by
        rw [inv_eq_one_div, div_le_div_iff₀ hTs_pos hT_pos]; linarith
      have h2 := Real.rpow_le_rpow (inv_nonneg.mpr hTs_pos.le) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have h3 : ((T - s)⁻¹) ^ ((1 : ℝ) / 2) = (T - s) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.inv_rpow hTs_pos.le, Real.rpow_neg hTs_pos.le]
      rwa [h3] at h2
  have hL_ge_L₀ : L₀ ≤ L := le_trans hL_lo_ge hL_mem_I.1
  have hL_ge_one : 1 ≤ L := le_trans hL₀_ge_one hL_ge_L₀
  have hL_ge_min : hAB.L_min ≤ L := le_trans hL₀ hL_ge_L₀
  -- Get Lemma 4.1 correction map `Γ_L` and `z_of` at `L`:
  obtain ⟨Γ_L, z_of, hΓ_bd, hΓ_lip, hU_props, hSmooth_prop⟩ := hland L hL_ge_L₀
  -- Pick the smooth solution `u_sol` on `[0, s]` for each `p : I × K`:
  choose u_sol hu_sol_is hu_sol_h1 using fun p : I × K => (hsteer_all p).2.2.2.2
  -- Define `χ_map : hAB.E → hAB.XL L` on `K`:
  let χ_sm_of : K → SmoothField := fun a =>
    smoothSub (u_sol (⟨L, hL_mem_I⟩, a) s) (V (⟨L, hL_mem_I⟩, a))
  let χ_of : K → hAB.XL L := fun a => hAB.invRescale L hL_ge_min (χ_sm_of a)
  have hχ_bd : ∀ a : K, ‖χ_of a‖ ≤ ε₀ := by
    intro a
    dsimp [χ_of]
    rw [hAB.invRescale_norm L hL_ge_min (χ_sm_of a)]
    have hL_inv : L ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hL_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hL_ge_one (by norm_num))
    have hgrad_lt : gradL2Norm (χ_sm_of a).toRawSolenoidalField < ε₀ :=
      lt_of_le_of_lt (gradL2Norm_smoothSub_eq_h1Dist_le _ _) (hu_sol_h1 (⟨L, hL_mem_I⟩, a))
    calc L ^ (-(1 / 2 : ℝ)) * gradL2Norm (χ_sm_of a).toRawSolenoidalField
        ≤ 1 * gradL2Norm (χ_sm_of a).toRawSolenoidalField :=
          mul_le_mul_of_nonneg_right hL_inv (Real.sqrt_nonneg _)
      _ = gradL2Norm (χ_sm_of a).toRawSolenoidalField := one_mul _
      _ ≤ ε₀ := hgrad_lt.le
  -- Define the self-map `F_brow : hAB.E → hAB.E` for Brouwer's fixed-point theorem:
  classical
  let F_brow : hAB.E → hAB.E := fun a =>
    if ha : a ∈ K then Γ_L (χ_of ⟨a, ha⟩) else 0
  have hF_maps : Set.MapsTo F_brow K K := by
    intro a ha
    dsimp [F_brow, K]
    rw [dif_pos ha, Metric.mem_closedBall, dist_zero_right]
    exact hΓ_bd (χ_of ⟨a, ha⟩) (hχ_bd ⟨a, ha⟩)
  -- Prove `ContinuousOn F_brow K`:
  have hF_cont : ContinuousOn F_brow K := by
    intro a₀ ha₀
    rw [Metric.continuousWithinAt_iff]
    intro η hη
    let L_lip : ℝ := 2 * hAB.C_R + 1
    have hLlip_pos : 0 < L_lip := by dsimp [L_lip]; linarith [hAB.hCR]
    -- Target tolerance for `‖χ_of a - χ_of a₀‖ < η / L_lip`:
    let η' : ℝ := η / (2 * L_lip)
    have hη'_pos : 0 < η' := div_pos hη (by linarith)
    -- (a) Continuity of `a ↦ u_sol (L, a) s` in `H¹` on `K`:
    let slice : K → I × K := fun a => (⟨L, hL_mem_I⟩, a)
    have hslice_cont : Continuous slice := continuous_const.prodMk continuous_id
    have hu0_slice : IsSmoothContinuous (fun a : K => u0_fam (slice a)) := by
      intro m b₀ r hr
      obtain ⟨U, hU_nhds, hU_bd⟩ := hu0_cont m (slice b₀) r hr
      exact ⟨slice ⁻¹' U, hslice_cont.continuousAt.preimage_mem_nhds hU_nhds, fun a ha => hU_bd (slice a) ha⟩
    obtain ⟨U₁, hU₁_nhds, hU₁_bd⟩ :=
      endpoint_h1_continuous_of_smooth_family hs_pos hu0_slice (fun a => hu_sol_is (slice a)) ⟨a₀, ha₀⟩ η' hη'_pos
    -- (b) Continuity of `a ↦ V (L, a)` in `H¹` on `K`:
    obtain ⟨U₂, hU₂_nhds, hU₂_bd⟩ := hV_cont 1 (slice ⟨a₀, ha₀⟩) (η' / (1 + 2 * Real.pi)) (by positivity)
    have hU₂_sub : slice ⁻¹' U₂ ∈ nhds (⟨a₀, ha₀⟩ : K) :=
      hslice_cont.continuousAt.preimage_mem_nhds hU₂_nhds
    have hU_inter : U₁ ∩ (slice ⁻¹' U₂) ∈ nhds (⟨a₀, ha₀⟩ : K) :=
      Filter.inter_mem hU₁_nhds hU₂_sub
    rw [Metric.mem_nhds_iff] at hU_inter
    obtain ⟨δ_a, hδ_a, hball_sub⟩ := hU_inter
    refine ⟨δ_a, hδ_a, fun a ha hlt => ?_⟩
    have ha_mem : (⟨a, ha⟩ : K) ∈ U₁ ∩ (slice ⁻¹' U₂) := hball_sub hlt
    have h1_lt : h1Dist (u_sol (slice ⟨a, ha⟩) s).toRawSolenoidalField
        (u_sol (slice ⟨a₀, ha₀⟩) s).toRawSolenoidalField < η' := hU₁_bd ⟨a, ha⟩ ha_mem.1
    have h2_lt : h1Dist (V (slice ⟨a, ha⟩)).toRawSolenoidalField
        (V (slice ⟨a₀, ha₀⟩)).toRawSolenoidalField < η' := by
      have hs1 := hU₂_bd (slice ⟨a, ha⟩) ha_mem.2
      have hd := h1Dist_le_const_mul_smoothDist_one (V (slice ⟨a, ha⟩)) (V (slice ⟨a₀, ha₀⟩))
      calc h1Dist (V (slice ⟨a, ha⟩)).toRawSolenoidalField (V (slice ⟨a₀, ha₀⟩)).toRawSolenoidalField
          ≤ (1 + 2 * Real.pi) * smoothDist 1 (V (slice ⟨a, ha⟩)) (V (slice ⟨a₀, ha₀⟩)) := hd
        _ < (1 + 2 * Real.pi) * (η' / (1 + 2 * Real.pi)) := mul_lt_mul_of_pos_left hs1 (by positivity)
        _ = η' := mul_div_cancel₀ η' (by positivity)
    -- Bound `‖χ_of ⟨a, ha⟩ - χ_of ⟨a₀, ha₀⟩‖ ≤ gradL2Norm(u_a - u_{a₀}) + gradL2Norm(V_a - V_{a₀})`:
    have hχ_dist : ‖χ_of ⟨a, ha⟩ - χ_of ⟨a₀, ha₀⟩‖ < 2 * η' := by
      let d_u : SmoothField := smoothSub (u_sol (slice ⟨a, ha⟩) s) (u_sol (slice ⟨a₀, ha₀⟩) s)
      let d_V : SmoothField := smoothSub (V (slice ⟨a, ha⟩)) (V (slice ⟨a₀, ha₀⟩))
      have hadd1 : hAB.invRescale L hL_ge_min (smoothAdd (χ_sm_of ⟨a₀, ha₀⟩) d_u) =
          hAB.invRescale L hL_ge_min (smoothAdd (χ_sm_of ⟨a, ha⟩) d_V) := by
        congr 1; apply SmoothField.ext; intro k
        change ((u_sol (slice ⟨a₀, ha₀⟩) s).hat k - (V (slice ⟨a₀, ha₀⟩)).hat k) +
            ((u_sol (slice ⟨a, ha⟩) s).hat k - (u_sol (slice ⟨a₀, ha₀⟩) s).hat k) =
          ((u_sol (slice ⟨a, ha⟩) s).hat k - (V (slice ⟨a, ha⟩)).hat k) +
            ((V (slice ⟨a, ha⟩)).hat k - (V (slice ⟨a₀, ha₀⟩)).hat k)
        abel
      rw [hAB.invRescale_add L hL_ge_min (χ_sm_of ⟨a₀, ha₀⟩) d_u (smoothAdd (χ_sm_of ⟨a₀, ha₀⟩) d_u) (fun _ => rfl),
        hAB.invRescale_add L hL_ge_min (χ_sm_of ⟨a, ha⟩) d_V (smoothAdd (χ_sm_of ⟨a, ha⟩) d_V) (fun _ => rfl)] at hadd1
      have hχ_eq : χ_of ⟨a, ha⟩ - χ_of ⟨a₀, ha₀⟩ =
          hAB.invRescale L hL_ge_min d_u - hAB.invRescale L hL_ge_min d_V := by
        dsimp [χ_of]
        have hstep : hAB.invRescale L hL_ge_min (χ_sm_of ⟨a, ha⟩) -
              hAB.invRescale L hL_ge_min (χ_sm_of ⟨a₀, ha₀⟩) +
            hAB.invRescale L hL_ge_min d_V =
            (hAB.invRescale L hL_ge_min (χ_sm_of ⟨a, ha⟩) + hAB.invRescale L hL_ge_min d_V) -
              hAB.invRescale L hL_ge_min (χ_sm_of ⟨a₀, ha₀⟩) := by abel
        exact eq_sub_of_add_eq (by rw [hstep, ← hadd1]; abel)
      rw [hχ_eq]
      have hL_inv : L ^ (-(1 / 2 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg hL_pos.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hL_ge_one (by norm_num))
      have hdu_lt : ‖hAB.invRescale L hL_ge_min d_u‖ < η' := by
        rw [hAB.invRescale_norm L hL_ge_min d_u]
        have hgl := gradL2Norm_smoothSub_eq_h1Dist_le (u_sol (slice ⟨a, ha⟩) s) (u_sol (slice ⟨a₀, ha₀⟩) s)
        calc L ^ (-(1 / 2 : ℝ)) * gradL2Norm d_u.toRawSolenoidalField
            ≤ 1 * gradL2Norm d_u.toRawSolenoidalField := mul_le_mul_of_nonneg_right hL_inv (Real.sqrt_nonneg _)
          _ = gradL2Norm d_u.toRawSolenoidalField := one_mul _
          _ < η' := lt_of_le_of_lt hgl h1_lt
      have hdV_lt : ‖hAB.invRescale L hL_ge_min d_V‖ < η' := by
        rw [hAB.invRescale_norm L hL_ge_min d_V]
        have hgl := gradL2Norm_smoothSub_eq_h1Dist_le (V (slice ⟨a, ha⟩)) (V (slice ⟨a₀, ha₀⟩))
        calc L ^ (-(1 / 2 : ℝ)) * gradL2Norm d_V.toRawSolenoidalField
            ≤ 1 * gradL2Norm d_V.toRawSolenoidalField := mul_le_mul_of_nonneg_right hL_inv (Real.sqrt_nonneg _)
          _ = gradL2Norm d_V.toRawSolenoidalField := one_mul _
          _ < η' := lt_of_le_of_lt hgl h2_lt
      linarith [norm_sub_le (hAB.invRescale L hL_ge_min d_u) (hAB.invRescale L hL_ge_min d_V)]
    dsimp [F_brow]
    simp only [ha, ha₀, ↓reduceDIte, dist_eq_norm]
    have hlip_a := hΓ_lip (χ_of ⟨a, ha⟩) (χ_of ⟨a₀, ha₀⟩) (hχ_bd ⟨a, ha⟩) (hχ_bd ⟨a₀, ha₀⟩)
    calc ‖Γ_L (χ_of ⟨a, ha⟩) - Γ_L (χ_of ⟨a₀, ha₀⟩)‖
        ≤ L_lip * ‖χ_of ⟨a, ha⟩ - χ_of ⟨a₀, ha₀⟩‖ := hlip_a
      _ < L_lip * (2 * η') := mul_lt_mul_of_pos_left hχ_dist hLlip_pos
      _ = η := by dsimp [η']; field_simp [hLlip_pos.ne']
  -- Apply Brouwer's fixed-point theorem on `K = closedBall 0 C₀`!
  obtain ⟨a_star, ha_star_K, hfix⟩ := hBrouwer.fixed_point hAB.E C₀ hC₀.le F_brow hF_cont hF_maps
  have hΓ_fix : Γ_L (χ_of ⟨a_star, ha_star_K⟩) = a_star := by
    have haK : a_star ∈ K := ha_star_K
    dsimp [F_brow] at hfix
    simpa only [haK, ↓reduceDIte] using hfix
  let p_star : I × K := (⟨L, hL_mem_I⟩, ⟨a_star, ha_star_K⟩)
  let u0_star : SmoothField := u0_fam p_star
  let v_s : SmoothField := u_sol p_star s
  let χ_sm_star : SmoothField := χ_sm_of ⟨a_star, ha_star_K⟩
  -- Exact endpoint identity `v_s = baseRescaled L + χ_sm_star + corrRescaled L (Γ_L χ_star)`!
  have hend_eq : ∀ k : Freq, v_s.hat k =
      (hAB.baseRescaled L hL_ge_min).hat k + χ_sm_star.hat k +
        (hAB.corrRescaled L hL_ge_min (Γ_L (hAB.invRescale L hL_ge_min χ_sm_star))).hat k := by
    intro k
    have hfix' : Γ_L (hAB.invRescale L hL_ge_min χ_sm_star) = a_star := hΓ_fix
    rw [hfix']
    change v_s.hat k = (hAB.baseRescaled L hL_ge_min).hat k +
      (v_s.hat k - ((hAB.baseRescaled L hL_ge_min).hat k + (hAB.corrRescaled L hL_ge_min a_star).hat k)) +
      (hAB.corrRescaled L hL_ge_min a_star).hat k
    abel
  -- Build continuation on `[s, T)` with exact two-sided `(T - t)^{-1/4}` rate!
  have hcont_blowup : ∀ t ∈ Set.Ico s T, ∃ u : ℝ → SmoothField, IsSmoothSolOn u0_star t u ∧
      c * (T - t) ^ (-(1 / 4 : ℝ)) ≤ gradL2Norm (u t).toRawSolenoidalField ∧
      gradL2Norm (u t).toRawSolenoidalField ≤ C * (T - t) ^ (-(1 / 4 : ℝ)) := by
    intro t ht
    have hr_nn : 0 ≤ t - s := sub_nonneg.mpr ht.1
    have hr_lt : t - s < L ^ (-2 : ℝ) := by rw [hL_sq]; linarith [ht.2]
    obtain ⟨u_c, hu_c_sol, hu_c_grad⟩ :=
      hSmooth_prop χ_sm_star v_s (hχ_bd ⟨a_star, ha_star_K⟩) hend_eq (t - s) hr_nn hr_lt
    obtain ⟨u_full, hu_full_sol, _, hu_full_r⟩ := smooth_sol_concat (hu_sol_is p_star) hu_c_sol
    have hst : s + (t - s) = t := by ring
    rw [hst] at hu_full_sol
    have hut_eq : u_full t = u_c (t - s) := hu_full_r t ⟨ht.1, by linarith⟩
    have hL2r_mem : L ^ 2 * (t - s) ∈ Set.Ico (0 : ℝ) 1 := by
      refine ⟨mul_nonneg (sq_nonneg L) hr_nn, ?_⟩
      have hL2 : L ^ 2 = (T - s)⁻¹ := by
        have := hL_sq_pos; rw [Real.rpow_two] at this; exact this
      rw [hL2, ← div_eq_inv_mul, div_lt_one hTs_pos]
      linarith [ht.2]
    have hU_bds := (hU_props (hAB.invRescale L hL_ge_min χ_sm_star) (hχ_bd ⟨a_star, ha_star_K⟩)).2.2
      (L ^ 2 * (t - s)) hL2r_mem
    have hscale_id : L ^ ((1 : ℝ) / 2) * (1 - L ^ 2 * (t - s)) ^ (-(1 / 4 : ℝ)) =
        (T - t) ^ (-(1 / 4 : ℝ)) := by
      have hL2 : L ^ 2 = (T - s)⁻¹ := by
        have := hL_sq_pos; rw [Real.rpow_two] at this; exact this
      have hTt_pos : 0 < T - t := by linarith [ht.2]
      have hsub_eq : 1 - L ^ 2 * (t - s) = (T - t) / (T - s) := by
        rw [hL2]; field_simp [hTs_pos.ne']; ring
      have hLhalf : L ^ ((1 : ℝ) / 2) = (T - s) ^ (-(1 / 4 : ℝ)) := by
        dsimp [L]; rw [← Real.rpow_mul hTs_pos.le]; norm_num
      rw [hsub_eq, hLhalf, Real.div_rpow hTt_pos.le hTs_pos.le,
        mul_div_assoc', mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hTs_pos _).ne']
    refine ⟨u_full, hu_full_sol, ?_, ?_⟩
    · rw [hut_eq, hu_c_grad]
      calc c * (T - t) ^ (-(1 / 4 : ℝ))
          = L ^ ((1 : ℝ) / 2) * (c * (1 - L ^ 2 * (t - s)) ^ (-(1 / 4 : ℝ))) := by
            rw [← hscale_id]; ring
        _ ≤ L ^ ((1 : ℝ) / 2) * ‖hAB.U_a L hL_ge_min (L ^ 2 * (t - s)) +
              (z_of (hAB.invRescale L hL_ge_min χ_sm_star)).val (L ^ 2 * (t - s))‖ :=
            mul_le_mul_of_nonneg_left hU_bds.1 (Real.rpow_nonneg hL_pos.le _)
    · rw [hut_eq, hu_c_grad]
      calc L ^ ((1 : ℝ) / 2) * ‖hAB.U_a L hL_ge_min (L ^ 2 * (t - s)) +
              (z_of (hAB.invRescale L hL_ge_min χ_sm_star)).val (L ^ 2 * (t - s))‖
          ≤ L ^ ((1 : ℝ) / 2) * (C * (1 - L ^ 2 * (t - s)) ^ (-(1 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left hU_bds.2 (Real.rpow_nonneg hL_pos.le _)
        _ = C * (T - t) ^ (-(1 / 4 : ℝ)) := by rw [← hscale_id]; ring
  have hlife : lifespan u0_star = ENNReal.ofReal T :=
    lifespan_eq_of_blowup_rate hs_pos hs_lt_T hc
      (fun t ht => let ⟨u, hu, hlow, _⟩ := hcont_blowup t ht; ⟨u, hu, hlow⟩)
  exact ⟨u0_star, (hsteer_all p_star).1, (hsteer_all p_star).2.2.2.1,
    (hsteer_all p_star).2.2.1, hlife, s, ⟨hs_pos, hs_lt_T⟩, hcont_blowup⟩

/-- Hypothesis-parametrized proof of **Theorem 1.1(b)** (`2 < q ≤ ∞`) from
`thm_1_1b_prescribed_lifespan_symm_of`. -/
theorem thm_1_1b_prescribed_lifespan_of
    (hSteer : ∀ (P : DyadicPartition) (X : SymmetricSeqNorm), ¬ ControlsL2 X →
      ∀ (b : SmoothField) {Λ : Type} [MetricSpace Λ] [CompactSpace Λ]
      (V : Λ → SmoothField), IsSmoothContinuous V →
      ∀ (ε δ τ : ℝ), 0 < ε → 0 < δ → 0 < τ → ∀ (F : Finset Freq),
      ∃ (s : ℝ) (u0 : Λ → SmoothField),
        0 < s ∧ s < τ ∧ IsSmoothContinuous u0 ∧
        ∀ lam : Λ,
          IsTrigPoly (u0 lam).toRawSolenoidalField ∧
          ENNReal.ofReal s < lifespan (u0 lam) ∧
          MatchesOn F (u0 lam).toRawSolenoidalField b.toRawSolenoidalField ∧
          besovXDist P X (u0 lam).toRawSolenoidalField b.toRawSolenoidalField < ε ∧
          ∃ u : ℝ → SmoothField, IsSmoothSolOn (u0 lam) s u ∧
            h1Dist (u s).toRawSolenoidalField (V lam).toRawSolenoidalField < δ)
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
  obtain ⟨T₀, c, C, hT₀, hc, hC, hsymm⟩ :=
    thm_1_1b_prescribed_lifespan_symm_of hSteer prof hAB hBrouwer hFourier
  refine ⟨T₀, c, C, hT₀, hc, hC, ?_⟩
  intro P q hq b ε hε F T hT hTlt
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq.le
  obtain ⟨X, hX_eq, hX_iff⟩ := ellQNorm_exists q hq1
  have hnot : ¬ ControlsL2 X := fun hc2 => not_le_of_gt hq (hX_iff.mp hc2)
  obtain ⟨u0, hpoly, hdist, hmatch, hlife, s, hs, hrate⟩ := hsymm P X hnot b ε hε F T hT hTlt
  rw [← besovQDist_eq_besovXDist P hX_eq] at hdist
  exact ⟨u0, hpoly, hdist, hmatch, hlife, s, hs, hrate⟩

/-- Every `WienerField` has summable dyadic amplitudes `∑'_j d_j(v) < ∞` (hence lies in
`InBesovQ P q` for all `1 ≤ q ≤ ∞`). -/
lemma dyadicAmp_summable_of_wiener (P : DyadicPartition) (v : WienerField) :
    Summable (dyadicAmp P v.toRawSolenoidalField) := by
  have h1 : ∀ j : ℤ, dyadicAmp P v.toRawSolenoidalField j ≤
      2 * ∑' k : Freq, if P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) ≠ 0 then ‖v.hat k‖ else 0 := by
    intro j
    unfold dyadicAmp
    have hsup : sSup (Set.range (fun x : Fin 3 → ℝ => ‖evalDyadicBlock P j v.toRawSolenoidalField x‖)) ≤
        ∑' k : Freq, if P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) ≠ 0 then ‖v.hat k‖ else 0 := by
      have hsumm_j : Summable (fun k : Freq => if P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) ≠ 0 then ‖v.hat k‖ else 0) :=
        v.summable_norm.of_nonneg_of_le (fun k => by split_ifs <;> [exact norm_nonneg _; exact le_refl 0])
          (fun k => by split_ifs <;> [exact le_refl _; exact norm_nonneg _])
      refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_
      rintro _ ⟨x, rfl⟩
      unfold evalDyadicBlock dyadicBlockHat
      have hsumm_term : Summable (fun k : Freq =>
          ‖Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
            ((P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) : ℂ) • v.hat k)‖) := by
        refine hsumm_j.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.nonneg _)]
        have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ))‖ = 1 := by
          have : 2 * Real.pi * Complex.I * (kDotR k x : ℂ) = ((2 * Real.pi * kDotR k x : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [hexp1, one_mul]
        by_cases hφ : P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) = 0
        · rw [hφ]; simp
        · simp only [hφ, ne_eq, not_false_eq_true, ↓reduceIte]
          exact mul_le_of_le_one_left (norm_nonneg _) (P.le_one _)
      calc ‖∑' k : Freq, Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
              ((P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) : ℂ) • v.hat k)‖
          ≤ ∑' k : Freq, ‖Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
              ((P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) : ℂ) • v.hat k)‖ :=
            norm_tsum_le_tsum_norm hsumm_term
        _ ≤ ∑' k : Freq, if P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) ≠ 0 then ‖v.hat k‖ else 0 := by
            refine Summable.tsum_le_tsum (fun k => ?_) hsumm_term hsumm_j
            rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.nonneg _)]
            have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ))‖ = 1 := by
              have : 2 * Real.pi * Complex.I * (kDotR k x : ℂ) = ((2 * Real.pi * kDotR k x : ℝ) : ℂ) * Complex.I := by
                push_cast; ring
              rw [this, Complex.norm_exp_ofReal_mul_I]
            rw [hexp1, one_mul]
            by_cases hφ : P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) = 0
            · rw [hφ]; simp
            · simp only [hφ, ne_eq, not_false_eq_true, ↓reduceIte]
              exact mul_le_of_le_one_left (norm_nonneg _) (P.le_one _)
    by_cases hj : j < -1
    · have hzero : (∑' k : Freq, if P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) ≠ 0 then ‖v.hat k‖ else 0) = 0 := by
        have hfun : (fun k : Freq => if P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) ≠ 0 then ‖v.hat k‖ else 0) = fun _ => 0 := by
          funext k
          by_cases hk0 : k = 0
          · subst hk0; simp [v.mean_zero]
          · have hk_ge1 : (1 : ℝ) ≤ freqNorm k := by
              have hsq : (1 : ℝ) ≤ freqNormSq k := by
                by_contra hlt
                push Not at hlt
                apply hk0; ext i
                have hi : ((k i : ℝ) ^ 2) < 1 := by
                  have hle : ((k i : ℝ) ^ 2) ≤ freqNormSq k := by
                    unfold freqNormSq
                    exact Finset.single_le_sum (f := fun m => ((k m : ℝ) ^ 2))
                      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
                  linarith
                have hzi : (k i) ^ 2 < 1 := by exact_mod_cast hi
                have : k i = 0 := by nlinarith
                exact this
              calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
                _ ≤ Real.sqrt (freqNormSq k) := Real.sqrt_le_sqrt hsq
            have hφ0 : P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) = 0 := by
              by_contra hne
              have hann := (P.support_annulus _ hne).2
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos (by norm_num) _), norm_freqToVec3R] at hann
              have h2j : (4 : ℝ) ≤ (2 : ℝ) ^ (-j) := by
                have hge2 : (2 : ℤ) ≤ -j := by omega
                calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
                  _ ≤ (2 : ℝ) ^ (-j) := zpow_le_zpow_right₀ (by norm_num) hge2
              nlinarith
            rw [hφ0]; simp
        rw [hfun, tsum_zero]
      have hnn : 0 ≤ (2 : ℝ) ^ (-j) * sSup (Set.range (fun x : Fin 3 → ℝ => ‖evalDyadicBlock P j v.toRawSolenoidalField x‖)) :=
        dyadicAmp_nonneg P v.toRawSolenoidalField j
      have hle0 : (2 : ℝ) ^ (-j) * sSup (Set.range (fun x : Fin 3 → ℝ => ‖evalDyadicBlock P j v.toRawSolenoidalField x‖)) ≤ 0 := by
        calc _ ≤ (2 : ℝ) ^ (-j) * 0 := mul_le_mul_of_nonneg_left (hsup.trans hzero.le) (zpow_nonneg (by norm_num) _)
          _ = 0 := mul_zero _
      linarith [hzero]
    · push Not at hj
      have h2j_le : (2 : ℝ) ^ (-j) ≤ 2 := by
        have hle1 : -j ≤ 1 := by omega
        calc (2 : ℝ) ^ (-j) ≤ (2 : ℝ) ^ (1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hle1
          _ = 2 := by norm_num
      have hsup_nn : 0 ≤ sSup (Set.range (fun x : Fin 3 → ℝ => ‖evalDyadicBlock P j v.toRawSolenoidalField x‖)) := by
        have hnn := dyadicAmp_nonneg P v.toRawSolenoidalField j
        unfold dyadicAmp at hnn
        exact nonneg_of_mul_nonneg_right hnn (zpow_pos (by norm_num) _)
      calc (2 : ℝ) ^ (-j) * sSup (Set.range (fun x : Fin 3 → ℝ => ‖evalDyadicBlock P j v.toRawSolenoidalField x‖))
          ≤ 2 * sSup (Set.range (fun x : Fin 3 → ℝ => ‖evalDyadicBlock P j v.toRawSolenoidalField x‖)) :=
            mul_le_mul_of_nonneg_right h2j_le hsup_nn
        _ ≤ 2 * ∑' k : Freq, if P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) ≠ 0 then ‖v.hat k‖ else 0 :=
            mul_le_mul_of_nonneg_left hsup (by norm_num)
  -- Each nonzero `k` hits at most 5 integers `j`:
  refine summable_of_sum_le (c := 10 * wienerNorm v) (fun j => dyadicAmp_nonneg P v.toRawSolenoidalField j) (fun S => ?_)
  have hsum_step : ∑ j ∈ S, dyadicAmp P v.toRawSolenoidalField j ≤
      2 * ∑' k : Freq, (∑ j ∈ S, if P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) ≠ 0 then ‖v.hat k‖ else 0) := by
    have hsumm_k : ∀ j ∈ S, Summable (fun k : Freq => if P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) ≠ 0 then ‖v.hat k‖ else 0) :=
      fun j _ => v.summable_norm.of_nonneg_of_le (fun k => by split_ifs <;> [exact norm_nonneg _; exact le_refl 0])
        (fun k => by split_ifs <;> [exact le_refl _; exact norm_nonneg _])
    calc ∑ j ∈ S, dyadicAmp P v.toRawSolenoidalField j
        ≤ ∑ j ∈ S, 2 * ∑' k : Freq, if P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) ≠ 0 then ‖v.hat k‖ else 0 :=
          Finset.sum_le_sum (fun j _ => h1 j)
      _ = 2 * ∑ j ∈ S, ∑' k : Freq, if P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) ≠ 0 then ‖v.hat k‖ else 0 := by
          rw [← Finset.mul_sum]
      _ = 2 * ∑' k : Freq, ∑ j ∈ S, if P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) ≠ 0 then ‖v.hat k‖ else 0 := by
          rw [Summable.tsum_finsetSum hsumm_k]
  have hcard_le : ∀ k : Freq,
      (∑ j ∈ S, if P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) ≠ 0 then ‖v.hat k‖ else 0) ≤ 5 * ‖v.hat k‖ := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0; simp [v.mean_zero]
    · let S_k := S.filter (fun j => P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) ≠ 0)
      have hfilt : (∑ j ∈ S, if P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) ≠ 0 then ‖v.hat k‖ else 0) =
          (S_k.card : ℝ) * ‖v.hat k‖ := by
        rw [← Finset.sum_filter]; simp [S_k]
      rw [hfilt]
      have hS_k_card : S_k.card ≤ 5 := by
        by_cases hne : S_k.Nonempty
        · let j₀ := S_k.min' hne
          have hj₀_mem : j₀ ∈ S_k := Finset.min'_mem S_k hne
          have hj₀_ann := P.support_annulus _ (Finset.mem_filter.mp hj₀_mem).2
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos (by norm_num) _), norm_freqToVec3R] at hj₀_ann
          have hsub : S_k ⊆ Finset.Icc j₀ (j₀ + 4) := by
            intro j hj
            rw [Finset.mem_Icc]
            refine ⟨Finset.min'_le S_k j hj, ?_⟩
            have hj_ann := P.support_annulus _ (Finset.mem_filter.mp hj).2
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos (by norm_num) _), norm_freqToVec3R] at hj_ann
            have hpow : (2 : ℝ) ^ (j - j₀) ≤ 4 := by
              have hfk : 0 < freqNorm k := freqNorm_pos_of_ne_zero hk0
              have h1 : (2 : ℝ) ^ (-j₀) * freqNorm k ≤ 2 := hj₀_ann.2
              have h2 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-j) * freqNorm k := hj_ann.1
              have hmul : (2 : ℝ) ^ (j - j₀) * ((2 : ℝ) ^ (-j) * freqNorm k) = (2 : ℝ) ^ (-j₀) * freqNorm k := by
                rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                congr 2; omega
              nlinarith
            by_contra hgt
            push Not at hgt
            have hge5 : (5 : ℤ) ≤ j - j₀ := by omega
            have h32 : (32 : ℝ) ≤ (2 : ℝ) ^ (j - j₀) := by
              calc (32 : ℝ) = (2 : ℝ) ^ (5 : ℤ) := by norm_num
                _ ≤ (2 : ℝ) ^ (j - j₀) := zpow_le_zpow_right₀ (by norm_num) hge5
            linarith
          have hle_c := Finset.card_le_card hsub
          have hIcc_c : (Finset.Icc j₀ (j₀ + 4)).card = 5 := by simp; omega
          omega
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
      have hcast : (S_k.card : ℝ) ≤ 5 := by exact_mod_cast hS_k_card
      exact mul_le_mul_of_nonneg_right hcast (norm_nonneg _)
  have htsum_le : (∑' k : Freq, ∑ j ∈ S, if P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) ≠ 0 then ‖v.hat k‖ else 0) ≤
      5 * wienerNorm v := by
    unfold wienerNorm
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum hcard_le ?_ (v.summable_norm.mul_left 5)
    exact (v.summable_norm.mul_left 5).of_nonneg_of_le
      (fun k => Finset.sum_nonneg (fun j _ => by split_ifs <;> [exact norm_nonneg _; exact le_refl 0]))
      hcard_le
  linarith

lemma inBesovQ_of_wiener (P : DyadicPartition) {q : ENNReal} (hq1 : 1 ≤ q) (v : WienerField) :
    InBesovQ P q v.toRawSolenoidalField := by
  have hs := dyadicAmp_summable_of_wiener P v
  unfold InBesovQ
  by_cases htop : q = ⊤
  · simp only [htop, ↓reduceIte]
    refine ⟨∑' j : ℤ, dyadicAmp P v.toRawSolenoidalField j, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact Summable.le_tsum hs j (fun _ _ => dyadicAmp_nonneg P v.toRawSolenoidalField _)
  · simp only [htop, ↓reduceIte]
    have hq_ge1 : 1 ≤ q.toReal := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono htop hq1
    let M : ℝ := max (∑' j : ℤ, dyadicAmp P v.toRawSolenoidalField j) 1
    have hM_pos : 0 < M := by dsimp [M]; positivity
    refine (hs.mul_left (M ^ (q.toReal - 1))).of_nonneg_of_le
      (fun j => Real.rpow_nonneg (dyadicAmp_nonneg P v.toRawSolenoidalField j) _) (fun j => ?_)
    have hdj_nn : 0 ≤ dyadicAmp P v.toRawSolenoidalField j := dyadicAmp_nonneg P v.toRawSolenoidalField j
    have hdj_le : dyadicAmp P v.toRawSolenoidalField j ≤ M :=
      (Summable.le_tsum hs j (fun _ _ => dyadicAmp_nonneg P v.toRawSolenoidalField _)).trans (le_max_left _ _)
    by_cases h0 : dyadicAmp P v.toRawSolenoidalField j = 0
    · rw [h0, Real.zero_rpow (by linarith), mul_zero]
    · have hpos : 0 < dyadicAmp P v.toRawSolenoidalField j := lt_of_le_of_ne hdj_nn (Ne.symm h0)
      have hpow : (dyadicAmp P v.toRawSolenoidalField j) ^ q.toReal =
          (dyadicAmp P v.toRawSolenoidalField j) ^ (q.toReal - 1) * dyadicAmp P v.toRawSolenoidalField j := by
        rw [← Real.rpow_add_one hpos.ne']; congr 1; ring
      rw [hpow]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hdj_nn hdj_le (by linarith)) hdj_nn

lemma ellQVal_truncZ_bddAbove_diff (P : DyadicPartition) {q : ENNReal} (hq1 : 1 ≤ q)
    {u v : RawSolenoidalField} (hu : InBesovQ P q u) (hv : InBesovQ P q v) :
    BddAbove (Set.range (fun N : ℕ => ellQVal q (truncZ N (dyadicAmpDiff P u v)))) := by
  obtain ⟨X, hX_eq, _⟩ := ellQNorm_exists q hq1
  obtain ⟨Bu, hBu⟩ := ellQVal_truncZ_bddAbove_of_inBesovQ P hq1 u hu
  obtain ⟨Bv, hBv⟩ := ellQVal_truncZ_bddAbove_of_inBesovQ P hq1 v hv
  refine ⟨Bu + Bv, ?_⟩
  rintro _ ⟨N, rfl⟩
  dsimp only
  rw [← hX_eq]
  have hmono : X.norm (truncZ N (dyadicAmpDiff P u v)) ≤
      X.norm (truncZ N (dyadicAmp P u) + truncZ N (dyadicAmp P v)) := by
    apply X.norm_mono_abs; intro j
    rw [Finsupp.add_apply, truncZ_apply, truncZ_apply, truncZ_apply]
    split_ifs
    · rw [abs_of_nonneg (dyadicAmpDiff_nonneg P u v j),
        abs_of_nonneg (add_nonneg (dyadicAmp_nonneg P u j) (dyadicAmp_nonneg P v j))]
      let hzero : RawSolenoidalField :=
        { hat := fun _ => 0, real_symm := fun _ => by simp [conjVec_zero],
          mean_zero := rfl, div_free := fun _ => kDot_zero_right _ }
      have htri := dyadicAmpDiff_triangle P u hzero v j
      have hu0 : dyadicAmpDiff P u hzero j = dyadicAmp P u j := by
        unfold dyadicAmpDiff dyadicAmp evalDyadicBlock dyadicBlockHat
        simp [hzero]
      have hv0 : dyadicAmpDiff P hzero v j = dyadicAmp P v j := by
        rw [dyadicAmpDiff_symm]
        unfold dyadicAmpDiff dyadicAmp evalDyadicBlock dyadicBlockHat
        simp [hzero]
      rwa [hu0, hv0] at htri
    · simp
  calc X.norm (truncZ N (dyadicAmpDiff P u v))
      ≤ X.norm (truncZ N (dyadicAmp P u) + truncZ N (dyadicAmp P v)) := hmono
    _ ≤ X.norm (truncZ N (dyadicAmp P u)) + X.norm (truncZ N (dyadicAmp P v)) := X.norm_add_le _ _
    _ = ellQVal q (truncZ N (dyadicAmp P u)) + ellQVal q (truncZ N (dyadicAmp P v)) := by rw [hX_eq, hX_eq]
    _ ≤ Bu + Bv := add_le_add (hBu ⟨N, rfl⟩) (hBv ⟨N, rfl⟩)

/-- Hypothesis-parametrized proof of **Theorem 1.1(b) density extensions** (full finite-`q` Besov
space and `q = ∞` smooth closure) from `thm_1_1b_prescribed_lifespan_of`. -/
theorem thm_1_1b_density_extensions_of
    (hSteer : ∀ (P : DyadicPartition) (X : SymmetricSeqNorm), ¬ ControlsL2 X →
      ∀ (b : SmoothField) {Λ : Type} [MetricSpace Λ] [CompactSpace Λ]
      (V : Λ → SmoothField), IsSmoothContinuous V →
      ∀ (ε δ τ : ℝ), 0 < ε → 0 < δ → 0 < τ → ∀ (F : Finset Freq),
      ∃ (s : ℝ) (u0 : Λ → SmoothField),
        0 < s ∧ s < τ ∧ IsSmoothContinuous u0 ∧
        ∀ lam : Λ,
          IsTrigPoly (u0 lam).toRawSolenoidalField ∧
          ENNReal.ofReal s < lifespan (u0 lam) ∧
          MatchesOn F (u0 lam).toRawSolenoidalField b.toRawSolenoidalField ∧
          besovXDist P X (u0 lam).toRawSolenoidalField b.toRawSolenoidalField < ε ∧
          ∃ u : ℝ → SmoothField, IsSmoothSolOn (u0 lam) s u ∧
            h1Dist (u s).toRawSolenoidalField (V lam).toRawSolenoidalField < δ)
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
  obtain ⟨T₀, c, C, hT₀, hc, hC, hpresc⟩ :=
    thm_1_1b_prescribed_lifespan_of hSteer prof hAB hBrouwer hFourier
  refine ⟨T₀, c, C, hT₀, hc, hC, fun P T hT hTlt => ⟨?_, ?_⟩⟩
  · intro hmult q hq hq_top f hf ε hε
    have hq1 : 1 ≤ q := le_trans (by norm_num) hq.le
    obtain ⟨b, _, hb_dist⟩ := besov_smooth_approx_finite_q P hmult hq1 hq_top f hf (ε / 2) (by linarith)
    obtain ⟨u0, hpoly, hu0_dist, _, hlife, s, hs, hrate⟩ :=
      hpresc P q hq b (ε / 2) (by linarith) ∅ T hT hTlt
    have htri := besovQDist_triangle P hq1 u0.toRawSolenoidalField b.toRawSolenoidalField f
      (ellQVal_truncZ_bddAbove_diff P hq1 (inBesovQ_of_wiener P hq1 u0.toWienerField)
        (inBesovQ_of_wiener P hq1 b.toWienerField))
      (ellQVal_truncZ_bddAbove_diff P hq1 (inBesovQ_of_wiener P hq1 b.toWienerField) hf)
    exact ⟨u0, hpoly, by linarith, hlife, s, hs, hrate⟩
  · intro f hf ε hε
    obtain ⟨b, hb_dist⟩ := hf.2 (ε / 2) (by linarith)
    obtain ⟨u0, hpoly, hu0_dist, _, hlife, s, hs, hrate⟩ :=
      hpresc P ⊤ (by norm_num) b (ε / 2) (by linarith) ∅ T hT hTlt
    have hq1 : (1 : ENNReal) ≤ ⊤ := by norm_num
    have htri := besovQDist_triangle P hq1 u0.toRawSolenoidalField b.toRawSolenoidalField f
      (ellQVal_truncZ_bddAbove_diff P hq1 (inBesovQ_of_wiener P hq1 u0.toWienerField)
        (inBesovQ_of_wiener P hq1 b.toWienerField))
      (ellQVal_truncZ_bddAbove_diff P hq1 (inBesovQ_of_wiener P hq1 b.toWienerField) hf.1)
    have hsymm : besovQDist P ⊤ b.toRawSolenoidalField f = besovQDist P ⊤ f b.toRawSolenoidalField := by
      unfold besovQDist ellQSeqNorm; congr 1; funext N; congr 1
      have : dyadicAmpDiff P b.toRawSolenoidalField f = dyadicAmpDiff P f b.toRawSolenoidalField := by
        funext j; exact dyadicAmpDiff_symm P b.toRawSolenoidalField f j
      rw [this]
    rw [hsymm] at htri
    exact ⟨u0, hpoly, by linarith, hlife, s, hs, hrate⟩

end CriticalBesovNS
