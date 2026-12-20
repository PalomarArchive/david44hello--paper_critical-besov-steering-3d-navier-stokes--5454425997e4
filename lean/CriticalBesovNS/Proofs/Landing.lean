-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalBesovNS.Defs.SequenceNorms
public import CriticalBesovNS.Defs.FourierTorus
public import CriticalBesovNS.Defs.NavierStokesFlow
public import CriticalBesovNS.Defs.ExternalInputs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

namespace CriticalBesovNS

open scoped BigOperators ContDiff BoundedContinuousFunction
open Filter Topology

/-! ## Section 4.1: Continuous Lipschitz Selection of the Correction Map (Lemma 4.1) -/

/-! ### 1. Isometric Identification of `WeightedCurve X κ` with `BoundedContinuousFunction [0, 1) X` -/

private noncomputable def wPow (κ t : ℝ) : ℝ :=
  (1 - t) ^ ((1 : ℝ) / 4 - κ)

private noncomputable def wInvPow (κ t : ℝ) : ℝ :=
  (1 - t) ^ (-((1 : ℝ) / 4 - κ))

private lemma wPow_pos {κ t : ℝ} (ht : t < 1) : 0 < wPow κ t :=
  Real.rpow_pos_of_pos (sub_pos.mpr ht) _

private lemma wInvPow_pos {κ t : ℝ} (ht : t < 1) : 0 < wInvPow κ t :=
  Real.rpow_pos_of_pos (sub_pos.mpr ht) _

private lemma wPow_mul_wInvPow {κ t : ℝ} (ht : t < 1) : wPow κ t * wInvPow κ t = 1 := by
  unfold wPow wInvPow
  rw [← Real.rpow_add (sub_pos.mpr ht), add_neg_cancel, Real.rpow_zero]

private lemma wInvPow_mul_wPow {κ t : ℝ} (ht : t < 1) : wInvPow κ t * wPow κ t = 1 := by
  rw [mul_comm, wPow_mul_wInvPow ht]

private lemma wPow_continuousOn (κ : ℝ) : ContinuousOn (wPow κ) (Set.Ico (0 : ℝ) 1) := by
  unfold wPow
  intro t ht
  exact ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (sub_pos.mpr ht.2).ne')).continuousWithinAt

private lemma wInvPow_continuousOn (κ : ℝ) : ContinuousOn (wInvPow κ) (Set.Ico (0 : ℝ) 1) := by
  unfold wInvPow
  intro t ht
  exact ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (sub_pos.mpr ht.2).ne')).continuousWithinAt

private lemma wPow_zero (κ : ℝ) : wPow κ 0 = 1 := by
  unfold wPow; simp

private noncomputable def ofWC {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : ℝ}
    (z : WeightedCurve X κ) : (Set.Ico (0 : ℝ) 1) →ᵇ X :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : Set.Ico (0 : ℝ) 1 => wPow κ (t : ℝ) • z.val t)
    (((wPow_continuousOn κ).comp_continuous continuous_subtype_val (fun t => t.2)).smul
      (z.cont.comp_continuous continuous_subtype_val (fun t => t.2)))
    (max (yNorm z) 0)
    (fun t => by
      have hnorm : ‖wPow κ (t : ℝ) • z.val t‖ = wPow κ (t : ℝ) * ‖z.val t‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (wPow_pos t.2.2)]
      rw [hnorm]
      have hle : wPow κ (t : ℝ) * ‖z.val t‖ ≤ yNorm z := le_ciSup z.bdd t
      exact hle.trans (le_max_left _ _))

private lemma yNorm_nonneg {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : ℝ}
    (z : WeightedCurve X κ) : 0 ≤ yNorm z := by
  have h0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have hle : (1 - (0 : ℝ)) ^ ((1 : ℝ) / 4 - κ) * ‖z.val 0‖ ≤ yNorm z :=
    le_ciSup z.bdd ⟨0, h0⟩
  have hnn : 0 ≤ (1 - (0 : ℝ)) ^ ((1 : ℝ) / 4 - κ) * ‖z.val 0‖ :=
    mul_nonneg (wPow_pos zero_lt_one).le (norm_nonneg _)
  exact hnn.trans hle

private lemma norm_ofWC {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : ℝ}
    (z : WeightedCurve X κ) : ‖ofWC z‖ = yNorm z := by
  apply le_antisymm
  · rw [BoundedContinuousFunction.norm_le (yNorm_nonneg z)]
    intro t
    change ‖wPow κ (t : ℝ) • z.val t‖ ≤ yNorm z
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (wPow_pos t.2.2)]
    exact le_ciSup z.bdd t
  · unfold yNorm
    apply ciSup_le; intro t
    have h1 := BoundedContinuousFunction.norm_coe_le_norm (ofWC z) t
    change ‖wPow κ (t : ℝ) • z.val t‖ ≤ ‖ofWC z‖ at h1
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (wPow_pos t.2.2)] at h1

private lemma yDist_bdd {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : ℝ}
    (z₁ z₂ : WeightedCurve X κ) :
    BddAbove (Set.range (fun t : Set.Ico (0 : ℝ) 1 =>
      (1 - (t : ℝ)) ^ ((1 : ℝ) / 4 - κ) * ‖z₁.val t - z₂.val t‖)) := by
  refine ⟨yNorm z₁ + yNorm z₂, ?_⟩
  rintro _ ⟨t, rfl⟩
  have h1 : (1 - (t : ℝ)) ^ ((1 : ℝ) / 4 - κ) * ‖z₁.val t‖ ≤ yNorm z₁ := le_ciSup z₁.bdd t
  have h2 : (1 - (t : ℝ)) ^ ((1 : ℝ) / 4 - κ) * ‖z₂.val t‖ ≤ yNorm z₂ := le_ciSup z₂.bdd t
  have htri : ‖z₁.val t - z₂.val t‖ ≤ ‖z₁.val t‖ + ‖z₂.val t‖ := norm_sub_le _ _
  have hwp : 0 ≤ (1 - (t : ℝ)) ^ ((1 : ℝ) / 4 - κ) := (wPow_pos t.2.2).le
  nlinarith

private lemma yDist_nonneg {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : ℝ}
    (z₁ z₂ : WeightedCurve X κ) : 0 ≤ yDist z₁ z₂ := by
  have h0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have hle := le_ciSup (yDist_bdd z₁ z₂) ⟨0, h0⟩
  have hnn : 0 ≤ (1 - (0 : ℝ)) ^ ((1 : ℝ) / 4 - κ) * ‖z₁.val 0 - z₂.val 0‖ :=
    mul_nonneg (wPow_pos zero_lt_one).le (norm_nonneg _)
  exact hnn.trans hle

private lemma norm_ofWC_sub {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : ℝ}
    (z₁ z₂ : WeightedCurve X κ) : ‖ofWC z₁ - ofWC z₂‖ = yDist z₁ z₂ := by
  apply le_antisymm
  · rw [BoundedContinuousFunction.norm_le (yDist_nonneg z₁ z₂)]
    intro t
    change ‖wPow κ (t : ℝ) • z₁.val t - wPow κ (t : ℝ) • z₂.val t‖ ≤ yDist z₁ z₂
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (wPow_pos t.2.2)]
    exact le_ciSup (yDist_bdd z₁ z₂) t
  · unfold yDist
    apply ciSup_le; intro t
    have h1 := BoundedContinuousFunction.norm_coe_le_norm (ofWC z₁ - ofWC z₂) t
    change ‖wPow κ (t : ℝ) • z₁.val t - wPow κ (t : ℝ) • z₂.val t‖ ≤ ‖ofWC z₁ - ofWC z₂‖ at h1
    rwa [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (wPow_pos t.2.2)] at h1

private noncomputable def toWC {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : ℝ}
    (g : (Set.Ico (0 : ℝ) 1) →ᵇ X) : WeightedCurve X κ where
  val := fun t => if h : t ∈ Set.Ico (0 : ℝ) 1 then wInvPow κ t • g ⟨t, h⟩ else 0
  cont := by
    have hcont_sub : Continuous (fun s : Set.Ico (0 : ℝ) 1 => wInvPow κ (s : ℝ) • g s) :=
      ((wInvPow_continuousOn κ).comp_continuous continuous_subtype_val (fun s => s.2)).smul g.continuous
    rw [continuousOn_iff_continuous_domRestrict]
    convert hcont_sub using 1
    ext s
    change (if h : (s : ℝ) ∈ Set.Ico (0 : ℝ) 1 then wInvPow κ s • g ⟨s, h⟩ else 0) = _
    simp only [s.2, ↓reduceDIte]
  bdd := by
    refine ⟨‖g‖, ?_⟩
    rintro _ ⟨t, rfl⟩
    simp only [t.2, ↓reduceDIte, norm_smul, Real.norm_eq_abs, abs_of_pos (wInvPow_pos t.2.2)]
    have h1 : (1 - (t : ℝ)) ^ ((1 : ℝ) / 4 - κ) * (wInvPow κ (t : ℝ) * ‖g t‖) = ‖g t‖ := by
      rw [← mul_assoc]
      change wPow κ (t : ℝ) * wInvPow κ (t : ℝ) * ‖g t‖ = ‖g t‖
      rw [wPow_mul_wInvPow t.2.2, one_mul]
    rw [h1]
    exact BoundedContinuousFunction.norm_coe_le_norm g t

private lemma ofWC_toWC {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : ℝ}
    (g : (Set.Ico (0 : ℝ) 1) →ᵇ X) : ofWC (toWC (κ := κ) g) = g := by
  ext t
  change wPow κ (t : ℝ) • (if h : (t : ℝ) ∈ Set.Ico (0 : ℝ) 1 then wInvPow κ (t : ℝ) • g ⟨t, h⟩ else 0) = g t
  simp only [t.2, ↓reduceDIte, smul_smul, wPow_mul_wInvPow t.2.2, one_smul]

private lemma yNorm_toWC {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : ℝ}
    (g : (Set.Ico (0 : ℝ) 1) →ᵇ X) : yNorm (toWC (κ := κ) g) = ‖g‖ := by
  rw [← norm_ofWC, ofWC_toWC]

private lemma yDist_toWC {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : ℝ}
    (g₁ g₂ : (Set.Ico (0 : ℝ) 1) →ᵇ X) : yDist (toWC (κ := κ) g₁) (toWC (κ := κ) g₂) = ‖g₁ - g₂‖ := by
  rw [← norm_ofWC_sub, ofWC_toWC, ofWC_toWC]

private lemma val_eq_of_yDist_zero {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : ℝ}
    {z₁ z₂ : WeightedCurve X κ} (h0 : yDist z₁ z₂ = 0)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) : z₁.val t = z₂.val t := by
  have hle : wPow κ t * ‖z₁.val t - z₂.val t‖ ≤ yDist z₁ z₂ :=
    le_ciSup (yDist_bdd z₁ z₂) ⟨t, ht⟩
  rw [h0] at hle
  have hwp : 0 < wPow κ t := wPow_pos ht.2
  have hnorm0 : ‖z₁.val t - z₂.val t‖ = 0 := by
    have hnn : 0 ≤ ‖z₁.val t - z₂.val t‖ := norm_nonneg _
    nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

private lemma norm_val_zero_le_yNorm {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : ℝ}
    (z : WeightedCurve X κ) : ‖z.val 0‖ ≤ yNorm z := by
  have hle : (1 - (0 : ℝ)) ^ ((1 : ℝ) / 4 - κ) * ‖z.val 0‖ ≤ yNorm z :=
    le_ciSup z.bdd ⟨0, ⟨le_rfl, zero_lt_one⟩⟩
  simpa only [sub_zero, Real.one_rpow, one_mul] using hle

private lemma norm_val_zero_sub_le_yDist {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : ℝ}
    (z₁ z₂ : WeightedCurve X κ) : ‖z₁.val 0 - z₂.val 0‖ ≤ yDist z₁ z₂ := by
  have hle : (1 - (0 : ℝ)) ^ ((1 : ℝ) / 4 - κ) * ‖z₁.val 0 - z₂.val 0‖ ≤ yDist z₁ z₂ :=
    le_ciSup (yDist_bdd z₁ z₂) ⟨0, ⟨le_rfl, zero_lt_one⟩⟩
  simpa only [sub_zero, Real.one_rpow, one_mul] using hle

/-! ### 2. Algebraic Combinations of `WeightedCurve`s -/

private noncomputable def wcAdd {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : ℝ}
    (z₁ z₂ : WeightedCurve X κ) : WeightedCurve X κ where
  val := fun t => z₁.val t + z₂.val t
  cont := z₁.cont.add z₂.cont
  bdd := by
    refine ⟨yNorm z₁ + yNorm z₂, ?_⟩
    rintro _ ⟨t, rfl⟩
    dsimp only
    have h1 : (1 - (t : ℝ)) ^ ((1 : ℝ) / 4 - κ) * ‖z₁.val t‖ ≤ yNorm z₁ := le_ciSup z₁.bdd t
    have h2 : (1 - (t : ℝ)) ^ ((1 : ℝ) / 4 - κ) * ‖z₂.val t‖ ≤ yNorm z₂ := le_ciSup z₂.bdd t
    have htri : ‖z₁.val t + z₂.val t‖ ≤ ‖z₁.val t‖ + ‖z₂.val t‖ := norm_add_le _ _
    have hwp : 0 ≤ (1 - (t : ℝ)) ^ ((1 : ℝ) / 4 - κ) := (wPow_pos t.2.2).le
    nlinarith

private noncomputable def wcSub {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : ℝ}
    (z₁ z₂ : WeightedCurve X κ) : WeightedCurve X κ where
  val := fun t => z₁.val t - z₂.val t
  cont := z₁.cont.sub z₂.cont
  bdd := yDist_bdd z₁ z₂

private lemma yNorm_wcAdd_le {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : ℝ}
    (z₁ z₂ : WeightedCurve X κ) : yNorm (wcAdd z₁ z₂) ≤ yNorm z₁ + yNorm z₂ := by
  unfold yNorm
  apply ciSup_le; intro t
  change (1 - (t : ℝ)) ^ ((1 : ℝ) / 4 - κ) * ‖z₁.val t + z₂.val t‖ ≤ yNorm z₁ + yNorm z₂
  have h1 : (1 - (t : ℝ)) ^ ((1 : ℝ) / 4 - κ) * ‖z₁.val t‖ ≤ yNorm z₁ := le_ciSup z₁.bdd t
  have h2 : (1 - (t : ℝ)) ^ ((1 : ℝ) / 4 - κ) * ‖z₂.val t‖ ≤ yNorm z₂ := le_ciSup z₂.bdd t
  have htri : ‖z₁.val t + z₂.val t‖ ≤ ‖z₁.val t‖ + ‖z₂.val t‖ := norm_add_le _ _
  have hwp : 0 ≤ (1 - (t : ℝ)) ^ ((1 : ℝ) / 4 - κ) := (wPow_pos t.2.2).le
  nlinarith

private lemma yNorm_wcSub_le {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : ℝ}
    (z₁ z₂ : WeightedCurve X κ) : yNorm (wcSub z₁ z₂) ≤ yNorm z₁ + yNorm z₂ := by
  unfold yNorm
  apply ciSup_le; intro t
  change (1 - (t : ℝ)) ^ ((1 : ℝ) / 4 - κ) * ‖z₁.val t - z₂.val t‖ ≤ yNorm z₁ + yNorm z₂
  have h1 : (1 - (t : ℝ)) ^ ((1 : ℝ) / 4 - κ) * ‖z₁.val t‖ ≤ yNorm z₁ := le_ciSup z₁.bdd t
  have h2 : (1 - (t : ℝ)) ^ ((1 : ℝ) / 4 - κ) * ‖z₂.val t‖ ≤ yNorm z₂ := le_ciSup z₂.bdd t
  have htri : ‖z₁.val t - z₂.val t‖ ≤ ‖z₁.val t‖ + ‖z₂.val t‖ := norm_sub_le _ _
  have hwp : 0 ≤ (1 - (t : ℝ)) ^ ((1 : ℝ) / 4 - κ) := (wPow_pos t.2.2).le
  nlinarith

/-! ### 3. Parameter Selection and Complete Proof of Lemma 4.1 -/

private lemma exists_landing_params {L_min C_B C_1 c_star C_R : ℝ}
    (hLmin : 1 ≤ L_min) (hCB : 0 < C_B) (hC1 : 0 < C_1) (hc : 0 < c_star) (hCR : 0 < C_R) :
    ∃ L₀ ε₀ : ℝ, L_min ≤ L₀ ∧ 0 < ε₀ ∧
      let D := ε₀ + C_1 * L₀ ^ (-(1 / 2 : ℝ))
      let r := 2 * C_R * D
      2 * C_B * C_R * r ≤ 1 / 2 ∧ C_1 * L₀ ^ (-(1 / 2 : ℝ)) + r ≤ c_star / 2 := by
  set δ := min (1 / (8 * C_B * C_R ^ 2)) (c_star / (2 * (1 + 2 * C_R)))
  have hδpos : 0 < δ := lt_min (by positivity) (by positivity)
  set ε₀ := δ / 2
  have hεpos : 0 < ε₀ := half_pos hδpos
  set L₀ := max L_min ((2 * C_1 / δ) ^ 2 + 1)
  have hLmin_le : L_min ≤ L₀ := le_max_left _ _
  have hLpos : 0 < L₀ := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hLmin) hLmin_le
  have hL_bound : C_1 * L₀ ^ (-(1 / 2 : ℝ)) ≤ δ / 2 := by
    have hL_ge : (2 * C_1 / δ) ^ 2 ≤ L₀ :=
      le_trans (by linarith) (le_max_right _ _)
    have hsqrt_ge : 2 * C_1 / δ ≤ Real.sqrt L₀ := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * C_1 / δ)]
      exact Real.sqrt_le_sqrt hL_ge
    have hpow : L₀ ^ (-(1 / 2 : ℝ)) = (Real.sqrt L₀)⁻¹ := by
      rw [Real.rpow_neg hLpos.le, ← Real.sqrt_eq_rpow]
    rw [hpow, ← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.mpr hLpos)]
    have h1 : C_1 ≤ (δ / 2) * (2 * C_1 / δ) := by field_simp; linarith
    nlinarith
  have hD_le : ε₀ + C_1 * L₀ ^ (-(1 / 2 : ℝ)) ≤ δ := by
    have hε_eq : ε₀ = δ / 2 := rfl; linarith
  refine ⟨L₀, ε₀, hLmin_le, hεpos, ?_, ?_⟩
  · have hδ1 : δ ≤ 1 / (8 * C_B * C_R ^ 2) := min_le_left _ _
    have hD_le1 : ε₀ + C_1 * L₀ ^ (-(1 / 2 : ℝ)) ≤ 1 / (8 * C_B * C_R ^ 2) :=
      le_trans hD_le hδ1
    calc 2 * C_B * C_R * (2 * C_R * (ε₀ + C_1 * L₀ ^ (-(1 / 2 : ℝ))))
        = (4 * C_B * C_R ^ 2) * (ε₀ + C_1 * L₀ ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ (4 * C_B * C_R ^ 2) * (1 / (8 * C_B * C_R ^ 2)) :=
          mul_le_mul_of_nonneg_left hD_le1 (by positivity)
      _ = 1 / 2 := by field_simp; ring
  · have hδ2 : δ ≤ c_star / (2 * (1 + 2 * C_R)) := min_le_right _ _
    have h2 : C_1 * L₀ ^ (-(1 / 2 : ℝ)) + 2 * C_R * (ε₀ + C_1 * L₀ ^ (-(1 / 2 : ℝ)))
        ≤ (1 + 2 * C_R) * δ := by nlinarith
    have h3 : (1 + 2 * C_R) * δ ≤ (1 + 2 * C_R) * (c_star / (2 * (1 + 2 * C_R))) :=
      mul_le_mul_of_nonneg_left hδ2 (by positivity)
    have h4 : (1 + 2 * C_R) * (c_star / (2 * (1 + 2 * C_R))) = c_star / 2 := by
      have hne : (1 + 2 * C_R) ≠ 0 := by positivity
      field_simp
    linarith

private def smoothFieldAdd (u v : SmoothField) : SmoothField where
  hat := fun k => u.hat k + v.hat k
  real_symm := fun k => by
    rw [u.real_symm k, v.real_symm k]
    ext i; simp [conjVec]
  mean_zero := by simp [u.mean_zero, v.mean_zero]
  div_free := fun k => by
    unfold kDot
    have hadd : ∀ i : Fin 3, (k i : ℂ) * (u.hat k + v.hat k) i =
        (k i : ℂ) * u.hat k i + (k i : ℂ) * v.hat k i := fun i => by
      rw [PiLp.add_apply, mul_add]
    simp_rw [hadd, Finset.sum_add_distrib]
    have hu := u.div_free k; have hv := v.div_free k
    unfold kDot at hu hv; rw [hu, hv, add_zero]
  summable_norm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun k => norm_add_le (u.hat k) (v.hat k)) (u.summable_norm.add v.summable_norm)
  rapid_decay := fun m => by
    have hnn : ∀ k : Freq, 0 ≤ (1 + freqNorm k) ^ m := fun k => by
      have : 0 ≤ freqNorm k := Real.sqrt_nonneg _; positivity
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hnn k) (norm_nonneg _))
      (fun k => ?_) ((u.rapid_decay m).add (v.rapid_decay m))
    calc (1 + freqNorm k) ^ m * ‖u.hat k + v.hat k‖
        ≤ (1 + freqNorm k) ^ m * (‖u.hat k‖ + ‖v.hat k‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (hnn k)
      _ = (1 + freqNorm k) ^ m * ‖u.hat k‖ + (1 + freqNorm k) ^ m * ‖v.hat k‖ := by ring

/-- Complete proof of **Lemma 4.1** (`lem_4_1_continuous_correction`), explicitly conditional on
the Section 4 Alpöge--Buckmaster profile hypothesis `prof` and AB Sections 2--6 analytic package `hAB`. -/
theorem lem_4_1_continuous_correction_proof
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
  obtain ⟨L₀, ε₀, hL₀, hε₀, hcontr, hsmall⟩ :=
    exists_landing_params hAB.hL_min hAB.hCB hAB.hC1 hAB.hc_star hAB.hCR
  set D := ε₀ + hAB.C_1 * L₀ ^ (-(1 / 2 : ℝ))
  set r := 2 * hAB.C_R * D
  set C₀ := r + ε₀
  set c := hAB.c_star / 2
  set C := hAB.C_1 + r
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hAB.hL_min) hL₀
  have hD_pos : 0 < D := add_pos hε₀ (mul_pos hAB.hC1 (Real.rpow_pos_of_pos hL₀_pos _))
  have hr_pos : 0 < r := mul_pos (mul_pos zero_lt_two hAB.hCR) hD_pos
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; linarith
  have hc_pos : 0 < c := by dsimp [c]; linarith [hAB.hc_star]
  have hC_pos : 0 < C := by dsimp [C]; linarith [hAB.hC1]
  refine ⟨L₀, ε₀, C₀, c, C, hL₀, hε₀, hC₀_pos, hc_pos, hC_pos, fun L hL => ?_⟩
  have hL' : hAB.L_min ≤ L := le_trans hL₀ hL
  have hL_pow : L ^ (-(1 / 2 : ℝ)) ≤ L₀ ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg (lt_of_lt_of_le hL₀_pos hL).le, Real.rpow_neg hL₀_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hL₀_pos _) (Real.rpow_le_rpow hL₀_pos.le hL (by norm_num))
  have hFa_le : yNorm (hAB.F_a L hL') ≤ hAB.C_1 * L₀ ^ (-(1 / 2 : ℝ)) :=
    (hAB.F_a_bound L hL').trans (mul_le_mul_of_nonneg_left hL_pow hAB.hC1.le)
  -- Define RHS curve `g_rhs χ z = H_L χ - F_a + B_L z z`
  let rhsCurve (χ : hAB.XL L) (z : WeightedCurve (hAB.XL L) hAB.κ) :
      WeightedCurve (hAB.XL L) hAB.κ :=
    wcAdd (wcSub (hAB.H_L L hL' χ) (hAB.F_a L hL')) (hAB.B_L L hL' z z)
  -- Contraction map on `B_b = (Set.Ico 0 1) →ᵇ (hAB.XL L)`
  let Yb := (Set.Ico (0 : ℝ) 1) →ᵇ (hAB.XL L)
  let Phi (χ : hAB.XL L) (g : Yb) : Yb :=
    ofWC ((hAB.R_L L hL' (rhsCurve χ (toWC g))).2)
  have hPhi_norm : ∀ (χ : hAB.XL L), ‖χ‖ ≤ ε₀ → ∀ g : Yb, ‖g‖ ≤ r → ‖Phi χ g‖ ≤ r := by
    intro χ hχ g hg
    dsimp [Phi]
    rw [norm_ofWC]
    have h1 : yNorm (rhsCurve χ (toWC g)) ≤ D + hAB.C_B * r ^ 2 := by
      have ha := yNorm_wcAdd_le (wcSub (hAB.H_L L hL' χ) (hAB.F_a L hL'))
        (hAB.B_L L hL' (toWC g) (toWC g))
      have hb := yNorm_wcSub_le (hAB.H_L L hL' χ) (hAB.F_a L hL')
      have hc1 := hAB.H_L_bound L hL' χ
      have hd1 := hAB.B_L_bound L hL' (toWC g) (toWC g)
      rw [yNorm_toWC] at hd1
      have hsq : hAB.C_B * ‖g‖ * ‖g‖ ≤ hAB.C_B * r ^ 2 := by
        rw [sq, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hg hg (norm_nonneg _) hr_pos.le) hAB.hCB.le
      linarith
    have h2 : yNorm (hAB.R_L L hL' (rhsCurve χ (toWC g))).2 ≤ hAB.C_R * (D + hAB.C_B * r ^ 2) :=
      (hAB.R_L_bound L hL' _).trans (mul_le_mul_of_nonneg_left h1 hAB.hCR.le)
    have h3 : hAB.C_R * D = (1 / 2 : ℝ) * r := by dsimp [r]; ring
    have h4 : hAB.C_R * (hAB.C_B * r ^ 2) ≤ (1 / 4 : ℝ) * r := by
      have hcontr' : 2 * hAB.C_B * hAB.C_R * r ≤ 1 / 2 := hcontr
      nlinarith
    linarith
  have hPhi_diff : ∀ (χ₁ χ₂ : hAB.XL L) (g₁ g₂ : Yb), ‖g₁‖ ≤ r → ‖g₂‖ ≤ r →
      ‖Phi χ₁ g₁ - Phi χ₂ g₂‖ ≤ hAB.C_R * ‖χ₁ - χ₂‖ + (1 / 2 : ℝ) * ‖g₁ - g₂‖ := by
    intro χ₁ χ₂ g₁ g₂ hg₁ hg₂
    dsimp [Phi]
    rw [norm_ofWC_sub]
    have hRlip := hAB.R_L_lip L hL' (rhsCurve χ₁ (toWC g₁)) (rhsCurve χ₂ (toWC g₂))
    have hrhs_dist : yDist (rhsCurve χ₁ (toWC g₁)) (rhsCurve χ₂ (toWC g₂))
        ≤ ‖χ₁ - χ₂‖ + hAB.C_B * (2 * r) * ‖g₁ - g₂‖ := by
      unfold yDist
      apply ciSup_le; intro t
      have hrew : (rhsCurve χ₁ (toWC g₁)).val t - (rhsCurve χ₂ (toWC g₂)).val t
          = (hAB.H_L L hL' (χ₁ - χ₂)).val t +
            ((hAB.B_L L hL' (toWC g₁) (toWC g₁)).val t -
              (hAB.B_L L hL' (toWC g₂) (toWC g₂)).val t) := by
        dsimp [rhsCurve, wcAdd, wcSub]
        rw [hAB.H_L_sub L hL' χ₁ χ₂ t]; abel
      rw [hrew]
      have htri := norm_add_le ((hAB.H_L L hL' (χ₁ - χ₂)).val t)
        ((hAB.B_L L hL' (toWC g₁) (toWC g₁)).val t - (hAB.B_L L hL' (toWC g₂) (toWC g₂)).val t)
      have hwp : 0 ≤ (1 - (t : ℝ)) ^ ((1 : ℝ) / 4 - hAB.κ) := (wPow_pos t.2.2).le
      have h1 : (1 - (t : ℝ)) ^ ((1 : ℝ) / 4 - hAB.κ) * ‖(hAB.H_L L hL' (χ₁ - χ₂)).val t‖
          ≤ ‖χ₁ - χ₂‖ :=
        (le_ciSup (hAB.H_L L hL' (χ₁ - χ₂)).bdd t).trans (hAB.H_L_bound L hL' _)
      have h2 : (1 - (t : ℝ)) ^ ((1 : ℝ) / 4 - hAB.κ) *
            ‖(hAB.B_L L hL' (toWC g₁) (toWC g₁)).val t -
              (hAB.B_L L hL' (toWC g₂) (toWC g₂)).val t‖
          ≤ hAB.C_B * (2 * r) * ‖g₁ - g₂‖ := by
        have hle := le_ciSup (yDist_bdd (hAB.B_L L hL' (toWC g₁) (toWC g₁))
          (hAB.B_L L hL' (toWC g₂) (toWC g₂))) t
        have hBd := hAB.B_L_diff L hL' (toWC g₁) (toWC g₂)
        rw [yNorm_toWC, yNorm_toWC, yDist_toWC] at hBd
        have hsum : hAB.C_B * (‖g₁‖ + ‖g₂‖) * ‖g₁ - g₂‖ ≤ hAB.C_B * (2 * r) * ‖g₁ - g₂‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) hAB.hCB.le) (norm_nonneg _)
        exact hle.trans (hBd.trans hsum)
      nlinarith
    have hstep1 := hRlip.trans (mul_le_mul_of_nonneg_left hrhs_dist hAB.hCR.le)
    have hcontr' : 2 * hAB.C_B * hAB.C_R * r ≤ 1 / 2 := hcontr
    have hstep2 : hAB.C_R * (hAB.C_B * (2 * r) * ‖g₁ - g₂‖) ≤ (1 / 2 : ℝ) * ‖g₁ - g₂‖ := by
      have : hAB.C_R * (hAB.C_B * (2 * r) * ‖g₁ - g₂‖) = (2 * hAB.C_B * hAB.C_R * r) * ‖g₁ - g₂‖ := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hcontr' (norm_nonneg _)
    nlinarith
  -- Run Banach fixed point on `ball := Metric.closedBall (0 : Yb) r` for each `χ` with `‖χ‖ ≤ ε₀`
  let ball := Metric.closedBall (0 : Yb) r
  have : CompleteSpace ball := Metric.isClosed_closedBall.completeSpace_coe
  have : Nonempty ball := ⟨⟨0, Metric.mem_closedBall_self hr_pos.le⟩⟩
  have hPhiBall_contr : ∀ (χ : hAB.XL L) (hχ : ‖χ‖ ≤ ε₀),
      ContractingWith (1 / 2 : NNReal)
        (fun w : ball => (⟨Phi χ w.1, by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact hPhi_norm χ hχ w.1 (by
            have hm := Metric.mem_closedBall.mp w.2; rwa [dist_zero_right] at hm)⟩ : ball)) := by
    intro χ hχ
    refine ⟨by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro w₁ w₂
    have hw₁ : ‖w₁.1‖ ≤ r := by have := Metric.mem_closedBall.mp w₁.2; rwa [dist_zero_right] at this
    have hw₂ : ‖w₂.1‖ ≤ r := by have := Metric.mem_closedBall.mp w₂.2; rwa [dist_zero_right] at this
    have h := hPhi_diff χ χ w₁.1 w₂.1 hw₁ hw₂
    simp only [sub_self, norm_zero, mul_zero, zero_add] at h
    change dist (Phi χ w₁.1) (Phi χ w₂.1) ≤ ((1 / 2 : NNReal) : ℝ) * dist w₁.1 w₂.1
    rw [dist_eq_norm, dist_eq_norm]
    exact_mod_cast h
  -- Define `g_of`, `z_of`, and `Γ_L` (defaulting to 0 outside `‖χ‖ ≤ ε₀`)
  classical
  let g_of (χ : hAB.XL L) : Yb :=
    if hχ : ‖χ‖ ≤ ε₀ then ((hPhiBall_contr χ hχ).fixedPoint _).1 else 0
  let z_of (χ : hAB.XL L) : WeightedCurve (hAB.XL L) hAB.κ :=
    (hAB.R_L L hL' (rhsCurve χ (toWC (g_of χ)))).2
  let Γ_L (χ : hAB.XL L) : hAB.E :=
    (hAB.R_L L hL' (rhsCurve χ (toWC (g_of χ)))).1
  have hg_norm : ∀ χ : hAB.XL L, ‖χ‖ ≤ ε₀ → ‖g_of χ‖ ≤ r := by
    intro χ hχ
    dsimp [g_of]; rw [dif_pos hχ]
    have hm := Metric.mem_closedBall.mp ((hPhiBall_contr χ hχ).fixedPoint _).2
    rwa [dist_zero_right] at hm
  have hg_fix : ∀ χ : hAB.XL L, ‖χ‖ ≤ ε₀ → ofWC (z_of χ) = g_of χ := by
    intro χ hχ
    have hfp := congrArg Subtype.val ((hPhiBall_contr χ hχ).fixedPoint_isFixedPt)
    dsimp [g_of, z_of]
    rw [dif_pos hχ]
    exact hfp
  have hz_norm : ∀ χ : hAB.XL L, ‖χ‖ ≤ ε₀ → yNorm (z_of χ) ≤ r := by
    intro χ hχ
    rw [← norm_ofWC, hg_fix χ hχ]
    exact hg_norm χ hχ
  have hz_eq_toWC : ∀ χ : hAB.XL L, ‖χ‖ ≤ ε₀ → yDist (z_of χ) (toWC (g_of χ)) = 0 := by
    intro χ hχ
    rw [← norm_ofWC_sub, hg_fix χ hχ, ofWC_toWC, sub_self, norm_zero]
  have hz_lip : ∀ χ₁ χ₂ : hAB.XL L, ‖χ₁‖ ≤ ε₀ → ‖χ₂‖ ≤ ε₀ →
      yDist (z_of χ₁) (z_of χ₂) ≤ 2 * hAB.C_R * ‖χ₁ - χ₂‖ := by
    intro χ₁ χ₂ hχ₁ hχ₂
    rw [← norm_ofWC_sub, hg_fix χ₁ hχ₁, hg_fix χ₂ hχ₂]
    have h1 := hPhi_diff χ₁ χ₂ (g_of χ₁) (g_of χ₂) (hg_norm χ₁ hχ₁) (hg_norm χ₂ hχ₂)
    have hfp1 : Phi χ₁ (g_of χ₁) = g_of χ₁ := hg_fix χ₁ hχ₁
    have hfp2 : Phi χ₂ (g_of χ₂) = g_of χ₂ := hg_fix χ₂ hχ₂
    rw [hfp1, hfp2] at h1
    linarith
  have hR_eq : ∀ (χ : hAB.XL L) (hχ : ‖χ‖ ≤ ε₀), ∀ t ∈ Set.Ico (0 : ℝ) 1,
      (z_of χ).val t - (hAB.linOp_Ua L hL' (z_of χ)).val t -
        (hAB.H_L L hL' (hAB.Pi_L L hL' (Γ_L χ))).val t
      = (hAB.H_L L hL' χ).val t - (hAB.F_a L hL').val t +
          (hAB.B_L L hL' (z_of χ) (z_of χ)).val t := by
    intro χ hχ t ht
    have hinv := hAB.R_L_right_inv L hL' (rhsCurve χ (toWC (g_of χ))) t ht
    have hB_eq : (hAB.B_L L hL' (toWC (g_of χ)) (toWC (g_of χ))).val t =
        (hAB.B_L L hL' (z_of χ) (z_of χ)).val t := by
      have hdist0 : yDist (hAB.B_L L hL' (z_of χ) (z_of χ))
          (hAB.B_L L hL' (toWC (g_of χ)) (toWC (g_of χ))) = 0 := by
        apply le_antisymm _ (yDist_nonneg _ _)
        have h1 := hAB.B_L_diff L hL' (z_of χ) (toWC (g_of χ))
        rw [hz_eq_toWC χ hχ, mul_zero] at h1
        exact h1
      exact (val_eq_of_yDist_zero hdist0 ht).symm
    change (z_of χ).val t - (hAB.linOp_Ua L hL' (z_of χ)).val t -
        (hAB.H_L L hL' (hAB.Pi_L L hL' (Γ_L χ))).val t =
      (hAB.H_L L hL' χ).val t - (hAB.F_a L hL').val t +
        (hAB.B_L L hL' (toWC (g_of χ)) (toWC (g_of χ))).val t at hinv
    rw [hB_eq] at hinv
    exact hinv
  have hPi_eq : ∀ χ : hAB.XL L, ‖χ‖ ≤ ε₀ →
      hAB.Pi_L L hL' (Γ_L χ) = (z_of χ).val 0 - χ := by
    intro χ hχ
    have h0 := hR_eq χ hχ 0 ⟨le_rfl, zero_lt_one⟩
    rw [hAB.linOp_Ua_zero_t, hAB.H_L_zero_t, hAB.H_L_zero_t, hAB.F_a_zero_t, hAB.B_L_zero_t] at h0
    rw [sub_zero, sub_zero, add_zero] at h0
    calc hAB.Pi_L L hL' (Γ_L χ)
        = (z_of χ).val 0 - ((z_of χ).val 0 - hAB.Pi_L L hL' (Γ_L χ)) := by abel
      _ = (z_of χ).val 0 - χ := by rw [h0]
  refine ⟨Γ_L, z_of, ?_, ?_, ?_, ?_⟩
  · -- ‖Γ_L χ‖ ≤ C₀
    intro χ hχ
    rw [← (hAB.Pi_L L hL').norm_map (Γ_L χ), hPi_eq χ hχ]
    calc ‖(z_of χ).val 0 - χ‖
        ≤ ‖(z_of χ).val 0‖ + ‖χ‖ := norm_sub_le _ _
      _ ≤ yNorm (z_of χ) + ‖χ‖ := add_le_add (norm_val_zero_le_yNorm _) le_rfl
      _ ≤ r + ε₀ := add_le_add (hz_norm χ hχ) hχ
  · -- Lipschitz constant `2 * C_R + 1`
    intro χ₁ χ₂ hχ₁ hχ₂
    rw [← (hAB.Pi_L L hL').norm_map (Γ_L χ₁ - Γ_L χ₂), map_sub, hPi_eq χ₁ hχ₁, hPi_eq χ₂ hχ₂]
    have hrew : ((z_of χ₁).val 0 - χ₁) - ((z_of χ₂).val 0 - χ₂)
        = ((z_of χ₁).val 0 - (z_of χ₂).val 0) - (χ₁ - χ₂) := by abel
    rw [hrew]
    calc ‖((z_of χ₁).val 0 - (z_of χ₂).val 0) - (χ₁ - χ₂)‖
        ≤ ‖(z_of χ₁).val 0 - (z_of χ₂).val 0‖ + ‖χ₁ - χ₂‖ := norm_sub_le _ _
      _ ≤ yDist (z_of χ₁) (z_of χ₂) + ‖χ₁ - χ₂‖ := add_le_add (norm_val_zero_sub_le_yDist _ _) le_rfl
      _ ≤ 2 * hAB.C_R * ‖χ₁ - χ₂‖ + ‖χ₁ - χ₂‖ := add_le_add (hz_lip χ₁ χ₂ hχ₁ hχ₂) le_rfl
      _ = (2 * hAB.C_R + 1) * ‖χ₁ - χ₂‖ := by ring
  · -- Continuity, mild equation, and two-sided `(1 - t)^{-1/4}` bounds for `U = U_a + z_of χ`
    intro χ hχ
    dsimp only
    refine ⟨(hAB.U_a_cont L hL').add (z_of χ).cont, ?_, ?_⟩
    · intro t ht
      have h1 := hR_eq χ hχ t ht
      have h2 := hAB.F_a_def L hL' t ht
      have h3 := hAB.linOp_Ua_def L hL' (z_of χ) t ht
      have hH : (hAB.H_L L hL' (hAB.U_a L hL' 0 + χ + hAB.Pi_L L hL' (Γ_L χ))).val t
          = (hAB.H_L L hL' (hAB.U_a L hL' 0)).val t + (hAB.H_L L hL' χ).val t +
              (hAB.H_L L hL' (hAB.Pi_L L hL' (Γ_L χ))).val t := by
        rw [hAB.H_L_add, hAB.H_L_add]
      rw [hH, h3]
      rw [h2] at h1
      have hsub : hAB.U_a L hL' t + (z_of χ).val t -
          ((hAB.H_L L hL' (hAB.U_a L hL' 0)).val t + (hAB.H_L L hL' χ).val t +
            (hAB.H_L L hL' (hAB.Pi_L L hL' (Γ_L χ))).val t +
          (hAB.B_L_path L hL' (hAB.U_a L hL') (hAB.U_a L hL') t +
            (hAB.linOp_Ua L hL' (z_of χ)).val t + (hAB.B_L L hL' (z_of χ) (z_of χ)).val t)) = 0 := by
        have hzero := sub_eq_zero.mpr h1
        convert hzero using 1
        abel
      exact sub_eq_zero.mp hsub
    · intro t ht
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have h1t_le1 : 1 - t ≤ 1 := by linarith [ht.1]
      have hpow_pos : 0 < (1 - t) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos h1t _
      have hpow_inv : (1 - t) ^ (-(1 / 4 : ℝ)) = ((1 - t) ^ ((1 : ℝ) / 4))⁻¹ :=
        Real.rpow_neg h1t.le _
      have hUa := hAB.U_a_bounds L hL' t ht
      have hz_t : (1 - t) ^ ((1 : ℝ) / 4) * ‖(z_of χ).val t‖ ≤ r := by
        have hpow_le : (1 - t) ^ ((1 : ℝ) / 4) ≤ (1 - t) ^ ((1 : ℝ) / 4 - hAB.κ) :=
          Real.rpow_le_rpow_of_exponent_ge h1t h1t_le1 (by linarith [hAB.hκ_pos])
        have h1 : (1 - t) ^ ((1 : ℝ) / 4) * ‖(z_of χ).val t‖
            ≤ (1 - t) ^ ((1 : ℝ) / 4 - hAB.κ) * ‖(z_of χ).val t‖ :=
          mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
        exact h1.trans ((le_ciSup (z_of χ).bdd ⟨t, ht⟩).trans (hz_norm χ hχ))
      have hL_small : hAB.C_1 * L ^ (-(1 / 2 : ℝ)) + r ≤ hAB.c_star / 2 := by
        have hmul : hAB.C_1 * L ^ (-(1 / 2 : ℝ)) ≤ hAB.C_1 * L₀ ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hL_pow hAB.hC1.le
        have hsm : hAB.C_1 * L₀ ^ (-(1 / 2 : ℝ)) + r ≤ hAB.c_star / 2 := hsmall
        linarith
      have hlo : c ≤ (1 - t) ^ ((1 : ℝ) / 4) * ‖hAB.U_a L hL' t + (z_of χ).val t‖ := by
        have htri : ‖hAB.U_a L hL' t‖ - ‖(z_of χ).val t‖ ≤ ‖hAB.U_a L hL' t + (z_of χ).val t‖ := by
          have h := norm_add_le (hAB.U_a L hL' t + (z_of χ).val t) (-(z_of χ).val t)
          simp only [add_neg_cancel_right, norm_neg] at h; linarith
        have hmul := mul_le_mul_of_nonneg_left htri hpow_pos.le
        rw [mul_sub] at hmul
        dsimp [c]; linarith [hUa.1]
      have hhi : (1 - t) ^ ((1 : ℝ) / 4) * ‖hAB.U_a L hL' t + (z_of χ).val t‖ ≤ C := by
        have htri : ‖hAB.U_a L hL' t + (z_of χ).val t‖ ≤ ‖hAB.U_a L hL' t‖ + ‖(z_of χ).val t‖ :=
          norm_add_le _ _
        have hmul := mul_le_mul_of_nonneg_left htri hpow_pos.le
        rw [mul_add] at hmul
        dsimp [C]; linarith [hUa.2]
      rw [hpow_inv]
      constructor
      · rw [← div_eq_mul_inv, div_le_iff₀ hpow_pos]; linarith
      · rw [← div_eq_mul_inv, le_div_iff₀ hpow_pos]; linarith
  · -- Smooth-solution clause via `hAB.general_scaling_smooth`
    intro χ_sm v₀
    dsimp only
    intro hχ hv₀ t ht0 htlt
    set χ := hAB.invRescale L hL' χ_sm
    let U : ℝ → hAB.XL L := fun s => hAB.U_a L hL' s + (z_of χ).val s
    have hv₀_inv : hAB.invRescale L hL' v₀ =
        hAB.U_a L hL' 0 + χ + hAB.Pi_L L hL' (Γ_L χ) := by
      let w1 := smoothFieldAdd (hAB.baseRescaled L hL') χ_sm
      have h1 : hAB.invRescale L hL' w1 =
          hAB.invRescale L hL' (hAB.baseRescaled L hL') + χ :=
        hAB.invRescale_add L hL' (hAB.baseRescaled L hL') χ_sm w1 (fun _ => rfl)
      have h2 : hAB.invRescale L hL' v₀ =
          hAB.invRescale L hL' w1 + hAB.invRescale L hL' (hAB.corrRescaled L hL' (Γ_L χ)) :=
        hAB.invRescale_add L hL' w1 (hAB.corrRescaled L hL' (Γ_L χ)) v₀ hv₀
      rw [h2, h1, ← hAB.U_a_zero L hL', hAB.corrRescaled_inv L hL' (Γ_L χ)]
    have hU_cont : ContinuousOn U (Set.Ico (0 : ℝ) 1) :=
      (hAB.U_a_cont L hL').add (z_of χ).cont
    have hU_mild : ∀ s ∈ Set.Ico (0 : ℝ) 1,
        U s = (hAB.H_L L hL' (hAB.invRescale L hL' v₀)).val s + hAB.B_L_path L hL' U U s := by
      intro s hs
      rw [hv₀_inv]
      have h1 := hR_eq χ hχ s hs
      have h2 := hAB.F_a_def L hL' s hs
      have h3 := hAB.linOp_Ua_def L hL' (z_of χ) s hs
      have hH : (hAB.H_L L hL' (hAB.U_a L hL' 0 + χ + hAB.Pi_L L hL' (Γ_L χ))).val s
          = (hAB.H_L L hL' (hAB.U_a L hL' 0)).val s + (hAB.H_L L hL' χ).val s +
              (hAB.H_L L hL' (hAB.Pi_L L hL' (Γ_L χ))).val s := by
        rw [hAB.H_L_add, hAB.H_L_add]
      dsimp [U]
      rw [hH, h3]
      rw [h2] at h1
      have hsub : hAB.U_a L hL' s + (z_of χ).val s -
          ((hAB.H_L L hL' (hAB.U_a L hL' 0)).val s + (hAB.H_L L hL' χ).val s +
            (hAB.H_L L hL' (hAB.Pi_L L hL' (Γ_L χ))).val s +
          (hAB.B_L_path L hL' (hAB.U_a L hL') (hAB.U_a L hL') s +
            (hAB.linOp_Ua L hL' (z_of χ)).val s + (hAB.B_L L hL' (z_of χ) (z_of χ)).val s)) = 0 := by
        have hzero := sub_eq_zero.mpr h1
        convert hzero using 1
        abel
      exact sub_eq_zero.mp hsub
    exact hAB.general_scaling_smooth L hL' v₀ U hU_cont hU_mild t ht0 htlt

/-! ### 4. Smooth Continuity of Base, Correction, and Joint Target Family (§4.2) -/

/-- Smooth continuity of `L ↦ baseRescaled L` proved from `SmoothCompactFourierInput` + AB (5.1). -/
theorem baseRescaled_smooth_cont
    (prof : AlpoegeBuckmasterProfileHypothesis)
    (hAB : AlpoegeBuckmasterAnalyticInput prof)
    (hFourier : SmoothCompactFourierInput) :
    IsSmoothContinuous (fun L : {L : ℝ // hAB.L_min ≤ L} => hAB.baseRescaled L.1 L.2) := by
  let F : ℝ → Vec3R → Vec3R := fun L x =>
    euclidCurl (fun z : Vec3R => hAB.η_cut ((8 : ℝ) • z) • hAB.vecPot (L • z)) x
  apply hFourier.cont_of_smooth_compact hAB.L_min F
  · -- Prove `ContDiff ℝ ∞ (fun p : ℝ × Vec3R => F p.1 p.2)` by expanding each partial derivative!
    let G : ℝ × Vec3R → Vec3R := fun p => hAB.η_cut ((8 : ℝ) • p.2) • hAB.vecPot (p.1 • p.2)
    have hG_smooth : ContDiff ℝ ∞ G := by
      have hη : ContDiff ℝ ∞ (fun p : ℝ × Vec3R => hAB.η_cut ((8 : ℝ) • p.2)) :=
        hAB.η_cut_smooth.comp (contDiff_snd.const_smul (8 : ℝ))
      have hvp : ContDiff ℝ ∞ (fun p : ℝ × Vec3R => hAB.vecPot (p.1 • p.2)) :=
        hAB.vecPot_smooth.comp (contDiff_fst.smul contDiff_snd)
      exact hη.smul hvp
    have hpartial : ∀ (i j : Fin 3),
        ContDiff ℝ ∞ (fun p : ℝ × Vec3R =>
          fderiv ℝ (fun z : Vec3R => hAB.η_cut ((8 : ℝ) • z) • hAB.vecPot (p.1 • z) |> (· j)) p.2
            (EuclideanSpace.single i (1 : ℝ))) := by
      intro i j
      -- Express `fderiv_z (G (L, z) j) x (e_i)` as `fderiv (fun p => G p j) (L, x) (0, e_i)`!
      let Gj : ℝ × Vec3R → ℝ := fun p => G p j
      have hGj : ContDiff ℝ ∞ Gj :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hG_smooth
      have heq : (fun p : ℝ × Vec3R =>
          fderiv ℝ (fun z : Vec3R => (hAB.η_cut ((8 : ℝ) • z) • hAB.vecPot (p.1 • z)) j) p.2
            (EuclideanSpace.single i (1 : ℝ)))
          = (fun p : ℝ × Vec3R =>
              fderiv ℝ Gj p ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))) := by
        ext p
        have hcomp : (fun z : Vec3R => (hAB.η_cut ((8 : ℝ) • z) • hAB.vecPot (p.1 • z)) j)
            = Gj ∘ (fun z : Vec3R => (p.1, z)) := rfl
        rw [hcomp]
        have hd1 : DifferentiableAt ℝ Gj (p.1, p.2) :=
          (hGj.differentiable (by simp)).differentiableAt
        have hd2 : HasFDerivAt (fun z : Vec3R => (p.1, z)) (ContinuousLinearMap.inr ℝ ℝ Vec3R) p.2 :=
          (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
        have hchain := hd1.hasFDerivAt.comp p.2 hd2
        rw [hchain.fderiv]
        rfl
      rw [heq]
      have hfd : ContDiff ℝ ∞ (fderiv ℝ Gj) := hGj.fderiv_right (by simp)
      exact hfd.clm_apply contDiff_const
    -- Assemble the 3 components of `euclidCurl`
    unfold F euclidCurl
    have hcomp_smooth : ∀ k : Fin 3, ContDiff ℝ ∞ (fun p : ℝ × Vec3R =>
        (![fderiv ℝ (fun z => (hAB.η_cut ((8 : ℝ) • z) • hAB.vecPot (p.1 • z)) 2) p.2 (EuclideanSpace.single 1 1) -
            fderiv ℝ (fun z => (hAB.η_cut ((8 : ℝ) • z) • hAB.vecPot (p.1 • z)) 1) p.2 (EuclideanSpace.single 2 1),
           fderiv ℝ (fun z => (hAB.η_cut ((8 : ℝ) • z) • hAB.vecPot (p.1 • z)) 0) p.2 (EuclideanSpace.single 2 1) -
            fderiv ℝ (fun z => (hAB.η_cut ((8 : ℝ) • z) • hAB.vecPot (p.1 • z)) 2) p.2 (EuclideanSpace.single 0 1),
           fderiv ℝ (fun z => (hAB.η_cut ((8 : ℝ) • z) • hAB.vecPot (p.1 • z)) 1) p.2 (EuclideanSpace.single 0 1) -
            fderiv ℝ (fun z => (hAB.η_cut ((8 : ℝ) • z) • hAB.vecPot (p.1 • z)) 0) p.2 (EuclideanSpace.single 1 1)] : Fin 3 → ℝ) k) := by
      intro k
      fin_cases k
      · exact (hpartial 1 2).sub (hpartial 2 1)
      · exact (hpartial 2 0).sub (hpartial 0 2)
      · exact (hpartial 0 1).sub (hpartial 1 0)
    exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp
      (contDiff_pi.mpr hcomp_smooth)
  · -- Support bound: for `‖x‖ > 1/4`, `η_cut(8 z) = 0` on a neighborhood of `x`, so curl is 0!
    intro L _ x hx
    have hnhds : ∀ᶠ z in nhds x, hAB.η_cut ((8 : ℝ) • z) = 0 := by
      have hopen : IsOpen {z : Vec3R | (1 / 4 : ℝ) < ‖z‖} :=
        isOpen_lt continuous_const continuous_norm
      refine Filter.eventually_of_mem (hopen.mem_nhds hx) (fun z hz => ?_)
      have hz' : (1 / 4 : ℝ) < ‖z‖ := hz
      apply hAB.η_cut_support
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith
    have hfd_zero : ∀ i j : Fin 3,
        fderiv ℝ (fun z : Vec3R => (hAB.η_cut ((8 : ℝ) • z) • hAB.vecPot (L • z)) j) x
          (EuclideanSpace.single i (1 : ℝ)) = 0 := by
      intro i j
      have hev : (fun z : Vec3R => (hAB.η_cut ((8 : ℝ) • z) • hAB.vecPot (L • z)) j)
          =ᶠ[nhds x] (fun _ : Vec3R => (0 : ℝ)) :=
        hnhds.mono (fun z hz => by simp [hz])
      rw [hev.fderiv_eq]
      simp
    unfold F euclidCurl
    ext k
    fin_cases k
    · change fderiv ℝ (fun z : Vec3R => (hAB.η_cut ((8 : ℝ) • z) • hAB.vecPot (L • z)) 2) x
          (EuclideanSpace.single 1 1) -
        fderiv ℝ (fun z : Vec3R => (hAB.η_cut ((8 : ℝ) • z) • hAB.vecPot (L • z)) 1) x
          (EuclideanSpace.single 2 1) = 0
      rw [hfd_zero 1 2, hfd_zero 2 1, sub_self]
    · change fderiv ℝ (fun z : Vec3R => (hAB.η_cut ((8 : ℝ) • z) • hAB.vecPot (L • z)) 0) x
          (EuclideanSpace.single 2 1) -
        fderiv ℝ (fun z : Vec3R => (hAB.η_cut ((8 : ℝ) • z) • hAB.vecPot (L • z)) 2) x
          (EuclideanSpace.single 0 1) = 0
      rw [hfd_zero 2 0, hfd_zero 0 2, sub_self]
    · change fderiv ℝ (fun z : Vec3R => (hAB.η_cut ((8 : ℝ) • z) • hAB.vecPot (L • z)) 1) x
          (EuclideanSpace.single 0 1) -
        fderiv ℝ (fun z : Vec3R => (hAB.η_cut ((8 : ℝ) • z) • hAB.vecPot (L • z)) 0) x
          (EuclideanSpace.single 1 1) = 0
      rw [hfd_zero 0 1, hfd_zero 1 0, sub_self]
  · intro L x hx
    exact hAB.baseRescaled_eval L.1 L.2 x hx

/-- Smooth continuity of `L ↦ corrRescaled L a` for fixed `a ∈ E`, proved from
`SmoothCompactFourierInput` + `realizeE`. -/
theorem corrRescaled_smooth_cont_L
    (prof : AlpoegeBuckmasterProfileHypothesis)
    (hAB : AlpoegeBuckmasterAnalyticInput prof)
    (hFourier : SmoothCompactFourierInput)
    (a : hAB.E) :
    IsSmoothContinuous (fun L : {L : ℝ // hAB.L_min ≤ L} => hAB.corrRescaled L.1 L.2 a) := by
  let F : ℝ → Vec3R → Vec3R := fun L x => L • hAB.realizeE a (L • x)
  apply hFourier.cont_of_smooth_compact hAB.L_min F
  · exact contDiff_fst.smul ((hAB.realizeE_smooth a).comp (contDiff_fst.smul contDiff_snd))
  · intro L hL x hx
    dsimp [F]
    have hLpos : 0 < L := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hAB.hL_min) hL
    have hnorm : hAB.L_min / 8 < ‖L • x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hLpos]
      nlinarith
    rw [hAB.realizeE_support a _ hnorm, smul_zero]
  · intro L x hx
    exact hAB.corrRescaled_eval L.1 L.2 a x hx

/-- Joint smooth continuity of `(L, a) ↦ baseRescaled L + corrRescaled L a` on
`{L // L_min ≤ L} × E`, proved from `baseRescaled_smooth_cont`, `corrRescaled_smooth_cont_L`,
and `FiniteDimensional ℝ E`. -/
theorem joint_target_smooth_continuous
    (prof : AlpoegeBuckmasterProfileHypothesis)
    (hAB : AlpoegeBuckmasterAnalyticInput prof)
    (hFourier : SmoothCompactFourierInput)
    (V : {L : ℝ // hAB.L_min ≤ L} × hAB.E → SmoothField)
    (hV_eq : ∀ (p : {L : ℝ // hAB.L_min ≤ L} × hAB.E) (k : Freq),
      (V p).hat k = (hAB.baseRescaled p.1.1 p.1.2).hat k +
        (hAB.corrRescaled p.1.1 p.1.2 p.2).hat k) :
    IsSmoothContinuous V := by
  have hbase := baseRescaled_smooth_cont prof hAB hFourier
  -- Pick a finite ℝ-basis `b` of `hAB.E`
  let d := Module.finrank ℝ hAB.E
  let b : Module.Basis (Fin d) ℝ hAB.E := Module.finBasis ℝ hAB.E
  have hcorr_basis : ∀ i : Fin d,
      IsSmoothContinuous (fun L : {L : ℝ // hAB.L_min ≤ L} => hAB.corrRescaled L.1 L.2 (b i)) :=
    fun i => corrRescaled_smooth_cont_L prof hAB hFourier (b i)
  -- Linear expansion of `(corrRescaled L a).hat k` in the basis `b`
  have hcorr_expand : ∀ (L : {L : ℝ // hAB.L_min ≤ L}) (a : hAB.E) (k : Freq),
      (hAB.corrRescaled L.1 L.2 a).hat k =
        ∑ i : Fin d, ((b.repr a i : ℝ) : ℂ) • (hAB.corrRescaled L.1 L.2 (b i)).hat k := by
    intro L a k
    have ha : a = ∑ i : Fin d, (b.repr a i) • b i := (b.sum_repr a).symm
    have hsum : ∀ (S : Finset (Fin d)) (c : Fin d → ℝ),
        (hAB.corrRescaled L.1 L.2 (∑ i ∈ S, c i • b i)).hat k =
          ∑ i ∈ S, ((c i : ℝ) : ℂ) • (hAB.corrRescaled L.1 L.2 (b i)).hat k := by
      intro S c
      induction S using Finset.induction_on with
      | empty =>
        have hzero : (hAB.corrRescaled L.1 L.2 0).hat k = 0 := by
          have := hAB.corrRescaled_smul L.1 L.2 0 0 k
          simpa using this
        simpa using hzero
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj, hAB.corrRescaled_add,
          hAB.corrRescaled_smul, ih]
    conv_lhs => rw [ha]
    exact hsum Finset.univ (fun i => b.repr a i)
  -- Coordinate functionals `a ↦ b.repr a i` are continuous on finite-dimensional `hAB.E`
  have hcoord_cont : ∀ i : Fin d, Continuous (fun a : hAB.E => b.repr a i) := fun i =>
    LinearMap.continuous_of_finiteDimensional (b.coord i)
  -- Now verify `IsSmoothContinuous V` directly!
  intro m p₀ ε hε
  obtain ⟨L₀, a₀⟩ := p₀
  -- Base neighborhood for ε / 2
  obtain ⟨U_base, hU_base, hbase_lt⟩ := hbase m L₀ (ε / 2) (half_pos hε)
  by_cases hd0 : d = 0
  · refine ⟨U_base ×ˢ Set.univ, prod_mem_nhds hU_base Filter.univ_mem, fun p hp => ?_⟩
    have hdiff_eq : ∀ k : Freq, (V p).hat k - (V (L₀, a₀)).hat k =
        (hAB.baseRescaled p.1.1 p.1.2).hat k - (hAB.baseRescaled L₀.1 L₀.2).hat k := by
      intro k
      rw [hV_eq p k, hV_eq (L₀, a₀) k, hcorr_expand p.1 p.2 k, hcorr_expand L₀ a₀ k]
      have hemp : (Finset.univ : Finset (Fin d)) = ∅ := by
        ext i; exfalso; have hi := i.2; omega
      simp [hemp]
    have hsd : smoothDist m (V p) (V (L₀, a₀)) =
        smoothDist m (hAB.baseRescaled p.1.1 p.1.2) (hAB.baseRescaled L₀.1 L₀.2) := by
      unfold smoothDist; congr 1; ext k; rw [hdiff_eq k]
    rw [hsd]
    exact (hbase_lt p.1 hp.1).trans (half_lt_self hε)
  · have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    -- For each basis vector i : Fin d, define its smooth seminorm norm `M_i` at L₀
    let M_i (i : Fin d) : ℝ :=
      ∑' k : Freq, (1 + freqNorm k) ^ m * ‖(hAB.corrRescaled L₀.1 L₀.2 (b i)).hat k‖
    have hMi_nn : ∀ i : Fin d, 0 ≤ M_i i := fun i =>
      tsum_nonneg (fun k => mul_nonneg (by have : 0 ≤ freqNorm k := Real.sqrt_nonneg _; positivity) (norm_nonneg _))
    -- Choose neighborhoods U_L i of L₀ and U_a i of a₀
    have hneigh : ∀ i : Fin d,
        ∃ (UL : Set {L : ℝ // hAB.L_min ≤ L}) (Ua : Set hAB.E),
          UL ∈ nhds L₀ ∧ Ua ∈ nhds a₀ ∧
          (∀ L ∈ UL, smoothDist m (hAB.corrRescaled L.1 L.2 (b i))
            (hAB.corrRescaled L₀.1 L₀.2 (b i)) < ε / (4 * (d : ℝ) * (|b.repr a₀ i| + 2))) ∧
          (∀ a ∈ Ua, |b.repr a i - b.repr a₀ i| < min 1 (ε / (4 * (d : ℝ) * (M_i i + 1)))) := by
      intro i
      obtain ⟨UL, hUL, hUL_lt⟩ := hcorr_basis i m L₀
        (ε / (4 * (d : ℝ) * (|b.repr a₀ i| + 2))) (by positivity)
      have hδa : 0 < min (1 : ℝ) (ε / (4 * (d : ℝ) * (M_i i + 1))) :=
        lt_min zero_lt_one (by have := hMi_nn i; positivity)
      have hUa_mem : {a : hAB.E | |b.repr a i - b.repr a₀ i| <
          min 1 (ε / (4 * (d : ℝ) * (M_i i + 1)))} ∈ nhds a₀ := by
        have hcont := (hcoord_cont i).continuousAt (x := a₀)
        rw [Metric.continuousAt_iff] at hcont
        obtain ⟨δ, hδpos, hδ⟩ := hcont _ hδa
        exact Filter.mem_of_superset (Metric.ball_mem_nhds a₀ hδpos) (fun a ha => by
          simpa [Real.dist_eq] using hδ ha)
      exact ⟨UL, _, hUL, hUa_mem, hUL_lt, fun _ ha => ha⟩
    choose UL Ua hUL hUa hUL_lt hUa_lt using hneigh
    let U_L_all := U_base ∩ ⋂ i : Fin d, UL i
    let U_a_all := ⋂ i : Fin d, Ua i
    have hUL_all : U_L_all ∈ nhds L₀ :=
      Filter.inter_mem hU_base (Filter.iInter_mem.mpr hUL)
    have hUa_all : U_a_all ∈ nhds a₀ := Filter.iInter_mem.mpr hUa
    refine ⟨U_L_all ×ˢ U_a_all, prod_mem_nhds hUL_all hUa_all, fun p hp => ?_⟩
    obtain ⟨L, a⟩ := p
    have hL_base : L ∈ U_base := hp.1.1
    have hL_i : ∀ i : Fin d, L ∈ UL i := fun i => Set.mem_iInter.mp hp.1.2 i
    have ha_i : ∀ i : Fin d, a ∈ Ua i := fun i => Set.mem_iInter.mp hp.2 i
    -- Pointwise triangle bound at every mode k:
    -- ‖(V(L,a) - V(L₀,a₀)).hat k‖ ≤ ‖base_diff k‖ + ∑ i, (|c_i(a)| * ‖corr_diff_i k‖ + |c_i(a) - c_i(a₀)| * ‖corr_0_i k‖)
    have hterm_le : ∀ k : Freq,
        (1 + freqNorm k) ^ m * ‖(V (L, a)).hat k - (V (L₀, a₀)).hat k‖ ≤
          (1 + freqNorm k) ^ m * ‖(hAB.baseRescaled L.1 L.2).hat k - (hAB.baseRescaled L₀.1 L₀.2).hat k‖ +
          ∑ i : Fin d,
            ((|b.repr a₀ i| + 1) *
              ((1 + freqNorm k) ^ m * ‖(hAB.corrRescaled L.1 L.2 (b i)).hat k -
                (hAB.corrRescaled L₀.1 L₀.2 (b i)).hat k‖) +
             |b.repr a i - b.repr a₀ i| *
              ((1 + freqNorm k) ^ m * ‖(hAB.corrRescaled L₀.1 L₀.2 (b i)).hat k‖)) := by
      intro k
      have hfn : 0 ≤ freqNorm k := Real.sqrt_nonneg _
      have hw : 0 ≤ (1 + freqNorm k) ^ m := by positivity
      have hsplit : (V (L, a)).hat k - (V (L₀, a₀)).hat k =
          ((hAB.baseRescaled L.1 L.2).hat k - (hAB.baseRescaled L₀.1 L₀.2).hat k) +
          ∑ i : Fin d,
            (((b.repr a i : ℝ) : ℂ) • ((hAB.corrRescaled L.1 L.2 (b i)).hat k -
              (hAB.corrRescaled L₀.1 L₀.2 (b i)).hat k) +
             (((b.repr a i - b.repr a₀ i : ℝ) : ℂ) • (hAB.corrRescaled L₀.1 L₀.2 (b i)).hat k)) := by
        rw [hV_eq (L, a) k, hV_eq (L₀, a₀) k, hcorr_expand L a k, hcorr_expand L₀ a₀ k]
        have hsum_sub : ∑ i : Fin d, ((b.repr a i : ℝ) : ℂ) • (hAB.corrRescaled L.1 L.2 (b i)).hat k -
            ∑ i : Fin d, ((b.repr a₀ i : ℝ) : ℂ) • (hAB.corrRescaled L₀.1 L₀.2 (b i)).hat k =
            ∑ i : Fin d,
              (((b.repr a i : ℝ) : ℂ) • ((hAB.corrRescaled L.1 L.2 (b i)).hat k -
                (hAB.corrRescaled L₀.1 L₀.2 (b i)).hat k) +
               (((b.repr a i - b.repr a₀ i : ℝ) : ℂ) • (hAB.corrRescaled L₀.1 L₀.2 (b i)).hat k)) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro i _
          rw [smul_sub, Complex.ofReal_sub, sub_smul]; abel
        rw [← hsum_sub]; abel
      have hnorm_sum : ‖(V (L, a)).hat k - (V (L₀, a₀)).hat k‖ ≤
          ‖(hAB.baseRescaled L.1 L.2).hat k - (hAB.baseRescaled L₀.1 L₀.2).hat k‖ +
          ∑ i : Fin d,
            ((|b.repr a₀ i| + 1) * ‖(hAB.corrRescaled L.1 L.2 (b i)).hat k -
                (hAB.corrRescaled L₀.1 L₀.2 (b i)).hat k‖ +
             |b.repr a i - b.repr a₀ i| * ‖(hAB.corrRescaled L₀.1 L₀.2 (b i)).hat k‖) := by
        rw [hsplit]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          have hca : |b.repr a i| ≤ |b.repr a₀ i| + 1 := by
            have h1 : |b.repr a i - b.repr a₀ i| < 1 := (hUa_lt i a (ha_i i)).trans_le (min_le_left _ _)
            have h2 := abs_sub_abs_le_abs_sub (b.repr a i) (b.repr a₀ i)
            linarith
          exact mul_le_mul_of_nonneg_right hca (norm_nonneg _)
        · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      calc (1 + freqNorm k) ^ m * ‖(V (L, a)).hat k - (V (L₀, a₀)).hat k‖
          ≤ (1 + freqNorm k) ^ m * (‖(hAB.baseRescaled L.1 L.2).hat k -
              (hAB.baseRescaled L₀.1 L₀.2).hat k‖ +
            ∑ i : Fin d,
              ((|b.repr a₀ i| + 1) * ‖(hAB.corrRescaled L.1 L.2 (b i)).hat k -
                  (hAB.corrRescaled L₀.1 L₀.2 (b i)).hat k‖ +
               |b.repr a i - b.repr a₀ i| * ‖(hAB.corrRescaled L₀.1 L₀.2 (b i)).hat k‖)) :=
            mul_le_mul_of_nonneg_left hnorm_sum hw
        _ = _ := by
            rw [mul_add, Finset.mul_sum]
            congr 1; apply Finset.sum_congr rfl; intro i _; ring
    -- Summability of each piece
    have hsm_diff : ∀ u v : SmoothField,
        Summable (fun k : Freq => (1 + freqNorm k) ^ m * ‖u.hat k - v.hat k‖) := by
      intro u v
      have hnn : ∀ k : Freq, 0 ≤ (1 + freqNorm k) ^ m := fun k => by
        have : 0 ≤ freqNorm k := Real.sqrt_nonneg _; positivity
      refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hnn k) (norm_nonneg _)) (fun k => ?_)
        ((u.rapid_decay m).add (v.rapid_decay m))
      calc (1 + freqNorm k) ^ m * ‖u.hat k - v.hat k‖
          ≤ (1 + freqNorm k) ^ m * (‖u.hat k‖ + ‖v.hat k‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hnn k)
        _ = (1 + freqNorm k) ^ m * ‖u.hat k‖ + (1 + freqNorm k) ^ m * ‖v.hat k‖ := by ring
    have hsm_rhs : Summable (fun k : Freq =>
        (1 + freqNorm k) ^ m * ‖(hAB.baseRescaled L.1 L.2).hat k - (hAB.baseRescaled L₀.1 L₀.2).hat k‖ +
        ∑ i : Fin d,
          ((|b.repr a₀ i| + 1) *
            ((1 + freqNorm k) ^ m * ‖(hAB.corrRescaled L.1 L.2 (b i)).hat k -
              (hAB.corrRescaled L₀.1 L₀.2 (b i)).hat k‖) +
           |b.repr a i - b.repr a₀ i| *
            ((1 + freqNorm k) ^ m * ‖(hAB.corrRescaled L₀.1 L₀.2 (b i)).hat k‖))) :=
      (hsm_diff _ _).add (summable_sum (fun i _ =>
        ((hsm_diff _ _).mul_left _).add (((hAB.corrRescaled L₀.1 L₀.2 (b i)).rapid_decay m).mul_left _)))
    have htsum_le := (hsm_diff (V (L, a)) (V (L₀, a₀))).tsum_le_tsum hterm_le hsm_rhs
    rw [Summable.tsum_add (hsm_diff _ _) (summable_sum (fun i _ =>
      ((hsm_diff _ _).mul_left _).add (((hAB.corrRescaled L₀.1 L₀.2 (b i)).rapid_decay m).mul_left _))),
      Summable.tsum_finsetSum (fun i _ =>
        ((hsm_diff _ _).mul_left _).add (((hAB.corrRescaled L₀.1 L₀.2 (b i)).rapid_decay m).mul_left _))]
      at htsum_le
    have hsum_i_lt : ∑ i : Fin d,
        ∑' k : Freq,
          ((|b.repr a₀ i| + 1) *
            ((1 + freqNorm k) ^ m * ‖(hAB.corrRescaled L.1 L.2 (b i)).hat k -
              (hAB.corrRescaled L₀.1 L₀.2 (b i)).hat k‖) +
           |b.repr a i - b.repr a₀ i| *
            ((1 + freqNorm k) ^ m * ‖(hAB.corrRescaled L₀.1 L₀.2 (b i)).hat k‖))
        < ε / 2 := by
      have hterm_i : ∀ i : Fin d,
          ∑' k : Freq,
            ((|b.repr a₀ i| + 1) *
              ((1 + freqNorm k) ^ m * ‖(hAB.corrRescaled L.1 L.2 (b i)).hat k -
                (hAB.corrRescaled L₀.1 L₀.2 (b i)).hat k‖) +
             |b.repr a i - b.repr a₀ i| *
              ((1 + freqNorm k) ^ m * ‖(hAB.corrRescaled L₀.1 L₀.2 (b i)).hat k‖))
          < ε / (2 * (d : ℝ)) := by
        intro i
        rw [Summable.tsum_add ((hsm_diff _ _).mul_left _)
          (((hAB.corrRescaled L₀.1 L₀.2 (b i)).rapid_decay m).mul_left _),
          tsum_mul_left, tsum_mul_left]
        have h1 : (|b.repr a₀ i| + 1) *
            smoothDist m (hAB.corrRescaled L.1 L.2 (b i)) (hAB.corrRescaled L₀.1 L₀.2 (b i))
            < ε / (4 * (d : ℝ)) := by
          have hlt := hUL_lt i L (hL_i i)
          have hpos1 : 0 < |b.repr a₀ i| + 1 := by linarith [abs_nonneg (b.repr a₀ i)]
          have hpos2 : 0 < |b.repr a₀ i| + 2 := by linarith [abs_nonneg (b.repr a₀ i)]
          calc (|b.repr a₀ i| + 1) *
                smoothDist m (hAB.corrRescaled L.1 L.2 (b i)) (hAB.corrRescaled L₀.1 L₀.2 (b i))
              < (|b.repr a₀ i| + 1) * (ε / (4 * (d : ℝ) * (|b.repr a₀ i| + 2))) :=
                mul_lt_mul_of_pos_left hlt hpos1
            _ ≤ (|b.repr a₀ i| + 2) * (ε / (4 * (d : ℝ) * (|b.repr a₀ i| + 2))) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = ε / (4 * (d : ℝ)) := by field_simp [hpos2.ne', hdpos.ne']
        have h2 : |b.repr a i - b.repr a₀ i| * M_i i < ε / (4 * (d : ℝ)) := by
          have hlt := (hUa_lt i a (ha_i i)).trans_le (min_le_right _ _)
          have hMi1 : 0 < M_i i + 1 := by linarith [hMi_nn i]
          calc |b.repr a i - b.repr a₀ i| * M_i i
              ≤ |b.repr a i - b.repr a₀ i| * (M_i i + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
            _ < (ε / (4 * (d : ℝ) * (M_i i + 1))) * (M_i i + 1) :=
                mul_lt_mul_of_pos_right hlt hMi1
            _ = ε / (4 * (d : ℝ)) := by field_simp [hMi1.ne', hdpos.ne']
        change (|b.repr a₀ i| + 1) *
            smoothDist m (hAB.corrRescaled L.1 L.2 (b i)) (hAB.corrRescaled L₀.1 L₀.2 (b i)) +
          |b.repr a i - b.repr a₀ i| * M_i i < ε / (2 * (d : ℝ))
        linarith [show ε / (4 * (d : ℝ)) + ε / (4 * (d : ℝ)) = ε / (2 * (d : ℝ)) by ring]
      have hne_fin : (Finset.univ : Finset (Fin d)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hd0⟩, Finset.mem_univ _⟩
      calc ∑ i : Fin d, _
          < ∑ _ : Fin d, (ε / (2 * (d : ℝ))) := Finset.sum_lt_sum_of_nonempty hne_fin (fun i _ => hterm_i i)
        _ = (d : ℝ) * (ε / (2 * (d : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ε / 2 := by field_simp [hdpos.ne']
    have hbase_e := hbase_lt L hL_base
    change smoothDist m (V (L, a)) (V (L₀, a₀)) ≤
      smoothDist m (hAB.baseRescaled L.1 L.2) (hAB.baseRescaled L₀.1 L₀.2) + _ at htsum_le
    linarith

end CriticalBesovNS
