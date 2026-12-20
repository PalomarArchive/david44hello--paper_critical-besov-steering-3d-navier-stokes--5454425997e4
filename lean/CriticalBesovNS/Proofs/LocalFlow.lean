-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalBesovNS.Proofs.WienerCore
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

namespace CriticalBesovNS

open scoped BigOperators
open Filter Topology

/-! ## Section 3.1 (Part 1): Local Mild Flow in `C([0, T]; A)`, Uniqueness, Concatenation & Continuous Dependence -/

/-- The Banach space `C([0, T]; A)` of continuous Wiener-algebra paths on `[0, T]`. -/
abbrev PathSpace (T : ℝ) := C(Set.Icc (0 : ℝ) T, WienerField)

/-- Extend a path in `PathSpace T` by `0` outside `[0, T]`. -/
noncomputable def pathExtend {T : ℝ} (u : PathSpace T) (t : ℝ) : WienerField :=
  if ht : t ∈ Set.Icc (0 : ℝ) T then u ⟨t, ht⟩ else 0

lemma pathExtend_apply {T : ℝ} (u : PathSpace T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    pathExtend u t = u ⟨t, ht⟩ := by
  simp [pathExtend, ht]

lemma pathExtend_continuousOn {T : ℝ} (u : PathSpace T) :
    ContinuousOn (pathExtend u) (Set.Icc (0 : ℝ) T) := by
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hcont : ContinuousAt u ⟨t₀, ht₀⟩ := u.continuous.continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hbd⟩ := hcont ε hε
  refine ⟨δ, hδ, fun t ht hlt => ?_⟩
  rw [pathExtend_apply u ht, pathExtend_apply u ht₀]
  exact hbd hlt

lemma continuousOn_of_isMildSolOn {u0 : WienerField} {T : ℝ} {u : ℝ → WienerField}
    (hu : IsMildSolOn u0 T u) : ContinuousOn u (Set.Icc (0 : ℝ) T) := by
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hbd⟩ := hu.2.1 t₀ ht₀ ε hε
  refine ⟨δ, hδ, fun t ht hlt => ?_⟩
  exact hbd t ht (by simpa [Real.dist_eq] using hlt)

lemma isMildSolOn_of_continuousOn {u0 : WienerField} {T : ℝ} {u : ℝ → WienerField}
    (hT : 0 ≤ T) (hcont : ContinuousOn u (Set.Icc (0 : ℝ) T))
    (heq : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : Freq, (u t).hat k = heatHat t u0 k + duhamelHat u u t k) :
    IsMildSolOn u0 T u := by
  refine ⟨hT, ?_, heq⟩
  intro t₀ ht₀ ε hε
  obtain ⟨δ, hδ, hbd⟩ := Metric.continuousWithinAt_iff.mp (hcont t₀ ht₀) ε hε
  refine ⟨δ, hδ, fun t ht hlt => ?_⟩
  exact hbd ht (by simpa [Real.dist_eq] using hlt)

/-- Restrict a continuous `u : ℝ → WienerField` on `[0, T]` to `PathSpace T`. -/
def toPathSpace {T : ℝ} {u : ℝ → WienerField} (hu : ContinuousOn u (Set.Icc (0 : ℝ) T)) :
    PathSpace T :=
  ⟨fun t => u t.1, hu.domRestrict⟩

lemma norm_eval_le_pathNorm {T : ℝ} (u : PathSpace T) (t : Set.Icc (0 : ℝ) T) :
    ‖u t‖ ≤ ‖u‖ :=
  ContinuousMap.norm_coe_le_norm u t

lemma pathNorm_le {T : ℝ} (u : PathSpace T) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ t : Set.Icc (0 : ℝ) T, ‖u t‖ ≤ M) : ‖u‖ ≤ M :=
  (ContinuousMap.norm_le u hM).mpr h

lemma pathExtend_norm_le {T : ℝ} (u : PathSpace T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ‖pathExtend u t‖ ≤ ‖u‖ := by
  rw [pathExtend_apply u ht]
  exact norm_eval_le_pathNorm u ⟨t, ht⟩

/-- Heat evolution `t ↦ e^{tΔ} u0` as an element of `PathSpace T`. -/
noncomputable def heatPath {T : ℝ} (_hT : 0 ≤ T) (u0 : WienerField) : PathSpace T :=
  ⟨fun t => heatField t.1 t.2.1 u0, by
    have hcont : ContinuousOn (fun t : ℝ => heatField (max 0 t) (le_max_left 0 t) u0) (Set.Icc 0 T) :=
      (heatField_continuousOn u0).mono (fun _ ht => ht.1)
    have heq : (fun t : Set.Icc (0 : ℝ) T => heatField t.1 t.2.1 u0) =
        fun t : Set.Icc (0 : ℝ) T => heatField (max 0 t.1) (le_max_left 0 t.1) u0 := by
      funext t
      apply WienerField.ext; intro k
      simp [heatField, heatHat, max_eq_right t.2.1]
    rw [heq]
    exact hcont.domRestrict⟩

lemma heatPath_norm_le {T : ℝ} (hT : 0 ≤ T) (u0 : WienerField) :
    ‖heatPath hT u0‖ ≤ ‖u0‖ :=
  pathNorm_le _ (norm_nonneg u0) (fun t => heatField_norm_le t.2.1 u0)

/-- Duhamel bilinear map `ℬ(f, g)` as a map `PathSpace T → PathSpace T → PathSpace T`. -/
noncomputable def duhamelPath {T : ℝ} (hT : 0 ≤ T) (f g : PathSpace T) : PathSpace T :=
  ⟨fun t => duhamelField hT (pathExtend_continuousOn f) (pathExtend_continuousOn g) t.2, by
    have hcont := duhamelField_continuousOn hT (pathExtend_continuousOn f) (pathExtend_continuousOn g)
    have heq : (fun t : Set.Icc (0 : ℝ) T =>
        duhamelField hT (pathExtend_continuousOn f) (pathExtend_continuousOn g) t.2) =
      fun t : Set.Icc (0 : ℝ) T =>
        if ht : t.1 ∈ Set.Icc 0 T then
          duhamelField hT (pathExtend_continuousOn f) (pathExtend_continuousOn g) ht
        else 0 := by
      funext t; simp [t.2]
    rw [heq]
    exact hcont.domRestrict⟩

lemma duhamelPath_norm_le {T : ℝ} (hT : 0 ≤ T) (f g : PathSpace T) :
    ‖duhamelPath hT f g‖ ≤ 2 * cB0 * Real.sqrt T * ‖f‖ * ‖g‖ := by
  refine pathNorm_le _ (by have := cB0_pos; positivity) (fun t => ?_)
  have h1 := duhamelField_norm_le_sup hT (pathExtend_continuousOn f) (pathExtend_continuousOn g)
    (norm_nonneg f) (norm_nonneg g)
    (fun s hs => pathExtend_norm_le f hs) (fun s hs => pathExtend_norm_le g hs) t.2
  have hsq : Real.sqrt t.1 ≤ Real.sqrt T := Real.sqrt_le_sqrt t.2.2
  have hcoef : 0 ≤ 2 * cB0 * ‖f‖ * ‖g‖ := by have := cB0_pos; positivity
  calc ‖duhamelPath hT f g t‖
      ≤ 2 * cB0 * Real.sqrt t.1 * ‖f‖ * ‖g‖ := h1
    _ = (2 * cB0 * ‖f‖ * ‖g‖) * Real.sqrt t.1 := by ring
    _ ≤ (2 * cB0 * ‖f‖ * ‖g‖) * Real.sqrt T := mul_le_mul_of_nonneg_left hsq hcoef
    _ = 2 * cB0 * Real.sqrt T * ‖f‖ * ‖g‖ := by ring

lemma duhamelPath_sub_left {T : ℝ} (hT : 0 ≤ T) (f₁ f₂ g : PathSpace T) :
    duhamelPath hT (f₁ - f₂) g = duhamelPath hT f₁ g - duhamelPath hT f₂ g := by
  apply ContinuousMap.ext; intro t
  apply WienerField.ext; intro k
  change duhamelHat (pathExtend (f₁ - f₂)) (pathExtend g) t.1 k =
    duhamelHat (pathExtend f₁) (pathExtend g) t.1 k -
      duhamelHat (pathExtend f₂) (pathExtend g) t.1 k
  have hsub : ∀ s ∈ Set.Icc (0 : ℝ) T, pathExtend (f₁ - f₂) s = pathExtend f₁ s - pathExtend f₂ s := by
    intro s hs; simp [pathExtend, hs]
  have heq : duhamelHat (pathExtend (f₁ - f₂)) (pathExtend g) t.1 k =
      duhamelHat (fun s => pathExtend f₁ s - pathExtend f₂ s) (pathExtend g) t.1 k := by
    unfold duhamelHat
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le t.2.1] at hs
    dsimp only
    rw [hsub s ⟨hs.1, hs.2.trans t.2.2⟩]
  rw [heq]
  exact duhamelHat_sub_left (pathExtend_continuousOn f₁) (pathExtend_continuousOn f₂)
    (pathExtend_continuousOn g) t.2 k

lemma duhamelPath_sub_right {T : ℝ} (hT : 0 ≤ T) (f g₁ g₂ : PathSpace T) :
    duhamelPath hT f (g₁ - g₂) = duhamelPath hT f g₁ - duhamelPath hT f g₂ := by
  apply ContinuousMap.ext; intro t
  apply WienerField.ext; intro k
  change duhamelHat (pathExtend f) (pathExtend (g₁ - g₂)) t.1 k =
    duhamelHat (pathExtend f) (pathExtend g₁) t.1 k -
      duhamelHat (pathExtend f) (pathExtend g₂) t.1 k
  have hsub : ∀ s ∈ Set.Icc (0 : ℝ) T, pathExtend (g₁ - g₂) s = pathExtend g₁ s - pathExtend g₂ s := by
    intro s hs; simp [pathExtend, hs]
  have heq : duhamelHat (pathExtend f) (pathExtend (g₁ - g₂)) t.1 k =
      duhamelHat (pathExtend f) (fun s => pathExtend g₁ s - pathExtend g₂ s) t.1 k := by
    unfold duhamelHat
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le t.2.1] at hs
    dsimp only
    rw [hsub s ⟨hs.1, hs.2.trans t.2.2⟩]
  rw [heq]
  exact duhamelHat_sub_right (pathExtend_continuousOn f)
    (pathExtend_continuousOn g₁) (pathExtend_continuousOn g₂) t.2 k

lemma duhamelPath_diag_diff_le {T : ℝ} (hT : 0 ≤ T) (f₁ f₂ : PathSpace T) :
    ‖duhamelPath hT f₁ f₁ - duhamelPath hT f₂ f₂‖ ≤
      2 * cB0 * Real.sqrt T * (‖f₁‖ + ‖f₂‖) * ‖f₁ - f₂‖ := by
  have hsplit : duhamelPath hT f₁ f₁ - duhamelPath hT f₂ f₂ =
      duhamelPath hT (f₁ - f₂) f₁ + duhamelPath hT f₂ (f₁ - f₂) := by
    rw [duhamelPath_sub_left, duhamelPath_sub_right]; abel
  rw [hsplit]
  have h1 := duhamelPath_norm_le hT (f₁ - f₂) f₁
  have h2 := duhamelPath_norm_le hT f₂ (f₁ - f₂)
  calc ‖duhamelPath hT (f₁ - f₂) f₁ + duhamelPath hT f₂ (f₁ - f₂)‖
      ≤ ‖duhamelPath hT (f₁ - f₂) f₁‖ + ‖duhamelPath hT f₂ (f₁ - f₂)‖ := norm_add_le _ _
    _ ≤ 2 * cB0 * Real.sqrt T * ‖f₁ - f₂‖ * ‖f₁‖ + 2 * cB0 * Real.sqrt T * ‖f₂‖ * ‖f₁ - f₂‖ := by
        linarith
    _ = 2 * cB0 * Real.sqrt T * (‖f₁‖ + ‖f₂‖) * ‖f₁ - f₂‖ := by ring

/-! ## Local Existence and Lipschitz Dependence via Banach Contraction -/

/-- Local mild existence in `C([0, T]; A)` on a uniform time range `8 cB0 √T R ≤ 1` for all
data `u0` with `‖u0‖ ≤ R / 2`. -/
theorem local_mild_exists {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T)
    (hsmall : 8 * cB0 * Real.sqrt T * R ≤ 1)
    {u0 : WienerField} (hu0 : ‖u0‖ ≤ R / 2) :
    ∃ u : PathSpace T,
      ‖u‖ ≤ R ∧
      IsMildSolOn u0 T (pathExtend u) := by
  let B : Set (PathSpace T) := Metric.closedBall 0 R
  have hB_closed : IsClosed B := Metric.isClosed_closedBall
  have : CompleteSpace B := hB_closed.completeSpace_coe
  let Φ_raw : PathSpace T → PathSpace T := fun u => heatPath hT u0 + duhamelPath hT u u
  have hmaps : ∀ u ∈ B, Φ_raw u ∈ B := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
    have h1 := heatPath_norm_le hT u0
    have h2 := duhamelPath_norm_le hT u u
    have h3 : 2 * cB0 * Real.sqrt T * ‖u‖ * ‖u‖ ≤ R / 4 := by
      have hcoef : 0 ≤ 2 * cB0 * Real.sqrt T := by have := cB0_pos; positivity
      have hu2 : ‖u‖ * ‖u‖ ≤ R * R := mul_le_mul hu hu (norm_nonneg u) hR.le
      calc 2 * cB0 * Real.sqrt T * ‖u‖ * ‖u‖
          = (2 * cB0 * Real.sqrt T) * (‖u‖ * ‖u‖) := by ring
        _ ≤ (2 * cB0 * Real.sqrt T) * (R * R) := mul_le_mul_of_nonneg_left hu2 hcoef
        _ = (8 * cB0 * Real.sqrt T * R) * (R / 4) := by ring
        _ ≤ 1 * (R / 4) := mul_le_mul_of_nonneg_right hsmall (by linarith)
        _ = R / 4 := one_mul _
    calc ‖Φ_raw u‖
        ≤ ‖heatPath hT u0‖ + ‖duhamelPath hT u u‖ := norm_add_le _ _
      _ ≤ R / 2 + R / 4 := by linarith
      _ ≤ R := by linarith
  let Φ : B → B := fun u => ⟨Φ_raw u.1, hmaps u.1 u.2⟩
  have hcontr : ContractingWith (1 / 2 : NNReal) Φ := by
    refine ⟨by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    change dist (Φ_raw u.1) (Φ_raw v.1) ≤ (1 / 2 : ℝ) * dist u.1 v.1
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : Φ_raw u.1 - Φ_raw v.1 = duhamelPath hT u.1 u.1 - duhamelPath hT v.1 v.1 := by
      dsimp [Φ_raw]; abel
    rw [hsub]
    have hu_le : ‖u.1‖ ≤ R := by
      have h := Metric.mem_closedBall.mp u.2
      rwa [dist_zero_right] at h
    have hv_le : ‖v.1‖ ≤ R := by
      have h := Metric.mem_closedBall.mp v.2
      rwa [dist_zero_right] at h
    have h1 := duhamelPath_diag_diff_le hT u.1 v.1
    have h2 : 2 * cB0 * Real.sqrt T * (‖u.1‖ + ‖v.1‖) ≤ 1 / 2 := by
      have hcoef : 0 ≤ 2 * cB0 * Real.sqrt T := by have := cB0_pos; positivity
      calc 2 * cB0 * Real.sqrt T * (‖u.1‖ + ‖v.1‖)
          ≤ 2 * cB0 * Real.sqrt T * (R + R) := mul_le_mul_of_nonneg_left (by linarith) hcoef
        _ = (8 * cB0 * Real.sqrt T * R) / 2 := by ring
        _ ≤ 1 / 2 := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  have h0_mem : (0 : PathSpace T) ∈ B := by
    rw [Metric.mem_closedBall, dist_self]; exact hR.le
  have : Nonempty B := ⟨⟨0, h0_mem⟩⟩
  let x_fix : B := hcontr.fixedPoint Φ
  have hfix : Φ x_fix = x_fix := hcontr.fixedPoint_isFixedPt
  refine ⟨x_fix.1, ?_, ?_⟩
  · have h := Metric.mem_closedBall.mp x_fix.2
    rwa [dist_zero_right] at h
  · refine isMildSolOn_of_continuousOn hT (pathExtend_continuousOn x_fix.1) ?_
    intro t ht k
    have hpt : Φ_raw x_fix.1 = x_fix.1 := congrArg Subtype.val hfix
    have hval := congrArg (fun p : PathSpace T => (p ⟨t, ht⟩).hat k) hpt.symm
    rw [pathExtend_apply x_fix.1 ht]
    exact hval

/-- Local Lipschitz stability: two mild solutions on `[0, T]` bounded by `R` with `8 cB0 √T R ≤ 1`
satisfy `‖u₁ t - u₂ t‖ ≤ 2 ‖u₁ 0 - u₂ 0‖` uniformly on `[0, T]`. -/
lemma local_mild_lip {u0 v0 : WienerField} {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R)
    (hsmall : 8 * cB0 * Real.sqrt T * R ≤ 1)
    {u v : ℝ → WienerField}
    (hu : IsMildSolOn u0 T u) (hv : IsMildSolOn v0 T v)
    (hu_bd : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖u t‖ ≤ R)
    (hv_bd : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖v t‖ ≤ R) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ‖u t - v t‖ ≤ 2 * ‖u0 - v0‖ := by
  let p : PathSpace T := toPathSpace (continuousOn_of_isMildSolOn hu)
  let q : PathSpace T := toPathSpace (continuousOn_of_isMildSolOn hv)
  have hp_le : ‖p‖ ≤ R := pathNorm_le p hR (fun t => hu_bd t.1 t.2)
  have hq_le : ‖q‖ ≤ R := pathNorm_le q hR (fun t => hv_bd t.1 t.2)
  have hp_eq : p = heatPath hT u0 + duhamelPath hT p p := by
    apply ContinuousMap.ext; intro t
    apply WienerField.ext; intro k
    have h1 := hu.2.2 t.1 t.2 k
    change (u t.1).hat k = heatHat t.1 u0 k + duhamelHat (pathExtend p) (pathExtend p) t.1 k
    rw [h1]
    congr 1
    unfold duhamelHat
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le t.2.1] at hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩
    simp [pathExtend, p, toPathSpace, hsT]; rfl
  have hq_eq : q = heatPath hT v0 + duhamelPath hT q q := by
    apply ContinuousMap.ext; intro t
    apply WienerField.ext; intro k
    have h1 := hv.2.2 t.1 t.2 k
    change (v t.1).hat k = heatHat t.1 v0 k + duhamelHat (pathExtend q) (pathExtend q) t.1 k
    rw [h1]
    congr 1
    unfold duhamelHat
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le t.2.1] at hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩
    simp [pathExtend, q, toPathSpace, hsT]; rfl
  have hdiff_eq : p - q = heatPath hT (u0 - v0) + (duhamelPath hT p p - duhamelPath hT q q) := by
    have hheat_sub : heatPath hT u0 - heatPath hT v0 = heatPath hT (u0 - v0) := by
      apply ContinuousMap.ext; intro t
      apply WienerField.ext; intro k
      simp [heatPath, heatField, heatHat, smul_sub]
    calc p - q = (heatPath hT u0 + duhamelPath hT p p) - (heatPath hT v0 + duhamelPath hT q q) := by
          rw [← hp_eq, ← hq_eq]
      _ = (heatPath hT u0 - heatPath hT v0) + (duhamelPath hT p p - duhamelPath hT q q) := by abel
      _ = heatPath hT (u0 - v0) + (duhamelPath hT p p - duhamelPath hT q q) := by rw [hheat_sub]
  have hnorm_diff : ‖p - q‖ ≤ ‖u0 - v0‖ + (1 / 2 : ℝ) * ‖p - q‖ := by
    have h1 := heatPath_norm_le hT (u0 - v0)
    have h2 := duhamelPath_diag_diff_le hT p q
    have h3 : 2 * cB0 * Real.sqrt T * (‖p‖ + ‖q‖) ≤ 1 / 2 := by
      have hcoef : 0 ≤ 2 * cB0 * Real.sqrt T := by have := cB0_pos; positivity
      calc 2 * cB0 * Real.sqrt T * (‖p‖ + ‖q‖)
          ≤ 2 * cB0 * Real.sqrt T * (R + R) := mul_le_mul_of_nonneg_left (by linarith) hcoef
        _ = (8 * cB0 * Real.sqrt T * R) / 2 := by ring
        _ ≤ 1 / 2 := by linarith
    calc ‖p - q‖
        = ‖heatPath hT (u0 - v0) + (duhamelPath hT p p - duhamelPath hT q q)‖ := by rw [hdiff_eq]
      _ ≤ ‖heatPath hT (u0 - v0)‖ + ‖duhamelPath hT p p - duhamelPath hT q q‖ := norm_add_le _ _
      _ ≤ ‖u0 - v0‖ + (1 / 2 : ℝ) * ‖p - q‖ := by
          linarith [h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg (p - q)))]
  have hbound : ‖p - q‖ ≤ 2 * ‖u0 - v0‖ := by linarith
  intro t ht
  exact (norm_eval_le_pathNorm (p - q) ⟨t, ht⟩).trans hbound

/-! ## Restriction, Time-Shift, Semigroup Concatenation, and Global Uniqueness -/

lemma mild_sol_zero {u0 : WienerField} {T : ℝ} {u : ℝ → WienerField}
    (hu : IsMildSolOn u0 T u) : u 0 = u0 := by
  apply WienerField.ext; intro k
  have h := hu.2.2 0 ⟨le_refl 0, hu.1⟩ k
  simpa [heatHat, duhamelHat] using h

lemma mild_sol_restrict {u0 : WienerField} {T T' : ℝ} {u : ℝ → WienerField}
    (hu : IsMildSolOn u0 T u) (hT'0 : 0 ≤ T') (hT' : T' ≤ T) :
    IsMildSolOn u0 T' u :=
  isMildSolOn_of_continuousOn hT'0 ((continuousOn_of_isMildSolOn hu).mono (Set.Icc_subset_Icc_right hT'))
    (fun t ht k => hu.2.2 t ⟨ht.1, ht.2.trans hT'⟩ k)

/-- Shifting a mild solution on `[0, T]` to `[0, T - s]` starting at `u s`. -/
lemma mild_sol_shift {u0 : WienerField} {T s : ℝ} {u : ℝ → WienerField}
    (hu : IsMildSolOn u0 T u) (hs : s ∈ Set.Icc (0 : ℝ) T) :
    IsMildSolOn (u s) (T - s) (fun r => u (r + s)) := by
  have hcont_u := continuousOn_of_isMildSolOn hu
  have hcont_shift : ContinuousOn (fun r => u (r + s)) (Set.Icc 0 (T - s)) :=
    hcont_u.comp (continuous_id.add continuous_const).continuousOn
      (fun r hr => ⟨by linarith [hr.1, hs.1], by linarith [hr.2]⟩)
  refine isMildSolOn_of_continuousOn (sub_nonneg.mpr hs.2) hcont_shift ?_
  intro r hr k
  have hrs_mem : r + s ∈ Set.Icc (0 : ℝ) T := ⟨by linarith [hr.1, hs.1], by linarith [hr.2]⟩
  have h_rs := hu.2.2 (r + s) hrs_mem k
  have h_s := hu.2.2 s hs k
  have hsplit := duhamelHat_split hcont_u hcont_u hs hrs_mem (by linarith [hr.1]) k
  simp only [add_sub_cancel_right] at hsplit
  rw [h_rs, hsplit]
  unfold heatHat
  rw [h_s, smul_add]
  have hexp : (Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (r + s)) : ℂ) • u0.hat k =
      (Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * r) : ℂ) • heatHat s u0 k := by
    unfold heatHat
    rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 1; congr 1; congr 1; ring
  rw [hexp]
  abel

/-- Semigroup concatenation of mild solutions on `[0, s]` and `[0, r]`. -/
theorem mild_sol_concat {u0 : WienerField} {s r : ℝ} {u₁ u₂ : ℝ → WienerField}
    (hu₁ : IsMildSolOn u0 s u₁) (hu₂ : IsMildSolOn (u₁ s) r u₂) :
    IsMildSolOn u0 (s + r) (fun t => if t ≤ s then u₁ t else u₂ (t - s)) := by
  set u : ℝ → WienerField := fun t => if t ≤ s then u₁ t else u₂ (t - s)
  have hsr : 0 ≤ s + r := add_nonneg hu₁.1 hu₂.1
  have hu₂_zero : u₂ 0 = u₁ s := mild_sol_zero hu₂
  have hcont₁ := continuousOn_of_isMildSolOn hu₁
  have hcont₂ := continuousOn_of_isMildSolOn hu₂
  have hcont_u : ContinuousOn u (Set.Icc 0 (s + r)) := by
    have heq_Icc1 : Set.EqOn u u₁ (Set.Icc 0 s) := fun t ht => by simp [u, ht.2]
    have heq_Icc2 : Set.EqOn u (fun t => u₂ (t - s)) (Set.Icc s (s + r)) := by
      intro t ht
      by_cases hts : t ≤ s
      · have hteq : t = s := le_antisymm hts ht.1
        subst hteq; simp [u, hu₂_zero]
      · simp [u, hts]
    have hc1 : ContinuousOn u (Set.Icc 0 s) := hcont₁.congr heq_Icc1
    have hc2 : ContinuousOn u (Set.Icc s (s + r)) :=
      (hcont₂.comp (continuous_id.sub continuous_const).continuousOn
        (fun t ht => ⟨by dsimp; linarith [ht.1], by dsimp; linarith [ht.2]⟩)).congr heq_Icc2
    have hunion : Set.Icc (0 : ℝ) (s + r) = Set.Icc 0 s ∪ Set.Icc s (s + r) :=
      (Set.Icc_union_Icc_eq_Icc hu₁.1 (by linarith [hu₂.1])).symm
    rw [hunion]
    exact hc1.union_of_isClosed hc2 isClosed_Icc isClosed_Icc
  refine isMildSolOn_of_continuousOn hsr hcont_u ?_
  intro t ht k
  by_cases hts : t ≤ s
  · have ht_s : t ∈ Set.Icc 0 s := ⟨ht.1, hts⟩
    have hdu : duhamelHat u u t k = duhamelHat u₁ u₁ t k := by
      unfold duhamelHat; congr 1
      apply intervalIntegral.integral_congr
      intro τ hτ
      rw [Set.uIcc_of_le ht.1] at hτ
      have hle : τ ≤ s := hτ.2.trans hts
      simp [u, hle]
    simp only [u, hts, ↓reduceIte, hdu]
    exact hu₁.2.2 t ht_s k
  · have hlt : s < t := not_le.mp hts
    have hle : s ≤ t := hlt.le
    have hs_mem : s ∈ Set.Icc 0 (s + r) := ⟨hu₁.1, by linarith [hu₂.1]⟩
    have hsplit := duhamelHat_split hcont_u hcont_u hs_mem ht hle k
    have hdu1 : duhamelHat u u s k = duhamelHat u₁ u₁ s k := by
      unfold duhamelHat; congr 1
      apply intervalIntegral.integral_congr
      intro τ hτ
      rw [Set.uIcc_of_le hu₁.1] at hτ
      simp [u, hτ.2]
    have hdu2 : duhamelHat (fun τ => u (τ + s)) (fun τ => u (τ + s)) (t - s) k =
        duhamelHat u₂ u₂ (t - s) k := by
      unfold duhamelHat; congr 1
      apply intervalIntegral.integral_congr
      intro τ hτ
      rw [Set.uIcc_of_le (sub_nonneg.mpr hle)] at hτ
      have hu_eq : u (τ + s) = u₂ τ := by
        by_cases hτ0 : τ ≤ 0
        · have h0 : τ = 0 := le_antisymm hτ0 hτ.1
          subst h0; simp [u, hu₂_zero]
        · have hnot : ¬ (τ + s ≤ s) := by linarith
          simp [u, hnot]
      dsimp only
      rw [hu_eq]
    have h_s := hu₁.2.2 s ⟨hu₁.1, le_refl s⟩ k
    have h_ts := hu₂.2.2 (t - s) ⟨sub_nonneg.mpr hle, by linarith [ht.2]⟩ k
    simp only [u, hts, ↓reduceIte]
    rw [h_ts, hsplit, hdu1, hdu2]
    unfold heatHat
    rw [h_s, smul_add]
    have hexp : (Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) : ℂ) • u0.hat k =
        (Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) • heatHat s u0 k := by
      unfold heatHat
      rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 1; congr 1; congr 1; ring
    rw [hexp]
    abel

/-- Global uniqueness of mild solutions on `[0, T]` with the same initial datum `u0`. -/
theorem mild_sol_unique {u0 : WienerField} {T : ℝ} {u v : ℝ → WienerField}
    (hu : IsMildSolOn u0 T u) (hv : IsMildSolOn u0 T v) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, u t = v t := by
  have hcu := continuousOn_of_isMildSolOn hu
  have hcv := continuousOn_of_isMildSolOn hv
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hcu
  obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn hcv
  let R : ℝ := max (max Mu 0) (max Mv 0) + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hu_bd : ∀ t ∈ Set.Icc 0 T, ‖u t‖ ≤ R := fun t ht => by
    have := hMu t ht; dsimp [R]; linarith [le_max_left Mu 0, le_max_left (max Mu 0) (max Mv 0)]
  have hv_bd : ∀ t ∈ Set.Icc 0 T, ‖v t‖ ≤ R := fun t ht => by
    have := hMv t ht; dsimp [R]; linarith [le_max_left Mv 0, le_max_right (max Mu 0) (max Mv 0)]
  let h : ℝ := (1 / (8 * cB0 * R)) ^ 2
  have hh_pos : 0 < h := by have := cB0_pos; positivity
  have hsmall : 8 * cB0 * Real.sqrt h * R ≤ 1 := by
    have hsq : Real.sqrt h = 1 / (8 * cB0 * R) := by
      dsimp [h]; rw [Real.sqrt_sq (by have := cB0_pos; positivity)]
    have hne : 8 * cB0 * R ≠ 0 := by have := cB0_pos; positivity
    calc 8 * cB0 * Real.sqrt h * R = (8 * cB0 * R) * (1 / (8 * cB0 * R)) := by rw [hsq]; ring
      _ = 1 := mul_one_div_cancel hne
      _ ≤ 1 := le_refl 1
  have hind : ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T, t ≤ (n : ℝ) * h → u t = v t := by
    intro n
    induction n with
    | zero =>
      intro t ht hle
      have ht0 : t = 0 := le_antisymm (by simpa using hle) ht.1
      subst ht0
      rw [mild_sol_zero hu, mild_sol_zero hv]
    | succ n ih =>
      intro t ht hle
      by_cases hprev : t ≤ (n : ℝ) * h
      · exact ih t ht hprev
      · set s : ℝ := (n : ℝ) * h
        have hs_nn : 0 ≤ s := mul_nonneg (Nat.cast_nonneg n) hh_pos.le
        have hs_lt : s < t := not_le.mp hprev
        have hs_mem : s ∈ Set.Icc 0 T := ⟨hs_nn, hs_lt.le.trans ht.2⟩
        have hus_eq : u s = v s := ih s hs_mem (le_refl s)
        let d : ℝ := min h (T - s)
        have hd_nn : 0 ≤ d := le_min hh_pos.le (sub_nonneg.mpr hs_mem.2)
        have hd_le_h : d ≤ h := min_le_left _ _
        have hd_le_Ts : d ≤ T - s := min_le_right _ _
        have hu_sh : IsMildSolOn (u s) d (fun r => u (r + s)) :=
          mild_sol_restrict (mild_sol_shift hu hs_mem) hd_nn hd_le_Ts
        have hv_sh : IsMildSolOn (u s) d (fun r => v (r + s)) := by
          rw [hus_eq]
          exact mild_sol_restrict (mild_sol_shift hv hs_mem) hd_nn hd_le_Ts
        have hsmall_d : 8 * cB0 * Real.sqrt d * R ≤ 1 := by
          have := Real.sqrt_le_sqrt hd_le_h
          have hcoef : 0 ≤ 8 * cB0 * R := by have := cB0_pos; positivity
          calc 8 * cB0 * Real.sqrt d * R = (8 * cB0 * R) * Real.sqrt d := by ring
            _ ≤ (8 * cB0 * R) * Real.sqrt h := mul_le_mul_of_nonneg_left this hcoef
            _ = 8 * cB0 * Real.sqrt h * R := by ring
            _ ≤ 1 := hsmall
        have hlip := local_mild_lip hd_nn hR_pos.le hsmall_d hu_sh hv_sh
          (fun r hr => hu_bd (r + s) ⟨by linarith [hr.1, hs_nn], by linarith [hr.2, hd_le_Ts]⟩)
          (fun r hr => hv_bd (r + s) ⟨by linarith [hr.1, hs_nn], by linarith [hr.2, hd_le_Ts]⟩)
        have hts_mem : t - s ∈ Set.Icc 0 d := by
          refine ⟨sub_nonneg.mpr hs_lt.le, le_min ?_ (sub_le_sub_right ht.2 s)⟩
          have : ((n + 1 : ℕ) : ℝ) * h = s + h := by push_cast; ring
          linarith
        have h0 := hlip (t - s) hts_mem
        simp only [sub_self, norm_zero, mul_zero, sub_add_cancel] at h0
        exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (T / h)
  have hle : t ≤ (n : ℝ) * h := by
    have : T < (n : ℝ) * h := (div_lt_iff₀ hh_pos).mp hn
    linarith [ht.2]
  exact hind n t ht hle

/-- Continuous dependence on a fixed interval `[0, T]` with uniform `δ` depending only on `B, T, ε`:
if `u` solves on `[0, T]` with `‖u t‖ ≤ B`, then any datum `v0` within `δ` of `u0` gives a mild
solution `v` on `[0, T]` with `‖v t - u t‖ < ε` for all `t ∈ [0, T]`. -/
theorem mild_sol_continuous_dep {B T ε : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {u0 v0 : WienerField} {u : ℝ → WienerField},
        IsMildSolOn u0 T u →
        (∀ t ∈ Set.Icc (0 : ℝ) T, ‖u t‖ ≤ B) →
        ‖v0 - u0‖ < δ →
        ∃ v : ℝ → WienerField,
          IsMildSolOn v0 T v ∧
          ∀ t ∈ Set.Icc (0 : ℝ) T, ‖v t - u t‖ < ε := by
  let R : ℝ := 2 * (B + 1)
  have hR_pos : 0 < R := by dsimp [R]; linarith
  let h_max : ℝ := (1 / (8 * cB0 * R)) ^ 2
  have hh_max_pos : 0 < h_max := by have := cB0_pos; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (T / h_max)
  let Npos : ℕ := max N 1
  have hNpos_gt : (0 : ℝ) < (Npos : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1))
  let step : ℝ := T / (Npos : ℝ)
  have hstep_nn : 0 ≤ step := div_nonneg hT hNpos_gt.le
  have hstep_le : step ≤ h_max := by
    rw [div_le_iff₀ hNpos_gt]
    have h1 : T < (N : ℝ) * h_max := (div_lt_iff₀ hh_max_pos).mp hN
    have h2 : (N : ℝ) ≤ (Npos : ℝ) := by exact_mod_cast le_max_left N 1
    nlinarith
  have hsmall_step : 8 * cB0 * Real.sqrt step * R ≤ 1 := by
    have hsq : Real.sqrt step ≤ Real.sqrt h_max := Real.sqrt_le_sqrt hstep_le
    have hsq_eq : Real.sqrt h_max = 1 / (8 * cB0 * R) := by
      dsimp [h_max]; rw [Real.sqrt_sq (by have := cB0_pos; positivity)]
    have hcoef : 0 ≤ 8 * cB0 * R := by have := cB0_pos; positivity
    calc 8 * cB0 * Real.sqrt step * R
        = (8 * cB0 * R) * Real.sqrt step := by ring
      _ ≤ (8 * cB0 * R) * Real.sqrt h_max := mul_le_mul_of_nonneg_left hsq hcoef
      _ = (8 * cB0 * R) * (1 / (8 * cB0 * R)) := by rw [hsq_eq]
      _ = 1 := mul_one_div_cancel (show 8 * cB0 * R ≠ 0 by have := cB0_pos; positivity)
  let δ : ℝ := min (1 : ℝ) ε / ((2 : ℝ) ^ Npos)
  have hδ_pos : 0 < δ := by
    have h1 : 0 < min (1 : ℝ) ε := lt_min zero_lt_one hε
    positivity
  refine ⟨δ, hδ_pos, fun {u0 v0 u} hu hu_bd hv0 => ?_⟩
  have hind : ∀ k : ℕ, k ≤ Npos →
      ∃ v : ℝ → WienerField,
        IsMildSolOn v0 ((k : ℝ) * step) v ∧
        ∀ t ∈ Set.Icc (0 : ℝ) ((k : ℝ) * step),
          ‖v t - u t‖ < (2 : ℝ) ^ k * δ := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => v0, ?_, ?_⟩
      · refine isMildSolOn_of_continuousOn (by simp) continuousOn_const ?_
        intro t ht freq
        have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
        subst ht0; simp [heatHat, duhamelHat]
      · intro t ht
        have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
        subst ht0
        rw [mild_sol_zero hu]
        simpa using hv0
    | succ k ih =>
      intro hk_le
      have hk_lt : k ≤ Npos := Nat.le_of_succ_le hk_le
      obtain ⟨v_prev, hv_prev, hprev_err⟩ := ih hk_lt
      set s : ℝ := (k : ℝ) * step
      have hs_nn : 0 ≤ s := mul_nonneg (Nat.cast_nonneg k) hstep_nn
      have hs_le_T : s + step ≤ T := by
        have h1 : ((k + 1 : ℕ) : ℝ) ≤ (Npos : ℝ) := by exact_mod_cast hk_le
        have h2 : s + step = ((k + 1 : ℕ) : ℝ) * step := by dsimp [s]; push_cast; ring
        rw [h2]
        calc ((k + 1 : ℕ) : ℝ) * step ≤ (Npos : ℝ) * step := mul_le_mul_of_nonneg_right h1 hstep_nn
          _ = T := by dsimp [step]; field_simp [hNpos_gt.ne']
      have hs_mem : s ∈ Set.Icc 0 T := ⟨hs_nn, by linarith⟩
      have herr_s : ‖v_prev s - u s‖ < (2 : ℝ) ^ k * δ := hprev_err s ⟨hs_nn, le_refl s⟩
      have hpow_le : (2 : ℝ) ^ k * δ ≤ min (1 : ℝ) ε := by
        have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ Npos :=
          pow_le_pow_right₀ (by norm_num) hk_lt
        dsimp [δ]
        rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm (min (1 : ℝ) ε)]
        exact mul_le_mul_of_nonneg_right hpow (le_min zero_le_one hε.le)
      have hvs_bd : ‖v_prev s‖ ≤ R / 2 := by
        have htri := norm_sub_norm_le (v_prev s) (u s)
        have hus : ‖u s‖ ≤ B := hu_bd s hs_mem
        have herr1 : ‖v_prev s - u s‖ ≤ 1 := le_trans herr_s.le (hpow_le.trans (min_le_left _ _))
        dsimp [R]; linarith
      obtain ⟨w, hw_norm, hw_sol⟩ := local_mild_exists hR_pos hstep_nn hsmall_step hvs_bd
      have hu_sh : IsMildSolOn (u s) step (fun r => u (r + s)) :=
        mild_sol_restrict (mild_sol_shift hu hs_mem) hstep_nn (by linarith)
      have hlip := local_mild_lip hstep_nn hR_pos.le hsmall_step hw_sol hu_sh
        (fun r hr => (pathExtend_norm_le w hr).trans hw_norm)
        (fun r hr => (hu_bd (r + s) ⟨by linarith [hr.1, hs_nn], by linarith [hr.2]⟩).trans
          (by dsimp [R]; linarith))
      let v_new : ℝ → WienerField := fun t => if t ≤ s then v_prev t else pathExtend w (t - s)
      have hv_concat : IsMildSolOn v0 (s + step) v_new := mild_sol_concat hv_prev hw_sol
      have htime : ((k + 1 : ℕ) : ℝ) * step = s + step := by dsimp [s]; push_cast; ring
      refine ⟨v_new, htime ▸ hv_concat, ?_⟩
      intro t ht
      rw [htime] at ht
      by_cases hts : t ≤ s
      · simp only [v_new, hts, ↓reduceIte]
        have hlt1 := hprev_err t ⟨ht.1, hts⟩
        have h2pow : (2 : ℝ) ^ k * δ ≤ (2 : ℝ) ^ (k + 1) * δ := by
          rw [pow_succ]; nlinarith [hδ_pos, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
        exact lt_of_lt_of_le hlt1 h2pow
      · simp only [v_new, hts, ↓reduceIte]
        have hts_mem : t - s ∈ Set.Icc 0 step := ⟨by linarith, by linarith [ht.2]⟩
        have h1 := hlip (t - s) hts_mem
        simp only [sub_add_cancel] at h1
        have hpow_succ : (2 : ℝ) ^ (k + 1) * δ = 2 * ((2 : ℝ) ^ k * δ) := by rw [pow_succ]; ring
        rw [hpow_succ]
        linarith
  obtain ⟨v, hv_sol, hv_err⟩ := hind Npos (le_refl Npos)
  have hNT : (Npos : ℝ) * step = T := by dsimp [step]; field_simp [hNpos_gt.ne']
  rw [hNT] at hv_sol hv_err
  refine ⟨v, hv_sol, fun t ht => ?_⟩
  have h1 := hv_err t ht
  have h2 : (2 : ℝ) ^ Npos * δ = min 1 ε := by
    dsimp [δ]; field_simp [show (2 : ℝ) ^ Npos ≠ 0 by positivity]
  rw [h2] at h1
  exact lt_of_lt_of_le h1 (min_le_right _ _)

/-- Every mild solution on `[0, T]` extends strictly past `T` to `[0, T + δ]` for some `δ > 0`. -/
theorem mild_sol_extend {u0 : WienerField} {T : ℝ} {u : ℝ → WienerField}
    (hu : IsMildSolOn u0 T u) :
    ∃ (δ : ℝ) (u_ext : ℝ → WienerField),
      0 < δ ∧ IsMildSolOn u0 (T + δ) u_ext ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, u_ext t = u t := by
  let R : ℝ := 2 * (‖u T‖ + 1)
  have hR_pos : 0 < R := by dsimp [R]; linarith [norm_nonneg (u T)]
  let δ : ℝ := (1 / (8 * cB0 * R)) ^ 2
  have hδ_pos : 0 < δ := by have := cB0_pos; positivity
  have hsmall : 8 * cB0 * Real.sqrt δ * R ≤ 1 := by
    have hsq : Real.sqrt δ = 1 / (8 * cB0 * R) := by
      dsimp [δ]; rw [Real.sqrt_sq (by have := cB0_pos; positivity)]
    have hne : 8 * cB0 * R ≠ 0 := by have := cB0_pos; positivity
    calc 8 * cB0 * Real.sqrt δ * R = (8 * cB0 * R) * (1 / (8 * cB0 * R)) := by rw [hsq]; ring
      _ = 1 := mul_one_div_cancel hne
      _ ≤ 1 := le_refl 1
  obtain ⟨w, _, hw_sol⟩ := local_mild_exists hR_pos hδ_pos.le hsmall (u0 := u T) (by dsimp [R]; linarith)
  refine ⟨δ, fun t => if t ≤ T then u t else pathExtend w (t - T), hδ_pos,
    mild_sol_concat hu hw_sol, fun t ht => by simp [ht.2]⟩

end CriticalBesovNS
