-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalBesovNS.Proofs.LocalFlow
public import CriticalBesovNS.Proofs.PulseAlgebra
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

namespace CriticalBesovNS

open scoped BigOperators
open MeasureTheory Filter Topology

/-! ## Section 2: Proof of Lemma 2.1 (`lem_2_1_pulse`) -/

/-! ### 1. Bilinearity Helpers on `PathSpace T` -/

private lemma duhamelPath_zero_left {T : ℝ} (hT : 0 ≤ T) (g : PathSpace T) :
    duhamelPath hT 0 g = 0 := by
  have h := duhamelPath_sub_left hT 0 0 g
  simpa using h

private lemma duhamelPath_neg_left {T : ℝ} (hT : 0 ≤ T) (f g : PathSpace T) :
    duhamelPath hT (-f) g = -duhamelPath hT f g := by
  have h := duhamelPath_sub_left hT 0 f g
  rw [zero_sub, duhamelPath_zero_left, zero_sub] at h
  exact h

private lemma duhamelPath_add_left {T : ℝ} (hT : 0 ≤ T) (f₁ f₂ g : PathSpace T) :
    duhamelPath hT (f₁ + f₂) g = duhamelPath hT f₁ g + duhamelPath hT f₂ g := by
  have h := duhamelPath_sub_left hT f₁ (-f₂) g
  rw [sub_neg_eq_add, duhamelPath_neg_left, sub_neg_eq_add] at h
  exact h

private lemma duhamelPath_zero_right {T : ℝ} (hT : 0 ≤ T) (f : PathSpace T) :
    duhamelPath hT f 0 = 0 := by
  have h := duhamelPath_sub_right hT f 0 0
  simpa using h

private lemma duhamelPath_neg_right {T : ℝ} (hT : 0 ≤ T) (f g : PathSpace T) :
    duhamelPath hT f (-g) = -duhamelPath hT f g := by
  have h := duhamelPath_sub_right hT f 0 g
  rw [zero_sub, duhamelPath_zero_right, zero_sub] at h
  exact h

private lemma duhamelPath_add_right {T : ℝ} (hT : 0 ≤ T) (f g₁ g₂ : PathSpace T) :
    duhamelPath hT f (g₁ + g₂) = duhamelPath hT f g₁ + duhamelPath hT f g₂ := by
  have h := duhamelPath_sub_right hT f g₁ (-g₂)
  rw [sub_neg_eq_add, duhamelPath_neg_right, sub_neg_eq_add] at h
  exact h

private lemma heatPath_add {T : ℝ} (hT : 0 ≤ T) (u v : WienerField) :
    heatPath hT (u + v) = heatPath hT u + heatPath hT v := by
  apply ContinuousMap.ext; intro t
  exact heatField_add t.2.1 u v

/-! ### 2. Norm Bounds for `pulseHeatField`, `pulseOutputHat`, and `pulseFastOutputHat` -/

private lemma norm_realToVec3C (e : Vec3R) : ‖realToVec3C e‖ = ‖e‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [realToVec3C]

private lemma norm_complex_sub_I_mul (b c : ℝ) :
    ‖(b : ℂ) - Complex.I * (c : ℂ)‖ ≤ |b| + |c| := by
  calc ‖(b : ℂ) - Complex.I * (c : ℂ)‖
      ≤ ‖(b : ℂ)‖ + ‖Complex.I * (c : ℂ)‖ := norm_sub_le _ _
    _ = |b| + |c| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]

private lemma norm_complex_add_I_mul (b c : ℝ) :
    ‖(b : ℂ) + Complex.I * (c : ℂ)‖ ≤ |b| + |c| := by
  calc ‖(b : ℂ) + Complex.I * (c : ℂ)‖
      ≤ ‖(b : ℂ)‖ + ‖Complex.I * (c : ℂ)‖ := norm_add_le _ _
    _ = |b| + |c| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]

private lemma norm_complex_neg_sub_I_mul (b c : ℝ) :
    ‖-(c : ℂ) - Complex.I * (b : ℂ)‖ ≤ |b| + |c| := by
  calc ‖-(c : ℂ) - Complex.I * (b : ℂ)‖
      ≤ ‖-(c : ℂ)‖ + ‖Complex.I * (b : ℂ)‖ := norm_sub_le _ _
    _ = |b| + |c| := by
        rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]; ring

private lemma norm_complex_neg_add_I_mul (b c : ℝ) :
    ‖-(c : ℂ) + Complex.I * (b : ℂ)‖ ≤ |b| + |c| := by
  calc ‖-(c : ℂ) + Complex.I * (b : ℂ)‖
      ≤ ‖-(c : ℂ)‖ + ‖Complex.I * (b : ℂ)‖ := norm_add_le _ _
    _ = |b| + |c| := by
        rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]; ring

private lemma tsum_ite_eq_norm {α : Type*} [DecidableEq α] (q : α) (v : Vec3C) :
    (∑' ℓ : α, ‖if ℓ = q then v else (0 : Vec3C)‖) = ‖v‖ := by
  rw [tsum_eq_single q (fun ℓ hℓ => by simp [hℓ])]
  simp

private lemma summable_ite_eq_norm {α : Type*} [DecidableEq α] (q : α) (v : Vec3C) :
    Summable (fun ℓ : α => ‖if ℓ = q then v else (0 : Vec3C)‖) := by
  refine summable_of_ne_finset_zero (s := ({q} : Finset α)) (fun ℓ hℓ => ?_)
  simp only [Finset.mem_singleton] at hℓ
  simp [hℓ]

/-- Exponential decay bound on `H(s) = e^{sΔ} h_N` in the Wiener algebra:
`‖H(s)‖_A ≤ M (|a| + |b| + |c|) e^{-M² s}` for all `s ≥ 0`. -/
theorem pulseHeatField_norm_le (k n : Freq) (e : Vec3R) (N : ℕ) (a b c : ℝ)
    (htrip : IsPulseTriple k e n) (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s) :
    ‖pulseHeatField k n e N a b c htrip hN s‖ ≤
      (2 * Real.pi * (N : ℝ) * freqNorm n) * (|a| + |b| + |c|) *
        Real.exp (-(2 * Real.pi * (N : ℝ) * freqNorm n) ^ 2 * s) := by
  have htrip' := htrip
  obtain ⟨hk, he_norm, _, _, hn, hkn, _⟩ := htrip'
  set M : ℝ := 2 * Real.pi * (N : ℝ) * freqNorm n
  set m1 : Freq := (N : ℤ) • n
  set m2 : Freq := m1 + k
  set c1 : Vec3C := ((M * a / (2 * freqNorm k) : ℝ) : ℂ) • freqToVec3C k
  set c2 : Vec3C := ((M / 2 : ℝ) : ℂ) • (((b : ℂ) - Complex.I * (c : ℂ)) • realToVec3C e)
  set c2bar : Vec3C := ((M / 2 : ℝ) : ℂ) • (((b : ℂ) + Complex.I * (c : ℂ)) • realToVec3C e)
  have hM_nn : 0 ≤ M := by
    have := freqNorm_nonneg n; positivity
  have hfk_pos : 0 < freqNorm k := freqNorm_pos_of_ne_zero hk
  have hsq_m1 : (2 * Real.pi * freqNorm m1) ^ 2 = M ^ 2 := by
    have hnsq : freqNormSq m1 = (N : ℝ) ^ 2 * freqNormSq n := by
      unfold freqNormSq
      have : ∀ i : Fin 3, ((m1 i : ℝ) ^ 2) = (N : ℝ) ^ 2 * (n i : ℝ) ^ 2 := fun i => by
        dsimp [m1]; simp only [Int.cast_mul, Int.cast_natCast]; ring
      simp_rw [this, ← Finset.mul_sum]
    rw [mul_pow, freqNorm_sq, hnsq]
    dsimp [M]; rw [mul_pow, mul_pow, freqNorm_sq]; ring
  have hsq_m2_ge : M ^ 2 ≤ (2 * Real.pi * freqNorm m2) ^ 2 := by
    have horth : freqDot m1 k = 0 := by
      unfold freqDot at hkn ⊢
      have : ∀ i : Fin 3, (m1 i : ℝ) * (k i : ℝ) = (N : ℝ) * ((k i : ℝ) * (n i : ℝ)) := fun i => by
        dsimp [m1]; simp only [Int.cast_mul, Int.cast_natCast]; ring
      simp_rw [this, ← Finset.mul_sum, hkn, mul_zero]
    have hpyth : freqNormSq m2 = freqNormSq m1 + freqNormSq k := by
      unfold freqNormSq
      have h1 : ∀ i : Fin 3, (m2 i : ℝ) ^ 2 =
          (m1 i : ℝ) ^ 2 + 2 * ((m1 i : ℝ) * (k i : ℝ)) + (k i : ℝ) ^ 2 := fun i => by
        dsimp [m2]; simp only [Int.cast_add]; ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      change ∑ i : Fin 3, (m1 i : ℝ) ^ 2 + 2 * freqDot m1 k + ∑ i : Fin 3, (k i : ℝ) ^ 2 = _
      rw [horth]; ring
    have hrhs : (2 * Real.pi * freqNorm m2) ^ 2 = M ^ 2 + (2 * Real.pi) ^ 2 * freqNormSq k := by
      rw [mul_pow, freqNorm_sq, hpyth, mul_add, ← freqNorm_sq m1, ← mul_pow, hsq_m1]
    rw [hrhs]
    have : 0 ≤ (2 * Real.pi) ^ 2 * freqNormSq k := mul_nonneg (sq_nonneg _) (freqNormSq_nonneg k)
    linarith
  have hexp_le : ∀ ℓ : Freq, ℓ = m1 ∨ ℓ = -m1 ∨ ℓ = m2 ∨ ℓ = -m2 →
      Real.exp (-(2 * Real.pi * freqNorm ℓ) ^ 2 * s) ≤ Real.exp (-M ^ 2 * s) := by
    intro ℓ hℓ
    apply Real.exp_le_exp.mpr
    rcases hℓ with rfl | rfl | rfl | rfl
    · rw [hsq_m1]
    · rw [freqNorm_neg, hsq_m1]
    · nlinarith
    · rw [freqNorm_neg]; nlinarith
  have hc1_norm : ‖c1‖ = M * |a| / 2 := by
    dsimp [c1]
    rw [norm_smul, Real.norm_eq_abs, norm_freqToVec3C,
      abs_div, abs_mul, abs_of_nonneg hM_nn, abs_of_pos (by linarith : 0 < 2 * freqNorm k)]
    field_simp [hfk_pos.ne']
  have hc2_norm : ‖c2‖ ≤ M * (|b| + |c|) / 2 := by
    dsimp [c2]
    rw [norm_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ M / 2), norm_realToVec3C, he_norm, mul_one]
    have := norm_complex_sub_I_mul b c
    nlinarith
  have hc2bar_norm : ‖c2bar‖ ≤ M * (|b| + |c|) / 2 := by
    dsimp [c2bar]
    rw [norm_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ M / 2), norm_realToVec3C, he_norm, mul_one]
    have := norm_complex_add_I_mul b c
    nlinarith
  set f1 : Freq → ℝ := fun ℓ => ‖if ℓ = m1 then c1 else 0‖
  set f2 : Freq → ℝ := fun ℓ => ‖if ℓ = -m1 then c1 else 0‖
  set f3 : Freq → ℝ := fun ℓ => ‖if ℓ = m2 then c2 else 0‖
  set f4 : Freq → ℝ := fun ℓ => ‖if ℓ = -m2 then c2bar else 0‖
  have hpt : ∀ ℓ : Freq, ‖(pulseHeatField k n e N a b c htrip hN s).hat ℓ‖ ≤
      Real.exp (-M ^ 2 * s) * (f1 ℓ + f2 ℓ + f3 ℓ + f4 ℓ) := by
    intro ℓ
    change ‖((Real.exp (-(2 * Real.pi * freqNorm ℓ) ^ 2 * s) : ℝ) : ℂ) •
      pulseDataHat k n e N a b c ℓ‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have htri : ‖pulseDataHat k n e N a b c ℓ‖ ≤ f1 ℓ + f2 ℓ + f3 ℓ + f4 ℓ := by
      unfold pulseDataHat
      dsimp only
      change ‖((if ℓ = m1 then c1 else 0) + (if ℓ = -m1 then c1 else 0) +
        (if ℓ = m2 then c2 else 0) + (if ℓ = -m2 then c2bar else 0))‖ ≤ _
      have h1 := norm_add_le
        ((if ℓ = m1 then c1 else 0) + (if ℓ = -m1 then c1 else 0) + (if ℓ = m2 then c2 else 0))
        (if ℓ = -m2 then c2bar else 0)
      have h2 := norm_add_le
        ((if ℓ = m1 then c1 else 0) + (if ℓ = -m1 then c1 else 0))
        (if ℓ = m2 then c2 else 0)
      have h3 := norm_add_le (if ℓ = m1 then c1 else 0) (if ℓ = -m1 then c1 else 0)
      linarith
    by_cases hmem : ℓ = m1 ∨ ℓ = -m1 ∨ ℓ = m2 ∨ ℓ = -m2
    · exact mul_le_mul (hexp_le ℓ hmem) htri (norm_nonneg _) (Real.exp_pos _).le
    · push Not at hmem
      have h0 : pulseDataHat k n e N a b c ℓ = 0 := by
        unfold pulseDataHat
        change (if ℓ = m1 then c1 else 0) + (if ℓ = -m1 then c1 else 0) +
          (if ℓ = m2 then c2 else 0) + (if ℓ = -m2 then c2bar else 0) = 0
        simp only [hmem.1, hmem.2.1, hmem.2.2.1, hmem.2.2.2, ↓reduceIte, add_zero]
      rw [h0, norm_zero, mul_zero]
      have hnn : 0 ≤ f1 ℓ + f2 ℓ + f3 ℓ + f4 ℓ := by
        dsimp [f1, f2, f3, f4]; positivity
      exact mul_nonneg (Real.exp_pos _).le hnn
  have hs1 : Summable f1 := summable_ite_eq_norm m1 c1
  have hs2 : Summable f2 := summable_ite_eq_norm (-m1) c1
  have hs3 : Summable f3 := summable_ite_eq_norm m2 c2
  have hs4 : Summable f4 := summable_ite_eq_norm (-m2) c2bar
  have hsum_rhs : Summable (fun ℓ => Real.exp (-M ^ 2 * s) * (f1 ℓ + f2 ℓ + f3 ℓ + f4 ℓ)) :=
    (((hs1.add hs2).add hs3).add hs4).mul_left _
  change ∑' ℓ : Freq, ‖(pulseHeatField k n e N a b c htrip hN s).hat ℓ‖ ≤ _
  calc ∑' ℓ : Freq, ‖(pulseHeatField k n e N a b c htrip hN s).hat ℓ‖
      ≤ ∑' ℓ : Freq, Real.exp (-M ^ 2 * s) * (f1 ℓ + f2 ℓ + f3 ℓ + f4 ℓ) :=
        Summable.tsum_le_tsum hpt (pulseHeatField k n e N a b c htrip hN s).summable_norm hsum_rhs
    _ = Real.exp (-M ^ 2 * s) * ((∑' ℓ, f1 ℓ) + (∑' ℓ, f2 ℓ) + (∑' ℓ, f3 ℓ) + (∑' ℓ, f4 ℓ)) := by
        rw [tsum_mul_left, Summable.tsum_add ((hs1.add hs2).add hs3) hs4,
          Summable.tsum_add (hs1.add hs2) hs3, Summable.tsum_add hs1 hs2]
    _ = Real.exp (-M ^ 2 * s) * (‖c1‖ + ‖c1‖ + ‖c2‖ + ‖c2bar‖) := by
        rw [tsum_ite_eq_norm m1 c1, tsum_ite_eq_norm (-m1) c1,
          tsum_ite_eq_norm m2 c2, tsum_ite_eq_norm (-m2) c2bar]
    _ ≤ Real.exp (-M ^ 2 * s) * (M * |a| / 2 + M * |a| / 2 + M * (|b| + |c|) / 2 + M * (|b| + |c|) / 2) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        linarith
    _ = M * (|a| + |b| + |c|) * Real.exp (-M ^ 2 * s) := by ring

/-- The prescribed pulse output `D(x)` as a `WienerField`. -/
noncomputable def pulseOutputField (k : Freq) (e : Vec3R) (n : Freq) (a b c : ℝ)
    (htrip : IsPulseTriple k e n) : WienerField where
  hat := pulseOutputHat k e a b c
  real_symm := fun ℓ => by
    unfold pulseOutputHat
    set K : ℝ := 2 * Real.pi * freqNorm k
    set dpos : Vec3C := ((K * a / 8 : ℝ) : ℂ) • ((-(c : ℂ) - Complex.I * (b : ℂ)) • realToVec3C e)
    set dneg : Vec3C := ((K * a / 8 : ℝ) : ℂ) • ((-(c : ℂ) + Complex.I * (b : ℂ)) • realToVec3C e)
    change (if -ℓ = k then dpos else 0) + (if -ℓ = -k then dneg else 0) =
      conjVec ((if ℓ = k then dpos else 0) + (if ℓ = -k then dneg else 0))
    rw [conjVec_add]
    have hconj_e : conjVec (realToVec3C e) = realToVec3C e := by
      ext i; simp [conjVec, realToVec3C]
    have hconj_pos : conjVec dpos = dneg := by
      ext i
      simp only [dpos, dneg, conjVec, PiLp.smul_apply, smul_eq_mul, realToVec3C,
        WithLp.ofLp_toLp, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I,
        map_neg]
      ring
    have hconj_neg : conjVec dneg = dpos := by
      rw [← hconj_pos, conjVec_conjVec]
    have h1 : (if -ℓ = k then dpos else 0) = conjVec (if ℓ = -k then dneg else 0) := by
      by_cases h : ℓ = -k
      · subst h; simp [hconj_neg]
      · have h' : -ℓ ≠ k := fun heq => h (by rw [← heq, neg_neg])
        simp [h, h', conjVec_zero]
    have h2 : (if -ℓ = -k then dneg else 0) = conjVec (if ℓ = k then dpos else 0) := by
      by_cases h : ℓ = k
      · subst h; simp [hconj_pos]
      · have h' : -ℓ ≠ -k := fun heq => h (neg_inj.mp heq)
        simp [h, h', conjVec_zero]
    rw [h1, h2, add_comm]
  mean_zero := by
    obtain ⟨hk, _⟩ := htrip
    unfold pulseOutputHat
    have h1 : (0 : Freq) ≠ k := hk.symm
    have h2 : (0 : Freq) ≠ -k := (neg_ne_zero.mpr hk).symm
    change (if (0 : Freq) = k then _ else 0) + (if (0 : Freq) = -k then _ else 0) = 0
    simp [h1, h2]
  div_free := fun ℓ => by
    obtain ⟨_, _, hke, _⟩ := htrip
    unfold pulseOutputHat
    set K : ℝ := 2 * Real.pi * freqNorm k
    set dpos : Vec3C := ((K * a / 8 : ℝ) : ℂ) • ((-(c : ℂ) - Complex.I * (b : ℂ)) • realToVec3C e)
    set dneg : Vec3C := ((K * a / 8 : ℝ) : ℂ) • ((-(c : ℂ) + Complex.I * (b : ℂ)) • realToVec3C e)
    change kDot ℓ ((if ℓ = k then dpos else 0) + (if ℓ = -k then dneg else 0)) = 0
    rw [kDot_add_right]
    have hk_e : kDot k (realToVec3C e) = 0 := by
      unfold kDot realToVec3C
      rw [← Complex.ofReal_zero, ← hke]
      unfold kDotVecR
      push_cast
      apply Finset.sum_congr rfl
      intro i _; simp
    have hkDot_rsmul : ∀ (q : Freq) (r : ℝ) (v : Vec3C), kDot q (r • v) = (r : ℂ) * kDot q v := by
      intro q r v
      unfold kDot
      simp only [PiLp.smul_apply, Complex.real_smul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _; ring
    have hdpos_dot : kDot k dpos = 0 := by
      dsimp [dpos]; rw [hkDot_rsmul, kDot_smul_right, hk_e, mul_zero, mul_zero]
    have hdneg_dot : kDot (-k) dneg = 0 := by
      dsimp [dneg]
      rw [hkDot_rsmul, kDot_smul_right, kDot_neg_left, hk_e, neg_zero, mul_zero, mul_zero]
    have h1 : kDot ℓ (if ℓ = k then dpos else 0) = 0 := by
      split_ifs with h; · exact h ▸ hdpos_dot
      · exact kDot_zero_right ℓ
    have h2 : kDot ℓ (if ℓ = -k then dneg else 0) = 0 := by
      split_ifs with h; · exact h ▸ hdneg_dot
      · exact kDot_zero_right ℓ
    rw [h1, h2, add_zero]
  summable_norm := by
    refine summable_of_ne_finset_zero (s := ({k, -k} : Finset Freq)) (fun ℓ hℓ => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hℓ
    unfold pulseOutputHat
    change ‖(if ℓ = k then _ else 0) + (if ℓ = -k then _ else 0)‖ = 0
    simp [hℓ.1, hℓ.2]

private lemma pulseOutputHat_summable_and_tsum_le (k : Freq) (e : Vec3R) (n : Freq) (a b c : ℝ)
    (htrip : IsPulseTriple k e n) :
    Summable (fun ℓ : Freq => ‖pulseOutputHat k e a b c ℓ‖) ∧
    (∑' ℓ : Freq, ‖pulseOutputHat k e a b c ℓ‖) ≤
      (2 * Real.pi * freqNorm k) * |a| * (|b| + |c|) / 4 := by
  have htrip' := htrip
  obtain ⟨_, he_norm, _⟩ := htrip'
  set K : ℝ := 2 * Real.pi * freqNorm k
  set dpos : Vec3C := ((K * a / 8 : ℝ) : ℂ) • ((-(c : ℂ) - Complex.I * (b : ℂ)) • realToVec3C e)
  set dneg : Vec3C := ((K * a / 8 : ℝ) : ℂ) • ((-(c : ℂ) + Complex.I * (b : ℂ)) • realToVec3C e)
  have hK_nn : 0 ≤ K := mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (freqNorm_nonneg k)
  have hdpos : ‖dpos‖ ≤ K * |a| * (|b| + |c|) / 8 := by
    dsimp [dpos]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_nonneg hK_nn, abs_of_pos (by norm_num : (0 : ℝ) < 8), norm_realToVec3C, he_norm, mul_one]
    have h1 := norm_complex_neg_sub_I_mul b c
    have hcoef : 0 ≤ K * |a| / 8 := by positivity
    calc K * |a| / 8 * ‖-(c : ℂ) - Complex.I * (b : ℂ)‖
        ≤ K * |a| / 8 * (|b| + |c|) := mul_le_mul_of_nonneg_left h1 hcoef
      _ = K * |a| * (|b| + |c|) / 8 := by ring
  have hdneg : ‖dneg‖ ≤ K * |a| * (|b| + |c|) / 8 := by
    dsimp [dneg]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_nonneg hK_nn, abs_of_pos (by norm_num : (0 : ℝ) < 8), norm_realToVec3C, he_norm, mul_one]
    have h1 := norm_complex_neg_add_I_mul b c
    have hcoef : 0 ≤ K * |a| / 8 := by positivity
    calc K * |a| / 8 * ‖-(c : ℂ) + Complex.I * (b : ℂ)‖
        ≤ K * |a| / 8 * (|b| + |c|) := mul_le_mul_of_nonneg_left h1 hcoef
      _ = K * |a| * (|b| + |c|) / 8 := by ring
  have hs1 := summable_ite_eq_norm k dpos
  have hs2 := summable_ite_eq_norm (-k) dneg
  have hsumm : Summable (fun ℓ : Freq => ‖pulseOutputHat k e a b c ℓ‖) :=
    (pulseOutputField k e n a b c htrip).summable_norm
  refine ⟨hsumm, ?_⟩
  have hpt : ∀ ℓ : Freq, ‖pulseOutputHat k e a b c ℓ‖ ≤
      ‖if ℓ = k then dpos else 0‖ + ‖if ℓ = -k then dneg else 0‖ := fun ℓ => by
    unfold pulseOutputHat; exact norm_add_le _ _
  calc ∑' ℓ : Freq, ‖pulseOutputHat k e a b c ℓ‖
      ≤ ∑' ℓ : Freq, (‖if ℓ = k then dpos else 0‖ + ‖if ℓ = -k then dneg else 0‖) :=
        Summable.tsum_le_tsum hpt hsumm (hs1.add hs2)
    _ = ‖dpos‖ + ‖dneg‖ := by
        rw [Summable.tsum_add hs1 hs2, tsum_ite_eq_norm, tsum_ite_eq_norm]
    _ ≤ K * |a| * (|b| + |c|) / 4 := by linarith

private lemma pulseFastOutputHat_summable_and_tsum_le (k n : Freq) (e : Vec3R) (N : ℕ) (a b c : ℝ)
    (htrip : IsPulseTriple k e n) :
    Summable (fun ℓ : Freq => ‖pulseFastOutputHat k n e N a b c ℓ‖) ∧
    (∑' ℓ : Freq, ‖pulseFastOutputHat k n e N a b c ℓ‖) ≤
      (2 * Real.pi * freqNorm k) * |a| * (|b| + |c|) / 4 := by
  obtain ⟨_, he_norm, _⟩ := htrip
  set K : ℝ := 2 * Real.pi * freqNorm k
  set m3 : Freq := (2 * (N : ℤ)) • n + k
  set dpos : Vec3C := ((K * a / 8 : ℝ) : ℂ) • ((-(c : ℂ) - Complex.I * (b : ℂ)) • realToVec3C e)
  set dneg : Vec3C := ((K * a / 8 : ℝ) : ℂ) • ((-(c : ℂ) + Complex.I * (b : ℂ)) • realToVec3C e)
  have hK_nn : 0 ≤ K := mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (freqNorm_nonneg k)
  have hdpos : ‖dpos‖ ≤ K * |a| * (|b| + |c|) / 8 := by
    dsimp [dpos]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_nonneg hK_nn, abs_of_pos (by norm_num : (0 : ℝ) < 8), norm_realToVec3C, he_norm, mul_one]
    have h1 := norm_complex_neg_sub_I_mul b c
    have hcoef : 0 ≤ K * |a| / 8 := by positivity
    calc K * |a| / 8 * ‖-(c : ℂ) - Complex.I * (b : ℂ)‖
        ≤ K * |a| / 8 * (|b| + |c|) := mul_le_mul_of_nonneg_left h1 hcoef
      _ = K * |a| * (|b| + |c|) / 8 := by ring
  have hdneg : ‖dneg‖ ≤ K * |a| * (|b| + |c|) / 8 := by
    dsimp [dneg]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_nonneg hK_nn, abs_of_pos (by norm_num : (0 : ℝ) < 8), norm_realToVec3C, he_norm, mul_one]
    have h1 := norm_complex_neg_add_I_mul b c
    have hcoef : 0 ≤ K * |a| / 8 := by positivity
    calc K * |a| / 8 * ‖-(c : ℂ) + Complex.I * (b : ℂ)‖
        ≤ K * |a| / 8 * (|b| + |c|) := mul_le_mul_of_nonneg_left h1 hcoef
      _ = K * |a| * (|b| + |c|) / 8 := by ring
  have hs1 := summable_ite_eq_norm m3 dpos
  have hs2 := summable_ite_eq_norm (-m3) dneg
  have hsumm : Summable (fun ℓ : Freq => ‖pulseFastOutputHat k n e N a b c ℓ‖) := by
    refine summable_of_ne_finset_zero (s := ({m3, -m3} : Finset Freq)) (fun ℓ hℓ => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hℓ
    unfold pulseFastOutputHat
    change ‖(if ℓ = m3 then _ else 0) + (if ℓ = -m3 then _ else 0)‖ = 0
    simp [hℓ.1, hℓ.2]
  refine ⟨hsumm, ?_⟩
  have hpt : ∀ ℓ : Freq, ‖pulseFastOutputHat k n e N a b c ℓ‖ ≤
      ‖if ℓ = m3 then dpos else 0‖ + ‖if ℓ = -m3 then dneg else 0‖ := fun ℓ => by
    unfold pulseFastOutputHat; exact norm_add_le _ _
  calc ∑' ℓ : Freq, ‖pulseFastOutputHat k n e N a b c ℓ‖
      ≤ ∑' ℓ : Freq, (‖if ℓ = m3 then dpos else 0‖ + ‖if ℓ = -m3 then dneg else 0‖) :=
        Summable.tsum_le_tsum hpt hsumm (hs1.add hs2)
    _ = ‖dpos‖ + ‖dneg‖ := by
        rw [Summable.tsum_add hs1 hs2, tsum_ite_eq_norm, tsum_ite_eq_norm]
    _ ≤ K * |a| * (|b| + |c|) / 4 := by linarith

/-! ### 3. Bounds on `ℬ(H, H)` from the Exact Eq. (6) Formula -/

private lemma pulse_heatPath_eq_pulseHeatField {T : ℝ} (hT : 0 ≤ T)
    (k n : Freq) (e : Vec3R) (N : ℕ) (a b c : ℝ)
    (htrip : IsPulseTriple k e n) (hN : 0 < N)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    pathExtend (heatPath hT (pulseDataField k n e N a b c htrip hN)) s =
      pulseHeatField k n e N a b c htrip hN s := by
  rw [pathExtend_apply _ hs]
  apply WienerField.ext; intro ℓ
  rfl

private lemma pulse_duhamelPath_self_hat {T : ℝ} (hT : 0 ≤ T)
    (k n : Freq) (e : Vec3R) (N : ℕ) (a b c : ℝ)
    (htrip : IsPulseTriple k e n) (hN : 0 < N)
    (t : Set.Icc (0 : ℝ) T) (ℓ : Freq) :
    let H_path := heatPath hT (pulseDataField k n e N a b c htrip hN)
    let K := 2 * Real.pi * freqNorm k
    let M := 2 * Real.pi * (N : ℝ) * freqNorm n
    (duhamelPath hT H_path H_path t).hat ℓ =
      ((Real.exp (-K ^ 2 * t.1) * (1 - Real.exp (-2 * M ^ 2 * t.1)) : ℝ) : ℂ) •
        (pulseOutputHat k e a b c ℓ +
          ((Real.exp (-2 * M ^ 2 * t.1) : ℝ) : ℂ) • pulseFastOutputHat k n e N a b c ℓ) := by
  dsimp only
  set H_path := heatPath hT (pulseDataField k n e N a b c htrip hN)
  have hcongr : (duhamelPath hT H_path H_path t).hat ℓ =
      duhamelHat (pulseHeatField k n e N a b c htrip hN)
        (pulseHeatField k n e N a b c htrip hN) t.1 ℓ := by
    change duhamelHat (pathExtend H_path) (pathExtend H_path) t.1 ℓ = _
    unfold duhamelHat
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le t.2.1] at hs
    have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans t.2.2⟩
    dsimp only
    rw [pulse_heatPath_eq_pulseHeatField hT k n e N a b c htrip hN hsT]
  rw [hcongr]
  exact pulse_duhamel_exact k n e N a b c htrip hN t.1 ℓ

private lemma pulse_duhamelPath_self_norm_le {T : ℝ} (hT : 0 ≤ T)
    (k n : Freq) (e : Vec3R) (N : ℕ) (a b c η : ℝ)
    (htrip : IsPulseTriple k e n) (hN : 0 < N)
    (habc : |a| + |b| + |c| ≤ η) :
    ‖duhamelPath hT (heatPath hT (pulseDataField k n e N a b c htrip hN))
      (heatPath hT (pulseDataField k n e N a b c htrip hN))‖ ≤
      (2 * Real.pi * freqNorm k) * η ^ 2 / 2 := by
  set K : ℝ := 2 * Real.pi * freqNorm k
  set M : ℝ := 2 * Real.pi * (N : ℝ) * freqNorm n
  have hK_nn : 0 ≤ K := mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (freqNorm_nonneg k)
  have hη_nn : 0 ≤ η := le_trans (by positivity) habc
  have habc_prod : |a| * (|b| + |c|) ≤ η ^ 2 := by
    have ha : |a| ≤ η := by linarith [abs_nonneg b, abs_nonneg c]
    have hbc : |b| + |c| ≤ η := by linarith [abs_nonneg a]
    nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]
  refine pathNorm_le _ (by positivity) (fun t => ?_)
  have h1 := pulseOutputHat_summable_and_tsum_le k e n a b c htrip
  have h2 := pulseFastOutputHat_summable_and_tsum_le k n e N a b c htrip
  have hexpK : Real.exp (-K ^ 2 * t.1) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [t.2.1, sq_nonneg K])
  have hexpM : Real.exp (-2 * M ^ 2 * t.1) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [t.2.1, sq_nonneg M])
  have h1m : 0 ≤ 1 - Real.exp (-2 * M ^ 2 * t.1) := by linarith
  have h1m_le : 1 - Real.exp (-2 * M ^ 2 * t.1) ≤ 1 := by linarith [Real.exp_pos (-2 * M ^ 2 * t.1)]
  have hα_nn : 0 ≤ Real.exp (-K ^ 2 * t.1) * (1 - Real.exp (-2 * M ^ 2 * t.1)) :=
    mul_nonneg (Real.exp_pos _).le h1m
  have hα_le : Real.exp (-K ^ 2 * t.1) * (1 - Real.exp (-2 * M ^ 2 * t.1)) ≤ 1 := by
    calc Real.exp (-K ^ 2 * t.1) * (1 - Real.exp (-2 * M ^ 2 * t.1))
        ≤ 1 * 1 := mul_le_mul hexpK h1m_le h1m zero_le_one
      _ = 1 := one_mul 1
  change ∑' ℓ : Freq, ‖(duhamelPath hT _ _ t).hat ℓ‖ ≤ _
  have hpt : ∀ ℓ : Freq, ‖(duhamelPath hT (heatPath hT (pulseDataField k n e N a b c htrip hN))
      (heatPath hT (pulseDataField k n e N a b c htrip hN)) t).hat ℓ‖ ≤
      ‖pulseOutputHat k e a b c ℓ‖ + ‖pulseFastOutputHat k n e N a b c ℓ‖ := by
    intro ℓ
    rw [pulse_duhamelPath_self_hat hT k n e N a b c htrip hN t ℓ]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα_nn]
    have htri : ‖pulseOutputHat k e a b c ℓ +
        ((Real.exp (-2 * M ^ 2 * t.1) : ℝ) : ℂ) • pulseFastOutputHat k n e N a b c ℓ‖ ≤
        ‖pulseOutputHat k e a b c ℓ‖ + ‖pulseFastOutputHat k n e N a b c ℓ‖ := by
      calc _ ≤ ‖pulseOutputHat k e a b c ℓ‖ +
            ‖((Real.exp (-2 * M ^ 2 * t.1) : ℝ) : ℂ) • pulseFastOutputHat k n e N a b c ℓ‖ :=
            norm_add_le _ _
        _ = ‖pulseOutputHat k e a b c ℓ‖ +
            Real.exp (-2 * M ^ 2 * t.1) * ‖pulseFastOutputHat k n e N a b c ℓ‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        _ ≤ ‖pulseOutputHat k e a b c ℓ‖ + 1 * ‖pulseFastOutputHat k n e N a b c ℓ‖ := by
            linarith [mul_le_mul_of_nonneg_right hexpM (norm_nonneg (pulseFastOutputHat k n e N a b c ℓ))]
        _ = ‖pulseOutputHat k e a b c ℓ‖ + ‖pulseFastOutputHat k n e N a b c ℓ‖ := by rw [one_mul]
    calc _ ≤ 1 * (‖pulseOutputHat k e a b c ℓ‖ + ‖pulseFastOutputHat k n e N a b c ℓ‖) :=
          mul_le_mul hα_le htri (norm_nonneg _) zero_le_one
      _ = ‖pulseOutputHat k e a b c ℓ‖ + ‖pulseFastOutputHat k n e N a b c ℓ‖ := one_mul _
  calc ∑' ℓ : Freq, ‖(duhamelPath hT _ _ t).hat ℓ‖
      ≤ ∑' ℓ : Freq, (‖pulseOutputHat k e a b c ℓ‖ + ‖pulseFastOutputHat k n e N a b c ℓ‖) :=
        Summable.tsum_le_tsum hpt (duhamelPath hT _ _ t).summable_norm (h1.1.add h2.1)
    _ = (∑' ℓ, ‖pulseOutputHat k e a b c ℓ‖) + (∑' ℓ, ‖pulseFastOutputHat k n e N a b c ℓ‖) :=
        Summable.tsum_add h1.1 h2.1
    _ ≤ K * |a| * (|b| + |c|) / 4 + K * |a| * (|b| + |c|) / 4 := add_le_add h1.2 h2.2
    _ = K * (|a| * (|b| + |c|)) / 2 := by ring
    _ ≤ K * η ^ 2 / 2 := by
        apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habc_prod hK_nn) (by norm_num)

private lemma pulse_duhamelPath_self_err_le {T : ℝ} (hT : 0 ≤ T)
    (k n : Freq) (e : Vec3R) (N : ℕ) (a b c η : ℝ)
    (htrip : IsPulseTriple k e n) (hN : 0 < N)
    (habc : |a| + |b| + |c| ≤ η) (t : Set.Icc (0 : ℝ) T) :
    let K := 2 * Real.pi * freqNorm k
    let M := 2 * Real.pi * (N : ℝ) * freqNorm n
    ‖duhamelPath hT (heatPath hT (pulseDataField k n e N a b c htrip hN))
        (heatPath hT (pulseDataField k n e N a b c htrip hN)) t -
      pulseOutputField k e n a b c htrip‖ ≤
      (K ^ 2 * t.1 + 2 * Real.exp (-2 * M ^ 2 * t.1)) * (K * η ^ 2 / 4) := by
  dsimp only
  set K : ℝ := 2 * Real.pi * freqNorm k
  set M : ℝ := 2 * Real.pi * (N : ℝ) * freqNorm n
  set α : ℝ := Real.exp (-K ^ 2 * t.1) * (1 - Real.exp (-2 * M ^ 2 * t.1))
  set β : ℝ := Real.exp (-2 * M ^ 2 * t.1)
  have hK_nn : 0 ≤ K := mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (freqNorm_nonneg k)
  have hη_nn : 0 ≤ η := le_trans (by positivity) habc
  have habc_prod : |a| * (|b| + |c|) ≤ η ^ 2 := by
    have ha : |a| ≤ η := by linarith [abs_nonneg b, abs_nonneg c]
    have hbc : |b| + |c| ≤ η := by linarith [abs_nonneg a]
    nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]
  have hexpK : Real.exp (-K ^ 2 * t.1) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [t.2.1, sq_nonneg K])
  have hβ_pos : 0 < β := Real.exp_pos _
  have hβ_le : β ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [t.2.1, sq_nonneg M])
  have hα_nn : 0 ≤ α := mul_nonneg (Real.exp_pos _).le (by linarith)
  have hα_le : α ≤ 1 := by
    calc α ≤ 1 * 1 := mul_le_mul hexpK (by linarith) (by linarith) zero_le_one
      _ = 1 := one_mul 1
  have h1mα : 1 - α ≤ K ^ 2 * t.1 + β := by
    have h1 : 1 - Real.exp (-K ^ 2 * t.1) ≤ K ^ 2 * t.1 := by
      linarith [Real.add_one_le_exp (-K ^ 2 * t.1)]
    have h2 : Real.exp (-K ^ 2 * t.1) * β ≤ β := by nlinarith
    have hrew : 1 - α = (1 - Real.exp (-K ^ 2 * t.1)) + Real.exp (-K ^ 2 * t.1) * β := by
      dsimp [α]; ring
    linarith
  have h1 := pulseOutputHat_summable_and_tsum_le k e n a b c htrip
  have h2 := pulseFastOutputHat_summable_and_tsum_le k n e N a b c htrip
  change ∑' ℓ : Freq, ‖(duhamelPath hT _ _ t - pulseOutputField k e n a b c htrip).hat ℓ‖ ≤ _
  have hpt : ∀ ℓ : Freq, ‖(duhamelPath hT (heatPath hT (pulseDataField k n e N a b c htrip hN))
      (heatPath hT (pulseDataField k n e N a b c htrip hN)) t -
      pulseOutputField k e n a b c htrip).hat ℓ‖ ≤
      (1 - α) * ‖pulseOutputHat k e a b c ℓ‖ + β * ‖pulseFastOutputHat k n e N a b c ℓ‖ := by
    intro ℓ
    rw [WienerField.sub_hat, pulse_duhamelPath_self_hat hT k n e N a b c htrip hN t ℓ]
    change ‖((α : ℝ) : ℂ) • (pulseOutputHat k e a b c ℓ +
        ((β : ℝ) : ℂ) • pulseFastOutputHat k n e N a b c ℓ) - pulseOutputHat k e a b c ℓ‖ ≤ _
    have hrew : ((α : ℝ) : ℂ) • (pulseOutputHat k e a b c ℓ +
        ((β : ℝ) : ℂ) • pulseFastOutputHat k n e N a b c ℓ) - pulseOutputHat k e a b c ℓ =
        (((α - 1 : ℝ) : ℂ) • pulseOutputHat k e a b c ℓ) +
        (((α * β : ℝ) : ℂ) • pulseFastOutputHat k n e N a b c ℓ) := by
      rw [smul_add, smul_smul, ← Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
        sub_smul, one_smul]
      abel
    rw [hrew]
    calc _ ≤ ‖(((α - 1 : ℝ) : ℂ) • pulseOutputHat k e a b c ℓ)‖ +
          ‖(((α * β : ℝ) : ℂ) • pulseFastOutputHat k n e N a b c ℓ)‖ := norm_add_le _ _
      _ = |α - 1| * ‖pulseOutputHat k e a b c ℓ‖ + |α * β| * ‖pulseFastOutputHat k n e N a b c ℓ‖ := by
          rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ = (1 - α) * ‖pulseOutputHat k e a b c ℓ‖ + (α * β) * ‖pulseFastOutputHat k n e N a b c ℓ‖ := by
          rw [abs_of_nonpos (by linarith), abs_of_nonneg (mul_nonneg hα_nn hβ_pos.le)]; ring
      _ ≤ (1 - α) * ‖pulseOutputHat k e a b c ℓ‖ + β * ‖pulseFastOutputHat k n e N a b c ℓ‖ := by
          have hαβ : α * β ≤ β := by nlinarith
          nlinarith [norm_nonneg (pulseFastOutputHat k n e N a b c ℓ)]
  have hsum_rhs : Summable (fun ℓ =>
      (1 - α) * ‖pulseOutputHat k e a b c ℓ‖ + β * ‖pulseFastOutputHat k n e N a b c ℓ‖) :=
    (h1.1.mul_left _).add (h2.1.mul_left _)
  calc ∑' ℓ : Freq, ‖(duhamelPath hT _ _ t - pulseOutputField k e n a b c htrip).hat ℓ‖
      ≤ ∑' ℓ : Freq, ((1 - α) * ‖pulseOutputHat k e a b c ℓ‖ +
          β * ‖pulseFastOutputHat k n e N a b c ℓ‖) :=
        Summable.tsum_le_tsum hpt (duhamelPath hT _ _ t - pulseOutputField k e n a b c htrip).summable_norm
          hsum_rhs
    _ = (1 - α) * (∑' ℓ, ‖pulseOutputHat k e a b c ℓ‖) +
        β * (∑' ℓ, ‖pulseFastOutputHat k n e N a b c ℓ‖) := by
        rw [Summable.tsum_add (h1.1.mul_left _) (h2.1.mul_left _), tsum_mul_left, tsum_mul_left]
    _ ≤ (1 - α) * (K * |a| * (|b| + |c|) / 4) + β * (K * |a| * (|b| + |c|) / 4) := by
        exact add_le_add (mul_le_mul_of_nonneg_left h1.2 (by linarith))
          (mul_le_mul_of_nonneg_left h2.2 hβ_pos.le)
    _ = ((1 - α) + β) * (K * (|a| * (|b| + |c|)) / 4) := by ring
    _ ≤ (K ^ 2 * t.1 + 2 * β) * (K * η ^ 2 / 4) := by
        have ht1 : 0 ≤ t.1 := t.2.1
        apply mul_le_mul (by linarith)
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habc_prod hK_nn) (by norm_num))
          (by positivity) (by positivity)

/-! ### 4. Mixed-Term Integral Substitution and Operator Norm Bound -/

private lemma mixed_time_integral_eq {M t : ℝ} (hM : 0 < M) (ht : 0 ≤ t) :
    M * (∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * Real.exp (-M ^ 2 * s)) =
      ∫ r in (0 : ℝ)..(M ^ 2 * t), Real.exp (-r) / Real.sqrt (M ^ 2 * t - r) := by
  have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos hM
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := fun r => Real.exp (-r) / Real.sqrt (M ^ 2 * t - r))
    (a := (0 : ℝ)) (b := t) (c := M ^ 2) hM2_pos.ne'
  simp only [mul_zero, smul_eq_mul] at hcomp
  have hcongr : (∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * Real.exp (-M ^ 2 * s)) =
      M * (∫ s in (0 : ℝ)..t, Real.exp (-(M ^ 2 * s)) / Real.sqrt (M ^ 2 * t - M ^ 2 * s)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    have hts_nn : 0 ≤ t - s := sub_nonneg.mpr hs.2
    have hsub : M ^ 2 * t - M ^ 2 * s = M ^ 2 * (t - s) := by ring
    have hsqrt : Real.sqrt (M ^ 2 * t - M ^ 2 * s) = M * Real.sqrt (t - s) := by
      rw [hsub, Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM.le]
    have hneg : -(M ^ 2 * s) = -M ^ 2 * s := by ring
    dsimp only
    rw [hsqrt, hneg]
    rcases eq_or_lt_of_le hts_nn with h0 | hpos
    · rw [← h0, Real.zero_rpow (by norm_num), Real.sqrt_zero, mul_zero, div_zero, zero_mul, mul_zero]
    · rw [Real.rpow_neg hts_nn, ← Real.sqrt_eq_rpow]
      have hsq_pos : 0 < Real.sqrt (t - s) := Real.sqrt_pos.mpr hpos
      field_simp [hM.ne', hsq_pos.ne']
  rw [hcongr, hcomp]
  field_simp [hM.ne']

private lemma duhamelPath_pulse_mixed_pointwise {T : ℝ} (hT : 0 ≤ T)
    (k n : Freq) (e : Vec3R) (N : ℕ) (a b c η : ℝ)
    (htrip : IsPulseTriple k e n) (hN : 0 < N)
    (habc : |a| + |b| + |c| ≤ η)
    (w : PathSpace T) (t : Set.Icc (0 : ℝ) T) :
    let H_path := heatPath hT (pulseDataField k n e N a b c htrip hN)
    let M := 2 * Real.pi * (N : ℝ) * freqNorm n
    ‖duhamelPath hT H_path w t‖ ≤
      cB0 * η * ‖w‖ * (∫ r in (0 : ℝ)..(M ^ 2 * t.1), Real.exp (-r) / Real.sqrt (M ^ 2 * t.1 - r)) ∧
    ‖duhamelPath hT w H_path t‖ ≤
      cB0 * η * ‖w‖ * (∫ r in (0 : ℝ)..(M ^ 2 * t.1), Real.exp (-r) / Real.sqrt (M ^ 2 * t.1 - r)) := by
  dsimp only
  set H_path := heatPath hT (pulseDataField k n e N a b c htrip hN)
  set M : ℝ := 2 * Real.pi * (N : ℝ) * freqNorm n
  have hn_pos : 0 < freqNorm n := freqNorm_pos_of_ne_zero htrip.2.2.2.2.1
  have hM_pos : 0 < M := by positivity
  have hη_nn : 0 ≤ η := le_trans (by positivity) habc
  have hH_bd : ∀ s ∈ Set.Icc (0 : ℝ) T, ‖pathExtend H_path s‖ ≤ M * η * Real.exp (-M ^ 2 * s) := by
    intro s hs
    rw [pulse_heatPath_eq_pulseHeatField hT k n e N a b c htrip hN hs]
    calc ‖pulseHeatField k n e N a b c htrip hN s‖
        ≤ M * (|a| + |b| + |c|) * Real.exp (-M ^ 2 * s) :=
          pulseHeatField_norm_le k n e N a b c htrip hN hs.1
      _ ≤ M * η * Real.exp (-M ^ 2 * s) := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habc hM_pos.le)
            (Real.exp_pos _).le
  have hint_rhs : IntervalIntegrable
      (fun s => (t.1 - s) ^ (-(1 / 2 : ℝ)) * (M * η * Real.exp (-M ^ 2 * s)) * ‖w‖) volume 0 t.1 := by
    have hcont : ContinuousOn (fun s : ℝ => M * η * Real.exp (-M ^ 2 * s) * ‖w‖) (Set.uIcc 0 t.1) := by
      fun_prop
    have hmul := (intervalIntegrable_rpow_neg_half t.2.1).mul_continuousOn hcont
    have heq : (fun s => (t.1 - s) ^ (-(1 / 2 : ℝ)) * (M * η * Real.exp (-M ^ 2 * s) * ‖w‖)) =
        fun s => (t.1 - s) ^ (-(1 / 2 : ℝ)) * (M * η * Real.exp (-M ^ 2 * s)) * ‖w‖ := by
      funext s; ring
    exact heq ▸ hmul
  have heval_rhs :
      cB0 * (∫ s in (0 : ℝ)..t.1,
          (t.1 - s) ^ (-(1 / 2 : ℝ)) * (M * η * Real.exp (-M ^ 2 * s)) * ‖w‖) =
      cB0 * η * ‖w‖ *
        (∫ r in (0 : ℝ)..(M ^ 2 * t.1), Real.exp (-r) / Real.sqrt (M ^ 2 * t.1 - r)) := by
    have hpull : (∫ s in (0 : ℝ)..t.1,
        (t.1 - s) ^ (-(1 / 2 : ℝ)) * (M * η * Real.exp (-M ^ 2 * s)) * ‖w‖) =
        (η * ‖w‖) * (M * (∫ s in (0 : ℝ)..t.1, (t.1 - s) ^ (-(1 / 2 : ℝ)) * Real.exp (-M ^ 2 * s))) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _; ring
    rw [hpull, mixed_time_integral_eq hM_pos t.2.1]
    ring
  have hIcc_sub : Set.Icc (0 : ℝ) t.1 ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right t.2.2
  have hbound_pair : ∀ (f g : PathSpace T),
      (∀ s ∈ Set.Icc (0 : ℝ) T, ‖pathExtend f s‖ * ‖pathExtend g s‖ ≤
        (M * η * Real.exp (-M ^ 2 * s)) * ‖w‖) →
      ‖duhamelPath hT f g t‖ ≤
        cB0 * η * ‖w‖ *
          (∫ r in (0 : ℝ)..(M ^ 2 * t.1), Real.exp (-r) / Real.sqrt (M ^ 2 * t.1 - r)) := by
    intro f g hfg
    have h1 := duhamelField_norm_le hT (pathExtend_continuousOn f) (pathExtend_continuousOn g) t.2
    have hcont_norm : ContinuousOn (fun s => ‖pathExtend f s‖ * ‖pathExtend g s‖) (Set.Icc 0 t.1) :=
      ContinuousOn.mul ((pathExtend_continuousOn f).mono hIcc_sub).norm
        ((pathExtend_continuousOn g).mono hIcc_sub).norm
    have hint_lhs : IntervalIntegrable
        (fun s => (t.1 - s) ^ (-(1 / 2 : ℝ)) * ‖pathExtend f s‖ * ‖pathExtend g s‖) volume 0 t.1 := by
      have hmul := (intervalIntegrable_rpow_neg_half t.2.1).mul_continuousOn
        (by rw [Set.uIcc_of_le t.2.1]; exact hcont_norm)
      have heq : (fun s => (t.1 - s) ^ (-(1 / 2 : ℝ)) * (‖pathExtend f s‖ * ‖pathExtend g s‖)) =
          fun s => (t.1 - s) ^ (-(1 / 2 : ℝ)) * ‖pathExtend f s‖ * ‖pathExtend g s‖ := by
        funext s; ring
      exact heq ▸ hmul
    have hmono : (∫ s in (0 : ℝ)..t.1,
          (t.1 - s) ^ (-(1 / 2 : ℝ)) * ‖pathExtend f s‖ * ‖pathExtend g s‖) ≤
        ∫ s in (0 : ℝ)..t.1,
          (t.1 - s) ^ (-(1 / 2 : ℝ)) * (M * η * Real.exp (-M ^ 2 * s)) * ‖w‖ := by
      refine intervalIntegral.integral_mono_ae_restrict t.2.1 hint_lhs hint_rhs ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hts : 0 ≤ (t.1 - s) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (sub_nonneg.mpr hs.2) _
      calc (t.1 - s) ^ (-(1 / 2 : ℝ)) * ‖pathExtend f s‖ * ‖pathExtend g s‖
          = (t.1 - s) ^ (-(1 / 2 : ℝ)) * (‖pathExtend f s‖ * ‖pathExtend g s‖) := by ring
        _ ≤ (t.1 - s) ^ (-(1 / 2 : ℝ)) * ((M * η * Real.exp (-M ^ 2 * s)) * ‖w‖) :=
            mul_le_mul_of_nonneg_left (hfg s (hIcc_sub hs)) hts
        _ = (t.1 - s) ^ (-(1 / 2 : ℝ)) * (M * η * Real.exp (-M ^ 2 * s)) * ‖w‖ := by ring
    calc ‖duhamelPath hT f g t‖
        ≤ cB0 * ∫ s in (0 : ℝ)..t.1,
            (t.1 - s) ^ (-(1 / 2 : ℝ)) * ‖pathExtend f s‖ * ‖pathExtend g s‖ := h1
      _ ≤ cB0 * ∫ s in (0 : ℝ)..t.1,
            (t.1 - s) ^ (-(1 / 2 : ℝ)) * (M * η * Real.exp (-M ^ 2 * s)) * ‖w‖ :=
          mul_le_mul_of_nonneg_left hmono cB0_pos.le
      _ = cB0 * η * ‖w‖ *
            (∫ r in (0 : ℝ)..(M ^ 2 * t.1), Real.exp (-r) / Real.sqrt (M ^ 2 * t.1 - r)) := heval_rhs
  refine ⟨hbound_pair H_path w (fun s hs => ?_), hbound_pair w H_path (fun s hs => ?_)⟩
  · exact mul_le_mul (hH_bd s hs) (pathExtend_norm_le w hs) (norm_nonneg _)
      (by positivity)
  · rw [mul_comm]
    exact mul_le_mul (hH_bd s hs) (pathExtend_norm_le w hs) (norm_nonneg _)
      (by positivity)

private lemma mixed_integral_J_uniform_le {C_J : ℝ}
    (hJ : ∀ z : ℝ, 0 < z →
      (∫ r in (0 : ℝ)..z, Real.exp (-r) / Real.sqrt (z - r)) ≤
        min (2 * Real.sqrt z) (C_J * z ^ (-(1 / 2 : ℝ))))
    {z : ℝ} (hz : 0 ≤ z) :
    (∫ r in (0 : ℝ)..z, Real.exp (-r) / Real.sqrt (z - r)) ≤ max 2 C_J := by
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · simp only [intervalIntegral.integral_same]
    exact le_trans (by norm_num) (le_max_left 2 C_J)
  · have hbound := hJ z hz_pos
    rcases le_or_gt z 1 with hz1 | hz1
    · have h1 : (∫ r in (0 : ℝ)..z, Real.exp (-r) / Real.sqrt (z - r)) ≤ 2 * Real.sqrt z :=
        le_trans hbound (min_le_left _ _)
      have hsq : Real.sqrt z ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hz1
      exact le_trans h1 (le_trans (by linarith) (le_max_left 2 C_J))
    · have h1 : (∫ r in (0 : ℝ)..z, Real.exp (-r) / Real.sqrt (z - r)) ≤ C_J * z ^ (-(1 / 2 : ℝ)) :=
        le_trans hbound (min_le_right _ _)
      have hCJ_nn : 0 ≤ C_J := by
        have hnn := mixed_integral_J_nonneg hz
        have hzp : 0 < z ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hz_pos _
        nlinarith
      have hpow : z ^ (-(1 / 2 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg hz_pos.le, ← Real.sqrt_eq_rpow]
        have hsq : 1 ≤ Real.sqrt z := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hz1.le
        exact inv_le_one_of_one_le₀ hsq
      have h2 : C_J * z ^ (-(1 / 2 : ℝ)) ≤ C_J := by nlinarith
      exact le_trans h1 (le_trans h2 (le_max_right 2 C_J))

/-! ### 5. Fixed-`N` Contraction & Endpoint Bound, and Main Proof of Lemma 2.1 -/

private lemma lem_2_1_pulse_step
    {C_J η B_K R ε : ℝ} (hCJ_pos : 0 < C_J) (hη_pos : 0 < η) (hR_pos : 0 < R) (hε : 0 < ε)
    (hJ : ∀ z : ℝ, 0 < z →
      (∫ r in (0 : ℝ)..z, Real.exp (-r) / Real.sqrt (z - r)) ≤
        min (2 * Real.sqrt z) (C_J * z ^ (-(1 / 2 : ℝ))))
    (hη_eq : cB0 * η * max 2 C_J = 1 / 8)
    {k n : Freq} {e : Vec3R} (htrip : IsPulseTriple k e n)
    {N : ℕ} (hN_pos : 0 < N)
    {a b c : ℝ} (habc : |a| + |b| + |c| ≤ η)
    {v : WienerField} (hv_bd : ‖v‖ ≤ B_K)
    (hR_ge : 2 * (1 + B_K + (2 * Real.pi * freqNorm k) * η ^ 2 / 2) ≤ R)
    (hM_gt_one : 1 < 2 * Real.pi * (N : ℝ) * freqNorm n)
    (hsmall_contr : 16 * cB0 * Real.sqrt (pulseTime n N) * R ≤ 1)
    (hheat_err : ∀ ht : 0 ≤ pulseTime n N, ‖heatField (pulseTime n N) ht v - v‖ < ε / 5)
    (hM_err1 : η / (2 * Real.pi * (N : ℝ) * freqNorm n) < ε / 5)
    (hM_err3 : (((2 * Real.pi * freqNorm k) ^ 2 * pulseTime n N +
      2 * Real.exp (-2 * (2 * Real.pi * (N : ℝ) * freqNorm n) ^ 2 * pulseTime n N)) *
      ((2 * Real.pi * freqNorm k) * η ^ 2 / 4)) < ε / 5)
    (hM_err4 : 10 * cB0 * C_J * η * R / ε < Real.sqrt (2 * Real.log (2 * Real.pi * (N : ℝ) * freqNorm n)))
    (hM_err5 : Real.sqrt (pulseTime n N) < ε / (10 * cB0 * R ^ 2)) :
    ∃ (u0 : WienerField) (u : ℝ → WienerField),
      (∀ ℓ : Freq, u0.hat ℓ = v.hat ℓ + pulseDataHat k n e N a b c ℓ) ∧
      IsMildSolOn u0 (pulseTime n N) u ∧
      (∑' ℓ : Freq, ‖(u (pulseTime n N)).hat ℓ -
        (v.hat ℓ + pulseOutputHat k e a b c ℓ)‖) < ε := by
  set M : ℝ := 2 * Real.pi * (N : ℝ) * freqNorm n
  set K_freq : ℝ := 2 * Real.pi * freqNorm k
  set tN : ℝ := pulseTime n N
  have hM_pos : 0 < M := by linarith
  have hlogM_pos : 0 < Real.log M := Real.log_pos hM_gt_one
  have htN_eq : tN = 2 * (M ^ 2)⁻¹ * Real.log M := rfl
  have htN_pos : 0 < tN := by rw [htN_eq]; positivity
  have htN_nn : 0 ≤ tN := htN_pos.le
  let h_N : WienerField := pulseDataField k n e N a b c htrip hN_pos
  let H_path : PathSpace tN := heatPath htN_nn h_N
  have hmixed_norm : ∀ w : PathSpace tN,
      ‖duhamelPath htN_nn H_path w‖ ≤ (1 / 8 : ℝ) * ‖w‖ ∧
      ‖duhamelPath htN_nn w H_path‖ ≤ (1 / 8 : ℝ) * ‖w‖ := by
    intro w
    have hpt := fun t : Set.Icc (0 : ℝ) tN =>
      duhamelPath_pulse_mixed_pointwise htN_nn k n e N a b c η htrip hN_pos habc w t
    have hJ_le : ∀ t : Set.Icc (0 : ℝ) tN,
        (∫ r in (0 : ℝ)..(M ^ 2 * t.1), Real.exp (-r) / Real.sqrt (M ^ 2 * t.1 - r)) ≤ max 2 C_J :=
      fun t => mixed_integral_J_uniform_le hJ (mul_nonneg (sq_nonneg M) t.2.1)
    refine ⟨pathNorm_le _ (by positivity) (fun t => ?_), pathNorm_le _ (by positivity) (fun t => ?_)⟩
    · calc ‖duhamelPath htN_nn H_path w t‖
          ≤ cB0 * η * ‖w‖ * (∫ r in (0 : ℝ)..(M ^ 2 * t.1),
              Real.exp (-r) / Real.sqrt (M ^ 2 * t.1 - r)) := (hpt t).1
        _ ≤ cB0 * η * ‖w‖ * max 2 C_J :=
            mul_le_mul_of_nonneg_left (hJ_le t) (by have := cB0_pos; positivity)
        _ = (cB0 * η * max 2 C_J) * ‖w‖ := by ring
        _ = (1 / 8 : ℝ) * ‖w‖ := by rw [hη_eq]
    · calc ‖duhamelPath htN_nn w H_path t‖
          ≤ cB0 * η * ‖w‖ * (∫ r in (0 : ℝ)..(M ^ 2 * t.1),
              Real.exp (-r) / Real.sqrt (M ^ 2 * t.1 - r)) := (hpt t).2
        _ ≤ cB0 * η * ‖w‖ * max 2 C_J :=
            mul_le_mul_of_nonneg_left (hJ_le t) (by have := cB0_pos; positivity)
        _ = (cB0 * η * max 2 C_J) * ‖w‖ := by ring
        _ = (1 / 8 : ℝ) * ‖w‖ := by rw [hη_eq]
  let B_ball : Set (PathSpace tN) := Metric.closedBall 0 R
  have : CompleteSpace B_ball := Metric.isClosed_closedBall.completeSpace_coe
  let Φ_raw : PathSpace tN → PathSpace tN := fun w =>
    heatPath htN_nn v + duhamelPath htN_nn H_path H_path +
      duhamelPath htN_nn H_path w + duhamelPath htN_nn w H_path + duhamelPath htN_nn w w
  have hmaps : ∀ w ∈ B_ball, Φ_raw w ∈ B_ball := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw ⊢
    have h1 : ‖heatPath htN_nn v‖ ≤ B_K := (heatPath_norm_le htN_nn v).trans hv_bd
    have h2 : ‖duhamelPath htN_nn H_path H_path‖ ≤ K_freq * η ^ 2 / 2 :=
      pulse_duhamelPath_self_norm_le htN_nn k n e N a b c η htrip hN_pos habc
    have h3 : ‖duhamelPath htN_nn H_path w‖ ≤ R / 8 := by linarith [(hmixed_norm w).1]
    have h4 : ‖duhamelPath htN_nn w H_path‖ ≤ R / 8 := by linarith [(hmixed_norm w).2]
    have h5 : ‖duhamelPath htN_nn w w‖ ≤ R / 8 := by
      have hdu := duhamelPath_norm_le htN_nn w w
      have hw2 : ‖w‖ * ‖w‖ ≤ R * R := mul_le_mul hw hw (norm_nonneg w) hR_pos.le
      have hcoef : 0 ≤ 2 * cB0 * Real.sqrt tN := by have := cB0_pos; positivity
      calc ‖duhamelPath htN_nn w w‖
          ≤ (2 * cB0 * Real.sqrt tN) * (‖w‖ * ‖w‖) := by linarith
        _ ≤ (2 * cB0 * Real.sqrt tN) * (R * R) := mul_le_mul_of_nonneg_left hw2 hcoef
        _ = (16 * cB0 * Real.sqrt tN * R) * (R / 8) := by ring
        _ ≤ 1 * (R / 8) := mul_le_mul_of_nonneg_right hsmall_contr (by linarith)
        _ = R / 8 := one_mul _
    have htri : ‖Φ_raw w‖ ≤
        ‖heatPath htN_nn v‖ + ‖duhamelPath htN_nn H_path H_path‖ +
        ‖duhamelPath htN_nn H_path w‖ + ‖duhamelPath htN_nn w H_path‖ + ‖duhamelPath htN_nn w w‖ := by
      dsimp [Φ_raw]
      have t1 := norm_add_le
        (heatPath htN_nn v + duhamelPath htN_nn H_path H_path +
          duhamelPath htN_nn H_path w + duhamelPath htN_nn w H_path)
        (duhamelPath htN_nn w w)
      have t2 := norm_add_le
        (heatPath htN_nn v + duhamelPath htN_nn H_path H_path + duhamelPath htN_nn H_path w)
        (duhamelPath htN_nn w H_path)
      have t3 := norm_add_le
        (heatPath htN_nn v + duhamelPath htN_nn H_path H_path) (duhamelPath htN_nn H_path w)
      have t4 := norm_add_le (heatPath htN_nn v) (duhamelPath htN_nn H_path H_path)
      linarith
    linarith
  let Φ : B_ball → B_ball := fun w => ⟨Φ_raw w.1, hmaps w.1 w.2⟩
  have hcontr : ContractingWith (1 / 2 : NNReal) Φ := by
    refine ⟨by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro w₁ w₂
    change dist (Φ_raw w₁.1) (Φ_raw w₂.1) ≤ (1 / 2 : ℝ) * dist w₁.1 w₂.1
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : Φ_raw w₁.1 - Φ_raw w₂.1 =
        duhamelPath htN_nn H_path (w₁.1 - w₂.1) +
        duhamelPath htN_nn (w₁.1 - w₂.1) H_path +
        (duhamelPath htN_nn w₁.1 w₁.1 - duhamelPath htN_nn w₂.1 w₂.1) := by
      dsimp [Φ_raw]
      rw [duhamelPath_sub_right, duhamelPath_sub_left]
      abel
    rw [hsub]
    have hw1 : ‖w₁.1‖ ≤ R := by
      have h := Metric.mem_closedBall.mp w₁.2; rwa [dist_zero_right] at h
    have hw2 : ‖w₂.1‖ ≤ R := by
      have h := Metric.mem_closedBall.mp w₂.2; rwa [dist_zero_right] at h
    have hq : ‖duhamelPath htN_nn w₁.1 w₁.1 - duhamelPath htN_nn w₂.1 w₂.1‖ ≤
        (1 / 4 : ℝ) * ‖w₁.1 - w₂.1‖ := by
      have hd := duhamelPath_diag_diff_le htN_nn w₁.1 w₂.1
      have hcoef : 0 ≤ 2 * cB0 * Real.sqrt tN := by have := cB0_pos; positivity
      have h2 : 2 * cB0 * Real.sqrt tN * (‖w₁.1‖ + ‖w₂.1‖) ≤ 1 / 4 := by
        calc 2 * cB0 * Real.sqrt tN * (‖w₁.1‖ + ‖w₂.1‖)
            ≤ 2 * cB0 * Real.sqrt tN * (R + R) := mul_le_mul_of_nonneg_left (by linarith) hcoef
          _ = (16 * cB0 * Real.sqrt tN * R) / 4 := by ring
          _ ≤ 1 / 4 := by linarith
      exact hd.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have htri1 := norm_add_le
      (duhamelPath htN_nn H_path (w₁.1 - w₂.1) + duhamelPath htN_nn (w₁.1 - w₂.1) H_path)
      (duhamelPath htN_nn w₁.1 w₁.1 - duhamelPath htN_nn w₂.1 w₂.1)
    have htri2 := norm_add_le
      (duhamelPath htN_nn H_path (w₁.1 - w₂.1))
      (duhamelPath htN_nn (w₁.1 - w₂.1) H_path)
    linarith [(hmixed_norm (w₁.1 - w₂.1)).1, (hmixed_norm (w₁.1 - w₂.1)).2]
  have : Nonempty B_ball := ⟨⟨0, by rw [Metric.mem_closedBall, dist_self]; exact hR_pos.le⟩⟩
  let w_fix : B_ball := hcontr.fixedPoint Φ
  have hw_fix_eq : Φ_raw w_fix.1 = w_fix.1 := congrArg Subtype.val hcontr.fixedPoint_isFixedPt
  have hw_norm : ‖w_fix.1‖ ≤ R := by
    have h := Metric.mem_closedBall.mp w_fix.2; rwa [dist_zero_right] at h
  let u0 : WienerField := v + h_N
  let u_path : PathSpace tN := H_path + w_fix.1
  have hu_path_eq : u_path = heatPath htN_nn u0 + duhamelPath htN_nn u_path u_path := by
    have hdu_expand : duhamelPath htN_nn u_path u_path =
        duhamelPath htN_nn H_path H_path + duhamelPath htN_nn H_path w_fix.1 +
        duhamelPath htN_nn w_fix.1 H_path + duhamelPath htN_nn w_fix.1 w_fix.1 := by
      dsimp [u_path]
      rw [duhamelPath_add_left, duhamelPath_add_right, duhamelPath_add_right]
      abel
    have hheat_u0 : heatPath htN_nn u0 = heatPath htN_nn v + H_path := by
      dsimp [u0, H_path]; exact heatPath_add htN_nn v h_N
    calc u_path = H_path + Φ_raw w_fix.1 := by dsimp [u_path]; rw [hw_fix_eq]
      _ = (heatPath htN_nn v + H_path) +
            (duhamelPath htN_nn H_path H_path + duhamelPath htN_nn H_path w_fix.1 +
             duhamelPath htN_nn w_fix.1 H_path + duhamelPath htN_nn w_fix.1 w_fix.1) := by
          dsimp [Φ_raw]; abel
      _ = heatPath htN_nn u0 + duhamelPath htN_nn u_path u_path := by rw [hheat_u0, hdu_expand]
  have hu_mild : IsMildSolOn u0 tN (pathExtend u_path) := by
    refine isMildSolOn_of_continuousOn htN_nn (pathExtend_continuousOn u_path) ?_
    intro t ht ℓ
    rw [pathExtend_apply u_path ht]
    exact congrArg (fun p : PathSpace tN => (p ⟨t, ht⟩).hat ℓ) hu_path_eq
  let tN_mem : Set.Icc (0 : ℝ) tN := ⟨tN, htN_nn, le_rfl⟩
  let D_field : WienerField := pulseOutputField k e n a b c htrip
  have hM2tN : M ^ 2 * tN = 2 * Real.log M := by
    rw [htN_eq]; field_simp [hM_pos.ne']
  have hexp_M2tN : Real.exp (-M ^ 2 * tN) = (M ^ 2)⁻¹ := by
    have h1 : -M ^ 2 * tN = -(((2 : ℕ) : ℝ) * Real.log M) := by push_cast; linarith [hM2tN]
    rw [h1, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hM_pos]
  -- Piece 1: ‖H(tN)‖ < ε / 5
  have herr1 : ‖H_path tN_mem‖ < ε / 5 := by
    have h1 : ‖H_path tN_mem‖ ≤ M * η * Real.exp (-M ^ 2 * tN) := by
      have heq : H_path tN_mem = pulseHeatField k n e N a b c htrip hN_pos tN := by
        apply WienerField.ext; intro ℓ; rfl
      rw [heq]
      calc ‖pulseHeatField k n e N a b c htrip hN_pos tN‖
          ≤ M * (|a| + |b| + |c|) * Real.exp (-M ^ 2 * tN) :=
            pulseHeatField_norm_le k n e N a b c htrip hN_pos htN_nn
        _ ≤ M * η * Real.exp (-M ^ 2 * tN) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habc hM_pos.le) (Real.exp_pos _).le
    rw [hexp_M2tN] at h1
    have h2 : M * η * (M ^ 2)⁻¹ = η / M := by field_simp [hM_pos.ne']
    rw [h2] at h1
    linarith
  -- Piece 2: ‖heatField tN v - v‖ < ε / 5
  have herr2 : ‖heatPath htN_nn v tN_mem - v‖ < ε / 5 := hheat_err htN_nn
  -- Piece 3: ‖ℬ(H, H)(tN) - D‖ < ε / 5
  have herr3 : ‖duhamelPath htN_nn H_path H_path tN_mem - D_field‖ < ε / 5 :=
    lt_of_le_of_lt (pulse_duhamelPath_self_err_le htN_nn k n e N a b c η htrip hN_pos habc tN_mem)
      hM_err3
  -- Piece 4: ‖ℬ(H, w)(tN)‖ + ‖ℬ(w, H)(tN)‖ < ε / 5
  have herr4 : ‖duhamelPath htN_nn H_path w_fix.1 tN_mem‖ +
      ‖duhamelPath htN_nn w_fix.1 H_path tN_mem‖ < ε / 5 := by
    have hpt := duhamelPath_pulse_mixed_pointwise htN_nn k n e N a b c η htrip hN_pos habc
      w_fix.1 tN_mem
    have hz_pos : 0 < M ^ 2 * tN := by rw [hM2tN]; positivity
    have hJ_decay : (∫ r in (0 : ℝ)..(M ^ 2 * tN),
        Real.exp (-r) / Real.sqrt (M ^ 2 * tN - r)) ≤ C_J * (2 * Real.log M) ^ (-(1 / 2 : ℝ)) := by
      calc (∫ r in (0 : ℝ)..(M ^ 2 * tN), Real.exp (-r) / Real.sqrt (M ^ 2 * tN - r))
          ≤ C_J * (M ^ 2 * tN) ^ (-(1 / 2 : ℝ)) := le_trans (hJ (M ^ 2 * tN) hz_pos) (min_le_right _ _)
        _ = C_J * (2 * Real.log M) ^ (-(1 / 2 : ℝ)) := by rw [hM2tN]
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.log M) := Real.sqrt_pos.mpr (by positivity)
    have hpow_eq : (2 * Real.log M) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (2 * Real.log M))⁻¹ := by
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    have hcomb : 2 * cB0 * η * ‖w_fix.1‖ * (C_J * (2 * Real.log M) ^ (-(1 / 2 : ℝ))) < ε / 5 := by
      have h1 : 2 * cB0 * η * ‖w_fix.1‖ * (C_J * (2 * Real.log M) ^ (-(1 / 2 : ℝ))) ≤
          (2 * cB0 * C_J * η * R) / Real.sqrt (2 * Real.log M) := by
        rw [hpow_eq, div_eq_mul_inv]
        have hcoef : 0 ≤ 2 * cB0 * η * (C_J * (Real.sqrt (2 * Real.log M))⁻¹) := by
          have := cB0_pos; positivity
        have hrew : 2 * cB0 * η * ‖w_fix.1‖ * (C_J * (Real.sqrt (2 * Real.log M))⁻¹) =
            (2 * cB0 * η * (C_J * (Real.sqrt (2 * Real.log M))⁻¹)) * ‖w_fix.1‖ := by ring
        rw [hrew]
        calc _ ≤ (2 * cB0 * η * (C_J * (Real.sqrt (2 * Real.log M))⁻¹)) * R :=
              mul_le_mul_of_nonneg_left hw_norm hcoef
          _ = 2 * cB0 * C_J * η * R * (Real.sqrt (2 * Real.log M))⁻¹ := by ring
      have h2 : (2 * cB0 * C_J * η * R) / Real.sqrt (2 * Real.log M) < ε / 5 := by
        rw [div_lt_iff₀ hsqrt_pos]
        have h3 := (div_lt_iff₀ hε).mp hM_err4
        linarith
      exact lt_of_le_of_lt h1 h2
    have hsum_le : ‖duhamelPath htN_nn H_path w_fix.1 tN_mem‖ +
        ‖duhamelPath htN_nn w_fix.1 H_path tN_mem‖ ≤
        2 * cB0 * η * ‖w_fix.1‖ * (C_J * (2 * Real.log M) ^ (-(1 / 2 : ℝ))) := by
      have hnn : 0 ≤ cB0 * η * ‖w_fix.1‖ := by have := cB0_pos; positivity
      have h1 := hpt.1.trans (mul_le_mul_of_nonneg_left hJ_decay hnn)
      have h2 := hpt.2.trans (mul_le_mul_of_nonneg_left hJ_decay hnn)
      linarith
    exact lt_of_le_of_lt hsum_le hcomb
  -- Piece 5: ‖ℬ(w, w)(tN)‖ < ε / 5
  have herr5 : ‖duhamelPath htN_nn w_fix.1 w_fix.1 tN_mem‖ < ε / 5 := by
    have h1 := (norm_eval_le_pathNorm (duhamelPath htN_nn w_fix.1 w_fix.1) tN_mem).trans
      (duhamelPath_norm_le htN_nn w_fix.1 w_fix.1)
    have hw2 : ‖w_fix.1‖ * ‖w_fix.1‖ ≤ R ^ 2 := by
      rw [sq]; exact mul_le_mul hw_norm hw_norm (norm_nonneg _) hR_pos.le
    have hcoef : 0 < 2 * cB0 * R ^ 2 := by have := cB0_pos; positivity
    calc ‖duhamelPath htN_nn w_fix.1 w_fix.1 tN_mem‖
        ≤ (2 * cB0 * Real.sqrt tN) * (‖w_fix.1‖ * ‖w_fix.1‖) := by linarith
      _ ≤ (2 * cB0 * Real.sqrt tN) * R ^ 2 :=
          mul_le_mul_of_nonneg_left hw2 (by have := cB0_pos; positivity)
      _ = (2 * cB0 * R ^ 2) * Real.sqrt tN := by ring
      _ < (2 * cB0 * R ^ 2) * (ε / (10 * cB0 * R ^ 2)) := mul_lt_mul_of_pos_left hM_err5 hcoef
      _ = ε / 5 := by field_simp [cB0_pos.ne', hR_pos.ne']; ring
  -- Combine all 5 pieces
  refine ⟨u0, pathExtend u_path, fun ℓ => rfl, hu_mild, ?_⟩
  have htsum_eq : (∑' ℓ : Freq, ‖(pathExtend u_path tN).hat ℓ -
      (v.hat ℓ + pulseOutputHat k e a b c ℓ)‖) = ‖u_path tN_mem - (v + D_field)‖ := by
    rw [pathExtend_apply u_path ⟨htN_nn, le_rfl⟩]
    rfl
  rw [htsum_eq]
  have hdecomp : u_path tN_mem - (v + D_field) =
      H_path tN_mem + (heatPath htN_nn v tN_mem - v) +
      (duhamelPath htN_nn H_path H_path tN_mem - D_field) +
      duhamelPath htN_nn H_path w_fix.1 tN_mem +
      duhamelPath htN_nn w_fix.1 H_path tN_mem +
      duhamelPath htN_nn w_fix.1 w_fix.1 tN_mem := by
    have hw_eval : w_fix.1 tN_mem = Φ_raw w_fix.1 tN_mem :=
      congrArg (fun p : PathSpace tN => p tN_mem) hw_fix_eq.symm
    change H_path tN_mem + w_fix.1 tN_mem - (v + D_field) = _
    rw [hw_eval]
    change H_path tN_mem + (heatPath htN_nn v tN_mem +
        duhamelPath htN_nn H_path H_path tN_mem +
        duhamelPath htN_nn H_path w_fix.1 tN_mem +
        duhamelPath htN_nn w_fix.1 H_path tN_mem +
        duhamelPath htN_nn w_fix.1 w_fix.1 tN_mem) - (v + D_field) = _
    abel
  rw [hdecomp]
  have t1 := norm_add_le
    (H_path tN_mem + (heatPath htN_nn v tN_mem - v) +
      (duhamelPath htN_nn H_path H_path tN_mem - D_field) +
      duhamelPath htN_nn H_path w_fix.1 tN_mem + duhamelPath htN_nn w_fix.1 H_path tN_mem)
    (duhamelPath htN_nn w_fix.1 w_fix.1 tN_mem)
  have t2 := norm_add_le
    (H_path tN_mem + (heatPath htN_nn v tN_mem - v) +
      (duhamelPath htN_nn H_path H_path tN_mem - D_field) +
      duhamelPath htN_nn H_path w_fix.1 tN_mem)
    (duhamelPath htN_nn w_fix.1 H_path tN_mem)
  have t3 := norm_add_le
    (H_path tN_mem + (heatPath htN_nn v tN_mem - v) +
      (duhamelPath htN_nn H_path H_path tN_mem - D_field))
    (duhamelPath htN_nn H_path w_fix.1 tN_mem)
  have t4 := norm_add_le
    (H_path tN_mem + (heatPath htN_nn v tN_mem - v))
    (duhamelPath htN_nn H_path H_path tN_mem - D_field)
  have t5 := norm_add_le (H_path tN_mem) (heatPath htN_nn v tN_mem - v)
  linarith

/-- **Proof of Lemma 2.1** (`CriticalBesovNS.lem_2_1_pulse`):
There exists an absolute constant `η > 0` such that for every admissible pulse triple `(k, e, n)`,
every totally bounded set `K ⊂ A`, and every `ε > 0`, there is `N₀` such that for all `N ≥ N₀`,
all `|a| + |b| + |c| ≤ η`, and all `v ∈ K`, the mild solution from datum `v + h_N` exists on
`[0, t_N]` and satisfies `‖u(t_N) - (v + D)‖_A < ε`. -/
theorem lem_2_1_pulse_proof :
    ∃ η : ℝ, 0 < η ∧
      ∀ (k : Freq) (e : Vec3R) (n : Freq), IsPulseTriple k e n →
      ∀ (K : Set WienerField),
        (∀ ε : ℝ, 0 < ε → ∃ S : Finset WienerField,
          (∀ w ∈ S, w ∈ K) ∧ ∀ v ∈ K, ∃ w ∈ S, wienerDist v w < ε) →
      ∀ ε : ℝ, 0 < ε →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ (a b c : ℝ), |a| + |b| + |c| ≤ η →
          ∀ v ∈ K,
            ∃ (u0 : WienerField) (u : ℝ → WienerField),
              (∀ ℓ : Freq, u0.hat ℓ = v.hat ℓ + pulseDataHat k n e N a b c ℓ) ∧
              IsMildSolOn u0 (pulseTime n N) u ∧
              (∑' ℓ : Freq, ‖(u (pulseTime n N)).hat ℓ -
                (v.hat ℓ + pulseOutputHat k e a b c ℓ)‖) < ε := by
  obtain ⟨C_J, hCJ_pos, hJ⟩ := mixed_integral_J_bound
  have hCJmax_pos : 0 < max 2 C_J := lt_of_lt_of_le (by norm_num) (le_max_left 2 C_J)
  set η : ℝ := 1 / (8 * cB0 * max 2 C_J)
  have hη_pos : 0 < η := by have := cB0_pos; positivity
  have hη_eq : cB0 * η * max 2 C_J = 1 / 8 := by
    dsimp [η]; field_simp [cB0_pos.ne', hCJmax_pos.ne']
  refine ⟨η, hη_pos, fun k e n htrip K hK ε hε => ?_⟩
  obtain ⟨S₁, _, hnet₁⟩ := hK 1 zero_lt_one
  set B_K : ℝ := (∑ w ∈ S₁, ‖w‖) + 1
  have hBK_nn : 0 ≤ B_K := by
    have hsum_nn : 0 ≤ ∑ w ∈ S₁, ‖w‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    linarith
  have hK_bd : ∀ v ∈ K, ‖v‖ ≤ B_K := by
    intro v hv
    obtain ⟨w, hwS, hvw⟩ := hnet₁ v hv
    have hw_le : ‖w‖ ≤ ∑ w' ∈ S₁, ‖w'‖ :=
      Finset.single_le_sum (f := fun w' => ‖w'‖) (fun _ _ => norm_nonneg _) hwS
    have hdist : ‖v - w‖ < 1 := hvw
    have htri : ‖v‖ ≤ ‖v - w‖ + ‖w‖ := by simpa using norm_add_le (v - w) w
    linarith
  obtain ⟨δ_heat, hδ_heat_pos, hheat_unif⟩ := heatField_uniform_tendsto_zero hK (ε / 5) (by linarith)
  set K_freq : ℝ := 2 * Real.pi * freqNorm k
  have hKf_pos : 0 < K_freq := by
    have := freqNorm_pos_of_ne_zero htrip.1
    dsimp [K_freq]; positivity
  set R : ℝ := 2 * (1 + B_K + K_freq * η ^ 2 / 2)
  have hR_pos : 0 < R := by dsimp [R]; positivity
  set t_contr : ℝ := (1 / (16 * cB0 * R)) ^ 2
  set t_quad : ℝ := (ε / (10 * cB0 * R ^ 2)) ^ 2
  have ht_contr_pos : 0 < t_contr := by have := cB0_pos; positivity
  have ht_quad_pos : 0 < t_quad := by have := cB0_pos; positivity
  set L_mix : ℝ := (10 * cB0 * C_J * η * R / ε) ^ 2 + 1
  set M_min : ℝ := max (max (max 2 (2 / δ_heat + 1)) (max (2 / t_contr + 1) (5 * η / ε + 1)))
    (max (max (5 * (2 * K_freq ^ 2 + 2) * (K_freq * η ^ 2 / 4) / ε + 1) (2 / t_quad + 1))
      (Real.exp L_mix))
  have hfn_pos : 0 < freqNorm n := freqNorm_pos_of_ne_zero htrip.2.2.2.2.1
  have h2pin_pos : 0 < 2 * Real.pi * freqNorm n := by positivity
  obtain ⟨N_raw, hN_raw⟩ := exists_nat_gt (M_min / (2 * Real.pi * freqNorm n))
  refine ⟨max N_raw 1, fun N hN a b c habc v hv => ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N_raw 1)) hN
  set M : ℝ := 2 * Real.pi * (N : ℝ) * freqNorm n
  have hM_gt_min : M_min < M := by
    have h1 : M_min < (N_raw : ℝ) * (2 * Real.pi * freqNorm n) :=
      (div_lt_iff₀ h2pin_pos).mp hN_raw
    have h2 : (N_raw : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_left N_raw 1) hN
    have hM_eq : M = (N : ℝ) * (2 * Real.pi * freqNorm n) := by dsimp [M]; ring
    rw [hM_eq]; nlinarith
  have hM_ge1 : (2 : ℝ) < M :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hM_gt_min
  have hM_ge2 : 2 / δ_heat + 1 < M :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hM_gt_min
  have hM_ge3 : 2 / t_contr + 1 < M :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hM_gt_min
  have hM_ge4 : 5 * η / ε + 1 < M :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hM_gt_min
  have hM_ge5 : 5 * (2 * K_freq ^ 2 + 2) * (K_freq * η ^ 2 / 4) / ε + 1 < M :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hM_gt_min
  have hM_ge6 : 2 / t_quad + 1 < M :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hM_gt_min
  have hM_ge7 : Real.exp L_mix < M :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hM_gt_min
  have hM_gt_one : 1 < M := by linarith
  have hM_pos : 0 < M := by linarith
  set tN : ℝ := pulseTime n N
  have htN_eq : tN = 2 * (M ^ 2)⁻¹ * Real.log M := rfl
  have htN_le_two_div_M : tN ≤ 2 / M := by
    rw [htN_eq]
    have hlog_le : Real.log M ≤ M := by linarith [Real.log_le_sub_one_of_pos hM_pos]
    calc 2 * (M ^ 2)⁻¹ * Real.log M
        ≤ 2 * (M ^ 2)⁻¹ * M := mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = 2 / M := by field_simp [hM_pos.ne']
  have hsmall_contr : 16 * cB0 * Real.sqrt tN * R ≤ 1 := by
    have htN_le : tN ≤ t_contr := by
      have h1 : 2 / M < t_contr := by
        rw [div_lt_iff₀ hM_pos]
        have h2 := (div_lt_iff₀ ht_contr_pos).mp (by linarith : 2 / t_contr < M)
        linarith
      linarith
    have hsq : Real.sqrt tN ≤ 1 / (16 * cB0 * R) := by
      have h1 := Real.sqrt_le_sqrt htN_le
      dsimp [t_contr] at h1
      rwa [Real.sqrt_sq (by have := cB0_pos; positivity)] at h1
    have hcoef : 0 < 16 * cB0 * R := by have := cB0_pos; positivity
    calc 16 * cB0 * Real.sqrt tN * R
        = (16 * cB0 * R) * Real.sqrt tN := by ring
      _ ≤ (16 * cB0 * R) * (1 / (16 * cB0 * R)) := mul_le_mul_of_nonneg_left hsq hcoef.le
      _ = 1 := mul_one_div_cancel hcoef.ne'
  have hheat_err : ∀ ht : 0 ≤ tN, ‖heatField tN ht v - v‖ < ε / 5 := by
    intro ht
    have htN_lt : tN < δ_heat := by
      have h1 : 2 / M < δ_heat := by
        rw [div_lt_iff₀ hM_pos]
        have h2 := (div_lt_iff₀ hδ_heat_pos).mp (by linarith : 2 / δ_heat < M)
        linarith
      linarith
    exact hheat_unif tN ht htN_lt v hv
  have hM_err1 : η / M < ε / 5 := by
    rw [div_lt_iff₀ hM_pos]
    have h1 := (div_lt_iff₀ hε).mp (by linarith : 5 * η / ε < M)
    linarith
  have hM_err3 : (K_freq ^ 2 * tN + 2 * Real.exp (-2 * M ^ 2 * tN)) * (K_freq * η ^ 2 / 4) < ε / 5 := by
    have hM2tN : M ^ 2 * tN = 2 * Real.log M := by rw [htN_eq]; field_simp [hM_pos.ne']
    have hexp_2M2tN : Real.exp (-2 * M ^ 2 * tN) = (M ^ 4)⁻¹ := by
      have h1 : -2 * M ^ 2 * tN = -(((4 : ℕ) : ℝ) * Real.log M) := by push_cast; linarith [hM2tN]
      rw [h1, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hM_pos]
    have hM4_le : Real.exp (-2 * M ^ 2 * tN) ≤ 1 / M := by
      rw [hexp_2M2tN, one_div]
      apply inv_anti₀ hM_pos
      have hM2 : M ≤ M ^ 2 := by nlinarith only [hM_gt_one]
      have hM3 : M ^ 2 ≤ M ^ 4 := by nlinarith only [hM_gt_one, hM2]
      linarith only [hM2, hM3]
    have h2 : K_freq ^ 2 * tN + 2 * Real.exp (-2 * M ^ 2 * tN) ≤ (2 * K_freq ^ 2 + 2) / M := by
      have hsub1 : K_freq ^ 2 * tN ≤ K_freq ^ 2 * (2 / M) :=
        mul_le_mul_of_nonneg_left htN_le_two_div_M (sq_nonneg K_freq)
      calc K_freq ^ 2 * tN + 2 * Real.exp (-2 * M ^ 2 * tN)
          ≤ K_freq ^ 2 * (2 / M) + 2 * (1 / M) := add_le_add hsub1 (by linarith)
        _ = (2 * K_freq ^ 2 + 2) / M := by ring
    have h3 : ((2 * K_freq ^ 2 + 2) / M) * (K_freq * η ^ 2 / 4) < ε / 5 := by
      have hrew : ((2 * K_freq ^ 2 + 2) / M) * (K_freq * η ^ 2 / 4) =
          ((2 * K_freq ^ 2 + 2) * (K_freq * η ^ 2 / 4)) / M := by ring
      rw [hrew, div_lt_iff₀ hM_pos]
      have h4 := (div_lt_iff₀ hε).mp (by linarith : 5 * (2 * K_freq ^ 2 + 2) * (K_freq * η ^ 2 / 4) / ε < M)
      linarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h2 (by positivity)) h3
  have hM_err4 : 10 * cB0 * C_J * η * R / ε < Real.sqrt (2 * Real.log M) := by
    have hlog_big : L_mix < Real.log M := by
      have := Real.log_lt_log (Real.exp_pos L_mix) hM_ge7
      rwa [Real.log_exp] at this
    have hpos_lhs : 0 ≤ 10 * cB0 * C_J * η * R / ε := by have := cB0_pos; positivity
    rw [Real.lt_sqrt hpos_lhs]
    dsimp [L_mix] at hlog_big
    have hsq_nn : 0 ≤ (10 * cB0 * C_J * η * R / ε) ^ 2 := sq_nonneg _
    linarith only [hlog_big, hsq_nn]
  have hM_err5 : Real.sqrt tN < ε / (10 * cB0 * R ^ 2) := by
    have htN_lt : tN < t_quad := by
      have h1 : 2 / M < t_quad := by
        rw [div_lt_iff₀ hM_pos]
        have h2 := (div_lt_iff₀ ht_quad_pos).mp (by linarith : 2 / t_quad < M)
        linarith
      linarith
    rw [Real.sqrt_lt' (by have := cB0_pos; positivity)]
    exact htN_lt
  exact lem_2_1_pulse_step hCJ_pos hη_pos hR_pos hε hJ hη_eq htrip hN_pos habc (hK_bd v hv)
    le_rfl hM_gt_one hsmall_contr hheat_err hM_err1 hM_err3 hM_err4 hM_err5

end CriticalBesovNS
