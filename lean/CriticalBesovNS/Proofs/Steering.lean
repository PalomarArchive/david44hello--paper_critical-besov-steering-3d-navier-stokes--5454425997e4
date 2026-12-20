-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalBesovNS.Proofs.SmoothFlow
public import CriticalBesovNS.Proofs.SequenceNorms
public import CriticalBesovNS.Proofs.PulseAlgebra
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

namespace CriticalBesovNS

open scoped BigOperators
open Filter Topology

/-! ## Sections 3.2--3.3 & Theorem 1.1(a): Reverse-Order Pulse Composition, Uniform `H¹` Steering,
Galilean Reduction, and Global Smooth Density -/

/-- Exact statement type of Lemma 2.1 (`lem_2_1_pulse`), used to parametrize `Steering.lean`
cleanly so it can be instantiated directly with `PulseLemma.lean`. -/
abbrev PulseLemmaProp : Prop :=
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
              (v.hat ℓ + pulseOutputHat k e a b c ℓ)‖) < ε

/-! ### 1. Smooth Field Helpers, Compact Totally-Bounded Sets, `H¹` / `Ḣ^{1/2}` & Galilean Bounds -/

private noncomputable def steerZero : SmoothField where
  hat := fun _ => 0
  real_symm := fun _ => by simp [conjVec_zero]
  mean_zero := rfl
  div_free := fun _ => kDot_zero_right _
  summable_norm := by simp [summable_zero]
  rapid_decay := fun _ => by simp [summable_zero]

private noncomputable def steerAdd (u v : SmoothField) : SmoothField where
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

private noncomputable def steerSub (u v : SmoothField) : SmoothField where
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

private noncomputable def steerFinSum {ι : Type*} (S : Finset ι) (f : ι → SmoothField) :
    SmoothField where
  hat := fun k => ∑ i ∈ S, (f i).hat k
  real_symm := fun k => by
    have hconj : ∀ (T : Finset ι) (g : ι → Vec3C),
        conjVec (∑ i ∈ T, g i) = ∑ i ∈ T, conjVec (g i) := by
      intro T g; ext j; simp [conjVec, WithLp.ofLp_sum]
    rw [hconj]
    exact Finset.sum_congr rfl (fun i _ => (f i).real_symm k)
  mean_zero := by simp [fun i => (f i).mean_zero]
  div_free := fun k => by
    have hlin : ∀ (T : Finset ι) (g : ι → Vec3C),
        kDot k (∑ i ∈ T, g i) = ∑ i ∈ T, kDot k (g i) := by
      intro T g; unfold kDot
      have hsum : ∀ j : Fin 3, (k j : ℂ) * (∑ i ∈ T, g i) j = ∑ i ∈ T, (k j : ℂ) * g i j :=
        fun j => by rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
      simp_rw [hsum]; exact Finset.sum_comm
    rw [hlin]; exact Finset.sum_eq_zero (fun i _ => (f i).div_free k)
  summable_norm :=
    (summable_sum (fun i (_ : i ∈ S) => (f i).summable_norm)).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun k => norm_sum_le _ _)
  rapid_decay := fun m =>
    (summable_sum (fun i (_ : i ∈ S) => (f i).rapid_decay m)).of_nonneg_of_le
      (fun k => mul_nonneg (one_add_freqNorm_pow_pos m k).le (norm_nonneg _))
      (fun k => by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (one_add_freqNorm_pow_pos m k).le)

private lemma steerFinSum_toWienerField {ι : Type*} (S : Finset ι) (f : ι → SmoothField) :
    (steerFinSum S f).toWienerField = ∑ i ∈ S, (f i).toWienerField := by
  classical
  induction S using Finset.induction_on with
  | empty => apply WienerField.ext; intro k; rfl
  | insert a s ha ih =>
    apply WienerField.ext; intro k
    rw [Finset.sum_insert ha]
    change ∑ i ∈ insert a s, (f i).hat k = (f a).hat k + (∑ i ∈ s, (f i).toWienerField).hat k
    rw [Finset.sum_insert ha, ← ih]; rfl

private lemma isSmoothContinuous_const {Λ : Type*} [TopologicalSpace Λ] (b : SmoothField) :
    IsSmoothContinuous (fun _ : Λ => b) := by
  intro m lam₀ ε hε
  refine ⟨Set.univ, Filter.univ_mem, fun _ _ => ?_⟩
  unfold smoothDist; simpa using hε

private lemma isSmoothContinuous_steerAdd {Λ : Type*} [TopologicalSpace Λ]
    {u v : Λ → SmoothField} (hu : IsSmoothContinuous u) (hv : IsSmoothContinuous v) :
    IsSmoothContinuous (fun lam => steerAdd (u lam) (v lam)) := by
  intro m lam₀ ε hε
  obtain ⟨U₁, hU₁, hb₁⟩ := hu m lam₀ (ε / 2) (by linarith)
  obtain ⟨U₂, hU₂, hb₂⟩ := hv m lam₀ (ε / 2) (by linarith)
  refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, fun lam hlam => ?_⟩
  have h1 := hb₁ lam hlam.1
  have h2 := hb₂ lam hlam.2
  have hsm_u : Summable (fun k : Freq => (1 + freqNorm k) ^ m * ‖(u lam).hat k - (u lam₀).hat k‖) :=
    ((u lam).rapid_decay m |>.add ((u lam₀).rapid_decay m)).of_nonneg_of_le
      (fun k => mul_nonneg (one_add_freqNorm_pow_pos m k).le (norm_nonneg _))
      (fun k => by have := norm_sub_le ((u lam).hat k) ((u lam₀).hat k); nlinarith [(one_add_freqNorm_pow_pos m k).le])
  have hsm_v : Summable (fun k : Freq => (1 + freqNorm k) ^ m * ‖(v lam).hat k - (v lam₀).hat k‖) :=
    ((v lam).rapid_decay m |>.add ((v lam₀).rapid_decay m)).of_nonneg_of_le
      (fun k => mul_nonneg (one_add_freqNorm_pow_pos m k).le (norm_nonneg _))
      (fun k => by have := norm_sub_le ((v lam).hat k) ((v lam₀).hat k); nlinarith [(one_add_freqNorm_pow_pos m k).le])
  have hle : smoothDist m (steerAdd (u lam) (v lam)) (steerAdd (u lam₀) (v lam₀)) ≤
      smoothDist m (u lam) (u lam₀) + smoothDist m (v lam) (v lam₀) := by
    unfold smoothDist
    rw [← Summable.tsum_add hsm_u hsm_v]
    have hpt : ∀ k : Freq,
        (1 + freqNorm k) ^ m * ‖(steerAdd (u lam) (v lam)).hat k - (steerAdd (u lam₀) (v lam₀)).hat k‖ ≤
        (1 + freqNorm k) ^ m * ‖(u lam).hat k - (u lam₀).hat k‖ +
          (1 + freqNorm k) ^ m * ‖(v lam).hat k - (v lam₀).hat k‖ := by
      intro k
      have hsub : (steerAdd (u lam) (v lam)).hat k - (steerAdd (u lam₀) (v lam₀)).hat k =
          ((u lam).hat k - (u lam₀).hat k) + ((v lam).hat k - (v lam₀).hat k) := by
        change ((u lam).hat k + (v lam).hat k) - ((u lam₀).hat k + (v lam₀).hat k) = _; abel
      rw [hsub]
      have htri := norm_add_le ((u lam).hat k - (u lam₀).hat k) ((v lam).hat k - (v lam₀).hat k)
      nlinarith [(one_add_freqNorm_pow_pos m k).le]
    refine Summable.tsum_le_tsum hpt ?_ (hsm_u.add hsm_v)
    exact (hsm_u.add hsm_v).of_nonneg_of_le
      (fun k => mul_nonneg (one_add_freqNorm_pow_pos m k).le (norm_nonneg _)) hpt
  linarith

private lemma isSmoothContinuous_steerFinSum {Λ : Type*} [TopologicalSpace Λ]
    {ι : Type*} (S : Finset ι) (f : ι → Λ → SmoothField)
    (hf : ∀ i ∈ S, IsSmoothContinuous (f i)) :
    IsSmoothContinuous (fun lam => steerFinSum S (fun i => f i lam)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have heq : (fun lam => steerFinSum ∅ (fun i => f i lam)) = fun _ => steerZero := by
      funext lam; apply SmoothField.ext; intro k; rfl
    rw [heq]; exact isSmoothContinuous_const steerZero
  | insert a s ha ih =>
    have heq : (fun lam => steerFinSum (insert a s) (fun i => f i lam)) =
        fun lam => steerAdd (f a lam) (steerFinSum s (fun i => f i lam)) := by
      funext lam; apply SmoothField.ext; intro k
      change ∑ i ∈ insert a s, (f i lam).hat k = (f a lam).hat k + ∑ i ∈ s, (f i lam).hat k
      exact Finset.sum_insert ha
    rw [heq]
    exact isSmoothContinuous_steerAdd (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma continuous_polyScale_of_isSmoothContinuous {Λ : Type*} [TopologicalSpace Λ]
    {V : Λ → SmoothField} (hV : IsSmoothContinuous V) (m : ℕ) :
    Continuous (fun lam : Λ => polyScale m (V lam)) := by
  rw [continuous_iff_continuousAt]
  intro lam₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨U, hU_nhds, hU_bd⟩ := hV m lam₀ ε hε
  refine Filter.mem_of_superset hU_nhds (fun lam hlam => ?_)
  change dist (polyScale m (V lam)) (polyScale m (V lam₀)) < ε
  rw [WienerField.dist_eq, wienerDist_eq_norm_sub]
  have heq : wienerNorm (polyScale m (V lam) - polyScale m (V lam₀)) = smoothDist m (V lam) (V lam₀) := by
    unfold wienerNorm smoothDist
    congr 1; funext k
    change ‖(((1 + freqNorm k) ^ m : ℝ) : ℂ) • (V lam).hat k -
        (((1 + freqNorm k) ^ m : ℝ) : ℂ) • (V lam₀).hat k‖ = _
    rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (one_add_freqNorm_pow_pos m k)]
  rw [heq]
  exact hU_bd lam hlam

private lemma continuous_toWienerField_of_isSmoothContinuous {Λ : Type*} [TopologicalSpace Λ]
    {V : Λ → SmoothField} (hV : IsSmoothContinuous V) :
    Continuous (fun lam : Λ => (V lam).toWienerField) := by
  have heq : (fun lam : Λ => (V lam).toWienerField) = fun lam => polyScale 0 (V lam) := by
    funext lam; apply WienerField.ext; intro k; simp [polyScale]
  rw [heq]; exact continuous_polyScale_of_isSmoothContinuous hV 0

private lemma totallyBounded_range_of_compact {Λ : Type*} [TopologicalSpace Λ] [CompactSpace Λ]
    {f : Λ → WienerField} (hf : Continuous f) :
    ∀ ε : ℝ, 0 < ε → ∃ S : Finset WienerField,
      (∀ w ∈ S, w ∈ Set.range f) ∧ ∀ v ∈ Set.range f, ∃ w ∈ S, wienerDist v w < ε := by
  classical
  intro ε hε
  have htb : TotallyBounded (Set.range f) := (isCompact_range hf).totallyBounded
  obtain ⟨T, hT_fin, hT_cov⟩ := Metric.totallyBounded_iff.mp htb (ε / 2) (by linarith)
  let T_ne := hT_fin.toFinset.filter (fun x => (Metric.ball x (ε / 2) ∩ Set.range f).Nonempty)
  have hpick : ∀ x ∈ T_ne, ∃ w ∈ Set.range f, dist w x < ε / 2 := by
    intro x hx
    obtain ⟨w, hw1, hw2⟩ := (Finset.mem_filter.mp hx).2
    exact ⟨w, hw2, Metric.mem_ball.mp hw1⟩
  choose g hg_mem hg_dist using hpick
  let S : Finset WienerField := T_ne.attach.image (fun x => g x.1 x.2)
  refine ⟨S, ?_, ?_⟩
  · intro w hw
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw
    exact hg_mem x.1 x.2
  · intro v hv
    have hv' := hT_cov hv
    simp only [Set.mem_iUnion] at hv'
    obtain ⟨x, hxT, hvx⟩ := hv'
    have hx_ne : x ∈ T_ne := Finset.mem_filter.mpr
      ⟨hT_fin.mem_toFinset.mpr hxT, ⟨v, hvx, hv⟩⟩
    refine ⟨g x hx_ne, Finset.mem_image.mpr ⟨⟨x, hx_ne⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
    rw [← WienerField.dist_eq]
    calc dist v (g x hx_ne) ≤ dist v x + dist x (g x hx_ne) := dist_triangle _ _ _
      _ = dist v x + dist (g x hx_ne) x := by rw [dist_comm x]
      _ < ε / 2 + ε / 2 := add_lt_add (Metric.mem_ball.mp hvx) (hg_dist x hx_ne)
      _ = ε := by ring

private lemma weighted_l2_triangle {w : Freq → ℝ} (hw : ∀ k, 0 ≤ w k)
    (a b c : Freq → Vec3C)
    (hab : Summable (fun k : Freq => w k * ‖a k - b k‖ ^ 2))
    (hbc : Summable (fun k : Freq => w k * ‖b k - c k‖ ^ 2)) :
    Real.sqrt (∑' k : Freq, w k * ‖a k - c k‖ ^ 2) ≤
      Real.sqrt (∑' k : Freq, w k * ‖a k - b k‖ ^ 2) +
      Real.sqrt (∑' k : Freq, w k * ‖b k - c k‖ ^ 2) := by
  have hsum_le : ∀ S : Finset Freq,
      ∑ k ∈ S, w k * ‖a k - c k‖ ^ 2 ≤
        (Real.sqrt (∑' k : Freq, w k * ‖a k - b k‖ ^ 2) +
          Real.sqrt (∑' k : Freq, w k * ‖b k - c k‖ ^ 2)) ^ 2 := by
    intro S
    let u : Freq → ℝ := fun k => Real.sqrt (w k) * ‖a k - b k‖
    let v : Freq → ℝ := fun k => Real.sqrt (w k) * ‖b k - c k‖
    have hu_sq : ∀ k, (u k) ^ 2 = w k * ‖a k - b k‖ ^ 2 := fun k => by
      dsimp [u]; rw [mul_pow, Real.sq_sqrt (hw k)]
    have hv_sq : ∀ k, (v k) ^ 2 = w k * ‖b k - c k‖ ^ 2 := fun k => by
      dsimp [v]; rw [mul_pow, Real.sq_sqrt (hw k)]
    have hpt : ∀ k, w k * ‖a k - c k‖ ^ 2 ≤ (u k + v k) ^ 2 := by
      intro k
      have htri : ‖a k - c k‖ ≤ ‖a k - b k‖ + ‖b k - c k‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (a k - b k) (b k - c k)
      have hmul : Real.sqrt (w k) * ‖a k - c k‖ ≤ u k + v k := by
        dsimp [u, v]; rw [← mul_add]
        exact mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _)
      have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hmul 2
      rwa [mul_pow, Real.sq_sqrt (hw k)] at hsq
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S u v
    have hcs_sqrt : ∑ k ∈ S, u k * v k ≤
        Real.sqrt (∑ k ∈ S, (u k) ^ 2) * Real.sqrt (∑ k ∈ S, (v k) ^ 2) := by
      have h1 : ∑ k ∈ S, u k * v k ≤ Real.sqrt ((∑ k ∈ S, u k * v k) ^ 2) := by
        rw [Real.sqrt_sq_eq_abs]; exact le_abs_self _
      calc ∑ k ∈ S, u k * v k ≤ Real.sqrt ((∑ k ∈ S, u k * v k) ^ 2) := h1
        _ ≤ Real.sqrt ((∑ k ∈ S, (u k) ^ 2) * (∑ k ∈ S, (v k) ^ 2)) := Real.sqrt_le_sqrt hcs
        _ = Real.sqrt (∑ k ∈ S, (u k) ^ 2) * Real.sqrt (∑ k ∈ S, (v k) ^ 2) :=
            Real.sqrt_mul (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) _
    have hSu : ∑ k ∈ S, (u k) ^ 2 ≤ ∑' k : Freq, w k * ‖a k - b k‖ ^ 2 := by
      simp_rw [hu_sq]
      exact hab.sum_le_tsum S (fun _ _ => mul_nonneg (hw _) (sq_nonneg _))
    have hSv : ∑ k ∈ S, (v k) ^ 2 ≤ ∑' k : Freq, w k * ‖b k - c k‖ ^ 2 := by
      simp_rw [hv_sq]
      exact hbc.sum_le_tsum S (fun _ _ => mul_nonneg (hw _) (sq_nonneg _))
    have hprod : Real.sqrt (∑ k ∈ S, (u k) ^ 2) * Real.sqrt (∑ k ∈ S, (v k) ^ 2) ≤
        Real.sqrt (∑' k : Freq, w k * ‖a k - b k‖ ^ 2) *
          Real.sqrt (∑' k : Freq, w k * ‖b k - c k‖ ^ 2) :=
      mul_le_mul (Real.sqrt_le_sqrt hSu) (Real.sqrt_le_sqrt hSv)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hexp : ∑ k ∈ S, (u k + v k) ^ 2 =
        (∑ k ∈ S, (u k) ^ 2) + 2 * (∑ k ∈ S, u k * v k) + (∑ k ∈ S, (v k) ^ 2) := by
      have : ∀ k, (u k + v k) ^ 2 = (u k) ^ 2 + 2 * (u k * v k) + (v k) ^ 2 := fun k => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsqA : (Real.sqrt (∑' k : Freq, w k * ‖a k - b k‖ ^ 2)) ^ 2 =
        ∑' k : Freq, w k * ‖a k - b k‖ ^ 2 :=
      Real.sq_sqrt (tsum_nonneg (fun _ => mul_nonneg (hw _) (sq_nonneg _)))
    have hsqB : (Real.sqrt (∑' k : Freq, w k * ‖b k - c k‖ ^ 2)) ^ 2 =
        ∑' k : Freq, w k * ‖b k - c k‖ ^ 2 :=
      Real.sq_sqrt (tsum_nonneg (fun _ => mul_nonneg (hw _) (sq_nonneg _)))
    calc ∑ k ∈ S, w k * ‖a k - c k‖ ^ 2 ≤ ∑ k ∈ S, (u k + v k) ^ 2 :=
          Finset.sum_le_sum (fun k _ => hpt k)
      _ = (∑ k ∈ S, (u k) ^ 2) + 2 * (∑ k ∈ S, u k * v k) + (∑ k ∈ S, (v k) ^ 2) := hexp
      _ ≤ (∑' k : Freq, w k * ‖a k - b k‖ ^ 2) +
            2 * (Real.sqrt (∑' k : Freq, w k * ‖a k - b k‖ ^ 2) *
              Real.sqrt (∑' k : Freq, w k * ‖b k - c k‖ ^ 2)) +
            (∑' k : Freq, w k * ‖b k - c k‖ ^ 2) := by linarith
      _ = (Real.sqrt (∑' k : Freq, w k * ‖a k - b k‖ ^ 2) +
            Real.sqrt (∑' k : Freq, w k * ‖b k - c k‖ ^ 2)) ^ 2 := by
          rw [add_sq, hsqA, hsqB]; ring
  have hsumm : Summable (fun k : Freq => w k * ‖a k - c k‖ ^ 2) :=
    summable_of_sum_le (fun k => mul_nonneg (hw k) (sq_nonneg _)) hsum_le
  rw [Real.sqrt_le_iff]
  exact ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsumm.tsum_le_of_sum_le hsum_le⟩

private lemma h1Dist_triangle (u v w : SmoothField) :
    h1Dist u.toRawSolenoidalField w.toRawSolenoidalField ≤
      h1Dist u.toRawSolenoidalField v.toRawSolenoidalField +
      h1Dist v.toRawSolenoidalField w.toRawSolenoidalField :=
  weighted_l2_triangle (fun k => by positivity) u.hat v.hat w.hat
    (h1_summable_of_smooth (steerSub u v)) (h1_summable_of_smooth (steerSub v w))

private lemma h1HalfNorm_le_h1Norm (v : SmoothField) :
    h1HalfNorm v.toRawSolenoidalField ≤ h1Norm v.toRawSolenoidalField := by
  unfold h1HalfNorm h1Norm
  apply Real.sqrt_le_sqrt
  have hpt : ∀ k : Freq,
      (2 * Real.pi * freqNorm k) * ‖v.hat k‖ ^ 2 ≤
        (1 + (2 * Real.pi * freqNorm k) ^ 2) * ‖v.hat k‖ ^ 2 := fun k => by
    have hx : 2 * Real.pi * freqNorm k ≤ 1 + (2 * Real.pi * freqNorm k) ^ 2 := by
      nlinarith [sq_nonneg (2 * Real.pi * freqNorm k - 1 / 2)]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  refine Summable.tsum_le_tsum hpt ?_ (h1_summable_of_smooth v)
  exact (h1_summable_of_smooth v).of_nonneg_of_le
    (fun k => mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (freqNorm_nonneg k)) (sq_nonneg _))
    hpt

private lemma norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) θ,
      HasDerivAt (fun r : ℝ => Complex.exp ((r : ℂ) * Complex.I))
        (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := by
    intro t _
    have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) * Complex.I) Complex.I t := by
      simpa [one_mul] using ((hasDerivAt_id t).ofReal_comp).mul_const Complex.I
    simpa [mul_comm] using h1.cexp
  have hcont : Continuous (fun r : ℝ => Complex.I * Complex.exp ((r : ℂ) * Complex.I)) :=
    continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
  have hint : ∫ t in (0 : ℝ)..θ, Complex.I * Complex.exp ((t : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) - 1 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 θ)
    simpa using h
  rw [← hint]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ))
    (a := (0 : ℝ)) (b := θ) (f := fun t : ℝ => Complex.I * Complex.exp ((t : ℂ) * Complex.I))
    (fun t _ => by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I])
  simpa using hbd

private lemma galilean_h1_diff_le (m : Fin 3 → ℝ) {s : ℝ} (hs : 0 ≤ s) (v : SmoothField) :
    Real.sqrt (∑' k : Freq, (1 + (2 * Real.pi * freqNorm k) ^ 2) *
      ‖galileanShiftHat m s v.toRawSolenoidalField k - v.hat k‖ ^ 2) ≤
      (1 + 2 * Real.pi) * (2 * Real.pi * ‖WithLp.toLp 2 m‖ * s) * ‖polyScale 2 v‖ := by
  let M_m : ℝ := ‖WithLp.toLp 2 m‖
  have hMm_nn : 0 ≤ M_m := norm_nonneg _
  have hkdot : ∀ k : Freq, |kDotR k m| ≤ freqNorm k * M_m := by
    intro k
    have hinner : kDotR k m = @inner ℝ Vec3R _ (freqToVec3R k) (WithLp.toLp 2 m) := by
      unfold kDotR freqToVec3R
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl; intro i _; simp [mul_comm]
    rw [hinner, ← norm_freqToVec3R k]
    exact abs_real_inner_le_norm (freqToVec3R k) (WithLp.toLp 2 m)
  have hpt : ∀ k : Freq,
      (1 + (2 * Real.pi * freqNorm k) ^ 2) *
        ‖galileanShiftHat m s v.toRawSolenoidalField k - v.hat k‖ ^ 2 ≤
        ((1 + 2 * Real.pi) * (2 * Real.pi * M_m * s) * ‖(polyScale 2 v).hat k‖) ^ 2 := by
    intro k
    have hdiff : galileanShiftHat m s v.toRawSolenoidalField k - v.hat k =
        (Complex.exp (((-2 * Real.pi * kDotR k m * s : ℝ) : ℂ) * Complex.I) - 1) • v.hat k := by
      unfold galileanShiftHat
      rw [sub_smul, one_smul]
      congr 2; push_cast; ring_nf
    rw [hdiff, norm_smul]
    have hexp : ‖Complex.exp (((-2 * Real.pi * kDotR k m * s : ℝ) : ℂ) * Complex.I) - 1‖ ≤
        2 * Real.pi * M_m * s * freqNorm k := by
      calc ‖Complex.exp (((-2 * Real.pi * kDotR k m * s : ℝ) : ℂ) * Complex.I) - 1‖
          ≤ |-2 * Real.pi * kDotR k m * s| := norm_exp_ofReal_mul_I_sub_one_le _
        _ = 2 * Real.pi * |kDotR k m| * s := by
            rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos Real.pi_pos, abs_of_nonneg hs]
        _ ≤ 2 * Real.pi * (freqNorm k * M_m) * s :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hkdot k) (by positivity)) hs
        _ = 2 * Real.pi * M_m * s * freqNorm k := by ring
    have hpoly2 : ‖(polyScale 2 v).hat k‖ = (1 + freqNorm k) ^ 2 * ‖v.hat k‖ := by
      change ‖(((1 + freqNorm k) ^ 2 : ℝ) : ℂ) • v.hat k‖ = _
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_add_freqNorm_pow_pos 2 k)]
    have hcoef1 : 1 + (2 * Real.pi * freqNorm k) ^ 2 ≤ ((1 + 2 * Real.pi) * (1 + freqNorm k)) ^ 2 := by
      have hfn_nn : 0 ≤ freqNorm k := freqNorm_nonneg k
      have h1 : 1 + 2 * Real.pi * freqNorm k ≤ (1 + 2 * Real.pi) * (1 + freqNorm k) := by
        nlinarith [Real.pi_pos]
      have h2 : 1 + (2 * Real.pi * freqNorm k) ^ 2 ≤ (1 + 2 * Real.pi * freqNorm k) ^ 2 := by
        nlinarith [Real.pi_pos]
      exact h2.trans (pow_le_pow_left₀ (by positivity) h1 2)
    have hfn_le : freqNorm k ≤ 1 + freqNorm k := by linarith
    have hnorm_le : ‖Complex.exp (((-2 * Real.pi * kDotR k m * s : ℝ) : ℂ) * Complex.I) - 1‖ * ‖v.hat k‖ ≤
        (2 * Real.pi * M_m * s) * (1 + freqNorm k) * ‖v.hat k‖ := by
      calc _ ≤ (2 * Real.pi * M_m * s * freqNorm k) * ‖v.hat k‖ :=
            mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
        _ ≤ (2 * Real.pi * M_m * s * (1 + freqNorm k)) * ‖v.hat k‖ := by
            have : 0 ≤ 2 * Real.pi * M_m * s := by positivity
            nlinarith [norm_nonneg (v.hat k)]
        _ = (2 * Real.pi * M_m * s) * (1 + freqNorm k) * ‖v.hat k‖ := by ring
    have hsq_n := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hnorm_le 2
    rw [hpoly2]
    calc (1 + (2 * Real.pi * freqNorm k) ^ 2) *
          (‖Complex.exp (((-2 * Real.pi * kDotR k m * s : ℝ) : ℂ) * Complex.I) - 1‖ * ‖v.hat k‖) ^ 2
        ≤ ((1 + 2 * Real.pi) * (1 + freqNorm k)) ^ 2 *
          ((2 * Real.pi * M_m * s) * (1 + freqNorm k) * ‖v.hat k‖) ^ 2 :=
          mul_le_mul hcoef1 hsq_n (sq_nonneg _) (sq_nonneg _)
      _ = ((1 + 2 * Real.pi) * (2 * Real.pi * M_m * s) * ((1 + freqNorm k) ^ 2 * ‖v.hat k‖)) ^ 2 := by
          ring
  have hsum_le : ∀ S : Finset Freq,
      ∑ k ∈ S, (1 + (2 * Real.pi * freqNorm k) ^ 2) *
        ‖galileanShiftHat m s v.toRawSolenoidalField k - v.hat k‖ ^ 2 ≤
        ((1 + 2 * Real.pi) * (2 * Real.pi * M_m * s) * ‖polyScale 2 v‖) ^ 2 := by
    intro S
    have hsq_sum : ∀ {ι : Type} (T : Finset ι) (a : ι → ℝ), (∀ i ∈ T, 0 ≤ a i) →
        ∑ i ∈ T, (a i) ^ 2 ≤ (∑ i ∈ T, a i) ^ 2 := by
      intro ι T a ha
      induction T using Finset.cons_induction with
      | empty => simp
      | cons x t hx ih =>
        rw [Finset.sum_cons, Finset.sum_cons, add_sq]
        have hx0 : 0 ≤ a x := ha x (Finset.mem_cons_self x t)
        have ht0 : 0 ≤ ∑ i ∈ t, a i := Finset.sum_nonneg (fun i hi => ha i (Finset.mem_cons_of_mem hi))
        nlinarith [ih (fun i hi => ha i (Finset.mem_cons_of_mem hi)), mul_nonneg hx0 ht0]
    calc ∑ k ∈ S, (1 + (2 * Real.pi * freqNorm k) ^ 2) *
          ‖galileanShiftHat m s v.toRawSolenoidalField k - v.hat k‖ ^ 2
        ≤ ∑ k ∈ S, ((1 + 2 * Real.pi) * (2 * Real.pi * M_m * s) * ‖(polyScale 2 v).hat k‖) ^ 2 :=
          Finset.sum_le_sum (fun k _ => hpt k)
      _ ≤ (∑ k ∈ S, (1 + 2 * Real.pi) * (2 * Real.pi * M_m * s) * ‖(polyScale 2 v).hat k‖) ^ 2 :=
          hsq_sum S _ (fun k _ => by positivity)
      _ = ((1 + 2 * Real.pi) * (2 * Real.pi * M_m * s) * ∑ k ∈ S, ‖(polyScale 2 v).hat k‖) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ ((1 + 2 * Real.pi) * (2 * Real.pi * M_m * s) * ‖polyScale 2 v‖) ^ 2 := by
          apply pow_le_pow_left₀ (by positivity)
          exact mul_le_mul_of_nonneg_left
            ((polyScale 2 v).summable_norm.sum_le_tsum S (fun _ _ => norm_nonneg _)) (by positivity)
  have hsumm : Summable (fun k : Freq => (1 + (2 * Real.pi * freqNorm k) ^ 2) *
      ‖galileanShiftHat m s v.toRawSolenoidalField k - v.hat k‖ ^ 2) :=
    summable_of_sum_le (fun k => mul_nonneg (by positivity) (sq_nonneg _)) hsum_le
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, hsumm.tsum_le_of_sum_le hsum_le⟩

private lemma galilean_h1_triangle (m : Fin 3 → ℝ) {s : ℝ} (hs : 0 ≤ s) (u v : SmoothField) :
    Real.sqrt (∑' k : Freq, (1 + (2 * Real.pi * freqNorm k) ^ 2) *
      ‖galileanShiftHat m s u.toRawSolenoidalField k - v.hat k‖ ^ 2) ≤
      h1Dist u.toRawSolenoidalField v.toRawSolenoidalField +
      (1 + 2 * Real.pi) * (2 * Real.pi * ‖WithLp.toLp 2 m‖ * s) * ‖polyScale 2 v‖ := by
  have hisom : ∀ k : Freq,
      ‖galileanShiftHat m s u.toRawSolenoidalField k -
        galileanShiftHat m s v.toRawSolenoidalField k‖ = ‖u.hat k - v.hat k‖ := by
    intro k
    unfold galileanShiftHat
    rw [← smul_sub, norm_smul]
    have hexp : ‖Complex.exp (-2 * Real.pi * Complex.I * ((kDotR k m * s : ℝ) : ℂ))‖ = 1 := by
      have : -2 * Real.pi * Complex.I * ((kDotR k m * s : ℝ) : ℂ) =
          ((-2 * Real.pi * kDotR k m * s : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, one_mul]
  have hsm1 : Summable (fun k : Freq => (1 + (2 * Real.pi * freqNorm k) ^ 2) *
      ‖galileanShiftHat m s u.toRawSolenoidalField k -
        galileanShiftHat m s v.toRawSolenoidalField k‖ ^ 2) := by
    simp_rw [hisom]; exact h1_summable_of_smooth (steerSub u v)
  have hsm2 : Summable (fun k : Freq => (1 + (2 * Real.pi * freqNorm k) ^ 2) *
      ‖galileanShiftHat m s v.toRawSolenoidalField k - v.hat k‖ ^ 2) := by
    refine (h1_summable_of_smooth v).mul_left 4 |>.of_nonneg_of_le
      (fun k => mul_nonneg (by positivity) (sq_nonneg _)) (fun k => ?_)
    have hle : ‖galileanShiftHat m s v.toRawSolenoidalField k - v.hat k‖ ≤ 2 * ‖v.hat k‖ := by
      have h1 : ‖galileanShiftHat m s v.toRawSolenoidalField k‖ = ‖v.hat k‖ := by
        unfold galileanShiftHat; rw [norm_smul]
        have : -2 * Real.pi * Complex.I * ((kDotR k m * s : ℝ) : ℂ) =
            ((-2 * Real.pi * kDotR k m * s : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I, one_mul]
      calc _ ≤ ‖galileanShiftHat m s v.toRawSolenoidalField k‖ + ‖v.hat k‖ := norm_sub_le _ _
        _ = 2 * ‖v.hat k‖ := by rw [h1]; ring
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    nlinarith [show (0 : ℝ) ≤ 1 + (2 * Real.pi * freqNorm k) ^ 2 by positivity]
  have htri := weighted_l2_triangle (fun k => by positivity)
    (galileanShiftHat m s u.toRawSolenoidalField)
    (galileanShiftHat m s v.toRawSolenoidalField)
    v.hat hsm1 hsm2
  have heq1 : Real.sqrt (∑' k : Freq, (1 + (2 * Real.pi * freqNorm k) ^ 2) *
      ‖galileanShiftHat m s u.toRawSolenoidalField k -
        galileanShiftHat m s v.toRawSolenoidalField k‖ ^ 2) =
      h1Dist u.toRawSolenoidalField v.toRawSolenoidalField := by
    unfold h1Dist; simp_rw [hisom]
  rw [heq1] at htri
  linarith [htri, galilean_h1_diff_le m hs v]

/-! ### 2. Pulse Data/Output Fields and Disjoint Dyadic Block Bounds -/

private noncomputable def pulseDataSmoothField (k n : Freq) (e : Vec3R) (N : ℕ) (a b c : ℝ)
    (htrip : IsPulseTriple k e n) (hN : 0 < N) : SmoothField where
  toWienerField := pulseDataField k n e N a b c htrip hN
  rapid_decay := fun m => by
    let m1 : Freq := (N : ℤ) • n
    let m2 : Freq := m1 + k
    refine summable_of_ne_finset_zero (s := ({m1, -m1, m2, -m2} : Finset Freq)) (fun ℓ hℓ => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hℓ
    have h0 : (pulseDataField k n e N a b c htrip hN).hat ℓ = 0 := by
      change pulseDataHat k n e N a b c ℓ = 0
      unfold pulseDataHat
      change (if ℓ = m1 then _ else 0) + (if ℓ = -m1 then _ else 0) +
        (if ℓ = m2 then _ else 0) + (if ℓ = -m2 then _ else 0) = 0
      simp only [hℓ.1, hℓ.2.1, hℓ.2.2.1, hℓ.2.2.2, ↓reduceIte, add_zero]
    rw [h0, norm_zero, mul_zero]

private lemma pulseDataHat_eq_zero_of_not_mem (k n : Freq) (e : Vec3R) (N : ℕ) (a b c : ℝ)
    {ℓ : Freq} (hℓ : ℓ ∉ ({(N : ℤ) • n, -((N : ℤ) • n), (N : ℤ) • n + k, -((N : ℤ) • n + k)} : Finset Freq)) :
    pulseDataHat k n e N a b c ℓ = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hℓ
  unfold pulseDataHat
  change (if ℓ = (N : ℤ) • n then _ else 0) + (if ℓ = -((N : ℤ) • n) then _ else 0) +
    (if ℓ = (N : ℤ) • n + k then _ else 0) + (if ℓ = -((N : ℤ) • n + k) then _ else 0) = 0
  simp only [hℓ.1, hℓ.2.1, hℓ.2.2.1, hℓ.2.2.2, ↓reduceIte, add_zero]

private noncomputable def pulseOutputField (k : Freq) (e : Vec3R) (a b c : ℝ)
    (hk : k ≠ 0) (hke : kDotVecR k e = 0) : WienerField where
  hat := pulseOutputHat k e a b c
  real_symm := fun ℓ => by
    unfold pulseOutputHat
    set K : ℝ := 2 * Real.pi * freqNorm k
    set dpos : Vec3C := ((K * a / 8 : ℝ) : ℂ) • ((-(c : ℂ) - Complex.I * (b : ℂ)) • realToVec3C e)
    set dneg : Vec3C := ((K * a / 8 : ℝ) : ℂ) • ((-(c : ℂ) + Complex.I * (b : ℂ)) • realToVec3C e)
    have hc_pos : conjVec dpos = dneg := by
      dsimp [dpos, dneg]
      ext i; simp [conjVec, realToVec3C, Complex.conj_I, sub_eq_add_neg, map_ofNat]
    have hc_neg : conjVec dneg = dpos := by
      rw [← hc_pos, conjVec_conjVec]
    have hite : ∀ (P : Prop) [Decidable P] (v : Vec3C),
        conjVec (if P then v else 0) = if P then conjVec v else 0 := by
      intro P _ v; split_ifs <;> simp [conjVec_zero]
    have h1 : (-ℓ = k) ↔ (ℓ = -k) := neg_eq_iff_eq_neg
    have h2 : (-ℓ = -k) ↔ (ℓ = k) := neg_inj
    change (if -ℓ = k then dpos else 0) + (if -ℓ = -k then dneg else 0) =
      conjVec ((if ℓ = k then dpos else 0) + (if ℓ = -k then dneg else 0))
    rw [conjVec_add, hite, hite, hc_pos, hc_neg]
    simp only [h1, h2]; abel
  mean_zero := by
    unfold pulseOutputHat
    have h1 : (0 : Freq) ≠ k := hk.symm
    have h2 : (0 : Freq) ≠ -k := (neg_ne_zero.mpr hk).symm
    simp [h1, h2]
  div_free := fun ℓ => by
    unfold pulseOutputHat
    set K : ℝ := 2 * Real.pi * freqNorm k
    set dpos : Vec3C := ((K * a / 8 : ℝ) : ℂ) • ((-(c : ℂ) - Complex.I * (b : ℂ)) • realToVec3C e)
    set dneg : Vec3C := ((K * a / 8 : ℝ) : ℂ) • ((-(c : ℂ) + Complex.I * (b : ℂ)) • realToVec3C e)
    have hkeC : kDot k (realToVec3C e) = 0 := by
      unfold kDot realToVec3C
      have h : (∑ i : Fin 3, (k i : ℂ) * (e i : ℂ)) = ((kDotVecR k e : ℝ) : ℂ) := by
        unfold kDotVecR; push_cast; rfl
      rw [h, hke, Complex.ofReal_zero]
    rw [kDot_add_right]
    have h1 : kDot ℓ (if ℓ = k then dpos else 0) = 0 := by
      split_ifs with h
      · subst h; dsimp [dpos]
        change kDot ℓ (((K * a / 8 : ℝ) : ℂ) • ((-(c : ℂ) - Complex.I * (b : ℂ)) • realToVec3C e)) = 0
        rw [kDot_smul_right, kDot_smul_right, hkeC, mul_zero, mul_zero]
      · exact kDot_zero_right ℓ
    have h2 : kDot ℓ (if ℓ = -k then dneg else 0) = 0 := by
      split_ifs with h
      · subst h; dsimp [dneg]
        change kDot (-k) (((K * a / 8 : ℝ) : ℂ) • ((-(c : ℂ) + Complex.I * (b : ℂ)) • realToVec3C e)) = 0
        rw [kDot_smul_right, kDot_smul_right, kDot_neg_left, hkeC, neg_zero, mul_zero, mul_zero]
      · exact kDot_zero_right ℓ
    rw [h1, h2, add_zero]
  summable_norm := by
    refine summable_of_ne_finset_zero (s := ({k, -k} : Finset Freq)) (fun ℓ hℓ => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hℓ
    unfold pulseOutputHat; simp [hℓ.1, hℓ.2]

private lemma pulseOutputField_continuous {Λ : Type*} [TopologicalSpace Λ]
    (k : Freq) (e : Vec3R) (hk : k ≠ 0) (hke : kDotVecR k e = 0)
    {a b c : Λ → ℝ} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun lam : Λ => pulseOutputField k e (a lam) (b lam) (c lam) hk hke) := by
  rw [continuous_iff_continuousAt]
  intro lam₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let K : ℝ := 2 * Real.pi * freqNorm k
  let C_e : ℝ := (K / 4 + 1) * (‖realToVec3C e‖ + 1)
  have hCe_pos : 0 < C_e := by
    have : 0 ≤ K := mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (freqNorm_nonneg k)
    dsimp [C_e]; positivity
  have hcont_c1 : Continuous (fun lam : Λ => ((K * a lam / 8 : ℝ) : ℂ) • ((-(c lam : ℂ) - Complex.I * (b lam : ℂ)) • realToVec3C e)) := by
    have h1 : Continuous (fun lam : Λ => ((K * a lam / 8 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_const.mul ha).div_const 8)
    have h2 : Continuous (fun lam : Λ => (-(c lam : ℂ) - Complex.I * (b lam : ℂ))) :=
      (Complex.continuous_ofReal.comp hc).neg.sub (continuous_const.mul (Complex.continuous_ofReal.comp hb))
    exact h1.smul (h2.smul continuous_const)
  have hcont_c2 : Continuous (fun lam : Λ => ((K * a lam / 8 : ℝ) : ℂ) • ((-(c lam : ℂ) + Complex.I * (b lam : ℂ)) • realToVec3C e)) := by
    have h1 : Continuous (fun lam : Λ => ((K * a lam / 8 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_const.mul ha).div_const 8)
    have h2 : Continuous (fun lam : Λ => (-(c lam : ℂ) + Complex.I * (b lam : ℂ))) :=
      (Complex.continuous_ofReal.comp hc).neg.add (continuous_const.mul (Complex.continuous_ofReal.comp hb))
    exact h1.smul (h2.smul continuous_const)
  have hU1 := Metric.tendsto_nhds.mp (hcont_c1.continuousAt (x := lam₀)) (ε / 4) (by linarith)
  have hU2 := Metric.tendsto_nhds.mp (hcont_c2.continuousAt (x := lam₀)) (ε / 4) (by linarith)
  refine Filter.mem_of_superset (Filter.inter_mem hU1 hU2) (fun lam ⟨h1, h2⟩ => ?_)
  change dist (pulseOutputField k e (a lam) (b lam) (c lam) hk hke)
    (pulseOutputField k e (a lam₀) (b lam₀) (c lam₀) hk hke) < ε
  rw [WienerField.dist_eq, wienerDist_eq_norm_sub]
  unfold wienerNorm
  rw [tsum_eq_sum (s := ({k, -k} : Finset Freq)) (fun ℓ hℓ => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hℓ
    change ‖pulseOutputHat k e (a lam) (b lam) (c lam) ℓ - pulseOutputHat k e (a lam₀) (b lam₀) (c lam₀) ℓ‖ = 0
    unfold pulseOutputHat; simp [hℓ.1, hℓ.2])]
  have hk_ne_nk : k ≠ -k := fun h => hk (by
    ext i; have hi := congrFun h i; simp only [Pi.neg_apply] at hi; change k i = 0; omega)
  rw [Finset.sum_pair hk_ne_nk]
  have hd1 : ‖(pulseOutputField k e (a lam) (b lam) (c lam) hk hke -
      pulseOutputField k e (a lam₀) (b lam₀) (c lam₀) hk hke).hat k‖ < ε / 4 := by
    change ‖pulseOutputHat k e (a lam) (b lam) (c lam) k - pulseOutputHat k e (a lam₀) (b lam₀) (c lam₀) k‖ < ε / 4
    unfold pulseOutputHat; simp only [↓reduceIte, hk_ne_nk, add_zero]
    rwa [← dist_eq_norm]
  have hd2 : ‖(pulseOutputField k e (a lam) (b lam) (c lam) hk hke -
      pulseOutputField k e (a lam₀) (b lam₀) (c lam₀) hk hke).hat (-k)‖ < ε / 4 := by
    change ‖pulseOutputHat k e (a lam) (b lam) (c lam) (-k) - pulseOutputHat k e (a lam₀) (b lam₀) (c lam₀) (-k)‖ < ε / 4
    unfold pulseOutputHat; simp only [hk_ne_nk.symm, ↓reduceIte, zero_add]
    rwa [← dist_eq_norm]
  linarith

private lemma pulseDataSmoothField_isSmoothContinuous {Λ : Type*} [TopologicalSpace Λ]
    (k n : Freq) (e : Vec3R) (N : ℕ) (htrip : IsPulseTriple k e n) (hN : 0 < N)
    {a b c : Λ → ℝ} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    IsSmoothContinuous (fun lam : Λ => pulseDataSmoothField k n e N (a lam) (b lam) (c lam) htrip hN) := by
  intro m lam₀ ε hε
  let M : ℝ := 2 * Real.pi * (N : ℝ) * freqNorm n
  let m1 : Freq := (N : ℤ) • n
  let m2 : Freq := m1 + k
  let S : Finset Freq := {m1, -m1, m2, -m2}
  let W : ℝ := S.sup' ⟨m1, by simp [S]⟩ (fun ℓ => (1 + freqNorm ℓ) ^ m) + 1
  have hW_pos : 0 < W := by
    have h1 : 0 < (1 + freqNorm m1) ^ m := one_add_freqNorm_pow_pos m m1
    have h2 : (1 + freqNorm m1) ^ m ≤ S.sup' ⟨m1, by simp [S]⟩ (fun ℓ => (1 + freqNorm ℓ) ^ m) :=
      Finset.le_sup' (f := fun ℓ => (1 + freqNorm ℓ) ^ m) (by simp [S])
    dsimp [W]; linarith
  have hhat_cont : ∀ ℓ : Freq, Continuous (fun lam : Λ => pulseDataHat k n e N (a lam) (b lam) (c lam) ℓ) := by
    intro ℓ
    unfold pulseDataHat
    have h1 : Continuous (fun lam : Λ => ((M * a lam / (2 * freqNorm k) : ℝ) : ℂ) • freqToVec3C k) :=
      (Complex.continuous_ofReal.comp ((continuous_const.mul ha).div_const _)).smul continuous_const
    have h2 : Continuous (fun lam : Λ => ((M / 2 : ℝ) : ℂ) • (((b lam : ℂ) - Complex.I * (c lam : ℂ)) • realToVec3C e)) :=
      (continuous_const : Continuous fun _ : Λ => ((M / 2 : ℝ) : ℂ)).smul
        (((Complex.continuous_ofReal.comp hb).sub
          (continuous_const.mul (Complex.continuous_ofReal.comp hc))).smul continuous_const)
    have h3 : Continuous (fun lam : Λ => ((M / 2 : ℝ) : ℂ) • (((b lam : ℂ) + Complex.I * (c lam : ℂ)) • realToVec3C e)) :=
      (continuous_const : Continuous fun _ : Λ => ((M / 2 : ℝ) : ℂ)).smul
        (((Complex.continuous_ofReal.comp hb).add
          (continuous_const.mul (Complex.continuous_ofReal.comp hc))).smul continuous_const)
    have hite : ∀ (P : Prop) [Decidable P] {f : Λ → Vec3C}, Continuous f →
        Continuous (fun lam => if P then f lam else 0) := by
      intro P _ f hf; split_ifs <;> [exact hf; exact continuous_const]
    exact (((hite _ h1).add (hite _ h1)).add (hite _ h2)).add (hite _ h3)
  let δ_ℓ : ℝ := ε / (5 * W)
  have hδ_pos : 0 < δ_ℓ := by positivity
  have hmem : ∀ ℓ ∈ S, {lam : Λ | ‖pulseDataHat k n e N (a lam) (b lam) (c lam) ℓ -
      pulseDataHat k n e N (a lam₀) (b lam₀) (c lam₀) ℓ‖ < δ_ℓ} ∈ nhds lam₀ := fun ℓ _ => by
    have h0 := Metric.tendsto_nhds.mp ((hhat_cont ℓ).continuousAt (x := lam₀)) δ_ℓ hδ_pos
    exact h0.mono (fun lam h => by rwa [dist_eq_norm] at h)
  let U : Set Λ := ⋂ ℓ ∈ S, {lam : Λ | ‖pulseDataHat k n e N (a lam) (b lam) (c lam) ℓ -
      pulseDataHat k n e N (a lam₀) (b lam₀) (c lam₀) ℓ‖ < δ_ℓ}
  refine ⟨U, (Filter.biInter_finset_mem S).mpr hmem, fun lam hlam => ?_⟩
  unfold smoothDist
  rw [tsum_eq_sum (s := S) (fun ℓ hℓ => by
    change (1 + freqNorm ℓ) ^ m * ‖pulseDataHat k n e N (a lam) (b lam) (c lam) ℓ -
        pulseDataHat k n e N (a lam₀) (b lam₀) (c lam₀) ℓ‖ = 0
    rw [pulseDataHat_eq_zero_of_not_mem _ _ _ _ _ _ _ hℓ,
      pulseDataHat_eq_zero_of_not_mem _ _ _ _ _ _ _ hℓ, sub_self, norm_zero, mul_zero])]
  have hScard : S.card ≤ 4 := by
    calc S.card ≤ ({-m1, m2, -m2} : Finset Freq).card + 1 := Finset.card_insert_le m1 _
      _ ≤ ({m2, -m2} : Finset Freq).card + 1 + 1 := by linarith [Finset.card_insert_le (-m1) ({m2, -m2} : Finset Freq)]
      _ ≤ 4 := by
        have : ({m2, -m2} : Finset Freq).card ≤ 2 := Finset.card_le_two
        omega
  have hsum_le : ∑ ℓ ∈ S, (1 + freqNorm ℓ) ^ m *
      ‖pulseDataHat k n e N (a lam) (b lam) (c lam) ℓ -
        pulseDataHat k n e N (a lam₀) (b lam₀) (c lam₀) ℓ‖ ≤ (S.card : ℝ) * (W * δ_ℓ) := by
    calc _ ≤ ∑ _ℓ ∈ S, W * δ_ℓ := Finset.sum_le_sum (fun ℓ hℓ => ?_)
      _ = (S.card : ℝ) * (W * δ_ℓ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hlt : ‖pulseDataHat k n e N (a lam) (b lam) (c lam) ℓ -
        pulseDataHat k n e N (a lam₀) (b lam₀) (c lam₀) ℓ‖ < δ_ℓ := by
      have := Set.mem_iInter₂.mp hlam ℓ hℓ; exact this
    have hw_le : (1 + freqNorm ℓ) ^ m ≤ W := by
      have := Finset.le_sup' (f := fun ℓ => (1 + freqNorm ℓ) ^ m) hℓ
      dsimp [W]; linarith
    exact mul_le_mul hw_le hlt.le (norm_nonneg _) hW_pos.le
  have hS_cast : (S.card : ℝ) ≤ 4 := by exact_mod_cast hScard
  have h45 : (4 : ℝ) * (W * δ_ℓ) < ε := by
    dsimp [δ_ℓ]; field_simp [hW_pos.ne']; linarith
  calc ∑ ℓ ∈ S, (1 + freqNorm ℓ) ^ m *
        ‖(pulseDataSmoothField k n e N (a lam) (b lam) (c lam) htrip hN).hat ℓ -
          (pulseDataSmoothField k n e N (a lam₀) (b lam₀) (c lam₀) htrip hN).hat ℓ‖
      ≤ (S.card : ℝ) * (W * δ_ℓ) := hsum_le
    _ ≤ 4 * (W * δ_ℓ) := mul_le_mul_of_nonneg_right hS_cast (by positivity)
    _ < ε := h45

/-- Finite set of dyadic indices `j ∈ ℤ` whose annulus `(1/2, 2) * 2^j` can meet frequencies
in `[(1/2) R, 2 R]` (for `R ≥ 2`): has cardinality at most `5`, and scales separated by `> 16`
produce pairwise disjoint sets. -/
private noncomputable def pulseBlocks (R : ℝ) : Finset ℤ :=
  (Finset.Icc (-1 : ℤ) ((Nat.clog 2 (⌈4 * R⌉₊ + 1) : ℤ) + 2)).filter
    (fun j => (1 / 4 : ℝ) * R ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ 4 * R)

private lemma pulseBlocks_card_le (R : ℝ) (hR : 0 < R) : (pulseBlocks R).card ≤ 5 := by
  by_cases hne : (pulseBlocks R).Nonempty
  · let j₀ : ℤ := (pulseBlocks R).min' hne
    have hj₀ : j₀ ∈ pulseBlocks R := Finset.min'_mem _ hne
    have hj₀_lo : (1 / 4 : ℝ) * R ≤ (2 : ℝ) ^ j₀ := (Finset.mem_filter.mp hj₀).2.1
    have hsub : pulseBlocks R ⊆ Finset.Icc j₀ (j₀ + 4) := by
      intro j hj
      rw [Finset.mem_Icc]
      refine ⟨Finset.min'_le _ j hj, ?_⟩
      have hj_hi : (2 : ℝ) ^ j ≤ 4 * R := (Finset.mem_filter.mp hj).2.2
      have hpow : (2 : ℝ) ^ (j - j₀) ≤ (2 : ℝ) ^ (4 : ℤ) := by
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), div_le_iff₀ (zpow_pos (by norm_num) j₀)]
        norm_num; linarith
      have hle : j - j₀ ≤ 4 := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow
      omega
    have hc := Finset.card_le_card hsub
    have hicc : (Finset.Icc j₀ (j₀ + 4)).card = 5 := by simp; omega
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private lemma pulseBlocks_disjoint {R₁ R₂ : ℝ} (hsep : 16 * R₁ < R₂) :
    Disjoint (pulseBlocks R₁) (pulseBlocks R₂) := by
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  have h1 : (2 : ℝ) ^ j ≤ 4 * R₁ := (Finset.mem_filter.mp hj1).2.2
  have h2 : (1 / 4 : ℝ) * R₂ ≤ (2 : ℝ) ^ j := (Finset.mem_filter.mp hj2).2.1
  linarith

private lemma mem_pulseBlocks_of_phi_ne_zero (P : DyadicPartition) {R : ℝ} (hR : 2 ≤ R)
    {ℓ : Freq} (hlo : (1 / 2 : ℝ) * R ≤ freqNorm ℓ) (hhi : freqNorm ℓ ≤ 2 * R)
    {j : ℤ} (hφ : P.φ ((2 : ℝ) ^ (-j) • freqToVec3R ℓ) ≠ 0) :
    j ∈ pulseBlocks R := by
  have hann := P.support_annulus _ hφ
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos (by norm_num) _), norm_freqToVec3R] at hann
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
  have hmul_id : (2 : ℝ) ^ j * ((2 : ℝ) ^ (-j) * freqNorm ℓ) = freqNorm ℓ := by
    rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero, one_mul]
  have h2j_lo : (1 / 4 : ℝ) * R ≤ (2 : ℝ) ^ j := by
    have := mul_le_mul_of_nonneg_left hann.2 h2j_pos.le
    rw [hmul_id] at this; linarith
  have h2j_hi : (2 : ℝ) ^ j ≤ 4 * R := by
    have := mul_le_mul_of_nonneg_left hann.1 h2j_pos.le
    rw [hmul_id] at this; linarith
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, h2j_lo, h2j_hi⟩
  · have hpow : (2 : ℝ) ^ (-1 : ℤ) ≤ (2 : ℝ) ^ j := by norm_num; linarith
    exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow
  · have hceil : 4 * R ≤ ((⌈4 * R⌉₊ + 1 : ℕ) : ℝ) := by
      have := Nat.le_ceil (4 * R); push_cast; linarith
    have hclog : (⌈4 * R⌉₊ + 1 : ℕ) ≤ 2 ^ Nat.clog 2 (⌈4 * R⌉₊ + 1) :=
      Nat.le_pow_clog (by norm_num : 1 < 2) _
    have hclogR : ((⌈4 * R⌉₊ + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((Nat.clog 2 (⌈4 * R⌉₊ + 1) : ℤ) + 2) := by
      have h1 : ((⌈4 * R⌉₊ + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (⌈4 * R⌉₊ + 1) := by
        exact_mod_cast hclog
      have h2 : (2 : ℝ) ^ Nat.clog 2 (⌈4 * R⌉₊ + 1) = (2 : ℝ) ^ (Nat.clog 2 (⌈4 * R⌉₊ + 1) : ℤ) := by
        rw [zpow_natCast]
      have h3 : (2 : ℝ) ^ (Nat.clog 2 (⌈4 * R⌉₊ + 1) : ℤ) ≤
          (2 : ℝ) ^ ((Nat.clog 2 (⌈4 * R⌉₊ + 1) : ℤ) + 2) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      linarith
    have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ ((Nat.clog 2 (⌈4 * R⌉₊ + 1) : ℤ) + 2) :=
      h2j_hi.trans (hceil.trans hclogR)
    exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow

private lemma freqNorm_zsmul_eq (N : ℕ) (n : Freq) :
    freqNorm ((N : ℤ) • n) = (N : ℝ) * freqNorm n := by
  unfold freqNorm freqNormSq
  have h1 : ∑ i : Fin 3, (((N : ℤ) • n) i : ℝ) ^ 2 = (N : ℝ) ^ 2 * ∑ i : Fin 3, (n i : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    simp [Pi.smul_apply, smul_eq_mul]; ring
  rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg N)]

private lemma pulse_mode_norm_bounds {k n : Freq} {N : ℕ}
    (hN_large : 2 * freqNorm k ≤ (N : ℝ) * freqNorm n)
    {ℓ : Freq} (hℓ : ℓ ∈ ({(N : ℤ) • n, -((N : ℤ) • n), (N : ℤ) • n + k, -((N : ℤ) • n + k)} : Finset Freq)) :
    (1 / 2 : ℝ) * ((N : ℝ) * freqNorm n) ≤ freqNorm ℓ ∧
      freqNorm ℓ ≤ 2 * ((N : ℝ) * freqNorm n) := by
  set R : ℝ := (N : ℝ) * freqNorm n
  have hR_nn : 0 ≤ R := mul_nonneg (Nat.cast_nonneg N) (freqNorm_nonneg n)
  have hm1 : freqNorm ((N : ℤ) • n) = R := freqNorm_zsmul_eq N n
  have hm2_hi : freqNorm ((N : ℤ) • n + k) ≤ 2 * R := by
    have htri := freqNorm_add_le ((N : ℤ) • n) k
    rw [hm1] at htri; linarith
  have hm2_lo : (1 / 2 : ℝ) * R ≤ freqNorm ((N : ℤ) • n + k) := by
    have htri := freqNorm_add_le ((N : ℤ) • n + k) (-k)
    have heq : (N : ℤ) • n + k + -k = (N : ℤ) • n := by abel
    rw [heq, hm1, freqNorm_neg] at htri; linarith
  simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
  rcases hℓ with rfl | rfl | rfl | rfl
  · rw [hm1]; exact ⟨by linarith, by linarith⟩
  · rw [freqNorm_neg, hm1]; exact ⟨by linarith, by linarith⟩
  · exact ⟨hm2_lo, hm2_hi⟩
  · rw [freqNorm_neg]; exact ⟨hm2_lo, hm2_hi⟩

private lemma pulseDataField_norm_le_M_amp (k n : Freq) (e : Vec3R) (N : ℕ) (a b c : ℝ)
    (htrip : IsPulseTriple k e n) (hN : 0 < N) :
    ‖pulseDataField k n e N a b c htrip hN‖ ≤
      (2 * Real.pi * (N : ℝ) * freqNorm n) * (|a| + |b| + |c|) := by
  have ⟨hk, he_norm, _, _, hn, _, _⟩ := htrip
  set M : ℝ := 2 * Real.pi * (N : ℝ) * freqNorm n
  have hM_pos : 0 < M := by
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hn' : 0 < freqNorm n := freqNorm_pos_of_ne_zero hn
    dsimp [M]; positivity
  have hk_pos : 0 < freqNorm k := freqNorm_pos_of_ne_zero hk
  have heC : ‖realToVec3C e‖ = 1 := by
    have h1 : ‖realToVec3C e‖ = ‖e‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1; apply Finset.sum_congr rfl; intro i _; simp [realToVec3C]
    rw [h1, he_norm]
  set m1 : Freq := (N : ℤ) • n
  set m2 : Freq := m1 + k
  set c1 : Vec3C := ((M * a / (2 * freqNorm k) : ℝ) : ℂ) • freqToVec3C k
  set c2 : Vec3C := ((M / 2 : ℝ) : ℂ) • (((b : ℂ) - Complex.I * (c : ℂ)) • realToVec3C e)
  set c2bar : Vec3C := ((M / 2 : ℝ) : ℂ) • (((b : ℂ) + Complex.I * (c : ℂ)) • realToVec3C e)
  have hc1 : ‖c1‖ = M * |a| / 2 := by
    dsimp [c1]
    rw [norm_smul, Real.norm_eq_abs, norm_freqToVec3C, abs_div, abs_mul,
      abs_of_pos hM_pos, abs_of_pos (by linarith : 0 < 2 * freqNorm k)]
    field_simp [hk_pos.ne']
  have hc2 : ‖c2‖ ≤ M * (|b| + |c|) / 2 := by
    dsimp [c2]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < M / 2),
      norm_smul, heC, mul_one]
    have hbc : ‖(b : ℂ) - Complex.I * (c : ℂ)‖ ≤ |b| + |c| := by
      calc ‖(b : ℂ) - Complex.I * (c : ℂ)‖ ≤ ‖(b : ℂ)‖ + ‖Complex.I * (c : ℂ)‖ := norm_sub_le _ _
        _ = |b| + |c| := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
    have : M / 2 * ‖(b : ℂ) - Complex.I * (c : ℂ)‖ ≤ M / 2 * (|b| + |c|) :=
      mul_le_mul_of_nonneg_left hbc (by linarith)
    linarith
  have hc2b : ‖c2bar‖ ≤ M * (|b| + |c|) / 2 := by
    dsimp [c2bar]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < M / 2),
      norm_smul, heC, mul_one]
    have hbc : ‖(b : ℂ) + Complex.I * (c : ℂ)‖ ≤ |b| + |c| := by
      calc ‖(b : ℂ) + Complex.I * (c : ℂ)‖ ≤ ‖(b : ℂ)‖ + ‖Complex.I * (c : ℂ)‖ := norm_add_le _ _
        _ = |b| + |c| := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
    have : M / 2 * ‖(b : ℂ) + Complex.I * (c : ℂ)‖ ≤ M / 2 * (|b| + |c|) :=
      mul_le_mul_of_nonneg_left hbc (by linarith)
    linarith
  change wienerNorm (pulseDataField k n e N a b c htrip hN) ≤ M * (|a| + |b| + |c|)
  unfold wienerNorm
  let S : Finset Freq := {m1, -m1, m2, -m2}
  rw [tsum_eq_sum (s := S) (fun ℓ hℓ => by
    change ‖pulseDataHat k n e N a b c ℓ‖ = 0
    rw [pulseDataHat_eq_zero_of_not_mem _ _ _ _ _ _ _ hℓ, norm_zero])]
  have hterm : ∀ ℓ : Freq, ‖pulseDataHat k n e N a b c ℓ‖ ≤
      (if ℓ = m1 then ‖c1‖ else 0) + (if ℓ = -m1 then ‖c1‖ else 0) +
      (if ℓ = m2 then ‖c2‖ else 0) + (if ℓ = -m2 then ‖c2bar‖ else 0) := by
    intro ℓ
    unfold pulseDataHat
    have hite : ∀ (P : Prop) [Decidable P] (v : Vec3C), ‖if P then v else 0‖ = if P then ‖v‖ else 0 := by
      intro P _ v; split_ifs <;> simp
    calc ‖((if ℓ = m1 then c1 else 0) + (if ℓ = -m1 then c1 else 0)) +
            (if ℓ = m2 then c2 else 0) + (if ℓ = -m2 then c2bar else 0)‖
        ≤ ‖((if ℓ = m1 then c1 else 0) + (if ℓ = -m1 then c1 else 0)) + (if ℓ = m2 then c2 else 0)‖ +
          ‖if ℓ = -m2 then c2bar else 0‖ := norm_add_le _ _
      _ ≤ ‖(if ℓ = m1 then c1 else 0) + (if ℓ = -m1 then c1 else 0)‖ +
          ‖if ℓ = m2 then c2 else 0‖ + ‖if ℓ = -m2 then c2bar else 0‖ := by
          linarith [norm_add_le ((if ℓ = m1 then c1 else 0) + (if ℓ = -m1 then c1 else 0)) (if ℓ = m2 then c2 else 0)]
      _ ≤ ‖if ℓ = m1 then c1 else 0‖ + ‖if ℓ = -m1 then c1 else 0‖ +
          ‖if ℓ = m2 then c2 else 0‖ + ‖if ℓ = -m2 then c2bar else 0‖ := by
          linarith [norm_add_le (if ℓ = m1 then c1 else 0) (if ℓ = -m1 then c1 else 0)]
      _ = _ := by simp only [hite]
  have hsum_ite : ∀ (p : Freq) (r : ℝ), p ∈ S → (∑ ℓ ∈ S, if ℓ = p then r else 0) = r := by
    intro p r hp; rw [Finset.sum_ite_eq' S p]; simp [hp]
  calc ∑ ℓ ∈ S, ‖pulseDataHat k n e N a b c ℓ‖
      ≤ ∑ ℓ ∈ S, ((if ℓ = m1 then ‖c1‖ else 0) + (if ℓ = -m1 then ‖c1‖ else 0) +
          (if ℓ = m2 then ‖c2‖ else 0) + (if ℓ = -m2 then ‖c2bar‖ else 0)) :=
        Finset.sum_le_sum (fun ℓ _ => hterm ℓ)
    _ = ‖c1‖ + ‖c1‖ + ‖c2‖ + ‖c2bar‖ := by
        simp only [Finset.sum_add_distrib]
        rw [hsum_ite m1 ‖c1‖ (by simp [S]), hsum_ite (-m1) ‖c1‖ (by simp [S]),
          hsum_ite m2 ‖c2‖ (by simp [S]), hsum_ite (-m2) ‖c2bar‖ (by simp [S])]
    _ ≤ M * (|a| + |b| + |c|) := by linarith

private lemma dyadicAmp_le_two_zpow_neg_mul_wienerNorm (P : DyadicPartition)
    (v : WienerField) (j : ℤ) :
    dyadicAmp P v.toRawSolenoidalField j ≤ (2 : ℝ) ^ (-j) * ‖v‖ := by
  unfold dyadicAmp
  refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg (by norm_num) _)
  refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_
  rintro _ ⟨x, rfl⟩
  unfold evalDyadicBlock dyadicBlockHat
  have hsm : Summable (fun k : Freq =>
      ‖Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
        ((P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) : ℂ) • v.hat k)‖) := by
    refine v.summable_norm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.nonneg _)]
    have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ))‖ = 1 := by
      have : 2 * Real.pi * Complex.I * (kDotR k x : ℂ) = ((2 * Real.pi * kDotR k x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (P.le_one _)
  calc ‖∑' k : Freq, Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
          ((P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) : ℂ) • v.hat k)‖
      ≤ ∑' k : Freq, ‖Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
          ((P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) : ℂ) • v.hat k)‖ := norm_tsum_le_tsum_norm hsm
    _ ≤ ‖v‖ := by
        change _ ≤ ∑' k : Freq, ‖v.hat k‖
        refine hsm.tsum_le_tsum (fun k => ?_) v.summable_norm
        rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.nonneg _)]
        have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ))‖ = 1 := by
          have : 2 * Real.pi * Complex.I * (kDotR k x : ℂ) = ((2 * Real.pi * kDotR k x : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [hexp, one_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (P.le_one _)

private lemma dyadicAmp_pulseData_bound (P : DyadicPartition)
    (k n : Freq) (e : Vec3R) (N : ℕ) (a b c : ℝ)
    (htrip : IsPulseTriple k e n) (hN : 0 < N)
    (hR2 : 2 ≤ (N : ℝ) * freqNorm n) (hNk : 2 * freqNorm k ≤ (N : ℝ) * freqNorm n) (j : ℤ) :
    (j ∉ pulseBlocks ((N : ℝ) * freqNorm n) →
      ∀ ℓ : Freq, dyadicBlockHat P j (pulseDataField k n e N a b c htrip hN).toRawSolenoidalField ℓ = 0) ∧
    (j ∈ pulseBlocks ((N : ℝ) * freqNorm n) →
      dyadicAmp P (pulseDataField k n e N a b c htrip hN).toRawSolenoidalField j ≤
        8 * Real.pi * (|a| + |b| + |c|)) := by
  set R : ℝ := (N : ℝ) * freqNorm n
  have hR_pos : 0 < R := by linarith
  constructor
  · intro hj ℓ
    unfold dyadicBlockHat
    let S : Finset Freq := {(N : ℤ) • n, -((N : ℤ) • n), (N : ℤ) • n + k, -((N : ℤ) • n + k)}
    by_cases hℓ : ℓ ∈ S
    · have hφ0 : P.φ ((2 : ℝ) ^ (-j) • freqToVec3R ℓ) = 0 := by
        by_contra hne
        have hmb := pulse_mode_norm_bounds hNk hℓ
        exact hj (mem_pulseBlocks_of_phi_ne_zero P hR2 hmb.1 hmb.2 hne)
      rw [hφ0]; simp
    · change (P.φ ((2 : ℝ) ^ (-j) • freqToVec3R ℓ) : ℂ) • pulseDataHat k n e N a b c ℓ = 0
      rw [pulseDataHat_eq_zero_of_not_mem _ _ _ _ _ _ _ hℓ, smul_zero]
  · intro hj
    have hj_lo : (1 / 4 : ℝ) * R ≤ (2 : ℝ) ^ j := (Finset.mem_filter.mp hj).2.1
    have h2neg : (2 : ℝ) ^ (-j) ≤ 4 / R := by
      rw [zpow_neg, inv_eq_one_div, div_le_div_iff₀ (zpow_pos (by norm_num) j) hR_pos]
      linarith
    have h1 := dyadicAmp_le_two_zpow_neg_mul_wienerNorm P (pulseDataField k n e N a b c htrip hN) j
    have h2 := pulseDataField_norm_le_M_amp k n e N a b c htrip hN
    calc dyadicAmp P (pulseDataField k n e N a b c htrip hN).toRawSolenoidalField j
        ≤ (2 : ℝ) ^ (-j) * ‖pulseDataField k n e N a b c htrip hN‖ := h1
      _ ≤ (4 / R) * ((2 * Real.pi * R) * (|a| + |b| + |c|)) := by
          have hM_eq : 2 * Real.pi * (N : ℝ) * freqNorm n = 2 * Real.pi * R := by dsimp [R]; ring
          rw [hM_eq] at h2
          exact mul_le_mul h2neg h2 (norm_nonneg _) (by positivity)
      _ = 8 * Real.pi * (|a| + |b| + |c|) := by field_simp [hR_pos.ne']; ring

/-! ### 3. Section 3.2: Reverse-Order Pulse Composition -/

private structure PulseItem (Λ : Type*) [TopologicalSpace Λ] (η : ℝ) where
  k : Freq
  e : Vec3R
  n : Freq
  htrip : IsPulseTriple k e n
  a : Λ → ℝ
  b : Λ → ℝ
  c : Λ → ℝ
  ha : Continuous a
  hb : Continuous b
  hc : Continuous c
  hamp : ∀ lam : Λ, |a lam| + |b lam| + |c lam| ≤ η

private lemma exists_uniform_bound_of_compact_mild_family
    {Λ : Type*} [MetricSpace Λ] [CompactSpace Λ]
    {u0 : Λ → WienerField} (hu0 : Continuous u0)
    {T : ℝ} (hT : 0 ≤ T)
    (hsol : ∀ lam : Λ, ∃ u : ℝ → WienerField, IsMildSolOn (u0 lam) T u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (lam : Λ) (u : ℝ → WienerField),
      IsMildSolOn (u0 lam) T u → ∀ t ∈ Set.Icc (0 : ℝ) T, ‖u t‖ ≤ B := by
  classical
  choose u_of hu_of using hsol
  have hloc : ∀ lam₀ : Λ, ∃ (r B_loc : ℝ), 0 < r ∧ 0 ≤ B_loc ∧
      ∀ lam : Λ, dist lam lam₀ < r → ∀ t ∈ Set.Icc (0 : ℝ) T, ‖u_of lam t‖ ≤ B_loc := by
    intro lam₀
    obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_of_isMildSolOn (hu_of lam₀))
    let B0 : ℝ := max M0 0 + 1
    have hB0_nn : 0 ≤ B0 := by dsimp [B0]; positivity
    obtain ⟨δ, hδ, hdep⟩ := mild_sol_continuous_dep hB0_nn hT zero_lt_one
    obtain ⟨r, hr, hcont⟩ := Metric.continuousAt_iff.mp hu0.continuousAt δ hδ
    refine ⟨r, B0 + 1, hr, by linarith, fun lam hlam t ht => ?_⟩
    have hdist : ‖u0 lam - u0 lam₀‖ < δ := by
      have := hcont hlam; rw [WienerField.dist_eq, wienerDist_eq_norm_sub] at this; exact this
    obtain ⟨v, hv_sol, hv_err⟩ := hdep (hu_of lam₀)
      (fun s hs => by have := hM0 s hs; dsimp [B0]; linarith [le_max_left M0 0]) hdist
    have huniq := mild_sol_unique hv_sol (hu_of lam) t ht
    have herr := hv_err t ht
    rw [huniq] at herr
    have htri := norm_sub_norm_le (u_of lam t) (u_of lam₀ t)
    have h0 := hM0 t ht
    dsimp [B0] at herr ⊢; linarith [le_max_left M0 0]
  choose rf Bf hrf_pos hBf_nn hloc_bd using hloc
  have hcov : (Set.univ : Set Λ) ⊆ ⋃ lam₀ : Λ, Metric.ball lam₀ (rf lam₀) := fun lam _ =>
    Set.mem_iUnion.mpr ⟨lam, Metric.mem_ball_self (hrf_pos lam)⟩
  obtain ⟨S, hScov⟩ := isCompact_univ.elim_finite_subcover
    (fun lam₀ => Metric.ball lam₀ (rf lam₀)) (fun _ => Metric.isOpen_ball) hcov
  let B : ℝ := if hne : S.Nonempty then S.sup' hne Bf else 0
  have hB_nn : 0 ≤ B := by
    dsimp [B]
    split_ifs with hne
    · obtain ⟨x, hx⟩ := hne
      exact le_trans (hBf_nn x) (Finset.le_sup' Bf hx)
    · exact le_refl 0
  refine ⟨B, hB_nn, fun lam u hu t ht => ?_⟩
  have huniq := mild_sol_unique hu (hu_of lam) t ht
  rw [huniq]
  have hmem : lam ∈ ⋃ lam₀ ∈ S, Metric.ball lam₀ (rf lam₀) := hScov (Set.mem_univ lam)
  simp only [Set.mem_iUnion, exists_prop] at hmem
  obtain ⟨lam₀, hlam₀S, hball⟩ := hmem
  have hle_loc := hloc_bd lam₀ lam (Metric.mem_ball.mp hball) t ht
  have hne : S.Nonempty := ⟨lam₀, hlam₀S⟩
  have hle_B : Bf lam₀ ≤ B := by
    dsimp [B]; rw [dif_pos hne]; exact Finset.le_sup' Bf hlam₀S
  exact hle_loc.trans hle_B

private lemma pulseTime_pos_and_lt {n : Freq} (hn : n ≠ 0) {N : ℕ} {T : ℝ} (hT : 0 < T)
    (hM_ge : max 2 (4 / T + 1) ≤ 2 * Real.pi * (N : ℝ) * freqNorm n) :
    0 < pulseTime n N ∧ pulseTime n N < T := by
  set M : ℝ := 2 * Real.pi * (N : ℝ) * freqNorm n
  have hM2 : 2 ≤ M := le_trans (le_max_left _ _) hM_ge
  have hMT : 4 / T + 1 ≤ M := le_trans (le_max_right _ _) hM_ge
  have hM_pos : 0 < M := by linarith
  have hlog_pos : 0 < Real.log M := Real.log_pos (by linarith)
  have hlog_le : Real.log M ≤ M := by linarith [Real.log_le_sub_one_of_pos hM_pos]
  unfold pulseTime
  constructor
  · have : 0 < (M ^ 2)⁻¹ := inv_pos.mpr (pow_pos hM_pos 2)
    positivity
  · have hle : 2 * (M ^ 2)⁻¹ * Real.log M ≤ 2 / M := by
      calc 2 * (M ^ 2)⁻¹ * Real.log M ≤ 2 * (M ^ 2)⁻¹ * M :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = 2 / M := by field_simp [hM_pos.ne']
    have hlt : 2 / M < T := by
      rw [div_lt_iff₀ hM_pos]
      have h4 : 4 < M * T := by
        have := (div_lt_iff₀ hT).mp (by linarith : 4 / T < M)
        linarith
      linarith
    exact lt_of_le_of_lt hle hlt

/-- **Section 3.2 (Reverse-order composition)**: given a finite list `L` of continuous admissible
pulse items on a compact metric space `Λ` and a continuous base family `v₀ : Λ → WienerField`,
we choose frequencies `Ns : Fin L.length → ℕ` in reverse order (strictly separated by factors `> 16`,
all above `R_min`) so that starting from `v₀(λ) + ∑_r h_{r,λ}` reaches within `ε` in `A` of
`v₀(λ) + ∑_r D_{r,λ}` at a single uniform time `t_tot ∈ [0, T_max)`. -/
private theorem reverse_compose_of {η : ℝ} (hη : 0 < η)
    (hpulse : ∀ (k : Freq) (e : Vec3R) (n : Freq), IsPulseTriple k e n →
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
                (v.hat ℓ + pulseOutputHat k e a b c ℓ)‖) < ε)
    {Λ : Type*} [MetricSpace Λ] [CompactSpace Λ]
    (L : List (PulseItem Λ η)) :
    ∀ (v₀ : Λ → WienerField), Continuous v₀ →
    ∀ (ε T_max R_min : ℝ), 0 < ε → 0 < T_max → 1 ≤ R_min →
      ∃ (t_tot : ℝ) (Ns : Fin L.length → ℕ) (hNs_pos : ∀ r : Fin L.length, 0 < Ns r),
        0 ≤ t_tot ∧ t_tot < T_max ∧
        (∀ r : Fin L.length,
          max (2 * R_min + 2 * freqNorm ((L.get r).k) + 2) (2 * freqNorm ((L.get r).k) + 2) ≤
            (Ns r : ℝ) * freqNorm ((L.get r).n)) ∧
        (∀ r₁ r₂ : Fin L.length, r₁ < r₂ →
          16 * ((Ns r₂ : ℝ) * freqNorm ((L.get r₂).n)) < (Ns r₁ : ℝ) * freqNorm ((L.get r₁).n)) ∧
        (∀ lam : Λ, ∃ u : ℝ → WienerField,
          IsMildSolOn
            (v₀ lam + ∑ r : Fin L.length,
              let it := L.get r
              pulseDataField it.k it.n it.e (Ns r) (it.a lam) (it.b lam) (it.c lam)
                it.htrip (hNs_pos r))
            t_tot u ∧
          ‖u t_tot - (v₀ lam + ∑ r : Fin L.length,
              let it := L.get r
              pulseOutputField it.k it.e (it.a lam) (it.b lam) (it.c lam)
                it.htrip.1 it.htrip.2.2.1)‖ < ε) := by
  induction L with
  | nil =>
    intro v₀ _ ε T_max R_min hε hT _
    refine ⟨0, Fin.elim0, fun r => Fin.elim0 r, le_refl 0, hT,
      fun r => Fin.elim0 r, fun r => Fin.elim0 r, fun lam => ?_⟩
    refine ⟨fun _ => v₀ lam, ?_, ?_⟩
    · refine isMildSolOn_of_continuousOn (le_refl 0) continuousOn_const (fun t ht k => ?_)
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst ht0; simp [heatHat, duhamelHat]
    · simpa using hε
  | cons item rest ih =>
    intro v₀ hv₀ ε T_max R_min hε hT hRmin
    -- Shifted continuous base family `v_next lam = v₀ lam + D_item lam`
    let D_head : Λ → WienerField := fun lam =>
      pulseOutputField item.k item.e (item.a lam) (item.b lam) (item.c lam)
        item.htrip.1 item.htrip.2.2.1
    have hD_cont : Continuous D_head :=
      pulseOutputField_continuous item.k item.e item.htrip.1 item.htrip.2.2.1 item.ha item.hb item.hc
    let v_next : Λ → WienerField := fun lam => v₀ lam + D_head lam
    have hv_next_cont : Continuous v_next := hv₀.add hD_cont
    -- Apply IH to `rest` with base `v_next`, error `ε / 2`, time `T_max / 2`
    obtain ⟨t_rest, Ns_rest, hNs_rest_pos, ht_rest_nn, ht_rest_lt, hrest_lb, hrest_sep, hrest_sol⟩ :=
      ih v_next hv_next_cont (ε / 2) (T_max / 2) R_min (by linarith) (by linarith) hRmin
    -- Define `h_rest lam` and prove continuity
    let h_rest_sm : Λ → SmoothField := fun lam =>
      steerFinSum (Finset.univ : Finset (Fin rest.length)) (fun r =>
        let it := rest.get r
        pulseDataSmoothField it.k it.n it.e (Ns_rest r)
          (it.a lam) (it.b lam) (it.c lam) it.htrip (hNs_rest_pos r))
    have hh_rest_sm_cont : IsSmoothContinuous h_rest_sm :=
      isSmoothContinuous_steerFinSum _ _ (fun r _ =>
        let it := rest.get r
        pulseDataSmoothField_isSmoothContinuous it.k it.n it.e (Ns_rest r)
          it.htrip (hNs_rest_pos r) it.ha it.hb it.hc)
    let h_rest : Λ → WienerField := fun lam =>
      ∑ r : Fin rest.length,
        let it := rest.get r
        pulseDataField it.k it.n it.e (Ns_rest r)
          (it.a lam) (it.b lam) (it.c lam) it.htrip (hNs_rest_pos r)
    have hh_rest_eq : ∀ lam, h_rest lam = (h_rest_sm lam).toWienerField := fun lam => by
      dsimp [h_rest, h_rest_sm]
      rw [steerFinSum_toWienerField]; rfl
    have hh_rest_cont : Continuous h_rest := by
      have : h_rest = fun lam => (h_rest_sm lam).toWienerField := funext hh_rest_eq
      rw [this]; exact continuous_toWienerField_of_isSmoothContinuous hh_rest_sm_cont
    -- Uniform bound on `w_rest(lam)` over `[0, t_rest]` for all `lam ∈ Λ`
    obtain ⟨B, hB_nn, hB_bd⟩ := exists_uniform_bound_of_compact_mild_family
      (hv_next_cont.add hh_rest_cont) ht_rest_nn
      (fun lam => let ⟨w, hw, _⟩ := hrest_sol lam; ⟨w, hw⟩)
    -- Continuous dependence on `[0, t_rest]` with tolerance `ε / 2`
    obtain ⟨δ_dep, hδ_dep, hdep⟩ := mild_sol_continuous_dep hB_nn ht_rest_nn (by linarith : 0 < ε / 2)
    -- Apply Lemma 2.1 (`hpulse`) to `item` on compact image `K = range (v₀ + h_rest)`
    let K : Set WienerField := Set.range (fun lam : Λ => v₀ lam + h_rest lam)
    have hK_tb := totallyBounded_range_of_compact (hv₀.add hh_rest_cont)
    obtain ⟨N₀, hN₀⟩ := hpulse item.k item.e item.n item.htrip K hK_tb δ_dep hδ_dep
    -- Compute upper bound `R_prev` on `(Ns_rest r) * |(rest.get r).n|`
    let R_prev : ℝ :=
      if hne : (Finset.univ : Finset (Fin rest.length)).Nonempty then
        (Finset.univ : Finset (Fin rest.length)).sup' hne
          (fun r => (Ns_rest r : ℝ) * freqNorm (rest.get r).n)
      else 0
    have hR_prev_ge : ∀ r : Fin rest.length, (Ns_rest r : ℝ) * freqNorm (rest.get r).n ≤ R_prev := by
      intro r
      have hne : (Finset.univ : Finset (Fin rest.length)).Nonempty := ⟨r, Finset.mem_univ r⟩
      dsimp [R_prev]; rw [dif_pos hne]
      exact Finset.le_sup' (f := fun r : Fin rest.length => (Ns_rest r : ℝ) * freqNorm (rest.get r).n)
        (Finset.mem_univ r)
    -- Choose `N_head ≥ max N₀ 1` meeting frequency separation and time budget `T_max / 2`
    have hn_pos : 0 < freqNorm item.n := freqNorm_pos_of_ne_zero item.htrip.2.2.2.2.1
    let target_R : ℝ := max (16 * R_prev + 1)
      (max (2 * R_min + 2 * freqNorm item.k + 2)
        (max (2 * freqNorm item.k + 2) (max 2 (4 / (T_max / 2) + 1) / (2 * Real.pi) + 1)))
    obtain ⟨N_big, hN_big⟩ := exists_nat_gt (target_R / freqNorm item.n)
    let N_head : ℕ := max (max N₀ 1) N_big
    have hN_head_ge_N0 : N₀ ≤ N_head := le_trans (le_max_left _ _) (le_max_left _ _)
    have hN_head_pos : 0 < N_head := lt_of_lt_of_le Nat.zero_lt_one
      (le_trans (le_max_right _ _) (le_max_left _ _))
    have hN_head_R : target_R < (N_head : ℝ) * freqNorm item.n := by
      have h1 : target_R < (N_big : ℝ) * freqNorm item.n := (div_lt_iff₀ hn_pos).mp hN_big
      have h2 : (N_big : ℝ) ≤ (N_head : ℝ) := by exact_mod_cast le_max_right (max N₀ 1) N_big
      nlinarith
    have ht_head : 0 < pulseTime item.n N_head ∧ pulseTime item.n N_head < T_max / 2 := by
      apply pulseTime_pos_and_lt item.htrip.2.2.2.2.1 (by linarith : 0 < T_max / 2)
      have hM1 : max 2 (4 / (T_max / 2) + 1) / (2 * Real.pi) + 1 ≤ target_R :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      have hlt : max 2 (4 / (T_max / 2) + 1) / (2 * Real.pi) < (N_head : ℝ) * freqNorm item.n := by linarith
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hlt
      linarith
    let Ns : Fin (item :: rest).length → ℕ := Fin.cases N_head Ns_rest
    have hNs_pos : ∀ r : Fin (item :: rest).length, 0 < Ns r := by
      intro r; refine Fin.cases hN_head_pos hNs_rest_pos r
    refine ⟨pulseTime item.n N_head + t_rest, Ns, hNs_pos,
      by linarith [ht_head.1, ht_rest_nn], by linarith [ht_head.2, ht_rest_lt], ?_, ?_, ?_⟩
    · intro r
      refine Fin.cases ?_ (fun r' => hrest_lb r') r
      have h1 : 2 * R_min + 2 * freqNorm item.k + 2 ≤ target_R :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have h2 : 2 * freqNorm item.k + 2 ≤ target_R :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      exact le_trans (max_le h1 h2) hN_head_R.le
    · intro r₁ r₂
      refine Fin.cases ?_ (fun r₁' => ?_) r₁
      · refine Fin.cases (fun h => absurd h (lt_irrefl _)) (fun r₂' _ => ?_) r₂
        have h1 : 16 * R_prev + 1 ≤ target_R := le_max_left _ _
        have h2 := hR_prev_ge r₂'
        change 16 * ((Ns_rest r₂' : ℝ) * freqNorm (rest.get r₂').n) < (N_head : ℝ) * freqNorm item.n
        linarith
      · refine Fin.cases (fun h => absurd h (Nat.not_lt_zero _)) (fun r₂' h => ?_) r₂
        have h' : r₁' < r₂' := Fin.succ_lt_succ_iff.mp h
        exact hrest_sep r₁' r₂' h'
    · intro lam
      -- Step 1: Lemma 2.1 on `[0, pulseTime item.n N_head]` from `v₀ lam + h_rest lam + h_head lam`
      obtain ⟨u0_1, u₁, hu0_1_hat, hu₁_sol, hu₁_err⟩ :=
        hN₀ N_head hN_head_ge_N0 (item.a lam) (item.b lam) (item.c lam) (item.hamp lam)
          (v₀ lam + h_rest lam) ⟨lam, rfl⟩
      have hu0_1_eq : u0_1 = v₀ lam + ∑ r : Fin (item :: rest).length,
          let it := (item :: rest).get r
          pulseDataField it.k it.n it.e (Ns r) (it.a lam) (it.b lam) (it.c lam)
            it.htrip (hNs_pos r) := by
        have hsum_succ : (∑ r : Fin (item :: rest).length,
            let it := (item :: rest).get r
            pulseDataField it.k it.n it.e (Ns r) (it.a lam) (it.b lam) (it.c lam)
              it.htrip (hNs_pos r)) =
            pulseDataField item.k item.n item.e N_head (item.a lam) (item.b lam) (item.c lam)
              item.htrip hN_head_pos + h_rest lam := by
          let f : Fin (rest.length + 1) → WienerField := fun r =>
            let it := (item :: rest).get r
            pulseDataField it.k it.n it.e (Ns r) (it.a lam) (it.b lam) (it.c lam) it.htrip (hNs_pos r)
          change ∑ r : Fin (rest.length + 1), f r = f 0 + ∑ r : Fin rest.length, f r.succ
          exact Fin.sum_univ_succ f
        rw [hsum_succ]
        apply WienerField.ext; intro ℓ
        rw [hu0_1_hat ℓ]
        change (v₀ lam).hat ℓ + (h_rest lam).hat ℓ +
            (pulseDataField item.k item.n item.e N_head (item.a lam) (item.b lam) (item.c lam)
              item.htrip hN_head_pos).hat ℓ =
          (v₀ lam).hat ℓ + ((pulseDataField item.k item.n item.e N_head (item.a lam) (item.b lam) (item.c lam)
            item.htrip hN_head_pos).hat ℓ + (h_rest lam).hat ℓ)
        abel
      rw [hu0_1_eq] at hu₁_sol
      have hmid_dist : ‖u₁ (pulseTime item.n N_head) - (v_next lam + h_rest lam)‖ < δ_dep := by
        change ∑' ℓ : Freq, ‖(u₁ (pulseTime item.n N_head)).hat ℓ - (v_next lam + h_rest lam).hat ℓ‖ < δ_dep
        have hcongr : ∀ ℓ : Freq, (v_next lam + h_rest lam).hat ℓ =
            (v₀ lam + h_rest lam).hat ℓ + pulseOutputHat item.k item.e (item.a lam) (item.b lam) (item.c lam) ℓ := by
          intro ℓ
          change ((v₀ lam).hat ℓ + pulseOutputHat item.k item.e (item.a lam) (item.b lam) (item.c lam) ℓ) +
              (h_rest lam).hat ℓ =
            ((v₀ lam).hat ℓ + (h_rest lam).hat ℓ) +
              pulseOutputHat item.k item.e (item.a lam) (item.b lam) (item.c lam) ℓ
          abel
        simpa only [hcongr] using hu₁_err
      -- Step 2: Continuous dependence on `[0, t_rest]` around `w_rest`
      obtain ⟨w_rest, hw_rest_sol, hw_rest_err⟩ := hrest_sol lam
      obtain ⟨u₂, hu₂_sol, hu₂_err⟩ := hdep hw_rest_sol (hB_bd lam w_rest hw_rest_sol) hmid_dist
      -- Step 3: Concatenate `u₁` and `u₂`
      let u_cat : ℝ → WienerField := fun t =>
        if t ≤ pulseTime item.n N_head then u₁ t else u₂ (t - pulseTime item.n N_head)
      have hu_cat_sol := mild_sol_concat hu₁_sol hu₂_sol
      refine ⟨u_cat, hu_cat_sol, ?_⟩
      have hu_end : u_cat (pulseTime item.n N_head + t_rest) = u₂ t_rest := by
        dsimp [u_cat]
        by_cases ht0 : t_rest = 0
        · subst ht0; simp only [add_zero, le_refl, ↓reduceIte]
          exact (mild_sol_zero hu₂_sol).symm
        · have ht_pos : 0 < t_rest := lt_of_le_of_ne ht_rest_nn (Ne.symm ht0)
          have hnot : ¬ (pulseTime item.n N_head + t_rest ≤ pulseTime item.n N_head) := by linarith
          simp [hnot]
      rw [hu_end]
      have hD_succ : (∑ r : Fin (item :: rest).length,
          let it := (item :: rest).get r
          pulseOutputField it.k it.e (it.a lam) (it.b lam) (it.c lam)
            it.htrip.1 it.htrip.2.2.1) =
          D_head lam + ∑ r : Fin rest.length,
            let it := rest.get r
            pulseOutputField it.k it.e (it.a lam) (it.b lam) (it.c lam)
              it.htrip.1 it.htrip.2.2.1 := by
        let g : Fin (rest.length + 1) → WienerField := fun r =>
          let it := (item :: rest).get r
          pulseOutputField it.k it.e (it.a lam) (it.b lam) (it.c lam) it.htrip.1 it.htrip.2.2.1
        change ∑ r : Fin (rest.length + 1), g r = g 0 + ∑ r : Fin rest.length, g r.succ
        exact Fin.sum_univ_succ g
      rw [hD_succ]
      have hsum_eq : v₀ lam + (D_head lam + ∑ r : Fin rest.length,
          let it := rest.get r
          pulseOutputField it.k it.e (it.a lam) (it.b lam) (it.c lam)
            it.htrip.1 it.htrip.2.2.1) =
          v_next lam + ∑ r : Fin rest.length,
            let it := rest.get r
            pulseOutputField it.k it.e (it.a lam) (it.b lam) (it.c lam)
              it.htrip.1 it.htrip.2.2.1 := by
        dsimp [v_next]; abel
      rw [hsum_eq]
      have h1 := hu₂_err t_rest ⟨ht_rest_nn, le_refl t_rest⟩
      have htri : ‖u₂ t_rest - (v_next lam + ∑ r : Fin rest.length,
          let it := rest.get r
          pulseOutputField it.k it.e (it.a lam) (it.b lam) (it.c lam)
            it.htrip.1 it.htrip.2.2.1)‖ ≤
          ‖u₂ t_rest - w_rest t_rest‖ +
          ‖w_rest t_rest - (v_next lam + ∑ r : Fin rest.length,
            let it := rest.get r
            pulseOutputField it.k it.e (it.a lam) (it.b lam) (it.c lam)
              it.htrip.1 it.htrip.2.2.1)‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (u₂ t_rest - w_rest t_rest)
          (w_rest t_rest - (v_next lam + ∑ r : Fin rest.length,
            let it := rest.get r
            pulseOutputField it.k it.e (it.a lam) (it.b lam) (it.c lam)
              it.htrip.1 it.htrip.2.2.1))
      linarith

/-! ### 4. Section 3.3: Uniform Fourier Truncation, Pulse Basis Decomposition, and Short Smoothing -/

private def boxFreq (R : ℕ) : Finset Freq :=
  Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(R : ℤ)) (R : ℤ))

private lemma mem_boxFreq_iff (R : ℕ) (k : Freq) :
    k ∈ boxFreq R ↔ ∀ i : Fin 3, -(R : ℤ) ≤ k i ∧ k i ≤ (R : ℤ) := by
  simp [boxFreq, Fintype.mem_piFinset, Finset.mem_Icc]

private lemma neg_mem_boxFreq {R : ℕ} {k : Freq} (hk : k ∈ boxFreq R) : -k ∈ boxFreq R := by
  rw [mem_boxFreq_iff] at hk ⊢; intro i; have := hk i; simp; omega

private def isLexPos (k : Freq) : Bool :=
  decide (0 < k 0 ∨ (k 0 = 0 ∧ 0 < k 1) ∨ (k 0 = 0 ∧ k 1 = 0 ∧ 0 < k 2))

private lemma isLexPos_zero : isLexPos 0 = false := by
  simp [isLexPos]

private lemma isLexPos_trichotomy (k : Freq) :
    k = 0 ∨ (isLexPos k = true ∧ isLexPos (-k) = false) ∨
      (isLexPos k = false ∧ isLexPos (-k) = true) := by
  by_cases h0 : k 0 ≠ 0
  · rcases lt_or_gt_of_ne h0 with hlt | hgt
    · right; right; simp [isLexPos]; omega
    · right; left; simp [isLexPos]; omega
  · push Not at h0
    by_cases h1 : k 1 ≠ 0
    · rcases lt_or_gt_of_ne h1 with hlt | hgt
      · right; right; simp [isLexPos, h0]; omega
      · right; left; simp [isLexPos, h0]; omega
    · push Not at h1
      by_cases h2 : k 2 ≠ 0
      · rcases lt_or_gt_of_ne h2 with hlt | hgt
        · right; right; simp [isLexPos, h0, h1]; omega
        · right; left; simp [isLexPos, h0, h1]; omega
      · push Not at h2
        left; ext i; fin_cases i <;> assumption

private def boxPos (R : ℕ) : Finset Freq :=
  (boxFreq R).filter (fun k => isLexPos k = true)

private noncomputable def truncBoxSmooth (R : ℕ) (v : SmoothField) : SmoothField where
  hat := fun k => if k ∈ boxFreq R then v.hat k else 0
  real_symm := fun k => by
    by_cases hk : k ∈ boxFreq R
    · have hnk : -k ∈ boxFreq R := neg_mem_boxFreq hk
      simp [hk, hnk, v.real_symm k]
    · have hnk : -k ∉ boxFreq R := fun h => hk (by simpa using neg_mem_boxFreq h)
      simp [hk, hnk, conjVec_zero]
  mean_zero := by split_ifs <;> [exact v.mean_zero; rfl]
  div_free := fun k => by split_ifs <;> [exact v.div_free k; exact kDot_zero_right k]
  summable_norm := by
    refine summable_of_ne_finset_zero (s := boxFreq R) (fun k hk => ?_)
    simp [hk]
  rapid_decay := fun m => by
    refine summable_of_ne_finset_zero (s := boxFreq R) (fun k hk => ?_)
    simp [hk]

private lemma exists_boxFreq_superset (S : Finset Freq) :
    ∃ R : ℕ, S ⊆ boxFreq R := by
  let R : ℕ := S.sup (fun k => max (k 0).natAbs (max (k 1).natAbs (k 2).natAbs))
  refine ⟨R, fun k hk => ?_⟩
  rw [mem_boxFreq_iff]
  have hle : max (k 0).natAbs (max (k 1).natAbs (k 2).natAbs) ≤ R :=
    Finset.le_sup (f := fun k : Freq => max (k 0).natAbs (max (k 1).natAbs (k 2).natAbs)) hk
  intro i
  have hi : (k i).natAbs ≤ R := by
    fin_cases i
    · exact le_trans (le_max_left _ _) hle
    · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hle
    · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hle
  omega

private lemma exists_uniform_fourier_trunc
    {Λ : Type*} [MetricSpace Λ] [CompactSpace Λ]
    {W : Λ → SmoothField} (hW : IsSmoothContinuous W)
    {ρ : ℝ} (hρ : 0 < ρ) (F : Finset Freq) :
    ∃ R : ℕ, F ⊆ boxFreq R ∧
      ∀ lam : Λ, ‖(truncBoxSmooth R (W lam)).toWienerField - (W lam).toWienerField‖ < ρ := by
  classical
  have hW_cont : Continuous (fun lam => (W lam).toWienerField) :=
    continuous_toWienerField_of_isSmoothContinuous hW
  obtain ⟨S_net, hS_mem, hS_cov⟩ := totallyBounded_range_of_compact hW_cont (ρ / 3) (by linarith)
  have htail : ∀ w ∈ S_net, ∃ S : Finset Freq,
      ∑' k : Freq, (if k ∈ S then 0 else ‖w.hat k‖) < ρ / 3 := by
    intro w _
    have hhas : Tendsto (fun s : Finset Freq => ∑ b ∈ s, ‖w.hat b‖) atTop (nhds (∑' b : Freq, ‖w.hat b‖)) :=
      w.summable_norm.hasSum
    rw [Metric.tendsto_atTop] at hhas
    obtain ⟨S, hS⟩ := hhas (ρ / 3) (by linarith)
    refine ⟨S, ?_⟩
    have hdiff := hS S (le_refl S)
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (w.summable_norm.sum_le_tsum S (fun _ _ => norm_nonneg _))),
      neg_sub] at hdiff
    have hsplit : (∑ k ∈ S, ‖w.hat k‖) + ∑' k : Freq, (if k ∈ S then 0 else ‖w.hat k‖) =
        ∑' k : Freq, ‖w.hat k‖ := by
      have hsum_eq : (∑ k ∈ S, ‖w.hat k‖) = ∑' k : Freq, (if k ∈ S then ‖w.hat k‖ else 0) := by
        rw [tsum_eq_sum (s := S) (fun k hk => by simp [hk])]
        exact Finset.sum_congr rfl (fun k hk => by simp [hk])
      rw [hsum_eq, ← Summable.tsum_add]
      · congr 1; funext k; split_ifs <;> simp
      · exact summable_of_ne_finset_zero (s := S) (fun k hk => by simp [hk])
      · exact w.summable_norm.of_nonneg_of_le (fun k => by split_ifs <;> [exact le_refl 0; exact norm_nonneg _])
          (fun k => by split_ifs <;> [exact norm_nonneg _; exact le_refl _])
    linarith
  choose S_of hS_of using htail
  let S_all : Finset Freq := F ∪ S_net.attach.biUnion (fun w => S_of w.1 w.2)
  obtain ⟨R, hR_sub⟩ := exists_boxFreq_superset S_all
  refine ⟨R, Finset.subset_union_left.trans hR_sub, fun lam => ?_⟩
  obtain ⟨w, hwS, hdist⟩ := hS_cov (W lam).toWienerField ⟨lam, rfl⟩
  have hS_w_sub : S_of w hwS ⊆ boxFreq R :=
    (Finset.subset_biUnion_of_mem (fun x : {x // x ∈ S_net} => S_of x.1 x.2)
      (Finset.mem_attach S_net ⟨w, hwS⟩)).trans (Finset.subset_union_right.trans hR_sub)
  have hdiff_eq : ‖(truncBoxSmooth R (W lam)).toWienerField - (W lam).toWienerField‖ =
      ∑' k : Freq, (if k ∈ boxFreq R then 0 else ‖(W lam).hat k‖) := by
    change ∑' k : Freq, ‖(if k ∈ boxFreq R then (W lam).hat k else 0) - (W lam).hat k‖ = _
    congr 1; funext k; split_ifs <;> simp
  rw [hdiff_eq]
  have hsm1 : Summable (fun k : Freq => if k ∈ boxFreq R then (0 : ℝ) else ‖(W lam).hat k - w.hat k‖) :=
    ((W lam).toWienerField - w).summable_norm.of_nonneg_of_le
      (fun k => by split_ifs <;> [exact le_refl 0; exact norm_nonneg _])
      (fun k => by split_ifs <;> [exact norm_nonneg _; exact le_refl _])
  have hsm2 : Summable (fun k : Freq => if k ∈ boxFreq R then (0 : ℝ) else ‖w.hat k‖) :=
    w.summable_norm.of_nonneg_of_le
      (fun k => by split_ifs <;> [exact le_refl 0; exact norm_nonneg _])
      (fun k => by split_ifs <;> [exact norm_nonneg _; exact le_refl _])
  have hle1 : ∑' k : Freq, (if k ∈ boxFreq R then 0 else ‖(W lam).hat k‖) ≤
      (∑' k : Freq, (if k ∈ boxFreq R then 0 else ‖(W lam).hat k - w.hat k‖)) +
      (∑' k : Freq, (if k ∈ boxFreq R then 0 else ‖w.hat k‖)) := by
    rw [← Summable.tsum_add hsm1 hsm2]
    refine Summable.tsum_le_tsum (fun k => ?_) ?_ (hsm1.add hsm2)
    · split_ifs
      · simp
      · simpa [sub_add_cancel] using norm_add_le ((W lam).hat k - w.hat k) (w.hat k)
    · exact (W lam).summable_norm.of_nonneg_of_le
        (fun k => by split_ifs <;> [exact le_refl 0; exact norm_nonneg _])
        (fun k => by split_ifs <;> [exact norm_nonneg _; exact le_refl _])
  have hle2 : ∑' k : Freq, (if k ∈ boxFreq R then 0 else ‖(W lam).hat k - w.hat k‖) ≤
      wienerDist (W lam).toWienerField w := by
    change _ ≤ ∑' k : Freq, ‖(W lam).hat k - w.hat k‖
    exact hsm1.tsum_le_tsum (fun k => by split_ifs <;> [exact norm_nonneg _; exact le_refl _])
      ((W lam).toWienerField - w).summable_norm
  have hle3 : ∑' k : Freq, (if k ∈ boxFreq R then 0 else ‖w.hat k‖) ≤
      ∑' k : Freq, (if k ∈ S_of w hwS then 0 else ‖w.hat k‖) := by
    refine hsm2.tsum_le_tsum (fun k => ?_)
      (w.summable_norm.of_nonneg_of_le
        (fun k => by split_ifs <;> [exact le_refl 0; exact norm_nonneg _])
        (fun k => by split_ifs <;> [exact norm_nonneg _; exact le_refl _]))
    by_cases hkR : k ∈ boxFreq R
    · simp only [hkR, ↓reduceIte]; split_ifs <;> [exact le_refl 0; exact norm_nonneg _]
    · have hkS : k ∉ S_of w hwS := fun h => hkR (hS_w_sub h)
      simp [hkR, hkS]
  have hw_tail := hS_of w hwS
  linarith

/-- Explicit continuous dual coordinates on `k^⊥` for an admissible pulse triple basis `(e₁, e₂)`. -/
private lemma exists_continuous_pulse_coords {k : Freq} (hk : k ≠ 0) :
    ∃ (e₁ e₂ : Vec3R) (n₁ n₂ : Freq) (c₁ c₂ : Vec3R → ℝ),
      IsPulseTriple k e₁ n₁ ∧ IsPulseTriple k e₂ n₂ ∧
      Continuous c₁ ∧ Continuous c₂ ∧
      ∀ v : Vec3R, kDotVecR k v = 0 → v = c₁ v • e₁ + c₂ v • e₂ := by
  obtain ⟨e₁, e₂, n₁, n₂, ht1, ht2, hspan⟩ := exists_pulse_triple_basis hk
  let g : ℝ := @inner ℝ Vec3R _ e₁ e₂
  have h1g2 : 1 - g ^ 2 ≠ 0 := by
    intro h0
    have hg2 : g ^ 2 = 1 := by linarith
    have he1 : ‖e₁‖ = 1 := ht1.2.1
    have he2 : ‖e₂‖ = 1 := ht2.2.1
    have hnorm_diff : ‖e₂ - g • e₁‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, he1, he2,
        real_inner_smul_right, real_inner_comm]
      change 1 ^ 2 - 2 * (g * g) + (|g| * 1) ^ 2 = 0
      rw [mul_one, sq_abs]; nlinarith
    have he2_eq : e₂ = g • e₁ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_diff))
    -- Contradict `n₁ ≠ 0`, `n₁ ⊥ k`, `n₁ ⊥ e₁`
    have hn1_k : kDotVecR k (freqToVec3R n₁) = 0 := by
      have := ht1.2.2.2.2.2.1
      unfold kDotVecR freqToVec3R; unfold freqDot at this; exact this
    obtain ⟨α, β, hαβ⟩ := hspan (freqToVec3R n₁) hn1_k
    rw [he2_eq, smul_smul, ← add_smul] at hαβ
    have hn1_e1 : @inner ℝ Vec3R _ (freqToVec3R n₁) e₁ = 0 := by
      have h := ht1.2.2.2.2.2.2
      unfold kDotVecR at h
      rw [PiLp.inner_apply]
      simpa [freqToVec3R, mul_comm] using h
    rw [hαβ, real_inner_smul_left, real_inner_self_eq_norm_sq, he1] at hn1_e1
    have hcoeff0 : α + β * g = 0 := by linarith
    rw [hcoeff0, zero_smul] at hαβ
    have hn1_0 : n₁ = 0 := by
      ext i; have hi := congrFun (congrArg WithLp.ofLp hαβ) i
      simp [freqToVec3R] at hi; exact_mod_cast hi
    exact ht1.2.2.2.2.1 hn1_0
  let c₁ : Vec3R → ℝ := fun v => (@inner ℝ Vec3R _ v e₁ - g * @inner ℝ Vec3R _ v e₂) / (1 - g ^ 2)
  let c₂ : Vec3R → ℝ := fun v => (@inner ℝ Vec3R _ v e₂ - g * @inner ℝ Vec3R _ v e₁) / (1 - g ^ 2)
  have hc1 : Continuous c₁ :=
    ((continuous_id.inner continuous_const).sub (continuous_const.mul (continuous_id.inner continuous_const))).div_const _
  have hc2 : Continuous c₂ :=
    ((continuous_id.inner continuous_const).sub (continuous_const.mul (continuous_id.inner continuous_const))).div_const _
  refine ⟨e₁, e₂, n₁, n₂, c₁, c₂, ht1, ht2, hc1, hc2, fun v hv => ?_⟩
  obtain ⟨α, β, rfl⟩ := hspan v hv
  have he1 : @inner ℝ Vec3R _ e₁ e₁ = 1 := by rw [real_inner_self_eq_norm_sq, ht1.2.1]; norm_num
  have he2 : @inner ℝ Vec3R _ e₂ e₂ = 1 := by rw [real_inner_self_eq_norm_sq, ht2.2.1]; norm_num
  have hi1 : @inner ℝ Vec3R _ (α • e₁ + β • e₂) e₁ = α + β * g := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, he1, real_inner_comm]
    change α * 1 + β * g = α + β * g; ring
  have hi2 : @inner ℝ Vec3R _ (α • e₁ + β • e₂) e₂ = α * g + β := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, he2]
    change α * g + β * 1 = α * g + β; ring
  have hα : c₁ (α • e₁ + β • e₂) = α := by
    dsimp [c₁]; rw [hi1, hi2]; field_simp [h1g2]; ring
  have hβ : c₂ (α • e₁ + β • e₂) = β := by
    dsimp [c₂]; rw [hi1, hi2]; field_simp [h1g2]; ring
  rw [hα, hβ]

/-- Short smoothing step (§3.3): for compact `Λ` and smooth-continuous `V : Λ → 𝒱`, there exist
`σ ∈ (0, τ / 2)` and `ρ > 0` such that any smooth datum `w0` within `ρ` in `A` of `V(λ)` gives a
smooth solution on `[0, σ]` landing within `δ` in `H¹` of `V(λ)`. -/
private lemma short_smoothing_step
    {Λ : Type*} [MetricSpace Λ] [CompactSpace Λ]
    {V : Λ → SmoothField} (hV : IsSmoothContinuous V)
    {δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) :
    ∃ (σ ρ : ℝ), 0 < σ ∧ σ < τ / 2 ∧ 0 < ρ ∧
      ∀ (lam : Λ) (w0 : SmoothField),
        ‖w0.toWienerField - (V lam).toWienerField‖ < ρ →
        ∃ u : ℝ → SmoothField,
          IsSmoothSolOn w0 σ u ∧
          h1Dist (u σ).toRawSolenoidalField (V lam).toRawSolenoidalField < δ := by
  -- Step 1: Uniform bound `M₁ ≥ 1` on `‖polyScale 1 (V lam)‖` over compact `Λ`
  have hV1_cont : Continuous (fun lam : Λ => polyScale 1 (V lam)) :=
    continuous_polyScale_of_isSmoothContinuous hV 1
  obtain ⟨M1_raw, hM1_raw⟩ := isCompact_univ.exists_bound_of_continuousOn hV1_cont.continuousOn
  let M1 : ℝ := max M1_raw 0 + 1
  have hM1_pos : 0 < M1 := by dsimp [M1]; positivity
  have hV1_bd : ∀ lam : Λ, ‖polyScale 1 (V lam)‖ ≤ M1 := fun lam => by
    have := hM1_raw lam (Set.mem_univ lam); dsimp [M1]; linarith [le_max_left M1_raw 0]
  have hV0_bd : ∀ lam : Λ, ‖(V lam).toWienerField‖ ≤ M1 := fun lam => by
    have hle : ‖(V lam).toWienerField‖ ≤ ‖polyScale 1 (V lam)‖ := by
      simpa [polyUnscale_polyScale 1 (V lam)] using polyUnscale_norm_le 1 (polyScale 1 (V lam))
    exact hle.trans (hV1_bd lam)
  let R_p : ℝ := 2 * M1 + 1
  have hRp_pos : 0 < R_p := by dsimp [R_p]; linarith
  let R_G : ℝ := 2 * Real.exp (1 / 4) * (M1 + 2)
  have hRG_pos : 0 < R_G := by dsimp [R_G]; positivity
  -- Step 2: Uniform strong continuity of `heatField` on `K₁ = range (polyScale 1 ∘ V)`
  let K1 : Set WienerField := Set.range (fun lam : Λ => polyScale 1 (V lam))
  obtain ⟨δ_heat, hδ_heat, hheat_unif⟩ := heatField_uniform_tendsto_zero
    (totallyBounded_range_of_compact hV1_cont) (δ / (4 * (1 + 2 * Real.pi))) (by positivity)
  -- Step 3: Pick `σ` small enough for `local_poly_exists 1`, `local_gevrey_exists_and_lip`,
  -- heat continuity, and `2 cB0 √σ R_p² < δ / (4 (1 + 2 π))`
  let C_poly : ℝ := 2 * cB0 * R_p ^ 2
  have hCp_pos : 0 < C_poly := by have := cB0_pos; dsimp [C_poly]; positivity
  let σ : ℝ := min (min (τ / 4) (δ_heat / 2))
    (min ((1 / (8 * cB0 * R_p)) ^ 2)
      (min ((1 / (8 * R_G)) ^ 2) ((δ / (8 * (1 + 2 * Real.pi) * C_poly)) ^ 2)))
  have hσ_pos : 0 < σ := by
    have := cB0_pos
    dsimp [σ]
    exact lt_min (lt_min (by linarith) (by linarith))
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hσ_lt_tau : σ < τ / 2 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hσ_lt_heat : σ < δ_heat := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  have hsmall_p : 8 * cB0 * Real.sqrt σ * R_p ≤ 1 := by
    have hle : σ ≤ (1 / (8 * cB0 * R_p)) ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hsq : Real.sqrt σ ≤ 1 / (8 * cB0 * R_p) := by
      have := Real.sqrt_le_sqrt hle
      rwa [Real.sqrt_sq (by have := cB0_pos; positivity)] at this
    have hc : 0 < 8 * cB0 * R_p := by have := cB0_pos; positivity
    calc 8 * cB0 * Real.sqrt σ * R_p = (8 * cB0 * R_p) * Real.sqrt σ := by ring
      _ ≤ (8 * cB0 * R_p) * (1 / (8 * cB0 * R_p)) := mul_le_mul_of_nonneg_left hsq hc.le
      _ = 1 := mul_one_div_cancel hc.ne'
  have hsmall_G : 8 * Real.sqrt σ * R_G ≤ 1 := by
    have hle : σ ≤ (1 / (8 * R_G)) ^ 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hsq : Real.sqrt σ ≤ 1 / (8 * R_G) := by
      have := Real.sqrt_le_sqrt hle
      rwa [Real.sqrt_sq (by positivity)] at this
    have hc : 0 < 8 * R_G := by positivity
    calc 8 * Real.sqrt σ * R_G = (8 * R_G) * Real.sqrt σ := by ring
      _ ≤ (8 * R_G) * (1 / (8 * R_G)) := mul_le_mul_of_nonneg_left hsq hc.le
      _ = 1 := mul_one_div_cancel hc.ne'
  have hduh_lt : C_poly * Real.sqrt σ < δ / (4 * (1 + 2 * Real.pi)) := by
    have hle : σ ≤ (δ / (8 * (1 + 2 * Real.pi) * C_poly)) ^ 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hsq : Real.sqrt σ ≤ δ / (8 * (1 + 2 * Real.pi) * C_poly) := by
      have := Real.sqrt_le_sqrt hle
      rwa [Real.sqrt_sq (by positivity)] at this
    calc C_poly * Real.sqrt σ ≤ C_poly * (δ / (8 * (1 + 2 * Real.pi) * C_poly)) :=
          mul_le_mul_of_nonneg_left hsq hCp_pos.le
      _ = δ / (8 * (1 + 2 * Real.pi)) := by field_simp [hCp_pos.ne']
      _ < δ / (4 * (1 + 2 * Real.pi)) := by
          have : 0 < 1 + 2 * Real.pi := by positivity
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  -- Step 4: Pick `ρ > 0` for the Gevrey Lipschitz map at time `σ`
  let C_G : ℝ := (1 + 1 / Real.sqrt σ) * (2 * Real.exp (1 / 4))
  have hCG_pos : 0 < C_G := by
    have : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ_pos
    dsimp [C_G]; positivity
  let ρ : ℝ := min 1 (δ / (2 * C_G))
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (by positivity)
  refine ⟨σ, ρ, hσ_pos, hσ_lt_tau, hρ_pos, fun lam w0 hw0_dist => ?_⟩
  -- Run `local_poly_exists 1` from `V lam` on `[0, σ]`
  obtain ⟨z_V, hzV_norm, hzV_sol, hzV_hat⟩ :=
    local_poly_exists 1 hRp_pos hσ_pos.le hsmall_p (V lam) (by have := hV1_bd lam; dsimp [R_p]; linarith)
  -- Lift `V lam` solution to smooth solution `u_V` on `[0, σ]`
  obtain ⟨δ_V, u_V, _, huV_sol, huV_eq, _, _⟩ :=
    (thm_3_1_smooth_mild_equivalence_proof (V lam)).2.1 σ _ hzV_sol
  -- Run `local_gevrey_exists_and_lip` from both `w0` and `V lam` on `[0, σ]`
  have hw0_G : Real.exp (1 / 4) * ‖w0.toWienerField‖ ≤ R_G / 2 := by
    have htri := norm_sub_norm_le w0.toWienerField (V lam).toWienerField
    have hlt1 : ‖w0.toWienerField - (V lam).toWienerField‖ ≤ 1 := le_trans hw0_dist.le (min_le_left _ _)
    have h1 := hV0_bd lam
    dsimp [R_G]; nlinarith [Real.exp_pos (1 / 4)]
  have hV_G : Real.exp (1 / 4) * ‖(V lam).toWienerField‖ ≤ R_G / 2 := by
    have h1 := hV0_bd lam
    dsimp [R_G]; nlinarith [Real.exp_pos (1 / 4)]
  obtain ⟨y_w, hyw_norm, hyw_sol, hyw_hat⟩ :=
    (local_gevrey_exists_and_lip hRG_pos hσ_pos.le hsmall_G).1 w0.toWienerField hw0_G
  obtain ⟨y_V, hyV_norm, hyV_sol, hyV_hat⟩ :=
    (local_gevrey_exists_and_lip hRG_pos hσ_pos.le hsmall_G).1 (V lam).toWienerField hV_G
  have hlip := (local_gevrey_exists_and_lip hRG_pos hσ_pos.le hsmall_G).2 hyw_norm hyV_norm hyw_sol hyV_sol
  -- Lift `w0` solution to smooth solution `u_w` on `[0, σ]`
  obtain ⟨δ_w, u_w, hδw_pos, huw_sol, huw_eq, _, _⟩ :=
    (thm_3_1_smooth_mild_equivalence_proof w0).2.1 σ _ hyw_sol
  have huw_on_σ : IsSmoothSolOn w0 σ u_w :=
    ⟨mild_sol_restrict huw_sol.1 hσ_pos.le (by linarith),
      fun m t₀ ht₀ ε' hε' => by
        obtain ⟨δ', hδ', hbd⟩ := huw_sol.2 m t₀ ⟨ht₀.1, by linarith [ht₀.2]⟩ ε' hε'
        exact ⟨δ', hδ', fun t ht hlt => hbd t ⟨ht.1, by linarith [ht.2]⟩ hlt⟩⟩
  refine ⟨u_w, huw_on_σ, ?_⟩
  -- Uniqueness identifies `u_V σ` with `polyUnscale 1 (pathExtend z_V σ)` and `gevreyUnscale σ (pathExtend y_V σ)`
  have huV_z : (u_V σ).toWienerField = polyUnscale 1 (pathExtend z_V σ) :=
    huV_eq σ ⟨hσ_pos.le, le_refl σ⟩
  have huV_y : gevreyUnscale σ (pathExtend y_V σ) = (u_V σ).toWienerField := by
    rw [huV_z]; exact mild_sol_unique hyV_sol hzV_sol σ ⟨hσ_pos.le, le_refl σ⟩
  have huw_y : gevreyUnscale σ (pathExtend y_w σ) = (u_w σ).toWienerField :=
    (huw_eq σ ⟨hσ_pos.le, le_refl σ⟩).symm
  -- Part A: `h1Dist (u_V σ) (V lam) < δ / 2`
  have hA : h1Dist (u_V σ).toRawSolenoidalField (V lam).toRawSolenoidalField < δ / 2 := by
    have hz_eq : pathExtend z_V σ =
        heatField σ hσ_pos.le (polyScale 1 (V lam)) +
        polyDuhamelField 1 hσ_pos.le (pathExtend_continuousOn z_V) (pathExtend_continuousOn z_V)
          ⟨hσ_pos.le, le_refl σ⟩ := by
      apply WienerField.ext; intro k
      have h1 := hzV_hat σ ⟨hσ_pos.le, le_refl σ⟩ k
      have h2 := hzV_sol.2.2 σ ⟨hσ_pos.le, le_refl σ⟩ k
      rw [h1, h2, smul_add]
      change _ = heatHat σ (polyScale 1 (V lam)) k + polyDuhamelHat 1 (pathExtend z_V) (pathExtend z_V) σ k
      congr 1
      unfold heatHat polyScale; rw [smul_comm]
    have hsm1 : smoothDist 1 (u_V σ) (V lam) = ‖pathExtend z_V σ - polyScale 1 (V lam)‖ := by
      unfold smoothDist
      change _ = ∑' k : Freq, ‖(pathExtend z_V σ).hat k - (polyScale 1 (V lam)).hat k‖
      congr 1; funext k
      have h1 := hzV_hat σ ⟨hσ_pos.le, le_refl σ⟩ k
      rw [← huV_z] at h1
      change (1 + freqNorm k) ^ 1 * ‖(u_V σ).hat k - (V lam).hat k‖ =
        ‖(pathExtend z_V σ).hat k - (((1 + freqNorm k) ^ 1 : ℝ) : ℂ) • (V lam).hat k‖
      rw [h1, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (one_add_freqNorm_pow_pos 1 k)]
    have hdiff_lt : smoothDist 1 (u_V σ) (V lam) < δ / (2 * (1 + 2 * Real.pi)) := by
      rw [hsm1, hz_eq]
      have hheat_lt : ‖heatField σ hσ_pos.le (polyScale 1 (V lam)) - polyScale 1 (V lam)‖ <
          δ / (4 * (1 + 2 * Real.pi)) :=
        hheat_unif σ hσ_pos.le hσ_lt_heat (polyScale 1 (V lam)) ⟨lam, rfl⟩
      have hduh_le : ‖polyDuhamelField 1 hσ_pos.le (pathExtend_continuousOn z_V)
          (pathExtend_continuousOn z_V) ⟨hσ_pos.le, le_refl σ⟩‖ ≤ C_poly * Real.sqrt σ := by
        have h := polyDuhamelField_norm_le_sup 1 hσ_pos.le (pathExtend_continuousOn z_V)
          (pathExtend_continuousOn z_V) hRp_pos.le hRp_pos.le
          (fun s hs => (pathExtend_norm_le z_V hs).trans hzV_norm)
          (fun s hs => (pathExtend_norm_le z_V hs).trans hzV_norm) ⟨hσ_pos.le, le_refl σ⟩
        dsimp [C_poly]; linarith
      have htri : ‖(heatField σ hσ_pos.le (polyScale 1 (V lam)) +
            polyDuhamelField 1 hσ_pos.le (pathExtend_continuousOn z_V)
              (pathExtend_continuousOn z_V) ⟨hσ_pos.le, le_refl σ⟩) - polyScale 1 (V lam)‖ ≤
          ‖heatField σ hσ_pos.le (polyScale 1 (V lam)) - polyScale 1 (V lam)‖ +
          ‖polyDuhamelField 1 hσ_pos.le (pathExtend_continuousOn z_V)
              (pathExtend_continuousOn z_V) ⟨hσ_pos.le, le_refl σ⟩‖ := by
        simpa [add_sub_right_comm] using norm_add_le
          (heatField σ hσ_pos.le (polyScale 1 (V lam)) - polyScale 1 (V lam))
          (polyDuhamelField 1 hσ_pos.le (pathExtend_continuousOn z_V)
            (pathExtend_continuousOn z_V) ⟨hσ_pos.le, le_refl σ⟩)
      have hhalf : δ / (4 * (1 + 2 * Real.pi)) + δ / (4 * (1 + 2 * Real.pi)) =
          δ / (2 * (1 + 2 * Real.pi)) := by
        have hne : 1 + 2 * Real.pi ≠ 0 := by positivity
        field_simp [hne]; ring
      linarith [hduh_lt, hheat_lt, hduh_le, htri, hhalf]
    have hh1 := h1Dist_le_const_mul_smoothDist_one (u_V σ) (V lam)
    calc h1Dist (u_V σ).toRawSolenoidalField (V lam).toRawSolenoidalField
        ≤ (1 + 2 * Real.pi) * smoothDist 1 (u_V σ) (V lam) := hh1
      _ < (1 + 2 * Real.pi) * (δ / (2 * (1 + 2 * Real.pi))) :=
          mul_lt_mul_of_pos_left hdiff_lt (by positivity)
      _ = δ / 2 := by field_simp [show (1 + 2 * Real.pi) ≠ 0 by positivity]
  -- Part B: `h1Dist (u_w σ) (u_V σ) < δ / 2` via Gevrey Lipschitz bound
  have hB : h1Dist (u_w σ).toRawSolenoidalField (u_V σ).toRawSolenoidalField < δ / 2 := by
    have hh1_le : h1Dist (u_w σ).toRawSolenoidalField (u_V σ).toRawSolenoidalField ≤
        (1 + 1 / Real.sqrt σ) * ‖pathExtend y_w σ - pathExtend y_V σ‖ := by
      have hsq_pos : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ_pos
      unfold h1Dist
      rw [Real.sqrt_le_iff]
      refine ⟨mul_nonneg (by positivity) (norm_nonneg _), ?_⟩
      have hsum_le : ∀ S : Finset Freq,
          ∑ k ∈ S, (1 + (2 * Real.pi * freqNorm k) ^ 2) * ‖(u_w σ).hat k - (u_V σ).hat k‖ ^ 2 ≤
            ((1 + 1 / Real.sqrt σ) * ‖pathExtend y_w σ - pathExtend y_V σ‖) ^ 2 := by
        intro S
        have hterm : ∀ k : Freq,
            (1 + (2 * Real.pi * freqNorm k) ^ 2) * ‖(u_w σ).hat k - (u_V σ).hat k‖ ^ 2 ≤
              ((1 + 1 / Real.sqrt σ) * ‖(pathExtend y_w σ - pathExtend y_V σ).hat k‖) ^ 2 := by
          intro k
          have h1 := hyw_hat σ ⟨hσ_pos.le, le_refl σ⟩ k
          have h2 := hyV_hat σ ⟨hσ_pos.le, le_refl σ⟩ k
          rw [huw_y] at h1; rw [huV_y] at h2
          have hdiff_k : ‖(pathExtend y_w σ - pathExtend y_V σ).hat k‖ =
              Real.exp (2 * Real.pi * Real.sqrt σ * freqNorm k) * ‖(u_w σ).hat k - (u_V σ).hat k‖ := by
            change ‖(pathExtend y_w σ).hat k - (pathExtend y_V σ).hat k‖ = _
            rw [h1, h2, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (Real.exp_pos _)]
          have hx_nn : 0 ≤ 2 * Real.pi * Real.sqrt σ * freqNorm k :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hsq_pos.le) (freqNorm_nonneg k)
          have h1_le_exp : 1 ≤ Real.exp (2 * Real.pi * Real.sqrt σ * freqNorm k) := Real.one_le_exp hx_nn
          have hx_le_exp : 2 * Real.pi * Real.sqrt σ * freqNorm k ≤
              Real.exp (2 * Real.pi * Real.sqrt σ * freqNorm k) := by
            linarith [Real.add_one_le_exp (2 * Real.pi * Real.sqrt σ * freqNorm k)]
          have h2pi_le : 2 * Real.pi * freqNorm k ≤
              (1 / Real.sqrt σ) * Real.exp (2 * Real.pi * Real.sqrt σ * freqNorm k) := by
            rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hsq_pos]; linarith
          have hsq_coef : 1 + (2 * Real.pi * freqNorm k) ^ 2 ≤
              ((1 + 1 / Real.sqrt σ) * Real.exp (2 * Real.pi * Real.sqrt σ * freqNorm k)) ^ 2 := by
            have hfn_nn : 0 ≤ freqNorm k := freqNorm_nonneg k
            have hsum_AB : 1 + 2 * Real.pi * freqNorm k ≤
                (1 + 1 / Real.sqrt σ) * Real.exp (2 * Real.pi * Real.sqrt σ * freqNorm k) := by linarith
            have hsq1 : 1 + (2 * Real.pi * freqNorm k) ^ 2 ≤ (1 + 2 * Real.pi * freqNorm k) ^ 2 := by
              nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le) hfn_nn]
            exact hsq1.trans (pow_le_pow_left₀ (by positivity) hsum_AB 2)
          rw [hdiff_k]
          calc (1 + (2 * Real.pi * freqNorm k) ^ 2) * ‖(u_w σ).hat k - (u_V σ).hat k‖ ^ 2
              ≤ ((1 + 1 / Real.sqrt σ) * Real.exp (2 * Real.pi * Real.sqrt σ * freqNorm k)) ^ 2 *
                ‖(u_w σ).hat k - (u_V σ).hat k‖ ^ 2 := mul_le_mul_of_nonneg_right hsq_coef (sq_nonneg _)
            _ = ((1 + 1 / Real.sqrt σ) * (Real.exp (2 * Real.pi * Real.sqrt σ * freqNorm k) *
                ‖(u_w σ).hat k - (u_V σ).hat k‖)) ^ 2 := by ring
        have hsq_sum : ∀ {ι : Type} (T : Finset ι) (a : ι → ℝ), (∀ i ∈ T, 0 ≤ a i) →
            ∑ i ∈ T, (a i) ^ 2 ≤ (∑ i ∈ T, a i) ^ 2 := by
          intro ι T a ha
          induction T using Finset.cons_induction with
          | empty => simp
          | cons x t hx ih =>
            rw [Finset.sum_cons, Finset.sum_cons, add_sq]
            have hx0 : 0 ≤ a x := ha x (Finset.mem_cons_self x t)
            have ht0 : 0 ≤ ∑ i ∈ t, a i := Finset.sum_nonneg (fun i hi => ha i (Finset.mem_cons_of_mem hi))
            nlinarith [ih (fun i hi => ha i (Finset.mem_cons_of_mem hi)), mul_nonneg hx0 ht0]
        calc ∑ k ∈ S, (1 + (2 * Real.pi * freqNorm k) ^ 2) * ‖(u_w σ).hat k - (u_V σ).hat k‖ ^ 2
            ≤ ∑ k ∈ S, ((1 + 1 / Real.sqrt σ) * ‖(pathExtend y_w σ - pathExtend y_V σ).hat k‖) ^ 2 :=
              Finset.sum_le_sum (fun k _ => hterm k)
          _ ≤ (∑ k ∈ S, (1 + 1 / Real.sqrt σ) * ‖(pathExtend y_w σ - pathExtend y_V σ).hat k‖) ^ 2 :=
              hsq_sum S _ (fun k _ => mul_nonneg (by positivity) (norm_nonneg _))
          _ = ((1 + 1 / Real.sqrt σ) * ∑ k ∈ S, ‖(pathExtend y_w σ - pathExtend y_V σ).hat k‖) ^ 2 := by
              rw [← Finset.mul_sum]
          _ ≤ ((1 + 1 / Real.sqrt σ) * ‖pathExtend y_w σ - pathExtend y_V σ‖) ^ 2 := by
              apply pow_le_pow_left₀ (by positivity)
              exact mul_le_mul_of_nonneg_left
                ((pathExtend y_w σ - pathExtend y_V σ).summable_norm.sum_le_tsum S (fun _ _ => norm_nonneg _))
                (by positivity)
      have hsumm : Summable (fun k : Freq => (1 + (2 * Real.pi * freqNorm k) ^ 2) *
          ‖(u_w σ).hat k - (u_V σ).hat k‖ ^ 2) :=
        summable_of_sum_le (fun k => mul_nonneg (by positivity) (sq_nonneg _)) hsum_le
      exact hsumm.tsum_le_of_sum_le hsum_le
    have hy_pt : ‖pathExtend y_w σ - pathExtend y_V σ‖ ≤ ‖y_w - y_V‖ := by
      rw [pathExtend_apply y_w ⟨hσ_pos.le, le_refl σ⟩, pathExtend_apply y_V ⟨hσ_pos.le, le_refl σ⟩]
      exact norm_eval_le_pathNorm (y_w - y_V) ⟨σ, ⟨hσ_pos.le, le_refl σ⟩⟩
    calc h1Dist (u_w σ).toRawSolenoidalField (u_V σ).toRawSolenoidalField
        ≤ (1 + 1 / Real.sqrt σ) * ‖pathExtend y_w σ - pathExtend y_V σ‖ := hh1_le
      _ ≤ (1 + 1 / Real.sqrt σ) * ‖y_w - y_V‖ := mul_le_mul_of_nonneg_left hy_pt (by positivity)
      _ ≤ (1 + 1 / Real.sqrt σ) * (2 * Real.exp (1 / 4) * ‖w0.toWienerField - (V lam).toWienerField‖) :=
          mul_le_mul_of_nonneg_left hlip (by positivity)
      _ = C_G * ‖w0.toWienerField - (V lam).toWienerField‖ := by dsimp [C_G]; ring
      _ < C_G * ρ := mul_lt_mul_of_pos_left hw0_dist hCG_pos
      _ ≤ C_G * (δ / (2 * C_G)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hCG_pos.le
      _ = δ / 2 := by field_simp [hCG_pos.ne']
  have htri := h1Dist_triangle (u_w σ) (u_V σ) (V lam)
  linarith

/-! ### 5. Variant 1 and Variant 2 Zero-Mean Uniform Steering (`thm_1_2` core) -/

private lemma dyadicAmp_tsum_le_ten_wienerNorm (P : DyadicPartition) (v : WienerField) :
    Summable (dyadicAmp P v.toRawSolenoidalField) ∧
    (∑' j : ℤ, dyadicAmp P v.toRawSolenoidalField j) ≤ 10 * ‖v‖ := by
  have h1 : ∀ j : ℤ, dyadicAmp P v.toRawSolenoidalField j ≤
      2 * ∑' k : Freq, if P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) ≠ 0 then ‖v.hat k‖ else 0 := by
    intro j
    have hsup : sSup (Set.range (fun x : Fin 3 → ℝ => ‖evalDyadicBlock P j v.toRawSolenoidalField x‖)) ≤
        ∑' k : Freq, if P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) ≠ 0 then ‖v.hat k‖ else 0 := by
      have hsumm_j : Summable (fun k : Freq => if P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) ≠ 0 then ‖v.hat k‖ else 0) :=
        v.summable_norm.of_nonneg_of_le (fun k => by split_ifs <;> [exact norm_nonneg _; exact le_refl 0])
          (fun k => by split_ifs <;> [exact le_refl _; exact norm_nonneg _])
      refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_
      rintro _ ⟨x, rfl⟩
      unfold evalDyadicBlock dyadicBlockHat
      have hsumm_t : Summable (fun k : Freq =>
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
              ((P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) : ℂ) • v.hat k)‖ := norm_tsum_le_tsum_norm hsumm_t
        _ ≤ ∑' k : Freq, if P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) ≠ 0 then ‖v.hat k‖ else 0 := by
            refine hsumm_t.tsum_le_tsum (fun k => ?_) hsumm_j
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
                by_contra hlt; push Not at hlt; apply hk0; ext i
                have hi : ((k i : ℝ) ^ 2) < 1 := by
                  have hle : ((k i : ℝ) ^ 2) ≤ freqNormSq k := by
                    unfold freqNormSq
                    exact Finset.single_le_sum (f := fun m => ((k m : ℝ) ^ 2))
                      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
                  linarith
                have hzi : (k i) ^ 2 < 1 := by exact_mod_cast hi
                change k i = 0; nlinarith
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
      have hnn := dyadicAmp_nonneg P v.toRawSolenoidalField j
      have hle0 : dyadicAmp P v.toRawSolenoidalField j ≤ 0 := by
        unfold dyadicAmp
        calc _ ≤ (2 : ℝ) ^ (-j) * 0 := mul_le_mul_of_nonneg_left (hsup.trans hzero.le) (zpow_nonneg (by norm_num) _)
          _ = 0 := mul_zero _
      linarith [hzero]
    · push Not at hj
      have h2j_le : (2 : ℝ) ^ (-j) ≤ 2 := by
        have hle1 : -j ≤ 1 := by omega
        calc (2 : ℝ) ^ (-j) ≤ (2 : ℝ) ^ (1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hle1
          _ = 2 := by norm_num
      have hsup_nn : 0 ≤ sSup (Set.range (fun x : Fin 3 → ℝ => ‖evalDyadicBlock P j v.toRawSolenoidalField x‖)) :=
        nonneg_of_mul_nonneg_right (dyadicAmp_nonneg P v.toRawSolenoidalField j) (zpow_pos (by norm_num) _)
      unfold dyadicAmp
      calc (2 : ℝ) ^ (-j) * sSup (Set.range (fun x : Fin 3 → ℝ => ‖evalDyadicBlock P j v.toRawSolenoidalField x‖))
          ≤ 2 * sSup (Set.range (fun x : Fin 3 → ℝ => ‖evalDyadicBlock P j v.toRawSolenoidalField x‖)) :=
            mul_le_mul_of_nonneg_right h2j_le hsup_nn
        _ ≤ 2 * ∑' k : Freq, if P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) ≠ 0 then ‖v.hat k‖ else 0 :=
            mul_le_mul_of_nonneg_left hsup (by norm_num)
  have hfin_le : ∀ S : Finset ℤ, ∑ j ∈ S, dyadicAmp P v.toRawSolenoidalField j ≤ 10 * ‖v‖ := by
    intro S
    have hsumm_k : ∀ j ∈ S, Summable (fun k : Freq => if P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) ≠ 0 then ‖v.hat k‖ else 0) :=
      fun j _ => v.summable_norm.of_nonneg_of_le (fun k => by split_ifs <;> [exact norm_nonneg _; exact le_refl 0])
        (fun k => by split_ifs <;> [exact le_refl _; exact norm_nonneg _])
    have hsum_step : ∑ j ∈ S, dyadicAmp P v.toRawSolenoidalField j ≤
        2 * ∑' k : Freq, (∑ j ∈ S, if P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) ≠ 0 then ‖v.hat k‖ else 0) := by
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
            (S_k.card : ℝ) * ‖v.hat k‖ := by rw [← Finset.sum_filter]; simp [S_k]
        rw [hfilt]
        have hS_k_card : S_k.card ≤ 5 := by
          by_cases hne : S_k.Nonempty
          · let j₀ := S_k.min' hne
            have hj₀_ann := P.support_annulus _ (Finset.mem_filter.mp (Finset.min'_mem S_k hne)).2
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos (by norm_num) _), norm_freqToVec3R] at hj₀_ann
            have hsub : S_k ⊆ Finset.Icc j₀ (j₀ + 4) := by
              intro j hj
              rw [Finset.mem_Icc]
              refine ⟨Finset.min'_le S_k j hj, ?_⟩
              have hj_ann := P.support_annulus _ (Finset.mem_filter.mp hj).2
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos (by norm_num) _), norm_freqToVec3R] at hj_ann
              have hpow : (2 : ℝ) ^ (j - j₀) ≤ 4 := by
                have hfk : 0 < freqNorm k := freqNorm_pos_of_ne_zero hk0
                have hmul : (2 : ℝ) ^ (j - j₀) * ((2 : ℝ) ^ (-j) * freqNorm k) = (2 : ℝ) ^ (-j₀) * freqNorm k := by
                  rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 2; omega
                nlinarith [hj₀_ann.2, hj_ann.1]
              by_contra hgt; push Not at hgt
              have hge5 : (5 : ℤ) ≤ j - j₀ := by omega
              have h32 : (32 : ℝ) ≤ (2 : ℝ) ^ (j - j₀) := by
                calc (32 : ℝ) = (2 : ℝ) ^ (5 : ℤ) := by norm_num
                  _ ≤ (2 : ℝ) ^ (j - j₀) := zpow_le_zpow_right₀ (by norm_num) hge5
              linarith
            have := Finset.card_le_card hsub
            have hicc : (Finset.Icc j₀ (j₀ + 4)).card = 5 := by simp; omega
            omega
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS_k_card) (norm_nonneg _)
    have htsum_le : (∑' k : Freq, ∑ j ∈ S, if P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) ≠ 0 then ‖v.hat k‖ else 0) ≤
        5 * ‖v‖ := by
      change _ ≤ 5 * ∑' k : Freq, ‖v.hat k‖
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum hcard_le ?_ (v.summable_norm.mul_left 5)
      exact (v.summable_norm.mul_left 5).of_nonneg_of_le
        (fun k => Finset.sum_nonneg (fun j _ => by split_ifs <;> [exact norm_nonneg _; exact le_refl 0]))
        hcard_le
    linarith
  have hsm : Summable (dyadicAmp P v.toRawSolenoidalField) :=
    summable_of_sum_le (fun j => dyadicAmp_nonneg P v.toRawSolenoidalField j) hfin_le
  exact ⟨hsm, hsm.tsum_le_of_sum_le hfin_le⟩

private lemma besovXNorm_le_ten_wienerNorm (P : DyadicPartition) (X : SymmetricSeqNorm) (v : WienerField) :
    besovXNorm P X v.toRawSolenoidalField ≤ 10 * ‖v‖ := by
  obtain ⟨hsm, htsum⟩ := dyadicAmp_tsum_le_ten_wienerNorm P v
  have habs : Summable (fun j : ℤ => |dyadicAmp P v.toRawSolenoidalField j|) :=
    hsm.congr (fun j => (abs_of_nonneg (dyadicAmp_nonneg P v.toRawSolenoidalField j)).symm)
  have h1 := seqNormX_le_tsum X (dyadicAmp P v.toRawSolenoidalField) habs
  have h2 : ∑' j : ℤ, |dyadicAmp P v.toRawSolenoidalField j| = ∑' j : ℤ, dyadicAmp P v.toRawSolenoidalField j := by
    congr 1; funext j; exact abs_of_nonneg (dyadicAmp_nonneg P v.toRawSolenoidalField j)
  unfold besovXNorm; linarith

/-- Helper data for one `(k, e, n)` pulse component of a target family on `Λ`. -/
private structure PairTarget (Λ : Type*) [TopologicalSpace Λ] where
  k : Freq
  e : Vec3R
  n : Freq
  htrip : IsPulseTriple k e n
  α : Λ → ℝ
  β : Λ → ℝ
  hα : Continuous α
  hβ : Continuous β

private lemma mkPairPulseItem_hamp {Λ : Type*} [TopologicalSpace Λ]
    {X : SymmetricSeqNorm} {η M_all : ℝ} (hMall_pos : 0 < M_all)
    {z : ℤ →₀ ℝ} (hz_nn : ∀ j, 0 ≤ z j)
    (hz_X : X.norm z < η / (2 * Real.sqrt M_all + 1))
    (pt : PairTarget Λ)
    (hpt_bd : ∀ lam : Λ, (8 / (2 * Real.pi * freqNorm pt.k)) * (|pt.α lam| + |pt.β lam|) ≤ M_all)
    (j : ℤ) (lam : Λ) :
    |Real.sqrt M_all * z j| +
    |-(8 / (2 * Real.pi * freqNorm pt.k * Real.sqrt M_all)) * pt.β lam * z j| +
    |-(8 / (2 * Real.pi * freqNorm pt.k * Real.sqrt M_all)) * pt.α lam * z j| ≤ η := by
  have hK_pos : 0 < 2 * Real.pi * freqNorm pt.k :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (freqNorm_pos_of_ne_zero pt.htrip.1)
  have hsq_pos : 0 < Real.sqrt M_all := Real.sqrt_pos.mpr hMall_pos
  have hzj_nn : 0 ≤ z j := hz_nn j
  have ha_abs : |Real.sqrt M_all * z j| = Real.sqrt M_all * z j :=
    abs_of_nonneg (mul_nonneg hsq_pos.le hzj_nn)
  have hb_abs : |-(8 / (2 * Real.pi * freqNorm pt.k * Real.sqrt M_all)) * pt.β lam * z j| =
      (8 / (2 * Real.pi * freqNorm pt.k * Real.sqrt M_all)) * |pt.β lam| * z j := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_nonneg hzj_nn]
  have hc_abs : |-(8 / (2 * Real.pi * freqNorm pt.k * Real.sqrt M_all)) * pt.α lam * z j| =
      (8 / (2 * Real.pi * freqNorm pt.k * Real.sqrt M_all)) * |pt.α lam| * z j := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_nonneg hzj_nn]
  rw [ha_abs, hb_abs, hc_abs]
  have h2 : (8 / (2 * Real.pi * freqNorm pt.k * Real.sqrt M_all)) *
      (|pt.α lam| + |pt.β lam|) ≤ Real.sqrt M_all := by
    have hrew : (8 / (2 * Real.pi * freqNorm pt.k * Real.sqrt M_all)) * (|pt.α lam| + |pt.β lam|) =
        ((8 / (2 * Real.pi * freqNorm pt.k)) * (|pt.α lam| + |pt.β lam|)) / Real.sqrt M_all := by ring
    rw [hrew, div_le_iff₀ hsq_pos, Real.mul_self_sqrt hMall_pos.le]
    exact hpt_bd lam
  have hbc_le : (8 / (2 * Real.pi * freqNorm pt.k * Real.sqrt M_all)) * |pt.β lam| * z j +
      (8 / (2 * Real.pi * freqNorm pt.k * Real.sqrt M_all)) * |pt.α lam| * z j ≤
      Real.sqrt M_all * z j := by
    have h3 := mul_le_mul_of_nonneg_right h2 hzj_nn; linarith
  have hzj_le_X : z j ≤ X.norm z := by simpa [abs_of_nonneg hzj_nn] using abs_le_norm X z j
  have h2sq : 2 * Real.sqrt M_all * z j ≤ η := by
    calc 2 * Real.sqrt M_all * z j ≤ (2 * Real.sqrt M_all + 1) * X.norm z := by
          nlinarith [X.norm_nonneg z]
      _ ≤ (2 * Real.sqrt M_all + 1) * (η / (2 * Real.sqrt M_all + 1)) :=
          mul_le_mul_of_nonneg_left hz_X.le (by positivity)
      _ = η := mul_div_cancel₀ η (by positivity)
  linarith

/-- Package the flat pulse list `L_items` from `P_list` and unit-`ℓ²` small-`X` vector `z`,
proving both the exact summed pulse output identity and the Besov `ℬ_X` norm bound `< ε`
for any `> 16`-separated frequency assignment `Ns`. Keeping `P_list` and `z` as parameters
avoids unfolding large `flatMap` terms inside `steering_variant1_zero_mean_of`. -/
private lemma pulse_list_besov_and_sum
    (P : DyadicPartition) (X : SymmetricSeqNorm)
    {Λ : Type*} [TopologicalSpace Λ]
    {η M_all ε : ℝ} (hMall_pos : 0 < M_all) (hε : 0 < ε)
    (P_list : List (PairTarget Λ))
    (hMall_bd : ∀ (p : Fin P_list.length) (lam : Λ),
      let pt := P_list.get p
      (8 / (2 * Real.pi * freqNorm pt.k)) * (|pt.α lam| + |pt.β lam|) ≤ M_all)
    (z : ℤ →₀ ℝ) (hz_nn : ∀ j, 0 ≤ z j) (hz_l2 : ∑ j ∈ z.support, (z j) ^ 2 = 1)
    (hz_X_eta : X.norm z < η / (2 * Real.sqrt M_all + 1))
    (hz_X_eps : X.norm z < ε / (80 * Real.pi * Real.sqrt M_all * ((P_list.length : ℝ) + 1) + 1)) :
    ∃ L_items : List (PulseItem Λ η),
      (∀ (lam : Λ) (ℓ : Freq),
        (∑ r : Fin L_items.length,
          let it := L_items.get r
          pulseOutputField it.k it.e (it.a lam) (it.b lam) (it.c lam)
            it.htrip.1 it.htrip.2.2.1).hat ℓ =
        ∑ p : Fin P_list.length,
          let pt := P_list.get p
          ((if ℓ = pt.k then
              (((pt.α lam : ℂ) + Complex.I * (pt.β lam : ℂ)) • realToVec3C pt.e) else 0) +
           (if ℓ = -pt.k then
              (((pt.α lam : ℂ) - Complex.I * (pt.β lam : ℂ)) • realToVec3C pt.e) else 0))) ∧
      (∀ (Ns : Fin L_items.length → ℕ) (hNs_pos : ∀ r, 0 < Ns r),
        (∀ r, 2 ≤ (Ns r : ℝ) * freqNorm (L_items.get r).n) →
        (∀ r, 2 * freqNorm (L_items.get r).k ≤ (Ns r : ℝ) * freqNorm (L_items.get r).n) →
        (∀ r₁ r₂ : Fin L_items.length, r₁ < r₂ →
          16 * ((Ns r₂ : ℝ) * freqNorm (L_items.get r₂).n) < (Ns r₁ : ℝ) * freqNorm (L_items.get r₁).n) →
        ∀ lam : Λ,
          besovXNorm P X (steerFinSum Finset.univ (fun r : Fin L_items.length =>
            let it := L_items.get r
            pulseDataSmoothField it.k it.n it.e (Ns r)
              (it.a lam) (it.b lam) (it.c lam)
              it.htrip (hNs_pos r))).toRawSolenoidalField < ε) := by
  classical
  let zList : List ℤ := z.support.toList
  have hzList_nodup : zList.Nodup := Finset.nodup_toList z.support
  let mkItem (p : Fin P_list.length) (j : ℤ) : PulseItem Λ η :=
    let pt := P_list.get p
    { k := pt.k
      e := pt.e
      n := pt.n
      htrip := pt.htrip
      a := fun _ => Real.sqrt M_all * z j
      b := fun lam => -(8 / (2 * Real.pi * freqNorm pt.k * Real.sqrt M_all)) * pt.β lam * z j
      c := fun lam => -(8 / (2 * Real.pi * freqNorm pt.k * Real.sqrt M_all)) * pt.α lam * z j
      ha := continuous_const
      hb := (continuous_const.mul pt.hβ).mul continuous_const
      hc := (continuous_const.mul pt.hα).mul continuous_const
      hamp := fun lam => mkPairPulseItem_hamp hMall_pos hz_nn hz_X_eta pt (hMall_bd p) j lam }
  let idxList : List (Fin P_list.length × Fin zList.length) :=
    (List.finRange P_list.length).flatMap (fun p => (List.finRange zList.length).map (fun i => (p, i)))
  let L_items : List (PulseItem Λ η) := idxList.map (fun pi => mkItem pi.1 (zList.get pi.2))
  have hidx_len : L_items.length = P_list.length * zList.length := by
    simp [L_items, idxList, List.length_flatMap]
  let posOf (p : Fin P_list.length) (i : Fin zList.length) : Fin L_items.length :=
    ⟨p.1 * zList.length + i.1, by
      rw [hidx_len]
      have h1 : p.1 * zList.length + i.1 < p.1 * zList.length + zList.length := Nat.add_lt_add_left i.2 _
      have h2 : (p.1 + 1) * zList.length ≤ P_list.length * zList.length := Nat.mul_le_mul_right _ p.2
      linarith⟩
  have hidx_get : ∀ (p : Fin P_list.length) (i : Fin zList.length),
      L_items.get (posOf p i) = mkItem p (zList.get i) := by
    intro p i
    have hlen_idx : idxList.length = L_items.length := by simp [L_items]
    have hlt_idx : (posOf p i).1 < idxList.length := by rw [hlen_idx]; exact (posOf p i).2
    have hget_idx : idxList.get ⟨(posOf p i).1, hlt_idx⟩ = (p, i) := by
      dsimp [idxList, posOf]
      have hfl : ∀ (A : List (Fin P_list.length)),
          (A.flatMap (fun q => (List.finRange zList.length).map (fun j => (q, j)))).length =
            A.length * zList.length := fun A => by
        induction A with
        | nil => simp
        | cons a t ih => simp [ih]; ring
      have hget : ∀ (A : List (Fin P_list.length)) (a_idx : ℕ) (ha : a_idx < A.length) (b_idx : ℕ) (hb : b_idx < zList.length),
          (A.flatMap (fun q => (List.finRange zList.length).map (fun j => (q, j))))[a_idx * zList.length + b_idx]'(by
            rw [hfl]
            have h1 : a_idx * zList.length + b_idx < a_idx * zList.length + zList.length := Nat.add_lt_add_left hb _
            have h2 : (a_idx + 1) * zList.length ≤ A.length * zList.length := Nat.mul_le_mul_right _ ha
            linarith) = (A[a_idx]'ha, ⟨b_idx, hb⟩) := by
        intro A
        induction A with
        | nil => intro _ ha; exact absurd ha (Nat.not_lt_zero _)
        | cons a t ih =>
          intro a_idx ha b_idx hb
          cases a_idx with
          | zero =>
            simp only [List.flatMap_cons, zero_mul, zero_add]
            rw [List.getElem_append_left (by simp [hb])]; simp
          | succ k =>
            simp only [List.flatMap_cons, Nat.succ_mul]
            have hlen : ((List.finRange zList.length).map (fun j => (a, j))).length = zList.length := by simp
            rw [List.getElem_append_right (by omega)]
            have heq : k * zList.length + zList.length + b_idx - ((List.finRange zList.length).map (fun j => (a, j))).length =
                k * zList.length + b_idx := by rw [hlen]; omega
            simp only [heq]
            exact ih k (Nat.lt_of_succ_lt_succ ha) b_idx hb
      have := hget (List.finRange P_list.length) p.1 (by simp) i.1 i.2
      simpa using this
    rw [List.get_eq_getElem]
    simp only [L_items, List.getElem_map]
    have hge : idxList[(posOf p i).1]'hlt_idx = (p, i) := by
      simpa [List.get_eq_getElem] using hget_idx
    rw [hge]
  have hsum_bij_pos : ∀ {M : Type} [AddCommMonoid M] (f : Fin L_items.length → M),
      ∑ r : Fin L_items.length, f r = ∑ p : Fin P_list.length, ∑ i : Fin zList.length, f (posOf p i) := by
    intro M _ f
    symm
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun (pi : Fin P_list.length × Fin zList.length) _ => posOf pi.1 pi.2)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro ⟨p₁, i₁⟩ _ ⟨p₂, i₂⟩ _ heq
      have hv := congrArg Fin.val heq; dsimp [posOf] at hv
      have hzpos : 0 < zList.length := by omega
      have hp_eq : p₁.1 = p₂.1 := by
        have hv' : zList.length * p₁.1 + i₁.1 = zList.length * p₂.1 + i₂.1 := by linarith
        have hdiv := congrArg (fun n => n / zList.length) hv'
        simp only [Nat.mul_add_div hzpos, Nat.div_eq_of_lt i₁.2, Nat.div_eq_of_lt i₂.2, add_zero] at hdiv
        exact hdiv
      have hi_eq : i₁.1 = i₂.1 := by rw [hp_eq] at hv; omega
      exact Prod.ext (Fin.ext hp_eq) (Fin.ext hi_eq)
    · intro r _
      have hzpos : 0 < zList.length := by
        by_contra h0; push Not at h0
        have hz0 : zList.length = 0 := Nat.le_zero.mp h0
        have hL0 : L_items.length = 0 := by rw [hidx_len, hz0, mul_zero]
        exact absurd r.2 (by omega)
      have hq_lt : r.1 / zList.length < P_list.length := by
        rw [Nat.div_lt_iff_lt_mul hzpos]; rw [← hidx_len]; exact r.2
      refine ⟨(⟨r.1 / zList.length, hq_lt⟩, ⟨r.1 % zList.length, Nat.mod_lt _ hzpos⟩),
        Finset.mem_univ _, ?_⟩
      apply Fin.ext; dsimp [posOf]; rw [mul_comm]; exact Nat.div_add_mod r.1 zList.length
  refine ⟨L_items, ?_, ?_⟩
  · intro lam ℓ
    have hhat_sum : ∀ {ι : Type} (S : Finset ι) (f : ι → WienerField),
        (∑ i ∈ S, f i).hat ℓ = ∑ i ∈ S, (f i).hat ℓ := by
      intro ι S f; induction S using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change (f a).hat ℓ + (∑ i ∈ s, f i).hat ℓ = _; rw [ih]
    have h1 := hhat_sum Finset.univ (fun r : Fin L_items.length =>
      let it := L_items.get r
      pulseOutputField it.k it.e (it.a lam) (it.b lam) (it.c lam) it.htrip.1 it.htrip.2.2.1)
    rw [h1, hsum_bij_pos (M := Vec3C)]
    apply Finset.sum_congr rfl; intro p _
    set pt := P_list.get p
    have hK_pos : 0 < 2 * Real.pi * freqNorm pt.k :=
      mul_pos (mul_pos (by norm_num) Real.pi_pos) (freqNorm_pos_of_ne_zero pt.htrip.1)
    have hsq_pos : 0 < Real.sqrt M_all := Real.sqrt_pos.mpr hMall_pos
    have hterm : ∀ i : Fin zList.length,
        (let it := L_items.get (posOf p i)
         pulseOutputField it.k it.e (it.a lam) (it.b lam) (it.c lam) it.htrip.1 it.htrip.2.2.1).hat ℓ =
        (((z (zList.get i)) ^ 2 : ℝ) : ℂ) •
          ((if ℓ = pt.k then
            (((pt.α lam : ℂ) + Complex.I * (pt.β lam : ℂ)) • realToVec3C pt.e) else 0) +
           (if ℓ = -pt.k then
            (((pt.α lam : ℂ) - Complex.I * (pt.β lam : ℂ)) • realToVec3C pt.e) else 0)) := by
      intro i
      rw [hidx_get p i]
      set zv := z (zList.get i)
      change pulseOutputHat pt.k pt.e
        (Real.sqrt M_all * zv)
        (-(8 / (2 * Real.pi * freqNorm pt.k * Real.sqrt M_all)) * pt.β lam * zv)
        (-(8 / (2 * Real.pi * freqNorm pt.k * Real.sqrt M_all)) * pt.α lam * zv) ℓ = _
      unfold pulseOutputHat
      dsimp only
      have hfn_ne : ((freqNorm pt.k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (freqNorm_pos_of_ne_zero pt.htrip.1).ne'
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      have hsq_ne : ((Real.sqrt M_all : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsq_pos.ne'
      have hpos_eq :
          ((2 * Real.pi * freqNorm pt.k * (Real.sqrt M_all * zv) / 8 : ℝ) : ℂ) •
            ((-((-(8 / (2 * Real.pi * freqNorm pt.k * Real.sqrt M_all)) * pt.α lam * zv : ℝ) : ℂ) -
              Complex.I * ((-(8 / (2 * Real.pi * freqNorm pt.k * Real.sqrt M_all)) * pt.β lam * zv : ℝ) : ℂ)) •
                realToVec3C pt.e) =
          ((zv ^ 2 : ℝ) : ℂ) • (((pt.α lam : ℂ) + Complex.I * (pt.β lam : ℂ)) • realToVec3C pt.e) := by
        rw [smul_smul, smul_smul]; congr 1
        push_cast; field_simp [hfn_ne, hpi_ne, hsq_ne]; ring
      have hneg_eq :
          ((2 * Real.pi * freqNorm pt.k * (Real.sqrt M_all * zv) / 8 : ℝ) : ℂ) •
            ((-((-(8 / (2 * Real.pi * freqNorm pt.k * Real.sqrt M_all)) * pt.α lam * zv : ℝ) : ℂ) +
              Complex.I * ((-(8 / (2 * Real.pi * freqNorm pt.k * Real.sqrt M_all)) * pt.β lam * zv : ℝ) : ℂ)) •
                realToVec3C pt.e) =
          ((zv ^ 2 : ℝ) : ℂ) • (((pt.α lam : ℂ) - Complex.I * (pt.β lam : ℂ)) • realToVec3C pt.e) := by
        rw [smul_smul, smul_smul]; congr 1
        push_cast; field_simp [hfn_ne, hpi_ne, hsq_ne]; ring
      rw [smul_add]
      have hite1 : ∀ (Q : Prop) [Decidable Q] (c : ℂ) (v : Vec3C),
          c • (if Q then v else 0) = if Q then c • v else 0 := fun Q _ c v => by split_ifs <;> simp
      rw [hite1, hite1, hpos_eq, hneg_eq]
    simp_rw [hterm, ← Finset.sum_smul]
    have hz_sum1 : (∑ i : Fin zList.length, (((z (zList.get i)) ^ 2 : ℝ) : ℂ)) = 1 := by
      have hreal : ∑ i : Fin zList.length, (z (zList.get i)) ^ 2 = 1 := by
        have hbij_z : ∑ i : Fin zList.length, (z (zList.get i)) ^ 2 = ∑ j ∈ z.support, (z j) ^ 2 := by
          refine Finset.sum_bij (fun (i : Fin zList.length) _ => zList.get i)
            (fun i _ => (Finset.mem_toList).mp (List.get_mem zList i)) ?_ ?_ (fun _ _ => rfl)
          · intro i₁ _ i₂ _ h
            exact List.Nodup.get_inj_iff hzList_nodup |>.mp h
          · intro j hj
            have hmem : j ∈ zList := (Finset.mem_toList).mpr hj
            obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hmem
            exact ⟨i, Finset.mem_univ i, rfl⟩
        rw [hbij_z, hz_l2]
      rw [← Complex.ofReal_sum, hreal, Complex.ofReal_one]
    rw [hz_sum1, one_smul]
  · intro Ns hNs_pos hR_ge2 hR_Nk hNs_sep lam
    let pulseSm (r : Fin L_items.length) : SmoothField :=
      let it := L_items.get r
      pulseDataSmoothField it.k it.n it.e (Ns r) (it.a lam) (it.b lam) (it.c lam) it.htrip (hNs_pos r)
    let h_tot_sm : SmoothField := steerFinSum Finset.univ pulseSm
    change seqNormX X (dyadicAmp P h_tot_sm.toRawSolenoidalField) < ε
    let R_of (r : Fin L_items.length) : ℝ := (Ns r : ℝ) * freqNorm (L_items.get r).n
    let ampOf (r : Fin L_items.length) : ℝ :=
      let it := L_items.get r
      8 * Real.pi * (|it.a lam| + |it.b lam| + |it.c lam|)
    have hamp_nn : ∀ r : Fin L_items.length, 0 ≤ ampOf r := fun r => by dsimp [ampOf]; positivity
    have hR_disj : ∀ r₁ r₂ : Fin L_items.length, r₁ ≠ r₂ →
        Disjoint (pulseBlocks (R_of r₁)) (pulseBlocks (R_of r₂)) := by
      intro r₁ r₂ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (pulseBlocks_disjoint (hNs_sep r₁ r₂ hlt)).symm
      · exact pulseBlocks_disjoint (hNs_sep r₂ r₁ hgt)
    have hamp_le : ∀ j : ℤ,
        dyadicAmp P h_tot_sm.toRawSolenoidalField j ≤
          ∑ r : Fin L_items.length, if j ∈ pulseBlocks (R_of r) then ampOf r else 0 := by
      intro j
      by_cases hex : ∃ r : Fin L_items.length, j ∈ pulseBlocks (R_of r)
      · obtain ⟨r₀, hr₀⟩ := hex
        have hblock_eq : ∀ ℓ : Freq, dyadicBlockHat P j h_tot_sm.toRawSolenoidalField ℓ =
            dyadicBlockHat P j (pulseSm r₀).toRawSolenoidalField ℓ := by
          intro ℓ; unfold dyadicBlockHat
          change (P.φ ((2 : ℝ) ^ (-j) • freqToVec3R ℓ) : ℂ) • (∑ r : Fin L_items.length, (pulseSm r).hat ℓ) = _
          rw [Finset.smul_sum, Finset.sum_eq_single r₀]
          · intro r _ hne
            have hnot : j ∉ pulseBlocks (R_of r) := Finset.disjoint_left.mp (hR_disj r₀ r hne.symm) hr₀
            let it := L_items.get r
            exact (dyadicAmp_pulseData_bound P it.k it.n it.e (Ns r)
              (it.a lam) (it.b lam) (it.c lam) it.htrip (hNs_pos r) (hR_ge2 r) (hR_Nk r) j).1 hnot ℓ
          · intro h; exact absurd (Finset.mem_univ r₀) h
        have hdyad_eq : dyadicAmp P h_tot_sm.toRawSolenoidalField j =
            dyadicAmp P (pulseSm r₀).toRawSolenoidalField j := by
          unfold dyadicAmp evalDyadicBlock; simp_rw [hblock_eq]
        rw [hdyad_eq]
        let it0 := L_items.get r₀
        have hb0 : dyadicAmp P (pulseSm r₀).toRawSolenoidalField j ≤ ampOf r₀ :=
          (dyadicAmp_pulseData_bound P it0.k it0.n it0.e (Ns r₀)
            (it0.a lam) (it0.b lam) (it0.c lam) it0.htrip (hNs_pos r₀) (hR_ge2 r₀) (hR_Nk r₀) j).2 hr₀
        have hsingle : (if j ∈ pulseBlocks (R_of r₀) then ampOf r₀ else 0) ≤
            ∑ r : Fin L_items.length, if j ∈ pulseBlocks (R_of r) then ampOf r else 0 :=
          Finset.single_le_sum (f := fun r : Fin L_items.length => if j ∈ pulseBlocks (R_of r) then ampOf r else 0)
            (fun r _ => by split_ifs; exact hamp_nn r; exact le_refl 0) (Finset.mem_univ r₀)
        rw [if_pos hr₀] at hsingle
        exact hb0.trans hsingle
      · push Not at hex
        have hblock0 : ∀ ℓ : Freq, dyadicBlockHat P j h_tot_sm.toRawSolenoidalField ℓ = 0 := by
          intro ℓ; unfold dyadicBlockHat
          change (P.φ ((2 : ℝ) ^ (-j) • freqToVec3R ℓ) : ℂ) • (∑ r : Fin L_items.length, (pulseSm r).hat ℓ) = 0
          rw [Finset.smul_sum]
          exact Finset.sum_eq_zero (fun r _ => by
            let it := L_items.get r
            exact (dyadicAmp_pulseData_bound P it.k it.n it.e (Ns r)
              (it.a lam) (it.b lam) (it.c lam) it.htrip (hNs_pos r) (hR_ge2 r) (hR_Nk r) j).1 (hex r) ℓ)
        have hdyad0 : dyadicAmp P h_tot_sm.toRawSolenoidalField j = 0 := by
          unfold dyadicAmp evalDyadicBlock; simp_rw [hblock0]; simp
        rw [hdyad0]
        exact Finset.sum_nonneg (fun r _ => by split_ifs; exact hamp_nn r; exact le_refl 0)
    let B_p (p : Fin P_list.length) (k_z : ℤ) : Finset ℤ :=
      if h : k_z ∈ z.support then
        pulseBlocks (R_of (posOf p ⟨zList.idxOf k_z, List.idxOf_lt_length_iff.mpr ((Finset.mem_toList).mpr h)⟩))
      else ∅
    have hidxOf_get : ∀ (k_z : ℤ) (hk : k_z ∈ z.support),
        zList.get ⟨zList.idxOf k_z, List.idxOf_lt_length_iff.mpr ((Finset.mem_toList).mpr hk)⟩ = k_z :=
      fun k_z hk => by
        rw [List.get_eq_getElem]
        exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((Finset.mem_toList).mpr hk))
    have hposOf_inj : ∀ p : Fin P_list.length, Function.Injective (posOf p) := by
      intro p i₁ i₂ h; have hv := congrArg Fin.val h; dsimp [posOf] at hv; exact Fin.ext (by omega)
    let d_p (p : Fin P_list.length) : ℤ →₀ ℝ :=
      Finsupp.onFinset (z.support.biUnion (B_p p))
        (fun j => ∑ i : Fin zList.length,
          if j ∈ pulseBlocks (R_of (posOf p i)) then ampOf (posOf p i) else 0)
        (fun j hj => by
          by_contra hnot; apply hj
          apply Finset.sum_eq_zero; intro i _
          have hi_mem : zList.get i ∈ z.support := (Finset.mem_toList).mp (List.get_mem zList i)
          have hidx_eq : zList.idxOf (zList.get i) = i.1 := by
            rw [List.get_eq_getElem]; exact List.Nodup.idxOf_getElem hzList_nodup i.1 i.2
          have hBp : B_p p (zList.get i) = pulseBlocks (R_of (posOf p i)) := by
            have h1 : B_p p (zList.get i) =
                pulseBlocks (R_of (posOf p ⟨zList.idxOf (zList.get i),
                  List.idxOf_lt_length_iff.mpr ((Finset.mem_toList).mpr hi_mem)⟩)) :=
              dif_pos hi_mem
            rw [h1]; congr 3; exact Fin.ext hidx_eq
          have hnot_i : j ∉ pulseBlocks (R_of (posOf p i)) := fun hm =>
            hnot (Finset.mem_biUnion.mpr ⟨zList.get i, hi_mem, hBp.symm ▸ hm⟩)
          simp [hnot_i])
    have hdp_norm : ∀ p : Fin P_list.length,
        X.norm (d_p p) ≤ 80 * Real.pi * Real.sqrt M_all * X.norm z := by
      intro p
      have hblk := block_padding_bound X (z := z) (d := d_p p) (B := B_p p) (K_blk := 5)
        (C := 16 * Real.pi * Real.sqrt M_all) (by positivity)
        (by
          intro k₁ hk₁ k₂ hk₂ hne
          dsimp [B_p]; rw [dif_pos hk₁, dif_pos hk₂]
          apply hR_disj; intro heq
          have hi := hposOf_inj p heq
          have h1 := hidxOf_get k₁ hk₁; have h2 := hidxOf_get k₂ hk₂
          have hidx_eq : zList.idxOf k₁ = zList.idxOf k₂ := congrArg Fin.val hi
          have hfin_eq : (⟨zList.idxOf k₁, List.idxOf_lt_length_iff.mpr ((Finset.mem_toList).mpr hk₁)⟩ : Fin zList.length) =
              ⟨zList.idxOf k₂, List.idxOf_lt_length_iff.mpr ((Finset.mem_toList).mpr hk₂)⟩ := Fin.ext hidx_eq
          have : k₁ = k₂ := by rw [← h1, ← h2, hfin_eq]
          exact hne this)
        (by
          intro k₁ hk₁; dsimp [B_p]; rw [dif_pos hk₁]
          exact pulseBlocks_card_le _ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (hR_ge2 _)))
        (fun j hj => by
          exact Finsupp.mem_support_iff.mp hj |> fun h => by
            by_contra hnot; apply h
            change (∑ i : Fin zList.length, _) = 0
            apply Finset.sum_eq_zero; intro i _
            have hi_mem : zList.get i ∈ z.support := (Finset.mem_toList).mp (List.get_mem zList i)
            have hidx_eq : zList.idxOf (zList.get i) = i.1 := by
              rw [List.get_eq_getElem]; exact List.Nodup.idxOf_getElem hzList_nodup i.1 i.2
            have hBp : B_p p (zList.get i) = pulseBlocks (R_of (posOf p i)) := by
              have h1 : B_p p (zList.get i) =
                  pulseBlocks (R_of (posOf p ⟨zList.idxOf (zList.get i),
                    List.idxOf_lt_length_iff.mpr ((Finset.mem_toList).mpr hi_mem)⟩)) :=
                dif_pos hi_mem
              rw [h1]; congr 3; exact Fin.ext hidx_eq
            have hnot_i : j ∉ pulseBlocks (R_of (posOf p i)) := fun hm =>
              hnot (Finset.mem_biUnion.mpr ⟨zList.get i, hi_mem, hBp.symm ▸ hm⟩)
            simp [hnot_i])
        (by
          intro k₁ hk₁ j hj
          let i₀ : Fin zList.length :=
            ⟨zList.idxOf k₁, List.idxOf_lt_length_iff.mpr ((Finset.mem_toList).mpr hk₁)⟩
          have hj0 : j ∈ pulseBlocks (R_of (posOf p i₀)) := by
            dsimp [B_p] at hj; rw [dif_pos hk₁] at hj; exact hj
          have hdp_val : d_p p j = ampOf (posOf p i₀) := by
            change (∑ i : Fin zList.length, _) = _
            rw [Finset.sum_eq_single i₀]
            · simp [hj0]
            · intro i _ hne
              have hdisj := hR_disj (posOf p i₀) (posOf p i) (fun h => hne (hposOf_inj p h).symm)
              have hnot : j ∉ pulseBlocks (R_of (posOf p i)) := Finset.disjoint_left.mp hdisj hj0
              simp [hnot]
            · intro h; exact absurd (Finset.mem_univ i₀) h
          rw [hdp_val, abs_of_nonneg (hamp_nn _)]
          have hamp_eq : ampOf (posOf p i₀) =
              8 * Real.pi * (|(mkItem p k₁).a lam| + |(mkItem p k₁).b lam| + |(mkItem p k₁).c lam|) := by
            change 8 * Real.pi * (|(L_items.get (posOf p i₀)).a lam| + |(L_items.get (posOf p i₀)).b lam| + |(L_items.get (posOf p i₀)).c lam|) = _
            rw [hidx_get p i₀, hidxOf_get k₁ hk₁]
          rw [hamp_eq]
          set pt := P_list.get p
          have hK_pos : 0 < 2 * Real.pi * freqNorm pt.k :=
            mul_pos (mul_pos (by norm_num) Real.pi_pos) (freqNorm_pos_of_ne_zero pt.htrip.1)
          have hsq_pos : 0 < Real.sqrt M_all := Real.sqrt_pos.mpr hMall_pos
          have hzk_nn : 0 ≤ z k₁ := hz_nn k₁
          have hamp_le2 : |(mkItem p k₁).a lam| + |(mkItem p k₁).b lam| + |(mkItem p k₁).c lam| ≤
              2 * Real.sqrt M_all * z k₁ := by
            change |Real.sqrt M_all * z k₁| +
                |-(8 / (2 * Real.pi * freqNorm pt.k * Real.sqrt M_all)) * pt.β lam * z k₁| +
                |-(8 / (2 * Real.pi * freqNorm pt.k * Real.sqrt M_all)) * pt.α lam * z k₁| ≤
              2 * Real.sqrt M_all * z k₁
            rw [abs_of_nonneg (mul_nonneg hsq_pos.le hzk_nn),
              abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 8 / (2 * Real.pi * freqNorm pt.k * Real.sqrt M_all)),
              abs_of_nonneg hzk_nn,
              abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 8 / (2 * Real.pi * freqNorm pt.k * Real.sqrt M_all)),
              abs_of_nonneg hzk_nn]
            have h1 := hMall_bd p lam
            have h2 : (8 / (2 * Real.pi * freqNorm pt.k * Real.sqrt M_all)) *
                (|pt.α lam| + |pt.β lam|) ≤ Real.sqrt M_all := by
              have hrew : (8 / (2 * Real.pi * freqNorm pt.k * Real.sqrt M_all)) *
                  (|pt.α lam| + |pt.β lam|) =
                  ((8 / (2 * Real.pi * freqNorm pt.k)) * (|pt.α lam| + |pt.β lam|)) /
                    Real.sqrt M_all := by ring
              rw [hrew, div_le_iff₀ hsq_pos, Real.mul_self_sqrt hMall_pos.le]; exact h1
            have h3 := mul_le_mul_of_nonneg_right h2 hzk_nn
            linarith
          rw [abs_of_nonneg hzk_nn]; nlinarith [Real.pi_pos])
      calc X.norm (d_p p) ≤ (5 : ℝ) * (16 * Real.pi * Real.sqrt M_all) * X.norm z := by simpa using hblk
        _ = 80 * Real.pi * Real.sqrt M_all * X.norm z := by ring
    let d_all : ℤ →₀ ℝ := ∑ p : Fin P_list.length, d_p p
    have hpt_all : ∀ j : ℤ, dyadicAmp P h_tot_sm.toRawSolenoidalField j ≤ d_all j := by
      intro j; refine (hamp_le j).trans (le_of_eq ?_)
      simp only [d_all, Finsupp.finsetSum_apply]
      exact hsum_bij_pos (M := ℝ) (fun r => if j ∈ pulseBlocks (R_of r) then ampOf r else 0)
    have hnorm_sum_le : ∀ {ι : Type} (S : Finset ι) (f : ι → ℤ →₀ ℝ),
        X.norm (∑ i ∈ S, f i) ≤ ∑ i ∈ S, X.norm (f i) := by
      intro ι S f; induction S using Finset.induction_on with
      | empty => simp [(X.norm_eq_zero_iff 0).mpr rfl]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        linarith [X.norm_add_le (f a) (∑ x ∈ s, f x), ih]
    have hseq_le : seqNormX X (dyadicAmp P h_tot_sm.toRawSolenoidalField) ≤ X.norm d_all := by
      rw [← seqNormX_of_finsupp X d_all]; unfold seqNormX
      have hbdd : BddAbove (Set.range (fun N : ℕ => X.norm (truncZ N (fun j => d_all j)))) := by
        refine ⟨X.norm d_all, ?_⟩; rintro _ ⟨N, rfl⟩
        exact X.norm_mono_abs _ _ (fun j => by rw [truncZ_apply]; split_ifs <;> simp)
      refine ciSup_le (fun N => ?_)
      have hmono : X.norm (truncZ N (dyadicAmp P h_tot_sm.toRawSolenoidalField)) ≤
          X.norm (truncZ N (fun j => d_all j)) := by
        apply X.norm_mono_abs; intro j; rw [truncZ_apply, truncZ_apply]
        split_ifs
        · rw [abs_of_nonneg (dyadicAmp_nonneg P _ j),
            abs_of_nonneg ((dyadicAmp_nonneg P _ j).trans (hpt_all j))]
          exact hpt_all j
        · simp
      exact hmono.trans (le_ciSup hbdd N)
    calc seqNormX X (dyadicAmp P h_tot_sm.toRawSolenoidalField)
        ≤ X.norm d_all := hseq_le
      _ ≤ ∑ p : Fin P_list.length, X.norm (d_p p) := by
          dsimp [d_all]; exact hnorm_sum_le Finset.univ d_p
      _ ≤ ∑ _p : Fin P_list.length, (80 * Real.pi * Real.sqrt M_all * X.norm z) :=
          Finset.sum_le_sum (fun p _ => hdp_norm p)
      _ = (P_list.length : ℝ) * (80 * Real.pi * Real.sqrt M_all * X.norm z) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ < ε := by
          have hprod : (80 * Real.pi * Real.sqrt M_all * ((P_list.length : ℝ) + 1) + 1) * X.norm z < ε := by
            calc _ < (80 * Real.pi * Real.sqrt M_all * ((P_list.length : ℝ) + 1) + 1) *
                    (ε / (80 * Real.pi * Real.sqrt M_all * ((P_list.length : ℝ) + 1) + 1)) :=
                  mul_lt_mul_of_pos_left hz_X_eps (by positivity)
              _ = ε := mul_div_cancel₀ ε (by positivity)
          have hnnX := X.norm_nonneg z
          nlinarith [Real.pi_pos, Real.sqrt_nonneg M_all]

private lemma steering_variant1_zero_mean_of
    (hPulse : PulseLemmaProp)
    (P : DyadicPartition) (X : SymmetricSeqNorm) (hX : ¬ ControlsL2 X)
    (b : SmoothField)
    {Λ : Type*} [MetricSpace Λ] [CompactSpace Λ]
    (V : Λ → SmoothField) (hV : IsSmoothContinuous V)
    (ε δ τ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hτ : 0 < τ)
    (F : Finset Freq) :
    ∃ (s : ℝ) (S_supp : Finset Freq) (u0 : Λ → SmoothField),
      0 < s ∧ s < τ ∧ Disjoint S_supp F ∧ IsSmoothContinuous u0 ∧
      ∀ lam : Λ,
        ENNReal.ofReal s < lifespan (u0 lam) ∧
        MatchesOn F (u0 lam).toRawSolenoidalField b.toRawSolenoidalField ∧
        (∀ k : Freq, (u0 lam).hat k ≠ b.hat k → k ∈ S_supp) ∧
        besovXDist P X (u0 lam).toRawSolenoidalField b.toRawSolenoidalField < ε ∧
        ∃ u : ℝ → SmoothField, IsSmoothSolOn (u0 lam) s u ∧
          h1Dist (u s).toRawSolenoidalField (V lam).toRawSolenoidalField < δ := by
  classical
  obtain ⟨η, hη, hpulse⟩ := hPulse
  -- Step 1: Short smoothing step `σ ∈ (0, τ / 2)` and `A`-radius `ρ > 0`
  obtain ⟨σ, ρ, hσ_pos, hσ_lt, hρ_pos, hsmooth_step⟩ := short_smoothing_step hV hδ hτ
  -- Step 2: Uniform Fourier truncation of `W(lam) = V(lam) - b` to error `ρ / 2` in `A`
  let W : Λ → SmoothField := fun lam => steerSub (V lam) b
  have hW_cont : IsSmoothContinuous W := by
    have hneg_b : IsSmoothContinuous (fun _ : Λ => steerSub steerZero b) := isSmoothContinuous_const _
    have heq : W = fun lam => steerAdd (V lam) (steerSub steerZero b) := by
      funext lam; apply SmoothField.ext; intro k
      change (V lam).hat k - b.hat k = (V lam).hat k + (0 - b.hat k); abel
    rw [heq]; exact isSmoothContinuous_steerAdd hV hneg_b
  obtain ⟨R_trunc, _, htrunc_err⟩ := exists_uniform_fourier_trunc hW_cont (by linarith : 0 < ρ / 2) F
  -- Step 3: Decompose each positive mode `k ∈ boxPos R_trunc` into two pulse-triple pairs
  have hcoords : ∀ k : {k : Freq // k ∈ boxPos R_trunc},
      ∃ (e₁ e₂ : Vec3R) (n₁ n₂ : Freq) (c₁ c₂ : Vec3R → ℝ),
        IsPulseTriple k.1 e₁ n₁ ∧ IsPulseTriple k.1 e₂ n₂ ∧
        Continuous c₁ ∧ Continuous c₂ ∧
        ∀ v : Vec3R, kDotVecR k.1 v = 0 → v = c₁ v • e₁ + c₂ v • e₂ := by
    intro ⟨k, hk⟩
    have hne : k ≠ 0 := by
      have hpos : isLexPos k = true := (Finset.mem_filter.mp hk).2
      intro h0; subst h0; rw [isLexPos_zero] at hpos; cases hpos
    exact exists_continuous_pulse_coords hne
  choose e1_of e2_of n1_of n2_of c1_of c2_of ht1_of ht2_of hc1_of hc2_of hspan_of using hcoords
  have hW_hat_cont : ∀ k : Freq, Continuous (fun lam : Λ => (W lam).hat k) := by
    intro k
    have hcontW := continuous_toWienerField_of_isSmoothContinuous hW_cont
    rw [continuous_iff_continuousAt]; intro lam₀
    rw [ContinuousAt, Metric.tendsto_nhds]; intro r hr
    have hU := Metric.tendsto_nhds.mp (hcontW.continuousAt (x := lam₀)) r hr
    refine Filter.mem_of_superset hU (fun lam hlam => ?_)
    change dist ((W lam).hat k) ((W lam₀).hat k) < r
    rw [dist_eq_norm]
    have h1 : ‖(W lam).hat k - (W lam₀).hat k‖ ≤ wienerNorm ((W lam).toWienerField - (W lam₀).toWienerField) :=
      norm_hat_le_wienerNorm ((W lam).toWienerField - (W lam₀).toWienerField) k
    have hlam' : dist (W lam).toWienerField (W lam₀).toWienerField < r := hlam
    rw [WienerField.dist_eq, wienerDist_eq_norm_sub] at hlam'
    linarith
  let reVec : Vec3C → Vec3R := fun v => WithLp.toLp 2 (fun i => (v i).re)
  let imVec : Vec3C → Vec3R := fun v => WithLp.toLp 2 (fun i => (v i).im)
  have hre_cont : Continuous reVec := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
    exact continuous_pi (fun i => Complex.continuous_re.comp ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℂ) i)))
  have him_cont : Continuous imVec := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
    exact continuous_pi (fun i => Complex.continuous_im.comp ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℂ) i)))
  -- Build the list `P_list : List (PairTarget Λ)` of all `(k, e_s, n_s, α, β)` targets
  let posList : List {k : Freq // k ∈ boxPos R_trunc} := (boxPos R_trunc).attach.toList
  let mkPair1 : {k : Freq // k ∈ boxPos R_trunc} → PairTarget Λ := fun k => {
    k := k.1, e := e1_of k, n := n1_of k, htrip := ht1_of k
    α := fun lam => c1_of k (reVec ((W lam).hat k.1))
    β := fun lam => c1_of k (imVec ((W lam).hat k.1))
    hα := (hc1_of k).comp (hre_cont.comp (hW_hat_cont k.1))
    hβ := (hc1_of k).comp (him_cont.comp (hW_hat_cont k.1))
  }
  let mkPair2 : {k : Freq // k ∈ boxPos R_trunc} → PairTarget Λ := fun k => {
    k := k.1, e := e2_of k, n := n2_of k, htrip := ht2_of k
    α := fun lam => c2_of k (reVec ((W lam).hat k.1))
    β := fun lam => c2_of k (imVec ((W lam).hat k.1))
    hα := (hc2_of k).comp (hre_cont.comp (hW_hat_cont k.1))
    hβ := (hc2_of k).comp (him_cont.comp (hW_hat_cont k.1))
  }
  let P_list : List (PairTarget Λ) := posList.flatMap (fun k => [mkPair1 k, mkPair2 k])
  -- Step 4: Uniform amplitude upper bound `M_all ≥ 1` on `(8 / (2π |k|)) * (|α| + |β|)` over `P_list` & `Λ`
  have hbound_pair : ∀ p : Fin P_list.length,
      ∃ M_p : ℝ, 1 ≤ M_p ∧ ∀ lam : Λ,
        let pt := P_list.get p
        (8 / (2 * Real.pi * freqNorm pt.k)) * (|pt.α lam| + |pt.β lam|) ≤ M_p := by
    intro p
    set pt := P_list.get p
    let f : Λ → ℝ := fun lam =>
      (8 / (2 * Real.pi * freqNorm pt.k)) * (|pt.α lam| + |pt.β lam|)
    have hf_cont : Continuous f :=
      continuous_const.mul (pt.hα.abs.add pt.hβ.abs)
    obtain ⟨M0, hM0⟩ := isCompact_univ.exists_bound_of_continuousOn hf_cont.continuousOn
    refine ⟨max M0 1, le_max_right _ _, fun lam => ?_⟩
    have h1 := hM0 lam (Set.mem_univ lam)
    rw [Real.norm_eq_abs] at h1
    exact le_trans (le_abs_self _) (h1.trans (le_max_left _ _))
  choose Mp hMp_ge1 hMp_bd using hbound_pair
  let M_all : ℝ :=
    if hne : (Finset.univ : Finset (Fin P_list.length)).Nonempty then
      (Finset.univ : Finset (Fin P_list.length)).sup' hne Mp
    else 1
  have hMall_ge1 : 1 ≤ M_all := by
    dsimp [M_all]; split_ifs with hne
    · obtain ⟨p, hp⟩ := hne; exact le_trans (hMp_ge1 p) (Finset.le_sup' Mp hp)
    · exact le_refl 1
  have hMall_pos : 0 < M_all := by linarith
  have hMall_bd : ∀ (p : Fin P_list.length) (lam : Λ),
      let pt := P_list.get p
      (8 / (2 * Real.pi * freqNorm pt.k)) * (|pt.α lam| + |pt.β lam|) ≤ M_all := by
    intro p lam
    have hne : (Finset.univ : Finset (Fin P_list.length)).Nonempty := ⟨p, Finset.mem_univ p⟩
    have hle : Mp p ≤ M_all := by dsimp [M_all]; rw [dif_pos hne]; exact Finset.le_sup' Mp (Finset.mem_univ p)
    exact (hMp_bd p lam).trans hle
  -- Step 5: Pick unit-`ℓ²` small-`X` vector `z : ℤ →₀ ℝ` from `¬ ControlsL2 X`
  let ε_z : ℝ := min (η / (2 * Real.sqrt M_all + 1))
    (ε / (80 * Real.pi * Real.sqrt M_all * ((P_list.length : ℝ) + 1) + 1))
  have hεz_pos : 0 < ε_z := by
    have : 0 < Real.sqrt M_all := Real.sqrt_pos.mpr hMall_pos
    exact lt_min (by positivity) (by positivity)
  obtain ⟨z, hz_nn, hz_l2, hz_X⟩ := exists_unit_l2_small_of_not_controlsL2 X hX ε_z hεz_pos
  -- Step 6: Obtain opaque pulse list `L_items` with exact summed outputs and Besov norm bound
  obtain ⟨L_items, hL_out, hL_besov⟩ := pulse_list_besov_and_sum P X hMall_pos hε P_list hMall_bd
    z hz_nn hz_l2 (lt_of_lt_of_le hz_X (min_le_left _ _)) (lt_of_lt_of_le hz_X (min_le_right _ _))
  -- Choose `R_min ≥ 1` strictly greater than `freqNorm k` for all `k ∈ F`
  let R_min : ℝ := (if hne : F.Nonempty then F.sup' hne freqNorm else 0) + 2
  have hRmin_ge1 : 1 ≤ R_min := by
    dsimp [R_min]; split_ifs with hne
    · obtain ⟨k, hk⟩ := hne
      linarith [freqNorm_nonneg k, Finset.le_sup' freqNorm hk]
    · norm_num
  -- Step 7: Apply `reverse_compose_of` to `L_items` with base `fun _ => b.toWienerField`,
  -- error `ρ / 2`, time budget `τ / 2`, lower bound `R_min`
  obtain ⟨t_tot, Ns, hNs_pos, ht_tot_nn, ht_tot_lt, hNs_lb, hNs_sep, hcomp_sol⟩ :=
    reverse_compose_of hη hpulse L_items (fun _ => b.toWienerField) continuous_const
      (ρ / 2) (τ / 2) R_min (by linarith) (by linarith) hRmin_ge1
  -- Step 8: Define `u0 : Λ → SmoothField` and common finite support `S_supp`
  let pulseSm (r : Fin L_items.length) (lam : Λ) : SmoothField :=
    let it := L_items.get r
    pulseDataSmoothField it.k it.n it.e (Ns r)
      (it.a lam) (it.b lam) (it.c lam) it.htrip (hNs_pos r)
  let h_tot_sm (lam : Λ) : SmoothField := steerFinSum Finset.univ (fun r => pulseSm r lam)
  let u0 : Λ → SmoothField := fun lam => steerAdd b (h_tot_sm lam)
  let suppOf (r : Fin L_items.length) : Finset Freq :=
    let it := L_items.get r
    {(Ns r : ℤ) • it.n, -((Ns r : ℤ) • it.n),
     (Ns r : ℤ) • it.n + it.k, -((Ns r : ℤ) • it.n + it.k)}
  let S_supp : Finset Freq := Finset.univ.biUnion suppOf
  have hS_disj : Disjoint S_supp F := by
    rw [Finset.disjoint_left]
    intro ℓ hℓS hℓF
    obtain ⟨r, _, hℓr⟩ := Finset.mem_biUnion.mp hℓS
    have hlb := hNs_lb r
    have hNk : 2 * freqNorm (L_items.get r).k ≤ (Ns r : ℝ) * freqNorm (L_items.get r).n := by
      have := le_trans (le_max_right _ _) hlb; linarith
    have hlo := (pulse_mode_norm_bounds hNk hℓr).1
    have h2Rmin : 2 * R_min ≤ (Ns r : ℝ) * freqNorm (L_items.get r).n := by
      have := le_trans (le_max_left _ _) hlb; linarith [freqNorm_nonneg (L_items.get r).k]
    have hℓF_le : freqNorm ℓ < R_min := by
      have hne : F.Nonempty := ⟨ℓ, hℓF⟩
      have := Finset.le_sup' freqNorm hℓF
      dsimp [R_min]; rw [dif_pos hne]; linarith
    linarith
  have hu0_cont : IsSmoothContinuous u0 :=
    isSmoothContinuous_steerAdd (isSmoothContinuous_const b)
      (isSmoothContinuous_steerFinSum Finset.univ (fun r lam => pulseSm r lam)
        (fun r _ =>
          let it := L_items.get r
          pulseDataSmoothField_isSmoothContinuous it.k it.n it.e (Ns r) it.htrip (hNs_pos r)
            it.ha it.hb it.hc))
  -- Exact sum of `pulseOutputField`s over `L_items` equals `truncBoxSmooth R_trunc (W lam)`!
  have hsum_outputs : ∀ lam : Λ,
      (∑ r : Fin L_items.length,
        let it := L_items.get r
        pulseOutputField it.k it.e (it.a lam) (it.b lam) (it.c lam)
          it.htrip.1 it.htrip.2.2.1) =
      (truncBoxSmooth R_trunc (W lam)).toWienerField := by
    intro lam
    apply WienerField.ext; intro ℓ
    rw [hL_out lam ℓ]
    let pairVal (p : PairTarget Λ) : Vec3C :=
      (if ℓ = p.k then (((p.α lam : ℂ) + Complex.I * (p.β lam : ℂ)) • realToVec3C p.e) else 0) +
      (if ℓ = -p.k then (((p.α lam : ℂ) - Complex.I * (p.β lam : ℂ)) • realToVec3C p.e) else 0)
    have hP_sum : (∑ p : Fin P_list.length, pairVal (P_list.get p)) =
        ∑ k ∈ (boxPos R_trunc).attach, (pairVal (mkPair1 k) + pairVal (mkPair2 k)) := by
      have hlist_pair : ∀ (A : List {k : Freq // k ∈ boxPos R_trunc}),
          (∑ p : Fin (A.flatMap (fun k => [mkPair1 k, mkPair2 k])).length,
            pairVal ((A.flatMap (fun k => [mkPair1 k, mkPair2 k])).get p)) =
          (A.map (fun k => pairVal (mkPair1 k) + pairVal (mkPair2 k))).sum := by
        intro A
        induction A with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons]
          have h1 : (∑ p : Fin ((a :: t).flatMap (fun k => [mkPair1 k, mkPair2 k])).length,
              pairVal (((a :: t).flatMap (fun k => [mkPair1 k, mkPair2 k])).get p)) =
              pairVal (mkPair1 a) + (pairVal (mkPair2 a) +
                ∑ p : Fin (t.flatMap (fun k => [mkPair1 k, mkPair2 k])).length,
                  pairVal ((t.flatMap (fun k => [mkPair1 k, mkPair2 k])).get p)) := by
            let L0 := t.flatMap (fun k => [mkPair1 k, mkPair2 k])
            let f1 : Fin (L0.length + 1 + 1) → Vec3C := fun p => pairVal ((mkPair1 a :: mkPair2 a :: L0).get p)
            have hs1 : ∑ p : Fin (L0.length + 1 + 1), f1 p = f1 0 + ∑ p : Fin (L0.length + 1), f1 p.succ :=
              Fin.sum_univ_succ f1
            have hs2 : ∑ p : Fin (L0.length + 1), f1 p.succ =
                f1 (0 : Fin (L0.length + 1)).succ + ∑ p : Fin L0.length, f1 p.succ.succ :=
              Fin.sum_univ_succ (fun p => f1 p.succ)
            change ∑ p : Fin (L0.length + 1 + 1), f1 p =
              f1 0 + (f1 (0 : Fin (L0.length + 1)).succ + ∑ p : Fin L0.length, f1 p.succ.succ)
            rw [hs1, hs2]
          rw [h1, ih]; abel
      change (∑ p : Fin (posList.flatMap (fun k => [mkPair1 k, mkPair2 k])).length,
        pairVal ((posList.flatMap (fun k => [mkPair1 k, mkPair2 k])).get p)) = _
      rw [hlist_pair posList]
      have hpos_sum : (posList.map (fun k => pairVal (mkPair1 k) + pairVal (mkPair2 k))).sum =
          ∑ k ∈ (boxPos R_trunc).attach, (pairVal (mkPair1 k) + pairVal (mkPair2 k)) := by
        dsimp [posList]
        have hnodup := Finset.nodup_toList (boxPos R_trunc).attach
        have hsum_list : ∀ (L : List {k : Freq // k ∈ boxPos R_trunc}) (g : {k : Freq // k ∈ boxPos R_trunc} → Vec3C),
            (L.map g).sum = ∑ i : Fin L.length, g (L.get i) := by
          intro L g; induction L with
          | nil => simp
          | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons, ih]
            exact (Fin.sum_univ_succ (fun i : Fin (xs.length + 1) => g ((x :: xs).get i))).symm
        rw [hsum_list]
        refine Finset.sum_bij (fun (i : Fin ((boxPos R_trunc).attach.toList.length)) _ =>
            (boxPos R_trunc).attach.toList.get i)
          (fun i _ => (Finset.mem_toList).mp (List.get_mem _ i))
          (fun i₁ _ i₂ _ h => (List.Nodup.get_inj_iff hnodup).mp h)
          (fun k hk => let ⟨i, hi⟩ := List.mem_iff_get.mp ((Finset.mem_toList).mpr hk); ⟨i, Finset.mem_univ i, hi⟩)
          (fun _ _ => rfl)
      exact hpos_sum
    change (∑ p : Fin P_list.length, pairVal (P_list.get p)) = if ℓ ∈ boxFreq R_trunc then (W lam).hat ℓ else 0
    rw [hP_sum]
    have hpair_add : ∀ k : {k : Freq // k ∈ boxPos R_trunc},
        pairVal (mkPair1 k) + pairVal (mkPair2 k) =
        (if ℓ = k.1 then (W lam).hat k.1 else 0) + (if ℓ = -k.1 then (W lam).hat (-k.1) else 0) := by
      intro k
      have hdiv_re : kDotVecR k.1 (reVec ((W lam).hat k.1)) = 0 := by
        have h := congrArg Complex.re ((W lam).div_free k.1)
        unfold kDot at h; rw [Complex.re_sum, Complex.zero_re] at h
        unfold kDotVecR reVec; simpa using h
      have hdiv_im : kDotVecR k.1 (imVec ((W lam).hat k.1)) = 0 := by
        have h := congrArg Complex.im ((W lam).div_free k.1)
        unfold kDot at h; rw [Complex.im_sum, Complex.zero_im] at h
        unfold kDotVecR imVec; simpa using h
      have hre_eq := hspan_of k (reVec ((W lam).hat k.1)) hdiv_re
      have him_eq := hspan_of k (imVec ((W lam).hat k.1)) hdiv_im
      have hpos_v : ((mkPair1 k).α lam : ℂ) • realToVec3C (mkPair1 k).e +
          (Complex.I * ((mkPair1 k).β lam : ℂ)) • realToVec3C (mkPair1 k).e +
          (((mkPair2 k).α lam : ℂ) • realToVec3C (mkPair2 k).e +
          (Complex.I * ((mkPair2 k).β lam : ℂ)) • realToVec3C (mkPair2 k).e) = (W lam).hat k.1 := by
        ext i
        have hri := congrFun (congrArg WithLp.ofLp hre_eq) i
        have hii := congrFun (congrArg WithLp.ofLp him_eq) i
        simp only [reVec, imVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hri hii
        apply Complex.ext
        · simp [mkPair1, mkPair2, realToVec3C, hri]; ring
        · simp [mkPair1, mkPair2, realToVec3C, hii]; ring
      have hpos_eq :
          (((mkPair1 k).α lam : ℂ) + Complex.I * ((mkPair1 k).β lam : ℂ)) • realToVec3C (mkPair1 k).e +
          (((mkPair2 k).α lam : ℂ) + Complex.I * ((mkPair2 k).β lam : ℂ)) • realToVec3C (mkPair2 k).e =
          (W lam).hat k.1 := by rw [add_smul, add_smul]; exact hpos_v
      have hneg_eq :
          (((mkPair1 k).α lam : ℂ) - Complex.I * ((mkPair1 k).β lam : ℂ)) • realToVec3C (mkPair1 k).e +
          (((mkPair2 k).α lam : ℂ) - Complex.I * ((mkPair2 k).β lam : ℂ)) • realToVec3C (mkPair2 k).e =
          (W lam).hat (-k.1) := by
        rw [(W lam).real_symm k.1, ← hpos_eq, conjVec_add, conjVec_smul, conjVec_smul]
        have hce : ∀ v : Vec3R, conjVec (realToVec3C v) = realToVec3C v := fun v => by
          ext i; simp [conjVec, realToVec3C]
        rw [hce, hce]; simp [Complex.conj_I, sub_eq_add_neg]
      dsimp only [pairVal]
      have hite_add : ∀ (Q : Prop) [Decidable Q] (u v : Vec3C),
          (if Q then u else 0) + (if Q then v else 0) = if Q then u + v else 0 := fun Q _ u v => by
        split_ifs <;> simp
      change ((if ℓ = k.1 then _ else 0) + (if ℓ = -k.1 then _ else 0)) +
          ((if ℓ = k.1 then _ else 0) + (if ℓ = -k.1 then _ else 0)) = _
      rw [add_add_add_comm, hite_add, hite_add, hpos_eq, hneg_eq]
    simp_rw [hpair_add, Finset.sum_add_distrib]
    rcases isLexPos_trichotomy ℓ with rfl | ⟨hpos, hnpos⟩ | ⟨hnpos, hpos⟩
    · have h1 : ∀ k : {k : Freq // k ∈ boxPos R_trunc}, (0 : Freq) ≠ k.1 := fun k h => by
        have hk := (Finset.mem_filter.mp k.2).2; rw [← h, isLexPos_zero] at hk; cases hk
      have h2 : ∀ k : {k : Freq // k ∈ boxPos R_trunc}, (0 : Freq) ≠ -k.1 := fun k h =>
        h1 k (by simpa using (neg_eq_zero.mp h.symm).symm)
      simp [h1, h2, (W lam).mean_zero]
    · by_cases hℓR : ℓ ∈ boxFreq R_trunc
      · have hℓ_pos : ℓ ∈ boxPos R_trunc := Finset.mem_filter.mpr ⟨hℓR, hpos⟩
        have hs1 : (∑ k ∈ (boxPos R_trunc).attach, if ℓ = k.1 then (W lam).hat k.1 else 0) = (W lam).hat ℓ := by
          rw [Finset.sum_eq_single ⟨ℓ, hℓ_pos⟩]
          · simp
          · intro b _ hb; have hne : ℓ ≠ b.1 := fun h => hb (Subtype.ext h.symm); simp [hne]
          · intro h; exact absurd (Finset.mem_attach _ _) h
        have hs2 : (∑ k ∈ (boxPos R_trunc).attach, if ℓ = -k.1 then (W lam).hat (-k.1) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro k _
          have hne : ℓ ≠ -k.1 := fun h => by
            have hk := (Finset.mem_filter.mp k.2).2
            have : -ℓ = k.1 := by rw [h, neg_neg]
            rw [← this, hnpos] at hk; cases hk
          simp [hne]
        rw [hs1, hs2, add_zero, if_pos hℓR]
      · have hs1 : (∑ k ∈ (boxPos R_trunc).attach, if ℓ = k.1 then (W lam).hat k.1 else 0) = 0 := by
          apply Finset.sum_eq_zero; intro k _
          have hne : ℓ ≠ k.1 := fun h => hℓR (h ▸ (Finset.mem_filter.mp k.2).1)
          simp [hne]
        have hs2 : (∑ k ∈ (boxPos R_trunc).attach, if ℓ = -k.1 then (W lam).hat (-k.1) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro k _
          have hne : ℓ ≠ -k.1 := fun h => by
            have hk := (Finset.mem_filter.mp k.2).2
            have : -ℓ = k.1 := by rw [h, neg_neg]
            rw [← this, hnpos] at hk; cases hk
          simp [hne]
        rw [hs1, hs2, add_zero, if_neg hℓR]
    · by_cases hℓR : ℓ ∈ boxFreq R_trunc
      · have hnℓ_pos : -ℓ ∈ boxPos R_trunc := Finset.mem_filter.mpr ⟨neg_mem_boxFreq hℓR, hpos⟩
        have hs1 : (∑ k ∈ (boxPos R_trunc).attach, if ℓ = k.1 then (W lam).hat k.1 else 0) = 0 := by
          apply Finset.sum_eq_zero; intro k _
          have hne : ℓ ≠ k.1 := fun h => by
            have hk := (Finset.mem_filter.mp k.2).2; rw [← h, hnpos] at hk; cases hk
          simp [hne]
        have hs2 : (∑ k ∈ (boxPos R_trunc).attach, if ℓ = -k.1 then (W lam).hat (-k.1) else 0) = (W lam).hat ℓ := by
          rw [Finset.sum_eq_single ⟨-ℓ, hnℓ_pos⟩]
          · simp
          · intro b _ hb
            have hne : ℓ ≠ -b.1 := fun h => hb (Subtype.ext (by change b.1 = -ℓ; rw [h, neg_neg]))
            simp [hne]
          · intro h; exact absurd (Finset.mem_attach _ _) h
        rw [hs1, hs2, zero_add, if_pos hℓR]
      · have hs1 : (∑ k ∈ (boxPos R_trunc).attach, if ℓ = k.1 then (W lam).hat k.1 else 0) = 0 := by
          apply Finset.sum_eq_zero; intro k _
          have hne : ℓ ≠ k.1 := fun h => hℓR (h ▸ (Finset.mem_filter.mp k.2).1)
          simp [hne]
        have hs2 : (∑ k ∈ (boxPos R_trunc).attach, if ℓ = -k.1 then (W lam).hat (-k.1) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro k _
          have hne : ℓ ≠ -k.1 := fun h => hℓR (by
            have := neg_mem_boxFreq (Finset.mem_filter.mp k.2).1; rwa [h])
          simp [hne]
        rw [hs1, hs2, add_zero, if_neg hℓR]
  -- Step 9: Besov norm bound directly from `hL_besov`!
  have hbesov_lt : ∀ lam : Λ,
      besovXDist P X (u0 lam).toRawSolenoidalField b.toRawSolenoidalField < ε := by
    intro lam
    have hdiff_eq : dyadicAmpDiff P (u0 lam).toRawSolenoidalField b.toRawSolenoidalField =
        dyadicAmp P (h_tot_sm lam).toRawSolenoidalField := by
      funext j; unfold dyadicAmpDiff dyadicAmp evalDyadicBlock dyadicBlockHat
      congr 1; congr 1; ext r; simp only [Set.mem_range]; constructor <;>
        (rintro ⟨x, rfl⟩; refine ⟨x, ?_⟩; congr 1; congr 1; funext k;
         change _ = _ ; simp [u0, steerAdd])
    change seqNormX X (dyadicAmpDiff P (u0 lam).toRawSolenoidalField b.toRawSolenoidalField) < ε
    rw [hdiff_eq]
    exact hL_besov Ns hNs_pos
      (fun r => by have := le_trans (le_max_right _ _) (hNs_lb r); linarith [freqNorm_nonneg (L_items.get r).k])
      (fun r => by have := le_trans (le_max_right _ _) (hNs_lb r); linarith)
      hNs_sep lam
  -- Step 10: Assemble final time `s = t_tot + σ ∈ (0, τ)` and concatenate smooth solutions!
  refine ⟨t_tot + σ, S_supp, u0, by linarith, by linarith, hS_disj, hu0_cont, fun lam => ?_⟩
  obtain ⟨u_mild, hu_mild_sol, hu_mild_err⟩ := hcomp_sol lam
  have hu0_eq_w : (u0 lam).toWienerField =
      b.toWienerField + ∑ r : Fin L_items.length,
        let it := L_items.get r
        pulseDataField it.k it.n it.e (Ns r) (it.a lam) (it.b lam) (it.c lam) it.htrip (hNs_pos r) := by
    change b.toWienerField + (h_tot_sm lam).toWienerField = _
    rw [steerFinSum_toWienerField]; rfl
  rw [← hu0_eq_w] at hu_mild_sol
  -- Lift `u_mild` on `[0, t_tot]` to smooth solution `u₁` on `[0, t_tot]`
  obtain ⟨δ₁, u₁, hδ₁_pos, hu₁_sm, hu₁_eq, _, _⟩ :=
    (thm_3_1_smooth_mild_equivalence_proof (u0 lam)).2.1 t_tot u_mild hu_mild_sol
  have hu₁_on : IsSmoothSolOn (u0 lam) t_tot u₁ :=
    ⟨mild_sol_restrict hu₁_sm.1 ht_tot_nn (by linarith),
      fun m t₀ ht₀ ε' hε' => by
        obtain ⟨δ', hδ', hbd⟩ := hu₁_sm.2 m t₀ ⟨ht₀.1, by linarith [ht₀.2]⟩ ε' hε'
        exact ⟨δ', hδ', fun t ht hlt => hbd t ⟨ht.1, by linarith [ht.2]⟩ hlt⟩⟩
  -- Check `‖(u₁ t_tot).toWienerField - (V lam).toWienerField‖ < ρ`
  have hu1_close : ‖(u₁ t_tot).toWienerField - (V lam).toWienerField‖ < ρ := by
    rw [hu₁_eq t_tot ⟨ht_tot_nn, le_refl t_tot⟩]
    rw [hsum_outputs lam] at hu_mild_err
    have htrunc_lt := htrunc_err lam
    have hV_split : b.toWienerField + (truncBoxSmooth R_trunc (W lam)).toWienerField - (V lam).toWienerField =
        (truncBoxSmooth R_trunc (W lam)).toWienerField - (W lam).toWienerField := by
      apply WienerField.ext; intro k
      change (b.hat k + (truncBoxSmooth R_trunc (W lam)).hat k) - (V lam).hat k =
        (truncBoxSmooth R_trunc (W lam)).hat k - ((V lam).hat k - b.hat k)
      abel
    have htri : ‖u_mild t_tot - (V lam).toWienerField‖ ≤
        ‖u_mild t_tot - (b.toWienerField + (truncBoxSmooth R_trunc (W lam)).toWienerField)‖ +
        ‖(b.toWienerField + (truncBoxSmooth R_trunc (W lam)).toWienerField) - (V lam).toWienerField‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le
        (u_mild t_tot - (b.toWienerField + (truncBoxSmooth R_trunc (W lam)).toWienerField))
        ((b.toWienerField + (truncBoxSmooth R_trunc (W lam)).toWienerField) - (V lam).toWienerField)
    rw [hV_split] at htri
    linarith
  -- Run short smoothing step on `[0, σ]` from `u₁ t_tot`!
  obtain ⟨u₂, hu₂_sm, hu₂_h1⟩ := hsmooth_step lam (u₁ t_tot) hu1_close
  obtain ⟨u_full, hu_full_sm, _, hu_full_right⟩ := smooth_sol_concat hu₁_on hu₂_sm
  have hu_full_end : u_full (t_tot + σ) = u₂ σ := by
    simpa [add_sub_cancel_left] using hu_full_right (t_tot + σ) ⟨by linarith, le_refl _⟩
  obtain ⟨_, _, _, _, _, _, hlife_gt⟩ :=
    (thm_3_1_smooth_mild_equivalence_proof (u0 lam)).2.1 (t_tot + σ) _ hu_full_sm.1
  have hsupp_prop : ∀ k : Freq, (u0 lam).hat k ≠ b.hat k → k ∈ S_supp := by
    intro k hne
    by_contra hnot
    apply hne
    change b.hat k + ∑ r : Fin L_items.length, (pulseSm r lam).hat k = b.hat k
    have hzero : ∑ r : Fin L_items.length, (pulseSm r lam).hat k = 0 := by
      apply Finset.sum_eq_zero; intro r _
      have hnot_r : k ∉ suppOf r := fun h => hnot (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, h⟩)
      exact pulseDataHat_eq_zero_of_not_mem _ _ _ _ _ _ _ hnot_r
    rw [hzero, add_zero]
  have hmatch : MatchesOn F (u0 lam).toRawSolenoidalField b.toRawSolenoidalField := by
    intro k hkF
    by_contra hne
    exact Finset.disjoint_left.mp hS_disj (hsupp_prop k hne) hkF
  exact ⟨hlife_gt, hmatch, hsupp_prop, hbesov_lt lam, u_full, hu_full_sm, hu_full_end ▸ hu₂_h1⟩

lemma steering_variant2_zero_mean_of
    (hPulse : PulseLemmaProp)
    (P : DyadicPartition) (X : SymmetricSeqNorm) (hX : ¬ ControlsL2 X)
    (b : SmoothField)
    {Λ : Type*} [MetricSpace Λ] [CompactSpace Λ]
    (V : Λ → SmoothField) (hV : IsSmoothContinuous V)
    (ε δ τ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hτ : 0 < τ)
    (F : Finset Freq) :
    ∃ (s : ℝ) (u0 : Λ → SmoothField),
      0 < s ∧ s < τ ∧ IsSmoothContinuous u0 ∧
      ∀ lam : Λ,
        IsTrigPoly (u0 lam).toRawSolenoidalField ∧
        ENNReal.ofReal s < lifespan (u0 lam) ∧
        MatchesOn F (u0 lam).toRawSolenoidalField b.toRawSolenoidalField ∧
        besovXDist P X (u0 lam).toRawSolenoidalField b.toRawSolenoidalField < ε ∧
        ∃ u : ℝ → SmoothField, IsSmoothSolOn (u0 lam) s u ∧
          h1Dist (u s).toRawSolenoidalField (V lam).toRawSolenoidalField < δ := by
  -- Truncate `b` to a trigonometric polynomial `b_R` preserving `F` within `ε / 20` in `A`
  obtain ⟨R, hF_sub, hb_err⟩ := exists_uniform_fourier_trunc (Λ := Unit)
    (isSmoothContinuous_const b) (by linarith : 0 < ε / 20) F
  let b_R : SmoothField := truncBoxSmooth R b
  have hbR_besov : besovXDist P X b_R.toRawSolenoidalField b.toRawSolenoidalField < ε / 2 := by
    have hdiff_eq : dyadicAmpDiff P b_R.toRawSolenoidalField b.toRawSolenoidalField =
        dyadicAmp P (steerSub b_R b).toRawSolenoidalField := by
      funext j; unfold dyadicAmpDiff dyadicAmp evalDyadicBlock dyadicBlockHat; rfl
    have heq : besovXDist P X b_R.toRawSolenoidalField b.toRawSolenoidalField =
        besovXNorm P X (steerSub b_R b).toRawSolenoidalField := by
      unfold besovXDist besovXNorm; rw [hdiff_eq]
    rw [heq]
    have h1 := besovXNorm_le_ten_wienerNorm P X (steerSub b_R b).toWienerField
    have h2 : ‖(steerSub b_R b).toWienerField‖ < ε / 20 := hb_err ()
    linarith
  have hbR_match : MatchesOn F b_R.toRawSolenoidalField b.toRawSolenoidalField := by
    intro k hkF
    change (if k ∈ boxFreq R then b.hat k else 0) = b.hat k
    rw [if_pos (hF_sub hkF)]
  -- Apply Variant 1 with base `b_R` and Besov tolerance `ε / 2`
  obtain ⟨s, S_supp, u0, hs_pos, hs_lt, _, hu0_cont, hall⟩ :=
    steering_variant1_zero_mean_of hPulse P X hX b_R V hV (ε / 2) δ τ (by linarith) hδ hτ F
  refine ⟨s, u0, hs_pos, hs_lt, hu0_cont, fun lam => ?_⟩
  obtain ⟨hlife, hmatch_R, hsupp_R, hbesov_R, u, hu_sm, hu_h1⟩ := hall lam
  have hpoly : IsTrigPoly (u0 lam).toRawSolenoidalField := by
    refine (boxFreq R ∪ S_supp).finite_toSet.subset (fun k hk => ?_)
    simp only [Function.mem_support, Finset.mem_coe, Finset.mem_union] at hk ⊢
    by_cases hkR : k ∈ boxFreq R
    · exact Or.inl hkR
    · right
      apply hsupp_R k
      have hbR0 : b_R.hat k = 0 := by change (if k ∈ boxFreq R then b.hat k else 0) = 0; simp [hkR]
      rw [hbR0]; exact hk
  have hmatch : MatchesOn F (u0 lam).toRawSolenoidalField b.toRawSolenoidalField :=
    fun k hkF => (hmatch_R k hkF).trans (hbR_match k hkF)
  have hbdd1 : BddAbove (Set.range (fun N : ℕ => X.norm (truncZ N (dyadicAmpDiff P (u0 lam).toRawSolenoidalField b_R.toRawSolenoidalField)))) := by
    obtain ⟨hsm, _⟩ := dyadicAmp_tsum_le_ten_wienerNorm P (steerSub (u0 lam) b_R).toWienerField
    have heq : dyadicAmpDiff P (u0 lam).toRawSolenoidalField b_R.toRawSolenoidalField =
        dyadicAmp P (steerSub (u0 lam) b_R).toRawSolenoidalField := by
      funext j; unfold dyadicAmpDiff dyadicAmp evalDyadicBlock dyadicBlockHat; rfl
    refine ⟨∑' j : ℤ, dyadicAmp P (steerSub (u0 lam) b_R).toRawSolenoidalField j, ?_⟩
    rintro _ ⟨N, rfl⟩
    rw [heq]
    have habs : Summable (fun j : ℤ => |dyadicAmp P (steerSub (u0 lam) b_R).toRawSolenoidalField j|) :=
      hsm.congr (fun j => (abs_of_nonneg (dyadicAmp_nonneg P _ j)).symm)
    have hle := truncZ_norm_le_tsum X _ habs N
    have hts : ∑' j : ℤ, |dyadicAmp P (steerSub (u0 lam) b_R).toRawSolenoidalField j| =
        ∑' j : ℤ, dyadicAmp P (steerSub (u0 lam) b_R).toRawSolenoidalField j := by
      congr 1; funext j; exact abs_of_nonneg (dyadicAmp_nonneg P _ j)
    linarith
  have hbdd2 : BddAbove (Set.range (fun N : ℕ => X.norm (truncZ N (dyadicAmpDiff P b_R.toRawSolenoidalField b.toRawSolenoidalField)))) := by
    obtain ⟨hsm, _⟩ := dyadicAmp_tsum_le_ten_wienerNorm P (steerSub b_R b).toWienerField
    have heq : dyadicAmpDiff P b_R.toRawSolenoidalField b.toRawSolenoidalField =
        dyadicAmp P (steerSub b_R b).toRawSolenoidalField := by
      funext j; unfold dyadicAmpDiff dyadicAmp evalDyadicBlock dyadicBlockHat; rfl
    refine ⟨∑' j : ℤ, dyadicAmp P (steerSub b_R b).toRawSolenoidalField j, ?_⟩
    rintro _ ⟨N, rfl⟩
    rw [heq]
    have habs : Summable (fun j : ℤ => |dyadicAmp P (steerSub b_R b).toRawSolenoidalField j|) :=
      hsm.congr (fun j => (abs_of_nonneg (dyadicAmp_nonneg P _ j)).symm)
    have hle := truncZ_norm_le_tsum X _ habs N
    have hts : ∑' j : ℤ, |dyadicAmp P (steerSub b_R b).toRawSolenoidalField j| =
        ∑' j : ℤ, dyadicAmp P (steerSub b_R b).toRawSolenoidalField j := by
      congr 1; funext j; exact abs_of_nonneg (dyadicAmp_nonneg P _ j)
    linarith
  have htri := besovXDist_triangle P X (u0 lam).toRawSolenoidalField b_R.toRawSolenoidalField
    b.toRawSolenoidalField hbdd1 hbdd2
  exact ⟨hpoly, hlife, hmatch, by linarith, u, hu_sm, hu_h1⟩

/-! ### 6. Main Theorem 1.2 & Theorem 1.1(a) Proofs (Parametrized on `PulseLemmaProp`) -/

/-- Complete proof of **Section 1.1 & 3.3 extension of Theorem 1.2** (symmetric sequence norm `X`
and common nonzero mean `m ∈ ℝ³` via Galilean reduction), given `PulseLemmaProp`. -/
theorem thm_1_2_uniform_steering_symm_and_mean_of
    (hPulse : PulseLemmaProp)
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
  -- Uniform bound `M₂ ≥ 1` on `‖polyScale 2 (V lam)‖` over compact `Λ`
  have hV2_cont : Continuous (fun lam : Λ => polyScale 2 (V lam)) :=
    continuous_polyScale_of_isSmoothContinuous hV 2
  obtain ⟨M2_raw, hM2_raw⟩ := isCompact_univ.exists_bound_of_continuousOn hV2_cont.continuousOn
  let M2 : ℝ := max M2_raw 0 + 1
  have hM2_pos : 0 < M2 := by dsimp [M2]; positivity
  have hV2_bd : ∀ lam : Λ, ‖polyScale 2 (V lam)‖ ≤ M2 := fun lam => by
    have := hM2_raw lam (Set.mem_univ lam); dsimp [M2]; linarith [le_max_left M2_raw 0]
  -- Shrink `τ` to `τ'` so the Galilean drift on `V(λ)` is `< δ / 2` in `H¹` for all `0 < s < τ'`
  let C_gal : ℝ := (1 + 2 * Real.pi) * (2 * Real.pi * ‖WithLp.toLp 2 m‖ * M2) + 1
  have hCgal_pos : 0 < C_gal := by dsimp [C_gal]; positivity
  let τ' : ℝ := min τ (δ / (2 * C_gal))
  have hτ'_pos : 0 < τ' := lt_min hτ (by positivity)
  have hgal_err : ∀ (s : ℝ) (lam : Λ) (u : SmoothField),
      0 < s → s < τ' →
      h1Dist u.toRawSolenoidalField (V lam).toRawSolenoidalField < δ / 2 →
      Real.sqrt (∑' k : Freq, (1 + (2 * Real.pi * freqNorm k) ^ 2) *
        ‖galileanShiftHat m s u.toRawSolenoidalField k - (V lam).hat k‖ ^ 2) < δ := by
    intro s lam u hs_pos hs_lt hh1
    have htri := galilean_h1_triangle m hs_pos.le u (V lam)
    have hdrift : (1 + 2 * Real.pi) * (2 * Real.pi * ‖WithLp.toLp 2 m‖ * s) * ‖polyScale 2 (V lam)‖ < δ / 2 := by
      have hs_le : s < δ / (2 * C_gal) := lt_of_lt_of_le hs_lt (min_le_right _ _)
      have h1 : (1 + 2 * Real.pi) * (2 * Real.pi * ‖WithLp.toLp 2 m‖ * s) * ‖polyScale 2 (V lam)‖ ≤
          C_gal * s := by
        have hV2 := hV2_bd lam
        have hc : 0 ≤ (1 + 2 * Real.pi) * (2 * Real.pi * ‖WithLp.toLp 2 m‖ * s) := by positivity
        calc _ ≤ (1 + 2 * Real.pi) * (2 * Real.pi * ‖WithLp.toLp 2 m‖ * s) * M2 :=
              mul_le_mul_of_nonneg_left hV2 hc
          _ = ((1 + 2 * Real.pi) * (2 * Real.pi * ‖WithLp.toLp 2 m‖ * M2)) * s := by ring
          _ ≤ C_gal * s := by dsimp [C_gal]; nlinarith
      calc _ ≤ C_gal * s := h1
        _ < C_gal * (δ / (2 * C_gal)) := mul_lt_mul_of_pos_left hs_le hCgal_pos
        _ = δ / 2 := by field_simp [hCgal_pos.ne']
    linarith
  constructor
  · obtain ⟨s, S_supp, u0, hs_pos, hs_lt, hdisj, hu0_cont, hall⟩ :=
      steering_variant1_zero_mean_of hPulse P X hX b V hV ε (δ / 2) τ' hε (by linarith) hτ'_pos F
    refine ⟨s, S_supp, u0, hs_pos, lt_of_lt_of_le hs_lt (min_le_left _ _), hdisj, hu0_cont, fun lam => ?_⟩
    obtain ⟨hlife, hmatch, hsupp, hbesov, u, hu_sm, hu_h1⟩ := hall lam
    exact ⟨hlife, hmatch, hsupp, hbesov, u, hu_sm, hgal_err s lam (u s) hs_pos hs_lt hu_h1⟩
  · obtain ⟨s, u0, hs_pos, hs_lt, hu0_cont, hall⟩ :=
      steering_variant2_zero_mean_of hPulse P X hX b V hV ε (δ / 2) τ' hε (by linarith) hτ'_pos F
    refine ⟨s, u0, hs_pos, lt_of_lt_of_le hs_lt (min_le_left _ _), hu0_cont, fun lam => ?_⟩
    obtain ⟨hpoly, hlife, hmatch, hbesov, u, hu_sm, hu_h1⟩ := hall lam
    exact ⟨hpoly, hlife, hmatch, hbesov, u, hu_sm, hgal_err s lam (u s) hs_pos hs_lt hu_h1⟩

/-- Complete proof of **Theorem 1.2** (`2 < q ≤ ∞`), given `PulseLemmaProp`. -/
theorem thm_1_2_uniform_steering_of
    (hPulse : PulseLemmaProp)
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
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq.le
  obtain ⟨X, hX_eq, hX_iff⟩ := ellQNorm_exists q hq1
  have hnot : ¬ ControlsL2 X := fun hc => not_le_of_gt hq (hX_iff.mp hc)
  constructor
  · obtain ⟨s, S_supp, u0, hs_pos, hs_lt, hdisj, hu0_cont, hall⟩ :=
      steering_variant1_zero_mean_of hPulse P X hnot b V hV ε δ τ hε hδ hτ F
    refine ⟨s, S_supp, u0, hs_pos, hs_lt, hdisj, hu0_cont, fun lam => ?_⟩
    obtain ⟨hlife, hmatch, hsupp, hbesov, u, hu_sm, hu_h1⟩ := hall lam
    rw [← besovQDist_eq_besovXDist P hX_eq] at hbesov
    exact ⟨hlife, hmatch, hsupp, hbesov, u, hu_sm, hu_h1⟩
  · obtain ⟨s, u0, hs_pos, hs_lt, hu0_cont, hall⟩ :=
      steering_variant2_zero_mean_of hPulse P X hnot b V hV ε δ τ hε hδ hτ F
    refine ⟨s, u0, hs_pos, hs_lt, hu0_cont, fun lam => ?_⟩
    obtain ⟨hpoly, hlife, hmatch, hbesov, u, hu_sm, hu_h1⟩ := hall lam
    rw [← besovQDist_eq_besovXDist P hX_eq] at hbesov
    exact ⟨hpoly, hlife, hmatch, hbesov, u, hu_sm, hu_h1⟩

/-- Complete proof of **Section 1.1 / Theorem 1.1(a) (symmetric norm)**, given `PulseLemmaProp`. -/
theorem thm_1_1a_global_density_symm_of
    (hPulse : PulseLemmaProp)
    (P : DyadicPartition) (hKT : KochTataruJaswalInput P)
    (X : SymmetricSeqNorm) (hX : ¬ ControlsL2 X)
    (b : SmoothField) (ε : ℝ) (hε : 0 < ε) (F : Finset Freq) :
    ∃ u0 : SmoothField,
      IsTrigPoly u0.toRawSolenoidalField ∧
      besovXDist P X u0.toRawSolenoidalField b.toRawSolenoidalField < ε ∧
      MatchesOn F u0.toRawSolenoidalField b.toRawSolenoidalField ∧
      lifespan u0 = ⊤ := by
  obtain ⟨δ_glob, hδ_glob, hglob⟩ := hKT.small_h1half_global
  obtain ⟨s, u0_fam, hs_pos, _, _, hall⟩ :=
    steering_variant2_zero_mean_of hPulse P X hX b (Λ := Unit) (fun _ => steerZero)
      (isSmoothContinuous_const steerZero) ε δ_glob 1 hε hδ_glob zero_lt_one F
  obtain ⟨hpoly, _, hmatch, hbesov, u, hu_sm, hu_h1⟩ := hall ()
  have hh1half_lt : h1HalfNorm (u s).toRawSolenoidalField < δ_glob := by
    have h1 := h1HalfNorm_le_h1Norm (u s)
    have h2 : h1Norm (u s).toRawSolenoidalField =
        h1Dist (u s).toRawSolenoidalField steerZero.toRawSolenoidalField := by
      unfold h1Norm h1Dist; simp [steerZero]
    linarith
  have hus_top : lifespan (u s) = ⊤ := hglob (u s) hh1half_lt
  have hu0_top : lifespan (u0_fam ()) = ⊤ := by
    by_contra hne
    have hlt : lifespan (u0_fam ()) < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨M, hM⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
    have hlt_top : ENNReal.ofReal (max M 0 + 1) < lifespan (u s) := by
      rw [hus_top]; exact ENNReal.ofReal_lt_top
    unfold lifespan at hlt_top
    rw [lt_iSup_iff] at hlt_top
    obtain ⟨T₂, hT₂⟩ := hlt_top
    rw [lt_iSup_iff] at hT₂
    obtain ⟨⟨w, hw_sm⟩, hM_lt_T2⟩ := hT₂
    obtain ⟨u_cat, hu_cat, _, _⟩ := smooth_sol_concat hu_sm hw_sm
    have hle_life : ENNReal.ofReal (s + T₂) ≤ lifespan (u0_fam ()) := by
      unfold lifespan
      refine le_trans ?_ (le_iSup (fun T : ℝ => ⨆ (_ : ∃ v : ℝ → SmoothField, IsSmoothSolOn (u0_fam ()) T v), ENNReal.ofReal T) (s + T₂))
      exact le_iSup (fun _ : ∃ v : ℝ → SmoothField, IsSmoothSolOn (u0_fam ()) (s + T₂) v => ENNReal.ofReal (s + T₂))
        ⟨u_cat, hu_cat⟩
    have hM_le : ENNReal.ofReal M ≤ ENNReal.ofReal (s + T₂) := by
      have h1 : ENNReal.ofReal M ≤ ENNReal.ofReal (max M 0 + 1) :=
        ENNReal.ofReal_le_ofReal (by linarith [le_max_left M 0])
      have h2 : ENNReal.ofReal T₂ ≤ ENNReal.ofReal (s + T₂) :=
        ENNReal.ofReal_le_ofReal (by linarith)
      exact h1.trans (hM_lt_T2.le.trans h2)
    exact not_lt_of_ge (hM_le.trans hle_life) hM.2.1
  exact ⟨u0_fam (), hpoly, hbesov, hmatch, hu0_top⟩

/-- Complete proof of **Theorem 1.1(a)** (`2 < q ≤ ∞`), given `PulseLemmaProp`. -/
theorem thm_1_1a_global_density_of
    (hPulse : PulseLemmaProp)
    (P : DyadicPartition) (hKT : KochTataruJaswalInput P)
    (q : ENNReal) (hq : 2 < q)
    (b : SmoothField) (ε : ℝ) (hε : 0 < ε) (F : Finset Freq) :
    ∃ u0 : SmoothField,
      IsTrigPoly u0.toRawSolenoidalField ∧
      besovQDist P q u0.toRawSolenoidalField b.toRawSolenoidalField < ε ∧
      MatchesOn F u0.toRawSolenoidalField b.toRawSolenoidalField ∧
      lifespan u0 = ⊤ := by
  have hq1 : 1 ≤ q := le_trans (by norm_num) hq.le
  obtain ⟨X, hX_eq, hX_iff⟩ := ellQNorm_exists q hq1
  have hnot : ¬ ControlsL2 X := fun hc => not_le_of_gt hq (hX_iff.mp hc)
  obtain ⟨u0, hpoly, hbesov, hmatch, hlife⟩ :=
    thm_1_1a_global_density_symm_of hPulse P hKT X hnot b ε hε F
  rw [← besovQDist_eq_besovXDist P hX_eq] at hbesov
  exact ⟨u0, hpoly, hbesov, hmatch, hlife⟩

private lemma inBesovQ_of_wiener_steer (P : DyadicPartition) {q : ENNReal} (hq1 : 1 ≤ q) (v : WienerField) :
    InBesovQ P q v.toRawSolenoidalField := by
  obtain ⟨hs, _⟩ := dyadicAmp_tsum_le_ten_wienerNorm P v
  unfold InBesovQ
  by_cases htop : q = ⊤
  · simp only [htop, ↓reduceIte]
    refine ⟨∑' j : ℤ, dyadicAmp P v.toRawSolenoidalField j, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact hs.le_tsum j (fun _ _ => dyadicAmp_nonneg P v.toRawSolenoidalField _)
  · simp only [htop, ↓reduceIte]
    have hq_ge1 : 1 ≤ q.toReal := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono htop hq1
    let M : ℝ := max (∑' j : ℤ, dyadicAmp P v.toRawSolenoidalField j) 1
    have hM_pos : 0 < M := by dsimp [M]; positivity
    refine (hs.mul_left (M ^ (q.toReal - 1))).of_nonneg_of_le
      (fun j => Real.rpow_nonneg (dyadicAmp_nonneg P v.toRawSolenoidalField j) _) (fun j => ?_)
    have hdj_nn := dyadicAmp_nonneg P v.toRawSolenoidalField j
    have hdj_le : dyadicAmp P v.toRawSolenoidalField j ≤ M :=
      (hs.le_tsum j (fun _ _ => dyadicAmp_nonneg P v.toRawSolenoidalField _)).trans (le_max_left _ _)
    by_cases h0 : dyadicAmp P v.toRawSolenoidalField j = 0
    · rw [h0, Real.zero_rpow (by linarith), mul_zero]
    · have hpos : 0 < dyadicAmp P v.toRawSolenoidalField j := lt_of_le_of_ne hdj_nn (Ne.symm h0)
      have hpow : (dyadicAmp P v.toRawSolenoidalField j) ^ q.toReal =
          (dyadicAmp P v.toRawSolenoidalField j) ^ (q.toReal - 1) * dyadicAmp P v.toRawSolenoidalField j := by
        rw [← Real.rpow_add_one hpos.ne']; congr 1; ring
      rw [hpow]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hdj_nn hdj_le (by linarith)) hdj_nn

private lemma ellQVal_truncZ_bddAbove_diff_steer (P : DyadicPartition) {q : ENNReal} (hq1 : 1 ≤ q)
    {u v : RawSolenoidalField} (hu : InBesovQ P q u) (hv : InBesovQ P q v) :
    BddAbove (Set.range (fun N : ℕ => ellQVal q (truncZ N (dyadicAmpDiff P u v)))) := by
  obtain ⟨X, hX_eq, _⟩ := ellQNorm_exists q hq1
  obtain ⟨Bu, hBu⟩ := ellQVal_truncZ_bddAbove_of_inBesovQ P hq1 u hu
  obtain ⟨Bv, hBv⟩ := ellQVal_truncZ_bddAbove_of_inBesovQ P hq1 v hv
  refine ⟨Bu + Bv, ?_⟩
  rintro _ ⟨N, rfl⟩
  dsimp only; rw [← hX_eq]
  have hmono : X.norm (truncZ N (dyadicAmpDiff P u v)) ≤
      X.norm (truncZ N (dyadicAmp P u) + truncZ N (dyadicAmp P v)) := by
    apply X.norm_mono_abs; intro j
    rw [Finsupp.add_apply, truncZ_apply, truncZ_apply, truncZ_apply]
    split_ifs
    · rw [abs_of_nonneg (dyadicAmpDiff_nonneg P u v j),
        abs_of_nonneg (add_nonneg (dyadicAmp_nonneg P u j) (dyadicAmp_nonneg P v j))]
      have htri := dyadicAmpDiff_triangle P u steerZero.toRawSolenoidalField v j
      have hu0 : dyadicAmpDiff P u steerZero.toRawSolenoidalField j = dyadicAmp P u j := by
        unfold dyadicAmpDiff dyadicAmp evalDyadicBlock dyadicBlockHat; simp [steerZero]
      have hv0 : dyadicAmpDiff P steerZero.toRawSolenoidalField v j = dyadicAmp P v j := by
        rw [dyadicAmpDiff_symm]
        unfold dyadicAmpDiff dyadicAmp evalDyadicBlock dyadicBlockHat; simp [steerZero]
      rwa [hu0, hv0] at htri
    · simp
  calc X.norm (truncZ N (dyadicAmpDiff P u v))
      ≤ X.norm (truncZ N (dyadicAmp P u) + truncZ N (dyadicAmp P v)) := hmono
    _ ≤ X.norm (truncZ N (dyadicAmp P u)) + X.norm (truncZ N (dyadicAmp P v)) := X.norm_add_le _ _
    _ = ellQVal q (truncZ N (dyadicAmp P u)) + ellQVal q (truncZ N (dyadicAmp P v)) := by rw [hX_eq, hX_eq]
    _ ≤ Bu + Bv := add_le_add (hBu ⟨N, rfl⟩) (hBv ⟨N, rfl⟩)

/-- Complete proof of **Section 1 unconditional density extensions for global smooth data**,
given `PulseLemmaProp`. -/
theorem thm_1_1a_density_extensions_of
    (hPulse : PulseLemmaProp)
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
  constructor
  · intro hmult q hq hq_top f hf ε hε
    have hq1 : 1 ≤ q := le_trans (by norm_num) hq.le
    obtain ⟨b, _, hb_dist⟩ := besov_smooth_approx_finite_q P hmult hq1 hq_top f hf (ε / 2) (by linarith)
    obtain ⟨u0, hpoly, hu0_dist, _, hlife⟩ :=
      thm_1_1a_global_density_of hPulse P hKT q hq b (ε / 2) (by linarith) ∅
    have htri := besovQDist_triangle P hq1 u0.toRawSolenoidalField b.toRawSolenoidalField f
      (ellQVal_truncZ_bddAbove_diff_steer P hq1 (inBesovQ_of_wiener_steer P hq1 u0.toWienerField)
        (inBesovQ_of_wiener_steer P hq1 b.toWienerField))
      (ellQVal_truncZ_bddAbove_diff_steer P hq1 (inBesovQ_of_wiener_steer P hq1 b.toWienerField) hf)
    exact ⟨u0, hpoly, by linarith, hlife⟩
  · intro f hf ε hε
    obtain ⟨b, hb_dist⟩ := hf.2 (ε / 2) (by linarith)
    obtain ⟨u0, hpoly, hu0_dist, _, hlife⟩ :=
      thm_1_1a_global_density_of hPulse P hKT ⊤ (by norm_num) b (ε / 2) (by linarith) ∅
    have hq1 : (1 : ENNReal) ≤ ⊤ := by norm_num
    have htri := besovQDist_triangle P hq1 u0.toRawSolenoidalField b.toRawSolenoidalField f
      (ellQVal_truncZ_bddAbove_diff_steer P hq1 (inBesovQ_of_wiener_steer P hq1 u0.toWienerField)
        (inBesovQ_of_wiener_steer P hq1 b.toWienerField))
      (ellQVal_truncZ_bddAbove_diff_steer P hq1 (inBesovQ_of_wiener_steer P hq1 b.toWienerField) hf.1)
    have hsymm : besovQDist P ⊤ b.toRawSolenoidalField f = besovQDist P ⊤ f b.toRawSolenoidalField := by
      unfold besovQDist ellQSeqNorm; congr 1; funext N; congr 1
      have : dyadicAmpDiff P b.toRawSolenoidalField f = dyadicAmpDiff P f b.toRawSolenoidalField := by
        funext j; exact dyadicAmpDiff_symm P b.toRawSolenoidalField f j
      rw [this]
    rw [hsymm] at htri
    exact ⟨u0, hpoly, by linarith, hlife⟩

end CriticalBesovNS
