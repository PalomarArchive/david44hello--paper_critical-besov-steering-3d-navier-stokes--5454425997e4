-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalBesovNS.Defs.NavierStokesFlow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

namespace CriticalBesovNS

open scoped BigOperators ComplexConjugate
open MeasureTheory Filter Topology

/-! ## Basic Euclidean / Wavevector Lemmas -/

lemma freqNormSq_nonneg (k : Freq) : 0 ≤ freqNormSq k := by
  unfold freqNormSq
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma freqNorm_nonneg (k : Freq) : 0 ≤ freqNorm k :=
  Real.sqrt_nonneg _

lemma freqNorm_sq (k : Freq) : (freqNorm k) ^ 2 = freqNormSq k :=
  Real.sq_sqrt (freqNormSq_nonneg k)

lemma freqNormSq_eq_zero_iff (k : Freq) : freqNormSq k = 0 ↔ k = 0 := by
  constructor
  · intro h
    ext i
    have hsum : ∀ j ∈ (Finset.univ : Finset (Fin 3)), ((k j : ℝ) ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp h
    have hi : ((k i : ℝ) ^ 2) = 0 := hsum i (Finset.mem_univ i)
    have hki : (k i : ℝ) = 0 := sq_eq_zero_iff.mp hi
    exact_mod_cast hki
  · intro h
    subst h
    simp [freqNormSq]

lemma freqNorm_eq_zero_iff (k : Freq) : freqNorm k = 0 ↔ k = 0 := by
  rw [freqNorm, Real.sqrt_eq_zero (freqNormSq_nonneg k), freqNormSq_eq_zero_iff]

lemma freqNorm_pos_of_ne_zero {k : Freq} (hk : k ≠ 0) : 0 < freqNorm k :=
  lt_of_le_of_ne (freqNorm_nonneg k) (Ne.symm (mt (freqNorm_eq_zero_iff k).mp hk))

lemma freqNormSq_neg (k : Freq) : freqNormSq (-k) = freqNormSq k := by
  simp [freqNormSq]

lemma freqNorm_neg (k : Freq) : freqNorm (-k) = freqNorm k := by
  simp [freqNorm, freqNormSq_neg]

lemma freqNorm_zero : freqNorm 0 = 0 := by
  simp [freqNorm, freqNormSq]

lemma norm_freqToVec3C (k : Freq) : ‖freqToVec3C k‖ = freqNorm k := by
  rw [EuclideanSpace.norm_eq, freqNorm, freqNormSq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [freqToVec3C]

lemma norm_freqToVec3R (k : Freq) : ‖freqToVec3R k‖ = freqNorm k := by
  rw [EuclideanSpace.norm_eq, freqNorm, freqNormSq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [freqToVec3R]

lemma freqNorm_add_le (k₁ k₂ : Freq) : freqNorm (k₁ + k₂) ≤ freqNorm k₁ + freqNorm k₂ := by
  rw [← norm_freqToVec3R, ← norm_freqToVec3R, ← norm_freqToVec3R]
  have h : freqToVec3R (k₁ + k₂) = freqToVec3R k₁ + freqToVec3R k₂ := by
    ext i; simp [freqToVec3R]
  rw [h]
  exact norm_add_le _ _

lemma norm_conjVec (v : Vec3C) : ‖conjVec v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [conjVec]

lemma conjVec_conjVec (v : Vec3C) : conjVec (conjVec v) = v := by
  ext i; simp [conjVec]

lemma conjVec_zero : conjVec 0 = 0 := by
  ext i; simp [conjVec]

lemma conjVec_add (u v : Vec3C) : conjVec (u + v) = conjVec u + conjVec v := by
  ext i; simp [conjVec]

lemma conjVec_sub (u v : Vec3C) : conjVec (u - v) = conjVec u - conjVec v := by
  ext i; simp [conjVec]

lemma conjVec_neg (v : Vec3C) : conjVec (-v) = -conjVec v := by
  ext i; simp [conjVec]

lemma conjVec_smul (c : ℂ) (v : Vec3C) :
    conjVec (c • v) = (starRingEnd ℂ c) • conjVec v := by
  ext i; simp [conjVec]

lemma conjVec_smul_real (c : ℝ) (v : Vec3C) :
    conjVec ((c : ℂ) • v) = (c : ℂ) • conjVec v := by
  rw [conjVec_smul]; simp

lemma conjVec_freqToVec3C (k : Freq) : conjVec (freqToVec3C k) = freqToVec3C k := by
  ext i; simp [conjVec, freqToVec3C]

lemma freqToVec3C_neg (k : Freq) : freqToVec3C (-k) = -freqToVec3C k := by
  ext i; simp [freqToVec3C]

lemma kDot_zero_left (v : Vec3C) : kDot 0 v = 0 := by simp [kDot]
lemma kDot_zero_right (k : Freq) : kDot k 0 = 0 := by simp [kDot]

lemma kDot_add_right (k : Freq) (u v : Vec3C) : kDot k (u + v) = kDot k u + kDot k v := by
  simp [kDot, mul_add, Finset.sum_add_distrib]

lemma kDot_sub_right (k : Freq) (u v : Vec3C) : kDot k (u - v) = kDot k u - kDot k v := by
  simp [kDot, mul_sub, Finset.sum_sub_distrib]

lemma kDot_neg_right (k : Freq) (v : Vec3C) : kDot k (-v) = -kDot k v := by
  simp [kDot]

lemma kDot_smul_right (k : Freq) (c : ℂ) (v : Vec3C) : kDot k (c • v) = c * kDot k v := by
  simp only [kDot, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma kDot_neg_left (k : Freq) (v : Vec3C) : kDot (-k) v = -kDot k v := by simp [kDot]

lemma kDot_conjVec (k : Freq) (v : Vec3C) :
    kDot k (conjVec v) = starRingEnd ℂ (kDot k v) := by
  simp [kDot, conjVec]

lemma kDot_freqToVec3C (k : Freq) : kDot k (freqToVec3C k) = (freqNormSq k : ℂ) := by
  simp [kDot, freqToVec3C, freqNormSq, sq]

lemma kDot_eq_inner (k : Freq) (v : Vec3C) :
    kDot k v = inner ℂ (freqToVec3C k) v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [kDot, freqToVec3C, dotProduct, mul_comm]

lemma norm_kDot_le (k : Freq) (v : Vec3C) : ‖kDot k v‖ ≤ freqNorm k * ‖v‖ := by
  rw [kDot_eq_inner, ← norm_freqToVec3C k]
  exact norm_inner_le_norm (freqToVec3C k) v

/-! ## Leray Projection Properties -/

lemma lerayProj_div_free (k : Freq) (v : Vec3C) : kDot k (lerayProj k v) = 0 := by
  unfold lerayProj
  split_ifs with hk
  · simp [kDot]
  · rw [kDot_sub_right, kDot_smul_right, kDot_freqToVec3C]
    have hsq : (freqNormSq k : ℂ) ≠ 0 := by
      exact_mod_cast (mt (freqNormSq_eq_zero_iff k).mp hk)
    field_simp [hsq]
    ring

lemma lerayProj_conj (k : Freq) (v : Vec3C) :
    lerayProj (-k) (conjVec v) = conjVec (lerayProj k v) := by
  unfold lerayProj
  split_ifs with h1 h2 h2
  · simp [conjVec_zero]
  · exact absurd (neg_eq_zero.mp h1) h2
  · exact absurd (neg_eq_zero.mpr h2) h1
  · rw [conjVec_sub, conjVec_smul, conjVec_freqToVec3C, freqToVec3C_neg, freqNormSq_neg,
        kDot_neg_left, kDot_conjVec]
    simp only [map_div₀, Complex.conj_ofReal]
    ext i
    simp [div_eq_mul_inv]

lemma lerayProj_norm_le (k : Freq) (v : Vec3C) : ‖lerayProj k v‖ ≤ ‖v‖ := by
  unfold lerayProj
  split_ifs with hk
  · simp
  · have hsq_pos : 0 < freqNormSq k :=
      lt_of_le_of_ne (freqNormSq_nonneg k) (Ne.symm (mt (freqNormSq_eq_zero_iff k).mp hk))
    set c : ℂ := kDot k v / (freqNormSq k : ℂ)
    have horth : inner ℂ (v - c • freqToVec3C k) (c • freqToVec3C k) = 0 := by
      rw [inner_smul_right]
      have h1 : inner ℂ (v - c • freqToVec3C k) (freqToVec3C k) = 0 := by
        rw [← inner_conj_symm, ← kDot_eq_inner]
        have : kDot k (v - c • freqToVec3C k) = 0 := by
          rw [kDot_sub_right, kDot_smul_right, kDot_freqToVec3C]
          have hsq : (freqNormSq k : ℂ) ≠ 0 := by exact_mod_cast hsq_pos.ne'
          dsimp [c]
          field_simp [hsq]
          ring
        rw [this, map_zero]
      rw [h1, mul_zero]
    have hpyth : ‖v‖ ^ 2 = ‖v - c • freqToVec3C k‖ ^ 2 + ‖c • freqToVec3C k‖ ^ 2 := by
      have hv : v = (v - c • freqToVec3C k) + c • freqToVec3C k := by abel
      conv_lhs => rw [hv]
      rw [norm_add_sq (𝕜 := ℂ), horth]
      simp
    have hle : ‖v - c • freqToVec3C k‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      linarith [sq_nonneg ‖c • freqToVec3C k‖]
    nlinarith [norm_nonneg (v - c • freqToVec3C k), norm_nonneg v]

lemma lerayProj_eq_self_of_kDot_zero {k : Freq} (hk : k ≠ 0) {v : Vec3C} (hv : kDot k v = 0) :
    lerayProj k v = v := by
  unfold lerayProj
  simp [hk, hv]

lemma lerayProj_add (k : Freq) (u v : Vec3C) :
    lerayProj k (u + v) = lerayProj k u + lerayProj k v := by
  unfold lerayProj
  split_ifs with hk
  · simp
  · rw [kDot_add_right, add_div, add_smul]; abel

lemma lerayProj_sub (k : Freq) (u v : Vec3C) :
    lerayProj k (u - v) = lerayProj k u - lerayProj k v := by
  unfold lerayProj
  split_ifs with hk
  · simp
  · rw [kDot_sub_right, sub_div, sub_smul]; abel

lemma lerayProj_smul (k : Freq) (c : ℂ) (v : Vec3C) :
    lerayProj k (c • v) = c • lerayProj k v := by
  unfold lerayProj
  split_ifs with hk
  · simp
  · rw [kDot_smul_right, mul_div_assoc, smul_sub, smul_smul]

lemma lerayProj_continuous (k : Freq) : Continuous (lerayProj k) := by
  let L : Vec3C →ₗ[ℂ] Vec3C :=
    { toFun := lerayProj k
      map_add' := lerayProj_add k
      map_smul' := fun c v => by simpa using lerayProj_smul k c v }
  exact (LinearMap.mkContinuous L 1 (fun v => by
    change ‖lerayProj k v‖ ≤ 1 * ‖v‖
    rw [one_mul]
    exact lerayProj_norm_le k v)).continuous

/-! ## Real Banach Space Structure on `WienerField` -/

@[ext]
lemma RawSolenoidalField.ext {u v : RawSolenoidalField} (h : ∀ k, u.hat k = v.hat k) : u = v := by
  cases u; cases v
  congr
  funext k
  exact h k

@[ext]
lemma WienerField.ext {u v : WienerField} (h : ∀ k, u.hat k = v.hat k) : u = v := by
  cases u; cases v
  congr
  exact RawSolenoidalField.ext h

@[ext]
lemma SmoothField.ext {u v : SmoothField} (h : ∀ k, u.hat k = v.hat k) : u = v := by
  cases u; cases v
  congr
  exact WienerField.ext h

instance : Zero WienerField where
  zero :=
    { hat := fun _ => 0
      summable_norm := by simp [summable_zero]
      real_symm := fun _ => by simp [conjVec_zero]
      mean_zero := rfl
      div_free := fun _ => kDot_zero_right _ }

instance : Add WienerField where
  add u v :=
    { hat := fun k => u.hat k + v.hat k
      summable_norm := (u.summable_norm.add v.summable_norm).of_nonneg_of_le
        (fun _ => norm_nonneg _) (fun k => norm_add_le _ _)
      real_symm := fun k => by rw [u.real_symm, v.real_symm, conjVec_add]
      mean_zero := by simp [u.mean_zero, v.mean_zero]
      div_free := fun k => by rw [kDot_add_right, u.div_free, v.div_free, add_zero] }

instance : Neg WienerField where
  neg u :=
    { hat := fun k => -u.hat k
      summable_norm := by simpa using u.summable_norm
      real_symm := fun k => by rw [u.real_symm, conjVec_neg]
      mean_zero := by simp [u.mean_zero]
      div_free := fun k => by rw [kDot_neg_right, u.div_free, neg_zero] }

instance : Sub WienerField where
  sub u v :=
    { hat := fun k => u.hat k - v.hat k
      summable_norm := (u.summable_norm.add v.summable_norm).of_nonneg_of_le
        (fun _ => norm_nonneg _) (fun k => norm_sub_le _ _)
      real_symm := fun k => by rw [u.real_symm, v.real_symm, conjVec_sub]
      mean_zero := by simp [u.mean_zero, v.mean_zero]
      div_free := fun k => by rw [kDot_sub_right, u.div_free, v.div_free, sub_zero] }

instance : SMul ℝ WienerField where
  smul c u :=
    { hat := fun k => (c : ℂ) • u.hat k
      summable_norm := by
        simpa [norm_smul] using u.summable_norm.mul_left ‖(c : ℂ)‖
      real_symm := fun k => by rw [u.real_symm, conjVec_smul_real]
      mean_zero := by simp [u.mean_zero]
      div_free := fun k => by rw [kDot_smul_right, u.div_free, mul_zero] }

@[simp] lemma WienerField.zero_hat (k : Freq) : (0 : WienerField).hat k = 0 := rfl
@[simp] lemma WienerField.add_hat (u v : WienerField) (k : Freq) :
    (u + v).hat k = u.hat k + v.hat k := rfl
@[simp] lemma WienerField.neg_hat (u : WienerField) (k : Freq) :
    (-u).hat k = -u.hat k := rfl
@[simp] lemma WienerField.sub_hat (u v : WienerField) (k : Freq) :
    (u - v).hat k = u.hat k - v.hat k := rfl
@[simp] lemma WienerField.smul_hat (c : ℝ) (u : WienerField) (k : Freq) :
    (c • u).hat k = (c : ℂ) • u.hat k := rfl

instance : AddCommGroup WienerField where
  add_assoc a b c := by apply WienerField.ext; intro k; exact add_assoc (a.hat k) (b.hat k) (c.hat k)
  zero_add a := by apply WienerField.ext; intro k; exact zero_add (a.hat k)
  add_zero a := by apply WienerField.ext; intro k; exact add_zero (a.hat k)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply WienerField.ext; intro k; exact neg_add_cancel (a.hat k)
  add_comm a b := by apply WienerField.ext; intro k; exact add_comm (a.hat k) (b.hat k)
  sub_eq_add_neg a b := by apply WienerField.ext; intro k; exact sub_eq_add_neg (a.hat k) (b.hat k)

instance : Module ℝ WienerField where
  one_smul a := by
    apply WienerField.ext; intro k
    change ((1 : ℝ) : ℂ) • a.hat k = a.hat k; simp
  mul_smul r s a := by
    apply WienerField.ext; intro k
    change (((r * s : ℝ) : ℂ) • a.hat k) = ((r : ℂ) • ((s : ℂ) • a.hat k))
    rw [Complex.ofReal_mul, mul_smul]
  smul_zero r := by
    apply WienerField.ext; intro k
    change (r : ℂ) • (0 : Vec3C) = 0; exact smul_zero _
  smul_add r a b := by
    apply WienerField.ext; intro k
    change (r : ℂ) • (a.hat k + b.hat k) = (r : ℂ) • a.hat k + (r : ℂ) • b.hat k
    exact smul_add _ _ _
  add_smul r s a := by
    apply WienerField.ext; intro k
    change (((r + s : ℝ) : ℂ) • a.hat k) = (r : ℂ) • a.hat k + (s : ℂ) • a.hat k
    rw [Complex.ofReal_add, add_smul]
  zero_smul a := by
    apply WienerField.ext; intro k
    change ((0 : ℝ) : ℂ) • a.hat k = 0; simp

lemma wienerNorm_nonneg (v : WienerField) : 0 ≤ wienerNorm v :=
  tsum_nonneg (fun _ => norm_nonneg _)

lemma norm_hat_le_wienerNorm (v : WienerField) (k : Freq) : ‖v.hat k‖ ≤ wienerNorm v :=
  Summable.le_tsum v.summable_norm k (fun _ _ => norm_nonneg _)

lemma wienerNorm_eq_zero_iff (v : WienerField) : wienerNorm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    apply WienerField.ext
    intro k
    have hle := norm_hat_le_wienerNorm v k
    have h0 : ‖v.hat k‖ = 0 := le_antisymm (h ▸ hle) (norm_nonneg _)
    exact norm_eq_zero.mp h0
  · intro h
    subst h
    simp [wienerNorm]

lemma wienerNorm_add_le (u v : WienerField) :
    wienerNorm (u + v) ≤ wienerNorm u + wienerNorm v := by
  unfold wienerNorm
  rw [← (u.summable_norm.tsum_add v.summable_norm)]
  exact Summable.tsum_le_tsum (fun k => norm_add_le _ _) (u + v).summable_norm
    (u.summable_norm.add v.summable_norm)

lemma wienerNorm_neg (u : WienerField) : wienerNorm (-u) = wienerNorm u := by
  simp [wienerNorm]

lemma wienerNorm_smul (c : ℝ) (u : WienerField) :
    wienerNorm (c • u) = |c| * wienerNorm u := by
  unfold wienerNorm
  simp only [WienerField.smul_hat, norm_smul, Complex.norm_real, Real.norm_eq_abs, tsum_mul_left]

lemma wienerDist_eq_norm_sub (u v : WienerField) : wienerDist u v = wienerNorm (u - v) := rfl

noncomputable instance : Norm WienerField where
  norm := wienerNorm

noncomputable instance : Dist WienerField where
  dist := wienerDist

noncomputable instance : NormedAddCommGroup WienerField where
  dist_self x := by change wienerNorm (x - x) = 0; rw [sub_self, wienerNorm_eq_zero_iff]
  dist_comm x y := by
    change wienerNorm (x - y) = wienerNorm (y - x)
    rw [← wienerNorm_neg (x - y), neg_sub]
  dist_triangle x y z := by
    change wienerNorm (x - z) ≤ wienerNorm (x - y) + wienerNorm (y - z)
    have : x - z = (x - y) + (y - z) := by abel
    rw [this]
    exact wienerNorm_add_le _ _
  eq_of_dist_eq_zero {x y} h := by
    change wienerNorm (x - y) = 0 at h
    exact sub_eq_zero.mp ((wienerNorm_eq_zero_iff (x - y)).mp h)
  dist_eq x y := by
    change wienerNorm (x - y) = wienerNorm (-x + y)
    rw [← wienerNorm_neg (x - y)]
    congr 1
    abel

instance : NormedSpace ℝ WienerField where
  norm_smul_le c u := by
    change wienerNorm (c • u) ≤ ‖c‖ * wienerNorm u
    rw [wienerNorm_smul, Real.norm_eq_abs]

lemma WienerField.norm_eq (v : WienerField) : ‖v‖ = wienerNorm v := rfl
lemma WienerField.dist_eq (u v : WienerField) : dist u v = wienerDist u v := rfl

/-- `WienerField` is a complete metric space (direct proof without `lp` coercion overhead). -/
instance : CompleteSpace WienerField := by
  refine Metric.complete_of_cauchySeq_tendsto ?_
  intro u hu
  have hpt_cauchy : ∀ k : Freq, CauchySeq (fun n => (u n).hat k) := by
    intro k
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (norm_hat_le_wienerNorm (u m - u n) k) (hN m hm n hn)
  have hpt_lim : ∀ k : Freq, ∃ L : Vec3C, Tendsto (fun n => (u n).hat k) atTop (nhds L) :=
    fun k => cauchySeq_tendsto_of_complete (hpt_cauchy k)
  choose L hL using hpt_lim
  have hfin_tail : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ S : Finset Freq,
      ∑ k ∈ S, ‖(u m).hat k - L k‖ ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun m hm S => ?_⟩
    have htend : Tendsto (fun n => ∑ k ∈ S, ‖(u m).hat k - (u n).hat k‖) atTop
        (nhds (∑ k ∈ S, ‖(u m).hat k - L k‖)) :=
      tendsto_finsetSum S (fun k _ => (tendsto_const_nhds.sub (hL k)).norm)
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hsum_le : ∑ k ∈ S, ‖(u m).hat k - (u n).hat k‖ ≤ wienerNorm (u m - u n) :=
      Summable.sum_le_tsum S (fun _ _ => norm_nonneg _) (u m - u n).summable_norm
    exact le_trans hsum_le (hN m hm n hn).le
  obtain ⟨N₀, hN₀⟩ := hfin_tail 1 zero_lt_one
  have hsumm_L : Summable (fun k : Freq => ‖L k‖) := by
    refine summable_of_sum_le (c := wienerNorm (u N₀) + 1) (fun _ => norm_nonneg _) (fun S => ?_)
    have h1 : ∑ k ∈ S, ‖L k‖ ≤ ∑ k ∈ S, ‖(u N₀).hat k‖ + ∑ k ∈ S, ‖(u N₀).hat k - L k‖ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun k _ => ?_)
      have htri : L k = (u N₀).hat k - ((u N₀).hat k - L k) := by abel
      conv_lhs => rw [htri]
      exact norm_sub_le _ _
    have h2 : ∑ k ∈ S, ‖(u N₀).hat k‖ ≤ wienerNorm (u N₀) :=
      Summable.sum_le_tsum S (fun _ _ => norm_nonneg _) (u N₀).summable_norm
    have h3 : ∑ k ∈ S, ‖(u N₀).hat k - L k‖ ≤ 1 := hN₀ N₀ (le_refl N₀) S
    exact (by linarith : ∑ k ∈ S, ‖L k‖ ≤ wienerNorm (u N₀) + 1)
  have hreal : ∀ k : Freq, L (-k) = conjVec (L k) := by
    intro k
    have h1 := hL (-k)
    have hcont : Continuous conjVec := by
      rw [continuous_iff_continuousAt]
      intro v; rw [Metric.continuousAt_iff]
      intro ε hε; refine ⟨ε, hε, fun w hw => ?_⟩
      rw [dist_eq_norm] at hw ⊢
      rw [← conjVec_sub, norm_conjVec]; exact hw
    have h2 : Tendsto (fun n => conjVec ((u n).hat k)) atTop (nhds (conjVec (L k))) :=
      (hcont.tendsto (L k)).comp (hL k)
    have heq : (fun n => (u n).hat (-k)) = (fun n => conjVec ((u n).hat k)) := by
      funext n; exact (u n).real_symm k
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hzero : L 0 = 0 := by
    have h1 := hL 0
    have heq : (fun n => (u n).hat 0) = fun _ => (0 : Vec3C) := by
      funext n; exact (u n).mean_zero
    rw [heq] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hdiv : ∀ k : Freq, kDot k (L k) = 0 := by
    intro k
    have hcont : Continuous (kDot k) := by
      unfold kDot
      exact continuous_finsetSum _ (fun i _ => continuous_const.mul ((EuclideanSpace.proj i).continuous))
    have h1 : Tendsto (fun n => kDot k ((u n).hat k)) atTop (nhds (kDot k (L k))) :=
      (hcont.tendsto (L k)).comp (hL k)
    have heq : (fun n => kDot k ((u n).hat k)) = fun _ => (0 : ℂ) := by
      funext n; exact (u n).div_free k
    rw [heq] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  let v : WienerField :=
    { hat := L
      summable_norm := hsumm_L
      real_symm := hreal
      mean_zero := hzero
      div_free := hdiv }
  refine ⟨v, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hfin_tail (ε / 2) (by linarith)
  refine ⟨N, fun m hm => ?_⟩
  have hle : wienerNorm (u m - v) ≤ ε / 2 :=
    (u m - v).summable_norm.tsum_le_of_sum_le (fun S => hN m hm S)
  exact lt_of_le_of_lt hle (by linarith)

/-! ## Heat Semigroup on `WienerField` -/

/-- Heat semigroup `e^{tΔ} v` as a `WienerField` for `t ≥ 0`. -/
noncomputable def heatField (t : ℝ) (ht : 0 ≤ t) (v : WienerField) : WienerField where
  hat := heatHat t v
  summable_norm := v.summable_norm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
    unfold heatHat
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [sq_nonneg (2 * Real.pi * freqNorm k)]
    nlinarith [norm_nonneg (v.hat k)])
  real_symm := fun k => by
    unfold heatHat
    rw [freqNorm_neg, v.real_symm, conjVec_smul_real]
  mean_zero := by simp [heatHat, v.mean_zero]
  div_free := fun k => by rw [heatHat, kDot_smul_right, v.div_free, mul_zero]

lemma heatField_zero (v : WienerField) : heatField 0 (le_refl 0) v = v := by
  apply WienerField.ext; intro k; simp [heatField, heatHat]

lemma heatField_add_time {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (v : WienerField) :
    heatField (s + t) (add_nonneg hs ht) v = heatField s hs (heatField t ht v) := by
  apply WienerField.ext; intro k
  change ((Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (s + t)) : ℝ) : ℂ) • v.hat k =
    ((Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * s) : ℝ) : ℂ) •
      (((Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) : ℝ) : ℂ) • v.hat k)
  rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 1
  congr 1
  congr 1
  ring

lemma heatField_norm_le {t : ℝ} (ht : 0 ≤ t) (v : WienerField) :
    ‖heatField t ht v‖ ≤ ‖v‖ := by
  change wienerNorm (heatField t ht v) ≤ wienerNorm v
  unfold wienerNorm
  refine Summable.tsum_le_tsum (fun k => ?_) (heatField t ht v).summable_norm v.summable_norm
  simp only [heatField, heatHat, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg (2 * Real.pi * freqNorm k)]
  nlinarith [norm_nonneg (v.hat k)]

lemma heatField_add {t : ℝ} (ht : 0 ≤ t) (u v : WienerField) :
    heatField t ht (u + v) = heatField t ht u + heatField t ht v := by
  apply WienerField.ext; intro k; simp [heatField, heatHat, smul_add]

lemma heatField_sub {t : ℝ} (ht : 0 ≤ t) (u v : WienerField) :
    heatField t ht (u - v) = heatField t ht u - heatField t ht v := by
  apply WienerField.ext; intro k; simp [heatField, heatHat, smul_sub]

/-- Strong continuity of `t ↦ heatField t v` at `t = 0` on `WienerField`. -/
lemma heatField_tendsto_zero (v : WienerField) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, (ht : 0 ≤ t) → t < δ →
      ‖heatField t ht v - v‖ < ε := by
  have htail : ∃ S : Finset Freq, ∑' k : ((S : Set Freq)ᶜ : Set Freq), ‖v.hat k.1‖ < ε / 4 := by
    obtain ⟨S, hS'⟩ := Metric.tendsto_atTop.mp v.summable_norm.hasSum (ε / 4) (by linarith)
    refine ⟨S, ?_⟩
    have hsplit : (∑ x ∈ S, ‖v.hat x‖) + ∑' x : ((S : Set Freq)ᶜ : Set Freq), ‖v.hat x.1‖ =
        ∑' x : Freq, ‖v.hat x‖ :=
      v.summable_norm.sum_add_tsum_compl (s := S)
    have h1 := hS' S (Finset.Subset.refl S)
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  obtain ⟨S, hS⟩ := htail
  have hfin : ∀ k ∈ S, ∃ δ_k > 0, ∀ t : ℝ, 0 ≤ t → t < δ_k →
      |Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) - 1| * ‖v.hat k‖ <
        ε / (2 * (S.card + 1 : ℝ)) := by
    intro k _
    have hcont : ContinuousAt (fun t : ℝ =>
        |Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) - 1| * ‖v.hat k‖) 0 := by
      fun_prop
    have hval : |Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * 0) - 1| * ‖v.hat k‖ = 0 := by simp
    have hpos : 0 < ε / (2 * (S.card + 1 : ℝ)) := by positivity
    obtain ⟨δ_k, hδk, hbound⟩ := Metric.continuousAt_iff.mp hcont _ hpos
    refine ⟨δ_k, hδk, fun t ht hlt => ?_⟩
    have ht_dist : dist t 0 < δ_k := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht]; exact hlt
    have := hbound ht_dist
    rw [hval, Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))] at this
    exact this
  choose δf hδf_pos hδf_bd using hfin
  let δ : ℝ := if hne : S.Nonempty then S.inf' hne (fun k => if hk : k ∈ S then δf k hk else 1) else 1
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]; intro k hk; simp [hk, hδf_pos k hk]
    · norm_num
  refine ⟨δ, hδ_pos, fun t ht hlt => ?_⟩
  change wienerNorm (heatField t ht v - v) < ε
  unfold wienerNorm
  rw [← (heatField t ht v - v).summable_norm.sum_add_tsum_compl (s := S)]
  have hterm : ∀ k : Freq, ‖(heatField t ht v - v).hat k‖ =
      |Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) - 1| * ‖v.hat k‖ := by
    intro k
    simp only [WienerField.sub_hat, heatField, heatHat]
    have : ((Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) : ℂ) • v.hat k) - v.hat k =
        (((Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) - 1 : ℝ) : ℂ) • v.hat k) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    rw [this, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hsum_S : ∑ k ∈ S, ‖(heatField t ht v - v).hat k‖ < ε / 2 := by
    by_cases hne : S.Nonempty
    · calc ∑ k ∈ S, ‖(heatField t ht v - v).hat k‖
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
            linarith
        _ = (S.card : ℝ) * (ε / (2 * (S.card + 1 : ℝ))) := by simp
        _ < ε / 2 := by
            have hcard : (S.card : ℝ) < (S.card : ℝ) + 1 := by linarith
            have hpos : 0 < (S.card : ℝ) + 1 := by positivity
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp; linarith
  have htail_le : ∑' k : ((S : Set Freq)ᶜ : Set Freq), ‖(heatField t ht v - v).hat k.1‖ ≤
      2 * ∑' k : ((S : Set Freq)ᶜ : Set Freq), ‖v.hat k.1‖ := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k => ?_)
      ((heatField t ht v - v).summable_norm.subtype _)
      ((v.summable_norm.subtype _).mul_left 2)
    rw [hterm]
    have h1 : Real.exp (-(2 * Real.pi * freqNorm k.1) ^ 2 * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (2 * Real.pi * freqNorm k.1)]
    have h0 : 0 ≤ Real.exp (-(2 * Real.pi * freqNorm k.1) ^ 2 * t) := (Real.exp_pos _).le
    have habs : |Real.exp (-(2 * Real.pi * freqNorm k.1) ^ 2 * t) - 1| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith
    nlinarith [norm_nonneg (v.hat k.1)]
  linarith

/-- Strong continuity of `t ↦ heatField (max 0 t) v` on `[0, ∞)`. -/
lemma heatField_continuousOn (v : WienerField) :
    ContinuousOn (fun t : ℝ => heatField (max 0 t) (le_max_left 0 t) v) (Set.Ici (0 : ℝ)) := by
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hbd⟩ := heatField_tendsto_zero v ε hε
  refine ⟨δ, hδ, fun t ht hlt => ?_⟩
  rw [Real.dist_eq] at hlt
  rw [dist_eq_norm]
  have ht0_nn : 0 ≤ t₀ := ht₀
  have ht_nn : 0 ≤ t := ht
  rcases le_total t₀ t with hle | hle
  · have hmax1 : max 0 t = (t - t₀) + t₀ := by rw [max_eq_right ht_nn]; ring
    have hmax0 : max 0 t₀ = t₀ := max_eq_right ht0_nn
    have hdiff : heatField (max 0 t) (le_max_left 0 t) v -
        heatField (max 0 t₀) (le_max_left 0 t₀) v =
        heatField t₀ ht0_nn (heatField (t - t₀) (sub_nonneg.mpr hle) v - v) := by
      apply WienerField.ext; intro k
      simp only [WienerField.sub_hat, heatField, heatHat, hmax1, hmax0, smul_sub, smul_smul]
      congr 1
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 1
      congr 1
      congr 1
      ring
    rw [hdiff]
    calc ‖heatField t₀ ht0_nn (heatField (t - t₀) (sub_nonneg.mpr hle) v - v)‖
        ≤ ‖heatField (t - t₀) (sub_nonneg.mpr hle) v - v‖ := heatField_norm_le ht0_nn _
      _ < ε := hbd (t - t₀) (sub_nonneg.mpr hle) (by rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hlt; exact hlt)
  · have hmax1 : max 0 t₀ = (t₀ - t) + t := by rw [max_eq_right ht0_nn]; ring
    have hmax0 : max 0 t = t := max_eq_right ht_nn
    have hdiff : heatField (max 0 t) (le_max_left 0 t) v -
        heatField (max 0 t₀) (le_max_left 0 t₀) v =
        -(heatField t ht_nn (heatField (t₀ - t) (sub_nonneg.mpr hle) v - v)) := by
      apply WienerField.ext; intro k
      simp only [WienerField.sub_hat, WienerField.neg_hat, heatField, heatHat, hmax1, hmax0,
        smul_sub, smul_smul, neg_sub]
      congr 1
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 1
      congr 1
      congr 1
      ring
    rw [hdiff, norm_neg]
    calc ‖heatField t ht_nn (heatField (t₀ - t) (sub_nonneg.mpr hle) v - v)‖
        ≤ ‖heatField (t₀ - t) (sub_nonneg.mpr hle) v - v‖ := heatField_norm_le ht_nn _
      _ < ε := hbd (t₀ - t) (sub_nonneg.mpr hle)
          (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hlt; exact hlt)

/-- Uniform strong continuity of `heatField` at `t = 0` on any totally bounded set `K ⊂ A`. -/
lemma heatField_uniform_tendsto_zero {K : Set WienerField}
    (hK : ∀ ε : ℝ, 0 < ε → ∃ S : Finset WienerField,
      (∀ w ∈ S, w ∈ K) ∧ ∀ v ∈ K, ∃ w ∈ S, wienerDist v w < ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, (ht : 0 ≤ t) → t < δ → ∀ v ∈ K,
      ‖heatField t ht v - v‖ < ε := by
  classical
  obtain ⟨S, _, hnet⟩ := hK (ε / 3) (by linarith)
  have hfin : ∀ w ∈ S, ∃ δ_w > 0, ∀ t : ℝ, (ht : 0 ≤ t) → t < δ_w →
      ‖heatField t ht w - w‖ < ε / 3 :=
    fun w _ => heatField_tendsto_zero w (ε / 3) (by linarith)
  choose δf hδf_pos hδf_bd using hfin
  let δ : ℝ := if hne : S.Nonempty then S.inf' hne (fun w => if hw : w ∈ S then δf w hw else 1) else 1
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]; intro w hw; simp [hw, hδf_pos w hw]
    · norm_num
  refine ⟨δ, hδ_pos, fun t ht hlt v hv => ?_⟩
  obtain ⟨w, hwS, hvw⟩ := hnet v hv
  have hlt_w : t < δf w hwS := by
    have hne : S.Nonempty := ⟨w, hwS⟩
    have hle : δ ≤ δf w hwS := by
      have hδ_eq : δ = S.inf' hne (fun j => if hj : j ∈ S then δf j hj else 1) := by
        dsimp [δ]; split_ifs; rfl
      rw [hδ_eq]
      have h1 := Finset.inf'_le (f := fun j => if hj : j ∈ S then δf j hj else 1) hwS
      have h2 : (if hj : w ∈ S then δf w hj else 1) = δf w hwS := by split_ifs; rfl
      exact h2 ▸ h1
    linarith
  have heq : heatField t ht v - v =
      heatField t ht (v - w) + (heatField t ht w - w) + (w - v) := by
    rw [heatField_sub]; abel
  have h1 : ‖heatField t ht v - v‖ ≤
      ‖heatField t ht (v - w)‖ + ‖heatField t ht w - w‖ + ‖w - v‖ := by
    rw [heq]
    calc ‖heatField t ht (v - w) + (heatField t ht w - w) + (w - v)‖
        ≤ ‖heatField t ht (v - w) + (heatField t ht w - w)‖ + ‖w - v‖ := norm_add_le _ _
      _ ≤ ‖heatField t ht (v - w)‖ + ‖heatField t ht w - w‖ + ‖w - v‖ := by
          linarith [norm_add_le (heatField t ht (v - w)) (heatField t ht w - w)]
  have h2 : ‖heatField t ht (v - w)‖ ≤ ‖v - w‖ := heatField_norm_le ht (v - w)
  have h3 : ‖v - w‖ < ε / 3 := hvw
  have h4 : ‖w - v‖ < ε / 3 := by rw [norm_sub_rev]; exact h3
  have h5 : ‖heatField t ht w - w‖ < ε / 3 := hδf_bd w hwS t ht hlt_w
  linarith

/-! ## Elementary Exponential-Kernel Bounds -/

lemma rho_exp_neg_sq_le_core {a ρ : ℝ} (ha : 0 < a) (hρ : 0 ≤ ρ) :
    ρ * Real.exp (-a * ρ ^ 2) ≤ (2 * Real.exp 1) ^ (-(1 / 2 : ℝ)) * a ^ (-(1 / 2 : ℝ)) := by
  have h2a : 0 < 2 * a := by linarith
  have h1 : 2 * a * ρ ^ 2 ≤ Real.exp (2 * a * ρ ^ 2 - 1) := by
    linarith [Real.add_one_le_exp (2 * a * ρ ^ 2 - 1)]
  have hsq : (ρ * Real.exp (-a * ρ ^ 2)) ^ 2 ≤ (2 * Real.exp 1 * a)⁻¹ := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have hmul : 2 * a * ρ ^ 2 * Real.exp (-(2 * a * ρ ^ 2)) ≤ (Real.exp 1)⁻¹ := by
      have hexp_pos : 0 < Real.exp (-(2 * a * ρ ^ 2)) := Real.exp_pos _
      calc 2 * a * ρ ^ 2 * Real.exp (-(2 * a * ρ ^ 2))
          ≤ Real.exp (2 * a * ρ ^ 2 - 1) * Real.exp (-(2 * a * ρ ^ 2)) :=
            mul_le_mul_of_nonneg_right h1 hexp_pos.le
        _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
        _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
    have heq : (2 : ℕ) * (-a * ρ ^ 2) = -(2 * a * ρ ^ 2) := by push_cast; ring
    rw [heq]
    have hdiv : ρ ^ 2 * Real.exp (-(2 * a * ρ ^ 2)) ≤ (Real.exp 1)⁻¹ / (2 * a) := by
      rw [le_div_iff₀ h2a]; linarith
    calc ρ ^ 2 * Real.exp (-(2 * a * ρ ^ 2))
        ≤ (Real.exp 1)⁻¹ / (2 * a) := hdiv
      _ = (2 * Real.exp 1 * a)⁻¹ := by field_simp
  have hrhs_nonneg : 0 ≤ (2 * Real.exp 1) ^ (-(1 / 2 : ℝ)) * a ^ (-(1 / 2 : ℝ)) := by positivity
  have hrhs_sq : ((2 * Real.exp 1) ^ (-(1 / 2 : ℝ)) * a ^ (-(1 / 2 : ℝ))) ^ 2 =
      (2 * Real.exp 1 * a)⁻¹ := by
    rw [mul_pow, ← Real.rpow_natCast ((2 * Real.exp 1) ^ _), ← Real.rpow_natCast (a ^ _),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul ha.le]
    norm_num
    rw [Real.rpow_neg_one, Real.rpow_neg_one]
    field_simp
  have hlhs_nonneg : 0 ≤ ρ * Real.exp (-a * ρ ^ 2) := mul_nonneg hρ (Real.exp_pos _).le
  nlinarith [sq_nonneg (ρ * Real.exp (-a * ρ ^ 2) -
    (2 * Real.exp 1) ^ (-(1 / 2 : ℝ)) * a ^ (-(1 / 2 : ℝ)))]

lemma u_exp_sub_sq_le_one_core {u : ℝ} :
    u * Real.exp (u - u ^ 2) ≤ 1 := by
  have h1 : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
  calc u * Real.exp (u - u ^ 2)
      ≤ Real.exp (u - 1) * Real.exp (u - u ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (-(u - 1) ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (u - 1)])
    _ = 1 := Real.exp_zero

lemma rho_gevrey_kernel_le {a ρ : ℝ} (ha : 0 < a) (_hρ : 0 ≤ ρ) :
    ρ * Real.exp (Real.sqrt a * ρ - a * ρ ^ 2) ≤ a ^ (-(1 / 2 : ℝ)) := by
  have hsq : Real.sqrt a > 0 := Real.sqrt_pos.mpr ha
  set u := Real.sqrt a * ρ
  have hu2 : u ^ 2 = a * ρ ^ 2 := by
    dsimp [u]; rw [mul_pow, Real.sq_sqrt ha.le]
  have h : u * Real.exp (u - a * ρ ^ 2) ≤ 1 := by
    rw [← hu2]; exact u_exp_sub_sq_le_one_core
  have hrw : a ^ (-(1 / 2 : ℝ)) = (Real.sqrt a)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ha.le]
  rw [hrw]
  calc ρ * Real.exp (Real.sqrt a * ρ - a * ρ ^ 2)
      = (Real.sqrt a)⁻¹ * (u * Real.exp (u - a * ρ ^ 2)) := by
        dsimp [u]; field_simp [hsq.ne']
    _ ≤ (Real.sqrt a)⁻¹ * 1 := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hsq.le)
    _ = (Real.sqrt a)⁻¹ := mul_one _

/-! ## Convolution & Bilinear `divTensorHat` Bounds -/

lemma summable_conv_norm (f g : WienerField) (k : Freq) :
    Summable (fun p : Freq => ‖f.hat p‖ * ‖g.hat (k - p)‖) := by
  refine (f.summable_norm.mul_right (wienerNorm g)).of_nonneg_of_le
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun p => ?_)
  exact mul_le_mul_of_nonneg_left (norm_hat_le_wienerNorm g (k - p)) (norm_nonneg _)

lemma summable_divTensor_term (f g : WienerField) (k : Freq) :
    Summable (fun p : Freq => (kDot k (g.hat (k - p))) • f.hat p) := by
  refine Summable.of_norm ?_
  refine ((summable_conv_norm f g k).mul_left (freqNorm k)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun p => ?_)
  rw [norm_smul]
  have h1 := norm_kDot_le k (g.hat (k - p))
  nlinarith [norm_nonneg (f.hat p)]

lemma norm_divTensorHat_le (f g : WienerField) (k : Freq) :
    ‖divTensorHat f g k‖ ≤
      2 * Real.pi * freqNorm k * ∑' p : Freq, ‖f.hat p‖ * ‖g.hat (k - p)‖ := by
  unfold divTensorHat
  rw [norm_smul]
  have hconst : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hconst]
  have htsum : ‖∑' p : Freq, (kDot k (g.hat (k - p))) • f.hat p‖ ≤
      freqNorm k * ∑' p : Freq, ‖f.hat p‖ * ‖g.hat (k - p)‖ := by
    calc ‖∑' p : Freq, (kDot k (g.hat (k - p))) • f.hat p‖
        ≤ ∑' p : Freq, ‖(kDot k (g.hat (k - p))) • f.hat p‖ :=
          norm_tsum_le_tsum_norm (summable_divTensor_term f g k).norm
      _ ≤ ∑' p : Freq, freqNorm k * (‖f.hat p‖ * ‖g.hat (k - p)‖) := by
          refine Summable.tsum_le_tsum (fun p => ?_) (summable_divTensor_term f g k).norm
            ((summable_conv_norm f g k).mul_left (freqNorm k))
          rw [norm_smul]
          have h1 := norm_kDot_le k (g.hat (k - p))
          nlinarith [norm_nonneg (f.hat p)]
      _ = freqNorm k * ∑' p : Freq, ‖f.hat p‖ * ‖g.hat (k - p)‖ := tsum_mul_left
  nlinarith [Real.pi_pos]

/-- Discrete Young convolution inequality on `ℤ³`:
`∑_k ∑_p ‖f̂(p)‖ ‖ĝ(k - p)‖ = ‖f‖_A ‖g‖_A`. -/
lemma summable_and_tsum_conv_norm (f g : WienerField) :
    Summable (fun k : Freq => ∑' p : Freq, ‖f.hat p‖ * ‖g.hat (k - p)‖) ∧
    (∑' k : Freq, ∑' p : Freq, ‖f.hat p‖ * ‖g.hat (k - p)‖) = wienerNorm f * wienerNorm g := by
  let e : Freq × Freq ≃ Freq × Freq :=
    { toFun := fun x => (x.1 + x.2, x.1)
      invFun := fun y => (y.2, y.1 - y.2)
      left_inv := fun ⟨p, q⟩ => by ext <;> simp
      right_inv := fun ⟨k, p⟩ => by ext <;> simp }
  have hprod : Summable (fun x : Freq × Freq => ‖f.hat x.1‖ * ‖g.hat x.2‖) :=
    f.summable_norm.mul_of_nonneg g.summable_norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hcomp : Summable (fun y : Freq × Freq => ‖f.hat y.2‖ * ‖g.hat (y.1 - y.2)‖) := by
    change Summable ((fun x : Freq × Freq => ‖f.hat x.1‖ * ‖g.hat x.2‖) ∘ e.symm)
    exact hprod.comp_injective e.symm.injective
  have houter : Summable (fun k : Freq => ∑' p : Freq, ‖f.hat p‖ * ‖g.hat (k - p)‖) :=
    hcomp.prod
  refine ⟨houter, ?_⟩
  rw [← hcomp.tsum_prod]
  have heq : (∑' y : Freq × Freq, ‖f.hat y.2‖ * ‖g.hat (y.1 - y.2)‖) =
      ∑' x : Freq × Freq, ‖f.hat x.1‖ * ‖g.hat x.2‖ :=
    e.symm.tsum_eq (fun x : Freq × Freq => ‖f.hat x.1‖ * ‖g.hat x.2‖)
  rw [heq, hprod.tsum_prod]
  simp_rw [tsum_mul_left]
  rw [tsum_mul_right]
  rfl

lemma divTensorHat_real_symm (f g : WienerField) (k : Freq) :
    divTensorHat f g (-k) = conjVec (divTensorHat f g k) := by
  unfold divTensorHat
  rw [conjVec_smul]
  have hI : starRingEnd ℂ (2 * Real.pi * Complex.I) = -(2 * Real.pi * Complex.I) := by
    simp [map_mul, map_ofNat]
  rw [hI, neg_smul]
  let clm : Vec3C →L[ℝ] Vec3C :=
    LinearMap.mkContinuous
      { toFun := conjVec
        map_add' := conjVec_add
        map_smul' := fun r v => by simpa using conjVec_smul_real r v }
      1 (fun v => by simp [norm_conjVec])
  have hconj_tsum : conjVec (∑' p : Freq, (kDot k (g.hat (k - p))) • f.hat p) =
      ∑' p : Freq, conjVec ((kDot k (g.hat (k - p))) • f.hat p) :=
    clm.map_tsum (summable_divTensor_term f g k)
  rw [hconj_tsum]
  have hneg : (∑' p : Freq, (kDot (-k) (g.hat (-k - p))) • f.hat p) =
      ∑' p : Freq, (kDot (-k) (g.hat (-(k - p)))) • f.hat (-p) := by
    have h1 := (Equiv.neg Freq).tsum_eq (fun p => (kDot (-k) (g.hat (-k - p))) • f.hat p)
    rw [← h1]
    congr 1; funext p
    change (kDot (-k) (g.hat (-k - -p))) • f.hat (-p) = _
    have : -k - -p = -(k - p) := by abel
    rw [this]
  rw [hneg, ← smul_neg, ← tsum_neg]
  congr 1
  congr 1
  funext p
  rw [g.real_symm, f.real_symm, kDot_neg_left, kDot_conjVec, conjVec_smul]
  simp [neg_smul]

lemma divTensorHat_add_left (f₁ f₂ g : WienerField) (k : Freq) :
    divTensorHat (f₁ + f₂) g k = divTensorHat f₁ g k + divTensorHat f₂ g k := by
  unfold divTensorHat
  rw [← smul_add]
  congr 1
  rw [← (summable_divTensor_term f₁ g k).tsum_add (summable_divTensor_term f₂ g k)]
  congr 1; funext p
  simp [smul_add]

lemma divTensorHat_add_right (f g₁ g₂ : WienerField) (k : Freq) :
    divTensorHat f (g₁ + g₂) k = divTensorHat f g₁ k + divTensorHat f g₂ k := by
  unfold divTensorHat
  rw [← smul_add]
  congr 1
  rw [← (summable_divTensor_term f g₁ k).tsum_add (summable_divTensor_term f g₂ k)]
  congr 1; funext p
  simp [kDot_add_right, add_smul]

lemma divTensorHat_sub_left (f₁ f₂ g : WienerField) (k : Freq) :
    divTensorHat (f₁ - f₂) g k = divTensorHat f₁ g k - divTensorHat f₂ g k := by
  unfold divTensorHat
  rw [← smul_sub]
  congr 1
  rw [← (summable_divTensor_term f₁ g k).tsum_sub (summable_divTensor_term f₂ g k)]
  congr 1; funext p
  simp [smul_sub]

lemma divTensorHat_sub_right (f g₁ g₂ : WienerField) (k : Freq) :
    divTensorHat f (g₁ - g₂) k = divTensorHat f g₁ k - divTensorHat f g₂ k := by
  unfold divTensorHat
  rw [← smul_sub]
  congr 1
  rw [← (summable_divTensor_term f g₁ k).tsum_sub (summable_divTensor_term f g₂ k)]
  congr 1; funext p
  simp [kDot_sub_right, sub_smul]

lemma divTensorHat_continuousOn {s : Set ℝ} {f g : ℝ → WienerField}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (k : Freq) :
    ContinuousOn (fun t : ℝ => divTensorHat (f t) (g t) k) s := by
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hcoef : 0 ≤ 2 * Real.pi * freqNorm k :=
    mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (freqNorm_nonneg k)
  let M : ℝ := 2 * Real.pi * freqNorm k * (‖f t₀‖ + ‖g t₀‖ + 1) + 1
  have hM : 0 < M := by
    have : 0 ≤ ‖f t₀‖ + ‖g t₀‖ + 1 := by linarith [norm_nonneg (f t₀), norm_nonneg (g t₀)]
    dsimp [M]; nlinarith
  have hη : 0 < min 1 (ε / M) := lt_min zero_lt_one (div_pos hε hM)
  obtain ⟨δ₁, hδ₁, hf₁⟩ := Metric.continuousWithinAt_iff.mp (hf t₀ ht₀) (min 1 (ε / M)) hη
  obtain ⟨δ₂, hδ₂, hg₁⟩ := Metric.continuousWithinAt_iff.mp (hg t₀ ht₀) (min 1 (ε / M)) hη
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hlt => ?_⟩
  have hf_lt : ‖f t - f t₀‖ < min 1 (ε / M) := by
    rw [← dist_eq_norm]; exact hf₁ ht (lt_of_lt_of_le hlt (min_le_left _ _))
  have hg_lt : ‖g t - g t₀‖ < min 1 (ε / M) := by
    rw [← dist_eq_norm]; exact hg₁ ht (lt_of_lt_of_le hlt (min_le_right _ _))
  have hdiff : divTensorHat (f t) (g t) k - divTensorHat (f t₀) (g t₀) k =
      divTensorHat (f t - f t₀) (g t) k + divTensorHat (f t₀) (g t - g t₀) k := by
    rw [divTensorHat_sub_left, divTensorHat_sub_right]; abel
  rw [dist_eq_norm, hdiff]
  have hconv_le : ∀ u v : WienerField,
      (∑' p : Freq, ‖u.hat p‖ * ‖v.hat (k - p)‖) ≤ ‖u‖ * ‖v‖ := by
    intro u v
    have h1 := summable_and_tsum_conv_norm u v
    calc ∑' p : Freq, ‖u.hat p‖ * ‖v.hat (k - p)‖
        ≤ ∑' j : Freq, ∑' p : Freq, ‖u.hat p‖ * ‖v.hat (j - p)‖ :=
          Summable.le_tsum h1.1 k (fun _ _ =>
            tsum_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      _ = ‖u‖ * ‖v‖ := h1.2
  have h1 : ‖divTensorHat (f t - f t₀) (g t) k‖ ≤ 2 * Real.pi * freqNorm k * (‖f t - f t₀‖ * ‖g t‖) :=
    (norm_divTensorHat_le (f t - f t₀) (g t) k).trans (mul_le_mul_of_nonneg_left (hconv_le _ _) hcoef)
  have h2 : ‖divTensorHat (f t₀) (g t - g t₀) k‖ ≤ 2 * Real.pi * freqNorm k * (‖f t₀‖ * ‖g t - g t₀‖) :=
    (norm_divTensorHat_le (f t₀) (g t - g t₀) k).trans (mul_le_mul_of_nonneg_left (hconv_le _ _) hcoef)
  have hg_lt1 : ‖g t - g t₀‖ < 1 := lt_of_lt_of_le hg_lt (min_le_left _ _)
  have hg_bd : ‖g t‖ ≤ ‖g t₀‖ + 1 := by
    have := norm_sub_norm_le (g t) (g t₀)
    linarith
  have hδ : max ‖f t - f t₀‖ ‖g t - g t₀‖ < ε / M :=
    max_lt (lt_of_lt_of_le hf_lt (min_le_right _ _)) (lt_of_lt_of_le hg_lt (min_le_right _ _))
  calc ‖divTensorHat (f t - f t₀) (g t) k + divTensorHat (f t₀) (g t - g t₀) k‖
      ≤ ‖divTensorHat (f t - f t₀) (g t) k‖ + ‖divTensorHat (f t₀) (g t - g t₀) k‖ := norm_add_le _ _
    _ ≤ 2 * Real.pi * freqNorm k * (‖f t - f t₀‖ * ‖g t‖ + ‖f t₀‖ * ‖g t - g t₀‖) := by linarith
    _ ≤ 2 * Real.pi * freqNorm k * (max ‖f t - f t₀‖ ‖g t - g t₀‖ * (‖f t₀‖ + ‖g t₀‖ + 1)) := by
        apply mul_le_mul_of_nonneg_left _ hcoef
        have hle1 : ‖f t - f t₀‖ * ‖g t‖ ≤ max ‖f t - f t₀‖ ‖g t - g t₀‖ * (‖g t₀‖ + 1) :=
          mul_le_mul (le_max_left _ _) hg_bd (norm_nonneg _)
            (le_trans (norm_nonneg _) (le_max_left _ _))
        have hle2 : ‖f t₀‖ * ‖g t - g t₀‖ ≤ max ‖f t - f t₀‖ ‖g t - g t₀‖ * ‖f t₀‖ := by
          rw [mul_comm ‖f t₀‖]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
        linarith
    _ ≤ M * max ‖f t - f t₀‖ ‖g t - g t₀‖ := by
        dsimp [M]; nlinarith [le_max_left ‖f t - f t₀‖ ‖g t - g t₀‖, norm_nonneg (f t - f t₀)]
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hδ hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

/-! ## Duhamel Bilinear Operator `duhamelField` and Estimate Eq. (5) -/

/-- Absolute constant `C_B0 = (2 e)^{-1/2}` in the bilinear estimate Eq. (5). -/
noncomputable def cB0 : ℝ := (2 * Real.exp 1) ^ (-(1 / 2 : ℝ))

lemma cB0_pos : 0 < cB0 := by
  unfold cB0; positivity

lemma intervalIntegral_rpow_neg_half {t : ℝ} (_ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ))) = 2 * Real.sqrt t := by
  rw [intervalIntegral.integral_comp_sub_left (fun u => u ^ (-(1 / 2 : ℝ))) t]
  simp only [sub_zero, sub_self]
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
  rw [Real.zero_rpow (by norm_num)]
  norm_num
  rw [Real.sqrt_eq_rpow]
  ring

lemma intervalIntegrable_rpow_neg_half {t : ℝ} (_ht : 0 ≤ t) :
    IntervalIntegrable (fun s : ℝ => (t - s) ^ (-(1 / 2 : ℝ))) volume 0 t := by
  have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
  have h2 : IntervalIntegrable (fun s : ℝ => (t - s) ^ (-(1 / 2 : ℝ))) volume (t - 0) (t - t) :=
    h1.comp_sub_left t
  simp only [sub_zero, sub_self] at h2
  exact h2.symm

lemma continuousOn_complex_smul_vec3c {S : Set ℝ} {a : ℝ → ℂ} {b : ℝ → Vec3C}
    (ha : ContinuousOn a S) (hb : ContinuousOn b S) :
    ContinuousOn (fun s => a s • b s) S :=
  ha.smul hb

lemma duhamelIntegrand_continuousOn {T : ℝ}
    {f g : ℝ → WienerField}
    (hf : ContinuousOn f (Set.Icc 0 T)) (hg : ContinuousOn g (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (k : Freq) :
    ContinuousOn (fun s =>
      (Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) •
        lerayProj k (divTensorHat (f s) (g s) k)) (Set.Icc 0 t) := by
  have hIcc_sub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have h1 : ContinuousOn (fun s : ℝ => (Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ))
      (Set.Icc 0 t) :=
    (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))).continuousOn
  have h2 : ContinuousOn (fun s : ℝ => lerayProj k (divTensorHat (f s) (g s) k)) (Set.Icc 0 t) :=
    (lerayProj_continuous k).comp_continuousOn
      (divTensorHat_continuousOn (hf.mono hIcc_sub) (hg.mono hIcc_sub) k)
  exact continuousOn_complex_smul_vec3c h1 h2

/-- Bilinear Duhamel estimate Eq. (5): for continuous `f, g : [0, T] → A` and `t ∈ [0, T]`,
`duhamelHat f g t` defines a `WienerField` with norm bounded by
`cB0 * ∫_0^t (t - s)^{-1/2} ‖f s‖ ‖g s‖ ds`. -/
lemma duhamelHat_summable_and_bound {T : ℝ} (_hT : 0 ≤ T)
    {f g : ℝ → WienerField}
    (hf : ContinuousOn f (Set.Icc 0 T)) (hg : ContinuousOn g (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Summable (fun k : Freq => ‖duhamelHat f g t k‖) ∧
    (∑' k : Freq, ‖duhamelHat f g t k‖) ≤
      cB0 * ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * ‖f s‖ * ‖g s‖ := by
  have hIcc_sub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hcont_norm : ContinuousOn (fun s => ‖f s‖ * ‖g s‖) (Set.Icc 0 t) :=
    ContinuousOn.mul (hf.mono hIcc_sub).norm (hg.mono hIcc_sub).norm
  have hint_rhs : IntervalIntegrable
      (fun s => (t - s) ^ (-(1 / 2 : ℝ)) * (‖f s‖ * ‖g s‖)) volume 0 t := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_norm
    have hint0 := (intervalIntegrable_rpow_neg_half ht.1).mul_const M
    refine IntervalIntegrable.mono_fun' hint0 ?_ ?_
    · have hm1 : AEStronglyMeasurable (fun s => (t - s) ^ (-(1 / 2 : ℝ)))
          (volume.restrict (Set.uIoc 0 t)) := by
        rw [Set.uIoc_of_le ht.1]
        exact (intervalIntegrable_rpow_neg_half ht.1).1.aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun s => ‖f s‖ * ‖g s‖)
          (volume.restrict (Set.uIoc 0 t)) := by
        rw [Set.uIoc_of_le ht.1]
        exact (hcont_norm.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      exact hm1.mul hm2
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      rw [Set.uIoc_of_le ht.1] at hs
      have hts : 0 ≤ (t - s) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith [hs.2]) _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hts]
      have hbd := hM s ⟨hs.1.le, hs.2⟩
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hbd) hts
  have hfin_bound : ∀ S : Finset Freq,
      ∑ k ∈ S, ‖duhamelHat f g t k‖ ≤
        cB0 * ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * ‖f s‖ * ‖g s‖ := by
    intro S
    have hcont_k := duhamelIntegrand_continuousOn hf hg ht
    have hnorm_k : ∀ k : Freq, ‖duhamelHat f g t k‖ ≤
        ∫ s in (0 : ℝ)..t, ‖(Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) •
          lerayProj k (divTensorHat (f s) (g s) k)‖ := by
      intro k
      unfold duhamelHat
      rw [norm_neg]
      exact intervalIntegral.norm_integral_le_integral_norm ht.1
    have hpt_ae : ∀ s ∈ Set.Ioo (0 : ℝ) t,
        ∑ k ∈ S, ‖(Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) •
            lerayProj k (divTensorHat (f s) (g s) k)‖ ≤
          cB0 * ((t - s) ^ (-(1 / 2 : ℝ)) * (‖f s‖ * ‖g s‖)) := by
      intro s hs
      have hts_pos : 0 < t - s := by linarith [hs.2]
      have hpt : ∀ k : Freq,
          ‖(Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) •
            lerayProj k (divTensorHat (f s) (g s) k)‖ ≤
          cB0 * (t - s) ^ (-(1 / 2 : ℝ)) *
            (∑' p : Freq, ‖(f s).hat p‖ * ‖(g s).hat (k - p)‖) := by
        intro k
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hL := lerayProj_norm_le k (divTensorHat (f s) (g s) k)
        have hD := norm_divTensorHat_le (f s) (g s) k
        have hker := rho_exp_neg_sq_le_core (a := t - s) (ρ := 2 * Real.pi * freqNorm k) hts_pos
          (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (freqNorm_nonneg k))
        have hexp_eq : -(2 * Real.pi * freqNorm k) ^ 2 * (t - s) =
            -(t - s) * (2 * Real.pi * freqNorm k) ^ 2 := by ring
        rw [hexp_eq]
        have hconv_nn : 0 ≤ ∑' p : Freq, ‖(f s).hat p‖ * ‖(g s).hat (k - p)‖ :=
          tsum_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        calc Real.exp (-(t - s) * (2 * Real.pi * freqNorm k) ^ 2) *
              ‖lerayProj k (divTensorHat (f s) (g s) k)‖
            ≤ Real.exp (-(t - s) * (2 * Real.pi * freqNorm k) ^ 2) *
              (2 * Real.pi * freqNorm k * ∑' p : Freq, ‖(f s).hat p‖ * ‖(g s).hat (k - p)‖) :=
              mul_le_mul_of_nonneg_left (hL.trans hD) (Real.exp_pos _).le
          _ = (2 * Real.pi * freqNorm k *
                Real.exp (-(t - s) * (2 * Real.pi * freqNorm k) ^ 2)) *
              (∑' p : Freq, ‖(f s).hat p‖ * ‖(g s).hat (k - p)‖) := by ring
          _ ≤ (cB0 * (t - s) ^ (-(1 / 2 : ℝ))) *
              (∑' p : Freq, ‖(f s).hat p‖ * ‖(g s).hat (k - p)‖) :=
              mul_le_mul_of_nonneg_right hker hconv_nn
      have hY := summable_and_tsum_conv_norm (f s) (g s)
      calc ∑ k ∈ S, ‖(Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) •
              lerayProj k (divTensorHat (f s) (g s) k)‖
          ≤ ∑ k ∈ S, cB0 * (t - s) ^ (-(1 / 2 : ℝ)) *
              (∑' p : Freq, ‖(f s).hat p‖ * ‖(g s).hat (k - p)‖) :=
            Finset.sum_le_sum (fun k _ => hpt k)
        _ = cB0 * (t - s) ^ (-(1 / 2 : ℝ)) *
              ∑ k ∈ S, (∑' p : Freq, ‖(f s).hat p‖ * ‖(g s).hat (k - p)‖) := by
            rw [← Finset.mul_sum]
        _ ≤ cB0 * (t - s) ^ (-(1 / 2 : ℝ)) *
              (∑' k : Freq, ∑' p : Freq, ‖(f s).hat p‖ * ‖(g s).hat (k - p)‖) := by
            apply mul_le_mul_of_nonneg_left
              (Summable.sum_le_tsum S (fun _ _ =>
                tsum_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))) hY.1)
              (mul_nonneg cB0_pos.le (Real.rpow_nonneg hts_pos.le _))
        _ = cB0 * ((t - s) ^ (-(1 / 2 : ℝ)) * (‖f s‖ * ‖g s‖)) := by
            rw [hY.2]; change cB0 * (t - s) ^ (-(1 / 2 : ℝ)) * (wienerNorm (f s) * wienerNorm (g s)) =
              cB0 * ((t - s) ^ (-(1 / 2 : ℝ)) * (wienerNorm (f s) * wienerNorm (g s))); ring
    calc ∑ k ∈ S, ‖duhamelHat f g t k‖
        ≤ ∑ k ∈ S, ∫ s in (0 : ℝ)..t,
            ‖(Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) •
              lerayProj k (divTensorHat (f s) (g s) k)‖ :=
          Finset.sum_le_sum (fun k _ => hnorm_k k)
      _ = ∫ s in (0 : ℝ)..t, ∑ k ∈ S,
            ‖(Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) •
              lerayProj k (divTensorHat (f s) (g s) k)‖ := by
          rw [intervalIntegral.integral_finsetSum]
          intro k _
          exact ((hcont_k k).norm).intervalIntegrable_of_Icc ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, cB0 * ((t - s) ^ (-(1 / 2 : ℝ)) * (‖f s‖ * ‖g s‖)) := by
          refine intervalIntegral.integral_mono_ae_restrict ht.1
            ((continuousOn_finsetSum S (fun k _ => (hcont_k k).norm)).intervalIntegrable_of_Icc ht.1)
            (hint_rhs.const_mul cB0) ?_
          have hne_pt : ∀ a : ℝ, ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) t)), s ≠ a := by
            intro a
            rw [ae_iff]
            have hset : {s : ℝ | ¬ s ≠ a} = {a} := by ext s; simp
            rw [hset]
            exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) bot_le
          filter_upwards [ae_restrict_mem measurableSet_Icc, hne_pt 0, hne_pt t] with s hs hs0 hst
          exact hpt_ae s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hst⟩
      _ = cB0 * ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * ‖f s‖ * ‖g s‖ := by
          rw [intervalIntegral.integral_const_mul]
          congr 1; apply intervalIntegral.integral_congr; intro s _; ring
  have hsumm : Summable (fun k : Freq => ‖duhamelHat f g t k‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) hfin_bound
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hfin_bound⟩

/-- Construct `duhamelField f g t : WienerField` for continuous `f, g` on `[0, T]`. -/
noncomputable def duhamelField {T : ℝ} (hT : 0 ≤ T)
    {f g : ℝ → WienerField}
    (hf : ContinuousOn f (Set.Icc 0 T)) (hg : ContinuousOn g (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : WienerField where
  hat := duhamelHat f g t
  summable_norm := (duhamelHat_summable_and_bound hT hf hg ht).1
  real_symm := fun k => by
    unfold duhamelHat
    rw [conjVec_neg]
    congr 1
    let clm : Vec3C →L[ℝ] Vec3C :=
      LinearMap.mkContinuous
        { toFun := conjVec
          map_add' := conjVec_add
          map_smul' := fun r v => by simpa using conjVec_smul_real r v }
        1 (fun v => by simp [norm_conjVec])
    have hint : IntervalIntegrable (fun s =>
        (Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) •
          lerayProj k (divTensorHat (f s) (g s) k)) volume 0 t :=
      (duhamelIntegrand_continuousOn hf hg ht k).intervalIntegrable_of_Icc ht.1
    have hcomm := clm.intervalIntegral_comp_comm hint
    change _ = clm (∫ s in (0 : ℝ)..t, _)
    rw [← hcomm]
    apply intervalIntegral.integral_congr
    intro s _
    change (Real.exp (-(2 * Real.pi * freqNorm (-k)) ^ 2 * (t - s)) : ℂ) •
        lerayProj (-k) (divTensorHat (f s) (g s) (-k)) =
      conjVec ((Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) •
        lerayProj k (divTensorHat (f s) (g s) k))
    rw [freqNorm_neg, divTensorHat_real_symm, lerayProj_conj, conjVec_smul_real]
  mean_zero := by simp [duhamelHat, lerayProj]
  div_free := fun k => by
    unfold duhamelHat
    rw [kDot_neg_right, neg_eq_zero]
    let clm : Vec3C →L[ℝ] ℂ :=
      LinearMap.mkContinuous
        { toFun := kDot k
          map_add' := kDot_add_right k
          map_smul' := fun r v => by simpa [Complex.real_smul] using kDot_smul_right k (r : ℂ) v }
        (freqNorm k) (norm_kDot_le k)
    have hint : IntervalIntegrable (fun s =>
        (Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) •
          lerayProj k (divTensorHat (f s) (g s) k)) volume 0 t :=
      (duhamelIntegrand_continuousOn hf hg ht k).intervalIntegrable_of_Icc ht.1
    change clm (∫ s in (0 : ℝ)..t, _) = 0
    rw [← clm.intervalIntegral_comp_comm hint]
    have hzero : (fun s => clm ((Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) •
        lerayProj k (divTensorHat (f s) (g s) k))) = fun _ => (0 : ℂ) := by
      funext s
      change kDot k _ = 0
      rw [kDot_smul_right, lerayProj_div_free, mul_zero]
    rw [hzero, intervalIntegral.integral_zero]

lemma duhamelField_norm_le {T : ℝ} (hT : 0 ≤ T)
    {f g : ℝ → WienerField}
    (hf : ContinuousOn f (Set.Icc 0 T)) (hg : ContinuousOn g (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖duhamelField hT hf hg ht‖ ≤
      cB0 * ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * ‖f s‖ * ‖g s‖ :=
  (duhamelHat_summable_and_bound hT hf hg ht).2

lemma duhamelField_norm_le_sup {T : ℝ} (hT : 0 ≤ T)
    {f g : ℝ → WienerField}
    (hf : ContinuousOn f (Set.Icc 0 T)) (hg : ContinuousOn g (Set.Icc 0 T))
    {Mf Mg : ℝ} (hMf : 0 ≤ Mf) (_hMg : 0 ≤ Mg)
    (hf_bd : ∀ s ∈ Set.Icc 0 T, ‖f s‖ ≤ Mf) (hg_bd : ∀ s ∈ Set.Icc 0 T, ‖g s‖ ≤ Mg)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖duhamelField hT hf hg ht‖ ≤ 2 * cB0 * Real.sqrt t * Mf * Mg := by
  have h1 := duhamelField_norm_le hT hf hg ht
  have hint_const : IntervalIntegrable (fun s => (t - s) ^ (-(1 / 2 : ℝ)) * Mf * Mg) volume 0 t :=
    ((intervalIntegrable_rpow_neg_half ht.1).mul_const Mf).mul_const Mg
  have hIcc_sub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hcont_norm : ContinuousOn (fun s => ‖f s‖ * ‖g s‖) (Set.Icc 0 t) :=
    ContinuousOn.mul (hf.mono hIcc_sub).norm (hg.mono hIcc_sub).norm
  have hint_lhs : IntervalIntegrable (fun s => (t - s) ^ (-(1 / 2 : ℝ)) * ‖f s‖ * ‖g s‖) volume 0 t := by
    have : (fun s => (t - s) ^ (-(1 / 2 : ℝ)) * ‖f s‖ * ‖g s‖) =
        fun s => (t - s) ^ (-(1 / 2 : ℝ)) * (‖f s‖ * ‖g s‖) := by funext s; ring
    rw [this]
    refine IntervalIntegrable.mono_fun' ((intervalIntegrable_rpow_neg_half ht.1).mul_const (Mf * Mg)) ?_ ?_
    · have hm1 : AEStronglyMeasurable (fun s => (t - s) ^ (-(1 / 2 : ℝ)))
          (volume.restrict (Set.uIoc 0 t)) := by
        rw [Set.uIoc_of_le ht.1]
        exact (intervalIntegrable_rpow_neg_half ht.1).1.aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun s => ‖f s‖ * ‖g s‖)
          (volume.restrict (Set.uIoc 0 t)) := by
        rw [Set.uIoc_of_le ht.1]
        exact (hcont_norm.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      exact hm1.mul hm2
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      rw [Set.uIoc_of_le ht.1] at hs
      have hts : 0 ≤ (t - s) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith [hs.2]) _
      have hfg_nn : 0 ≤ ‖f s‖ * ‖g s‖ := mul_nonneg (norm_nonneg (f s)) (norm_nonneg (g s))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hts, abs_of_nonneg hfg_nn]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hf_bd s (hIcc_sub ⟨hs.1.le, hs.2⟩)) (hg_bd s (hIcc_sub ⟨hs.1.le, hs.2⟩))
          (norm_nonneg (g s)) hMf) hts
  have hmono : (∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * ‖f s‖ * ‖g s‖) ≤
      ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * Mf * Mg := by
    refine intervalIntegral.integral_mono_ae_restrict ht.1 hint_lhs hint_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hts : 0 ≤ (t - s) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith [hs.2]) _
    have hsT : s ∈ Set.Icc 0 T := hIcc_sub hs
    have hm := mul_le_mul (hf_bd s hsT) (hg_bd s hsT) (norm_nonneg (g s)) hMf
    calc (t - s) ^ (-(1 / 2 : ℝ)) * ‖f s‖ * ‖g s‖
        = (t - s) ^ (-(1 / 2 : ℝ)) * (‖f s‖ * ‖g s‖) := by ring
      _ ≤ (t - s) ^ (-(1 / 2 : ℝ)) * (Mf * Mg) := mul_le_mul_of_nonneg_left hm hts
      _ = (t - s) ^ (-(1 / 2 : ℝ)) * Mf * Mg := by ring
  have heval : (∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * Mf * Mg) =
      2 * Real.sqrt t * Mf * Mg := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral_rpow_neg_half ht.1]
  calc ‖duhamelField hT hf hg ht‖
      ≤ cB0 * ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) * ‖f s‖ * ‖g s‖ := h1
    _ ≤ cB0 * (2 * Real.sqrt t * Mf * Mg) := by
        rw [← heval]; exact mul_le_mul_of_nonneg_left hmono cB0_pos.le
    _ = 2 * cB0 * Real.sqrt t * Mf * Mg := by ring

lemma duhamelHat_sub_left {T : ℝ}
    {f₁ f₂ g : ℝ → WienerField}
    (hf₁ : ContinuousOn f₁ (Set.Icc 0 T)) (hf₂ : ContinuousOn f₂ (Set.Icc 0 T))
    (hg : ContinuousOn g (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (k : Freq) :
    duhamelHat (fun s => f₁ s - f₂ s) g t k = duhamelHat f₁ g t k - duhamelHat f₂ g t k := by
  unfold duhamelHat
  have h1 := (duhamelIntegrand_continuousOn hf₁ hg ht k).intervalIntegrable_of_Icc (μ := volume) ht.1
  have h2 := (duhamelIntegrand_continuousOn hf₂ hg ht k).intervalIntegrable_of_Icc (μ := volume) ht.1
  have hsub := intervalIntegral.integral_sub h1 h2
  have hsign : -(∫ s in (0 : ℝ)..t,
      (Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) •
        lerayProj k (divTensorHat (f₁ s) (g s) k)) -
      -(∫ s in (0 : ℝ)..t,
        (Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) •
          lerayProj k (divTensorHat (f₂ s) (g s) k)) =
      -((∫ s in (0 : ℝ)..t,
          (Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) •
            lerayProj k (divTensorHat (f₁ s) (g s) k)) -
        (∫ s in (0 : ℝ)..t,
          (Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) •
            lerayProj k (divTensorHat (f₂ s) (g s) k))) := by abel
  rw [hsign, ← hsub]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [divTensorHat_sub_left, lerayProj_sub, smul_sub]

lemma duhamelHat_sub_right {T : ℝ}
    {f g₁ g₂ : ℝ → WienerField}
    (hf : ContinuousOn f (Set.Icc 0 T))
    (hg₁ : ContinuousOn g₁ (Set.Icc 0 T)) (hg₂ : ContinuousOn g₂ (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (k : Freq) :
    duhamelHat f (fun s => g₁ s - g₂ s) t k = duhamelHat f g₁ t k - duhamelHat f g₂ t k := by
  unfold duhamelHat
  have h1 := (duhamelIntegrand_continuousOn hf hg₁ ht k).intervalIntegrable_of_Icc (μ := volume) ht.1
  have h2 := (duhamelIntegrand_continuousOn hf hg₂ ht k).intervalIntegrable_of_Icc (μ := volume) ht.1
  have hsub := intervalIntegral.integral_sub h1 h2
  have hsign : -(∫ s in (0 : ℝ)..t,
      (Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) •
        lerayProj k (divTensorHat (f s) (g₁ s) k)) -
      -(∫ s in (0 : ℝ)..t,
        (Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) •
          lerayProj k (divTensorHat (f s) (g₂ s) k)) =
      -((∫ s in (0 : ℝ)..t,
          (Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) •
            lerayProj k (divTensorHat (f s) (g₁ s) k)) -
        (∫ s in (0 : ℝ)..t,
          (Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t - s)) : ℂ) •
            lerayProj k (divTensorHat (f s) (g₂ s) k))) := by abel
  rw [hsign, ← hsub]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [divTensorHat_sub_right, lerayProj_sub, smul_sub]

/-- Semigroup splitting of `duhamelHat` at `t₁ ≤ t₂`:
`ℬ(f, g)(t₂) = e^{(t₂ - t₁)Δ} ℬ(f, g)(t₁) + ℬ(f(· + t₁), g(· + t₁))(t₂ - t₁)`. -/
lemma duhamelHat_split {T : ℝ}
    {f g : ℝ → WienerField}
    (hf : ContinuousOn f (Set.Icc 0 T)) (hg : ContinuousOn g (Set.Icc 0 T))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 T) (ht₂ : t₂ ∈ Set.Icc 0 T) (hle : t₁ ≤ t₂) (k : Freq) :
    duhamelHat f g t₂ k =
      (Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t₂ - t₁)) : ℂ) • duhamelHat f g t₁ k +
      duhamelHat (fun s => f (s + t₁)) (fun s => g (s + t₁)) (t₂ - t₁) k := by
  unfold duhamelHat
  have hint_full := (duhamelIntegrand_continuousOn hf hg ht₂ k).intervalIntegrable_of_Icc (μ := volume) ht₂.1
  have h1 : IntervalIntegrable (fun s =>
      (Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t₂ - s)) : ℂ) •
        lerayProj k (divTensorHat (f s) (g s) k)) volume 0 t₁ :=
    hint_full.mono_set (by rw [Set.uIcc_of_le ht₁.1, Set.uIcc_of_le ht₂.1]; exact Set.Icc_subset_Icc_right hle)
  have h2 : IntervalIntegrable (fun s =>
      (Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t₂ - s)) : ℂ) •
        lerayProj k (divTensorHat (f s) (g s) k)) volume t₁ t₂ :=
    hint_full.mono_set (by rw [Set.uIcc_of_le hle, Set.uIcc_of_le ht₂.1]; exact Set.Icc_subset_Icc_left ht₁.1)
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  rw [← hadd, neg_add]
  congr 1
  · rw [smul_neg]
    congr 1
    rw [← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 1; congr 1; congr 1; ring
  · congr 1
    have hshift := intervalIntegral.integral_comp_add_right
      (f := fun x : ℝ => (Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (t₂ - x)) : ℂ) •
        lerayProj k (divTensorHat (f x) (g x) k)) (a := 0) (b := t₂ - t₁) t₁
    simp only [zero_add, sub_add_cancel] at hshift
    rw [← hshift]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    have : t₂ - (s + t₁) = t₂ - t₁ - s := by ring
    rw [this]

/-- Continuity of `t ↦ duhamelField f g t` on `[0, T]` in `WienerField`. -/
lemma duhamelField_continuousOn {T : ℝ} (hT : 0 ≤ T)
    {f g : ℝ → WienerField}
    (hf : ContinuousOn f (Set.Icc 0 T)) (hg : ContinuousOn g (Set.Icc 0 T)) :
    ContinuousOn (fun t : ℝ =>
      if ht : t ∈ Set.Icc 0 T then duhamelField hT hf hg ht else 0) (Set.Icc 0 T) := by
  obtain ⟨Mf, hMf_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  obtain ⟨Mg, hMg_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let M : ℝ := max (max Mf 0) (max Mg 0) + 1
  have hM_pos : 0 < M := by positivity
  have hf_bd : ∀ s ∈ Set.Icc 0 T, ‖f s‖ ≤ M := fun s hs => by
    have h1 := hMf_bd s hs
    have h2 : Mf ≤ max Mf 0 := le_max_left Mf 0
    have h3 : max Mf 0 ≤ max (max Mf 0) (max Mg 0) := le_max_left _ _
    change ‖f s‖ ≤ max (max Mf 0) (max Mg 0) + 1
    linarith
  have hg_bd : ∀ s ∈ Set.Icc 0 T, ‖g s‖ ≤ M := fun s hs => by
    have h1 := hMg_bd s hs
    have h2 : Mg ≤ max Mg 0 := le_max_left Mg 0
    have h3 : max Mg 0 ≤ max (max Mf 0) (max Mg 0) := le_max_right _ _
    change ‖g s‖ ≤ max (max Mf 0) (max Mg 0) + 1
    linarith
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hheat⟩ := heatField_tendsto_zero (duhamelField hT hf hg ht₀) (ε / 2) (by linarith)
  let δ₂ : ℝ := (ε / (4 * cB0 * M * M)) ^ 2
  have hδ₂ : 0 < δ₂ := by
    have : 0 < 4 * cB0 * M * M := by have := cB0_pos; positivity
    positivity
  -- Also handle t < t₀: use a uniform heat modulus on the compact segment or split!
  -- Wait: for t < t₀, `duhamel(t₀) - duhamel(t) = (e^{(t₀-t)Δ} - I) duhamel(t) + ∫_t^{t₀}`!
  -- Better: to avoid needing uniform heat modulus on `t`, write:
  -- `duhamel(t₀) - duhamel(t) = (e^{(t₀-t)Δ} - I) duhamel(t₀) + (e^{(t₀-t)Δ} - I)(duhamel(t) - duhamel(t₀))`? No,
  -- simply write `duhamel(t₀) - duhamel(t)` for `t ≤ t₀` using `duhamelHat_split`:
  -- Wait: if `t ≤ t₀`, `duhamel(t₀) = e^{(t₀-t)Δ} duhamel(t) + tail`, which gives `e^{(t₀-t)Δ} duhamel(t)`!
  -- Even simpler: for `t ≤ t₀`, pick `S : Finset Freq` with tail of `duhamel(t₀)` small? No, pick `r < t₀`!
  -- Wait: for `t₀ = 0`, `t ≥ t₀` ALWAYS holds! For `t₀ > 0`, pick `t_ref`? Even easier:
  -- For `t ≤ t₀`, `duhamelHat f g t k` is bounded modewise by `cB0 * (t - s)^(-1/2)` — Wait:
  -- on `Sᶜ`, `∑_{k ∉ S} ‖duhamel(t) k‖` is UNIFORMLY small in `t ∈ [0, T]`? Not obviously without compact `f([0,T])`!
  -- YES!! `f '' [0, T]` and `g '' [0, T]` ARE COMPACT in `WienerField`!!
  -- Even simpler: for `t ≤ t₀`, notice `duhamel(t) = ∫_0^t e^{(t-s)Δ} F(s) ds`.
  -- For ANY `η > 0`, split `[0, t₀]` at `t₀ - η` (when `t₀ > 0`):
  -- For `t ∈ [t₀ - η, t₀]`, write `duhamel(t) = e^{(t - (t₀ - η))Δ} duhamel(t₀ - η) + tail(t₀ - η, t)`
  -- and `duhamel(t₀) = e^{η Δ} duhamel(t₀ - η) + tail(t₀ - η, t₀)`!!
  -- WHOA!! LOOK AT THAT IDENTITY!!
  -- `duhamel(t) - duhamel(t₀) = (e^{(t - a)Δ} - e^{(t₀ - a)Δ}) duhamel(a) + tail(a, t) - tail(a, t₀)`
  -- where `a = max 0 (t₀ - η)` IS A SINGLE FIXED POINT independent of `t`!!
  let η : ℝ := min ((ε / (16 * cB0 * M * M)) ^ 2) (1 : ℝ)
  have hη_pos : 0 < η := by
    have : 0 < 16 * cB0 * M * M := by have := cB0_pos; positivity
    exact lt_min (by positivity) zero_lt_one
  let a : ℝ := max 0 (t₀ - η / 2)
  have ha_mem : a ∈ Set.Icc 0 T := ⟨le_max_left _ _, max_le hT (by linarith [ht₀.2])⟩
  have ha_le : a ≤ t₀ := max_le ht₀.1 (by linarith)
  have ht0_sub_a : t₀ - a ≤ η / 2 := by
    dsimp [a]; linarith [le_max_right (0 : ℝ) (t₀ - η / 2)]
  obtain ⟨δ_a, hδ_a, hheat_a⟩ := heatField_tendsto_zero (duhamelField hT hf hg ha_mem) (ε / 4) (by linarith)
  let δ : ℝ := min (min δ₁ δ₂) (min δ_a (η / 2))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ_a (by linarith))
  refine ⟨δ, hδ_pos, fun t ht hlt => ?_⟩
  simp only [ht, ht₀, ↓reduceDIte, dist_eq_norm]
  rw [Real.dist_eq] at hlt
  have htail_bd : ∀ {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ Set.Icc 0 T) (hu₂ : u₂ ∈ Set.Icc 0 T) (hle : u₁ ≤ u₂),
      ‖duhamelField hT hf hg hu₂ -
        heatField (u₂ - u₁) (sub_nonneg.mpr hle) (duhamelField hT hf hg hu₁)‖ ≤
      2 * cB0 * Real.sqrt (u₂ - u₁) * M * M := by
    intro u₁ u₂ hu₁ hu₂ hle
    have hshift_f : ContinuousOn (fun s => f (s + u₁)) (Set.Icc 0 (u₂ - u₁)) :=
      hf.comp (continuous_id.add continuous_const).continuousOn (fun s hs => ⟨by linarith [hs.1, hu₁.1], by linarith [hs.2, hu₂.2]⟩)
    have hshift_g : ContinuousOn (fun s => g (s + u₁)) (Set.Icc 0 (u₂ - u₁)) :=
      hg.comp (continuous_id.add continuous_const).continuousOn (fun s hs => ⟨by linarith [hs.1, hu₁.1], by linarith [hs.2, hu₂.2]⟩)
    have heq : duhamelField hT hf hg hu₂ -
        heatField (u₂ - u₁) (sub_nonneg.mpr hle) (duhamelField hT hf hg hu₁) =
        duhamelField (sub_nonneg.mpr hle) hshift_f hshift_g ⟨sub_nonneg.mpr hle, le_refl _⟩ := by
      apply WienerField.ext; intro k
      change duhamelHat f g u₂ k -
        (Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * (u₂ - u₁)) : ℂ) • duhamelHat f g u₁ k =
        duhamelHat (fun s => f (s + u₁)) (fun s => g (s + u₁)) (u₂ - u₁) k
      rw [duhamelHat_split hf hg hu₁ hu₂ hle k]
      abel
    rw [heq]
    exact duhamelField_norm_le_sup (sub_nonneg.mpr hle) hshift_f hshift_g hM_pos.le hM_pos.le
      (fun s hs => hf_bd (s + u₁) ⟨by linarith [hs.1, hu₁.1], by linarith [hs.2, hu₂.2]⟩)
      (fun s hs => hg_bd (s + u₁) ⟨by linarith [hs.1, hu₁.1], by linarith [hs.2, hu₂.2]⟩)
      ⟨sub_nonneg.mpr hle, le_refl _⟩
  rcases le_total t₀ t with hle | hle
  · have hlt1 : t - t₀ < δ₁ := by
      have := lt_of_lt_of_le hlt (le_trans (min_le_left _ _) (min_le_left _ _))
      rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at this
    have hlt2 : t - t₀ < δ₂ := by
      have := lt_of_lt_of_le hlt (le_trans (min_le_left _ _) (min_le_right _ _))
      rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at this
    have hsplit : duhamelField hT hf hg ht - duhamelField hT hf hg ht₀ =
        (duhamelField hT hf hg ht - heatField (t - t₀) (sub_nonneg.mpr hle) (duhamelField hT hf hg ht₀)) +
        (heatField (t - t₀) (sub_nonneg.mpr hle) (duhamelField hT hf hg ht₀) - duhamelField hT hf hg ht₀) := by
      abel
    rw [hsplit]
    have hA := htail_bd ht₀ ht hle
    have hB := hheat (t - t₀) (sub_nonneg.mpr hle) hlt1
    have hsqrt : Real.sqrt (t - t₀) < ε / (4 * cB0 * M * M) := by
      have hpos : 0 ≤ ε / (4 * cB0 * M * M) := by have := cB0_pos; positivity
      rw [Real.sqrt_lt' (by have := cB0_pos; positivity)]
      exact hlt2
    have hA_lt : 2 * cB0 * Real.sqrt (t - t₀) * M * M < ε / 2 := by
      have hcoef : 0 < 2 * cB0 * M * M := by have := cB0_pos; positivity
      calc 2 * cB0 * Real.sqrt (t - t₀) * M * M
          = (2 * cB0 * M * M) * Real.sqrt (t - t₀) := by ring
        _ < (2 * cB0 * M * M) * (ε / (4 * cB0 * M * M)) := mul_lt_mul_of_pos_left hsqrt hcoef
        _ = ε / 2 := by field_simp [cB0_pos.ne', hM_pos.ne']; ring
    linarith [norm_add_le
      (duhamelField hT hf hg ht - heatField (t - t₀) (sub_nonneg.mpr hle) (duhamelField hT hf hg ht₀))
      (heatField (t - t₀) (sub_nonneg.mpr hle) (duhamelField hT hf hg ht₀) - duhamelField hT hf hg ht₀)]
  · -- Case t ≤ t₀: since t₀ - t < δ ≤ η / 2, we have a ≤ t ≤ t₀!
    have hsub_lt : t₀ - t < δ := by
      rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hlt
    have ha_le_t : a ≤ t := by
      dsimp [a]
      apply max_le ht.1
      have : t₀ - t < η / 2 := lt_of_lt_of_le hsub_lt (le_trans (min_le_right _ _) (min_le_right _ _))
      linarith
    have hsplit : duhamelField hT hf hg ht - duhamelField hT hf hg ht₀ =
        (duhamelField hT hf hg ht - heatField (t - a) (sub_nonneg.mpr ha_le_t) (duhamelField hT hf hg ha_mem)) -
        (duhamelField hT hf hg ht₀ - heatField (t₀ - a) (sub_nonneg.mpr ha_le) (duhamelField hT hf hg ha_mem)) +
        (heatField (t - a) (sub_nonneg.mpr ha_le_t) (duhamelField hT hf hg ha_mem) -
          heatField (t₀ - a) (sub_nonneg.mpr ha_le) (duhamelField hT hf hg ha_mem)) := by
      abel
    rw [hsplit]
    have h1 := htail_bd ha_mem ht ha_le_t
    have h2 := htail_bd ha_mem ht₀ ha_le
    have h3 : ‖heatField (t - a) (sub_nonneg.mpr ha_le_t) (duhamelField hT hf hg ha_mem) -
        heatField (t₀ - a) (sub_nonneg.mpr ha_le) (duhamelField hT hf hg ha_mem)‖ < ε / 4 := by
      have heq : heatField (t - a) (sub_nonneg.mpr ha_le_t) (duhamelField hT hf hg ha_mem) -
          heatField (t₀ - a) (sub_nonneg.mpr ha_le) (duhamelField hT hf hg ha_mem) =
          -(heatField (t - a) (sub_nonneg.mpr ha_le_t)
            (heatField (t₀ - t) (sub_nonneg.mpr hle) (duhamelField hT hf hg ha_mem) -
              duhamelField hT hf hg ha_mem)) := by
        apply WienerField.ext; intro k
        simp only [WienerField.sub_hat, WienerField.neg_hat, heatField, heatHat, smul_sub, smul_smul, neg_sub]
        congr 1
        rw [← Complex.ofReal_mul, ← Real.exp_add]
        congr 1; congr 1; congr 1; ring
      rw [heq, norm_neg]
      calc ‖heatField (t - a) (sub_nonneg.mpr ha_le_t) _‖
          ≤ ‖heatField (t₀ - t) (sub_nonneg.mpr hle) (duhamelField hT hf hg ha_mem) -
              duhamelField hT hf hg ha_mem‖ := heatField_norm_le _ _
        _ < ε / 4 := hheat_a (t₀ - t) (sub_nonneg.mpr hle)
            (lt_of_lt_of_le hsub_lt (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hsqrt_le : ∀ {d : ℝ}, d ≤ η / 2 → 2 * cB0 * Real.sqrt d * M * M ≤ ε / 8 := by
      intro d hd
      have hsq : Real.sqrt d ≤ ε / (16 * cB0 * M * M) := by
        have hpos : 0 ≤ ε / (16 * cB0 * M * M) := by have := cB0_pos; positivity
        rw [Real.sqrt_le_iff]
        refine ⟨hpos, ?_⟩
        have hη_le : η ≤ (ε / (16 * cB0 * M * M)) ^ 2 := min_le_left _ _
        linarith
      have hcoef : 0 < 2 * cB0 * M * M := by have := cB0_pos; positivity
      calc 2 * cB0 * Real.sqrt d * M * M
          = (2 * cB0 * M * M) * Real.sqrt d := by ring
        _ ≤ (2 * cB0 * M * M) * (ε / (16 * cB0 * M * M)) := mul_le_mul_of_nonneg_left hsq hcoef.le
        _ = ε / 8 := by field_simp [cB0_pos.ne', hM_pos.ne']; ring
    have h1_le : ‖duhamelField hT hf hg ht - heatField (t - a) (sub_nonneg.mpr ha_le_t) (duhamelField hT hf hg ha_mem)‖ ≤ ε / 8 :=
      h1.trans (hsqrt_le (by linarith))
    have h2_le : ‖duhamelField hT hf hg ht₀ - heatField (t₀ - a) (sub_nonneg.mpr ha_le) (duhamelField hT hf hg ha_mem)‖ ≤ ε / 8 :=
      h2.trans (hsqrt_le ht0_sub_a)
    have htri := norm_add_le
      ((duhamelField hT hf hg ht - heatField (t - a) (sub_nonneg.mpr ha_le_t) (duhamelField hT hf hg ha_mem)) -
       (duhamelField hT hf hg ht₀ - heatField (t₀ - a) (sub_nonneg.mpr ha_le) (duhamelField hT hf hg ha_mem)))
      (heatField (t - a) (sub_nonneg.mpr ha_le_t) (duhamelField hT hf hg ha_mem) -
        heatField (t₀ - a) (sub_nonneg.mpr ha_le) (duhamelField hT hf hg ha_mem))
    have htri2 := norm_sub_le
      (duhamelField hT hf hg ht - heatField (t - a) (sub_nonneg.mpr ha_le_t) (duhamelField hT hf hg ha_mem))
      (duhamelField hT hf hg ht₀ - heatField (t₀ - a) (sub_nonneg.mpr ha_le) (duhamelField hT hf hg ha_mem))
    linarith

end CriticalBesovNS
