-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalBesovNS.Defs.SequenceNorms
public import CriticalBesovNS.Defs.FourierTorus
public import CriticalBesovNS.Defs.NavierStokesFlow
public import CriticalBesovNS.Defs.ExternalInputs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace CriticalBesovNS

open scoped BigOperators ENNReal NNReal ContDiff
open MeasureTheory Filter Topology

/-! ## Section 1.1: Dyadic Partition Non-Vacuity, Symmetric Sequence Norms, and Regular Threshold -/

/-! ### 1. Constructive Smooth Non-Vacuity Witness for `DyadicPartition` -/

private noncomputable def smoothChi (ξ : Vec3R) : ℝ :=
  Real.smoothTransition ((4 : ℝ) / 3 * (1 - ‖ξ‖ ^ 2))

private lemma smoothChi_contDiff : ContDiff ℝ ∞ smoothChi := by
  unfold smoothChi
  have hsq : ContDiff ℝ ∞ (fun ξ : Vec3R => ‖ξ‖ ^ 2) := contDiff_norm_sq ℝ
  exact Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub hsq))

private lemma smoothChi_one_of_le_half {ξ : Vec3R} (h : ‖ξ‖ ≤ 1 / 2) : smoothChi ξ = 1 := by
  unfold smoothChi
  apply Real.smoothTransition.one_of_one_le
  have hsq : ‖ξ‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg ξ]
  linarith

private lemma smoothChi_zero_of_one_le {ξ : Vec3R} (h : 1 ≤ ‖ξ‖) : smoothChi ξ = 0 := by
  unfold smoothChi
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : 1 ≤ ‖ξ‖ ^ 2 := by nlinarith [norm_nonneg ξ]
  linarith

private noncomputable def smoothPhi (ξ : Vec3R) : ℝ :=
  smoothChi ((1 / 2 : ℝ) • ξ) - smoothChi ξ

private lemma smoothPhi_support_annulus (ξ : Vec3R) (h : smoothPhi ξ ≠ 0) :
    (1 / 2 : ℝ) ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 := by
  unfold smoothPhi at h
  have hhalf_norm : ‖(1 / 2 : ℝ) • ξ‖ = (1 / 2 : ℝ) * ‖ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  constructor
  · by_contra hlt; push Not at hlt
    have h1 : smoothChi ξ = 1 := smoothChi_one_of_le_half hlt.le
    have h2 : smoothChi ((1 / 2 : ℝ) • ξ) = 1 :=
      smoothChi_one_of_le_half (by rw [hhalf_norm]; linarith [norm_nonneg ξ])
    exact h (by rw [h1, h2, sub_self])
  · by_contra hgt; push Not at hgt
    have h1 : smoothChi ξ = 0 := smoothChi_zero_of_one_le (by linarith)
    have h2 : smoothChi ((1 / 2 : ℝ) • ξ) = 0 :=
      smoothChi_zero_of_one_le (by rw [hhalf_norm]; linarith)
    exact h (by rw [h1, h2, sub_self])

private lemma smoothPhi_partition_unity (ξ : Vec3R) (hξ : ξ ≠ 0) :
    ∑' j : ℤ, smoothPhi ((2 : ℝ) ^ (-j) • ξ) = 1 := by
  have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  set t := Real.logb 2 ‖ξ‖
  let J_lo : ℤ := ⌊t⌋ - 2
  let J_hi : ℤ := ⌈t⌉ + 2
  have hrpow : (2 : ℝ) ^ t = ‖ξ‖ := Real.rpow_logb (by norm_num) (by norm_num) hnorm_pos
  have hnorm_scale : ∀ j : ℤ, ‖(2 : ℝ) ^ (-j) • ξ‖ = (2 : ℝ) ^ (t - (j : ℝ)) := by
    intro j
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-j)),
      ← hrpow, ← Real.rpow_intCast, ← Real.rpow_add (by norm_num)]
    congr 1; push_cast; ring
  have hchi_lo : ∀ j : ℤ, j ≤ J_lo → smoothChi ((2 : ℝ) ^ (-j) • ξ) = 0 := by
    intro j hj
    apply smoothChi_zero_of_one_le
    rw [hnorm_scale j]
    have hfl : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
    have hjr : (j : ℝ) ≤ (⌊t⌋ : ℝ) - 2 := by exact_mod_cast hj
    have hexp : (0 : ℝ) ≤ t - (j : ℝ) := by linarith
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
  have hchi_hi : ∀ j : ℤ, J_hi ≤ j → smoothChi ((2 : ℝ) ^ (-j) • ξ) = 1 := by
    intro j hj
    apply smoothChi_one_of_le_half
    rw [hnorm_scale j]
    have hcl : t ≤ (⌈t⌉ : ℝ) := Int.le_ceil t
    have hjr : (⌈t⌉ : ℝ) + 2 ≤ (j : ℝ) := by exact_mod_cast hj
    have hexp : t - (j : ℝ) ≤ -1 := by linarith
    have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    norm_num at h1; exact h1
  have hstep : ∀ j : ℤ,
      smoothPhi ((2 : ℝ) ^ (-j) • ξ) =
        smoothChi ((2 : ℝ) ^ (-(j + 1)) • ξ) - smoothChi ((2 : ℝ) ^ (-j) • ξ) := by
    intro j
    unfold smoothPhi
    rw [smul_smul]
    have hpow : (1 / 2 : ℝ) * (2 : ℝ) ^ (-j) = (2 : ℝ) ^ (-(j + 1)) := by
      have : -(j + 1) = (-1 : ℤ) + (-j) := by ring
      rw [this, zpow_add₀ (by norm_num)]; norm_num
    rw [hpow]
  have hzero_out : ∀ j : ℤ, j ∉ Finset.Icc J_lo J_hi → smoothPhi ((2 : ℝ) ^ (-j) • ξ) = 0 := by
    intro j hj
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
    rw [hstep j]
    rcases hj with hlt | hgt
    · rw [hchi_lo (j + 1) (by omega), hchi_lo j (by omega), sub_self]
    · rw [hchi_hi (j + 1) (by omega), hchi_hi j (by omega), sub_self]
  rw [tsum_eq_sum hzero_out]
  simp_rw [hstep]
  -- Telescope ∑_{j ∈ Icc J_lo J_hi} (g(j + 1) - g(j)) = g(J_hi + 1) - g(J_lo)
  have hle_lohi : J_lo ≤ J_hi := by
    have h1 : (⌊t⌋ : ℝ) ≤ (⌈t⌉ : ℝ) := (Int.floor_le t).trans (Int.le_ceil t)
    have h2 : ⌊t⌋ ≤ ⌈t⌉ := by exact_mod_cast h1
    dsimp [J_lo, J_hi]; omega
  set n : ℕ := (J_hi - J_lo + 1).toNat
  have hn : (n : ℤ) = J_hi - J_lo + 1 := Int.toNat_of_nonneg (by omega)
  let g : ℤ → ℝ := fun j => smoothChi ((2 : ℝ) ^ (-j) • ξ)
  have htel : ∑ j ∈ Finset.Icc J_lo J_hi, (g (j + 1) - g j) = g (J_hi + 1) - g J_lo := by
    have himg : Finset.Icc J_lo J_hi = (Finset.range n).image (fun k : ℕ => J_lo + (k : ℤ)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨(j - J_lo).toNat, ?_, ?_⟩
        · have : ((j - J_lo).toNat : ℤ) = j - J_lo := Int.toNat_of_nonneg (by omega)
          omega
        · have : ((j - J_lo).toNat : ℤ) = j - J_lo := Int.toNat_of_nonneg (by omega)
          omega
      · rintro ⟨k, hk, rfl⟩; omega
    rw [himg, Finset.sum_image (fun a _ b _ h => by omega)]
    have hrew : ∀ k : ℕ, g (J_lo + (k : ℤ) + 1) - g (J_lo + (k : ℤ)) =
        g (J_lo + ((k + 1 : ℕ) : ℤ)) - g (J_lo + (k : ℤ)) := fun k => by push_cast; ring_nf
    simp_rw [hrew]
    rw [Finset.sum_range_sub (fun k : ℕ => g (J_lo + (k : ℤ))) n]
    simp only [Nat.cast_zero, add_zero, hn]
    have htop : J_lo + (J_hi - J_lo + 1) = J_hi + 1 := by ring
    rw [htop]
  change ∑ j ∈ Finset.Icc J_lo J_hi, (g (j + 1) - g j) = 1
  rw [htel]
  dsimp [g]
  rw [hchi_hi (J_hi + 1) (by omega), hchi_lo J_lo le_rfl, sub_zero]

/-- Constructive smooth proof of `Nonempty DyadicPartition` via telescoping `Real.smoothTransition`. -/
theorem nonvacuity_dyadic_partition_proof : Nonempty DyadicPartition := by
  refine ⟨⟨smoothPhi, ?_, ?_, ?_, ?_, smoothPhi_support_annulus, smoothPhi_partition_unity⟩⟩
  · unfold smoothPhi
    have hsmul : ContDiff ℝ ∞ (fun ξ : Vec3R => (1 / 2 : ℝ) • ξ) :=
      contDiff_id.const_smul (1 / 2 : ℝ)
    exact (smoothChi_contDiff.comp hsmul).sub smoothChi_contDiff
  · intro ξ
    unfold smoothPhi smoothChi
    rw [smul_neg, norm_neg, norm_neg]
  · intro ξ
    unfold smoothPhi smoothChi
    have hle : (4 : ℝ) / 3 * (1 - ‖ξ‖ ^ 2) ≤ (4 : ℝ) / 3 * (1 - ‖(1 / 2 : ℝ) • ξ‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      nlinarith [sq_nonneg ‖ξ‖]
    linarith [Real.smoothTransition.monotone hle]
  · intro ξ
    unfold smoothPhi smoothChi
    linarith [Real.smoothTransition.le_one ((4 : ℝ) / 3 * (1 - ‖(1 / 2 : ℝ) • ξ‖ ^ 2)),
      Real.smoothTransition.nonneg ((4 : ℝ) / 3 * (1 - ‖ξ‖ ^ 2))]

/-! ### 2. Basic Properties of `SymmetricSeqNorm` and `seqNormX` -/

lemma symNorm_zero (X : SymmetricSeqNorm) : X.norm 0 = 0 :=
  (X.norm_eq_zero_iff 0).mpr rfl

lemma norm_single_one_at (X : SymmetricSeqNorm) (j : ℤ) :
    X.norm (Finsupp.single j (1 : ℝ)) = 1 := by
  have hinj : Function.Injective (fun k : ℤ => k + j) := fun a b h => by
    dsimp only at h; omega
  have hmap : Finsupp.mapDomain (fun k : ℤ => k + j) (Finsupp.single (0 : ℤ) (1 : ℝ)) =
      Finsupp.single j (1 : ℝ) := by
    rw [Finsupp.mapDomain_single, zero_add]
  rw [← hmap, X.norm_mapDomain_injective _ hinj, X.norm_single_one]

lemma norm_single (X : SymmetricSeqNorm) (j : ℤ) (a : ℝ) :
    X.norm (Finsupp.single j a) = |a| := by
  have h : Finsupp.single j a = a • Finsupp.single j (1 : ℝ) := by
    ext k; simp [Finsupp.single_apply]
  rw [h, X.norm_smul, norm_single_one_at, mul_one]

lemma norm_finset_sum_le {ι : Type*} (X : SymmetricSeqNorm) (s : Finset ι) (f : ι → (ℤ →₀ ℝ)) :
    X.norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, X.norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [symNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (X.norm_add_le _ _).trans (add_le_add le_rfl ih)

/-- Every symmetric sequence norm is dominated by `ℓ¹`. -/
theorem norm_le_l1 (X : SymmetricSeqNorm) (z : ℤ →₀ ℝ) :
    X.norm z ≤ ∑ j ∈ z.support, |z j| := by
  have hz : z = ∑ j ∈ z.support, Finsupp.single j (z j) := by
    ext k
    rw [Finsupp.finsetSum_apply]
    by_cases hk : k ∈ z.support
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hbk; simp [hbk]
      · intro h; exact absurd hk h
    · rw [Finsupp.notMem_support_iff.mp hk]
      symm
      apply Finset.sum_eq_zero
      intro b hb
      have hbk : b ≠ k := fun h => hk (h ▸ hb)
      simp [hbk]
  conv_lhs => rw [hz]
  calc X.norm (∑ j ∈ z.support, Finsupp.single j (z j))
      ≤ ∑ j ∈ z.support, X.norm (Finsupp.single j (z j)) := norm_finset_sum_le X _ _
    _ = ∑ j ∈ z.support, |z j| := by
        apply Finset.sum_congr rfl; intro j _; exact norm_single X j (z j)

lemma abs_le_norm (X : SymmetricSeqNorm) (z : ℤ →₀ ℝ) (j : ℤ) :
    |z j| ≤ X.norm z := by
  rw [← norm_single X j (z j)]
  apply X.norm_mono_abs
  intro k
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk]

lemma truncZ_apply (N : ℕ) (d : ℤ → ℝ) (k : ℤ) :
    truncZ N d k = if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then d k else 0 := by
  unfold truncZ
  rw [Finsupp.finsetSum_apply]
  by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [hbk]
    · intro h; exact absurd hk h
  · simp only [hk, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro b hb
    have hbk : b ≠ k := fun h => hk (h ▸ hb)
    simp [hbk]

lemma truncZ_norm_le_tsum (X : SymmetricSeqNorm) (d : ℤ → ℝ)
    (hd : Summable (fun j => |d j|)) (N : ℕ) :
    X.norm (truncZ N d) ≤ ∑' j : ℤ, |d j| := by
  have h1 := norm_le_l1 X (truncZ N d)
  have hsupp : (truncZ N d).support ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    intro k hk
    rw [Finsupp.mem_support_iff, truncZ_apply] at hk
    by_contra hnot
    exact hk (by simp [hnot])
  calc X.norm (truncZ N d)
      ≤ ∑ j ∈ (truncZ N d).support, |(truncZ N d) j| := h1
    _ ≤ ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), |(truncZ N d) j| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsupp (fun _ _ _ => abs_nonneg _)
    _ = ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), |d j| := by
        apply Finset.sum_congr rfl; intro j hj; simp [truncZ_apply, hj]
    _ ≤ ∑' j : ℤ, |d j| := hd.sum_le_tsum _ (fun _ _ => abs_nonneg _)

/-- Extension `seqNormX X d` is bounded by `∑' j, |d j|` for any `ℓ¹` sequence `d`. -/
theorem seqNormX_le_tsum (X : SymmetricSeqNorm) (d : ℤ → ℝ)
    (hd : Summable (fun j => |d j|)) :
    seqNormX X d ≤ ∑' j : ℤ, |d j| := by
  unfold seqNormX
  exact ciSup_le (truncZ_norm_le_tsum X d hd)

lemma truncZ_le_seqNormX (X : SymmetricSeqNorm) (d : ℤ → ℝ)
    (hd : Summable (fun j => |d j|)) (N : ℕ) :
    X.norm (truncZ N d) ≤ seqNormX X d := by
  unfold seqNormX
  have hbdd : BddAbove (Set.range (fun M : ℕ => X.norm (truncZ M d))) := by
    refine ⟨∑' j : ℤ, |d j|, ?_⟩
    rintro _ ⟨M, rfl⟩
    exact truncZ_norm_le_tsum X d hd M
  exact le_ciSup hbdd N

lemma seqNormX_nonneg (X : SymmetricSeqNorm) (d : ℤ → ℝ)
    (hd : Summable (fun j => |d j|)) :
    0 ≤ seqNormX X d :=
  le_trans (X.norm_nonneg (truncZ 0 d)) (truncZ_le_seqNormX X d hd 0)

lemma seqNormX_of_finsupp (X : SymmetricSeqNorm) (z : ℤ →₀ ℝ) :
    seqNormX X (fun j => z j) = X.norm z := by
  have hbdd : BddAbove (Set.range (fun N : ℕ => X.norm (truncZ N (fun j => z j)))) := by
    refine ⟨X.norm z, ?_⟩
    rintro _ ⟨N, rfl⟩
    apply X.norm_mono_abs; intro j
    rw [truncZ_apply]; split_ifs <;> simp
  apply le_antisymm
  · exact ciSup_le (fun N => X.norm_mono_abs _ _ (fun j => by rw [truncZ_apply]; split_ifs <;> simp))
  · obtain ⟨N, hN⟩ : ∃ N : ℕ, z.support ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
      ⟨z.support.sup (fun j => j.natAbs), fun j hj => by
        have hle : j.natAbs ≤ z.support.sup (fun i => i.natAbs) := Finset.le_sup hj
        rw [Finset.mem_Icc]; omega⟩
    have heq : truncZ N (fun j => z j) = z := by
      ext j; rw [truncZ_apply]
      by_cases hj : j ∈ z.support
      · simp [hN hj]
      · simp [Finsupp.notMem_support_iff.mp hj]
    calc X.norm z = X.norm (truncZ N (fun j => z j)) := by rw [heq]
      _ ≤ seqNormX X (fun j => z j) := le_ciSup hbdd N

/-- Block-padding bound (§3.3): if a sequence `d : ℤ →₀ ℝ` is supported in the union of
pairwise-disjoint finite block sets `B i` (`i ∈ z.support`), each `(B i).card ≤ K_blk`, and
`|d j| ≤ C * |z i|` for all `j ∈ B i`, then `X.norm d ≤ K_blk * C * X.norm z`. -/
theorem block_padding_bound (X : SymmetricSeqNorm) {z d : ℤ →₀ ℝ} {B : ℤ → Finset ℤ}
    {K_blk : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hdisj : ∀ i₁ ∈ z.support, ∀ i₂ ∈ z.support, i₁ ≠ i₂ → Disjoint (B i₁) (B i₂))
    (hcard : ∀ i ∈ z.support, (B i).card ≤ K_blk)
    (hsupp : d.support ⊆ z.support.biUnion B)
    (hbound : ∀ i ∈ z.support, ∀ j ∈ B i, |d j| ≤ C * |z i|) :
    X.norm d ≤ (K_blk : ℝ) * C * X.norm z := by
  classical
  let L : ℤ → List ℤ := fun i => (B i).toList
  have hL_nodup : ∀ i, (L i).Nodup := fun i => Finset.nodup_toList (B i)
  have hL_len : ∀ i ∈ z.support, (L i).length ≤ K_blk := fun i hi => by
    simpa [L, Finset.length_toList] using hcard i hi
  let slice (r : Fin K_blk) : ℤ →₀ ℝ :=
    ∑ i ∈ z.support,
      if h : r.1 < (L i).length then
        Finsupp.single ((L i)[r.1]'h) (d ((L i)[r.1]'h))
      else 0
  have hd_eq : d = ∑ r : Fin K_blk, slice r := by
    ext j
    rw [Finsupp.finsetSum_apply]
    simp only [slice, Finsupp.finsetSum_apply]
    rw [Finset.sum_comm]
    by_cases hj : j ∈ d.support
    · obtain ⟨i₀, hi₀, hjBi₀⟩ := Finset.mem_biUnion.mp (hsupp hj)
      rw [Finset.sum_eq_single i₀]
      · have hjL : j ∈ L i₀ := (Finset.mem_toList).mpr hjBi₀
        obtain ⟨r₀, hr₀_lt, hr₀_eq⟩ := List.getElem_of_mem hjL
        have hr₀_K : r₀ < K_blk := lt_of_lt_of_le hr₀_lt (hL_len i₀ hi₀)
        rw [Finset.sum_eq_single (⟨r₀, hr₀_K⟩ : Fin K_blk)]
        · simp [hr₀_lt, hr₀_eq]
        · intro r _ hne
          split_ifs with hlt
          · have hne_val : (L i₀)[r.1]'hlt ≠ j := by
              intro heq
              have hinj := List.nodup_iff_injective_getElem.mp (hL_nodup i₀)
              have hidx : (⟨r.1, hlt⟩ : Fin (L i₀).length) = ⟨r₀, hr₀_lt⟩ :=
                hinj (heq.trans hr₀_eq.symm)
              have hval : r.1 = r₀ := congrArg Fin.val hidx
              exact hne (Fin.ext hval)
            simp [hne_val]
          · simp
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i hi hii₀
        apply Finset.sum_eq_zero; intro r _
        split_ifs with hlt
        · have hmem : (L i)[r.1]'hlt ∈ B i := (Finset.mem_toList).mp (List.getElem_mem hlt)
          have hne : (L i)[r.1]'hlt ≠ j := fun heq =>
            Finset.disjoint_left.mp (hdisj i hi i₀ hi₀ hii₀) hmem (heq ▸ hjBi₀)
          simp [hne]
        · simp
      · intro h; exact absurd hi₀ h
    · rw [Finsupp.notMem_support_iff.mp hj]
      symm
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro r _
      split_ifs with hlt
      · by_cases heq : (L i)[r.1]'hlt = j
        · simp [heq, Finsupp.notMem_support_iff.mp hj]
        · simp [heq]
      · simp
  have hslice_le : ∀ r : Fin K_blk, X.norm (slice r) ≤ C * X.norm z := by
    intro r
    let active := z.support.filter (fun i => r.1 < (L i).length)
    let f_act : ℤ → ℤ := fun i =>
      if h : r.1 < (L i).length then (L i)[r.1]'h else 0
    have hact_inj : Set.InjOn f_act active := by
      intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_coe, active, Finset.mem_filter] at hi₁ hi₂
      by_contra hne
      have h1 : f_act i₁ ∈ B i₁ := by
        simp only [f_act, hi₁.2, ↓reduceDIte]
        exact (Finset.mem_toList).mp (List.getElem_mem hi₁.2)
      have h2 : f_act i₂ ∈ B i₂ := by
        simp only [f_act, hi₂.2, ↓reduceDIte]
        exact (Finset.mem_toList).mp (List.getElem_mem hi₂.2)
      exact Finset.disjoint_left.mp (hdisj i₁ hi₁.1 i₂ hi₂.1 hne) h1 (heq ▸ h2)
    -- Extend f_act on the finite set `active` to a global injection `ι : ℤ → ℤ`!
    -- Choose an integer shift M strictly above max of active image and active domain.
    let img := active.image f_act
    let Mnat : ℕ := img.sup (fun i => i.natAbs)
    let M : ℤ := (Mnat : ℤ) + 1
    -- Map i ∈ active to f_act i, and i ∉ active to M + 2 * i.natAbs + (if 0 ≤ i then 0 else 1)
    let enc : ℤ → ℤ := fun i => M + 2 * (i.natAbs : ℤ) + if 0 ≤ i then 0 else 1
    have henc_gt : ∀ y ∈ img, ∀ i : ℤ, y < enc i := by
      intro y hy i
      have hy_le : y.natAbs ≤ Mnat := Finset.le_sup (f := fun k : ℤ => k.natAbs) hy
      have hy_int : y ≤ (Mnat : ℤ) := by omega
      have h0 : 0 ≤ 2 * (i.natAbs : ℤ) + if 0 ≤ i then 0 else 1 := by split_ifs <;> omega
      dsimp [enc, M]; omega
    have henc_inj : Function.Injective enc := by
      intro a b h
      dsimp [enc] at h
      split_ifs at h with ha hb <;> omega
    let ι : ℤ → ℤ := fun i => if i ∈ active then f_act i else enc i
    have hι_inj : Function.Injective ι := by
      intro a b h
      dsimp [ι] at h
      by_cases ha : a ∈ active <;> by_cases hb : b ∈ active
      · simp only [ha, hb, ↓reduceIte] at h; exact hact_inj ha hb h
      · simp only [ha, hb, ↓reduceIte] at h
        linarith [henc_gt (f_act a) (Finset.mem_image_of_mem f_act ha) b]
      · simp only [ha, hb, ↓reduceIte] at h
        linarith [henc_gt (f_act b) (Finset.mem_image_of_mem f_act hb) a]
      · simp only [ha, hb, ↓reduceIte] at h; exact henc_inj h
    let z_act : ℤ →₀ ℝ := ∑ i ∈ active, Finsupp.single i (z i)
    have hz_act_apply : ∀ i : ℤ, z_act i = if i ∈ active then z i else 0 := by
      intro i
      simp only [z_act, Finsupp.finsetSum_apply]
      by_cases hi : i ∈ active
      · simp only [hi, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hbi; simp [hbi]
        · intro h; exact absurd hi h
      · simp only [hi, ↓reduceIte]
        apply Finset.sum_eq_zero; intro b hb
        have hbi : b ≠ i := fun h => hi (h ▸ hb)
        simp [hbi]
    let w_r : ℤ →₀ ℝ := Finsupp.mapDomain ι z_act
    have hwr_eq : w_r = ∑ i ∈ active, Finsupp.single (f_act i) (z i) := by
      unfold w_r
      simp only [z_act, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
      apply Finset.sum_congr rfl; intro i hi
      simp [ι, hi]
    have hsr : slice r = ∑ i ∈ active, Finsupp.single (f_act i) (d (f_act i)) := by
      unfold slice
      rw [← Finset.sum_filter_add_sum_filter_not z.support (fun i => r.1 < (L i).length)]
      have hzero : ∑ i ∈ z.support.filter (fun i => ¬ r.1 < (L i).length),
          (if h : r.1 < (L i).length then Finsupp.single ((L i)[r.1]'h) (d ((L i)[r.1]'h)) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        have hn := (Finset.mem_filter.mp hi).2
        simp [hn]
      rw [hzero, add_zero]
      apply Finset.sum_congr rfl; intro i hi
      have hlt := (Finset.mem_filter.mp hi).2
      simp [f_act, hlt]
    have hmono : ∀ j, |(slice r) j| ≤ |(C • w_r) j| := by
      intro j
      simp only [Finsupp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hC]
      rw [hsr, hwr_eq, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
      by_cases hex : ∃ i ∈ active, f_act i = j
      · obtain ⟨i₀, hi₀, hf₀⟩ := hex
        have hsum1 : ∑ i ∈ active, (Finsupp.single (f_act i) (d (f_act i))) j = d j := by
          rw [Finset.sum_eq_single i₀]
          · simp [hf₀]
          · intro i hi hii₀
            have hne : f_act i ≠ j := fun h => hii₀ (hact_inj hi hi₀ (h.trans hf₀.symm))
            simp [hne]
          · intro h; exact absurd hi₀ h
        have hsum2 : ∑ i ∈ active, (Finsupp.single (f_act i) (z i)) j = z i₀ := by
          rw [Finset.sum_eq_single i₀]
          · simp [hf₀]
          · intro i hi hii₀
            have hne : f_act i ≠ j := fun h => hii₀ (hact_inj hi hi₀ (h.trans hf₀.symm))
            simp [hne]
          · intro h; exact absurd hi₀ h
        rw [hsum1, hsum2]
        have hi₀z : i₀ ∈ z.support := (Finset.mem_filter.mp hi₀).1
        have hlt₀ : r.1 < (L i₀).length := (Finset.mem_filter.mp hi₀).2
        have hjB : j ∈ B i₀ := by
          rw [← hf₀]; simp only [f_act, hlt₀, ↓reduceDIte]
          exact (Finset.mem_toList).mp (List.getElem_mem hlt₀)
        exact hbound i₀ hi₀z j hjB
      · push Not at hex
        have hsum1 : ∑ i ∈ active, (Finsupp.single (f_act i) (d (f_act i))) j = 0 := by
          apply Finset.sum_eq_zero; intro i hi
          simp [hex i hi]
        rw [hsum1, abs_zero]
        exact mul_nonneg hC (abs_nonneg _)
    have hle1 : X.norm (slice r) ≤ C * X.norm w_r := by
      have := X.norm_mono_abs _ _ hmono
      rwa [X.norm_smul, abs_of_nonneg hC] at this
    have hwr_norm : X.norm w_r = X.norm z_act := X.norm_mapDomain_injective ι hι_inj z_act
    have hzact_le : X.norm z_act ≤ X.norm z := by
      apply X.norm_mono_abs; intro i
      rw [hz_act_apply i]; split_ifs <;> simp
    calc X.norm (slice r) ≤ C * X.norm w_r := hle1
      _ = C * X.norm z_act := by rw [hwr_norm]
      _ ≤ C * X.norm z := mul_le_mul_of_nonneg_left hzact_le hC
  rw [hd_eq]
  calc X.norm (∑ r : Fin K_blk, slice r)
      ≤ ∑ r : Fin K_blk, X.norm (slice r) := norm_finset_sum_le X _ _
    _ ≤ ∑ _ : Fin K_blk, C * X.norm z := Finset.sum_le_sum (fun r _ => hslice_le r)
    _ = (K_blk : ℝ) * C * X.norm z := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-! ### 3. `ℓ^q` Symmetric Sequence Norms and Exact `q ≤ 2` Criterion -/

private lemma ellQVal_nonneg (q : ENNReal) (z : ℤ →₀ ℝ) : 0 ≤ ellQVal q z := by
  unfold ellQVal
  split_ifs
  · exact NNReal.coe_nonneg _
  · exact Real.rpow_nonneg
      (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)) _

private lemma ellQVal_eq_sum_of_subset {q : ENNReal} (hq : 1 ≤ q) (hqtop : q ≠ ⊤)
    (z : ℤ →₀ ℝ) {S : Finset ℤ} (hS : z.support ⊆ S) :
    ellQVal q z = (∑ j ∈ S, |z j| ^ q.toReal) ^ (1 / q.toReal) := by
  unfold ellQVal
  simp only [hqtop, ↓reduceIte]
  have hqpos : 0 < q.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hq).ne' hqtop
  congr 1
  apply Finset.sum_subset hS
  intro j _ hj
  rw [Finsupp.notMem_support_iff.mp hj, abs_zero, Real.zero_rpow hqpos.ne']

private lemma ellQVal_eq_zero_iff {q : ENNReal} (hq : 1 ≤ q) (z : ℤ →₀ ℝ) :
    ellQVal q z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    unfold ellQVal at hz
    split_ifs at hz with htop
    · ext j
      have hsup0 : z.support.sup (fun i => ‖z i‖₊) = 0 := NNReal.coe_eq_zero.mp hz
      by_cases hj : j ∈ z.support
      · have hle : ‖z j‖₊ ≤ z.support.sup (fun i => ‖z i‖₊) :=
          Finset.le_sup (f := fun i => ‖z i‖₊) hj
        rw [hsup0, nonpos_iff_eq_zero, nnnorm_eq_zero] at hle
        exact hle
      · exact Finsupp.notMem_support_iff.mp hj
    · have hqpos : 0 < q.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hq).ne' htop
      have hsum_nn : 0 ≤ ∑ j ∈ z.support, |z j| ^ q.toReal :=
        Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
      have hsum0 : ∑ j ∈ z.support, |z j| ^ q.toReal = 0 := by
        by_contra hne
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne hsum_nn (Ne.symm hne)) _).ne' hz
      ext j
      by_cases hj : j ∈ z.support
      · have hle : |z j| ^ q.toReal ≤ 0 :=
          hsum0 ▸ Finset.single_le_sum (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hj
        have heq0 : |z j| ^ q.toReal = 0 := le_antisymm hle (Real.rpow_nonneg (abs_nonneg _) _)
        have habs0 : |z j| = 0 := by
          by_contra hne
          exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) _).ne' heq0
        exact abs_eq_zero.mp habs0
      · exact Finsupp.notMem_support_iff.mp hj
  · rintro rfl
    unfold ellQVal
    split_ifs with htop
    · simp
    · have hqpos : 0 < q.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hq).ne' htop
      simp only [Finsupp.support_zero, Finset.sum_empty]
      exact Real.zero_rpow (one_div_pos.mpr hqpos).ne'

private lemma ellQVal_smul {q : ENNReal} (hq : 1 ≤ q) (c : ℝ) (z : ℤ →₀ ℝ) :
    ellQVal q (c • z) = |c| * ellQVal q z := by
  by_cases hc : c = 0
  · subst hc; simp [(ellQVal_eq_zero_iff hq 0).mpr rfl]
  · have hsupp : (c • z).support = z.support := by
      ext j; simp [Finsupp.mem_support_iff, hc]
    unfold ellQVal
    split_ifs with htop
    · rw [hsupp]
      have hnn : z.support.sup (fun j => ‖(c • z) j‖₊) =
          ‖c‖₊ * z.support.sup (fun j => ‖z j‖₊) := by
        apply le_antisymm
        · apply Finset.sup_le; intro j hj
          rw [Finsupp.smul_apply, smul_eq_mul, nnnorm_mul]
          exact mul_le_mul_of_nonneg_left (Finset.le_sup (f := fun i => ‖z i‖₊) hj) bot_le
        · have hdiv : z.support.sup (fun j => ‖z j‖₊) ≤
              ‖c‖₊⁻¹ * z.support.sup (fun j => ‖(c • z) j‖₊) := by
            apply Finset.sup_le; intro j hj
            have hle : ‖(c • z) j‖₊ ≤ z.support.sup (fun i => ‖(c • z) i‖₊) :=
              Finset.le_sup (f := fun i => ‖(c • z) i‖₊) hj
            rw [Finsupp.smul_apply, smul_eq_mul, nnnorm_mul] at hle
            calc ‖z j‖₊ = ‖c‖₊⁻¹ * (‖c‖₊ * ‖z j‖₊) := by
                  rw [← mul_assoc, inv_mul_cancel₀ (nnnorm_ne_zero_iff.mpr hc), one_mul]
              _ ≤ ‖c‖₊⁻¹ * z.support.sup (fun i => ‖(c • z) i‖₊) :=
                  mul_le_mul_of_nonneg_left hle bot_le
          calc ‖c‖₊ * z.support.sup (fun j => ‖z j‖₊)
              ≤ ‖c‖₊ * (‖c‖₊⁻¹ * z.support.sup (fun j => ‖(c • z) j‖₊)) :=
                mul_le_mul_of_nonneg_left hdiv bot_le
            _ = z.support.sup (fun j => ‖(c • z) j‖₊) := by
                rw [← mul_assoc, mul_inv_cancel₀ (nnnorm_ne_zero_iff.mpr hc), one_mul]
      rw [hnn, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs]
    · have hqpos : 0 < q.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hq).ne' htop
      rw [hsupp]
      have hsum : ∑ j ∈ z.support, |(c • z) j| ^ q.toReal =
          |c| ^ q.toReal * ∑ j ∈ z.support, |z j| ^ q.toReal := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        simp only [Finsupp.smul_apply, smul_eq_mul, abs_mul]
        exact Real.mul_rpow (abs_nonneg c) (abs_nonneg (z j))
      rw [hsum, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
        (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))]
      rw [← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hqpos.ne', Real.rpow_one]

private lemma ellQVal_add_le {q : ENNReal} (hq : 1 ≤ q) (z w : ℤ →₀ ℝ) :
    ellQVal q (z + w) ≤ ellQVal q z + ellQVal q w := by
  by_cases htop : q = ⊤
  · subst htop
    unfold ellQVal
    simp only [↓reduceIte]
    norm_cast
    apply Finset.sup_le; intro j _
    rw [Finsupp.add_apply]
    calc ‖z j + w j‖₊ ≤ ‖z j‖₊ + ‖w j‖₊ := nnnorm_add_le _ _
      _ ≤ z.support.sup (fun i => ‖z i‖₊) + w.support.sup (fun i => ‖w i‖₊) := by
          apply add_le_add
          · by_cases hj : j ∈ z.support
            · exact Finset.le_sup (f := fun i => ‖z i‖₊) hj
            · rw [Finsupp.notMem_support_iff.mp hj, nnnorm_zero]; exact bot_le
          · by_cases hj : j ∈ w.support
            · exact Finset.le_sup (f := fun i => ‖w i‖₊) hj
            · rw [Finsupp.notMem_support_iff.mp hj, nnnorm_zero]; exact bot_le
  · have hq1 : 1 ≤ q.toReal := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono htop hq
    have hqpos : 0 < q.toReal := lt_of_lt_of_le zero_lt_one hq1
    let S : Finset ℤ := ((z + w).support ∪ z.support) ∪ w.support
    have hS1 : (z + w).support ⊆ S :=
      Finset.subset_union_left.trans Finset.subset_union_left
    have hS2 : z.support ⊆ S :=
      Finset.subset_union_right.trans Finset.subset_union_left
    have hS3 : w.support ⊆ S := Finset.subset_union_right
    have h1 : ellQVal q (z + w) = (∑ j ∈ S, |z j + w j| ^ q.toReal) ^ (1 / q.toReal) := by
      rw [ellQVal_eq_sum_of_subset hq htop (z + w) hS1]
      simp only [Finsupp.add_apply]
    have h2 : ellQVal q z = (∑ j ∈ S, |z j| ^ q.toReal) ^ (1 / q.toReal) :=
      ellQVal_eq_sum_of_subset hq htop z hS2
    have h3 : ellQVal q w = (∑ j ∈ S, |w j| ^ q.toReal) ^ (1 / q.toReal) :=
      ellQVal_eq_sum_of_subset hq htop w hS3
    rw [h1, h2, h3]
    have hmono : (∑ j ∈ S, |z j + w j| ^ q.toReal) ^ (1 / q.toReal) ≤
        (∑ j ∈ S, (|z j| + |w j|) ^ q.toReal) ^ (1 / q.toReal) := by
      apply Real.rpow_le_rpow (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))
      · apply Finset.sum_le_sum; intro j _
        exact Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hqpos.le
      · exact (one_div_pos.mpr hqpos).le
    have hmink := Real.Lp_add_le_of_nonneg S (f := fun j => |z j|) (g := fun j => |w j|)
      hq1 (fun _ _ => abs_nonneg _) (fun _ _ => abs_nonneg _)
    exact hmono.trans hmink

private lemma ellQVal_mapDomain_injective {q : ENNReal} (hq : 1 ≤ q)
    (ι : ℤ → ℤ) (hι : Function.Injective ι) (z : ℤ →₀ ℝ) :
    ellQVal q (Finsupp.mapDomain ι z) = ellQVal q z := by
  have hsupp : (Finsupp.mapDomain ι z).support = z.support.image ι :=
    Finsupp.mapDomain_support_of_injective hι z
  unfold ellQVal
  split_ifs with htop
  · rw [hsupp, Finset.sup_image]
    congr 1; apply Finset.sup_congr rfl; intro j _
    simp only [Function.comp_apply, Finsupp.mapDomain_apply_of_injective hι z j]
  · rw [hsupp, Finset.sum_image (fun a _ b _ h => hι h)]
    congr 1
    apply Finset.sum_congr rfl; intro j _
    rw [Finsupp.mapDomain_apply_of_injective hι z j]

private lemma ellQVal_mono_abs {q : ENNReal} (hq : 1 ≤ q) (z w : ℤ →₀ ℝ)
    (hzw : ∀ j, |z j| ≤ |w j|) : ellQVal q z ≤ ellQVal q w := by
  have hsupp : z.support ⊆ w.support := by
    intro j hj
    rw [Finsupp.mem_support_iff] at hj ⊢
    intro hw0
    have h1 := hzw j
    rw [hw0, abs_zero] at h1
    exact hj (abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _)))
  unfold ellQVal
  split_ifs with htop
  · norm_cast
    apply Finset.sup_le; intro j hj
    have hle : ‖z j‖₊ ≤ ‖w j‖₊ := by exact_mod_cast hzw j
    exact hle.trans (Finset.le_sup (f := fun i => ‖w i‖₊) (hsupp hj))
  · have hqpos : 0 < q.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hq).ne' htop
    apply Real.rpow_le_rpow (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))
    · calc ∑ j ∈ z.support, |z j| ^ q.toReal
          ≤ ∑ j ∈ z.support, |w j| ^ q.toReal :=
            Finset.sum_le_sum (fun j _ => Real.rpow_le_rpow (abs_nonneg _) (hzw j) hqpos.le)
        _ ≤ ∑ j ∈ w.support, |w j| ^ q.toReal :=
            Finset.sum_le_sum_of_subset_of_nonneg hsupp
              (fun _ _ _ => Real.rpow_nonneg (abs_nonneg _) _)
    · exact (one_div_pos.mpr hqpos).le

private lemma ellQVal_single_one {q : ENNReal} (hq : 1 ≤ q) :
    ellQVal q (Finsupp.single (0 : ℤ) (1 : ℝ)) = 1 := by
  unfold ellQVal
  split_ifs with htop
  · simp
  · simp

private lemma l2_le_lq_fin {S : Finset ℤ} (z : ℤ →₀ ℝ) {q : ℝ} (hq1 : 0 < q) (hq2 : q ≤ 2) :
    (∑ j ∈ S, |z j| ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤ (∑ j ∈ S, |z j| ^ q) ^ (1 / q) := by
  set M := (∑ j ∈ S, |z j| ^ q) ^ (1 / q)
  have hsum_nn : 0 ≤ ∑ j ∈ S, |z j| ^ q :=
    Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hM_nn : 0 ≤ M := Real.rpow_nonneg hsum_nn _
  by_cases hM0 : M = 0
  · have hsum0 : ∑ j ∈ S, |z j| ^ q = 0 := by
      by_contra hne
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne hsum_nn (Ne.symm hne)) _).ne' hM0
    have hzero : ∀ j ∈ S, z j = 0 := by
      intro j hj
      have hle := hsum0 ▸ Finset.single_le_sum (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hj
      have hzj0 : |z j| ^ q = 0 := le_antisymm hle (Real.rpow_nonneg (abs_nonneg _) _)
      have habs0 : |z j| = 0 := by
        by_contra hne
        exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) _).ne' hzj0
      exact abs_eq_zero.mp habs0
    have h2zero : ∑ j ∈ S, |z j| ^ (2 : ℝ) = 0 :=
      Finset.sum_eq_zero (fun j hj => by simp [hzero j hj])
    rw [h2zero, Real.zero_rpow (by norm_num), hM0]
  · have hMpos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
    have hsum_eq : ∑ j ∈ S, |z j| ^ q = M ^ q := by
      dsimp [M]; rw [← Real.rpow_mul hsum_nn, one_div_mul_cancel hq1.ne', Real.rpow_one]
    have hle1 : ∀ j ∈ S, |z j| / M ≤ 1 := by
      intro j hj
      rw [div_le_one hMpos]
      have h1 : |z j| ^ q ≤ M ^ q :=
        hsum_eq ▸ Finset.single_le_sum (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hj
      exact (Real.rpow_le_rpow_iff (abs_nonneg _) hM_nn hq1).mp h1
    have hsum_le : ∑ j ∈ S, (|z j| / M) ^ (2 : ℝ) ≤ 1 := by
      calc ∑ j ∈ S, (|z j| / M) ^ (2 : ℝ)
          ≤ ∑ j ∈ S, (|z j| / M) ^ q := Finset.sum_le_sum (fun j hj =>
              Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (abs_nonneg _) hM_nn)
                (hle1 j hj) hq1.le hq2)
        _ = (∑ j ∈ S, |z j| ^ q) / M ^ q := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl (fun j _ => Real.div_rpow (abs_nonneg _) hM_nn q)
        _ = 1 := by rw [hsum_eq, div_self (Real.rpow_pos_of_pos hMpos q).ne']
    have hsum2_le : ∑ j ∈ S, |z j| ^ (2 : ℝ) ≤ M ^ (2 : ℝ) := by
      rw [← div_le_one (Real.rpow_pos_of_pos hMpos _), Finset.sum_div]
      simpa only [← Real.div_rpow (abs_nonneg _) hM_nn] using hsum_le
    calc (∑ j ∈ S, |z j| ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)
        ≤ (M ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))
            hsum2_le (by norm_num)
      _ = M := by rw [← Real.rpow_mul hM_nn]; norm_num

/-- Every `1 ≤ q ≤ ∞` defines a `SymmetricSeqNorm` equal to `ellQVal q`, satisfying `ControlsL2`
if and only if `q ≤ 2`. -/
theorem ellQNorm_exists (q : ENNReal) (hq : 1 ≤ q) :
    ∃ X : SymmetricSeqNorm,
      (∀ z : ℤ →₀ ℝ, X.norm z = ellQVal q z) ∧ (ControlsL2 X ↔ q ≤ 2) := by
  let X : SymmetricSeqNorm := {
    norm := ellQVal q
    norm_nonneg := ellQVal_nonneg q
    norm_eq_zero_iff := ellQVal_eq_zero_iff hq
    norm_smul := ellQVal_smul hq
    norm_add_le := ellQVal_add_le hq
    norm_mapDomain_injective := ellQVal_mapDomain_injective hq
    norm_mono_abs := ellQVal_mono_abs hq
    norm_single_one := ellQVal_single_one hq
  }
  refine ⟨X, fun _ => rfl, ?_⟩
  constructor
  · intro ⟨C, hCpos, hC⟩
    by_contra hgt
    push Not at hgt
    have hconst : ∀ m : ℕ, 0 < m →
        Real.sqrt (m : ℝ) ≤ C * (if q = ⊤ then 1 else (m : ℝ) ^ (1 / q.toReal)) := by
      intro m hm
      let z : ℤ →₀ ℝ := ∑ i ∈ Finset.range m, Finsupp.single (i : ℤ) (1 : ℝ)
      have hz_apply : ∀ j : ℤ, z j = if ∃ i ∈ Finset.range m, (i : ℤ) = j then 1 else 0 := by
        intro j
        simp only [z, Finsupp.finsetSum_apply]
        by_cases hex : ∃ i ∈ Finset.range m, (i : ℤ) = j
        · simp only [hex, ↓reduceIte]
          obtain ⟨i₀, hi₀, rfl⟩ := hex
          rw [Finset.sum_eq_single i₀]
          · simp
          · intro b _ hbi
            have hne : (b : ℤ) ≠ (i₀ : ℤ) := by exact_mod_cast hbi
            simp [hne]
          · intro h; exact absurd hi₀ h
        · simp only [hex, ↓reduceIte]
          apply Finset.sum_eq_zero; intro b hb
          have hne : (b : ℤ) ≠ j := fun h => hex ⟨b, hb, h⟩
          simp [hne]
      have hz_val_mem : ∀ i ∈ Finset.range m, z (i : ℤ) = 1 := fun i hi => by
        rw [hz_apply]; simp [Finset.mem_range.mp hi]
      have hz_supp : z.support = (Finset.range m).image (Nat.cast : ℕ → ℤ) := by
        ext j
        simp only [Finsupp.mem_support_iff, hz_apply, Finset.mem_image, Finset.mem_range]
        split_ifs with h
        · exact ⟨fun _ => by simpa [Finset.mem_range] using h, fun _ => one_ne_zero⟩
        · exact ⟨fun h0 => absurd rfl h0, fun h' => absurd (by simpa [Finset.mem_range] using h') h⟩
      have hl2 : l2FinNorm z = Real.sqrt (m : ℝ) := by
        unfold l2FinNorm
        rw [hz_supp, Finset.sum_image (fun a _ b _ h => Nat.cast_injective h)]
        congr 1
        have h1 : ∀ i ∈ Finset.range m, (z (i : ℤ)) ^ 2 = 1 := fun i hi => by
          rw [hz_val_mem i hi]; norm_num
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hxq : ellQVal q z = if q = ⊤ then 1 else (m : ℝ) ^ (1 / q.toReal) := by
        unfold ellQVal
        split_ifs with htop
        · rw [hz_supp]
          have hne : ((Finset.range m).image (Nat.cast : ℕ → ℤ)).Nonempty :=
            (Finset.nonempty_range_iff.mpr hm.ne').image _
          have hsup : ((Finset.range m).image (Nat.cast : ℕ → ℤ)).sup (fun j => ‖z j‖₊) = 1 := by
            apply le_antisymm
            · apply Finset.sup_le; intro j hj
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
              rw [hz_val_mem i hi]; simp
            · obtain ⟨j, hj⟩ := hne
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
              calc (1 : ℝ≥0) = ‖z (i : ℤ)‖₊ := by rw [hz_val_mem i hi]; simp
                _ ≤ _ := Finset.le_sup (f := fun k => ‖z k‖₊) hj
          rw [hsup]; simp
        · rw [hz_supp, Finset.sum_image (fun a _ b _ h => Nat.cast_injective h)]
          have h1 : ∀ i ∈ Finset.range m, |z (i : ℤ)| ^ q.toReal = 1 := fun i hi => by
            rw [hz_val_mem i hi]; simp
          rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hbound := hC z
      change l2FinNorm z ≤ C * ellQVal q z at hbound
      rwa [hl2, hxq] at hbound
    by_cases htop : q = ⊤
    · have h1 : ∀ m : ℕ, 0 < m → Real.sqrt (m : ℝ) ≤ C := by
        intro m hm; simpa [htop] using hconst m hm
      obtain ⟨m, hm⟩ := exists_nat_gt (C ^ 2 + 1)
      have hmpos : 0 < m := by
        by_contra h0; push Not at h0
        have : (m : ℝ) = 0 := by exact_mod_cast Nat.le_zero.mp h0
        nlinarith [sq_nonneg C]
      have hle := h1 m hmpos
      have hsq : (m : ℝ) ≤ C ^ 2 := by
        have := Real.sq_sqrt (Nat.cast_nonneg m)
        nlinarith [Real.sqrt_nonneg (m : ℝ)]
      linarith
    · have hq2 : (2 : ℝ) < q.toReal := by
        rw [← ENNReal.toReal_ofNat 2]
        exact (ENNReal.toReal_lt_toReal (by simp) htop).mpr hgt
      have hqpos : 0 < q.toReal := by linarith
      have hexp : 0 < 1 / 2 - 1 / q.toReal := by
        have : 1 / q.toReal < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hq2
        linarith
      have hlim : Tendsto (fun m : ℕ => (m : ℝ) ^ (1 / q.toReal - 1 / 2)) atTop (nhds 0) := by
        have h1 := tendsto_rpow_neg_atTop hexp
        have h2 : (fun m : ℕ => (m : ℝ) ^ (1 / q.toReal - 1 / 2)) =
            (fun x : ℝ => x ^ (-(1 / 2 - 1 / q.toReal))) ∘ (Nat.cast : ℕ → ℝ) := by
          ext m; simp only [Function.comp_apply]; congr 1; ring
        rw [h2]; exact h1.comp tendsto_natCast_atTop_atTop
      have hev := (hlim.eventually (gt_mem_nhds (inv_pos.mpr hCpos))).and (eventually_ge_atTop 1)
      obtain ⟨m, hm_lt, hm1⟩ := hev.exists
      have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hle := hconst m (by omega)
      simp only [htop, ↓reduceIte] at hle
      rw [Real.sqrt_eq_rpow] at hle
      have hdiv : (1 : ℝ) ≤ C * (m : ℝ) ^ (1 / q.toReal - 1 / 2) := by
        have hmul : (m : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (1 / 2 : ℝ)
            ≤ (m : ℝ) ^ (-(1 / 2 : ℝ)) * (C * (m : ℝ) ^ (1 / q.toReal)) :=
          mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hmpos.le _)
        have hlhs : (m : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (1 / 2 : ℝ) = 1 := by
          rw [← Real.rpow_add hmpos]; simp
        have hrhs : (m : ℝ) ^ (-(1 / 2 : ℝ)) * (C * (m : ℝ) ^ (1 / q.toReal))
            = C * (m : ℝ) ^ (1 / q.toReal - 1 / 2) := by
          calc (m : ℝ) ^ (-(1 / 2 : ℝ)) * (C * (m : ℝ) ^ (1 / q.toReal))
              = C * ((m : ℝ) ^ (1 / q.toReal) * (m : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
            _ = C * (m : ℝ) ^ (1 / q.toReal + -(1 / 2 : ℝ)) := by rw [← Real.rpow_add hmpos]
            _ = C * (m : ℝ) ^ (1 / q.toReal - 1 / 2) := by
                have hexp' : 1 / q.toReal + -(1 / 2 : ℝ) = 1 / q.toReal - 1 / 2 := by ring
                rw [hexp']
        linarith
      have hcontra : C * (m : ℝ) ^ (1 / q.toReal - 1 / 2) < 1 := by
        calc C * (m : ℝ) ^ (1 / q.toReal - 1 / 2)
            < C * C⁻¹ := mul_lt_mul_of_pos_left hm_lt hCpos
          _ = 1 := mul_inv_cancel₀ hCpos.ne'
      linarith
  · intro hle2
    have htop : q ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle2
    have hq1 : 0 < q.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hq).ne' htop
    have hq2 : q.toReal ≤ 2 := by
      rw [← ENNReal.toReal_ofNat 2]
      exact ENNReal.toReal_mono (by simp) hle2
    refine ⟨1, zero_lt_one, fun z => ?_⟩
    rw [one_mul]
    change l2FinNorm z ≤ ellQVal q z
    unfold l2FinNorm ellQVal
    simp only [htop, ↓reduceIte]
    rw [Real.sqrt_eq_rpow]
    have heq : ∑ j ∈ z.support, (z j) ^ 2 = ∑ j ∈ z.support, |z j| ^ (2 : ℝ) := by
      apply Finset.sum_congr rfl; intro j _
      rw [Real.rpow_two, sq_abs]
    rw [heq]
    exact l2_le_lq_fin z hq1 hq2

/-- Complete proof of `thm_1_1c_ellq_criterion` (pure Mathlib, zero external inputs). -/
theorem thm_1_1c_ellq_criterion_proof (q : ENNReal) (hq : 1 ≤ q) :
    ∃ X : SymmetricSeqNorm,
      (∀ z : ℤ →₀ ℝ, X.norm z = ellQVal q z) ∧
      (ControlsL2 X ↔ q ≤ 2) :=
  ellQNorm_exists q hq

lemma ellQSeqNorm_eq_seqNormX {q : ENNReal} {X : SymmetricSeqNorm}
    (hX : ∀ z : ℤ →₀ ℝ, X.norm z = ellQVal q z) (d : ℤ → ℝ) :
    ellQSeqNorm q d = seqNormX X d := by
  unfold ellQSeqNorm seqNormX
  congr 1; ext N; exact (hX (truncZ N d)).symm

lemma besovQNorm_eq_besovXNorm (P : DyadicPartition) {q : ENNReal} {X : SymmetricSeqNorm}
    (hX : ∀ z : ℤ →₀ ℝ, X.norm z = ellQVal q z) (v : RawSolenoidalField) :
    besovQNorm P q v = besovXNorm P X v :=
  ellQSeqNorm_eq_seqNormX hX (dyadicAmp P v)

lemma besovQDist_eq_besovXDist (P : DyadicPartition) {q : ENNReal} {X : SymmetricSeqNorm}
    (hX : ∀ z : ℤ →₀ ℝ, X.norm z = ellQVal q z) (u v : RawSolenoidalField) :
    besovQDist P q u v = besovXDist P X u v :=
  ellQSeqNorm_eq_seqNormX hX (dyadicAmpDiff P u v)

/-! ### 4. Small-`X` Unit-`ℓ²` Witness When `¬ ControlsL2 X` -/

theorem exists_unit_l2_small_of_not_controlsL2 (X : SymmetricSeqNorm) (hX : ¬ ControlsL2 X)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ z : ℤ →₀ ℝ,
      (∀ j, 0 ≤ z j) ∧
      (∑ j ∈ z.support, (z j) ^ 2 = 1) ∧
      X.norm z < ε := by
  have hnot : ¬ (∀ w : ℤ →₀ ℝ, l2FinNorm w ≤ (2 / ε) * X.norm w) := fun h =>
    hX ⟨2 / ε, by positivity, h⟩
  push Not at hnot
  obtain ⟨w, hw⟩ := hnot
  have hl2_pos : 0 < l2FinNorm w := by
    have hnn : 0 ≤ (2 / ε) * X.norm w := mul_nonneg (by positivity) (X.norm_nonneg w)
    linarith
  set c := (l2FinNorm w)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hl2_pos
  let wAbs : ℤ →₀ ℝ := w.mapRange (fun a => |a|) abs_zero
  have hwAbs_apply : ∀ j, wAbs j = |w j| := fun _ => Finsupp.mapRange_apply
  have hwAbs_norm : X.norm wAbs = X.norm w := le_antisymm
    (X.norm_mono_abs _ _ (fun j => by rw [hwAbs_apply, abs_abs]))
    (X.norm_mono_abs _ _ (fun j => by rw [hwAbs_apply, abs_abs]))
  let z : ℤ →₀ ℝ := c • wAbs
  have hz_nn : ∀ j, 0 ≤ z j := fun j => by
    simp only [z, Finsupp.smul_apply, smul_eq_mul, hwAbs_apply]
    exact mul_nonneg hc_pos.le (abs_nonneg _)
  have hz_supp : z.support = w.support := by
    ext j
    simp only [Finsupp.mem_support_iff, z, Finsupp.smul_apply, smul_eq_mul, hwAbs_apply]
    constructor
    · intro h hw0; exact h (by simp [hw0])
    · intro h; exact mul_ne_zero hc_pos.ne' (abs_ne_zero.mpr h)
  have hz_l2 : ∑ j ∈ z.support, (z j) ^ 2 = 1 := by
    rw [hz_supp]
    have hsum : ∑ j ∈ w.support, (z j) ^ 2 = c ^ 2 * ∑ j ∈ w.support, (w j) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      simp only [z, Finsupp.smul_apply, smul_eq_mul, hwAbs_apply, mul_pow, sq_abs]
    rw [hsum]
    have hsq : (l2FinNorm w) ^ 2 = ∑ j ∈ w.support, (w j) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    rw [← hsq]; dsimp [c]; field_simp [hl2_pos.ne']
  have hz_norm : X.norm z < ε := by
    have h1 : X.norm z = c * X.norm w := by
      dsimp [z]; rw [X.norm_smul, abs_of_pos hc_pos, hwAbs_norm]
    rw [h1]; dsimp [c]; rw [inv_mul_lt_iff₀ hl2_pos]
    have h3 : 2 * X.norm w < ε * l2FinNorm w := by
      have := mul_lt_mul_of_pos_left hw hε
      have hrew : ε * (2 / ε * X.norm w) = 2 * X.norm w := by field_simp
      linarith
    linarith [X.norm_nonneg w]
  exact ⟨z, hz_nn, hz_l2, hz_norm⟩

/-! ### 5. Infinite Dyadic Schur Convolution Bound -/

private lemma dyadic_ratio_le (i j : ℤ) :
    (2 : ℝ) ^ (i + j) / ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j)) ≤ (2 : ℝ) ^ (-|i - j|) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hden : 0 < (2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j) := by positivity
  rw [div_le_iff₀ hden]
  have hmul :
      (2 : ℝ) ^ (-|i - j|) * ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j))
      = (2 : ℝ) ^ (2 * i - |i - j|) + (2 : ℝ) ^ (2 * j - |i - j|) := by
    rw [mul_add, ← zpow_add₀ h2pos.ne', ← zpow_add₀ h2pos.ne']; ring_nf
  rw [hmul]
  rcases le_total i j with hij | hji
  · have habs : |i - j| = j - i := by rw [abs_of_nonpos (sub_nonpos.mpr hij)]; ring
    have h1 : 2 * j - |i - j| = i + j := by rw [habs]; ring
    rw [h1]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * i - |i - j|) by positivity]
  · have habs : |i - j| = i - j := abs_of_nonneg (sub_nonneg.mpr hji)
    have h1 : 2 * i - |i - j| = i + j := by rw [habs]; ring
    rw [h1]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * j - |i - j|) by positivity]

private lemma dyadic_ratio_le_one (i j : ℤ) :
    (2 : ℝ) ^ (i + j) / ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j)) ≤ 1 := by
  have h1 := dyadic_ratio_le i j
  have h2 : (2 : ℝ) ^ (-|i - j|) ≤ (2 : ℝ) ^ (0 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by linarith [abs_nonneg (i - j)])
  rw [zpow_zero] at h2
  exact h1.trans h2

private lemma sum_two_zpow_neg_abs_le (S : Finset ℤ) (i : ℤ) :
    ∑ j ∈ S, (2 : ℝ) ^ (-|i - j|) ≤ 3 := by
  have hbound : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((1 / 2 : ℝ) ^ n) ≤ 2 := by
    intro N
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
    have hrew : ((1 / 2 : ℝ) ^ N - 1) / ((1 / 2 : ℝ) - 1) = 2 * (1 - (1 / 2 : ℝ) ^ N) := by ring
    rw [hrew]; linarith
  let S₁ := S.filter (fun j => j ≤ i)
  let S₂ := S.filter (fun j => i < j)
  have hsplit : ∑ j ∈ S, (2 : ℝ) ^ (-|i - j|) =
      (∑ j ∈ S₁, (2 : ℝ) ^ (-|i - j|)) + (∑ j ∈ S₂, (2 : ℝ) ^ (-|i - j|)) := by
    have hdisj : Disjoint S₁ S₂ := by rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
    have hunion : S₁ ∪ S₂ = S := by
      ext x; simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases le_or_gt x i with hle | hgt
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, hgt⟩
    rw [← Finset.sum_union hdisj, hunion]
  rw [hsplit]
  have hS1 : ∑ j ∈ S₁, (2 : ℝ) ^ (-|i - j|) ≤ 2 := by
    let g : ℤ → ℕ := fun j => (i - j).toNat
    have hinj : Set.InjOn g S₁ := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, S₁, Finset.mem_filter] at hx hy
      have hx' : (g x : ℤ) = i - x := Int.toNat_of_nonneg (by omega)
      have hy' : (g y : ℤ) = i - y := Int.toNat_of_nonneg (by omega)
      omega
    have heq : ∑ j ∈ S₁, (2 : ℝ) ^ (-|i - j|) = ∑ n ∈ S₁.image g, (1 / 2 : ℝ) ^ n := by
      rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
      apply Finset.sum_congr rfl; intro j hj
      simp only [S₁, Finset.mem_filter] at hj
      have h1 : |i - j| = ((g j : ℕ) : ℤ) := by
        rw [abs_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
      rw [h1, zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [heq]
    obtain ⟨N, hN⟩ : ∃ N, S₁.image g ⊆ Finset.range N :=
      ⟨(S₁.image g).sup id + 1, fun n hn => Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hN (fun _ _ _ => by positivity)).trans (hbound N)
  have hS2 : ∑ j ∈ S₂, (2 : ℝ) ^ (-|i - j|) ≤ 1 := by
    let g : ℤ → ℕ := fun j => (j - i - 1).toNat
    have hinj : Set.InjOn g S₂ := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, S₂, Finset.mem_filter] at hx hy
      have hx' : (g x : ℤ) = x - i - 1 := Int.toNat_of_nonneg (by omega)
      have hy' : (g y : ℤ) = y - i - 1 := Int.toNat_of_nonneg (by omega)
      omega
    have heq : ∑ j ∈ S₂, (2 : ℝ) ^ (-|i - j|) =
        (1 / 2 : ℝ) * ∑ n ∈ S₂.image g, (1 / 2 : ℝ) ^ n := by
      rw [Finset.mul_sum, Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
      apply Finset.sum_congr rfl; intro j hj
      simp only [S₂, Finset.mem_filter] at hj
      have h1 : |i - j| = ((g j + 1 : ℕ) : ℤ) := by
        rw [abs_of_neg (by omega)]
        have : (g j : ℤ) = j - i - 1 := Int.toNat_of_nonneg (by omega)
        push_cast; omega
      rw [h1, zpow_neg, zpow_natCast, one_div, inv_pow, pow_succ', mul_inv]
    rw [heq]
    obtain ⟨N, hN⟩ : ∃ N, S₂.image g ⊆ Finset.range N :=
      ⟨(S₂.image g).sup id + 1, fun n hn => Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))⟩
    have hle := (Finset.sum_le_sum_of_subset_of_nonneg hN (fun _ _ _ => by positivity)).trans (hbound N)
    linarith
  linarith

private lemma schur_dyadic_sum_fin (S : Finset ℤ) (d : ℤ → ℝ) (hd0 : ∀ j, 0 ≤ d j) :
    ∑ i ∈ S, ∑ j ∈ S, d i * d j *
      ((2 : ℝ) ^ (i + j) / ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j)))
    ≤ 3 * ∑ i ∈ S, (d i) ^ 2 := by
  have hstep1 :
      ∑ i ∈ S, ∑ j ∈ S, d i * d j *
        ((2 : ℝ) ^ (i + j) / ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j)))
      ≤ ∑ i ∈ S, ∑ j ∈ S, (((d i) ^ 2 + (d j) ^ 2) / 2) * (2 : ℝ) ^ (-|i - j|) := by
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    have h1 : d i * d j ≤ ((d i) ^ 2 + (d j) ^ 2) / 2 := by nlinarith [sq_nonneg (d i - d j)]
    have h2 := dyadic_ratio_le i j
    have hnn1 : 0 ≤ d i * d j := mul_nonneg (hd0 i) (hd0 j)
    have hnn2 : 0 ≤ (2 : ℝ) ^ (-|i - j|) := by positivity
    calc d i * d j * ((2 : ℝ) ^ (i + j) / ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j)))
        ≤ d i * d j * (2 : ℝ) ^ (-|i - j|) := mul_le_mul_of_nonneg_left h2 hnn1
      _ ≤ (((d i) ^ 2 + (d j) ^ 2) / 2) * (2 : ℝ) ^ (-|i - j|) :=
          mul_le_mul_of_nonneg_right h1 hnn2
  have hsplit :
      ∑ i ∈ S, ∑ j ∈ S, (((d i) ^ 2 + (d j) ^ 2) / 2) * (2 : ℝ) ^ (-|i - j|)
      = (1 / 2 : ℝ) * (∑ i ∈ S, (d i) ^ 2 * ∑ j ∈ S, (2 : ℝ) ^ (-|i - j|))
        + (1 / 2 : ℝ) * (∑ j ∈ S, (d j) ^ 2 * ∑ i ∈ S, (2 : ℝ) ^ (-|j - i|)) := by
    have hA : ∀ i j : ℤ, (((d i) ^ 2 + (d j) ^ 2) / 2) * (2 : ℝ) ^ (-|i - j|)
        = (1 / 2 : ℝ) * ((d i) ^ 2 * (2 : ℝ) ^ (-|i - j|))
          + (1 / 2 : ℝ) * ((d j) ^ 2 * (2 : ℝ) ^ (-|j - i|)) := by
      intro i j; rw [abs_sub_comm j i]; ring
    simp_rw [hA, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]; congr 1
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.mul_sum]
  have hB : ∑ i ∈ S, (d i) ^ 2 * ∑ j ∈ S, (2 : ℝ) ^ (-|i - j|) ≤ 3 * ∑ i ∈ S, (d i) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    nlinarith [sum_two_zpow_neg_abs_le S i, sq_nonneg (d i)]
  linarith [hstep1, hsplit, hB]

private lemma summable_sq_of_summable_nonneg {d : ℤ → ℝ} (hd0 : ∀ j, 0 ≤ d j)
    (hds : Summable d) : Summable (fun j => (d j) ^ 2) := by
  have hle : ∀ j, (d j) ^ 2 ≤ (∑' k, d k) * d j := by
    intro j
    have hj : d j ≤ ∑' k, d k := hds.le_tsum j (fun k _ => hd0 k)
    rw [sq]
    exact mul_le_mul_of_nonneg_right hj (hd0 j)
  exact Summable.of_nonneg_of_le (fun j => sq_nonneg _) hle (hds.mul_left _)

private lemma tsum_le_of_finset_sum_le {ι : Type*} {f : ι → ℝ} {B : ℝ}
    (hf : Summable f) (hB : ∀ S : Finset ι, ∑ i ∈ S, f i ≤ B) :
    ∑' i : ι, f i ≤ B :=
  le_of_tendsto hf.hasSum (Filter.Eventually.of_forall hB)

/-- Infinite dyadic Schur convolution bound (§1.1):
`∑' i, ∑' j, d i * d j * (2^{i+j} / (2^{2i} + 2^{2j})) ≤ 3 * ∑' i, (d i)^2`. -/
theorem schur_dyadic_sum (d : ℤ → ℝ) (hd0 : ∀ j, 0 ≤ d j) (hds : Summable (fun j => d j)) :
    ∑' i : ℤ, ∑' j : ℤ, d i * d j *
      ((2 : ℝ) ^ (i + j) / ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j)))
    ≤ 3 * ∑' i : ℤ, (d i) ^ 2 := by
  have hsq : Summable (fun i => (d i) ^ 2) := summable_sq_of_summable_nonneg hd0 hds
  have hterm_nn : ∀ i j : ℤ, 0 ≤ d i * d j *
      ((2 : ℝ) ^ (i + j) / ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j))) :=
    fun i j => mul_nonneg (mul_nonneg (hd0 i) (hd0 j)) (by positivity)
  have hinner_summable : ∀ i : ℤ, Summable (fun j : ℤ => d i * d j *
      ((2 : ℝ) ^ (i + j) / ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j)))) := by
    intro i
    refine Summable.of_nonneg_of_le (fun j => hterm_nn i j) (fun j => ?_) (hds.mul_left (d i))
    calc d i * d j * ((2 : ℝ) ^ (i + j) / ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j)))
        ≤ d i * d j * 1 := mul_le_mul_of_nonneg_left (dyadic_ratio_le_one i j) (mul_nonneg (hd0 i) (hd0 j))
      _ = d i * d j := mul_one _
  have houter_summable : Summable (fun i : ℤ => ∑' j : ℤ, d i * d j *
      ((2 : ℝ) ^ (i + j) / ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j)))) := by
    refine Summable.of_nonneg_of_le (fun i => tsum_nonneg (fun j => hterm_nn i j))
      (fun i => ?_) (hds.mul_right (∑' j, d j))
    calc ∑' j : ℤ, d i * d j * ((2 : ℝ) ^ (i + j) / ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j)))
        ≤ ∑' j : ℤ, d i * d j := by
          apply (hinner_summable i).tsum_le_tsum _ (hds.mul_left (d i))
          intro j
          calc d i * d j * ((2 : ℝ) ^ (i + j) / ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j)))
              ≤ d i * d j * 1 := mul_le_mul_of_nonneg_left (dyadic_ratio_le_one i j) (mul_nonneg (hd0 i) (hd0 j))
            _ = d i * d j := mul_one _
      _ = d i * ∑' j : ℤ, d j := tsum_mul_left
  apply tsum_le_of_finset_sum_le houter_summable
  intro S₁
  have hsum_le : ∀ S₂ : Finset ℤ,
      ∑ i ∈ S₁, ∑ j ∈ S₂, d i * d j *
        ((2 : ℝ) ^ (i + j) / ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j)))
      ≤ 3 * ∑' i : ℤ, (d i) ^ 2 := by
    intro S₂
    let S := S₁ ∪ S₂
    calc ∑ i ∈ S₁, ∑ j ∈ S₂, d i * d j *
          ((2 : ℝ) ^ (i + j) / ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j)))
        ≤ ∑ i ∈ S₁, ∑ j ∈ S, d i * d j *
            ((2 : ℝ) ^ (i + j) / ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j))) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
            Finset.subset_union_right (fun _ _ _ => hterm_nn i _))
      _ ≤ ∑ i ∈ S, ∑ j ∈ S, d i * d j *
            ((2 : ℝ) ^ (i + j) / ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j))) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            (fun i _ _ => Finset.sum_nonneg (fun j _ => hterm_nn i j))
      _ ≤ 3 * ∑ i ∈ S, (d i) ^ 2 := schur_dyadic_sum_fin S d hd0
      _ ≤ 3 * ∑' i : ℤ, (d i) ^ 2 :=
          mul_le_mul_of_nonneg_left (hsq.sum_le_tsum S (fun _ _ => sq_nonneg _)) (by norm_num)
  have hsum_eq : ∑ i ∈ S₁, ∑' j : ℤ, d i * d j *
        ((2 : ℝ) ^ (i + j) / ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j)))
      = ∑' j : ℤ, ∑ i ∈ S₁, d i * d j *
        ((2 : ℝ) ^ (i + j) / ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j))) :=
    (Summable.tsum_finsetSum (fun i _ => hinner_summable i)).symm
  rw [hsum_eq]
  apply tsum_le_of_finset_sum_le (summable_sum (fun i _ => hinner_summable i))
  intro S₂
  rw [Finset.sum_comm]
  exact hsum_le S₂

/-! ### 6. Dyadic Support Finiteness, Besov Triangle Inequality, and Finite-`q` Smooth Density -/

private lemma freqNorm_eq_norm_vec3R (k : Freq) :
    freqNorm k = ‖freqToVec3R k‖ := by
  unfold freqNorm freqNormSq freqToVec3R
  rw [EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  simp

private lemma one_le_freqNorm_of_ne_zero {k : Freq} (hk : k ≠ 0) :
    1 ≤ freqNorm k := by
  unfold freqNorm freqNormSq
  rw [Real.one_le_sqrt]
  have hex : ∃ i : Fin 3, k i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hk (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hge1 : (1 : ℝ) ≤ (k i₀ : ℝ) ^ 2 := by
    have h1 : (1 : ℤ) ≤ (k i₀) ^ 2 := by
      have : k i₀ ≤ -1 ∨ 1 ≤ k i₀ := by omega
      rcases this with h | h <;> nlinarith
    exact_mod_cast h1
  calc (1 : ℝ) ≤ (k i₀ : ℝ) ^ 2 := hge1
    _ ≤ ∑ i : Fin 3, (k i : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun i : Fin 3 => (k i : ℝ) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀)

private lemma summable_two_zpow_neg_ge_neg_one :
    Summable (fun j : ℤ => if j ≤ -2 then (0 : ℝ) else (2 : ℝ) ^ (-j)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · have hnat : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine hnat.congr (fun n => ?_)
    have hnot : ¬ ((n : ℤ) ≤ -2) := by omega
    simp [hnot, zpow_neg, one_div, inv_pow]
  · refine summable_of_ne_finset_zero (s := ({0, 1} : Finset ℕ)) (fun n hn => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have hle : (-(n : ℤ)) ≤ -2 := by omega
    simp [hle]

/-- For each dyadic index `j`, the set of integer wavevectors `k ∈ ℤ³` with `P.φ(2^{-j} k) ≠ 0`
is finite. -/
lemma dyadic_freq_support_finite (P : DyadicPartition) (j : ℤ) :
    (Function.support (fun k : Freq => P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k))).Finite := by
  let R : ℤ := ⌈(2 : ℝ) ^ (j + 1)⌉ + 1
  have hsub : Function.support (fun k : Freq => P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k)) ⊆
      {k : Freq | ∀ i : Fin 3, k i ∈ Set.Icc (-R) R} := by
    intro k hk
    simp only [Function.mem_support] at hk
    have hann := (P.support_annulus _ hk).2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-j)),
      ← freqNorm_eq_norm_vec3R] at hann
    have hfn : freqNorm k ≤ (2 : ℝ) ^ (j + 1) := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      have hmul := mul_le_mul_of_nonneg_left hann h2pos.le
      have h1 : (2 : ℝ) ^ j * ((2 : ℝ) ^ (-j) * freqNorm k) = freqNorm k := by
        rw [← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero, one_mul]
      have h2 : (2 : ℝ) ^ j * 2 = (2 : ℝ) ^ (j + 1) := by
        rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      linarith
    intro i
    have hcoord : |(k i : ℝ)| ≤ freqNorm k := by
      unfold freqNorm freqNormSq
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      exact Finset.single_le_sum (f := fun m : Fin 3 => (k m : ℝ) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hleR : |(k i : ℝ)| ≤ (R : ℝ) := by
      have hceil : (2 : ℝ) ^ (j + 1) ≤ (⌈(2 : ℝ) ^ (j + 1)⌉ : ℝ) := Int.le_ceil _
      have : (R : ℝ) = (⌈(2 : ℝ) ^ (j + 1)⌉ : ℝ) + 1 := by dsimp [R]; push_cast; ring
      linarith
    have habs := abs_le.mp hleR
    exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
  have hfin_box : ({k : Freq | ∀ i : Fin 3, k i ∈ Set.Icc (-R) R} : Set Freq).Finite := by
    have heq : {k : Freq | ∀ i : Fin 3, k i ∈ Set.Icc (-R) R} =
        Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (-R) R) := by
      ext k; simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    rw [heq]
    exact Set.Finite.pi (fun _ => Set.finite_Icc (-R) R)
  exact hfin_box.subset hsub

/-- Every raw solenoidal field has finitely supported `dyadicBlockHat P j v`. -/
lemma dyadicBlockHat_support_finite (P : DyadicPartition) (j : ℤ) (v : RawSolenoidalField) :
    (Function.support (dyadicBlockHat P j v)).Finite := by
  refine (dyadic_freq_support_finite P j).subset (fun k hk => ?_)
  simp only [Function.mem_support, dyadicBlockHat] at hk ⊢
  intro hphi; exact hk (by rw [hphi]; simp)

private lemma dyadicBlock_bddAbove (P : DyadicPartition) (j : ℤ) (v : RawSolenoidalField) :
    BddAbove (Set.range (fun x : Fin 3 → ℝ => ‖evalDyadicBlock P j v x‖)) := by
  have hfin := dyadicBlockHat_support_finite P j v
  refine ⟨∑ k ∈ hfin.toFinset, ‖dyadicBlockHat P j v k‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  unfold evalDyadicBlock
  rw [tsum_eq_sum (s := hfin.toFinset) (fun k hk => by
    have h0 : dyadicBlockHat P j v k = 0 := by
      by_contra hne; exact hk (hfin.mem_toFinset.mpr hne)
    simp [h0])]
  calc ‖∑ k ∈ hfin.toFinset, Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
          dyadicBlockHat P j v k‖
      ≤ ∑ k ∈ hfin.toFinset, ‖Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
          dyadicBlockHat P j v k‖ := norm_sum_le _ _
    _ = ∑ k ∈ hfin.toFinset, ‖dyadicBlockHat P j v k‖ := by
        apply Finset.sum_congr rfl; intro k _
        rw [norm_smul, show 2 * Real.pi * Complex.I * (kDotR k x : ℂ) =
          ((2 * Real.pi * kDotR k x : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Difference of two `RawSolenoidalField`s. -/
def rawSub (u v : RawSolenoidalField) : RawSolenoidalField where
  hat := fun k => u.hat k - v.hat k
  real_symm := fun k => by
    rw [u.real_symm k, v.real_symm k]
    ext i
    simp [conjVec]
  mean_zero := by simp [u.mean_zero, v.mean_zero]
  div_free := fun k => by
    unfold kDot
    have hsub : ∀ i : Fin 3, (k i : ℂ) * (u.hat k - v.hat k) i =
        (k i : ℂ) * u.hat k i - (k i : ℂ) * v.hat k i := fun i => by
      rw [PiLp.sub_apply, mul_sub]
    simp_rw [hsub, Finset.sum_sub_distrib]
    have hu := u.div_free k
    have hv := v.div_free k
    unfold kDot at hu hv
    rw [hu, hv, sub_self]

lemma dyadicAmp_rawSub (P : DyadicPartition) (u v : RawSolenoidalField) :
    dyadicAmp P (rawSub u v) = dyadicAmpDiff P u v := by
  funext j
  unfold dyadicAmp dyadicAmpDiff evalDyadicBlock dyadicBlockHat rawSub
  rfl

lemma dyadicAmp_nonneg (P : DyadicPartition) (v : RawSolenoidalField) (j : ℤ) :
    0 ≤ dyadicAmp P v j :=
  mul_nonneg (by positivity) (Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact norm_nonneg _))

lemma dyadicAmpDiff_nonneg (P : DyadicPartition) (u v : RawSolenoidalField) (j : ℤ) :
    0 ≤ dyadicAmpDiff P u v j := by
  rw [← dyadicAmp_rawSub]; exact dyadicAmp_nonneg P (rawSub u v) j

lemma dyadicAmpDiff_symm (P : DyadicPartition) (u v : RawSolenoidalField) (j : ℤ) :
    dyadicAmpDiff P u v j = dyadicAmpDiff P v u j := by
  unfold dyadicAmpDiff
  congr 1; congr 1; ext r; simp only [Set.mem_range]
  constructor <;> rintro ⟨x, rfl⟩ <;> refine ⟨x, ?_⟩
  · have heq : (∑' k : Freq, Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
        ((P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) : ℂ) • (v.hat k - u.hat k)))
      = -(∑' k : Freq, Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
        ((P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) : ℂ) • (u.hat k - v.hat k))) := by
      rw [← tsum_neg]
      congr 1; ext k; rw [← smul_neg, ← smul_neg, neg_sub]
    rw [heq, norm_neg]
  · have heq : (∑' k : Freq, Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
        ((P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) : ℂ) • (u.hat k - v.hat k)))
      = -(∑' k : Freq, Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
        ((P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) : ℂ) • (v.hat k - u.hat k))) := by
      rw [← tsum_neg]
      congr 1; ext k; rw [← smul_neg, ← smul_neg, neg_sub]
    rw [heq, norm_neg]

lemma dyadicAmpDiff_triangle (P : DyadicPartition) (u v w : RawSolenoidalField) (j : ℤ) :
    dyadicAmpDiff P u w j ≤ dyadicAmpDiff P u v j + dyadicAmpDiff P v w j := by
  rw [← dyadicAmp_rawSub, ← dyadicAmp_rawSub, ← dyadicAmp_rawSub]
  unfold dyadicAmp
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hne : (Set.range (fun x : Fin 3 → ℝ => ‖evalDyadicBlock P j (rawSub u w) x‖)).Nonempty :=
    ⟨‖evalDyadicBlock P j (rawSub u w) 0‖, ⟨0, rfl⟩⟩
  apply csSup_le hne
  rintro _ ⟨x, rfl⟩
  dsimp only
  have hadd : evalDyadicBlock P j (rawSub u w) x =
      evalDyadicBlock P j (rawSub u v) x + evalDyadicBlock P j (rawSub v w) x := by
    have hfin := dyadic_freq_support_finite P j
    unfold evalDyadicBlock
    have hsum_eq : ∀ f : RawSolenoidalField,
        ∑' k : Freq, Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) • dyadicBlockHat P j f k
        = ∑ k ∈ hfin.toFinset, Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
            dyadicBlockHat P j f k := fun f =>
      tsum_eq_sum (fun k hk => by
        have hphi : P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) = 0 := by
          by_contra hne; exact hk (hfin.mem_toFinset.mpr hne)
        rw [dyadicBlockHat, hphi]; simp)
    rw [hsum_eq, hsum_eq, hsum_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    simp only [dyadicBlockHat, rawSub, ← smul_add, sub_add_sub_cancel]
  rw [hadd]
  calc ‖evalDyadicBlock P j (rawSub u v) x + evalDyadicBlock P j (rawSub v w) x‖
      ≤ ‖evalDyadicBlock P j (rawSub u v) x‖ + ‖evalDyadicBlock P j (rawSub v w) x‖ := norm_add_le _ _
    _ ≤ sSup (Set.range (fun y => ‖evalDyadicBlock P j (rawSub u v) y‖)) +
        sSup (Set.range (fun y => ‖evalDyadicBlock P j (rawSub v w) y‖)) :=
        add_le_add (le_csSup (dyadicBlock_bddAbove P j (rawSub u v)) ⟨x, rfl⟩)
          (le_csSup (dyadicBlock_bddAbove P j (rawSub v w)) ⟨x, rfl⟩)

/-- Triangle inequality for `besovXDist` (and hence `besovQDist`) whenever the right-hand
sequences have bounded truncations (e.g., both differences lie in `ℬ_X` / `Ḃ^{-1}_{∞,q}`). -/
theorem besovXDist_triangle (P : DyadicPartition) (X : SymmetricSeqNorm)
    (u v w : RawSolenoidalField)
    (huv : BddAbove (Set.range (fun N : ℕ => X.norm (truncZ N (dyadicAmpDiff P u v)))))
    (hvw : BddAbove (Set.range (fun N : ℕ => X.norm (truncZ N (dyadicAmpDiff P v w))))) :
    besovXDist P X u w ≤ besovXDist P X u v + besovXDist P X v w := by
  unfold besovXDist seqNormX
  apply ciSup_le; intro N
  have hmono : X.norm (truncZ N (dyadicAmpDiff P u w)) ≤
      X.norm (truncZ N (dyadicAmpDiff P u v) + truncZ N (dyadicAmpDiff P v w)) := by
    apply X.norm_mono_abs; intro j
    rw [Finsupp.add_apply, truncZ_apply, truncZ_apply, truncZ_apply]
    split_ifs
    · rw [abs_of_nonneg (dyadicAmpDiff_nonneg P u w j),
        abs_of_nonneg (add_nonneg (dyadicAmpDiff_nonneg P u v j) (dyadicAmpDiff_nonneg P v w j))]
      exact dyadicAmpDiff_triangle P u v w j
    · simp
  calc X.norm (truncZ N (dyadicAmpDiff P u w))
      ≤ X.norm (truncZ N (dyadicAmpDiff P u v) + truncZ N (dyadicAmpDiff P v w)) := hmono
    _ ≤ X.norm (truncZ N (dyadicAmpDiff P u v)) + X.norm (truncZ N (dyadicAmpDiff P v w)) :=
        X.norm_add_le _ _
    _ ≤ (⨆ M : ℕ, X.norm (truncZ M (dyadicAmpDiff P u v))) +
        (⨆ M : ℕ, X.norm (truncZ M (dyadicAmpDiff P v w))) :=
        add_le_add (le_ciSup huv N) (le_ciSup hvw N)

lemma ellQVal_truncZ_bddAbove_of_inBesovQ (P : DyadicPartition) {q : ENNReal} (hq : 1 ≤ q)
    (f : RawSolenoidalField) (hf : InBesovQ P q f) :
    BddAbove (Set.range (fun N : ℕ => ellQVal q (truncZ N (dyadicAmp P f)))) := by
  unfold InBesovQ at hf
  by_cases htop : q = ⊤
  · rw [if_pos htop] at hf
    obtain ⟨B, hB⟩ := hf
    refine ⟨max B 0, ?_⟩
    rintro _ ⟨N, rfl⟩
    unfold ellQVal
    simp only [htop, ↓reduceIte]
    let s_nn : ℝ≥0 := (truncZ N (dyadicAmp P f)).support.sup
      (fun j => ‖truncZ N (dyadicAmp P f) j‖₊)
    have hnn : s_nn ≤ Real.toNNReal (max B 0) := by
      apply Finset.sup_le; intro j _
      rw [truncZ_apply]; split_ifs
      · have hleB : dyadicAmp P f j ≤ B := hB ⟨j, rfl⟩
        have hnn_j : 0 ≤ dyadicAmp P f j := dyadicAmp_nonneg P f j
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hnn_j,
          Real.coe_toNNReal _ (le_max_right _ _)]
        exact hleB.trans (le_max_left _ _)
      · simp
    have hcoe : (s_nn : ℝ) ≤ (Real.toNNReal (max B 0) : ℝ) := NNReal.coe_le_coe.mpr hnn
    rwa [Real.coe_toNNReal _ (le_max_right _ _)] at hcoe
  · rw [if_neg htop] at hf
    have hqpos : 0 < q.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hq).ne' htop
    refine ⟨(∑' j : ℤ, (dyadicAmp P f j) ^ q.toReal) ^ (1 / q.toReal), ?_⟩
    rintro _ ⟨N, rfl⟩
    unfold ellQVal
    simp only [htop, ↓reduceIte]
    apply Real.rpow_le_rpow
      (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))
    · have hle : ∑ j ∈ (truncZ N (dyadicAmp P f)).support, |(truncZ N (dyadicAmp P f)) j| ^ q.toReal
          ≤ ∑ j ∈ (truncZ N (dyadicAmp P f)).support, (dyadicAmp P f j) ^ q.toReal := by
        apply Finset.sum_le_sum; intro j _
        rw [truncZ_apply]; split_ifs
        · rw [abs_of_nonneg (dyadicAmp_nonneg P f j)]
        · rw [abs_zero, Real.zero_rpow hqpos.ne']
          exact Real.rpow_nonneg (dyadicAmp_nonneg P f j) _
      exact hle.trans (hf.sum_le_tsum _ (fun j _ => Real.rpow_nonneg (dyadicAmp_nonneg P f j) _))
    · exact (one_div_pos.mpr hqpos).le

/-- Triangle inequality for `besovQDist` (`1 ≤ q ≤ ∞`) when both distances have bounded
truncations (e.g. `b` is smooth and `u` is smooth or `f ∈ Ḃ^{-1}_{∞,q}`). -/
theorem besovQDist_triangle (P : DyadicPartition) {q : ENNReal} (hq : 1 ≤ q)
    (u v w : RawSolenoidalField)
    (huv : BddAbove (Set.range (fun N : ℕ => ellQVal q (truncZ N (dyadicAmpDiff P u v)))))
    (hvw : BddAbove (Set.range (fun N : ℕ => ellQVal q (truncZ N (dyadicAmpDiff P v w))))) :
    besovQDist P q u w ≤ besovQDist P q u v + besovQDist P q v w := by
  obtain ⟨X, hX_eq, _⟩ := ellQNorm_exists q hq
  rw [besovQDist_eq_besovXDist P hX_eq, besovQDist_eq_besovXDist P hX_eq,
    besovQDist_eq_besovXDist P hX_eq]
  apply besovXDist_triangle P X u v w
  · simpa only [hX_eq] using huv
  · simpa only [hX_eq] using hvw

/-- Smooth trigonometric-polynomial approximation in the full finite-`q` Besov space `Ḃ^{-1}_{∞,q}`
(Section 1.1): given `HasUniformMultiplierBound P`, `1 ≤ q < ∞`, and
`InBesovQ P q f`, for any `ε > 0` there exists a trigonometric polynomial `b : SmoothField`
with `besovQDist P q b.toRawSolenoidalField f < ε`. -/
theorem besov_smooth_approx_finite_q (P : DyadicPartition) (hmult : HasUniformMultiplierBound P)
    {q : ENNReal} (hq1 : 1 ≤ q) (hqtop : q ≠ ⊤)
    (f : RawSolenoidalField) (hf : InBesovQ P q f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ b : SmoothField,
      IsTrigPoly b.toRawSolenoidalField ∧
      besovQDist P q b.toRawSolenoidalField f < ε := by
  obtain ⟨C_φ, hCφ, hbound_mult⟩ := hmult
  unfold InBesovQ at hf
  rw [if_neg hqtop] at hf
  have hq_ge1 : 1 ≤ q.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hqtop hq1
  have hqpos : 0 < q.toReal := lt_of_lt_of_le zero_lt_one hq_ge1
  -- For any truncation radius M : ℕ, build the trigonometric polynomial `b_M = ∑_{|j| ≤ M} Δ_j f`.
  let mkTrunc (M : ℕ) : SmoothField := {
    hat := fun k => ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), dyadicBlockHat P j f k
    real_symm := fun k => by
      have hconj : ∀ (S : Finset ℤ) (g : ℤ → Vec3C),
          conjVec (∑ j ∈ S, g j) = ∑ j ∈ S, conjVec (g j) := by
        intro S g; ext i; simp [conjVec, WithLp.ofLp_sum]
      rw [hconj]
      apply Finset.sum_congr rfl; intro j _
      unfold dyadicBlockHat
      have hneg_vec : freqToVec3R (-k) = -freqToVec3R k := by
        ext i; simp [freqToVec3R, WithLp.ofLp_neg]
      rw [hneg_vec, smul_neg, P.even, f.real_symm k]
      ext i; simp [conjVec, WithLp.ofLp_smul]
    mean_zero := by simp [dyadicBlockHat, f.mean_zero]
    div_free := fun k => by
      have hlin : ∀ (S : Finset ℤ) (g : ℤ → Vec3C),
          kDot k (∑ j ∈ S, g j) = ∑ j ∈ S, kDot k (g j) := by
        intro S g; unfold kDot
        have hsum : ∀ i : Fin 3, (k i : ℂ) * (∑ j ∈ S, g j) i =
            ∑ j ∈ S, (k i : ℂ) * g j i := fun i => by
          rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
        simp_rw [hsum]
        exact Finset.sum_comm
      rw [hlin]
      apply Finset.sum_eq_zero; intro j _
      unfold dyadicBlockHat kDot
      have hsm : ∀ i : Fin 3, (k i : ℂ) * ((P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) : ℂ) • f.hat k) i =
          (P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) : ℂ) * ((k i : ℂ) * f.hat k i) := fun i => by
        rw [PiLp.smul_apply, smul_eq_mul]; ring
      simp_rw [hsm, ← Finset.mul_sum]
      have hfdiv := f.div_free k
      unfold kDot at hfdiv
      rw [hfdiv, mul_zero]
    summable_norm := by
      let S_supp := (Finset.Icc (-(M : ℤ)) (M : ℤ)).biUnion
        (fun j => (dyadic_freq_support_finite P j).toFinset)
      refine summable_of_ne_finset_zero (s := S_supp) (fun k hk => ?_)
      have h0 : ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), dyadicBlockHat P j f k = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        have hphi0 : P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) = 0 := by
          by_contra hne
          exact hk (Finset.mem_biUnion.mpr ⟨j, hj, (dyadic_freq_support_finite P j).mem_toFinset.mpr hne⟩)
        rw [dyadicBlockHat, hphi0]; simp
      simp [h0]
    rapid_decay := fun m => by
      let S_supp := (Finset.Icc (-(M : ℤ)) (M : ℤ)).biUnion
        (fun j => (dyadic_freq_support_finite P j).toFinset)
      refine summable_of_ne_finset_zero (s := S_supp) (fun k hk => ?_)
      have h0 : ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), dyadicBlockHat P j f k = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        have hphi0 : P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) = 0 := by
          by_contra hne
          exact hk (Finset.mem_biUnion.mpr ⟨j, hj, (dyadic_freq_support_finite P j).mem_toFinset.mpr hne⟩)
        rw [dyadicBlockHat, hphi0]; simp
      simp [h0]
  }
  have htrig : ∀ M : ℕ, IsTrigPoly (mkTrunc M).toRawSolenoidalField := by
    intro M
    let S_supp := (Finset.Icc (-(M : ℤ)) (M : ℤ)).biUnion
      (fun j => (dyadic_freq_support_finite P j).toFinset)
    refine S_supp.finite_toSet.subset (fun k hk => ?_)
    simp only [Function.mem_support, Finset.mem_coe] at hk ⊢
    by_contra hnot
    apply hk
    change ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), dyadicBlockHat P j f k = 0
    apply Finset.sum_eq_zero; intro j hj
    have hphi0 : P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) = 0 := by
      by_contra hne
      exact hnot (Finset.mem_biUnion.mpr ⟨j, hj, (dyadic_freq_support_finite P j).mem_toFinset.mpr hne⟩)
    rw [dyadicBlockHat, hphi0]; simp
  -- Key overlap lemma: if `φ(2^{-m} k) ≠ 0` and `φ(2^{-j} k) ≠ 0`, then `|j - m| ≤ 2`.
  have hoverlap : ∀ (m j : ℤ) (k : Freq),
      P.φ ((2 : ℝ) ^ (-m) • freqToVec3R k) ≠ 0 →
      P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) ≠ 0 →
      j ∈ Finset.Icc (m - 2) (m + 2) := by
    intro m j k hm hj
    have han_m := P.support_annulus _ hm
    have han_j := P.support_annulus _ hj
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-m))] at han_m
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-j))] at han_j
    have hnorm_pos : 0 < ‖freqToVec3R k‖ := by
      by_contra hle; push Not at hle
      have h0 : ‖freqToVec3R k‖ = 0 := le_antisymm hle (norm_nonneg _)
      rw [h0, mul_zero] at han_m; linarith [han_m.1]
    have hpow1 : (2 : ℝ) ^ (j - m) ≤ (2 : ℝ) ^ (2 : ℤ) := by
      have h1 : (2 : ℝ) ^ (-m) * ‖freqToVec3R k‖ ≤ 2 := han_m.2
      have h2 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-j) * ‖freqToVec3R k‖ := han_j.1
      have hmul : (2 : ℝ) ^ j * (1 / 2 : ℝ) ≤ ‖freqToVec3R k‖ := by
        have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j)
        rw [← mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, one_mul] at this
        exact this
      have hmul2 : (2 : ℝ) ^ (-m) * ((2 : ℝ) ^ j * (1 / 2 : ℝ)) ≤ 2 :=
        (mul_le_mul_of_nonneg_left hmul (by positivity)).trans h1
      have hrew : (2 : ℝ) ^ (-m) * ((2 : ℝ) ^ j * (1 / 2 : ℝ)) = (2 : ℝ) ^ (j - m) * (1 / 2 : ℝ) := by
        rw [← mul_assoc, ← zpow_add₀ (by norm_num)]; congr 2; ring
      rw [hrew] at hmul2
      norm_num; linarith
    have hpow2 : (2 : ℝ) ^ (m - j) ≤ (2 : ℝ) ^ (2 : ℤ) := by
      have h1 : (2 : ℝ) ^ (-j) * ‖freqToVec3R k‖ ≤ 2 := han_j.2
      have h2 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-m) * ‖freqToVec3R k‖ := han_m.1
      have hmul : (2 : ℝ) ^ m * (1 / 2 : ℝ) ≤ ‖freqToVec3R k‖ := by
        have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
        rw [← mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, one_mul] at this
        exact this
      have hmul2 : (2 : ℝ) ^ (-j) * ((2 : ℝ) ^ m * (1 / 2 : ℝ)) ≤ 2 :=
        (mul_le_mul_of_nonneg_left hmul (by positivity)).trans h1
      have hrew : (2 : ℝ) ^ (-j) * ((2 : ℝ) ^ m * (1 / 2 : ℝ)) = (2 : ℝ) ^ (m - j) * (1 / 2 : ℝ) := by
        rw [← mul_assoc, ← zpow_add₀ (by norm_num)]; congr 2; ring
      rw [hrew] at hmul2
      norm_num; linarith
    have hle1 : j - m ≤ 2 := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow1
    have hle2 : m - j ≤ 2 := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow2
    rw [Finset.mem_Icc]; omega
  -- For each m and M, bound `dyadicAmpDiff P (mkTrunc M) f m` by
  -- `4 * C_φ * ∑ j ∈ (Icc (m - 2) (m + 2)).filter (fun j => j ∉ Icc (-M) M), dyadicAmp P f j`!
  have hdiff_m : ∀ (M : ℕ) (m : ℤ),
      dyadicAmpDiff P (mkTrunc M).toRawSolenoidalField f m ≤
        4 * C_φ * ∑ j ∈ (Finset.Icc (m - 2) (m + 2)).filter
          (fun j => j ∉ Finset.Icc (-(M : ℤ)) (M : ℤ)), dyadicAmp P f j := by
    intro M m
    let R_set := (Finset.Icc (m - 2) (m + 2)).filter
      (fun j => j ∉ Finset.Icc (-(M : ℤ)) (M : ℤ))
    -- Construct each Δ_j f as a RawSolenoidalField (trigonometric polynomial)
    let blockField (j : ℤ) : RawSolenoidalField := {
      hat := dyadicBlockHat P j f
      real_symm := fun k => by
        unfold dyadicBlockHat
        have hneg_vec : freqToVec3R (-k) = -freqToVec3R k := by
          ext i; simp [freqToVec3R, WithLp.ofLp_neg]
        rw [hneg_vec, smul_neg, P.even, f.real_symm k]
        ext i; simp [conjVec, WithLp.ofLp_smul]
      mean_zero := by simp [dyadicBlockHat, f.mean_zero]
      div_free := fun k => by
        unfold dyadicBlockHat kDot
        have hsm : ∀ i : Fin 3, (k i : ℂ) * ((P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) : ℂ) • f.hat k) i =
            (P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) : ℂ) * ((k i : ℂ) * f.hat k i) := fun i => by
          rw [PiLp.smul_apply, smul_eq_mul]; ring
        simp_rw [hsm, ← Finset.mul_sum]
        have hfdiv := f.div_free k; unfold kDot at hfdiv; rw [hfdiv, mul_zero]
    }
    -- Show at every mode k, `Δ_m(mkTrunc M - f)` equals `- ∑ j ∈ R_set, Δ_m(blockField j)`!
    have hmode_eq : ∀ k : Freq,
        ((P.φ ((2 : ℝ) ^ (-m) • freqToVec3R k) : ℂ) • ((mkTrunc M).hat k - f.hat k))
        = - ∑ j ∈ R_set, dyadicBlockHat P m (blockField j) k := by
      intro k
      by_cases hk : k = 0
      · simp [hk, mkTrunc, dyadicBlockHat, f.mean_zero, blockField]
      · by_cases hm : P.φ ((2 : ℝ) ^ (-m) • freqToVec3R k) = 0
        · have hrhs : ∑ j ∈ R_set, dyadicBlockHat P m (blockField j) k = 0 :=
            Finset.sum_eq_zero (fun j _ => by rw [dyadicBlockHat, hm]; simp)
          rw [hm, hrhs]; simp
        · have hkvec : freqToVec3R k ≠ 0 := by
            intro h0; have := freqNorm_eq_norm_vec3R k; rw [h0, _root_.norm_zero] at this
            linarith [one_le_freqNorm_of_ne_zero hk]
          have hpart : ∑ j ∈ Finset.Icc (m - 2) (m + 2), P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) = 1 := by
            rw [← P.partition_unity _ hkvec]
            symm
            exact tsum_eq_sum (fun j hj => by
              by_contra hne; exact hj (hoverlap m j k hm hne))
          have htrunc_eq : (mkTrunc M).hat k =
              (∑ j ∈ (Finset.Icc (m - 2) (m + 2)).filter
                (fun j => j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ)),
                (P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) : ℂ)) • f.hat k := by
            change ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
                (P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) : ℂ) • f.hat k = _
            rw [Finset.sum_smul]
            have h1 : ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
                  (P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) : ℂ) • f.hat k
                = ∑ j ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter
                  (fun j => j ∈ Finset.Icc (m - 2) (m + 2)),
                  (P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) : ℂ) • f.hat k := by
              rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (-(M : ℤ)) (M : ℤ))
                (fun j => j ∈ Finset.Icc (m - 2) (m + 2))]
              have h0 : ∑ j ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter
                  (fun j => j ∉ Finset.Icc (m - 2) (m + 2)),
                  (P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) : ℂ) • f.hat k = 0 := by
                apply Finset.sum_eq_zero; intro j hj
                have hphi0 : P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) = 0 := by
                  by_contra hne; exact (Finset.mem_filter.mp hj).2 (hoverlap m j k hm hne)
                rw [hphi0]; simp
              rw [h0, add_zero]
            rw [h1]
            congr 1; ext j; simp [and_comm]
          have hsplit_sum :
              (∑ j ∈ (Finset.Icc (m - 2) (m + 2)).filter
                  (fun j => j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ)),
                  P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k))
              + (∑ j ∈ R_set, P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k)) = 1 := by
            rw [Finset.sum_filter_add_sum_filter_not, hpart]
          have hsub_coeff :
              (∑ j ∈ (Finset.Icc (m - 2) (m + 2)).filter
                (fun j => j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ)),
                (P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) : ℂ)) - 1
              = - ∑ j ∈ R_set, (P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) : ℂ) := by
            have hC : ((∑ j ∈ (Finset.Icc (m - 2) (m + 2)).filter
                  (fun j => j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ)),
                  P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k)) : ℂ)
                + ((∑ j ∈ R_set, P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k)) : ℂ) = 1 := by
              exact_mod_cast hsplit_sum
            push_cast at hC
            linear_combination hC
          rw [htrunc_eq]
          have hf1 : (∑ j ∈ (Finset.Icc (m - 2) (m + 2)).filter
                (fun j => j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ)),
                (P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) : ℂ)) • f.hat k - f.hat k
              = (- ∑ j ∈ R_set, (P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) : ℂ)) • f.hat k := by
            rw [← hsub_coeff, sub_smul, one_smul]
          rw [hf1, neg_smul, smul_neg, Finset.sum_smul, Finset.smul_sum]
          rfl
    -- Now bound `dyadicAmpDiff P (mkTrunc M) f m`
    rw [← dyadicAmp_rawSub]
    unfold dyadicAmp
    have hne : (Set.range (fun x : Fin 3 → ℝ =>
        ‖evalDyadicBlock P m (rawSub (mkTrunc M).toRawSolenoidalField f) x‖)).Nonempty :=
      ⟨_, ⟨0, rfl⟩⟩
    have hsup_le : sSup (Set.range (fun x : Fin 3 → ℝ =>
        ‖evalDyadicBlock P m (rawSub (mkTrunc M).toRawSolenoidalField f) x‖))
        ≤ ∑ j ∈ R_set, C_φ * supNorm (blockField j) := by
      apply csSup_le hne
      rintro _ ⟨x, rfl⟩
      dsimp only
      have hfin := dyadic_freq_support_finite P m
      have heval_eq : evalDyadicBlock P m (rawSub (mkTrunc M).toRawSolenoidalField f) x =
          - ∑ j ∈ R_set, evalDyadicBlock P m (blockField j) x := by
        unfold evalDyadicBlock
        have h1 : ∀ g : RawSolenoidalField,
            ∑' k : Freq, Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) • dyadicBlockHat P m g k
            = ∑ k ∈ hfin.toFinset, Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
                dyadicBlockHat P m g k := fun g =>
          tsum_eq_sum (fun k hk => by
            have hphi : P.φ ((2 : ℝ) ^ (-m) • freqToVec3R k) = 0 := by
              by_contra hne; exact hk (hfin.mem_toFinset.mpr hne)
            rw [dyadicBlockHat, hphi]; simp)
        rw [h1]
        simp_rw [h1]
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro k _
        have hm' := hmode_eq k
        change Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
            ((P.φ ((2 : ℝ) ^ (-m) • freqToVec3R k) : ℂ) • ((mkTrunc M).hat k - f.hat k)) = _
        rw [hm', smul_neg, Finset.smul_sum]
      rw [heval_eq, norm_neg]
      calc ‖∑ j ∈ R_set, evalDyadicBlock P m (blockField j) x‖
          ≤ ∑ j ∈ R_set, ‖evalDyadicBlock P m (blockField j) x‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ R_set, sSup (Set.range (fun y => ‖evalDyadicBlock P m (blockField j) y‖)) :=
            Finset.sum_le_sum (fun j _ => le_csSup (dyadicBlock_bddAbove P m (blockField j)) ⟨x, rfl⟩)
        _ ≤ ∑ j ∈ R_set, C_φ * supNorm (blockField j) :=
            Finset.sum_le_sum (fun j _ => hbound_mult m (blockField j) (dyadicBlockHat_support_finite P j f))
    calc (2 : ℝ) ^ (-m) * sSup (Set.range (fun x : Fin 3 → ℝ =>
            ‖evalDyadicBlock P m (rawSub (mkTrunc M).toRawSolenoidalField f) x‖))
        ≤ (2 : ℝ) ^ (-m) * ∑ j ∈ R_set, C_φ * supNorm (blockField j) :=
          mul_le_mul_of_nonneg_left hsup_le (by positivity)
      _ = C_φ * ∑ j ∈ R_set, (2 : ℝ) ^ (j - m) * dyadicAmp P f j := by
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          unfold dyadicAmp supNorm evalTorus blockField evalDyadicBlock
          have hpow : (2 : ℝ) ^ (-m) = (2 : ℝ) ^ (j - m) * (2 : ℝ) ^ (-j) := by
            rw [← zpow_add₀ (by norm_num)]; congr 1; ring
          rw [hpow]; ring
      _ ≤ C_φ * ∑ j ∈ R_set, 4 * dyadicAmp P f j := by
          apply mul_le_mul_of_nonneg_left _ hCφ.le
          apply Finset.sum_le_sum; intro j hj
          have hj_le : j - m ≤ 2 := by
            have := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1; omega
          have hpow4 : (2 : ℝ) ^ (j - m) ≤ 4 := by
            have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj_le
            norm_num at this; exact this
          exact mul_le_mul_of_nonneg_right hpow4 (dyadicAmp_nonneg P f j)
      _ = 4 * C_φ * ∑ j ∈ R_set, dyadicAmp P f j := by
          rw [← Finset.mul_sum]; ring
  -- Now bound `∑'_m (dyadicAmpDiff P (mkTrunc M) f m)^q` by a constant times the tail `∑_{|j| > M} d_j(f)^q`!
  -- By Jensen / power-mean on ≤ 5 terms: `(∑_{j ∈ R_set} a_j)^q ≤ 5^q * ∑_{j ∈ R_set} a_j^q`
  have hsum_pow_le : ∀ (S : Finset ℤ) (a : ℤ → ℝ),
      (∀ j ∈ S, 0 ≤ a j) → S.card ≤ 5 →
      (∑ j ∈ S, a j) ^ q.toReal ≤ (5 : ℝ) ^ q.toReal * ∑ j ∈ S, (a j) ^ q.toReal := by
    intro S a ha hcard
    by_cases hS : S.Nonempty
    · obtain ⟨j₀, hj₀, hmax⟩ := S.exists_max_image a hS
      have h1 : ∑ j ∈ S, a j ≤ (5 : ℝ) * a j₀ := by
        calc ∑ j ∈ S, a j ≤ ∑ _ ∈ S, a j₀ := Finset.sum_le_sum hmax
          _ = (S.card : ℝ) * a j₀ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (5 : ℝ) * a j₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (ha j₀ hj₀)
      calc (∑ j ∈ S, a j) ^ q.toReal
          ≤ ((5 : ℝ) * a j₀) ^ q.toReal :=
            Real.rpow_le_rpow (Finset.sum_nonneg ha) h1 hqpos.le
        _ = (5 : ℝ) ^ q.toReal * (a j₀) ^ q.toReal := Real.mul_rpow (by norm_num) (ha j₀ hj₀)
        _ ≤ (5 : ℝ) ^ q.toReal * ∑ j ∈ S, (a j) ^ q.toReal :=
            mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (fun j hj => Real.rpow_nonneg (ha j hj) _) hj₀) (by positivity)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simp [Real.zero_rpow hqpos.ne']
  -- Constant K := (20 * C_φ)^q * 5
  let K : ℝ := (20 * C_φ) ^ q.toReal * 5
  have hKpos : 0 < K := by positivity
  -- Since `∑'_j (d_j(f))^q` converges, choose `M` so the tail outside `[-M, M]` is `< ε^q / (2 * K)`!
  have htail_lim : Tendsto (fun M : ℕ =>
      ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (dyadicAmp P f j) ^ q.toReal)
      atTop (nhds (∑' j : ℤ, (dyadicAmp P f j) ^ q.toReal)) := by
    have hcov : Tendsto (fun M : ℕ => Finset.Icc (-(M : ℤ)) (M : ℤ)) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro S
      refine ⟨S.sup (fun j => j.natAbs), fun M hM j hj => ?_⟩
      have hle : j.natAbs ≤ S.sup (fun i => i.natAbs) := Finset.le_sup hj
      rw [Finset.mem_Icc]; omega
    exact hf.hasSum.comp hcov
  have htarget_pos : 0 < ε ^ q.toReal / (2 * K) := by positivity
  have hev := htail_lim.eventually (Metric.ball_mem_nhds _ htarget_pos)
  obtain ⟨M, hM⟩ := hev.exists
  have htail_lt : (∑' j : ℤ, (dyadicAmp P f j) ^ q.toReal) -
      (∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (dyadicAmp P f j) ^ q.toReal) < ε ^ q.toReal / (2 * K) := by
    rw [Real.dist_eq] at hM
    exact (le_abs_self _).trans_lt (by rwa [abs_sub_comm] at hM)
  refine ⟨mkTrunc M, htrig M, ?_⟩
  -- Bound every finite truncation `ellQVal q (truncZ N (dyadicAmpDiff P (mkTrunc M) f))` by
  -- `(K * tail)^(1/q) < ε / 2^(1/q) < ε`!
  have htrunc_le : ∀ N : ℕ,
      ellQVal q (truncZ N (dyadicAmpDiff P (mkTrunc M).toRawSolenoidalField f))
      ≤ (ε ^ q.toReal / 2) ^ (1 / q.toReal) := by
    intro N
    unfold ellQVal
    simp only [hqtop, ↓reduceIte]
    apply Real.rpow_le_rpow
      (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)) _
      (one_div_pos.mpr hqpos).le
    let S := (truncZ N (dyadicAmpDiff P (mkTrunc M).toRawSolenoidalField f)).support
    have h1 : ∑ m ∈ S, |(truncZ N (dyadicAmpDiff P (mkTrunc M).toRawSolenoidalField f)) m| ^ q.toReal
        ≤ ∑ m ∈ S, (20 * C_φ) ^ q.toReal *
            ∑ j ∈ (Finset.Icc (m - 2) (m + 2)).filter
              (fun j => j ∉ Finset.Icc (-(M : ℤ)) (M : ℤ)), (dyadicAmp P f j) ^ q.toReal := by
      apply Finset.sum_le_sum; intro m _
      have htm : |(truncZ N (dyadicAmpDiff P (mkTrunc M).toRawSolenoidalField f)) m|
          ≤ dyadicAmpDiff P (mkTrunc M).toRawSolenoidalField f m := by
        rw [truncZ_apply]; split_ifs
        · rw [abs_of_nonneg (dyadicAmpDiff_nonneg P _ _ m)]
        · rw [abs_zero]; exact dyadicAmpDiff_nonneg P _ _ m
      have hcard5 : ((Finset.Icc (m - 2) (m + 2)).filter
          (fun j => j ∉ Finset.Icc (-(M : ℤ)) (M : ℤ))).card ≤ 5 := by
        calc ((Finset.Icc (m - 2) (m + 2)).filter _).card
            ≤ (Finset.Icc (m - 2) (m + 2)).card := Finset.card_filter_le _ _
          _ = 5 := by rw [Int.card_Icc]; omega
      calc |(truncZ N (dyadicAmpDiff P (mkTrunc M).toRawSolenoidalField f)) m| ^ q.toReal
          ≤ (dyadicAmpDiff P (mkTrunc M).toRawSolenoidalField f m) ^ q.toReal :=
            Real.rpow_le_rpow (abs_nonneg _) htm hqpos.le
        _ ≤ (4 * C_φ * ∑ j ∈ (Finset.Icc (m - 2) (m + 2)).filter
              (fun j => j ∉ Finset.Icc (-(M : ℤ)) (M : ℤ)), dyadicAmp P f j) ^ q.toReal :=
            Real.rpow_le_rpow (dyadicAmpDiff_nonneg P _ _ m) (hdiff_m M m) hqpos.le
        _ = (4 * C_φ) ^ q.toReal * (∑ j ∈ (Finset.Icc (m - 2) (m + 2)).filter
              (fun j => j ∉ Finset.Icc (-(M : ℤ)) (M : ℤ)), dyadicAmp P f j) ^ q.toReal :=
            Real.mul_rpow (by positivity) (Finset.sum_nonneg (fun j _ => dyadicAmp_nonneg P f j))
        _ ≤ (4 * C_φ) ^ q.toReal * ((5 : ℝ) ^ q.toReal * ∑ j ∈ (Finset.Icc (m - 2) (m + 2)).filter
              (fun j => j ∉ Finset.Icc (-(M : ℤ)) (M : ℤ)), (dyadicAmp P f j) ^ q.toReal) :=
            mul_le_mul_of_nonneg_left
              (hsum_pow_le _ _ (fun j _ => dyadicAmp_nonneg P f j) hcard5) (by positivity)
        _ = (20 * C_φ) ^ q.toReal * ∑ j ∈ (Finset.Icc (m - 2) (m + 2)).filter
              (fun j => j ∉ Finset.Icc (-(M : ℤ)) (M : ℤ)), (dyadicAmp P f j) ^ q.toReal := by
            rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by norm_num)]
            congr 2; ring
    -- Swap sums over m ∈ S and j ∉ [-M, M]: each j appears for at most 5 values of m (m ∈ [j-2, j+2])!
    let J_all := S.biUnion (fun m => (Finset.Icc (m - 2) (m + 2)).filter
      (fun j => j ∉ Finset.Icc (-(M : ℤ)) (M : ℤ)))
    have hdisj_JM : Disjoint J_all (Finset.Icc (-(M : ℤ)) (M : ℤ)) := by
      rw [Finset.disjoint_left]
      intro j hj
      obtain ⟨m, _, hmj⟩ := Finset.mem_biUnion.mp hj
      exact (Finset.mem_filter.mp hmj).2
    have hswap :
        ∑ m ∈ S, ∑ j ∈ (Finset.Icc (m - 2) (m + 2)).filter
          (fun j => j ∉ Finset.Icc (-(M : ℤ)) (M : ℤ)), (dyadicAmp P f j) ^ q.toReal
        ≤ 5 * ∑ j ∈ J_all, (dyadicAmp P f j) ^ q.toReal := by
      have hrew : ∀ m ∈ S,
          ∑ j ∈ (Finset.Icc (m - 2) (m + 2)).filter
            (fun j => j ∉ Finset.Icc (-(M : ℤ)) (M : ℤ)), (dyadicAmp P f j) ^ q.toReal
          = ∑ j ∈ J_all, if m ∈ Finset.Icc (j - 2) (j + 2) then (dyadicAmp P f j) ^ q.toReal else 0 := by
        intro m hm
        rw [← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext j
        simp only [Finset.mem_filter, Finset.mem_Icc, J_all, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨⟨m, hm, ⟨⟨h1, h2⟩, h3⟩⟩, ⟨by omega, by omega⟩⟩
        · rintro ⟨⟨m', _, ⟨_, h3⟩⟩, ⟨h1, h2⟩⟩
          exact ⟨⟨by omega, by omega⟩, h3⟩
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_le_sum; intro j _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard_m : (S.filter (fun m => m ∈ Finset.Icc (j - 2) (j + 2))).card ≤ 5 := by
        have hsub : S.filter (fun m => m ∈ Finset.Icc (j - 2) (j + 2)) ⊆ Finset.Icc (j - 2) (j + 2) :=
          fun m hm => (Finset.mem_filter.mp hm).2
        calc (S.filter _).card ≤ (Finset.Icc (j - 2) (j + 2)).card := Finset.card_le_card hsub
          _ = 5 := by rw [Int.card_Icc]; omega
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_m)
        (Real.rpow_nonneg (dyadicAmp_nonneg P f j) _)
    have hJ_le_tail : ∑ j ∈ J_all, (dyadicAmp P f j) ^ q.toReal ≤
        (∑' j : ℤ, (dyadicAmp P f j) ^ q.toReal) -
        (∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (dyadicAmp P f j) ^ q.toReal) := by
      have hunion := hf.sum_le_tsum (J_all ∪ Finset.Icc (-(M : ℤ)) (M : ℤ))
        (fun j _ => Real.rpow_nonneg (dyadicAmp_nonneg P f j) _)
      rw [Finset.sum_union hdisj_JM] at hunion
      linarith
    calc ∑ m ∈ S, |(truncZ N (dyadicAmpDiff P (mkTrunc M).toRawSolenoidalField f)) m| ^ q.toReal
        ≤ (20 * C_φ) ^ q.toReal * ∑ m ∈ S, ∑ j ∈ (Finset.Icc (m - 2) (m + 2)).filter
            (fun j => j ∉ Finset.Icc (-(M : ℤ)) (M : ℤ)), (dyadicAmp P f j) ^ q.toReal := by
          rw [Finset.mul_sum]; exact h1
      _ ≤ (20 * C_φ) ^ q.toReal * (5 * ∑ j ∈ J_all, (dyadicAmp P f j) ^ q.toReal) :=
          mul_le_mul_of_nonneg_left hswap (by positivity)
      _ = K * ∑ j ∈ J_all, (dyadicAmp P f j) ^ q.toReal := by dsimp [K]; ring
      _ ≤ K * ((∑' j : ℤ, (dyadicAmp P f j) ^ q.toReal) -
            (∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (dyadicAmp P f j) ^ q.toReal)) :=
          mul_le_mul_of_nonneg_left hJ_le_tail hKpos.le
      _ ≤ K * (ε ^ q.toReal / (2 * K)) := mul_le_mul_of_nonneg_left htail_lt.le hKpos.le
      _ = ε ^ q.toReal / 2 := by field_simp [hKpos.ne']
  have hsup_le : besovQDist P q (mkTrunc M).toRawSolenoidalField f ≤
      (ε ^ q.toReal / 2) ^ (1 / q.toReal) := by
    unfold besovQDist ellQSeqNorm
    exact ciSup_le htrunc_le
  have hstrict : (ε ^ q.toReal / 2) ^ (1 / q.toReal) < ε := by
    have hhalf : ε ^ q.toReal / 2 < ε ^ q.toReal := by
      have : 0 < ε ^ q.toReal := Real.rpow_pos_of_pos hε _
      linarith
    calc (ε ^ q.toReal / 2) ^ (1 / q.toReal)
        < (ε ^ q.toReal) ^ (1 / q.toReal) :=
          Real.rpow_lt_rpow (by positivity) hhalf (one_div_pos.mpr hqpos)
      _ = ε := by rw [← Real.rpow_mul hε.le, mul_one_div_cancel hqpos.ne', Real.rpow_one]
  exact lt_of_le_of_lt hsup_le hstrict

/-! ### 7. Smooth Field Dyadic Summability and `BMO⁻¹` Heat Bound (§1.1) -/

private lemma summable_dyadicBlockHat (P : DyadicPartition) (j : ℤ) (v : WienerField) :
    Summable (fun k : Freq => ‖dyadicBlockHat P j v.toRawSolenoidalField k‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) v.summable_norm
  unfold dyadicBlockHat
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.nonneg _)]
  calc P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) * ‖v.hat k‖
      ≤ 1 * ‖v.hat k‖ := mul_le_mul_of_nonneg_right (P.le_one _) (norm_nonneg _)
    _ = ‖v.hat k‖ := one_mul _

private lemma norm_evalDyadicBlock_le (P : DyadicPartition) (j : ℤ) (v : WienerField)
    (x : Fin 3 → ℝ) :
    ‖evalDyadicBlock P j v.toRawSolenoidalField x‖ ≤
      ∑' k : Freq, ‖dyadicBlockHat P j v.toRawSolenoidalField k‖ := by
  unfold evalDyadicBlock
  have hsm : Summable (fun k : Freq =>
      ‖Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
        dyadicBlockHat P j v.toRawSolenoidalField k‖) := by
    refine (summable_dyadicBlockHat P j v).congr (fun k => ?_)
    rw [norm_smul, show 2 * Real.pi * Complex.I * (kDotR k x : ℂ) =
      ((2 * Real.pi * kDotR k x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  calc ‖∑' k : Freq, Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
          dyadicBlockHat P j v.toRawSolenoidalField k‖
      ≤ ∑' k : Freq, ‖Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
          dyadicBlockHat P j v.toRawSolenoidalField k‖ := norm_tsum_le_tsum_norm hsm
    _ = ∑' k : Freq, ‖dyadicBlockHat P j v.toRawSolenoidalField k‖ := by
        congr 1; ext k
        rw [norm_smul, show 2 * Real.pi * Complex.I * (kDotR k x : ℂ) =
          ((2 * Real.pi * kDotR k x : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma dyadicBlockSup_le (P : DyadicPartition) (j : ℤ) (v : WienerField) :
    sSup (Set.range (fun x : Fin 3 → ℝ => ‖evalDyadicBlock P j v.toRawSolenoidalField x‖))
      ≤ ∑' k : Freq, ‖dyadicBlockHat P j v.toRawSolenoidalField k‖ := by
  have hne : (Set.range (fun x : Fin 3 → ℝ =>
      ‖evalDyadicBlock P j v.toRawSolenoidalField x‖)).Nonempty :=
    ⟨‖evalDyadicBlock P j v.toRawSolenoidalField 0‖, ⟨0, rfl⟩⟩
  apply csSup_le hne
  rintro _ ⟨x, rfl⟩
  exact norm_evalDyadicBlock_le P j v x

private lemma dyadicBlockHat_eq_zero_of_lt_neg_one (P : DyadicPartition) (v : RawSolenoidalField)
    {j : ℤ} (hj : j ≤ -2) (k : Freq) : dyadicBlockHat P j v k = 0 := by
  unfold dyadicBlockHat
  by_cases hk : k = 0
  · simp [hk, v.mean_zero]
  · have hphi0 : P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) = 0 := by
      by_contra hne
      have hann := (P.support_annulus _ hne).2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-j)),
        ← freqNorm_eq_norm_vec3R] at hann
      have h1 : (1 : ℝ) ≤ freqNorm k := one_le_freqNorm_of_ne_zero hk
      have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ (-j) := by
        have hle : (2 : ℤ) ≤ -j := by omega
        have hz : (2 : ℝ) ^ (2 : ℤ) ≤ (2 : ℝ) ^ (-j) := zpow_le_zpow_right₀ (by norm_num) hle
        have h4 : (2 : ℝ) ^ (2 : ℤ) = 4 := by norm_num
        linarith
      nlinarith
    rw [hphi0]; simp

private lemma dyadicAmp_eq_zero_of_lt_neg_one (P : DyadicPartition) (v : RawSolenoidalField)
    {j : ℤ} (hj : j ≤ -2) : dyadicAmp P v j = 0 := by
  unfold dyadicAmp evalDyadicBlock
  simp [dyadicBlockHat_eq_zero_of_lt_neg_one P v hj]

private lemma dyadicAmp_summable_of_smooth (P : DyadicPartition) (v : SmoothField) :
    Summable (fun j : ℤ => dyadicAmp P v.toRawSolenoidalField j) := by
  have hbound : ∀ j : ℤ, dyadicAmp P v.toRawSolenoidalField j ≤
      if j ≤ -2 then 0 else (2 : ℝ) ^ (-j) * wienerNorm v.toWienerField := by
    intro j
    split_ifs with hj
    · rw [dyadicAmp_eq_zero_of_lt_neg_one P v.toRawSolenoidalField hj]
    · unfold dyadicAmp wienerNorm
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc sSup (Set.range (fun x : Fin 3 → ℝ => ‖evalDyadicBlock P j v.toRawSolenoidalField x‖))
          ≤ ∑' k : Freq, ‖dyadicBlockHat P j v.toRawSolenoidalField k‖ :=
            dyadicBlockSup_le P j v.toWienerField
        _ ≤ ∑' k : Freq, ‖v.hat k‖ := by
            apply (summable_dyadicBlockHat P j v.toWienerField).tsum_le_tsum _ v.summable_norm
            intro k
            unfold dyadicBlockHat
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.nonneg _)]
            calc P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) * ‖v.hat k‖
                ≤ 1 * ‖v.hat k‖ := mul_le_mul_of_nonneg_right (P.le_one _) (norm_nonneg _)
              _ = ‖v.hat k‖ := one_mul _
  refine Summable.of_nonneg_of_le (dyadicAmp_nonneg P v.toRawSolenoidalField) hbound ?_
  refine (summable_two_zpow_neg_ge_neg_one.mul_right (wienerNorm v.toWienerField)).congr (fun j => ?_)
  split_ifs <;> ring

private lemma l2_tsum_le_besovXNorm (P : DyadicPartition) (X : SymmetricSeqNorm)
    {C_X : ℝ} (hCX : 0 < C_X) (hCtrl : ∀ z : ℤ →₀ ℝ, l2FinNorm z ≤ C_X * X.norm z)
    (v : SmoothField) :
    ∑' j : ℤ, (dyadicAmp P v.toRawSolenoidalField j) ^ 2 ≤
      (C_X * besovXNorm P X v.toRawSolenoidalField) ^ 2 := by
  have hd_nn : ∀ j, 0 ≤ dyadicAmp P v.toRawSolenoidalField j := dyadicAmp_nonneg P v.toRawSolenoidalField
  have hd_sum : Summable (fun j => dyadicAmp P v.toRawSolenoidalField j) :=
    dyadicAmp_summable_of_smooth P v
  have hd_abs_sum : Summable (fun j => |dyadicAmp P v.toRawSolenoidalField j|) :=
    hd_sum.congr (fun j => (abs_of_nonneg (hd_nn j)).symm)
  have hsq_sum : Summable (fun j => (dyadicAmp P v.toRawSolenoidalField j) ^ 2) :=
    summable_sq_of_summable_nonneg hd_nn hd_sum
  apply tsum_le_of_finset_sum_le hsq_sum
  intro S
  obtain ⟨N, hN⟩ : ∃ N : ℕ, S ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    refine ⟨S.sup (fun j => j.natAbs), fun j hj => ?_⟩
    have hle : j.natAbs ≤ S.sup (fun i => i.natAbs) := Finset.le_sup hj
    rw [Finset.mem_Icc]; omega
  let z := truncZ N (dyadicAmp P v.toRawSolenoidalField)
  have hsum_le : ∑ j ∈ S, (dyadicAmp P v.toRawSolenoidalField j) ^ 2 ≤ (l2FinNorm z) ^ 2 := by
    unfold l2FinNorm
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    have hS_eq : ∑ j ∈ S, (dyadicAmp P v.toRawSolenoidalField j) ^ 2 = ∑ j ∈ S, (z j) ^ 2 := by
      apply Finset.sum_congr rfl; intro j hj; simp [z, truncZ_apply, hN hj]
    rw [hS_eq]
    have hsub : S.filter (fun j => z j ≠ 0) ⊆ z.support := fun j hj =>
      Finsupp.mem_support_iff.mpr (Finset.mem_filter.mp hj).2
    calc ∑ j ∈ S, (z j) ^ 2
        = ∑ j ∈ S.filter (fun j => z j ≠ 0), (z j) ^ 2 := by
          rw [← Finset.sum_filter_add_sum_filter_not S (fun j => z j ≠ 0)]
          have h0 : ∑ j ∈ S.filter (fun j => ¬ z j ≠ 0), (z j) ^ 2 = 0 :=
            Finset.sum_eq_zero (fun j hj => by
              have := (Finset.mem_filter.mp hj).2; push Not at this; simp [this])
          linarith
      _ ≤ ∑ j ∈ z.support, (z j) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  have hl2_le : l2FinNorm z ≤ C_X * besovXNorm P X v.toRawSolenoidalField := by
    calc l2FinNorm z ≤ C_X * X.norm z := hCtrl z
      _ ≤ C_X * besovXNorm P X v.toRawSolenoidalField :=
          mul_le_mul_of_nonneg_left (truncZ_le_seqNormX X _ hd_abs_sum N) hCX.le
  calc ∑ j ∈ S, (dyadicAmp P v.toRawSolenoidalField j) ^ 2
      ≤ (l2FinNorm z) ^ 2 := hsum_le
    _ ≤ (C_X * besovXNorm P X v.toRawSolenoidalField) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hl2_le 2

private def smoothField_sub (a b : SmoothField) : SmoothField where
  hat := fun k => a.hat k - b.hat k
  summable_norm := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => norm_sub_le (a.hat k) (b.hat k))
      (a.summable_norm.add b.summable_norm)
  real_symm := fun k => by
    rw [a.real_symm k, b.real_symm k]
    ext i; simp [conjVec, WithLp.ofLp_sub]
  mean_zero := by simp [a.mean_zero, b.mean_zero]
  div_free := fun k => by
    unfold kDot
    have hsub : ∀ i : Fin 3, (k i : ℂ) * (a.hat k - b.hat k) i =
        (k i : ℂ) * a.hat k i - (k i : ℂ) * b.hat k i := fun i => by
      rw [PiLp.sub_apply, mul_sub]
    simp_rw [hsub, Finset.sum_sub_distrib]
    have ha := a.div_free k
    have hb := b.div_free k
    unfold kDot at ha hb
    rw [ha, hb, sub_self]
  rapid_decay := fun m => by
    have hnn : ∀ k : Freq, 0 ≤ (1 + freqNorm k) ^ m := fun k => by
      have : 0 ≤ freqNorm k := Real.sqrt_nonneg _
      positivity
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hnn k) (norm_nonneg _))
      (fun k => ?_) ((a.rapid_decay m).add (b.rapid_decay m))
    have htri := norm_sub_le (a.hat k) (b.hat k)
    calc (1 + freqNorm k) ^ m * ‖a.hat k - b.hat k‖
        ≤ (1 + freqNorm k) ^ m * (‖a.hat k‖ + ‖b.hat k‖) := mul_le_mul_of_nonneg_left htri (hnn k)
      _ = (1 + freqNorm k) ^ m * ‖a.hat k‖ + (1 + freqNorm k) ^ m * ‖b.hat k‖ := by ring

private lemma heatSupNorm_continuousOn (v : SmoothField) :
    ContinuousOn (fun t : ℝ => heatSupNorm t v.toWienerField) (Set.Ici (0 : ℝ)) := by
  have hC_sum : Summable (fun k : Freq => (2 * Real.pi * freqNorm k) ^ 2 * ‖v.hat k‖) := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (norm_nonneg _))
      (fun k => ?_) ((v.rapid_decay 2).mul_left ((2 * Real.pi) ^ 2))
    have h1 : (2 * Real.pi * freqNorm k) ^ 2 ≤ (2 * Real.pi) ^ 2 * (1 + freqNorm k) ^ 2 := by
      have hfn : 0 ≤ freqNorm k := Real.sqrt_nonneg _
      have hpi : 0 ≤ (2 * Real.pi) ^ 2 := sq_nonneg _
      have hsq : freqNorm k ^ 2 ≤ (1 + freqNorm k) ^ 2 := by nlinarith
      calc (2 * Real.pi * freqNorm k) ^ 2
          = (2 * Real.pi) ^ 2 * freqNorm k ^ 2 := by ring
        _ ≤ (2 * Real.pi) ^ 2 * (1 + freqNorm k) ^ 2 := mul_le_mul_of_nonneg_left hsq hpi
    calc (2 * Real.pi * freqNorm k) ^ 2 * ‖v.hat k‖
        ≤ ((2 * Real.pi) ^ 2 * (1 + freqNorm k) ^ 2) * ‖v.hat k‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = (2 * Real.pi) ^ 2 * ((1 + freqNorm k) ^ 2 * ‖v.hat k‖) := by ring
  let L := ∑' k : Freq, (2 * Real.pi * freqNorm k) ^ 2 * ‖v.hat k‖
  have hL_nn : 0 ≤ L := tsum_nonneg (fun _ => mul_nonneg (sq_nonneg _) (norm_nonneg _))
  have hexp_lip : ∀ (a t₁ t₂ : ℝ), 0 ≤ a → 0 ≤ t₁ → 0 ≤ t₂ →
      |Real.exp (-a * t₁) - Real.exp (-a * t₂)| ≤ a * |t₁ - t₂| := by
    intro a t₁ t₂ ha ht₁ ht₂
    have hone : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ →
        Real.exp (-a * s₁) - Real.exp (-a * s₂) ≤ a * (s₂ - s₁) := by
      intro s₁ s₂ hs₁ hs12
      have hfact : Real.exp (-a * s₁) - Real.exp (-a * s₂)
          = Real.exp (-a * s₁) * (1 - Real.exp (-(a * (s₂ - s₁)))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      rw [hfact]
      have h1 : Real.exp (-a * s₁) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have h2 : 1 - Real.exp (-(a * (s₂ - s₁))) ≤ a * (s₂ - s₁) := by
        linarith [Real.add_one_le_exp (-(a * (s₂ - s₁)))]
      have h3 : 0 ≤ 1 - Real.exp (-(a * (s₂ - s₁))) := by
        have : Real.exp (-(a * (s₂ - s₁))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        linarith
      nlinarith [Real.exp_pos (-a * s₁)]
    rcases le_total t₁ t₂ with h12 | h21
    · have hge : 0 ≤ Real.exp (-a * t₁) - Real.exp (-a * t₂) := by
        have := Real.exp_le_exp.mpr (show -a * t₂ ≤ -a * t₁ by nlinarith)
        linarith
      rw [abs_of_nonneg hge, abs_of_nonpos (sub_nonpos.mpr h12)]
      simpa [neg_sub] using hone t₁ t₂ ht₁ h12
    · have hle : Real.exp (-a * t₁) - Real.exp (-a * t₂) ≤ 0 := by
        have := Real.exp_le_exp.mpr (show -a * t₁ ≤ -a * t₂ by nlinarith)
        linarith
      rw [abs_of_nonpos hle, abs_of_nonneg (sub_nonneg.mpr h21), neg_sub]
      exact hone t₂ t₁ ht₂ h21
  have hheat_summable : ∀ (t : ℝ), 0 ≤ t → ∀ x : Fin 3 → ℝ,
      Summable (fun k : Freq =>
        Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
          ((Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) : ℂ) • v.hat k)) := by
    intro t ht x
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) v.summable_norm
    rw [norm_smul, norm_smul,
      show 2 * Real.pi * Complex.I * (kDotR k x : ℂ) =
        ((2 * Real.pi * kDotR k x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have hle1 : Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (2 * Real.pi * freqNorm k)])
    nlinarith [norm_nonneg (v.hat k)]
  have hpt : ∀ (t₁ t₂ : ℝ), 0 ≤ t₁ → 0 ≤ t₂ → ∀ x : Fin 3 → ℝ,
      ‖evalHeat t₁ v.toWienerField x - evalHeat t₂ v.toWienerField x‖ ≤ L * |t₁ - t₂| := by
    intro t₁ t₂ ht₁ ht₂ x
    unfold evalHeat
    rw [← (hheat_summable t₁ ht₁ x).tsum_sub (hheat_summable t₂ ht₂ x)]
    have hnorm_sum : Summable (fun k : Freq =>
        ‖Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
            ((Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t₁) : ℂ) • v.hat k) -
          Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
            ((Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t₂) : ℂ) • v.hat k)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        (hC_sum.mul_right |t₁ - t₂|)
      rw [← smul_sub, ← sub_smul, norm_smul, norm_smul,
        show 2 * Real.pi * Complex.I * (kDotR k x : ℂ) =
          ((2 * Real.pi * kDotR k x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      have h1 := hexp_lip ((2 * Real.pi * freqNorm k) ^ 2) t₁ t₂ (sq_nonneg _) ht₁ ht₂
      calc |Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t₁) -
              Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t₂)| * ‖v.hat k‖
          ≤ ((2 * Real.pi * freqNorm k) ^ 2 * |t₁ - t₂|) * ‖v.hat k‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = (2 * Real.pi * freqNorm k) ^ 2 * ‖v.hat k‖ * |t₁ - t₂| := by ring
    calc ‖∑' k : Freq, (Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
            ((Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t₁) : ℂ) • v.hat k) -
          Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
            ((Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t₂) : ℂ) • v.hat k))‖
        ≤ ∑' k : Freq, ‖Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
            ((Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t₁) : ℂ) • v.hat k) -
          Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
            ((Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t₂) : ℂ) • v.hat k)‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : Freq, (2 * Real.pi * freqNorm k) ^ 2 * ‖v.hat k‖ * |t₁ - t₂| := by
          apply hnorm_sum.tsum_le_tsum _ (hC_sum.mul_right |t₁ - t₂|)
          intro k
          rw [← smul_sub, ← sub_smul, norm_smul, norm_smul,
            show 2 * Real.pi * Complex.I * (kDotR k x : ℂ) =
              ((2 * Real.pi * kDotR k x : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul, ← Complex.ofReal_sub,
            Complex.norm_real, Real.norm_eq_abs]
          have h1 := hexp_lip ((2 * Real.pi * freqNorm k) ^ 2) t₁ t₂ (sq_nonneg _) ht₁ ht₂
          calc |Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t₁) -
                  Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t₂)| * ‖v.hat k‖
              ≤ ((2 * Real.pi * freqNorm k) ^ 2 * |t₁ - t₂|) * ‖v.hat k‖ :=
                mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            _ = (2 * Real.pi * freqNorm k) ^ 2 * ‖v.hat k‖ * |t₁ - t₂| := by ring
      _ = L * |t₁ - t₂| := tsum_mul_right
  have hbdd : ∀ t : ℝ, 0 ≤ t → BddAbove (Set.range (fun x : Fin 3 → ℝ =>
      ‖evalHeat t v.toWienerField x‖)) := by
    intro t ht
    refine ⟨wienerNorm v.toWienerField, ?_⟩
    rintro _ ⟨x, rfl⟩
    unfold evalHeat wienerNorm
    calc ‖∑' k : Freq, Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
            ((Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) : ℂ) • v.hat k)‖
        ≤ ∑' k : Freq, ‖Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
            ((Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) : ℂ) • v.hat k)‖ :=
          norm_tsum_le_tsum_norm (hheat_summable t ht x).norm
      _ ≤ ∑' k : Freq, ‖v.hat k‖ := by
          apply (hheat_summable t ht x).norm.tsum_le_tsum _ v.summable_norm
          intro k
          rw [norm_smul, norm_smul,
            show 2 * Real.pi * Complex.I * (kDotR k x : ℂ) =
              ((2 * Real.pi * kDotR k x : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _)]
          have hle1 : Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (2 * Real.pi * freqNorm k)])
          nlinarith [norm_nonneg (v.hat k)]
  have hsup_lip : ∀ t₁ ∈ Set.Ici (0 : ℝ), ∀ t₂ ∈ Set.Ici (0 : ℝ),
      |heatSupNorm t₁ v.toWienerField - heatSupNorm t₂ v.toWienerField| ≤ L * |t₁ - t₂| := by
    intro t₁ ht₁ t₂ ht₂
    have hone : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → 0 ≤ s₂ →
        heatSupNorm s₁ v.toWienerField - heatSupNorm s₂ v.toWienerField ≤ L * |s₁ - s₂| := by
      intro s₁ s₂ hs₁ hs₂
      unfold heatSupNorm
      have hne : (Set.range (fun x : Fin 3 → ℝ => ‖evalHeat s₁ v.toWienerField x‖)).Nonempty :=
        ⟨‖evalHeat s₁ v.toWienerField 0‖, ⟨0, rfl⟩⟩
      have hle : sSup (Set.range (fun x => ‖evalHeat s₁ v.toWienerField x‖))
          ≤ sSup (Set.range (fun x => ‖evalHeat s₂ v.toWienerField x‖)) + L * |s₁ - s₂| := by
        apply csSup_le hne
        rintro _ ⟨x, rfl⟩
        have h1 : ‖evalHeat s₁ v.toWienerField x‖
            ≤ ‖evalHeat s₂ v.toWienerField x‖ +
              ‖evalHeat s₁ v.toWienerField x - evalHeat s₂ v.toWienerField x‖ := by
          have := norm_add_le (evalHeat s₂ v.toWienerField x)
            (evalHeat s₁ v.toWienerField x - evalHeat s₂ v.toWienerField x)
          simpa using this
        have h2 : ‖evalHeat s₂ v.toWienerField x‖
            ≤ sSup (Set.range (fun y => ‖evalHeat s₂ v.toWienerField y‖)) :=
          le_csSup (hbdd s₂ hs₂) ⟨x, rfl⟩
        linarith [hpt s₁ s₂ hs₁ hs₂ x]
      linarith
    rw [abs_le]
    constructor
    · have := hone t₂ t₁ ht₂ ht₁
      rw [abs_sub_comm] at this; linarith
    · exact hone t₁ t₂ ht₁ ht₂
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  refine ⟨ε / (L + 1), by positivity, fun t ht hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have h1 := hsup_lip t ht t₀ ht₀
  have h2 : L * |t - t₀| < ε := by
    calc L * |t - t₀| ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hdist.le hL_nn
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε := by field_simp [show L + 1 ≠ 0 by linarith]
  linarith

private lemma heatSupNorm_le_sum_dyadic (P : DyadicPartition) (v : SmoothField)
    {t : ℝ} (ht : 0 ≤ t) :
    heatSupNorm t v.toWienerField ≤ ∑' j : ℤ, heatDyadicSupNorm P j t v.toRawSolenoidalField := by
  have hblock_le : ∀ (j : ℤ) (x : Fin 3 → ℝ),
      ‖∑' k : Freq, Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
        ((Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) : ℂ) •
          dyadicBlockHat P j v.toRawSolenoidalField k)‖
      ≤ ∑' k : Freq, ‖dyadicBlockHat P j v.toRawSolenoidalField k‖ := by
    intro j x
    have hsm : Summable (fun k : Freq =>
        ‖Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
          ((Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) : ℂ) •
            dyadicBlockHat P j v.toRawSolenoidalField k)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        (summable_dyadicBlockHat P j v.toWienerField)
      rw [norm_smul, norm_smul,
        show 2 * Real.pi * Complex.I * (kDotR k x : ℂ) =
          ((2 * Real.pi * kDotR k x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      have hle1 : Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (2 * Real.pi * freqNorm k)])
      nlinarith [norm_nonneg (dyadicBlockHat P j v.toRawSolenoidalField k)]
    calc _ ≤ ∑' k : Freq, ‖Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
              ((Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) : ℂ) •
                dyadicBlockHat P j v.toRawSolenoidalField k)‖ := norm_tsum_le_tsum_norm hsm
      _ ≤ ∑' k : Freq, ‖dyadicBlockHat P j v.toRawSolenoidalField k‖ := by
          apply hsm.tsum_le_tsum _ (summable_dyadicBlockHat P j v.toWienerField)
          intro k
          rw [norm_smul, norm_smul,
            show 2 * Real.pi * Complex.I * (kDotR k x : ℂ) =
              ((2 * Real.pi * kDotR k x : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _)]
          have hle1 : Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (2 * Real.pi * freqNorm k)])
          nlinarith [norm_nonneg (dyadicBlockHat P j v.toRawSolenoidalField k)]
  have hbdd_j : ∀ j : ℤ, BddAbove (Set.range (fun x : Fin 3 → ℝ =>
      ‖∑' k : Freq, Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
        ((Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) : ℂ) •
          dyadicBlockHat P j v.toRawSolenoidalField k)‖)) := fun j =>
    ⟨∑' k, ‖dyadicBlockHat P j v.toRawSolenoidalField k‖, by rintro _ ⟨x, rfl⟩; exact hblock_le j x⟩
  have hsum_j : Summable (fun j : ℤ => heatDyadicSupNorm P j t v.toRawSolenoidalField) := by
    have hnn : ∀ j, 0 ≤ heatDyadicSupNorm P j t v.toRawSolenoidalField := fun j =>
      Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact norm_nonneg _)
    have hle : ∀ j : ℤ, heatDyadicSupNorm P j t v.toRawSolenoidalField ≤
        if j ≤ -2 then 0 else (2 : ℝ) ^ (-j) * (2 * ∑' k : Freq, (1 + freqNorm k) * ‖v.hat k‖) := by
      intro j
      split_ifs with hj
      · unfold heatDyadicSupNorm
        simp [dyadicBlockHat_eq_zero_of_lt_neg_one P v.toRawSolenoidalField hj]
      · unfold heatDyadicSupNorm
        have hne : (Set.range (fun x : Fin 3 → ℝ =>
            ‖∑' k : Freq, Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
              ((Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) : ℂ) •
                dyadicBlockHat P j v.toRawSolenoidalField k)‖)).Nonempty :=
          ⟨_, ⟨0, rfl⟩⟩
        apply csSup_le hne
        rintro _ ⟨x, rfl⟩
        calc _ ≤ ∑' k : Freq, ‖dyadicBlockHat P j v.toRawSolenoidalField k‖ := hblock_le j x
          _ ≤ ∑' k : Freq, (2 : ℝ) ^ (-j) * (2 * ((1 + freqNorm k) * ‖v.hat k‖)) := by
              have hrad1 : Summable (fun k : Freq => (1 + freqNorm k) * ‖v.hat k‖) := by
                simpa using v.rapid_decay 1
              apply (summable_dyadicBlockHat P j v.toWienerField).tsum_le_tsum _
                ((hrad1.mul_left 2).mul_left ((2 : ℝ) ^ (-j)))
              intro k
              unfold dyadicBlockHat
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.nonneg _)]
              by_cases hphi : P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) = 0
              · rw [hphi, zero_mul]
                have hfn : 0 ≤ freqNorm k := Real.sqrt_nonneg _
                exact mul_nonneg (by positivity) (mul_nonneg (by norm_num)
                  (mul_nonneg (by linarith) (norm_nonneg _)))
              · have hann := (P.support_annulus _ hphi).1
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-j)),
                  ← freqNorm_eq_norm_vec3R] at hann
                have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (-j) * (2 * (1 + freqNorm k)) := by
                  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-j) := by positivity
                  nlinarith
                have hle1 : P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) ≤ 1 := P.le_one _
                nlinarith [norm_nonneg (v.hat k)]
          _ = (2 : ℝ) ^ (-j) * (2 * ∑' k : Freq, (1 + freqNorm k) * ‖v.hat k‖) := by
              rw [tsum_mul_left, tsum_mul_left]
    refine Summable.of_nonneg_of_le hnn hle ?_
    refine (summable_two_zpow_neg_ge_neg_one.mul_right
      (2 * ∑' k : Freq, (1 + freqNorm k) * ‖v.hat k‖)).congr (fun j => ?_)
    split_ifs <;> ring
  unfold heatSupNorm
  have hne_heat : (Set.range (fun x : Fin 3 → ℝ => ‖evalHeat t v.toWienerField x‖)).Nonempty :=
    ⟨‖evalHeat t v.toWienerField 0‖, ⟨0, rfl⟩⟩
  apply csSup_le hne_heat
  rintro _ ⟨x, rfl⟩
  dsimp only
  let F : ℤ × Freq → Vec3C := fun p =>
    Complex.exp (2 * Real.pi * Complex.I * (kDotR p.2 x : ℂ)) •
      ((Real.exp (-(2 * Real.pi * freqNorm p.2) ^ 2 * t) : ℂ) •
        dyadicBlockHat P p.1 v.toRawSolenoidalField p.2)
  have hphi_fin : ∀ k : Freq, k ≠ 0 →
      (Function.support (fun j : ℤ => P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k))).Finite := by
    intro k hk
    have hnorm_pos : 0 < ‖freqToVec3R k‖ := by
      rw [← freqNorm_eq_norm_vec3R]; linarith [one_le_freqNorm_of_ne_zero hk]
    let t0 := Real.logb 2 ‖freqToVec3R k‖
    refine (Set.finite_Icc (⌊t0⌋ - 2) (⌊t0⌋ + 2)).subset (fun j hj => ?_)
    simp only [Function.mem_support] at hj
    have hann := P.support_annulus _ hj
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-j))] at hann
    have hrpow : (2 : ℝ) ^ t0 = ‖freqToVec3R k‖ :=
      Real.rpow_logb (by norm_num) (by norm_num) hnorm_pos
    have h1 : (2 : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (t0 - (j : ℝ)) := by
      rw [Real.rpow_sub (by norm_num), hrpow, Real.rpow_intCast]
      have hrew : ‖freqToVec3R k‖ / (2 : ℝ) ^ j = (2 : ℝ) ^ (-j) * ‖freqToVec3R k‖ := by
        rw [zpow_neg, div_eq_inv_mul]
      rw [hrew, Real.rpow_neg_one, ← one_div]
      exact hann.1
    have h2 : (2 : ℝ) ^ (t0 - (j : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) := by
      rw [Real.rpow_sub (by norm_num), hrpow, Real.rpow_intCast]
      have hrew : ‖freqToVec3R k‖ / (2 : ℝ) ^ j = (2 : ℝ) ^ (-j) * ‖freqToVec3R k‖ := by
        rw [zpow_neg, div_eq_inv_mul]
      rw [hrew, Real.rpow_one]; linarith [hann.2]
    have hle1 : (-1 : ℝ) ≤ t0 - (j : ℝ) := (Real.rpow_le_rpow_left_iff (by norm_num)).mp h1
    have hle2 : t0 - (j : ℝ) ≤ 1 := (Real.rpow_le_rpow_left_iff (by norm_num)).mp h2
    have hfl1 : (⌊t0⌋ : ℝ) ≤ t0 := Int.floor_le t0
    have hfl2 : t0 < (⌊t0⌋ : ℝ) + 1 := Int.lt_floor_add_one t0
    simp only [Set.mem_Icc]
    have hj1 : ((⌊t0⌋ - 2 : ℤ) : ℝ) ≤ (j : ℝ) := by push_cast; linarith
    have hj2 : (j : ℝ) ≤ ((⌊t0⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
    exact ⟨by exact_mod_cast hj1, by exact_mod_cast hj2⟩
  have hF_summable : Summable F := by
    refine Summable.of_norm ?_
    have hinner : ∀ k : Freq, Summable (fun j : ℤ => ‖F (j, k)‖) := by
      intro k
      by_cases hk : k = 0
      · simp [F, dyadicBlockHat, hk, v.mean_zero]
      · have hfin := hphi_fin k hk
        refine summable_of_ne_finset_zero (s := hfin.toFinset) (fun j hj => ?_)
        have hphi : P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) = 0 := by
          by_contra hne; exact hj (hfin.mem_toFinset.mpr hne)
        have h0 : F (j, k) = 0 := by dsimp [F, dyadicBlockHat]; rw [hphi]; simp
        rw [h0, _root_.norm_zero]
    have hinner_sum : ∀ k : Freq, ∑' j : ℤ, ‖F (j, k)‖ ≤ ‖v.hat k‖ := by
      intro k
      by_cases hk : k = 0
      · simp [F, dyadicBlockHat, hk, v.mean_zero]
      · have hterm : ∀ j : ℤ, ‖F (j, k)‖ =
            P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) *
              (Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) * ‖v.hat k‖) := by
          intro j
          simp only [F, dyadicBlockHat, norm_smul,
            show 2 * Real.pi * Complex.I * (kDotR k x : ℂ) =
              ((2 * Real.pi * kDotR k x : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _), abs_of_nonneg (P.nonneg _)]
          ring
        simp_rw [hterm]
        rw [tsum_mul_right]
        have hkvec : freqToVec3R k ≠ 0 := by
          intro h0
          have := freqNorm_eq_norm_vec3R k; rw [h0, norm_zero] at this
          linarith [one_le_freqNorm_of_ne_zero hk]
        rw [P.partition_unity _ hkvec, one_mul]
        have hle1 : Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (2 * Real.pi * freqNorm k)])
        nlinarith [norm_nonneg (v.hat k)]
    rw [← Equiv.summable_iff (Equiv.prodComm Freq ℤ)]
    change Summable (fun p : Freq × ℤ => ‖F (p.2, p.1)‖)
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun k => hinner k, ?_⟩
    exact Summable.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => norm_nonneg _))
      hinner_sum v.summable_norm
  have heq : evalHeat t v.toWienerField x = ∑' j : ℤ, ∑' k : Freq, F (j, k) := by
    rw [← Summable.tsum_prod' hF_summable
      (fun j => hF_summable.comp_injective (fun _ _ h => by injection h))]
    rw [← (Equiv.prodComm Freq ℤ).tsum_eq F]
    have hF_comm : Summable (fun p : Freq × ℤ => F ((Equiv.prodComm Freq ℤ) p)) :=
      (Equiv.summable_iff (Equiv.prodComm Freq ℤ)).mpr hF_summable
    rw [Summable.tsum_prod' hF_comm
      (fun k => hF_comm.comp_injective (fun _ _ h => by injection h))]
    unfold evalHeat
    congr 1; ext k
    by_cases hk : k = 0
    · simp [F, dyadicBlockHat, hk, v.mean_zero]
    · simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, F, dyadicBlockHat]
      have hfactor : ∀ j : ℤ,
          Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
            ((Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) : ℂ) •
              ((P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k) : ℂ) • v.hat k))
          = (P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k)) •
              (Complex.exp (2 * Real.pi * Complex.I * (kDotR k x : ℂ)) •
                ((Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) : ℂ) • v.hat k)) := by
        intro j
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, Complex.real_smul]
        ring
      simp_rw [hfactor]
      have hkvec : freqToVec3R k ≠ 0 := by
        intro h0
        have := freqNorm_eq_norm_vec3R k; rw [h0, norm_zero] at this
        linarith [one_le_freqNorm_of_ne_zero hk]
      have hfin := hphi_fin k hk
      have hphi_sum : Summable (fun j : ℤ => P.φ ((2 : ℝ) ^ (-j) • freqToVec3R k)) :=
        summable_of_ne_finset_zero (s := hfin.toFinset) (fun j hj => by
          by_contra hne; exact hj (hfin.mem_toFinset.mpr hne))
      rw [hphi_sum.tsum_smul_const, P.partition_unity _ hkvec, one_smul]
  rw [heq]
  have hnorm_j : Summable (fun j : ℤ => ‖∑' k : Freq, F (j, k)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hsum_j
    exact le_csSup (hbdd_j j) ⟨x, rfl⟩
  calc ‖∑' j : ℤ, ∑' k : Freq, F (j, k)‖
      ≤ ∑' j : ℤ, ‖∑' k : Freq, F (j, k)‖ := norm_tsum_le_tsum_norm hnorm_j
    _ ≤ ∑' j : ℤ, heatDyadicSupNorm P j t v.toRawSolenoidalField :=
        hnorm_j.tsum_le_tsum (fun j => le_csSup (hbdd_j j) ⟨x, rfl⟩) hsum_j

private lemma lintegral_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-a * t)) = ENNReal.ofReal a⁻¹ := by
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))]
  congr 1
  have hC := integral_exp_mul_complex_Ioi (a := ((-a : ℝ) : ℂ)) (by simpa using ha) 0
  have hre := congrArg Complex.re hC
  have hlhs : (∫ x : ℝ in Set.Ioi (0 : ℝ), Complex.exp (((-a : ℝ) : ℂ) * (x : ℂ))).re
      = ∫ x : ℝ in Set.Ioi (0 : ℝ), Real.exp (-a * x) := by
    have hre_int := Complex.reCLM.integral_comp_comm
      (integrableOn_exp_mul_complex_Ioi (a := ((-a : ℝ) : ℂ)) (by simpa using ha) 0)
    change (Complex.reCLM (∫ x : ℝ in Set.Ioi (0 : ℝ), Complex.exp (((-a : ℝ) : ℂ) * (x : ℂ)))) = _
    rw [← hre_int]
    congr 1; ext x
    change (Complex.exp (((-a : ℝ) : ℂ) * (x : ℂ))).re = Real.exp (-a * x)
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [hlhs] at hre
  have hrhs : (-Complex.exp (((-a : ℝ) : ℂ) * (0 : ℝ)) / ((-a : ℝ) : ℂ)).re = a⁻¹ := by
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_neg,
      neg_div_neg_eq, one_div, ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [hrhs] at hre
  exact hre

private lemma bmo_integral_le_of_controlsL2 (P : DyadicPartition) (hKT : KochTataruJaswalInput P)
    (X : SymmetricSeqNorm) {C_X : ℝ} (hCX : 0 < C_X)
    (hCtrl : ∀ z : ℤ →₀ ℝ, l2FinNorm z ≤ C_X * X.norm z) :
    ∃ K_bmo : ℝ, 0 < K_bmo ∧ ∀ v : SmoothField,
      IntegrableOn (fun t : ℝ => (heatSupNorm t v.toWienerField) ^ 2) (Set.Ioi (0 : ℝ)) ∧
      (∫ t in Set.Ioi (0 : ℝ), (heatSupNorm t v.toWienerField) ^ 2) ≤
        K_bmo * (besovXNorm P X v.toRawSolenoidalField) ^ 2 := by
  obtain ⟨C_h, c_h, hCh, hch, hdecay⟩ := hKT.dyadic_heat_decay
  refine ⟨(3 * C_h ^ 2 / c_h) * C_X ^ 2, by positivity, fun v => ?_⟩
  let d : ℤ → ℝ := dyadicAmp P v.toRawSolenoidalField
  have hd_nn : ∀ j, 0 ≤ d j := dyadicAmp_nonneg P v.toRawSolenoidalField
  have hd_sum : Summable d := dyadicAmp_summable_of_smooth P v
  have hpt_le : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal ((heatSupNorm t v.toWienerField) ^ 2) ≤
        ENNReal.ofReal (C_h ^ 2) *
          ∑' i : ℤ, ∑' j : ℤ,
            ENNReal.ofReal (d i * d j * (2 : ℝ) ^ (i + j) *
              Real.exp (-(c_h * ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j))) * t)) := by
    intro t ht
    have hhs_nn : 0 ≤ heatSupNorm t v.toWienerField :=
      Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact norm_nonneg _)
    have hsum1 := heatSupNorm_le_sum_dyadic P v ht.le
    have hterm_le : ∀ j : ℤ,
        heatDyadicSupNorm P j t v.toRawSolenoidalField ≤
          C_h * (d j * (2 : ℝ) ^ j * Real.exp (-c_h * (2 : ℝ) ^ (2 * j) * t)) := by
      intro j
      have hdec := hdecay j v.toRawSolenoidalField t ht.le
      have hMj : sSup (Set.range (fun x : Fin 3 → ℝ =>
          ‖evalDyadicBlock P j v.toRawSolenoidalField x‖)) = (2 : ℝ) ^ j * d j := by
        dsimp [d, dyadicAmp]
        rw [← mul_assoc, zpow_neg, mul_inv_cancel₀ (by positivity), one_mul]
      rw [hMj] at hdec
      linarith
    have hterm_nn_t : ∀ j : ℤ,
        0 ≤ d j * (2 : ℝ) ^ j * Real.exp (-c_h * (2 : ℝ) ^ (2 * j) * t) := fun j =>
      mul_nonneg (mul_nonneg (hd_nn j) (by positivity)) (Real.exp_pos _).le
    have hdec_sum : Summable (fun j : ℤ =>
        d j * (2 : ℝ) ^ j * Real.exp (-c_h * (2 : ℝ) ^ (2 * j) * t)) := by
      have hbound_j : ∀ j : ℤ,
          d j * (2 : ℝ) ^ j * Real.exp (-c_h * (2 : ℝ) ^ (2 * j) * t) ≤
            (Real.sqrt (c_h * t))⁻¹ * d j := by
        intro j
        set x := (2 : ℝ) ^ j
        have hx : 0 < x := by positivity
        have hact : 0 < c_h * t := mul_pos hch ht
        have hx2 : (2 : ℝ) ^ (2 * j) = x ^ 2 := by
          dsimp [x]; rw [mul_comm, zpow_mul, zpow_two, sq]
        have hexp : x * Real.exp (-c_h * (2 : ℝ) ^ (2 * j) * t) ≤ (Real.sqrt (c_h * t))⁻¹ := by
          rw [hx2]
          set u := Real.sqrt (c_h * t) * x
          have hu2 : c_h * x ^ 2 * t = u ^ 2 := by
            dsimp [u]; rw [mul_pow, Real.sq_sqrt hact.le]; ring
          have h1 : u ≤ Real.exp (u ^ 2) := by
            have := Real.add_one_le_exp (u ^ 2); nlinarith [sq_nonneg (u - 1)]
          have h2 : u * Real.exp (-(u ^ 2)) ≤ 1 := by
            rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; exact h1
          have hrew : -c_h * x ^ 2 * t = -(u ^ 2) := by linarith
          rw [hrew]
          have hst : 0 < Real.sqrt (c_h * t) := Real.sqrt_pos.mpr hact
          have h3 : x * Real.exp (-(u ^ 2)) = (u * Real.exp (-(u ^ 2))) * (Real.sqrt (c_h * t))⁻¹ := by
            dsimp [u]; field_simp
          rw [h3]; nlinarith [inv_pos.mpr hst]
        calc d j * (2 : ℝ) ^ j * Real.exp (-c_h * (2 : ℝ) ^ (2 * j) * t)
            = d j * ((2 : ℝ) ^ j * Real.exp (-c_h * (2 : ℝ) ^ (2 * j) * t)) := by ring
          _ ≤ d j * (Real.sqrt (c_h * t))⁻¹ := mul_le_mul_of_nonneg_left hexp (hd_nn j)
          _ = (Real.sqrt (c_h * t))⁻¹ * d j := by ring
      exact Summable.of_nonneg_of_le hterm_nn_t hbound_j (hd_sum.mul_left _)
    have hhs_le : heatSupNorm t v.toWienerField ≤
        C_h * ∑' j : ℤ, d j * (2 : ℝ) ^ j * Real.exp (-c_h * (2 : ℝ) ^ (2 * j) * t) := by
      have hnn_j : ∀ j, 0 ≤ heatDyadicSupNorm P j t v.toRawSolenoidalField := fun j =>
        Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact norm_nonneg _)
      have hsm_j : Summable (fun j => heatDyadicSupNorm P j t v.toRawSolenoidalField) :=
        Summable.of_nonneg_of_le hnn_j hterm_le (hdec_sum.mul_left C_h)
      calc heatSupNorm t v.toWienerField
          ≤ ∑' j : ℤ, heatDyadicSupNorm P j t v.toRawSolenoidalField := hsum1
        _ ≤ ∑' j : ℤ, C_h * (d j * (2 : ℝ) ^ j * Real.exp (-c_h * (2 : ℝ) ^ (2 * j) * t)) :=
            hsm_j.tsum_le_tsum hterm_le (hdec_sum.mul_left C_h)
        _ = C_h * ∑' j : ℤ, d j * (2 : ℝ) ^ j * Real.exp (-c_h * (2 : ℝ) ^ (2 * j) * t) :=
            tsum_mul_left
    set S_t := ∑' j : ℤ, d j * (2 : ℝ) ^ j * Real.exp (-c_h * (2 : ℝ) ^ (2 * j) * t)
    have hSt_nn : 0 ≤ S_t := tsum_nonneg hterm_nn_t
    have hsq_le : (heatSupNorm t v.toWienerField) ^ 2 ≤ C_h ^ 2 * (S_t * S_t) := by
      calc (heatSupNorm t v.toWienerField) ^ 2
          ≤ (C_h * S_t) ^ 2 := pow_le_pow_left₀ hhs_nn hhs_le 2
        _ = C_h ^ 2 * (S_t * S_t) := by ring
    calc ENNReal.ofReal ((heatSupNorm t v.toWienerField) ^ 2)
        ≤ ENNReal.ofReal (C_h ^ 2 * (S_t * S_t)) := ENNReal.ofReal_le_ofReal hsq_le
      _ = ENNReal.ofReal (C_h ^ 2) * (ENNReal.ofReal S_t * ENNReal.ofReal S_t) := by
          rw [ENNReal.ofReal_mul (sq_nonneg C_h), ENNReal.ofReal_mul hSt_nn]
      _ = ENNReal.ofReal (C_h ^ 2) *
            ∑' i : ℤ, ∑' j : ℤ,
              ENNReal.ofReal (d i * d j * (2 : ℝ) ^ (i + j) *
                Real.exp (-(c_h * ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j))) * t)) := by
          congr 1
          rw [ENNReal.ofReal_tsum_of_nonneg hterm_nn_t hdec_sum]
          rw [← ENNReal.tsum_mul_right]
          congr 1; ext i
          rw [← ENNReal.tsum_mul_left]
          congr 1; ext j
          rw [← ENNReal.ofReal_mul (hterm_nn_t i)]
          congr 1
          have hpow : (2 : ℝ) ^ i * (2 : ℝ) ^ j = (2 : ℝ) ^ (i + j) :=
            (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) i j).symm
          have hexp : Real.exp (-c_h * (2 : ℝ) ^ (2 * i) * t) *
                Real.exp (-c_h * (2 : ℝ) ^ (2 * j) * t)
              = Real.exp (-(c_h * ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j))) * t) := by
            rw [← Real.exp_add]; congr 1; ring
          calc d i * (2 : ℝ) ^ i * Real.exp (-c_h * (2 : ℝ) ^ (2 * i) * t) *
                (d j * (2 : ℝ) ^ j * Real.exp (-c_h * (2 : ℝ) ^ (2 * j) * t))
              = d i * d j * ((2 : ℝ) ^ i * (2 : ℝ) ^ j) *
                (Real.exp (-c_h * (2 : ℝ) ^ (2 * i) * t) *
                  Real.exp (-c_h * (2 : ℝ) ^ (2 * j) * t)) := by ring
            _ = d i * d j * (2 : ℝ) ^ (i + j) *
                Real.exp (-(c_h * ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j))) * t) := by
                rw [hpow, hexp]
  have hlint_bound :
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((heatSupNorm t v.toWienerField) ^ 2)
      ≤ ENNReal.ofReal ((3 * C_h ^ 2 / c_h) * C_X ^ 2 *
          (besovXNorm P X v.toRawSolenoidalField) ^ 2) := by
    have hstep1 :
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((heatSupNorm t v.toWienerField) ^ 2)
        ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (C_h ^ 2) *
            ∑' i : ℤ, ∑' j : ℤ,
              ENNReal.ofReal (d i * d j * (2 : ℝ) ^ (i + j) *
                Real.exp (-(c_h * ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j))) * t)) := by
      apply setLIntegral_mono' measurableSet_Ioi
      intro t ht; exact hpt_le t ht
    rw [lintegral_const_mul _ (by fun_prop)] at hstep1
    rw [lintegral_tsum (fun i => by fun_prop)] at hstep1
    have hinner_int : ∀ i : ℤ,
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ∑' j : ℤ, ENNReal.ofReal (d i * d j * (2 : ℝ) ^ (i + j) *
            Real.exp (-(c_h * ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j))) * t))
        = ∑' j : ℤ, ENNReal.ofReal (c_h⁻¹ * (d i * d j *
            ((2 : ℝ) ^ (i + j) / ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j))))) := by
      intro i
      rw [lintegral_tsum (fun j => by fun_prop)]
      congr 1; ext j
      have hdd_nn : 0 ≤ d i * d j * (2 : ℝ) ^ (i + j) :=
        mul_nonneg (mul_nonneg (hd_nn i) (hd_nn j)) (by positivity)
      have hmul_eq : (fun t : ℝ => ENNReal.ofReal (d i * d j * (2 : ℝ) ^ (i + j) *
            Real.exp (-(c_h * ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j))) * t)))
          = (fun t : ℝ => ENNReal.ofReal (d i * d j * (2 : ℝ) ^ (i + j)) *
            ENNReal.ofReal (Real.exp (-(c_h * ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j))) * t))) := by
        ext t; exact ENNReal.ofReal_mul hdd_nn
      rw [hmul_eq, lintegral_const_mul _ (by fun_prop)]
      rw [lintegral_exp_neg_mul_Ioi (by positivity : 0 < c_h * ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j)))]
      rw [← ENNReal.ofReal_mul hdd_nn]
      congr 1
      rw [mul_inv, div_eq_mul_inv]; ring
    simp_rw [hinner_int] at hstep1
    have hschur := schur_dyadic_sum d hd_nn hd_sum
    have hl2 := l2_tsum_le_besovXNorm P X hCX hCtrl v
    have hterm_nn : ∀ i j : ℤ, 0 ≤ d i * d j *
        ((2 : ℝ) ^ (i + j) / ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j))) :=
      fun i j => mul_nonneg (mul_nonneg (hd_nn i) (hd_nn j)) (by positivity)
    have hinner_sm : ∀ i : ℤ, Summable (fun j : ℤ => d i * d j *
        ((2 : ℝ) ^ (i + j) / ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j)))) := by
      intro i
      refine Summable.of_nonneg_of_le (fun j => hterm_nn i j) (fun j => ?_) (hd_sum.mul_left (d i))
      calc d i * d j * ((2 : ℝ) ^ (i + j) / ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j)))
          ≤ d i * d j * 1 := mul_le_mul_of_nonneg_left (dyadic_ratio_le_one i j)
              (mul_nonneg (hd_nn i) (hd_nn j))
        _ = d i * d j := mul_one _
    have houter_sm : Summable (fun i : ℤ => ∑' j : ℤ, d i * d j *
        ((2 : ℝ) ^ (i + j) / ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j)))) := by
      refine Summable.of_nonneg_of_le (fun i => tsum_nonneg (fun j => hterm_nn i j))
        (fun i => ?_) (hd_sum.mul_right (∑' j, d j))
      calc ∑' j : ℤ, d i * d j * ((2 : ℝ) ^ (i + j) / ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j)))
          ≤ ∑' j : ℤ, d i * d j := by
            apply (hinner_sm i).tsum_le_tsum _ (hd_sum.mul_left (d i))
            intro j
            calc d i * d j * ((2 : ℝ) ^ (i + j) / ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j)))
                ≤ d i * d j * 1 := mul_le_mul_of_nonneg_left (dyadic_ratio_le_one i j)
                    (mul_nonneg (hd_nn i) (hd_nn j))
              _ = d i * d j := mul_one _
        _ = d i * ∑' j : ℤ, d j := tsum_mul_left
    have hrhs_eq :
        ENNReal.ofReal (C_h ^ 2) *
          ∑' i : ℤ, ∑' j : ℤ, ENNReal.ofReal (c_h⁻¹ * (d i * d j *
            ((2 : ℝ) ^ (i + j) / ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j)))))
        = ENNReal.ofReal ((C_h ^ 2 / c_h) * ∑' i : ℤ, ∑' j : ℤ, d i * d j *
            ((2 : ℝ) ^ (i + j) / ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j)))) := by
      have h1 : ∀ i : ℤ,
          ∑' j : ℤ, ENNReal.ofReal (c_h⁻¹ * (d i * d j *
            ((2 : ℝ) ^ (i + j) / ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j)))))
          = ENNReal.ofReal (c_h⁻¹ * ∑' j : ℤ, d i * d j *
            ((2 : ℝ) ^ (i + j) / ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j)))) := by
        intro i
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (inv_nonneg.mpr hch.le) (hterm_nn i j))
          ((hinner_sm i).mul_left _), tsum_mul_left]
      simp_rw [h1]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun i => mul_nonneg (inv_nonneg.mpr hch.le) (tsum_nonneg (fun j => hterm_nn i j)))
        (houter_sm.mul_left _), tsum_mul_left]
      rw [← ENNReal.ofReal_mul (sq_nonneg C_h)]
      congr 1; ring
    rw [hrhs_eq] at hstep1
    refine hstep1.trans (ENNReal.ofReal_le_ofReal ?_)
    have hC2c : 0 ≤ C_h ^ 2 / c_h := by positivity
    calc (C_h ^ 2 / c_h) * ∑' i : ℤ, ∑' j : ℤ, d i * d j *
            ((2 : ℝ) ^ (i + j) / ((2 : ℝ) ^ (2 * i) + (2 : ℝ) ^ (2 * j)))
        ≤ (C_h ^ 2 / c_h) * (3 * ∑' i : ℤ, (d i) ^ 2) :=
          mul_le_mul_of_nonneg_left hschur hC2c
      _ ≤ (C_h ^ 2 / c_h) * (3 * (C_X * besovXNorm P X v.toRawSolenoidalField) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl2 (by norm_num)) hC2c
      _ = (3 * C_h ^ 2 / c_h) * C_X ^ 2 * (besovXNorm P X v.toRawSolenoidalField) ^ 2 := by ring
  have hmeas : AEStronglyMeasurable (fun t : ℝ => (heatSupNorm t v.toWienerField) ^ 2)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hcont : ContinuousOn (fun t : ℝ => (heatSupNorm t v.toWienerField) ^ 2) (Set.Ioi (0 : ℝ)) :=
      ((heatSupNorm_continuousOn v).mono Set.Ioi_subset_Ici_self).pow 2
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hfin : HasFiniteIntegral (fun t : ℝ => (heatSupNorm t v.toWienerField) ^ 2)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    unfold HasFiniteIntegral
    have heq : (fun t : ℝ => ‖(heatSupNorm t v.toWienerField) ^ 2‖ₑ)
        = (fun t : ℝ => ENNReal.ofReal ((heatSupNorm t v.toWienerField) ^ 2)) := by
      ext t; rw [Real.enorm_eq_ofReal (sq_nonneg _)]
    rw [heq]
    exact lt_of_le_of_lt hlint_bound ENNReal.ofReal_lt_top
  have hint : IntegrableOn (fun t : ℝ => (heatSupNorm t v.toWienerField) ^ 2) (Set.Ioi (0 : ℝ)) :=
    ⟨hmeas, hfin⟩
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (fun _ => sq_nonneg _))]
  exact hlint_bound

/-! ### 8. Spatial-Average-to-Supremum `BMO⁻¹` Bound and Main Theorem 1.1(c) Proof -/

private lemma bmoBallAvg_le_eight_mul_integral (v : SmoothField)
    (hint : IntegrableOn (fun t : ℝ => (heatSupNorm t v.toWienerField) ^ 2) (Set.Ioi (0 : ℝ)))
    (x : Fin 3 → ℝ) {R : ℝ} (hR : 0 < R) :
    bmoBallAvg v.toWienerField x R ≤
      8 * ∫ t in Set.Ioi (0 : ℝ), (heatSupNorm t v.toWienerField) ^ 2 := by
  unfold bmoBallAvg
  have hvol : (volume (Metric.ball x R)).toReal = 8 * R ^ 3 := by
    rw [Real.volume_pi_ball x hR, Fintype.card_fin,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 * R) ^ 3)]
    ring
  have hball_fin : volume (Metric.ball x R) ≠ ⊤ := by
    rw [Real.volume_pi_ball x hR]; exact ENNReal.ofReal_ne_top
  have hbdd_t : ∀ t : ℝ, 0 ≤ t → BddAbove (Set.range (fun y : Fin 3 → ℝ =>
      ‖evalHeat t v.toWienerField y‖)) := by
    intro t ht
    refine ⟨wienerNorm v.toWienerField, ?_⟩
    rintro _ ⟨y, rfl⟩
    unfold evalHeat wienerNorm
    have hsm : Summable (fun k : Freq =>
        ‖Complex.exp (2 * Real.pi * Complex.I * (kDotR k y : ℂ)) •
          ((Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) : ℂ) • v.hat k)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) v.summable_norm
      rw [norm_smul, norm_smul,
        show 2 * Real.pi * Complex.I * (kDotR k y : ℂ) =
          ((2 * Real.pi * kDotR k y : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      have hle1 : Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (2 * Real.pi * freqNorm k)])
      nlinarith [norm_nonneg (v.hat k)]
    calc _ ≤ ∑' k : Freq, ‖Complex.exp (2 * Real.pi * Complex.I * (kDotR k y : ℂ)) •
              ((Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) : ℂ) • v.hat k)‖ :=
            norm_tsum_le_tsum_norm hsm
      _ ≤ ∑' k : Freq, ‖v.hat k‖ := by
          apply hsm.tsum_le_tsum _ v.summable_norm
          intro k
          rw [norm_smul, norm_smul,
            show 2 * Real.pi * Complex.I * (kDotR k y : ℂ) =
              ((2 * Real.pi * kDotR k y : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _)]
          have hle1 : Real.exp (-(2 * Real.pi * freqNorm k) ^ 2 * t) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (2 * Real.pi * freqNorm k)])
          nlinarith [norm_nonneg (v.hat k)]
  -- For each t > 0, bound the spatial integral `∫ y in ball x R, ‖evalHeat t v y‖² ≤ (8 R³) (heatSupNorm t v)²`
  have hspatial : ∀ t : ℝ, 0 < t →
      (∫ y in Metric.ball x R, ‖evalHeat t v.toWienerField y‖ ^ 2)
      ≤ (8 * R ^ 3) * (heatSupNorm t v.toWienerField) ^ 2 := by
    intro t ht
    by_cases hint_y : IntegrableOn (fun y : Fin 3 → ℝ => ‖evalHeat t v.toWienerField y‖ ^ 2)
        (Metric.ball x R)
    · calc (∫ y in Metric.ball x R, ‖evalHeat t v.toWienerField y‖ ^ 2)
          ≤ ∫ _ in Metric.ball x R, (heatSupNorm t v.toWienerField) ^ 2 := by
            apply setIntegral_mono_on hint_y (integrableOn_const hball_fin) measurableSet_ball
            intro y _
            have hle : ‖evalHeat t v.toWienerField y‖ ≤ heatSupNorm t v.toWienerField :=
              le_csSup (hbdd_t t ht.le) ⟨y, rfl⟩
            exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = (volume (Metric.ball x R)).toReal * (heatSupNorm t v.toWienerField) ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def]
        _ = (8 * R ^ 3) * (heatSupNorm t v.toWienerField) ^ 2 := by rw [hvol]
    · rw [integral_undef hint_y]
      exact mul_nonneg (by positivity) (sq_nonneg _)
  -- Now integrate over t ∈ (0, R²]
  have hint_Ioc : IntegrableOn (fun t : ℝ => (8 * R ^ 3) * (heatSupNorm t v.toWienerField) ^ 2)
      (Set.Ioc (0 : ℝ) (R ^ 2)) :=
    (hint.mono_set Set.Ioc_subset_Ioi_self).const_mul (8 * R ^ 3)
  have htime : (∫ t in Set.Ioc (0 : ℝ) (R ^ 2),
        ∫ y in Metric.ball x R, ‖evalHeat t v.toWienerField y‖ ^ 2)
      ≤ (8 * R ^ 3) * ∫ t in Set.Ioi (0 : ℝ), (heatSupNorm t v.toWienerField) ^ 2 := by
    by_cases hint_t : IntegrableOn (fun t : ℝ =>
        ∫ y in Metric.ball x R, ‖evalHeat t v.toWienerField y‖ ^ 2) (Set.Ioc (0 : ℝ) (R ^ 2))
    · calc (∫ t in Set.Ioc (0 : ℝ) (R ^ 2),
              ∫ y in Metric.ball x R, ‖evalHeat t v.toWienerField y‖ ^ 2)
          ≤ ∫ t in Set.Ioc (0 : ℝ) (R ^ 2), (8 * R ^ 3) * (heatSupNorm t v.toWienerField) ^ 2 :=
            setIntegral_mono_on hint_t hint_Ioc measurableSet_Ioc (fun t ht => hspatial t ht.1)
        _ = (8 * R ^ 3) * ∫ t in Set.Ioc (0 : ℝ) (R ^ 2), (heatSupNorm t v.toWienerField) ^ 2 :=
            integral_const_mul _ _
        _ ≤ (8 * R ^ 3) * ∫ t in Set.Ioi (0 : ℝ), (heatSupNorm t v.toWienerField) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_set hint (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
                (Filter.Eventually.of_forall (fun _ ht => ht.1))) (by positivity)
    · rw [integral_undef hint_t]
      exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi (fun _ _ => sq_nonneg _))
  calc R ^ (-3 : ℤ) * (∫ t in Set.Ioc (0 : ℝ) (R ^ 2),
          ∫ y in Metric.ball x R, ‖evalHeat t v.toWienerField y‖ ^ 2)
      ≤ R ^ (-3 : ℤ) * ((8 * R ^ 3) * ∫ t in Set.Ioi (0 : ℝ), (heatSupNorm t v.toWienerField) ^ 2) :=
        mul_le_mul_of_nonneg_left htime (by positivity)
    _ = 8 * ∫ t in Set.Ioi (0 : ℝ), (heatSupNorm t v.toWienerField) ^ 2 := by
        have hcancel : R ^ (-3 : ℤ) * (8 * R ^ 3) = 8 := by
          rw [zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]
          field_simp [hR.ne']
        rw [← mul_assoc, hcancel]

/-- Complete proof of `thm_1_1c_regular_threshold`. -/
theorem thm_1_1c_regular_threshold_proof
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
  have hpart : ∀ X : SymmetricSeqNorm, ControlsL2 X →
      (∃ δ : ℝ, 0 < δ ∧
        ∀ u0 : SmoothField, besovXNorm P X u0.toRawSolenoidalField < δ → lifespan u0 = ⊤) ∧
      (∀ (b : SmoothField) (τ : ℝ), 0 ≤ τ → ENNReal.ofReal τ < lifespan b →
        ∃ δ : ℝ, 0 < δ ∧ ∀ a : SmoothField,
          besovXDist P X a.toRawSolenoidalField b.toRawSolenoidalField < δ →
            ENNReal.ofReal τ < lifespan a) := by
    intro X ⟨C_X, hCX, hCtrl⟩
    obtain ⟨K_bmo, hKbmo, hbmo⟩ := bmo_integral_le_of_controlsL2 P hKT X hCX hCtrl
    constructor
    · obtain ⟨δ_bmo, hδbmo, hglob⟩ := hKT.small_bmo_global
      refine ⟨δ_bmo / Real.sqrt (8 * K_bmo), by positivity, fun u0 hu0 => ?_⟩
      obtain ⟨hint, hbound⟩ := hbmo u0
      have hnn : 0 ≤ besovXNorm P X u0.toRawSolenoidalField := by
        have hd_sum := dyadicAmp_summable_of_smooth P u0
        exact seqNormX_nonneg X _ (hd_sum.congr (fun j => (abs_of_nonneg (dyadicAmp_nonneg P _ j)).symm))
      have hsq_lt : (8 * K_bmo) * (besovXNorm P X u0.toRawSolenoidalField) ^ 2 < δ_bmo ^ 2 := by
        have hlt : (besovXNorm P X u0.toRawSolenoidalField) ^ 2 < (δ_bmo / Real.sqrt (8 * K_bmo)) ^ 2 :=
          pow_lt_pow_left₀ hu0 hnn (by norm_num)
        have hrew : (8 * K_bmo) * (δ_bmo / Real.sqrt (8 * K_bmo)) ^ 2 = δ_bmo ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [hKbmo.ne']
        nlinarith
      apply hglob u0
      intro x R hR
      calc bmoBallAvg u0.toWienerField x R
          ≤ 8 * ∫ t in Set.Ioi (0 : ℝ), (heatSupNorm t u0.toWienerField) ^ 2 :=
            bmoBallAvg_le_eight_mul_integral u0 hint x hR
        _ ≤ 8 * (K_bmo * (besovXNorm P X u0.toRawSolenoidalField) ^ 2) :=
            mul_le_mul_of_nonneg_left hbound (by norm_num)
        _ = (8 * K_bmo) * (besovXNorm P X u0.toRawSolenoidalField) ^ 2 := by ring
        _ < δ_bmo ^ 2 := hsq_lt
    · intro b τ hτ hlt
      obtain ⟨δ_stab, hδstab, hstab⟩ := hKT.small_bmo_stability b τ hτ hlt
      refine ⟨δ_stab / Real.sqrt (8 * K_bmo), by positivity, fun a ha => ?_⟩
      let w := smoothField_sub a b
      have hdyad_eq : dyadicAmp P w.toRawSolenoidalField =
          dyadicAmpDiff P a.toRawSolenoidalField b.toRawSolenoidalField := by
        funext j; unfold dyadicAmp dyadicAmpDiff evalDyadicBlock dyadicBlockHat w smoothField_sub; rfl
      have hball_eq : ∀ (x : Fin 3 → ℝ) (R : ℝ),
          bmoBallAvgDiff a.toWienerField b.toWienerField x R =
            bmoBallAvg w.toWienerField x R := fun x R => by
        unfold bmoBallAvgDiff bmoBallAvg evalHeatDiff evalHeat w smoothField_sub; rfl
      obtain ⟨hint_w, hbound_w⟩ := hbmo w
      have hw_norm : besovXNorm P X w.toRawSolenoidalField =
          besovXDist P X a.toRawSolenoidalField b.toRawSolenoidalField := by
        unfold besovXNorm besovXDist; rw [hdyad_eq]
      rw [← hw_norm] at ha
      have hnn : 0 ≤ besovXNorm P X w.toRawSolenoidalField := by
        have hd_sum := dyadicAmp_summable_of_smooth P w
        exact seqNormX_nonneg X _ (hd_sum.congr (fun j => (abs_of_nonneg (dyadicAmp_nonneg P _ j)).symm))
      have hsq_lt : (8 * K_bmo) * (besovXNorm P X w.toRawSolenoidalField) ^ 2 < δ_stab ^ 2 := by
        have hlt2 : (besovXNorm P X w.toRawSolenoidalField) ^ 2 < (δ_stab / Real.sqrt (8 * K_bmo)) ^ 2 :=
          pow_lt_pow_left₀ ha hnn (by norm_num)
        have hrew : (8 * K_bmo) * (δ_stab / Real.sqrt (8 * K_bmo)) ^ 2 = δ_stab ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [hKbmo.ne']
        nlinarith
      apply hstab a
      intro x R hR
      rw [hball_eq x R]
      calc bmoBallAvg w.toWienerField x R
          ≤ 8 * ∫ t in Set.Ioi (0 : ℝ), (heatSupNorm t w.toWienerField) ^ 2 :=
            bmoBallAvg_le_eight_mul_integral w hint_w x hR
        _ ≤ 8 * (K_bmo * (besovXNorm P X w.toRawSolenoidalField) ^ 2) :=
            mul_le_mul_of_nonneg_left hbound_w (by norm_num)
        _ = (8 * K_bmo) * (besovXNorm P X w.toRawSolenoidalField) ^ 2 := by ring
        _ < δ_stab ^ 2 := hsq_lt
  refine ⟨hpart, fun q hq1 hq2 => ?_⟩
  obtain ⟨X, hX_eq, hX_iff⟩ := ellQNorm_exists q hq1
  obtain ⟨δ, hδpos, hglob⟩ := (hpart X (hX_iff.mpr hq2)).1
  refine ⟨δ, hδpos, fun u0 hu0 => hglob u0 ?_⟩
  rwa [← besovQNorm_eq_besovXNorm P hX_eq u0.toRawSolenoidalField]

end CriticalBesovNS
