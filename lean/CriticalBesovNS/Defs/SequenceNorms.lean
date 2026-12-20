-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.Int.Interval

@[expose] public section

namespace CriticalBesovNS

open scoped BigOperators

/-! ## Section 1.1: Symmetric Sequence Norms and the Square-Sum Criterion -/

/-- A symmetric sequence norm on finitely supported real sequences indexed by `ℤ`,
invariant under permutations and insertion of zeros (via arbitrary injections `ℤ → ℤ`),
monotone under coordinatewise domination in absolute value (hence sign-invariant),
and normalized on a single unit coordinate vector. -/
structure SymmetricSeqNorm where
  /-- Norm of a finitely supported sequence. -/
  norm : (ℤ →₀ ℝ) → ℝ
  /-- Nonnegativity. -/
  norm_nonneg : ∀ z, 0 ≤ norm z
  /-- Definiteness. -/
  norm_eq_zero_iff : ∀ z, norm z = 0 ↔ z = 0
  /-- Absolute homogeneity. -/
  norm_smul : ∀ (c : ℝ) (z : ℤ →₀ ℝ), norm (c • z) = |c| * norm z
  /-- Triangle inequality. -/
  norm_add_le : ∀ z w, norm (z + w) ≤ norm z + norm w
  /-- Invariance under permutations and insertion of zeros. -/
  norm_mapDomain_injective : ∀ (ι : ℤ → ℤ), Function.Injective ι →
    ∀ z : ℤ →₀ ℝ, norm (Finsupp.mapDomain ι z) = norm z
  /-- Monotonicity under coordinatewise domination in absolute value (implies sign invariance). -/
  norm_mono_abs : ∀ z w : ℤ →₀ ℝ, (∀ j, |z j| ≤ |w j|) → norm z ≤ norm w
  /-- Unit normalization on a single basis vector. -/
  norm_single_one : norm (Finsupp.single (0 : ℤ) (1 : ℝ)) = 1

/-- Finite truncation of a sequence `d : ℤ → ℝ` to the integer window `[-N, N]`. -/
noncomputable def truncZ (N : ℕ) (d : ℤ → ℝ) : ℤ →₀ ℝ :=
  ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Finsupp.single j (d j)

/-- Extension of a symmetric sequence norm `X` to general (e.g., `ℓ¹`) sequences `d : ℤ → ℝ`
as the supremum (= monotone limit) of the norms of finite truncations. -/
noncomputable def seqNormX (X : SymmetricSeqNorm) (d : ℤ → ℝ) : ℝ :=
  ⨆ N : ℕ, X.norm (truncZ N d)

/-- The `ℓ²` norm of a finitely supported sequence `z : ℤ →₀ ℝ`. -/
noncomputable def l2FinNorm (z : ℤ →₀ ℝ) : ℝ :=
  Real.sqrt (∑ j ∈ z.support, (z j) ^ 2)

/-- Equation (2) of the paper: the regular-side square-sum control inequality
`‖z‖₂ ≤ C_X ‖z‖_X` for all finite sequences `z`. -/
def ControlsL2 (X : SymmetricSeqNorm) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ z : ℤ →₀ ℝ, l2FinNorm z ≤ C * X.norm z

/-- The `ℓ^q` norm value on finitely supported sequences `z : ℤ →₀ ℝ` for `q : ENNReal`
(with `q = ⊤` giving the supremum norm `ℓ^∞` and finite `q` giving `(∑ |z_j|^q)^(1/q)`). -/
noncomputable def ellQVal (q : ENNReal) (z : ℤ →₀ ℝ) : ℝ :=
  if q = ⊤ then
    ((z.support.sup (fun j => ‖z j‖₊) : NNReal) : ℝ)
  else
    (∑ j ∈ z.support, |z j| ^ q.toReal) ^ (1 / q.toReal)

/-- Extension of `ellQVal q` to sequences `d : ℤ → ℝ` via finite truncations. -/
noncomputable def ellQSeqNorm (q : ENNReal) (d : ℤ → ℝ) : ℝ :=
  ⨆ N : ℕ, ellQVal q (truncZ N d)

end CriticalBesovNS
