/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The heat kernel

The heat kernel (Lévy density) `ψ_a(t) = a/(2√π) t^{-3/2} e^{-a²/(4t)}`, whose Laplace transform
is `e^{-a√s}` and which satisfies `ψ_a * ψ_b = ψ_{a+b}`. GAPS 5.13, Synopsis 5.15; Doetsch,
*Introduction to the Theory and Application of the Laplace Transformation*, table, p. 320,
no. 49, and pp. 56–57.

## Main definitions

* `SFIT.Laplace.heatKernel a t`.

## Main results

* `SFIT.Laplace.heatKernel_def`, `SFIT.Laplace.heatKernel_nonneg`,
  `SFIT.Laplace.heatKernel_zero_left`, `SFIT.Laplace.continuousOn_heatKernel`.
-/

public noncomputable section

open Set
open scoped Real

namespace SFIT.Laplace

/-- The heat kernel `ψ_a(t) = a/(2√π) t^{-3/2} e^{-a²/(4t)}`, real-valued. Only its values for
`t > 0` matter for the Laplace transform; for `t ≤ 0` it takes the values of the real power
`Real.rpow` (in particular `ψ_a(0) = 0`). GAPS 5.13, Synopsis 5.15; Doetsch, table, p. 320,
no. 49. -/
@[expose] def heatKernel (a t : ℝ) : ℝ :=
  a / (2 * Real.sqrt π) * t ^ (-(3 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t)))

/-- The defining formula of `heatKernel`. GAPS 5.13, Synopsis 5.15. -/
theorem heatKernel_def (a t : ℝ) :
    heatKernel a t =
      a / (2 * Real.sqrt π) * t ^ (-(3 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t))) :=
  rfl

/-- The heat kernel is nonnegative for `a ≥ 0` and `t ≥ 0`. GAPS 5.13, Synopsis 5.15. -/
theorem heatKernel_nonneg {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) : 0 ≤ heatKernel a t :=
  mul_nonneg (mul_nonneg (div_nonneg ha (by positivity)) (Real.rpow_nonneg ht _))
    (Real.exp_nonneg _)

/-- The heat kernel with parameter `0` vanishes. GAPS 5.13, Synopsis 5.15. -/
@[simp] theorem heatKernel_zero_left (t : ℝ) : heatKernel 0 t = 0 := by
  simp [heatKernel]

/-- The heat kernel is continuous on `(0, ∞)`. GAPS 5.13, Synopsis 5.15. -/
theorem continuousOn_heatKernel (a : ℝ) : ContinuousOn (heatKernel a) (Ioi 0) := by
  have ht : ContinuousOn (fun t : ℝ ↦ t) (Ioi 0) := continuousOn_id
  have hr : ContinuousOn (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ))) (Ioi 0) :=
    ht.rpow_const fun t ht ↦ Or.inl ht.ne'
  have hdiv : ContinuousOn (fun t : ℝ ↦ a ^ 2 / (4 * t)) (Ioi 0) :=
    continuousOn_const.div (continuousOn_const.mul ht)
      fun t ht ↦ mul_ne_zero (by norm_num) ht.ne'
  exact (continuousOn_const.mul hr).mul (Real.continuous_exp.comp_continuousOn hdiv.neg)

end SFIT.Laplace
