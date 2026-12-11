/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.IndexTransforms.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The index kernel `K_{iτ}`: contour shift, decay and conditionally convergent forms

GAPS entry 11.1; synopsis 11.1. Sources: Yakubovich, (1.98)–(1.101), pp. 31–33, and
Lemma 2.1, p. 40; DLMF 10.32.6–7, 10.32.9.

The realness, evenness, cosine representation, modified Bessel equation and the bound
`|K_{iτ}(x)| ≤ K_0(x)` are proved in `SFIT.IndexTransforms.Basic.Kernel`
(`ofReal_besselKIndex`, `besselKIndex_neg`, `besselKIndex_eq_integral`, `besselKIndex_ode`,
`abs_besselKIndex_le`). This file states the shifted-contour representation, the resulting
exponential decay in `τ`, and the two conditionally convergent Fourier forms.

## Main results

* `SFIT.IndexTransforms.besselKIndex_eq_integral_shift` (admitted).
* `SFIT.IndexTransforms.abs_besselKIndex_le_exp` (admitted).
* `SFIT.IndexTransforms.tendsto_integral_cos_sinh_mul_cos`,
  `tendsto_integral_sin_sinh_mul_sin` (admitted).
-/

public section

open Complex MeasureTheory Set Filter
open scoped Real Topology

namespace SFIT.IndexTransforms

/-- **Shifted contour representation** (GAPS 11.1; synopsis 11.1; Yakubovich (1.100), p. 32):
for `x > 0`, real `τ` and `0 ≤ δ < π/2`,
`K_{iτ}(x) = ½ ∫_ℝ exp(-x cosh(u + iδ) + iτ(u + iδ)) du`, absolutely convergent. -/
theorem besselKIndex_eq_integral_shift {x : ℝ} (hx : 0 < x) (τ : ℝ) {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : δ < π / 2) :
    (besselKIndex τ x : ℂ) = 1 / 2 * ∫ u : ℝ,
      exp (-(x * cosh (u + δ * I)) + τ * I * (u + δ * I)) := by
  sorry

/-- **Exponential decay in the index** (GAPS 11.1; synopsis 11.1; Yakubovich (1.101), p. 33):
for `x > 0`, real `τ` and `0 ≤ δ < π/2`, `|K_{iτ}(x)| ≤ e^{-δ|τ|} K_0(x cos δ)`. The case `δ = 0`
is `SFIT.IndexTransforms.abs_besselKIndex_le`. -/
theorem abs_besselKIndex_le_exp {x : ℝ} (hx : 0 < x) (τ : ℝ) {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : δ < π / 2) :
    |besselKIndex τ x| ≤ Real.exp (-(δ * |τ|)) * besselKIndex 0 (x * Real.cos δ) := by
  sorry

/-- **Conditionally convergent cosine form** (GAPS 11.1; synopsis 11.1; DLMF 10.32.6 at
`ν = iτ`; Yakubovich (1.99), p. 32): for `x > 0` and real `τ`,
`cosh(πτ/2) K_{iτ}(x) = lim_{U→∞} ∫₀^U cos(x sinh u) cos(τu) du`. -/
theorem tendsto_integral_cos_sinh_mul_cos {x : ℝ} (hx : 0 < x) (τ : ℝ) :
    Tendsto (fun U => ∫ u in (0 : ℝ)..U, Real.cos (x * Real.sinh u) * Real.cos (τ * u))
      atTop (𝓝 (Real.cosh (π * τ / 2) * besselKIndex τ x)) := by
  sorry

/-- **Conditionally convergent sine form** (GAPS 11.1; synopsis 11.1; DLMF 10.32.7 at
`ν = iτ`; Yakubovich (1.99), p. 32): for `x > 0` and real `τ`,
`sinh(πτ/2) K_{iτ}(x) = lim_{U→∞} ∫₀^U sin(x sinh u) sin(τu) du`. -/
theorem tendsto_integral_sin_sinh_mul_sin {x : ℝ} (hx : 0 < x) (τ : ℝ) :
    Tendsto (fun U => ∫ u in (0 : ℝ)..U, Real.sin (x * Real.sinh u) * Real.sin (τ * u))
      atTop (𝓝 (Real.sinh (π * τ / 2) * besselKIndex τ x)) := by
  sorry

end SFIT.IndexTransforms
