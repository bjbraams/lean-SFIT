/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.FractionalIntegral.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Abel transform of a radial profile

`𝒜 f (x) = 2 ∫_x^∞ r (r² - x²)^{-1/2} f(r) dr` for `x > 0`.

* `ae_integrableOn_abelTransformIntegrand`: absolute convergence for almost every `x > 0` when
  `f` is integrable on each `(a, ∞)`, `a > 0` (GAPS entry 13.10(i)), admitted.
* `abelTransform_eq_weylIntegralSq`: `𝒜 f = √π I^{1/2}_{-,2} f` (13.10(i)), admitted.
* `ae_hasDerivAt_abelTransform_inversion`, `ae_eq_abelTransform_inversion_deriv`: the two
  inversion formulas (13.10(ii)–(iii)), admitted.
* `abelTransform_gaussian`, `abelTransform_indicator`, `abelTransform_inv_sq_add_sq`: the
  examples (13.10(iv)), admitted.

Synopsis 13.10; GAPS entry 13.10. Deans in Poularikas, §8.10.2, (8.118c), (8.119c), (8.120c),
pp. 8-23–8-24, §8.11.1, (8.126), (8.129)–(8.131) and (8.133), pp. 8-27–8-28, and Example 8.33,
p. 8-24; Rubin, Theorem 4.20, (4.3.14), p. 136.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped Real Topology

namespace SFIT.FractionalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Almost-everywhere convergence of the Abel transform: if `f` is integrable on `(a, ∞)` for
every `a > 0`, then `r ↦ r (r² - x²)^{-1/2} f(r)` is integrable on `(x, ∞)` for almost every
`x > 0`. Synopsis 13.10; GAPS entry 13.10(i); Deans in Poularikas, §8.10.2, p. 8-23. -/
theorem ae_integrableOn_abelTransformIntegrand {f : ℝ → E}
    (hf : ∀ a, 0 < a → IntegrableOn f (Ioi a)) :
    ∀ᵐ x ∂volume.restrict (Ioi 0),
      IntegrableOn (fun r ↦ (r * (r ^ 2 - x ^ 2) ^ (-(1 / 2 : ℝ))) • f r) (Ioi x) := by
  sorry

/-- The Abel transform is a quadratic Weyl integral of order `1/2`: for `x > 0`,
`𝒜 f (x) = √π I^{1/2}_{-,2} f (x)`, both sides as Bochner integrals. Synopsis 13.10; GAPS entry
13.10(i); Deans in Poularikas, (8.118c), p. 8-23. -/
theorem abelTransform_eq_weylIntegralSq (f : ℝ → E) {x : ℝ} (hx : 0 < x) :
    abelTransform f x = ((Real.sqrt π : ℝ) : ℂ) • weylIntegralSq (1 / 2) f x := by
  sorry

/-- Inversion of the Abel transform: if `r ↦ r f(r)` is integrable on `(0, ∞)`, then for almost
every `r > 0` the function `r ↦ ∫_r^∞ x (x² - r²)^{-1/2} 𝒜 f (x) dx` has derivative
`-π r f(r)` at `r`, that is `f(r) = -(π r)⁻¹ d/dr ∫_r^∞ 𝒜 f (x) x (x² - r²)^{-1/2} dx`.
Synopsis 13.10; GAPS entry 13.10(ii); Rubin, Theorem 4.20, (4.3.14), p. 136. -/
theorem ae_hasDerivAt_abelTransform_inversion {f : ℝ → E}
    (hf : IntegrableOn (fun r ↦ r • f r) (Ioi 0)) :
    ∀ᵐ r ∂volume.restrict (Ioi 0),
      HasDerivAt (fun r ↦ ∫ x in Ioi r, (x / Real.sqrt (x ^ 2 - r ^ 2)) • abelTransform f x)
        ((-(π * r)) • f r) r := by
  sorry

/-- Inversion of the Abel transform through its derivative: let `f` be complex valued with
`r ↦ r f(r)` integrable on `(0, ∞)`, let `𝒜 f` be absolutely continuous on every compact
subinterval of `(0, ∞)` with `𝒜 f (x) → 0` as `x → ∞`, and let
`x ↦ (𝒜 f)'(x) (x² - r²)^{-1/2}` be integrable on `(r, ∞)` for every `r > 0`. Then
`f(r) = -π⁻¹ ∫_r^∞ (𝒜 f)'(x) (x² - r²)^{-1/2} dx` for almost every `r > 0`. Synopsis 13.10; GAPS
entry 13.10(iii); Deans in Poularikas, (8.119c), p. 8-23. -/
theorem ae_eq_abelTransform_inversion_deriv {f : ℝ → ℂ}
    (hf : IntegrableOn (fun r ↦ r • f r) (Ioi 0))
    (hac : ∀ c d, 0 < c → 0 < d → AbsolutelyContinuousOnInterval (abelTransform f) c d)
    (hlim : Tendsto (abelTransform f) atTop (𝓝 0))
    (hd : ∀ r, 0 < r →
      IntegrableOn (fun x ↦ deriv (abelTransform f) x / Real.sqrt (x ^ 2 - r ^ 2)) (Ioi r)) :
    ∀ᵐ r ∂volume.restrict (Ioi 0),
      f r = -(π⁻¹ : ℂ) * ∫ x in Ioi r, deriv (abelTransform f) x / Real.sqrt (x ^ 2 - r ^ 2) := by
  sorry

/-- The Gaussian is a fixed point of the Abel transform: `𝒜 [e^{-π r²}] (x) = e^{-π x²}` for
`x > 0`. Synopsis 13.10; GAPS entry 13.10(iv); Deans in Poularikas, (8.130), p. 8-27 (rescaled). -/
theorem abelTransform_gaussian {x : ℝ} (hx : 0 < x) :
    abelTransform (fun r ↦ Real.exp (-(π * r ^ 2))) x = Real.exp (-(π * x ^ 2)) := by
  sorry

/-- The Abel transform of the indicator of `[0, a)`: for `x > 0` it is `2 √(a² - x²)` when
`x < a` and `0` when `x ≥ a` (both cases are `2 √(max (a² - x²) 0)`, as `Real.sqrt` vanishes on
negatives). Synopsis 13.10; GAPS entry 13.10(iv); Deans in Poularikas, Example 8.33, p. 8-24. -/
theorem abelTransform_indicator {a x : ℝ} (hx : 0 < x) :
    abelTransform ((Ico 0 a).indicator (fun _ ↦ (1 : ℝ))) x = 2 * Real.sqrt (a ^ 2 - x ^ 2) := by
  sorry

/-- The Abel transform of `(a² + r²)⁻¹`: for `a > 0` and `x > 0` it is `π (a² + x²)^{-1/2}`.
Synopsis 13.10; GAPS entry 13.10(iv); Deans in Poularikas, (8.131), p. 8-27. -/
theorem abelTransform_inv_sq_add_sq {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    abelTransform (fun r ↦ (a ^ 2 + r ^ 2)⁻¹) x = π / Real.sqrt (a ^ 2 + x ^ 2) := by
  sorry

end SFIT.FractionalIntegral
