/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The Abel transform

The Abel transform of a radial profile `f : ℝ → F`, with values in a real normed space, is
`abelTransform f x = 2 ∫_x^∞ r (r² - x²)^{-1/2} f(r) dr` (`𝒜 f`), a set integral over `Ioi x`
with the real power. It is meant for `x > 0` and is the junk `0` off integrability.

## Main definitions

* `SFIT.FractionalIntegral.abelTransform`: `𝒜 f`.

GAPS 13.10, Synopsis 13.10; Deans in Poularikas, §8.10.2, (8.118c), p. 8-23.
-/

public noncomputable section

open MeasureTheory Set

namespace SFIT.FractionalIntegral

/-- The Abel transform of a radial profile,
`𝒜 f (x) = 2 ∫_x^∞ r (r² - x²)^{-1/2} f(r) dr`, a set integral over `(x, ∞)` with the real
power. It is meant for `x > 0`; it is the junk `0` where the integrand is not integrable.
Synopsis 13.10; Deans in Poularikas, (8.118c), p. 8-23. GAPS 13.10. -/
@[expose]
def abelTransform {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) (x : ℝ) :
    F :=
  (2 : ℝ) • ∫ r in Ioi x, (r * (r ^ 2 - x ^ 2) ^ (-(1 / 2 : ℝ))) • f r

/-- The defining formula of `abelTransform`. GAPS and Synopsis 13.10. -/
theorem abelTransform_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F)
    (x : ℝ) :
    abelTransform f x = (2 : ℝ) • ∫ r in Ioi x, (r * (r ^ 2 - x ^ 2) ^ (-(1 / 2 : ℝ))) • f r :=
  rfl

end SFIT.FractionalIntegral
