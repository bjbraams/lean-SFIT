/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.IndexTransforms.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The Olevskii transform

GAPS entry 12.9; synopsis 12.9. Source: Yakubovich–Luchko, Corollary 7.4, (7.139)–(7.141),
p. 136.

The value of the kernel at `a = 1/2` is proved in `SFIT.IndexTransforms.Basic.Conical`
(`olevskiiKernel_half`). The `L²` operator of GAPS (`olevskiiL2`) is not defined in this round;
the Plancherel theorem is stated as the existence of a linear isometric equivalence that agrees
almost everywhere with the integral transform whenever the integral converges absolutely for
every `τ`. The explicit inverse formula is not stated.

## Main results (admitted)

* `SFIT.IndexTransforms.exists_olevskii_linearIsometryEquiv`.
-/

public section

open Complex MeasureTheory Set Filter
open scoped Real

namespace SFIT.IndexTransforms

/-- **Plancherel theorem for the Olevskii transform** (GAPS 12.9; synopsis 12.9;
Yakubovich–Luchko, Corollary 7.4, p. 136): for `a > 0` there is a linear isometry of
`L²((0,∞), y^{1-2a} dy)` onto `L²((0,∞), (π² Γ(2a)²)^{-1} τ sinh(2πτ) |Γ(a+iτ)|⁴ dτ)` which
equals `g(τ) = ∫₀^∞ ₂F₁(a+iτ, a-iτ; 2a; -y) f(y) dy` almost everywhere whenever this integral
converges absolutely for every `τ`. -/
theorem exists_olevskii_linearIsometryEquiv {a : ℝ} (ha : 0 < a) :
    ∃ T : Lp ℂ 2 (powerMeasure (1 - 2 * a)) ≃ₗᵢ[ℂ] Lp ℂ 2 (olevskiiWeight a),
      ∀ f : Lp ℂ 2 (powerMeasure (1 - 2 * a)),
        (∀ τ, IntegrableOn (fun y => olevskiiKernel a τ y • f y) (Ioi 0)) →
          (T f : ℝ → ℂ) =ᵐ[olevskiiWeight a] olevskii a f := by
  sorry

end SFIT.IndexTransforms
