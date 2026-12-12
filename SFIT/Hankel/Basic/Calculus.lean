/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The fundamental theorem of calculus on `(a, ∞)` with a one-sided limit at `a`

The integration-by-parts arguments of the operational rules (synopsis 10.5–10.6, 10.15 and
11.11) integrate a derivative over `(a, ∞)` when the primitive is only known to have limits
at `a⁺` and at `+∞`. Mathlib's `MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto` asks for
continuity at `a`; the version here asks for a limit at `a⁺`, by the `Function.update` device
of Mathlib's `MeasureTheory.integral_Ioi_deriv_mul_eq_sub`.

## Main results

* `SFIT.Hankel.integral_Ioi_of_hasDerivAt_of_tendsto_nhdsGT`:
  `∫_{(a,∞)} F' = lim_{+∞} F - lim_{a⁺} F`.

GAPS 10.5, 10.15 and 11.11.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace SFIT.Hankel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Fundamental theorem of calculus on `(a, ∞)`** with one-sided limits: if `F` has derivative
`F'` on `(a, ∞)`, `F'` is integrable there, and `F → m_a` at `a⁺` and `F → m_b` at `+∞`, then
`∫_{(a,∞)} F' = m_b - m_a`. GAPS 10.5, Synopsis 10.5. -/
theorem integral_Ioi_of_hasDerivAt_of_tendsto_nhdsGT {F F' : ℝ → E} {a : ℝ} {ma mb : E}
    (hderiv : ∀ x ∈ Ioi a, HasDerivAt F (F' x) x) (hint : IntegrableOn F' (Ioi a))
    (ha : Tendsto F (𝓝[>] a) (𝓝 ma)) (hb : Tendsto F atTop (𝓝 mb)) :
    ∫ x in Ioi a, F' x = mb - ma := by
  classical
  rw [← Ici_sdiff_left] at ha
  let G := Function.update F a ma
  have hG : ∀ x ∈ Ioi a, HasDerivAt G (F' x) x := by
    intro x (hx : a < x)
    apply (hderiv x hx).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hx.ne.symm] with y hy
    exact Function.update_of_ne hy ma F
  have htendsto : Tendsto G atTop (𝓝 mb) := by
    apply hb.congr'
    filter_upwards [eventually_ne_atTop a] with x hx
    exact (Function.update_of_ne hx ma F).symm
  simpa [G] using integral_Ioi_of_hasDerivAt_of_tendsto
    (continuousWithinAt_update_same.mpr ha) hG hint htendsto

end SFIT.Hankel
