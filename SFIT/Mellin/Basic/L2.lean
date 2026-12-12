/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# The weighted measure of the Mellin space `X²_c`

The Hilbert space `X²_c` of BBMS consists of the functions on `(0, ∞)` with
`∫₀^∞ |f(x)|² x^{2c-1} dx < ∞`. We realise it as `Lp ℂ 2 (mellinL2Measure c)` for the measure
`mellinL2Measure c = x^{2c-1} dx` on `(0, ∞)` (Lebesgue measure restricted to `(0, ∞)` with
density `x^{2c-1}`), so that no junk value arises beyond the usual a.e. classes.

GAPS.md, Definitions needed for section 6; entry 6.10 (synopsis 6.10): BBMS, Proposition 7.1,
p. 201, and Definition 7.2, p. 203.

## Main results

* `SFIT.Mellin.mellinL2Measure`: the measure `x^{2c-1} dx` on `(0, ∞)`.
* `SFIT.Mellin.lintegral_mellinL2Measure`: lower integrals against it.
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace SFIT.Mellin

/-- The measure `x^{2c-1} dx` on `(0, ∞)`, so that `X²_c = Lp ℂ 2 (mellinL2Measure c)` (BBMS,
Definition 7.2, p. 203). GAPS 6.10, Synopsis 6.10. -/
@[expose]
noncomputable def mellinL2Measure (c : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun x => ENNReal.ofReal (x ^ (2 * c - 1))

/-- The weighted square integral uses the density `x^{2c-1}` on the positive half-line.
GAPS 6.10, Synopsis 6.10. -/
theorem mellinL2Measure_def (c : ℝ) :
    mellinL2Measure c =
      (volume.restrict (Ioi 0)).withDensity fun x => ENNReal.ofReal (x ^ (2 * c - 1)) :=
  rfl

/-- The weight `x ↦ x^{2c-1}` of `mellinL2Measure c` is measurable. GAPS 6.10, Synopsis 6.10. -/
theorem measurable_mellinL2Weight (c : ℝ) :
    Measurable fun x : ℝ => ENNReal.ofReal (x ^ (2 * c - 1)) :=
  (measurable_id.pow_const _).ennreal_ofReal

/-- Lower integrals against `mellinL2Measure c`: `∫⁻ g d(mellinL2Measure c) = ∫⁻_{(0,∞)} x^{2c-1}
g(x) dx` for a.e.-measurable `g`. GAPS 6.10, Synopsis 6.10. -/
theorem lintegral_mellinL2Measure (c : ℝ) {g : ℝ → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict (Ioi 0))) :
    ∫⁻ x, g x ∂mellinL2Measure c = ∫⁻ x in Ioi 0, ENNReal.ofReal (x ^ (2 * c - 1)) * g x := by
  rw [mellinL2Measure_def, lintegral_withDensity_eq_lintegral_mul₀
    (measurable_mellinL2Weight c).aemeasurable hg]
  rfl

/-- `mellinL2Measure c` is carried by `(0, ∞)`. GAPS 6.10, Synopsis 6.10. -/
theorem mellinL2Measure_Iic_zero (c : ℝ) : mellinL2Measure c (Iic 0) = 0 := by
  rw [mellinL2Measure_def, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  simp [Iic_inter_Ioi]

end SFIT.Mellin
