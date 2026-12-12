/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Fourier.LpSpace

/-!
# Reflection on `Lᵖ`

For a finite-dimensional real inner product space `V` with Lebesgue measure, this file defines
the reflection `f ↦ f(-·)` on `Lᵖ(V; E)`, the composition with the measure-preserving map
`x ↦ -x` (Mathlib's `Lp.compMeasurePreserving` and `Measure.measurePreserving_neg`). It is used to
state that the inverse unitary Fourier transform is the reflected transform.

GAPS 2.1, Synopsis 2.1–2.2; Grafakos, *Classical Fourier Analysis*, §2.2.4, pp. 113–114.

## Main definitions and results

* `SFIT.Fourier.reflectLp`: the reflection `f ↦ f(-·)` on `Lᵖ`.
* `SFIT.Fourier.coeFn_reflectLp`: its representative is `x ↦ f(-x)` almost everywhere.
* `SFIT.Fourier.reflectLp_reflectLp`: it is an involution.
* `SFIT.Fourier.isometry_reflectLp`: it is an isometry.
-/

public noncomputable section

open MeasureTheory

namespace SFIT.Fourier

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] {p : ENNReal}

/-- **Reflection on `Lᵖ`**: `reflectLp f = f(-·)`, composition with the measure-preserving map
`x ↦ -x`. Total (no junk value). GAPS 2.1, Synopsis 2.1; Grafakos, §2.2.4, pp. 113–114. -/
@[expose]
def reflectLp (f : Lp E p (volume : Measure V)) : Lp E p (volume : Measure V) :=
  Lp.compMeasurePreserving (fun x : V => -x) (Measure.measurePreserving_neg volume) f

/-- The defining formula of `reflectLp`. GAPS 2.1, Synopsis 2.1. -/
theorem reflectLp_def (f : Lp E p (volume : Measure V)) :
    reflectLp f = Lp.compMeasurePreserving (fun x : V => -x)
      (Measure.measurePreserving_neg volume) f :=
  rfl

/-- The representative of a reflected `Lᵖ` class is the pointwise reflection.
GAPS 2.1, Synopsis 2.1. -/
theorem coeFn_reflectLp (f : Lp E p (volume : Measure V)) :
    (reflectLp f : V → E) =ᵐ[volume] fun x => (f : V → E) (-x) :=
  Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg volume)

/-- Reflection is an involution of `Lᵖ`. GAPS 2.1, Synopsis 2.1. -/
theorem reflectLp_reflectLp (f : Lp E p (volume : Measure V)) :
    reflectLp (reflectLp f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_reflectLp (reflectLp f),
    (Measure.measurePreserving_neg (volume : Measure V)).quasiMeasurePreserving.ae_eq_comp
      (coeFn_reflectLp f)] with x hx hx'
  rw [hx]
  simpa only [Function.comp_apply, neg_neg] using hx'

/-- Reflection is an isometry of `Lᵖ` for `1 ≤ p`. GAPS 2.1, Synopsis 2.1. -/
theorem isometry_reflectLp [Fact (1 ≤ p)] :
    Isometry (reflectLp : Lp E p (volume : Measure V) → Lp E p (volume : Measure V)) :=
  Lp.isometry_compMeasurePreserving (Measure.measurePreserving_neg volume)

end SFIT.Fourier
