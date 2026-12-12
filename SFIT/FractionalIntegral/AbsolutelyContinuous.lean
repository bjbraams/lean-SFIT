/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Complex-valued absolutely continuous functions

Mathlib states the fundamental theorem of calculus for absolutely continuous functions for real
values (`AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`). This file transfers it, and the
companion statements, to complex values through real and imaginary parts. They are used for the
Abel integral equation.

## Main results

* `ae_hasDerivAt_of_absolutelyContinuousOnInterval`: almost-everywhere differentiability.
* `intervalIntegrable_deriv_of_absolutelyContinuousOnInterval`: the derivative is interval
  integrable.
* `integral_deriv_eq_sub_of_absolutelyContinuousOnInterval`: `∫ x in a..b, g' x = g b - g a`.
* `absolutelyContinuousOnInterval_intervalIntegral`: primitives are absolutely continuous.

GAPS 13.6, Synopsis 13.6.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace SFIT.FractionalIntegral

/-- The real and imaginary parts of a complex-valued function absolutely continuous on `[a, b]`
are absolutely continuous there. GAPS 13.6, Synopsis 13.6. -/
private theorem absolutelyContinuousOnInterval_re_im {g : ℝ → ℂ} {a b : ℝ}
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun y ↦ (g y).re) a b ∧
      AbsolutelyContinuousOnInterval (fun y ↦ (g y).im) a b :=
  ⟨Complex.reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hg,
    Complex.imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hg⟩

/-- A complex-valued function absolutely continuous on `[a, b]` is differentiable almost
everywhere there, with derivative assembled from those of its real and imaginary parts.
GAPS and Synopsis 13.6. -/
theorem ae_hasDerivAt_of_absolutelyContinuousOnInterval {g : ℝ → ℂ} {a b : ℝ}
    (hg : AbsolutelyContinuousOnInterval g a b) :
    ∀ᵐ x, x ∈ uIcc a b → HasDerivAt g
      (Complex.ofReal (deriv (fun y ↦ (g y).re) x) +
        Complex.I * Complex.ofReal (deriv (fun y ↦ (g y).im) x)) x := by
  obtain ⟨hre, him⟩ := absolutelyContinuousOnInterval_re_im hg
  filter_upwards [hre.ae_differentiableAt, him.ae_differentiableAt] with x h1 h2 hx
  have h := ((h1 hx).hasDerivAt.ofReal_comp).add ((h2 hx).hasDerivAt.ofReal_comp.const_mul
    Complex.I)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  rw [Pi.add_apply, mul_comm]
  exact (Complex.re_add_im (g y)).symm

/-- The derivative of a complex-valued function absolutely continuous on `[a, b]` is interval
integrable on `a..b`. GAPS and Synopsis 13.6. -/
theorem intervalIntegrable_deriv_of_absolutelyContinuousOnInterval {g : ℝ → ℂ} {a b : ℝ}
    (hg : AbsolutelyContinuousOnInterval g a b) :
    IntervalIntegrable (deriv g) volume a b := by
  obtain ⟨hre, him⟩ := absolutelyContinuousOnInterval_re_im hg
  have h1 := hre.intervalIntegrable_deriv
  have h2 := him.intervalIntegrable_deriv
  have hi : IntervalIntegrable (fun x ↦ Complex.ofReal (deriv (fun y ↦ (g y).re) x) +
      Complex.I * Complex.ofReal (deriv (fun y ↦ (g y).im) x)) volume a b :=
    (IntervalIntegrable.add ⟨h1.1.ofReal, h1.2.ofReal⟩
      (IntervalIntegrable.const_mul ⟨h2.1.ofReal, h2.2.ofReal⟩ _))
  refine hi.congr_ae ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [ae_hasDerivAt_of_absolutelyContinuousOnInterval hg] with x hx hxI
  exact (hx (uIoc_subset_uIcc hxI)).deriv.symm

/-- The fundamental theorem of calculus for complex-valued absolutely continuous functions:
`∫ x in a..b, deriv g x = g b - g a`. GAPS and Synopsis 13.6. -/
theorem integral_deriv_eq_sub_of_absolutelyContinuousOnInterval {g : ℝ → ℂ} {a b : ℝ}
    (hg : AbsolutelyContinuousOnInterval g a b) :
    ∫ x in a..b, deriv g x = g b - g a := by
  obtain ⟨hre, him⟩ := absolutelyContinuousOnInterval_re_im hg
  have h1 := hre.intervalIntegrable_deriv
  have h2 := him.intervalIntegrable_deriv
  have hc : ∫ x in a..b, deriv g x = ∫ x in a..b, (Complex.ofReal (deriv (fun y ↦ (g y).re) x) +
      Complex.I * Complex.ofReal (deriv (fun y ↦ (g y).im) x)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_hasDerivAt_of_absolutelyContinuousOnInterval hg] with x hx hxI
    exact (hx (uIoc_subset_uIcc hxI)).deriv
  rw [hc, intervalIntegral.integral_add ⟨h1.1.ofReal, h1.2.ofReal⟩
      (IntervalIntegrable.const_mul ⟨h2.1.ofReal, h2.2.ofReal⟩ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, hre.integral_deriv_eq_sub, him.integral_deriv_eq_sub]
  apply Complex.ext <;> simp

/-- The primitive of a complex-valued interval-integrable function is absolutely continuous:
the complex analogue of Mathlib's
`IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral`. GAPS and Synopsis 13.6. -/
theorem absolutelyContinuousOnInterval_intervalIntegral {f : ℝ → ℂ} {a b c : ℝ}
    (h : IntervalIntegrable f volume a b) (hc : c ∈ uIcc a b) :
    AbsolutelyContinuousOnInterval (fun x ↦ ∫ v in c..x, f v) a b := by
  have h1 : IntervalIntegrable (fun x ↦ (f x).re) volume a b :=
    ⟨h.1.re, h.2.re⟩
  have h2 : IntervalIntegrable (fun x ↦ (f x).im) volume a b :=
    ⟨h.1.im, h.2.im⟩
  have hre := Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval
    (h1.absolutelyContinuousOnInterval_intervalIntegral hc)
  have him := (Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval
    (h2.absolutelyContinuousOnInterval_intervalIntegral hc)).const_smul Complex.I
  refine (hre.add him).congr fun x hx ↦ ?_
  have hx' : IntervalIntegrable f volume c x :=
    h.mono_set (uIcc_subset_uIcc hc hx)
  simp only [Function.comp_apply, Complex.ofRealCLM_apply, Pi.add_apply, smul_eq_mul]
  have e1 : (∫ v in c..x, (f v).re) = (∫ v in c..x, f v).re := by
    simpa using Complex.reCLM.intervalIntegral_comp_comm hx'
  have e2 : (∫ v in c..x, (f v).im) = (∫ v in c..x, f v).im := by
    simpa using Complex.imCLM.intervalIntegral_comp_comm hx'
  rw [e1, e2, mul_comm]
  exact Complex.re_add_im _

end SFIT.FractionalIntegral
