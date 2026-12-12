/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.FractionalIntegral.Basic.Semigroup
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Linearity and injectivity of Riemann–Liouville integrals

* `riemannLiouvilleIntegral_smul`, `riemannLiouvilleIntegral_sub_ae`: linearity of `I^α_{a+}`
  (the subtraction rule almost everywhere on `(a, b)` for integrable data).
* `ae_eq_zero_of_riemannLiouvilleIntegral_one`: if `∫_a^x u = 0` for almost every `x ∈ (a, b)`,
  then `u = 0` almost everywhere on `(a, b)`.
* `ae_eq_zero_of_riemannLiouvilleIntegral`: for `0 < re β < 1`, `I^β_{a+}` is injective on
  `L¹(a, b)`.
* `intervalIntegrable_deriv_of_absolutelyContinuousOnInterval` and
  `integral_deriv_eq_sub_of_absolutelyContinuousOnInterval`: the fundamental theorem of calculus
  for complex-valued absolutely continuous functions, from Mathlib's real-valued
  `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub` through real and imaginary parts.

The injectivity argument follows lean-CKMA's
`CKMA/Analysis/IntegralEquation/FractionalIntegral.lean`
(real orders in `(0, 1)`, real data, lower limit `0`), here ported to complex orders, a general
lower limit and vector-valued data.

Synopsis 13.6 and 13.7; GAPS entry 13.6. Rubin, Theorem 2.5, p. 38.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace SFIT.FractionalIntegral

/-! ### Complex-valued absolutely continuous functions -/

/-- A complex-valued function absolutely continuous on `[a, b]` is differentiable almost
everywhere there, with derivative assembled from those of its real and imaginary parts.
GAPS and Synopsis 13.6. -/
theorem ae_hasDerivAt_of_absolutelyContinuousOnInterval {g : ℝ → ℂ} {a b : ℝ}
    (hg : AbsolutelyContinuousOnInterval g a b) :
    ∀ᵐ x, x ∈ uIcc a b → HasDerivAt g
      (Complex.ofReal (deriv (fun y ↦ (g y).re) x) +
        Complex.I * Complex.ofReal (deriv (fun y ↦ (g y).im) x)) x := by
  have hre : AbsolutelyContinuousOnInterval (fun y ↦ (g y).re) a b :=
    Complex.reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hg
  have him : AbsolutelyContinuousOnInterval (fun y ↦ (g y).im) a b :=
    Complex.imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hg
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
  have hre : AbsolutelyContinuousOnInterval (fun y ↦ (g y).re) a b :=
    Complex.reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hg
  have him : AbsolutelyContinuousOnInterval (fun y ↦ (g y).im) a b :=
    Complex.imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hg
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
  have hre : AbsolutelyContinuousOnInterval (fun y ↦ (g y).re) a b :=
    Complex.reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hg
  have him : AbsolutelyContinuousOnInterval (fun y ↦ (g y).im) a b :=
    Complex.imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hg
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### Linearity -/

/-- `I^α_{a+} (c • f) = c • I^α_{a+} f` everywhere. GAPS and Synopsis 13.6. -/
theorem riemannLiouvilleIntegral_smul (α c : ℂ) (a : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegral α a (c • f) x = c • riemannLiouvilleIntegral α a f x := by
  simp only [riemannLiouvilleIntegral_def, Pi.smul_apply, smul_comm _ c,
    intervalIntegral.integral_smul]

/-- `I^α_{a+} (f - g) = I^α_{a+} f - I^α_{a+} g` almost everywhere on `(a, b)`, for `0 < re α`
and `f`, `g` integrable on `(a, b)`. GAPS and Synopsis 13.6. -/
theorem riemannLiouvilleIntegral_sub_ae {α : ℂ} (hα : 0 < α.re) {a b : ℝ} {f g : ℝ → E}
    (hf : IntegrableOn f (Ioo a b)) (hg : IntegrableOn g (Ioo a b)) :
    riemannLiouvilleIntegral α a (f - g) =ᵐ[volume.restrict (Ioo a b)]
      riemannLiouvilleIntegral α a f - riemannLiouvilleIntegral α a g := by
  filter_upwards [ae_integrableOn_riemannLiouvilleIntegrand hα hf,
    ae_integrableOn_riemannLiouvilleIntegrand hα hg,
    ae_restrict_mem measurableSet_Ioo] with x h1 h2 hx
  simp only [riemannLiouvilleIntegral_def, Pi.sub_apply, smul_sub]
  rw [intervalIntegral.integral_sub
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).mpr h1)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).mpr h2), smul_sub]

/-- `I^α_{a+} (f + g) = I^α_{a+} f + I^α_{a+} g` almost everywhere on `(a, b)`, for `0 < re α`
and `f`, `g` integrable on `(a, b)`. GAPS and Synopsis 13.6. -/
theorem riemannLiouvilleIntegral_add_ae {α : ℂ} (hα : 0 < α.re) {a b : ℝ} {f g : ℝ → E}
    (hf : IntegrableOn f (Ioo a b)) (hg : IntegrableOn g (Ioo a b)) :
    riemannLiouvilleIntegral α a (f + g) =ᵐ[volume.restrict (Ioo a b)]
      riemannLiouvilleIntegral α a f + riemannLiouvilleIntegral α a g := by
  filter_upwards [ae_integrableOn_riemannLiouvilleIntegrand hα hf,
    ae_integrableOn_riemannLiouvilleIntegrand hα hg,
    ae_restrict_mem measurableSet_Ioo] with x h1 h2 hx
  simp only [riemannLiouvilleIntegral_def, Pi.add_apply, smul_add]
  rw [intervalIntegral.integral_add
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).mpr h1)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).mpr h2), smul_add]

/-- The power `(x - a) ^ (β - 1)` is integrable on `(a, b)` for `0 < re β`.
GAPS and Synopsis 13.6. -/
theorem integrableOn_sub_cpow {β : ℂ} (hβ : 0 < β.re) (a b : ℝ) :
    IntegrableOn (fun x : ℝ ↦ ((x - a : ℝ) : ℂ) ^ (β - 1)) (Ioo a b) := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty (not_lt.mpr hba)]
  have h := (intervalIntegral.intervalIntegrable_cpow' (r := β - 1) (a := 0) (b := b - a)
    (by simp; linarith)).comp_sub_right a
  simp only [zero_add, sub_add_cancel] at h
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp h

variable [CompleteSpace E]

/-! ### Injectivity -/

/-- If the primitive `x ↦ ∫ y in a..x, u y` of a function integrable on `(a, b)` vanishes almost
everywhere on `(a, b)`, then `u = 0` almost everywhere on `(a, b)`. GAPS and Synopsis 13.6. -/
theorem ae_eq_zero_of_riemannLiouvilleIntegral_one {a b : ℝ} (hab : a < b) {u : ℝ → E}
    (hu : IntegrableOn u (Ioo a b))
    (hz : riemannLiouvilleIntegral 1 a u =ᵐ[volume.restrict (Ioo a b)] 0) :
    u =ᵐ[volume.restrict (Ioo a b)] 0 := by
  have huI : IntervalIntegrable u volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hu
  set G : ℝ → E := fun x ↦ ∫ y in a..x, u y
  have hGc : ContinuousOn G (Ioo a b) := by
    refine (intervalIntegral.continuousOn_primitive_interval' huI left_mem_uIcc).mono ?_
    rw [uIcc_of_le hab.le]
    exact Ioo_subset_Icc_self
  have hG0 : EqOn G 0 (Ioo a b) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo hGc continuousOn_const
    filter_upwards [hz] with x hx
    rw [← hx, riemannLiouvilleIntegral_one]
  refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
  filter_upwards [huI.ae_hasDerivAt_integral] with x hx hxI
  have hxU : x ∈ uIcc a b := by
    rw [uIcc_of_le hab.le]
    exact Ioo_subset_Icc_self hxI
  have hzero : HasDerivAt G 0 x := by
    refine (hasDerivAt_const x (0 : E)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hxI] with y hy
    exact hG0 hy
  exact (hx hxU a left_mem_uIcc).unique hzero

/-- Injectivity of `I^β_{a+}` on `L¹(a, b)` for `0 < re β < 1`: if `I^β_{a+} u = 0` almost
everywhere on `(a, b)`, then `u = 0` almost everywhere on `(a, b)`. Synopsis 13.6; Rubin,
Theorem 2.5, p. 38. GAPS 13.6. -/
theorem ae_eq_zero_of_riemannLiouvilleIntegral {β : ℂ} (hβ : 0 < β.re) (hβ1 : β.re < 1)
    {a b : ℝ} (hab : a < b) {u : ℝ → E} (hu : IntegrableOn u (Ioo a b))
    (hz : riemannLiouvilleIntegral β a u =ᵐ[volume.restrict (Ioo a b)] 0) :
    u =ᵐ[volume.restrict (Ioo a b)] 0 := by
  have h1β : 0 < (1 - β).re := by simp; linarith
  have hadd := riemannLiouvilleIntegral_riemannLiouvilleIntegral_ae h1β hβ hu
  rw [sub_add_cancel] at hadd
  refine ae_eq_zero_of_riemannLiouvilleIntegral_one hab hu (hadd.symm.trans ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [riemannLiouvilleIntegral_congr_ae hz ⟨hx.1.le, hx.2.le⟩]
  simp

end SFIT.FractionalIntegral
