/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Wavelet.Elementary
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Mexican-hat and Morlet wavelets

Synopsis 15.8–15.9; GAPS entries 15.7(ii) and 15.7(iii). Debnath–Bhatta, §19.5,
Exercise 2(b)–(c), pp. 612–613.

The Mexican hat is the negated second derivative of `exp(-t²/2)`. The Morlet wavelet is not
admissible; the corrected Morlet wavelet has mean zero. The general admissibility lemmas are
in `SFIT.Wavelet.Elementary`.
-/

public noncomputable section

open MeasureTheory Complex Filter Set
open scoped ENNReal FourierTransform Real InnerProductSpace Topology

namespace SFIT.Wavelet

/-- `t ↦ tⁿ e^{-t²/2}` is integrable. Synopsis 15.8; GAPS entry 15.7(ii). -/
lemma integrable_pow_mul_gaussian (n : ℕ) :
    Integrable fun t : ℝ ↦ t ^ n * Real.exp (-(t ^ 2) / 2) := by
  have hs : -1 < (n : ℝ) := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by positivity) hs
  refine h.congr (ae_of_all _ fun t ↦ ?_)
  dsimp
  rw [Real.rpow_natCast]
  refine congr_arg (fun z ↦ t ^ n * Real.exp z) ?_
  ring

/-- `∫ e^{-t²/2} = √(2π)`. Synopsis 15.8; GAPS entry 15.7(ii). -/
lemma integral_gaussian_one_half :
    ∫ t : ℝ, Real.exp (-(t ^ 2) / 2) = Real.sqrt (2 * π) := by
  have h := integral_gaussian (1 / 2)
  have hpt : ∀ t : ℝ, Real.exp (-(1 / 2) * t ^ 2) = Real.exp (-(t ^ 2) / 2) := by
    intro t
    congr 1
    ring
  simp_rw [← hpt]
  have hsqrt : Real.sqrt (π / (1 / 2)) = Real.sqrt (2 * π) := by
    congr 1
    ring
  exact h.trans hsqrt

/-- `tⁿ e^{-t²/2}` vanishes at `+∞`. Synopsis 15.8; GAPS entry 15.7(ii). -/
lemma tendsto_pow_mul_gaussian_atTop (n : ℕ) :
    Tendsto (fun t : ℝ ↦ t ^ n * Real.exp (-(t ^ 2) / 2)) atTop (𝓝 0) := by
  have hb : (0 : ℝ) < 1 / 2 := by positivity
  have hv0 : Tendsto (fun x : ℝ ↦ Real.exp (-((1 / 2) * x))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)))
  have hv : Tendsto (fun x : ℝ ↦ Real.exp (-(1 / 2) * x)) atTop (𝓝 0) :=
    hv0.congr fun x ↦ congrArg Real.exp (by ring)
  have ho := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb (n : ℝ)).tendsto_zero_of_tendsto hv
  refine ho.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.rpow_natCast]
  refine congr_arg (fun z ↦ t ^ n * Real.exp z) ?_
  ring

/-- `tⁿ e^{-t²/2}` vanishes at `-∞`. Synopsis 15.8; GAPS entry 15.7(ii). -/
lemma tendsto_pow_mul_gaussian_atBot (n : ℕ) :
    Tendsto (fun t : ℝ ↦ t ^ n * Real.exp (-(t ^ 2) / 2)) atBot (𝓝 0) := by
  have htop := (tendsto_pow_mul_gaussian_atTop n).comp tendsto_neg_atBot_atTop
  have hmul := htop.const_mul ((-1 : ℝ) ^ n)
  have hzero : Tendsto (fun t ↦ (-1) ^ n *
      (fun s ↦ s ^ n * Real.exp (-(s ^ 2) / 2)) (-t)) atBot (𝓝 0) := by
    simpa [mul_zero, Function.comp_apply] using hmul
  refine hzero.congr fun t ↦ ?_
  dsimp
  rw [neg_sq]
  set E : ℝ := Real.exp (-(t ^ 2) / 2)
  rw [neg_pow t n]
  have hcoef : (-1 : ℝ) ^ n * ((-1) ^ n * t ^ n) = t ^ n := by
    rw [← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  rw [← mul_assoc, hcoef]

/-- Derivative of `-(s²) / 2`. Synopsis 15.8; GAPS entry 15.7(ii). -/
lemma hasDerivAt_neg_sq_div_two (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -(s ^ 2) / 2) (-t) t := by
  have hpow : HasDerivAt (fun s ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have hmul := hpow.const_mul (-(1 / 2 : ℝ))
  have hfun : (fun s : ℝ ↦ -(1 / 2) * s ^ 2) = fun s : ℝ ↦ -(s ^ 2) / 2 := by
    funext s
    ring
  rw [hfun] at hmul
  exact hmul.congr_deriv (by ring)

/-- Derivative of `e^{-s²/2}`. Synopsis 15.8; GAPS entry 15.7(ii). -/
lemma hasDerivAt_gaussian_real (t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (-(s ^ 2) / 2)) (-t * Real.exp (-(t ^ 2) / 2)) t := by
  have h := (Real.hasDerivAt_exp (-(t ^ 2) / 2)).comp t (hasDerivAt_neg_sq_div_two t)
  have hfun : (Real.exp ∘ fun s ↦ -(s ^ 2) / 2) = fun s ↦ Real.exp (-(s ^ 2) / 2) :=
    funext fun _ ↦ rfl
  rw [hfun] at h
  exact h.congr_deriv (by
    set E : ℝ := Real.exp (-(t ^ 2) / 2)
    ring)

/-- First derivative of the complex Gaussian. Synopsis 15.8; GAPS entry 15.7(ii). -/
lemma hasDerivAt_mexicanBase (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Real.exp (-(s ^ 2) / 2) : ℂ))
      (↑(-t * Real.exp (-(t ^ 2) / 2))) t :=
  (hasDerivAt_gaussian_real t).ofReal_comp

/-- Second derivative of the complex Gaussian. Synopsis 15.8; GAPS entry 15.7(ii). -/
lemma hasDerivAt_mexicanDeriv (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.ofReal (-s * Real.exp (-(s ^ 2) / 2)))
      (Complex.ofReal ((t ^ 2 - 1) * Real.exp (-(t ^ 2) / 2))) t := by
  have hmul := ((hasDerivAt_id t).neg).mul (hasDerivAt_gaussian_real t)
  have hder : (-1 : ℝ) * Real.exp (-(t ^ 2) / 2) +
      (-t) * (-t * Real.exp (-(t ^ 2) / 2)) =
      (t ^ 2 - 1) * Real.exp (-(t ^ 2) / 2) := by
    set E : ℝ := Real.exp (-(t ^ 2) / 2)
    ring
  have hreal := hmul.congr_deriv hder
  have hfun : (-(id : ℝ → ℝ) * fun s ↦ Real.exp (-(s ^ 2) / 2)) =
      fun s ↦ -s * Real.exp (-(s ^ 2) / 2) := funext fun _ ↦ rfl
  rw [hfun] at hreal
  exact hreal.ofReal_comp

/-- `iteratedDeriv 2` of the Gaussian is `(t² - 1) e^{-t²/2}`. Synopsis 15.8; GAPS entry
15.7(ii). -/
lemma iteratedDeriv_two_mexicanBase (t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ (Real.exp (-(s ^ 2) / 2) : ℂ)) t =
      Complex.ofReal ((t ^ 2 - 1) * Real.exp (-(t ^ 2) / 2)) := by
  have hderiv : deriv (fun s : ℝ ↦ (Real.exp (-(s ^ 2) / 2) : ℂ)) =
      fun s ↦ ↑(-s * Real.exp (-(s ^ 2) / 2)) := by
    ext s
    exact (hasDerivAt_mexicanBase s).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv]
  exact (hasDerivAt_mexicanDeriv t).deriv

/-- The Mexican hat is the negated second derivative of a Gaussian. Synopsis 15.8; GAPS entry
15.7(ii). -/
lemma mexicanHat_eq_neg_iteratedDeriv (t : ℝ) :
    mexicanHat t = -iteratedDeriv 2 (fun s : ℝ ↦ (Real.exp (-(s ^ 2) / 2) : ℂ)) t := by
  rw [mexicanHat_def, iteratedDeriv_two_mexicanBase, ← ofReal_neg]
  exact congr_arg Complex.ofReal (by
    set E : ℝ := Real.exp (-(t ^ 2) / 2)
    ring)

/-- `∫ t² e^{-t²/2} = √(2π)`. Synopsis 15.8; GAPS entry 15.7(ii). -/
lemma integral_sq_gaussian :
    ∫ t : ℝ, t ^ 2 * Real.exp (-(t ^ 2) / 2) = Real.sqrt (2 * π) := by
  have huv' : Integrable fun t ↦ t * (-t * Real.exp (-(t ^ 2) / 2)) := by
    refine (integrable_pow_mul_gaussian 2).neg.congr (ae_of_all _ fun t ↦ ?_)
    dsimp
    rw [← mul_assoc, mul_neg, ← neg_mul, ← pow_two]
  have hu'v : Integrable fun t ↦ (1 : ℝ) * Real.exp (-(t ^ 2) / 2) := by
    simpa [pow_zero] using integrable_pow_mul_gaussian 0
  have hbot : Tendsto (fun t ↦ t * Real.exp (-(t ^ 2) / 2)) atBot (𝓝 0) := by
    simpa [pow_one] using tendsto_pow_mul_gaussian_atBot 1
  have htop : Tendsto (fun t ↦ t * Real.exp (-(t ^ 2) / 2)) atTop (𝓝 0) := by
    simpa [pow_one] using tendsto_pow_mul_gaussian_atTop 1
  have hparts := integral_mul_deriv_eq_deriv_mul (u := fun t ↦ t) (u' := fun _ ↦ (1 : ℝ))
    (v := fun t ↦ Real.exp (-(t ^ 2) / 2)) (v' := fun t ↦ -t * Real.exp (-(t ^ 2) / 2))
    (fun t _ ↦ hasDerivAt_id t) (fun t _ ↦ hasDerivAt_gaussian_real t) huv' hu'v hbot htop
  have hleft : ∫ t, t * (-t * Real.exp (-(t ^ 2) / 2)) =
      -(∫ t, t ^ 2 * Real.exp (-(t ^ 2) / 2)) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp
    rw [← mul_assoc, mul_neg, ← neg_mul]
    have ht : -t * t = -(t ^ 2) := by ring
    rw [ht, ← neg_mul]
  have hright : ∫ t, (1 : ℝ) * Real.exp (-(t ^ 2) / 2) =
      ∫ t, Real.exp (-(t ^ 2) / 2) := by
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    ring
  rw [hleft, sub_zero, hright, integral_gaussian_one_half, zero_sub] at hparts
  exact neg_injective hparts

/-- `∫ t⁴ e^{-t²/2} = 3 √(2π)`. Synopsis 15.8; GAPS entry 15.7(ii). -/
lemma integral_fourth_gaussian :
    ∫ t : ℝ, t ^ 4 * Real.exp (-(t ^ 2) / 2) = 3 * Real.sqrt (2 * π) := by
  have huv' : Integrable fun t ↦ t ^ 3 * (-t * Real.exp (-(t ^ 2) / 2)) := by
    refine (integrable_pow_mul_gaussian 4).neg.congr (ae_of_all _ fun t ↦ ?_)
    dsimp
    set E : ℝ := Real.exp (-(t ^ 2) / 2)
    ring
  have hu'v : Integrable fun t ↦ (3 * t ^ 2) * Real.exp (-(t ^ 2) / 2) := by
    refine ((integrable_pow_mul_gaussian 2).const_mul 3).congr (ae_of_all _ fun t ↦ ?_)
    set E : ℝ := Real.exp (-(t ^ 2) / 2)
    ring
  have hpow : ∀ t, HasDerivAt (fun s ↦ s ^ 3) ((3 : ℝ) * t ^ 2) t := by
    intro t
    simpa [show (3 : ℕ) - 1 = 2 by decide] using hasDerivAt_pow 3 t
  have hbot : Tendsto (fun t ↦ t ^ 3 * Real.exp (-(t ^ 2) / 2)) atBot (𝓝 0) :=
    tendsto_pow_mul_gaussian_atBot 3
  have htop : Tendsto (fun t ↦ t ^ 3 * Real.exp (-(t ^ 2) / 2)) atTop (𝓝 0) :=
    tendsto_pow_mul_gaussian_atTop 3
  have hparts := integral_mul_deriv_eq_deriv_mul (u := fun t ↦ t ^ 3) (u' := fun t ↦ 3 * t ^ 2)
    (v := fun t ↦ Real.exp (-(t ^ 2) / 2)) (v' := fun t ↦ -t * Real.exp (-(t ^ 2) / 2))
    (fun t _ ↦ hpow t) (fun t _ ↦ hasDerivAt_gaussian_real t) huv' hu'v hbot htop
  have hleft : ∫ t, t ^ 3 * (-t * Real.exp (-(t ^ 2) / 2)) =
      -(∫ t, t ^ 4 * Real.exp (-(t ^ 2) / 2)) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp
    set E : ℝ := Real.exp (-(t ^ 2) / 2)
    ring
  have hright : ∫ t, (3 * t ^ 2) * Real.exp (-(t ^ 2) / 2) =
      3 * ∫ t, t ^ 2 * Real.exp (-(t ^ 2) / 2) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    set E : ℝ := Real.exp (-(t ^ 2) / 2)
    ring
  rw [hleft, sub_zero, hright, integral_sq_gaussian, zero_sub] at hparts
  exact neg_injective hparts

/-- The odd moment `∫ t (1 - t²) e^{-t²/2}` vanishes. Synopsis 15.8; GAPS entry 15.7(ii). -/
lemma integral_odd_mexican_moment :
    ∫ t : ℝ, t * (1 - t ^ 2) * Real.exp (-(t ^ 2) / 2) = 0 := by
  set f : ℝ → ℝ := fun t ↦ t * (1 - t ^ 2) * Real.exp (-(t ^ 2) / 2)
  have hint : Integrable f := by
    have hsub := (integrable_pow_mul_gaussian 1).sub (integrable_pow_mul_gaussian 3)
    refine hsub.congr (ae_of_all _ fun t ↦ ?_)
    dsimp
    set E : ℝ := Real.exp (-(t ^ 2) / 2)
    rw [pow_one]
    ring
  have heq := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding f
  have hodd : ∀ t, f (-t) = -f t := by
    intro t
    dsimp [f]
    rw [neg_sq]
    ring
  have hneg : ∫ t, f (-t) = -∫ t, f t := by
    simp_rw [hodd, integral_neg]
  rw [heq] at hneg
  linarith

/-- `∫ (1 - t²) e^{-t²/2} = 0`. Synopsis 15.8; GAPS entry 15.7(ii). -/
lemma integral_mexican_moment_zero :
    ∫ t : ℝ, (1 - t ^ 2) * Real.exp (-(t ^ 2) / 2) = 0 := by
  have hpt : ∀ t, (1 - t ^ 2) * Real.exp (-(t ^ 2) / 2) =
      t ^ 0 * Real.exp (-(t ^ 2) / 2) - t ^ 2 * Real.exp (-(t ^ 2) / 2) := by
    intro t
    set E : ℝ := Real.exp (-(t ^ 2) / 2)
    rw [pow_zero]
    ring
  rw [integral_congr_ae (ae_of_all _ hpt),
    integral_sub (integrable_pow_mul_gaussian 0) (integrable_pow_mul_gaussian 2)]
  have h0 : ∫ t, t ^ 0 * Real.exp (-(t ^ 2) / 2) = Real.sqrt (2 * π) := by
    have hcongr : (fun t ↦ t ^ 0 * Real.exp (-(t ^ 2) / 2)) =
        fun t ↦ Real.exp (-(t ^ 2) / 2) := by
      funext t
      rw [pow_zero, one_mul]
    rw [hcongr, integral_gaussian_one_half]
  rw [h0, integral_sq_gaussian]
  ring

/-- `∫ t² (1 - t²) e^{-t²/2} = -2 √(2π)`. Synopsis 15.8; GAPS entry 15.7(ii). -/
lemma integral_mexican_moment_two :
    ∫ t : ℝ, t ^ 2 * (1 - t ^ 2) * Real.exp (-(t ^ 2) / 2) = -2 * Real.sqrt (2 * π) := by
  have hpt : ∀ t, t ^ 2 * (1 - t ^ 2) * Real.exp (-(t ^ 2) / 2) =
      t ^ 2 * Real.exp (-(t ^ 2) / 2) - t ^ 4 * Real.exp (-(t ^ 2) / 2) := by
    intro t
    set E : ℝ := Real.exp (-(t ^ 2) / 2)
    ring
  rw [integral_congr_ae (ae_of_all _ hpt),
    integral_sub (integrable_pow_mul_gaussian 2) (integrable_pow_mul_gaussian 4),
    integral_sq_gaussian, integral_fourth_gaussian]
  ring

/-- Mean of the Mexican hat. Synopsis 15.8; GAPS entry 15.7(ii). -/
lemma integral_mexicanHat_zero : ∫ t, mexicanHat t = 0 := by
  have hpt : ∀ t, mexicanHat t =
      ((1 - t ^ 2) * Real.exp (-(t ^ 2) / 2) : ℝ) := fun t ↦ mexicanHat_def t
  rw [integral_congr_ae (ae_of_all _ hpt)]
  exact_mod_cast integral_mexican_moment_zero

/-- First moment of the Mexican hat. Synopsis 15.8; GAPS entry 15.7(ii). -/
lemma integral_mexicanHat_one : ∫ t, t * mexicanHat t = 0 := by
  have hpt : ∀ t : ℝ, t * mexicanHat t =
      Complex.ofReal (t * (1 - t ^ 2) * Real.exp (-(t ^ 2) / 2)) := by
    intro t
    rw [mexicanHat_def, ← ofReal_mul]
    exact congrArg Complex.ofReal (by
      set E : ℝ := Real.exp (-(t ^ 2) / 2)
      ring)
  rw [integral_congr_ae (ae_of_all _ hpt)]
  exact_mod_cast integral_odd_mexican_moment

/-- Second moment of the Mexican hat. Synopsis 15.8; GAPS entry 15.7(ii). -/
lemma integral_mexicanHat_two :
    ∫ t, t ^ 2 * mexicanHat t = -2 * Real.sqrt (2 * π) := by
  have hpt : ∀ t : ℝ, t ^ 2 * mexicanHat t =
      Complex.ofReal (t ^ 2 * (1 - t ^ 2) * Real.exp (-(t ^ 2) / 2)) := by
    intro t
    rw [mexicanHat_def, ← ofReal_pow, ← ofReal_mul]
    exact congrArg Complex.ofReal (by
      set E : ℝ := Real.exp (-(t ^ 2) / 2)
      ring)
  rw [integral_congr_ae (ae_of_all _ hpt)]
  exact_mod_cast integral_mexican_moment_two

/-- The complex Gaussian `e^{-t²/2}` is integrable. Synopsis 15.8; GAPS entry 15.7(ii). -/
lemma integrable_mexicanBase :
    Integrable fun s : ℝ ↦ (Real.exp (-(s ^ 2) / 2) : ℂ) := by
  refine (integrable_pow_mul_gaussian 0).mono' ?_ ?_
  · have hcont : Continuous fun s : ℝ ↦ (Real.exp (-(s ^ 2) / 2) : ℂ) := by fun_prop
    exact hcont.aestronglyMeasurable
  · refine ae_of_all _ fun s ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), pow_zero,
      one_mul]

/-- The first derivative of the Gaussian is integrable. Synopsis 15.8; GAPS entry 15.7(ii). -/
lemma integrable_mexicanDeriv :
    Integrable fun s : ℝ ↦ (↑(-s * Real.exp (-(s ^ 2) / 2)) : ℂ) := by
  refine (integrable_pow_mul_gaussian 1).abs.mono' ?_ ?_
  · have hcont : Continuous fun s : ℝ ↦ (↑(-s * Real.exp (-(s ^ 2) / 2)) : ℂ) := by
      fun_prop
    exact hcont.aestronglyMeasurable
  · refine ae_of_all _ fun s ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg (Real.exp_nonneg _), pow_one, abs_mul,
      abs_of_nonneg (Real.exp_nonneg _)]

/-- The second derivative of the Gaussian is integrable. Synopsis 15.8; GAPS entry 15.7(ii). -/
lemma integrable_mexicanSecond :
    Integrable fun s : ℝ ↦ Complex.ofReal ((s ^ 2 - 1) * Real.exp (-(s ^ 2) / 2)) := by
  have hdom : Integrable fun s : ℝ ↦ (s ^ 2 + 1) * Real.exp (-(s ^ 2) / 2) := by
    have hsum := (integrable_pow_mul_gaussian 2).add (integrable_pow_mul_gaussian 0)
    refine hsum.congr (ae_of_all _ fun s ↦ ?_)
    dsimp
    set E : ℝ := Real.exp (-(s ^ 2) / 2)
    rw [pow_zero]
    ring
  refine hdom.mono' ?_ ?_
  · have hcont : Continuous fun s : ℝ ↦
        Complex.ofReal ((s ^ 2 - 1) * Real.exp (-(s ^ 2) / 2)) := by fun_prop
    exact hcont.aestronglyMeasurable
  · refine ae_of_all _ fun s ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    have habs : |s ^ 2 - 1| ≤ s ^ 2 + 1 := by
      rw [abs_le]
      constructor <;> linarith [sq_nonneg s]
    exact mul_le_mul_of_nonneg_right habs (Real.exp_nonneg _)

/-- The Mexican hat is integrable. Synopsis 15.8; GAPS entry 15.7(ii). -/
lemma integrable_mexicanHat : Integrable mexicanHat := by
  refine integrable_mexicanSecond.neg.congr (ae_of_all _ fun t ↦ ?_)
  dsimp
  rw [mexicanHat_def, ← Complex.ofReal_neg]
  exact congrArg Complex.ofReal (by
    set E : ℝ := Real.exp (-(t ^ 2) / 2)
    ring)

/-- Fourier transform of `e^{-t²/2}`. Synopsis 15.8; GAPS entry 15.7(ii). -/
lemma fourier_mexicanBase (ξ : ℝ) :
    𝓕 (fun s : ℝ ↦ (Real.exp (-(s ^ 2) / 2) : ℂ)) ξ =
      ↑(Real.sqrt (2 * π) * Real.exp (-2 * π ^ 2 * ξ ^ 2)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [smul_eq_mul]
  have hb : 0 < (1 / 2 : ℂ).re := by
    simp only [div_ofNat_re, one_re]
    positivity
  have hint := fourierIntegral_gaussian hb (↑(-2 * π * ξ) : ℂ)
  have hhalf : (1 / 2 : ℂ) = ↑(1 / 2 : ℝ) := by
    push_cast
    rfl
  have hpt : ∀ t : ℝ, exp (↑(-2 * π * t * ξ) * I) * ↑(Real.exp (-(t ^ 2) / 2)) =
      exp (I * ↑(-2 * π * ξ) * ↑t) * exp (-(1 / 2 : ℂ) * ↑t ^ 2) := by
    intro t
    refine congr_arg₂ (· * ·) ?_ ?_
    · congr 1
      have hre : (-2 * π * t * ξ : ℝ) = (-2 * π * ξ) * t := by ring
      rw [hre, ofReal_mul]
      ring
    · rw [ofReal_exp]
      congr 1
      have hlin : (-(t ^ 2) / 2 : ℝ) = -(1 / 2) * t ^ 2 := by ring
      rw [hlin, ofReal_mul, ofReal_neg, ofReal_pow, ← hhalf]
  simp_rw [hpt]
  rw [hint]
  have hbase : (π / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) = ↑(Real.sqrt (2 * π)) := by
    have hdiv : π / (1 / 2 : ℂ) = ↑(2 * π) := by
      push_cast
      ring
    rw [hdiv, hhalf, ← ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * π) (1 / 2),
      ← Real.sqrt_eq_rpow]
  have hreal : -(-2 * π * ξ) ^ 2 / (4 * (1 / 2)) = -2 * π ^ 2 * ξ ^ 2 := by ring
  have hexp : -(↑(-2 * π * ξ) : ℂ) ^ 2 / (4 * (1 / 2 : ℂ)) =
      Complex.ofReal (-2 * π ^ 2 * ξ ^ 2) := by
    rw [hhalf]
    have hcast : -(↑(-2 * π * ξ) : ℂ) ^ 2 / (4 * ↑(1 / 2 : ℝ)) =
        Complex.ofReal (-(-2 * π * ξ) ^ 2 / (4 * (1 / 2))) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_ofNat,
        ← Complex.ofReal_mul, ← Complex.ofReal_div]
    rw [hcast]
    exact congrArg Complex.ofReal hreal
  rw [hbase, hexp, ← ofReal_exp, ← ofReal_mul]

/-- `(2πξ)²` commutes with the cast to `ℂ`. Synopsis 15.8; GAPS entry 15.7(ii). -/
lemma ofReal_sq_two_pi_mul (ξ : ℝ) :
    (2 * π * (ξ : ℂ)) ^ 2 = Complex.ofReal ((2 * π * ξ) ^ 2) := by
  have htwo : (2 : ℂ) = Complex.ofReal (2 : ℝ) := by norm_num
  rw [htwo, ← ofReal_mul, ← ofReal_mul, ← ofReal_pow]

/-- Fourier transform of the Mexican hat. Synopsis 15.8; GAPS entry 15.7(ii). -/
lemma fourier_mexicanHat (ξ : ℝ) :
    𝓕 mexicanHat ξ =
      (Real.sqrt (2 * π) * (2 * π * ξ) ^ 2 * Real.exp (-2 * π ^ 2 * ξ ^ 2) : ℝ) := by
  set g : ℝ → ℂ := fun s ↦ (Real.exp (-(s ^ 2) / 2) : ℂ)
  have hfun : mexicanHat = -iteratedDeriv 2 g := funext mexicanHat_eq_neg_iteratedDeriv
  have hderiv : deriv g = fun s ↦ ↑(-s * Real.exp (-(s ^ 2) / 2)) := by
    ext s
    exact (hasDerivAt_mexicanBase s).deriv
  have hd1 : Differentiable ℝ g := fun s ↦ (hasDerivAt_mexicanBase s).differentiableAt
  have hint1 : Integrable (deriv g) := by
    rw [hderiv]
    exact integrable_mexicanDeriv
  have hF1 := Real.fourier_deriv integrable_mexicanBase hd1 hint1
  have hd2 : Differentiable ℝ (deriv g) := by
    rw [hderiv]
    exact fun s ↦ (hasDerivAt_mexicanDeriv s).differentiableAt
  have hdt : deriv (deriv g) =
      fun s ↦ Complex.ofReal ((s ^ 2 - 1) * Real.exp (-(s ^ 2) / 2)) := by
    ext s
    rw [hderiv]
    exact (hasDerivAt_mexicanDeriv s).deriv
  have hint2 : Integrable (deriv (deriv g)) := by
    rw [hdt]
    exact integrable_mexicanSecond
  have hF2 := Real.fourier_deriv hint1 hd2 hint2
  have hiter : iteratedDeriv 2 g = deriv (deriv g) := by
    ext s
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hnegξ : 𝓕 (-iteratedDeriv 2 g) ξ = - 𝓕 (iteratedDeriv 2 g) ξ := by
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp
    rw [mul_neg]
  rw [hfun, hnegξ, hiter, hF2]
  dsimp
  rw [hF1]
  dsimp
  rw [fourier_mexicanBase]
  set z : ℂ := ↑(Real.sqrt (2 * π) * Real.exp (-2 * π ^ 2 * ξ ^ 2))
  have hassoc : (2 * π * I * (ξ : ℂ)) * ((2 * π * I * (ξ : ℂ)) * z) =
      ((2 * π * (ξ : ℂ)) ^ 2 * I ^ 2) * z := by ring
  rw [hassoc, I_sq]
  have hneg : -((2 * π * (ξ : ℂ)) ^ 2 * (-1) * z) = (2 * π * (ξ : ℂ)) ^ 2 * z := by ring
  rw [hneg, ofReal_sq_two_pi_mul, ← ofReal_mul]
  congr 1
  set E : ℝ := Real.exp (-2 * π ^ 2 * ξ ^ 2)
  ring

/-- Squared modulus of the Mexican-hat transform, divided by `|ξ|`. Synopsis 15.8; GAPS entry
15.7(ii). -/
lemma mexicanHat_admissibility_integrand (ξ : ℝ) :
    |Real.sqrt (2 * π) * (2 * π * ξ) ^ 2 * Real.exp (-2 * π ^ 2 * ξ ^ 2)| ^ 2 / |ξ| =
      2 * π * (2 * π) ^ 4 * |ξ| ^ 3 * Real.exp (-(2 * π * ξ) ^ 2) := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  · have hnn : 0 ≤ Real.sqrt (2 * π) * (2 * π * ξ) ^ 2 *
        Real.exp (-2 * π ^ 2 * ξ ^ 2) := by positivity
    rw [abs_of_nonneg hnn, mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * π)]
    have hsq : ((2 * π * ξ) ^ 2) ^ 2 = (2 * π) ^ 4 * |ξ| ^ 4 := by
      have hpow : ((2 * π * ξ) ^ 2) ^ 2 = (2 * π * ξ) ^ 4 := by ring
      have hξ4 : ξ ^ 4 = |ξ| ^ 4 := by
        rw [← abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ξ ^ 4)]
      rw [hpow, mul_pow, hξ4]
    have hexp : Real.exp (-2 * π ^ 2 * ξ ^ 2) ^ 2 = Real.exp (-(2 * π * ξ) ^ 2) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hsq, hexp]
    have habs : |ξ| ≠ 0 := abs_ne_zero.mpr hξ
    field_simp [habs]

/-- Antiderivative of `v³ e^{-v²}`. Synopsis 15.8; GAPS entry 15.7(ii). -/
lemma hasDerivAt_pow_three_gaussian (v : ℝ) :
    HasDerivAt (fun x ↦ -(x ^ 2 + 1) / 2 * Real.exp (-x ^ 2))
      (v ^ 3 * Real.exp (-v ^ 2)) v := by
  have hsq : HasDerivAt (fun x ↦ -x ^ 2) (-(2 * v)) v :=
    (by simpa using hasDerivAt_pow 2 v :
      HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * v) v).neg
  have hexp0 := (Real.hasDerivAt_exp (-v ^ 2)).comp v hsq
  have hfunE : Real.exp ∘ (fun x ↦ -x ^ 2) = fun x ↦ Real.exp (-x ^ 2) :=
    funext fun _ ↦ rfl
  rw [hfunE] at hexp0
  have hexp : HasDerivAt (fun x ↦ Real.exp (-x ^ 2))
      (-(2 * v) * Real.exp (-v ^ 2)) v := hexp0.congr_deriv (by
        set E : ℝ := Real.exp (-v ^ 2)
        ring)
  have hpow : HasDerivAt (fun x ↦ x ^ 2) (2 * v) v := by simpa using hasDerivAt_pow 2 v
  have hlin0 := (hpow.const_mul (-(1 / 2 : ℝ))).add (hasDerivAt_const v (-(1 / 2 : ℝ)))
  have hfun : ((fun x : ℝ ↦ -(1 / 2) * x ^ 2) + fun _ : ℝ ↦ -(1 / 2 : ℝ)) =
      fun x : ℝ ↦ -(x ^ 2 + 1) / 2 := by
    funext x
    dsimp
    ring
  rw [hfun] at hlin0
  have hlin := hlin0.congr_deriv (by ring : -(1 / 2) * (2 * v) + 0 = -v)
  exact (hlin.mul hexp).congr_deriv (by
    set E : ℝ := Real.exp (-v ^ 2)
    ring)

/-- `∫_0^∞ v³ e^{-v²} dv = 1/2`. Synopsis 15.8; GAPS entry 15.7(ii). -/
lemma integral_Ioi_pow_three_gaussian :
    ∫ v in Set.Ioi (0 : ℝ), v ^ 3 * Real.exp (-v ^ 2) = 1 / 2 := by
  have hint : IntegrableOn (fun v ↦ v ^ 3 * Real.exp (-v ^ 2)) (Set.Ioi 0) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := (1 : ℝ)) (by positivity)
      (by norm_num : -1 < (3 : ℝ))
    refine (h.integrableOn.mono_set (Set.subset_univ _)).congr_fun (fun v _ ↦ ?_)
      measurableSet_Ioi
    dsimp
    have hexp : -1 * v ^ 2 = -v ^ 2 := by ring
    rw [Real.rpow_ofNat v 3, hexp]
  have h0 : Tendsto (fun v ↦ Real.exp (-v ^ 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)))
  have hv0 : Tendsto (fun x : ℝ ↦ Real.exp (-((1 / 2) * x))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)))
  have hv : Tendsto (fun x : ℝ ↦ Real.exp (-(1 / 2) * x)) atTop (𝓝 0) :=
    hv0.congr fun x ↦ congrArg Real.exp (by ring)
  have h2 := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b := 1) (by positivity) (2 : ℝ)
      ).tendsto_zero_of_tendsto hv
  have h2' : Tendsto (fun v ↦ v ^ 2 * Real.exp (-v ^ 2)) atTop (𝓝 0) := by
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with v _
    have hexp : -1 * v ^ 2 = -v ^ 2 := by ring
    rw [Real.rpow_two v, hexp]
  have htop : Tendsto (fun v ↦ -(v ^ 2 + 1) / 2 * Real.exp (-v ^ 2)) atTop (𝓝 0) := by
    have hmul := (h2'.add h0).const_mul (-(1 / 2 : ℝ))
    have hzero : Tendsto (fun v ↦ -(1 / 2) *
        (v ^ 2 * Real.exp (-v ^ 2) + Real.exp (-v ^ 2))) atTop (𝓝 0) := by
      simpa [add_zero, mul_zero] using hmul
    refine hzero.congr fun v ↦ ?_
    set E : ℝ := Real.exp (-v ^ 2)
    ring
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
    (f := fun x ↦ -(x ^ 2 + 1) / 2 * Real.exp (-x ^ 2))
    (f' := fun v ↦ v ^ 3 * Real.exp (-v ^ 2)) (m := 0)
    (fun v _ ↦ hasDerivAt_pow_three_gaussian v) hint htop
  have hzero : (-((0 : ℝ) ^ 2 + 1) / 2 * Real.exp (-(0 : ℝ) ^ 2)) = -(1 / 2) := by
    rw [sq, mul_zero, neg_zero, Real.exp_zero, zero_add, mul_one, ← neg_div]
  rw [hzero, sub_neg_eq_add] at hval
  linarith

/-- `∫ |v|³ e^{-v²} dv = 1`. Synopsis 15.8; GAPS entry 15.7(ii). -/
lemma integral_abs_pow_three_gaussian :
    ∫ v : ℝ, |v| ^ 3 * Real.exp (-v ^ 2) = 1 := by
  have habs : (fun v : ℝ ↦ |(|v|)| ^ 3 * Real.exp (-|v| ^ 2)) =
      fun v ↦ |v| ^ 3 * Real.exp (-v ^ 2) := by
    funext v
    rw [abs_abs, sq_abs]
  rw [← habs, integral_comp_abs (f := fun v ↦ |v| ^ 3 * Real.exp (-v ^ 2))]
  have hIoi : ∫ v in Set.Ioi (0 : ℝ), |v| ^ 3 * Real.exp (-v ^ 2) =
      ∫ v in Set.Ioi (0 : ℝ), v ^ 3 * Real.exp (-v ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    rw [abs_of_pos hv]
  rw [hIoi, integral_Ioi_pow_three_gaussian]
  ring

/-- The Mexican-hat admissibility density is integrable. Synopsis 15.8; GAPS entry 15.7(ii). -/
lemma integrable_mexicanAdmissibilityDensity :
    Integrable fun ξ : ℝ ↦ 2 * π * (2 * π) ^ 4 * |ξ| ^ 3 *
      Real.exp (-(2 * π * ξ) ^ 2) := by
  have hb : (0 : ℝ) < (2 * π) ^ 2 := by positivity
  have h := integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : -1 < (3 : ℝ))
  have habs : Integrable fun ξ ↦ |ξ| ^ 3 * Real.exp (-(2 * π * ξ) ^ 2) := by
    refine h.abs.congr (ae_of_all _ fun ξ ↦ ?_)
    dsimp
    rw [abs_mul, Real.rpow_ofNat ξ 3, abs_pow, abs_of_nonneg (Real.exp_nonneg _)]
    refine congr_arg (fun t ↦ |ξ| ^ 3 * Real.exp t) ?_
    ring
  have hre : (fun ξ ↦ (2 * π * (2 * π) ^ 4) * (|ξ| ^ 3 * Real.exp (-(2 * π * ξ) ^ 2))) =
      fun ξ ↦ 2 * π * (2 * π) ^ 4 * |ξ| ^ 3 * Real.exp (-(2 * π * ξ) ^ 2) := by
    ext ξ
    ring
  rw [← hre]
  exact habs.const_mul (2 * π * (2 * π) ^ 4)

/-- The constant in the Mexican-hat admissibility integral. Synopsis 15.8; GAPS entry 15.7(ii). -/
lemma integral_mexicanAdmissibilityDensity :
    ∫ ξ : ℝ, 2 * π * (2 * π) ^ 4 * |ξ| ^ 3 * Real.exp (-(2 * π * ξ) ^ 2) = 2 * π := by
  set c : ℝ := 2 * π
  have hc : 0 < c := by positivity
  have hsub : ∫ ξ : ℝ, |c * ξ| ^ 3 * Real.exp (-(c * ξ) ^ 2) = |c⁻¹| := by
    rw [Measure.integral_comp_mul_left (fun v : ℝ ↦ |v| ^ 3 * Real.exp (-v ^ 2)) c,
      smul_eq_mul, integral_abs_pow_three_gaussian, mul_one]
  have hpt : ∀ ξ : ℝ, c ^ 3 * |ξ| ^ 3 * Real.exp (-(c * ξ) ^ 2) =
      |c * ξ| ^ 3 * Real.exp (-(c * ξ) ^ 2) := by
    intro ξ
    rw [abs_mul, abs_of_pos hc]
    have hpow : (c * |ξ|) ^ 3 = c ^ 3 * |ξ| ^ 3 := by ring
    rw [hpow]
  have hscaled : ∫ ξ, c ^ 3 * |ξ| ^ 3 * Real.exp (-(c * ξ) ^ 2) = |c⁻¹| :=
    (integral_congr_ae (ae_of_all _ hpt)).trans hsub
  have hmul : c ^ 3 * ∫ ξ, |ξ| ^ 3 * Real.exp (-(c * ξ) ^ 2) = |c⁻¹| := by
    have hre : (fun ξ ↦ c ^ 3 * (|ξ| ^ 3 * Real.exp (-(c * ξ) ^ 2))) =
        fun ξ ↦ c ^ 3 * |ξ| ^ 3 * Real.exp (-(c * ξ) ^ 2) := by
      ext ξ
      ring
    rw [← integral_const_mul, hre, hscaled]
  have hint : ∫ ξ, |ξ| ^ 3 * Real.exp (-(c * ξ) ^ 2) = |c⁻¹| / c ^ 3 := by
    rw [eq_div_iff (pow_ne_zero 3 hc.ne'), mul_comm]
    exact hmul
  have hfun : (fun ξ ↦ c * c ^ 4 * |ξ| ^ 3 * Real.exp (-(c * ξ) ^ 2)) =
      fun ξ ↦ (c * c ^ 4) * (|ξ| ^ 3 * Real.exp (-(c * ξ) ^ 2)) := by
    ext ξ
    ring
  rw [hfun, integral_const_mul, hint, abs_of_pos (inv_pos.mpr hc)]
  field_simp [hc.ne']

/-- Pointwise bridge from the enorm quotient to the real Mexican-hat density. Synopsis 15.8;
GAPS entry 15.7(ii). -/
lemma eNorm_sq_div_fourier_mexican (ξ : ℝ) :
    ‖𝓕 mexicanHat ξ‖ₑ ^ 2 / ‖ξ‖ₑ = ENNReal.ofReal (2 * π * (2 * π) ^ 4 * |ξ| ^ 3 *
      Real.exp (-(2 * π * ξ) ^ 2)) := by
  by_cases hξ : ξ = 0
  · rw [hξ, fourier_zero_eq_integral, integral_mexicanHat_zero]
    simp
  · rw [fourier_mexicanHat]
    have hnum : ‖Complex.ofReal (Real.sqrt (2 * π) * (2 * π * ξ) ^ 2 *
        Real.exp (-2 * π ^ 2 * ξ ^ 2))‖ₑ =
        ENNReal.ofReal |Real.sqrt (2 * π) * (2 * π * ξ) ^ 2 *
          Real.exp (-2 * π ^ 2 * ξ ^ 2)| := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
    have hden : ‖ξ‖ₑ = ENNReal.ofReal |ξ| := by
      rw [← ofReal_norm, Real.norm_eq_abs]
    rw [hnum, hden, ← ENNReal.ofReal_pow (abs_nonneg _),
      ← ENNReal.ofReal_div_of_pos (abs_pos.mpr hξ), mexicanHat_admissibility_integrand]

/-- The Mexican hat wavelet: `ψ = -(d/dt)² e^{-t²/2}`, `∫ ψ = ∫ t ψ = 0`,
`∫ t² ψ = -2 √(2π)`, `𝓕 ψ (ξ) = √(2π) (2πξ)² e^{-2π² ξ²}` and `C_ψ = 2π`. Synopsis 15.8; GAPS
entry 15.7(ii); Debnath–Bhatta, §19.5, Exercise 2(b), p. 612. -/
theorem mexicanHat_properties (h : MemLp mexicanHat 2) :
    (∀ t, mexicanHat t = -iteratedDeriv 2 (fun s : ℝ ↦ (Real.exp (-(s ^ 2) / 2) : ℂ)) t) ∧
      ∫ t, mexicanHat t = 0 ∧ ∫ t, t * mexicanHat t = 0 ∧
      ∫ t, t ^ 2 * mexicanHat t = -2 * Real.sqrt (2 * π) ∧
      (∀ ξ : ℝ, 𝓕 mexicanHat ξ =
        (Real.sqrt (2 * π) * (2 * π * ξ) ^ 2 * Real.exp (-2 * π ^ 2 * ξ ^ 2) : ℝ)) ∧
      waveletAdmissibility (h.toLp mexicanHat) = ENNReal.ofReal (2 * π) := by
  refine ⟨mexicanHat_eq_neg_iteratedDeriv, integral_mexicanHat_zero, integral_mexicanHat_one,
    integral_mexicanHat_two, fourier_mexicanHat, ?_⟩
  rw [waveletAdmissibility_def]
  have hft := integrable_mexicanHat.coeFn_fourier_toLp h
  have hint : ∫⁻ ξ, ‖((𝓕 (h.toLp mexicanHat) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ₑ ^ 2 /
      ‖ξ‖ₑ = ∫⁻ ξ, ‖(𝓕 mexicanHat) ξ‖ₑ ^ 2 / ‖ξ‖ₑ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hft] with ξ hξ
    rw [hξ]
  rw [hint, lintegral_congr eNorm_sq_div_fourier_mexican,
    ← ofReal_integral_eq_lintegral_ofReal integrable_mexicanAdmissibilityDensity
      (ae_of_all _ fun _ ↦ by positivity), integral_mexicanAdmissibilityDensity]

/-- Pointwise norm of the Morlet function. Synopsis 15.9; GAPS entry 15.7(iii). -/
lemma norm_morlet (ω₀ t : ℝ) : ‖morlet ω₀ t‖ = Real.exp (-(t ^ 2) / 2) := by
  rw [morlet_def, norm_exp]
  congr 1
  simp only [sub_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, div_ofNat_re, pow_two, neg_div,
    zero_mul, mul_zero, sub_zero, zero_sub]

/-- The Morlet function is integrable. Synopsis 15.9; GAPS entry 15.7(iii). -/
lemma integrable_morlet (ω₀ : ℝ) : Integrable (morlet ω₀) := by
  refine (integrable_exp_neg_mul_sq (b := 1 / 2) (by positivity)).mono' ?_ ?_
  · unfold morlet
    fun_prop
  · refine ae_of_all _ fun t ↦ ?_
    rw [norm_morlet]
    have hexp : -(t ^ 2) / 2 = -(1 / 2) * t ^ 2 := by ring
    rw [hexp]

/-- Gaussian evaluation of the Morlet integral. Synopsis 15.9; GAPS entry 15.7(iii). -/
lemma integral_morlet (ω₀ : ℝ) :
    ∫ t, morlet ω₀ t =
      (π / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) *
        exp (-(ω₀ : ℂ) ^ 2 / (4 * (1 / 2 : ℂ))) := by
  have hpt : ∀ t : ℝ, morlet ω₀ t =
      exp (I * (ω₀ : ℂ) * t) * exp (-(1 / 2 : ℂ) * t ^ 2) := by
    intro t
    rw [morlet_def, ← exp_add]
    refine congrArg exp ?_
    ring
  simp_rw [hpt]
  have hb : 0 < (1 / 2 : ℂ).re := by
    simp only [div_ofNat_re, one_re]
    positivity
  exact fourierIntegral_gaussian hb (ω₀ : ℂ)

/-- The Morlet integral does not vanish. Synopsis 15.9; GAPS entry 15.7(iii). -/
lemma integral_morlet_ne_zero (ω₀ : ℝ) : ∫ t, morlet ω₀ t ≠ 0 := by
  rw [integral_morlet]
  refine mul_ne_zero ?_ (exp_ne_zero _)
  rw [cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num : (1 / 2 : ℂ) ≠ 0)]
  exact div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (by norm_num)

/-- The Morlet function is not admissible: `𝓕 ψ (0) = √(2π) e^{-ω₀²/2} ≠ 0`, so `C_ψ = ∞`.
Synopsis 15.9; GAPS entry 15.7(iii); Debnath–Bhatta, §19.5, Exercise 2(c), p. 613. -/
theorem waveletAdmissibility_morlet (ω₀ : ℝ) (h : MemLp (morlet ω₀) 2) :
    waveletAdmissibility (h.toLp (morlet ω₀)) = ⊤ := by
  by_contra hlt
  have hadm : waveletAdmissibility (h.toLp (morlet ω₀)) < ⊤ := lt_of_le_of_ne le_top hlt
  exact integral_morlet_ne_zero ω₀
    (integral_eq_zero_of_waveletAdmissibility_lt_top (integrable_morlet ω₀) h hadm)

/-- Norm of the Gaussian factor `e^{-t²/2}`. Synopsis 15.9; GAPS entry 15.7(iii). -/
lemma norm_exp_neg_sq_div_two (t : ℝ) :
    ‖exp (-(t : ℂ) ^ 2 / 2)‖ = Real.exp (-(t ^ 2) / 2) := by
  rw [norm_exp]
  congr 1
  simp only [neg_re, div_ofNat_re, ofReal_re, ofReal_im, pow_two, mul_re, mul_zero, sub_zero]

/-- The Gaussian `e^{-t²/2}` is integrable as a complex function. Synopsis 15.9; GAPS entry
15.7(iii). -/
lemma integrable_exp_neg_sq_div_two : Integrable fun t : ℝ ↦ exp (-(t : ℂ) ^ 2 / 2) := by
  refine (integrable_exp_neg_mul_sq (b := 1 / 2) (by positivity)).mono' ?_ ?_
  · have hcont : Continuous fun t : ℝ ↦ exp (-(t : ℂ) ^ 2 / 2) := by fun_prop
    exact hcont.aestronglyMeasurable
  · refine ae_of_all _ fun t ↦ ?_
    rw [norm_exp_neg_sq_div_two]
    have hexp : -(t ^ 2) / 2 = -(1 / 2) * t ^ 2 := by ring
    rw [hexp]

/-- Gaussian integral of `e^{-t²/2}`. Synopsis 15.9; GAPS entry 15.7(iii). -/
lemma integral_exp_neg_sq_div_two :
    ∫ t : ℝ, exp (-(t : ℂ) ^ 2 / 2) = (π / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) := by
  have hb : 0 < (1 / 2 : ℂ).re := by
    simp only [div_ofNat_re, one_re]
    positivity
  have hint := integral_gaussian_complex (b := (1 / 2 : ℂ)) hb
  have hpt : ∀ t : ℝ, exp (-(t : ℂ) ^ 2 / 2) = exp (-(1 / 2 : ℂ) * (t : ℂ) ^ 2) := by
    intro t
    refine congrArg exp ?_
    ring
  simp_rw [hpt]
  exact hint

/-- The corrected Morlet function splits into the Morlet function minus a Gaussian.
Synopsis 15.9; GAPS entry 15.7(iii). -/
lemma morletCorrected_eq_sub (ω₀ t : ℝ) :
    morletCorrected ω₀ t =
      morlet ω₀ t - exp (-(ω₀ : ℂ) ^ 2 / 2) * exp (-(t : ℂ) ^ 2 / 2) := by
  rw [morletCorrected_def, morlet_def, sub_mul, ← exp_add]
  refine congrArg (fun z ↦ z - exp (-(ω₀ : ℂ) ^ 2 / 2) * exp (-(t : ℂ) ^ 2 / 2)) ?_
  refine congrArg exp ?_
  ring

/-- The corrected Morlet wavelet has integral zero. Synopsis 15.9; GAPS entry 15.7(iii). -/
lemma integral_morletCorrected (ω₀ : ℝ) : ∫ t, morletCorrected ω₀ t = 0 := by
  simp_rw [morletCorrected_eq_sub]
  have hsub := integral_sub (integrable_morlet ω₀)
    (integrable_exp_neg_sq_div_two.const_mul (exp (-(ω₀ : ℂ) ^ 2 / 2)))
  rw [integral_const_mul] at hsub
  rw [hsub, integral_morlet, integral_exp_neg_sq_div_two]
  have hexp : -(ω₀ : ℂ) ^ 2 / (4 * (1 / 2 : ℂ)) = -(ω₀ : ℂ) ^ 2 / 2 := by ring
  rw [hexp]
  ring

/-- The corrected Morlet wavelet is integrable. Synopsis 15.9; GAPS entry 15.7(iii). -/
lemma integrable_morletCorrected (ω₀ : ℝ) : Integrable (morletCorrected ω₀) := by
  exact ((integrable_morlet ω₀).sub (integrable_exp_neg_sq_div_two.const_mul
    (exp (-(ω₀ : ℂ) ^ 2 / 2)))).congr
    (ae_of_all _ fun t ↦ (morletCorrected_eq_sub ω₀ t).symm)

/-- The first moment of the corrected Morlet wavelet is integrable. Synopsis 15.9; GAPS entry
15.7(iii). -/
lemma integrable_mul_morletCorrected (ω₀ : ℝ) :
    Integrable fun t ↦ t * morletCorrected ω₀ t := by
  have hbase : Integrable fun t : ℝ ↦ |t| * Real.exp (-(t ^ 2) / 2) := by
    have h := (integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by positivity)).norm
    refine h.congr (ae_of_all _ fun t ↦ ?_)
    dsimp
    rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    have hexp : -(1 / 2) * t ^ 2 = -(t ^ 2) / 2 := by ring
    rw [hexp]
  set C : ℝ := 1 + Real.exp (-(ω₀ ^ 2) / 2)
  have hdom : Integrable fun t ↦ C * (|t| * Real.exp (-(t ^ 2) / 2)) := hbase.const_mul C
  refine hdom.mono' ?_ ?_
  · unfold morletCorrected
    fun_prop
  · refine ae_of_all _ fun t ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, morletCorrected_def, norm_mul]
    have hI : ‖exp (I * ω₀ * t)‖ = 1 := by
      have hcomm : I * ↑ω₀ * ↑t = I * ↑(ω₀ * t) := by push_cast; ring
      rw [hcomm, norm_exp_I_mul_ofReal]
    have hle : ‖exp (I * ω₀ * t) - exp (-(ω₀ : ℂ) ^ 2 / 2)‖ ≤
        1 + Real.exp (-(ω₀ ^ 2) / 2) := by
      refine (norm_sub_le _ _).trans ?_
      rw [hI, norm_exp_neg_sq_div_two]
    calc
      |t| * (‖exp (I * ω₀ * t) - exp (-(ω₀ : ℂ) ^ 2 / 2)‖ *
          ‖exp (-(t : ℂ) ^ 2 / 2)‖) ≤
          |t| * ((1 + Real.exp (-(ω₀ ^ 2) / 2)) * Real.exp (-(t ^ 2) / 2)) := by
        rw [norm_exp_neg_sq_div_two]
        gcongr
      _ = C * (|t| * Real.exp (-(t ^ 2) / 2)) := by ring

/-- The corrected Morlet wavelet vanishes if and only if `ω₀ = 0`. Synopsis 15.9; GAPS entry
15.7(iii). -/
lemma morletCorrected_ne_zero_iff (ω₀ : ℝ) : morletCorrected ω₀ ≠ 0 ↔ ω₀ ≠ 0 := by
  constructor
  · intro hf h0
    exact hf (by
      ext t
      simp [morletCorrected_def, h0])
  · intro hω heq
    have h0 : morletCorrected ω₀ 0 = 0 := congr_fun heq 0
    have hval : morletCorrected ω₀ 0 = 1 - exp (-(ω₀ : ℂ) ^ 2 / 2) := by
      rw [morletCorrected_def]
      simp [exp_zero]
    rw [hval] at h0
    have hexp : exp (-(ω₀ : ℂ) ^ 2 / 2) = 1 := (sub_eq_zero.mp h0).symm
    have hre0 : (-(ω₀ : ℂ) ^ 2 / 2).re = 0 := by
      have hnorm : ‖exp (-(ω₀ : ℂ) ^ 2 / 2)‖ = 1 := by rw [hexp, norm_one]
      rw [norm_exp, Real.exp_eq_one_iff] at hnorm
      exact hnorm
    have hsq : -(ω₀ ^ 2) / 2 = 0 := by
      rw [← hre0]
      simp only [neg_re, div_ofNat_re, pow_two, mul_re, ofReal_re, ofReal_im, mul_zero,
        sub_zero, neg_div]
    rw [div_eq_zero_iff] at hsq
    rcases hsq with hsq | htwo
    · exact hω (sq_eq_zero_iff.mp (neg_eq_zero.mp hsq))
    · exact absurd htwo two_ne_zero

/-- The corrected Morlet wavelet has mean zero and is admissible; it is nonzero exactly when
`ω₀ ≠ 0`. Synopsis 15.9; GAPS entry 15.7(iii); Debnath–Bhatta, §19.5, Exercise 2(c), p. 613. -/
theorem morletCorrected_properties (ω₀ : ℝ) (h : MemLp (morletCorrected ω₀) 2) :
    ∫ t, morletCorrected ω₀ t = 0 ∧
      waveletAdmissibility (h.toLp (morletCorrected ω₀)) < ⊤ ∧
      (morletCorrected ω₀ ≠ 0 ↔ ω₀ ≠ 0) :=
  ⟨integral_morletCorrected ω₀,
    waveletAdmissibility_lt_top_of_integral_eq_zero (integrable_morletCorrected ω₀) h
      (integrable_mul_morletCorrected ω₀) (integral_morletCorrected ω₀),
    morletCorrected_ne_zero_iff ω₀⟩


end SFIT.Wavelet
