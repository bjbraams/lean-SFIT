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
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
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

## Main results

* `SFIT.Wavelet.mexicanHat_eq_neg_iteratedDeriv`, `integral_mexicanHat_zero`,
  `integral_mexicanHat_one`, `integral_mexicanHat_two`, `fourier_mexicanHat`.
* `SFIT.Wavelet.waveletAdmissibility_mexicanHat`: `C_ψ = 2π`.
* `SFIT.Wavelet.integral_morlet_ne_zero`, `waveletAdmissibility_morlet`: the Morlet wavelet is
  not admissible.
* `SFIT.Wavelet.integral_morletCorrected`, `morletCorrected_ne_zero_iff`,
  `waveletAdmissibility_morletCorrected_lt_top`: the corrected Morlet wavelet.
-/

public noncomputable section

open MeasureTheory Complex Filter Set
open scoped ENNReal FourierTransform Real InnerProductSpace Topology

namespace SFIT.Wavelet

/-- `t ↦ tⁿ e^{-t²/2}` is integrable. GAPS 15.7(ii), Synopsis 15.8. -/
private lemma integrable_pow_mul_gaussian (n : ℕ) :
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

/-- `∫ e^{-t²/2} = √(2π)`. GAPS 15.7(ii), Synopsis 15.8. -/
private lemma integral_gaussian_one_half :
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

/-- Derivative of `-(s²) / 2`. GAPS 15.7(ii), Synopsis 15.8. -/
private lemma hasDerivAt_neg_sq_div_two (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -(s ^ 2) / 2) (-t) t := by
  have hpow : HasDerivAt (fun s ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have hmul := hpow.const_mul (-(1 / 2 : ℝ))
  have hfun : (fun s : ℝ ↦ -(1 / 2) * s ^ 2) = fun s : ℝ ↦ -(s ^ 2) / 2 := by
    funext s
    ring
  rw [hfun] at hmul
  exact hmul.congr_deriv (by ring)

/-- Derivative of `e^{-s²/2}`. GAPS 15.7(ii), Synopsis 15.8. -/
private lemma hasDerivAt_gaussian_real (t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (-(s ^ 2) / 2)) (-t * Real.exp (-(t ^ 2) / 2)) t := by
  have h := (Real.hasDerivAt_exp (-(t ^ 2) / 2)).comp t (hasDerivAt_neg_sq_div_two t)
  have hfun : (Real.exp ∘ fun s ↦ -(s ^ 2) / 2) = fun s ↦ Real.exp (-(s ^ 2) / 2) :=
    funext fun _ ↦ rfl
  rw [hfun] at h
  exact h.congr_deriv (by
    set E : ℝ := Real.exp (-(t ^ 2) / 2)
    ring)

/-- First derivative of the complex Gaussian. GAPS 15.7(ii), Synopsis 15.8. -/
private lemma hasDerivAt_ofReal_exp_neg_sq_div_two (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Real.exp (-(s ^ 2) / 2) : ℂ))
      (↑(-t * Real.exp (-(t ^ 2) / 2))) t :=
  (hasDerivAt_gaussian_real t).ofReal_comp

/-- Second derivative of the complex Gaussian. GAPS 15.7(ii), Synopsis 15.8. -/
private lemma hasDerivAt_ofReal_neg_mul_exp_neg_sq_div_two (t : ℝ) :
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

/-- `iteratedDeriv 2` of the Gaussian is `(t² - 1) e^{-t²/2}`. GAPS 15.7(ii), Synopsis 15.8. -/
private lemma iteratedDeriv_two_ofReal_exp_neg_sq_div_two (t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ (Real.exp (-(s ^ 2) / 2) : ℂ)) t =
      Complex.ofReal ((t ^ 2 - 1) * Real.exp (-(t ^ 2) / 2)) := by
  have hderiv : deriv (fun s : ℝ ↦ (Real.exp (-(s ^ 2) / 2) : ℂ)) =
      fun s ↦ ↑(-s * Real.exp (-(s ^ 2) / 2)) := by
    ext s
    exact (hasDerivAt_ofReal_exp_neg_sq_div_two s).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv]
  exact (hasDerivAt_ofReal_neg_mul_exp_neg_sq_div_two t).deriv

/-- The Mexican hat is the negated second derivative of a Gaussian. GAPS 15.7(ii), Synopsis 15.8. -/
theorem mexicanHat_eq_neg_iteratedDeriv (t : ℝ) :
    mexicanHat t = -iteratedDeriv 2 (fun s : ℝ ↦ (Real.exp (-(s ^ 2) / 2) : ℂ)) t := by
  rw [mexicanHat_def, iteratedDeriv_two_ofReal_exp_neg_sq_div_two, ← ofReal_neg]
  exact congr_arg Complex.ofReal (by
    set E : ℝ := Real.exp (-(t ^ 2) / 2)
    ring)

/-- Even Gaussian moments: `∫ t^{2n} e^{-t²/2} = 2^{(2n+1)/2} Γ((2n+1)/2)`, from Mathlib's
`integral_rpow_mul_exp_neg_mul_rpow`. GAPS 15.7(ii), Synopsis 15.8. -/
private lemma integral_even_pow_gaussian (n : ℕ) :
    ∫ t : ℝ, t ^ (2 * n) * Real.exp (-(t ^ 2) / 2) =
      2 ^ ((2 * n + 1) / 2 : ℝ) * Real.Gamma ((2 * n + 1) / 2) := by
  have h := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2 * n) (b := 1 / 2)
    (by norm_num) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by norm_num)
  have hc := integral_comp_abs (f := fun t ↦ t ^ (2 * n) * Real.exp (-(t ^ 2) / 2))
  simp only [pow_mul, sq_abs] at hc
  simp only [pow_mul]
  rw [hc]
  have he : ∫ x in Set.Ioi (0 : ℝ), (x ^ 2) ^ n * Real.exp (-(x ^ 2) / 2) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * n : ℝ) * Real.exp (-(1 / 2) * x ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    rw [← pow_mul]
    norm_cast
    ring_nf
  rw [he, h, one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_div,
    neg_neg]
  ring

/-- `∫ t² e^{-t²/2} = √(2π)`. GAPS 15.7(ii), Synopsis 15.8. -/
private lemma integral_sq_gaussian :
    ∫ t : ℝ, t ^ 2 * Real.exp (-(t ^ 2) / 2) = Real.sqrt (2 * π) := by
  have h := integral_even_pow_gaussian 1
  rw [show (2 * ((1 : ℕ) : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, Real.rpow_add (by norm_num), Real.rpow_one,
    ← Real.sqrt_eq_rpow, mul_one] at h
  rw [h, Real.sqrt_mul (by norm_num)]
  ring

/-- `∫ t⁴ e^{-t²/2} = 3 √(2π)`. GAPS 15.7(ii), Synopsis 15.8. -/
private lemma integral_fourth_gaussian :
    ∫ t : ℝ, t ^ 4 * Real.exp (-(t ^ 2) / 2) = 3 * Real.sqrt (2 * π) := by
  have h := integral_even_pow_gaussian 2
  rw [show (2 * ((2 : ℕ) : ℝ) + 1) / 2 = 1 / 2 + 1 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
    Real.rpow_one, ← Real.sqrt_eq_rpow] at h
  rw [h, Real.sqrt_mul (by norm_num)]
  ring

/-- The odd moment `∫ t (1 - t²) e^{-t²/2}` vanishes, by `integral_neg_eq_self`.
GAPS 15.7(ii), Synopsis 15.8. -/
private lemma integral_odd_mexican_moment :
    ∫ t : ℝ, t * (1 - t ^ 2) * Real.exp (-(t ^ 2) / 2) = 0 := by
  have h := integral_neg_eq_self (fun t : ℝ ↦ t * (1 - t ^ 2) * Real.exp (-(t ^ 2) / 2)) volume
  simp only [neg_sq, neg_mul, integral_neg] at h
  linarith

/-- `∫ (1 - t²) e^{-t²/2} = 0`. GAPS 15.7(ii), Synopsis 15.8. -/
private lemma integral_mexican_moment_zero :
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

/-- `∫ t² (1 - t²) e^{-t²/2} = -2 √(2π)`. GAPS 15.7(ii), Synopsis 15.8. -/
private lemma integral_mexican_moment_two :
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

/-- Mean of the Mexican hat. GAPS 15.7(ii), Synopsis 15.8. -/
theorem integral_mexicanHat_zero : ∫ t, mexicanHat t = 0 := by
  have hpt : ∀ t, mexicanHat t =
      ((1 - t ^ 2) * Real.exp (-(t ^ 2) / 2) : ℝ) := fun t ↦ mexicanHat_def t
  rw [integral_congr_ae (ae_of_all _ hpt)]
  exact_mod_cast integral_mexican_moment_zero

/-- First moment of the Mexican hat. GAPS 15.7(ii), Synopsis 15.8. -/
theorem integral_mexicanHat_one : ∫ t, t * mexicanHat t = 0 := by
  have hpt : ∀ t : ℝ, t * mexicanHat t =
      Complex.ofReal (t * (1 - t ^ 2) * Real.exp (-(t ^ 2) / 2)) := by
    intro t
    rw [mexicanHat_def, ← ofReal_mul]
    exact congrArg Complex.ofReal (by
      set E : ℝ := Real.exp (-(t ^ 2) / 2)
      ring)
  rw [integral_congr_ae (ae_of_all _ hpt)]
  exact_mod_cast integral_odd_mexican_moment

/-- Second moment of the Mexican hat. GAPS 15.7(ii), Synopsis 15.8. -/
theorem integral_mexicanHat_two :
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

/-- The complex Gaussian `e^{-t²/2}` is integrable. GAPS 15.7(ii), Synopsis 15.8. -/
private lemma integrable_ofReal_exp_neg_sq_div_two :
    Integrable fun s : ℝ ↦ (Real.exp (-(s ^ 2) / 2) : ℂ) := by
  refine (integrable_pow_mul_gaussian 0).mono' ?_ ?_
  · have hcont : Continuous fun s : ℝ ↦ (Real.exp (-(s ^ 2) / 2) : ℂ) := by fun_prop
    exact hcont.aestronglyMeasurable
  · refine ae_of_all _ fun s ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), pow_zero,
      one_mul]

/-- The first derivative of the Gaussian is integrable. GAPS 15.7(ii), Synopsis 15.8. -/
private lemma integrable_ofReal_neg_mul_exp_neg_sq_div_two :
    Integrable fun s : ℝ ↦ (↑(-s * Real.exp (-(s ^ 2) / 2)) : ℂ) := by
  refine (integrable_pow_mul_gaussian 1).abs.mono' ?_ ?_
  · have hcont : Continuous fun s : ℝ ↦ (↑(-s * Real.exp (-(s ^ 2) / 2)) : ℂ) := by
      fun_prop
    exact hcont.aestronglyMeasurable
  · refine ae_of_all _ fun s ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg (Real.exp_nonneg _), pow_one, abs_mul,
      abs_of_nonneg (Real.exp_nonneg _)]

/-- The second derivative of the Gaussian is integrable. GAPS 15.7(ii), Synopsis 15.8. -/
private lemma integrable_ofReal_sq_sub_one_mul_exp_neg_sq_div_two :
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

/-- The Mexican hat is integrable. GAPS 15.7(ii), Synopsis 15.8. -/
theorem integrable_mexicanHat : Integrable mexicanHat := by
  refine integrable_ofReal_sq_sub_one_mul_exp_neg_sq_div_two.neg.congr (ae_of_all _ fun t ↦ ?_)
  dsimp
  rw [mexicanHat_def, ← Complex.ofReal_neg]
  exact congrArg Complex.ofReal (by
    set E : ℝ := Real.exp (-(t ^ 2) / 2)
    ring)

/-- Fourier transform of `e^{-t²/2}`. GAPS 15.7(ii), Synopsis 15.8. -/
private lemma fourier_ofReal_exp_neg_sq_div_two (ξ : ℝ) :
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

/-- `(2πξ)²` commutes with the cast to `ℂ`. GAPS 15.7(ii), Synopsis 15.8. -/
private lemma ofReal_sq_two_pi_mul (ξ : ℝ) :
    (2 * π * (ξ : ℂ)) ^ 2 = Complex.ofReal ((2 * π * ξ) ^ 2) := by
  have htwo : (2 : ℂ) = Complex.ofReal (2 : ℝ) := by norm_num
  rw [htwo, ← ofReal_mul, ← ofReal_mul, ← ofReal_pow]

/-- Fourier transform of the Mexican hat. GAPS 15.7(ii), Synopsis 15.8. -/
theorem fourier_mexicanHat (ξ : ℝ) :
    𝓕 mexicanHat ξ =
      (Real.sqrt (2 * π) * (2 * π * ξ) ^ 2 * Real.exp (-2 * π ^ 2 * ξ ^ 2) : ℝ) := by
  set g : ℝ → ℂ := fun s ↦ (Real.exp (-(s ^ 2) / 2) : ℂ)
  have hfun : mexicanHat = -iteratedDeriv 2 g := funext mexicanHat_eq_neg_iteratedDeriv
  have hderiv : deriv g = fun s ↦ ↑(-s * Real.exp (-(s ^ 2) / 2)) := by
    ext s
    exact (hasDerivAt_ofReal_exp_neg_sq_div_two s).deriv
  have hd1 : Differentiable ℝ g := fun s ↦ (hasDerivAt_ofReal_exp_neg_sq_div_two s).differentiableAt
  have hint1 : Integrable (deriv g) := by
    rw [hderiv]
    exact integrable_ofReal_neg_mul_exp_neg_sq_div_two
  have hF1 := Real.fourier_deriv integrable_ofReal_exp_neg_sq_div_two hd1 hint1
  have hd2 : Differentiable ℝ (deriv g) := by
    rw [hderiv]
    exact fun s ↦ (hasDerivAt_ofReal_neg_mul_exp_neg_sq_div_two s).differentiableAt
  have hdt : deriv (deriv g) =
      fun s ↦ Complex.ofReal ((s ^ 2 - 1) * Real.exp (-(s ^ 2) / 2)) := by
    ext s
    rw [hderiv]
    exact (hasDerivAt_ofReal_neg_mul_exp_neg_sq_div_two s).deriv
  have hint2 : Integrable (deriv (deriv g)) := by
    rw [hdt]
    exact integrable_ofReal_sq_sub_one_mul_exp_neg_sq_div_two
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
  rw [fourier_ofReal_exp_neg_sq_div_two]
  set z : ℂ := ↑(Real.sqrt (2 * π) * Real.exp (-2 * π ^ 2 * ξ ^ 2))
  have hassoc : (2 * π * I * (ξ : ℂ)) * ((2 * π * I * (ξ : ℂ)) * z) =
      ((2 * π * (ξ : ℂ)) ^ 2 * I ^ 2) * z := by ring
  rw [hassoc, I_sq]
  have hneg : -((2 * π * (ξ : ℂ)) ^ 2 * (-1) * z) = (2 * π * (ξ : ℂ)) ^ 2 * z := by ring
  rw [hneg, ofReal_sq_two_pi_mul, ← ofReal_mul]
  congr 1
  set E : ℝ := Real.exp (-2 * π ^ 2 * ξ ^ 2)
  ring

/-- Squared modulus of the Mexican-hat transform, divided by `|ξ|`. GAPS 15.7(ii), Synopsis 15.8. -/
private lemma sq_abs_fourier_mexicanHat_div (ξ : ℝ) :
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

/-- `∫_0^∞ v³ e^{-v²} dv = 1/2`, from Mathlib's `integral_rpow_mul_exp_neg_mul_rpow`.
GAPS 15.7(ii), Synopsis 15.8. -/
private lemma integral_Ioi_pow_three_gaussian :
    ∫ v in Set.Ioi (0 : ℝ), v ^ 3 * Real.exp (-v ^ 2) = 1 / 2 := by
  have h := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 3) (b := 1) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num [Real.Gamma_two] at h
  rw [← h]

/-- `∫ |v|³ e^{-v²} dv = 1`. GAPS 15.7(ii), Synopsis 15.8. -/
private lemma integral_abs_pow_three_gaussian :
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

/-- The Mexican-hat admissibility density is integrable. GAPS 15.7(ii), Synopsis 15.8. -/
private lemma integrable_mexicanHat_admissibility_integrand :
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

/-- The constant in the Mexican-hat admissibility integral. GAPS 15.7(ii), Synopsis 15.8. -/
private lemma integral_mexicanHat_admissibility_integrand :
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

/-- Pointwise bridge from the enorm quotient to the real Mexican-hat density. GAPS 15.7(ii),
Synopsis 15.8. -/
private lemma eNorm_sq_div_fourier_mexican (ξ : ℝ) :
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
      ← ENNReal.ofReal_div_of_pos (abs_pos.mpr hξ), sq_abs_fourier_mexicanHat_div]

/-- The admissibility constant of the Mexican hat wavelet is `C_ψ = 2π`. The other properties
are `mexicanHat_eq_neg_iteratedDeriv`, `integral_mexicanHat_zero`, `integral_mexicanHat_one`,
`integral_mexicanHat_two` and `fourier_mexicanHat`. GAPS 15.7(ii), Synopsis 15.8;
Debnath–Bhatta, §19.5, Exercise 2(b), p. 612. -/
theorem waveletAdmissibility_mexicanHat (h : MemLp mexicanHat 2) :
    waveletAdmissibility (h.toLp mexicanHat) = ENNReal.ofReal (2 * π) := by
  rw [waveletAdmissibility_toLp_eq_lintegral integrable_mexicanHat h,
    lintegral_congr eNorm_sq_div_fourier_mexican,
    ← ofReal_integral_eq_lintegral_ofReal integrable_mexicanHat_admissibility_integrand
      (ae_of_all _ fun _ ↦ by positivity), integral_mexicanHat_admissibility_integrand]

/-- Pointwise norm of the Morlet function. GAPS 15.7(iii), Synopsis 15.9. -/
theorem norm_morlet (ω₀ t : ℝ) : ‖morlet ω₀ t‖ = Real.exp (-(t ^ 2) / 2) := by
  rw [morlet_def, norm_exp]
  congr 1
  simp only [sub_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, div_ofNat_re, pow_two, neg_div,
    zero_mul, mul_zero, sub_zero, zero_sub]

/-- The Morlet function is integrable. GAPS 15.7(iii), Synopsis 15.9. -/
theorem integrable_morlet (ω₀ : ℝ) : Integrable (morlet ω₀) := by
  refine (integrable_exp_neg_mul_sq (b := 1 / 2) (by positivity)).mono' ?_ ?_
  · unfold morlet
    fun_prop
  · refine ae_of_all _ fun t ↦ ?_
    rw [norm_morlet]
    have hexp : -(t ^ 2) / 2 = -(1 / 2) * t ^ 2 := by ring
    rw [hexp]

/-- Gaussian evaluation of the Morlet integral. GAPS 15.7(iii), Synopsis 15.9. -/
theorem integral_morlet (ω₀ : ℝ) :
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

/-- The Morlet integral does not vanish. GAPS 15.7(iii), Synopsis 15.9. -/
theorem integral_morlet_ne_zero (ω₀ : ℝ) : ∫ t, morlet ω₀ t ≠ 0 := by
  rw [integral_morlet]
  refine mul_ne_zero ?_ (exp_ne_zero _)
  rw [cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num : (1 / 2 : ℂ) ≠ 0)]
  exact div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (by norm_num)

/-- The Morlet function is not admissible: `𝓕 ψ (0) = √(2π) e^{-ω₀²/2} ≠ 0`, so `C_ψ = ∞`.
GAPS 15.7(iii), Synopsis 15.9; Debnath–Bhatta, §19.5, Exercise 2(c), p. 613. -/
theorem waveletAdmissibility_morlet (ω₀ : ℝ) (h : MemLp (morlet ω₀) 2) :
    waveletAdmissibility (h.toLp (morlet ω₀)) = ⊤ := by
  by_contra hlt
  have hadm : waveletAdmissibility (h.toLp (morlet ω₀)) < ⊤ := lt_of_le_of_ne le_top hlt
  exact integral_morlet_ne_zero ω₀
    (integral_eq_zero_of_waveletAdmissibility_lt_top (integrable_morlet ω₀) h hadm)

/-- Norm of the Gaussian factor `e^{-t²/2}`. GAPS 15.7(iii), Synopsis 15.9. -/
private lemma norm_exp_neg_sq_div_two (t : ℝ) :
    ‖exp (-(t : ℂ) ^ 2 / 2)‖ = Real.exp (-(t ^ 2) / 2) := by
  rw [norm_exp]
  congr 1
  simp only [neg_re, div_ofNat_re, ofReal_re, ofReal_im, pow_two, mul_re, mul_zero, sub_zero]

/-- The Gaussian `e^{-t²/2}` is integrable as a complex function. GAPS 15.7(iii), Synopsis 15.9. -/
private lemma integrable_exp_neg_sq_div_two : Integrable fun t : ℝ ↦ exp (-(t : ℂ) ^ 2 / 2) := by
  refine (integrable_exp_neg_mul_sq (b := 1 / 2) (by positivity)).mono' ?_ ?_
  · have hcont : Continuous fun t : ℝ ↦ exp (-(t : ℂ) ^ 2 / 2) := by fun_prop
    exact hcont.aestronglyMeasurable
  · refine ae_of_all _ fun t ↦ ?_
    rw [norm_exp_neg_sq_div_two]
    have hexp : -(t ^ 2) / 2 = -(1 / 2) * t ^ 2 := by ring
    rw [hexp]

/-- Gaussian integral of `e^{-t²/2}`. GAPS 15.7(iii), Synopsis 15.9. -/
private lemma integral_exp_neg_sq_div_two :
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
GAPS 15.7(iii), Synopsis 15.9. -/
theorem morletCorrected_eq_sub (ω₀ t : ℝ) :
    morletCorrected ω₀ t =
      morlet ω₀ t - exp (-(ω₀ : ℂ) ^ 2 / 2) * exp (-(t : ℂ) ^ 2 / 2) := by
  rw [morletCorrected_def, morlet_def, sub_mul, ← exp_add]
  refine congrArg (fun z ↦ z - exp (-(ω₀ : ℂ) ^ 2 / 2) * exp (-(t : ℂ) ^ 2 / 2)) ?_
  refine congrArg exp ?_
  ring

/-- The corrected Morlet wavelet has integral zero. GAPS 15.7(iii), Synopsis 15.9. -/
theorem integral_morletCorrected (ω₀ : ℝ) : ∫ t, morletCorrected ω₀ t = 0 := by
  simp_rw [morletCorrected_eq_sub]
  have hsub := integral_sub (integrable_morlet ω₀)
    (integrable_exp_neg_sq_div_two.const_mul (exp (-(ω₀ : ℂ) ^ 2 / 2)))
  rw [integral_const_mul] at hsub
  rw [hsub, integral_morlet, integral_exp_neg_sq_div_two]
  have hexp : -(ω₀ : ℂ) ^ 2 / (4 * (1 / 2 : ℂ)) = -(ω₀ : ℂ) ^ 2 / 2 := by ring
  rw [hexp]
  ring

/-- The corrected Morlet wavelet is integrable. GAPS 15.7(iii), Synopsis 15.9. -/
theorem integrable_morletCorrected (ω₀ : ℝ) : Integrable (morletCorrected ω₀) := by
  exact ((integrable_morlet ω₀).sub (integrable_exp_neg_sq_div_two.const_mul
    (exp (-(ω₀ : ℂ) ^ 2 / 2)))).congr
    (ae_of_all _ fun t ↦ (morletCorrected_eq_sub ω₀ t).symm)

/-- The first moment of the corrected Morlet wavelet is integrable. GAPS 15.7(iii), Synopsis 15.9.
-/
theorem integrable_mul_morletCorrected (ω₀ : ℝ) :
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

/-- The corrected Morlet wavelet vanishes if and only if `ω₀ = 0`. GAPS 15.7(iii), Synopsis 15.9. -/
theorem morletCorrected_ne_zero_iff (ω₀ : ℝ) : morletCorrected ω₀ ≠ 0 ↔ ω₀ ≠ 0 := by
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

/-- The corrected Morlet wavelet is admissible: `C_ψ < ∞`. Mean zero is
`integral_morletCorrected` and nontriviality is `morletCorrected_ne_zero_iff`. GAPS 15.7(iii),
Synopsis 15.9; Debnath–Bhatta, §19.5, Exercise 2(c), p. 613. -/
theorem waveletAdmissibility_morletCorrected_lt_top (ω₀ : ℝ)
    (h : MemLp (morletCorrected ω₀) 2) :
    waveletAdmissibility (h.toLp (morletCorrected ω₀)) < ⊤ :=
  waveletAdmissibility_lt_top_of_integral_eq_zero (integrable_morletCorrected ω₀) h
    (integrable_mul_morletCorrected ω₀) (integral_morletCorrected ω₀)

end SFIT.Wavelet
