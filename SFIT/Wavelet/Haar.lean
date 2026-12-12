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
# The Haar wavelet

Synopsis 15.7; GAPS entry 15.7(i). The integral is `0`, the `L²` norm is `1`, and the
admissibility constant is `2 log 2`. Debnath–Bhatta, Example 10.3.1, p. 518.

The general admissibility and covariance lemmas are in `SFIT.Wavelet.Elementary`.
-/

public noncomputable section

open MeasureTheory Complex Filter Set
open scoped ENNReal FourierTransform Real InnerProductSpace Topology

namespace SFIT.Wavelet

/-- The Haar wavelet is integrable. Synopsis 15.7; GAPS entry 15.7(i). -/
lemma integrable_haarWavelet : Integrable haarWavelet := by
  have hmeas : MeasurableSet (Set.Ico (0 : ℝ) (1 / 2)) := measurableSet_Ico
  have hmeas' : MeasurableSet (Set.Ico (1 / 2 : ℝ) 1) := measurableSet_Ico
  have hs : volume (Set.Ico (0 : ℝ) (1 / 2)) ≠ ∞ := by
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  have hs' : volume (Set.Ico (1 / 2 : ℝ) 1) ≠ ∞ := by
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  have h1 : Integrable ((Set.Ico (0 : ℝ) (1 / 2)).indicator (1 : ℝ → ℂ)) :=
    (integrable_indicator_iff hmeas).2 (integrableOn_const (hs := hs))
  have h2 : Integrable ((Set.Ico (1 / 2 : ℝ) 1).indicator (1 : ℝ → ℂ)) :=
    (integrable_indicator_iff hmeas').2 (integrableOn_const (hs := hs'))
  have hfun : haarWavelet = (Set.Ico (0 : ℝ) (1 / 2)).indicator (1 : ℝ → ℂ) -
      (Set.Ico (1 / 2 : ℝ) 1).indicator (1 : ℝ → ℂ) := by
    ext t
    rw [haarWavelet_def]
    rfl
  rw [hfun]
  exact h1.sub h2

/-- The Haar wavelet has integral zero. Synopsis 15.7; GAPS entry 15.7(i). -/
lemma integral_haarWavelet : ∫ t, haarWavelet t = 0 := by
  have hmeas : MeasurableSet (Set.Ico (0 : ℝ) (1 / 2)) := measurableSet_Ico
  have hmeas' : MeasurableSet (Set.Ico (1 / 2 : ℝ) 1) := measurableSet_Ico
  have hs : volume (Set.Ico (0 : ℝ) (1 / 2)) ≠ ∞ := by
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  have hs' : volume (Set.Ico (1 / 2 : ℝ) 1) ≠ ∞ := by
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  have h1 : Integrable ((Set.Ico (0 : ℝ) (1 / 2)).indicator (1 : ℝ → ℂ)) :=
    (integrable_indicator_iff hmeas).2 (integrableOn_const (hs := hs))
  have h2 : Integrable ((Set.Ico (1 / 2 : ℝ) 1).indicator (1 : ℝ → ℂ)) :=
    (integrable_indicator_iff hmeas').2 (integrableOn_const (hs := hs'))
  have hfun : haarWavelet = (Set.Ico (0 : ℝ) (1 / 2)).indicator (1 : ℝ → ℂ) -
      (Set.Ico (1 / 2 : ℝ) 1).indicator (1 : ℝ → ℂ) := by
    ext t
    rw [haarWavelet_def]
    rfl
  have hind (s : Set ℝ) (hs : MeasurableSet s) :
      ∫ t, s.indicator (1 : ℝ → ℂ) t = volume.real s • (1 : ℂ) := by
    have hfun' : s.indicator (1 : ℝ → ℂ) = s.indicator (fun _ : ℝ ↦ (1 : ℂ)) := by
      ext t
      by_cases ht : t ∈ s
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Pi.one_apply]
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
    rw [hfun']
    exact integral_indicator_const (1 : ℂ) hs
  rw [hfun, integral_sub' h1 h2, hind _ hmeas, hind _ hmeas',
    Real.volume_real_Ico_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
    Real.volume_real_Ico_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  have h1v : (1 / 2 - 0 : ℝ) = 1 / 2 := by norm_num
  have h2v : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [h1v, h2v, sub_self]

/-- Squared enorm of the Haar wavelet is the indicator of `[0, 1)`. Synopsis 15.7; GAPS entry
15.7(i). -/
lemma enorm_sq_haarWavelet (t : ℝ) :
    ‖haarWavelet t‖ₑ ^ 2 = (Set.Ico (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) t := by
  rw [haarWavelet_def]
  by_cases h1 : t ∈ Set.Ico (0 : ℝ) (1 / 2)
  · have h2 : t ∉ Set.Ico (1 / 2 : ℝ) 1 := by
      intro ht
      exact lt_irrefl (1 / 2 : ℝ) (lt_of_le_of_lt ht.1 h1.2)
    have hm : t ∈ Set.Ico (0 : ℝ) 1 := ⟨h1.1, h1.2.trans (by norm_num)⟩
    rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, sub_zero,
      Set.indicator_of_mem hm]
    simp
  · by_cases h2 : t ∈ Set.Ico (1 / 2 : ℝ) 1
    · have hm : t ∈ Set.Ico (0 : ℝ) 1 := ⟨le_trans (by norm_num) h2.1, h2.2⟩
      rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_sub,
        Set.indicator_of_mem hm]
      simp
    · have hm : t ∉ Set.Ico (0 : ℝ) 1 := by
        intro ht
        exact h2 ⟨le_of_not_gt fun hlt ↦ h1 ⟨ht.1, hlt⟩, ht.2⟩
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, sub_zero,
        Set.indicator_of_notMem hm]
      simp

/-- The Haar wavelet has `L²` norm one. Synopsis 15.7; GAPS entry 15.7(i). -/
lemma eLpNorm_haarWavelet : eLpNorm haarWavelet 2 volume = 1 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) (by simp)
    integrable_haarWavelet.aestronglyMeasurable]
  have hpt : ∀ t, ‖haarWavelet t‖ₑ ^ ENNReal.toReal 2 =
      (Set.Ico (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) t := by
    intro t
    rw [show ENNReal.toReal 2 = (2 : ℝ) by norm_num, ENNReal.rpow_two]
    exact enorm_sq_haarWavelet t
  rw [lintegral_congr hpt, lintegral_indicator_const measurableSet_Ico, Real.volume_Ico]
  simp [sub_zero, ENNReal.ofReal_one, ENNReal.toReal_ofNat, ENNReal.one_rpow]

/-- Integral of a complex exponential on a half-open interval. Synopsis 15.7; GAPS entry 15.7(i). -/
lemma integral_exp_linear_Ico {a b : ℝ} {c : ℂ} (hab : a ≤ b) (hc : c ≠ 0) :
    ∫ t in Set.Ico a b, exp (c * t) = (exp (c * b) - exp (c * a)) / c := by
  rw [setIntegral_congr_set (Ico_ae_eq_Ioc : Set.Ico a b =ᵐ[volume] Set.Ioc a b),
    ← intervalIntegral.integral_of_le hab]
  exact integral_exp_mul_complex hc

/-- The modulated Haar wavelet is a difference of exponential indicators. Synopsis 15.7; GAPS
entry 15.7(i). -/
lemma haarKernel_eq_indicator_sub (c : ℂ) (t : ℝ) :
    exp (c * t) • haarWavelet t =
      (Set.Ico (0 : ℝ) (1 / 2)).indicator (fun s : ℝ ↦ exp (c * s)) t -
        (Set.Ico (1 / 2 : ℝ) 1).indicator (fun s : ℝ ↦ exp (c * s)) t := by
  rw [haarWavelet_def, smul_sub]
  have hind {s : Set ℝ} (h : t ∈ s) : exp (c * t) • s.indicator (1 : ℝ → ℂ) t =
      s.indicator (fun u : ℝ ↦ exp (c * u)) t := by
    rw [Set.indicator_of_mem h, Set.indicator_of_mem h, smul_eq_mul, Pi.one_apply, mul_one]
  have hout {s : Set ℝ} (h : t ∉ s) : exp (c * t) • s.indicator (1 : ℝ → ℂ) t =
      s.indicator (fun u : ℝ ↦ exp (c * u)) t := by
    rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, smul_eq_mul, mul_zero]
  rcases em (t ∈ Set.Ico (0 : ℝ) (1 / 2)) with h1 | h1 <;>
    rcases em (t ∈ Set.Ico (1 / 2 : ℝ) 1) with h2 | h2
  · rw [hind h1, hind h2]
  · rw [hind h1, hout h2]
  · rw [hout h1, hind h2]
  · rw [hout h1, hout h2]

/-- Closed form of the Haar Fourier integral for `ξ ≠ 0`. Synopsis 15.7; GAPS entry 15.7(i). -/
lemma fourier_haarWavelet_ne_zero {ξ : ℝ} (hξ : ξ ≠ 0) :
    𝓕 haarWavelet ξ =
      (2 * exp ((↑(-2 * π * ξ) * I) / 2) - 1 - exp (↑(-2 * π * ξ) * I)) /
        (↑(-2 * π * ξ) * I) := by
  set c : ℂ := ↑(-2 * π * ξ) * I
  have hc : c ≠ 0 := by
    intro h0
    rcases mul_eq_zero.mp h0 with h | h
    · have hreal : (-2 : ℝ) * π * ξ = 0 := by exact_mod_cast h
      rcases mul_eq_zero.mp hreal with hprod | hξ0
      · rcases mul_eq_zero.mp hprod with h2 | hπ
        · exact absurd h2 (by norm_num)
        · exact absurd hπ Real.pi_ne_zero
      · exact hξ hξ0
    · exact absurd h I_ne_zero
  have hker : ∀ t, exp (↑(-2 * π * t * ξ) * I) = exp (c * t) := by
    intro t
    congr 1
    have : (-2 * π * t * ξ : ℝ) = (-2 * π * ξ) * t := by ring
    rw [this, Complex.ofReal_mul]
    ring
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hker' : (fun t : ℝ ↦ exp (↑(-2 * π * t * ξ) * I) • haarWavelet t) =
      fun t : ℝ ↦ exp (c * t) • haarWavelet t := by
    funext t
    rw [hker t]
  rw [hker']
  have hfun : (fun t : ℝ ↦ exp (c * t) • haarWavelet t) =
      (Set.Ico (0 : ℝ) (1 / 2)).indicator (fun t : ℝ ↦ exp (c * t)) -
        (Set.Ico (1 / 2 : ℝ) 1).indicator (fun t : ℝ ↦ exp (c * t)) := by
    ext t
    exact haarKernel_eq_indicator_sub c t
  have hexp : Continuous fun t : ℝ ↦ exp (c * t) := by fun_prop
  have hint (a b : ℝ) : Integrable ((Set.Ico a b).indicator (fun t ↦ exp (c * t))) := by
    rw [integrable_indicator_iff measurableSet_Ico]
    exact hexp.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  rw [hfun, integral_sub' (hint 0 (1 / 2)) (hint (1 / 2) 1),
    integral_indicator measurableSet_Ico, integral_indicator measurableSet_Ico,
    integral_exp_linear_Ico (by norm_num : (0 : ℝ) ≤ 1 / 2) hc,
    integral_exp_linear_Ico (by norm_num : (1 / 2 : ℝ) ≤ 1) hc,
    Complex.ofReal_zero, mul_zero, exp_zero, Complex.ofReal_one, mul_one]
  have hh : c * (1 / 2 : ℝ) = c / 2 := by
    have hhalf : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by norm_num
    rw [hhalf]
    ring
  rw [hh]
  ring

/-- Squared distance from `1` to the phase factor of the Haar transform. Synopsis 15.7; GAPS entry
15.7(i). -/
lemma norm_sq_haarPhase (ξ : ℝ) :
    ‖exp ((↑(-2 * π * ξ) * I) / 2) - 1‖ ^ 2 = 4 * Real.sin (π * ξ / 2) ^ 2 := by
  have hc2 : (↑(-2 * π * ξ) * I) / 2 = ↑(-π * ξ) * I := by
    have hdiv : (-2 * π * ξ : ℝ) / 2 = -π * ξ := by ring
    rw [show (↑(-2 * π * ξ) * I) / 2 = (↑(-2 * π * ξ) / 2) * I by ring,
      ← Complex.ofReal_ofNat, ← Complex.ofReal_div, hdiv]
  have hz : exp ((↑(-2 * π * ξ) * I) / 2) =
      ↑(Real.cos (π * ξ)) + ↑(-Real.sin (π * ξ)) * I := by
    rw [hc2, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    have hneg : (-π * ξ : ℝ) = -(π * ξ) := by ring
    rw [hneg, Real.cos_neg, Real.sin_neg]
  have hz1 : exp ((↑(-2 * π * ξ) * I) / 2) - 1 =
      ↑(Real.cos (π * ξ) - 1) + ↑(-Real.sin (π * ξ)) * I := by
    rw [hz, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [hz1, norm_add_mul_I, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  have hsum : (Real.cos (π * ξ) - 1) ^ 2 + (-Real.sin (π * ξ)) ^ 2 =
      2 - 2 * Real.cos (π * ξ) := by
    rw [neg_sq, Real.sin_sq]
    ring
  have hcos : Real.cos (π * ξ) = 1 - 2 * Real.sin (π * ξ / 2) ^ 2 := by
    have hmul : (π * ξ : ℝ) = 2 * (π * ξ / 2) := by ring
    conv_lhs => rw [hmul]
    exact Real.cos_two_mul_eq_one_sub (π * ξ / 2)
  rw [hsum, hcos]
  ring

/-- Norm of the Haar Fourier transform. Synopsis 15.7; GAPS entry 15.7(i). -/
lemma norm_fourier_haarWavelet (ξ : ℝ) :
    ‖𝓕 haarWavelet ξ‖ = 2 * Real.sin (π * ξ / 2) ^ 2 / (π * |ξ|) := by
  by_cases hξ : ξ = 0
  · rw [hξ, fourier_zero_eq_integral, integral_haarWavelet]
    simp [Real.sin_zero, mul_zero, zero_div]
  · set c : ℂ := ↑(-2 * π * ξ) * I
    set z : ℂ := exp (c / 2) with hz
    have hexp : exp c = z ^ 2 := by
      have hcadd : c = c / 2 + c / 2 := by ring
      rw [hcadd, Complex.exp_add, ← pow_two, hz]
    rw [fourier_haarWavelet_ne_zero hξ]
    have hnum : 2 * z - 1 - exp c = -(z - 1) ^ 2 := by
      rw [hexp]
      ring
    have hcnorm : ‖c‖ = 2 * π * |ξ| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
    rw [hnum, norm_div, norm_neg, norm_pow, norm_sq_haarPhase, hcnorm]
    field_simp
    ring

/-- `cos(2u) - cos(4u) = 6 sin² u - 8 sin⁴ u`. Synopsis 15.7; GAPS entry 15.7(i). -/
lemma cos_two_sub_cos_four (u : ℝ) :
    Real.cos (2 * u) - Real.cos (4 * u) = 6 * Real.sin u ^ 2 - 8 * Real.sin u ^ 4 := by
  have h2 : Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 := by
    simpa [mul_comm] using Real.cos_two_mul_eq_one_sub u
  have h4 : Real.cos (4 * u) = 1 - 2 * Real.sin (2 * u) ^ 2 := by
    have hmul : (4 : ℝ) * u = 2 * (2 * u) := by ring
    rw [hmul]
    exact Real.cos_two_mul_eq_one_sub (2 * u)
  rw [h2, h4, Real.sin_two_mul]
  have hsq : (2 * Real.sin u * Real.cos u) ^ 2 =
      4 * Real.sin u ^ 2 * Real.cos u ^ 2 := by ring
  rw [hsq, Real.cos_sq']
  ring

/-- Derivative of `-1 / (2 u²)`. Synopsis 15.7; GAPS entry 15.7(i). -/
lemma hasDerivAt_neg_one_div_two_sq {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun u ↦ -1 / (2 * u ^ 2)) (1 / x ^ 3) x := by
  have hpow : HasDerivAt (fun u ↦ u ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hinv : HasDerivAt (fun u ↦ (u ^ 2)⁻¹) (-(2 * x) / (x ^ 2) ^ 2) x :=
    hpow.inv (pow_ne_zero 2 hx)
  have hmul : HasDerivAt (fun u ↦ -(1 / 2) * (u ^ 2)⁻¹)
      (-(1 / 2) * (-(2 * x) / (x ^ 2) ^ 2)) x := hinv.const_mul (-(1 / 2))
  have hfun : (fun u : ℝ ↦ -(1 / 2) * (u ^ 2)⁻¹) = fun u : ℝ ↦ -1 / (2 * u ^ 2) := by
    refine funext fun u ↦ ?_
    ring
  have hder : -(1 / 2) * (-(2 * x) / (x ^ 2) ^ 2) = 1 / x ^ 3 := by
    field_simp [hx]
  rw [hfun] at hmul
  exact hmul.congr_deriv hder

/-- Derivative of `-u⁻¹`. Synopsis 15.7; GAPS entry 15.7(i). -/
lemma hasDerivAt_neg_inv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun u ↦ -u⁻¹) ((x ^ 2)⁻¹) x := by
  refine (hasDerivAt_inv hx).neg.congr_deriv ?_
  ring

/-- Derivative of `sin³ · cos`. Synopsis 15.7; GAPS entry 15.7(i). -/
lemma hasDerivAt_sin_pow_three_cos (x : ℝ) :
    HasDerivAt (fun u ↦ Real.sin u ^ 3 * Real.cos u)
      (3 * Real.sin x ^ 2 - 4 * Real.sin x ^ 4) x := by
  refine (((Real.hasDerivAt_sin x).pow 3).mul (Real.hasDerivAt_cos x)).congr_deriv ?_
  have hsub : (3 - 1 : ℕ) = 2 := by norm_num
  rw [hsub, Pi.pow_apply]
  calc
    (3 : ℝ) * Real.sin x ^ 2 * Real.cos x * Real.cos x + Real.sin x ^ 3 * -Real.sin x =
        (3 : ℝ) * Real.sin x ^ 2 * (Real.cos x * Real.cos x) - Real.sin x ^ 4 := by ring
    _ = (3 : ℝ) * Real.sin x ^ 2 * (1 - Real.sin x ^ 2) - Real.sin x ^ 4 := by
      rw [← pow_two, Real.cos_sq']
    _ = 3 * Real.sin x ^ 2 - 4 * Real.sin x ^ 4 := by ring

/-- `1 / uⁿ` is interval integrable on an interval bounded away from zero. Synopsis 15.7; GAPS
entry 15.7(i). -/
lemma intervalIntegrable_inv_pow {ε R : ℝ} (hε : 0 < ε) (hR : ε ≤ R) (n : ℕ) :
    IntervalIntegrable (fun u : ℝ ↦ 1 / u ^ n) volume ε R := by
  refine ContinuousOn.intervalIntegrable ?_
  refine (continuousOn_const.div (continuousOn_id.pow n) ?_)
  intro u hu
  rw [Set.uIcc_of_le hR] at hu
  exact pow_ne_zero n (lt_of_lt_of_le hε hu.1).ne'

/-- First integration by parts for `sin⁴ / u³`. Synopsis 15.7; GAPS entry 15.7(i). -/
lemma integral_sin_pow_four_step₁ {ε R : ℝ} (hε : 0 < ε) (hR : ε ≤ R) :
    ∫ u in ε..R, Real.sin u ^ 4 / u ^ 3 =
      Real.sin ε ^ 4 / (2 * ε ^ 2) - Real.sin R ^ 4 / (2 * R ^ 2) +
        2 * ∫ u in ε..R, Real.sin u ^ 3 * Real.cos u / u ^ 2 := by
  have hnz : ∀ u ∈ Set.uIcc ε R, u ≠ 0 := by
    intro u hu
    rw [Set.uIcc_of_le hR] at hu
    exact (lt_of_lt_of_le hε hu.1).ne'
  have hu : ∀ u ∈ Set.uIcc ε R, HasDerivAt (fun t ↦ Real.sin t ^ 4)
      (4 * Real.sin u ^ 3 * Real.cos u) u := by
    intro u _
    have hder := (Real.hasDerivAt_sin u).pow 4
    have hfun : (fun t ↦ Real.sin t ^ 4) =ᶠ[𝓝 u] Real.sin ^ 4 :=
      EventuallyEq.of_eq (funext fun t ↦ (Pi.pow_apply Real.sin 4 t).symm)
    exact (hder.congr_of_eventuallyEq hfun).congr_deriv (by
      simp only [show (4 : ℕ) - 1 = 3 by norm_num]
      norm_num)
  have hv : ∀ u ∈ Set.uIcc ε R,
      HasDerivAt (fun t ↦ -1 / (2 * t ^ 2)) (1 / u ^ 3) u :=
    fun u hu ↦ hasDerivAt_neg_one_div_two_sq (hnz u hu)
  have hu' : IntervalIntegrable (fun u ↦ 4 * Real.sin u ^ 3 * Real.cos u) volume ε R :=
    (by fun_prop : Continuous fun u ↦ 4 * Real.sin u ^ 3 * Real.cos u).intervalIntegrable _ _
  have hv' : IntervalIntegrable (fun u ↦ 1 / u ^ 3) volume ε R :=
    intervalIntegrable_inv_pow hε hR 3
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  rw [show (∫ u in ε..R, Real.sin u ^ 4 / u ^ 3) =
      ∫ u in ε..R, Real.sin u ^ 4 * (1 / u ^ 3) by
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        ring]
  rw [h]
  have hsub : ∫ u in ε..R, (4 * Real.sin u ^ 3 * Real.cos u) * (-1 / (2 * u ^ 2)) =
      -(2 * ∫ u in ε..R, Real.sin u ^ 3 * Real.cos u / u ^ 2) := by
    have hcong : ∫ u in ε..R, (4 * Real.sin u ^ 3 * Real.cos u) * (-1 / (2 * u ^ 2)) =
        ∫ u in ε..R, -(2 * (Real.sin u ^ 3 * Real.cos u / u ^ 2)) := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      ring
    rw [hcong, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  rw [hsub]
  ring

/-- Second integration by parts for `sin³ cos / u²`. Synopsis 15.7; GAPS entry 15.7(i). -/
lemma integral_sin_pow_three_step₂ {ε R : ℝ} (hε : 0 < ε) (hR : ε ≤ R) :
    ∫ u in ε..R, Real.sin u ^ 3 * Real.cos u / u ^ 2 =
      Real.sin ε ^ 3 * Real.cos ε / ε - Real.sin R ^ 3 * Real.cos R / R +
        ∫ u in ε..R, (3 * Real.sin u ^ 2 - 4 * Real.sin u ^ 4) / u := by
  have hnz : ∀ u ∈ Set.uIcc ε R, u ≠ 0 := by
    intro u hu
    rw [Set.uIcc_of_le hR] at hu
    exact (lt_of_lt_of_le hε hu.1).ne'
  have hu : ∀ u ∈ Set.uIcc ε R, HasDerivAt (fun t ↦ Real.sin t ^ 3 * Real.cos t)
      (3 * Real.sin u ^ 2 - 4 * Real.sin u ^ 4) u :=
    fun u _ ↦ hasDerivAt_sin_pow_three_cos u
  have hv : ∀ u ∈ Set.uIcc ε R, HasDerivAt (fun t ↦ -t⁻¹) ((u ^ 2)⁻¹) u :=
    fun u hu ↦ hasDerivAt_neg_inv (hnz u hu)
  have hu' : IntervalIntegrable (fun u ↦ 3 * Real.sin u ^ 2 - 4 * Real.sin u ^ 4) volume ε R :=
    (by fun_prop : Continuous fun u ↦ 3 * Real.sin u ^ 2 - 4 * Real.sin u ^ 4).intervalIntegrable
      _ _
  have hv' : IntervalIntegrable (fun u ↦ (u ^ 2)⁻¹) volume ε R := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuousOn_id.pow 2).inv₀ ?_
    intro u hu
    exact pow_ne_zero 2 (hnz u hu)
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  rw [show (∫ u in ε..R, Real.sin u ^ 3 * Real.cos u / u ^ 2) =
      ∫ u in ε..R, (Real.sin u ^ 3 * Real.cos u) * (u ^ 2)⁻¹ by
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        ring]
  rw [h]
  have hsub : ∫ u in ε..R, (3 * Real.sin u ^ 2 - 4 * Real.sin u ^ 4) * (-u⁻¹) =
      -(∫ u in ε..R, (3 * Real.sin u ^ 2 - 4 * Real.sin u ^ 4) / u) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    ring
  rw [hsub]
  ring

/-- Two integrations by parts reduce `sin⁴ / u³` to a cosine difference. Synopsis 15.7; GAPS
entry 15.7(i). -/
lemma integral_sin_pow_four_ibp {ε R : ℝ} (hε : 0 < ε) (hR : ε ≤ R) :
    ∫ u in ε..R, Real.sin u ^ 4 / u ^ 3 =
      Real.sin ε ^ 4 / (2 * ε ^ 2) - Real.sin R ^ 4 / (2 * R ^ 2) +
        2 * (Real.sin ε ^ 3 * Real.cos ε / ε - Real.sin R ^ 3 * Real.cos R / R) +
        ∫ u in ε..R, (Real.cos (2 * u) - Real.cos (4 * u)) / u := by
  rw [integral_sin_pow_four_step₁ hε hR, integral_sin_pow_three_step₂ hε hR]
  have htrig : ∀ u, 2 * ((3 * Real.sin u ^ 2 - 4 * Real.sin u ^ 4) / u) =
      (Real.cos (2 * u) - Real.cos (4 * u)) / u := by
    intro u
    rw [cos_two_sub_cos_four]
    ring
  have hint : 2 * ∫ u in ε..R, (3 * Real.sin u ^ 2 - 4 * Real.sin u ^ 4) / u =
      ∫ u in ε..R, (Real.cos (2 * u) - Real.cos (4 * u)) / u := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ htrig u
  calc
      Real.sin ε ^ 4 / (2 * ε ^ 2) - Real.sin R ^ 4 / (2 * R ^ 2) +
          2 * (Real.sin ε ^ 3 * Real.cos ε / ε - Real.sin R ^ 3 * Real.cos R / R +
            ∫ u in ε..R, (3 * Real.sin u ^ 2 - 4 * Real.sin u ^ 4) / u) =
        Real.sin ε ^ 4 / (2 * ε ^ 2) - Real.sin R ^ 4 / (2 * R ^ 2) +
          2 * (Real.sin ε ^ 3 * Real.cos ε / ε - Real.sin R ^ 3 * Real.cos R / R) +
          2 * ∫ u in ε..R, (3 * Real.sin u ^ 2 - 4 * Real.sin u ^ 4) / u := by ring
    _ = Real.sin ε ^ 4 / (2 * ε ^ 2) - Real.sin R ^ 4 / (2 * R ^ 2) +
          2 * (Real.sin ε ^ 3 * Real.cos ε / ε - Real.sin R ^ 3 * Real.cos R / R) +
          ∫ u in ε..R, (Real.cos (2 * u) - Real.cos (4 * u)) / u := by rw [hint]

/-- `(cos(2u) - cos(4u)) / u` is an integral of `sin(u t)` for `u > 0`. Synopsis 15.7; GAPS entry
15.7(i). -/
lemma integral_cos_two_sub_four_div {ε R : ℝ} (hε : 0 < ε) (hR : ε ≤ R) :
    ∫ u in ε..R, (Real.cos (2 * u) - Real.cos (4 * u)) / u =
      ∫ t in (2 : ℝ)..4, (Real.cos (ε * t) - Real.cos (R * t)) / t := by
  have hpt : EqOn (fun u ↦ (Real.cos (2 * u) - Real.cos (4 * u)) / u)
      (fun u ↦ ∫ t in (2 : ℝ)..4, Real.sin (u * t)) (Set.uIcc ε R) := by
    intro u hu
    dsimp
    have hu0 : u ≠ 0 := by
      rw [Set.uIcc_of_le hR] at hu
      exact (lt_of_lt_of_le hε hu.1).ne'
    rw [intervalIntegral.integral_comp_mul_left (f := Real.sin) hu0, integral_sin, smul_eq_mul,
      mul_comm u 2, mul_comm u 4]
    ring
  rw [intervalIntegral.integral_congr hpt]
  have hint : IntegrableOn (Function.uncurry (fun u t : ℝ ↦ Real.sin (u * t)))
      (Set.uIoc ε R ×ˢ Set.uIoc (2 : ℝ) 4) := by
    have hcont : Continuous (Function.uncurry (fun u t : ℝ ↦ Real.sin (u * t))) := by fun_prop
    exact (hcont.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  rw [intervalIntegral_intervalIntegral_swap hint]
  refine intervalIntegral.integral_congr ?_
  intro t ht
  dsimp
  have ht0 : t ≠ 0 := by
    rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 4)] at ht
    exact (lt_of_lt_of_le (by norm_num) ht.1).ne'
  have hcomm : (fun u ↦ Real.sin (u * t)) = fun u ↦ Real.sin (t * u) := by
    ext u
    rw [mul_comm]
  rw [hcomm, intervalIntegral.integral_comp_mul_left (f := Real.sin) ht0, integral_sin,
    smul_eq_mul, mul_comm t ε, mul_comm t R]
  ring

/-- Split the parameter integral at `1`. Synopsis 15.7; GAPS entry 15.7(i). -/
lemma integral_cos_sub_split (ε R : ℝ) :
    ∫ t in (2 : ℝ)..4, (Real.cos (ε * t) - Real.cos (R * t)) / t =
      (∫ t in (2 : ℝ)..4, (Real.cos (ε * t) - 1) / t) + Real.log 2 -
        (∫ t in (2 : ℝ)..4, Real.cos (R * t) / t) := by
  have hle : (2 : ℝ) ≤ 4 := by norm_num
  have hpt : EqOn (fun t ↦ (Real.cos (ε * t) - Real.cos (R * t)) / t)
      (fun t ↦ (Real.cos (ε * t) - 1) / t + t⁻¹ - Real.cos (R * t) / t)
      (Set.uIcc (2 : ℝ) 4) := by
    intro t ht
    have ht0 : t ≠ 0 := by
      rw [Set.uIcc_of_le hle] at ht
      exact (lt_of_lt_of_le (by norm_num) ht.1).ne'
    field_simp [ht0]
    ring
  rw [intervalIntegral.integral_congr hpt]
  have hnz : ∀ t ∈ Set.uIcc (2 : ℝ) 4, t ≠ 0 := by
    intro t ht
    rw [Set.uIcc_of_le hle] at ht
    exact (lt_of_lt_of_le (by norm_num) ht.1).ne'
  have hA : IntervalIntegrable (fun t ↦ (Real.cos (ε * t) - 1) / t) volume 2 4 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ((by fun_prop : Continuous fun t ↦ Real.cos (ε * t) - 1).continuousOn.div
      continuousOn_id hnz)
  have hB : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 2 4 := by
    refine ContinuousOn.intervalIntegrable ?_
    exact continuousOn_id.inv₀ hnz
  have hC : IntervalIntegrable (fun t ↦ Real.cos (R * t) / t) volume 2 4 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ((by fun_prop : Continuous fun t ↦ Real.cos (R * t)).continuousOn.div
      continuousOn_id hnz)
  have hsub := intervalIntegral.integral_sub (hA.add hB) hC
  have hadd := intervalIntegral.integral_add hA hB
  have hinv := integral_inv_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 4)
  have h42 : (4 : ℝ) / 2 = 2 := by norm_num
  set A : ℝ := ∫ t in (2 : ℝ)..4, (Real.cos (ε * t) - 1) / t
  set B : ℝ := ∫ t in (2 : ℝ)..4, t⁻¹
  set C : ℝ := ∫ t in (2 : ℝ)..4, Real.cos (R * t) / t
  rw [hsub, hadd, hinv, h42]

/-- The boundary terms of the sine-power integration vanish at `0`. Synopsis 15.7; GAPS entry
15.7(i). -/
lemma tendsto_haarSinBoundary_nhdsGT :
    Tendsto (fun ε : ℝ ↦ Real.sin ε ^ 4 / (2 * ε ^ 2) +
      2 * (Real.sin ε ^ 3 * Real.cos ε / ε)) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun ε : ℝ ↦ (5 / 2) * ε ^ 2) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 < ε := hε
    have hsin : |Real.sin ε| ≤ ε := by
      have hle : |Real.sin ε| ≤ |ε| := Real.abs_sin_le_abs
      rwa [abs_of_pos hε0] at hle
    have hcos : |Real.cos ε| ≤ 1 := Real.abs_cos_le_one ε
    have h1 : |Real.sin ε ^ 4 / (2 * ε ^ 2)| ≤ ε ^ 4 / (2 * ε ^ 2) := by
      rw [abs_div, abs_pow, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_pos (sq_pos_of_pos hε0)]
      gcongr
    have h2 : |2 * (Real.sin ε ^ 3 * Real.cos ε / ε)| ≤ 2 * ε ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_div, abs_of_pos hε0, abs_mul,
        abs_pow]
      have h3 : |Real.sin ε| ^ 3 ≤ ε ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hsin 3
      have hmul := mul_le_mul_of_nonneg_right h3 (abs_nonneg (Real.cos ε))
      have hcos' := mul_le_mul_of_nonneg_left hcos
        (pow_nonneg (le_of_lt hε0) 3 : (0 : ℝ) ≤ ε ^ 3)
      have hs : |Real.sin ε| ^ 3 * |Real.cos ε| ≤ ε ^ 3 :=
        (hmul.trans hcos').trans_eq (mul_one _)
      have hdiv : |Real.sin ε| ^ 3 * |Real.cos ε| / ε ≤ ε ^ 2 := by
        rw [div_le_iff₀ hε0]
        exact hs.trans_eq (by ring)
      exact mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 2)
    have hsum : ε ^ 4 / (2 * ε ^ 2) + 2 * ε ^ 2 = (5 / 2) * ε ^ 2 := by
      field_simp [hε0.ne']
      ring
    calc |Real.sin ε ^ 4 / (2 * ε ^ 2) + 2 * (Real.sin ε ^ 3 * Real.cos ε / ε)|
        ≤ |Real.sin ε ^ 4 / (2 * ε ^ 2)| + |2 * (Real.sin ε ^ 3 * Real.cos ε / ε)| :=
          abs_add_le _ _
      _ ≤ ε ^ 4 / (2 * ε ^ 2) + 2 * ε ^ 2 := add_le_add h1 h2
      _ = (5 / 2) * ε ^ 2 := hsum
  · have hten : Tendsto (fun ε : ℝ ↦ (5 / 2) * ε ^ 2) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ ↦ (5 / 2) * ε ^ 2) :=
        continuous_const.mul (continuous_pow 2)
      simpa [mul_zero] using hc.tendsto 0
    exact hten.mono_left nhdsWithin_le_nhds

/-- The boundary terms of the sine-power integration vanish at infinity. Synopsis 15.7; GAPS
entry 15.7(i). -/
lemma tendsto_haarSinBoundary_atTop :
    Tendsto (fun R : ℝ ↦ Real.sin R ^ 4 / (2 * R ^ 2) +
      2 * (Real.sin R ^ 3 * Real.cos R / R)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun R : ℝ ↦ 3 / R) ?_ (by
    simpa [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul (3 : ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hsin : |Real.sin R| ≤ 1 := Real.abs_sin_le_one R
  have hcos : |Real.cos R| ≤ 1 := Real.abs_cos_le_one R
  have h1 : |Real.sin R ^ 4 / (2 * R ^ 2)| ≤ 1 / (2 * R ^ 2) := by
    rw [abs_div, abs_pow, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_pos (sq_pos_of_pos hR0)]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg _) hsin) (by positivity)
  have h2 : |2 * (Real.sin R ^ 3 * Real.cos R / R)| ≤ 2 / R := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_div, abs_of_pos hR0, abs_mul,
      abs_pow]
    have h3 : |Real.sin R| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) hsin
    have hmul := mul_le_mul_of_nonneg_right h3 (abs_nonneg (Real.cos R))
    have hcos' := mul_le_mul_of_nonneg_left hcos (by norm_num : (0 : ℝ) ≤ 1)
    have hs : |Real.sin R| ^ 3 * |Real.cos R| ≤ 1 := (hmul.trans hcos').trans_eq (mul_one _)
    have hdiv : |Real.sin R| ^ 3 * |Real.cos R| / R ≤ 1 / R :=
      div_le_div_of_nonneg_right hs hR0.le
    exact (mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
  have h12 : 1 / (2 * R ^ 2) ≤ 1 / R := by
    rw [div_le_div_iff₀ (by positivity) hR0]
    nlinarith [hR]
  calc |Real.sin R ^ 4 / (2 * R ^ 2) + 2 * (Real.sin R ^ 3 * Real.cos R / R)|
      ≤ |Real.sin R ^ 4 / (2 * R ^ 2)| + |2 * (Real.sin R ^ 3 * Real.cos R / R)| :=
        abs_add_le _ _
    _ ≤ 1 / (2 * R ^ 2) + 2 / R := add_le_add h1 h2
    _ ≤ 1 / R + 2 / R := by linarith [h12]
    _ = 3 / R := by ring

/-- `∫_2^4 (cos(ε t) - 1) / t dt` vanishes as `ε → 0`. Synopsis 15.7; GAPS entry 15.7(i). -/
lemma tendsto_integral_cos_sub_one_div :
    Tendsto (fun ε : ℝ ↦ ∫ t in (2 : ℝ)..4, (Real.cos (ε * t) - 1) / t) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun ε : ℝ ↦ |ε| * 2) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε _
    have hle : ∀ t ∈ Set.uIoc (2 : ℝ) 4, ‖(Real.cos (ε * t) - 1) / t‖ ≤ |ε| := by
      intro t ht
      have ht0 : 0 < t := by
        rw [Set.uIoc_of_le (by norm_num : (2 : ℝ) ≤ 4)] at ht
        exact lt_trans (by norm_num : (0 : ℝ) < 2) ht.1
      rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0]
      have hcos := Real.abs_cos_sub_cos_le (ε * t) 0
      rw [Real.cos_zero, sub_zero, abs_mul, abs_of_pos ht0] at hcos
      exact (div_le_iff₀ ht0).2 hcos
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := 2) (b := 4) hle
    have habs : |(4 : ℝ) - 2| = 2 := by norm_num
    rw [Real.norm_eq_abs, habs] at hbound
    exact hbound
  · have hten : Tendsto (fun ε : ℝ ↦ |ε| * 2) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ ↦ |ε| * 2) := continuous_abs.mul continuous_const
      simpa [mul_zero] using hc.tendsto 0
    exact hten.mono_left nhdsWithin_le_nhds

/-- `∫_2^4 t⁻² = 1/4`. Synopsis 15.7; GAPS entry 15.7(i). -/
lemma integral_inv_sq_two_four : ∫ t in (2 : ℝ)..4, (t ^ 2)⁻¹ = (1 / 4 : ℝ) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc 2 4 := by
    rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 4)]
    intro h
    linarith [h.1]
  have hcong : ∫ t in (2 : ℝ)..4, (t ^ 2)⁻¹ = ∫ t in (2 : ℝ)..4, t ^ (-2 : ℤ) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← zpow_natCast, ← zpow_neg]
    rfl
  rw [hcong]
  have hz := integral_zpow (n := -2) (a := (2 : ℝ)) (b := 4) (Or.inr ⟨by norm_num, h0⟩)
  norm_num at hz
  exact hz

/-- Integration by parts for `∫ cos(R t) / t` on `[2, 4]`. Synopsis 15.7; GAPS entry 15.7(i). -/
lemma integral_cos_div_two_four_eq {R : ℝ} (hR : 0 < R) :
    ∫ t in (2 : ℝ)..4, Real.cos (R * t) / t =
      4⁻¹ * (Real.sin (R * 4) / R) - 2⁻¹ * (Real.sin (R * 2) / R) -
        ∫ t in (2 : ℝ)..4, (-(t ^ 2)⁻¹) * (Real.sin (R * t) / R) := by
  have hle : (2 : ℝ) ≤ 4 := by norm_num
  have hnz : ∀ t ∈ Set.uIcc (2 : ℝ) 4, t ≠ 0 := by
    intro t ht
    rw [Set.uIcc_of_le hle] at ht
    exact (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) ht.1).ne'
  have hu : ∀ t ∈ Set.uIcc (2 : ℝ) 4, HasDerivAt (fun s ↦ s⁻¹) (-(t ^ 2)⁻¹) t :=
    fun t ht ↦ hasDerivAt_inv (hnz t ht)
  have hv : ∀ t ∈ Set.uIcc (2 : ℝ) 4,
      HasDerivAt (fun s ↦ Real.sin (R * s) / R) (Real.cos (R * t)) t := by
    intro t _
    exact (((Real.hasDerivAt_sin (R * t)).comp t
      ((hasDerivAt_id t).const_mul R)).div_const R).congr_deriv (by field_simp [hR.ne'])
  have hu' : IntervalIntegrable (fun t ↦ -(t ^ 2)⁻¹) volume 2 4 := by
    refine ContinuousOn.intervalIntegrable ?_
    exact ((continuousOn_id.pow 2).inv₀ fun t ht ↦ pow_ne_zero 2 (hnz t ht)).neg
  have hv' : IntervalIntegrable (fun t ↦ Real.cos (R * t)) volume 2 4 :=
    (by fun_prop : Continuous fun t ↦ Real.cos (R * t)).intervalIntegrable _ _
  have hint := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have heq : ∫ t in (2 : ℝ)..4, Real.cos (R * t) / t =
      ∫ t in (2 : ℝ)..4, t⁻¹ * Real.cos (R * t) := by
    refine intervalIntegral.integral_congr fun _ _ ↦ ?_
    ring
  rw [heq]
  exact hint

/-- `|∫_2^4 cos(R t) / t dt| ≤ 1 / R` for `R > 0`. Synopsis 15.7; GAPS entry 15.7(i). -/
lemma abs_integral_cos_div_two_four {R : ℝ} (hR : 0 < R) :
    |∫ t in (2 : ℝ)..4, Real.cos (R * t) / t| ≤ 1 / R := by
  rw [integral_cos_div_two_four_eq hR]
  have hle : (2 : ℝ) ≤ 4 := by norm_num
  have hnz : ∀ t ∈ Set.uIcc (2 : ℝ) 4, t ≠ 0 := by
    intro t ht
    rw [Set.uIcc_of_le hle] at ht
    exact (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) ht.1).ne'
  have hpoint : ∀ t, t ∈ Set.Ioc (2 : ℝ) 4 →
      ‖(-(t ^ 2)⁻¹) * (Real.sin (R * t) / R)‖ ≤ (1 / R) * (t ^ 2)⁻¹ := by
    intro t ht
    have ht0 : 0 < t := lt_trans (by norm_num : (0 : ℝ) < 2) ht.1
    rw [norm_mul, norm_neg, norm_inv, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t),
      norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hR]
    have hs : |Real.sin (R * t)| ≤ 1 := Real.abs_sin_le_one (R * t)
    calc (t ^ 2)⁻¹ * (|Real.sin (R * t)| / R) ≤ (t ^ 2)⁻¹ * (1 / R) := by gcongr
      _ = (1 / R) * (t ^ 2)⁻¹ := by ring
  have htail : |∫ t in (2 : ℝ)..4, (-(t ^ 2)⁻¹) * (Real.sin (R * t) / R)| ≤
      (1 / 4) / R := by
    have hbound : IntervalIntegrable (fun t ↦ (1 / R) * (t ^ 2)⁻¹) volume 2 4 := by
      refine ContinuousOn.intervalIntegrable ?_
      exact continuousOn_const.mul ((continuousOn_id.pow 2).inv₀ fun t ht ↦
        pow_ne_zero 2 (hnz t ht))
    have := intervalIntegral.norm_integral_le_of_norm_le hle
      (ae_of_all _ hpoint) hbound
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_inv_sq_two_four] at this
    exact this.trans_eq (by ring)
  have hb1 : |4⁻¹ * (Real.sin (R * 4) / R)| ≤ (1 / 4) / R := by
    rw [abs_mul, abs_div, abs_of_pos hR, abs_inv, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hs4 : |Real.sin (R * 4)| ≤ 1 := Real.abs_sin_le_one (R * 4)
    calc (4 : ℝ)⁻¹ * (|Real.sin (R * 4)| / R) ≤ 4⁻¹ * (1 / R) := by gcongr
      _ = (1 / 4) / R := by ring
  have hb2 : |2⁻¹ * (Real.sin (R * 2) / R)| ≤ (1 / 2) / R := by
    rw [abs_mul, abs_div, abs_of_pos hR, abs_inv, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hs2 : |Real.sin (R * 2)| ≤ 1 := Real.abs_sin_le_one (R * 2)
    calc (2 : ℝ)⁻¹ * (|Real.sin (R * 2)| / R) ≤ 2⁻¹ * (1 / R) := by gcongr
      _ = (1 / 2) / R := by ring
  calc |4⁻¹ * (Real.sin (R * 4) / R) - 2⁻¹ * (Real.sin (R * 2) / R) -
        ∫ t in (2 : ℝ)..4, (-(t ^ 2)⁻¹) * (Real.sin (R * t) / R)|
      ≤ |4⁻¹ * (Real.sin (R * 4) / R) - 2⁻¹ * (Real.sin (R * 2) / R)| +
          |∫ t in (2 : ℝ)..4, (-(t ^ 2)⁻¹) * (Real.sin (R * t) / R)| := by
        simpa [sub_eq_add_neg, abs_neg] using abs_add_le
          (4⁻¹ * (Real.sin (R * 4) / R) - 2⁻¹ * (Real.sin (R * 2) / R))
          (-∫ t in (2 : ℝ)..4, (-(t ^ 2)⁻¹) * (Real.sin (R * t) / R))
      _ ≤ |4⁻¹ * (Real.sin (R * 4) / R)| + |2⁻¹ * (Real.sin (R * 2) / R)| +
          |∫ t in (2 : ℝ)..4, (-(t ^ 2)⁻¹) * (Real.sin (R * t) / R)| := by
        gcongr
        simpa [sub_eq_add_neg, abs_neg] using abs_add_le
          (4⁻¹ * (Real.sin (R * 4) / R)) (-(2⁻¹ * (Real.sin (R * 2) / R)))
      _ ≤ (1 / 4) / R + (1 / 2) / R + (1 / 4) / R := by gcongr
      _ = 1 / R := by ring

/-- `sin⁴(u) / u³` is integrable on `(0, ∞)`. Synopsis 15.7; GAPS entry 15.7(i). -/
lemma integrableOn_sin_pow_four_div_cube :
    IntegrableOn (fun u : ℝ ↦ Real.sin u ^ 4 / u ^ 3) (Set.Ioi 0) := by
  set f : ℝ → ℝ := fun u ↦ Real.sin u ^ 4 / u ^ 3
  have hm : Measurable f :=
    (Real.continuous_sin.measurable.pow_const 4).div (measurable_id.pow_const 3)
  have hnear : IntegrableOn f (Set.Ioc (0 : ℝ) 1) := by
    refine Integrable.mono' (continuous_id.integrableOn_Ioc (a := (0 : ℝ)) (b := 1))
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hu.1 3), abs_pow]
    have hs : |Real.sin u| ^ 4 ≤ |u| ^ 4 :=
      pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 4
    calc |Real.sin u| ^ 4 / u ^ 3 ≤ |u| ^ 4 / u ^ 3 :=
        div_le_div_of_nonneg_right hs (pow_pos hu.1 3).le
      _ = u := by rw [abs_of_pos hu.1]; field_simp
  have hfar : IntegrableOn f (Set.Ioi 1) := by
    refine Integrable.mono'
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) (by norm_num))
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := lt_trans zero_lt_one hu
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hu0 3), abs_pow]
    have hs : |Real.sin u| ^ 4 ≤ 1 :=
      pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one u)
    calc |Real.sin u| ^ 4 / u ^ 3 ≤ 1 / u ^ 3 := by gcongr
      _ = u ^ (-3 : ℝ) := by
        rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hu0.le]
        rfl
  have hun : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := by
    ext u
    constructor
    · rintro (h | h)
      · exact h.1
      · exact lt_trans zero_lt_one h
    · intro hu
      exact (le_or_gt u 1).imp (fun h ↦ ⟨hu, h⟩) id
  rw [← hun]
  exact hnear.union hfar

/-- The tail of `∫ sin⁴(u) / u³` after the boundary terms vanish. Synopsis 15.7; GAPS entry
15.7(i). -/
lemma integral_Ioi_sin_lower {ε : ℝ} (hε : 0 < ε) :
    ∫ u in Set.Ioi ε, Real.sin u ^ 4 / u ^ 3 =
      Real.sin ε ^ 4 / (2 * ε ^ 2) + 2 * (Real.sin ε ^ 3 * Real.cos ε / ε) +
        (∫ t in (2 : ℝ)..4, (Real.cos (ε * t) - 1) / t) + Real.log 2 := by
  set f : ℝ → ℝ := fun u ↦ Real.sin u ^ 4 / u ^ 3
  have hint : IntegrableOn f (Set.Ioi ε) :=
    integrableOn_sin_pow_four_div_cube.mono_set (Set.Ioi_subset_Ioi hε.le)
  have hlim := intervalIntegral_tendsto_integral_Ioi ε hint tendsto_id
  set L : ℝ := Real.sin ε ^ 4 / (2 * ε ^ 2) + 2 * (Real.sin ε ^ 3 * Real.cos ε / ε) +
    (∫ t in (2 : ℝ)..4, (Real.cos (ε * t) - 1) / t) + Real.log 2
  suffices Tendsto (fun R ↦ ∫ u in ε..R, f u) atTop (𝓝 L) by
    exact tendsto_nhds_unique hlim this
  have hfin : ∀ R, ε ≤ R → ∫ u in ε..R, f u =
      L - (Real.sin R ^ 4 / (2 * R ^ 2) + 2 * (Real.sin R ^ 3 * Real.cos R / R)) -
        ∫ t in (2 : ℝ)..4, Real.cos (R * t) / t := by
    intro R hR
    rw [integral_sin_pow_four_ibp hε hR, integral_cos_two_sub_four_div hε hR,
      integral_cos_sub_split]
    dsimp [L]
    set A : ℝ := ∫ t in (2 : ℝ)..4, (Real.cos (ε * t) - 1) / t
    set C : ℝ := ∫ t in (2 : ℝ)..4, Real.cos (R * t) / t
    set bε : ℝ := Real.sin ε ^ 4 / (2 * ε ^ 2) + 2 * (Real.sin ε ^ 3 * Real.cos ε / ε)
    set bR : ℝ := Real.sin R ^ 4 / (2 * R ^ 2) + 2 * (Real.sin R ^ 3 * Real.cos R / R)
    ring
  have hB : Tendsto (fun R ↦ ∫ t in (2 : ℝ)..4, Real.cos (R * t) / t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R : ℝ ↦ R⁻¹) ?_
      (by simpa using tendsto_inv_atTop_zero)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [Real.norm_eq_abs]
    simpa [one_div] using abs_integral_cos_div_two_four hR
  have hsub := (((tendsto_const_nhds (x := L)).sub tendsto_haarSinBoundary_atTop).sub hB)
  have hL : L - 0 - 0 = L := by ring
  rw [hL] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop ε] with R hR
  exact (hfin R hR).symm

/-- `∫_0^∞ sin⁴(u) / u³ du = log 2`. Synopsis 15.7; GAPS entry 15.7(i). -/
lemma integral_Ioi_sin_pow_four_div_cube :
    ∫ u in Set.Ioi (0 : ℝ), Real.sin u ^ 4 / u ^ 3 = Real.log 2 := by
  set f : ℝ → ℝ := fun u ↦ Real.sin u ^ 4 / u ^ 3
  have hnear : Tendsto (fun ε : ℝ ↦ ∫ u in Set.Ioi ε, f u) (𝓝[>] 0) (𝓝 (Real.log 2)) := by
    have hsum := (tendsto_haarSinBoundary_nhdsGT.add tendsto_integral_cos_sub_one_div).add
      (tendsto_const_nhds (x := Real.log 2))
    refine Tendsto.congr' ?_ (by simpa using hsum)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    dsimp [f]
    exact (integral_Ioi_sin_lower hε).symm
  let s : ℕ → Set ℝ := fun n ↦ Set.Ioi (1 / ((n : ℝ) + 1))
  have hmono : Monotone s := by
    intro m n hmn x hx
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by gcongr
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < ↑m + 1) hmn') hx
  have hU : ⋃ n, s n = Set.Ioi 0 := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
      exact lt_trans (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) hn
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
      exact Set.mem_iUnion.2 ⟨n, hn⟩
  have hintU : IntegrableOn f (⋃ n, s n) := by
    rw [hU]
    exact integrableOn_sin_pow_four_div_cube
  have hseq := tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Ioi) hmono hintU
  rw [hU] at hseq
  have hto : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      simpa [one_div, Function.comp_apply] using ht
    · filter_upwards with n
      simp [Set.mem_Ioi]
      positivity
  exact tendsto_nhds_unique hseq (hnear.comp hto)

/-- Squared norm of the Haar transform, divided by `|ξ|`. Synopsis 15.7; GAPS entry 15.7(i). -/
lemma sq_norm_fourier_haar_div (ξ : ℝ) :
    ‖𝓕 haarWavelet ξ‖ ^ 2 / |ξ| =
      4 * Real.sin (π * ξ / 2) ^ 4 / (π ^ 2 * |ξ| ^ 3) := by
  rw [norm_fourier_haarWavelet]
  by_cases hξ : ξ = 0
  · simp [hξ]
  · field_simp [hξ]
    ring

/-- The Haar admissibility density is even. Synopsis 15.7; GAPS entry 15.7(i). -/
lemma haarDensity_neg (ξ : ℝ) :
    ‖𝓕 haarWavelet (-ξ)‖ ^ 2 / |-ξ| = ‖𝓕 haarWavelet ξ‖ ^ 2 / |ξ| := by
  rw [sq_norm_fourier_haar_div, sq_norm_fourier_haar_div, abs_neg]
  rw [show π * -ξ / 2 = -(π * ξ / 2) by ring, Real.sin_neg,
    Even.neg_pow (by decide : Even 4)]

/-- The Haar admissibility density is integrable. Synopsis 15.7; GAPS entry 15.7(i). -/
lemma integrable_haarAdmissibilityDensity :
    Integrable fun ξ : ℝ ↦ ‖𝓕 haarWavelet ξ‖ ^ 2 / |ξ| := by
  set f : ℝ → ℝ := fun ξ ↦ ‖𝓕 haarWavelet ξ‖ ^ 2 / |ξ|
  have hbase : IntegrableOn (fun u ↦ Real.sin u ^ 4 / u ^ 3) (Set.Ioi (π / 2 * 0)) := by
    simpa [mul_zero] using integrableOn_sin_pow_four_div_cube
  have hcomp : IntegrableOn (fun ξ ↦ Real.sin ((π / 2) * ξ) ^ 4 / ((π / 2) * ξ) ^ 3)
      (Set.Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun u ↦ Real.sin u ^ 4 / u ^ 3) 0
      (by positivity : 0 < π / 2)).2 hbase
  have hmul : IntegrableOn (fun ξ ↦ (π / 2) *
      (Real.sin ((π / 2) * ξ) ^ 4 / ((π / 2) * ξ) ^ 3)) (Set.Ioi 0) :=
    Integrable.const_mul hcomp (π / 2)
  have hIoi : IntegrableOn f (Set.Ioi 0) := by
    refine hmul.congr_fun ?_ measurableSet_Ioi
    intro ξ hξ
    dsimp [f]
    rw [sq_norm_fourier_haar_div, abs_of_pos hξ]
    field_simp [hξ.ne']
    ring
  have hIic : IntegrableOn f (Set.Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ ↦ -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Iic 0 = Set.Ici 0 := by
      ext x
      simp [Set.mem_Ici]
    rw [hpre]
    refine ((integrableOn_Ici_iff_integrableOn_Ioi).2 hIoi).congr_fun ?_ measurableSet_Ici
    intro ξ _
    exact (haarDensity_neg ξ).symm
  have huni := hIic.union hIoi
  rw [Set.Iic_union_Ioi, integrableOn_univ] at huni
  exact huni

/-- `∫ ‖𝓕 haar(ξ)‖² / |ξ| dξ = 2 log 2`. Synopsis 15.7; GAPS entry 15.7(i). -/
lemma integral_haarAdmissibilityDensity :
    ∫ ξ, ‖𝓕 haarWavelet ξ‖ ^ 2 / |ξ| = 2 * Real.log 2 := by
  set f : ℝ → ℝ := fun ξ ↦ ‖𝓕 haarWavelet ξ‖ ^ 2 / |ξ|
  have heven : ∀ ξ, f ξ = f |ξ| := by
    intro ξ
    dsimp [f]
    rw [sq_norm_fourier_haar_div, sq_norm_fourier_haar_div, abs_abs]
    rcases le_or_gt 0 ξ with hξ | hξ
    · rw [abs_of_nonneg hξ]
    · rw [abs_of_neg hξ]
      have harg : π * -ξ / 2 = -(π * ξ / 2) := by ring
      rw [harg, Real.sin_neg, Even.neg_pow (by decide : Even 4)]
  rw [funext heven, integral_comp_abs]
  have hIoi : ∫ ξ in Set.Ioi 0, f ξ = Real.log 2 := by
    have hg : ∫ ξ in Set.Ioi 0, f ξ = ∫ ξ in Set.Ioi 0, (π / 2) *
        (Real.sin ((π / 2) * ξ) ^ 4 / ((π / 2) * ξ) ^ 3) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ ?_
      dsimp [f]
      rw [sq_norm_fourier_haar_div, abs_of_pos hξ]
      field_simp [hξ.ne']
      ring
    rw [hg, integral_const_mul,
      integral_comp_mul_left_Ioi (fun u ↦ Real.sin u ^ 4 / u ^ 3) 0 (by positivity),
      mul_zero, smul_eq_mul]
    have hc : (π / 2) * (π / 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    calc (π / 2) * ((π / 2)⁻¹ * ∫ u in Set.Ioi 0, Real.sin u ^ 4 / u ^ 3)
        = ((π / 2) * (π / 2)⁻¹) * ∫ u in Set.Ioi 0, Real.sin u ^ 4 / u ^ 3 := by ring
      _ = ∫ u in Set.Ioi 0, Real.sin u ^ 4 / u ^ 3 := by rw [hc, one_mul]
      _ = Real.log 2 := integral_Ioi_sin_pow_four_div_cube
  rw [hIoi]

/-- Pointwise bridge from the enorm quotient to the real Haar density. Synopsis 15.7; GAPS entry
15.7(i). -/
lemma enorm_sq_div_fourier_haar (ξ : ℝ) :
    ‖𝓕 haarWavelet ξ‖ₑ ^ 2 / ‖ξ‖ₑ = ENNReal.ofReal (‖𝓕 haarWavelet ξ‖ ^ 2 / |ξ|) := by
  by_cases hξ : ξ = 0
  · rw [hξ, fourier_zero_eq_integral, integral_haarWavelet, norm_zero, abs_zero]
    simp
  · rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs,
      ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_div_of_pos (abs_pos.mpr hξ)]

/-- The Haar wavelet: `∫ ψ = 0`, `‖ψ‖₂ = 1` and `C_ψ = 2 log 2`. Synopsis 15.7; GAPS entry
15.7(i); Debnath–Bhatta, Example 10.3.1, p. 518. -/
theorem haarWavelet_properties (h : MemLp haarWavelet 2) :
    ∫ t, haarWavelet t = 0 ∧ eLpNorm haarWavelet 2 volume = 1 ∧
      waveletAdmissibility (h.toLp haarWavelet) = ENNReal.ofReal (2 * Real.log 2) := by
  refine ⟨integral_haarWavelet, eLpNorm_haarWavelet, ?_⟩
  rw [waveletAdmissibility_def]
  have hft := integrable_haarWavelet.coeFn_fourier_toLp h
  have hint : ∫⁻ ξ, ‖((𝓕 (h.toLp haarWavelet) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ₑ ^ 2 /
      ‖ξ‖ₑ = ∫⁻ ξ, ‖(𝓕 haarWavelet) ξ‖ₑ ^ 2 / ‖ξ‖ₑ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hft] with ξ hξ
    rw [hξ]
  rw [hint, lintegral_congr enorm_sq_div_fourier_haar,
    ← ofReal_integral_eq_lintegral_ofReal integrable_haarAdmissibilityDensity
      (ae_of_all _ fun ξ ↦ div_nonneg (sq_nonneg _) (abs_nonneg _)),
    integral_haarAdmissibilityDensity]


end SFIT.Wavelet
