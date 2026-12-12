/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Wavelet.Basic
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
# Admissibility, the wavelet transform and the Parseval formula

* 15.1: `integral_eq_zero_of_waveletAdmissibility_lt_top`,
  `waveletAdmissibility_lt_top_of_integral_eq_zero`, `waveletAdmissibility_convolution_le`.
* 15.2: `eLpNorm_waveletDilate`, `waveletTransform_eq_integral_fourier`,
  `continuousOn_waveletTransform`, `norm_waveletTransform_le`, `waveletTransform_comp_sub`,
  `waveletTransform_dilate`.
* 15.4: `integral_waveletTransform_mul_conj`, `integral_waveletTransform_mul_conj_pos`,
  `waveletTransform_reproducing`.

The Haar example is `SFIT.Wavelet.Haar`. The Mexican-hat and Morlet examples are
`SFIT.Wavelet.GaussianExamples`.

`eLpNorm_waveletDilate`, `norm_waveletTransform_le`, `waveletTransform_comp_sub`,
`waveletTransform_dilate`, `integral_eq_zero_of_waveletAdmissibility_lt_top` and
`waveletAdmissibility_lt_top_of_integral_eq_zero` are proved. The remaining statements are
admitted. Entry 15.11 (the Bessel wavelet transform) is deferred: it rests on the Hankel
Plancherel theorem and Hankel translation of section 10 (GAPS items 10.4 and 10.14).

Synopsis 15.1–15.9; GAPS entries 15.1, 15.2, 15.4 and 15.7. Debnath–Bhatta, §19.2,
pp. 594–600, Theorems 19.2.1–19.2.4.
-/

public noncomputable section

open MeasureTheory Complex Filter Set
open scoped ENNReal FourierTransform Real InnerProductSpace Topology

namespace SFIT.Wavelet

/-- The Fourier integral at zero is the integral of the function. Synopsis 15.1; GAPS entry
15.1(i). -/
lemma fourier_zero_eq_integral (f : ℝ → ℂ) : 𝓕 f 0 = ∫ t, f t := by
  simp_rw [Real.fourier_real_eq_integral_exp_smul, mul_zero, Complex.ofReal_zero, zero_mul,
    exp_zero, one_smul]

/-- `1 / |ξ|` has infinite integral on every interval `(0, δ)`. Synopsis 15.1; GAPS entry
15.1(i). -/
lemma lintegral_inv_eNorm_Ioo_eq_top {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ ξ in Set.Ioo (0 : ℝ) δ, ‖ξ‖ₑ⁻¹ = ⊤ := by
  by_contra hne
  have hlt : ∫⁻ ξ in Set.Ioo (0 : ℝ) δ, ‖ξ‖ₑ⁻¹ < ⊤ := lt_of_le_of_ne le_top hne
  have hpoint : ∀ ξ ∈ Set.Ioo (0 : ℝ) δ, ENNReal.ofReal (ξ⁻¹) = ‖ξ‖ₑ⁻¹ := by
    intro ξ hξ
    have hξ0 : 0 < ξ := hξ.1
    rw [ENNReal.ofReal_inv_of_pos hξ0, ← ofReal_norm, Real.norm_eq_abs, abs_of_pos hξ0]
  have hint : IntegrableOn (fun ξ : ℝ ↦ ξ⁻¹) (Set.Ioo 0 δ) := by
    refine ⟨measurable_inv.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine (setLIntegral_congr_fun measurableSet_Ioo fun ξ hξ ↦ ?_).trans_lt hlt
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hξ.1), hpoint ξ hξ]
  have hiv : IntervalIntegrable (fun ξ : ℝ ↦ ξ⁻¹) volume 0 δ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hδ.le).mpr hint
  rw [intervalIntegrable_inv_iff] at hiv
  rcases hiv with h0 | hmem
  · exact (ne_of_lt hδ) h0
  · exact hmem Set.left_mem_uIcc

/-- A continuous function with a nonzero value at `0` makes `|g|² / |ξ|` non-integrable.
Synopsis 15.1; GAPS entry 15.1(i). -/
lemma lintegral_eNorm_sq_div_eNorm_eq_top {g : ℝ → ℂ} (hg : Continuous g) (h0 : g 0 ≠ 0) :
    ∫⁻ ξ, ‖g ξ‖ₑ ^ 2 / ‖ξ‖ₑ = ⊤ := by
  have hpos : 0 < ‖g 0‖ := norm_pos_iff.mpr h0
  let c : ℝ := ‖g 0‖ / 2
  have hc : 0 < c := half_pos hpos
  obtain ⟨δ, hδpos, hδ⟩ :=
    (Metric.continuousAt_iff.mp (continuous_norm.comp hg).continuousAt) c hc
  have hδ' : 0 < min δ 1 := lt_min hδpos zero_lt_one
  set s : Set ℝ := Set.Ioo 0 (min δ 1)
  have hs : MeasurableSet s := measurableSet_Ioo
  have hpt : ∀ ξ ∈ s, (ENNReal.ofReal c) ^ 2 * ‖ξ‖ₑ⁻¹ ≤ ‖g ξ‖ₑ ^ 2 / ‖ξ‖ₑ := by
    intro ξ hξ
    have hdist : dist ξ (0 : ℝ) < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]
      exact hξ.2.trans_le (min_le_left δ 1)
    have hclose : |‖g ξ‖ - ‖g 0‖| < c := by simpa [Real.dist_eq] using hδ hdist
    have hge : c ≤ ‖g ξ‖ := by
      have hc' : ‖g 0‖ - c = c := by simp [c]; ring
      linarith [abs_lt.mp hclose]
    have hsq : (ENNReal.ofReal c) ^ 2 ≤ ‖g ξ‖ₑ ^ 2 := by
      rw [← ofReal_norm]
      exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal hge) 2
    rw [div_eq_mul_inv]
    exact mul_le_mul' hsq le_rfl
  have hlow : ⊤ ≤ ∫⁻ ξ in s, ‖g ξ‖ₑ ^ 2 / ‖ξ‖ₑ := by
    calc
      ⊤ = (ENNReal.ofReal c) ^ 2 * ⊤ :=
        (ENNReal.mul_top (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hc).ne')).symm
      _ = (ENNReal.ofReal c) ^ 2 * ∫⁻ ξ in s, ‖ξ‖ₑ⁻¹ := by
        rw [lintegral_inv_eNorm_Ioo_eq_top hδ']
      _ ≤ ∫⁻ ξ in s, (ENNReal.ofReal c) ^ 2 * ‖ξ‖ₑ⁻¹ := lintegral_const_mul_le _ _
      _ ≤ ∫⁻ ξ in s, ‖g ξ‖ₑ ^ 2 / ‖ξ‖ₑ := setLIntegral_mono' hs hpt
  exact top_le_iff.mp (hlow.trans (setLIntegral_le_lintegral s _))

/-- `t ↦ (t - b) / a` is a measurable embedding for `a ≠ 0`. Synopsis 15.2; GAPS entry 15.2(i). -/
lemma measurableEmbedding_sub_div {a b : ℝ} (ha : a ≠ 0) :
    MeasurableEmbedding (fun t : ℝ ↦ (t - b) / a) := by
  have hsub : MeasurableEmbedding (fun t : ℝ ↦ t + (-b)) := measurableEmbedding_addRight (-b)
  have hdiv : MeasurableEmbedding (fun t : ℝ ↦ t * a⁻¹) :=
    measurableEmbedding_mulRight₀ (inv_ne_zero ha)
  have hcomp : (fun t : ℝ ↦ (t - b) / a) =
      (fun t ↦ t * a⁻¹) ∘ (fun t ↦ t + (-b)) := by
    ext t
    simp [sub_eq_add_neg, div_eq_mul_inv]
  rw [hcomp]
  exact hdiv.comp hsub

/-- The map `t ↦ (t - b) / a` pushes Lebesgue measure to `|a|` times itself.
Synopsis 15.2; GAPS entry 15.2(i). -/
lemma map_volume_sub_div {a b : ℝ} (ha : a ≠ 0) :
    Measure.map (fun t : ℝ ↦ (t - b) / a) volume = ENNReal.ofReal |a| • volume := by
  have hsub : MeasurableEmbedding (fun t : ℝ ↦ t + (-b)) := measurableEmbedding_addRight (-b)
  have hdiv : MeasurableEmbedding (fun t : ℝ ↦ t * a⁻¹) :=
    measurableEmbedding_mulRight₀ (inv_ne_zero ha)
  have htr : Measure.map (fun t : ℝ ↦ t + (-b)) volume = volume :=
    (measurePreserving_add_right volume (-b)).map_eq
  have hmul : (fun t : ℝ ↦ t * a⁻¹) = (fun t : ℝ ↦ a⁻¹ • t) := by
    ext t
    rw [smul_eq_mul, mul_comm]
  have hsc : Measure.map (fun t : ℝ ↦ t * a⁻¹) (volume : Measure ℝ) =
      ENNReal.ofReal |a| • volume := by
    rw [hmul, Measure.map_addHaar_smul (μ := (volume : Measure ℝ)) (inv_ne_zero ha)]
    simp [Module.finrank_self, pow_one, inv_inv]
  have hcomp : (fun t : ℝ ↦ (t - b) / a) =
      (fun t ↦ t * a⁻¹) ∘ (fun t ↦ t + (-b)) := by
    ext t
    simp [sub_eq_add_neg, div_eq_mul_inv]
  rw [hcomp, ← Measure.map_map hdiv.measurable hsub.measurable, htr, hsc]

/-- Admissibility forces mean zero: if `ψ ∈ L¹ ∩ L²` and `C_ψ < ∞`, then `∫ ψ = 𝓕 ψ (0) = 0`.
Synopsis 15.1; GAPS entry 15.1(i); Debnath–Bhatta, §19.2, p. 600. -/
theorem integral_eq_zero_of_waveletAdmissibility_lt_top {ψ : ℝ → ℂ} (h1 : Integrable ψ)
    (h2 : MemLp ψ 2) (hC : waveletAdmissibility (h2.toLp ψ) < ⊤) : ∫ t, ψ t = 0 := by
  by_contra hne
  have hft := h1.coeFn_fourier_toLp h2
  have hF : 𝓕 ψ 0 ≠ 0 := by
    rw [fourier_zero_eq_integral]
    exact hne
  have htop := lintegral_eNorm_sq_div_eNorm_eq_top h1.continuous_fourier hF
  rw [waveletAdmissibility_def] at hC
  have hint :
      ∫⁻ ξ, ‖((𝓕 (h2.toLp ψ) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ₑ ^ 2 / ‖ξ‖ₑ =
        ∫⁻ ξ, ‖(𝓕 ψ) ξ‖ₑ ^ 2 / ‖ξ‖ₑ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hft] with ξ hξ
    rw [hξ]
  rw [hint] at hC
  exact (ne_of_lt hC) htop

/-- `|exp(-2πi t ξ) - 1| ≤ 2π |t ξ|`. Synopsis 15.1; GAPS entry 15.1(ii). -/
lemma norm_exp_sub_one_le (t ξ : ℝ) :
    ‖exp (↑(-2 * π * t * ξ) * I) - 1‖ ≤ 2 * π * |t| * |ξ| := by
  have hcomm : (↑(-2 * π * t * ξ) : ℂ) * I = I * ↑(-2 * π * t * ξ) := mul_comm _ _
  rw [hcomm]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2), abs_of_pos Real.pi_pos]

/-- Mean zero rewrites `𝓕 ψ` as the integral of `(exp(-2πi t ξ) - 1) ψ(t)`. Synopsis 15.1;
GAPS entry 15.1(ii). -/
lemma fourier_eq_integral_exp_sub_one {ψ : ℝ → ℂ} (h1 : Integrable ψ) (h0 : ∫ t, ψ t = 0)
    (ξ : ℝ) : 𝓕 ψ ξ = ∫ t, (exp (↑(-2 * π * t * ξ) * I) - 1) * ψ t := by
  have hc : Continuous fun t : ℝ ↦ exp (↑(-2 * π * t * ξ) * I) := by fun_prop
  have hint : Integrable fun t ↦ exp (↑(-2 * π * t * ξ) * I) • ψ t := by
    refine h1.mono (hc.stronglyMeasurable.aestronglyMeasurable.smul h1.aestronglyMeasurable) ?_
    refine ae_of_all _ fun t ↦ ?_
    have hcomm : (↑(-2 * π * t * ξ) : ℂ) * I = I * ↑(-2 * π * t * ξ) := mul_comm _ _
    rw [norm_smul, hcomm, norm_exp_I_mul_ofReal, one_mul]
  have hsub : (∫ t, exp (↑(-2 * π * t * ξ) * I) • ψ t - ψ t) =
      (∫ t, exp (↑(-2 * π * t * ξ) * I) • ψ t) - ∫ t, ψ t :=
    integral_sub hint h1
  rw [h0, sub_zero] at hsub
  rw [Real.fourier_real_eq_integral_exp_smul, ← hsub]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp
  rw [← smul_eq_mul]
  conv_lhs => arg 2; rw [← one_smul ℂ (ψ t)]
  rw [← sub_smul, smul_eq_mul]

/-- `|𝓕 ψ(ξ)| ≤ 2π |ξ| ∫ ‖t ψ(t)‖` when the mean vanishes. Synopsis 15.1; GAPS entry 15.1(ii). -/
lemma norm_fourier_le_mul_abs {ψ : ℝ → ℂ} (h1 : Integrable ψ)
    (hmom : Integrable fun t ↦ t * ψ t) (h0 : ∫ t, ψ t = 0) (ξ : ℝ) :
    ‖𝓕 ψ ξ‖ ≤ 2 * π * |ξ| * ∫ t, ‖t * ψ t‖ := by
  rw [fourier_eq_integral_exp_sub_one h1 h0 ξ]
  set φ : ℝ → ℂ := fun t ↦ (exp (↑(-2 * π * t * ξ) * I) - 1) * ψ t
  have hcont : Continuous fun t : ℝ ↦ exp (↑(-2 * π * t * ξ) * I) - 1 := by fun_prop
  have hdom : Integrable fun t ↦ (2 * π * |ξ|) * ‖t * ψ t‖ := (hmom.norm).const_mul _
  have hle : ∀ t, ‖φ t‖ ≤ (2 * π * |ξ|) * ‖t * ψ t‖ := by
    intro t
    have htn : ‖t * ψ t‖ = |t| * ‖ψ t‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      ‖φ t‖ = ‖exp (↑(-2 * π * t * ξ) * I) - 1‖ * ‖ψ t‖ := norm_mul _ _
      _ ≤ (2 * π * |t| * |ξ|) * ‖ψ t‖ :=
        mul_le_mul_of_nonneg_right (norm_exp_sub_one_le t ξ) (norm_nonneg _)
      _ = (2 * π * |ξ|) * (|t| * ‖ψ t‖) := by ring
      _ = (2 * π * |ξ|) * ‖t * ψ t‖ := by rw [← htn]
  have hφ : Integrable φ :=
    hdom.mono' (hcont.stronglyMeasurable.aestronglyMeasurable.mul h1.aestronglyMeasurable)
      (ae_of_all _ hle)
  calc
    ‖∫ t, φ t‖ ≤ ∫ t, ‖φ t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, (2 * π * |ξ|) * ‖t * ψ t‖ := integral_mono hφ.norm hdom hle
    _ = 2 * π * |ξ| * ∫ t, ‖t * ψ t‖ := integral_const_mul _ _

/-- `‖x‖ₑ² / ‖x‖ₑ = ‖x‖ₑ`. Synopsis 15.1; GAPS entry 15.1(ii). -/
lemma sq_eNorm_mul_inv (x : ℝ) : ‖x‖ₑ ^ 2 * ‖x‖ₑ⁻¹ = ‖x‖ₑ := by
  rw [← ofReal_norm, pow_two]
  by_cases hx : x = 0
  · simp [hx, ENNReal.inv_zero]
  · have hne : ENNReal.ofReal ‖x‖ ≠ 0 := (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hx)).ne'
    rw [mul_assoc, ENNReal.mul_inv_cancel hne ENNReal.ofReal_ne_top, mul_one]

/-- Mean zero and a first moment give `|𝓕 ψ(ξ)|² / |ξ| ≤ K² |ξ|`. Synopsis 15.1; GAPS entry
15.1(ii). -/
lemma eNorm_sq_div_eNorm_fourier_le {ψ : ℝ → ℂ} (h1 : Integrable ψ)
    (hmom : Integrable fun t ↦ t * ψ t) (h0 : ∫ t, ψ t = 0) (ξ : ℝ) :
    ‖(𝓕 ψ) ξ‖ₑ ^ 2 / ‖ξ‖ₑ ≤
      (ENNReal.ofReal (2 * π * ∫ t, ‖t * ψ t‖)) ^ 2 * ‖ξ‖ₑ := by
  set K : ℝ := 2 * π * ∫ t, ‖t * ψ t‖
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (by positivity) Real.pi_nonneg)
    (integral_nonneg fun _ ↦ norm_nonneg _)
  have hKeq : K = 2 * π * ∫ t, ‖t * ψ t‖ := rfl
  have hle : ‖𝓕 ψ ξ‖ ≤ K * |ξ| := by
    rw [hKeq]
    exact (norm_fourier_le_mul_abs h1 hmom h0 ξ).trans_eq (by ring)
  have hsq : ‖(𝓕 ψ) ξ‖ₑ ^ 2 ≤ (ENNReal.ofReal K) ^ 2 * ‖ξ‖ₑ ^ 2 := by
    have henn : ‖(𝓕 ψ) ξ‖ₑ ≤ ENNReal.ofReal K * ‖ξ‖ₑ := by
      calc
        ‖(𝓕 ψ) ξ‖ₑ = ENNReal.ofReal ‖𝓕 ψ ξ‖ := (ofReal_norm _).symm
        _ ≤ ENNReal.ofReal (K * |ξ|) := ENNReal.ofReal_le_ofReal hle
        _ = ENNReal.ofReal K * ENNReal.ofReal |ξ| := ENNReal.ofReal_mul hK
        _ = ENNReal.ofReal K * ‖ξ‖ₑ := by rw [← Real.norm_eq_abs, ofReal_norm]
    simpa [mul_pow] using pow_le_pow_left' henn 2
  rw [div_eq_mul_inv]
  exact (mul_le_mul' hsq le_rfl).trans_eq (by rw [mul_assoc, sq_eNorm_mul_inv])

/-- Mean zero and a first moment give admissibility: if `ψ ∈ L¹ ∩ L²`, `t ψ (t)` is integrable
and `∫ ψ = 0`, then `C_ψ < ∞`. Synopsis 15.1; GAPS entry 15.1(ii); a converse to the zero-mean
condition in Debnath–Bhatta, §19.2, p. 600. -/
theorem waveletAdmissibility_lt_top_of_integral_eq_zero {ψ : ℝ → ℂ} (h1 : Integrable ψ)
    (h2 : MemLp ψ 2) (hmom : Integrable fun t ↦ t * ψ t) (h0 : ∫ t, ψ t = 0) :
    waveletAdmissibility (h2.toLp ψ) < ⊤ := by
  rw [waveletAdmissibility_def]
  have hft := h1.coeFn_fourier_toLp h2
  have hint : ∫⁻ ξ, ‖((𝓕 (h2.toLp ψ) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ₑ ^ 2 /
      ‖ξ‖ₑ = ∫⁻ ξ, ‖(𝓕 ψ) ξ‖ₑ ^ 2 / ‖ξ‖ₑ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hft] with ξ hξ
    rw [hξ]
  rw [hint]
  set K : ℝ := 2 * π * ∫ t, ‖t * ψ t‖
  have hpt : ∀ ξ, ‖(𝓕 ψ) ξ‖ₑ ^ 2 / ‖ξ‖ₑ ≤ (ENNReal.ofReal K) ^ 2 * ‖ξ‖ₑ :=
    fun ξ ↦ eNorm_sq_div_eNorm_fourier_le h1 hmom h0 ξ
  let s : Set ℝ := Set.Icc (-1) 1
  have hs : MeasurableSet s := measurableSet_Icc
  have hnear : ∫⁻ ξ in s, ‖(𝓕 ψ) ξ‖ₑ ^ 2 / ‖ξ‖ₑ < ⊤ := by
    have hfin : (ENNReal.ofReal K) ^ 2 * volume s < ⊤ :=
      ENNReal.mul_lt_top (ENNReal.pow_lt_top (ENNReal.ofReal_lt_top (r := K)))
        (by simp [s])
    refine lt_of_le_of_lt ?_ hfin
    calc
      ∫⁻ ξ in s, ‖(𝓕 ψ) ξ‖ₑ ^ 2 / ‖ξ‖ₑ ≤ ∫⁻ ξ in s, (ENNReal.ofReal K) ^ 2 * ‖ξ‖ₑ :=
        setLIntegral_mono' hs fun ξ _ ↦ hpt ξ
      _ ≤ ∫⁻ _ in s, (ENNReal.ofReal K) ^ 2 := by
        refine setLIntegral_mono' hs fun ξ hξ ↦ ?_
        have hξ1 : ‖ξ‖ₑ ≤ 1 := by
          rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨hξ.1, hξ.2⟩)
        exact (mul_le_mul' le_rfl hξ1).trans_eq (by rw [mul_one])
      _ = (ENNReal.ofReal K) ^ 2 * volume s := setLIntegral_const _ _
  have hsq : ∫⁻ ξ, ‖(𝓕 ψ) ξ‖ₑ ^ 2 < ⊤ := by
    simpa [ENNReal.rpow_two] using
      (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (p := 2) (by simp) (by simp)
        h1.continuous_fourier.aestronglyMeasurable).mp (h1.memLp_fourier_two h2).eLpNorm_lt_top
  have hfar : ∫⁻ ξ in sᶜ, ‖(𝓕 ψ) ξ‖ₑ ^ 2 / ‖ξ‖ₑ < ⊤ := by
    refine lt_of_le_of_lt ?_ hsq
    calc
      ∫⁻ ξ in sᶜ, ‖(𝓕 ψ) ξ‖ₑ ^ 2 / ‖ξ‖ₑ ≤ ∫⁻ ξ in sᶜ, ‖(𝓕 ψ) ξ‖ₑ ^ 2 := by
        refine setLIntegral_mono' hs.compl fun ξ hξ ↦ ?_
        have habs : 1 ≤ |ξ| := by
          by_contra hlt
          exact hξ ⟨(abs_lt.mp (lt_of_not_ge hlt)).1.le, (abs_lt.mp (lt_of_not_ge hlt)).2.le⟩
        have h1e : (1 : ℝ≥0∞) ≤ ‖ξ‖ₑ := by
          rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal habs
        rw [div_eq_mul_inv]
        exact (mul_le_mul' le_rfl (ENNReal.inv_le_one.mpr h1e)).trans_eq (by rw [mul_one])
      _ ≤ ∫⁻ ξ, ‖(𝓕 ψ) ξ‖ₑ ^ 2 := setLIntegral_le_lintegral _ _
  rw [← lintegral_add_compl _ hs]
  exact ENNReal.add_lt_top.mpr ⟨hnear, hfar⟩

/-- Convolution preserves admissibility: if `ψ ∈ L²` and `φ ∈ L¹`, then `ψ * φ ∈ L²` and
`C_{ψ * φ} ≤ ‖φ‖₁² C_ψ` (the synopsis also assumes `φ` bounded, which is not needed).
Synopsis 15.1; GAPS entry 15.1(iii); Debnath–Bhatta, Theorem 19.2.1, p. 595. -/
theorem waveletAdmissibility_convolution_le {ψ φ : ℝ → ℂ} (hψ : MemLp ψ 2)
    (hφ : Integrable φ) :
    ∃ h : MemLp (convolution ψ φ (ContinuousLinearMap.mul ℂ ℂ) volume) 2,
      waveletAdmissibility (h.toLp _) ≤
        ENNReal.ofReal (∫ t, ‖φ t‖) ^ 2 * waveletAdmissibility (hψ.toLp ψ) := by
  -- BLOCKED: Mathlib's `Real.fourier_mul_convolution_eq` needs both factors in L¹, and
  -- TauCeti's `coeFn_fourier_convolutionLp` is stated for a real kernel. The L² Fourier
  -- transform of an L² ∗ L¹ convolution against `ContinuousLinearMap.mul ℂ ℂ` is not
  -- identified with the product of the transforms.
  sorry

/-- The wavelet family has the norm of `ψ`: for `ψ ∈ L²` and `a ≠ 0`,
`‖ψ_{a,b}‖₂ = ‖ψ‖₂`. Synopsis 15.2; GAPS entry 15.2(i); Debnath–Bhatta, (19.2.2), p. 594. -/
theorem eLpNorm_waveletDilate (ψ : ℝ → ℂ) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    eLpNorm (waveletDilate ψ a b) 2 volume = eLpNorm ψ 2 volume := by
  set φ : ℝ → ℝ := fun t ↦ (t - b) / a
  set c : ℂ := ((|a| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  have hem : MeasurableEmbedding φ := measurableEmbedding_sub_div ha
  have hmap : Measure.map φ volume = ENNReal.ofReal |a| • volume := map_volume_sub_div ha
  have hfun : waveletDilate ψ a b = c • ψ ∘ φ := by
    funext t
    simp [waveletDilate_def, φ, c, smul_eq_mul]
  rw [hfun, eLpNorm_const_smul, ← hem.eLpNorm_map_measure, hmap,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.2 (abs_pos.mpr ha)).ne']
  rw [smul_eq_mul]
  have hexp : (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 := by simp
  have hc : ‖c‖ₑ = ENNReal.ofReal (|a| ^ (-(1 / 2 : ℝ))) := by
    rw [← ofReal_norm]
    simp [c, Complex.norm_real, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) _)]
  rw [hc, hexp, ENNReal.ofReal_rpow_of_pos (abs_pos.mpr ha), ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg a) _)]
  have hmul : |a| ^ (-(1 / 2 : ℝ)) * |a| ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add (abs_pos.mpr ha), neg_add_cancel, Real.rpow_zero]
  rw [hmul, ENNReal.ofReal_one, one_mul]

/-- The wavelet transform on the Fourier side: for `ψ, f ∈ L²`, `a ≠ 0` and every `b`,
`W_ψ f (a, b) = |a|^{1/2} ∫ 𝓕 f (ξ) conj (𝓕 ψ (a ξ)) e^{2π i b ξ} dξ` with `L²` Fourier
transforms. Synopsis 15.2–15.3; GAPS entry 15.2(ii); Debnath–Bhatta, (19.2.6), p. 598. -/
theorem waveletTransform_eq_integral_fourier {ψ f : ℝ → ℂ} (hψ : MemLp ψ 2) (hf : MemLp f 2)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    waveletTransform ψ f a b = ((|a| ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      ∫ ξ, ((𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ *
        (starRingEnd ℂ) (((𝓕 (hψ.toLp ψ) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) (a * ξ)) *
        exp (2 * π * I * b * ξ) := by
  -- BLOCKED: `inner_fourier_eq` is the L² isometry, but the modulation and dilation
  -- identity for the L² representative of `waveletDilate` is not in Mathlib.
  sorry

/-- Continuity of the wavelet transform: for `ψ, f ∈ L²`, `(a, b) ↦ W_ψ f (a, b)` is continuous
on `a ≠ 0`. Synopsis 15.2; GAPS entry 15.2(iii); Debnath–Bhatta, Definition 19.2.2, p. 597. -/
theorem continuousOn_waveletTransform {ψ f : ℝ → ℂ} (hψ : MemLp ψ 2) (hf : MemLp f 2) :
    ContinuousOn (fun q : ℝ × ℝ ↦ waveletTransform ψ f q.1 q.2) {q | q.1 ≠ 0} := by
  -- BLOCKED: continuity in `(a, b)` needs dominated convergence for `waveletDilate`, or the
  -- Fourier representation above, and neither parameter-dependence lemma is in Mathlib.
  sorry

/-- The Cauchy–Schwarz bound: for `ψ, f ∈ L²` and `a ≠ 0`,
`|W_ψ f (a, b)| ≤ ‖f‖₂ ‖ψ‖₂`. Synopsis 15.2; GAPS entry 15.2(iii); Debnath–Bhatta, Definition
19.2.2, p. 597. -/
theorem norm_waveletTransform_le {ψ f : ℝ → ℂ} (hψ : MemLp ψ 2) (hf : MemLp f 2) {a : ℝ}
    (ha : a ≠ 0) (b : ℝ) :
    ‖waveletTransform ψ f a b‖ ≤
      (eLpNorm f 2 volume).toReal * (eLpNorm ψ 2 volume).toReal := by
  have hψab : MemLp (waveletDilate ψ a b) 2 volume := by
    simpa [MemLp, eLpNorm_waveletDilate ψ ha b] using hψ
  have hint : waveletTransform ψ f a b =
      inner ℂ (hψab.toLp (waveletDilate ψ a b)) (hf.toLp f) := by
    rw [waveletTransform_def, L2.inner_def (𝕜 := ℂ)]
    refine integral_congr_ae ?_
    filter_upwards [hψab.coeFn_toLp, hf.coeFn_toLp] with t htψ htf
    simp [htψ, htf, mul_comm]
  rw [hint]
  calc
    ‖inner ℂ (hψab.toLp (waveletDilate ψ a b)) (hf.toLp f)‖ ≤
        ‖hψab.toLp (waveletDilate ψ a b)‖ * ‖hf.toLp f‖ := norm_inner_le_norm _ _
    _ = (eLpNorm (waveletDilate ψ a b) 2 volume).toReal *
        (eLpNorm f 2 volume).toReal := by simp [Lp.norm_toLp]
    _ = (eLpNorm f 2 volume).toReal * (eLpNorm ψ 2 volume).toReal := by
      rw [eLpNorm_waveletDilate ψ ha b, mul_comm]

/-- Conjugated scaling identity for the wavelet family. Synopsis 15.2; GAPS entry 15.2(iv). -/
lemma star_waveletDilate_mul_scale {ψ : ℝ → ℂ} {s : ℝ} (hs : 0 < s) {a : ℝ} (ha : a ≠ 0)
    (b u : ℝ) :
    (s : ℂ) * (starRingEnd ℂ) (waveletDilate ψ a b (s * u)) *
        ((s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
      (starRingEnd ℂ) (waveletDilate ψ (a / s) (b / s) u) := by
  have harg : (s * u - b) / a = (u - b / s) / (a / s) := by
    field_simp [ha, hs.ne']
  have hs1 : s * s ^ (-(1 / 2 : ℝ)) = s ^ (1 / 2 : ℝ) := by
    calc
      s * s ^ (-(1 / 2 : ℝ)) = s ^ (1 : ℝ) * s ^ (-(1 / 2 : ℝ)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one s]
      _ = s ^ (1 + -(1 / 2 : ℝ)) := by rw [Real.rpow_add hs]
      _ = s ^ (1 / 2 : ℝ) := by
        have hexp : (1 : ℝ) + -(1 / 2) = 1 / 2 := by ring
        rw [hexp]
  have hcoef : s * |a| ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) =
      |a / s| ^ (-(1 / 2 : ℝ)) := by
    have hinv : (s ^ (-(1 / 2 : ℝ)))⁻¹ = s ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_neg hs.le (-(1 / 2 : ℝ)), neg_neg]
    rw [abs_div, abs_of_pos hs, Real.div_rpow (abs_nonneg a) hs.le]
    rw [div_eq_mul_inv (|a| ^ (-(1 / 2 : ℝ))) (s ^ (-(1 / 2 : ℝ))), hinv]
    calc
      s * |a| ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) =
          |a| ^ (-(1 / 2 : ℝ)) * (s * s ^ (-(1 / 2 : ℝ))) := by ring
      _ = |a| ^ (-(1 / 2 : ℝ)) * s ^ (1 / 2 : ℝ) := by rw [hs1]
  set z : ℂ := (starRingEnd ℂ) (ψ ((u - b / s) / (a / s)))
  set p : ℝ := |a| ^ (-(1 / 2 : ℝ))
  set q : ℝ := s ^ (-(1 / 2 : ℝ))
  set r : ℝ := |a / s| ^ (-(1 / 2 : ℝ))
  have hcast : (s : ℂ) * (p : ℂ) * (q : ℂ) = (r : ℂ) := by exact_mod_cast hcoef
  have hstar_p : (starRingEnd ℂ) (p : ℂ) = (p : ℂ) := by
    rw [starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]
  have hstar_r : (starRingEnd ℂ) (r : ℂ) = (r : ℂ) := by
    rw [starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]
  rw [waveletDilate_def, waveletDilate_def, map_mul, map_mul, harg, hstar_p, hstar_r]
  calc
    (s : ℂ) * ((p : ℂ) * z) * (q : ℂ) = ((s : ℂ) * (p : ℂ) * (q : ℂ)) * z := by ring
    _ = (r : ℂ) * z := by rw [hcast]

/-- Translation covariance: `W_ψ [f (· - c)] (a, b) = W_ψ f (a, b - c)` for `a ≠ 0`.
Synopsis 15.2; GAPS entry 15.2(iv); Debnath–Bhatta, Theorem 19.2.4, p. 600. -/
theorem waveletTransform_comp_sub (ψ f : ℝ → ℂ) {a : ℝ} (ha : a ≠ 0) (b c : ℝ) :
    waveletTransform ψ (fun t ↦ f (t - c)) a b = waveletTransform ψ f a (b - c) := by
  simp only [waveletTransform_def]
  have hpt : ∀ t, waveletDilate ψ a b (t + c) = waveletDilate ψ a (b - c) t := by
    intro t
    simp only [waveletDilate_def]
    refine congrArg (fun z : ℝ ↦ ((|a| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ψ z) ?_
    field_simp [ha]
    ring
  calc
    ∫ t, (starRingEnd ℂ) (waveletDilate ψ a b t) * f (t - c) =
        ∫ t, (starRingEnd ℂ) (waveletDilate ψ a b ((t - c) + c)) * f (t - c) := by
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp
      rw [sub_add_cancel]
    _ = ∫ t, (starRingEnd ℂ) (waveletDilate ψ a b (t + c)) * f t :=
      integral_sub_right_eq_self
        (fun t ↦ (starRingEnd ℂ) (waveletDilate ψ a b (t + c)) * f t) c
    _ = ∫ t, (starRingEnd ℂ) (waveletDilate ψ a (b - c) t) * f t := by
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp
      rw [hpt]

/-- Dilation covariance: for `s > 0` and `a ≠ 0`,
`W_ψ [s^{-1/2} f (· / s)] (a, b) = W_ψ f (a / s, b / s)`. Synopsis 15.2; GAPS entry 15.2(iv);
Debnath–Bhatta, Theorem 19.2.4, p. 600. -/
theorem waveletTransform_dilate (ψ f : ℝ → ℂ) {s : ℝ} (hs : 0 < s) {a : ℝ} (ha : a ≠ 0)
    (b : ℝ) :
    waveletTransform ψ (fun t ↦ ((s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f (t / s)) a b =
      waveletTransform ψ f (a / s) (b / s) := by
  simp_rw [waveletTransform_def, ← mul_assoc]
  set c : ℂ := ((s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  set g : ℝ → ℂ := fun t ↦ (starRingEnd ℂ) (waveletDilate ψ a b t) * c * f (t / s)
  have hchange : ∫ t, g t = |s| • ∫ u, g (s * u) := by
    have h := Measure.integral_comp_mul_left g s
    have hs1 : |s| * |s⁻¹| = 1 := by rw [abs_inv, abs_of_pos hs, mul_inv_cancel₀ hs.ne']
    calc
      ∫ t, g t = |s| • (|s⁻¹| • ∫ t, g t) := by rw [smul_smul, hs1, one_smul]
      _ = |s| • ∫ u, g (s * u) := by rw [← h]
  rw [hchange, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  simp only [g, mul_div_cancel_left₀ _ hs.ne']
  rw [abs_of_pos hs, RCLike.real_smul_eq_coe_mul]
  dsimp only [c]
  rw [← mul_assoc, ← mul_assoc]
  exact congr_arg (fun z ↦ z * f u) (star_waveletDilate_mul_scale hs ha b u)

/-- The Parseval formula: for `ψ ∈ L²` with `C_ψ < ∞` and `f, g ∈ L²`,
`(a, b) ↦ W_ψ f (a, b) conj (W_ψ g (a, b)) a^{-2}` is integrable on `ℝ²` and its integral is
`C_ψ ⟨f, g⟩ = C_ψ ∫ f conj g`. Synopsis 15.4–15.5; GAPS entry 15.4(i); Debnath–Bhatta,
Theorem 19.2.2, p. 598. -/
theorem integral_waveletTransform_mul_conj {ψ f g : ℝ → ℂ} (hψ : MemLp ψ 2)
    (hC : waveletAdmissibility (hψ.toLp ψ) < ⊤) (hf : MemLp f 2) (hg : MemLp g 2) :
    Integrable (fun q : ℝ × ℝ ↦ waveletTransform ψ f q.1 q.2 *
        (starRingEnd ℂ) (waveletTransform ψ g q.1 q.2) / (q.1 : ℂ) ^ 2) ∧
      ∫ q : ℝ × ℝ, waveletTransform ψ f q.1 q.2 *
          (starRingEnd ℂ) (waveletTransform ψ g q.1 q.2) / (q.1 : ℂ) ^ 2 =
        (waveletAdmissibility (hψ.toLp ψ)).toReal * ∫ t, (starRingEnd ℂ) (g t) * f t := by
  -- BLOCKED: the identity is Plancherel for the measure `a^{-2} da db` on `ℝ × ℝ`. That
  -- product-measure development is not in Mathlib.
  sorry

/-- The Parseval formula over `a > 0`: if moreover
`∫_0^∞ |𝓕 ψ (ξ)|² ξ⁻¹ dξ = ∫_0^∞ |𝓕 ψ (-ξ)|² ξ⁻¹ dξ` (for example `ψ` real), then the integral
over `a > 0` is `(C_ψ / 2) ∫ f conj g`. Synopsis 15.4; GAPS entry 15.4(i); Debnath–Bhatta,
positive-scale variant of Theorem 19.2.2, p. 598. -/
theorem integral_waveletTransform_mul_conj_pos {ψ f g : ℝ → ℂ} (hψ : MemLp ψ 2)
    (hC : waveletAdmissibility (hψ.toLp ψ) < ⊤)
    (hsym : ∫⁻ ξ in Set.Ioi 0,
        ‖((𝓕 (hψ.toLp ψ) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ₑ ^ 2 / ‖ξ‖ₑ =
      ∫⁻ ξ in Set.Ioi 0,
        ‖((𝓕 (hψ.toLp ψ) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) (-ξ)‖ₑ ^ 2 / ‖ξ‖ₑ)
    (hf : MemLp f 2) (hg : MemLp g 2) :
    ∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.univ, waveletTransform ψ f q.1 q.2 *
        (starRingEnd ℂ) (waveletTransform ψ g q.1 q.2) / (q.1 : ℂ) ^ 2 =
      ((waveletAdmissibility (hψ.toLp ψ)).toReal / 2) * ∫ t, (starRingEnd ℂ) (g t) * f t := by
  -- BLOCKED: same `a^{-2} da db` Plancherel integral as
  -- `integral_waveletTransform_mul_conj`, restricted to `a > 0`.
  sorry

/-- The reproducing-kernel identity of the range: for `ψ ∈ L²` with `0 < C_ψ < ∞`, `f ∈ L²` and
`a' ≠ 0`, `W_ψ f (a', b') = ∬ W_ψ f (a, b) K (a', b'; a, b) a^{-2} db da` with
`K = C_ψ⁻¹ ⟨ψ_{a,b}, ψ_{a',b'}⟩ = C_ψ⁻¹ W_ψ ψ_{a,b} (a', b')`. This is the necessity half of the
range characterization 15.4(iii); the closedness of the range and the converse are deferred.
Synopsis 15.6; GAPS entry 15.4(iii); by applying Debnath–Bhatta, Theorem 19.2.2, p. 598,
to a translated and dilated wavelet. -/
theorem waveletTransform_reproducing {ψ f : ℝ → ℂ} (hψ : MemLp ψ 2)
    (hC0 : waveletAdmissibility (hψ.toLp ψ) ≠ 0) (hC : waveletAdmissibility (hψ.toLp ψ) < ⊤)
    (hf : MemLp f 2) {a' : ℝ} (ha' : a' ≠ 0) (b' : ℝ) :
    waveletTransform ψ f a' b' =
      ((waveletAdmissibility (hψ.toLp ψ)).toReal⁻¹ : ℂ) *
        ∫ q : ℝ × ℝ, waveletTransform ψ f q.1 q.2 *
          waveletTransform ψ (waveletDilate ψ q.1 q.2) a' b' / (q.1 : ℂ) ^ 2 := by
  -- BLOCKED: the reproducing formula is the same double integral against the wavelet kernel,
  -- and the `a^{-2} da db` theory is not in Mathlib.
  sorry

end SFIT.Wavelet
