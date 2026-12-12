/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Weinstein.Basic

import DLMF.Bessel.IntegralTransforms
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# The two factors of the Weinstein transform of a Gaussian

Notation as in `SFIT.Weinstein.Basic.Kernel`. The Weinstein transform of `e^{-t‖x‖²}` splits,
by the product structure of `μ_α`, into the Gaussian Fourier integral on `E` and the weighted
Gaussian–Bessel integral (Weber's first exponential integral) in the last variable.

## Main results

* `SFIT.Weinstein.regularizedHGFun_singleton_self`: `₁F̃₁(b; b; z) = e^z / Γ(b)`.
* `SFIT.Weinstein.integral_rpow_mul_exp_mul_besselJNormalized`:
  `∫₀^∞ y^{2α+1} e^{-t y²} 𝒥_α (y η) dy = Γ(α+1) / (2 t^{α+1}) e^{-η²/(4t)}` for `α > -1`,
  `t > 0` and every real `η`. After the substitution `u = y²` this is lean-DLMF's Laplace
  transform of `u^{a-1} ₀F̃₁(; c; w u)`,
  `DLMF.Bessel.integrableOn_and_integral_exp_cpow_regularized0F1_complex_scaled`, at `a = c`.
* `SFIT.Weinstein.integral_weinsteinMeasure_mul`: the integral of `f (x') g (x_d)` against `μ_α`
  is `A_α (∫ f) (∫₀^∞ y^{2α+1} g (y) dy)`.
* `SFIT.Weinstein.integral_cexp_inner_mul_gaussian`: the Gaussian Fourier integral
  `∫_E e^{-i ⟪u, w⟫} e^{-t ‖u‖²} du = (π/t)^{(d-1)/2} e^{-‖w‖²/(4t)}`, from Mathlib's
  `GaussianFourier.integral_cexp_neg_mul_sq_norm_add`.

GAPS entry 16.7; Synopsis 16.7; Upadhyay–Sartaj, Example, pp. 34–35.
-/

public section

open MeasureTheory Set Complex
open scoped RealInnerProductSpace

noncomputable section

namespace SFIT.Weinstein

open SFIT.Hankel

/-- `₁F̃₁(b; b; z) = e^z / Γ(b)` whenever `b` is not a nonpositive integer: the Pochhammer factor
of the numerator cancels against `Γ(b + n) = Γ(b) (b)_n`. GAPS entry 16.7; Synopsis 16.7. -/
theorem regularizedHGFun_singleton_self {b : ℂ} (hb : ∀ k : ℕ, b ≠ -k) (z : ℂ) :
    regularizedHGFun {b} {b} z = exp z / Gamma b := by
  have h1 := hasSum_regularizedHGFun (a := {b}) (b := {b}) le_rfl z
  have h2 := (NormedSpace.expSeries_div_hasSum_exp z).div_const (Gamma b)
  rw [← Complex.exp_eq_exp_ℂ] at h2
  refine h1.unique (h2.congr_fun fun n ↦ ?_)
  have hG : Gamma b ≠ 0 := Gamma_ne_zero hb
  have hGn : Gamma (b + n) ≠ 0 := Gamma_ne_zero fun m h ↦ hb (m + n) (by
    push_cast; linear_combination h)
  have hP := Gamma_add_nat_div_Gamma_eq b hb (n := n)
  simp only [regularizedHGFunCoeff, Multiset.map_singleton, Multiset.prod_singleton, ← hP]
  field_simp

/-- Weber's first exponential integral for the normalized Bessel function: for `α > -1`, `t > 0`
and real `η`, `∫₀^∞ y^{2α+1} e^{-t y²} 𝒥_α (y η) dy = Γ(α+1) / (2 t^{α+1}) e^{-η²/(4t)}`. The
substitution `u = y²` turns it into the Laplace transform of `u^α ₀F̃₁(; α+1; -η² u/4)`, which is
lean-DLMF's `integrableOn_and_integral_exp_cpow_regularized0F1_complex_scaled`; the resulting
`₁F̃₁(α+1; α+1; ·)` is an exponential. GAPS entry 16.7; Synopsis 16.7. -/
theorem integral_rpow_mul_exp_mul_besselJNormalized {α : ℝ} (hα : -1 < α) {t : ℝ} (ht : 0 < t)
    (η : ℝ) :
    ∫ y in Ioi (0 : ℝ), ((y ^ (2 * α + 1) : ℝ) : ℂ) *
        (exp (-(t * y ^ 2 : ℝ)) * besselJNormalized α (y * η)) =
      Gamma (α + 1) / (2 * ((t ^ (α + 1) : ℝ) : ℂ)) * exp (-(η ^ 2 / (4 * t) : ℝ)) := by
  let g : ℝ → ℂ := fun u ↦ (1 / 2 : ℂ) * Gamma (α + 1) * (exp (-(t : ℂ) * u) *
    (u : ℂ) ^ ((α + 1 : ℂ) - 1) * regularizedHGFun ∅ {(α + 1 : ℂ)} (-(η ^ 2 / 4 : ℂ) * u))
  have hsub := integral_comp_rpow_Ioi g (p := 2) two_ne_zero
  have hL : ∫ y in Ioi (0 : ℝ), ((y ^ (2 * α + 1) : ℝ) : ℂ) *
        (exp (-(t * y ^ 2 : ℝ)) * besselJNormalized α (y * η)) =
      ∫ x in Ioi (0 : ℝ), (|(2 : ℝ)| * x ^ ((2 : ℝ) - 1)) • g (x ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    have h2 : x ^ (2 : ℝ) = x ^ 2 := Real.rpow_two x
    have hpow : ((x ^ 2 : ℝ) : ℂ) ^ ((α + 1 : ℂ) - 1) = ((x ^ (2 * α) : ℝ) : ℂ) := by
      rw [show (α + 1 : ℂ) - 1 = ((α : ℝ) : ℂ) by ring, ← ofReal_cpow (by positivity),
        ← Real.rpow_two, ← Real.rpow_mul hx.le]
    have hx1 : x ^ (2 * α + 1) = 2 * x ^ (2 * α) * x / 2 := by
      rw [Real.rpow_add hx, Real.rpow_one]; ring
    simp only [g, h2, hpow, abs_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      real_smul, besselJNormalized_def, Multiset.empty_eq_zero, hx1]
    push_cast
    ring_nf
  rw [hL, hsub]
  simp only [g]
  rw [integral_const_mul,
    (DLMF.Bessel.integrableOn_and_integral_exp_cpow_regularized0F1_complex_scaled
      (a := (α + 1 : ℂ)) (c := (α + 1 : ℂ)) (w := -(η ^ 2 / 4 : ℂ)) (b := (t : ℂ))
      (by simp only [add_re, ofReal_re, one_re]; linarith) (by simpa using ht)).2,
    regularizedHGFun_singleton_self (fun k h ↦ by
      have := congrArg re h
      simp only [add_re, ofReal_re, one_re, neg_re, natCast_re] at this
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])]
  have hG : Gamma (α + 1 : ℂ) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by simp only [add_re, ofReal_re, one_re]; linarith)
  rw [show (t : ℂ) ^ (-(α + 1 : ℂ)) = (((t ^ (α + 1) : ℝ) : ℂ))⁻¹ by
    rw [ofReal_cpow ht.le, cpow_neg]; push_cast; rfl]
  have ht' : ((t ^ (α + 1) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  push_cast
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For `α > -1` the integral of a product `f (x') g (x_d)` against `μ_α` factorizes as
`A_α (∫_E f) (∫₀^∞ y^{2α+1} g (y) dy)` with `A_α = (2π)^{-(d-1)/2} / (2^α Γ(α+1))`, with no
integrability hypothesis (both sides vanish when a factor is not integrable). GAPS entry 16.7;
Synopsis 16.1 and 16.7. -/
theorem integral_weinsteinMeasure_mul {α : ℝ} (hα : -1 < α) (f : E → ℂ) (g : ℝ → ℂ) :
    ∫ x, f x.1 * g x.2 ∂weinsteinMeasure E α =
      ((((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ /
        (2 ^ α * Real.Gamma (α + 1)) : ℝ) : ℂ) *
        ((∫ u, f u) * ∫ y in Ioi (0 : ℝ), ((y ^ (2 * α + 1) : ℝ) : ℂ) * g y) := by
  have hc : 0 ≤ ((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ /
      (2 ^ α * Real.Gamma (α + 1)) := by
    have := Real.Gamma_pos_of_pos (show 0 < α + 1 by linarith)
    positivity
  have hρ : Measurable fun y : ℝ ↦ ENNReal.ofReal (y ^ (2 * α + 1)) :=
    (measurable_id.pow_const _).ennreal_ofReal
  rw [weinsteinMeasure_def, integral_smul_measure, integral_prod_mul,
    integral_withDensity_eq_integral_toReal_smul hρ (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ENNReal.toReal_ofReal hc, real_smul]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hy.le _), real_smul]

/-- The Gaussian Fourier integral on `E`: for `t > 0` and `w ∈ E`,
`∫_E e^{-i ⟪u, w⟫} e^{-t ‖u‖²} du = (π/t)^{(d-1)/2} e^{-‖w‖²/(4t)}` with `d - 1 = finrank ℝ E`.
A restatement of Mathlib's `GaussianFourier.integral_cexp_neg_mul_sq_norm_add`. GAPS entry 16.7;
Synopsis 16.7. -/
theorem integral_cexp_inner_mul_gaussian {t : ℝ} (ht : 0 < t) (w : E) :
    ∫ u : E, exp (-(I * ⟪u, w⟫)) * exp (-(t * ‖u‖ ^ 2 : ℝ)) =
      (((Real.pi / t) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
        exp (-(‖w‖ ^ 2 / (4 * t) : ℝ)) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E) (b := (t : ℂ))
    (by simpa using ht) (-I) w
  rw [ofReal_cpow (by positivity)]
  convert h using 2
  · funext u
    rw [← Complex.exp_add, real_inner_comm u w]
    push_cast
    ring_nf
  · push_cast
    rfl
  · congr 1
    push_cast
    rw [neg_sq, I_sq]
    ring

end SFIT.Weinstein
