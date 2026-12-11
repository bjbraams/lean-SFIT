/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.FractionalIntegral.Basic

import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.Analysis.SpecialFunctions.Beta.Complex
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# The Weyl fractional integral

For `f` on `(0, ∞)` and `0 < re α`, `I^α_- f (x) = Γ(α)⁻¹ ∫_0^∞ t^{α-1} f (x + t) dt`.

## Main results

* `ae_integrableOn_weylIntegrand`, `lintegral_weylIntegrand_eq_top`: almost-everywhere finiteness
  under `∫_a^∞ ‖f(y)‖ y^{α-1} dy < ∞`, and divergence everywhere otherwise (GAPS entry 13.4(i)),
  admitted.
* `weylIntegral_weylIntegral`: the semigroup law under absolute convergence (13.4(ii)),
  admitted.
* `weylIntegral_eq_riemannLiouvilleIntegral_inv`: the inversion `y ↦ 1/y` relating `I^α_-` and
  `I^α_{0+}` (13.4(iii)), admitted.
* `integral_mul_riemannLiouvilleIntegral_eq`: the duality `∫ f I^α_+ φ = ∫ φ I^α_- f` (13.4(iv)),
  admitted.
* `weylIntegral_exp`, `weylIntegral_cpow_neg`: the exponential and power examples (13.4(v)),
  proved from TauCeti's complex Gamma and Beta integrals
  `Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos` and `Complex.integral_cpow_mul_add_cpow`.

Synopsis 13.4; GAPS entry 13.4. Rubin, (2.2.2), (2.2.3), Example 2.11, p. 40, Lemma 2.12 and the
power formula, p. 41, and (2.2.8)–(2.2.10), p. 42; Debnath–Bhatta, (8.5.3)–(8.5.4) and (8.5.7),
p. 382.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace SFIT.FractionalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Almost-everywhere finiteness of the Weyl integral: for real `α > 0`, `a > 0` and `f` with
`∫_a^∞ ‖f(y)‖ y^{α-1} dy < ∞`, the integral `∫_0^∞ t^{α-1} f(x + t) dt` converges absolutely
for almost every `x > a`. Synopsis 13.4; GAPS entry 13.4(i); Rubin, Lemma 2.12, p. 41. -/
theorem ae_integrableOn_weylIntegrand {α a : ℝ} (hα : 0 < α) (ha : 0 < a) {f : ℝ → E}
    (hf : IntegrableOn (fun y ↦ y ^ (α - 1) • f y) (Ioi a)) :
    ∀ᵐ x ∂volume.restrict (Ioi a),
      IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) • f (x + t)) (Ioi 0) := by
  sorry

/-- Divergence of the Weyl integral: for real `α > 0`, `a > 0` and a nonnegative `f` that is
locally integrable on `[a, ∞)` with `∫_a^∞ f(y) y^{α-1} dy = ∞`, the integral
`∫_0^∞ t^{α-1} f(x + t) dt` is infinite for every `x ≥ a`. Synopsis 13.4; GAPS entry 13.4(i);
Rubin, Lemma 2.12, p. 41. -/
theorem lintegral_weylIntegrand_eq_top {α a : ℝ} (hα : 0 < α) (ha : 0 < a) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f) (hloc : ∀ X, ∫⁻ y in Ioc a X, f y < ⊤)
    (hdiv : ∫⁻ y in Ioi a, ENNReal.ofReal (y ^ (α - 1)) * f y = ⊤) {x : ℝ} (hx : a ≤ x) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (α - 1)) * f (x + t) = ⊤ := by
  sorry

/-- The semigroup law of the Weyl integral: for `0 < re α`, `0 < re β`, `x > 0` and an a.e.
strongly measurable `f` with `∫_0^∞ t^{re (α+β) - 1} ‖f(x + t)‖ dt < ∞`,
`I^α_- I^β_- f (x) = I^{α+β}_- f (x)`. Synopsis 13.4; GAPS entry 13.4(ii); Rubin, (2.2.8),
p. 42; Debnath–Bhatta, (8.5.7), p. 382. -/
theorem weylIntegral_weylIntegral {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) {x : ℝ}
    (hx : 0 < x) {f : ℝ → E} (hm : AEStronglyMeasurable f)
    (hf : IntegrableOn (fun t ↦ t ^ (α.re + β.re - 1) * ‖f (x + t)‖) (Ioi 0)) :
    weylIntegral α (weylIntegral β f) x = weylIntegral (α + β) f x := by
  sorry

/-- The Weyl integral through the inversion `y ↦ 1/y`: for `x > 0` and every `α`,
`I^α_- f (x) = x^{α-1} I^α_{0+} f₁ (1/x)` with `f₁ (y) = y^{-α-1} f (1/y)`, both sides as Bochner
integrals (they converge together or are both the junk value). Synopsis 13.4; GAPS entry
13.4(iii); Rubin, (2.2.3), p. 40. -/
theorem weylIntegral_eq_riemannLiouvilleIntegral_inv (α : ℂ) (f : ℝ → E) {x : ℝ}
    (hx : 0 < x) :
    weylIntegral α f x = ((x : ℝ) : ℂ) ^ (α - 1) •
      riemannLiouvilleIntegral α 0 (fun y ↦ ((y : ℝ) : ℂ) ^ (-α - 1) • f y⁻¹) x⁻¹ := by
  sorry

/-- Duality of the left and right integrals on the half-line: if the triangle integrand
`‖f(x)‖ (x - y)^{re α - 1} ‖φ(y)‖` is integrable on `{0 < y < x}`, then
`∫_0^∞ f(x) I^α_{0+} φ(x) dx = ∫_0^∞ φ(x) I^α_- f(x) dx`. Synopsis 13.4; GAPS entry 13.4(iv);
Rubin, (2.2.10), p. 42. -/
theorem integral_mul_riemannLiouvilleIntegral_eq {α : ℂ} (hα : 0 < α.re) {f φ : ℝ → ℂ}
    (hfm : AEStronglyMeasurable f) (hφm : AEStronglyMeasurable φ)
    (h : IntegrableOn (fun p : ℝ × ℝ ↦ ‖f p.1‖ * (p.1 - p.2) ^ (α.re - 1) * ‖φ p.2‖)
      {p | 0 < p.2 ∧ p.2 < p.1}) :
    ∫ x in Ioi 0, f x * riemannLiouvilleIntegral α 0 φ x =
      ∫ x in Ioi 0, φ x * weylIntegral α f x := by
  sorry

/-- The Weyl integral of an exponential: for `0 < re α`, `0 < re a` and every `x`,
`I^α_- [e^{-a y}] (x) = a^{-α} e^{-a x}` with the principal branch. Synopsis 13.4; GAPS entry
13.4(v); Rubin, Example 2.11, p. 40; Debnath–Bhatta, (8.5.3), p. 382. -/
theorem weylIntegral_exp {α a : ℂ} (hα : 0 < α.re) (ha : 0 < a.re) (x : ℝ) :
    weylIntegral α (fun y ↦ Complex.exp (-(a * y))) x = a ^ (-α) * Complex.exp (-(a * x)) := by
  rw [weylIntegral_def, smul_eq_mul]
  have h : ∫ t in Ioi (0 : ℝ), ((t : ℝ) : ℂ) ^ (α - 1) • Complex.exp (-(a * ((x + t : ℝ) : ℂ))) =
      Complex.exp (-(a * x)) * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) * Complex.exp (-(a * t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [smul_eq_mul, Complex.ofReal_add, mul_add, neg_add, Complex.exp_add]
    ring
  rw [h, Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hα ha]
  field_simp [Complex.Gamma_ne_zero_of_re_pos hα]

/-- The Weyl integral of a power: for `0 < re α < re μ` and `x > 0`,
`I^α_- [y^{-μ}] (x) = Γ(μ - α) / Γ(μ) · x^{α-μ}`. Synopsis 13.4; GAPS entry 13.4(v); Rubin,
p. 41; Debnath–Bhatta, (8.5.4), p. 382. -/
theorem weylIntegral_cpow_neg {α μ : ℂ} (hα : 0 < α.re) (hαμ : α.re < μ.re) {x : ℝ}
    (hx : 0 < x) :
    weylIntegral α (fun y ↦ ((y : ℝ) : ℂ) ^ (-μ)) x =
      Complex.Gamma (μ - α) / Complex.Gamma μ * ((x : ℝ) : ℂ) ^ (α - μ) := by
  have hb : 0 < (μ - α).re := by simp; linarith
  have h := Complex.integral_cpow_mul_add_cpow hα hb hx
  rw [show α + (μ - α) = μ by ring, show -(μ - α) = α - μ by ring] at h
  rw [weylIntegral_def, smul_eq_mul]
  simp only [smul_eq_mul]
  rw [h]
  field_simp [Complex.Gamma_ne_zero_of_re_pos hα]

end SFIT.FractionalIntegral
