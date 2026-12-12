/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Fourier.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.Continuous
import DLMFMathlib.MeasureTheory.Integral.HalfLine
import DLMF.AlgebraicAnalytic.Transforms.Fourier
import DLMF.AlgebraicAnalytic.Transforms.Tables.Fourier
import DLMF.AlgebraicAnalytic.Transforms.Tables.FourierAndCosine

/-!
# The Fourier cosine and sine transforms on `L¹(0, ∞)` and their pairs

For `f` integrable on `(0, ∞)`, with `𝓕_c f(ξ) = 2 ∫₀^∞ cos(2πxξ) f(x) dx` and
`𝓕_s f(ξ) = 2 ∫₀^∞ sin(2πxξ) f(x) dx` (`SFIT.Fourier.fourierCos`, `SFIT.Fourier.fourierSin`):

* the bound `‖𝓕_c f(ξ)‖ ≤ 2 ‖f‖₁`, continuity and decay at infinity (Synopsis 2.12(a));
* the inversion theorem at points of bounded variation (Synopsis 2.12(b)),
  `½(f(x+0) + f(x-0)) = lim_R 2 ∫₀^R 𝓕_c f(ξ) cos(2πxξ) dξ`, and its sine analogue;
* the cosine convolution theorem (Synopsis 2.12(c));
* the pairs of Synopsis 2.15: `e^{-2πax}`, `(x² + a²)⁻¹`, `x/(x² + a²)`, `e^{-πx²}` and
  `x e^{-πx²}`.

The bounds and the decay come from the bridges to `𝓕` of the even and odd extensions; the
inversion theorem and the pairs are lean-DLMF's proved DLMF 1.14.11–1.14.12 and Tables 1.14.2–3
(`DLMF.AlgebraicAnalytic.tendsto_fourierCosTransform_inversion`,
`DLMF.AlgebraicAnalytic.fourierCosTransform_exp_neg`, …), transported through
`SFIT.Fourier.fourierCos_eq_fourierCosTransform`.

`GAPS.md` entries 2.12 and 2.15. Debnath–Bhatta, *Integral Transforms and Their Applications*,
(2.2.8)–(2.2.9), p. 18, Theorem 2.14.2, pp. 101–102, and Example 2.13.1, pp. 98–99.
## Main results

* `SFIT.Fourier.norm_fourierCos_le`, `SFIT.Fourier.continuous_fourierCos`,
  `SFIT.Fourier.tendsto_fourierCos_cocompact` and their sine analogues.
* `SFIT.Fourier.tendsto_fourierCos_inversion`, `SFIT.Fourier.tendsto_fourierSin_inversion`.
* `SFIT.Fourier.integrableOn_cosineConvolution`, `SFIT.Fourier.fourierCos_cosineConvolution`.
* `SFIT.Fourier.fourierCos_exp_neg`, `SFIT.Fourier.fourierSin_exp_neg`,
  `SFIT.Fourier.fourierCos_inv_sq_add_sq`, `SFIT.Fourier.tendsto_sin_div_sq_add_sq`,
  `SFIT.Fourier.fourierCos_gaussian`, `SFIT.Fourier.fourierSin_mul_gaussian`.
-/

public noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped FourierTransform Real Convolution

namespace SFIT.Fourier

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NormedSpace ℂ E] in
/-- The `L¹` norm of the even extension is twice the `L¹` norm on `(0, ∞)`.
GAPS and Synopsis 2.12. -/
theorem integral_norm_evenExtension (f : ℝ → E) :
    ∫ x, ‖evenExtension f x‖ = 2 * ∫ x in Ioi (0 : ℝ), ‖f x‖ := by
  simpa only [evenExtension_apply, smul_eq_mul] using
    integral_comp_abs_eq_two_smul (fun x => ‖f x‖)

/-- **Bound for the cosine transform** (Synopsis 2.12(a)): `‖𝓕_c f(ξ)‖ ≤ 2 ∫₀^∞ ‖f‖` for `f`
integrable on `(0, ∞)`. Debnath–Bhatta, Theorem 2.14.2, pp. 101–102. GAPS 2.12. -/
theorem norm_fourierCos_le {f : ℝ → E} (hf : IntegrableOn f (Ioi 0)) (ξ : ℝ) :
    ‖fourierCos f ξ‖ ≤ 2 * ∫ x in Ioi (0 : ℝ), ‖f x‖ := by
  rw [fourierCos_eq_fourier_evenExtension hf, ← integral_norm_evenExtension]
  exact Real.norm_fourier_le_integral_norm _ _

/-- **Bound for the sine transform** (Synopsis 2.12(a)): `‖𝓕_s f(ξ)‖ ≤ 2 ∫₀^∞ ‖f‖` for `f`
integrable on `(0, ∞)`. GAPS 2.12. -/
theorem norm_fourierSin_le {f : ℝ → E} (hf : IntegrableOn f (Ioi 0)) (ξ : ℝ) :
    ‖fourierSin f ξ‖ ≤ 2 * ∫ x in Ioi (0 : ℝ), ‖f x‖ := by
  rw [fourierSin_eq_I_smul_fourier_oddExtension hf, norm_smul, Complex.norm_I, one_mul]
  refine (Real.norm_fourier_le_integral_norm _ _).trans_eq ?_
  rw [← integral_norm_evenExtension]
  refine integral_congr_ae ?_
  filter_upwards [volume.ae_ne (0 : ℝ)] with x hx
  rcases hx.lt_or_gt with hx | hx
  · rw [oddExtension_of_neg f hx, evenExtension_apply, abs_of_neg hx, norm_neg]
  · rw [oddExtension_of_pos f hx, evenExtension_apply, abs_of_pos hx]

/-- **Continuity of the cosine transform** (Synopsis 2.12(a)) for `f` integrable on `(0, ∞)`.
GAPS 2.12. -/
theorem continuous_fourierCos {f : ℝ → E} (hf : IntegrableOn f (Ioi 0)) :
    Continuous (fourierCos f) := by
  rw [funext (fourierCos_eq_fourier_evenExtension hf)]
  exact (integrable_evenExtension hf).continuous_fourier

/-- **Continuity of the sine transform** (Synopsis 2.12(a)) for `f` integrable on `(0, ∞)`.
GAPS 2.12. -/
theorem continuous_fourierSin {f : ℝ → E} (hf : IntegrableOn f (Ioi 0)) :
    Continuous (fourierSin f) := by
  rw [funext (fourierSin_eq_I_smul_fourier_oddExtension hf)]
  exact (integrable_oddExtension hf).continuous_fourier.const_smul _

/-- **Riemann–Lebesgue lemma for the cosine transform** (Synopsis 2.12(a)): `𝓕_c f(ξ) → 0` as
`|ξ| → ∞`, for `f` integrable on `(0, ∞)`. GAPS 2.12. -/
theorem tendsto_fourierCos_cocompact {f : ℝ → E} (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fourierCos f) (cocompact ℝ) (𝓝 0) := by
  rw [funext (fourierCos_eq_fourier_evenExtension hf)]
  exact Real.zero_at_infty_fourier _

/-- **Riemann–Lebesgue lemma for the sine transform** (Synopsis 2.12(a)): `𝓕_s f(ξ) → 0` as
`|ξ| → ∞`, for `f` integrable on `(0, ∞)`. GAPS 2.12. -/
theorem tendsto_fourierSin_cocompact {f : ℝ → E} (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fourierSin f) (cocompact ℝ) (𝓝 0) := by
  rw [funext (fourierSin_eq_I_smul_fourier_oddExtension hf)]
  simpa using (Real.zero_at_infty_fourier (oddExtension f)).const_smul Complex.I

end General

/-! ### Inversion at points of bounded variation -/

/-- `√(2π) · √(π/2) = π`. GAPS and Synopsis 2.12. -/
private theorem sqrt_two_mul_pi_mul_sqrt_pi_div_two :
    Real.sqrt (2 * π) * Real.sqrt (π / 2) = π := by
  rw [← Real.sqrt_mul (by positivity), show 2 * π * (π / 2) = π ^ 2 by field_simp,
    Real.sqrt_sq Real.pi_pos.le]

/-- The partial inversion integral of the cosine transform in the DLMF normalization.
GAPS and Synopsis 2.12. -/
theorem two_mul_intervalIntegral_fourierCos_mul_cos (f : ℝ → ℂ) (x R : ℝ) :
    2 * ∫ ξ in (0 : ℝ)..R, fourierCos f ξ * Real.cos (2 * π * x * ξ) =
      (Real.sqrt (2 / π) : ℂ) * ∫ s in (0 : ℝ)..(2 * π * R),
        DLMF.AlgebraicAnalytic.fourierCosTransform f s * Real.cos (x * s) := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := R)
    (fun s => DLMF.AlgebraicAnalytic.fourierCosTransform f s * (Real.cos (x * s) : ℂ))
    (by positivity : (2 * π : ℝ) ≠ 0)
  have hint : ∀ ξ : ℝ, fourierCos f ξ * (Real.cos (2 * π * x * ξ) : ℂ) =
      (Real.sqrt (2 * π) : ℂ) * (DLMF.AlgebraicAnalytic.fourierCosTransform f (2 * π * ξ) *
        (Real.cos (x * (2 * π * ξ)) : ℂ)) := fun ξ => by
    rw [fourierCos_eq_fourierCosTransform, mul_assoc]
    congr 4
    ring
  rw [intervalIntegral.integral_congr fun ξ _ => hint ξ, intervalIntegral.integral_const_mul, h,
    mul_zero, Complex.real_smul]
  have hs : Real.sqrt (2 * π) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
  have hk : 2 * Real.sqrt (2 * π) * (2 * π)⁻¹ = Real.sqrt (2 / π) := by
    rw [mul_inv_eq_iff_eq_mul₀ (by positivity)]
    linear_combination (-Real.sqrt (2 * π)) * sqrt_two_mul_pi_mul_sqrt_two_div_pi +
      Real.sqrt (2 / π) * hs
  rw [← hk]
  push_cast
  ring

/-- **Inversion of the cosine transform** (Synopsis 2.12(b); `GAPS.md` entry 2.12). Let `f` be
integrable on `(0, ∞)`, `x > 0`, `δ > 0`, and let `f` have bounded variation on
`[x - δ, x + δ]` with one-sided limits `f(x+0) = a` and `f(x-0) = b`. Then
`2 ∫₀^R 𝓕_c f(ξ) cos(2πxξ) dξ → (a + b)/2` as `R → ∞`. Debnath–Bhatta, *Integral Transforms and
Their Applications*, (2.2.8), p. 18; the DLMF form is lean-DLMF's
`DLMF.AlgebraicAnalytic.tendsto_fourierCosTransform_inversion` (DLMF 1.14.11). -/
theorem tendsto_fourierCos_inversion {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0))
    {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ)
    (hbv : BoundedVariationOn f (Icc (x - δ) (x + δ))) {a b : ℂ}
    (ha : Tendsto f (𝓝[>] x) (𝓝 a)) (hb : Tendsto f (𝓝[<] x) (𝓝 b)) :
    Tendsto (fun R : ℝ => 2 * ∫ ξ in (0 : ℝ)..R, fourierCos f ξ * Real.cos (2 * π * x * ξ))
      atTop (𝓝 ((a + b) / 2)) := by
  refine ((DLMF.AlgebraicAnalytic.tendsto_fourierCosTransform_inversion hf hx hδ hbv ha hb).comp
    (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < 2 * π))).congr fun R => ?_
  exact (two_mul_intervalIntegral_fourierCos_mul_cos f x R).symm

/-- The partial inversion integral of the sine transform in the DLMF normalization.
GAPS and Synopsis 2.12. -/
theorem two_mul_intervalIntegral_fourierSin_mul_sin (f : ℝ → ℂ) (x R : ℝ) :
    2 * ∫ ξ in (0 : ℝ)..R, fourierSin f ξ * Real.sin (2 * π * x * ξ) =
      (Real.sqrt (2 / π) : ℂ) * ∫ s in (0 : ℝ)..(2 * π * R),
        DLMF.AlgebraicAnalytic.fourierSinTransform f s * Real.sin (x * s) := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := R)
    (fun s => DLMF.AlgebraicAnalytic.fourierSinTransform f s * (Real.sin (x * s) : ℂ))
    (by positivity : (2 * π : ℝ) ≠ 0)
  have hint : ∀ ξ : ℝ, fourierSin f ξ * (Real.sin (2 * π * x * ξ) : ℂ) =
      (Real.sqrt (2 * π) : ℂ) * (DLMF.AlgebraicAnalytic.fourierSinTransform f (2 * π * ξ) *
        (Real.sin (x * (2 * π * ξ)) : ℂ)) := fun ξ => by
    rw [fourierSin_eq_fourierSinTransform, mul_assoc]
    congr 4
    ring
  rw [intervalIntegral.integral_congr fun ξ _ => hint ξ, intervalIntegral.integral_const_mul, h,
    mul_zero, Complex.real_smul]
  have hs : Real.sqrt (2 * π) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
  have hk : 2 * Real.sqrt (2 * π) * (2 * π)⁻¹ = Real.sqrt (2 / π) := by
    rw [mul_inv_eq_iff_eq_mul₀ (by positivity)]
    linear_combination (-Real.sqrt (2 * π)) * sqrt_two_mul_pi_mul_sqrt_two_div_pi +
      Real.sqrt (2 / π) * hs
  rw [← hk]
  push_cast
  ring

/-- **Inversion of the sine transform** (Synopsis 2.12(b); `GAPS.md` entry 2.12). Let `f` be
integrable on `(0, ∞)`, `x > 0`, `δ > 0`, and let `f` have bounded variation on
`[x - δ, x + δ]` with one-sided limits `f(x+0) = a` and `f(x-0) = b`. Then
`2 ∫₀^R 𝓕_s f(ξ) sin(2πxξ) dξ → (a + b)/2` as `R → ∞`. Debnath–Bhatta, *Integral Transforms and
Their Applications*, (2.2.9), p. 18; the DLMF form is lean-DLMF's
`DLMF.AlgebraicAnalytic.tendsto_fourierSinTransform_inversion` (DLMF 1.14.12). -/
theorem tendsto_fourierSin_inversion {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0))
    {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ)
    (hbv : BoundedVariationOn f (Icc (x - δ) (x + δ))) {a b : ℂ}
    (ha : Tendsto f (𝓝[>] x) (𝓝 a)) (hb : Tendsto f (𝓝[<] x) (𝓝 b)) :
    Tendsto (fun R : ℝ => 2 * ∫ ξ in (0 : ℝ)..R, fourierSin f ξ * Real.sin (2 * π * x * ξ))
      atTop (𝓝 ((a + b) / 2)) := by
  refine ((DLMF.AlgebraicAnalytic.tendsto_fourierSinTransform_inversion hf hx hδ hbv ha hb).comp
    (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < 2 * π))).congr fun R => ?_
  exact (two_mul_intervalIntegral_fourierSin_mul_sin f x R).symm

/-! ### The cosine convolution theorem -/

/-- The kernel identity behind the cosine convolution:
`g |x - y| + g |x + y| = g (|x| + y) + g ||x| - y|` for `y ≥ 0`. GAPS and Synopsis 2.12. -/
private theorem add_comp_abs_sub_comp_abs_add {E : Type*} [AddCommMagma E] (g : ℝ → E) (x : ℝ)
    {y : ℝ} (hy : 0 ≤ y) : g |x - y| + g |x + y| = g (|x| + y) + g (abs (|x| - y)) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (by linarith : 0 ≤ x + y), add_comm]
  · rw [abs_of_nonpos hx, abs_of_nonpos (by linarith : x - y ≤ 0), neg_sub,
      show y - x = -x + y by ring, ← abs_neg (x + y), neg_add']

/-- The cosine convolution `h(x) = ∫₀^∞ f(y) (g(x + y) + g(|x - y|)) dy` is, almost
everywhere, the convolution on `ℝ` of the even extensions of `f` and `g`.
GAPS and Synopsis 2.12. -/
theorem evenExtension_cosineConvolution_ae_eq {f g : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0))
    (hg : IntegrableOn g (Ioi 0)) :
    evenExtension (fun x => ∫ y in Ioi (0 : ℝ), f y * (g (x + y) + g |x - y|)) =ᵐ[volume]
      evenExtension f ⋆[ContinuousLinearMap.mul ℂ ℂ] evenExtension g := by
  filter_upwards [(integrable_evenExtension hf).ae_convolution_exists
    (ContinuousLinearMap.mul ℂ ℂ) (integrable_evenExtension hg)] with x hx
  rw [convolution_def, integral_eq_integral_Ioi_add_neg hx.integrable, evenExtension_apply]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy' : 0 ≤ y := le_of_lt hy
  simp only [ContinuousLinearMap.mul_apply', evenExtension_apply, abs_neg, abs_of_nonneg hy',
    sub_neg_eq_add, ← mul_add]
  rw [add_comp_abs_sub_comp_abs_add g x hy', add_comm]

/-- **Integrability of the cosine convolution** (Synopsis 2.12(c); `GAPS.md` entry 2.12): for
`f`, `g` integrable on `(0, ∞)`, `h(x) = ∫₀^∞ f(y) (g(x + y) + g(|x - y|)) dy` is integrable on
`(0, ∞)`. Debnath–Bhatta, *Integral Transforms and Their Applications*, Theorem 2.14.2,
pp. 101–102. -/
theorem integrableOn_cosineConvolution {f g : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0))
    (hg : IntegrableOn g (Ioi 0)) :
    IntegrableOn (fun x => ∫ y in Ioi (0 : ℝ), f y * (g (x + y) + g |x - y|)) (Ioi 0) :=
  integrable_evenExtension_iff.1 <| ((integrable_evenExtension hf).integrable_convolution
    (ContinuousLinearMap.mul ℂ ℂ) (integrable_evenExtension hg)).congr
      (evenExtension_cosineConvolution_ae_eq hf hg).symm

/-- **The cosine convolution theorem** (Synopsis 2.12(c); `GAPS.md` entry 2.12): for `f`, `g`
integrable on `(0, ∞)`, `𝓕_c[∫₀^∞ f(y) (g(· + y) + g(|· - y|)) dy] = 𝓕_c f · 𝓕_c g`.
Debnath–Bhatta, *Integral Transforms and Their Applications*, Theorem 2.14.2, pp. 101–102. -/
theorem fourierCos_cosineConvolution {f g : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0))
    (hg : IntegrableOn g (Ioi 0)) (ξ : ℝ) :
    fourierCos (fun x => ∫ y in Ioi (0 : ℝ), f y * (g (x + y) + g |x - y|)) ξ =
      fourierCos f ξ * fourierCos g ξ := by
  rw [fourierCos_eq_fourier_evenExtension (integrableOn_cosineConvolution hf hg),
    Real.fourier_congr_ae (evenExtension_cosineConvolution_ae_eq hf hg),
    Real.fourier_mul_convolution_eq (integrable_evenExtension hf) (integrable_evenExtension hg),
    fourierCos_eq_fourier_evenExtension hf, fourierCos_eq_fourier_evenExtension hg]

/-! ### Cosine and sine pairs -/

/-- For `Re a > 0` and real `ξ`, `a² + ξ² ≠ 0`. GAPS and Synopsis 2.15. -/
private theorem sq_add_ofReal_sq_ne_zero {a : ℂ} (ha : 0 < a.re) (ξ : ℝ) :
    a ^ 2 + (ξ : ℂ) ^ 2 ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im, mul_zero, zero_mul,
    sub_zero, add_zero] at him hre
  have him' : a.im = 0 := by nlinarith
  rw [him'] at hre
  nlinarith [sq_nonneg ξ]

/-- `(√(2π) : ℂ) · √(2/π) = 2`. GAPS and Synopsis 2.15. -/
private theorem ofReal_sqrt_two_mul_pi_mul_sqrt_two_div_pi :
    (Real.sqrt (2 * π) : ℂ) * (Real.sqrt (2 / π) : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, sqrt_two_mul_pi_mul_sqrt_two_div_pi, Complex.ofReal_ofNat]

/-- `(√(2π) : ℂ) · √(π/2) = π`. GAPS and Synopsis 2.15. -/
private theorem ofReal_sqrt_two_mul_pi_mul_sqrt_pi_div_two :
    (Real.sqrt (2 * π) : ℂ) * (Real.sqrt (π / 2) : ℂ) = π := by
  rw [← Complex.ofReal_mul, sqrt_two_mul_pi_mul_sqrt_pi_div_two]

/-- Multiplication by `2π` preserves the open right half-plane.
Synopsis 2.15, GAPS.md entry 2.15. Debnath–Bhatta, Example 2.13.1, pp. 98–99. -/
private theorem re_two_pi_mul_pos {a : ℂ} (ha : 0 < a.re) : 0 < (2 * π * a).re := by
  have : (2 * π * a).re = 2 * π * a.re := by simp
  rw [this]
  positivity

/-- The exponential `e^{-2πax}` in the form used by lean-DLMF. GAPS and Synopsis 2.15. -/
private theorem exp_neg_two_pi_mul_eq (a : ℂ) : (fun x : ℝ => Complex.exp (-(2 * π * a * x))) =
    fun t : ℝ => Complex.exp (-(2 * π * a) * t) := by
  funext t
  ring_nf

/-- Scaling the denominator `(2πa)² + (2πξ)²`. GAPS and Synopsis 2.15. -/
private theorem two_pi_mul_sq_add_sq (a : ℂ) (ξ : ℝ) :
    (2 * π * a) ^ 2 + ((2 * π * ξ : ℝ) : ℂ) ^ 2 = (2 * π) ^ 2 * (a ^ 2 + ξ ^ 2) := by
  push_cast
  ring

/-- **Cosine transform of the exponential** (Synopsis 2.15; `GAPS.md` entry 2.15): for
`Re a > 0`, `𝓕_c(e^{-2πax})(ξ) = a/(π(a² + ξ²))`. Debnath–Bhatta, *Integral Transforms and
Their Applications*, Example 2.13.1, pp. 98–99; lean-DLMF's
`DLMF.AlgebraicAnalytic.fourierCosTransform_exp_neg`. -/
theorem fourierCos_exp_neg {a : ℂ} (ha : 0 < a.re) (ξ : ℝ) :
    fourierCos (fun x : ℝ => Complex.exp (-(2 * π * a * x))) ξ = a / (π * (a ^ 2 + ξ ^ 2)) := by
  rw [fourierCos_eq_fourierCosTransform, exp_neg_two_pi_mul_eq,
    DLMF.AlgebraicAnalytic.fourierCosTransform_exp_neg (re_two_pi_mul_pos ha), ← mul_assoc,
    ofReal_sqrt_two_mul_pi_mul_sqrt_two_div_pi]
  have hne := sq_add_ofReal_sq_ne_zero ha ξ
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [two_pi_mul_sq_add_sq]
  field_simp

/-- **Sine transform of the exponential** (Synopsis 2.15; `GAPS.md` entry 2.15): for
`Re a > 0`, `𝓕_s(e^{-2πax})(ξ) = ξ/(π(a² + ξ²))`. Debnath–Bhatta, *Integral Transforms and
Their Applications*, Example 2.13.1, pp. 98–99; lean-DLMF's
`DLMF.AlgebraicAnalytic.fourierSinTransform_exp_neg`. -/
theorem fourierSin_exp_neg {a : ℂ} (ha : 0 < a.re) (ξ : ℝ) :
    fourierSin (fun x : ℝ => Complex.exp (-(2 * π * a * x))) ξ = ξ / (π * (a ^ 2 + ξ ^ 2)) := by
  rw [fourierSin_eq_fourierSinTransform, exp_neg_two_pi_mul_eq,
    DLMF.AlgebraicAnalytic.fourierSinTransform_exp_neg (re_two_pi_mul_pos ha), ← mul_assoc,
    ofReal_sqrt_two_mul_pi_mul_sqrt_two_div_pi]
  have hne := sq_add_ofReal_sq_ne_zero ha ξ
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [two_pi_mul_sq_add_sq]
  field_simp
  push_cast
  ring

/-- **Cosine transform of the Cauchy kernel** (Synopsis 2.15; `GAPS.md` entry 2.15): for
`Re a > 0` and `ξ > 0`, `𝓕_c((x² + a²)⁻¹)(ξ) = (π/a) e^{-2πaξ}`. The synopsis assumes `a > 0`.
Debnath–Bhatta, *Integral Transforms and Their Applications*, pp. 98–99; lean-DLMF's
`DLMF.AlgebraicAnalytic.fourierCosTransform_inv_sq_add_sq`. -/
theorem fourierCos_inv_sq_add_sq {a : ℂ} (ha : 0 < a.re) {ξ : ℝ} (hξ : 0 < ξ) :
    fourierCos (fun x : ℝ => ((x : ℂ) ^ 2 + a ^ 2)⁻¹) ξ =
      π / a * Complex.exp (-(2 * π * a * ξ)) := by
  have hfun : (fun x : ℝ => ((x : ℂ) ^ 2 + a ^ 2)⁻¹) = fun t : ℝ => 1 / (a ^ 2 + t ^ 2) := by
    funext t
    rw [one_div, add_comm]
  rw [fourierCos_eq_fourierCosTransform, hfun,
    DLMF.AlgebraicAnalytic.fourierCosTransform_inv_sq_add_sq ha (by positivity), mul_div_assoc,
    ← mul_assoc, ofReal_sqrt_two_mul_pi_mul_sqrt_pi_div_two,
    show -a * ((2 * π * ξ : ℝ) : ℂ) = -(2 * π * a * ξ) by push_cast; ring]
  ring

/-- **The improper sine integral of `x/(x² + a²)`** (Synopsis 2.15; `GAPS.md` entry 2.15): for
`Re a > 0` and `ξ > 0`, `2 ∫₀^R sin(2πxξ) x/(x² + a²) dx → π e^{-2πaξ}` as `R → ∞`. The
integrand is not absolutely integrable, so the limit form is the meaningful one.
Debnath–Bhatta, *Integral Transforms and Their Applications*, pp. 98–99; lean-DLMF's
`DLMF.AlgebraicAnalytic.tendsto_fourierSinTransform_div_sq_add_sq`. -/
theorem tendsto_sin_div_sq_add_sq {a : ℂ} (ha : 0 < a.re) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun R : ℝ => 2 * ∫ x in (0 : ℝ)..R,
        Real.sin (2 * π * x * ξ) * ((x : ℂ) / ((x : ℂ) ^ 2 + a ^ 2)))
      atTop (𝓝 (π * Complex.exp (-(2 * π * a * ξ)))) := by
  have h := (DLMF.AlgebraicAnalytic.tendsto_fourierSinTransform_div_sq_add_sq ha
    (by positivity : 0 < 2 * π * ξ)).const_mul (Real.sqrt (2 * π) : ℂ)
  rw [← mul_assoc, ofReal_sqrt_two_mul_pi_mul_sqrt_pi_div_two,
    show -a * ((2 * π * ξ : ℝ) : ℂ) = -(2 * π * a * ξ) by push_cast; ring] at h
  refine h.congr fun R => ?_
  rw [← mul_assoc, ofReal_sqrt_two_mul_pi_mul_sqrt_two_div_pi]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [mul_comm, add_comm (a ^ 2)]
  congr 3
  ring

/-- `(√(2π) : ℂ) · (2π)^s = (2π)^{s + 1/2}` as complex powers of the positive real `2π`.
GAPS and Synopsis 2.15. -/
private theorem ofReal_sqrt_two_mul_pi_mul_cpow (s : ℝ) :
    (Real.sqrt (2 * π) : ℂ) * (2 * π : ℂ) ^ (s : ℂ) = ((2 * π) ^ (s + 1 / 2) : ℝ) := by
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow h2π,
    ← Complex.ofReal_mul, Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity), add_comm]

/-- **The Gaussian is self-dual under the cosine transform** (Synopsis 2.15; `GAPS.md`
entry 2.15): `𝓕_c(e^{-πx²}) = e^{-πξ²}`. Debnath–Bhatta, *Integral Transforms and Their
Applications*, pp. 98–99; lean-DLMF's `DLMF.AlgebraicAnalytic.fourierCosTransform_gaussian`. -/
theorem fourierCos_gaussian (ξ : ℝ) :
    fourierCos (fun x : ℝ => Complex.exp (-(π * x ^ 2))) ξ = Complex.exp (-(π * ξ ^ 2)) := by
  have hπ : (0 : ℝ) < (π : ℂ).re := by simpa using Real.pi_pos
  have hfun : (fun x : ℝ => Complex.exp (-(π * x ^ 2))) =
      fun t : ℝ => Complex.exp (-(π : ℂ) * t ^ 2) := by
    funext t
    ring_nf
  rw [fourierCos_eq_fourierCosTransform, hfun,
    DLMF.AlgebraicAnalytic.fourierCosTransform_gaussian hπ, ← mul_assoc,
    show (-(1 / 2 : ℂ)) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring,
    ofReal_sqrt_two_mul_pi_mul_cpow]
  have hπ0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [show (-(1 / 2) + 1 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero, Complex.ofReal_one, one_mul]
  congr 1
  push_cast
  field_simp
  ring

/-- **`x e^{-πx²}` is self-dual under the sine transform** (Synopsis 2.15; `GAPS.md`
entry 2.15): `𝓕_s(x e^{-πx²}) = ξ e^{-πξ²}`. Debnath–Bhatta, *Integral Transforms and Their
Applications*, pp. 98–99; lean-DLMF's `DLMF.AlgebraicAnalytic.fourierSinTransform_mul_gaussian`. -/
theorem fourierSin_mul_gaussian (ξ : ℝ) :
    fourierSin (fun x : ℝ => x * Complex.exp (-(π * x ^ 2))) ξ =
      ξ * Complex.exp (-(π * ξ ^ 2)) := by
  have hπ : (0 : ℝ) < (π : ℂ).re := by simpa using Real.pi_pos
  have hfun : (fun x : ℝ => x * Complex.exp (-(π * x ^ 2))) =
      fun t : ℝ => t * Complex.exp (-(π : ℂ) * t ^ 2) := by
    funext t
    ring_nf
  rw [fourierSin_eq_fourierSinTransform, hfun,
    DLMF.AlgebraicAnalytic.fourierSinTransform_mul_gaussian hπ, ← mul_assoc, ← mul_assoc,
    show (-(3 / 2 : ℂ)) = ((-(3 / 2) : ℝ) : ℂ) by push_cast; ring,
    ofReal_sqrt_two_mul_pi_mul_cpow]
  have hπ0 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [show (-(3 / 2) + 1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
    show -(((2 * π * ξ : ℝ) : ℂ)) ^ 2 / (4 * π) = -(π * ξ ^ 2) by push_cast; field_simp; ring]
  push_cast
  field_simp

end SFIT.Fourier
