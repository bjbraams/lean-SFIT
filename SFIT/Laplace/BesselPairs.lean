/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Laplace.Basic
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import SFIT.Laplace.Pairs

/-!
# Laplace transforms of Bessel functions, the heat kernel and the complementary error function

With `a > 0`, `re s > 0` and `R = (s² + a²)^{1/2}` principal:
`𝓛 [J_ν(at)] (s) = (R - s)^ν / (a^ν R)`
for `re ν > -1`; `𝓛 [J_ν(at)/t] (s) = (R - s)^ν / (ν a^ν)` for `re ν > 0`;
`𝓛 [t^ν J_ν(at)] (s) = 2^ν a^ν Γ(ν + 1/2) / (√π (s² + a²)^{ν + 1/2})` for `re ν > -1/2`;
`𝓛 [J₀](0) = 1`, not absolutely, and `J₀ * J₀ = sin`; `𝓛 [t^{ν/2} J_ν(a√t)] (s) =
(a/2)^ν e^{-a²/(4s)} s^{-ν-1}`; and with `ψ_a(t) = a/(2√π) t^{-3/2} e^{-a²/(4t)}`:
`𝓛 ψ_a (s) = e^{-a√s}`, `𝓛 [(πt)^{-1/2} e^{-a²/(4t)}] (s) = e^{-a√s}/√s`,
`𝓛 [erfc(a/(2√t))] (s) = e^{-a√s}/s` and `ψ_a * ψ_b = ψ_{a+b}`. Doetsch, *Introduction to the
Theory and Application of the Laplace Transformation*, table, p. 319, nos. 32–34, and p. 320,
nos. 35, 47–50 and 53, and pp. 56–57; Oberhettinger–Badii, *Tables of Laplace Transforms*,
Part I, formula 14.1, p. 134; Schiff, *The Laplace Transform: Theory and Applications*, p. 98.
Synopsis 5.13, 5.14 and 5.15; `GAPS.md` entry 5.13. The Bessel function is Mathlib's
`Complex.besselJ`, the complementary error function TauCeti's `TauCeti.Real.erfc`.

## Main results

* `SFIT.Laplace.integral_exp_neg_mul_sq_sub_div_sq`: the Gaussian completion
  `∫₀^∞ exp(-β² x² - γ²/x²) dx = √π/(2β) exp(-2βγ)`.
* `SFIT.Laplace.hasLaplace_cpow_mul_besselJ_sqrt`.
* The heat kernel, the Gaussian half-line integral, `erfc` and `ψ_a * ψ_b` are in
  `SFIT.Laplace.HeatKernel`.
* Admitted: `hasLaplace_besselJ_mul`, `hasLaplace_besselJ_mul_div`,
  `hasLaplace_cpow_mul_besselJ_mul`, `hasLaplace_besselJ_zero_zero`,
  `not_laplaceIntegrable_besselJ_zero_zero`, `posConvolution_besselJ_zero`.
-/

public noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real

namespace SFIT.Laplace

section GaussianCompletion

/-- `x ↦ x⁻² exp(-γ² x⁻²)` is bounded by `e⁻¹ γ⁻²` for `γ > 0`. Synopsis 5.15; `GAPS.md`
entry 5.13. -/
lemma div_sq_mul_exp_neg_div_sq_le {γ x : ℝ} (hγ : 0 < γ) (hx : 0 < x) :
    x⁻¹ ^ 2 * Real.exp (-(γ ^ 2 * x⁻¹ ^ 2)) ≤ 1 / (γ ^ 2 * Real.exp 1) := by
  have hx0 : x ≠ 0 := hx.ne'
  have h := Real.mul_exp_neg_le_exp_neg_one (γ ^ 2 * x⁻¹ ^ 2)
  calc
    x⁻¹ ^ 2 * Real.exp (-(γ ^ 2 * x⁻¹ ^ 2))
        = (γ ^ 2)⁻¹ * (γ ^ 2 * x⁻¹ ^ 2 * Real.exp (-(γ ^ 2 * x⁻¹ ^ 2))) := by
          field_simp
    _ ≤ (γ ^ 2)⁻¹ * Real.exp (-1) :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.2 (sq_nonneg γ))
    _ = 1 / (γ ^ 2 * Real.exp 1) := by rw [Real.exp_neg, one_div]; field_simp

/-- `exp(-(β² x² + γ²/x²))` is continuous on `(0, ∞)`. Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma continuousOn_exp_neg_mul_sq_sub_div_sq {β γ : ℝ} :
    ContinuousOn (fun x : ℝ ↦ Real.exp (-(β ^ 2 * x ^ 2 + γ ^ 2 / x ^ 2))) (Ioi 0) := by
  have hpow : ContinuousOn (fun x : ℝ ↦ x ^ 2) (Ioi 0) := (continuous_pow 2).continuousOn
  have hfrac : ContinuousOn (fun x : ℝ ↦ γ ^ 2 / x ^ 2) (Ioi 0) :=
    continuousOn_const.div hpow fun x hx ↦ pow_ne_zero 2 hx.ne'
  exact Real.continuous_exp.comp_continuousOn
    ((continuousOn_const.mul hpow).add hfrac).neg

/-- `exp(-β² x²)` is integrable on `(0, ∞)` for `β > 0`. Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma integrableOn_exp_neg_sq {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(β ^ 2 * x ^ 2))) (Ioi 0) := by
  refine ((integrable_exp_neg_mul_sq (pow_pos hβ 2)).integrableOn).congr_fun
    (fun _ _ ↦ ?_) measurableSet_Ioi
  dsimp
  rw [← neg_mul_eq_neg_mul]

/-- The integrand `exp(-(β² x² + γ²/x²))` is integrable on `(0, ∞)` for `β > 0`.
Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma integrableOn_exp_neg_mul_sq_sub_div_sq {β γ : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(β ^ 2 * x ^ 2 + γ ^ 2 / x ^ 2))) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_exp_neg_sq hβ)
    ((continuousOn_exp_neg_mul_sq_sub_div_sq (β := β) (γ := γ)).aestronglyMeasurable
      measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (_hx : 0 < x)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  refine Real.exp_le_exp.2 ?_
  have hnonneg : 0 ≤ γ ^ 2 / x ^ 2 := div_nonneg (sq_nonneg γ) (sq_nonneg x)
  linarith

/-- Half-line Gaussian `∫₀^∞ exp(-β² x²) dx = √π / (2β)` for `β > 0`. Synopsis 5.15;
`GAPS.md` entry 5.13. -/
lemma integral_exp_neg_mul_sq_Ioi {β : ℝ} (hβ : 0 < β) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(β ^ 2 * x ^ 2)) = Real.sqrt π / (2 * β) := by
  have hfun : (fun x : ℝ ↦ Real.exp (-(β ^ 2 * x ^ 2))) =
      fun x ↦ Real.exp (-β ^ 2 * x ^ 2) := by
    ext x; rw [neg_mul]
  rw [hfun, integral_gaussian_Ioi (β ^ 2), Real.sqrt_div Real.pi_nonneg, Real.sqrt_sq hβ.le]
  ring

/-- The involution `x ↦ (γ / β) / x` preserves `exp(-(β² x² + γ² / x²))` and gives
`∫ exp = (γ / β) ∫ exp / x²`. Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma integral_exp_neg_mul_sq_sub_div_sq_eq_mul_div_sq {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(β ^ 2 * x ^ 2 + γ ^ 2 / x ^ 2)) =
      (γ / β) * ∫ x in Ioi (0 : ℝ),
        Real.exp (-(β ^ 2 * x ^ 2 + γ ^ 2 / x ^ 2)) / x ^ 2 := by
  set c : ℝ := γ / β
  have hc : 0 < c := div_pos hγ hβ
  have hφ : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ c / u) (-c / x ^ 2) (Ioi 0) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.ne'
    have hd := ((hasDerivAt_inv hx0).const_mul c).hasDerivWithinAt (s := Ioi 0)
    have hfun : (fun u : ℝ ↦ c * u⁻¹) = fun u ↦ c / u := by
      ext u; rw [div_eq_mul_inv]
    have hder : c * -(x ^ 2)⁻¹ = -c / x ^ 2 := by
      rw [mul_neg, neg_mul_eq_neg_mul, div_eq_mul_inv]
    rw [hfun] at hd
    rw [hder] at hd
    exact hd
  have hinj : InjOn (fun u : ℝ ↦ c / u) (Ioi 0) := by
    intro x hx y hy hxy
    have hx0 : x ≠ 0 := hx.ne'
    have hy0 : y ≠ 0 := hy.ne'
    field_simp at hxy
    exact hxy.symm
  have him : (fun u : ℝ ↦ c / u) '' Ioi 0 = Ioi 0 := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨c / y, div_pos hc hy, ?_⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact div_pos hc hx
    · field_simp
  set g : ℝ → ℝ := fun x ↦ Real.exp (-(β ^ 2 * x ^ 2 + γ ^ 2 / x ^ 2))
  have hint := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ hinj g
  rw [him] at hint
  have hgφ : ∀ x ∈ Ioi (0 : ℝ), g (c / x) = g x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.ne'
    unfold g
    congr 1
    have h1 : β ^ 2 * (c / x) ^ 2 = γ ^ 2 / x ^ 2 := by
      unfold c; field_simp
    have h2 : γ ^ 2 / (c / x) ^ 2 = β ^ 2 * x ^ 2 := by
      unfold c; field_simp
    linarith
  rw [hint]
  have hcongr : ∀ x ∈ Ioi (0 : ℝ),
      |-c / x ^ 2| • g (c / x) = c * (g x / x ^ 2) := by
    intro x hx
    have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
    have hneg : -c / x ^ 2 < 0 := div_neg_of_neg_of_pos (neg_lt_zero.2 hc) hx2
    rw [abs_of_neg hneg, hgφ x hx, smul_eq_mul]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]

/-- Derivative in `γ` of `exp(-(β² x² + γ² / x²))` for `x ≠ 0`. Synopsis 5.15; `GAPS.md`
entry 5.13. -/
lemma hasDerivAt_exp_neg_mul_sq_sub_div_sq {β x γ : ℝ} :
    HasDerivAt (fun γ : ℝ ↦ Real.exp (-(β ^ 2 * x ^ 2 + γ ^ 2 / x ^ 2)))
      (Real.exp (-(β ^ 2 * x ^ 2 + γ ^ 2 / x ^ 2)) * (-(2 * γ / x ^ 2))) γ := by
  have hpow : HasDerivAt (fun γ : ℝ ↦ γ ^ 2) (2 * γ) γ := by simpa using hasDerivAt_pow 2 γ
  have hinner : HasDerivAt (fun γ : ℝ ↦ β ^ 2 * x ^ 2 + γ ^ 2 / x ^ 2)
      (2 * γ / x ^ 2) γ := by
    simpa [div_eq_mul_inv] using (hpow.div_const (x ^ 2)).const_add (β ^ 2 * x ^ 2)
  simpa [mul_comm] using hinner.neg.exp

/-- On a right neighborhood of `γ₀ > 0`, the `γ`-derivative is dominated by a multiple of
`exp(-β² x²)`. Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma norm_deriv_exp_neg_mul_sq_sub_div_sq_le {β γ₀ δ x : ℝ} (hγ₀ : 0 < γ₀)
    (hδ : γ₀ / 2 < δ) (hx : 0 < x) :
    ‖Real.exp (-(β ^ 2 * x ^ 2 + δ ^ 2 / x ^ 2)) * (-(2 * δ / x ^ 2))‖ ≤
      (4 / (γ₀ * Real.exp 1)) * Real.exp (-(β ^ 2 * x ^ 2)) := by
  have hδ0 : 0 < δ := by linarith
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_neg,
    abs_of_pos (div_pos (mul_pos two_pos hδ0) hx2)]
  have hsplit : Real.exp (-(β ^ 2 * x ^ 2 + δ ^ 2 / x ^ 2)) * (2 * δ / x ^ 2) =
      Real.exp (-(β ^ 2 * x ^ 2)) * (2 / δ) *
        (δ ^ 2 / x ^ 2 * Real.exp (-(δ ^ 2 / x ^ 2))) := by
    have happ : -(β ^ 2 * x ^ 2 + δ ^ 2 / x ^ 2) =
        -(β ^ 2 * x ^ 2) + -(δ ^ 2 / x ^ 2) := by ring
    rw [happ, Real.exp_add]
    field_simp
  rw [hsplit]
  have hmul := Real.mul_exp_neg_le_exp_neg_one (δ ^ 2 / x ^ 2)
  have hδle : 2 / δ ≤ 4 / γ₀ := by
    rw [div_le_div_iff₀ hδ0 hγ₀]
    linarith
  calc
    Real.exp (-(β ^ 2 * x ^ 2)) * (2 / δ) *
          (δ ^ 2 / x ^ 2 * Real.exp (-(δ ^ 2 / x ^ 2)))
        ≤ Real.exp (-(β ^ 2 * x ^ 2)) * (2 / δ) * Real.exp (-1) := by
          gcongr
    _ ≤ Real.exp (-(β ^ 2 * x ^ 2)) * (4 / γ₀) * Real.exp (-1) := by gcongr
    _ = (4 / (γ₀ * Real.exp 1)) * Real.exp (-(β ^ 2 * x ^ 2)) := by
          rw [Real.exp_neg]
          field_simp
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Differentiation under the integral sign for `J(γ) = ∫₀^∞ exp(-(β² x² + γ²/x²)) dx`.
Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma hasDerivAt_integral_exp_neg_mul_sq_sub_div_sq {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    HasDerivAt (fun γ : ℝ ↦ ∫ x in Ioi (0 : ℝ),
        Real.exp (-(β ^ 2 * x ^ 2 + γ ^ 2 / x ^ 2)))
      (∫ x in Ioi (0 : ℝ),
        Real.exp (-(β ^ 2 * x ^ 2 + γ ^ 2 / x ^ 2)) * (-(2 * γ / x ^ 2))) γ := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let s : Set ℝ := Ioo (γ / 2) (γ + 1)
  have hs : s ∈ 𝓝 γ := Ioo_mem_nhds (half_lt_self hγ) (lt_add_one γ)
  let F : ℝ → ℝ → ℝ := fun δ x ↦ Real.exp (-(β ^ 2 * x ^ 2 + δ ^ 2 / x ^ 2))
  let F' : ℝ → ℝ → ℝ := fun δ x ↦ F δ x * (-(2 * δ / x ^ 2))
  have hmeas : ∀ᶠ δ in 𝓝 γ, AEStronglyMeasurable (F δ) μ :=
    Eventually.of_forall fun δ ↦
      (continuousOn_exp_neg_mul_sq_sub_div_sq (β := β) (γ := δ)).aestronglyMeasurable
        measurableSet_Ioi
  have hFint : Integrable (F γ) μ := integrableOn_exp_neg_mul_sq_sub_div_sq hβ
  have hF'meas : AEStronglyMeasurable (F' γ) μ := by
    have hpow : ContinuousOn (fun x : ℝ ↦ x ^ 2) (Ioi 0) := (continuous_pow 2).continuousOn
    refine ((continuousOn_exp_neg_mul_sq_sub_div_sq (β := β) (γ := γ)).mul
        (ContinuousOn.neg (continuousOn_const.div hpow fun x hx ↦
          pow_ne_zero 2 hx.ne'))).aestronglyMeasurable measurableSet_Ioi
  have hbound : ∀ᵐ x ∂μ, ∀ δ ∈ s, ‖F' δ x‖ ≤
      (4 / (γ * Real.exp 1)) * Real.exp (-(β ^ 2 * x ^ 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx δ hδ
    exact norm_deriv_exp_neg_mul_sq_sub_div_sq_le hγ hδ.1 hx
  have hboundint : Integrable
      (fun x : ℝ ↦ (4 / (γ * Real.exp 1)) * Real.exp (-(β ^ 2 * x ^ 2))) μ :=
    (integrableOn_exp_neg_sq hβ).const_mul _
  have hdiff : ∀ᵐ x ∂μ, ∀ δ ∈ s, HasDerivAt (F · x) (F' δ x) δ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _hx δ _
    exact hasDerivAt_exp_neg_mul_sq_sub_div_sq (β := β) (x := x) (γ := δ)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) hs hmeas hFint hF'meas
    hbound hboundint hdiff).2

/-- `J'(γ) = -2β J(γ)` for `β, γ > 0`. Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma hasDerivAt_integral_exp_neg_mul_sq_sub_div_sq_eq {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    HasDerivAt (fun γ : ℝ ↦ ∫ x in Ioi (0 : ℝ),
        Real.exp (-(β ^ 2 * x ^ 2 + γ ^ 2 / x ^ 2)))
      (-2 * β * ∫ x in Ioi (0 : ℝ), Real.exp (-(β ^ 2 * x ^ 2 + γ ^ 2 / x ^ 2))) γ := by
  have hraw := hasDerivAt_integral_exp_neg_mul_sq_sub_div_sq hβ hγ
  have hI : (∫ x in Ioi (0 : ℝ),
        Real.exp (-(β ^ 2 * x ^ 2 + γ ^ 2 / x ^ 2)) / x ^ 2) =
      (β / γ) * ∫ x in Ioi (0 : ℝ), Real.exp (-(β ^ 2 * x ^ 2 + γ ^ 2 / x ^ 2)) := by
    rw [integral_exp_neg_mul_sq_sub_div_sq_eq_mul_div_sq hβ hγ]
    field_simp
  have hscale : ∀ x ∈ Ioi (0 : ℝ),
      Real.exp (-(β ^ 2 * x ^ 2 + γ ^ 2 / x ^ 2)) * (-(2 * γ / x ^ 2)) =
        -(2 * γ) * (Real.exp (-(β ^ 2 * x ^ 2 + γ ^ 2 / x ^ 2)) / x ^ 2) := by
    intro x _hx
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hscale, integral_const_mul, hI] at hraw
  convert hraw using 1
  field_simp

/-- `γ ↦ ∫₀^∞ exp(-(β² x² + γ²/x²)) dx` is continuous on `[0, ∞)`. Synopsis 5.15;
`GAPS.md` entry 5.13. -/
lemma continuousOn_integral_exp_neg_mul_sq_sub_div_sq {β : ℝ} (hβ : 0 < β) :
    ContinuousOn (fun γ : ℝ ↦ ∫ x in Ioi (0 : ℝ),
      Real.exp (-(β ^ 2 * x ^ 2 + γ ^ 2 / x ^ 2))) (Ici 0) := by
  refine continuousOn_of_dominated (μ := volume.restrict (Ioi 0))
    (fun γ _ ↦ (continuousOn_exp_neg_mul_sq_sub_div_sq (β := β) (γ := γ)).aestronglyMeasurable
      measurableSet_Ioi)
    (fun γ _ ↦ ?_) (integrableOn_exp_neg_sq hβ) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _hx
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine Real.exp_le_exp.2 ?_
    have hnonneg : 0 ≤ γ ^ 2 / x ^ 2 := div_nonneg (sq_nonneg γ) (sq_nonneg x)
    linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hpow : ContinuousOn (fun δ : ℝ ↦ δ ^ 2) (Ici 0) := (continuous_pow 2).continuousOn
    exact Real.continuous_exp.comp_continuousOn
      ((continuousOn_const.add (hpow.mul continuousOn_const)).neg)

/-- `exp(2βγ) ∫₀^∞ exp(-(β² x² + γ²/x²)) dx` is independent of `γ > 0` and equals the
Gaussian value `√π / (2β)`. Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma exp_mul_integral_exp_neg_mul_sq_sub_div_sq {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    Real.exp (2 * β * γ) *
        ∫ x in Ioi (0 : ℝ), Real.exp (-(β ^ 2 * x ^ 2 + γ ^ 2 / x ^ 2)) =
      Real.sqrt π / (2 * β) := by
  let J : ℝ → ℝ := fun δ ↦ ∫ x in Ioi (0 : ℝ),
    Real.exp (-(β ^ 2 * x ^ 2 + δ ^ 2 / x ^ 2))
  let φ : ℝ → ℝ := fun δ ↦ Real.exp (2 * β * δ) * J δ
  have hJcont : ContinuousOn J (Ici 0) := continuousOn_integral_exp_neg_mul_sq_sub_div_sq hβ
  have hφderiv : ∀ δ ∈ Ioi (0 : ℝ), HasDerivAt φ 0 δ := by
    intro δ hδ
    have hexp : HasDerivAt (fun δ ↦ Real.exp (2 * β * δ))
        (Real.exp (2 * β * δ) * (2 * β)) δ := by
      simpa using ((hasDerivAt_id δ).const_mul (2 * β)).exp
    have hmul := hexp.mul (hasDerivAt_integral_exp_neg_mul_sq_sub_div_sq_eq hβ hδ)
    convert hmul using 1
    ring
  have hconst : ∀ ε, 0 < ε → ε ≤ γ → φ γ = φ ε := by
    intro ε hε hεγ
    have hcont : ContinuousOn φ (Icc ε γ) := fun y hy ↦
      (hφderiv y (hε.trans_le hy.1)).continuousAt.continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := ε) (b := γ) hεγ
      hcont (fun y hy ↦ hφderiv y (hε.trans hy.1)) intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    exact sub_eq_zero.mp hftc.symm
  have hφ0 : φ 0 = Real.sqrt π / (2 * β) := by
    have hJ0 : J 0 = Real.sqrt π / (2 * β) := by
      refine (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_).trans
        (integral_exp_neg_mul_sq_Ioi hβ)
      rw [show (0 : ℝ) ^ 2 / _ ^ 2 = 0 by simp, add_zero]
    dsimp [φ]
    rw [mul_zero, Real.exp_zero, one_mul, hJ0]
  have hmem : Ioo (0 : ℝ) γ ∈ 𝓝[>] 0 := by
    rw [mem_nhdsWithin]
    refine ⟨Iio γ, isOpen_Iio, mem_Iio.mpr hγ, fun x hx ↦ ⟨hx.2, hx.1⟩⟩
  have htendγ : Tendsto φ (𝓝[>] 0) (𝓝 (φ γ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hmem] with ε hε
    exact hconst ε hε.1 hε.2.le
  have htend0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0)) := by
    have hexpw : ContinuousWithinAt (fun δ : ℝ ↦ Real.exp (2 * β * δ)) (Ici 0) 0 :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousWithinAt
    exact (hexpw.mul (hJcont.continuousWithinAt (by simp))).tendsto.mono_left
      (nhdsWithin_mono _ (Ioi_subset_Ici_self : Ioi (0 : ℝ) ⊆ Ici 0))
  exact (tendsto_nhds_unique htendγ htend0).trans hφ0

/-- Gaussian completion: for `β > 0` and `γ ≥ 0`,
`∫₀^∞ exp(-(β² x² + γ²/x²)) dx = √π / (2β) · exp(-2βγ)`. Synopsis 5.15; `GAPS.md`
entry 5.13. -/
lemma integral_exp_neg_mul_sq_sub_div_sq {β γ : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(β ^ 2 * x ^ 2 + γ ^ 2 / x ^ 2)) =
      Real.sqrt π / (2 * β) * Real.exp (-(2 * β * γ)) := by
  rcases hγ.eq_or_lt with rfl | hγ
  · rw [setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_, integral_exp_neg_mul_sq_Ioi hβ,
      mul_zero, neg_zero, Real.exp_zero, mul_one]
    rw [show (0 : ℝ) ^ 2 / _ ^ 2 = 0 by simp, add_zero]
  · have hne : Real.exp (2 * β * γ) ≠ 0 := Real.exp_ne_zero _
    apply mul_left_cancel₀ hne
    have hprod : Real.exp (2 * β * γ) * Real.exp (-(2 * β * γ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    set A : ℝ := Real.sqrt π / (2 * β)
    calc
      Real.exp (2 * β * γ) *
          ∫ x in Ioi (0 : ℝ), Real.exp (-(β ^ 2 * x ^ 2 + γ ^ 2 / x ^ 2))
          = A := exp_mul_integral_exp_neg_mul_sq_sub_div_sq hβ hγ
      _ = A * (Real.exp (2 * β * γ) * Real.exp (-(2 * β * γ))) := by rw [hprod, mul_one]
      _ = A * Real.exp (2 * β * γ) * Real.exp (-(2 * β * γ)) := (mul_assoc _ _ _).symm
      _ = Real.exp (2 * β * γ) * A * Real.exp (-(2 * β * γ)) := by rw [mul_comm A]
      _ = Real.exp (2 * β * γ) *
            (A * Real.exp (-(2 * β * γ))) := mul_assoc _ _ _

/-- At `t = x² > 0`, `2 x^{1} (π t)^{-1/2} exp(-σ t - a²/(4t))` is
`(2/√π) exp(-(σ x² + a²/(4 x²)))`. Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma two_mul_halfKernel_sq {σ a x : ℝ} (hx : 0 < x) :
    (2 * x ^ ((2 : ℝ) - 1)) *
        (Real.exp (-(σ * x ^ 2)) *
          ((π * x ^ 2) ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * x ^ 2))))) =
      (2 / Real.sqrt π) * Real.exp (-(σ * x ^ 2 + a ^ 2 / (4 * x ^ 2))) := by
  have hx0 : x ≠ 0 := hx.ne'
  have hpow : x ^ ((2 : ℝ) - 1) = x := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  have hπ : 0 ≤ π * x ^ 2 := mul_nonneg Real.pi_nonneg (sq_nonneg _)
  have hsqrt : Real.sqrt (π * x ^ 2) = Real.sqrt π * x := by
    rw [Real.sqrt_mul Real.pi_nonneg, Real.sqrt_sq hx.le]
  have hinv : (π * x ^ 2) ^ (-(1 / 2 : ℝ)) = (Real.sqrt π * x)⁻¹ := by
    rw [Real.rpow_neg hπ, ← Real.sqrt_eq_rpow, hsqrt]
  rw [hpow, hinv]
  have hcoef : 2 * x * (Real.sqrt π * x)⁻¹ = 2 / Real.sqrt π := by field_simp
  have hsum : -(σ * x ^ 2) + -(a ^ 2 / (4 * x ^ 2)) =
      -(σ * x ^ 2 + a ^ 2 / (4 * x ^ 2)) := by ring
  calc
    (2 * x) * (Real.exp (-(σ * x ^ 2)) *
          ((Real.sqrt π * x)⁻¹ * Real.exp (-(a ^ 2 / (4 * x ^ 2)))))
        = (2 * x * (Real.sqrt π * x)⁻¹) *
            (Real.exp (-(σ * x ^ 2)) * Real.exp (-(a ^ 2 / (4 * x ^ 2)))) := by ring
    _ = (2 / Real.sqrt π) *
          Real.exp (-(σ * x ^ 2) + -(a ^ 2 / (4 * x ^ 2))) := by
        rw [hcoef, ← Real.exp_add]
    _ = (2 / Real.sqrt π) *
          Real.exp (-(σ * x ^ 2 + a ^ 2 / (4 * x ^ 2))) := by rw [hsum]

/-- For `σ > 0` and `a ≥ 0`,
`∫₀^∞ exp(-σ t) (π t)^{-1/2} exp(-a²/(4t)) dt = exp(-a √σ) / √σ`.
Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma integral_exp_mul_pi_rpow_neg_half {σ a : ℝ} (hσ : 0 < σ) (ha : 0 ≤ a) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(σ * t)) *
        ((π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t)))) =
      Real.exp (-(a * Real.sqrt σ)) / Real.sqrt σ := by
  set g : ℝ → ℝ := fun t ↦ Real.exp (-(σ * t)) *
    ((π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t))))
  have hsub := integral_comp_rpow_Ioi_of_pos (p := (2 : ℝ)) (g := g) two_pos
  have hβ : 0 < Real.sqrt σ := Real.sqrt_pos.2 hσ
  have hpoint : ∀ x ∈ Ioi (0 : ℝ),
      (2 * x ^ ((2 : ℝ) - 1)) • g (x ^ (2 : ℝ)) =
        (2 / Real.sqrt π) *
          Real.exp (-(Real.sqrt σ ^ 2 * x ^ 2 + (a / 2) ^ 2 / x ^ 2)) := by
    intro x hx
    rw [smul_eq_mul, Real.rpow_two, two_mul_halfKernel_sq hx]
    have h4 : a ^ 2 / (4 * x ^ 2) = (a / 2) ^ 2 / x ^ 2 := by
      field_simp
      norm_num
    have hσx : σ * x ^ 2 = Real.sqrt σ ^ 2 * x ^ 2 := by
      conv_lhs => rw [← Real.sq_sqrt hσ.le]
    rw [h4, hσx]
  rw [← hsub, setIntegral_congr_fun measurableSet_Ioi hpoint, integral_const_mul,
    integral_exp_neg_mul_sq_sub_div_sq hβ (div_nonneg ha zero_le_two)]
  have hγ : 2 * Real.sqrt σ * (a / 2) = a * Real.sqrt σ := by ring
  rw [hγ]
  have hcoef : (2 / Real.sqrt π) * (Real.sqrt π / (2 * Real.sqrt σ)) =
      1 / Real.sqrt σ := by field_simp
  calc
    (2 / Real.sqrt π) * (Real.sqrt π / (2 * Real.sqrt σ) *
          Real.exp (-(a * Real.sqrt σ)))
        = ((2 / Real.sqrt π) * (Real.sqrt π / (2 * Real.sqrt σ))) *
            Real.exp (-(a * Real.sqrt σ)) := by ring
    _ = (1 / Real.sqrt σ) * Real.exp (-(a * Real.sqrt σ)) := by rw [hcoef]
    _ = Real.exp (-(a * Real.sqrt σ)) / Real.sqrt σ := by
          rw [one_div, mul_comm, ← div_eq_mul_inv]

/-- `exp(-σ t) (π t)^{-1/2} exp(-a²/(4t))` is integrable on `(0, ∞)` for `σ > 0`.
Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma integrableOn_exp_mul_pi_rpow_neg_half {σ a : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(σ * t)) *
      ((π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t))))) (Ioi 0) := by
  have hbase := integrableOn_rpow_mul_exp_neg_mul_rpow (s := -(1 / 2 : ℝ)) (p := 1)
    (b := σ) (by norm_num) one_pos hσ
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-(σ * t)) *
      ((π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t))))) (Ioi 0) := by
    have ht : ContinuousOn (fun t : ℝ ↦ t) (Ioi 0) := continuousOn_id
    have hπt : ContinuousOn (fun t : ℝ ↦ π * t) (Ioi 0) := continuousOn_const.mul ht
    have hr : ContinuousOn (fun t : ℝ ↦ (π * t) ^ (-(1 / 2 : ℝ))) (Ioi 0) :=
      hπt.rpow continuousOn_const fun t ht ↦ Or.inl (mul_pos Real.pi_pos ht).ne'
    have hdiv : ContinuousOn (fun t : ℝ ↦ a ^ 2 / (4 * t)) (Ioi 0) :=
      continuousOn_const.div (continuousOn_const.mul ht) fun t ht ↦ mul_ne_zero (by norm_num) ht.ne'
    exact ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul ht).neg).mul
      (hr.mul (Real.continuous_exp.comp_continuousOn hdiv.neg)))
  refine Integrable.mono' (hbase.const_mul (π ^ (-(1 / 2 : ℝ))))
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hnn : 0 ≤ Real.exp (-(σ * t)) *
      ((π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t)))) :=
    mul_nonneg (Real.exp_nonneg _)
      (mul_nonneg (Real.rpow_nonneg (mul_nonneg Real.pi_nonneg ht.le) _) (Real.exp_nonneg _))
  rw [Real.norm_of_nonneg hnn]
  have hle : Real.exp (-(a ^ 2 / (4 * t))) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) ht.le)))
  have hrpow : (π * t) ^ (-(1 / 2 : ℝ)) = π ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) :=
    Real.mul_rpow Real.pi_nonneg ht.le
  rw [hrpow]
  have hp : 0 ≤ π ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (Real.rpow_nonneg Real.pi_nonneg _) (Real.rpow_nonneg ht.le _)
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hp)
    (Real.exp_nonneg _)) ?_
  rw [mul_one, mul_comm (Real.exp (-(σ * t))), mul_assoc, Real.rpow_one,
    neg_mul_eq_neg_mul]

/-- On the positive real axis the half-kernel integral is the principal square root.
Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma integral_cexp_halfKernel_real {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) :
    ∫ t in Ioi (0 : ℝ), cexp (-((σ : ℂ) * t)) •
        (((π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t))) : ℝ) : ℂ) =
      cexp (-((a : ℂ) * (σ : ℂ) ^ (1 / 2 : ℂ))) / (σ : ℂ) ^ (1 / 2 : ℂ) := by
  set g : ℝ → ℝ := fun t ↦ Real.exp (-(σ * t)) *
    ((π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t))))
  have hfun : (fun t : ℝ ↦ cexp (-((σ : ℂ) * t)) •
        (((π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t))) : ℝ) : ℂ)) =
      fun t ↦ (g t : ℂ) := by
    ext t
    rw [smul_eq_mul]
    have harg : -((σ : ℂ) * t) = ((-(σ * t) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg, ← ofReal_exp, ← ofReal_mul]
  rw [hfun]
  have hint := integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioi (0 : ℝ))) (f := g)
  refine hint.trans ?_
  rw [integral_exp_mul_pi_rpow_neg_half hσ ha]
  refine (ofReal_div (Real.exp (-(a * Real.sqrt σ))) (Real.sqrt σ)).trans ?_
  rw [ofReal_exp]
  have hroot : (Real.sqrt σ : ℂ) = (σ : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow hσ.le (1 / 2)]
    push_cast
    rfl
  have harg : ((-(a * Real.sqrt σ) : ℝ) : ℂ) =
      -((a : ℂ) * (σ : ℂ) ^ (1 / 2 : ℂ)) := by
    rw [← hroot]
    push_cast
    ring
  rw [hroot, harg]

/-- The map `s ↦ e^{-a √s} / √s` is holomorphic on `re s > 0`. Synopsis 5.15; `GAPS.md`
entry 5.13. -/
lemma differentiableOn_halfKernel_rhs {a : ℝ} :
    DifferentiableOn ℂ (fun z : ℂ ↦ cexp (-((a : ℂ) * z ^ (1 / 2 : ℂ))) / z ^ (1 / 2 : ℂ))
      {z | 0 < z.re} := by
  have hhalf : (1 / 2 : ℂ) ≠ 0 := by norm_num
  refine DifferentiableOn.div ?_ ?_ fun z hz ↦ ?_
  · exact (differentiableOn_id.cpow_const fun z hz ↦ Or.inl hz).const_mul (a : ℂ)
      |>.neg.cexp
  · exact differentiableOn_id.cpow_const fun z hz ↦ Or.inl hz
  · exact (cpow_ne_zero_iff_of_exponent_ne_zero hhalf).2 fun h ↦ by simp [h] at hz

end GaussianCompletion

section HalfKernel

/-- `(π t)^{-1/2} exp(-a²/(4t))` is continuous on `(0, ∞)`. Synopsis 5.15; `GAPS.md`
entry 5.13. -/
lemma continuousOn_halfKernel {a : ℝ} :
    ContinuousOn (fun t : ℝ ↦
      ((π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t))) : ℝ)) (Ioi 0) := by
  have ht : ContinuousOn (fun t : ℝ ↦ t) (Ioi 0) := continuousOn_id
  have hr : ContinuousOn (fun t : ℝ ↦ (π * t) ^ (-(1 / 2 : ℝ))) (Ioi 0) :=
    (continuousOn_const.mul ht).rpow_const fun t ht ↦ Or.inl (mul_pos Real.pi_pos ht).ne'
  have hdiv : ContinuousOn (fun t : ℝ ↦ a ^ 2 / (4 * t)) (Ioi 0) :=
    continuousOn_const.div (continuousOn_const.mul ht)
      fun t ht ↦ mul_ne_zero (by norm_num) ht.ne'
  exact hr.mul (Real.continuous_exp.comp_continuousOn hdiv.neg)

/-- Norm bound for the half kernel. Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma norm_halfKernel_le {a t : ℝ} (ht : 0 < t) :
    ‖(((π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t))) : ℝ) : ℂ)‖ ≤
      π ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) := by
  have hnn : 0 ≤ (π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t))) :=
    mul_nonneg (Real.rpow_nonneg (mul_nonneg Real.pi_nonneg ht.le) _) (Real.exp_nonneg _)
  rw [norm_real, Real.norm_of_nonneg hnn, Real.mul_rpow Real.pi_nonneg ht.le]
  have hden : 0 ≤ 4 * t := mul_nonneg (by norm_num) ht.le
  have hle : Real.exp (-(a ^ 2 / (4 * t))) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg (sq_nonneg a) hden))
  exact (mul_le_mul_of_nonneg_left hle
    (mul_nonneg (Real.rpow_nonneg Real.pi_nonneg _) (Real.rpow_nonneg ht.le _))).trans (by
    rw [mul_one])

/-- The half kernel is Laplace-integrable for `re s > 0`. Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma laplaceIntegrable_halfKernel {a : ℝ} {s : ℂ} (hs : 0 < s.re) :
    LaplaceIntegrable (fun t : ℝ ↦
      (((π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t))) : ℝ) : ℂ)) s := by
  rw [laplaceIntegrable_iff_integrableOn_norm]
  refine ⟨(Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_halfKernel (a := a))).aestronglyMeasurable measurableSet_Ioi, ?_⟩
  refine (integrableOn_exp_mul_pi_rpow_neg_half (a := a) hs).congr_fun (fun t ht ↦ ?_)
    measurableSet_Ioi
  rw [norm_real, Real.norm_of_nonneg (mul_nonneg
    (Real.rpow_nonneg (mul_nonneg Real.pi_nonneg ht.le) _) (Real.exp_nonneg _))]

/-- Derivative bound for the half-kernel Laplace integrand. Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma norm_halfKernel_param_le {a ε zre t : ℝ} (ht : 0 < t) (hε : ε ≤ zre) :
    t * Real.exp (-(zre * t)) *
        ‖(((π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t))) : ℝ) : ℂ)‖ ≤
      π ^ (-(1 / 2 : ℝ)) * (t ^ (1 / 2 : ℝ) * Real.exp (-(ε * t))) := by
  have h1 : Real.exp (-(zre * t)) ≤ Real.exp (-(ε * t)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hε ht.le))
  have htpow : t * t ^ (-(1 / 2 : ℝ)) = t ^ (1 / 2 : ℝ) := by
    have h := (Real.rpow_add ht (1 : ℝ) (-(1 / 2 : ℝ))).symm
    rw [Real.rpow_one] at h
    rw [h, show (1 : ℝ) + -(1 / 2) = 1 / 2 by norm_num]
  have heq : t * Real.exp (-(ε * t)) * (π ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ))) =
      π ^ (-(1 / 2 : ℝ)) * (t ^ (1 / 2 : ℝ) * Real.exp (-(ε * t))) := by
    rw [← htpow]
    ring
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h1 ht.le) (norm_halfKernel_le ht) (norm_nonneg _)
    (mul_nonneg ht.le (Real.exp_nonneg _))).trans_eq heq

/-- The half-kernel integral is holomorphic for `re z > 0`. Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma differentiableOn_integral_halfKernel {a : ℝ} :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) •
        (((π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t))) : ℝ) : ℂ))
      {z | 0 < z.re} := by
  intro z₀ hz₀
  have hz₀' : 0 < z₀.re := hz₀
  set ε : ℝ := z₀.re / 2
  have hε0 : 0 < ε := by positivity
  set φ : ℝ → ℂ := fun t ↦
    (((π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t))) : ℝ) : ℂ)
  have hball : ∀ z ∈ Metric.ball z₀ ε, ε ≤ z.re := by
    intro z hz
    have hdist : ‖z - z₀‖ < ε := by rwa [mem_ball_iff_norm] at hz
    have hre := (abs_re_le_norm (z - z₀)).trans_lt hdist
    have habs := abs_lt.mp hre
    have hlt : ε < z.re := by
      dsimp [ε] at habs ⊢
      linarith
    exact hlt.le
  have hφm : AEStronglyMeasurable φ (volume.restrict (Ioi 0)) :=
    (Complex.continuous_ofReal.comp_continuousOn continuousOn_halfKernel).aestronglyMeasurable
      measurableSet_Ioi
  have hmeas : ∀ z : ℂ, AEStronglyMeasurable (fun t : ℝ ↦ cexp (-(z * t)) • φ t)
      (volume.restrict (Ioi 0)) := fun z ↦ (aestronglyMeasurable_cexp_smul_iff z).2 hφm
  have hbd : IntegrableOn (fun t : ℝ ↦ π ^ (-(1 / 2 : ℝ)) *
      (t ^ (1 / 2 : ℝ) * Real.exp (-(ε * t)))) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (1 / 2 : ℝ)) (p := 1)
      (by norm_num) one_pos hε0
    refine IntegrableOn.congr_fun (h.const_mul (π ^ (-(1 / 2 : ℝ)))) (fun _ _ ↦ ?_)
      measurableSet_Ioi
    rw [Real.rpow_one, neg_mul_eq_neg_mul]
  have hint : IntegrableOn (fun t : ℝ ↦ cexp (-(z₀ * t)) • φ t) (Ioi 0) :=
    laplaceIntegrable_halfKernel hz₀'
  have hcont : Continuous fun t : ℝ ↦ (-(t : ℂ) * cexp (-(z₀ * t))) :=
    (Complex.continuous_ofReal.neg.comp continuous_id).mul
      (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg))
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z : ℂ ↦ fun t : ℝ ↦ cexp (-(z * t)) • φ t)
    (F' := fun z : ℂ ↦ fun t : ℝ ↦ (-(t : ℂ) * cexp (-(z * t))) • φ t)
    (bound := fun t : ℝ ↦ π ^ (-(1 / 2 : ℝ)) * (t ^ (1 / 2 : ℝ) * Real.exp (-(ε * t))))
    (Metric.ball_mem_nhds z₀ hε0) (Eventually.of_forall hmeas) hint
    (hcont.aestronglyMeasurable.smul hφm) ?_ hbd ?_
  · exact hd.2.differentiableAt.differentiableWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) z hz
    rw [norm_smul, norm_mul, norm_neg, norm_real, Real.norm_of_nonneg ht.le, norm_cexp_neg_mul]
    exact norm_halfKernel_param_le ht (hball z hz)
  · refine Eventually.of_forall fun t z _ ↦ ?_
    have hderiv := ((hasDerivAt_id z).mul_const (t : ℂ)).neg.cexp
    simp only [id, one_mul, Pi.neg_apply] at hderiv
    convert hderiv.smul_const (φ t) using 2
    ring

/-- The half-kernel integral equals `e^{-a √s} / √s` for `re s > 0`. Synopsis 5.15;
`GAPS.md` entry 5.13. -/
lemma integral_halfKernel_eq {a : ℝ} (ha : 0 ≤ a) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), cexp (-(s * t)) •
        (((π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t))) : ℝ) : ℂ) =
      cexp (-((a : ℂ) * s ^ (1 / 2 : ℂ))) / s ^ (1 / 2 : ℂ) := by
  let U : Set ℂ := {z | 0 < z.re}
  let F : ℂ → ℂ := fun z ↦ ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) •
    (((π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t))) : ℝ) : ℂ)
  let G : ℂ → ℂ := fun z ↦ cexp (-((a : ℂ) * z ^ (1 / 2 : ℂ))) / z ^ (1 / 2 : ℂ)
  have hopen : IsOpen U := isOpen_lt continuous_const continuous_re
  have hpre : IsPreconnected U := (convex_halfSpace_re_gt (r := 0)).isPreconnected
  have hone : (1 : ℂ) ∈ U := by
    dsimp [U]
    norm_num
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), F z = G z := by
    rw [frequently_iff_seq_forall]
    refine ⟨fun n : ℕ ↦ (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ), ?_, fun n ↦ ?_⟩
    · rw [tendsto_nhdsWithin_iff]
      constructor
      · have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
        exact (Complex.continuous_ofReal.tendsto 1).comp h1
      · filter_upwards with n
        intro h
        rw [Set.mem_singleton_iff] at h
        norm_cast at h
        rw [Nat.cast_add, Nat.cast_one] at h
        have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    · have hpos : 0 < (1 : ℝ) + 1 / ((n : ℝ) + 1) := by positivity
      simpa [F, G] using integral_cexp_halfKernel_real ha hpos
  exact (differentiableOn_integral_halfKernel (a := a)).analyticOnNhd hopen
    |>.eqOn_of_preconnected_of_frequently_eq
      ((differentiableOn_halfKernel_rhs (a := a)).analyticOnNhd hopen) hpre hone hfreq hs

end HalfKernel

section Bessel

/-- **Bessel functions of argument `at`** (Doetsch, table, p. 319, no. 34; Oberhettinger–Badii,
Part I, 14.1, p. 134): for `re ν > -1`, `a > 0`, `re s > 0`,
`𝓛 [J_ν(at)] (s) = (R - s)^ν / (a^ν R)` with `R = (s² + a²)^{1/2}` principal. Synopsis 5.13. -/
theorem hasLaplace_besselJ_mul {ν s : ℂ} {a : ℝ} (hν : -1 < ν.re) (ha : 0 < a)
    (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ Complex.besselJ ν (a * t)) s
      (((s ^ 2 + a ^ 2) ^ (1 / 2 : ℂ) - s) ^ ν /
        ((a : ℂ) ^ ν * (s ^ 2 + a ^ 2) ^ (1 / 2 : ℂ))) := by
  -- BLOCKED: Mathlib's `besselJ` has no Laplace transform; the Weber integral is not in
  -- Mathlib or TauCeti, and a new DLMF import is forbidden.
  sorry

/-- **`J_ν(at)/t`** (Doetsch, table, p. 320, no. 35): for `re ν > 0`, `a > 0`, `re s > 0`,
`𝓛 [J_ν(at)/t] (s) = (R - s)^ν / (ν a^ν)`, `R = (s² + a²)^{1/2}` principal. Synopsis 5.13. -/
theorem hasLaplace_besselJ_mul_div {ν s : ℂ} {a : ℝ} (hν : 0 < ν.re) (ha : 0 < a)
    (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ Complex.besselJ ν (a * t) / t) s
      (((s ^ 2 + a ^ 2) ^ (1 / 2 : ℂ) - s) ^ ν / (ν * (a : ℂ) ^ ν)) := by
  -- BLOCKED: follows from `hasLaplace_besselJ_mul` by integrating in the order, which is
  -- not available.
  sorry

/-- **`t^ν J_ν(at)`** (Doetsch, table, p. 319, no. 33, solved for the transform): for
`re ν > -1/2`, `a > 0`, `re s > 0`,
`𝓛 [t^ν J_ν(at)] (s) = 2^ν a^ν Γ(ν + 1/2) / (√π (s² + a²)^{ν + 1/2})`. Synopsis 5.13. -/
theorem hasLaplace_cpow_mul_besselJ_mul {ν s : ℂ} {a : ℝ} (hν : -1 / 2 < ν.re) (ha : 0 < a)
    (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ (t : ℂ) ^ ν * Complex.besselJ ν (a * t)) s
      ((2 : ℂ) ^ ν * (a : ℂ) ^ ν * Complex.Gamma (ν + 1 / 2) /
        (Real.sqrt π * (s ^ 2 + a ^ 2) ^ (ν + 1 / 2))) := by
  -- BLOCKED: the discontinuous integral of `t^ν J_ν(at)` is not in Mathlib or TauCeti.
  sorry

/-- **`𝓛 [J₀](0) = 1`** (Schiff, p. 98; Doetsch, p. 56): the Laplace integral of `J₀` converges
at `s = 0`, to `1`. Synopsis 5.13. -/
theorem hasLaplace_besselJ_zero_zero : HasLaplace (fun t : ℝ ↦ Complex.besselJ 0 t) 0 1 := by
  -- BLOCKED: `∫_0^∞ J_0` is not absolutely convergent, so the power series cannot be
  -- integrated termwise; Mathlib has no Dirichlet integral of `J_0`.
  sorry

/-- The Laplace integral of `J₀` does not converge absolutely at `s = 0` (Doetsch, p. 56).
Synopsis 5.13. -/
theorem not_laplaceIntegrable_besselJ_zero_zero :
    ¬ LaplaceIntegrable (fun t : ℝ ↦ Complex.besselJ 0 t) 0 := by
  -- BLOCKED: absolute divergence needs a lower bound for `|J_0|` on intervals between
  -- zeros. Mathlib has no such bound, and the DLMF asymptotic is not imported.
  sorry

/-- **`J₀ * J₀ = sin`** (Doetsch, p. 56): the one-sided convolution of `J₀` with itself is
`sin t` for `t > 0`. Synopsis 5.13. -/
theorem posConvolution_besselJ_zero {t : ℝ} (ht : 0 < t) :
    posConvolution (fun t : ℝ ↦ Complex.besselJ 0 t) (fun t : ℝ ↦ Complex.besselJ 0 t)
      (ContinuousLinearMap.mul ℝ ℂ) volume t = Complex.sin t := by
  -- BLOCKED: `J_0 * J_0 = sin` is the product of the missing Laplace pair `1 / √(s² + 1)`.
  sorry

/-- One summand of `t^{ν/2} J_ν(a √t)`. Synopsis 5.14; `GAPS.md` entry 5.13. -/
def besselSqrtTerm (ν : ℂ) (a : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  ((a / 2 : ℂ) ^ ν * (-1 : ℂ) ^ n * (a / 2 : ℂ) ^ (2 * n) /
      ((Nat.factorial n : ℂ) * Complex.Gamma (ν + 1 + n))) * (t : ℂ) ^ (ν + n)

/-- Power series of `J_ν`. Synopsis 5.14; `GAPS.md` entry 5.13. -/
lemma besselJ_eq_series (ν z : ℂ) :
    Complex.besselJ ν z = (z / 2) ^ ν * ∑' n : ℕ,
      regularizedHGFunCoeff 0 {ν + 1} n * (-(z / 2) ^ 2) ^ n := by
  rw [Complex.besselJ, Complex.regularizedHGFun, Complex.regularizedHGFunSeries,
    FormalMultilinearSeries.sum]
  simp_rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- Coefficient of the regularized series for `J_ν`. Synopsis 5.14; `GAPS.md` entry 5.13. -/
lemma regularizedHGFunCoeff_bessel (ν : ℂ) (n : ℕ) :
    regularizedHGFunCoeff 0 {ν + 1} n =
      1 / ((Nat.factorial n : ℂ) * Complex.Gamma (ν + 1 + n)) := by
  simp [regularizedHGFunCoeff]

/-- `‖Γ(z + n)‖` grows at least like the real Pochhammer of `re z`. Synopsis 5.14;
`GAPS.md` entry 5.13. -/
lemma norm_Gamma_mul_prod_le {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    ‖Complex.Gamma z‖ * ∏ j ∈ Finset.range n, (z.re + j) ≤ ‖Complex.Gamma (z + n)‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : z + ↑n ≠ 0 := by
      intro h
      have hre : (z + ↑n).re = 0 := by simpa using congrArg Complex.re h
      rw [Complex.add_re, Complex.natCast_re] at hre
      linarith [hz, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [Finset.prod_range_succ]
    have hG := Complex.Gamma_add_one (z + ↑n) hne
    have hshift : z + ↑(n + 1) = z + ↑n + 1 := by push_cast; ring
    have hnorm : ‖Complex.Gamma (z + ↑(n + 1))‖ =
        ‖z + ↑n‖ * ‖Complex.Gamma (z + ↑n)‖ := by
      rw [hshift, hG, norm_mul]
    have hre : z.re + ↑n ≤ ‖z + ↑n‖ := by
      rw [← Complex.natCast_re n, ← Complex.add_re]
      exact Complex.re_le_norm _
    calc
      ‖Complex.Gamma z‖ * ((∏ j ∈ Finset.range n, (z.re + j)) * (z.re + ↑n))
          = (‖Complex.Gamma z‖ * ∏ j ∈ Finset.range n, (z.re + j)) * (z.re + ↑n) := by
            ring
      _ ≤ ‖Complex.Gamma (z + ↑n)‖ * (z.re + ↑n) :=
          mul_le_mul_of_nonneg_right ih (add_nonneg hz.le (Nat.cast_nonneg n))
      _ ≤ ‖Complex.Gamma (z + ↑n)‖ * ‖z + ↑n‖ :=
          mul_le_mul_of_nonneg_left hre (norm_nonneg _)
      _ = ‖Complex.Gamma (z + ↑(n + 1))‖ := by rw [hnorm, mul_comm]

/-- Algebraic form of one Bessel summand on `t > 0`. Synopsis 5.14; `GAPS.md` entry 5.13. -/
lemma cpow_sqrt_bessel_term {ν : ℂ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (n : ℕ) :
    ((t : ℂ) ^ (ν / 2) * ((↑a * (Real.sqrt t : ℂ) / 2) ^ ν)) *
        (regularizedHGFunCoeff 0 {ν + 1} n *
          (-((↑a * (Real.sqrt t : ℂ) / 2) ^ 2)) ^ n) =
      besselSqrtTerm ν a n t := by
  set w : ℂ := (a / 2 : ℂ) * (Real.sqrt t : ℂ)
  have hw : ↑a * (Real.sqrt t : ℂ) / 2 = w := by
    simp only [w]
    ring
  have hsqrtν : (Real.sqrt t : ℂ) ^ ν = (t : ℂ) ^ (ν / 2) := by
    rw [Real.sqrt_eq_rpow, ← Complex.cpow_mul_ofReal_nonneg ht.le]
    congr 1
    rw [div_eq_mul_inv]
    push_cast
    ring
  have hsq : (Real.sqrt t : ℂ) ^ (2 : ℕ) = (t : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt ht.le]
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hC := regularizedHGFunCoeff_bessel ν n
  have hνpow : w ^ ν = (a / 2 : ℂ) ^ ν * (t : ℂ) ^ (ν / 2) := by
    have hwcast : (a / 2 : ℂ) = ↑(a / 2) := by push_cast; rfl
    simp only [w]
    rw [hwcast, Complex.mul_cpow_ofReal_nonneg (div_pos ha two_pos).le (Real.sqrt_nonneg t),
      hsqrtν]
  have hfront : (t : ℂ) ^ (ν / 2) * w ^ ν = (a / 2 : ℂ) ^ ν * (t : ℂ) ^ ν := by
    rw [hνpow, mul_left_comm, ← Complex.cpow_add _ _ ht0]
    congr 1
    ring
  have hneg : (-(w ^ 2)) ^ n = (-1 : ℂ) ^ n * w ^ (2 * n) := by
    rw [neg_pow, ← pow_mul]
  have hw2n : w ^ (2 * n) = (a / 2 : ℂ) ^ (2 * n) * (t : ℂ) ^ n := by
    simp only [w]
    rw [mul_pow]
    nth_rw 2 [pow_mul]
    rw [hsq]
  rw [hw, hC, hfront, hneg, hw2n, besselSqrtTerm]
  conv_rhs => rw [Complex.cpow_add _ _ ht0, Complex.cpow_natCast]
  ring

/-- `t^{ν/2} J_ν(a √t)` as its power series. Synopsis 5.14; `GAPS.md` entry 5.13. -/
lemma cpow_mul_besselJ_sqrt_eq_tsum {ν : ℂ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (t : ℂ) ^ (ν / 2) * Complex.besselJ ν (↑a * (Real.sqrt t : ℂ)) =
      ∑' n : ℕ, besselSqrtTerm ν a n t := by
  rw [besselJ_eq_series, ← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun n ↦ cpow_sqrt_bessel_term ha ht n

/-- The real Pochhammer identity `Γ(x + n) = (x)_n Γ(x)` for `x > 0`. Synopsis 5.14;
`GAPS.md` entry 5.13. -/
lemma gamma_eq_prod_mul_gamma {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.Gamma (x + n) = (∏ j ∈ Finset.range n, (x + j)) * Real.Gamma x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : x + ↑n ≠ 0 := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    rw [Finset.prod_range_succ,
      show x + ↑(n + 1) = x + ↑n + 1 by push_cast; ring, Real.Gamma_add_one hne, ih]
    ring

/-- `Γ(re z + n) / ‖Γ(z + n)‖` is decreasing in `n` for `re z > 0`. Synopsis 5.14;
`GAPS.md` entry 5.13. -/
lemma gamma_ratio_le {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    Real.Gamma (z.re + n) / ‖Complex.Gamma (z + n)‖ ≤
      Real.Gamma z.re / ‖Complex.Gamma z‖ := by
  have hGz : 0 < ‖Complex.Gamma z‖ := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos hz)
  have hGn : 0 < ‖Complex.Gamma (z + n)‖ :=
    norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (by rw [add_re, natCast_re]; linarith))
  have hpos : 0 < Real.Gamma z.re := Real.Gamma_pos_of_pos hz
  rw [div_le_div_iff₀ hGn hGz]
  calc
    Real.Gamma (z.re + n) * ‖Complex.Gamma z‖
        = (∏ j ∈ Finset.range n, (z.re + j)) * Real.Gamma z.re * ‖Complex.Gamma z‖ := by
          rw [← gamma_eq_prod_mul_gamma hz n]
    _ = Real.Gamma z.re * (‖Complex.Gamma z‖ * ∏ j ∈ Finset.range n, (z.re + j)) := by ring
    _ ≤ Real.Gamma z.re * ‖Complex.Gamma (z + n)‖ :=
          mul_le_mul_of_nonneg_left (norm_Gamma_mul_prod_le hz n) hpos.le

/-- Norm of one Bessel summand on `t > 0`. Synopsis 5.14; `GAPS.md` entry 5.13. -/
lemma norm_besselSqrtTerm {ν : ℂ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (n : ℕ) :
    ‖besselSqrtTerm ν a n t‖ =
      (a / 2) ^ ν.re * (a / 2) ^ (2 * n) /
        ((Nat.factorial n : ℝ) * ‖Complex.Gamma (ν + 1 + n)‖) * t ^ (ν.re + n) := by
  have h2 : 0 < a / 2 := div_pos ha two_pos
  have hcast : (a / 2 : ℂ) = ↑(a / 2) := by push_cast; rfl
  unfold besselSqrtTerm
  rw [hcast, norm_mul, norm_cpow_eq_rpow_re_of_pos ht, add_re, natCast_re, norm_div, norm_mul,
    norm_mul, norm_cpow_eq_rpow_re_of_pos h2, norm_pow, norm_pow, norm_neg, norm_one, one_pow,
    norm_mul, norm_natCast, Complex.norm_real, Real.norm_of_nonneg h2.le]
  ring

/-- Integral of the norm of one weighted Bessel summand. Synopsis 5.14; `GAPS.md` entry 5.13. -/
lemma integral_norm_cexp_besselSqrtTerm {ν s : ℂ} {a : ℝ} (ha : 0 < a) (hν : -1 < ν.re)
    (hs : 0 < s.re) (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), ‖cexp (-(s * t)) * besselSqrtTerm ν a n t‖ =
      (a / 2) ^ ν.re * (a / 2) ^ (2 * n) /
        ((Nat.factorial n : ℝ) * ‖Complex.Gamma (ν + 1 + n)‖) *
        ((1 / s.re) ^ (ν.re + 1 + n) * Real.Gamma (ν.re + 1 + n)) := by
  have hρ : 0 < ν.re + 1 + n := by
    linarith [hν, show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  set c : ℝ := (a / 2) ^ ν.re * (a / 2) ^ (2 * n) /
    ((Nat.factorial n : ℝ) * ‖Complex.Gamma (ν + 1 + n)‖)
  have hcongr : ∫ t in Ioi (0 : ℝ), ‖cexp (-(s * t)) * besselSqrtTerm ν a n t‖ =
      ∫ t in Ioi (0 : ℝ), c * (t ^ (ν.re + n) * Real.exp (-(s.re * t))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [norm_mul, norm_cexp_neg_mul, norm_besselSqrtTerm ha ht n]
    simp only [c]
    ring
  rw [hcongr]
  have hpull := integral_const_mul (μ := volume.restrict (Ioi (0 : ℝ))) c
    (fun t : ℝ ↦ t ^ (ν.re + n) * Real.exp (-(s.re * t)))
  rw [hpull, show ν.re + n = ν.re + 1 + n - 1 by ring,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hρ hs]

/-- The integrated norms are dominated by an exponential series. Synopsis 5.14;
`GAPS.md` entry 5.13. -/
lemma integral_norm_cexp_besselSqrtTerm_le {ν s : ℂ} {a : ℝ} (ha : 0 < a) (hν : -1 < ν.re)
    (hs : 0 < s.re) (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), ‖cexp (-(s * t)) * besselSqrtTerm ν a n t‖ ≤
      (a / 2) ^ ν.re * Real.Gamma (ν.re + 1) / ‖Complex.Gamma (ν + 1)‖ *
        (1 / s.re) ^ (ν.re + 1) * ((a ^ 2 / (4 * s.re)) ^ n / (Nat.factorial n)) := by
  rw [integral_norm_cexp_besselSqrtTerm ha hν hs n]
  have hratio := gamma_ratio_le (z := ν + 1) (by simp only [add_re, one_re]; linarith) n
  simp only [add_re, one_re] at hratio
  have hσ : 0 < (1 : ℝ) / s.re := one_div_pos.2 hs
  have hsplit : (1 / s.re) ^ (ν.re + 1 + n) =
      (1 / s.re) ^ (ν.re + 1) * (1 / s.re) ^ n := by
    rw [Real.rpow_add hσ, Real.rpow_natCast]
  have hpow : (a / 2) ^ (2 * n) * (1 / s.re) ^ n = (a ^ 2 / (4 * s.re)) ^ n := by
    rw [pow_mul, ← mul_pow]
    congr 1
    field_simp
    ring
  have hreΓ : 0 < (ν + 1 + n).re := by
    simp only [add_re, one_re, natCast_re]
    linarith [hν, show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hGn : ‖Complex.Gamma (ν + 1 + n)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Gamma_ne_zero_of_re_pos hreΓ)
  have hG1 : ‖Complex.Gamma (ν + 1)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Gamma_ne_zero_of_re_pos (by simp only [add_re, one_re]; linarith))
  rw [hsplit]
  calc
    (a / 2) ^ ν.re * (a / 2) ^ (2 * n) / ((Nat.factorial n : ℝ) * ‖Complex.Gamma (ν + 1 + n)‖) *
          ((1 / s.re) ^ (ν.re + 1) * (1 / s.re) ^ n * Real.Gamma (ν.re + 1 + n))
        = (a / 2) ^ ν.re * (1 / s.re) ^ (ν.re + 1) / (Nat.factorial n : ℝ) *
            ((a / 2) ^ (2 * n) * (1 / s.re) ^ n) *
            (Real.Gamma (ν.re + 1 + n) / ‖Complex.Gamma (ν + 1 + n)‖) := by
          field_simp [hGn]
    _ ≤ (a / 2) ^ ν.re * (1 / s.re) ^ (ν.re + 1) / (Nat.factorial n : ℝ) *
          (a ^ 2 / (4 * s.re)) ^ n *
          (Real.Gamma (ν.re + 1) / ‖Complex.Gamma (ν + 1)‖) := by
        rw [hpow]
        refine mul_le_mul_of_nonneg_left hratio ?_
        positivity
    _ = (a / 2) ^ ν.re * Real.Gamma (ν.re + 1) / ‖Complex.Gamma (ν + 1)‖ *
          (1 / s.re) ^ (ν.re + 1) * ((a ^ 2 / (4 * s.re)) ^ n / (Nat.factorial n)) := by
        field_simp [hG1]

/-- The series of integrated norms converges. Synopsis 5.14; `GAPS.md` entry 5.13. -/
lemma summable_integral_norm_cexp_besselSqrtTerm {ν s : ℂ} {a : ℝ} (ha : 0 < a)
    (hν : -1 < ν.re) (hs : 0 < s.re) :
    Summable fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ),
      ‖cexp (-(s * t)) * besselSqrtTerm ν a n t‖ := by
  set C : ℝ := (a / 2) ^ ν.re * Real.Gamma (ν.re + 1) / ‖Complex.Gamma (ν + 1)‖ *
    (1 / s.re) ^ (ν.re + 1)
  set r : ℝ := a ^ 2 / (4 * s.re)
  have hseries : Summable fun n : ℕ ↦ C * (r ^ n / (Nat.factorial n)) := by
    have hsum := (NormedSpace.expSeries_summable' (𝕂 := ℝ) r).mul_left C
    refine hsum.congr fun n ↦ ?_
    simp only [div_eq_mul_inv, smul_eq_mul]
    ring
  exact Summable.of_nonneg_of_le
    (fun n ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _)
    (fun n ↦ by simpa [C, r] using integral_norm_cexp_besselSqrtTerm_le ha hν hs n) hseries

/-- Each weighted Bessel summand is integrable on `(0, ∞)`. Synopsis 5.14; `GAPS.md` entry 5.13. -/
lemma integrableOn_cexp_besselSqrtTerm {ν s : ℂ} {a : ℝ} (hν : -1 < ν.re) (hs : 0 < s.re)
    (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ cexp (-(s * t)) * besselSqrtTerm ν a n t) (Ioi 0) := by
  have hre : 0 < (ν + 1 + n).re := by
    simp only [add_re, one_re, natCast_re]
    linarith [hν, show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  set c : ℂ := (a / 2 : ℂ) ^ ν * (-1 : ℂ) ^ n * (a / 2 : ℂ) ^ (2 * n) /
    ((Nat.factorial n : ℂ) * Complex.Gamma (ν + 1 + n))
  have hbase :=
    (integrableOn_cpow_mul_exp_neg_mul_Ioi (s := ν + 1 + n) (w := s) hre hs).const_mul c
  apply IntegrableOn.congr_fun hbase _ measurableSet_Ioi
  intro _ _
  rw [show (ν + 1 + n) - 1 = ν + n by ring]
  unfold besselSqrtTerm
  ring

/-- Laplace transform of one Bessel summand. Synopsis 5.14; `GAPS.md` entry 5.13. -/
lemma integral_cexp_besselSqrtTerm {ν s : ℂ} {a : ℝ} (hν : -1 < ν.re) (hs : 0 < s.re) (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), cexp (-(s * t)) * besselSqrtTerm ν a n t =
      (a / 2 : ℂ) ^ ν * (-1 : ℂ) ^ n * (a / 2 : ℂ) ^ (2 * n) / (Nat.factorial n : ℂ) /
        s ^ (ν + 1 + n) := by
  have hre : 0 < (ν + 1 + n).re := by
    simp only [add_re, one_re, natCast_re]
    linarith [hν, show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hG : Complex.Gamma (ν + 1 + n) ≠ 0 := Gamma_ne_zero_of_re_pos hre
  set c : ℂ := (a / 2 : ℂ) ^ ν * (-1 : ℂ) ^ n * (a / 2 : ℂ) ^ (2 * n) /
    ((Nat.factorial n : ℂ) * Complex.Gamma (ν + 1 + n))
  have hint := integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos (s := ν + 1 + n) (z := s) hre hs
  rw [show (ν + 1 + n) - 1 = ν + n by ring] at hint
  have hpull := integral_const_mul (μ := volume.restrict (Ioi (0 : ℝ))) c
    (fun t : ℝ ↦ (t : ℂ) ^ (ν + n) * cexp (-(s * t)))
  have hcongr : ∫ t in Ioi (0 : ℝ), cexp (-(s * t)) * besselSqrtTerm ν a n t =
      ∫ t in Ioi (0 : ℝ), c * ((t : ℂ) ^ (ν + n) * cexp (-(s * t))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
    unfold besselSqrtTerm
    ring
  rw [hcongr, hpull, hint, cpow_neg]
  simp only [c]
  field_simp [hG]

/-- The series of termwise Laplace transforms sums to the closed form. Synopsis 5.14;
`GAPS.md` entry 5.13. -/
lemma tsum_cexp_besselSqrtTerm {ν s : ℂ} {a : ℝ} (hs : 0 < s.re) :
    ∑' n : ℕ, (a / 2 : ℂ) ^ ν * (-1 : ℂ) ^ n * (a / 2 : ℂ) ^ (2 * n) / (Nat.factorial n : ℂ) /
        s ^ (ν + 1 + n) =
      (a / 2 : ℂ) ^ ν * cexp (-(a ^ 2 / (4 * s))) / s ^ (ν + 1) := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  set w : ℂ := -(a ^ 2 / (4 * s))
  have hterm (n : ℕ) :
      (a / 2 : ℂ) ^ ν * (-1 : ℂ) ^ n * (a / 2 : ℂ) ^ (2 * n) / (Nat.factorial n : ℂ) /
          s ^ (ν + 1 + n) =
        ((a / 2 : ℂ) ^ ν / s ^ (ν + 1)) * (w ^ n / (Nat.factorial n : ℂ)) := by
    have hsplit : s ^ (ν + 1 + n) = s ^ (ν + 1) * s ^ n := by
      rw [← cpow_natCast, ← cpow_add _ _ hs0]
    have hsign : (-1 : ℂ) ^ n * (a / 2 : ℂ) ^ (2 * n) / s ^ n = w ^ n := by
      simp only [w]
      rw [pow_mul, ← mul_pow, ← div_pow]
      congr 1
      ring
    rw [hsplit]
    calc
      (a / 2 : ℂ) ^ ν * (-1 : ℂ) ^ n * (a / 2 : ℂ) ^ (2 * n) / (Nat.factorial n : ℂ) /
          (s ^ (ν + 1) * s ^ n)
        = (a / 2 : ℂ) ^ ν / s ^ (ν + 1) *
            (((-1 : ℂ) ^ n * (a / 2 : ℂ) ^ (2 * n) / s ^ n) / (Nat.factorial n : ℂ)) := by
          ring
      _ = (a / 2 : ℂ) ^ ν / s ^ (ν + 1) * (w ^ n / (Nat.factorial n : ℂ)) := by rw [hsign]
  have hexp : ∑' n : ℕ, w ^ n / (Nat.factorial n : ℂ) = cexp w := by
    rw [← congr_fun NormedSpace.exp_eq_tsum_div w, ← congr_fun Complex.exp_eq_exp_ℂ w]
  rw [tsum_congr hterm, tsum_mul_left, hexp, ← mul_div_right_comm]

/-- `t ↦ t^{ν/2} J_ν(a √t)` is continuous on `(0, ∞)`. Synopsis 5.14; `GAPS.md` entry 5.13. -/
lemma continuousOn_cpow_mul_besselJ_sqrt {ν : ℂ} {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (ν / 2) * Complex.besselJ ν (a * Real.sqrt t))
      (Ioi 0) := by
  intro t ht
  refine ContinuousAt.continuousWithinAt ?_
  refine ContinuousAt.mul ?_ ?_
  · exact continuousAt_ofReal_cpow_const t (ν / 2) (Or.inr ht.ne')
  · have hpos : 0 < a * Real.sqrt t := mul_pos ha (Real.sqrt_pos.2 ht)
    have hmem : (a : ℂ) * (Real.sqrt t : ℂ) ∈ slitPlane := by
      rw [← Complex.ofReal_mul]
      exact ofReal_mem_slitPlane.2 hpos
    have harg : ContinuousAt (fun u : ℝ ↦ (a : ℂ) * (Real.sqrt u : ℂ)) t :=
      continuousAt_const.mul
        (continuous_ofReal.continuousAt.comp Real.continuous_sqrt.continuousAt)
    exact ContinuousAt.comp (f := fun u : ℝ ↦ (a : ℂ) * (Real.sqrt u : ℂ))
      (g := Complex.besselJ ν) (analyticAt_besselJ ν hmem).continuousAt harg

/-- Absolute convergence of `𝓛 [t^{ν/2} J_ν(a √t)]`. Synopsis 5.14; `GAPS.md` entry 5.13. -/
lemma laplaceIntegrable_cpow_mul_besselJ_sqrt {ν s : ℂ} {a : ℝ} (hν : -1 < ν.re) (ha : 0 < a)
    (hs : 0 < s.re) :
    LaplaceIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (ν / 2) *
      Complex.besselJ ν (a * Real.sqrt t)) s := by
  rw [LaplaceIntegrable]
  set f : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (ν / 2) * Complex.besselJ ν (a * Real.sqrt t)
  set F : ℕ → ℝ → ℂ := fun n t ↦ cexp (-(s * t)) * besselSqrtTerm ν a n t
  have hF (n : ℕ) : IntegrableOn (F n) (Ioi 0) := integrableOn_cexp_besselSqrtTerm hν hs n
  have hSn : Summable fun n ↦ ∫ t in Ioi 0, ‖F n t‖ :=
    summable_integral_norm_cexp_besselSqrtTerm ha hν hs
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hcont : ContinuousOn (fun t : ℝ ↦ cexp (-(s * t)) * f t) (Ioi (0 : ℝ)) := by
    intro t ht
    exact ((continuous_cexp_neg_mul s).continuousAt.mul
      ((continuousOn_cpow_mul_besselJ_sqrt ha).continuousAt
        (isOpen_Ioi.mem_nhds ht))).continuousWithinAt
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ cexp (-(s * t)) • f t) μ := by
    refine (hcont.aestronglyMeasurable measurableSet_Ioi).congr ?_
    filter_upwards with t
    exact (smul_eq_mul (cexp (-(s * t))) (f t)).symm
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hpt : ∀ᵐ t : ℝ ∂μ, ‖cexp (-(s * t)) • f t‖ₑ ≤ ∑' n, ‖F n t‖ₑ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    simp only [f, smul_eq_mul]
    rw [cpow_mul_besselJ_sqrt_eq_tsum ha ht0, ← tsum_mul_left]
    exact eNorm_tsum_le_tsum_eNorm
  refine lt_of_le_of_lt (lintegral_mono_ae hpt) ?_
  rw [lintegral_tsum (fun n ↦ (hF n).aestronglyMeasurable.eNorm)]
  have heq (n : ℕ) :
      ∫⁻ t, ‖F n t‖ₑ ∂volume.restrict (Ioi (0 : ℝ)) =
        ENNReal.ofReal (∫ t, ‖F n t‖ ∂volume.restrict (Ioi (0 : ℝ))) := by
    simp_rw [← ofReal_norm]
    exact (ofReal_integral_eq_lintegral_ofReal (hF n).norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _)).symm
  simp_rw [heq]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _) hSn]
  exact ENNReal.ofReal_lt_top

/-- Evaluation of the absolutely convergent integral. Synopsis 5.14; `GAPS.md` entry 5.13. -/
lemma integral_cexp_cpow_mul_besselJ_sqrt {ν s : ℂ} {a : ℝ} (hν : -1 < ν.re) (ha : 0 < a)
    (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), cexp (-(s * t)) •
        ((t : ℂ) ^ (ν / 2) * Complex.besselJ ν (a * Real.sqrt t)) =
      (a / 2 : ℂ) ^ ν * cexp (-(a ^ 2 / (4 * s))) / s ^ (ν + 1) := by
  set F : ℕ → ℝ → ℂ := fun n t ↦ cexp (-(s * t)) * besselSqrtTerm ν a n t
  have hF (n : ℕ) : Integrable (F n) (volume.restrict (Ioi 0)) :=
    integrableOn_cexp_besselSqrtTerm hν hs n
  have hSn : Summable fun n ↦ ∫ t, ‖F n t‖ ∂volume.restrict (Ioi 0) :=
    summable_integral_norm_cexp_besselSqrtTerm ha hν hs
  have hinter := integral_tsum_of_summable_integral_norm hF hSn
  have hpt : (fun t ↦ ∑' n, F n t) =ᵐ[volume.restrict (Ioi 0)]
      fun t ↦ cexp (-(s * t)) • ((t : ℂ) ^ (ν / 2) * Complex.besselJ ν (a * Real.sqrt t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    rw [tsum_mul_left, cpow_mul_besselJ_sqrt_eq_tsum ha ht0, smul_eq_mul]
  rw [integral_congr_ae hpt] at hinter
  rw [← hinter, tsum_congr (fun n ↦ integral_cexp_besselSqrtTerm hν hs n)]
  exact tsum_cexp_besselSqrtTerm (a := a) hs

/-- **`t^{ν/2} J_ν(a√t)`** (Doetsch, table, p. 320, nos. 47 and 48): for `re ν > -1`, `a > 0`,
`re s > 0`, `𝓛 [t^{ν/2} J_ν(a√t)] (s) = (a/2)^ν e^{-a²/(4s)} / s^{ν+1}`. Synopsis 5.14. -/
theorem hasLaplace_cpow_mul_besselJ_sqrt {ν s : ℂ} {a : ℝ} (hν : -1 < ν.re)
    (ha : 0 < a) (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ (t : ℂ) ^ (ν / 2) * Complex.besselJ ν (a * Real.sqrt t)) s
      ((a / 2 : ℂ) ^ ν * cexp (-(a ^ 2 / (4 * s))) / s ^ (ν + 1)) := by
  exact integral_cexp_cpow_mul_besselJ_sqrt hν ha hs ▸
    (laplaceIntegrable_cpow_mul_besselJ_sqrt hν ha hs).hasLaplace

end Bessel

end SFIT.Laplace
