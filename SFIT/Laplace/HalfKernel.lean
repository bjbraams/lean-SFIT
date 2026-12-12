/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Laplace.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
# Gaussian completion and the Laplace transform of the half kernel

`integral_exp_neg_mul_sq_sub_div_sq` evaluates the completed Gaussian integral
`∫₀^∞ exp(-β² x² - γ²/x²) dx = √π/(2β) exp(-2βγ)` for `β > 0` and `γ ≥ 0`.
`integral_halfKernel_eq` extends the resulting real transform identity to the open
right half-plane using the principal square root.

Synopsis 5.15, GAPS entry 5.13. Doetsch, table, p. 320, nos. 49–50.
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

/-- Holomorphic functions on the open right half-plane that agree on the positive
real axis agree throughout that half-plane. GAPS entry 5.13, Synopsis 5.15. -/
theorem eqOn_rightHalfPlane_of_ofReal_pos_eq {F G : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z | 0 < z.re}) (hG : DifferentiableOn ℂ G {z | 0 < z.re})
    (heq : ∀ x : ℝ, 0 < x → F x = G x) : EqOn F G {z | 0 < z.re} := by
  let U : Set ℂ := {z | 0 < z.re}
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
    · exact heq _ (by positivity)
  exact (hF.analyticOnNhd hopen).eqOn_of_preconnected_of_frequently_eq
    (hG.analyticOnNhd hopen) hpre hone hfreq

/-- The half-kernel integral equals `e^{-a √s} / √s` for `re s > 0`. Synopsis 5.15;
`GAPS.md` entry 5.13. -/
lemma integral_halfKernel_eq {a : ℝ} (ha : 0 ≤ a) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), cexp (-(s * t)) •
        (((π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t))) : ℝ) : ℂ) =
      cexp (-((a : ℂ) * s ^ (1 / 2 : ℂ))) / s ^ (1 / 2 : ℂ) := by
  exact eqOn_rightHalfPlane_of_ofReal_pos_eq
    (differentiableOn_integral_halfKernel (a := a)) (differentiableOn_halfKernel_rhs (a := a))
    (fun _ hx ↦ integral_cexp_halfKernel_real ha hx) hs

end HalfKernel

end SFIT.Laplace
