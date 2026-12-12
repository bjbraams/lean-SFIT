/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Laplace.BesselPairs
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
# Laplace transforms of the heat kernel and the complementary error function

With `a > 0`, `re s > 0` and `ψ_a(t) = a/(2√π) t^{-3/2} e^{-a²/(4t)}`:
`𝓛 ψ_a (s) = e^{-a√s}`, `𝓛 [(πt)^{-1/2} e^{-a²/(4t)}] (s) = e^{-a√s}/√s`,
`𝓛 [erfc(a/(2√t))] (s) = e^{-a√s}/s` and `ψ_a * ψ_b = ψ_{a+b}`. The identity
`∫₀^∞ exp(-β² x² - γ²/x²) dx = √π/(2β) exp(-2βγ)` is
`SFIT.Laplace.integral_exp_neg_mul_sq_sub_div_sq` in `SFIT.Laplace.BesselPairs`.
Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*,
table, p. 320, nos. 35 and 49–50, and pp. 56–57. Synopsis 5.15; `GAPS.md` entry 5.13.
TauCeti's `TauCeti.Real.erfc` is the complementary error function.

## Main results

* `SFIT.Laplace.hasLaplace_heatKernel`, `SFIT.Laplace.hasLaplace_rpow_neg_half_mul_exp`,
  `SFIT.Laplace.hasLaplace_erfc`, `SFIT.Laplace.posConvolution_heatKernel`.
-/

public noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real

namespace SFIT.Laplace

section HeatKernel

/-- At `t = x² > 0`, the Jacobian factor times `t^{-3/2} exp(-σ t - a²/(4t))` is
`2 x^{-2} exp(-(σ x² + a²/(4 x²)))`. Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma two_mul_heat_sq {σ a x : ℝ} (hx : 0 < x) :
    (2 * x ^ ((2 : ℝ) - 1)) *
        (Real.exp (-(σ * x ^ 2)) *
          ((x ^ 2) ^ (-(3 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * x ^ 2))))) =
      2 * (Real.exp (-(σ * x ^ 2 + a ^ 2 / (4 * x ^ 2))) / x ^ 2) := by
  have hpow : x ^ ((2 : ℝ) - 1) = x := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  have hrpow : (x ^ 2) ^ (-(3 / 2 : ℝ)) = x ^ (-(3 : ℝ)) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hx.le]
    norm_num
  have hmul : x * x ^ (-(3 : ℝ)) = x ^ (-(2 : ℝ)) := by
    have h := (Real.rpow_add hx (1 : ℝ) (-(3 : ℝ))).symm
    rw [Real.rpow_one] at h
    rw [h]
    norm_num
  have hinv : x ^ (-(2 : ℝ)) = (x ^ 2)⁻¹ := by rw [Real.rpow_neg hx.le, Real.rpow_two]
  have hsum : -(σ * x ^ 2) + -(a ^ 2 / (4 * x ^ 2)) =
      -(σ * x ^ 2 + a ^ 2 / (4 * x ^ 2)) := by ring
  rw [hpow, hrpow]
  calc
    (2 * x) * (Real.exp (-(σ * x ^ 2)) *
          (x ^ (-(3 : ℝ)) * Real.exp (-(a ^ 2 / (4 * x ^ 2)))))
        = (2 * (x * x ^ (-(3 : ℝ)))) *
            (Real.exp (-(σ * x ^ 2)) * Real.exp (-(a ^ 2 / (4 * x ^ 2)))) := by ring
    _ = (2 * (x ^ 2)⁻¹) * Real.exp (-(σ * x ^ 2) + -(a ^ 2 / (4 * x ^ 2))) := by
          rw [hmul, hinv, ← Real.exp_add]
    _ = 2 * (Real.exp (-(σ * x ^ 2 + a ^ 2 / (4 * x ^ 2))) * (x ^ 2)⁻¹) := by
          rw [hsum]
          ring
    _ = 2 * (Real.exp (-(σ * x ^ 2 + a ^ 2 / (4 * x ^ 2))) / x ^ 2) := by
          rw [← div_eq_mul_inv]

/-- `∫₀^∞ x^{-2} exp(-(β² x² + γ²/x²)) dx = √π/(2γ) exp(-2βγ)` for `β, γ > 0`.
Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma integral_exp_div_sq_Ioi {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(β ^ 2 * x ^ 2 + γ ^ 2 / x ^ 2)) / x ^ 2 =
      Real.sqrt π / (2 * γ) * Real.exp (-(2 * β * γ)) := by
  have hI := integral_exp_neg_mul_sq_sub_div_sq_eq_mul_div_sq hβ hγ
  have hJ := integral_exp_neg_mul_sq_sub_div_sq hβ hγ.le
  have hc : γ / β ≠ 0 := div_ne_zero hγ.ne' hβ.ne'
  apply mul_left_cancel₀ hc
  calc
    (γ / β) * ∫ x in Ioi (0 : ℝ),
          Real.exp (-(β ^ 2 * x ^ 2 + γ ^ 2 / x ^ 2)) / x ^ 2
        = ∫ x in Ioi (0 : ℝ), Real.exp (-(β ^ 2 * x ^ 2 + γ ^ 2 / x ^ 2)) := hI.symm
    _ = Real.sqrt π / (2 * β) * Real.exp (-(2 * β * γ)) := hJ
    _ = (γ / β) * (Real.sqrt π / (2 * γ) * Real.exp (-(2 * β * γ))) := by
          field_simp

/-- For `σ > 0` and `a > 0`,
`∫₀^∞ exp(-σ t) t^{-3/2} exp(-a²/(4t)) dt = 2 √π / a · exp(-a √σ)`.
Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma integral_exp_mul_rpow_neg_three_half {σ a : ℝ} (hσ : 0 < σ) (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(σ * t)) *
        (t ^ (-(3 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t)))) =
      (2 * Real.sqrt π / a) * Real.exp (-(a * Real.sqrt σ)) := by
  set g : ℝ → ℝ := fun t ↦ Real.exp (-(σ * t)) *
    (t ^ (-(3 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t))))
  have hsub := integral_comp_rpow_Ioi_of_pos (p := (2 : ℝ)) (g := g) two_pos
  have hβ : 0 < Real.sqrt σ := Real.sqrt_pos.2 hσ
  have hγ : 0 < a / 2 := div_pos ha two_pos
  have hpoint : ∀ x ∈ Ioi (0 : ℝ), (2 * x ^ ((2 : ℝ) - 1)) • g (x ^ (2 : ℝ)) =
      2 * (Real.exp (-(Real.sqrt σ ^ 2 * x ^ 2 + (a / 2) ^ 2 / x ^ 2)) / x ^ 2) := by
    intro x hx
    rw [smul_eq_mul, Real.rpow_two, two_mul_heat_sq hx]
    have h4 : a ^ 2 / (4 * x ^ 2) = (a / 2) ^ 2 / x ^ 2 := by
      field_simp
      norm_num
    have hσx : σ * x ^ 2 = Real.sqrt σ ^ 2 * x ^ 2 := by
      conv_lhs => rw [← Real.sq_sqrt hσ.le]
    rw [h4, hσx]
  rw [← hsub, setIntegral_congr_fun measurableSet_Ioi hpoint, integral_const_mul,
    integral_exp_div_sq_Ioi hβ hγ]
  have hprod : 2 * Real.sqrt σ * (a / 2) = a * Real.sqrt σ := by ring
  rw [hprod]
  have hcoef : 2 * (Real.sqrt π / (2 * (a / 2))) = 2 * Real.sqrt π / a := by field_simp
  calc
    2 * (Real.sqrt π / (2 * (a / 2)) * Real.exp (-(a * Real.sqrt σ)))
        = (2 * (Real.sqrt π / (2 * (a / 2)))) * Real.exp (-(a * Real.sqrt σ)) := by ring
    _ = (2 * Real.sqrt π / a) * Real.exp (-(a * Real.sqrt σ)) := by rw [hcoef]

/-- `t^{-3/2} exp(-a²/(4t))` is bounded by a multiple of `t^{-1/2}`. Synopsis 5.15;
`GAPS.md` entry 5.13. -/
lemma heat_rpow_le {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    t ^ (-(3 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t))) ≤
      (4 / (a ^ 2 * Real.exp 1)) * t ^ (-(1 / 2 : ℝ)) := by
  have hy : a ^ 2 / (4 * t) * Real.exp (-(a ^ 2 / (4 * t))) ≤ Real.exp (-1) :=
    Real.mul_exp_neg_le_exp_neg_one _
  have htpow : t ^ (-(3 / 2 : ℝ)) = t ^ (-(1 : ℝ)) * t ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add ht]
    norm_num
  have htinv : t ^ (-(1 : ℝ)) = (4 / a ^ 2) * (a ^ 2 / (4 * t)) := by
    rw [Real.rpow_neg_one]
    field_simp
  rw [htpow, mul_comm (t ^ (-(1 : ℝ))), mul_assoc, htinv]
  have hrearr : t ^ (-(1 / 2 : ℝ)) * ((4 / a ^ 2) * (a ^ 2 / (4 * t)) *
        Real.exp (-(a ^ 2 / (4 * t)))) =
      (4 / a ^ 2) * (t ^ (-(1 / 2 : ℝ)) *
        (a ^ 2 / (4 * t) * Real.exp (-(a ^ 2 / (4 * t))))) := by ring
  rw [hrearr]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy
    (Real.rpow_nonneg ht.le _)) (div_nonneg (by norm_num) (sq_nonneg a))).trans ?_
  rw [Real.exp_neg]
  field_simp
  exact le_rfl

/-- The heat kernel is continuous on `(0, ∞)`. Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma continuousOn_heatKernel {a : ℝ} :
    ContinuousOn (fun t : ℝ ↦ a / (2 * Real.sqrt π) * t ^ (-(3 / 2 : ℝ)) *
      Real.exp (-(a ^ 2 / (4 * t)))) (Ioi 0) := by
  have ht : ContinuousOn (fun t : ℝ ↦ t) (Ioi 0) := continuousOn_id
  have hr : ContinuousOn (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ))) (Ioi 0) :=
    ht.rpow_const fun t ht ↦ Or.inl ht.ne'
  have hdiv : ContinuousOn (fun t : ℝ ↦ a ^ 2 / (4 * t)) (Ioi 0) :=
    continuousOn_const.div (continuousOn_const.mul ht)
      fun t ht ↦ mul_ne_zero (by norm_num) ht.ne'
  exact (continuousOn_const.mul hr).mul (Real.continuous_exp.comp_continuousOn hdiv.neg)

/-- Derivative bound for the heat-kernel Laplace integrand. Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma norm_heat_param_le {a ε zre t : ℝ} (ha : 0 < a) (ht : 0 < t) (hε : ε ≤ zre) :
    t * Real.exp (-(zre * t)) *
        ‖((a / (2 * Real.sqrt π) * t ^ (-(3 / 2 : ℝ)) *
            Real.exp (-(a ^ 2 / (4 * t))) : ℝ) : ℂ)‖ ≤
      (a / (2 * Real.sqrt π) * (4 / (a ^ 2 * Real.exp 1))) *
        (t ^ (1 / 2 : ℝ) * Real.exp (-(ε * t))) := by
  set C : ℝ := a / (2 * Real.sqrt π) * (4 / (a ^ 2 * Real.exp 1))
  have h1 : Real.exp (-(zre * t)) ≤ Real.exp (-(ε * t)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hε ht.le))
  have hp : 0 ≤ a / (2 * Real.sqrt π) :=
    div_nonneg ha.le (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hnn : 0 ≤ a / (2 * Real.sqrt π) * t ^ (-(3 / 2 : ℝ)) *
      Real.exp (-(a ^ 2 / (4 * t))) :=
    mul_nonneg (mul_nonneg hp (Real.rpow_nonneg ht.le _)) (Real.exp_nonneg _)
  rw [norm_real, Real.norm_of_nonneg hnn]
  have htpow : t * t ^ (-(1 / 2 : ℝ)) = t ^ (1 / 2 : ℝ) := by
    have h := (Real.rpow_add ht (1 : ℝ) (-(1 / 2 : ℝ))).symm
    rw [Real.rpow_one] at h
    rw [h, show (1 : ℝ) + -(1 / 2) = 1 / 2 by norm_num]
  have hψ : a / (2 * Real.sqrt π) * t ^ (-(3 / 2 : ℝ)) *
      Real.exp (-(a ^ 2 / (4 * t))) ≤ C * t ^ (-(1 / 2 : ℝ)) := by
    calc
      a / (2 * Real.sqrt π) * t ^ (-(3 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t)))
          = a / (2 * Real.sqrt π) *
              (t ^ (-(3 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t)))) := by ring
      _ ≤ a / (2 * Real.sqrt π) *
            ((4 / (a ^ 2 * Real.exp 1)) * t ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (heat_rpow_le ha ht) hp
      _ = C * t ^ (-(1 / 2 : ℝ)) := by ring
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 ht.le) hψ hnn
    (mul_nonneg ht.le (Real.exp_nonneg _))).trans_eq ?_
  calc
    t * Real.exp (-(ε * t)) * (C * t ^ (-(1 / 2 : ℝ)))
        = C * (t * t ^ (-(1 / 2 : ℝ))) * Real.exp (-(ε * t)) := by ring
    _ = C * (t ^ (1 / 2 : ℝ) * Real.exp (-(ε * t))) := by rw [htpow]; ring

/-- The heat kernel is Laplace-integrable for `re s > 0`. Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma laplaceIntegrable_heatKernel {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    LaplaceIntegrable (fun t : ℝ ↦
      ((a / (2 * Real.sqrt π) * t ^ (-(3 / 2 : ℝ)) *
        Real.exp (-(a ^ 2 / (4 * t))) : ℝ) : ℂ)) s := by
  rw [laplaceIntegrable_iff_integrableOn_norm]
  refine ⟨(Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_heatKernel (a := a))).aestronglyMeasurable measurableSet_Ioi, ?_⟩
  set C : ℝ := a / (2 * Real.sqrt π) * (4 / (a ^ 2 * Real.exp 1))
  have hC : 0 ≤ C := by
    have hp : 0 ≤ a / (2 * Real.sqrt π) :=
      div_nonneg ha.le (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    exact mul_nonneg hp (div_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)))
  have hbase := integrableOn_rpow_mul_exp_neg_mul_rpow (s := -(1 / 2 : ℝ)) (p := 1)
    (b := s.re) (by norm_num) one_pos hs
  have hdom : IntegrableOn (fun t : ℝ ↦ C *
      (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(s.re * t)))) (Ioi 0) := by
    refine IntegrableOn.congr_fun (hbase.const_mul C) (fun _ _ ↦ ?_) measurableSet_Ioi
    rw [Real.rpow_one, neg_mul_eq_neg_mul]
  have hexp : ContinuousOn (fun t : ℝ ↦ Real.exp (-(s.re * t))) (Ioi 0) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id).neg
  have hcont := hexp.mul ((Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_heatKernel (a := a))).norm)
  refine Integrable.mono' hdom (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hp : 0 ≤ a / (2 * Real.sqrt π) :=
    div_nonneg ha.le (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hnn : 0 ≤ a / (2 * Real.sqrt π) * t ^ (-(3 / 2 : ℝ)) *
      Real.exp (-(a ^ 2 / (4 * t))) :=
    mul_nonneg (mul_nonneg hp (Real.rpow_nonneg ht.le _)) (Real.exp_nonneg _)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)), norm_real,
    Real.norm_of_nonneg hnn]
  have hmid : a / (2 * Real.sqrt π) * t ^ (-(3 / 2 : ℝ)) *
      Real.exp (-(a ^ 2 / (4 * t))) ≤ C * t ^ (-(1 / 2 : ℝ)) := by
    calc
      a / (2 * Real.sqrt π) * t ^ (-(3 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t)))
          = a / (2 * Real.sqrt π) *
              (t ^ (-(3 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t)))) := by ring
      _ ≤ a / (2 * Real.sqrt π) *
            ((4 / (a ^ 2 * Real.exp 1)) * t ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (heat_rpow_le ha ht) hp
      _ = C * t ^ (-(1 / 2 : ℝ)) := by ring
  have heq : Real.exp (-(s.re * t)) * (C * t ^ (-(1 / 2 : ℝ))) =
      C * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(s.re * t))) := by ring
  exact (mul_le_mul_of_nonneg_left hmid (Real.exp_nonneg _)).trans_eq heq

/-- On the positive real axis the heat-kernel integral is `exp(-a √σ)`. Synopsis 5.15;
`GAPS.md` entry 5.13. -/
lemma integral_cexp_heat_real {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    ∫ t in Ioi (0 : ℝ), cexp (-((σ : ℂ) * t)) •
        ((a / (2 * Real.sqrt π) * t ^ (-(3 / 2 : ℝ)) *
          Real.exp (-(a ^ 2 / (4 * t))) : ℝ) : ℂ) =
      cexp (-((a : ℂ) * (σ : ℂ) ^ (1 / 2 : ℂ))) := by
  set g : ℝ → ℝ := fun t ↦ Real.exp (-(σ * t)) *
    (a / (2 * Real.sqrt π) * t ^ (-(3 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t))))
  have hfun : (fun t : ℝ ↦ cexp (-((σ : ℂ) * t)) •
        ((a / (2 * Real.sqrt π) * t ^ (-(3 / 2 : ℝ)) *
          Real.exp (-(a ^ 2 / (4 * t))) : ℝ) : ℂ)) = fun t ↦ (g t : ℂ) := by
    ext t
    rw [smul_eq_mul]
    have harg : -((σ : ℂ) * t) = ((-(σ * t) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg, ← ofReal_exp, ← ofReal_mul]
  rw [hfun]
  have hint := integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioi (0 : ℝ))) (f := g)
  refine hint.trans ?_
  have hsplit : ∀ t ∈ Ioi (0 : ℝ), g t = (a / (2 * Real.sqrt π)) *
      (Real.exp (-(σ * t)) * (t ^ (-(3 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t))))) := by
    intro _ _
    unfold g
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hsplit, integral_const_mul,
    integral_exp_mul_rpow_neg_three_half hσ ha]
  have hcoef : (a / (2 * Real.sqrt π)) * (2 * Real.sqrt π / a) = 1 := by field_simp
  have hprod : (a / (2 * Real.sqrt π)) *
        ((2 * Real.sqrt π / a) * Real.exp (-(a * Real.sqrt σ))) =
      Real.exp (-(a * Real.sqrt σ)) := by rw [← mul_assoc, hcoef, one_mul]
  rw [hprod]
  refine (ofReal_exp _).trans ?_
  congr 1
  rw [Real.sqrt_eq_rpow]
  push_cast
  rw [ofReal_cpow hσ.le (1 / 2)]
  push_cast
  ring

/-- `s ↦ e^{-a √s}` is holomorphic on `re s > 0`. Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma differentiableOn_heat_rhs {a : ℝ} :
    DifferentiableOn ℂ (fun z : ℂ ↦ cexp (-((a : ℂ) * z ^ (1 / 2 : ℂ)))) {z | 0 < z.re} :=
  (differentiableOn_id.cpow_const fun _ hz ↦ Or.inl hz).const_mul (a : ℂ) |>.neg.cexp

/-- The heat-kernel integral is holomorphic for `re z > 0`. Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma differentiableOn_integral_heat {a : ℝ} (ha : 0 < a) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) •
        ((a / (2 * Real.sqrt π) * t ^ (-(3 / 2 : ℝ)) *
          Real.exp (-(a ^ 2 / (4 * t))) : ℝ) : ℂ)) {z | 0 < z.re} := by
  intro z₀ hz₀
  have hz₀' : 0 < z₀.re := hz₀
  set ε : ℝ := z₀.re / 2
  have hε0 : 0 < ε := by positivity
  set C : ℝ := a / (2 * Real.sqrt π) * (4 / (a ^ 2 * Real.exp 1))
  set φ : ℝ → ℂ := fun t ↦
    ((a / (2 * Real.sqrt π) * t ^ (-(3 / 2 : ℝ)) *
      Real.exp (-(a ^ 2 / (4 * t))) : ℝ) : ℂ)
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
    (Complex.continuous_ofReal.comp_continuousOn continuousOn_heatKernel).aestronglyMeasurable
      measurableSet_Ioi
  have hmeas : ∀ z : ℂ, AEStronglyMeasurable (fun t : ℝ ↦ cexp (-(z * t)) • φ t)
      (volume.restrict (Ioi 0)) := fun z ↦ (aestronglyMeasurable_cexp_smul_iff z).2 hφm
  have hbd : IntegrableOn (fun t : ℝ ↦ C * (t ^ (1 / 2 : ℝ) * Real.exp (-(ε * t))))
      (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (1 / 2 : ℝ)) (p := 1)
      (by norm_num) one_pos hε0
    refine IntegrableOn.congr_fun (h.const_mul C) (fun _ _ ↦ ?_) measurableSet_Ioi
    rw [Real.rpow_one, neg_mul_eq_neg_mul]
  have hint : IntegrableOn (fun t : ℝ ↦ cexp (-(z₀ * t)) • φ t) (Ioi 0) :=
    laplaceIntegrable_heatKernel ha hz₀'
  have hcont : Continuous fun t : ℝ ↦ (-(t : ℂ) * cexp (-(z₀ * t))) :=
    (Complex.continuous_ofReal.neg.comp continuous_id).mul
      (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg))
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z : ℂ ↦ fun t : ℝ ↦ cexp (-(z * t)) • φ t)
    (F' := fun z : ℂ ↦ fun t : ℝ ↦ (-(t : ℂ) * cexp (-(z * t))) • φ t)
    (bound := fun t : ℝ ↦ C * (t ^ (1 / 2 : ℝ) * Real.exp (-(ε * t))))
    (Metric.ball_mem_nhds z₀ hε0) (Eventually.of_forall hmeas) hint
    (hcont.aestronglyMeasurable.smul hφm) ?_ hbd ?_
  · exact hd.2.differentiableAt.differentiableWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) z hz
    rw [norm_smul, norm_mul, norm_neg, norm_real, Real.norm_of_nonneg ht.le, norm_cexp_neg_mul]
    exact norm_heat_param_le ha ht (hball z hz)
  · refine Eventually.of_forall fun t z _ ↦ ?_
    have hderiv := ((hasDerivAt_id z).mul_const (t : ℂ)).neg.cexp
    simp only [id, one_mul, Pi.neg_apply] at hderiv
    convert hderiv.smul_const (φ t) using 2
    ring

/-- The heat-kernel integral equals `e^{-a √s}` for `re s > 0`. Synopsis 5.15;
`GAPS.md` entry 5.13. -/
lemma integral_heatKernel_eq {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), cexp (-(s * t)) •
        ((a / (2 * Real.sqrt π) * t ^ (-(3 / 2 : ℝ)) *
          Real.exp (-(a ^ 2 / (4 * t))) : ℝ) : ℂ) =
      cexp (-((a : ℂ) * s ^ (1 / 2 : ℂ))) := by
  let U : Set ℂ := {z | 0 < z.re}
  let F : ℂ → ℂ := fun z ↦ ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) •
    ((a / (2 * Real.sqrt π) * t ^ (-(3 / 2 : ℝ)) *
      Real.exp (-(a ^ 2 / (4 * t))) : ℝ) : ℂ)
  let G : ℂ → ℂ := fun z ↦ cexp (-((a : ℂ) * z ^ (1 / 2 : ℂ)))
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
      simpa [F, G] using integral_cexp_heat_real ha hpos
  exact (differentiableOn_integral_heat ha).analyticOnNhd hopen
    |>.eqOn_of_preconnected_of_frequently_eq
      ((differentiableOn_heat_rhs (a := a)).analyticOnNhd hopen) hpre hone hfreq hs

/-- **The heat-kernel (Lévy) pair** (Doetsch, table, p. 320, no. 49): for `a > 0` and `re s > 0`,
the Laplace transform of `ψ_a(t) = a/(2√π) t^{-3/2} e^{-a²/(4t)}` is `e^{-a√s}`, principal root.
Synopsis 5.15. -/
theorem hasLaplace_heatKernel {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦
      ((a / (2 * Real.sqrt π) * t ^ (-(3 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t))) : ℝ) : ℂ))
      s (cexp (-(a * s ^ (1 / 2 : ℂ)))) := by
  have hL := laplaceIntegrable_heatKernel ha hs
  have h := hL.hasLaplace
  rwa [integral_heatKernel_eq ha hs] at h

/-- (Doetsch, table, p. 320, no. 50): for `a ≥ 0` and `re s > 0`,
`𝓛 [(πt)^{-1/2} e^{-a²/(4t)}] (s) = e^{-a√s} / √s`, principal roots. Synopsis 5.15. -/
theorem hasLaplace_rpow_neg_half_mul_exp {a : ℝ} (ha : 0 ≤ a) {s : ℂ} (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ (((π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t))) : ℝ) : ℂ))
      s (cexp (-(a * s ^ (1 / 2 : ℂ))) / s ^ (1 / 2 : ℂ)) := by
  have hL := laplaceIntegrable_halfKernel (a := a) hs
  have h := hL.hasLaplace
  rwa [integral_halfKernel_eq ha hs] at h

/-- Derivative of `b ↦ erfc(b / (2 √t))`. Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma hasDerivAt_erfc_div_sqrt {t b : ℝ} (ht : 0 < t) :
    HasDerivAt (fun b : ℝ ↦ TauCeti.Real.erfc (b / (2 * Real.sqrt t)))
      (-((π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(b ^ 2 / (4 * t))))) b := by
  have hderiv : HasDerivAt (fun b : ℝ ↦ b / (2 * Real.sqrt t)) (1 / (2 * Real.sqrt t)) b := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id b).mul_const (2 * Real.sqrt t)⁻¹
  have hchain := (TauCeti.Real.hasDerivAt_erfc (b / (2 * Real.sqrt t))).comp b hderiv
  have hsq : (b / (2 * Real.sqrt t)) ^ 2 = b ^ 2 / (4 * t) := by
    rw [div_pow]
    congr 1
    rw [mul_pow, Real.sq_sqrt ht.le]
    norm_num
  have hcoef : 2 / Real.sqrt π * (1 / (2 * Real.sqrt t)) = (π * t) ^ (-(1 / 2 : ℝ)) := by
    have hmul : Real.sqrt (π * t) = Real.sqrt π * Real.sqrt t := Real.sqrt_mul Real.pi_nonneg t
    calc
      2 / Real.sqrt π * (1 / (2 * Real.sqrt t)) = 1 / (Real.sqrt π * Real.sqrt t) := by
        field_simp
      _ = 1 / Real.sqrt (π * t) := by rw [hmul]
      _ = (π * t) ^ (-(1 / 2 : ℝ)) := by
        rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg (mul_nonneg Real.pi_nonneg ht.le)]
  have heq : -(2 / Real.sqrt π * Real.exp (-((b / (2 * Real.sqrt t)) ^ 2))) *
        (1 / (2 * Real.sqrt t)) =
      -((π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(b ^ 2 / (4 * t)))) := by
    rw [hsq]
    have hmul : 2 / Real.sqrt π * Real.exp (-(b ^ 2 / (4 * t))) * (1 / (2 * Real.sqrt t)) =
        (π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(b ^ 2 / (4 * t))) := by
      calc
        2 / Real.sqrt π * Real.exp (-(b ^ 2 / (4 * t))) * (1 / (2 * Real.sqrt t))
            = (2 / Real.sqrt π * (1 / (2 * Real.sqrt t))) *
                Real.exp (-(b ^ 2 / (4 * t))) := by ring
        _ = (π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(b ^ 2 / (4 * t))) := by rw [hcoef]
    rw [← hmul]
    ring
  exact hchain.congr_deriv heq

/-- `erfc(a / (2 √t)) = 1 - ∫_0^a (π t)^{-1/2} exp(-b²/(4t)) db`. Synopsis 5.15;
`GAPS.md` entry 5.13. -/
lemma erfc_eq_one_sub_integral {a t : ℝ} (ht : 0 < t) :
    TauCeti.Real.erfc (a / (2 * Real.sqrt t)) =
      1 - ∫ b in (0 : ℝ)..a, (π * t) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(b ^ 2 / (4 * t))) := by
  have hcont : Continuous fun b : ℝ ↦
      (π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(b ^ 2 / (4 * t))) :=
    continuous_const.mul (Real.continuous_exp.comp
      ((continuous_pow 2).div_const (4 * t)).neg)
  have hint := hcont.neg.intervalIntegrable (μ := volume) 0 a
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun b _ ↦ hasDerivAt_erfc_div_sqrt ht) hint
  have hzero : (0 : ℝ) / (2 * Real.sqrt t) = 0 := zero_div _
  rw [hzero, TauCeti.Real.erfc_zero, intervalIntegral.integral_neg] at hftc
  rw [eq_sub_iff_add_eq] at hftc
  rw [← hftc]
  ring

/-- For `a ≥ 0` and `t > 0`, `erfc(a / (2 √t))` lies in `[0, 1]`. Synopsis 5.15;
`GAPS.md` entry 5.13. -/
lemma erfc_div_sqrt_mem_Icc {a t : ℝ} (ha : 0 ≤ a) (_ht : 0 < t) :
    TauCeti.Real.erfc (a / (2 * Real.sqrt t)) ∈ Icc (0 : ℝ) 1 := by
  have hx : 0 ≤ a / (2 * Real.sqrt t) :=
    div_nonneg ha (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  refine ⟨(TauCeti.Real.erfc_pos _).le, ?_⟩
  rw [TauCeti.Real.erfc_def]
  exact sub_le_self 1 (TauCeti.Real.erf_nonneg hx)

/-- `t ↦ erfc(a / (2 √t))` is continuous on `(0, ∞)`. Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma continuousOn_erfc_div_sqrt {a : ℝ} :
    ContinuousOn (fun t : ℝ ↦ TauCeti.Real.erfc (a / (2 * Real.sqrt t))) (Ioi 0) := by
  have ht : ContinuousOn (fun t : ℝ ↦ t) (Ioi 0) := continuousOn_id
  have hdiv : ContinuousOn (fun t : ℝ ↦ a / (2 * Real.sqrt t)) (Ioi 0) :=
    continuousOn_const.div (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn ht))
      fun t ht ↦ mul_ne_zero (by norm_num) (Real.sqrt_pos.2 ht).ne'
  exact TauCeti.Real.continuous_erfc.comp_continuousOn hdiv

/-- `erfc(a / (2 √t))` is Laplace-integrable for `re s > 0`. Synopsis 5.15; `GAPS.md`
entry 5.13. -/
lemma laplaceIntegrable_erfc {a : ℝ} (ha : 0 ≤ a) {s : ℂ} (hs : 0 < s.re) :
    LaplaceIntegrable (fun t : ℝ ↦ (TauCeti.Real.erfc (a / (2 * Real.sqrt t)) : ℂ)) s := by
  rw [laplaceIntegrable_iff_integrableOn_norm]
  refine ⟨(Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_erfc_div_sqrt (a := a))).aestronglyMeasurable measurableSet_Ioi, ?_⟩
  have hexp : ContinuousOn (fun t : ℝ ↦ Real.exp (-(s.re * t))) (Ioi 0) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id).neg
  have hcont := hexp.mul ((Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_erfc_div_sqrt (a := a))).norm)
  refine Integrable.mono' (exp_neg_integrableOn_Ioi 0 hs)
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hmem := erfc_div_sqrt_mem_Icc ha ht
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)), norm_real,
    Real.norm_of_nonneg hmem.1, neg_mul_eq_neg_mul]
  exact mul_le_of_le_one_right (Real.exp_nonneg _) hmem.2

/-- `∫₀^∞ e^{-s t} dt = 1 / s` for `re s > 0`. Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma integral_cexp_one {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), cexp (-(s * t)) • (1 : ℂ) = s⁻¹ := by
  have hL : LaplaceIntegrable (fun _ : ℝ ↦ (1 : ℂ)) s := by
    rw [laplaceIntegrable_iff_integrableOn_norm]
    refine ⟨aestronglyMeasurable_const, ?_⟩
    simpa [norm_one] using exp_neg_integrableOn_Ioi (0 : ℝ) hs
  rw [← hL.laplace_eq_integral, (hasLaplace_one hs).laplace_eq]

/-- `∫_0^a exp(-b √s) / √s db = (1 - exp(-a √s)) / s`. Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma integral_cexp_neg_sqrt {a : ℝ} (_ha : 0 ≤ a) {s : ℂ} (hs : 0 < s.re) :
    ∫ b in (0 : ℝ)..a, cexp (-((b : ℂ) * s ^ (1 / 2 : ℂ))) / s ^ (1 / 2 : ℂ) =
      (1 - cexp (-((a : ℂ) * s ^ (1 / 2 : ℂ)))) / s := by
  set β : ℂ := s ^ (1 / 2 : ℂ)
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hβ : β ≠ 0 := (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 hs0
  have hsq : β * β = s := by
    rw [← cpow_add (1 / 2) (1 / 2) hs0]
    norm_num
  have hderiv : ∀ b ∈ uIcc (0 : ℝ) a, HasDerivAt
      (fun b : ℝ ↦ -(cexp (-((b : ℂ) * β)) * β⁻¹)) (cexp (-((b : ℂ) * β))) b := by
    intro b _
    have hmul : HasDerivAt (fun z : ℂ ↦ z * β) β (b : ℂ) := hasDerivAt_mul_const β
    have hlin : HasDerivAt (fun y : ℝ ↦ -((y : ℂ) * β)) (-β) b :=
      (hmul.neg.congr_of_eventuallyEq (by filter_upwards with z; rfl)).comp_ofReal
    have hant := (hlin.cexp.mul_const β⁻¹).neg.congr_of_eventuallyEq
      (by filter_upwards with y; rfl)
    exact hant.congr_deriv (by
      rw [mul_assoc, neg_mul, mul_neg, neg_neg, mul_inv_cancel₀ hβ, mul_one])
  have hint : IntervalIntegrable (fun b : ℝ ↦ cexp (-((b : ℂ) * β))) volume 0 a :=
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.mul continuous_const).neg))
      |>.intervalIntegrable (μ := volume) 0 a
  suffices hI : ∫ b in (0 : ℝ)..a, cexp (-((b : ℂ) * β)) =
      (1 - cexp (-((a : ℂ) * β))) / β by
    rw [intervalIntegral.integral_div, hI, div_div, hsq]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hftc]
  simp only [ofReal_zero, zero_mul, neg_zero, Complex.exp_zero]
  field_simp [hβ]
  ring

/-- The half-kernel integrand is continuous for `t > 0`. Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma continuousOn_cexp_halfKernel_prod {s : ℂ} :
    ContinuousOn (fun p : ℝ × ℝ ↦ cexp (-(s * p.2)) *
      (((π * p.2) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(p.1 ^ 2 / (4 * p.2))) : ℝ) : ℂ)) (univ ×ˢ Ioi (0 : ℝ)) := by
  have ht : ContinuousOn (fun p : ℝ × ℝ ↦ p.2) (univ ×ˢ Ioi 0) := continuous_snd.continuousOn
  have hπt : ContinuousOn (fun p : ℝ × ℝ ↦ π * p.2) _ := continuousOn_const.mul ht
  have hr : ContinuousOn (fun p : ℝ × ℝ ↦ (π * p.2) ^ (-(1 / 2 : ℝ))) _ :=
    hπt.rpow_const fun p hp ↦ Or.inl (mul_pos Real.pi_pos (mem_prod.mp hp).2).ne'
  have hdiv : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ 2 / (4 * p.2)) _ :=
    ((continuous_pow 2).comp_continuousOn continuous_fst.continuousOn).div
      (continuousOn_const.mul ht) fun p hp ↦ mul_ne_zero (by norm_num) (mem_prod.mp hp).2.ne'
  have hreal := hr.mul (Real.continuous_exp.comp_continuousOn hdiv.neg)
  have hcexp : ContinuousOn (fun p : ℝ × ℝ ↦ cexp (-(s * p.2))) _ :=
    Complex.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ht)).neg)
  exact hcexp.mul (Complex.continuous_ofReal.comp_continuousOn hreal)

/-- Norm bound for the half-kernel Laplace integrand, uniform in the Gaussian parameter.
Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma norm_cexp_halfKernel_le {b t : ℝ} (ht : 0 < t) (s : ℂ) :
    ‖cexp (-(s * t)) * (((π * t) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-(b ^ 2 / (4 * t))) : ℝ) : ℂ)‖ ≤
      π ^ (-(1 / 2 : ℝ)) * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(s.re * t))) := by
  rw [norm_mul, norm_cexp_neg_mul]
  refine (mul_le_mul_of_nonneg_left (norm_halfKernel_le (a := b) ht)
    (Real.exp_nonneg _)).trans_eq ?_
  ring

/-- The half-kernel integrand is integrable on `(0, a) × (0, ∞)`. Synopsis 5.15;
`GAPS.md` entry 5.13. -/
lemma integrable_cexp_halfKernel_uncurry {a : ℝ} (_ha : 0 ≤ a) {s : ℂ} (hs : 0 < s.re) :
    Integrable (Function.uncurry fun b t : ℝ ↦ cexp (-(s * t)) *
      (((π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(b ^ 2 / (4 * t))) : ℝ) : ℂ))
      ((volume.restrict (uIoc 0 a)).prod (volume.restrict (Ioi 0))) := by
  set μ := volume.restrict (uIoc (0 : ℝ) a)
  set ν := volume.restrict (Ioi (0 : ℝ))
  set f : ℝ × ℝ → ℂ := fun p ↦ cexp (-(s * p.2)) *
    (((π * p.2) ^ (-(1 / 2 : ℝ)) * Real.exp (-(p.1 ^ 2 / (4 * p.2))) : ℝ) : ℂ)
  have hμ : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_uIoc]
    exact ENNReal.ofReal_lt_top⟩
  have hmeas : AEStronglyMeasurable f (μ.prod ν) := by
    have hcont := (continuousOn_cexp_halfKernel_prod (s := s)).mono
      (Set.prod_mono (Set.subset_univ (uIoc (0 : ℝ) a)) (Subset.refl (Ioi (0 : ℝ))))
    have hset : MeasurableSet (uIoc 0 a ×ˢ Ioi (0 : ℝ)) :=
      measurableSet_uIoc.prod measurableSet_Ioi
    have hμν : μ.prod ν =
        (volume.prod volume).restrict (uIoc (0 : ℝ) a ×ˢ Ioi (0 : ℝ)) := by
      simp [μ, ν, Measure.prod_restrict]
    rw [hμν]
    exact hcont.aestronglyMeasurable hset
  set dom : ℝ → ℝ := fun t ↦
    π ^ (-(1 / 2 : ℝ)) * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(s.re * t)))
  have hdom : IntegrableOn dom (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := -(1 / 2 : ℝ)) (p := 1)
      (b := s.re) (by norm_num) one_pos hs
    refine IntegrableOn.congr_fun (h.const_mul (π ^ (-(1 / 2 : ℝ)))) (fun _ _ ↦ ?_)
      measurableSet_Ioi
    rw [Real.rpow_one, neg_mul]
  have hprod := hdom.comp_snd μ
  refine Integrable.mono' hprod hmeas ?_
  have hpos : MeasurableSet {p : ℝ × ℝ | 0 < p.2} :=
    (isOpen_lt continuous_const continuous_snd).measurableSet
  have htpos : ∀ᵐ p ∂μ.prod ν, 0 < p.2 :=
    (Measure.ae_prod_iff_ae_ae hpos).2
      (Eventually.of_forall fun _ ↦ ae_restrict_mem measurableSet_Ioi)
  filter_upwards [htpos] with p ht
  simpa [f, dom, Function.uncurry] using norm_cexp_halfKernel_le ht s

/-- Integrating the half kernel in its Gaussian parameter. Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma integral_cexp_sub_kernel {a : ℝ} (ha : 0 ≤ a) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), cexp (-(s * t)) * ((∫ b in (0 : ℝ)..a,
      (π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(b ^ 2 / (4 * t))) : ℝ) : ℂ) =
      (1 - cexp (-((a : ℂ) * s ^ (1 / 2 : ℂ)))) / s := by
  set f : ℝ → ℝ → ℂ := fun b t ↦ cexp (-(s * t)) *
    (((π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(b ^ 2 / (4 * t))) : ℝ) : ℂ)
  have hpull : ∀ t ∈ Ioi (0 : ℝ), cexp (-(s * t)) * ((∫ b in (0 : ℝ)..a,
      (π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(b ^ 2 / (4 * t))) : ℝ) : ℂ) =
      ∫ b in (0 : ℝ)..a, f b t := by
    intro _ _
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hpull]
  have hswap := intervalIntegral_integral_swap
    (μ := volume.restrict (Ioi (0 : ℝ))) (integrable_cexp_halfKernel_uncurry ha hs)
  rw [← hswap]
  have hinner : EqOn (fun b : ℝ ↦ ∫ t in Ioi (0 : ℝ), f b t)
      (fun b : ℝ ↦ cexp (-((b : ℂ) * s ^ (1 / 2 : ℂ))) / s ^ (1 / 2 : ℂ)) (uIcc 0 a) := by
    intro b hb
    have hb0 : 0 ≤ b := by
      rw [uIcc, min_eq_left ha, max_eq_right ha] at hb
      exact (mem_Icc.mp hb).1
    simpa [f, smul_eq_mul] using integral_halfKernel_eq hb0 hs
  rw [intervalIntegral.integral_congr hinner, integral_cexp_neg_sqrt ha hs]

/-- The Laplace integral of `erfc(a / (2 √t))` equals `e^{-a √s} / s`. Synopsis 5.15;
`GAPS.md` entry 5.13. -/
lemma integral_erfc_eq {a : ℝ} (ha : 0 ≤ a) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), cexp (-(s * t)) •
        (TauCeti.Real.erfc (a / (2 * Real.sqrt t)) : ℂ) =
      cexp (-((a : ℂ) * s ^ (1 / 2 : ℂ))) / s := by
  set g : ℝ → ℂ := fun t ↦ cexp (-(s * t)) * ((∫ b in (0 : ℝ)..a,
    (π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(b ^ 2 / (4 * t))) : ℝ) : ℂ)
  have hone : IntegrableOn (fun t : ℝ ↦ cexp (-(s * t)) • (1 : ℂ)) (Ioi 0) := by
    have hL : LaplaceIntegrable (fun _ : ℝ ↦ (1 : ℂ)) s := by
      rw [laplaceIntegrable_iff_integrableOn_norm]
      refine ⟨aestronglyMeasurable_const, ?_⟩
      simpa [norm_one] using exp_neg_integrableOn_Ioi (0 : ℝ) hs
    exact hL
  have herfc := laplaceIntegrable_erfc ha hs
  have hpoint : ∀ t ∈ Ioi (0 : ℝ),
      cexp (-(s * t)) • (TauCeti.Real.erfc (a / (2 * Real.sqrt t)) : ℂ) =
        cexp (-(s * t)) • (1 : ℂ) - g t := by
    intro t ht
    rw [erfc_eq_one_sub_integral ht, ofReal_sub, ofReal_one, smul_sub]
    simp only [smul_eq_mul, g]
  have hg : IntegrableOn g (Ioi 0) := by
    refine (hone.sub herfc).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Pi.sub_apply]
    have h := hpoint t ht
    rw [h]
    simp only [smul_eq_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint, integral_sub hone hg,
    integral_cexp_one hs, integral_cexp_sub_kernel ha hs, inv_eq_one_div]
  ring

/-- **The complementary error function** (Doetsch, table, p. 320, no. 53): for `a ≥ 0` and
`re s > 0`, `𝓛 [erfc(a/(2√t))] (s) = e^{-a√s} / s`, principal root. Synopsis 5.15. -/
theorem hasLaplace_erfc {a : ℝ} (ha : 0 ≤ a) {s : ℂ} (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ (TauCeti.Real.erfc (a / (2 * Real.sqrt t)) : ℂ)) s
      (cexp (-(a * s ^ (1 / 2 : ℂ))) / s) := by
  have hL := laplaceIntegrable_erfc ha hs
  have h := hL.hasLaplace
  rwa [integral_erfc_eq ha hs] at h

/-- `exp(-(a x - b/x)²/(4t))` is the completed Gaussian. Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma exp_linear_phase_eq {a b t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    Real.exp (-((a * x - b / x) ^ 2 / (4 * t))) =
      Real.exp (a * b / (2 * t)) * Real.exp
        (-((a / (2 * Real.sqrt t)) ^ 2 * x ^ 2 +
          (b / (2 * Real.sqrt t)) ^ 2 / x ^ 2)) := by
  have hx0 : x ≠ 0 := hx.ne'
  have hβ : (a / (2 * Real.sqrt t)) ^ 2 = a ^ 2 / (4 * t) := by
    rw [div_pow, mul_pow, Real.sq_sqrt ht.le]
    norm_num
  have hγ : (b / (2 * Real.sqrt t)) ^ 2 = b ^ 2 / (4 * t) := by
    rw [div_pow, mul_pow, Real.sq_sqrt ht.le]
    norm_num
  have hsq : (a * x - b / x) ^ 2 / (4 * t) =
      a ^ 2 / (4 * t) * x ^ 2 + (b ^ 2 / (4 * t)) / x ^ 2 - a * b / (2 * t) := by
    field_simp [hx0]
    ring
  rw [← Real.exp_add]
  congr 1
  rw [hβ, hγ, hsq]
  ring

/-- The linear heat phase is integrable on `(0, ∞)`. Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma integrableOn_exp_linear_phase {a b t : ℝ} (ha : 0 < a) (_hb : 0 < b) (ht : 0 < t) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-((a * x - b / x) ^ 2 / (4 * t)))) (Ioi 0) := by
  have hβ : 0 < a / (2 * Real.sqrt t) :=
    div_pos ha (mul_pos two_pos (Real.sqrt_pos.2 ht))
  refine IntegrableOn.congr_fun
    ((integrableOn_exp_neg_mul_sq_sub_div_sq (γ := b / (2 * Real.sqrt t)) hβ).const_mul
      (Real.exp (a * b / (2 * t))))
    (fun x hx ↦ (exp_linear_phase_eq ht hx).symm) measurableSet_Ioi

/-- `exp(-(β² x² + γ²/x²)) / x²` is integrable on `(0, ∞)`. Synopsis 5.15; `GAPS.md`
entry 5.13. -/
lemma integrableOn_exp_neg_mul_sq_div_sq {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    IntegrableOn (fun x : ℝ ↦
      Real.exp (-(β ^ 2 * x ^ 2 + γ ^ 2 / x ^ 2)) / x ^ 2) (Ioi 0) := by
  have hcont : ContinuousOn (fun x : ℝ ↦
      Real.exp (-(β ^ 2 * x ^ 2 + γ ^ 2 / x ^ 2)) / x ^ 2) (Ioi 0) :=
    (continuousOn_exp_neg_mul_sq_sub_div_sq (β := β) (γ := γ)).div
      ((continuous_pow 2).continuousOn) fun x hx ↦ pow_ne_zero 2 hx.ne'
  refine Integrable.mono'
    ((integrableOn_exp_neg_sq hβ).const_mul (1 / (γ ^ 2 * Real.exp 1)))
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
  calc
    Real.exp (-(β ^ 2 * x ^ 2 + γ ^ 2 / x ^ 2)) / x ^ 2
        = Real.exp (-(β ^ 2 * x ^ 2)) *
            (x⁻¹ ^ 2 * Real.exp (-(γ ^ 2 * x⁻¹ ^ 2))) := by
          have hexp : -(β ^ 2 * x ^ 2 + γ ^ 2 / x ^ 2) =
              -(β ^ 2 * x ^ 2) + -(γ ^ 2 * x⁻¹ ^ 2) := by
            rw [div_eq_mul_inv, inv_pow]
            ring
          rw [hexp, Real.exp_add, inv_pow, div_eq_mul_inv]
          ring
    _ ≤ Real.exp (-(β ^ 2 * x ^ 2)) * (1 / (γ ^ 2 * Real.exp 1)) :=
          mul_le_mul_of_nonneg_left (div_sq_mul_exp_neg_div_sq_le hγ hx) (Real.exp_nonneg _)
    _ = 1 / (γ ^ 2 * Real.exp 1) * Real.exp (-(β ^ 2 * x ^ 2)) := by ring

/-- `exp(-(a x - b/x)²/(4t)) / x²` is integrable on `(0, ∞)`. Synopsis 5.15; `GAPS.md`
entry 5.13. -/
lemma integrableOn_exp_linear_phase_div {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    IntegrableOn (fun x : ℝ ↦
      Real.exp (-((a * x - b / x) ^ 2 / (4 * t))) / x ^ 2) (Ioi 0) := by
  have hβ : 0 < a / (2 * Real.sqrt t) :=
    div_pos ha (mul_pos two_pos (Real.sqrt_pos.2 ht))
  have hγ : 0 < b / (2 * Real.sqrt t) :=
    div_pos hb (mul_pos two_pos (Real.sqrt_pos.2 ht))
  refine IntegrableOn.congr_fun
    ((integrableOn_exp_neg_mul_sq_div_sq hβ hγ).const_mul (Real.exp (a * b / (2 * t))))
    (fun x hx ↦ ?_) measurableSet_Ioi
  symm
  rw [exp_linear_phase_eq ht hx, mul_div_assoc]

/-- `∫₀^∞ exp(-(a x - b/x)²/(4t)) dx = √(π t) / a`. Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma integral_exp_linear_phase {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-((a * x - b / x) ^ 2 / (4 * t))) =
      Real.sqrt (π * t) / a := by
  set β : ℝ := a / (2 * Real.sqrt t)
  set γ : ℝ := b / (2 * Real.sqrt t)
  have hβ : 0 < β := div_pos ha (mul_pos two_pos (Real.sqrt_pos.2 ht))
  have hγ : 0 < γ := div_pos hb (mul_pos two_pos (Real.sqrt_pos.2 ht))
  have hprod : 2 * β * γ = a * b / (2 * t) := by
    unfold β γ
    have hsq := Real.sq_sqrt ht.le
    field_simp [hsq]
    exact hsq.symm
  have hcoef : Real.sqrt π / (2 * β) = Real.sqrt (π * t) / a := by
    have hsqrt := Real.sqrt_mul Real.pi_nonneg t
    have hsq := Real.sq_sqrt ht.le
    unfold β
    rw [hsqrt]
    field_simp [hsq]
  have hpoint : ∀ x ∈ Ioi (0 : ℝ),
      Real.exp (-((a * x - b / x) ^ 2 / (4 * t))) =
        Real.exp (a * b / (2 * t)) *
          Real.exp (-(β ^ 2 * x ^ 2 + γ ^ 2 / x ^ 2)) := by
    intro x hx
    simpa [β, γ] using exp_linear_phase_eq ht hx
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint, integral_const_mul,
    integral_exp_neg_mul_sq_sub_div_sq hβ hγ.le]
  calc
    Real.exp (a * b / (2 * t)) * (Real.sqrt π / (2 * β) * Real.exp (-(2 * β * γ)))
        = Real.sqrt π / (2 * β) *
            (Real.exp (a * b / (2 * t)) * Real.exp (-(2 * β * γ))) := by ring
    _ = Real.sqrt π / (2 * β) := by
          rw [← Real.exp_add, hprod, add_neg_cancel, Real.exp_zero, mul_one]
    _ = Real.sqrt (π * t) / a := hcoef

/-- `∫₀^∞ exp(-(a x - b/x)²/(4t)) / x² dx = √(π t) / b`. Synopsis 5.15; `GAPS.md`
entry 5.13. -/
lemma integral_exp_linear_phase_div {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-((a * x - b / x) ^ 2 / (4 * t))) / x ^ 2 =
      Real.sqrt (π * t) / b := by
  set β : ℝ := a / (2 * Real.sqrt t)
  set γ : ℝ := b / (2 * Real.sqrt t)
  have hβ : 0 < β := div_pos ha (mul_pos two_pos (Real.sqrt_pos.2 ht))
  have hγ : 0 < γ := div_pos hb (mul_pos two_pos (Real.sqrt_pos.2 ht))
  have hprod : 2 * β * γ = a * b / (2 * t) := by
    unfold β γ
    have hsq := Real.sq_sqrt ht.le
    field_simp [hsq]
    exact hsq.symm
  have hcoef : Real.sqrt π / (2 * γ) = Real.sqrt (π * t) / b := by
    have hsqrt := Real.sqrt_mul Real.pi_nonneg t
    have hsq := Real.sq_sqrt ht.le
    unfold γ
    rw [hsqrt]
    field_simp [hsq]
  have hpoint : ∀ x ∈ Ioi (0 : ℝ),
      Real.exp (-((a * x - b / x) ^ 2 / (4 * t))) / x ^ 2 =
        Real.exp (a * b / (2 * t)) *
          (Real.exp (-(β ^ 2 * x ^ 2 + γ ^ 2 / x ^ 2)) / x ^ 2) := by
    intro x hx
    simp only [β, γ]
    rw [← mul_div_assoc, ← exp_linear_phase_eq ht hx]
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint, integral_const_mul,
    integral_exp_div_sq_Ioi hβ hγ]
  calc
    Real.exp (a * b / (2 * t)) * (Real.sqrt π / (2 * γ) * Real.exp (-(2 * β * γ)))
        = Real.sqrt π / (2 * γ) *
            (Real.exp (a * b / (2 * t)) * Real.exp (-(2 * β * γ))) := by ring
    _ = Real.sqrt π / (2 * γ) := by
          rw [← Real.exp_add, hprod, add_neg_cancel, Real.exp_zero, mul_one]
    _ = Real.sqrt (π * t) / b := hcoef

/-- Derivative of `x ↦ (1 + x²)⁻¹` on `(0, ∞)`. Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma hasDerivWithinAt_inv_one_add_sq {x : ℝ} (_hx : 0 < x) :
    HasDerivWithinAt (fun u : ℝ ↦ (1 + u ^ 2)⁻¹)
      (-(2 * x) / (1 + x ^ 2) ^ 2) (Ioi 0) x := by
  have hpow : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * x) x := by
    simpa [pow_one] using hasDerivAt_pow 2 x
  have hadd : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * x) x := by
    simpa [pow_one, Pi.add_def, zero_add] using
      (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x)
  exact (hadd.inv (by positivity : 1 + x ^ 2 ≠ 0)).hasDerivWithinAt

/-- `(1 + x²)⁻¹` sends `(0, ∞)` onto `(0, 1)`. Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma image_inv_one_add_sq :
    (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) '' Ioi (0 : ℝ) = Ioo 0 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    dsimp
    have hx1 : 0 < 1 + x ^ 2 := by positivity
    refine ⟨inv_pos.2 hx1, ?_⟩
    rw [← one_div]
    exact (div_lt_one hx1).2 (by nlinarith [sq_pos_of_pos hx])
  · intro hy
    have hy0 : 0 < y := hy.1
    have hy1 : y < 1 := hy.2
    refine ⟨Real.sqrt ((1 - y) / y), Real.sqrt_pos.2 (div_pos (sub_pos.2 hy1) hy0), ?_⟩
    dsimp
    rw [Real.sq_sqrt (div_nonneg (sub_nonneg.2 hy1.le) hy0.le)]
    field_simp [hy0.ne']
    ring

/-- The substituted heat exponent. Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma heat_exponent_subst {a b t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    a ^ 2 / (4 * t * (1 + x ^ 2)⁻¹) + b ^ 2 / (4 * t * (1 - (1 + x ^ 2)⁻¹)) =
      (a + b) ^ 2 / (4 * t) + (a * x - b / x) ^ 2 / (4 * t) := by
  have hx0 : x ≠ 0 := hx.ne'
  have ht0 : t ≠ 0 := ht.ne'
  have h1 : 1 + x ^ 2 ≠ 0 := by positivity
  have h1v : 1 - (1 + x ^ 2)⁻¹ ≠ 0 := by
    have hlt : (1 + x ^ 2)⁻¹ < 1 := by
      rw [← one_div]
      exact (div_lt_one (by positivity)).2 (by nlinarith [sq_pos_of_pos hx])
    exact (sub_pos.2 hlt).ne'
  field_simp [hx0, ht0, h1, h1v]
  ring

/-- Absolute derivative times `(v (1 - v))^{-3/2}` at `v = (1 + x²)⁻¹`. Synopsis 5.15;
`GAPS.md` entry 5.13. -/
lemma rpow_abs_deriv_inv_sq {x : ℝ} (hx : 0 < x) :
    |-(2 * x) / (1 + x ^ 2) ^ 2| *
        (((1 + x ^ 2)⁻¹ * (1 - (1 + x ^ 2)⁻¹)) ^ (-(3 / 2 : ℝ))) =
      2 * (1 + (x ^ 2)⁻¹) := by
  have hx0 : x ≠ 0 := hx.ne'
  have habs : |-(2 * x) / (1 + x ^ 2) ^ 2| = 2 * x / (1 + x ^ 2) ^ 2 := by
    rw [abs_div, abs_neg, abs_of_pos (mul_pos two_pos hx),
      abs_of_pos (pow_pos (by positivity) 2)]
  have hprod : (1 + x ^ 2)⁻¹ * (1 - (1 + x ^ 2)⁻¹) =
      x ^ 2 / (1 + x ^ 2) ^ 2 := by
    field_simp
    ring
  have hrpow : ((1 + x ^ 2)⁻¹ * (1 - (1 + x ^ 2)⁻¹)) ^ (-(3 / 2 : ℝ)) =
      (1 + x ^ 2) ^ 3 / x ^ 3 := by
    rw [hprod]
    have hnn : 0 ≤ x ^ 2 / (1 + x ^ 2) ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [Real.rpow_neg hnn, Real.div_rpow (sq_nonneg x) (sq_nonneg (1 + x ^ 2))]
    have hx3 : (x ^ 2) ^ (3 / 2 : ℝ) = x ^ 3 := by
      rw [← Real.rpow_two, ← Real.rpow_mul hx.le]
      norm_num
    have hb3 : ((1 + x ^ 2) ^ 2) ^ (3 / 2 : ℝ) = (1 + x ^ 2) ^ 3 := by
      rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hx3, hb3, inv_div]
  rw [habs, hrpow]
  field_simp [hx0]
  ring

/-- The heat integrand after `v = (1 + x²)⁻¹`. Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma subst_heat_integrand {a b t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    |-(2 * x) / (1 + x ^ 2) ^ 2| *
        (((1 + x ^ 2)⁻¹ * (1 - (1 + x ^ 2)⁻¹)) ^ (-(3 / 2 : ℝ)) *
          Real.exp (-(a ^ 2 / (4 * t * (1 + x ^ 2)⁻¹) +
            b ^ 2 / (4 * t * (1 - (1 + x ^ 2)⁻¹))))) =
      2 * (1 + (x ^ 2)⁻¹) *
        (Real.exp (-((a + b) ^ 2 / (4 * t))) *
          Real.exp (-((a * x - b / x) ^ 2 / (4 * t)))) := by
  have hr := rpow_abs_deriv_inv_sq hx
  rw [heat_exponent_subst ht hx, neg_add, Real.exp_add]
  calc
    |-(2 * x) / (1 + x ^ 2) ^ 2| *
          (((1 + x ^ 2)⁻¹ * (1 - (1 + x ^ 2)⁻¹)) ^ (-(3 / 2 : ℝ)) *
            (Real.exp (-((a + b) ^ 2 / (4 * t))) *
              Real.exp (-((a * x - b / x) ^ 2 / (4 * t)))))
        = (|-(2 * x) / (1 + x ^ 2) ^ 2| *
            ((1 + x ^ 2)⁻¹ * (1 - (1 + x ^ 2)⁻¹)) ^ (-(3 / 2 : ℝ))) *
          (Real.exp (-((a + b) ^ 2 / (4 * t))) *
            Real.exp (-((a * x - b / x) ^ 2 / (4 * t)))) := by ring
    _ = 2 * (1 + (x ^ 2)⁻¹) *
          (Real.exp (-((a + b) ^ 2 / (4 * t))) *
            Real.exp (-((a * x - b / x) ^ 2 / (4 * t)))) := by rw [hr]

/-- `∫₀¹ (v (1 - v))^{-3/2} exp(-(a²/(4 t v) + b²/(4 t (1 - v)))) dv`. Synopsis 5.15;
`GAPS.md` entry 5.13. -/
lemma integral_rpow_exp_heat_Ioo {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    ∫ v in Ioo (0 : ℝ) 1,
        (v * (1 - v)) ^ (-(3 / 2 : ℝ)) *
          Real.exp (-(a ^ 2 / (4 * t * v) + b ^ 2 / (4 * t * (1 - v)))) =
      2 * Real.sqrt (π * t) * (a + b) / (a * b) *
        Real.exp (-((a + b) ^ 2 / (4 * t))) := by
  set f : ℝ → ℝ := fun x ↦ (1 + x ^ 2)⁻¹
  set g : ℝ → ℝ := fun v ↦ (v * (1 - v)) ^ (-(3 / 2 : ℝ)) *
    Real.exp (-(a ^ 2 / (4 * t * v) + b ^ 2 / (4 * t * (1 - v))))
  have hf' : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt f
      (-(2 * x) / (1 + x ^ 2) ^ 2) (Ioi 0) x :=
    fun x hx ↦ hasDerivWithinAt_inv_one_add_sq hx
  have hinj : InjOn f (Ioi 0) := by
    intro x hx y hy hxy
    have hx0 : 0 < x := hx
    have hy0 : 0 < y := hy
    have hsum := inv_injective hxy
    have hsq : x ^ 2 = y ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact h
    · exfalso
      linarith [hx0, hy0, h]
  have hint := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf' hinj g
  rw [image_inv_one_add_sq] at hint
  refine hint.trans ?_
  set c : ℝ := 2 * Real.exp (-((a + b) ^ 2 / (4 * t)))
  have hpoint : ∀ x ∈ Ioi (0 : ℝ),
      |-(2 * x) / (1 + x ^ 2) ^ 2| • g (f x) =
        c * (Real.exp (-((a * x - b / x) ^ 2 / (4 * t))) * (1 + (x ^ 2)⁻¹)) := by
    intro x hx
    rw [smul_eq_mul, subst_heat_integrand ht hx]
    unfold c
    ring
  have hsplit : ∀ x ∈ Ioi (0 : ℝ),
      c * (Real.exp (-((a * x - b / x) ^ 2 / (4 * t))) * (1 + (x ^ 2)⁻¹)) =
        c * Real.exp (-((a * x - b / x) ^ 2 / (4 * t))) +
          c * (Real.exp (-((a * x - b / x) ^ 2 / (4 * t))) / x ^ 2) := by
    intro _ _
    rw [mul_add, mul_one, mul_add, inv_eq_one_div, mul_one_div]
  have hI1 := (integrableOn_exp_linear_phase ha hb ht).const_mul c
  have hI2 := (integrableOn_exp_linear_phase_div ha hb ht).const_mul c
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint,
    setIntegral_congr_fun measurableSet_Ioi hsplit, integral_add hI1 hI2,
    integral_const_mul, integral_const_mul, integral_exp_linear_phase ha hb ht,
    integral_exp_linear_phase_div ha hb ht]
  unfold c
  field_simp [ha.ne', hb.ne']
  ring

/-- Scaled product of two heat kernels on `(0, 1)`. Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma heatKernel_mul_scaled {a b t v : ℝ} (ht : 0 < t) (hv : 0 < v) (hv1 : v < 1) :
    t * ((a / (2 * Real.sqrt π) * (t * v) ^ (-(3 / 2 : ℝ)) *
          Real.exp (-(a ^ 2 / (4 * (t * v))))) *
        (b / (2 * Real.sqrt π) * (t * (1 - v)) ^ (-(3 / 2 : ℝ)) *
          Real.exp (-(b ^ 2 / (4 * (t * (1 - v))))))) =
      a * b / (4 * π) * t ^ (-(2 : ℝ)) *
        ((v * (1 - v)) ^ (-(3 / 2 : ℝ)) *
          Real.exp (-(a ^ 2 / (4 * t * v) + b ^ 2 / (4 * t * (1 - v))))) := by
  have hv1' : 0 < 1 - v := sub_pos.2 hv1
  have hpowv : (t * v) ^ (-(3 / 2 : ℝ)) =
      t ^ (-(3 / 2 : ℝ)) * v ^ (-(3 / 2 : ℝ)) := Real.mul_rpow ht.le hv.le
  have hpow1 : (t * (1 - v)) ^ (-(3 / 2 : ℝ)) =
      t ^ (-(3 / 2 : ℝ)) * (1 - v) ^ (-(3 / 2 : ℝ)) := Real.mul_rpow ht.le hv1'.le
  have htpow : t ^ (-(3 / 2 : ℝ)) * t ^ (-(3 / 2 : ℝ)) = t ^ (-(3 : ℝ)) := by
    rw [← Real.rpow_add ht]
    norm_num
  have hvpow : v ^ (-(3 / 2 : ℝ)) * (1 - v) ^ (-(3 / 2 : ℝ)) =
      (v * (1 - v)) ^ (-(3 / 2 : ℝ)) := (Real.mul_rpow hv.le hv1'.le).symm
  have ht2 : t * t ^ (-(3 : ℝ)) = t ^ (-(2 : ℝ)) := by
    have h := (Real.rpow_add ht (1 : ℝ) (-(3 : ℝ))).symm
    rw [Real.rpow_one] at h
    rw [h]
    norm_num
  have hexp : -(a ^ 2 / (4 * (t * v))) + -(b ^ 2 / (4 * (t * (1 - v)))) =
      -(a ^ 2 / (4 * t * v) + b ^ 2 / (4 * t * (1 - v))) := by ring
  have hπ : (2 * Real.sqrt π) * (2 * Real.sqrt π) = 4 * π := by
    calc
      (2 * Real.sqrt π) * (2 * Real.sqrt π) = (2 * 2) * (Real.sqrt π * Real.sqrt π) := by ring
      _ = 4 * π := by rw [Real.mul_self_sqrt Real.pi_nonneg]; norm_num
  calc
    t * ((a / (2 * Real.sqrt π) * (t * v) ^ (-(3 / 2 : ℝ)) *
            Real.exp (-(a ^ 2 / (4 * (t * v))))) *
          (b / (2 * Real.sqrt π) * (t * (1 - v)) ^ (-(3 / 2 : ℝ)) *
            Real.exp (-(b ^ 2 / (4 * (t * (1 - v)))))))
        = t * (a / (2 * Real.sqrt π)) * (b / (2 * Real.sqrt π)) *
            ((t * v) ^ (-(3 / 2 : ℝ)) * (t * (1 - v)) ^ (-(3 / 2 : ℝ))) *
            (Real.exp (-(a ^ 2 / (4 * (t * v)))) *
              Real.exp (-(b ^ 2 / (4 * (t * (1 - v)))))) := by ring
    _ = t * (a * b) / ((2 * Real.sqrt π) * (2 * Real.sqrt π)) *
          (t ^ (-(3 : ℝ)) * (v * (1 - v)) ^ (-(3 / 2 : ℝ))) *
          Real.exp (-(a ^ 2 / (4 * t * v) + b ^ 2 / (4 * t * (1 - v)))) := by
        rw [hpowv, hpow1]
        have hre : t ^ (-(3 / 2 : ℝ)) * v ^ (-(3 / 2 : ℝ)) *
              (t ^ (-(3 / 2 : ℝ)) * (1 - v) ^ (-(3 / 2 : ℝ))) =
            (t ^ (-(3 / 2 : ℝ)) * t ^ (-(3 / 2 : ℝ))) *
              (v ^ (-(3 / 2 : ℝ)) * (1 - v) ^ (-(3 / 2 : ℝ))) := by ring
        rw [hre, htpow, hvpow, ← Real.exp_add, hexp]
        ring
    _ = a * b / (4 * π) * (t * t ^ (-(3 : ℝ))) *
          ((v * (1 - v)) ^ (-(3 / 2 : ℝ)) *
            Real.exp (-(a ^ 2 / (4 * t * v) + b ^ 2 / (4 * t * (1 - v))))) := by
        rw [hπ]
        ring
    _ = a * b / (4 * π) * t ^ (-(2 : ℝ)) *
          ((v * (1 - v)) ^ (-(3 / 2 : ℝ)) *
            Real.exp (-(a ^ 2 / (4 * t * v) + b ^ 2 / (4 * t * (1 - v))))) := by
        rw [ht2]

/-- Prefactor of the scaled heat-kernel convolution. Synopsis 5.15; `GAPS.md` entry 5.13. -/
lemma heatKernel_pref_eq {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    a * b / (4 * π) * t ^ (-(2 : ℝ)) *
        (2 * Real.sqrt (π * t) * (a + b) / (a * b) *
          Real.exp (-((a + b) ^ 2 / (4 * t)))) =
      (a + b) / (2 * Real.sqrt π) * t ^ (-(3 / 2 : ℝ)) *
        Real.exp (-((a + b) ^ 2 / (4 * t))) := by
  have hsqrt : Real.sqrt (π * t) = Real.sqrt π * Real.sqrt t :=
    Real.sqrt_mul Real.pi_nonneg t
  have hpow : Real.sqrt t * t ^ (-(2 : ℝ)) = t ^ (-(3 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht]
    norm_num
  have hπ : Real.sqrt π * Real.sqrt π = π := Real.mul_self_sqrt Real.pi_nonneg
  have hπ0 : Real.sqrt π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hdiv : Real.sqrt π * Real.sqrt t / (2 * π) = Real.sqrt t / (2 * Real.sqrt π) := by
    have hden : 2 * (Real.sqrt π * Real.sqrt π) = Real.sqrt π * (2 * Real.sqrt π) := by ring
    nth_rw 2 [← hπ]
    rw [hden]
    exact mul_div_mul_left (Real.sqrt t) (2 * Real.sqrt π) hπ0
  calc
    a * b / (4 * π) * t ^ (-(2 : ℝ)) *
          (2 * Real.sqrt (π * t) * (a + b) / (a * b) *
            Real.exp (-((a + b) ^ 2 / (4 * t))))
        = (a + b) * Real.exp (-((a + b) ^ 2 / (4 * t))) *
            (Real.sqrt (π * t) / (2 * π) * t ^ (-(2 : ℝ))) := by
          field_simp [ha.ne', hb.ne']
          ring
    _ = (a + b) * Real.exp (-((a + b) ^ 2 / (4 * t))) *
          (Real.sqrt t / (2 * Real.sqrt π) * t ^ (-(2 : ℝ))) := by
        rw [hsqrt, hdiv]
    _ = (a + b) / (2 * Real.sqrt π) * (Real.sqrt t * t ^ (-(2 : ℝ))) *
          Real.exp (-((a + b) ^ 2 / (4 * t))) := by ring
    _ = (a + b) / (2 * Real.sqrt π) * t ^ (-(3 / 2 : ℝ)) *
          Real.exp (-((a + b) ^ 2 / (4 * t))) := by rw [hpow]

/-- **Convolution of heat kernels** (Doetsch, pp. 56–57): `ψ_a * ψ_b = ψ_{a+b}` on `(0, ∞)` for
`a, b > 0`, with `ψ_a(t) = a/(2√π) t^{-3/2} e^{-a²/(4t)}`. Synopsis 5.15. -/
theorem posConvolution_heatKernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {t : ℝ} (ht : 0 < t) :
    posConvolution
      (fun t : ℝ ↦
        ((a / (2 * Real.sqrt π) * t ^ (-(3 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t))) : ℝ) : ℂ))
      (fun t : ℝ ↦
        ((b / (2 * Real.sqrt π) * t ^ (-(3 / 2 : ℝ)) * Real.exp (-(b ^ 2 / (4 * t))) : ℝ) : ℂ))
      (ContinuousLinearMap.mul ℝ ℂ) volume t =
      (((a + b) / (2 * Real.sqrt π) * t ^ (-(3 / 2 : ℝ)) *
        Real.exp (-((a + b) ^ 2 / (4 * t))) : ℝ) : ℂ) := by
  have htI : t ∈ Ioi (0 : ℝ) := mem_Ioi.2 ht
  simp only [posConvolution, indicator_of_mem htI]
  simp_rw [ContinuousLinearMap.mul_apply', ← Complex.ofReal_mul]
  rw [intervalIntegral.integral_ofReal]
  refine congrArg Complex.ofReal ?_
  have hscale := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun u ↦
      (a / (2 * Real.sqrt π) * u ^ (-(3 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * u)))) *
        (b / (2 * Real.sqrt π) * (t - u) ^ (-(3 / 2 : ℝ)) *
          Real.exp (-(b ^ 2 / (4 * (t - u))))))
    t
  simp only [mul_zero, mul_one] at hscale
  rw [← hscale, smul_eq_mul]
  have hsub : ∀ v : ℝ, t - t * v = t * (1 - v) := fun v ↦ by ring
  simp_rw [hsub]
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  have hpoint : ∀ v ∈ Ioo (0 : ℝ) 1, t *
      ((a / (2 * Real.sqrt π) * (t * v) ^ (-(3 / 2 : ℝ)) *
          Real.exp (-(a ^ 2 / (4 * (t * v))))) *
        (b / (2 * Real.sqrt π) * (t * (1 - v)) ^ (-(3 / 2 : ℝ)) *
          Real.exp (-(b ^ 2 / (4 * (t * (1 - v))))))) =
      a * b / (4 * π) * t ^ (-(2 : ℝ)) *
        ((v * (1 - v)) ^ (-(3 / 2 : ℝ)) *
          Real.exp (-(a ^ 2 / (4 * t * v) + b ^ 2 / (4 * t * (1 - v))))) :=
    fun v hv ↦ heatKernel_mul_scaled ht hv.1 hv.2
  rw [setIntegral_congr_fun measurableSet_Ioo hpoint, integral_const_mul,
    integral_rpow_exp_heat_Ioo ha hb ht]
  exact heatKernel_pref_eq ha hb ht

end HeatKernel

end SFIT.Laplace
