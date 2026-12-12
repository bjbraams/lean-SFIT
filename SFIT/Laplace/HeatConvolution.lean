/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import SFIT.Laplace.HeatKernel
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Convolution of two heat kernels

For positive parameters and positive time, `posConvolution_heatKernel` gives
`ψ_a * ψ_b = ψ_{a+b}` with `ψ_a(t) = a/(2√π) t^{-3/2} exp(-a²/(4t))`.
The substitution `v = 1/(1+x²)` reduces the integral to completed Gaussians.

Synopsis 5.15, GAPS entry 5.13. Doetsch, pp. 56–57.
-/

public noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real

namespace SFIT.Laplace

section HeatKernel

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
lemma integrableOn_exp_linear_phase {a b t : ℝ} (ha : 0 < a) (ht : 0 < t) :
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

/-- The derivative of `x ↦ (1 + x²)⁻¹` on all of ℝ. Synopsis 5.15, GAPS entry 5.13. -/
lemma hasDerivAt_inv_one_add_sq (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) (-(2 * x) / (1 + x ^ 2) ^ 2) x := by
  have hadd : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * x) x := by
    simpa [pow_one, Pi.add_def, zero_add] using
      (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x)
  exact hadd.inv (by positivity : 1 + x ^ 2 ≠ 0)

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
    fun x _ ↦ (hasDerivAt_inv_one_add_sq x).hasDerivWithinAt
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
  have hI1 := (integrableOn_exp_linear_phase (b := b) ha ht).const_mul c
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
`a, b > 0`, with `ψ_a(t) = a/(2√π) t^{-3/2} e^{-a²/(4t)}`. Synopsis 5.15. GAPS 5.13. -/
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
