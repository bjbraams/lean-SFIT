/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.IndexTransforms.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import DLMF.Bessel.KIntegralRep
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# The index kernel `K_{iτ}`: contour shift, decay and conditionally convergent forms

GAPS entry 11.1; synopsis 11.1. Sources: Yakubovich (1.98)–(1.100), pp. 14–15, and
(1.105)–(1.106), pp. 15–16; DLMF 10.32.6–7, 10.32.9.

The realness, evenness, cosine representation, modified Bessel equation and the bound
`|K_{iτ}(x)| ≤ K_0(x)` are proved in `SFIT.IndexTransforms.Basic.Kernel`
(`ofReal_besselKIndex`, `besselKIndex_neg`, `besselKIndex_eq_integral`, `besselKIndex_ode`,
`abs_besselKIndex_le`). The shifted-contour representation and the exponential decay in `τ`
are proved here. The two conditionally convergent Fourier forms stay admitted.

## Main results

* `SFIT.IndexTransforms.besselKIndex_eq_half_integral` (proved).
* `SFIT.IndexTransforms.besselKIndex_eq_integral_shift` (proved).
* `SFIT.IndexTransforms.abs_besselKIndex_le_exp` (proved).
* `SFIT.IndexTransforms.tendsto_integral_cos_sinh_mul_cos`,
  `tendsto_integral_sin_sinh_mul_sin` (admitted).
-/

public section

open Complex MeasureTheory Set Filter
open scoped Real Topology

namespace SFIT.IndexTransforms

/-- The majorant `u ↦ exp(-(x cosh u))` is integrable on `ℝ` for `x > 0`.
GAPS 11.1, Synopsis 11.1. -/
private theorem integrable_exp_neg_mul_cosh {x : ℝ} (hx : 0 < x) :
    Integrable fun u : ℝ => Real.exp (-(x * Real.cosh u)) := by
  simpa [Real.cosh_zero, zero_mul, mul_one] using integrable_exp_neg_mul_cosh_mul_cosh 0 hx

/-- Twice `K_{iτ}(x)` is the two-sided cosine integral. GAPS 11.1, Synopsis 11.1. -/
private theorem integral_exp_neg_mul_cosh_mul_cos_eq {x : ℝ} (hx : 0 < x) (τ : ℝ) :
    ∫ u, Real.exp (-(x * Real.cosh u)) * Real.cos (τ * u) = 2 * besselKIndex τ x := by
  set g : ℝ → ℝ := fun u => Real.exp (-(x * Real.cosh u)) * Real.cos (τ * u)
  have habs : ∀ u, g |u| = g u := by
    intro u
    rcases le_total (0 : ℝ) u with hu | hu
    · rw [abs_of_nonneg hu]
    · simp only [g, abs_of_nonpos hu, Real.cosh_neg, mul_neg, Real.cos_neg]
  rw [← integral_congr_ae (Eventually.of_forall habs), integral_comp_abs,
    besselKIndex_eq_integral τ hx]

/-- Twice `K_0(x)` is the two-sided integral of `exp(-(x cosh u))`. GAPS 11.1, Synopsis 11.1. -/
private theorem integral_exp_neg_mul_cosh_eq {x : ℝ} (hx : 0 < x) :
    ∫ u, Real.exp (-(x * Real.cosh u)) = 2 * besselKIndex 0 x := by
  simpa [zero_mul, Real.cos_zero, mul_one] using integral_exp_neg_mul_cosh_mul_cos_eq hx 0

/-- The unshifted two-sided representation `K_{iτ}(x) = ½ ∫_ℝ exp(-x cosh u + iτu) du`, from
lean-DLMF's `DLMF.Bessel.besselK_eq_half_integral`. GAPS 11.1, Synopsis 11.1. -/
theorem besselKIndex_eq_half_integral {x : ℝ} (hx : 0 < x) (τ : ℝ) :
    (besselKIndex τ x : ℂ) = 1 / 2 * ∫ u : ℝ, exp (-(x * cosh u) + τ * I * u) := by
  rw [ofReal_besselKIndex τ hx, DLMF.Bessel.besselK_eq_half_integral _ (by simpa using hx)]
  simp only [ofReal_cosh]

/-- GAPS 11.1. Modulus of `exp(-x cosh(s + it) + i τ (s + it))`. Synopsis 11.1. -/
private theorem norm_exp_neg_mul_cosh_add (x τ s t : ℝ) :
    ‖exp (-(x * cosh ((s : ℂ) + t * I)) + τ * I * ((s : ℂ) + t * I))‖ =
      Real.exp (-(x * Real.cosh s * Real.cos t) - τ * t) := by
  rw [norm_exp]
  refine congrArg Real.exp ?_
  have hcosh : cosh ((s : ℂ) + t * I) =
      ↑(Real.cosh s * Real.cos t) + ↑(Real.sinh s * Real.sin t) * I := by
    rw [cosh_add, ← ofReal_cosh s, ← ofReal_sinh s, cosh_mul_I, sinh_mul_I, ← ofReal_cos t,
      ← ofReal_sin t]
    push_cast
    ring
  have hlin_re : (τ * I * ((s : ℂ) + t * I)).re = -(τ * t) := by
    have h1 : (τ * I * (s : ℂ)).re = 0 := by
      rw [mul_assoc, mul_comm I (s : ℂ), ← mul_assoc, ← ofReal_mul, mul_I_re, ofReal_im, neg_zero]
    have h2 : τ * I * ((t : ℂ) * I) = ↑(-(τ * t)) := by
      rw [mul_assoc, ← mul_assoc I (t : ℂ) I, mul_comm I (t : ℂ), mul_assoc, I_mul_I, mul_neg_one,
        mul_neg, ← ofReal_mul, ← ofReal_neg]
    rw [mul_add, h2, add_re, h1, ofReal_re, zero_add]
  rw [add_re, neg_re]
  have hcosh_re : (x * cosh ((s : ℂ) + t * I)).re = x * Real.cosh s * Real.cos t := by
    rw [hcosh, re_ofReal_mul, add_re, mul_I_re, ofReal_im, neg_zero, add_zero, ofReal_re]
    ring
  rw [hcosh_re, hlin_re]
  ring

/-- GAPS 11.1. The shifted Macdonald integrand is integrable for `0 ≤ δ < π/2`. Synopsis 11.1. -/
private theorem integrable_besselKIndex_shift {x : ℝ} (hx : 0 < x) (τ : ℝ) {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : δ < π / 2) :
    Integrable fun u : ℝ => exp (-(x * cosh (u + δ * I)) + τ * I * (u + δ * I)) := by
  have hcos : 0 < x * Real.cos δ :=
    mul_pos hx (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hδ₀], hδ⟩)
  refine ((integrable_exp_neg_mul_cosh hcos).const_mul (Real.exp (-(τ * δ)))).mono' ?_
    (Eventually.of_forall fun u => ?_)
  · have hφ : Continuous (fun u : ℝ => (u : ℂ) + δ * I) := continuous_ofReal.add continuous_const
    exact (continuous_exp.comp ((((continuous_cosh.comp hφ).const_mul (x : ℂ)).neg).add
      (hφ.const_mul ((τ : ℂ) * I)))).aestronglyMeasurable
  · apply le_of_eq
    rw [norm_exp_neg_mul_cosh_add]
    have : -(x * Real.cosh u * Real.cos δ) - τ * δ =
        -(τ * δ) + -((x * Real.cos δ) * Real.cosh u) := by ring
    rw [this, Real.exp_add]

/-- GAPS 11.1. A vertical side of the Macdonald rectangle is `O(exp(-x cos δ cosh a))`.
Synopsis 11.1. -/
private theorem norm_integral_besselKIndex_vertical {x : ℝ} (hx : 0 < x) (a : ℝ) {δ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ : δ < π / 2) (τ : ℝ) :
    ‖∫ y in (0 : ℝ)..δ, exp (-(x * cosh ((a : ℂ) + y * I)) + τ * I * ((a : ℂ) + y * I))‖ ≤
      δ * Real.exp (|τ| * δ) * Real.exp (-(x * Real.cos δ * Real.cosh a)) := by
  have hδπ : δ ≤ π := by linarith [Real.pi_pos]
  have hC : ∀ y ∈ uIoc (0 : ℝ) δ, ‖exp (-(x * cosh ((a : ℂ) + y * I)) +
      τ * I * ((a : ℂ) + y * I))‖ ≤
      Real.exp (|τ| * δ) * Real.exp (-(x * Real.cos δ * Real.cosh a)) := by
    intro y hy
    rw [uIoc_of_le hδ₀] at hy
    have hy0 : 0 ≤ y := (mem_Ioc.mp hy).1.le
    have hyδ : y ≤ δ := (mem_Ioc.mp hy).2
    rw [norm_exp_neg_mul_cosh_add, ← Real.exp_add]
    have hcosy : Real.cos δ ≤ Real.cos y :=
      Real.cos_le_cos_of_nonneg_of_le_pi hy0 hδπ hyδ
    have hmul : x * Real.cosh a * Real.cos δ ≤ x * Real.cosh a * Real.cos y :=
      mul_le_mul_of_nonneg_left hcosy (mul_nonneg hx.le (Real.cosh_pos a).le)
    have him : -(τ * y) ≤ |τ| * δ := by
      calc
        -(τ * y) ≤ |τ * y| := neg_le_abs _
        _ = |τ| * |y| := abs_mul _ _
        _ = |τ| * y := by rw [abs_of_nonneg hy0]
        _ ≤ |τ| * δ := mul_le_mul_of_nonneg_left hyδ (abs_nonneg _)
    have hexp : -(x * Real.cosh a * Real.cos y) - τ * y ≤
        -(x * Real.cosh a * Real.cos δ) + |τ| * δ := by linarith
    have hcomm : -(x * Real.cosh a * Real.cos δ) + |τ| * δ =
        |τ| * δ + -(x * Real.cos δ * Real.cosh a) := by ring
    rw [← hcomm]
    exact Real.exp_le_exp.mpr hexp
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hC
  have hcommδ : (Real.exp (|τ| * δ) * Real.exp (-(x * Real.cos δ * Real.cosh a))) * δ =
      δ * Real.exp (|τ| * δ) * Real.exp (-(x * Real.cos δ * Real.cosh a)) := by ring
  rw [abs_of_nonneg (sub_nonneg.mpr hδ₀), sub_zero, hcommδ] at hle
  exact hle

/-- GAPS 11.1. `exp(-(c cosh R))` tends to `0` as `R → +∞` for `c > 0`. Synopsis 11.1. -/
private theorem tendsto_exp_neg_mul_cosh_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun R : ℝ => Real.exp (-(c * Real.cosh R))) atTop (𝓝 0) := by
  have hhalf : ∀ R : ℝ, (1 / 2 : ℝ) * Real.exp R ≤ Real.cosh R := by
    intro R
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-R)]
  have hcosh : Tendsto (fun R : ℝ => c * Real.cosh R) atTop atTop :=
    Tendsto.const_mul_atTop hc (tendsto_atTop_mono hhalf
      ((Real.tendsto_exp_atTop).const_mul_atTop (by positivity : (0 : ℝ) < 1 / 2)))
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hcosh)

/-- GAPS 11.1. Cauchy's theorem on the rectangle with corners `±R` and `±R + iδ`. Synopsis 11.1. -/
private theorem integral_besselKIndex_rectangle (x τ δ R : ℝ) :
    (∫ u in (-R)..R, exp (-(x * cosh (u + δ * I)) + τ * I * (u + δ * I))) =
      (∫ u in (-R)..R, exp (-(x * cosh u) + τ * I * u)) +
        I * (∫ y in (0 : ℝ)..δ, exp (-(x * cosh (R + y * I)) + τ * I * (R + y * I))) -
        I * (∫ y in (0 : ℝ)..δ,
          exp (-(x * cosh (-R + y * I)) + τ * I * (-R + y * I))) := by
  set f : ℂ → ℂ := fun z => exp (-((x : ℂ) * cosh z) + ((τ : ℂ) * I) * z)
  set top := ∫ u in (-R)..R, f (u + δ * I)
  set bot := ∫ u in (-R)..R, f u
  set right := ∫ y in (0 : ℝ)..δ, f (R + y * I)
  set left := ∫ y in (0 : ℝ)..δ, f (-R + y * I)
  have hdf : Differentiable ℂ f :=
    (((differentiable_cosh.const_mul (x : ℂ)).neg).add
      (differentiable_id.const_mul ((τ : ℂ) * I))).cexp
  have hrect := integral_boundary_rect_eq_zero_of_differentiableOn f (-R)
    ((R : ℂ) + (δ : ℂ) * I) hdf.differentiableOn
  have hzero : bot - top + I * right - I * left = 0 := by
    simpa [f, top, bot, right, left, neg_im, ofReal_im, neg_zero, ofReal_zero, zero_mul,
      add_zero, neg_re, ofReal_re, add_re, mul_re, I_re, mul_zero, I_im, sub_zero, add_im,
      mul_im, mul_one, zero_add, smul_eq_mul, ofReal_neg] using hrect
  have : top - (bot + I * right - I * left) = -(bot - top + I * right - I * left) := by ring
  rw [← sub_eq_zero, this, hzero, neg_zero]

/-- GAPS 11.1. The right vertical side tends to `0` as `R → +∞`. Synopsis 11.1. -/
private theorem tendsto_integral_besselKIndex_vertical_right {x : ℝ} (hx : 0 < x) (τ : ℝ) {δ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ : δ < π / 2) :
    Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..δ,
      exp (-(x * cosh (R + y * I)) + τ * I * (R + y * I))) atTop (𝓝 0) := by
  have hcos : 0 < Real.cos δ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hδ₀], hδ⟩
  refine squeeze_zero_norm (fun R => norm_integral_besselKIndex_vertical hx R hδ₀ hδ τ) ?_
  simpa [mul_zero] using Tendsto.const_mul (δ * Real.exp (|τ| * δ))
    (tendsto_exp_neg_mul_cosh_atTop (mul_pos hx hcos))

/-- GAPS 11.1. The left vertical side tends to `0` as `R → +∞`. Synopsis 11.1. -/
private theorem tendsto_integral_besselKIndex_vertical_left {x : ℝ} (hx : 0 < x) (τ : ℝ) {δ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ : δ < π / 2) :
    Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..δ,
      exp (-(x * cosh (-R + y * I)) + τ * I * (-R + y * I))) atTop (𝓝 0) := by
  have hcos : 0 < Real.cos δ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hδ₀], hδ⟩
  refine squeeze_zero_norm (a := fun R => δ * Real.exp (|τ| * δ) *
      Real.exp (-(x * Real.cos δ * Real.cosh R))) (fun R => ?_) ?_
  · have hbound := norm_integral_besselKIndex_vertical hx (-R) hδ₀ hδ τ
    rw [ofReal_neg, Real.cosh_neg] at hbound
    exact hbound
  · simpa [mul_zero] using Tendsto.const_mul (δ * Real.exp (|τ| * δ))
      (tendsto_exp_neg_mul_cosh_atTop (mul_pos hx hcos))

/-- GAPS 11.1. Shifting the Macdonald line by `iδ` does not change the integral. Synopsis 11.1. -/
private theorem integral_besselKIndex_shift_eq {x : ℝ} (hx : 0 < x) (τ : ℝ) {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : δ < π / 2) :
    ∫ u : ℝ, exp (-(x * cosh (u + δ * I)) + τ * I * (u + δ * I)) =
      ∫ u : ℝ, exp (-(x * cosh u) + τ * I * u) := by
  have hshift := integrable_besselKIndex_shift hx τ hδ₀ hδ
  have hline : Integrable fun u : ℝ => exp (-(x * cosh u) + τ * I * u) := by
    simpa using integrable_besselKIndex_shift hx τ le_rfl (by positivity)
  refine tendsto_nhds_unique
    (intervalIntegral_tendsto_integral hshift tendsto_neg_atTop_atBot tendsto_id) ?_
  refine Tendsto.congr (fun R => (integral_besselKIndex_rectangle x τ δ R).symm) ?_
  have hlineT := intervalIntegral_tendsto_integral hline tendsto_neg_atTop_atBot tendsto_id
  have hright := tendsto_integral_besselKIndex_vertical_right hx τ hδ₀ hδ
  have hleft := tendsto_integral_besselKIndex_vertical_left hx τ hδ₀ hδ
  simpa [mul_zero, add_zero, sub_zero] using
    (hlineT.add (Tendsto.const_mul I hright)).sub (Tendsto.const_mul I hleft)

/-- **Shifted contour representation**: for `x > 0`, real `τ` and `0 ≤ δ < π/2`,
`K_{iτ}(x) = ½ ∫_ℝ exp(-x cosh(u + iδ) + iτ(u + iδ)) du`, absolutely convergent. GAPS 11.1,
Synopsis 11.1; Yakubovich (1.99), p. 15. -/
theorem besselKIndex_eq_integral_shift {x : ℝ} (hx : 0 < x) (τ : ℝ) {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : δ < π / 2) :
    (besselKIndex τ x : ℂ) = 1 / 2 * ∫ u : ℝ,
      exp (-(x * cosh (u + δ * I)) + τ * I * (u + δ * I)) := by
  rw [besselKIndex_eq_half_integral hx τ, integral_besselKIndex_shift_eq hx τ hδ₀ hδ]

/-- The shifted integrand factorizes: `‖exp(-x cosh(u + iδ) + iτ(u + iδ))‖ =
e^{-δτ} e^{-x cos δ cosh u}`. GAPS 11.1, Synopsis 11.1. -/
private theorem norm_exp_neg_mul_cosh_add_eq (x τ δ : ℝ) (u : ℝ) :
    ‖exp (-(x * cosh ((u : ℂ) + δ * I)) + τ * I * ((u : ℂ) + δ * I))‖ =
      Real.exp (-(δ * τ)) * Real.exp (-((x * Real.cos δ) * Real.cosh u)) := by
  rw [norm_exp_neg_mul_cosh_add]
  have : -(x * Real.cosh u * Real.cos δ) - τ * δ =
      -(δ * τ) + -((x * Real.cos δ) * Real.cosh u) := by ring
  rw [this, Real.exp_add]

/-- **Exponential decay in the index**: for `x > 0`, real `τ` and `0 ≤ δ < π/2`,
`|K_{iτ}(x)| ≤ e^{-δ|τ|} K_0(x cos δ)`. The case `δ = 0` is
`SFIT.IndexTransforms.abs_besselKIndex_le`. GAPS 11.1, Synopsis 11.1; Yakubovich (1.100), p. 15. -/
theorem abs_besselKIndex_le_exp {x : ℝ} (hx : 0 < x) (τ : ℝ) {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : δ < π / 2) :
    |besselKIndex τ x| ≤ Real.exp (-(δ * |τ|)) * besselKIndex 0 (x * Real.cos δ) := by
  have hcos : 0 < x * Real.cos δ :=
    mul_pos hx (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hδ₀], hδ⟩)
  have habs : besselKIndex τ x = besselKIndex |τ| x := by
    rcases le_total (0 : ℝ) τ with hτ | hτ
    · rw [abs_of_nonneg hτ]
    · rw [abs_of_nonpos hτ, ← besselKIndex_neg]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    have hcast : (1 / 2 : ℂ) = (1 / 2 : ℝ) := by
      rw [← ofReal_one, ← ofReal_ofNat, ← ofReal_div]
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hfun := norm_exp_neg_mul_cosh_add_eq x |τ| δ
  rw [habs, ← Real.norm_eq_abs, ← Complex.norm_real]
  calc
    ‖(besselKIndex |τ| x : ℂ)‖
      = ‖(1 / 2 : ℂ) * ∫ u : ℝ, exp (-(x * cosh (u + δ * I)) + |τ| * I * (u + δ * I))‖ := by
        rw [besselKIndex_eq_integral_shift hx |τ| hδ₀ hδ]
    _ = (1 / 2) * ‖∫ u : ℝ, exp (-(x * cosh (u + δ * I)) + |τ| * I * (u + δ * I))‖ := by
        rw [norm_mul, hhalf]
    _ ≤ (1 / 2) * ∫ u : ℝ, ‖exp (-(x * cosh (u + δ * I)) + |τ| * I * (u + δ * I))‖ := by
        exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ = (1 / 2) * ∫ u : ℝ, Real.exp (-(δ * |τ|)) *
          Real.exp (-((x * Real.cos δ) * Real.cosh u)) := by
        rw [integral_congr_ae (Eventually.of_forall hfun)]
    _ = (1 / 2) * (Real.exp (-(δ * |τ|)) *
          ∫ u, Real.exp (-((x * Real.cos δ) * Real.cosh u))) := by rw [integral_const_mul]
    _ = (1 / 2) * (Real.exp (-(δ * |τ|)) * (2 * besselKIndex 0 (x * Real.cos δ))) := by
        rw [integral_exp_neg_mul_cosh_eq hcos]
    _ = Real.exp (-(δ * |τ|)) * besselKIndex 0 (x * Real.cos δ) := by ring

/-- **Conditionally convergent cosine form**: for `x > 0` and real `τ`,
`cosh(πτ/2) K_{iτ}(x) = lim_{U→∞} ∫₀^U cos(x sinh u) cos(τu) du`. GAPS 11.1, Synopsis 11.1; DLMF
10.32.6 at `ν = iτ`; Yakubovich (1.105), p. 15. -/
theorem tendsto_integral_cos_sinh_mul_cos {x : ℝ} (hx : 0 < x) (τ : ℝ) :
    Tendsto (fun U => ∫ u in (0 : ℝ)..U, Real.cos (x * Real.sinh u) * Real.cos (τ * u))
      atTop (𝓝 (Real.cosh (π * τ / 2) * besselKIndex τ x)) := by
  -- BLOCKED: conditional Fourier form of K_{iτ}
  sorry

/-- **Conditionally convergent sine form**: for `x > 0` and real `τ`,
`sinh(πτ/2) K_{iτ}(x) = lim_{U→∞} ∫₀^U sin(x sinh u) sin(τu) du`. GAPS 11.1, Synopsis 11.1; DLMF
10.32.7 at `ν = iτ`; Yakubovich (1.106), p. 16. -/
theorem tendsto_integral_sin_sinh_mul_sin {x : ℝ} (hx : 0 < x) (τ : ℝ) :
    Tendsto (fun U => ∫ u in (0 : ℝ)..U, Real.sin (x * Real.sinh u) * Real.sin (τ * u))
      atTop (𝓝 (Real.sinh (π * τ / 2) * besselKIndex τ x)) := by
  -- BLOCKED: conditional Fourier form of K_{iτ}
  sorry

end SFIT.IndexTransforms
