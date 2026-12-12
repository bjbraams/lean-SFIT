/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.FractionalIntegral.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The Abel transform of a radial profile

`𝒜 f (x) = 2 ∫_x^∞ r (r² - x²)^{-1/2} f(r) dr` for `x > 0`.

* `ae_integrableOn_abelTransformIntegrand`: absolute convergence for almost every `x > 0` when
  `f` is integrable on each `(a, ∞)`, `a > 0` (GAPS entry 13.10(i)), admitted.
* `abelTransform_eq_weylIntegralSq`: `𝒜 f = √π I^{1/2}_{-,2} f` (13.10(i)).
* `ae_hasDerivAt_abelTransform_inversion`, `ae_eq_abelTransform_inversion_deriv`: the two
  inversion formulas (13.10(ii)–(iii)), admitted.
* `abelTransform_gaussian`, `abelTransform_indicator`, `abelTransform_inv_sq_add_sq`: the
  examples (13.10(iv)).

Synopsis 13.10; GAPS entry 13.10. Deans in Poularikas, §8.10.2, (8.118c), (8.119c), (8.120c),
pp. 8-23–8-24, §8.11.1, (8.126), (8.129)–(8.131) and (8.133), pp. 8-27–8-28, and Example 8.33,
p. 8-24; Rubin, Theorem 4.20, (4.3.14), p. 136.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped Real Topology

namespace SFIT.FractionalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Almost-everywhere convergence of the Abel transform: if `f` is integrable on `(a, ∞)` for
every `a > 0`, then `r ↦ r (r² - x²)^{-1/2} f(r)` is integrable on `(x, ∞)` for almost every
`x > 0`. Synopsis 13.10; GAPS entry 13.10(i); Deans in Poularikas, §8.10.2, p. 8-23. -/
theorem ae_integrableOn_abelTransformIntegrand {f : ℝ → E}
    (hf : ∀ a, 0 < a → IntegrableOn f (Ioi a)) :
    ∀ᵐ x ∂volume.restrict (Ioi 0),
      IntegrableOn (fun r ↦ (r * (r ^ 2 - x ^ 2) ^ (-(1 / 2 : ℝ))) • f r) (Ioi x) := by
  -- BLOCKED: local integrability on every (a, ∞) does not dominate the singular
  -- weight (r² - x²)^{-1/2} pointwise; the a.e. statement needs Tonelli in x.
  sorry

omit [CompleteSpace E] in
/-- The Abel transform is a quadratic Weyl integral of order `1/2`: for `x > 0`,
`𝒜 f (x) = √π I^{1/2}_{-,2} f (x)`, both sides as Bochner integrals. Synopsis 13.10; GAPS entry
13.10(i); Deans in Poularikas, (8.118c), p. 8-23. -/
theorem abelTransform_eq_weylIntegralSq (f : ℝ → E) {x : ℝ} (hx : 0 < x) :
    abelTransform f x = ((Real.sqrt π : ℝ) : ℂ) • weylIntegralSq (1 / 2) f x := by
  have hΓ : Complex.Gamma (1 / 2) = ((Real.sqrt π : ℝ) : ℂ) := by
    rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_nonneg]
    simp
  have hint :
      ∫ r in Ioi x, (r * (r ^ 2 - x ^ 2) ^ (-(1 / 2 : ℝ))) • f r =
        ∫ r in Ioi x,
          (((r ^ 2 - x ^ 2 : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - 1) * (r : ℂ)) • f r := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr' : x < r := mem_Ioi.mp hr
    have hpos : 0 < r ^ 2 - x ^ 2 :=
      sub_pos.mpr ((sq_lt_sq).mpr (by rw [abs_of_pos hx, abs_of_pos (hx.trans hr')]; exact hr'))
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    refine congrArg (fun z : ℂ ↦ z • f r) ?_
    calc
      ((r * (r ^ 2 - x ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
        = (r : ℂ) * (((r ^ 2 - x ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) :=
          Complex.ofReal_mul _ _
      _ = (r : ℂ) * ((r ^ 2 - x ^ 2 : ℝ) : ℂ) ^ ((-(1 / 2 : ℝ) : ℝ) : ℂ) :=
          congrArg ((r : ℂ) * ·) (Complex.ofReal_cpow hpos.le _)
      _ = ((r ^ 2 - x ^ 2 : ℝ) : ℂ) ^ ((1 / 2 : ℂ) - 1) * (r : ℂ) := by
          rw [show ((-(1 / 2 : ℝ) : ℝ) : ℂ) = (1 / 2 : ℂ) - 1 by norm_num, mul_comm]
  rw [abelTransform_def, weylIntegralSq_def, hint, RCLike.real_smul_eq_coe_smul (K := ℂ),
    smul_smul]
  congr 1
  rw [hΓ]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]
  norm_cast

/-- Inversion of the Abel transform: if `r ↦ r f(r)` is integrable on `(0, ∞)`, then for almost
every `r > 0` the function `r ↦ ∫_r^∞ x (x² - r²)^{-1/2} 𝒜 f (x) dx` has derivative
`-π r f(r)` at `r`, that is `f(r) = -(π r)⁻¹ d/dr ∫_r^∞ 𝒜 f (x) x (x² - r²)^{-1/2} dx`.
Synopsis 13.10; GAPS entry 13.10(ii); Rubin, Theorem 4.20, (4.3.14), p. 136. -/
theorem ae_hasDerivAt_abelTransform_inversion {f : ℝ → E}
    (hf : IntegrableOn (fun r ↦ r • f r) (Ioi 0)) :
    ∀ᵐ r ∂volume.restrict (Ioi 0),
      HasDerivAt (fun r ↦ ∫ x in Ioi r, (x / Real.sqrt (x ^ 2 - r ^ 2)) • abelTransform f x)
        ((-(π * r)) • f r) r := by
  -- BLOCKED: differentiating under the integral in the Abel inversion is a
  -- singular-integral argument, not a short consequence of the comparison above.
  sorry

/-- Inversion of the Abel transform through its derivative: let `f` be complex valued with
`r ↦ r f(r)` integrable on `(0, ∞)`, let `𝒜 f` be absolutely continuous on every compact
subinterval of `(0, ∞)` with `𝒜 f (x) → 0` as `x → ∞`, and let
`x ↦ (𝒜 f)'(x) (x² - r²)^{-1/2}` be integrable on `(r, ∞)` for every `r > 0`. Then
`f(r) = -π⁻¹ ∫_r^∞ (𝒜 f)'(x) (x² - r²)^{-1/2} dx` for almost every `r > 0`. Synopsis 13.10; GAPS
entry 13.10(iii); Deans in Poularikas, (8.119c), p. 8-23. -/
theorem ae_eq_abelTransform_inversion_deriv {f : ℝ → ℂ}
    (hf : IntegrableOn (fun r ↦ r • f r) (Ioi 0))
    (hac : ∀ c d, 0 < c → 0 < d → AbsolutelyContinuousOnInterval (abelTransform f) c d)
    (hlim : Tendsto (abelTransform f) atTop (𝓝 0))
    (hd : ∀ r, 0 < r →
      IntegrableOn (fun x ↦ deriv (abelTransform f) x / Real.sqrt (x ^ 2 - r ^ 2)) (Ioi r)) :
    ∀ᵐ r ∂volume.restrict (Ioi 0),
      f r = -(π⁻¹ : ℂ) * ∫ x in Ioi r, deriv (abelTransform f) x / Real.sqrt (x ^ 2 - r ^ 2) := by
  -- BLOCKED: needs the fundamental theorem for the absolutely continuous Abel
  -- transform and a singular integral in the upper limit.
  sorry

/-- The Abel weight is the derivative of `r ↦ √(r ^ 2 - x ^ 2)` for `r > x > 0`.
GAPS and Synopsis 13.10(iv). -/
private theorem hasDerivAt_sqrt_sub_sq {x r : ℝ} (hx : 0 < x) (hr : x < r) :
    HasDerivAt (fun t ↦ Real.sqrt (t ^ 2 - x ^ 2))
      (r * (r ^ 2 - x ^ 2) ^ (-(1 / 2 : ℝ))) r := by
  have hr0 : 0 < r := hx.trans hr
  have hpos : 0 < r ^ 2 - x ^ 2 := sub_pos.mpr ((sq_lt_sq₀ hx.le hr0.le).mpr hr)
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
    simpa [pow_one] using hasDerivAt_pow 2 r
  have hder := (hpow.sub_const (x ^ 2)).sqrt hpos.ne'
  have hker : (2 * r) / (2 * Real.sqrt (r ^ 2 - x ^ 2)) =
      r * (r ^ 2 - x ^ 2) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv, mul_inv,
      mul_comm (2 : ℝ) r, mul_assoc, ← mul_assoc (2 : ℝ), mul_inv_cancel₀ two_ne_zero,
      one_mul]
  rw [hker] at hder
  exact hder

/-- `r ↦ √(r ^ 2 - x ^ 2)` sends `(x, ∞)` onto `(0, ∞)`. GAPS and Synopsis 13.10(iv). -/
private theorem image_sqrt_sub_sq_Ioi {x : ℝ} (hx : 0 < x) :
    (fun r : ℝ ↦ Real.sqrt (r ^ 2 - x ^ 2)) '' Ioi x = Ioi 0 := by
  ext u
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact Real.sqrt_pos.mpr (sub_pos.mpr
      ((sq_lt_sq₀ hx.le (hx.trans (mem_Ioi.mp hr)).le).mpr (mem_Ioi.mp hr)))
  · intro hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    refine ⟨Real.sqrt (u ^ 2 + x ^ 2), ?_, ?_⟩
    · rw [mem_Ioi]
      exact (Real.sqrt_sq hx.le).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg x)
        (lt_add_of_pos_left (x ^ 2) (sq_pos_of_pos hu0)))
    · dsimp
      rw [Real.sq_sqrt (add_nonneg (sq_nonneg u) (sq_nonneg x)), add_sub_cancel_right,
        Real.sqrt_sq hu0.le]

/-- `r ↦ √(r ^ 2 - x ^ 2)` is injective on `(x, ∞)`. GAPS and Synopsis 13.10(iv). -/
private theorem injOn_sqrt_sub_sq_Ioi {x : ℝ} (hx : 0 < x) :
    InjOn (fun r : ℝ ↦ Real.sqrt (r ^ 2 - x ^ 2)) (Ioi x) := by
  intro r hr s hs hrs
  have hr0 : 0 ≤ r := (hx.trans (mem_Ioi.mp hr)).le
  have hs0 : 0 ≤ s := (hx.trans (mem_Ioi.mp hs)).le
  have hsub : r ^ 2 - x ^ 2 = s ^ 2 - x ^ 2 :=
    (Real.sqrt_inj (sub_nonneg.mpr ((sq_le_sq₀ hx.le hr0).mpr (mem_Ioi.mp hr).le))
      (sub_nonneg.mpr ((sq_le_sq₀ hx.le hs0).mpr (mem_Ioi.mp hs).le))).mp hrs
  exact (sq_eq_sq₀ hr0 hs0).mp (by linarith)

/-- Substitution `u = √(r ^ 2 - x ^ 2)` in the Abel kernel on `(x, ∞)`.
GAPS and Synopsis 13.10(iv). -/
private theorem integral_abelKernel_Ioi {x : ℝ} (hx : 0 < x) (f : ℝ → ℝ) :
    ∫ r in Ioi x, (r * (r ^ 2 - x ^ 2) ^ (-(1 / 2 : ℝ))) * f r =
      ∫ u in Ioi 0, f (Real.sqrt (u ^ 2 + x ^ 2)) := by
  rw [← image_sqrt_sub_sq_Ioi hx,
    integral_image_eq_integral_abs_deriv_smul
      (f := fun r ↦ Real.sqrt (r ^ 2 - x ^ 2))
      (f' := fun r ↦ r * (r ^ 2 - x ^ 2) ^ (-(1 / 2 : ℝ)))
      measurableSet_Ioi
      (fun r hr ↦ (hasDerivAt_sqrt_sub_sq hx (mem_Ioi.mp hr)).hasDerivWithinAt)
      (injOn_sqrt_sub_sq_Ioi hx) (fun u ↦ f (Real.sqrt (u ^ 2 + x ^ 2)))]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr' : x < r := mem_Ioi.mp hr
  have hr0 : 0 < r := hx.trans hr'
  have hpos : 0 < r ^ 2 - x ^ 2 := sub_pos.mpr ((sq_lt_sq₀ hx.le hr0.le).mpr hr')
  have hker : 0 < r * (r ^ 2 - x ^ 2) ^ (-(1 / 2 : ℝ)) :=
    mul_pos hr0 (Real.rpow_pos_of_pos hpos _)
  rw [abs_of_pos hker, smul_eq_mul, Real.sq_sqrt hpos.le, sub_add_cancel, Real.sqrt_sq hr0.le]

/-- The indicator of `[0, a)`, pulled back along `u ↦ √(u ^ 2 + x ^ 2)`, is the indicator of
`(0, √(a ^ 2 - x ^ 2))`. GAPS and Synopsis 13.10(iv). -/
private theorem indicator_Ico_comp_sqrt {a x u : ℝ} (ha : 0 ≤ a) (hu : 0 < u) :
    (Ico 0 a).indicator (fun _ ↦ (1 : ℝ)) (Real.sqrt (u ^ 2 + x ^ 2)) =
      (Ioo 0 (Real.sqrt (a ^ 2 - x ^ 2))).indicator (fun _ ↦ (1 : ℝ)) u := by
  have hrad : 0 ≤ u ^ 2 + x ^ 2 := add_nonneg (sq_nonneg u) (sq_nonneg x)
  have hIff : Real.sqrt (u ^ 2 + x ^ 2) < a ↔ u < Real.sqrt (a ^ 2 - x ^ 2) := by
    rw [Real.sqrt_lt hrad ha, ← lt_sub_iff_add_lt]
    by_cases hc : 0 ≤ a ^ 2 - x ^ 2
    · have hsq : u ^ 2 < a ^ 2 - x ^ 2 ↔
          u ^ 2 < (Real.sqrt (a ^ 2 - x ^ 2)) ^ 2 := by rw [Real.sq_sqrt hc]
      rw [hsq, sq_lt_sq₀ hu.le (Real.sqrt_nonneg _)]
    · have hc' : a ^ 2 - x ^ 2 < 0 := lt_of_not_ge hc
      rw [Real.sqrt_eq_zero'.mpr hc'.le]
      constructor
      · intro h
        exact absurd (h.trans hc') (not_lt.mpr (sq_nonneg u))
      · intro h
        exact absurd h (not_lt.mpr hu.le)
  by_cases hlt : Real.sqrt (u ^ 2 + x ^ 2) < a
  · rw [indicator_of_mem (mem_Ico.mpr ⟨Real.sqrt_nonneg _, hlt⟩),
      indicator_of_mem (mem_Ioo.mpr ⟨hu, hIff.mp hlt⟩)]
  · rw [indicator_of_notMem (fun hmem ↦ hlt (mem_Ico.mp hmem).2),
      indicator_of_notMem (fun hmem ↦ hlt (hIff.mpr (mem_Ioo.mp hmem).2))]

/-- `exp(-π r ^ 2)` at `r = √(u ^ 2 + x ^ 2)` is a product of Gaussians.
GAPS and Synopsis 13.10(iv). -/
private theorem exp_neg_pi_sq_sqrt (x u : ℝ) :
    Real.exp (-(π * Real.sqrt (u ^ 2 + x ^ 2) ^ 2)) =
      Real.exp (-(π * x ^ 2)) * Real.exp (-(π * u ^ 2)) := by
  rw [Real.sq_sqrt (add_nonneg (sq_nonneg u) (sq_nonneg x)), mul_add, neg_add, Real.exp_add,
    mul_comm]

/-- `∫_0^∞ (b ^ 2 + u ^ 2)⁻¹ du = π / (2 b)` for `b > 0`. GAPS and Synopsis 13.10(iv). -/
private theorem integral_Ioi_inv_sq_add_sq {b : ℝ} (hb : 0 < b) :
    ∫ u in Ioi (0 : ℝ), (b ^ 2 + u ^ 2)⁻¹ = π / (2 * b) := by
  have hscale := integral_comp_mul_left_Ioi' (fun u ↦ (b ^ 2 + u ^ 2)⁻¹) 0 hb
  rw [mul_zero] at hscale
  rw [← hscale]
  have hpt : ∀ t : ℝ, (b ^ 2 + (b * t) ^ 2)⁻¹ = (b ^ 2)⁻¹ * (1 + t ^ 2)⁻¹ := by
    intro t
    have hlin : b ^ 2 + (b * t) ^ 2 = b ^ 2 * (1 + t ^ 2) := by ring
    rw [hlin, mul_inv_rev, mul_comm]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ hpt t), integral_const_mul,
    integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero, smul_eq_mul]
  have hb0 : b ≠ 0 := hb.ne'
  calc
    b * ((b ^ 2)⁻¹ * (π / 2)) = b⁻¹ * (π / 2) := by
      rw [pow_two, mul_inv_rev, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hb0, one_mul]
    _ = π / (2 * b) := by
      rw [inv_mul_eq_div, div_div]

/-- `(a ^ 2 + r ^ 2)⁻¹` at `r = √(u ^ 2 + x ^ 2)` is `(√(a ^ 2 + x ^ 2) ^ 2 + u ^ 2)⁻¹`.
GAPS and Synopsis 13.10(iv). -/
private theorem inv_sq_add_sq_sqrt (a x u : ℝ) :
    (a ^ 2 + Real.sqrt (u ^ 2 + x ^ 2) ^ 2)⁻¹ =
      (Real.sqrt (a ^ 2 + x ^ 2) ^ 2 + u ^ 2)⁻¹ := by
  rw [Real.sq_sqrt (add_nonneg (sq_nonneg u) (sq_nonneg x)),
    Real.sq_sqrt (add_nonneg (sq_nonneg a) (sq_nonneg x))]
  ring

/-- The Gaussian is a fixed point of the Abel transform: `𝒜 [e^{-π r²}] (x) = e^{-π x²}` for
`x > 0`. Synopsis 13.10; GAPS entry 13.10(iv); Deans in Poularikas, (8.130), p. 8-27 (rescaled). -/
theorem abelTransform_gaussian {x : ℝ} (hx : 0 < x) :
    abelTransform (fun r ↦ Real.exp (-(π * r ^ 2))) x = Real.exp (-(π * x ^ 2)) := by
  rw [abelTransform_def]
  simp only [smul_eq_mul]
  have hg : ∀ u : ℝ, Real.exp (-(π * u ^ 2)) = Real.exp (-π * u ^ 2) :=
    fun u ↦ by rw [neg_mul]
  rw [integral_abelKernel_Ioi hx,
    setIntegral_congr_fun measurableSet_Ioi (fun u _ ↦ exp_neg_pi_sq_sqrt x u),
    setIntegral_congr_fun measurableSet_Ioi (fun u _ ↦ congrArg (Real.exp (-(π * x ^ 2)) * ·)
      (hg u)),
    integral_const_mul, integral_gaussian_Ioi, div_self Real.pi_ne_zero, Real.sqrt_one,
    ← mul_assoc, mul_comm (2 : ℝ), mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, mul_one]

/-- The Abel transform of the indicator of `[0, a)`: for `0 ≤ a` and `x > 0` it is
`2 √(a² - x²)`. For `x ≥ a` the radicand is negative and `Real.sqrt` is `0`, which is the value
of the integral. Synopsis 13.10; GAPS entry 13.10(iv); Deans in Poularikas, Example 8.33,
p. 8-24. -/
theorem abelTransform_indicator {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x) :
    abelTransform ((Ico 0 a).indicator (fun _ ↦ (1 : ℝ))) x =
      2 * Real.sqrt (a ^ 2 - x ^ 2) := by
  rw [abelTransform_def]
  simp only [smul_eq_mul]
  rw [integral_abelKernel_Ioi hx,
    setIntegral_congr_fun measurableSet_Ioi
      (fun u hu ↦ indicator_Ico_comp_sqrt ha (mem_Ioi.mp hu)),
    setIntegral_indicator measurableSet_Ioo]
  have hinter : Ioi (0 : ℝ) ∩ Ioo 0 (Real.sqrt (a ^ 2 - x ^ 2)) =
      Ioo 0 (Real.sqrt (a ^ 2 - x ^ 2)) :=
    inter_eq_self_of_subset_right Ioo_subset_Ioi_self
  rw [hinter, setIntegral_const, Real.volume_real_Ioo_of_le (Real.sqrt_nonneg _), sub_zero,
    smul_eq_mul, mul_one]

/-- The Abel transform of `(a² + r²)⁻¹`: for `a > 0` and `x > 0` it is `π (a² + x²)^{-1/2}`.
Synopsis 13.10; GAPS entry 13.10(iv); Deans in Poularikas, (8.131), p. 8-27. -/
theorem abelTransform_inv_sq_add_sq {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    abelTransform (fun r ↦ (a ^ 2 + r ^ 2)⁻¹) x = π / Real.sqrt (a ^ 2 + x ^ 2) := by
  rw [abelTransform_def]
  simp only [smul_eq_mul]
  rw [integral_abelKernel_Ioi hx,
    setIntegral_congr_fun measurableSet_Ioi (fun u _ ↦ inv_sq_add_sq_sqrt a x u),
    integral_Ioi_inv_sq_add_sq
      (Real.sqrt_pos.mpr (add_pos (sq_pos_of_pos ha) (sq_pos_of_pos hx))),
    mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]

end SFIT.FractionalIntegral
