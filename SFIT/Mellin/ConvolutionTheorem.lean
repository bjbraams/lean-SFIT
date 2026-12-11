/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Mellin.Basic.Convolution
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# The Mellin convolution theorem and Parseval formulas

The convolution theorem `𝓜[f ⋆ g] = 𝓜f 𝓜g` is `SFIT.Mellin.hasMellin_mellinConvolution`
(foundational layer, from TauCeti). This file adds the pointwise inversion of a convolution,
the Gamma example, the Mellin transform of a product as a convolution of transforms along a
line, and the scaled Parseval formula.

The Parseval formula GAPS 6.8 (iii),
`∫₀^∞ f g dx = (2π)⁻¹ ∫ 𝓜f(1 - c - iτ) 𝓜g(c + iτ) dτ` for `g ∈ X_c`, `f ∈ X_{1-c}` and either
transform integrable on its line, is lean-DLMF's proved `integral_mul_eq_mellin_parseval`
(DLMFMathlib) and is not restated; its product-kernel form is
`DLMF.AlgebraicAnalytic.integral_mul_comp_mul_eq_mellin`.

GAPS.md, entry 6.8 (synopsis 6.8, 6.9): BBMS, Theorem 6.12, p. 131, Theorem 6.81 and
Example 6.82, pp. 177–178; PK, (3.1.11)–(3.1.14), p. 83; BMS, Appendix I, pp. 559–561.

## Main results

* `SFIT.Mellin.mellinConvolution_eq_mellinInv`: `(f ⋆ g)(x) = mellinInv c (𝓜f 𝓜g) x` (admitted).
* `SFIT.Mellin.integral_cpow_mul_exp_neg_add_div`: the Gamma example (proved).
* `SFIT.Mellin.hasMellin_mul_eq_integral`: the transform of a product (admitted).
* `SFIT.Mellin.integral_comp_mul_mul_comp_mul_eq`: the scaled Parseval formula (admitted).
-/

public section

open Set MeasureTheory Complex

namespace SFIT.Mellin

/-- Pointwise inversion of a Mellin convolution (GAPS entry 6.8 (i), second claim; synopsis 6.8):
if `f, g ∈ X_c` and `τ ↦ 𝓜f(c + iτ)` is integrable, then for every `x > 0`,
`(f ⋆ g)(x) = (2π)⁻¹ ∫ 𝓜f(c + iτ) 𝓜g(c + iτ) x^{-c-iτ} dτ`. BBMS, Theorem 6.81, p. 177. -/
theorem mellinConvolution_eq_mellinInv {f g : ℝ → ℂ} {c x : ℝ} (hx : 0 < x)
    (hf : MellinConvergent f c) (hg : MellinConvergent g c)
    (hF : VerticalIntegrable (mellin f) c) :
    mellinConvolution f g x = mellinInv c (fun s => mellin f s * mellin g s) x := by
  sorry

/-- The Gamma example (GAPS entry 6.8 (ii); synopsis 6.8): for `Re α > 0` and `x > 0`,
`∫₀^∞ t^{α-1} e^{-t-t/x} dt = Γ(α) (1 + 1/x)^{-α}`. BBMS, Example 6.82, p. 178; BMS,
Appendix I, Example I.1, pp. 560–561. -/
theorem integral_cpow_mul_exp_neg_add_div {α : ℂ} (hα : 0 < α.re) {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) * cexp (-((t : ℂ) + t / x)) =
      Gamma α * (1 + 1 / (x : ℂ)) ^ (-α) := by
  have hr : 0 < 1 + 1 / x := by positivity
  have h := integral_cpow_mul_exp_neg_mul_Ioi hα hr
  have e : ∀ t : ℝ, (-(((1 + 1 / x : ℝ) : ℂ) * t)) = -((t : ℂ) + t / x) := fun t => by
    push_cast
    ring
  simp_rw [e] at h
  rw [h, mul_comm]
  congr 1
  have harg : ((1 + 1 / x : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg hr.le]
    exact Real.pi_pos.ne
  rw [one_div ((1 + 1 / x : ℝ) : ℂ), inv_cpow _ _ harg, ← cpow_neg]
  push_cast
  rfl

/-- The Mellin transform of a product (GAPS entry 6.8 (iv); synopsis 6.8): if `f ∈ X_c`,
`g ∈ X_{Re z - c}` and `τ ↦ 𝓜f(c + iτ)` is integrable, then `f g ∈ X_{Re z}` and
`𝓜[f g](z) = (2π)⁻¹ ∫ 𝓜f(c + iτ) 𝓜g(z - c - iτ) dτ`. PK, (3.1.13), p. 83. -/
theorem hasMellin_mul_eq_integral {f g : ℝ → ℂ} {c : ℝ} {z : ℂ}
    (hf : MellinConvergent f c) (hg : MellinConvergent g (z - c))
    (hF : VerticalIntegrable (mellin f) c) :
    HasMellin (fun x => f x * g x) z
      ((2 * Real.pi)⁻¹ * ∫ τ : ℝ, mellin f (c + τ * I) * mellin g (z - (c + τ * I))) := by
  sorry

/-- The scaled Parseval formula (GAPS entry 6.8 (v); synopsis 6.9): if `g ∈ X_c`, `f ∈ X_{1-c}`
and `τ ↦ 𝓜f(1 - c + iτ)` is integrable, then for `λ, μ > 0`
`∫₀^∞ f(λx) g(μx) dx = (2πi)⁻¹ ∫_{(1-c)} 𝓜f(s) 𝓜g(1-s) λ^{-s} μ^{s-1} ds`. PK, (3.1.14),
p. 83. -/
theorem integral_comp_mul_mul_comp_mul_eq {f g : ℝ → ℂ} {c l m : ℝ} (hl : 0 < l) (hm : 0 < m)
    (hf : MellinConvergent f (1 - c)) (hg : MellinConvergent g c)
    (hF : VerticalIntegrable (mellin f) (1 - c)) :
    ∫ x in Ioi (0 : ℝ), f (l * x) * g (m * x) =
      (2 * Real.pi)⁻¹ * ∫ τ : ℝ, mellin f ((1 - c : ℝ) + τ * I) *
        mellin g (1 - ((1 - c : ℝ) + τ * I)) * (l : ℂ) ^ (-((1 - c : ℝ) + τ * I)) *
          (m : ℂ) ^ (((1 - c : ℝ) + τ * I) - 1) := by
  sorry

end SFIT.Mellin
