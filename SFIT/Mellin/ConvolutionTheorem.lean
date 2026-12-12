/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Mellin.Basic.Convolution
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import SFIT.Mellin.Inversion

/-!
# The Mellin convolution theorem and Parseval formulas

The convolution theorem `𝓜[f ⋆ g] = 𝓜f 𝓜g` is `SFIT.Mellin.hasMellin_mellinConvolution`
(foundational layer, from TauCeti). This file adds the pointwise inversion of a convolution,
the Gamma example, the Mellin transform of a product as a convolution of transforms along a
line, and the scaled Parseval formula.
The product formula follows by Fubini and almost-everywhere inversion of the first factor.
Taking the second factor to be `t ↦ g (x / t)` gives pointwise convolution inversion,
without any continuity assumption.

The Parseval formula GAPS 6.8 (iii),
`∫₀^∞ f g dx = (2π)⁻¹ ∫ 𝓜f(1 - c - iτ) 𝓜g(c + iτ) dτ` for `g ∈ X_c`, `f ∈ X_{1-c}` and either
transform integrable on its line, is lean-DLMF's proved `integral_mul_eq_mellin_parseval`
(DLMFMathlib) and is not restated; its product-kernel form is
`DLMF.AlgebraicAnalytic.integral_mul_comp_mul_eq_mellin`.

GAPS.md, entry 6.8 (synopsis 6.8, 6.9): BBMS, Theorem 6.12, p. 131, Theorem 6.81 and
Example 6.82, pp. 177–178; PK, (3.1.11)–(3.1.14), p. 83; BMS, Appendix I, pp. 559–561.

## Main results

* `SFIT.Mellin.mellinConvolution_eq_mellinInv`: `(f ⋆ g)(x) = mellinInv c (𝓜f 𝓜g) x`.
* `SFIT.Mellin.integral_cpow_mul_exp_neg_add_div`: the Gamma example.
* `SFIT.Mellin.hasMellin_mul_eq_integral`: the transform of a product.
* `SFIT.Mellin.integral_comp_mul_mul_comp_mul_eq`: the scaled Parseval formula.
-/

public section

open Set MeasureTheory Complex

namespace SFIT.Mellin

/-- The Mellin transform of a product (GAPS entry 6.8 (iv); synopsis 6.8): if `f ∈ X_c`,
`g ∈ X_{Re z - c}` and `τ ↦ 𝓜f(c + iτ)` is integrable, then `f g ∈ X_{Re z}` and
`𝓜[f g](z) = (2π)⁻¹ ∫ 𝓜f(c + iτ) 𝓜g(z - c - iτ) dτ`. PK, (3.1.13), p. 83. -/
theorem hasMellin_mul_eq_integral {f g : ℝ → ℂ} {c : ℝ} {z : ℂ}
    (hf : MellinConvergent f c) (hg : MellinConvergent g (z - c))
    (hF : VerticalIntegrable (mellin f) c) :
    HasMellin (fun x => f x * g x) z
      ((2 * Real.pi)⁻¹ * ∫ τ : ℝ, mellin f (c + τ * I) * mellin g (z - (c + τ * I))) := by
  let H (x τ : ℝ) := mellin f (c + τ * I) * ((x : ℂ) ^ (z - (c + τ * I) - 1) * g x)
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hH : Integrable (Function.uncurry H) (μ.prod volume) := by
    have hg' : Integrable (fun x : ℝ => (x : ℂ) ^ (z - c - 1) * g x) μ := hg
    have hF' : Integrable (fun τ : ℝ => mellin f (c + τ * I)) := hF
    have hae : ∀ᵐ p : ℝ × ℝ ∂μ.prod volume, 0 < p.1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    have hphase : Measurable (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (-(p.2 * I))) := by fun_prop
    refine ((hg'.mul_prod hF').mul_bdd (c := 1) hphase.aestronglyMeasurable ?_).congr ?_
    · filter_upwards [hae] with p hp
      simp [norm_cpow_eq_rpow_re_of_pos hp]
    · filter_upwards [hae] with p hp
      dsimp only [Function.uncurry, H]
      rw [show z - (c + p.2 * I) - 1 = z - c - 1 + -(p.2 * I) by ring,
        cpow_add _ _ (ofReal_ne_zero.mpr hp.ne')]
      ring
  have heq : (fun x => (2 * Real.pi : ℂ)⁻¹ * ∫ τ, H x τ) =ᵐ[μ]
      fun x : ℝ => (x : ℂ) ^ (z - 1) • (f x * g x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, mellinInv_mellin_ae_eq hf hF] with x hx ex
    rw [← ex, mellinInv, ← Complex.coe_smul, ofReal_div, ofReal_mul, ofReal_ofNat, ofReal_one,
      one_div, smul_eq_mul, smul_eq_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_mul_const, ← integral_const_mul]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun τ => ?_
    dsimp only [H]
    rw [smul_eq_mul, show z - (c + τ * I) - 1 = z - 1 + -(c + τ * I) by ring,
      cpow_add _ _ (ofReal_ne_zero.mpr (ne_of_gt hx))]
    ring
  refine ⟨(hH.integral_prod_left.const_mul _).congr heq, ?_⟩
  rw [mellin, ← integral_congr_ae heq, integral_const_mul, integral_integral_swap hH]
  simp only [H, μ, integral_const_mul, mellin, smul_eq_mul, ofReal_inv, ofReal_mul,
    ofReal_ofNat]

/-- Pointwise inversion of a Mellin convolution (GAPS entry 6.8 (i), second claim; synopsis 6.8):
if `f, g ∈ X_c` and `τ ↦ 𝓜f(c + iτ)` is integrable, then for every `x > 0`,
`(f ⋆ g)(x) = (2π)⁻¹ ∫ 𝓜f(c + iτ) 𝓜g(c + iτ) x^{-c-iτ} dτ`. BBMS, Theorem 6.81, p. 177. -/
theorem mellinConvolution_eq_mellinInv {f g : ℝ → ℂ} {c x : ℝ} (hx : 0 < x)
    (hf : MellinConvergent f c) (hg : MellinConvergent g c)
    (hF : VerticalIntegrable (mellin f) c) :
    mellinConvolution f g x = mellinInv c (fun s => mellin f s * mellin g s) x := by
  have hg' : MellinConvergent (fun t => g (x * t⁻¹)) (0 - (c : ℂ)) := by
    have h := MellinConvergent.comp_rpow (f := fun t => g (x * t)) (s := 0 - (c : ℂ))
      (neg_ne_zero.mpr (one_ne_zero : (1 : ℝ) ≠ 0))
    simp only [Real.rpow_neg_one, ofReal_neg, ofReal_one, zero_sub, div_neg, div_one, neg_neg] at h
    rw [zero_sub, h, MellinConvergent.comp_mul_left hx]
    exact hg
  have heq := (hasMellin_mul_eq_integral hf hg' hF).2
  simp only [mellin_comp_inv (fun t => g (x * t)), zero_sub, neg_neg,
    mellin_comp_mul_left g _ hx, smul_eq_mul] at heq
  rw [mellinConvolution_apply_eq, mellinInv, ← Complex.coe_smul, smul_eq_mul,
    ofReal_div, ofReal_one, one_div, ← ofReal_inv]
  refine Eq.trans ?_ (heq.trans ?_)
  · simp [mellin, smul_eq_mul, cpow_neg, div_eq_mul_inv, mul_comm, mul_left_comm]
  · congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun τ => mul_left_comm _ _ _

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
  have hF' : VerticalIntegrable (mellin (fun x => f (l * x))) (1 - c) := by
    simp only [VerticalIntegrable, mellin_comp_mul_left f _ hl, smul_eq_mul]
    refine Integrable.bdd_mul hF (c := l ^ (-(1 - c))) ?_ ?_
    · exact Measurable.aestronglyMeasurable (by fun_prop)
    · exact Filter.Eventually.of_forall fun τ => by simp [norm_cpow_eq_rpow_re_of_pos hl]
  have hf' : MellinConvergent (fun x => f (l * x)) ((1 - c : ℝ) : ℂ) := by
    simpa only [ofReal_sub, ofReal_one, MellinConvergent.comp_mul_left hl] using hf
  have hg' : MellinConvergent (fun x => g (m * x)) (1 - ((1 - c : ℝ) : ℂ)) := by
    simpa only [ofReal_sub, ofReal_one, sub_sub_cancel, MellinConvergent.comp_mul_left hm] using hg
  have heq := (hasMellin_mul_eq_integral hf' hg' hF').2
  simp only [mellin_comp_mul_left f _ hl, mellin_comp_mul_left g _ hm, smul_eq_mul,
    neg_sub] at heq
  conv_lhs at heq => simp only [mellin, sub_self, cpow_zero, one_smul]
  rw [heq]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun τ => by ring

end SFIT.Mellin
