/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Laplace.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Group.Integral

/-!
# The two-sided Laplace transform, the Fourier transform and Parseval's identity

The two-sided Laplace integral converges on vertical strips; on a vertical line of absolute
convergence it is the Fourier transform (Mathlib normalization `e^{-2πixξ}`) of `e^{-xt} f(t)`,
and Plancherel gives Parseval's identity. Doetsch, *Introduction to the Theory and Application of
the Laplace Transformation*, Chapter 24, pp. 155–156, formula (24.13), p. 156, Theorem 31.7,
pp. 210–211, and Theorem 31.8, p. 212, restated with `y = 2πξ`. Synopsis 4.11 and 4.16;
`GAPS.md` entry 4.11.

## Main results

* `SFIT.Laplace.TwoSidedLaplaceConvergent.of_re_mem_Ioo`: the strip of convergence.
* `SFIT.Laplace.twoSidedLaplace_eq_fourier`: the Fourier form.
* `SFIT.Laplace.integral_norm_sq_twoSidedLaplace` (admitted): the two-sided Parseval identity.
* `SFIT.Laplace.laplaceIntegrable_of_integrableOn_sq`,
  `SFIT.Laplace.integral_norm_sq_laplace` (admitted): the one-sided case.
-/

public noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped FourierTransform Real

namespace SFIT.Laplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Strip of convergence** (Doetsch, Chapter 24, p. 155): if the two-sided Laplace integral
converges at `s₁` and `s₂`, it converges at every `s` with `re s₁ < re s < re s₂`. Synopsis
4.11(i). -/
theorem TwoSidedLaplaceConvergent.of_re_mem_Ioo {f : ℝ → E} {s₁ s₂ s : ℂ}
    (h₁ : TwoSidedLaplaceConvergent f s₁) (h₂ : TwoSidedLaplaceConvergent f s₂)
    (hs : s.re ∈ Ioo s₁.re s₂.re) : TwoSidedLaplaceConvergent f s :=
  ⟨h₁.1.of_re_lt hs.1, h₂.2.of_re_lt (by simpa using hs.2)⟩

omit [CompleteSpace E] in
/-- **Fourier form of the two-sided transform** (Doetsch, formula (24.13), p. 156): if
`e^{-xt} f(t)` is integrable on `ℝ`, then `𝓛_II f (x + 2πiξ) = 𝓕 [e^{-xt} f(t)] (ξ)`, Mathlib's
Fourier transform. Synopsis 4.11(ii). -/
theorem twoSidedLaplace_eq_fourier {f : ℝ → E} {x : ℝ}
    (hf : Integrable (fun t ↦ Real.exp (-(x * t)) • f t)) (ξ : ℝ) :
    twoSidedLaplace f (x + 2 * π * ξ * I) = 𝓕 (fun t ↦ Real.exp (-(x * t)) • f t) ξ := by
  set g : ℝ → E := fun t ↦ cexp (↑(-2 * π * t * ξ) * I) • (Real.exp (-(x * t)) • f t)
  have hg : Integrable g := hf.bdd_smul 1 (by fun_prop)
    (ae_of_all _ fun t ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  have hk : ∀ t : ℝ, cexp (-((x + 2 * π * ξ * I) * t)) • f t = g t := by
    intro t
    simp only [g, ← Complex.coe_smul, smul_smul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have h₁ : LaplaceIntegrable f (x + 2 * π * ξ * I) :=
    hg.integrableOn.congr_fun (fun t _ ↦ (hk t).symm) measurableSet_Ioi
  have h₂ : LaplaceIntegrable (fun t ↦ f (-t)) (-(x + 2 * π * ξ * I)) := by
    refine hg.comp_neg.integrableOn.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [← hk (-t)]
    push_cast
    ring_nf
  rw [twoSidedLaplace, h₁.laplace_eq_integral, h₂.laplace_eq_integral,
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hk t]
  have h₃ : ∫ t : ℝ in Ioi 0, cexp (-(-(x + 2 * π * ξ * I) * t)) • f (-t) =
      ∫ t : ℝ in Ioi 0, g (-t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [← hk (-t)]
    push_cast
    ring_nf
  rw [h₃, integral_comp_neg_Ioi, neg_zero, add_comm,
    intervalIntegral.integral_Iic_add_Ioi hg.integrableOn hg.integrableOn,
    Real.fourier_real_eq_integral_exp_smul]

/-- **Parseval's identity for the two-sided transform** (Doetsch, Theorem 31.7, pp. 210–211): if
`e^{-xt} f(t)` is integrable and `e^{-2xt} |f(t)|²` is integrable on `ℝ`, then
`∫ e^{-2xt} |f(t)|² dt = ∫ |𝓛_II f (x + 2πiξ)|² dξ`. Synopsis 4.16. -/
theorem integral_norm_sq_twoSidedLaplace {f : ℝ → ℂ} {x : ℝ}
    (h₁ : Integrable (fun t ↦ Real.exp (-(x * t)) • f t))
    (h₂ : Integrable (fun t ↦ Real.exp (-(2 * x * t)) * ‖f t‖ ^ 2)) :
    ∫ t, Real.exp (-(2 * x * t)) * ‖f t‖ ^ 2 =
      ∫ ξ : ℝ, ‖twoSidedLaplace f (x + 2 * π * ξ * I)‖ ^ 2 := by
  sorry

/-- If `e^{-2x₂t} |f(t)|²` is integrable on `(0, ∞)`, the one-sided Laplace integral converges
absolutely for `re s > x₂` (Cauchy–Schwarz; Doetsch, Theorem 31.8, p. 212). Synopsis 4.16. -/
theorem laplaceIntegrable_of_integrableOn_sq {f : ℝ → ℂ} {x₂ : ℝ}
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (h : IntegrableOn (fun t ↦ Real.exp (-(2 * x₂ * t)) * ‖f t‖ ^ 2) (Ioi 0)) {s : ℂ}
    (hs : x₂ < s.re) : LaplaceIntegrable f s := by
  sorry

/-- **Parseval's identity for the one-sided transform** (Doetsch, Theorem 31.8, p. 212): if
`e^{-2x₂t} |f(t)|²` is integrable on `(0, ∞)` and `x > x₂`, then
`∫₀^∞ e^{-2xt} |f(t)|² dt = ∫ |𝓛 f (x + 2πiξ)|² dξ`. Synopsis 4.16. -/
theorem integral_norm_sq_laplace {f : ℝ → ℂ} {x₂ x : ℝ}
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (h : IntegrableOn (fun t ↦ Real.exp (-(2 * x₂ * t)) * ‖f t‖ ^ 2) (Ioi 0)) (hx : x₂ < x) :
    ∫ t in Ioi 0, Real.exp (-(2 * x * t)) * ‖f t‖ ^ 2 =
      ∫ ξ : ℝ, ‖laplace f (x + 2 * π * ξ * I)‖ ^ 2 := by
  sorry

end SFIT.Laplace
