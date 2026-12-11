/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Hilbert.Basic
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import DLMF.AlgebraicAnalytic.Transforms.Hilbert

/-!
# Poisson and conjugate Poisson integrals

For `y > 0` let `P_y = cauchyPDFReal 0 y` and `Q_y = conjugatePoissonKernel y`. For
`f ∈ Lᵖ(ℝ)`, `1 ≤ p < ∞`, the Cauchy integral `F(z) = (i/π) ∫ f(t)/(z - t) dt` is holomorphic
in the upper half-plane and equals `P_y * f + i Q_y * f` at `z = x + iy`; the conjugate Poisson
integrals `Q_y * f` converge to `Hf` almost everywhere as `y → 0+` (synopsis 8.7).

The almost-everywhere convergence is imported from lean-DLMF
(`DLMF.AlgebraicAnalytic.ae_tendsto_conjugatePoisson_hilbertTransform`, whose kernel
`(t - x)/((t - x)² + y²)` is `-π Q_y(x - t)`).

## Main results

* `ae_tendsto_conjugatePoisson_hilbertTransform` (proved; GAPS entry 8.7).
* Admitted: `differentiableOn_cauchyIntegral`, `cauchyIntegral_eq`,
  `tendsto_eLpNorm_conjugatePoisson_sub_hilbertTruncated`, `hasHilbertTransformAt_cauchyPDFReal`,
  `fourier_conjugatePoissonKernel`, `integral_conjugatePoissonKernel_mul_eq` (8.7).

Sources: Grafakos, *Classical Fourier Analysis*, (5.1.16)–(5.1.19) and Theorem 5.1.5,
pp. 317–318, (5.1.31) and (5.1.36), pp. 323–324, and Exercise 5.1.8, p. 331.
-/

public section

open MeasureTheory Filter Set Complex
open scoped Real Topology ENNReal NNReal FourierTransform

namespace SFIT.Hilbert

/-- Synopsis 8.7: for complex-valued `f ∈ Lᵖ`, `1 ≤ p < ∞`, the conjugate Poisson integrals
`(Q_y * f)(x) = ∫ Q_y(x - t) f(t) dt` converge to `Hf(x)` as `y → 0+`, for almost every `x`.
GAPS entry 8.7; Grafakos, Theorem 5.1.12, p. 323, and (5.1.36), p. 324. -/
theorem ae_tendsto_conjugatePoisson_hilbertTransform {f : ℝ → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (hf : MemLp f p) :
    ∀ᵐ x, Tendsto (fun y => ∫ t, (conjugatePoissonKernel y (x - t) : ℂ) * f t) (𝓝[>] 0)
      (𝓝 (hilbertTransform f x)) := by
  filter_upwards [DLMF.AlgebraicAnalytic.ae_tendsto_conjugatePoisson_hilbertTransform hp hp' hf,
    DLMF.AlgebraicAnalytic.ae_tendsto_hilbertTruncated hp hp' hf] with x hx hx'
  rw [hilbertTransform_eq_neg_dlmf ⟨_, hasHilbertTransformAt_neg_dlmf hx'⟩]
  refine (Tendsto.neg hx).congr fun y => ?_
  rw [← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [conjugatePoissonKernel_def]
  push_cast
  ring

/-- Synopsis 8.7: for real `f ∈ Lᵖ`, `1 ≤ p < ∞`, the Cauchy integral
`F(z) = (i/π) ∫ f(t)/(z - t) dt` is holomorphic in the upper half-plane. GAPS entry 8.7;
Grafakos, (5.1.16), p. 317. -/
theorem differentiableOn_cauchyIntegral {f : ℝ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hf : MemLp f p) :
    DifferentiableOn ℂ (fun z : ℂ => (I / π) * ∫ t : ℝ, (f t : ℂ) / (z - t)) {z | 0 < z.im} := by
  sorry

/-- Synopsis 8.7: for real `f ∈ Lᵖ`, `1 ≤ p < ∞`, and `y > 0`, the Cauchy integral at
`z = x + iy` is `(P_y * f)(x) + i (Q_y * f)(x)`. GAPS entry 8.7; Grafakos, (5.1.16)–(5.1.19),
p. 317. -/
theorem cauchyIntegral_eq {f : ℝ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) (hf : MemLp f p)
    {y : ℝ≥0} (hy : 0 < y) (x : ℝ) :
    (I / π) * ∫ t : ℝ, (f t : ℂ) / ((x + y * I) - t) =
      ((∫ t, ProbabilityTheory.cauchyPDFReal 0 y (x - t) * f t : ℝ) : ℂ) +
        I * ((∫ t, conjugatePoissonKernel y (x - t) * f t : ℝ) : ℂ) := by
  sorry

/-- Synopsis 8.7: for real `f ∈ Lᵖ`, `1 ≤ p < ∞`, the difference between the conjugate Poisson
integral `Q_y * f` and the truncation `H^{(y)} f` tends to `0` in `Lᵖ` as `y → 0+`. GAPS entry
8.7; Grafakos, (5.1.31), p. 323. -/
theorem tendsto_eLpNorm_conjugatePoisson_sub_hilbertTruncated {f : ℝ → ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≠ ∞) (hf : MemLp f p) :
    Tendsto (fun y => eLpNorm (fun x => (∫ t, conjugatePoissonKernel y (x - t) * f t) -
      hilbertTruncated f y x) p) (𝓝[>] 0) (𝓝 0) := by
  sorry

/-- Synopsis 8.7: the conjugate Poisson kernel is the Hilbert transform of the Poisson kernel:
for `y > 0` the principal value of `P_y` exists at every `x` and equals `Q_y(x)`. GAPS entry
8.7; Grafakos, (5.1.18), p. 317. -/
theorem hasHilbertTransformAt_cauchyPDFReal {y : ℝ≥0} (hy : 0 < y) (x : ℝ) :
    HasHilbertTransformAt (fun t => ProbabilityTheory.cauchyPDFReal 0 y t)
      (conjugatePoissonKernel y x) x := by
  sorry

/-- Synopsis 8.7: for `y > 0`, `Q_y ∈ L²` and its (`L²`) Fourier transform is
`ξ ↦ -i sgn(ξ) e^{-2πy|ξ|}`. GAPS entry 8.7; Grafakos, (5.1.19), p. 318. -/
theorem fourier_conjugatePoissonKernel {y : ℝ} (hy : 0 < y) :
    ∃ h : MemLp (fun x => (conjugatePoissonKernel y x : ℂ)) 2,
      ⇑(𝓕 (h.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
        fun ξ => -I * Real.sign ξ * cexp (-(2 * π * y * |ξ|)) := by
  sorry

/-- Synopsis 8.7: for complex-valued `f ∈ Lᵖ`, `1 < p < ∞`, and `y > 0`,
`f * Q_y = (Hf) * P_y`. GAPS entry 8.7; Grafakos, Exercise 5.1.8, p. 331. -/
theorem integral_conjugatePoissonKernel_mul_eq {f : ℝ → ℂ} {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p ≠ ∞) (hf : MemLp f p) {y : ℝ≥0} (hy : 0 < y) (x : ℝ) :
    ∫ t, (conjugatePoissonKernel y (x - t) : ℂ) * f t =
      ∫ t, (ProbabilityTheory.cauchyPDFReal 0 y (x - t) : ℂ) * hilbertTransform f t := by
  sorry

end SFIT.Hilbert
