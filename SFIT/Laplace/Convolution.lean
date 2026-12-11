/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Laplace.Basic
public import Mathlib.Analysis.Convolution

/-!
# The convolution theorem

For `f₁, f₂` locally integrable on `[0, ∞)` and their one-sided convolution
`h(x) = ∫₀^x f₁(t) f₂(x - t) dt` (Mathlib's `MeasureTheory.posConvolution`, `0` for `x ≤ 0`):
`h` is locally integrable; `𝓛 h = 𝓛 f₁ 𝓛 f₂` when both transforms converge absolutely, and also
when one converges absolutely and the other converges (the integral Mertens theorem). Doetsch,
*Introduction to the Theory and Application of the Laplace Transformation*, Theorem 10.1, p. 46,
Theorem 10.2, p. 47, and Theorem 10.4, p. 50. Synopsis 4.10; `GAPS.md` entry 4.10. Convergence of
both transforms is not enough: `J₀ * J₀ = sin` (Doetsch, p. 56; see `SFIT.Laplace.BesselPairs`).

## Main results

All admitted: `SFIT.Laplace.locallyIntegrableOn_posConvolution`,
`SFIT.Laplace.LaplaceIntegrable.laplaceIntegrable_posConvolution`,
`SFIT.Laplace.LaplaceIntegrable.laplace_posConvolution`,
`SFIT.Laplace.LaplaceIntegrable.hasLaplace_posConvolution`.
-/

public noncomputable section

open MeasureTheory Filter Set Topology Complex

namespace SFIT.Laplace

/-- The one-sided convolution of two functions locally integrable on `[0, ∞)` is locally
integrable on `[0, ∞)` (Doetsch, Theorem 10.1, p. 46). Synopsis 4.10(i). -/
theorem locallyIntegrableOn_posConvolution {f₁ f₂ : ℝ → ℂ}
    (h₁ : LocallyIntegrableOn f₁ (Ici 0)) (h₂ : LocallyIntegrableOn f₂ (Ici 0)) :
    LocallyIntegrableOn (posConvolution f₁ f₂ (ContinuousLinearMap.mul ℝ ℂ)) (Ici 0) := by
  sorry

/-- If the Laplace integrals of `f₁` and `f₂` converge absolutely at `s₀`, so does that of their
one-sided convolution (Doetsch, Theorem 10.2, p. 47). Synopsis 4.10(ii). -/
theorem LaplaceIntegrable.laplaceIntegrable_posConvolution {f₁ f₂ : ℝ → ℂ} {s₀ : ℂ}
    (h₁ : LaplaceIntegrable f₁ s₀) (h₂ : LaplaceIntegrable f₂ s₀) :
    LaplaceIntegrable (posConvolution f₁ f₂ (ContinuousLinearMap.mul ℝ ℂ)) s₀ := by
  sorry

/-- **Convolution theorem, absolute case** (Doetsch, Theorem 10.2, p. 47): if the Laplace
integrals of `f₁` and `f₂` converge absolutely at `s₀`, then `𝓛 (f₁ * f₂) = 𝓛 f₁ 𝓛 f₂` on
`re s ≥ re s₀`. Synopsis 4.10(ii). -/
theorem LaplaceIntegrable.laplace_posConvolution {f₁ f₂ : ℝ → ℂ} {s₀ : ℂ}
    (h₁ : LaplaceIntegrable f₁ s₀) (h₂ : LaplaceIntegrable f₂ s₀) {s : ℂ} (hs : s₀.re ≤ s.re) :
    laplace (posConvolution f₁ f₂ (ContinuousLinearMap.mul ℝ ℂ)) s =
      laplace f₁ s * laplace f₂ s := by
  sorry

/-- **Convolution theorem, mixed case** (Doetsch, Theorem 10.4, p. 50): if the Laplace integral
of `f₁` converges absolutely and that of `f₂` converges at `s₀`, the Laplace integral of the
one-sided convolution converges to `𝓛 f₁ 𝓛 f₂` at `s₀` and on `re s > re s₀`.
Synopsis 4.10(iii). -/
theorem LaplaceIntegrable.hasLaplace_posConvolution {f₁ f₂ : ℝ → ℂ} {s₀ s : ℂ}
    (h₁ : LaplaceIntegrable f₁ s₀) (h₂ : LaplaceConvergent f₂ s₀)
    (hs : s = s₀ ∨ s₀.re < s.re) :
    HasLaplace (posConvolution f₁ f₂ (ContinuousLinearMap.mul ℝ ℂ)) s
      (laplace f₁ s * laplace f₂ s) := by
  sorry

end SFIT.Laplace
