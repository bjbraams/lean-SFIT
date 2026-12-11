/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Laplace.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Tauberian theorems for the Laplace transform

The Tauberian theorem of Hardy and Littlewood (a Laplace transform with a finite limit at `0+`
of a function `O(1/t)` is a convergent improper integral) and Karamata's Tauberian theorem for
nonnegative functions. ABHN, Theorem 4.2.9 (Hardy–Littlewood), p. 253, and Theorem 4.2.8
(Karamata), pp. 251–252. Synopsis 5.5 and 5.6; `GAPS.md` entry 5.5.

## Main results

All admitted: `SFIT.Laplace.laplaceIntegrable_of_norm_smul_le`,
`SFIT.Laplace.hasLaplace_zero_of_tendsto_laplace`,
`SFIT.Laplace.tendsto_rpow_mul_integral_of_tendsto_laplace`,
`SFIT.Laplace.tendsto_average_of_tendsto_laplace_rpow_mul`.
-/

public noncomputable section

open MeasureTheory Filter Set Topology Complex

namespace SFIT.Laplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- If `f` is locally integrable on `[0, ∞)` and `‖t f(t)‖ ≤ M` for a.e. `t ≥ τ`, its Laplace
integral converges absolutely on `re s > 0` (ABHN, Theorem 4.2.9, p. 253). Synopsis 5.5. -/
theorem laplaceIntegrable_of_norm_smul_le {f : ℝ → E} {M τ : ℝ}
    (hf : LocallyIntegrableOn f (Ici 0))
    (hM : ∀ᵐ t ∂(volume.restrict (Ici τ)), ‖t • f t‖ ≤ M) {s : ℂ} (hs : 0 < s.re) :
    LaplaceIntegrable f s := by
  sorry

/-- **Hardy–Littlewood Tauberian theorem** (ABHN, Theorem 4.2.9, p. 253): if `f` is locally
integrable on `[0, ∞)`, `‖t f(t)‖ ≤ M` for a.e. `t ≥ τ`, and `𝓛 f (x) → A` as real `x ↓ 0`, then
the improper integral `∫₀^∞ f` converges to `A`. Values in a Banach space. Synopsis 5.5. -/
theorem hasLaplace_zero_of_tendsto_laplace {f : ℝ → E} {M τ : ℝ} {A : E}
    (hf : LocallyIntegrableOn f (Ici 0))
    (hM : ∀ᵐ t ∂(volume.restrict (Ici τ)), ‖t • f t‖ ≤ M)
    (hA : Tendsto (fun x : ℝ ↦ laplace f x) (𝓝[>] 0) (𝓝 A)) :
    HasLaplace f 0 A := by
  sorry

/-- **Karamata's Tauberian theorem** (ABHN, Theorem 4.2.8 and its proof, pp. 251–252): let
`g ≥ 0` a.e. on `(0, ∞)` with `e^{-xt} g(t)` integrable on `(0, ∞)` for every `x > 0`, let
`ρ ≥ 0`, and suppose `x^ρ ∫₀^∞ e^{-xt} g(t) dt → A` as `x ↓ 0`. Then
`t^{-ρ} ∫₀^t g → A / Γ(ρ + 1)` as `t → ∞`. The case `ρ = 0` is monotone convergence; the synopsis
assumes `ρ > 0`. Synopsis 5.6. -/
theorem tendsto_rpow_mul_integral_of_tendsto_laplace {g : ℝ → ℝ} {ρ A : ℝ}
    (hg₀ : 0 ≤ᵐ[volume.restrict (Ioi 0)] g)
    (hg : ∀ x : ℝ, 0 < x → IntegrableOn (fun t ↦ Real.exp (-(x * t)) * g t) (Ioi 0))
    (hρ : 0 ≤ ρ)
    (hA : Tendsto (fun x : ℝ ↦ x ^ ρ * ∫ t in Ioi 0, Real.exp (-(x * t)) * g t)
      (𝓝[>] 0) (𝓝 A)) :
    Tendsto (fun t : ℝ ↦ t ^ (-ρ) * ∫ τ in (0 : ℝ)..t, g τ) atTop
      (𝓝 (A / Real.Gamma (ρ + 1))) := by
  sorry

/-- **Karamata's theorem, Cesàro form** (ABHN, Theorem 4.2.8, p. 251): for `f ≥ 0` a.e. on
`(0, ∞)` and `β > -1`, with `e^{-xt} t^β f(t)` integrable on `(0, ∞)` for `x > 0`, if
`x^{β+1} / Γ(β + 1) ∫₀^∞ e^{-xt} t^β f(t) dt → L` as `x ↓ 0`, then `t⁻¹ ∫₀^t f → L`.
Synopsis 5.6. -/
theorem tendsto_average_of_tendsto_laplace_rpow_mul {f : ℝ → ℝ} {β L : ℝ}
    (hf₀ : 0 ≤ᵐ[volume.restrict (Ioi 0)] f) (hβ : -1 < β)
    (hf : ∀ x : ℝ, 0 < x →
      IntegrableOn (fun t ↦ Real.exp (-(x * t)) * (t ^ β * f t)) (Ioi 0))
    (hL : Tendsto (fun x : ℝ ↦ x ^ (β + 1) / Real.Gamma (β + 1) *
      ∫ t in Ioi 0, Real.exp (-(x * t)) * (t ^ β * f t)) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ τ in (0 : ℝ)..t, f τ) atTop (𝓝 L) := by
  sorry

end SFIT.Laplace
