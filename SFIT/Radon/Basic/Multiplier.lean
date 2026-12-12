/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Radon.Basic.RadonTransform
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Fourier multipliers, the X-ray backprojection, the Funk transform and sphere Schwartz data

* `SFIT.Radon.radonFilter β g = 𝓕⁻ (|σ|^β 𝓕 g)` (`Λ^β` in the variable `p`), used for Schwartz
  `g` and `β > -1`;
* `SFIT.Radon.rieszMultiplier γ f = 𝓕⁻ (|ξ|^{-γ} 𝓕 f)` (`I^γ`), used for Schwartz `f` and
  `γ < n`;
* `SFIT.Radon.xrayBackprojection g x = ∫_{S^{n-1}} g (θ, x - ⟪x, θ⟫ θ) dθ`;
* `SFIT.Radon.funkTransform f θ`, the mean of `f` over the great sphere `S^{n-1} ∩ θ^⊥`;
* `SFIT.Radon.IsSphereSchwartz g`: `g` is smooth near `S^{n-1} × ℝ` and rapidly decreasing in
  `p` with all derivatives, uniformly in `θ`.

The Fourier transforms are Mathlib's `𝓕` and `𝓕⁻` with kernel `e^{∓2π i ⟪x, ξ⟫}`. The real
powers `|σ|^β` and `‖ξ‖^{-γ}` take Lean's junk value at `0`, a null set. The Funk transform of
`θ = 0`, or in dimension `1`, is a junk value (the sphere measure of the hyperplane is `0` and
its inverse is taken as `0`).

Synopsis 14.4–14.8, 14.12 and 14.13; GAPS entries 14.4, 14.7, 14.8, 14.12 and 14.13.
Natterer, §II.2, pp. 18–22, and §II.1, pp. 9–10; Rubin, (6.1.1), p. 279.
-/

public noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace FourierTransform ContDiff

namespace SFIT.Radon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Riesz-type filter `Λ^β g = 𝓕⁻ (σ ↦ |σ|^β 𝓕 g (σ))` in one variable. It is meant for
Schwartz `g` and `β > -1`, where the integrand is integrable; elsewhere it may take the junk
value of the Bochner integral. Synopsis 14.4; Natterer, (2.4), p. 20. GAPS 14.4. -/
@[expose]
def radonFilter (β : ℝ) (g : ℝ → ℂ) (p : ℝ) : ℂ :=
  𝓕⁻ (fun σ : ℝ ↦ ((|σ| ^ β : ℝ) : ℂ) • 𝓕 g σ) p

/-- The defining formula of `radonFilter`. GAPS and Synopsis 14.4. -/
theorem radonFilter_def (β : ℝ) (g : ℝ → ℂ) (p : ℝ) :
    radonFilter β g p = 𝓕⁻ (fun σ : ℝ ↦ ((|σ| ^ β : ℝ) : ℂ) • 𝓕 g σ) p := rfl

/-- The Riesz multiplier `I^γ f = 𝓕⁻ (ξ ↦ ‖ξ‖^{-γ} 𝓕 f (ξ))`, meant for Schwartz `f` and
`γ < n`. Synopsis 14.4; Natterer, (2.1), p. 18. GAPS 14.4. -/
@[expose]
def rieszMultiplier (γ : ℝ) (f : E → ℂ) (x : E) : ℂ :=
  𝓕⁻ (fun ξ : E ↦ ((‖ξ‖ ^ (-γ) : ℝ) : ℂ) • 𝓕 f ξ) x

/-- The defining formula of `rieszMultiplier`. GAPS and Synopsis 14.4. -/
theorem rieszMultiplier_def (γ : ℝ) (f : E → ℂ) (x : E) :
    rieszMultiplier γ f x = 𝓕⁻ (fun ξ : E ↦ ((‖ξ‖ ^ (-γ) : ℝ) : ℂ) • 𝓕 f ξ) x := rfl

/-- The dual X-ray transform `P^# g (x) = ∫_{S^{n-1}} g (θ, x - ⟪x, θ⟫ θ) dθ`, evaluating `g` at
the orthogonal projection of `x` onto `θ^⊥`. Synopsis 14.12; Natterer, §II.1, p. 10. GAPS 14.12. -/
@[expose]
def xrayBackprojection (g : E → E → ℂ) (x : E) : ℂ :=
  ∫ θ : Metric.sphere (0 : E) 1, g θ (x - ⟪x, (θ : E)⟫ • (θ : E)) ∂(volume : Measure E).toSphere

/-- The defining formula of `xrayBackprojection`. GAPS and Synopsis 14.12. -/
theorem xrayBackprojection_def (g : E → E → ℂ) (x : E) :
    xrayBackprojection g x = ∫ θ : Metric.sphere (0 : E) 1,
      g θ (x - ⟪x, (θ : E)⟫ • (θ : E)) ∂(volume : Measure E).toSphere := rfl

/-- The Funk transform: the mean of `f` over the great sphere `S^{n-1} ∩ θ^⊥`, computed with the
surface measure `μ = (volume : Measure (ℝ ∙ θ)ᗮ).toSphere` of the hyperplane,
`(μ univ)⁻¹ ∫ f dμ`. Synopsis 14.13; Rubin, (6.1.1), p. 279. GAPS 14.13. -/
@[expose]
def funkTransform (f : E → ℂ) (θ : E) : ℂ :=
  ((volume : Measure (ℝ ∙ θ)ᗮ).toSphere.real univ)⁻¹ •
    ∫ σ : Metric.sphere (0 : (ℝ ∙ θ)ᗮ) 1, f ((σ : (ℝ ∙ θ)ᗮ) : E)
      ∂(volume : Measure (ℝ ∙ θ)ᗮ).toSphere

/-- The defining formula of `funkTransform`. GAPS and Synopsis 14.13. -/
theorem funkTransform_def (f : E → ℂ) (θ : E) :
    funkTransform f θ = ((volume : Measure (ℝ ∙ θ)ᗮ).toSphere.real univ)⁻¹ •
      ∫ σ : Metric.sphere (0 : (ℝ ∙ θ)ᗮ) 1, f ((σ : (ℝ ∙ θ)ᗮ) : E)
        ∂(volume : Measure (ℝ ∙ θ)ᗮ).toSphere := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Schwartz data on `S^{n-1} × ℝ`: `g` is smooth on an open neighbourhood of
`S^{n-1} × ℝ` in `E × ℝ`, and for all `k, m` the quantity `|p|^k ‖D^m g (θ, p)‖` is bounded
uniformly for `θ ∈ S^{n-1}` and `p ∈ ℝ`. Synopsis 14.8; Helgason, p. 5. GAPS 14.8. -/
@[expose]
def IsSphereSchwartz (g : E → ℝ → ℂ) : Prop :=
  ∃ U : Set (E × ℝ), IsOpen U ∧ Metric.sphere (0 : E) 1 ×ˢ univ ⊆ U ∧
    ContDiffOn ℝ ∞ (Function.uncurry g) U ∧
    ∀ k m : ℕ, ∃ C : ℝ, ∀ θ ∈ Metric.sphere (0 : E) 1, ∀ p : ℝ,
      |p| ^ k * ‖iteratedFDeriv ℝ m (Function.uncurry g) (θ, p)‖ ≤ C

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The defining property of `IsSphereSchwartz`. GAPS and Synopsis 14.8. -/
theorem isSphereSchwartz_iff (g : E → ℝ → ℂ) :
    IsSphereSchwartz g ↔ ∃ U : Set (E × ℝ), IsOpen U ∧ Metric.sphere (0 : E) 1 ×ˢ univ ⊆ U ∧
      ContDiffOn ℝ ∞ (Function.uncurry g) U ∧
      ∀ k m : ℕ, ∃ C : ℝ, ∀ θ ∈ Metric.sphere (0 : E) 1, ∀ p : ℝ,
        |p| ^ k * ‖iteratedFDeriv ℝ m (Function.uncurry g) (θ, p)‖ ≤ C := Iff.rfl

end SFIT.Radon
