/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Hankel.Basic.Convolution
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# The Weinstein measure, kernel, transform, operator, translation and convolution

Throughout `E` is a finite-dimensional real inner product space (the variables `x'`, with
`d - 1 = finrank ℝ E`), and points of `ℝ^d_+` are `x : E × ℝ` with `0 < x.2`. The theory is
meant for real `α > -1/2`; the definitions are total in `α`, with the junk values stated below.
The normalized Bessel function `𝒥_α (z) = Γ(α+1) ₀F̃₁(; α+1; -z²/4)` is
`SFIT.Hankel.besselJNormalized`, whose API (evenness, entireness, derivatives, the Bessel
equation) lives in `SFIT.Hankel.Basic.Convolution`.

* `SFIT.Weinstein.weinsteinMeasure α = A_α · (volume on E) ⊗ (t^{2α+1} dt on (0, ∞))` with
  `A_α = (2π)^{-(d-1)/2} / (2^α Γ(α+1))` (`μ_α`). When `Γ(α+1) ≤ 0` the constant is
  truncated to `0` by `ENNReal.ofReal`, so `μ_α = 0`; this happens only for `α ≤ -1`.
* `SFIT.Weinstein.weinsteinKernel α x ξ = e^{-i ⟪x', ξ'⟫} 𝒥_α (x_d ξ_d)` (`Λ_α`), real `ξ'`,
  complex `ξ_d`.
* `SFIT.Weinstein.weinsteinTransform α φ ξ = ∫ Λ_α (x, ξ) φ (x) dμ_α (x)` (`𝓕_α`), a Bochner
  integral with junk value `0` off integrability.
* `SFIT.Weinstein.weinsteinSchwartz`: the functions agreeing on `x_d > 0` with a Schwartz function
  on `E × ℝ` that is even in the last variable (the corrected `𝒮_*`).
* `SFIT.Weinstein.weinsteinOperator α φ x = Δ_{x'} φ + ∂²_{x_d} φ + (2α+1)/x_d ∂_{x_d} φ`
  (`Δ_α`); at `x_d = 0` the value `1/0 = 0` gives a junk value on a null set.
* `SFIT.Weinstein.weinsteinTranslation α x φ y` (`τ_x φ (y)`) and
  `SFIT.Weinstein.weinsteinConvolution α φ ψ` (`φ *_α ψ`). At `α = -1/2` the normalizing
  constant `Γ(α+1)/(√π Γ(α+1/2))` is `0` because `Γ(0) = 0` in Mathlib, so `τ_x φ = 0`.

Synopsis 16.1–16.5, 16.10 and 16.11; GAPS section 16, "Definitions needed". Upadhyay–Sartaj,
Definition 4.1, p. 29, (4.2)–(4.16), pp. 30–33, Definition 4.2, p. 34, and Definition 4.5,
p. 39.
-/

public noncomputable section

open MeasureTheory Set Complex
open scoped RealInnerProductSpace SchwartzMap Laplacian

namespace SFIT.Weinstein

open SFIT.Hankel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- The Weinstein measure `dμ_α (x) = A_α x_d^{2α+1} dx` on `E × (0, ∞)`, with
`A_α = (2π)^{-(d-1)/2} / (2^α Γ(α+1))` and `d - 1 = finrank ℝ E`; it vanishes on `x_d ≤ 0`.
Junk value: for `Γ(α+1) ≤ 0` (possible only when `α ≤ -1`) the constant is truncated to `0`
and `μ_α = 0`. The intended range is `α > -1/2`.
Synopsis 16.1; Upadhyay–Sartaj, (4.2), p. 30. GAPS 16.1. -/
@[expose]
def weinsteinMeasure (α : ℝ) : Measure (E × ℝ) :=
  ENNReal.ofReal (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ /
      (2 ^ α * Real.Gamma (α + 1))) •
    (volume : Measure E).prod
      ((volume.restrict (Ioi 0)).withDensity fun t ↦ ENNReal.ofReal (t ^ (2 * α + 1)))

/-- The defining formula of `weinsteinMeasure`. GAPS and Synopsis 16.1. -/
theorem weinsteinMeasure_def (α : ℝ) :
    weinsteinMeasure E α = ENNReal.ofReal (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ /
        (2 ^ α * Real.Gamma (α + 1))) •
      (volume : Measure E).prod
        ((volume.restrict (Ioi 0)).withDensity fun t ↦ ENNReal.ofReal (t ^ (2 * α + 1))) := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The Weinstein kernel `Λ_α (x, ξ) = e^{-i ⟪x', ξ'⟫} 𝒥_α (x_d ξ_d)` for real `x` and `ξ'` and
complex `ξ_d`. Synopsis 16.4; Upadhyay–Sartaj, (4.14), p. 33. GAPS 16.4. -/
@[expose]
def weinsteinKernel (α : ℝ) (x : E × ℝ) (ξ : E × ℂ) : ℂ :=
  exp (-(I * ⟪x.1, ξ.1⟫)) * besselJNormalized α (x.2 * ξ.2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The defining formula of `weinsteinKernel`. GAPS and Synopsis 16.4. -/
theorem weinsteinKernel_def (α : ℝ) (x : E × ℝ) (ξ : E × ℂ) :
    weinsteinKernel α x ξ = exp (-(I * ⟪x.1, ξ.1⟫)) * besselJNormalized α (x.2 * ξ.2) := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `Λ_α (0, ξ) = 1` for `α > -1`. Synopsis 16.4. GAPS 16.4. -/
@[simp]
theorem weinsteinKernel_zero_left {α : ℝ} (hα : -1 < α) (ξ : E × ℂ) :
    weinsteinKernel α 0 ξ = 1 := by
  simp [weinsteinKernel_def, besselJNormalized_zero_of_re (α := α) (by simpa using hα)]

/-- The Weinstein transform `𝓕_α φ (ξ) = ∫ Λ_α (x, ξ) φ (x) dμ_α (x)` for `ξ ∈ E × ℝ`, a Bochner
integral (junk value `0` off integrability). Synopsis 16.5; Upadhyay–Sartaj, Definition 4.2,
p. 34. GAPS 16.5. -/
@[expose]
def weinsteinTransform (α : ℝ) (φ : E × ℝ → ℂ) (ξ : E × ℝ) : ℂ :=
  ∫ x, weinsteinKernel α x (ξ.1, (ξ.2 : ℂ)) * φ x ∂weinsteinMeasure E α

/-- The defining formula of `weinsteinTransform`. GAPS and Synopsis 16.5. -/
theorem weinsteinTransform_def (α : ℝ) (φ : E × ℝ → ℂ) (ξ : E × ℝ) :
    weinsteinTransform α φ ξ =
      ∫ x, weinsteinKernel α x (ξ.1, (ξ.2 : ℂ)) * φ x ∂weinsteinMeasure E α := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
variable (E) in
/-- The space `𝒮_*`: functions on `E × ℝ` that agree on `x_d > 0` with a Schwartz function on
`E × ℝ` even in the last variable (values on `x_d ≤ 0`, a `μ_α`-null set, are unconstrained).
Synopsis 16.1 (corrected form); Upadhyay–Sartaj, (4.3), p. 30. GAPS 16.1. -/
@[expose]
def weinsteinSchwartz : Submodule ℂ (E × ℝ → ℂ) where
  carrier := {φ | ∃ g : 𝓢(E × ℝ, ℂ), (∀ x, g (x.1, -x.2) = g x) ∧ ∀ x, 0 < x.2 → φ x = g x}
  add_mem' := by
    rintro φ ψ ⟨g, hg, hφ⟩ ⟨h, hh, hψ⟩
    exact ⟨g + h, fun x ↦ by simp [hg, hh], fun x hx ↦ by simp [hφ x hx, hψ x hx]⟩
  zero_mem' := ⟨0, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  smul_mem' := by
    rintro c φ ⟨g, hg, hφ⟩
    exact ⟨c • g, fun x ↦ by simp [hg], fun x hx ↦ by simp [hφ x hx]⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Membership in `weinsteinSchwartz`. GAPS and Synopsis 16.1. -/
theorem mem_weinsteinSchwartz {φ : E × ℝ → ℂ} :
    φ ∈ weinsteinSchwartz E ↔
      ∃ g : 𝓢(E × ℝ, ℂ), (∀ x, g (x.1, -x.2) = g x) ∧ ∀ x, 0 < x.2 → φ x = g x := Iff.rfl

omit [MeasurableSpace E] [BorelSpace E] in
/-- The Weinstein operator
`Δ_α φ (x) = Δ_{x'} φ (x) + ∂²_{x_d} φ (x) + (2α+1) / x_d ∂_{x_d} φ (x)`, the Laplacian in `x'`
plus the Bessel operator `L_α` in `x_d`. Synopsis 16.2; Upadhyay–Sartaj, (4.9)–(4.11),
pp. 32–33. GAPS 16.2. -/
@[expose]
def weinsteinOperator (α : ℝ) (φ : E × ℝ → ℂ) (x : E × ℝ) : ℂ :=
  Δ (fun y : E ↦ φ (y, x.2)) x.1 + deriv (deriv fun t ↦ φ (x.1, t)) x.2 +
    ((2 * α + 1) / x.2 : ℝ) * deriv (fun t ↦ φ (x.1, t)) x.2

omit [MeasurableSpace E] [BorelSpace E] in
/-- The defining formula of `weinsteinOperator`. GAPS and Synopsis 16.2. -/
theorem weinsteinOperator_def (α : ℝ) (φ : E × ℝ → ℂ) (x : E × ℝ) :
    weinsteinOperator α φ x = Δ (fun y : E ↦ φ (y, x.2)) x.1 +
      deriv (deriv fun t ↦ φ (x.1, t)) x.2 +
      ((2 * α + 1) / x.2 : ℝ) * deriv (fun t ↦ φ (x.1, t)) x.2 := rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The Weinstein translation
`τ_x φ (y) = Γ(α+1) / (√π Γ(α+1/2)) ∫_0^π φ (x' + y', √(x_d² + y_d² + 2 x_d y_d cos ϑ))
sin^{2α} ϑ dϑ`, a total definition: the inner integral is an interval Bochner integral (junk
value `0` off integrability), and at `α = -1/2` the constant is `0` since `Γ(0) = 0` in Mathlib.
The intended range is `α > -1/2`. Synopsis 16.10; Upadhyay–Sartaj, Definition 4.5, p. 39.
GAPS 16.10. -/
@[expose]
def weinsteinTranslation (α : ℝ) (x : E × ℝ) (φ : E × ℝ → ℂ) (y : E × ℝ) : ℂ :=
  ((Real.Gamma (α + 1) / (Real.sqrt Real.pi * Real.Gamma (α + 1 / 2)) : ℝ) : ℂ) *
    ∫ θ in (0 : ℝ)..Real.pi,
      φ (x.1 + y.1, Real.sqrt (x.2 ^ 2 + y.2 ^ 2 + 2 * x.2 * y.2 * Real.cos θ)) *
        ((Real.sin θ ^ (2 * α) : ℝ) : ℂ)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The defining formula of `weinsteinTranslation`. GAPS and Synopsis 16.10. -/
theorem weinsteinTranslation_def (α : ℝ) (x : E × ℝ) (φ : E × ℝ → ℂ) (y : E × ℝ) :
    weinsteinTranslation α x φ y =
      ((Real.Gamma (α + 1) / (Real.sqrt Real.pi * Real.Gamma (α + 1 / 2)) : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..Real.pi,
          φ (x.1 + y.1, Real.sqrt (x.2 ^ 2 + y.2 ^ 2 + 2 * x.2 * y.2 * Real.cos θ)) *
            ((Real.sin θ ^ (2 * α) : ℝ) : ℂ) := rfl

/-- The Weinstein convolution `φ *_α ψ (x) = ∫ τ_x φ (-y', y_d) ψ (y) dμ_α (y)`, a Bochner
integral with junk value `0` off integrability. Synopsis 16.11;
Upadhyay–Sartaj, (4.33), p. 39. GAPS 16.10. -/
@[expose]
def weinsteinConvolution (α : ℝ) (φ ψ : E × ℝ → ℂ) (x : E × ℝ) : ℂ :=
  ∫ y, weinsteinTranslation α x φ (-y.1, y.2) * ψ y ∂weinsteinMeasure E α

/-- The defining formula of `weinsteinConvolution`. GAPS 16.10, Synopsis 16.11. -/
theorem weinsteinConvolution_def (α : ℝ) (φ ψ : E × ℝ → ℂ) (x : E × ℝ) :
    weinsteinConvolution α φ ψ x =
      ∫ y, weinsteinTranslation α x φ (-y.1, y.2) * ψ y ∂weinsteinMeasure E α := rfl

end SFIT.Weinstein
