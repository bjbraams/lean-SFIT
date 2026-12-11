/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.IndexTransforms.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Inversion of the Kontorovich–Lebedev transform

GAPS entries 11.3 and 11.4; synopsis 11.3, 11.4. Sources: Lebedev, *Special functions and their
applications*, §8.11 (Lebedev's pointwise inversion theorem); Yakubovich, Theorems 2.2–2.4,
pp. 44–49 (the regularized inverse, inversion in `L_{ν,p}`, uniqueness).

The regularized inverse is `(I_ε g)(x) = (2/(π² x^{1-ε})) ∫₀^∞ τ sinh((π-ε)τ) K_{iτ}(x) g(τ) dτ`,
`0 < ε < π`; in its closed form `K_1(R) = besselKReal 1 0 R`.

## Main results (all admitted)

* `SFIT.IndexTransforms.tendsto_kontorovichLebedev_inversion` (11.3).
* `SFIT.IndexTransforms.kontorovichLebedev_regularizedInverse_eq`,
  `tendsto_eLpNorm_kontorovichLebedev_regularizedInverse_sub`,
  `ae_eq_zero_of_kontorovichLebedev_eq_zero` (11.4).
-/

public section

open MeasureTheory Set Filter
open scoped Real Topology ENNReal

noncomputable section

namespace SFIT.IndexTransforms

/-- **Lebedev's inversion theorem** (GAPS 11.3; synopsis 11.3; Lebedev, §8.11): let `φ` be
integrable against `log(1/x)` on `(0, 1/2]` and against `x^{1/2}` on `(1/2, ∞)`, let `x > 0`,
and let `φ` have bounded variation on a neighbourhood of `x`, with one-sided limits `φ(x±)`.
Then `lim_{T→∞} (2/(π² x)) ∫₀^T τ sinh(πτ) K_{iτ}(x) 𝓚φ(τ) dτ = ½[φ(x+) + φ(x-)]`. -/
theorem tendsto_kontorovichLebedev_inversion {φ : ℝ → ℂ}
    (h₀ : IntegrableOn (fun x => Real.log (1 / x) * φ x) (Ioc 0 (1 / 2)))
    (h₁ : IntegrableOn (fun x => Real.sqrt x * φ x) (Ioi (1 / 2))) {x : ℝ} (hx : 0 < x)
    (hbv : ∃ δ > 0, BoundedVariationOn φ (Icc (x - δ) (x + δ)))
    {φm φp : ℂ} (hm : Tendsto φ (𝓝[<] x) (𝓝 φm)) (hp : Tendsto φ (𝓝[>] x) (𝓝 φp)) :
    Tendsto (fun T => 2 / (π ^ 2 * x) * ∫ τ in (0 : ℝ)..T,
        (τ * Real.sinh (π * τ) * besselKIndex τ x : ℝ) • kontorovichLebedev φ τ)
      atTop (𝓝 ((φm + φp) / 2)) := by
  sorry

/-- The regularized inverse `(I_ε g)(x) = (2/(π² x^{1-ε})) ∫₀^∞ τ sinh((π-ε)τ) K_{iτ}(x) g(τ) dτ`
of Yakubovich (2.24), p. 44 (synopsis 11.4), a Bochner integral with the junk value `0` off
integrability. -/
@[expose]
def kontorovichLebedevRegularizedInverse (ε : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((2 / (π ^ 2 * x ^ (1 - ε)) : ℝ) : ℂ) * ∫ τ in Ioi 0,
    (τ * Real.sinh ((π - ε) * τ) * besselKIndex τ x : ℝ) • g τ

theorem kontorovichLebedevRegularizedInverse_def (ε : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    kontorovichLebedevRegularizedInverse ε g x =
      ((2 / (π ^ 2 * x ^ (1 - ε)) : ℝ) : ℂ) * ∫ τ in Ioi 0,
      (τ * Real.sinh ((π - ε) * τ) * besselKIndex τ x : ℝ) • g τ :=
  rfl

/-- **Closed form of the regularized inverse** (GAPS 11.4; synopsis 11.4; Yakubovich (2.25),
p. 44): for `ν < 1`, `1 ≤ p < ∞`, `f ∈ L_{ν,p}`, `0 < ε < π` and `x > 0`,
`(I_ε 𝓚f)(x) = (x^ε sin ε/π) ∫₀^∞ K_1(R) R^{-1} y f(y) dy`,
`R = (x² + y² - 2xy cos ε)^{1/2}`. -/
theorem kontorovichLebedev_regularizedInverse_eq {ν p : ℝ} (hν : ν < 1) (hp : 1 ≤ p)
    {f : ℝ → ℂ} (hf : MemLp f (ENNReal.ofReal p) (powerMeasure (ν * p - 1))) {ε : ℝ}
    (hε₀ : 0 < ε) (hε : ε < π) {x : ℝ} (hx : 0 < x) :
    kontorovichLebedevRegularizedInverse ε (kontorovichLebedev f) x =
      ((x ^ ε * Real.sin ε / π : ℝ) : ℂ) * ∫ y in Ioi 0,
        (besselKReal 1 0 (Real.sqrt (x ^ 2 + y ^ 2 - 2 * x * y * Real.cos ε)) /
          Real.sqrt (x ^ 2 + y ^ 2 - 2 * x * y * Real.cos ε) * y : ℝ) • f y := by
  sorry

/-- **Inversion in `L_{ν,p}`** (GAPS 11.4; synopsis 11.4; Yakubovich, Theorem 2.3, p. 46): for
`0 < ν < 1`, `1 ≤ p < ∞` and `f ∈ L_{ν,p}`, `I_ε 𝓚f → f` in `L_{ν,p}` as `ε → 0+`. -/
theorem tendsto_eLpNorm_kontorovichLebedev_regularizedInverse_sub {ν p : ℝ} (hν₀ : 0 < ν)
    (hν : ν < 1) (hp : 1 ≤ p) {f : ℝ → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) (powerMeasure (ν * p - 1))) :
    Tendsto (fun ε => eLpNorm (fun x => kontorovichLebedevRegularizedInverse ε
        (kontorovichLebedev f) x - f x) (ENNReal.ofReal p) (powerMeasure (ν * p - 1)))
      (𝓝[>] 0) (𝓝 0) := by
  sorry

/-- **Almost-everywhere inversion** (GAPS 11.4; synopsis 11.4; Yakubovich, Theorem 2.3, p. 46):
for `0 < ν < 1`, `1 ≤ p < ∞` and `f ∈ L_{ν,p}`, `I_ε 𝓚f(x) → f(x)` as `ε → 0+` for almost every
`x > 0`. -/
theorem ae_tendsto_kontorovichLebedev_regularizedInverse {ν p : ℝ} (hν₀ : 0 < ν)
    (hν : ν < 1) (hp : 1 ≤ p) {f : ℝ → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) (powerMeasure (ν * p - 1))) :
    ∀ᵐ x ∂(volume.restrict (Ioi 0)), Tendsto (fun ε =>
      kontorovichLebedevRegularizedInverse ε (kontorovichLebedev f) x) (𝓝[>] 0) (𝓝 (f x)) := by
  sorry

/-- **Uniqueness** (GAPS 11.4; synopsis 11.4; Yakubovich, Corollary 2.1, p. 47): for
`0 < ν < 1`, `1 ≤ p < ∞` and `f ∈ L_{ν,p}`, if `𝓚f = 0` then `f = 0` almost everywhere on
`(0, ∞)`. -/
theorem ae_eq_zero_of_kontorovichLebedev_eq_zero {ν p : ℝ} (hν₀ : 0 < ν)
    (hν : ν < 1) (hp : 1 ≤ p) {f : ℝ → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) (powerMeasure (ν * p - 1)))
    (h : ∀ τ, kontorovichLebedev f τ = 0) : f =ᵐ[volume.restrict (Ioi 0)] 0 := by
  sorry

end SFIT.IndexTransforms
