/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.IndexTransforms.Basic

/-!
# Index integrals of Macdonald type and exponential pairs

GAPS entries 11.6, 11.7 (family 11.7, 11.9, 11.10); synopsis 11.6, 11.7, 11.9, 11.10. Sources:
Yakubovich, (1.104)–(1.107), pp. 33–34 and (2.13)–(2.20), pp. 42–43; Lebedev, §8.11;
Sneddon, §6.2; DLMF 10.43.

`K_1(r)` is written `besselKReal 1 0 r = ∫₀^∞ e^{-r cosh v} cosh v dv`.

## Main results (admitted)

* `SFIT.IndexTransforms.integral_besselKIndex_mul_besselKIndex_mul_cosh`,
  `integral_mul_sinh_mul_besselKIndex_mul_besselKIndex`,
  `besselKIndex_mul_besselKIndex_eq_integral` (11.6).
* `SFIT.IndexTransforms.kontorovichLebedev_eq_integral_cos_laplace`,
  `integral_exp_neg_mul_cos_mul_besselKIndex`, `integral_exp_neg_mul_cosh_mul_besselKIndex`,
  `integral_cos_mul_besselKIndex`, `integral_mul_sin_mul_besselKIndex`,
  `integral_sin_mul_sinh_mul_besselKIndex`, `integral_cos_mul_cosh_mul_besselKIndex`,
  `integral_mul_sinh_mul_besselKIndex`, `integral_cosh_mul_besselKIndex` (11.7).
-/

public section

open MeasureTheory Set Filter
open scoped Real

namespace SFIT.IndexTransforms

/-- **Macdonald's index integral** (GAPS 11.6; synopsis 11.6; Yakubovich (1.104), p. 33): for
`x, y > 0` and `|α| < π`, `∫₀^∞ K_{iτ}(x) K_{iτ}(y) cosh(ατ) dτ = (π/2) K_0(R)`,
`R = (x² + y² + 2xy cos α)^{1/2}`, absolutely convergent; at `α = 0` the right side is
`(π/2) K_0(x + y)`. -/
theorem integral_besselKIndex_mul_besselKIndex_mul_cosh {x y α : ℝ} (hx : 0 < x)
    (hy : 0 < y) (hα : |α| < π) :
    IntegrableOn (fun τ => besselKIndex τ x * besselKIndex τ y * Real.cosh (α * τ)) (Ioi 0) ∧
    ∫ τ in Ioi 0, besselKIndex τ x * besselKIndex τ y * Real.cosh (α * τ) =
      π / 2 * besselKIndex 0 (Real.sqrt (x ^ 2 + y ^ 2 + 2 * x * y * Real.cos α)) := by
  sorry

/-- **Macdonald's index integral with `τ sinh(ατ)`** (GAPS 11.6; synopsis 11.6; Yakubovich
(1.105), p. 33): for `x, y > 0` and `|α| < π`,
`∫₀^∞ τ sinh(ατ) K_{iτ}(x) K_{iτ}(y) dτ = (π x y sin α / 2) K_1(R)/R`,
`R = (x² + y² + 2xy cos α)^{1/2}`. -/
theorem integral_mul_sinh_mul_besselKIndex_mul_besselKIndex {x y α : ℝ} (hx : 0 < x)
    (hy : 0 < y) (hα : |α| < π) :
    ∫ τ in Ioi 0, τ * Real.sinh (α * τ) * besselKIndex τ x * besselKIndex τ y =
      π * x * y * Real.sin α / 2 *
        (besselKReal 1 0 (Real.sqrt (x ^ 2 + y ^ 2 + 2 * x * y * Real.cos α)) /
          Real.sqrt (x ^ 2 + y ^ 2 + 2 * x * y * Real.cos α)) := by
  sorry

/-- **Product formula** (GAPS 11.6; synopsis 11.6; Yakubovich (1.107), p. 34): for `x, y > 0`
and real `τ`, `K_{iτ}(x) K_{iτ}(y) = ∫₀^∞ K_0((x² + y² + 2xy cosh ξ)^{1/2}) cos(ξτ) dξ`. -/
theorem besselKIndex_mul_besselKIndex_eq_integral {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (τ : ℝ) :
    besselKIndex τ x * besselKIndex τ y = ∫ ξ in Ioi 0,
      besselKIndex 0 (Real.sqrt (x ^ 2 + y ^ 2 + 2 * x * y * Real.cosh ξ)) *
        Real.cos (ξ * τ) := by
  sorry

/-- **Factorization through the Laplace transform** (GAPS 11.7(a); synopsis 11.7; Yakubovich
(2.13), p. 42): for `ν < 1`, `1 ≤ p < ∞` and `f ∈ L_{ν,p}`,
`𝓚f(τ) = ∫₀^∞ cos(τu) (𝓛f)(cosh u) du`, with `(𝓛f)(s) = ∫₀^∞ e^{-sx} f(x) dx`. -/
theorem kontorovichLebedev_eq_integral_cos_laplace {ν p : ℝ} (hν : ν < 1) (hp : 1 ≤ p)
    {f : ℝ → ℂ} (hf : MemLp f (ENNReal.ofReal p) (powerMeasure (ν * p - 1))) (τ : ℝ) :
    kontorovichLebedev f τ = ∫ u in Ioi 0, (Real.cos (τ * u) : ℂ) *
      ∫ x in Ioi 0, (Real.exp (-(Real.cosh u * x)) : ℂ) * f x := by
  sorry

/-- **Laplace transform of `K_{iτ}`, trigonometric case** (GAPS 11.7(b); synopsis 11.9;
Yakubovich (2.15), p. 42): for `0 < |θ| < π` and `τ ≠ 0`,
`∫₀^∞ e^{-x cos θ} K_{iτ}(x) dx = π sinh(θτ)/(sin θ sinh(πτ))`. -/
theorem integral_exp_neg_mul_cos_mul_besselKIndex {θ : ℝ} (hθ₀ : θ ≠ 0) (hθ : |θ| < π)
    {τ : ℝ} (hτ : τ ≠ 0) :
    ∫ x in Ioi 0, Real.exp (-(x * Real.cos θ)) * besselKIndex τ x =
      π * Real.sinh (θ * τ) / (Real.sin θ * Real.sinh (π * τ)) := by
  sorry

/-- **Laplace transform of `K_{iτ}`, hyperbolic case** (GAPS 11.7(b); synopsis 11.9;
Yakubovich (2.16), p. 42): for `α > 0` and `τ ≠ 0`,
`∫₀^∞ e^{-x cosh α} K_{iτ}(x) dx = π sin(ατ)/(sinh α sinh(πτ))`. -/
theorem integral_exp_neg_mul_cosh_mul_besselKIndex {α : ℝ} (hα : 0 < α) {τ : ℝ}
    (hτ : τ ≠ 0) :
    ∫ x in Ioi 0, Real.exp (-(x * Real.cosh α)) * besselKIndex τ x =
      π * Real.sin (α * τ) / (Real.sinh α * Real.sinh (π * τ)) := by
  sorry

/-- **Cosine index integral** (GAPS 11.7(d); synopsis 11.10; Yakubovich (1.106), p. 34): for
`x > 0` and real `a`, `∫₀^∞ cos(aτ) K_{iτ}(x) dτ = (π/2) e^{-x cosh a}`. -/
theorem integral_cos_mul_besselKIndex {x : ℝ} (hx : 0 < x) (a : ℝ) :
    ∫ τ in Ioi 0, Real.cos (a * τ) * besselKIndex τ x =
      π / 2 * Real.exp (-(x * Real.cosh a)) := by
  sorry

/-- **Sine index integral** (GAPS 11.7(d); synopsis 11.10; Yakubovich (2.18), p. 43): for
`x > 0` and real `a`, `∫₀^∞ τ sin(aτ) K_{iτ}(x) dτ = (π/2) x sinh a e^{-x cosh a}`. -/
theorem integral_mul_sin_mul_besselKIndex {x : ℝ} (hx : 0 < x) (a : ℝ) :
    ∫ τ in Ioi 0, τ * Real.sin (a * τ) * besselKIndex τ x =
      π / 2 * x * Real.sinh a * Real.exp (-(x * Real.cosh a)) := by
  sorry

/-- **Complex-shift index integral, sine part** (GAPS 11.7(d); synopsis 11.10; Yakubovich
(2.19), p. 43): for `x > 0`, real `a` and `|b| < π/2`,
`∫₀^∞ sin(aτ) sinh(bτ) K_{iτ}(x) dτ = (π/2) e^{-x cos b cosh a} sin(x sin b sinh a)`. -/
theorem integral_sin_mul_sinh_mul_besselKIndex {x : ℝ} (hx : 0 < x) (a : ℝ) {b : ℝ}
    (hb : |b| < π / 2) :
    ∫ τ in Ioi 0, Real.sin (a * τ) * Real.sinh (b * τ) * besselKIndex τ x =
      π / 2 * Real.exp (-(x * Real.cos b * Real.cosh a)) *
        Real.sin (x * Real.sin b * Real.sinh a) := by
  sorry

/-- **Complex-shift index integral, cosine part** (GAPS 11.7(d); synopsis 11.10; Yakubovich
(2.19), p. 43): for `x > 0`, real `a` and `|b| < π/2`,
`∫₀^∞ cos(aτ) cosh(bτ) K_{iτ}(x) dτ = (π/2) e^{-x cos b cosh a} cos(x sin b sinh a)`. -/
theorem integral_cos_mul_cosh_mul_besselKIndex {x : ℝ} (hx : 0 < x) (a : ℝ) {b : ℝ}
    (hb : |b| < π / 2) :
    ∫ τ in Ioi 0, Real.cos (a * τ) * Real.cosh (b * τ) * besselKIndex τ x =
      π / 2 * Real.exp (-(x * Real.cos b * Real.cosh a)) *
        Real.cos (x * Real.sin b * Real.sinh a) := by
  sorry

/-- **Plane-wave expansion** (GAPS 11.7(c); synopsis 11.9; Lebedev, §8.11): for `x > 0` and
`|φ| < π/2`, `e^{-x cos φ} = (2/π) ∫₀^∞ cosh(φτ) K_{iτ}(x) dτ`. -/
theorem integral_cosh_mul_besselKIndex {x : ℝ} (hx : 0 < x) {φ : ℝ} (hφ : |φ| < π / 2) :
    ∫ τ in Ioi 0, Real.cosh (φ * τ) * besselKIndex τ x = π / 2 * Real.exp (-(x * Real.cos φ)) := by
  sorry

/-- **Lebedev's expansion** (GAPS 11.7(c); synopsis 11.9; Lebedev, §8.11, with the range
`0 < |θ| < π/2` of the corrections file): for `x > 0`,
`∫₀^∞ τ sinh(θτ) K_{iτ}(x) dτ = (π sin θ / 2) x e^{-x cos θ}`. -/
theorem integral_mul_sinh_mul_besselKIndex {x θ : ℝ} (hx : 0 < x) (hθ₀ : θ ≠ 0)
    (hθ : |θ| < π / 2) :
    ∫ τ in Ioi 0, τ * Real.sinh (θ * τ) * besselKIndex τ x =
      π * Real.sin θ / 2 * x * Real.exp (-(x * Real.cos θ)) := by
  sorry

end SFIT.IndexTransforms
