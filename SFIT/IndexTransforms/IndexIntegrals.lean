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
Sneddon (6-1-29a)–(6-1-35), pp. 358–359, and (6-4-2)–(6-4-3), p. 362; Yakubovich (2.17),
p. 43, and (2.78), p. 54; Lebedev (5.14.16), p. 131; Oberhettinger, Chapter V, entries 6–10,
p. 244; DLMF 10.43.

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

/-- **Macdonald's index integral**: for `x, y > 0` and `|α| < π`,
`∫₀^∞ K_{iτ}(x) K_{iτ}(y) cosh(ατ) dτ = (π/2) K_0(R)`, `R = (x² + y² + 2xy cos α)^{1/2}`, absolutely
convergent; at `α = 0` the right side is `(π/2) K_0(x + y)`. GAPS 11.6, Synopsis 11.6; Sneddon
(6-1-29a)–(6-1-33), p. 358. -/
theorem integral_besselKIndex_mul_besselKIndex_mul_cosh {x y α : ℝ} (hx : 0 < x)
    (hy : 0 < y) (hα : |α| < π) :
    IntegrableOn (fun τ => besselKIndex τ x * besselKIndex τ y * Real.cosh (α * τ)) (Ioi 0) ∧
    ∫ τ in Ioi 0, besselKIndex τ x * besselKIndex τ y * Real.cosh (α * τ) =
      π / 2 * besselKIndex 0 (Real.sqrt (x ^ 2 + y ^ 2 + 2 * x * y * Real.cos α)) := by
  sorry

/-- **Macdonald's index integral with `τ sinh(ατ)`**: for `x, y > 0` and `|α| < π`,
`∫₀^∞ τ sinh(ατ) K_{iτ}(x) K_{iτ}(y) dτ = (π x y sin α / 2) K_1(R)/R`,
`R = (x² + y² + 2xy cos α)^{1/2}`. GAPS 11.6, Synopsis 11.6; Yakubovich (2.17), p. 43, with
`α = π - ε`. -/
theorem integral_mul_sinh_mul_besselKIndex_mul_besselKIndex {x y α : ℝ} (hx : 0 < x)
    (hy : 0 < y) (hα : |α| < π) :
    ∫ τ in Ioi 0, τ * Real.sinh (α * τ) * besselKIndex τ x * besselKIndex τ y =
      π * x * y * Real.sin α / 2 *
        (besselKReal 1 0 (Real.sqrt (x ^ 2 + y ^ 2 + 2 * x * y * Real.cos α)) /
          Real.sqrt (x ^ 2 + y ^ 2 + 2 * x * y * Real.cos α)) := by
  sorry

/-- **Product formula**: for `x, y > 0` and real `τ`,
`K_{iτ}(x) K_{iτ}(y) = ∫₀^∞ K_0((x² + y² + 2xy cosh ξ)^{1/2}) cos(ξτ) dξ`. GAPS 11.6, Synopsis 11.6;
Sneddon (6-1-29a)–(6-1-33), p. 358. -/
theorem besselKIndex_mul_besselKIndex_eq_integral {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (τ : ℝ) :
    besselKIndex τ x * besselKIndex τ y = ∫ ξ in Ioi 0,
      besselKIndex 0 (Real.sqrt (x ^ 2 + y ^ 2 + 2 * x * y * Real.cosh ξ)) *
        Real.cos (ξ * τ) := by
  sorry

/-- **Factorization through the Laplace transform**: for `ν < 1`, `1 ≤ p < ∞` and `f ∈ L_{ν,p}`,
`𝓚f(τ) = ∫₀^∞ cos(τu) (𝓛f)(cosh u) du`, with `(𝓛f)(s) = ∫₀^∞ e^{-sx} f(x) dx`. GAPS 11.7(a),
Synopsis 11.7; Yakubovich (2.78), p. 54; Sneddon (6-1-34)–(6-1-35), p. 359. -/
theorem kontorovichLebedev_eq_integral_cos_laplace {ν p : ℝ} (hν : ν < 1) (hp : 1 ≤ p)
    {f : ℝ → ℂ} (hf : MemLp f (ENNReal.ofReal p) (powerMeasure (ν * p - 1))) (τ : ℝ) :
    kontorovichLebedev f τ = ∫ u in Ioi 0, (Real.cos (τ * u) : ℂ) *
      ∫ x in Ioi 0, (Real.exp (-(Real.cosh u * x)) : ℂ) * f x := by
  sorry

/-- **Laplace transform of `K_{iτ}`, trigonometric case**: for `0 < |θ| < π` and `τ ≠ 0`,
`∫₀^∞ e^{-x cos θ} K_{iτ}(x) dx = π sinh(θτ)/(sin θ sinh(πτ))`. GAPS 11.7(b), Synopsis 11.9; Sneddon
(6-1-34), p. 359, and (6-4-2)–(6-4-3), p. 362. -/
theorem integral_exp_neg_mul_cos_mul_besselKIndex {θ : ℝ} (hθ₀ : θ ≠ 0) (hθ : |θ| < π)
    {τ : ℝ} (hτ : τ ≠ 0) :
    ∫ x in Ioi 0, Real.exp (-(x * Real.cos θ)) * besselKIndex τ x =
      π * Real.sinh (θ * τ) / (Real.sin θ * Real.sinh (π * τ)) := by
  sorry

/-- **Laplace transform of `K_{iτ}`, hyperbolic case**: for `α ≠ 0` and `τ ≠ 0` (both sides are even
in `α`), `∫₀^∞ e^{-x cosh α} K_{iτ}(x) dx = π sin(ατ)/(sinh α sinh(πτ))`. GAPS 11.7(b),
Synopsis 11.9; Sneddon (6-1-34), p. 359, and (6-4-2)–(6-4-3), p. 362. -/
theorem integral_exp_neg_mul_cosh_mul_besselKIndex {α : ℝ} (hα : α ≠ 0) {τ : ℝ}
    (hτ : τ ≠ 0) :
    ∫ x in Ioi 0, Real.exp (-(x * Real.cosh α)) * besselKIndex τ x =
      π * Real.sin (α * τ) / (Real.sinh α * Real.sinh (π * τ)) := by
  sorry

/-- **Cosine index integral**: for `x > 0` and real `a`,
`∫₀^∞ cos(aτ) K_{iτ}(x) dτ = (π/2) e^{-x cosh a}`. GAPS 11.7(d), Synopsis 11.10; Oberhettinger,
Chapter V, entries 6–9, p. 244. -/
theorem integral_cos_mul_besselKIndex {x : ℝ} (hx : 0 < x) (a : ℝ) :
    ∫ τ in Ioi 0, Real.cos (a * τ) * besselKIndex τ x =
      π / 2 * Real.exp (-(x * Real.cosh a)) := by
  sorry

/-- **Sine index integral**: for `x > 0` and real `a`,
`∫₀^∞ τ sin(aτ) K_{iτ}(x) dτ = (π/2) x sinh a e^{-x cosh a}`. GAPS 11.7(d), Synopsis 11.10;
Oberhettinger, Chapter V, entries 6–9, p. 244. -/
theorem integral_mul_sin_mul_besselKIndex {x : ℝ} (hx : 0 < x) (a : ℝ) :
    ∫ τ in Ioi 0, τ * Real.sin (a * τ) * besselKIndex τ x =
      π / 2 * x * Real.sinh a * Real.exp (-(x * Real.cosh a)) := by
  sorry

/-- **Complex-shift index integral, sine part**: for `x > 0`, real `a` and `|b| < π/2`,
`∫₀^∞ sin(aτ) sinh(bτ) K_{iτ}(x) dτ = (π/2) e^{-x cos b cosh a} sin(x sin b sinh a)`. GAPS 11.7(d),
Synopsis 11.10; Oberhettinger, Chapter V, entries 6–10, p. 244. -/
theorem integral_sin_mul_sinh_mul_besselKIndex {x : ℝ} (hx : 0 < x) (a : ℝ) {b : ℝ}
    (hb : |b| < π / 2) :
    ∫ τ in Ioi 0, Real.sin (a * τ) * Real.sinh (b * τ) * besselKIndex τ x =
      π / 2 * Real.exp (-(x * Real.cos b * Real.cosh a)) *
        Real.sin (x * Real.sin b * Real.sinh a) := by
  sorry

/-- **Complex-shift index integral, cosine part**: for `x > 0`, real `a` and `|b| < π/2`,
`∫₀^∞ cos(aτ) cosh(bτ) K_{iτ}(x) dτ = (π/2) e^{-x cos b cosh a} cos(x sin b sinh a)`. GAPS 11.7(d),
Synopsis 11.10; Oberhettinger, Chapter V, entries 6–10, p. 244. -/
theorem integral_cos_mul_cosh_mul_besselKIndex {x : ℝ} (hx : 0 < x) (a : ℝ) {b : ℝ}
    (hb : |b| < π / 2) :
    ∫ τ in Ioi 0, Real.cos (a * τ) * Real.cosh (b * τ) * besselKIndex τ x =
      π / 2 * Real.exp (-(x * Real.cos b * Real.cosh a)) *
        Real.cos (x * Real.sin b * Real.sinh a) := by
  sorry

/-- **Plane-wave expansion**: for `x > 0` and `|φ| < π/2`,
`e^{-x cos φ} = (2/π) ∫₀^∞ cosh(φτ) K_{iτ}(x) dτ`. GAPS 11.7(c), Synopsis 11.9; Lebedev (5.14.16),
p. 131. -/
theorem integral_cosh_mul_besselKIndex {x : ℝ} (hx : 0 < x) {φ : ℝ} (hφ : |φ| < π / 2) :
    ∫ τ in Ioi 0, Real.cosh (φ * τ) * besselKIndex τ x = π / 2 * Real.exp (-(x * Real.cos φ)) := by
  sorry

/-- **Lebedev's expansion**: for `x > 0`,
`∫₀^∞ τ sinh(θτ) K_{iτ}(x) dτ = (π sin θ / 2) x e^{-x cos θ}`. GAPS 11.7(c), Synopsis 11.9; Lebedev
(5.14.16), p. 131, with the range `|θ| < π/2` of the corrections file; at `θ = 0` both sides vanish.
-/
theorem integral_mul_sinh_mul_besselKIndex {x θ : ℝ} (hx : 0 < x) (hθ : |θ| < π / 2) :
    ∫ τ in Ioi 0, τ * Real.sinh (θ * τ) * besselKIndex τ x =
      π * Real.sin θ / 2 * x * Real.exp (-(x * Real.cos θ)) := by
  sorry

end SFIT.IndexTransforms
