/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.IndexTransforms.Basic
public import SFIT.Hankel.Basic
public import DLMF.Hypergeometric.Basic.PrincipalBranch
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Composition of the Mehler–Fock, Kontorovich–Lebedev and Hankel transforms

GAPS entry 12.5 (family 12.5, 12.10); synopsis 12.5, 12.10. Sources: Yakubovich–Luchko, §7.2;
Yakubovich (3.2), p. 76, (1.101), p. 15, and Theorem 3.4 with (3.87), p. 91;
Gradshteyn–Ryzhik 6.576.3.

## Main results (admitted)

* `SFIT.IndexTransforms.conicalP_eq_integral_besselJ_mul_besselKIndex` (12.5(a)).
* `SFIT.IndexTransforms.integral_cpow_mul_besselJ_mul_besselKIndex` (12.5(b)).
* `SFIT.IndexTransforms.mehlerFock_eq_kontorovichLebedev_hankelTransform` (12.5(c)).
* `SFIT.IndexTransforms.integral_mul_kernel_eq_kontorovichLebedev_hankelTransform`
  (12.5(d) = 12.10).
-/

public section

open Complex MeasureTheory Set Filter
open scoped Real

namespace SFIT.IndexTransforms

/-- **Conical function as a Hankel–Kontorovich–Lebedev integral**: for real `x` and `τ` (both sides
are even in `x`), `P_{-1/2+iτ/2}(2x² + 1) = (2 cosh(πτ/2)/π) ∫₀^∞ J_0(xy) K_{iτ}(y) dy`.
GAPS 12.5(a), Synopsis 12.5; Yakubovich (3.2), p. 76. -/
theorem conicalP_eq_integral_besselJ_mul_besselKIndex (x τ : ℝ) :
    conicalP (τ / 2) (2 * x ^ 2 + 1) = 2 * Real.cosh (π * τ / 2) / π *
      ∫ y in Ioi (0 : ℝ), besselJ 0 (x * y) * besselKIndex τ y := by
  sorry

/-- **Index kernel of the Hankel–Kontorovich–Lebedev composition**: for `x > 0`, real `τ` and
`Re(α + μ) > 0`, `∫₀^∞ y^{α-1} J_μ(xy) K_{iτ}(y) dy = 2^{α-2} x^μ Γ((α+μ+iτ)/2) Γ((α+μ-iτ)/2)`
`· ₂F̃₁((α+μ+iτ)/2, (α+μ-iτ)/2; μ+1; -x²)`
(regularized Gauss function). GAPS 12.5(b), Synopsis 12.5; Yakubovich (1.101), p. 15;
Gradshteyn–Ryzhik 6.576.3. -/
theorem integral_cpow_mul_besselJ_mul_besselKIndex {α μ : ℂ} (hαμ : 0 < (α + μ).re)
    {x : ℝ} (hx : 0 < x) (τ : ℝ) :
    ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (α - 1) * besselJ μ (x * y) * besselKIndex τ y =
      2 ^ (α - 2) * (x : ℂ) ^ μ * Gamma ((α + μ + τ * I) / 2) * Gamma ((α + μ - τ * I) / 2) *
        DLMF.Hypergeometric.regularizedGaussHypergeometric ((α + μ + τ * I) / 2)
          ((α + μ - τ * I) / 2) (μ + 1) (-(x : ℂ) ^ 2) := by
  sorry

/-- **Mehler–Fock transform as a composition**: with `ψ(u) = f(2u² + 1)`, if the double integral
`∫₀^∞ ∫₀^∞ f(2u² + 1) u J_0(yu) K_{iτ}(y) du dy` converges absolutely, then
`𝓟f(τ/2) = (8 cosh(πτ/2)/π) 𝓚[𝓗_0 ψ](τ)`. GAPS 12.5(c), Synopsis 12.5; Yakubovich–Luchko, §7.2. -/
theorem mehlerFock_eq_kontorovichLebedev_hankelTransform (τ : ℝ) {f : ℝ → ℂ}
    (hf : Integrable (Function.uncurry fun y u : ℝ =>
      f (2 * u ^ 2 + 1) * u * besselJ 0 (y * u) * besselKIndex τ y)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))) :
    mehlerFock f (τ / 2) = 8 * Real.cosh (π * τ / 2) / π *
      kontorovichLebedev (SFIT.Hankel.hankelTransform 0 (fun u => f (2 * u ^ 2 + 1))) τ := by
  sorry

/-- **Kernel factorization of the composed index transform**: let
`k_τ(x) = ∫₀^∞ y^{α-1} J_μ(xy) K_{iτ}(y) dy`. If the double integral
`∫₀^∞ ∫₀^∞ f(x) y^{α-1} J_μ(xy) K_{iτ}(y) dx dy` converges absolutely, then
`∫₀^∞ f(x) k_τ(x) dx = 𝓚[y^{α-1} 𝓗_μ[x^{-1} f](y)](τ)`. This is Fubini's theorem; the condition
`Re(α + μ) > 0` of the source enters only through the hypothesis. GAPS 12.5(d) = 12.10,
Synopsis 12.10; Yakubovich, Theorem 3.4 with (3.87), p. 91. -/
theorem integral_mul_kernel_eq_kontorovichLebedev_hankelTransform {α μ : ℂ}
    (τ : ℝ) {f : ℝ → ℂ}
    (hf : Integrable (Function.uncurry fun x y : ℝ =>
      f x * (y : ℂ) ^ (α - 1) * besselJ μ (x * y) * besselKIndex τ y)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))) :
    ∫ x in Ioi (0 : ℝ), f x * ∫ y in Ioi (0 : ℝ),
        (y : ℂ) ^ (α - 1) * besselJ μ (x * y) * besselKIndex τ y =
      kontorovichLebedev (fun y : ℝ => (y : ℂ) ^ (α - 1) *
        SFIT.Hankel.hankelTransform μ (fun x : ℝ => (x : ℂ)⁻¹ * f x) y) τ := by
  sorry

end SFIT.IndexTransforms
