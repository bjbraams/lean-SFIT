/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Laplace.Basic
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Laplace transforms of Bessel functions, the heat kernel and the complementary error function

With `a > 0`, `re s > 0` and `R = (s² + a²)^{1/2}` principal:
`𝓛 [J_ν(at)] (s) = (R - s)^ν / (a^ν R)`
for `re ν > -1`; `𝓛 [J_ν(at)/t] (s) = (R - s)^ν / (ν a^ν)` for `re ν > 0`;
`𝓛 [t^ν J_ν(at)] (s) = 2^ν a^ν Γ(ν + 1/2) / (√π (s² + a²)^{ν + 1/2})` for `re ν > -1/2`;
`𝓛 [J₀](0) = 1`, not absolutely, and `J₀ * J₀ = sin`; `𝓛 [t^{ν/2} J_ν(a√t)] (s) =
(a/2)^ν e^{-a²/(4s)} s^{-ν-1}`; and with `ψ_a(t) = a/(2√π) t^{-3/2} e^{-a²/(4t)}`:
`𝓛 ψ_a (s) = e^{-a√s}`, `𝓛 [(πt)^{-1/2} e^{-a²/(4t)}] (s) = e^{-a√s}/√s`,
`𝓛 [erfc(a/(2√t))] (s) = e^{-a√s}/s` and `ψ_a * ψ_b = ψ_{a+b}`. Doetsch, *Introduction to the
Theory and Application of the Laplace Transformation*, table, p. 319, nos. 32–34, and p. 320,
nos. 35, 47–50 and 53, and pp. 56–57; Oberhettinger–Badii, *Tables of Laplace Transforms*,
Part I, formula 14.1, p. 134; Schiff, *The Laplace Transform: Theory and Applications*, p. 98.
Synopsis 5.13, 5.14 and 5.15; `GAPS.md` entry 5.13. The Bessel function is Mathlib's
`Complex.besselJ`, the complementary error function TauCeti's `TauCeti.Real.erfc`.

## Main results

All admitted: the pairs `hasLaplace_besselJ_mul`, `hasLaplace_besselJ_mul_div`,
`hasLaplace_cpow_mul_besselJ_mul`, `hasLaplace_besselJ_zero_zero`,
`not_laplaceIntegrable_besselJ_zero_zero`, `posConvolution_besselJ_zero`,
`hasLaplace_cpow_mul_besselJ_sqrt`, `hasLaplace_heatKernel`, `hasLaplace_rpow_neg_half_mul_exp`,
`hasLaplace_erfc`, `posConvolution_heatKernel`.
-/

public noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real

namespace SFIT.Laplace

section Bessel

/-- **Bessel functions of argument `at`** (Doetsch, table, p. 319, no. 34; Oberhettinger–Badii,
Part I, 14.1, p. 134): for `re ν > -1`, `a > 0`, `re s > 0`,
`𝓛 [J_ν(at)] (s) = (R - s)^ν / (a^ν R)` with `R = (s² + a²)^{1/2}` principal. Synopsis 5.13. -/
theorem hasLaplace_besselJ_mul {ν s : ℂ} {a : ℝ} (hν : -1 < ν.re) (ha : 0 < a)
    (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ Complex.besselJ ν (a * t)) s
      (((s ^ 2 + a ^ 2) ^ (1 / 2 : ℂ) - s) ^ ν /
        ((a : ℂ) ^ ν * (s ^ 2 + a ^ 2) ^ (1 / 2 : ℂ))) := by
  sorry

/-- **`J_ν(at)/t`** (Doetsch, table, p. 320, no. 35): for `re ν > 0`, `a > 0`, `re s > 0`,
`𝓛 [J_ν(at)/t] (s) = (R - s)^ν / (ν a^ν)`, `R = (s² + a²)^{1/2}` principal. Synopsis 5.13. -/
theorem hasLaplace_besselJ_mul_div {ν s : ℂ} {a : ℝ} (hν : 0 < ν.re) (ha : 0 < a)
    (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ Complex.besselJ ν (a * t) / t) s
      (((s ^ 2 + a ^ 2) ^ (1 / 2 : ℂ) - s) ^ ν / (ν * (a : ℂ) ^ ν)) := by
  sorry

/-- **`t^ν J_ν(at)`** (Doetsch, table, p. 319, no. 33, solved for the transform): for
`re ν > -1/2`, `a > 0`, `re s > 0`,
`𝓛 [t^ν J_ν(at)] (s) = 2^ν a^ν Γ(ν + 1/2) / (√π (s² + a²)^{ν + 1/2})`. Synopsis 5.13. -/
theorem hasLaplace_cpow_mul_besselJ_mul {ν s : ℂ} {a : ℝ} (hν : -1 / 2 < ν.re) (ha : 0 < a)
    (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ (t : ℂ) ^ ν * Complex.besselJ ν (a * t)) s
      ((2 : ℂ) ^ ν * (a : ℂ) ^ ν * Complex.Gamma (ν + 1 / 2) /
        (Real.sqrt π * (s ^ 2 + a ^ 2) ^ (ν + 1 / 2))) := by
  sorry

/-- **`𝓛 [J₀](0) = 1`** (Schiff, p. 98; Doetsch, p. 56): the Laplace integral of `J₀` converges
at `s = 0`, to `1`. Synopsis 5.13. -/
theorem hasLaplace_besselJ_zero_zero : HasLaplace (fun t : ℝ ↦ Complex.besselJ 0 t) 0 1 := by
  sorry

/-- The Laplace integral of `J₀` does not converge absolutely at `s = 0` (Doetsch, p. 56).
Synopsis 5.13. -/
theorem not_laplaceIntegrable_besselJ_zero_zero :
    ¬ LaplaceIntegrable (fun t : ℝ ↦ Complex.besselJ 0 t) 0 := by
  sorry

/-- **`J₀ * J₀ = sin`** (Doetsch, p. 56): the one-sided convolution of `J₀` with itself is
`sin t` for `t > 0`. Synopsis 5.13. -/
theorem posConvolution_besselJ_zero {t : ℝ} (ht : 0 < t) :
    posConvolution (fun t : ℝ ↦ Complex.besselJ 0 t) (fun t : ℝ ↦ Complex.besselJ 0 t)
      (ContinuousLinearMap.mul ℝ ℂ) volume t = Complex.sin t := by
  sorry

/-- **`t^{ν/2} J_ν(a√t)`** (Doetsch, table, p. 320, nos. 47 and 48): for `re ν > -1`, `a > 0`,
`re s > 0`, `𝓛 [t^{ν/2} J_ν(a√t)] (s) = (a/2)^ν e^{-a²/(4s)} / s^{ν+1}`. Synopsis 5.14. -/
theorem hasLaplace_cpow_mul_besselJ_sqrt {ν s : ℂ} {a : ℝ} (hν : -1 < ν.re)
    (ha : 0 < a) (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ (t : ℂ) ^ (ν / 2) * Complex.besselJ ν (a * Real.sqrt t)) s
      ((a / 2 : ℂ) ^ ν * cexp (-(a ^ 2 / (4 * s))) / s ^ (ν + 1)) := by
  sorry

end Bessel

section HeatKernel

/-- **The heat-kernel (Lévy) pair** (Doetsch, table, p. 320, no. 49): for `a > 0` and `re s > 0`,
the Laplace transform of `ψ_a(t) = a/(2√π) t^{-3/2} e^{-a²/(4t)}` is `e^{-a√s}`, principal root.
Synopsis 5.15. -/
theorem hasLaplace_heatKernel {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦
      ((a / (2 * Real.sqrt π) * t ^ (-(3 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t))) : ℝ) : ℂ))
      s (cexp (-(a * s ^ (1 / 2 : ℂ)))) := by
  sorry

/-- (Doetsch, table, p. 320, no. 50): for `a ≥ 0` and `re s > 0`,
`𝓛 [(πt)^{-1/2} e^{-a²/(4t)}] (s) = e^{-a√s} / √s`, principal roots. Synopsis 5.15. -/
theorem hasLaplace_rpow_neg_half_mul_exp {a : ℝ} (ha : 0 ≤ a) {s : ℂ} (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ (((π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t))) : ℝ) : ℂ))
      s (cexp (-(a * s ^ (1 / 2 : ℂ))) / s ^ (1 / 2 : ℂ)) := by
  sorry

/-- **The complementary error function** (Doetsch, table, p. 320, no. 53): for `a ≥ 0` and
`re s > 0`, `𝓛 [erfc(a/(2√t))] (s) = e^{-a√s} / s`, principal root. Synopsis 5.15. -/
theorem hasLaplace_erfc {a : ℝ} (ha : 0 ≤ a) {s : ℂ} (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ (TauCeti.Real.erfc (a / (2 * Real.sqrt t)) : ℂ)) s
      (cexp (-(a * s ^ (1 / 2 : ℂ))) / s) := by
  sorry

/-- **Convolution of heat kernels** (Doetsch, pp. 56–57): `ψ_a * ψ_b = ψ_{a+b}` on `(0, ∞)` for
`a, b > 0`, with `ψ_a(t) = a/(2√π) t^{-3/2} e^{-a²/(4t)}`. Synopsis 5.15. -/
theorem posConvolution_heatKernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {t : ℝ} (ht : 0 < t) :
    posConvolution
      (fun t : ℝ ↦
        ((a / (2 * Real.sqrt π) * t ^ (-(3 / 2 : ℝ)) * Real.exp (-(a ^ 2 / (4 * t))) : ℝ) : ℂ))
      (fun t : ℝ ↦
        ((b / (2 * Real.sqrt π) * t ^ (-(3 / 2 : ℝ)) * Real.exp (-(b ^ 2 / (4 * t))) : ℝ) : ℂ))
      (ContinuousLinearMap.mul ℝ ℂ) volume t =
      (((a + b) / (2 * Real.sqrt π) * t ^ (-(3 / 2 : ℝ)) *
        Real.exp (-((a + b) ^ 2 / (4 * t))) : ℝ) : ℂ) := by
  sorry

end HeatKernel

end SFIT.Laplace
