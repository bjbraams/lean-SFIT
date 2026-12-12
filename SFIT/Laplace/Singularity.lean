/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Laplace.Basic
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Asymptotics of the original from the leading singularity of the transform

If `F` is holomorphic in a sector `|arg (s - α₀)| ≤ ψ`, `π/2 < ψ ≤ π`, tends to `0` at `∞` there,
and has an asymptotic expansion `F(s) ~ ∑ c_n (s - α₀)^{ν_n}` at `α₀`, then the function `f` it
represents through the Bromwich integral has the expansion
`f(t) ~ e^{α₀ t} ∑ c_n t^{-ν_n-1} / Γ(-ν_n)` as `t → ∞`; terms with `ν_n ∈ ℕ` vanish, which is
Mathlib's convention `Complex.Gamma (-n) = 0`. Doetsch, *Introduction to the Theory and
Application of the Laplace Transformation*, Theorem 37.1, pp. 254–255. Synopsis 5.7; `GAPS.md`
entry 5.7.

## Main results

* `SFIT.Laplace.hasAsymptoticExpansion_atTop_of_singularity` (admitted).
-/

public noncomputable section

open MeasureTheory Filter Set Topology Complex Asymptotics
open scoped Real

namespace SFIT.Laplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Doetsch's theorem on the leading singularity**: let `π/2 < ψ ≤ π`, `F` holomorphic on
`{s ≠ α₀ : |arg (s - α₀)| ≤ ψ}` with `F(s) → 0` as `|s| → ∞` there, `F(s) ~ ∑ c_n (s - α₀)^{ν_n}`
as `s → α₀` in the sector with `re ν_n` strictly increasing, `a > re α₀`, and
`f(t) = lim_R (2π)⁻¹ ∫_{-R}^{R} e^{(a + iy)t} F(a + iy) dy` for `t > T`. Then
`f(t) ~ e^{α₀ t} ∑ c_n t^{-ν_n-1} / Γ(-ν_n)` as `t → ∞`. GAPS 5.7, Synopsis 5.7; Doetsch,
Theorem 37.1, pp. 254–255. -/
theorem hasAsymptoticExpansion_atTop_of_singularity {F : ℂ → E} {f : ℝ → E}
    {α₀ : ℂ} {ψ a T : ℝ} (hψ : π / 2 < ψ) (hψπ : ψ ≤ π)
    (hF : DifferentiableOn ℂ F {s | s ≠ α₀ ∧ |arg (s - α₀)| ≤ ψ})
    (hF₀ : Tendsto F (comap (‖·‖) atTop ⊓ 𝓟 {s | |arg (s - α₀)| ≤ ψ}) (𝓝 0))
    {ν : ℕ → ℂ} (hν : StrictMono fun n ↦ (ν n).re) {c : ℕ → E}
    (hexp : HasAsymptoticExpansion (𝓝[{s | s ≠ α₀ ∧ |arg (s - α₀)| ≤ ψ}] α₀)
      (fun n s ↦ (s - α₀) ^ ν n) c F)
    (ha : α₀.re < a) (hf : ∀ t > T, Tendsto (fun R : ℝ ↦ (2 * π : ℂ)⁻¹ •
      ∫ y in -R..R, cexp ((a + y * I) * t) • F (a + y * I)) atTop (𝓝 (f t))) :
    HasAsymptoticExpansion atTop
      (fun n (t : ℝ) ↦ cexp (α₀ * t) * (t : ℂ) ^ (-ν n - 1))
      (fun n ↦ (Complex.Gamma (-ν n))⁻¹ • c n) f := by
  -- BLOCKED: Doetsch 37.1 shifts the Bromwich contour and applies Watson's lemma along the
  -- rays. lean-DLMF's `watson_lemma_sector` covers only exponents `(s + λ - μ)/μ` and Laplace
  -- integrals along rays, not a general strictly increasing `ν` or the contour shift.
  sorry

end SFIT.Laplace
