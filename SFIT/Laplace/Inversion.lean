/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Laplace.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Inversion of the Laplace transform

Complex (Bromwich) inversion at jump points of locally BV functions, for the two-sided and the
one-sided transform; the residue form for transforms that continue meromorphically with decay;
the integrated inversion for conditionally convergent transforms; and the real inversion formula
of Post and Widder at Lebesgue points. Doetsch, *Introduction to the Theory and Application of
the Laplace Transformation*, Theorems 24.2–24.4, pp. 154–158, and Theorem 27.1, p. 179; Schiff,
*The Laplace Transform: Theory and Applications*, Theorem 4.3 and Corollary 4.4, p. 157; ABHN,
Theorem 1.7.7 (Post–Widder), p. 42. Synopsis 4.12, 4.13 and 4.15; `GAPS.md` entries 4.12 and
4.15. The Fourier kernel is Mathlib's `e^{-2πixξ}`, so the inversion integrals carry `dξ`; with
`y = 2πξ` they become Doetsch's `(1/2π) dy`.

## Main results

All admitted: `SFIT.Laplace.tendsto_bromwich_twoSidedLaplace`,
`SFIT.Laplace.LaplaceIntegrable.tendsto_bromwich_laplace`,
`SFIT.Laplace.LaplaceIntegrable.tendsto_bromwich_laplace_zero`,
`SFIT.Laplace.LaplaceIntegrable.tendsto_bromwich_laplace_of_neg`,
`SFIT.Laplace.eq_sum_circleIntegral_of_laplace`,
`SFIT.Laplace.LaplaceConvergent.tendsto_bromwich_div`,
`SFIT.Laplace.LaplaceConvergent.tendsto_postWidder`,
`SFIT.Laplace.LaplaceConvergent.ae_tendsto_postWidder`.
-/

public noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real Nat

namespace SFIT.Laplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

section Bromwich

/-- **Complex inversion of the two-sided transform**: if `e^{-xu} f(u)` is integrable on `ℝ` and
`f` has bounded variation near `t` with one-sided limits `f(t+) = a`, `f(t-) = b`, then
`∫_{-T}^{T} e^{(x + 2πiξ)t} 𝓛_II f (x + 2πiξ) dξ → (a + b)/2` as `T → ∞`. GAPS 4.12,
Synopsis 4.12(i); Doetsch, Theorem 24.3, p. 157. -/
theorem tendsto_bromwich_twoSidedLaplace {f : ℝ → E} {x t : ℝ} {a b : E}
    (hf : Integrable (fun u ↦ Real.exp (-(x * u)) • f u))
    (hbv : ∃ ε > 0, BoundedVariationOn f (Icc (t - ε) (t + ε)))
    (ha : Tendsto f (𝓝[>] t) (𝓝 a)) (hb : Tendsto f (𝓝[<] t) (𝓝 b)) :
    Tendsto (fun T : ℝ ↦ ∫ ξ in -T..T, cexp ((x + 2 * π * ξ * I) * t) •
      twoSidedLaplace f (x + 2 * π * ξ * I)) atTop (𝓝 ((2 : ℂ)⁻¹ • (a + b))) := by
  -- BLOCKED: this is Fourier inversion of `ξ ↦ 𝓛_II f(x + 2πiξ)`. Mathlib and TauCeti have
  -- no Bromwich theorem, and an admitted SFIT Fourier inversion may not be cited.
  sorry

/-- **Complex inversion of the one-sided transform at a point `t > 0`**: if the Laplace integral
of `f` converges absolutely at the real point `x₀`, `x ≥ x₀`, and `f` has bounded variation near
`t > 0` with one-sided limits `a`, `b`, then
`∫_{-T}^{T} e^{(x + 2πiξ)t} 𝓛 f (x + 2πiξ) dξ → (a + b)/2`. GAPS 4.12, Synopsis 4.12(ii);
Doetsch, Theorem 24.4, pp. 157–158. -/
theorem LaplaceIntegrable.tendsto_bromwich_laplace {f : ℝ → E} {x₀ x t : ℝ} {a b : E}
    (hf : LaplaceIntegrable f x₀) (hx : x₀ ≤ x) (ht : 0 < t)
    (hbv : ∃ ε > 0, BoundedVariationOn f (Icc (t - ε) (t + ε)))
    (ha : Tendsto f (𝓝[>] t) (𝓝 a)) (hb : Tendsto f (𝓝[<] t) (𝓝 b)) :
    Tendsto (fun T : ℝ ↦ ∫ ξ in -T..T, cexp ((x + 2 * π * ξ * I) * t) •
      laplace f (x + 2 * π * ξ * I)) atTop (𝓝 ((2 : ℂ)⁻¹ • (a + b))) := by
  -- BLOCKED: reduces to `tendsto_bromwich_twoSidedLaplace`, which needs Fourier inversion.
  sorry

/-- **Complex inversion of the one-sided transform at `t = 0`**: under absolute convergence at
`x₀ ≤ x`, if `f` has bounded variation on some `(0, δ)` and `f(0+) = a`, the Bromwich integrals
at `t = 0` tend to `a / 2`. GAPS 4.12, Synopsis 4.12(ii); Doetsch, Theorem 24.4, p. 158. -/
theorem LaplaceIntegrable.tendsto_bromwich_laplace_zero {f : ℝ → E} {x₀ x : ℝ} {a : E}
    (hf : LaplaceIntegrable f x₀) (hx : x₀ ≤ x)
    (hbv : ∃ δ > 0, BoundedVariationOn f (Ioo 0 δ)) (ha : Tendsto f (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun T : ℝ ↦ ∫ ξ in -T..T, laplace f (x + 2 * π * ξ * I)) atTop
      (𝓝 ((2 : ℂ)⁻¹ • a)) := by
  -- BLOCKED: the endpoint case of Bromwich inversion; same missing Fourier inversion.
  sorry

/-- **Complex inversion of the one-sided transform at `t < 0`**: under absolute convergence at
`x₀ ≤ x`, the Bromwich integrals at `t < 0` tend to `0`. GAPS 4.12, Synopsis 4.12(ii); Doetsch,
Theorem 24.4, p. 158. -/
theorem LaplaceIntegrable.tendsto_bromwich_laplace_of_neg {f : ℝ → E} {x₀ x t : ℝ}
    (hf : LaplaceIntegrable f x₀) (hx : x₀ ≤ x) (ht : t < 0) :
    Tendsto (fun T : ℝ ↦ ∫ ξ in -T..T, cexp ((x + 2 * π * ξ * I) * t) •
      laplace f (x + 2 * π * ξ * I)) atTop (𝓝 0) := by
  -- BLOCKED: for `t < 0` the Bromwich integral is a Fourier inversion of an `L¹` function
  -- at a continuity point outside the support. That inversion is not available.
  sorry

/-- **Residue form of the inversion**: let `f` be continuous and locally of bounded variation on
`(0, ∞)` with Laplace integral absolutely convergent at `x₀`, and let `F` be holomorphic off a
finite set `Z`, equal to `𝓛 f` on `re s > x₀`, with `‖F(s)‖ ≤ M |s|^{-p}` for `|s| ≥ R`, `p > 0`.
Then for `t > 0`, `f(t) = ∑_{w ∈ Z} (2πi)⁻¹ ∮_{|u - w| = r} e^{tu} F(u) du`, the discs being
disjoint. The points of `Z` may be poles or essential singularities. GAPS 4.12,
Synopsis 4.12(iii); Schiff, Theorem 4.3 and Corollary 4.4, p. 157. -/
theorem eq_sum_circleIntegral_of_laplace {f : ℝ → ℂ} {F : ℂ → ℂ} {Z : Finset ℂ}
    {x₀ p M R r t : ℝ} (hfc : ContinuousOn f (Ioi 0))
    (hbv : LocallyBoundedVariationOn f (Ioi 0)) (hf : LaplaceIntegrable f x₀)
    (hF : DifferentiableOn ℂ F (↑Z)ᶜ) (hFL : ∀ s : ℂ, x₀ < s.re → F s = laplace f s)
    (hp : 0 < p) (hM : ∀ s : ℂ, R ≤ ‖s‖ → ‖F s‖ ≤ M * ‖s‖ ^ (-p)) (hr : 0 < r)
    (hZ : (Z : Set ℂ).PairwiseDisjoint fun w ↦ Metric.closedBall w r) (ht : 0 < t) :
    f t = ∑ w ∈ Z, (2 * π * I)⁻¹ * ∮ u in C(w, r), cexp (t * u) * F u := by
  -- BLOCKED: residue form of Bromwich inversion. It needs the missing contour integral
  -- and the decay hypothesis to move the line of integration.
  sorry

/-- **Integrated inversion**: if the Laplace integral of `f` converges at a real `x₀ ≥ 0` and
`x > x₀`, then `(2π)⁻¹ ∫_{-T}^{T} e^{(x + iy)t} 𝓛 f (x + iy) / (x + iy) dy` tends to `∫₀^t f` for
`t ≥ 0` and to `0` for `t < 0`. GAPS 4.12, Synopsis 4.13; Doetsch, Theorem 27.1, p. 179. -/
theorem LaplaceConvergent.tendsto_bromwich_div {f : ℝ → E} {x₀ x t : ℝ} (hx₀ : 0 ≤ x₀)
    (hf : LaplaceConvergent f x₀) (hx : x₀ < x) :
    Tendsto (fun T : ℝ ↦ (2 * π : ℂ)⁻¹ • ∫ y in -T..T, cexp ((x + y * I) * t) •
      ((x + y * I)⁻¹ • laplace f (x + y * I))) atTop
      (𝓝 (if 0 ≤ t then ∫ τ in (0 : ℝ)..t, f τ else 0)) := by
  -- BLOCKED: integrated Bromwich inversion. Same missing Fourier inversion, applied to
  -- the primitive of `f`.
  sorry

end Bromwich

section PostWidder

/-- **Post–Widder real inversion**: if the Laplace integral of `f` converges somewhere and
`t > 0` is a Lebesgue point of `f`, then `(-1)^k / k! (k/t)^{k+1} F^{(k)}(k/t) → f(t)` as
`k → ∞`, where `F(x) = 𝓛 f (x)` for real `x`. GAPS 4.15, Synopsis 4.15; ABHN, Theorem 1.7.7,
p. 42. -/
theorem LaplaceConvergent.tendsto_postWidder {f : ℝ → E} {s₀ : ℂ}
    (hf : LaplaceConvergent f s₀) {t : ℝ} (ht : 0 < t)
    (hleb : Tendsto (fun h : ℝ ↦ ⨍ u in Icc (t - h) (t + h), ‖f u - f t‖) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ ((-1) ^ k / k ! * (k / t) ^ (k + 1) : ℝ) •
      iteratedDeriv k (fun x : ℝ ↦ laplace f x) (k / t)) atTop (𝓝 (f t)) := by
  -- BLOCKED: Post–Widder inversion is not in Mathlib or TauCeti. `Basic/Widder.lean` only
  -- defines `widderNorm`, not this limit.
  sorry

/-- **Post–Widder real inversion almost everywhere**: if the Laplace integral of `f` converges
somewhere, the Post–Widder approximants converge to `f(t)` for a.e. `t > 0`. GAPS 4.15,
Synopsis 4.15; ABHN, Theorem 1.7.7, p. 42. -/
theorem LaplaceConvergent.ae_tendsto_postWidder {f : ℝ → E} {s₀ : ℂ}
    (hf : LaplaceConvergent f s₀) :
    ∀ᵐ t ∂(volume.restrict (Ioi 0)), Tendsto (fun k : ℕ ↦
      ((-1) ^ k / k ! * (k / t) ^ (k + 1) : ℝ) •
        iteratedDeriv k (fun x : ℝ ↦ laplace f x) (k / t)) atTop (𝓝 (f t)) := by
  -- BLOCKED: the almost-everywhere form of Post–Widder, from the pointwise form above.
  sorry

end PostWidder

end SFIT.Laplace
