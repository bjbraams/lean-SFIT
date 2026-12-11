/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Laplace.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Integration and differentiation of the original

(a) If the Laplace integral of `f` converges at a real `x₀ > 0`, the primitive `Φ(t) = ∫₀^t f`
has Laplace transform `𝓛 f / s` at `x₀` and, absolutely, on `re s > x₀`, and `Φ = o(e^{x₀ t})`.
(b) For a chain `f = f₀, f₁, …, f_n` of locally absolutely continuous functions on `(0, ∞)` with
`f_k' = f_{k+1}` a.e. and `𝓛 f_n` convergent at a real `x₀ > 0`, the limits `c_k = f_k(0+)`
exist and `𝓛 f_n (s) = s^n 𝓛 f (s) - ∑_{k<n} s^{n-1-k} c_k`. Doetsch, *Introduction to the Theory
and Application of the Laplace Transformation*, Theorem 8.1, pp. 36–37, Theorems 9.1 and 9.2,
pp. 40–41, and Theorem 9.3 with its Addendum, pp. 42–43. Synopsis 4.9; `GAPS.md` entry 4.9.

## Main results

All admitted: `SFIT.Laplace.LaplaceConvergent.hasLaplace_primitive`,
`SFIT.Laplace.LaplaceConvergent.isLittleO_primitive`,
`SFIT.Laplace.LaplaceConvergent.laplaceIntegrable_primitive_of_lt`,
`SFIT.Laplace.LaplaceConvergent.laplace_primitive_of_lt`,
`SFIT.Laplace.laplace_iteratedDeriv_sub`.

The restriction `x₀ > 0` in (a) cannot be dropped: for `f = 1_{[0, 1]}` and `x₀ = 0` the
primitive tends to `1` and its Laplace integral diverges at `0`.
-/

public noncomputable section

open MeasureTheory Filter Set Topology Complex Asymptotics

namespace SFIT.Laplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

section Primitive

variable {f : ℝ → E} {x₀ : ℝ}

/-- **Laplace transform of the primitive at the point of convergence** (Doetsch, Theorem 8.1,
p. 36): if the Laplace integral of `f` converges at a real `x₀ > 0`, that of `Φ(t) = ∫₀^t f`
converges at `x₀` to `𝓛 f (x₀) / x₀`. Synopsis 4.9(a). -/
theorem LaplaceConvergent.hasLaplace_primitive (hx₀ : 0 < x₀) (hf : LaplaceConvergent f x₀) :
    HasLaplace (fun t ↦ ∫ τ in (0 : ℝ)..t, f τ) x₀ ((x₀⁻¹ : ℂ) • laplace f x₀) := by
  sorry

/-- **Growth of the primitive** (Doetsch, Theorem 8.1, p. 37): if the Laplace integral of `f`
converges at a real `x₀ > 0`, then `∫₀^t f = o(e^{x₀ t})` as `t → ∞`. Synopsis 4.9(a). -/
theorem LaplaceConvergent.isLittleO_primitive (hx₀ : 0 < x₀) (hf : LaplaceConvergent f x₀) :
    (fun t ↦ ∫ τ in (0 : ℝ)..t, f τ) =o[atTop] (fun t ↦ Real.exp (x₀ * t)) := by
  sorry

/-- If the Laplace integral of `f` converges at a real `x₀ > 0`, that of its primitive converges
absolutely on `re s > x₀` (Doetsch, Theorem 8.1, p. 37). Synopsis 4.9(a). -/
theorem LaplaceConvergent.laplaceIntegrable_primitive_of_lt (hx₀ : 0 < x₀)
    (hf : LaplaceConvergent f x₀) {s : ℂ} (hs : x₀ < s.re) :
    LaplaceIntegrable (fun t ↦ ∫ τ in (0 : ℝ)..t, f τ) s := by
  sorry

/-- **Integration rule** (Doetsch, Theorem 8.1, p. 37): if the Laplace integral of `f` converges
at a real `x₀ > 0`, then `𝓛 [∫₀^t f] (s) = 𝓛 f (s) / s` for `re s > x₀`. Synopsis 4.9(a). -/
theorem LaplaceConvergent.laplace_primitive_of_lt (hx₀ : 0 < x₀)
    (hf : LaplaceConvergent f x₀) {s : ℂ} (hs : x₀ < s.re) :
    laplace (fun t ↦ ∫ τ in (0 : ℝ)..t, f τ) s = s⁻¹ • laplace f s := by
  sorry

end Primitive

/-- **Differentiation rule** (Doetsch, Theorems 9.1–9.3, pp. 40–43): let `n ≥ 0` and
`g 0, …, g n` with `g k` absolutely continuous on every `[δ, T]`, `0 < δ`, `g k' = g (k + 1)` a.e.
on `(0, ∞)` for `k < n`, and the Laplace integral of `g n` convergent at a real `x₀ > 0`. Then the
limits `c k = g k (0+)` exist for `k < n`, the Laplace integral of `g 0` converges at `x₀`, and
`𝓛 (g n) (s) = s^n 𝓛 (g 0) (s) - ∑_{k<n} s^{n-1-k} c k` at `s = x₀` and for `re s > x₀`. Local
absolute continuity is Doetsch's generalized derivative of Theorem 9.2. Synopsis 4.9(b). -/
theorem laplace_iteratedDeriv_sub {n : ℕ} {g : ℕ → ℝ → E} {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hac : ∀ k < n, ∀ δ T : ℝ, 0 < δ → AbsolutelyContinuousOnInterval (g k) δ T)
    (hd : ∀ k < n, ∀ᵐ t ∂(volume.restrict (Ioi 0)), HasDerivAt (g k) (g (k + 1) t) t)
    (hn : LaplaceConvergent (g n) x₀) :
    ∃ c : ℕ → E, (∀ k < n, Tendsto (g k) (𝓝[>] 0) (𝓝 (c k))) ∧
      LaplaceConvergent (g 0) x₀ ∧ ∀ s : ℂ, (s = x₀ ∨ x₀ < s.re) →
        laplace (g n) s = s ^ n • laplace (g 0) s -
          ∑ k ∈ Finset.range n, s ^ (n - 1 - k) • c k := by
  sorry

end SFIT.Laplace
