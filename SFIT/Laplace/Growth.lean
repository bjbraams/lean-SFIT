/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Laplace.Basic
public import DLMFMathlib.Analysis.Asymptotics.WatsonSector
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Behaviour of the Laplace transform as `|s| → ∞`

A convergent Laplace transform tends to `0` as `s → ∞` in every sector `|arg (s - z₀)| ≤
arccos δ`, an absolutely convergent one also in a closed right half-plane, and it is `o(|im s|)`
uniformly in `re s ≥ re s₀ + ε`; consequently no nonzero polynomial is a Laplace transform.
Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*,
Theorem 23.2 with its Supplement, p. 141, Theorems 23.6 and 23.7, pp. 145–146, and Theorem 23.8,
p. 147. Synopsis 4.6; `GAPS.md` entry 4.6. The sector filter is lean-DLMF's
`Asymptotics.sectorAtTop`.

## Main results

All admitted: `SFIT.Laplace.LaplaceConvergent.tendsto_laplace_sector`,
`SFIT.Laplace.LaplaceIntegrable.tendsto_laplace_halfPlane`,
`SFIT.Laplace.LaplaceConvergent.norm_laplace_le_mul_abs_im`,
`SFIT.Laplace.LaplaceConvergent.eq_zero_of_laplace_eq_eval`.
-/

public noncomputable section

open MeasureTheory Filter Set Topology Complex

namespace SFIT.Laplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Decay in sectors** (Doetsch, Theorem 23.2 with its Supplement, p. 141): if the Laplace
integral of `f` converges somewhere, then `𝓛 f (s) → 0` as `s → ∞` with
`δ |s - z₀| ≤ re (s - z₀)`, for every vertex `z₀` and `δ > 0` (for `δ > 1` the filter is
trivial). Synopsis 4.6(i). -/
theorem LaplaceConvergent.tendsto_laplace_sector {f : ℝ → E} {s₀ : ℂ}
    (hf : LaplaceConvergent f s₀) (z₀ : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (laplace f) (map (· + z₀) (Asymptotics.sectorAtTop δ)) (𝓝 0) := by
  sorry

/-- **Decay in a half-plane** (Doetsch, Theorems 23.6 and 23.7, pp. 145–146): if the Laplace
integral of `f` converges absolutely at the real point `x₀`, then `𝓛 f (s) → 0` as `|s| → ∞` in
`re s ≥ x₀`. Synopsis 4.6(ii). -/
theorem LaplaceIntegrable.tendsto_laplace_halfPlane {f : ℝ → E} {x₀ : ℝ}
    (hf : LaplaceIntegrable f x₀) :
    Tendsto (laplace f) (comap (‖·‖) atTop ⊓ 𝓟 {s : ℂ | x₀ ≤ s.re}) (𝓝 0) := by
  sorry

/-- **Growth on vertical lines** (Doetsch, Theorem 23.8, p. 147): if the Laplace integral of `f`
converges at `s₀`, then `𝓛 f (x + iy) = o(|y|)` as `|y| → ∞`, uniformly in
`x ≥ re s₀ + ε`, for every `ε > 0`. Synopsis 4.6(iii). -/
theorem LaplaceConvergent.norm_laplace_le_mul_abs_im {f : ℝ → E} {s₀ : ℂ}
    (hf : LaplaceConvergent f s₀) {ε : ℝ} (hε : 0 < ε) {η : ℝ} (hη : 0 < η) :
    ∃ Y, ∀ s : ℂ, s₀.re + ε ≤ s.re → Y ≤ |s.im| → ‖laplace f s‖ ≤ η * |s.im| := by
  sorry

/-- **No polynomial is a Laplace transform** (Doetsch, Theorem 23.2, p. 141): if the Laplace
transform of `f` agrees with a polynomial on a right half-plane, the polynomial is `0`.
Synopsis 4.6(iv). -/
theorem LaplaceConvergent.eq_zero_of_laplace_eq_eval {f : ℝ → ℂ} {s₀ : ℂ}
    (hf : LaplaceConvergent f s₀) {p : Polynomial ℂ} {x₁ : ℝ}
    (hp : ∀ s : ℂ, x₁ < s.re → laplace f s = p.eval s) : p = 0 := by
  sorry

end SFIT.Laplace
