/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Laplace.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The half-plane of convergence: examples and the growth of the primitive

The foundational layer (`SFIT.Laplace.Basic.Primitive`, `SFIT.Laplace.Basic.Abscissa`) proves the
primitive representation and the half-planes of convergence and of absolute convergence
(synopsis 4.1(i)–(iii)). This file adds the examples of synopsis 4.1(iv) and the
characterization of the abscissa of convergence by the growth of the primitive (synopsis 4.3).

## Main results

* `SFIT.Laplace.laplaceIntegrable_inv_one_add_sq_mul_I`: `(1 + t²)⁻¹` converges absolutely on
  the whole line `re s = 0`.
* `SFIT.Laplace.laplaceAbscissaOfConv_inv_one_add`,
  `SFIT.Laplace.not_laplaceConvergent_inv_one_add_zero`,
  `SFIT.Laplace.laplaceConvergent_inv_one_add_mul_I` (admitted): `(1 + t)⁻¹` has `σ_c = 0`,
  diverges at `0` and converges at `iy`, `y ≠ 0`.
* `SFIT.Laplace.exists_laplaceAbscissaOfConv_eq_bot_of_abscissaOfAbsConv_eq_top` (admitted):
  Doetsch's function converging everywhere and absolutely nowhere.
* `SFIT.Laplace.laplaceAbscissaOfConv_eq_expGrowthBound` (admitted): `σ_c(f) = ω(Φ - Φ_∞)`.
-/

public noncomputable section

open MeasureTheory Filter Set Topology Complex

namespace SFIT.Laplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

section Examples

/-- `(1 + t²)⁻¹` has an absolutely convergent Laplace integral at every point `iy` of the
imaginary axis (Doetsch, Theorem 3.5 and the examples, p. 17). Synopsis 4.1(iv). -/
theorem laplaceIntegrable_inv_one_add_sq_mul_I (y : ℝ) :
    LaplaceIntegrable (fun t : ℝ ↦ ((1 + t ^ 2 : ℝ) : ℂ)⁻¹) (y * I) := by
  rw [laplaceIntegrable_iff_integrableOn_norm]
  refine ⟨(Measurable.aestronglyMeasurable (by fun_prop)), ?_⟩
  refine (integrable_inv_one_add_sq.integrableOn).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  have : 0 < 1 + t ^ 2 := by positivity
  simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, zero_mul,
    neg_zero, Real.exp_zero, one_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg this.le]

/-- `(1 + t)⁻¹` has abscissa of convergence `0` (Doetsch, Theorem 3.5 and the examples, p. 17;
ABHN, Example 1.4.2, p. 28). Synopsis 4.1(iv). -/
theorem laplaceAbscissaOfConv_inv_one_add :
    laplaceAbscissaOfConv (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ)⁻¹) = 0 := by
  sorry

/-- The Laplace integral of `(1 + t)⁻¹` diverges at `s = 0` (Doetsch, p. 17). Synopsis
4.1(iv). -/
theorem not_laplaceConvergent_inv_one_add_zero :
    ¬ LaplaceConvergent (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ)⁻¹) 0 := by
  sorry

/-- The Laplace integral of `(1 + t)⁻¹` converges, conditionally, at every point `iy`, `y ≠ 0`,
of the line of convergence (Doetsch, p. 17). Synopsis 4.1(iv). -/
theorem laplaceConvergent_inv_one_add_mul_I {y : ℝ} (hy : y ≠ 0) :
    LaplaceConvergent (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ)⁻¹) (y * I) := by
  sorry

/-- **Doetsch's example**: there is a function whose Laplace integral converges everywhere
(`σ_c = -∞`) and converges absolutely nowhere (`σ_a = +∞`); for instance
`f(t) = (-1)^n exp(e^t / 2)` on `[log log n, log log (n + 1))`, `n ≥ 3`, and `f = 0` on
`[0, log log 3)` (Doetsch, p. 18). Synopsis 4.1(iv). -/
theorem exists_laplaceAbscissaOfConv_eq_bot_of_abscissaOfAbsConv_eq_top :
    ∃ f : ℝ → ℂ, laplaceAbscissaOfConv f = ⊥ ∧ laplaceAbscissaOfAbsConv f = ⊤ := by
  sorry

end Examples

section Growth

/-- **Abscissa of convergence and growth of the primitive** (ABHN, Theorem 1.4.3, p. 29): for
`f` locally integrable on `[0, ∞)` with primitive `Φ(t) = ∫₀^t f`, `σ_c(f) = ω(Φ - Φ_∞)`, where
`Φ_∞ = lim_{t → ∞} Φ(t)`. When the limit does not exist the junk value of `limUnder` is
harmless: then `ω(Φ) ≥ 0` and `ω(Φ - c) = ω(Φ)` for every constant `c`. Synopsis 4.3. -/
theorem laplaceAbscissaOfConv_eq_expGrowthBound {f : ℝ → E}
    (hf : LocallyIntegrableOn f (Ici 0)) :
    laplaceAbscissaOfConv f = expGrowthBound (fun t ↦ (∫ τ in (0 : ℝ)..t, f τ) -
      limUnder atTop (fun T : ℝ ↦ ∫ τ in (0 : ℝ)..T, f τ)) := by
  sorry

end Growth

end SFIT.Laplace
