/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Laplace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Laplace transforms of bounded functions (Widder's theorem)

A smooth function `r` on `(0, ∞)` is the Laplace transform of a bounded function exactly when its
Widder norm `‖r‖_W = sup x^{k+1} ‖r^{(k)}(x)‖ / k!` is finite, and then `‖f‖_∞ = ‖r‖_W`; for
Banach-space-valued `r`, finiteness of the Widder norm characterizes the Laplace–Stieltjes
transforms `r(x) = x 𝓛 Φ (x)` of Lipschitz functions `Φ` with `Φ(0) = 0`. ABHN, the definition of
`‖·‖_W` in §2.2, p. 68, Theorem 2.2.1, p. 69, and Theorem 2.2.3, p. 72. Synopsis 5.9; `GAPS.md`
entry 5.9. The `L^∞` characterization for `E` exactly when `E` has the Radon–Nikodym property is
not stated.

## Main results

All admitted: `SFIT.Laplace.exists_laplace_eq_iff_widderNorm_lt_top`,
`SFIT.Laplace.eLpNorm_top_eq_widderNorm`,
`SFIT.Laplace.widderNorm_lt_top_iff_exists_lipschitzWith`.
-/

public noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped ENNReal NNReal ContDiff

namespace SFIT.Laplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Widder's theorem** (ABHN, Theorem 2.2.3, p. 72): a function `r` smooth on `(0, ∞)` agrees
on `(0, ∞)` with the Laplace transform of some essentially bounded `f` on `(0, ∞)` if and only if
its Widder norm is finite. Synopsis 5.9(i). GAPS 5.9. -/
theorem exists_laplace_eq_iff_widderNorm_lt_top {r : ℝ → ℂ}
    (hr : ContDiffOn ℝ ∞ r (Ioi 0)) :
    (∃ f : ℝ → ℂ, MemLp f ∞ (volume.restrict (Ioi 0)) ∧
      ∀ x : ℝ, 0 < x → laplace f x = r x) ↔ widderNorm r < ⊤ := by
  -- BLOCKED: Post–Widder inversion is missing. `SFIT.Laplace.Basic.Widder` only defines
  -- `widderNorm` and its elementary comparison with `‖·‖_∞`.
  sorry

/-- **Widder's norm identity** (ABHN, Theorem 2.2.3, p. 72): for `f` essentially bounded on
`(0, ∞)`, `‖f‖_∞ = ‖𝓛 f‖_W`. Synopsis 5.9(i). GAPS 5.9. -/
theorem eLpNorm_top_eq_widderNorm {f : ℝ → ℂ}
    (hf : MemLp f ∞ (volume.restrict (Ioi 0))) :
    eLpNorm f ∞ (volume.restrict (Ioi 0)) = widderNorm (fun x : ℝ ↦ laplace f x) := by
  -- BLOCKED: the identity `‖f‖_∞ = ‖𝓛 f‖_W` needs Post–Widder inversion, which is not in SFIT.
  sorry

/-- **Widder's theorem for Laplace–Stieltjes transforms** (ABHN, Theorem 2.2.1, p. 69): for `r`
smooth on `(0, ∞)` with values in a Banach space, `‖r‖_W < ∞` if and only if
`r(x) = x 𝓛 Φ (x)` on `(0, ∞)` for a Lipschitz `Φ` with `Φ(0) = 0`. Synopsis 5.9(ii). GAPS 5.9. -/
theorem widderNorm_lt_top_iff_exists_lipschitzWith {r : ℝ → E}
    (hr : ContDiffOn ℝ ∞ r (Ioi 0)) :
    widderNorm r < ⊤ ↔ ∃ (Φ : ℝ → E) (K : ℝ≥0), LipschitzWith K Φ ∧ Φ 0 = 0 ∧
      ∀ x : ℝ, 0 < x → r x = (x : ℂ) • laplace Φ x := by
  -- BLOCKED: the Lipschitz representation of a finite Widder norm needs Post–Widder inversion.
  sorry

end SFIT.Laplace
