/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Laplace.Basic.Abscissa
public import DLMF.AlgebraicAnalytic.Transforms.Basic

/-!
# Bridges from the improper Laplace transform to lean-DLMF

lean-DLMF defines the Laplace transform as a Bochner integral,
`DLMF.AlgebraicAnalytic.laplaceTransform f s = ∫ t in Ioi 0, cexp (-s * t) * f t` (DLMF 1.14.17),
with junk value `0` where the integrand is not integrable, and the growth condition
`DLMF.AlgebraicAnalytic.IsOfExponentialGrowth f α` (DLMF 1.14.18). The two transforms agree
where the Laplace integral converges absolutely. At points of conditional convergence the
Bochner integral is zero even when the improper integral is nonzero. Synopsis 4.1 and 4.3,
`GAPS.md` §4, "Definitions needed", and foundation F2.

## Main results

* `SFIT.Laplace.LaplaceIntegrable.laplace_eq_laplaceTransform`: agreement under absolute
  convergence.
* `SFIT.Laplace.isOfExponentialGrowth_of_expGrowthBound_lt`: an exponential growth bound
  `ω(f) < α` gives lean-DLMF's `IsOfExponentialGrowth f α`.
* `SFIT.Laplace.expGrowthBound_le_of_isOfExponentialGrowth`: and conversely `ω(f) ≤ α`.
-/

public noncomputable section

open MeasureTheory Filter Set Topology Complex

namespace SFIT.Laplace

/-- Under absolute convergence, `laplace` agrees with lean-DLMF's Bochner Laplace transform
`DLMF.AlgebraicAnalytic.laplaceTransform` (DLMF 1.14.17). GAPS 4.1, Synopsis 4.1. -/
theorem LaplaceIntegrable.laplace_eq_laplaceTransform {f : ℝ → ℂ} {s : ℂ}
    (h : LaplaceIntegrable f s) :
    laplace f s = DLMF.AlgebraicAnalytic.laplaceTransform f s := by
  rw [h.laplace_eq_integral, DLMF.AlgebraicAnalytic.laplaceTransform_def]
  simp [neg_mul, smul_eq_mul]

/-- An exponential growth bound `ω(f) < α` on `[0, ∞)` gives lean-DLMF's
`IsOfExponentialGrowth f α` (DLMF 1.14.18). GAPS 4.3, Synopsis 4.3. -/
theorem isOfExponentialGrowth_of_expGrowthBound_lt {f : ℝ → ℂ} {α : ℝ}
    (h : expGrowthBound f < α) : DLMF.AlgebraicAnalytic.IsOfExponentialGrowth f α := by
  obtain ⟨ω, hωα, C, hC⟩ := exists_bound_of_expGrowthBound_lt h
  have hωα' : ω ≤ α := (EReal.coe_lt_coe_iff.1 hωα).le
  refine (DLMF.AlgebraicAnalytic.isOfExponentialGrowth_iff f α).2 ⟨max C 0, fun t ht ↦ ?_⟩
  calc ‖f t‖ ≤ C * Real.exp (ω * t) := hC t ht
    _ ≤ max C 0 * Real.exp (ω * t) := by gcongr; exact le_max_left _ _
    _ ≤ max C 0 * Real.exp (α * t) := by gcongr

/-- lean-DLMF's `IsOfExponentialGrowth f α` gives the exponential growth bound `ω(f) ≤ α`.
GAPS 4.3, Synopsis 4.3. -/
theorem expGrowthBound_le_of_isOfExponentialGrowth {f : ℝ → ℂ} {α : ℝ}
    (h : DLMF.AlgebraicAnalytic.IsOfExponentialGrowth f α) : expGrowthBound f ≤ α := by
  obtain ⟨M, hM⟩ := (DLMF.AlgebraicAnalytic.isOfExponentialGrowth_iff f α).1 h
  exact expGrowthBound_le hM

end SFIT.Laplace
