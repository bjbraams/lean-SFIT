/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# Sector filters for Abelian theorems

Abelian theorems for the Laplace transform let `s → ∞` or `s → 0` within a closed sector
`|arg s| ≤ arccos δ`, `0 < δ ≤ 1`, written `δ |s| ≤ re s`. The filter `s → ∞` in the sector is
lean-DLMF's `Asymptotics.sectorAtTop δ` (`DLMFMathlib/Analysis/Asymptotics/WatsonSector.lean`),
used here directly; this file adds the filter `s → 0` in the sector. Doetsch, *Introduction to
the Theory and Application of the Laplace Transformation*, Theorems 33.3 and 34.1, pp. 226 and
231. Synopsis 4.6, 5.1 and 5.4; `GAPS.md` §4, "Definitions needed", and foundation F6.

## Main definitions

* `SFIT.Laplace.sectorNhdsZero δ`: the filter `s → 0`, `s ≠ 0`, within `δ |s| ≤ re s`.
-/

public noncomputable section

open Filter Set Topology

namespace SFIT.Laplace

/-- The filter `s → 0`, `s ≠ 0`, within the closed sector `δ |s| ≤ re s`; for `0 < δ ≤ 1` this is
the sector `|arg s| ≤ arccos δ`. Companion of lean-DLMF's `Asymptotics.sectorAtTop δ`. GAPS 5.4,
Synopsis 5.4. -/
@[expose] def sectorNhdsZero (δ : ℝ) : Filter ℂ :=
  𝓝[{z : ℂ | δ * ‖z‖ ≤ z.re} \ {0}] 0

/-- The defining formula of `sectorNhdsZero`. GAPS 5.4, Synopsis 5.4. -/
theorem sectorNhdsZero_def (δ : ℝ) :
    sectorNhdsZero δ = 𝓝[{z : ℂ | δ * ‖z‖ ≤ z.re} \ {0}] 0 :=
  rfl

/-- The positive real axis approaches `0` inside every sector with `δ ≤ 1`. GAPS 5.4,
Synopsis 5.4. -/
theorem tendsto_ofReal_nhdsGT_sectorNhdsZero {δ : ℝ} (hδ : δ ≤ 1) :
    Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] 0) (sectorNhdsZero δ) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact (Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    refine ⟨?_, by simpa using hx.ne'⟩
    simp only [mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx,
      Complex.ofReal_re]
    exact mul_le_of_le_one_left hx.le hδ

end SFIT.Laplace
