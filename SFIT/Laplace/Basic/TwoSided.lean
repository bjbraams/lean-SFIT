/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Laplace.Basic.Defs

/-!
# The two-sided Laplace transform

The two-sided (bilateral) Laplace transform `𝓛_II f (s) = ∫_{-∞}^{∞} e^{-st} f(t) dt`, defined as
the sum of the one-sided transforms of the two halves: the positive half is `𝓛 f (s)` and the
negative half is `∫_{-∞}^0 e^{-st} f(t) dt = 𝓛 [t ↦ f(-t)] (-s)`. It converges when both halves
converge. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*,
Chapter 24, pp. 155–156, where it is written `𝔏_II`. Synopsis 4.11; `GAPS.md` entry 4.11 and
foundation F7.

## Main definitions

* `SFIT.Laplace.TwoSidedLaplaceConvergent f s`: both halves converge at `s`.
* `SFIT.Laplace.twoSidedLaplace f s`: the sum of the two halves; each divergent half contributes
  the junk value `0`.

## Main results

* `SFIT.Laplace.laplace_eq_twoSidedLaplace_indicator`: the one-sided transform is the two-sided
  transform of `f 1_{[0, ∞)}`, with no hypothesis.
-/

public noncomputable section

open MeasureTheory Filter Set Topology Complex

namespace SFIT.Laplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `TwoSidedLaplaceConvergent f s`: the two-sided Laplace integral `∫_{-∞}^{∞} e^{-st} f(t) dt`
converges at `s`, that is both `∫₀^∞ e^{-st} f(t) dt` and `∫₀^∞ e^{su} f(-u) du` converge as
improper integrals. GAPS 4.11, Synopsis 4.11; Doetsch, Chapter 24, p. 155. -/
@[expose] def TwoSidedLaplaceConvergent (f : ℝ → E) (s : ℂ) : Prop :=
  LaplaceConvergent f s ∧ LaplaceConvergent (fun t ↦ f (-t)) (-s)

/-- The defining property of `TwoSidedLaplaceConvergent`. GAPS 4.11, Synopsis 4.11. -/
theorem twoSidedLaplaceConvergent_iff {f : ℝ → E} {s : ℂ} :
    TwoSidedLaplaceConvergent f s ↔
      LaplaceConvergent f s ∧ LaplaceConvergent (fun t ↦ f (-t)) (-s) :=
  Iff.rfl

/-- The two-sided Laplace transform `𝓛_II f (s) = ∫_{-∞}^{∞} e^{-st} f(t) dt`, as the sum
`𝓛 f (s) + 𝓛 [t ↦ f(-t)] (-s)` of the two one-sided improper integrals. Junk value: a divergent
half contributes `0`. GAPS 4.11, Synopsis 4.11; Doetsch, Chapter 24, p. 155. -/
@[expose] def twoSidedLaplace (f : ℝ → E) (s : ℂ) : E :=
  laplace f s + laplace (fun t ↦ f (-t)) (-s)

/-- The defining formula of `twoSidedLaplace`. GAPS 4.11, Synopsis 4.11. -/
theorem twoSidedLaplace_def (f : ℝ → E) (s : ℂ) :
    twoSidedLaplace f s = laplace f s + laplace (fun t ↦ f (-t)) (-s) :=
  rfl

/-- The one-sided Laplace transform is the two-sided transform of `f 1_{[0, ∞)}`, at every `s`
and without hypotheses: both sides use the same junk value. GAPS 4.11, Synopsis 4.11(ii);
Doetsch, Chapter 24, p. 156. -/
theorem laplace_eq_twoSidedLaplace_indicator (f : ℝ → E) (s : ℂ) :
    laplace f s = twoSidedLaplace ((Ici 0).indicator f) s := by
  have h₁ : (Ici 0).indicator f =ᵐ[volume.restrict (Ioi 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    simp [indicator, ht.le]
  have h₂ : (fun t ↦ (Ici 0).indicator f (-t)) =ᵐ[volume.restrict (Ioi 0)] (0 : ℝ → E) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    simp [indicator, ht]
  rw [twoSidedLaplace, laplace_congr_ae h₁, laplace_congr_ae h₂, laplace_zero, add_zero]

end SFIT.Laplace
