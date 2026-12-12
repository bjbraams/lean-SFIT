/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.IndexTransforms.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Existence, smoothness and decay of the Kontorovich–Lebedev transform

GAPS entry 11.2; synopsis 11.2. Source: Yakubovich, Lemmas 2.1–2.3 and (2.11), pp. 40–42.

For `ν < 1`, `1 ≤ p < ∞` and `f ∈ L_{ν,p}` (`MemLp f (ENNReal.ofReal p) (powerMeasure (ν p - 1))`),
`𝓚f` converges absolutely, decays like `e^{-δ|τ|}` for every `0 ≤ δ < π/2`, and is smooth. If
only `∫₀^∞ ‖f‖ K_0 dx < ∞`, `𝓚f` is continuous and bounded by that integral. The case `p = ∞`
(`x^ν f ∈ L^∞`) is not stated separately.

## Main results

* `SFIT.IndexTransforms.norm_kontorovichLebedev_le_integral`,
  `continuous_kontorovichLebedev` (proved).
* `SFIT.IndexTransforms.integrableOn_kontorovichLebedev_integrand`,
  `norm_kontorovichLebedev_le`, `contDiff_kontorovichLebedev`,
  `memLp_kontorovichLebedev` (admitted).
-/

public section

open MeasureTheory Set Filter
open scoped Real ENNReal ContDiff

namespace SFIT.IndexTransforms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Bound by the `K_0`-weighted norm**: if `x ↦ K_0(x) ‖f x‖` is integrable on `(0, ∞)`, then for
every real `τ`, `‖𝓚f(τ)‖ ≤ ∫₀^∞ K_0(x) ‖f(x)‖ dx`. GAPS 11.2, Synopsis 11.2; Yakubovich, Lemma 2.1,
p. 40. -/
theorem norm_kontorovichLebedev_le_integral {f : ℝ → E} (τ : ℝ)
    (hf : IntegrableOn (fun x => besselKIndex 0 x * ‖f x‖) (Ioi 0)) :
    ‖kontorovichLebedev f τ‖ ≤ ∫ x in Ioi 0, besselKIndex 0 x * ‖f x‖ := by
  rw [kontorovichLebedev_def]
  refine norm_integral_le_of_norm_le hf ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_besselKIndex_le τ hx) (norm_nonneg _)

/-- **Absolute convergence on `L_{ν,p}`**: for `ν < 1`, `1 ≤ p < ∞` and `f ∈ L_{ν,p}`, the integrand
of `𝓚f(τ)` is integrable. GAPS 11.2, Synopsis 11.2; Yakubovich, Lemma 2.1, p. 40. -/
theorem integrableOn_kontorovichLebedev_integrand {ν p : ℝ} (hν : ν < 1) (hp : 1 ≤ p)
    {f : ℝ → E} (hf : MemLp f (ENNReal.ofReal p) (powerMeasure (ν * p - 1))) (τ : ℝ) :
    IntegrableOn (fun x => besselKIndex τ x • f x) (Ioi 0) := by
  -- BLOCKED: weighted integrability of K_0
  sorry

/-- **Exponential decay on `L_{ν,p}`**: for `ν < 1`, `1 ≤ p < ∞` and `0 ≤ δ < π/2` there is `C` with
`‖𝓚f(τ)‖ ≤ C e^{-δ|τ|} ‖f‖_{ν,p}` for all `f ∈ L_{ν,p}` and real `τ`. GAPS 11.2, Synopsis 11.2;
Yakubovich, Lemma 2.3 and (2.11), pp. 41–42. -/
theorem norm_kontorovichLebedev_le {ν p : ℝ} (hν : ν < 1) (hp : 1 ≤ p) {δ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ : δ < π / 2) :
    ∃ C, ∀ (f : ℝ → E), MemLp f (ENNReal.ofReal p) (powerMeasure (ν * p - 1)) → ∀ τ,
      ‖kontorovichLebedev f τ‖ ≤
        C * Real.exp (-(δ * |τ|)) *
          (eLpNorm f (ENNReal.ofReal p) (powerMeasure (ν * p - 1))).toReal := by
  -- BLOCKED: weighted integrability of K_0
  sorry

/-- **Smoothness**: for `ν < 1`, `1 ≤ p < ∞` and `f ∈ L_{ν,p}`, `𝓚f` is `C^∞` on `ℝ`. GAPS 11.2,
Synopsis 11.2; Yakubovich, Lemma 2.2, p. 41. -/
theorem contDiff_kontorovichLebedev [CompleteSpace E] {ν p : ℝ} (hν : ν < 1) (hp : 1 ≤ p)
    {f : ℝ → E} (hf : MemLp f (ENNReal.ofReal p) (powerMeasure (ν * p - 1))) :
    ContDiff ℝ ∞ (kontorovichLebedev f) := by
  -- BLOCKED: weighted integrability of K_0
  sorry

/-- **Integrability of the transform**: for `ν < 1`, `1 ≤ p < ∞`, `f ∈ L_{ν,p}` and `1 ≤ r ≤ ∞`,
`𝓚f ∈ L^r(0, ∞)`. GAPS 11.2, Synopsis 11.2; Yakubovich, Lemma 2.3, p. 41. -/
theorem memLp_kontorovichLebedev {ν p : ℝ} (hν : ν < 1) (hp : 1 ≤ p) {f : ℝ → E}
    (hf : MemLp f (ENNReal.ofReal p) (powerMeasure (ν * p - 1))) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    MemLp (kontorovichLebedev f) r (volume.restrict (Ioi 0)) := by
  -- BLOCKED: weighted integrability of K_0
  sorry

/-- **Continuity under the `K_0` condition**: if `x ↦ K_0(x) ‖f x‖` is integrable on `(0, ∞)` and
`f` is a.e. strongly measurable there, then `𝓚f` is continuous on `ℝ`. GAPS 11.2, Synopsis 11.2;
Yakubovich, Lemma 2.1, p. 40. -/
theorem continuous_kontorovichLebedev {f : ℝ → E}
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf : IntegrableOn (fun x => besselKIndex 0 x * ‖f x‖) (Ioi 0)) :
    Continuous (kontorovichLebedev f) := by
  refine continuous_of_dominated (fun τ =>
      ((continuousOn_besselKIndex τ).aestronglyMeasurable measurableSet_Ioi).smul hfm)
    (fun τ => ?_) hf ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_besselKIndex_le τ hx) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (continuous_besselKIndex hx).smul continuous_const

end SFIT.IndexTransforms
