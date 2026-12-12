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

GAPS entry 11.2; synopsis 11.2. Source: Yakubovich, Lemma 2.1 and Theorem 2.1, pp. 40–43.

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

/-- **Bound by the `K_0`-weighted norm** (GAPS 11.2; synopsis 11.2; Yakubovich (2.4), p. 41):
if `x ↦ K_0(x) ‖f x‖` is integrable on `(0, ∞)`, then for every real `τ`,
`‖𝓚f(τ)‖ ≤ ∫₀^∞ K_0(x) ‖f(x)‖ dx`. -/
theorem norm_kontorovichLebedev_le_integral {f : ℝ → E} (τ : ℝ)
    (hf : IntegrableOn (fun x => besselKIndex 0 x * ‖f x‖) (Ioi 0)) :
    ‖kontorovichLebedev f τ‖ ≤ ∫ x in Ioi 0, besselKIndex 0 x * ‖f x‖ := by
  rw [kontorovichLebedev_def]
  refine norm_integral_le_of_norm_le hf ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_besselKIndex_le τ hx) (norm_nonneg _)

/-- **Absolute convergence on `L_{ν,p}`** (GAPS 11.2; synopsis 11.2; Yakubovich, Lemma 2.1,
p. 40): for `ν < 1`, `1 ≤ p < ∞` and `f ∈ L_{ν,p}`, the integrand of `𝓚f(τ)` is integrable. -/
theorem integrableOn_kontorovichLebedev_integrand {ν p : ℝ} (hν : ν < 1) (hp : 1 ≤ p)
    {f : ℝ → E} (hf : MemLp f (ENNReal.ofReal p) (powerMeasure (ν * p - 1))) (τ : ℝ) :
    IntegrableOn (fun x => besselKIndex τ x • f x) (Ioi 0) := by
  -- BLOCKED: weighted integrability of K_0
  sorry

/-- **Exponential decay on `L_{ν,p}`** (GAPS 11.2; synopsis 11.2; Yakubovich (2.5), p. 41): for
`ν < 1`, `1 ≤ p < ∞` and `0 ≤ δ < π/2` there is `C` with
`‖𝓚f(τ)‖ ≤ C e^{-δ|τ|} ‖f‖_{ν,p}` for all `f ∈ L_{ν,p}` and real `τ`. -/
theorem norm_kontorovichLebedev_le {ν p : ℝ} (hν : ν < 1) (hp : 1 ≤ p) {δ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ : δ < π / 2) :
    ∃ C, ∀ (f : ℝ → E), MemLp f (ENNReal.ofReal p) (powerMeasure (ν * p - 1)) → ∀ τ,
      ‖kontorovichLebedev f τ‖ ≤
        C * Real.exp (-(δ * |τ|)) *
          (eLpNorm f (ENNReal.ofReal p) (powerMeasure (ν * p - 1))).toReal := by
  -- BLOCKED: weighted integrability of K_0
  sorry

/-- **Smoothness** (GAPS 11.2; synopsis 11.2; Yakubovich, Theorem 2.1, p. 42): for `ν < 1`,
`1 ≤ p < ∞` and `f ∈ L_{ν,p}`, `𝓚f` is `C^∞` on `ℝ`. -/
theorem contDiff_kontorovichLebedev [CompleteSpace E] {ν p : ℝ} (hν : ν < 1) (hp : 1 ≤ p)
    {f : ℝ → E} (hf : MemLp f (ENNReal.ofReal p) (powerMeasure (ν * p - 1))) :
    ContDiff ℝ ∞ (kontorovichLebedev f) := by
  -- BLOCKED: weighted integrability of K_0
  sorry

/-- **Integrability of the transform** (GAPS 11.2; synopsis 11.2; Yakubovich, Theorem 2.1,
p. 42): for `ν < 1`, `1 ≤ p < ∞`, `f ∈ L_{ν,p}` and `1 ≤ r ≤ ∞`, `𝓚f ∈ L^r(0, ∞)`. -/
theorem memLp_kontorovichLebedev {ν p : ℝ} (hν : ν < 1) (hp : 1 ≤ p) {f : ℝ → E}
    (hf : MemLp f (ENNReal.ofReal p) (powerMeasure (ν * p - 1))) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    MemLp (kontorovichLebedev f) r (volume.restrict (Ioi 0)) := by
  -- BLOCKED: weighted integrability of K_0
  sorry

/-- GAPS 11.2. For `x > 0`, `τ ↦ K_{iτ}(x)` is continuous. Synopsis 11.2. -/
theorem continuous_besselKIndex {x : ℝ} (hx : 0 < x) :
    Continuous fun τ : ℝ => besselKIndex τ x := by
  let F : ℝ → ℝ → ℝ := fun τ u => (Ioi (0 : ℝ)).indicator
    (fun v => Real.exp (-(x * Real.cosh v)) * Real.cos (τ * v)) u
  have hdom : Integrable fun u : ℝ => (Ioi (0 : ℝ)).indicator
      (fun v => Real.exp (-(x * Real.cosh v))) u := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    simpa [zero_mul, Real.cos_zero, mul_one] using integrableOn_besselKIndex_integrand 0 hx
  have hcont : Continuous fun τ => ∫ u, F τ u := by
    refine continuous_of_dominated (F := F) (fun τ => ?_)
      (fun τ => Eventually.of_forall fun u => ?_) hdom (Eventually.of_forall fun u => ?_)
    · exact (((Real.continuous_exp.comp ((Real.continuous_cosh.const_mul x).neg)).mul
        (Real.continuous_cos.comp (continuous_const_mul τ))).aestronglyMeasurable.indicator
        measurableSet_Ioi)
    · unfold F
      by_cases hu : u ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hu, indicator_of_mem hu, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
      · rw [indicator_of_notMem hu, indicator_of_notMem hu, norm_zero]
    · by_cases hu : u ∈ Ioi (0 : ℝ)
      · exact Continuous.congr ((Real.continuous_cos.comp (continuous_mul_const u)).const_mul
          (Real.exp (-(x * Real.cosh u)))) fun τ => (indicator_of_mem hu
          (fun v => Real.exp (-(x * Real.cosh v)) * Real.cos (τ * v))).symm
      · exact Continuous.congr continuous_const fun τ => (indicator_of_notMem hu
          (fun v => Real.exp (-(x * Real.cosh v)) * Real.cos (τ * v))).symm
  refine Continuous.congr hcont fun τ => ?_
  rw [besselKIndex_eq_integral τ hx, ← integral_indicator measurableSet_Ioi]

/-- GAPS 11.2. For `x > 0`, `K_{iτ}` is continuous at `x`. Synopsis 11.2. -/
theorem continuousAt_besselKIndex (τ : ℝ) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (besselKIndex τ) x := by
  have hx2 : 0 < x / 2 := half_pos hx
  have hnhds : Ioi (x / 2) ∈ nhds x := Ioi_mem_nhds (half_lt_self hx)
  let F : ℝ → ℝ → ℝ := fun y u => (Ioi (0 : ℝ)).indicator
    (fun v => Real.exp (-(y * Real.cosh v)) * Real.cos (τ * v)) u
  let bound : ℝ → ℝ := fun u => (Ioi (0 : ℝ)).indicator
    (fun v => Real.exp (-((x / 2) * Real.cosh v))) u
  have hbound : Integrable bound := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    simpa [zero_mul, Real.cos_zero, mul_one] using integrableOn_besselKIndex_integrand 0 hx2
  have hcont : ContinuousAt (fun y => ∫ u, F y u) x := by
    refine continuousAt_of_dominated (F := F) ?_ ?_ hbound ?_
    · filter_upwards [hnhds] with y _
      exact (((Real.continuous_exp.comp ((Real.continuous_cosh.const_mul y).neg)).mul
        (Real.continuous_cos.comp (continuous_const_mul τ))).aestronglyMeasurable.indicator
        measurableSet_Ioi)
    · filter_upwards [hnhds] with y hy
      refine Eventually.of_forall fun u => ?_
      unfold F bound
      by_cases hu : u ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hu, indicator_of_mem hu, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.exp_pos _)]
        refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans ?_
        exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (mem_Ioi.mp hy).le
          (Real.cosh_pos u).le))
      · rw [indicator_of_notMem hu, indicator_of_notMem hu, norm_zero]
    · refine Eventually.of_forall fun u => ?_
      by_cases hu : u ∈ Ioi (0 : ℝ)
      · exact ContinuousAt.congr ((Real.continuous_exp.comp
          ((continuous_mul_const (Real.cosh u)).neg)).mul_const
          (Real.cos (τ * u))).continuousAt (Eventually.of_forall fun y =>
          (indicator_of_mem hu (fun v => Real.exp (-(y * Real.cosh v)) *
            Real.cos (τ * v))).symm)
      · exact ContinuousAt.congr continuous_const.continuousAt (Eventually.of_forall fun y =>
          (indicator_of_notMem hu (fun v => Real.exp (-(y * Real.cosh v)) *
            Real.cos (τ * v))).symm)
  refine ContinuousAt.congr hcont ?_
  filter_upwards [hnhds] with y hy
  rw [besselKIndex_eq_integral τ (lt_trans hx2 hy), ← integral_indicator measurableSet_Ioi]

/-- GAPS 11.2. `K_{iτ}` is continuous on `(0, ∞)`. Synopsis 11.2. -/
theorem continuousOn_besselKIndex (τ : ℝ) : ContinuousOn (besselKIndex τ) (Ioi 0) :=
  fun _ hx => (continuousAt_besselKIndex τ hx).continuousWithinAt

/-- **Continuity under the `K_0` condition** (GAPS 11.2; synopsis 11.2; Yakubovich, p. 41): if
`x ↦ K_0(x) ‖f x‖` is integrable on `(0, ∞)` and `f` is a.e. strongly measurable there, then
`𝓚f` is continuous on `ℝ`. -/
theorem continuous_kontorovichLebedev {f : ℝ → E}
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf : IntegrableOn (fun x => besselKIndex 0 x * ‖f x‖) (Ioi 0)) :
    Continuous (kontorovichLebedev f) := by
  let F : ℝ → ℝ → E := fun τ x => (Ioi (0 : ℝ)).indicator
    (fun x => besselKIndex τ x • f x) x
  let bound : ℝ → ℝ := fun x => (Ioi (0 : ℝ)).indicator
    (fun x => besselKIndex 0 x * ‖f x‖) x
  have hbound : Integrable bound := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact hf
  have hcont : Continuous fun τ => ∫ x, F τ x := by
    refine continuous_of_dominated (F := F) (fun τ => ?_)
      (fun τ => Eventually.of_forall fun x => ?_) hbound (Eventually.of_forall fun x => ?_)
    · rw [aestronglyMeasurable_indicator_iff measurableSet_Ioi]
      exact ((continuousOn_besselKIndex τ).aestronglyMeasurable measurableSet_Ioi).smul hfm
    · unfold F bound
      by_cases hx : x ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hx, indicator_of_mem hx, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_besselKIndex_le τ hx) (norm_nonneg _)
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, norm_zero]
    · by_cases hx : x ∈ Ioi (0 : ℝ)
      · exact Continuous.congr ((continuous_besselKIndex hx).smul
          (continuous_const : Continuous fun _ : ℝ => f x)) fun τ =>
          (indicator_of_mem hx (fun y => besselKIndex τ y • f y)).symm
      · exact Continuous.congr continuous_const fun τ =>
          (indicator_of_notMem hx (fun y => besselKIndex τ y • f y)).symm
  refine Continuous.congr hcont fun τ => ?_
  rw [kontorovichLebedev_def, ← integral_indicator measurableSet_Ioi]

end SFIT.IndexTransforms
