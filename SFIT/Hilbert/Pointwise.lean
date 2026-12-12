/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Hilbert.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Topology.MetricSpace.Holder
import DLMFMathlib.Analysis.Integral.HilbertRegularization
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Pointwise existence of the principal value

Synopsis items 8.1(b) and 8.1(c): the principal value `Hf(x)` exists at every point where `f`
is integrable, continuous and differentiable at `x` (in particular for Schwartz functions), and
then equals `π⁻¹ ∫_0^∞ (f(x - t) - f(x + t))/t dt`; it also exists where an integrable `f` is
Hölder continuous near `x`.

The proof of `hasHilbertTransformAt_of_differentiableAt` uses lean-DLMF's
`MeasureTheory.integrableOn_Ioi_symmetric_div` (DLMFMathlib) and the symmetric form
`SFIT.Hilbert.hilbertTruncated_eq_integral_Ioi`. The Hölder argument uses the same symmetric
form, but not differentiability: on `(0, δ)` the Hölder bound is an integrable multiple of
`t ^ (r - 1)`, and on `[δ, ∞)` integrability of `f` controls the two translates.

## Main results

* `hasHilbertTransformAt_of_integrableOn_Ioi_inv_smul_sub`: the symmetric form of the
  principal value under absolute convergence.
* `hasHilbertTransformAt_of_differentiableAt`, `SchwartzMap.hasHilbertTransformAt`,
  `hasHilbertTransformAt_of_holderOnWith`.

GAPS entry 8.1; synopsis 8.1. Sources: King, *Hilbert Transforms*, Vol. 1, §3.2, (3.5)–(3.8),
pp. 50–52; Grafakos, *Classical Fourier Analysis*, §5.1.1, pp. 316–318.
-/

public section

open MeasureTheory Filter Set
open scoped Real Topology

namespace SFIT.Hilbert

/-- If `t ↦ t⁻¹ • (f(x - t) - f(x + t))` is integrable on `(0, ∞)` for an integrable `f`, then the
principal value `Hf(x)` exists and equals `π⁻¹ ∫_0^∞ (f(x - t) - f(x + t))/t dt`.
GAPS 8.1, Synopsis 8.1; Grafakos, (5.1.5), p. 315. -/
theorem hasHilbertTransformAt_of_integrableOn_Ioi_inv_smul_sub {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} (hf : Integrable f) {x : ℝ}
    (hg : IntegrableOn (fun t => t⁻¹ • (f (x - t) - f (x + t))) (Ioi 0)) :
    HasHilbertTransformAt f (π⁻¹ • ∫ t in Ioi (0 : ℝ), t⁻¹ • (f (x - t) - f (x + t))) x := by
  refine ((hg.continuousWithinAt_Ici_primitive_Ioi.mono Ioi_subset_Ici_self).const_smul
      π⁻¹).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (hilbertTruncated_eq_integral_Ioi le_rfl ENNReal.one_ne_top
    (memLp_one_iff_integrable.2 hf) x hε).symm

/-- Synopsis 8.1(b), general form: if `f : ℝ → ℂ` is integrable, continuous, and
differentiable at `x`, the principal value exists at `x` and
`Hf(x) = π⁻¹ ∫_0^∞ (f(x - t) - f(x + t))/t dt`. GAPS entry 8.1; King, *Hilbert Transforms*,
Vol. 1, (3.8), p. 52. -/
theorem hasHilbertTransformAt_of_differentiableAt {f : ℝ → ℂ} (hc : Continuous f)
    (hi : Integrable f) {x : ℝ} (hd : DifferentiableAt ℝ f x) :
    HasHilbertTransformAt f (π⁻¹ * ∫ t in Ioi (0 : ℝ), (f (x - t) - f (x + t)) / t) x := by
  set g : ℝ → ℂ := fun t => f (x - t)
  have hgc : Continuous g := hc.comp (continuous_const.sub continuous_id)
  have hgd : DifferentiableAt ℝ g 0 := by
    have : DifferentiableAt ℝ (fun t : ℝ => x - t) 0 := (differentiableAt_const x).sub
      differentiableAt_id
    exact (by simpa using hd : DifferentiableAt ℝ f (x - 0)).comp 0 this
  have hgi : Integrable g := hi.comp_sub_left x
  have hq := MeasureTheory.integrableOn_Ioi_symmetric_div hgc hgd hgi
  replace hq : IntegrableOn (fun t : ℝ => t⁻¹ • (f (x - t) - f (x + t))) (Ioi 0) := by
    refine hq.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp [g, div_eq_inv_mul]
  have he' : ∫ t in Ioi (0 : ℝ), (f (x - t) - f (x + t)) / t =
      ∫ t in Ioi (0 : ℝ), t⁻¹ • (f (x - t) - f (x + t)) := by
    congr 1
    funext t
    simp only [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  rw [he', ← Complex.real_smul]
  exact hasHilbertTransformAt_of_integrableOn_Ioi_inv_smul_sub hi hq

/-- Synopsis 8.1(b): for a Schwartz function `φ` the principal value exists at every `x` and
`Hφ(x) = π⁻¹ ∫_0^∞ (φ(x - t) - φ(x + t))/t dt`. GAPS entry 8.1; King, *Hilbert Transforms*,
Vol. 1, (3.8), p. 52. -/
theorem _root_.SchwartzMap.hasHilbertTransformAt (φ : SchwartzMap ℝ ℂ) (x : ℝ) :
    HasHilbertTransformAt φ (π⁻¹ * ∫ t in Ioi (0 : ℝ), (φ (x - t) - φ (x + t)) / t) x :=
  hasHilbertTransformAt_of_differentiableAt φ.continuous φ.integrable
    (φ.differentiableAt (x := x))

/-- Synopsis 8.1(c): on `(0, δ)`, a Hölder bound of exponent `r` makes the symmetric difference
quotient `O(t ^ (r - 1))`. GAPS entry 8.1; King, *Hilbert Transforms*, Vol. 1, §3.2, p. 51. -/
theorem norm_inv_smul_sub_le_of_holderOnWith {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {x δ : ℝ} {C r : NNReal} (hH : HolderOnWith C r f (Metric.ball x δ))
    {t : ℝ} (ht : t ∈ Ioo 0 δ) :
    ‖t⁻¹ • (f (x - t) - f (x + t))‖ ≤
      ((C : ℝ) * 2 ^ (r : ℝ)) * t ^ ((r : ℝ) - 1) := by
  have hball₁ : x - t ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, dist_eq_norm, show (x - t) - x = -t by ring, norm_neg, Real.norm_eq_abs,
      abs_of_pos ht.1]
    exact ht.2
  have hball₂ : x + t ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, dist_eq_norm, show (x + t) - x = t by ring, Real.norm_eq_abs,
      abs_of_pos ht.1]
    exact ht.2
  have hdist : dist (x - t) (x + t) = 2 * t := by
    rw [dist_eq_norm, show (x - t) - (x + t) = -(2 * t) by ring, norm_neg, Real.norm_eq_abs,
      abs_of_pos (mul_pos two_pos ht.1)]
  calc
    ‖t⁻¹ • (f (x - t) - f (x + t))‖ = t⁻¹ * dist (f (x - t)) (f (x + t)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht.1), dist_eq_norm]
    _ ≤ t⁻¹ * ((C : ℝ) * dist (x - t) (x + t) ^ (r : ℝ)) :=
      mul_le_mul_of_nonneg_left (hH.dist_le hball₁ hball₂) (inv_nonneg.2 ht.1.le)
    _ = t⁻¹ * ((C : ℝ) * (2 * t) ^ (r : ℝ)) := by rw [hdist]
    _ = t⁻¹ * ((C : ℝ) * (2 ^ (r : ℝ) * t ^ (r : ℝ))) := by
      rw [Real.mul_rpow two_pos.le ht.1.le]
    _ = ((C : ℝ) * 2 ^ (r : ℝ)) * (t ^ (r : ℝ) * t⁻¹) := by ring
    _ = ((C : ℝ) * 2 ^ (r : ℝ)) * t ^ ((r : ℝ) - 1) := by
      rw [← div_eq_mul_inv, ← Real.rpow_sub_one ht.1.ne']

/-- Synopsis 8.1(c): the symmetric difference quotient of an integrable function is almost
everywhere strongly measurable. GAPS entry 8.1. -/
theorem aestronglyMeasurable_inv_smul_sub_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : Integrable f) (x : ℝ) :
    AEStronglyMeasurable (fun t : ℝ => t⁻¹ • (f (x - t) - f (x + t))) :=
  (aestronglyMeasurable_id (μ := volume)).inv₀.smul
    ((hf.comp_sub_left x).sub (hf.comp_add_left x)).aestronglyMeasurable

/-- Synopsis 8.1(c): for integrable `f` and `δ > 0`, the symmetric difference quotient is
integrable on `[δ, ∞)`, where `t⁻¹` is bounded by `δ⁻¹`. GAPS entry 8.1. -/
theorem integrableOn_inv_smul_sub_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Integrable f) (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun t => t⁻¹ • (f (x - t) - f (x + t))) (Ici δ) := by
  have hsub : Integrable (fun t => f (x - t) - f (x + t)) :=
    (hf.comp_sub_left x).sub (hf.comp_add_left x)
  refine Integrable.mono' (hsub.norm.const_mul δ⁻¹).integrableOn
      ((aestronglyMeasurable_inv_smul_sub_comp hf x).mono_measure
        Measure.restrict_le_self) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ici fun t ht => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hδ.trans_le ht))]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ ht) (norm_nonneg _)

/-- Synopsis 8.1(c): Hölder continuity of order `r > 0` on `ball x δ` makes the symmetric
difference quotient integrable on `(0, δ)`. GAPS entry 8.1. -/
theorem integrableOn_inv_smul_sub_Ioo_of_holderOnWith {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : Integrable f) {x δ : ℝ} (hδ : 0 < δ) {C r : NNReal}
    (hr : 0 < r) (hH : HolderOnWith C r f (Metric.ball x δ)) :
    IntegrableOn (fun t => t⁻¹ • (f (x - t) - f (x + t))) (Ioo 0 δ) := by
  have hr1 : -1 < (r : ℝ) - 1 := by
    simpa using sub_lt_sub_right (NNReal.coe_pos.mpr hr) 1
  have hpow : IntegrableOn (fun t : ℝ => t ^ ((r : ℝ) - 1)) (Ioo 0 δ) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hδ).2 hr1
  refine (hpow.const_mul ((C : ℝ) * 2 ^ (r : ℝ))).mono'
      ((aestronglyMeasurable_inv_smul_sub_comp hf x).mono_measure Measure.restrict_le_self) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_
  exact norm_inv_smul_sub_le_of_holderOnWith hH ht

/-- Synopsis 8.1(c): if `f` is integrable and Hölder of order `r > 0` near `x`, then
`t ↦ t⁻¹ • (f(x - t) - f(x + t))` is integrable on `(0, ∞)`. GAPS entry 8.1. -/
theorem integrableOn_Ioi_inv_smul_sub_of_holderOnWith {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : Integrable f) {x δ : ℝ} (hδ : 0 < δ) {C r : NNReal}
    (hr : 0 < r) (hH : HolderOnWith C r f (Metric.ball x δ)) :
    IntegrableOn (fun t => t⁻¹ • (f (x - t) - f (x + t))) (Ioi 0) := by
  rw [← Ioo_union_Ici_eq_Ioi hδ]
  exact (integrableOn_inv_smul_sub_Ioo_of_holderOnWith hf hδ hr hH).union
    (integrableOn_inv_smul_sub_Ici hf x hδ)

/-- Synopsis 8.1(c): if `f ∈ L¹(ℝ, E)` is Hölder continuous of order `r > 0` on a ball around
`x`, the principal value `Hf(x)` exists and equals `π⁻¹ ∫_0^∞ (f(x - t) - f(x + t))/t dt`.
GAPS 8.1, Synopsis 8.1; King, *Hilbert Transforms*, Vol. 1, §3.2, p. 51. -/
theorem hasHilbertTransformAt_of_holderOnWith {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : Integrable f) {x δ : ℝ} (hδ : 0 < δ)
    {C r : NNReal} (hr : 0 < r) (hH : HolderOnWith C r f (Metric.ball x δ)) :
    HasHilbertTransformAt f (π⁻¹ • ∫ t in Ioi (0 : ℝ), t⁻¹ • (f (x - t) - f (x + t))) x :=
  hasHilbertTransformAt_of_integrableOn_Ioi_inv_smul_sub hf
    (integrableOn_Ioi_inv_smul_sub_of_holderOnWith hf hδ hr hH)

end SFIT.Hilbert
