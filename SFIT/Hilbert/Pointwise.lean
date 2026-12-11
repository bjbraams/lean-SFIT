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

/-!
# Pointwise existence of the principal value

Synopsis items 8.1(b) and 8.1(c): the principal value `Hf(x)` exists at every point where `f`
is integrable, continuous and differentiable at `x` (in particular for Schwartz functions), and
then equals `π⁻¹ ∫_0^∞ (f(x - t) - f(x + t))/t dt`; it also exists where an integrable `f` is
Hölder continuous near `x`.

The proof of `hasHilbertTransformAt_of_differentiableAt` uses lean-DLMF's
`MeasureTheory.integrableOn_Ioi_symmetric_div` (DLMFMathlib) and the symmetric form
`SFIT.Hilbert.hilbertTruncated_eq_integral_Ioi`.

## Main results

* Proved: `hasHilbertTransformAt_of_differentiableAt`, `SchwartzMap.hasHilbertTransformAt`.
* Admitted: `hasHilbertTransformAt_of_holderOnWith` (8.1(c)).

GAPS entry 8.1; synopsis 8.1. Sources: King, *Hilbert Transforms*, Vol. 1, §3.2, (3.5)–(3.8),
pp. 50–52; Grafakos, *Classical Fourier Analysis*, §5.1.1, pp. 316–318.
-/

public section

open MeasureTheory Filter Set
open scoped Real Topology

namespace SFIT.Hilbert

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
  have hlim := (hq.continuousWithinAt_Ici_primitive_Ioi.mono Ioi_subset_Ici_self).const_smul
    π⁻¹
  have he' : ∫ t in Ioi (0 : ℝ), (f (x - t) - f (x + t)) / t =
      ∫ t in Ioi (0 : ℝ), t⁻¹ • (f (x - t) - f (x + t)) := by
    congr 1
    funext t
    simp only [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  rw [he', ← Complex.real_smul]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (hilbertTruncated_eq_integral_Ioi le_rfl ENNReal.one_ne_top
    (memLp_one_iff_integrable.2 hi) x hε).symm

/-- Synopsis 8.1(b): for a Schwartz function `φ` the principal value exists at every `x` and
`Hφ(x) = π⁻¹ ∫_0^∞ (φ(x - t) - φ(x + t))/t dt`. GAPS entry 8.1; King, *Hilbert Transforms*,
Vol. 1, (3.8), p. 52. -/
theorem _root_.SchwartzMap.hasHilbertTransformAt (φ : SchwartzMap ℝ ℂ) (x : ℝ) :
    HasHilbertTransformAt φ (π⁻¹ * ∫ t in Ioi (0 : ℝ), (φ (x - t) - φ (x + t)) / t) x :=
  hasHilbertTransformAt_of_differentiableAt φ.continuous φ.integrable
    (φ.differentiableAt (x := x))

/-- Synopsis 8.1(c): if `f ∈ L¹(ℝ, E)` is Hölder continuous of order `r ∈ (0, 1]` on a ball
around `x`, the principal value `Hf(x)` exists. GAPS entry 8.1; King, *Hilbert Transforms*,
Vol. 1, §3.2, p. 51. -/
theorem hasHilbertTransformAt_of_holderOnWith {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} (hf : Integrable f) {x δ : ℝ} (hδ : 0 < δ)
    {C r : NNReal} (hr : 0 < r) (hH : HolderOnWith C r f (Metric.ball x δ)) :
    ∃ L, HasHilbertTransformAt f L x := by
  sorry

end SFIT.Hilbert
