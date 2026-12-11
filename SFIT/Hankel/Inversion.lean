/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Hankel.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Hankel inversion, Parseval relation and Plancherel theorem

GAPS entries 10.2 and 10.3 (family 10.3, 10.4); synopsis 10.2, 10.3, 10.4. Sources: Sneddon,
§5.3–5.4 and Theorem 5.4.1; Watson, §14.4 (Hankel's inversion theorem); Titchmarsh, *Fourier
integrals*, §8.

The `L²` operator `hankelTransformL2` of GAPS is not defined in this round. The Plancherel
theorem is stated as the existence of a linear isometric equivalence that is an involution and
agrees almost everywhere with the integral of 10.1 whenever `r^{1/2} f ∈ L¹`; on that dense class
the operator is determined, so the statement is equivalent to the GAPS form. The truncation
limit is not stated.

## Main results (admitted)

* `SFIT.Hankel.tendsto_integral_hankelTransform_mul_besselJ` (10.2).
* `SFIT.Hankel.integral_mul_hankelTransform_comm` (10.3(i)).
* `SFIT.Hankel.exists_hankelTransform_linearIsometryEquiv` (10.3(ii), 10.4).
-/

public section

open Complex MeasureTheory Set Filter
open scoped Real Topology

namespace SFIT.Hankel

/-- **Hankel inversion theorem** (GAPS 10.2; synopsis 10.2; Watson §14.4; Sneddon Theorem 5.3.1):
let `ν ≥ -1/2`, `r^{1/2} f ∈ L¹(0, ∞)`, `r₀ > 0`, and let `f` have bounded variation on a
neighbourhood of `r₀`, with one-sided limits `f(r₀±)`. Then
`lim_{K→∞} ∫₀^K 𝓗_ν f(k) J_ν(kr₀) k dk = ½[f(r₀+) + f(r₀-)]`. -/
theorem tendsto_integral_hankelTransform_mul_besselJ {ν : ℝ} (hν : -1 / 2 ≤ ν)
    {f : ℝ → ℂ} (hf : IntegrableOn (fun r => Real.sqrt r * f r) (Ioi 0)) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hbv : ∃ δ > 0, BoundedVariationOn f (Icc (r₀ - δ) (r₀ + δ)))
    {fm fp : ℂ} (hm : Tendsto f (𝓝[<] r₀) (𝓝 fm)) (hp : Tendsto f (𝓝[>] r₀) (𝓝 fp)) :
    Tendsto (fun K => ∫ k in (0 : ℝ)..K, (k * besselJ ν (k * r₀)) * hankelTransform ν f k)
      atTop (𝓝 ((fm + fp) / 2)) := by
  sorry

/-- **Parseval relation** (GAPS 10.3(i); synopsis 10.3; Sneddon (5-4-1)): for `ν ≥ -1/2`,
`r^{1/2} f ∈ L¹` and `k^{1/2} G ∈ L¹`,
`∫₀^∞ f(r) 𝓗_ν G(r) r dr = ∫₀^∞ 𝓗_ν f(k) G(k) k dk`. -/
theorem integral_mul_hankelTransform_comm {ν : ℝ} (hν : -1 / 2 ≤ ν) {f G : ℝ → ℂ}
    (hf : IntegrableOn (fun r => Real.sqrt r * f r) (Ioi 0))
    (hG : IntegrableOn (fun k => Real.sqrt k * G k) (Ioi 0)) :
    ∫ r in Ioi (0 : ℝ), f r * hankelTransform ν G r * r =
      ∫ k in Ioi (0 : ℝ), hankelTransform ν f k * G k * k := by
  sorry

/-- **Plancherel theorem for the Hankel transform** (GAPS 10.3(ii)–(iii), 10.4; synopsis 10.3,
10.4; Titchmarsh, *Fourier integrals*, Theorem 129): for `ν ≥ -1/2` there is a linear isometric
equivalence `T` of `L²((0,∞), r dr)` onto itself with `T ∘ T = id`, which agrees almost
everywhere with `𝓗_ν f` whenever `r^{1/2} f ∈ L¹(0, ∞)`. In particular
`∫ f conj g r dr = ∫ 𝓗_ν f conj 𝓗_ν g k dk` on `L²((0,∞), r dr)`. -/
theorem exists_hankelTransform_linearIsometryEquiv {ν : ℝ} (hν : -1 / 2 ≤ ν) :
    ∃ T : Lp ℂ 2 radialMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 radialMeasure,
      (∀ f, T (T f) = f) ∧
      ∀ f : Lp ℂ 2 radialMeasure, IntegrableOn (fun r => Real.sqrt r * f r) (Ioi 0) →
        (T f : ℝ → ℂ) =ᵐ[radialMeasure] hankelTransform ν f := by
  sorry

end SFIT.Hankel
