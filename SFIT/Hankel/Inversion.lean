/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Hankel.Basic
public import SFIT.Hankel.DirichletKernelLocal
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Hankel inversion, Parseval relation and Plancherel theorem

GAPS entries 10.2 and 10.3 (family 10.3, 10.4); synopsis 10.2, 10.3, 10.4. Sources: Sneddon,
§5.3–5.4 and Theorem 5.4.1; Watson, §14.4 (Hankel's inversion theorem); Titchmarsh, *Fourier
integrals*, §8.

The Plancherel statement asserts the existence of an involutive linear isometric equivalence
on `L²(r dr)` agreeing almost everywhere with the integral of 10.1 whenever `r^{1/2} f ∈ L¹`.
Agreement on this dense class determines the operator.

The inversion theorem is proved by writing the partial inversion integral as an integral against
the Hankel–Dirichlet kernel (`SFIT.Hankel.DirichletKernel`), splitting `f` into a piece supported
near `r₀` and a remainder vanishing near `r₀`, and applying the localization lemma to the
remainder and the Dirichlet–Jordan argument of `SFIT.Hankel.DirichletKernelLocal` to the local
piece.

## Main results

* `SFIT.Hankel.tendsto_integral_hankelTransform_mul_besselJ` (10.2).
* `SFIT.Hankel.integral_mul_hankelTransform_comm` (10.3(i)).

## Main results (admitted)

* `SFIT.Hankel.exists_hankelTransform_linearIsometryEquiv` (10.3(ii), 10.4).
-/

public section

open Complex MeasureTheory Set Filter
open scoped Real Topology

namespace SFIT.Hankel

/-- **Hankel inversion theorem**: let `ν ≥ -1/2`, `r^{1/2} f ∈ L¹(0, ∞)`, `r₀ > 0`, and let `f` have
bounded variation on a neighbourhood of `r₀`, with one-sided limits `f(r₀±)`. Then
`lim_{K→∞} ∫₀^K 𝓗_ν f(k) J_ν(kr₀) k dk = ½[f(r₀+) + f(r₀-)]`. GAPS 10.2, Synopsis 10.2; Watson
§14.4; Sneddon Theorem 5.3.1. -/
theorem tendsto_integral_hankelTransform_mul_besselJ {ν : ℝ} (hν : -1 / 2 ≤ ν)
    {f : ℝ → ℂ} (hf : IntegrableOn (fun r => Real.sqrt r * f r) (Ioi 0)) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hbv : ∃ δ > 0, BoundedVariationOn f (Icc (r₀ - δ) (r₀ + δ)))
    {fm fp : ℂ} (hm : Tendsto f (𝓝[<] r₀) (𝓝 fm)) (hp : Tendsto f (𝓝[>] r₀) (𝓝 fp)) :
    Tendsto (fun K => ∫ k in (0 : ℝ)..K, (k * besselJ ν (k * r₀)) * hankelTransform ν f k)
      atTop (𝓝 ((fm + fp) / 2)) := by
  obtain ⟨δ₀, hδ₀, hbv₀⟩ := hbv
  have hδ : 0 < min δ₀ (r₀ / 2) := lt_min hδ₀ (half_pos hr₀)
  have hδr : min δ₀ (r₀ / 2) < r₀ := (min_le_right _ _).trans_lt (half_lt_self hr₀)
  have hbvδ : BoundedVariationOn f (Icc (r₀ - min δ₀ (r₀ / 2)) (r₀ + min δ₀ (r₀ / 2))) :=
    hbv₀.mono (Icc_subset_Icc (by linarith [min_le_left δ₀ (r₀ / 2)])
      (by linarith [min_le_left δ₀ (r₀ / 2)]))
  set I := Ioo (r₀ - min δ₀ (r₀ / 2)) (r₀ + min δ₀ (r₀ / 2)) with hI
  have hloc := tendsto_integral_indicator_mul_hankelDirichletKernel hν hf hr₀ hδ hδr hbvδ hm hp
  have hsqrt : ∀ s : Set ℝ, MeasurableSet s →
      IntegrableOn (fun r => (Real.sqrt r : ℂ) * s.indicator f r) (Ioi 0) := fun s hs =>
    (hf.indicator hs).congr_fun (fun r _ => by simp only [indicator_mul_right]) measurableSet_Ioi
  have hrem := tendsto_integral_mul_hankelDirichletKernel_of_eqOn_zero hν
    (hsqrt Iᶜ measurableSet_Ioo.compl) hr₀ hδ fun ρ hρ => indicator_of_notMem (not_not.mpr hρ) f
  have hsum := hloc.add hrem
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with K hK
  have hνre : -1 / 2 ≤ (ν : ℂ).re := by rw [ofReal_re]; exact hν
  rw [integral_mul_besselJ_mul_hankelTransform_eq hνre hf hr₀ hK, ← integral_add
    (integrableOn_mul_hankelDirichletKernel hνre (hsqrt I measurableSet_Ioo) hr₀ hK)
    (integrableOn_mul_hankelDirichletKernel hνre (hsqrt Iᶜ measurableSet_Ioo.compl) hr₀ hK)]
  refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
  simp only
  rw [← add_mul, ← add_mul, indicator_self_add_compl_apply]

/-- For `re ν ≥ -1/2`, `√r f ∈ L¹(0, ∞)` and `√k G ∈ L¹(0, ∞)`, the double integrand
`f(r) G(k) J_ν(kr) k r` is integrable on `(0, ∞) × (0, ∞)`; this justifies Fubini in the
Parseval relation. GAPS 10.3(i), Synopsis 10.3. -/
theorem integrable_uncurry_mul_besselJ_mul {ν : ℂ} (hν : -1 / 2 ≤ ν.re) {f G : ℝ → ℂ}
    (hf : IntegrableOn (fun r => Real.sqrt r * f r) (Ioi 0))
    (hG : IntegrableOn (fun k => Real.sqrt k * G k) (Ioi 0)) :
    Integrable (Function.uncurry fun r k : ℝ => f r * G k * besselJ ν (k * r) * k * r)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  obtain ⟨A, hA, hb⟩ := norm_mul_besselJ_mul_le hν
  have hJ := measurable_besselJ ν
  have hmeas : Measurable fun z : ℝ × ℝ => besselJ ν (z.2 * z.1) * z.2 * z.1 :=
    ((hJ.comp (by fun_prop)).mul (Complex.measurable_ofReal.comp measurable_snd)).mul
      (Complex.measurable_ofReal.comp measurable_fst)
  have hg : Integrable (fun z : ℝ × ℝ => A * (‖Real.sqrt z.1 * f z.1‖ * ‖Real.sqrt z.2 * G z.2‖))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
    (hf.norm.mul_prod hG.norm).const_mul A
  refine hg.mono' ((((aestronglyMeasurable_of_integrableOn_sqrt_mul hf).comp_fst.mul
    (aestronglyMeasurable_of_integrableOn_sqrt_mul hG).comp_snd).mul
      hmeas.aestronglyMeasurable).congr
    (Eventually.of_forall fun z => by simp only [Function.uncurry, Pi.mul_apply]; ring)) ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with z hz
  obtain ⟨hr, hk⟩ := hz
  have hr0 : 0 < z.1 := hr
  have hk0 : 0 < z.2 := hk
  have h1 := hb z.2 z.1 hk0 hr0
  have e : Function.uncurry (fun r k : ℝ => f r * G k * besselJ ν (k * r) * k * r) z =
      f z.1 * G z.2 * (z.2 : ℂ) * ((z.1 : ℂ) * besselJ ν (z.2 * z.1)) := by
    simp only [Function.uncurry]
    ring
  rw [e, norm_mul, norm_mul, norm_mul, norm_mul (Real.sqrt z.1 : ℂ), norm_mul (Real.sqrt z.2 : ℂ),
    Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hk0.le,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsk := Real.sqrt_pos.mpr hk0
  calc ‖f z.1‖ * ‖G z.2‖ * z.2 * ‖(z.1 : ℂ) * besselJ ν (z.2 * z.1)‖
      ≤ ‖f z.1‖ * ‖G z.2‖ * z.2 * (A / Real.sqrt z.2 * Real.sqrt z.1) := by gcongr
    _ = A * (Real.sqrt z.1 * ‖f z.1‖ * (Real.sqrt z.2 * ‖G z.2‖)) := by
        have h2 := Real.sq_sqrt hk0.le
        field_simp
        rw [h2]
        ring

/-- **Parseval relation**: for `ν ≥ -1/2`, `r^{1/2} f ∈ L¹` and `k^{1/2} G ∈ L¹`,
`∫₀^∞ f(r) 𝓗_ν G(r) r dr = ∫₀^∞ 𝓗_ν f(k) G(k) k dk`. GAPS 10.3(i), Synopsis 10.3; Sneddon (5-4-1).
-/
theorem integral_mul_hankelTransform_comm {ν : ℝ} (hν : -1 / 2 ≤ ν) {f G : ℝ → ℂ}
    (hf : IntegrableOn (fun r => Real.sqrt r * f r) (Ioi 0))
    (hG : IntegrableOn (fun k => Real.sqrt k * G k) (Ioi 0)) :
    ∫ r in Ioi (0 : ℝ), f r * hankelTransform ν G r * r =
      ∫ k in Ioi (0 : ℝ), hankelTransform ν f k * G k * k := by
  have hνre : -1 / 2 ≤ (ν : ℂ).re := by rw [ofReal_re]; exact hν
  have hswap := integral_integral_swap (integrable_uncurry_mul_besselJ_mul hνre hf hG)
  have hl : ∀ r, f r * hankelTransform ν G r * r =
      ∫ k in Ioi (0 : ℝ), f r * G k * besselJ ν (k * r) * k * r := fun r => by
    rw [hankelTransform_complex, ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun k => ?_)
    simp only
    rw [mul_comm (r : ℂ) (k : ℂ)]
    ring
  have hr : ∀ k, hankelTransform ν f k * G k * k =
      ∫ r in Ioi (0 : ℝ), f r * G k * besselJ ν (k * r) * k * r := fun k => by
    rw [hankelTransform_complex, ← integral_mul_const, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp only
    ring
  simp only [hl, hr]
  exact hswap

/-- **Plancherel theorem for the Hankel transform**: for `ν ≥ -1/2` there is a linear isometric
equivalence `T` of `L²((0,∞), r dr)` onto itself with `T ∘ T = id`, which agrees almost everywhere
with `𝓗_ν f` whenever `r^{1/2} f ∈ L¹(0, ∞)`. In particular
`∫ f conj g r dr = ∫ 𝓗_ν f conj 𝓗_ν g k dk` on `L²((0,∞), r dr)`. GAPS 10.3(ii)–(iii), 10.4,
Synopsis 10.3, 10.4; Titchmarsh, *Fourier integrals*, Theorem 129. -/
theorem exists_hankelTransform_linearIsometryEquiv {ν : ℝ} (hν : -1 / 2 ≤ ν) :
    ∃ T : Lp ℂ 2 radialMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 radialMeasure,
      (∀ f, T (T f) = f) ∧
      ∀ f : Lp ℂ 2 radialMeasure, IntegrableOn (fun r => Real.sqrt r * f r) (Ioi 0) →
        (T f : ℝ → ℂ) =ᵐ[radialMeasure] hankelTransform ν f := by
  sorry

end SFIT.Hankel
