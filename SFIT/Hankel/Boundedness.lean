/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Hankel.Basic
import DLMF.Bessel.Lommel

/-!
# Existence, boundedness and continuity of the Hankel transform

GAPS entry 10.1; synopsis 10.1. Sources: Sneddon (5-2-8), p. 301, for the bound, with the planar
reduction in Debnath–Bhatta §7.2, pp. 344–345, and Davies, pp. 229–230.

Let `Re ν ≥ -1/2` and `r^{1/2} f ∈ L¹(0, ∞)`. For every `k > 0` the integral `𝓗_ν f(k)`
converges absolutely, `‖𝓗_ν f(k)‖ ≤ A_ν k^{-1/2} ∫₀^∞ r^{1/2} ‖f(r)‖ dr`, and `𝓗_ν f` is
continuous on `(0, ∞)`.

## Main results

* `SFIT.Hankel.norm_mul_besselJ_mul_le`: `‖r J_ν(kr)‖ ≤ A k^{-1/2} r^{1/2}`.
* `SFIT.Hankel.integrableOn_hankelTransform_integrand`: absolute convergence.
* `SFIT.Hankel.norm_hankelTransform_le`: the bound.
* `SFIT.Hankel.continuousOn_hankelTransform`: continuity on `(0, ∞)`.
-/

public section

open Complex MeasureTheory Set Filter
open scoped Real Topology

namespace SFIT.Hankel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The kernel estimate behind 10.1: for `Re ν ≥ -1/2` there is `A ≥ 0` with
`‖r J_ν(kr)‖ ≤ A k^{-1/2} r^{1/2}` for all `k, r > 0`. GAPS 10.1, Synopsis 10.1; Sneddon (5-2-8),
p. 301. -/
theorem norm_mul_besselJ_mul_le {ν : ℂ} (hν : -1 / 2 ≤ ν.re) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k r : ℝ, 0 < k → 0 < r →
      ‖(r : ℂ) * besselJ ν (k * r)‖ ≤ A / Real.sqrt k * Real.sqrt r := by
  obtain ⟨A, hA, hb⟩ := exists_sqrt_mul_norm_besselJ_le hν
  refine ⟨A, hA, fun k r hk hr => ?_⟩
  have h := hb (k * r) (mul_pos hk hr)
  push_cast at h
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  rw [Real.sqrt_mul hk.le, mul_assoc] at h
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, div_mul_eq_mul_div,
    le_div_iff₀ hsk]
  have h' := mul_le_mul_of_nonneg_left h hsr.le
  calc r * ‖besselJ ν (k * r)‖ * Real.sqrt k
      = (Real.sqrt r * Real.sqrt r) * ‖besselJ ν (k * r)‖ * Real.sqrt k := by
        rw [Real.mul_self_sqrt hr.le]
    _ = Real.sqrt r * (Real.sqrt k * (Real.sqrt r * ‖besselJ ν (k * r)‖)) := by ring
    _ ≤ Real.sqrt r * A := h'
    _ = A * Real.sqrt r := mul_comm _ _

/-- **Absolute convergence of the Hankel transform**: if `Re ν ≥ -1/2`, `r^{1/2} f ∈ L¹(0, ∞)` and
`k > 0`, then `r ↦ (r J_ν(kr)) • f r` is integrable on `(0, ∞)`. GAPS 10.1, Synopsis 10.1; Sneddon
(5-2-8), p. 301. -/
theorem integrableOn_hankelTransform_integrand {ν : ℂ} (hν : -1 / 2 ≤ ν.re) {f : ℝ → E}
    (hf : IntegrableOn (fun r => Real.sqrt r • f r) (Ioi 0)) {k : ℝ} (hk : 0 < k) :
    IntegrableOn (fun r : ℝ => ((r : ℂ) * besselJ ν (k * r)) • f r) (Ioi 0) := by
  obtain ⟨A, -, hb⟩ := norm_mul_besselJ_mul_le hν
  set φ : ℝ → ℂ := fun r => (r : ℂ) * besselJ ν (k * r) / (Real.sqrt r : ℂ)
  have hcont : ContinuousOn φ (Ioi 0) := by
    refine ContinuousOn.div (continuous_ofReal.continuousOn.mul fun r hr =>
      (DLMF.Bessel.continuousAt_besselJ_mul ν hk hr).continuousWithinAt)
      (continuous_ofReal.comp Real.continuous_sqrt).continuousOn fun r hr => ?_
    exact ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne'
  have hmeas : AEStronglyMeasurable φ (volume.restrict (Ioi 0)) :=
    hcont.aestronglyMeasurable measurableSet_Ioi
  have hbound : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), ‖φ r‖ ≤ A / Real.sqrt k := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hsr.le, div_le_iff₀ hsr]
    exact hb k r hk hr
  refine IntegrableOn.congr_fun (hf.bdd_smul (A / Real.sqrt k) hmeas hbound) (fun r hr => ?_)
    measurableSet_Ioi
  have hsr : (Real.sqrt r : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne'
  rw [Pi.smul_apply', ← Complex.coe_smul, smul_smul, div_mul_cancel₀ _ hsr]

/-- **Bound for the Hankel transform**: for `Re ν ≥ -1/2` there is `A ≥ 0` with
`‖𝓗_ν f(k)‖ ≤ A k^{-1/2} ∫₀^∞ r^{1/2} ‖f(r)‖ dr` for every `f` with `r^{1/2} f ∈ L¹(0, ∞)` and every
`k > 0`. The integrability hypothesis cannot be dropped: without it the right side may be the junk
value `0`. GAPS 10.1, Synopsis 10.1; Sneddon (5-2-8), p. 301. -/
theorem norm_hankelTransform_le {ν : ℂ} (hν : -1 / 2 ≤ ν.re) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ f : ℝ → E, IntegrableOn (fun r => Real.sqrt r • f r) (Ioi 0) →
      ∀ k : ℝ, 0 < k →
        ‖hankelTransform ν f k‖ ≤ A / Real.sqrt k * ∫ r in Ioi 0, Real.sqrt r * ‖f r‖ := by
  obtain ⟨A, hA, hb⟩ := norm_mul_besselJ_mul_le hν
  refine ⟨A, hA, fun f hf k hk => ?_⟩
  rw [hankelTransform_def, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (IntegrableOn.congr_fun (hf.norm.const_mul (A / √k))
    (fun r _ => ?_) measurableSet_Ioi) ?_
  · simp only [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg r)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [norm_smul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb k r hk hr) (norm_nonneg _)

/-- **Continuity of the Hankel transform**: if `Re ν ≥ -1/2` and `r^{1/2} f ∈ L¹(0, ∞)`, then
`𝓗_ν f` is continuous on `(0, ∞)`. GAPS 10.1, Synopsis 10.1; Sneddon (5-2-8), p. 301. -/
theorem continuousOn_hankelTransform {ν : ℂ} (hν : -1 / 2 ≤ ν.re) {f : ℝ → E}
    (hf : IntegrableOn (fun r => Real.sqrt r • f r) (Ioi 0)) :
    ContinuousOn (hankelTransform ν f) (Ioi 0) := by
  obtain ⟨A, hA, hb⟩ := norm_mul_besselJ_mul_le hν
  intro k₀ hk₀
  have hk₀' : (0 : ℝ) < k₀ / 2 := half_pos hk₀
  have hnhds : ∀ᶠ k in 𝓝 k₀, k₀ / 2 < k := lt_mem_nhds (half_lt_self hk₀)
  refine ContinuousAt.continuousWithinAt ?_
  refine continuousAt_of_dominated (bound := fun r => A / Real.sqrt (k₀ / 2) *
    ‖Real.sqrt r • f r‖) ?_ ?_ (hf.norm.const_mul _) ?_
  · filter_upwards [hnhds] with k hk
    exact (integrableOn_hankelTransform_integrand hν hf (hk₀'.trans hk)).aestronglyMeasurable
  · filter_upwards [hnhds] with k hk
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hk' : 0 < k := hk₀'.trans hk
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg r), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((hb k r hk' hr).trans ?_) (norm_nonneg _)
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg r)
    exact div_le_div_of_nonneg_left hA (Real.sqrt_pos.mpr hk₀') (Real.sqrt_le_sqrt hk.le)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hz := ofReal_mul_mem_slitPlane hk₀ hr
    have hJ : ContinuousAt (fun k : ℝ => besselJ ν (k * r)) k₀ :=
      (analyticAt_besselJ ν hz).continuousAt.comp (f := fun k : ℝ => (k : ℂ) * r)
        (by fun_prop)
    exact (continuousAt_const.mul hJ).smul continuousAt_const

end SFIT.Hankel
