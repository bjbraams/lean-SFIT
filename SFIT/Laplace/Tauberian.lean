/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Laplace.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Tauberian theorems for the Laplace transform

The Tauberian theorem of Hardy and Littlewood (a Laplace transform with a finite limit at `0+`
of a function `O(1/t)` is a convergent improper integral) and Karamata's Tauberian theorem for
nonnegative functions. ABHN, Theorem 4.2.9 (Hardy–Littlewood), p. 253, and Theorem 4.2.8
(Karamata), pp. 251–252. Synopsis 5.5 and 5.6; `GAPS.md` entry 5.5.

## Main results

* `SFIT.Laplace.laplaceIntegrable_of_norm_smul_le`.
* Admitted: `SFIT.Laplace.hasLaplace_zero_of_tendsto_laplace`,
`SFIT.Laplace.tendsto_rpow_mul_integral_of_tendsto_laplace`,
`SFIT.Laplace.tendsto_average_of_tendsto_laplace_rpow_mul`.
-/

public noncomputable section

open MeasureTheory Filter Set Topology Complex

namespace SFIT.Laplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- If `f` is locally integrable on `[0, ∞)` and `‖t f(t)‖ ≤ M` for a.e. `t ≥ τ`, its Laplace
integral converges absolutely on `re s > 0` (ABHN, Theorem 4.2.9, p. 253). Synopsis 5.5.
GAPS 5.5. -/
theorem laplaceIntegrable_of_norm_smul_le {f : ℝ → E} {M τ : ℝ}
    (hf : LocallyIntegrableOn f (Ici 0))
    (hM : ∀ᵐ t ∂(volume.restrict (Ici τ)), ‖t • f t‖ ≤ M) {s : ℂ} (hs : 0 < s.re) :
    LaplaceIntegrable f s := by
  rw [laplaceIntegrable_iff_integrableOn_norm]
  refine ⟨hf.aestronglyMeasurable.mono_measure
    (Measure.restrict_mono Ioi_subset_Ici_self le_rfl), ?_⟩
  have hM0 : 0 ≤ M := by
    by_contra hMneg
    have hfalse : ∀ᵐ _ ∂(volume.restrict (Ici τ)), False := by
      filter_upwards [hM] with t ht
      exact absurd ht (not_le_of_gt ((lt_of_not_ge hMneg).trans_le (norm_nonneg _)))
    have hne : (ae (volume.restrict (Ici τ))).NeBot :=
      ae_restrict_neBot.mpr (by simp [Real.volume_Ici])
    exact hne.ne (eventually_false_iff_eq_bot.mp hfalse)
  set T := max τ 1
  have hT1 : 1 ≤ T := le_max_right _ _
  have hT0 : 0 ≤ T := zero_le_one.trans hT1
  have hsub : Ioi T ⊆ Ici τ := fun t ht ↦ (le_max_left τ 1).trans ht.le
  rw [← Ioc_union_Ioi_eq_Ioi hT0, integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hloc : LocallyIntegrableOn (fun t : ℝ ↦ Real.exp (-(s.re * t)) * ‖f t‖) (Ici 0) :=
      hf.norm.continuousOn_mul (by fun_prop) isClosed_Ici.isLocallyClosed
    exact (hloc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  · have htail : ∀ᵐ t ∂(volume.restrict (Ioi T)), ‖f t‖ ≤ M / t := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hM,
        ae_restrict_mem measurableSet_Ioi] with t ht htT
      have ht0 : 0 < t := hT0.trans_lt htT
      rw [norm_smul, Real.norm_of_nonneg ht0.le, mul_comm, ← le_div_iff₀ ht0] at ht
      exact ht
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi T hs).const_mul M) ?_ ?_
    · have hce : Continuous fun t : ℝ ↦ Real.exp (-(s.re * t)) := by fun_prop
      refine hce.aestronglyMeasurable.mul ?_
      exact (hf.aestronglyMeasurable.mono_measure (Measure.restrict_mono
        (fun t ht ↦ (hT0.trans (mem_Ioi.1 ht).le)) le_rfl)).norm
    filter_upwards [htail, ae_restrict_mem measurableSet_Ioi] with t ht htT
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), norm_norm, ← neg_mul]
    have hdiv : M / t ≤ M := by
      rw [div_le_iff₀ (hT0.trans_lt htT)]
      nlinarith [hM0, hT1, htT.le]
    refine (mul_le_mul_of_nonneg_left ht (Real.exp_nonneg _)).trans ?_
    exact (mul_le_mul_of_nonneg_left hdiv (Real.exp_nonneg _)).trans_eq (by ring)

/-- **Hardy–Littlewood Tauberian theorem** (ABHN, Theorem 4.2.9, p. 253): if `f` is locally
integrable on `[0, ∞)`, `‖t f(t)‖ ≤ M` for a.e. `t ≥ τ`, and `𝓛 f (x) → A` as real `x ↓ 0`, then
the improper integral `∫₀^∞ f` converges to `A`. Values in a Banach space. Synopsis 5.5.
GAPS 5.5. -/
theorem hasLaplace_zero_of_tendsto_laplace {f : ℝ → E} {M τ : ℝ} {A : E}
    (hf : LocallyIntegrableOn f (Ici 0))
    (hM : ∀ᵐ t ∂(volume.restrict (Ici τ)), ‖t • f t‖ ≤ M)
    (hA : Tendsto (fun x : ℝ ↦ laplace f x) (𝓝[>] 0) (𝓝 A)) :
    HasLaplace f 0 A := by
  -- BLOCKED: Hardy–Littlewood needs a Tauberian approximation (Karamata or Wiener). Mathlib
  -- and TauCeti have no such theorem. The `O(1/t)` integrability lemma is proved above.
  sorry

/-- **Karamata's Tauberian theorem** (ABHN, Theorem 4.2.8 and its proof, pp. 251–252): let
`g ≥ 0` a.e. on `(0, ∞)` with `e^{-xt} g(t)` integrable on `(0, ∞)` for every `x > 0`, let
`ρ ≥ 0`, and suppose `x^ρ ∫₀^∞ e^{-xt} g(t) dt → A` as `x ↓ 0`. Then
`t^{-ρ} ∫₀^t g → A / Γ(ρ + 1)` as `t → ∞`. The case `ρ = 0` is monotone convergence; the synopsis
assumes `ρ > 0`. Synopsis 5.6. GAPS 5.5. -/
theorem tendsto_rpow_mul_integral_of_tendsto_laplace {g : ℝ → ℝ} {ρ A : ℝ}
    (hg₀ : 0 ≤ᵐ[volume.restrict (Ioi 0)] g)
    (hg : ∀ x : ℝ, 0 < x → IntegrableOn (fun t ↦ Real.exp (-(x * t)) * g t) (Ioi 0))
    (hρ : 0 ≤ ρ)
    (hA : Tendsto (fun x : ℝ ↦ x ^ ρ * ∫ t in Ioi 0, Real.exp (-(x * t)) * g t)
      (𝓝[>] 0) (𝓝 A)) :
    Tendsto (fun t : ℝ ↦ t ^ (-ρ) * ∫ τ in (0 : ℝ)..t, g τ) atTop
      (𝓝 (A / Real.Gamma (ρ + 1))) := by
  -- BLOCKED: Karamata's monotone-density argument is not in Mathlib or TauCeti.
  sorry

/-- **Karamata's theorem, Cesàro form** (ABHN, Theorem 4.2.8, p. 251): for `f ≥ 0` a.e. on
`(0, ∞)` and `β > -1`, suppose `f` is integrable on `(0, 1]` and `e^{-xt} t^β f(t)` is integrable
on `(0, ∞)` for each `x > 0`. If
`x^{β+1} / Γ(β + 1) ∫₀^∞ e^{-xt} t^β f(t) dt → L` as `x ↓ 0`, then `t⁻¹ ∫₀^t f → L`.
Synopsis 5.6. GAPS 5.5. -/
theorem tendsto_average_of_tendsto_laplace_rpow_mul {f : ℝ → ℝ} {β L : ℝ}
    (hf₀ : 0 ≤ᵐ[volume.restrict (Ioi 0)] f) (hβ : -1 < β) (hi : IntegrableOn f (Ioc 0 1))
    (hf : ∀ x : ℝ, 0 < x →
      IntegrableOn (fun t ↦ Real.exp (-(x * t)) * (t ^ β * f t)) (Ioi 0))
    (hL : Tendsto (fun x : ℝ ↦ x ^ (β + 1) / Real.Gamma (β + 1) *
      ∫ t in Ioi 0, Real.exp (-(x * t)) * (t ^ β * f t)) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ τ in (0 : ℝ)..t, f τ) atTop (𝓝 L) := by
  -- BLOCKED: this is Karamata's theorem applied to `t^β f(t)`, which is not in Mathlib.
  sorry

end SFIT.Laplace
