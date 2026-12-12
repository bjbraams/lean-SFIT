/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Laplace.Basic
public import Mathlib.Analysis.Convolution

/-!
# The convolution theorem

For `f₁, f₂` locally integrable on `[0, ∞)` and their one-sided convolution
`h(x) = ∫₀^x f₁(t) f₂(x - t) dt` (Mathlib's `MeasureTheory.posConvolution`, `0` for `x ≤ 0`):
`h` is locally integrable; `𝓛 h = 𝓛 f₁ 𝓛 f₂` when both transforms converge absolutely, and also
when one converges absolutely and the other converges (the integral Mertens theorem). Doetsch,
*Introduction to the Theory and Application of the Laplace Transformation*, Theorem 10.1, p. 46,
Theorem 10.2, p. 47, and Theorem 10.4, p. 50. Synopsis 4.10; `GAPS.md` entry 4.10. Convergence of
both transforms is not enough: `J₀ * J₀ = sin` (Doetsch, p. 56; see `SFIT.Laplace.BesselPairs`).

## Main results

* `SFIT.Laplace.locallyIntegrableOn_posConvolution`,
  `SFIT.Laplace.LaplaceIntegrable.laplaceIntegrable_posConvolution`,
  `SFIT.Laplace.LaplaceIntegrable.laplace_posConvolution`.

Admitted: `SFIT.Laplace.LaplaceIntegrable.hasLaplace_posConvolution`.
-/

public noncomputable section

open MeasureTheory Filter Set Topology Complex ContinuousLinearMap

namespace SFIT.Laplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- On `[0, R]`, cutting both factors off outside `[0, R]` does not change the one-sided
convolution. GAPS 4.10, Synopsis 4.10. -/
theorem posConvolution_indicator_Icc {f₁ : ℝ → ℂ} {f₂ : ℝ → E} {R : ℝ} {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) R) :
    (posConvolution ((Icc (0 : ℝ) R).indicator f₁) ((Icc (0 : ℝ) R).indicator f₂)
        (lsmul ℝ ℂ)) x =
      (posConvolution f₁ f₂ (lsmul ℝ ℂ)) x := by
  by_cases hx0 : 0 < x
  · rw [posConvolution, posConvolution, indicator_of_mem (mem_Ioi.mpr hx0),
      indicator_of_mem (mem_Ioi.mpr hx0)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hx0.le, mem_Icc] at ht
    have hxI := mem_Icc.mp hx
    have htR : t ∈ Icc (0 : ℝ) R := mem_Icc.mpr ⟨ht.1, ht.2.trans hxI.2⟩
    have hsub : x - t ∈ Icc (0 : ℝ) R :=
      mem_Icc.mpr ⟨sub_nonneg.mpr ht.2, (sub_le_self x ht.1).trans hxI.2⟩
    rw [indicator_of_mem htR, indicator_of_mem hsub]
  · have hx0' : x = 0 := le_antisymm (not_lt.mp hx0) (mem_Icc.mp hx).1
    rw [hx0', posConvolution, posConvolution,
      indicator_of_notMem (mem_Ioi.not.mpr (lt_irrefl (0 : ℝ))),
      indicator_of_notMem (mem_Ioi.not.mpr (lt_irrefl (0 : ℝ)))]

/-- `(e^{-s ·} f₁) * (e^{-s ·} f₂) = e^{-s ·} (f₁ * f₂)` for the one-sided convolution.
GAPS 4.10, Synopsis 4.10. -/
theorem posConvolution_cexp_smul (f₁ : ℝ → ℂ) (f₂ : ℝ → E) (s : ℂ) (x : ℝ) :
    (posConvolution (fun t ↦ cexp (-(s * t)) • f₁ t) (fun t ↦ cexp (-(s * t)) • f₂ t)
        (lsmul ℝ ℂ)) x =
      cexp (-(s * x)) • (posConvolution f₁ f₂ (lsmul ℝ ℂ)) x := by
  by_cases hx : 0 < x
  · rw [posConvolution, posConvolution, indicator_of_mem (mem_Ioi.mpr hx),
      indicator_of_mem (mem_Ioi.mpr hx), ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hprod : cexp (-(s * t)) * cexp (-(s * ↑(x - t))) = cexp (-(s * x)) := by
      rw [← Complex.exp_add, Complex.ofReal_sub]
      congr 1
      ring
    simp only [lsmul_apply, smul_eq_mul, smul_smul]
    rw [mul_comm (cexp _) (f₁ t), mul_assoc, hprod, mul_comm]
  · rw [posConvolution, posConvolution, indicator_of_notMem (mem_Ioi.not.mpr hx),
      indicator_of_notMem (mem_Ioi.not.mpr hx), smul_zero]

/-- The one-sided convolution of two functions locally integrable on `[0, ∞)` is locally
integrable on `[0, ∞)`. GAPS 4.10, Synopsis 4.10(i); Doetsch, Theorem 10.1, p. 46. -/
theorem locallyIntegrableOn_posConvolution {f₁ : ℝ → ℂ} {f₂ : ℝ → E}
    (h₁ : LocallyIntegrableOn f₁ (Ici 0)) (h₂ : LocallyIntegrableOn f₂ (Ici 0)) :
    LocallyIntegrableOn (posConvolution f₁ f₂ (lsmul ℝ ℂ)) (Ici 0) := by
  rw [locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed]
  intro k hk hkC
  obtain ⟨R₀, hR₀⟩ := hkC.bddAbove
  set R : ℝ := max R₀ 0
  have hkR : k ⊆ Icc (0 : ℝ) R := fun x hx =>
    mem_Icc.mpr ⟨mem_Ici.mp (hk hx), (hR₀ hx).trans (le_max_left _ _)⟩
  set fR : ℝ → ℂ := (Icc (0 : ℝ) R).indicator f₁
  set gR : ℝ → E := (Icc (0 : ℝ) R).indicator f₂
  have hsubI : Icc (0 : ℝ) R ⊆ Ici 0 := fun t ht => mem_Ici.mpr (mem_Icc.mp ht).1
  have hfR : Integrable fR :=
    (h₁.integrableOn_compact_subset hsubI isCompact_Icc).integrable_indicator measurableSet_Icc
  have hgR : Integrable gR :=
    (h₂.integrableOn_compact_subset hsubI isCompact_Icc).integrable_indicator measurableSet_Icc
  have hpos := integrable_posConvolution (hfR.integrableOn (s := Ioi (0 : ℝ)))
    (hgR.integrableOn (s := Ioi (0 : ℝ))) (lsmul ℝ ℂ)
  refine IntegrableOn.mono_set (IntegrableOn.congr_fun_ae
    (hpos.integrableOn (s := Icc (0 : ℝ) R)) ?_) hkR
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact posConvolution_indicator_Icc hx

/-- If the Laplace integrals of `f₁` and `f₂` converge absolutely at `s₀`, so does that of their
one-sided convolution. GAPS 4.10, Synopsis 4.10(ii); Doetsch, Theorem 10.2, p. 47. -/
theorem LaplaceIntegrable.laplaceIntegrable_posConvolution {f₁ : ℝ → ℂ} {f₂ : ℝ → E} {s₀ : ℂ}
    (h₁ : LaplaceIntegrable f₁ s₀) (h₂ : LaplaceIntegrable f₂ s₀) :
    LaplaceIntegrable (posConvolution f₁ f₂ (lsmul ℝ ℂ)) s₀ := by
  rw [LaplaceIntegrable]
  have hpos := integrable_posConvolution h₁ h₂ (lsmul ℝ ℂ)
  refine IntegrableOn.congr_fun_ae (hpos.integrableOn (s := Ioi (0 : ℝ))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  exact posConvolution_cexp_smul f₁ f₂ s₀ t

/-- **Convolution theorem, absolute case**: if the Laplace integrals of `f₁` and `f₂` converge
absolutely at `s₀`, then `𝓛 (f₁ * f₂) = 𝓛 f₁ 𝓛 f₂` on `re s ≥ re s₀`. GAPS 4.10,
Synopsis 4.10(ii); Doetsch, Theorem 10.2, p. 47. -/
theorem LaplaceIntegrable.laplace_posConvolution [CompleteSpace E] {f₁ : ℝ → ℂ} {f₂ : ℝ → E}
    {s₀ : ℂ} (h₁ : LaplaceIntegrable f₁ s₀) (h₂ : LaplaceIntegrable f₂ s₀) {s : ℂ}
    (hs : s₀.re ≤ s.re) :
    laplace (posConvolution f₁ f₂ (lsmul ℝ ℂ)) s =
      laplace f₁ s • laplace f₂ s := by
  have h₁s := h₁.of_re_le hs
  have h₂s := h₂.of_re_le hs
  have hh := h₁s.laplaceIntegrable_posConvolution h₂s
  rw [hh.laplace_eq_integral, h₁s.laplace_eq_integral, h₂s.laplace_eq_integral]
  have hint := integral_posConvolution h₁s h₂s (lsmul ℝ ℂ)
  rw [lsmul_apply] at hint
  refine Eq.trans ?_ hint
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [← posConvolution_cexp_smul, posConvolution, indicator_of_mem hx]

/-- **Convolution theorem, mixed case**: if the Laplace integral of `f₁` converges absolutely and
that of `f₂` converges at `s₀`, the Laplace integral of the one-sided convolution converges to
`𝓛 f₁ 𝓛 f₂` at `s₀` and on `re s > re s₀`. GAPS 4.10, Synopsis 4.10(iii); Doetsch, Theorem 10.4,
p. 50. -/
theorem LaplaceIntegrable.hasLaplace_posConvolution [CompleteSpace E] {f₁ : ℝ → ℂ}
    {f₂ : ℝ → E} {s₀ s : ℂ} (h₁ : LaplaceIntegrable f₁ s₀) (h₂ : LaplaceConvergent f₂ s₀)
    (hs : s = s₀ ∨ s₀.re < s.re) :
    HasLaplace (posConvolution f₁ f₂ (lsmul ℝ ℂ)) s
      (laplace f₁ s • laplace f₂ s) := by
  -- BLOCKED: the partial-integral identity
  -- `∫₀^T e^{-s x} (f₁ * f₂)(x) dx = ∫₀^T e^{-s t} f₁(t) (∫₀^{T-t} e^{-s u} f₂) dt`
  -- needs a triangle Fubini for the product; Mathlib's `integral_posConvolution` requires both
  -- factors to be integrable, and the Mertens limit is the step after that identity.
  sorry

end SFIT.Laplace
