/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Laplace.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Group.Integral

/-!
# The two-sided Laplace transform, the Fourier transform and Parseval's identity

The two-sided Laplace integral converges on vertical strips; on a vertical line of absolute
convergence it is the Fourier transform (Mathlib normalization `e^{-2πixξ}`) of `e^{-xt} f(t)`,
and Plancherel gives Parseval's identity. Doetsch, *Introduction to the Theory and Application of
the Laplace Transformation*, Chapter 24, pp. 155–156, formula (24.13), p. 156, Theorem 31.7,
pp. 210–211, and Theorem 31.8, p. 212, restated with `y = 2πξ`. Synopsis 4.11 and 4.16;
`GAPS.md` entry 4.11.

## Main results

* `SFIT.Laplace.TwoSidedLaplaceConvergent.of_re_mem_Ioo`: the strip of convergence.
* `SFIT.Laplace.twoSidedLaplace_eq_fourier`: the Fourier form.
* `SFIT.Laplace.integral_norm_sq_twoSidedLaplace`: the two-sided Parseval identity.
* `SFIT.Laplace.laplaceIntegrable_of_integrableOn_sq`: absolute convergence from an `L²` weight.
* `SFIT.Laplace.integral_norm_sq_laplace`: the one-sided Parseval identity.
-/

public noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped FourierTransform Real

namespace SFIT.Laplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Strip of convergence** (Doetsch, Chapter 24, p. 155): if the two-sided Laplace integral
converges at `s₁` and `s₂`, it converges at every `s` with `re s₁ < re s < re s₂`. Synopsis
4.11(i). GAPS 4.11. -/
theorem TwoSidedLaplaceConvergent.of_re_mem_Ioo {f : ℝ → E} {s₁ s₂ s : ℂ}
    (h₁ : TwoSidedLaplaceConvergent f s₁) (h₂ : TwoSidedLaplaceConvergent f s₂)
    (hs : s.re ∈ Ioo s₁.re s₂.re) : TwoSidedLaplaceConvergent f s :=
  ⟨h₁.1.of_re_lt hs.1, h₂.2.of_re_lt (by simpa using hs.2)⟩

omit [CompleteSpace E] in
/-- **Fourier form of the two-sided transform** (Doetsch, formula (24.13), p. 156): if
`e^{-xt} f(t)` is integrable on `ℝ`, then `𝓛_II f (x + 2πiξ) = 𝓕 [e^{-xt} f(t)] (ξ)`, Mathlib's
Fourier transform. Synopsis 4.11(ii). GAPS 4.11. -/
theorem twoSidedLaplace_eq_fourier {f : ℝ → E} {x : ℝ}
    (hf : Integrable (fun t ↦ Real.exp (-(x * t)) • f t)) (ξ : ℝ) :
    twoSidedLaplace f (x + 2 * π * ξ * I) = 𝓕 (fun t ↦ Real.exp (-(x * t)) • f t) ξ := by
  set g : ℝ → E := fun t ↦ cexp (↑(-2 * π * t * ξ) * I) • (Real.exp (-(x * t)) • f t)
  have hg : Integrable g := hf.bdd_smul 1 (by fun_prop)
    (ae_of_all _ fun t ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  have hk : ∀ t : ℝ, cexp (-((x + 2 * π * ξ * I) * t)) • f t = g t := by
    intro t
    simp only [g, ← Complex.coe_smul, smul_smul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have h₁ : LaplaceIntegrable f (x + 2 * π * ξ * I) :=
    hg.integrableOn.congr_fun (fun t _ ↦ (hk t).symm) measurableSet_Ioi
  have h₂ : LaplaceIntegrable (fun t ↦ f (-t)) (-(x + 2 * π * ξ * I)) := by
    refine hg.comp_neg.integrableOn.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [← hk (-t)]
    push_cast
    ring_nf
  rw [twoSidedLaplace, h₁.laplace_eq_integral, h₂.laplace_eq_integral,
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hk t]
  have h₃ : ∫ t : ℝ in Ioi 0, cexp (-(-(x + 2 * π * ξ * I) * t)) • f (-t) =
      ∫ t : ℝ in Ioi 0, g (-t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [← hk (-t)]
    push_cast
    ring_nf
  rw [h₃, integral_comp_neg_Ioi, neg_zero, add_comm,
    intervalIntegral.integral_Iic_add_Ioi hg.integrableOn hg.integrableOn,
    Real.fourier_real_eq_integral_exp_smul]

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] in
/-- A function integrable on `(0, ∞)` and zero on `(-∞, 0)` is integrable on `ℝ`.
GAPS.md entry 4.16. Synopsis 4.16. -/
theorem integrable_of_integrableOn_Ioi_of_zero_Iio
    {F : Type*} [NormedAddCommGroup F] {φ : ℝ → F}
    (hpos : IntegrableOn φ (Ioi 0)) (hneg : ∀ t, t < 0 → φ t = 0) : Integrable φ := by
  have hIci : IntegrableOn φ (Ici 0) := by rwa [integrableOn_Ici_iff_integrableOn_Ioi]
  have hIio : IntegrableOn φ (Iio 0) :=
    integrableOn_zero.congr_fun (fun t ht ↦ (hneg t (mem_Iio.mp ht)).symm) measurableSet_Iio
  rw [← integrableOn_univ, ← Iio_union_Ici]
  exact hIio.union hIci

/-- **Parseval's identity for the two-sided transform** (Doetsch, Theorem 31.7, pp. 210–211): if
`e^{-xt} f(t)` is integrable and `e^{-2xt} |f(t)|²` is integrable on `ℝ`, then
`∫ e^{-2xt} |f(t)|² dt = ∫ |𝓛_II f (x + 2πiξ)|² dξ`. Synopsis 4.16. GAPS 4.11. -/
theorem integral_norm_sq_twoSidedLaplace {f : ℝ → ℂ} {x : ℝ}
    (h₁ : Integrable (fun t ↦ Real.exp (-(x * t)) • f t))
    (h₂ : Integrable (fun t ↦ Real.exp (-(2 * x * t)) * ‖f t‖ ^ 2)) :
    ∫ t, Real.exp (-(2 * x * t)) * ‖f t‖ ^ 2 =
      ∫ ξ : ℝ, ‖twoSidedLaplace f (x + 2 * π * ξ * I)‖ ^ 2 := by
  set g : ℝ → ℂ := fun t ↦ Real.exp (-(x * t)) • f t
  have hg2 : MemLp g 2 := by
    rw [memLp_two_iff_integrable_sq_norm h₁.aestronglyMeasurable]
    refine h₂.congr (ae_of_all _ fun t ↦ ?_)
    dsimp [g]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow, pow_two,
      pow_two, ← Real.exp_add, ← two_mul, mul_neg]
    congr 1
    rw [mul_assoc]
  have hnorm : lpNorm (𝓕 g) 2 volume = lpNorm g 2 volume := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, h₁.eLpNorm_fourier_two_eq hg2]
  have hsqφ {φ : ℝ → ℂ} (hφ : AEStronglyMeasurable φ) :
      ∫ t, ‖φ t‖ ^ 2 = (lpNorm φ 2 volume) ^ 2 := by
    have hI : 0 ≤ ∫ t, ‖φ t‖ ^ (2 : ℝ) := integral_nonneg fun _ ↦ by positivity
    rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hφ]
    simp only [ENNReal.toReal_ofNat]
    simp_rw [← Real.rpow_two]
    rw [← Real.rpow_mul hI, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), Real.rpow_one]
  have hsq : ∫ t, ‖g t‖ ^ 2 = ∫ ξ, ‖𝓕 g ξ‖ ^ 2 := by
    rw [hsqφ h₁.aestronglyMeasurable, hsqφ h₁.continuous_fourier.aestronglyMeasurable, hnorm]
  have hL : ∫ t, Real.exp (-(2 * x * t)) * ‖f t‖ ^ 2 = ∫ t, ‖g t‖ ^ 2 := by
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp [g]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow, pow_two,
      pow_two, ← Real.exp_add, ← two_mul, mul_neg]
    congr 1
    rw [mul_assoc]
  have hR : ∫ ξ : ℝ, ‖twoSidedLaplace f (x + 2 * π * ξ * I)‖ ^ 2 = ∫ ξ, ‖𝓕 g ξ‖ ^ 2 := by
    simp_rw [twoSidedLaplace_eq_fourier h₁]
    rfl
  rw [hL, hsq, hR]

/-- If `e^{-2x₂t} |f(t)|²` is integrable on `(0, ∞)`, the one-sided Laplace integral converges
absolutely for `re s > x₂` (Cauchy–Schwarz; Doetsch, Theorem 31.8, p. 212). Synopsis 4.16.
GAPS 4.11. -/
theorem laplaceIntegrable_of_integrableOn_sq {f : ℝ → ℂ} {x₂ : ℝ}
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (h : IntegrableOn (fun t ↦ Real.exp (-(2 * x₂ * t)) * ‖f t‖ ^ 2) (Ioi 0)) {s : ℂ}
    (hs : x₂ < s.re) : LaplaceIntegrable f s := by
  rw [laplaceIntegrable_iff_integrableOn_norm]
  refine ⟨hm, ?_⟩
  set δ : ℝ := s.re - x₂
  have hδ : 0 < δ := sub_pos.mpr hs
  let w : ℝ → ℝ := fun t ↦ Real.exp (-(δ * t))
  let g : ℝ → ℝ := fun t ↦ Real.exp (-(x₂ * t)) * ‖f t‖
  have hwmeas : AEStronglyMeasurable w (volume.restrict (Ioi 0)) :=
    (by fun_prop : Continuous w).continuousOn.aestronglyMeasurable measurableSet_Ioi
  have hgmeas : AEStronglyMeasurable g (volume.restrict (Ioi 0)) :=
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(x₂ * t))).aestronglyMeasurable.mul
      hm.norm)
  have hw : MemLp w 2 (volume.restrict (Ioi 0)) := by
    rw [memLp_two_iff_integrable_sq hwmeas]
    refine (integrableOn_exp_mul_Ioi (by linarith : -(2 * δ) < 0) 0).congr_fun ?_
      measurableSet_Ioi
    intro t _
    dsimp [w]
    rw [pow_two, ← Real.exp_add, ← two_mul, mul_neg, ← mul_assoc, neg_mul]
  have hg : MemLp g 2 (volume.restrict (Ioi 0)) := by
    rw [memLp_two_iff_integrable_sq hgmeas]
    refine h.congr_fun ?_ measurableSet_Ioi
    intro t _
    dsimp [g]
    rw [mul_pow, pow_two, pow_two, ← Real.exp_add, ← two_mul, mul_neg]
    congr 1
    rw [mul_assoc]
  have : ENNReal.HolderConjugate 2 2 := by
    rw [ENNReal.holderConjugate_iff, ← two_mul]
    exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
  have hint : IntegrableOn (fun t : ℝ ↦ w t * g t) (Ioi 0) := hw.integrable_mul hg
  refine hint.congr_fun ?_ measurableSet_Ioi
  intro t _
  dsimp [w, g]
  rw [← mul_assoc, ← Real.exp_add]
  congr 1
  have hsum : δ + x₂ = s.re := sub_add_cancel _ _
  rw [← neg_add, ← add_mul, hsum]

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] in
/-- A larger exponential weight stays integrable on `(0, ∞)` when `x₂ < x`.
GAPS.md entry 4.16. Synopsis 4.16. -/
theorem integrableOn_exp_weight_sq_of_lt {f : ℝ → ℂ} {x₂ x : ℝ}
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (h : IntegrableOn (fun t ↦ Real.exp (-(2 * x₂ * t)) * ‖f t‖ ^ 2) (Ioi 0)) (hx : x₂ < x) :
    IntegrableOn (fun t ↦ Real.exp (-(2 * x * t)) * ‖f t‖ ^ 2) (Ioi 0) := by
  let w : ℝ → ℝ := fun t ↦ Real.exp (-(2 * x * t)) * ‖f t‖ ^ 2
  have hw : IntegrableOn w (Ioi 0) := by
    have hsq : AEStronglyMeasurable (fun t : ℝ ↦ ‖f t‖ ^ 2) (volume.restrict (Ioi 0)) :=
      (by fun_prop : Continuous fun r : ℝ ↦ r ^ 2).comp_aestronglyMeasurable hm.norm
    have hmeas : AEStronglyMeasurable w (volume.restrict (Ioi 0)) :=
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(2 * x * t))).continuousOn
        |>.aestronglyMeasurable measurableSet_Ioi).mul hsq
    refine Integrable.mono h hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
    have hexp : Real.exp (-(2 * x * t)) ≤ Real.exp (-(2 * x₂ * t)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [mul_assoc, mul_assoc, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx.le ht0) two_pos.le
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)),
      Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right hexp (sq_nonneg _)
  exact hw

/-- **Parseval's identity for the one-sided transform** (Doetsch, Theorem 31.8, p. 212): if
`e^{-2x₂t} |f(t)|²` is integrable on `(0, ∞)` and `x > x₂`, then
`∫₀^∞ e^{-2xt} |f(t)|² dt = ∫ |𝓛 f (x + 2πiξ)|² dξ`. Synopsis 4.16. GAPS 4.11. -/
theorem integral_norm_sq_laplace {f : ℝ → ℂ} {x₂ x : ℝ}
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (h : IntegrableOn (fun t ↦ Real.exp (-(2 * x₂ * t)) * ‖f t‖ ^ 2) (Ioi 0)) (hx : x₂ < x) :
    ∫ t in Ioi 0, Real.exp (-(2 * x * t)) * ‖f t‖ ^ 2 =
      ∫ ξ : ℝ, ‖laplace f (x + 2 * π * ξ * I)‖ ^ 2 := by
  set f₀ : ℝ → ℂ := (Ici 0).indicator f
  have hLap : LaplaceIntegrable f x :=
    laplaceIntegrable_of_integrableOn_sq hm h (by rw [ofReal_re]; exact hx)
  have hkernel (t : ℝ) : cexp (-((x : ℂ) * t)) = (Real.exp (-(x * t)) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  have hIoi : IntegrableOn (fun t : ℝ ↦ Real.exp (-(x * t)) • f t) (Ioi 0) := by
    refine hLap.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp
    rw [hkernel]
  have h₁ : Integrable (fun t ↦ Real.exp (-(x * t)) • f₀ t) := by
    refine integrable_of_integrableOn_Ioi_of_zero_Iio
      (hIoi.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi) ?_
    · simp [f₀, (mem_Ioi.mp ht).le]
    · intro t ht
      simp [f₀, not_le_of_gt ht]
  let w : ℝ → ℝ := fun t ↦ Real.exp (-(2 * x * t)) * ‖f t‖ ^ 2
  have hw : IntegrableOn w (Ioi 0) := integrableOn_exp_weight_sq_of_lt hm h hx
  have h₂ : Integrable (fun t ↦ Real.exp (-(2 * x * t)) * ‖f₀ t‖ ^ 2) := by
    let φ : ℝ → ℝ := fun t ↦ Real.exp (-(2 * x * t)) * ‖f₀ t‖ ^ 2
    have hpos : IntegrableOn φ (Ioi 0) := by
      refine hw.congr_fun ?_ measurableSet_Ioi
      intro t ht
      simp [w, φ, f₀, (mem_Ioi.mp ht).le]
    have hneg : ∀ t, t < 0 → φ t = 0 := by
      intro t ht
      simp [φ, f₀, indicator_of_notMem (notMem_Ici.mpr ht)]
    exact integrable_of_integrableOn_Ioi_of_zero_Iio hpos hneg
  have hP := integral_norm_sq_twoSidedLaplace h₁ h₂
  have hfun : (fun t ↦ Real.exp (-(2 * x * t)) * ‖f₀ t‖ ^ 2) =
      (Ici 0).indicator w := by
    ext t
    by_cases ht : 0 ≤ t
    · simp [w, f₀, indicator, ht]
    · simp [w, f₀, indicator, ht]
  rw [hfun, integral_indicator measurableSet_Ici, setIntegral_congr_set Ioi_ae_eq_Ici.symm] at hP
  simpa [f₀, laplace_eq_twoSidedLaplace_indicator] using hP

end SFIT.Laplace
