/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Fourier.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import SFIT.Fourier.Pairs
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import SFIT.Fourier.L2
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Sampling functions with Fourier support in the unit interval centered at zero

The sinc expansion follows from TauCeti's `MeasureTheory.MemLp.hasSum_fourierCoeff_mul`
on the unit circle. The energy identity for the samples uses Mathlib's
`hasSum_sq_fourierCoeffOn` and Plancherel. We also state the oversampling formula.
Synopsis 2.11, GAPS.md entry 2.11. Stein–Shakarchi, Exercise 20, p. 167.
-/

public noncomputable section

open MeasureTheory Module Filter Topology Set FourierTransform
open scoped FourierTransform Real ENNReal SchwartzMap

namespace SFIT.Fourier

/-! ### The sampling theorem -/

open scoped RealInnerProductSpace

/-- Quadratic decay ensures both integrability and square integrability.
Synopsis 2.11, GAPS.md entry 2.11. Stein–Shakarchi, Exercise 20, p. 167. -/
private theorem sampling_integrable {f : ℝ → ℂ} (hc : Continuous f) {A : ℝ}
    (hA : ∀ x, ‖f x‖ ≤ A * (1 + x ^ 2)⁻¹) : Integrable f ∧ MemLp f 2 := by
  have hd : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume)
      (r := 2) (by simp)
    norm_num [Real.norm_eq_abs, Real.rpow_neg_one] at h
    exact h
  have h1 := (hd.const_mul A).mono' hc.aestronglyMeasurable (ae_of_all _ hA)
  refine ⟨h1, (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr ?_⟩
  refine (h1.norm.const_mul A).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  have ha : 0 ≤ A := by simpa using (norm_nonneg _).trans (hA 0)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right ((hA x).trans (mul_le_of_le_one_right ha
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))))) (norm_nonneg _)

/-- A continuous transform supported on the sampling interval belongs to L¹ and L².
Synopsis 2.11, GAPS.md entry 2.11. Stein–Shakarchi, Exercise 20, p. 167. -/
private theorem sampling_fourier {f : ℝ → ℂ} (hf : Integrable f)
    (hs : ∀ ξ, 1 / 2 < |ξ| → 𝓕 f ξ = 0) : Integrable (𝓕 f) ∧ MemLp (𝓕 f) 2 := by
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous (e := 𝐞) (μ := (volume : Measure ℝ))
      (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner hf
  have hk : HasCompactSupport (𝓕 f) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2))
      fun x hx => abs_le.mp (le_of_not_gt fun h => hx (hs x h))
  exact ⟨hc.integrable_of_hasCompactSupport hk, hc.memLp_of_hasCompactSupport hk⟩

/-- Fourier inversion reduces to the frequency interval of length one.
Synopsis 2.11, GAPS.md entry 2.11. Stein–Shakarchi, Exercise 20, p. 167. -/
private theorem sampling_integral {f : ℝ → ℂ} (hc : Continuous f) (hf : Integrable f)
    (hs : ∀ ξ, 1 / 2 < |ξ| → 𝓕 f ξ = 0) (x : ℝ) :
    (∫ ξ in -(1 / 2 : ℝ)..1 / 2, Complex.exp (2 * π * Complex.I * x * ξ) * 𝓕 f ξ) = f x := by
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero, ← congrFun
      (hc.fourierInv_fourier_eq hf (sampling_fourier hf hs).1) x,
    Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  · refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only
    rw [smul_eq_mul]
    push_cast
    ring_nf
  · intro ξ hξ
    rw [hs ξ (lt_of_not_ge (mt abs_le.mp hξ)), mul_zero]

/-- Explicit Fourier coefficients on the frequency interval of length one.
Synopsis 2.11, GAPS.md entry 2.11. Stein–Shakarchi, Exercise 20, p. 167. -/
private theorem sampling_coeff (g : ℝ → ℂ) (n : ℤ) :
    fourierCoeffOn (by norm_num : -(1 / 2 : ℝ) < 1 / 2) g n =
      ∫ ξ in -(1 / 2 : ℝ)..1 / 2, Complex.exp (2 * π * Complex.I * (-n) * ξ) * g ξ := by
  rw [fourierCoeffOn_eq_integral, show (1 / 2 : ℝ) - -(1 / 2) = 1 by norm_num,
    div_one, one_smul]
  refine intervalIntegral.integral_congr fun ξ _ => ?_
  rw [fourier_coe_apply, Complex.ofReal_one, div_one, Int.cast_neg, smul_eq_mul]

/-- **The sampling theorem** (Synopsis 2.11; `GAPS.md` entry 2.11): if `f : ℝ → ℂ` is continuous,
`|f(x)| ≤ A (1 + x²)⁻¹`, and `𝓕 f(ξ) = 0` for `|ξ| > 1 / 2`, then
`f(x) = ∑_{n ∈ ℤ} f(n) sinc(π(x - n))` for every `x`, the series converging absolutely.
Stein–Shakarchi, *Fourier Analysis*, Exercise 20, p. 167. -/
theorem hasSum_sinc_sampling {f : ℝ → ℂ} (hc : Continuous f) {A : ℝ}
    (hA : ∀ x, ‖f x‖ ≤ A * (1 + x ^ 2)⁻¹) (hs : ∀ ξ, 1 / 2 < |ξ| → 𝓕 f ξ = 0) (x : ℝ) :
    HasSum (fun n : ℤ => f n * Real.sinc (π * (x - n))) (f x) := by
  have hf := (sampling_integrable hc hA).1
  let g (ξ : ℝ) := Complex.exp (2 * π * Complex.I * x * ξ)
  let a := -(1 / 2 : ℝ)
  have ha : a + 1 = 1 / 2 := by norm_num [a]
  have hg : MemLp g 2 (volume.restrict (Ioc a (a + 1))) := by
    refine MemLp.of_bound (by unfold g; fun_prop) 1 (ae_of_all _ fun ξ => ?_)
    simp [g, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hF := (sampling_fourier hf hs).2.restrict (Ioc a (a + 1))
  -- TauCeti gives the coefficient of order zero of the product on the circle.
  have h := hF.memLp_liftIoc.haarAddCircle.hasSum_fourierCoeff_mul
    hg.memLp_liftIoc.haarAddCircle 0
  have hprod : AddCircle.liftIoc 1 a (𝓕 f) * AddCircle.liftIoc 1 a g =
      AddCircle.liftIoc 1 a (𝓕 f * g) := rfl
  rw [hprod] at h
  simp only [fourierCoeff_liftIoc_eq, ha, zero_sub, a, sampling_coeff] at h
  have h0 : (∫ ξ in -(1 / 2 : ℝ)..1 / 2,
      Complex.exp (2 * π * Complex.I * (-(↑(0 : ℤ)) : ℂ) * ξ) * (𝓕 f * g) ξ) = f x := by
    simpa [g, mul_comm] using sampling_integral hc hf hs x
  rw [h0] at h
  refine ((Equiv.neg ℤ).hasSum_iff.mpr h).congr_fun fun n => ?_
  simp only [Function.comp_apply, Equiv.neg_apply, Int.cast_neg, Complex.ofReal_neg, neg_neg,
    ← Complex.ofReal_intCast]
  rw [sampling_integral hc hf hs]
  congr 1
  have hi := fourier_indicator_Icc_symm (a := 1 / 2) (by norm_num) (-(x - n))
  rw [Real.fourier_real_eq_integral_exp_smul] at hi
  simp_rw [← Set.indicator_smul] at hi
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)] at hi
  norm_num [show ∀ y : ℝ, 2 * π * (1 / 2) * y = π * y by intro; ring] at hi
  rw [← neg_sub x (n : ℝ), mul_neg, Real.sinc_neg] at hi
  rw [← hi]
  refine intervalIntegral.integral_congr fun ξ _ => ?_
  unfold g
  rw [← Complex.exp_add]
  push_cast
  ring_nf

/-- **Parseval's identity for the samples** (Synopsis 2.11; `GAPS.md` entry 2.11): under the
hypotheses of `SFIT.Fourier.hasSum_sinc_sampling`, `∫ |f|² = ∑_{n ∈ ℤ} |f(n)|²`.
Stein–Shakarchi, *Fourier Analysis*, Exercise 20, p. 167. -/
theorem hasSum_norm_sq_sampling {f : ℝ → ℂ} (hc : Continuous f) {A : ℝ}
    (hA : ∀ x, ‖f x‖ ≤ A * (1 + x ^ 2)⁻¹) (hs : ∀ ξ, 1 / 2 < |ξ| → 𝓕 f ξ = 0) :
    HasSum (fun n : ℤ => ‖f n‖ ^ 2) (∫ x, ‖f x‖ ^ 2) := by
  obtain ⟨hf, h2⟩ := sampling_integrable hc hA
  have h := hasSum_sq_fourierCoeffOn (by norm_num : -(1 / 2 : ℝ) < 1 / 2)
    ((sampling_fourier hf hs).2.restrict _)
  rw [show (1 / 2 : ℝ) - -(1 / 2) = 1 by norm_num, inv_one, one_smul,
    intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero] at h
  · have hh := Lp.inner_fourier_eq (h2.toLp f) (h2.toLp f)
    rw [L2.inner_def, L2.inner_def] at hh
    simp_rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at hh
    simp_rw [← Complex.ofReal_pow, integral_complex_ofReal,
      Complex.ofReal_inj] at hh
    have he : (∫ x, ‖𝓕 f x‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
      refine Eq.trans (integral_congr_ae ?_) (hh.trans (integral_congr_ae ?_))
      · filter_upwards [fourier_ae_eq_coe_fourierLp (memLp_one_iff_integrable.mpr hf) h2]
          with x hx using by rw [hx]
      · filter_upwards [h2.coeFn_toLp] with x hx using by rw [hx]
    rw [he] at h
    refine ((Equiv.neg ℤ).hasSum_iff.mpr h).congr_fun fun n => ?_
    simp only [Function.comp_apply, Equiv.neg_apply, sampling_coeff, Int.cast_neg,
      Complex.ofReal_neg, neg_neg, ← Complex.ofReal_intCast]
    rw [sampling_integral hc hf hs]
  · intro ξ hξ
    rw [hs ξ (lt_of_not_ge (mt abs_le.mp hξ)), norm_zero, zero_pow (by decide)]

/-- **Oversampling** (Synopsis 2.11; `GAPS.md` entry 2.11): under the hypotheses of
`SFIT.Fourier.hasSum_sinc_sampling` and for `c > 1`,
`f(x) = ∑_{n ∈ ℤ} c⁻¹ f(n/c) K_c(x - n/c)` with the oversampling kernel
`K_c(y) = (cos πy - cos πcy)/(π²(c - 1)y²)` (`SFIT.Fourier.oversamplingKernel`).
Stein–Shakarchi, *Fourier Analysis*, Exercise 20, p. 167. -/
theorem hasSum_oversampling {f : ℝ → ℂ} (hc : Continuous f) {A : ℝ}
    (hA : ∀ x, ‖f x‖ ≤ A * (1 + x ^ 2)⁻¹) (hs : ∀ ξ, 1 / 2 < |ξ| → 𝓕 f ξ = 0)
    {c : ℝ} (hc1 : 1 < c) (x : ℝ) :
    HasSum (fun n : ℤ => c⁻¹ * f (n / c) * oversamplingKernel c (x - n / c)) (f x) := by
  sorry

end SFIT.Fourier
