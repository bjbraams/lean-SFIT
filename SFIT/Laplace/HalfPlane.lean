/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Laplace.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The half-plane of convergence: examples and the growth of the primitive

The foundational layer (`SFIT.Laplace.Basic.Primitive`, `SFIT.Laplace.Basic.Abscissa`) proves the
primitive representation and the half-planes of convergence and of absolute convergence
(synopsis 4.1(i)–(iii)). This file adds the examples of synopsis 4.1(iv) and the
characterization of the abscissa of convergence by the growth of the primitive (synopsis 4.3).

## Main results

* `SFIT.Laplace.laplaceIntegrable_inv_one_add_sq_mul_I`: `(1 + t²)⁻¹` converges absolutely on
  the whole line `re s = 0`.
* `SFIT.Laplace.laplaceAbscissaOfConv_inv_one_add`,
  `SFIT.Laplace.not_laplaceConvergent_inv_one_add_zero`,
  `SFIT.Laplace.laplaceConvergent_inv_one_add_mul_I`: `(1 + t)⁻¹` has `σ_c = 0`, diverges at
  `0`, and converges at every `iy` with `y ≠ 0`.
* `SFIT.Laplace.exists_laplaceAbscissaOfConv_eq_bot_of_abscissaOfAbsConv_eq_top` (admitted):
  Doetsch's function converging everywhere and absolutely nowhere.
* `SFIT.Laplace.laplaceAbscissaOfConv_eq_expGrowthBound` (admitted): `σ_c(f) = ω(Φ - Φ_∞)`.

GAPS 4.1 and 4.3.
-/

public noncomputable section

open MeasureTheory Filter Set Topology Complex Asymptotics

namespace SFIT.Laplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

section Examples

/-- `(1 + t²)⁻¹` has an absolutely convergent Laplace integral at every point `iy` of the
imaginary axis (Doetsch, Theorem 3.5 and the examples, p. 17). Synopsis 4.1(iv). GAPS 4.1. -/
theorem laplaceIntegrable_inv_one_add_sq_mul_I (y : ℝ) :
    LaplaceIntegrable (fun t : ℝ ↦ ((1 + t ^ 2 : ℝ) : ℂ)⁻¹) (y * I) := by
  rw [laplaceIntegrable_iff_integrableOn_norm]
  refine ⟨(Measurable.aestronglyMeasurable (by fun_prop)), ?_⟩
  refine (integrable_inv_one_add_sq.integrableOn).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  have : 0 < 1 + t ^ 2 := by positivity
  simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, zero_mul,
    neg_zero, Real.exp_zero, one_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg this.le]

/-- `(↑(1 + t))⁻¹ = ↑((1 + t)⁻¹)`. GAPS.md entry 4.1. Synopsis 4.1. -/
theorem inv_one_add_ofReal (t : ℝ) : ((1 + t : ℝ) : ℂ)⁻¹ = (((1 + t)⁻¹ : ℝ) : ℂ) :=
  (ofReal_inv _).symm

/-- `(1 + t)⁻¹` is not integrable on `(0, ∞)`. GAPS.md entry 4.1. Synopsis 4.1. -/
theorem not_integrableOn_Ioi_inv_one_add :
    ¬ IntegrableOn (fun t : ℝ ↦ (1 + t)⁻¹) (Ioi 0) := by
  have hderiv (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) ((1 + t)⁻¹) t := by
    have hne : 1 + t ≠ 0 := by linarith
    have hcomp := (Real.hasDerivAt_log hne).comp t
      ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t))
    have htrans : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) ((1 + t)⁻¹ * (0 + 1)) t :=
      hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    simpa [zero_add, mul_one] using htrans
  have hdiff : ∀ᶠ t in atTop, DifferentiableAt ℝ (fun x : ℝ ↦ Real.log (1 + x)) t := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
    exact (hderiv t (mem_Ioi.mp ht)).differentiableAt
  have htend : Tendsto (fun t : ℝ ↦ ‖Real.log (1 + t)‖) atTop atTop :=
    tendsto_norm_atTop_atTop.comp (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id))
  have hbig : deriv (fun t : ℝ ↦ Real.log (1 + t)) =O[atTop] fun t : ℝ ↦ (1 + t)⁻¹ := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
    rw [(hderiv t (mem_Ioi.mp ht)).deriv]
    exact le_mul_of_one_le_left (norm_nonneg _) le_rfl
  have hIci := not_integrableOn_of_tendsto_norm_atTop_of_deriv_isBigO_filter atTop
    (Ici_mem_atTop (0 : ℝ)) hdiff htend hbig
  rw [IntegrableOn, restrict_Ioi_eq_restrict_Ici]
  exact hIci

/-- For `x > 0`, `(1 + t)⁻¹` has an absolutely convergent Laplace integral at `x`.
GAPS.md entry 4.1. Synopsis 4.1. -/
theorem laplaceIntegrable_inv_one_add_of_pos {x : ℝ} (hx : 0 < x) :
    LaplaceIntegrable (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ)⁻¹) x := by
  rw [funext inv_one_add_ofReal, laplaceIntegrable_iff_integrableOn_norm, ofReal_re]
  refine ⟨?_, ?_⟩
  · exact (continuous_ofReal.comp_continuousOn
      ((continuousOn_const.add continuousOn_id).inv₀ fun t ht ↦
        (add_pos_of_pos_of_nonneg one_pos (mem_Ioi.mp ht).le).ne')).aestronglyMeasurable
      measurableSet_Ioi
  · have hdom : IntegrableOn (fun t : ℝ ↦ Real.exp ((-x) * t)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) 0
    refine Integrable.mono hdom ?_ ?_
    · have hexp : Continuous fun t : ℝ ↦ Real.exp (-(x * t)) := by fun_prop
      have hinv : ContinuousOn (fun t : ℝ ↦ (1 + t)⁻¹) (Ioi 0) :=
        (continuousOn_const.add continuousOn_id).inv₀ fun t ht ↦
          (add_pos_of_pos_of_nonneg one_pos (mem_Ioi.mp ht).le).ne'
      exact (hexp.continuousOn.mul (continuous_norm.comp_continuousOn
        (continuous_ofReal.comp_continuousOn hinv))).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
      have hpos : 0 < 1 + t := add_pos_of_pos_of_nonneg one_pos ht0
      have hinv : (1 + t)⁻¹ ≤ 1 := by
        rw [← inv_one]
        exact inv_anti₀ one_pos (by linarith)
      rw [neg_mul, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)),
        Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le hinv

/-- For `x ≤ 0`, `(1 + t)⁻¹` is not Laplace-integrable at `x`. GAPS.md entry 4.1. Synopsis 4.1. -/
theorem not_laplaceIntegrable_inv_one_add_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    ¬ LaplaceIntegrable (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ)⁻¹) x := by
  rw [funext inv_one_add_ofReal, laplaceIntegrable_iff_integrableOn_norm, ofReal_re]
  rintro ⟨-, hi⟩
  refine not_integrableOn_Ioi_inv_one_add (Integrable.mono hi ?_ ?_)
  · exact (continuousOn_const.add continuousOn_id).inv₀
      (fun t ht ↦ (add_pos_of_pos_of_nonneg one_pos (mem_Ioi.mp ht).le).ne')
      |>.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
    have hpos : 0 < 1 + t := add_pos_of_pos_of_nonneg one_pos ht0
    have hexp : 1 ≤ Real.exp (-(x * t)) :=
      Real.one_le_exp (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hx ht0))
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)),
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    exact le_mul_of_one_le_left (inv_nonneg.mpr hpos.le) hexp

/-- `(1 + t)⁻¹` has abscissa of convergence `0` (Doetsch, Theorem 3.5 and the examples, p. 17;
ABHN, Example 1.4.2, p. 28). Synopsis 4.1(iv). GAPS 4.1. -/
theorem laplaceAbscissaOfConv_inv_one_add :
    laplaceAbscissaOfConv (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ)⁻¹) = 0 := by
  rw [funext inv_one_add_ofReal]
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi 0)] (fun t : ℝ ↦ (1 + t)⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact inv_nonneg.mpr (add_nonneg zero_le_one (mem_Ioi.mp ht).le)
  rw [laplaceAbscissaOfConv_ofReal_of_nonneg hnonneg]
  apply le_antisymm
  · refine laplaceAbscissaOfAbsConv_le_of_forall_lt fun x hx ↦ ?_
    have hint := laplaceIntegrable_inv_one_add_of_pos (EReal.coe_lt_coe_iff.mp hx)
    rwa [funext inv_one_add_ofReal] at hint
  · rw [laplaceAbscissaOfAbsConv_def]
    refine le_sInf fun y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := hy
    have hx0 : 0 ≤ x := by
      by_contra hlt
      have hint := hx
      rw [← funext inv_one_add_ofReal] at hint
      exact not_laplaceIntegrable_inv_one_add_of_nonpos (le_of_not_ge hlt) hint
    exact EReal.coe_le_coe_iff.mpr hx0

/-- The Laplace integral of `(1 + t)⁻¹` diverges at `s = 0` (Doetsch, p. 17). Synopsis
4.1(iv). GAPS 4.1. -/
theorem not_laplaceConvergent_inv_one_add_zero :
    ¬ LaplaceConvergent (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ)⁻¹) 0 := by
  intro h
  rw [funext inv_one_add_ofReal] at h
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi 0)] (fun t : ℝ ↦ (1 + t)⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact inv_nonneg.mpr (add_nonneg zero_le_one (mem_Ioi.mp ht).le)
  have hint := h.laplaceIntegrable_ofReal_of_nonneg hnonneg
  rw [← funext inv_one_add_ofReal] at hint
  exact not_laplaceIntegrable_inv_one_add_of_nonpos le_rfl hint

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] in
/-- `(1 + t)⁻²` is integrable on `(0, ∞)`. GAPS.md entry 4.1. Synopsis 4.1. -/
theorem integrableOn_Ioi_inv_one_add_sq :
    IntegrableOn (fun t : ℝ ↦ ((1 + t)⁻¹ : ℝ) ^ 2) (Ioi 0) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ ((1 + t)⁻¹ : ℝ) ^ 2) (Icc (0 : ℝ) 1) :=
    ((continuousOn_const.add continuousOn_id).inv₀ fun t ht ↦
      (add_pos_of_pos_of_nonneg one_pos (mem_Icc.mp ht).1).ne').pow _
  have hhead : IntegrableOn (fun t : ℝ ↦ ((1 + t)⁻¹ : ℝ) ^ 2) (Ioc (0 : ℝ) 1) :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have htail : IntegrableOn (fun t : ℝ ↦ ((1 + t)⁻¹ : ℝ) ^ 2) (Ioi (1 : ℝ)) := by
    refine Integrable.mono
      (integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) one_pos) ?_ ?_
    · have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ ((1 + t)⁻¹) ^ 2)
          (volume.restrict (Ioi (1 : ℝ))) :=
        (((continuousOn_const.add continuousOn_id).inv₀ fun t ht ↦
          (add_pos_of_pos_of_nonneg one_pos
            (zero_le_one.trans (mem_Ioi.mp ht).le)).ne').pow _).aestronglyMeasurable
          measurableSet_Ioi
      exact hmeas
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 ≤ t := zero_le_one.trans (mem_Ioi.mp ht).le
      have hpow : t ^ 2 ≤ (1 + t) ^ 2 :=
        pow_le_pow_left₀ ht0 (le_add_of_nonneg_left zero_le_one) 2
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg ht0 _)]
      rw [inv_pow, Real.rpow_neg ht0, Real.rpow_two]
      exact inv_anti₀ (sq_pos_of_pos (one_pos.trans (mem_Ioi.mp ht))) hpow
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact hhead.union htail

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] in
/-- Derivative of `t ↦ ((1 + t) : ℂ)⁻¹` for `t > -1`. GAPS.md entry 4.1. Synopsis 4.1. -/
theorem hasDerivAt_inv_one_add (t : ℝ) (ht : -1 < t) :
    HasDerivAt (fun x : ℝ ↦ ((1 + x : ℝ) : ℂ)⁻¹) (-((1 + t : ℝ) : ℂ)⁻¹ ^ 2) t := by
  have hne : (1 + t : ℝ) ≠ 0 := by linarith
  have hreal := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).inv hne
  refine (hreal.ofReal_comp.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · dsimp
    exact inv_one_add_ofReal x
  · rw [zero_add, Pi.add_apply, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_pow, div_eq_mul_inv, neg_one_mul, ← inv_pow]

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] in
/-- Derivative of `t ↦ e^{-s t} (-s)⁻¹`, equal to `e^{-s t}`. GAPS.md entry 4.1. Synopsis 4.1. -/
theorem hasDerivAt_cexp_mul_inv_neg (s : ℂ) (hs : s ≠ 0) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ cexp (-(s * x)) * (-s)⁻¹) (cexp (-(s * t))) t := by
  have hraw := ((hasDerivAt_id (t : ℂ)).const_mul s).neg
  have hlin : HasDerivAt (fun z : ℂ ↦ -(s * z)) (-s) (t : ℂ) :=
    (hraw.congr_deriv (by rw [mul_one])).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [Pi.neg_apply])
  refine (hlin.cexp.comp_ofReal.mul_const ((-s)⁻¹)).congr_deriv ?_
  rw [mul_assoc, mul_inv_cancel₀ (neg_ne_zero.mpr hs), mul_one]

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] in
/-- Integration by parts for `∫₀^T e^{-i y t} (1 + t)⁻¹`. GAPS.md entry 4.1. Synopsis 4.1. -/
theorem intervalIntegral_cexp_smul_inv_one_add {y : ℝ} (hy : y ≠ 0) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, cexp (-((y * I) * t)) • ((1 + t : ℝ) : ℂ)⁻¹ =
      ((1 + T : ℝ) : ℂ)⁻¹ * (cexp (-((y * I) * T)) * (-(y * I))⁻¹) -
        ((1 : ℝ) : ℂ)⁻¹ * (cexp 0 * (-(y * I))⁻¹) -
        ∫ t in (0 : ℝ)..T, (-(((1 + t : ℝ) : ℂ)⁻¹ ^ 2)) *
          (cexp (-((y * I) * t)) * (-(y * I))⁻¹) := by
  set s : ℂ := y * I
  have hs : s ≠ 0 := by
    dsimp [s]
    exact mul_ne_zero (ofReal_ne_zero.mpr hy) I_ne_zero
  let u : ℝ → ℂ := fun t ↦ ((1 + t : ℝ) : ℂ)⁻¹
  let v : ℝ → ℂ := fun t ↦ cexp (-(s * t)) * (-s)⁻¹
  let u' : ℝ → ℂ := fun t ↦ -(((1 + t : ℝ) : ℂ)⁻¹ ^ 2)
  have hu : ∀ x ∈ uIcc (0 : ℝ) T, HasDerivAt u (u' x) x := by
    intro x hx
    rw [uIcc_of_le hT] at hx
    exact hasDerivAt_inv_one_add x
      (lt_of_lt_of_le (neg_lt_zero.mpr one_pos) (mem_Icc.mp hx).1)
  have hv : ∀ x ∈ uIcc (0 : ℝ) T, HasDerivAt v (cexp (-(s * x))) x :=
    fun x _ ↦ hasDerivAt_cexp_mul_inv_neg s hs x
  have hu' : IntervalIntegrable u' volume 0 T := by
    have hreal : ContinuousOn (fun t : ℝ ↦ ((1 + t)⁻¹) ^ 2) (Ici 0) :=
      ((continuousOn_const.add continuousOn_id).inv₀ fun t ht ↦
        (add_pos_of_pos_of_nonneg one_pos (mem_Ici.mp ht)).ne').pow _
    have hbase : IntervalIntegrable
        (fun t : ℝ ↦ Complex.ofReal (-(((1 + t)⁻¹) ^ 2))) volume 0 T := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (continuous_ofReal.comp_continuousOn
        (continuous_neg.comp_continuousOn hreal)).mono ?_
      rw [uIcc_of_le hT]
      exact Icc_subset_Ici_self
    have heq : (fun t : ℝ ↦ Complex.ofReal (-(((1 + t)⁻¹) ^ 2))) = u' := by
      funext t
      dsimp [u']
      rw [Complex.ofReal_neg, Complex.ofReal_pow, inv_one_add_ofReal]
    exact heq ▸ hbase
  have hv' : IntervalIntegrable (fun x : ℝ ↦ cexp (-(s * x))) volume 0 T :=
    (continuous_cexp_neg_mul s).intervalIntegrable 0 T
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  simpa [u, v, u', s, smul_eq_mul, mul_comm] using hparts

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] in
/-- The integrated term `-(1 + t)⁻² e^{-i y t} (-i y)⁻¹` is integrable on `(0, ∞)`.
GAPS.md entry 4.1. Synopsis 4.1. -/
theorem integrableOn_inv_one_add_sq_mul_cexp {y : ℝ} :
    IntegrableOn (fun t : ℝ ↦ (-(((1 + t : ℝ) : ℂ)⁻¹ ^ 2)) *
      (cexp (-((y * I) * t)) * (-(y * I))⁻¹)) (Ioi 0) := by
  set s : ℂ := y * I
  have hsre : s.re = 0 := by
    simp only [s, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self]
  let u' : ℝ → ℂ := fun t ↦ -(((1 + t : ℝ) : ℂ)⁻¹ ^ 2)
  let v : ℝ → ℂ := fun t ↦ cexp (-(s * t)) * (-s)⁻¹
  refine Integrable.mono (integrableOn_Ioi_inv_one_add_sq.const_mul ‖(-s)⁻¹‖) ?_ ?_
  · have hreal : ContinuousOn (fun t : ℝ ↦ ((1 + t)⁻¹) ^ 2) (Ioi 0) :=
      ((continuousOn_const.add continuousOn_id).inv₀ fun t ht ↦
        (add_pos_of_pos_of_nonneg one_pos (mem_Ioi.mp ht).le).ne').pow _
    have hbase : ContinuousOn (fun t : ℝ ↦ Complex.ofReal (-(((1 + t)⁻¹) ^ 2))) (Ioi 0) :=
      continuous_ofReal.comp_continuousOn (continuous_neg.comp_continuousOn hreal)
    have heq : (fun t : ℝ ↦ Complex.ofReal (-(((1 + t)⁻¹) ^ 2))) = u' := by
      funext t
      dsimp [u']
      rw [Complex.ofReal_neg, Complex.ofReal_pow, inv_one_add_ofReal]
    have hu' : ContinuousOn u' (Ioi 0) := heq ▸ hbase
    have hv : ContinuousOn v (Ioi 0) :=
      (continuous_cexp_neg_mul s).continuousOn.mul continuousOn_const
    exact (hu'.mul hv).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
    dsimp [u', v]
    rw [norm_mul, norm_mul, norm_neg, norm_pow, norm_cexp_neg_mul, hsre, zero_mul, neg_zero,
      Real.exp_zero, one_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (add_nonneg zero_le_one ht0), mul_comm]
    exact le_abs_self _

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] in
/-- The boundary term of the integration by parts tends to `0`. GAPS.md entry 4.1. Synopsis 4.1. -/
theorem tendsto_inv_one_add_mul_cexp_zero {y : ℝ} :
    Tendsto (fun T : ℝ ↦ ((1 + T : ℝ) : ℂ)⁻¹ * (cexp (-((y * I) * T)) * (-(y * I))⁻¹))
      atTop (𝓝 0) := by
  set s : ℂ := y * I
  have hsre : s.re = 0 := by
    simp only [s, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have htend := ((tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)).const_mul ‖(-s)⁻¹‖)
  rw [mul_zero] at htend
  refine Tendsto.congr' ?_ htend
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  rw [Function.comp_apply, id, norm_mul, norm_mul, norm_cexp_neg_mul, hsre, zero_mul,
    neg_zero, Real.exp_zero, one_mul,
    norm_inv, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (add_nonneg zero_le_one hT), mul_comm]

/-- The Laplace integral of `(1 + t)⁻¹` converges, conditionally, at every point `iy`, `y ≠ 0`,
of the line of convergence (Doetsch, p. 17). Synopsis 4.1(iv). GAPS 4.1. -/
theorem laplaceConvergent_inv_one_add_mul_I {y : ℝ} (hy : y ≠ 0) :
    LaplaceConvergent (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ)⁻¹) (y * I) := by
  have hloc : LocallyIntegrableOn (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ)⁻¹) (Ici 0) := by
    rw [funext inv_one_add_ofReal]
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 + t)⁻¹) (Ici 0) :=
      (continuousOn_const.add continuousOn_id).inv₀ fun t ht ↦
        (add_pos_of_pos_of_nonneg one_pos (mem_Ici.mp ht)).ne'
    exact (continuous_ofReal.comp_continuousOn hcont).locallyIntegrableOn measurableSet_Ici
  set g : ℝ → ℂ := fun t ↦ (-(((1 + t : ℝ) : ℂ)⁻¹ ^ 2)) *
    (cexp (-((y * I) * t)) * (-(y * I))⁻¹)
  have hint : IntegrableOn g (Ioi 0) := integrableOn_inv_one_add_sq_mul_cexp
  have htail := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint tendsto_id
  have hbd := tendsto_inv_one_add_mul_cexp_zero (y := y)
  have hpartial : (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T,
      cexp (-((y * I) * t)) • ((1 + t : ℝ) : ℂ)⁻¹) =ᶠ[atTop]
      fun T ↦ ((1 + T : ℝ) : ℂ)⁻¹ * (cexp (-((y * I) * T)) * (-(y * I))⁻¹) -
        ((1 : ℝ) : ℂ)⁻¹ * (cexp 0 * (-(y * I))⁻¹) - ∫ t in (0 : ℝ)..T, g t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    simpa [g] using intervalIntegral_cexp_smul_inv_one_add hy hT
  exact ⟨_, hloc, Tendsto.congr' hpartial.symm ((hbd.sub tendsto_const_nhds).sub htail)⟩

/-- **Doetsch's example**: there is a function whose Laplace integral converges everywhere
(`σ_c = -∞`) and converges absolutely nowhere (`σ_a = +∞`); for instance
`f(t) = (-1)^n exp(e^t / 2)` on `[log log n, log log (n + 1))`, `n ≥ 3`, and `f = 0` on
`[0, log log 3)` (Doetsch, p. 18). Synopsis 4.1(iv). GAPS 4.1. -/
theorem exists_laplaceAbscissaOfConv_eq_bot_of_abscissaOfAbsConv_eq_top :
    ∃ f : ℝ → ℂ, laplaceAbscissaOfConv f = ⊥ ∧ laplaceAbscissaOfAbsConv f = ⊤ := by
  -- BLOCKED: Doetsch's piecewise `(-1)^n exp(e^t / 2)` on `[log log n, log log (n + 1))`
  -- needs an interval partition and cancellation of the partial integrals, neither of which
  -- is in Mathlib or SFIT.
  sorry

end Examples

section Growth

/-- **Abscissa of convergence and growth of the primitive** (ABHN, Theorem 1.4.3, p. 29): for
`f` locally integrable on `[0, ∞)` with primitive `Φ(t) = ∫₀^t f`, `σ_c(f) = ω(Φ - Φ_∞)`, where
`Φ_∞ = lim_{t → ∞} Φ(t)`. When the limit does not exist the junk value of `limUnder` is
harmless: then `ω(Φ) ≥ 0` and `ω(Φ - c) = ω(Φ)` for every constant `c`. Synopsis 4.3. GAPS 4.3. -/
theorem laplaceAbscissaOfConv_eq_expGrowthBound {f : ℝ → E}
    (hf : LocallyIntegrableOn f (Ici 0)) :
    laplaceAbscissaOfConv f = expGrowthBound (fun t ↦ (∫ τ in (0 : ℝ)..t, f τ) -
      limUnder atTop (fun T : ℝ ↦ ∫ τ in (0 : ℝ)..T, f τ)) := by
  -- BLOCKED: both inequalities need the case split on whether `Φ` converges, and
  -- `ω(Φ - c) = ω(Φ)` whenever `ω(Φ) ≥ 0`. Only the boundary `isLittleO_primitive` for
  -- `x₀ > 0` is available.
  sorry

end Growth

end SFIT.Laplace
