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
* `SFIT.Laplace.abscissaOfConv_inv_one_add`,
  `SFIT.Laplace.not_laplaceConvergent_inv_one_add_zero`,
  `SFIT.Laplace.laplaceConvergent_inv_one_add_mul_I`: `(1 + t)⁻¹` has `σ_c = 0`, diverges at
  `0`, and converges at every `iy` with `y ≠ 0`.
* `SFIT.Laplace.exists_abscissaOfConv_eq_bot_and_abscissaOfAbsConv_eq_top` (admitted):
  Doetsch's function converging everywhere and absolutely nowhere.
* `SFIT.Laplace.abscissaOfConv_eq_expGrowthBound` (admitted): `σ_c(f) = ω(Φ - Φ_∞)`.

GAPS 4.1 and 4.3.
-/

public noncomputable section

open MeasureTheory Filter Set Topology Complex Asymptotics

namespace SFIT.Laplace

section Examples

/-- `(1 + t²)⁻¹` has an absolutely convergent Laplace integral at every point `iy` of the
imaginary axis. GAPS 4.1, Synopsis 4.1(iv); Doetsch, Theorem 3.5 and the examples, p. 17. -/
theorem laplaceIntegrable_inv_one_add_sq_mul_I (y : ℝ) :
    LaplaceIntegrable (fun t : ℝ ↦ ((1 + t ^ 2 : ℝ) : ℂ)⁻¹) (y * I) := by
  rw [laplaceIntegrable_iff_integrableOn_norm]
  refine ⟨(Measurable.aestronglyMeasurable (by fun_prop)), ?_⟩
  refine (integrable_inv_one_add_sq.integrableOn).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  have : 0 < 1 + t ^ 2 := by positivity
  simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, zero_mul,
    neg_zero, Real.exp_zero, one_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg this.le]

/-- `(1 + t)⁻¹` is not integrable on `(0, ∞)`. GAPS 4.1, Synopsis 4.1. -/
theorem not_integrableOn_Ioi_inv_one_add :
    ¬ IntegrableOn (fun t : ℝ ↦ (1 + t)⁻¹) (Ioi 0) := by
  intro h
  refine not_integrableOn_Ioi_inv (a := 1)
    (((h.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul 2).mono' ?_ ?_)
  · exact (continuousOn_inv₀.mono (t := Ioi (1 : ℝ)) fun t (ht : 1 < t) ↦
      (one_pos.trans ht).ne').aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : 0 < t := one_pos.trans ht
    rw [Real.norm_of_nonneg (inv_nonneg.2 ht0.le), inv_le_comm₀ ht0 (by positivity), mul_inv,
      inv_inv]
    linarith

/-- For `x > 0`, `(1 + t)⁻¹` has an absolutely convergent Laplace integral at `x`. GAPS 4.1,
Synopsis 4.1. -/
theorem laplaceIntegrable_inv_one_add_of_pos {x : ℝ} (hx : 0 < x) :
    LaplaceIntegrable (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ)⁻¹) x := by
  rw [funext fun t : ℝ ↦ (ofReal_inv (1 + t)).symm, laplaceIntegrable_iff_integrableOn_norm,
    ofReal_re]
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

/-- For `x ≤ 0`, `(1 + t)⁻¹` is not Laplace-integrable at `x`. GAPS 4.1, Synopsis 4.1. -/
theorem not_laplaceIntegrable_inv_one_add_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    ¬ LaplaceIntegrable (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ)⁻¹) x := by
  rw [funext fun t : ℝ ↦ (ofReal_inv (1 + t)).symm, laplaceIntegrable_iff_integrableOn_norm,
    ofReal_re]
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

/-- `(1 + t)⁻¹` has abscissa of convergence `0`. GAPS 4.1, Synopsis 4.1(iv); Doetsch, Theorem 3.5
and the examples, p. 17; ABHN, Example 1.4.2, p. 28. -/
theorem abscissaOfConv_inv_one_add :
    abscissaOfConv (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ)⁻¹) = 0 := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi 0)] (fun t : ℝ ↦ (1 + t)⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact inv_nonneg.mpr (add_nonneg zero_le_one (mem_Ioi.mp ht).le)
  rw [funext fun t : ℝ ↦ (ofReal_inv (1 + t)).symm,
    abscissaOfConv_ofReal_eq_abscissaOfAbsConv hnonneg]
  refine abscissaOfAbsConv_eq_of_forall (fun x hx ↦ ?_) fun x hx ↦ ?_
  · simpa only [ofReal_inv] using laplaceIntegrable_inv_one_add_of_pos (by exact_mod_cast hx)
  · simpa only [ofReal_inv] using
      not_laplaceIntegrable_inv_one_add_of_nonpos (by exact_mod_cast hx.le)

/-- The Laplace integral of `(1 + t)⁻¹` diverges at `s = 0`. GAPS 4.1, Synopsis 4.1(iv); Doetsch,
p. 17. -/
theorem not_laplaceConvergent_inv_one_add_zero :
    ¬ LaplaceConvergent (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ)⁻¹) 0 := by
  intro h
  rw [funext fun t : ℝ ↦ (ofReal_inv (1 + t)).symm] at h
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi 0)] (fun t : ℝ ↦ (1 + t)⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact inv_nonneg.mpr (add_nonneg zero_le_one (mem_Ioi.mp ht).le)
  have hint := h.laplaceIntegrable_ofReal_of_nonneg hnonneg
  rw [← funext fun t : ℝ ↦ (ofReal_inv (1 + t)).symm] at hint
  exact not_laplaceIntegrable_inv_one_add_of_nonpos le_rfl hint

/-- `(1 + t)⁻²` is integrable on `(0, ∞)`. GAPS 4.1, Synopsis 4.1. -/
theorem integrableOn_Ioi_inv_one_add_sq :
    IntegrableOn (fun t : ℝ ↦ ((1 + t)⁻¹ : ℝ) ^ 2) (Ioi 0) := by
  refine (integrableOn_add_rpow_Ioi_of_lt (a := -2) (m := 1) (by norm_num) (by norm_num :
    (-1 : ℝ) < 0)).congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_neg (by linarith), Real.rpow_two, inv_pow, add_comm]

/-- Derivative of `t ↦ ((1 + t) : ℂ)⁻¹` for `t > -1`. GAPS 4.1, Synopsis 4.1. -/
theorem hasDerivAt_inv_one_add (t : ℝ) (ht : -1 < t) :
    HasDerivAt (fun x : ℝ ↦ ((1 + x : ℝ) : ℂ)⁻¹) (-((1 + t : ℝ) : ℂ)⁻¹ ^ 2) t := by
  have hne : (1 + t : ℝ) ≠ 0 := by linarith
  have hreal := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).inv hne
  refine (hreal.ofReal_comp.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · dsimp
    exact (ofReal_inv (1 + x)).symm
  · rw [zero_add, Pi.add_apply, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_pow, div_eq_mul_inv, neg_one_mul, ← inv_pow]

/-- Derivative of `t ↦ e^{-s t} (-s)⁻¹`, equal to `e^{-s t}`. GAPS 4.1, Synopsis 4.1. -/
theorem hasDerivAt_cexp_mul_inv_neg (s : ℂ) (hs : s ≠ 0) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ cexp (-(s * x)) * (-s)⁻¹) (cexp (-(s * t))) t := by
  have hraw := ((hasDerivAt_id (t : ℂ)).const_mul s).neg
  have hlin : HasDerivAt (fun z : ℂ ↦ -(s * z)) (-s) (t : ℂ) :=
    (hraw.congr_deriv (by rw [mul_one])).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [Pi.neg_apply])
  refine (hlin.cexp.comp_ofReal.mul_const ((-s)⁻¹)).congr_deriv ?_
  rw [mul_assoc, mul_inv_cancel₀ (neg_ne_zero.mpr hs), mul_one]

/-- Integration by parts for `∫₀^T e^{-i y t} (1 + t)⁻¹`. GAPS 4.1, Synopsis 4.1. -/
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
      rw [Complex.ofReal_neg, Complex.ofReal_pow, ← ofReal_inv]
    exact heq ▸ hbase
  have hv' : IntervalIntegrable (fun x : ℝ ↦ cexp (-(s * x))) volume 0 T :=
    (continuous_cexp_neg_mul s).intervalIntegrable 0 T
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  simpa [u, v, u', s, smul_eq_mul, mul_comm] using hparts

/-- The integrated term `-(1 + t)⁻² e^{-i y t} (-i y)⁻¹` is integrable on `(0, ∞)`. GAPS 4.1,
Synopsis 4.1. -/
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
      rw [Complex.ofReal_neg, Complex.ofReal_pow, ← ofReal_inv]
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

/-- The boundary term of the integration by parts tends to `0`. GAPS 4.1, Synopsis 4.1. -/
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
of the line of convergence. GAPS 4.1, Synopsis 4.1(iv); Doetsch, p. 17. -/
theorem laplaceConvergent_inv_one_add_mul_I {y : ℝ} (hy : y ≠ 0) :
    LaplaceConvergent (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ)⁻¹) (y * I) := by
  have hloc : LocallyIntegrableOn (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ)⁻¹) (Ici 0) := by
    rw [funext fun t : ℝ ↦ (ofReal_inv (1 + t)).symm]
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
`[0, log log 3)`. GAPS 4.1, Synopsis 4.1(iv); Doetsch, p. 18. -/
theorem exists_abscissaOfConv_eq_bot_and_abscissaOfAbsConv_eq_top :
    ∃ f : ℝ → ℂ, abscissaOfConv f = ⊥ ∧ abscissaOfAbsConv f = ⊤ := by
  -- BLOCKED: Doetsch's piecewise `(-1)^n exp(e^t / 2)` on `[log log n, log log (n + 1))`
  -- needs an interval partition and cancellation of the partial integrals, neither of which
  -- is in Mathlib or SFIT.
  sorry

end Examples

section Growth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Abscissa of convergence and growth of the primitive**: for `f` locally integrable on
`[0, ∞)` with primitive `Φ(t) = ∫₀^t f`, `σ_c(f) = ω(Φ - Φ_∞)`, where `Φ_∞ = lim_{t → ∞} Φ(t)`.
When the limit does not exist the junk value of `limUnder` is harmless: then `ω(Φ) ≥ 0` and
`ω(Φ - c) = ω(Φ)` for every constant `c`. GAPS 4.3, Synopsis 4.3; ABHN, Theorem 1.4.3, p. 29. -/
theorem abscissaOfConv_eq_expGrowthBound {f : ℝ → E}
    (hf : LocallyIntegrableOn f (Ici 0)) :
    abscissaOfConv f = expGrowthBound (fun t ↦ (∫ τ in (0 : ℝ)..t, f τ) -
      limUnder atTop (fun T : ℝ ↦ ∫ τ in (0 : ℝ)..T, f τ)) := by
  -- BLOCKED: both inequalities need the case split on whether `Φ` converges, and
  -- `ω(Φ - c) = ω(Φ)` whenever `ω(Φ) ≥ 0`. Only the boundary `isLittleO_primitive` for
  -- `x₀ > 0` is available.
  sorry

end Growth

end SFIT.Laplace
