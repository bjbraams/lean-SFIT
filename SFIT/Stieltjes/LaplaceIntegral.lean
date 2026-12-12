/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Stieltjes.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Iterated Laplace representation of the Stieltjes transform

Absolute-convergence estimates and the identity
`S_ρ f(s) = Γ(ρ)⁻¹ ∫₀^∞ x^{ρ-1} e^{-sx} (∫₀^∞ e^{-xt} f(t) dt) dx`
for `Re s > 0` and `f(t) = O(t^a)`, `a < ρ - 1`. The Gamma integral with a complex rate,
`∫₀^∞ x^{ρ-1} e^{-zx} dx = Γ(ρ) z^{-ρ}`, is TauCeti's
`Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos`.

## Main results

* `integrableOn_neg_cpow_smul_of_isBigO`: absolute convergence of `S_ρ f(s)`.
* `integrable_stieltjes_laplace_kernel`: integrability of the double-integral kernel.
* `integral_neg_cpow_smul_eq_iterated_laplace`: the iterated Laplace representation.

GAPS 9.2, Synopsis 9.2; Zayed, (8.4), pp. 180–181.
-/

public section

open MeasureTheory Filter Set Complex Asymptotics
open scoped Real Topology ENNReal NNReal Nat

namespace SFIT.Stieltjes

/-! ### Absolute convergence and the iterated Laplace representation (synopsis 9.2) -/
/-- GAPS entry 9.2. For `b > 0` and `ρ > 0`, `(b + t)^{-ρ} = O(t^{-ρ})` as `t → ∞`.
Synopsis 9.2. -/
theorem isBigO_add_rpow_neg_atTop {ρ b : ℝ} (hρ : 0 < ρ) (hb : 0 < b) :
    (fun t : ℝ => (b + t) ^ (-ρ)) =O[atTop] fun t : ℝ => t ^ (-ρ) := by
  rw [isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hbt : 0 < b + t := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hbt.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _),
    Real.rpow_neg hbt.le, Real.rpow_neg ht0.le, one_mul]
  exact (inv_le_inv₀ (Real.rpow_pos_of_pos hbt ρ) (Real.rpow_pos_of_pos ht0 ρ)).mpr
    (Real.rpow_le_rpow ht0.le (by linarith : t ≤ b + t) hρ.le)
/-- GAPS entry 9.2. If `f` is locally integrable on `[0, ∞)` and `f(t) = O(t^a)` with
`a < ρ - 1`, then `t ↦ ‖f(t)‖ (b + t)^{-ρ}` is integrable on `(0, ∞)` for every `b > 0`.
Synopsis 9.2. -/
theorem integrableOn_norm_mul_add_rpow_of_isBigO {ρ a : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) (ha : a < ρ - 1)
    (hO : f =O[atTop] fun t : ℝ => t ^ a) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => ‖f t‖ * (b + t) ^ (-ρ)) (Ioi 0) := by
  have hcont : ContinuousOn (fun t : ℝ => (b + t) ^ (-ρ)) (Ici 0) :=
    ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun t ht =>
      Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg hb ht))
  have hloc : LocallyIntegrableOn (fun t : ℝ => ‖f t‖ * (b + t) ^ (-ρ)) (Ici 0) :=
    (hf.norm).mul_continuousOn hcont isClosed_Ici.isLocallyClosed
  have hmul : (fun t : ℝ => ‖f t‖ * (b + t) ^ (-ρ)) =O[atTop] fun t : ℝ => t ^ (a - ρ) := by
    refine ((isBigO_norm_left.mpr hO).mul (isBigO_add_rpow_neg_atTop hρ hb)).trans_eventuallyEq ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← Real.rpow_add ht]; exact congrArg (fun e => t ^ e) (by ring)
  have hAt : IntegrableAtFilter (fun t : ℝ => t ^ (a - ρ)) atTop :=
    integrableAtFilter_rpow_atTop_iff.mpr (by linarith)
  exact (hloc.integrableOn_of_isBigO_atTop hmul hAt).mono Ioi_subset_Ici_self le_rfl
/-- GAPS entry 9.2. The same growth makes `t ↦ (s + t)^{-ρ} f(t)` integrable on `(0, ∞)` whenever
`Re s > 0`. Synopsis 9.2. -/
theorem integrableOn_neg_cpow_smul_of_isBigO {ρ a : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) (ha : a < ρ - 1)
    (hO : f =O[atTop] fun t : ℝ => t ^ a) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => (s + t) ^ (-ρ : ℂ) • f t) (Ioi 0) := by
  have hdom := integrableOn_norm_mul_add_rpow_of_isBigO hρ hf ha hO hs
  have hcont : ContinuousOn (fun t : ℝ => (s + t) ^ (-ρ : ℂ)) (Ici 0) :=
    ContinuousOn.cpow (continuousOn_const.add continuous_ofReal.continuousOn) continuousOn_const
      fun t ht => mem_slitPlane_iff.mpr
        (Or.inl (add_pos_of_pos_of_nonneg hs (mem_Ici.mp ht)))
  have hloc : LocallyIntegrableOn (fun t : ℝ => (s + t) ^ (-ρ : ℂ) • f t) (Ici 0) :=
    hf.continuousOn_smul isClosed_Ici.isLocallyClosed hcont
  have hOker : (fun t : ℝ => (s + t) ^ (-ρ : ℂ) • f t) =O[atTop]
      fun t : ℝ => ‖f t‖ * (s.re + t) ^ (-ρ) := by
    rw [isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hge : s.re + t ≤ ‖s + (t : ℂ)‖ := by
      simpa [add_re, ofReal_re] using Complex.re_le_norm (s + (t : ℂ))
    have hpos : 0 < s.re + t := by linarith
    have hnpos : 0 < ‖s + (t : ℂ)‖ := lt_of_lt_of_le hpos hge
    have hcoe : (-ρ : ℂ) = ((-ρ : ℝ) : ℂ) := (ofReal_neg ρ).symm
    rw [norm_smul, hcoe, norm_cpow_real, one_mul,
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hpos.le _)),
      Real.rpow_neg (norm_nonneg _), Real.rpow_neg hpos.le, mul_comm]
    exact mul_le_mul_of_nonneg_left
      ((inv_le_inv₀ (Real.rpow_pos_of_pos hnpos ρ) (Real.rpow_pos_of_pos hpos ρ)).mpr
        (Real.rpow_le_rpow hpos.le hge hρ.le))
      (norm_nonneg _)
  exact (hloc.integrableOn_of_isBigO_atTop hOker
    ⟨Ioi 0, Ioi_mem_atTop 0, hdom⟩).mono Ioi_subset_Ici_self le_rfl
/-- The Gamma integral with a complex rate, in the form used here: for `ρ > 0` and `Re z > 0`,
`x ↦ x^{ρ-1} exp(-z x)` is integrable on `(0, ∞)`. This is TauCeti's
`Complex.integrableOn_cpow_mul_exp_neg_mul_Ioi`. GAPS 9.2, Synopsis 9.2. -/
private theorem integrableOn_cpow_mul_cexp_neg {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ ((ρ : ℂ) - 1) * cexp (-z * x)) (Ioi 0) := by
  simpa only [neg_mul] using
    Complex.integrableOn_cpow_mul_exp_neg_mul_Ioi (s := (ρ : ℂ)) (by simpa using hρ) hz

/-- For `ρ > 0` and `Re z > 0`, `z^{-ρ} = Γ(ρ)⁻¹ ∫_0^∞ x^{ρ-1} exp(-z x) dx`; a restatement of
TauCeti's `Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos`. GAPS 9.2, Synopsis 9.2. -/
private theorem cpow_neg_eq_Gamma_inv_integral {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : 0 < z.re) :
    z ^ (-ρ : ℂ) = (Complex.Gamma ρ)⁻¹ *
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((ρ : ℂ) - 1) * cexp (-z * x) := by
  have hρ' : 0 < (ρ : ℂ).re := by simpa using hρ
  have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hρ' hz
  simp only [← neg_mul] at h
  rw [h, ← mul_assoc, inv_mul_cancel₀ (Gamma_ne_zero_of_re_pos hρ'), one_mul]

/-- GAPS entry 9.2. If `f(t) = O(t^a)` at infinity, then `t ↦ exp(-x t) f(t)` is integrable on
`(0, ∞)` for every `x > 0`. Synopsis 9.2. -/
theorem integrableOn_cexp_neg_mul_of_isBigO {a : ℝ} {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) (hO : f =O[atTop] fun t => t ^ a) {x : ℝ}
    (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => cexp (-(x * t : ℂ)) * f t) (Ioi 0) := by
  have hOexp : f =O[atTop] fun t : ℝ => Real.exp ((x / 2) * t) :=
    hO.trans (isLittleO_rpow_exp_pos_mul_atTop a (by linarith : 0 < x / 2)).isBigO
  have hint := integrableOn_exp_neg_smul_of_isBigO_exp (c := (0 : ℝ)) hf hOexp
    (by linarith : x / 2 < x)
  refine (hint.mono_set Ioi_subset_Ici_self).congr_fun (fun t _ht => ?_) measurableSet_Ioi
  dsimp
  rw [ofReal_exp]; congr 1
  rw [ofReal_mul, ofReal_neg]; ring_nf
/-- GAPS entry 9.2. Under `f(t) = O(t^a)` with `a < ρ - 1`, the kernel
`x^{ρ-1} exp(-(s+t) x) f(t)` is integrable on `(0, ∞) × (0, ∞)`. Synopsis 9.2. -/
theorem integrable_stieltjes_laplace_kernel {ρ a : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) (ha : a < ρ - 1)
    (hO : f =O[atTop] fun t => t ^ a) {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun p : ℝ × ℝ => (p.2 : ℂ) ^ ((ρ : ℂ) - 1) *
        cexp (-(s + p.1) * p.2) * f p.1)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let Φ : ℝ × ℝ → ℂ := fun p =>
    (p.2 : ℂ) ^ ((ρ : ℂ) - 1) * cexp (-(s + p.1) * p.2) * f p.1
  have hfm : AEStronglyMeasurable f μ :=
    (hf.mono_set Ioi_subset_Ici_self).aestronglyMeasurable
  have hpow : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ ((ρ : ℂ) - 1)) μ := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro x hx
    exact (continuous_ofReal.continuousAt.cpow continuousAt_const
      (mem_slitPlane_iff.mpr (Or.inl (by rw [ofReal_re]; exact hx)))).continuousWithinAt
  have hcexp : AEStronglyMeasurable (fun p : ℝ × ℝ => cexp (-(s + p.1) * p.2)) (μ.prod μ) :=
    (Complex.continuous_exp.comp
      (((continuous_const.add (continuous_ofReal.comp continuous_fst)).neg).mul
        (continuous_ofReal.comp continuous_snd))).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable Φ (μ.prod μ) :=
    (hpow.comp_snd.mul hcexp).mul hfm.comp_fst
  have hinner (t : ℝ) (ht : 0 < t) : Integrable (fun x => Φ (t, x)) μ := by
    have hz : 0 < (s + t).re := by rw [add_re, ofReal_re]; linarith
    simpa [Φ, mul_assoc] using (integrableOn_cpow_mul_cexp_neg hρ hz).mul_const (f t)
  have hnorm (t : ℝ) (ht : 0 < t) :
      (∫ x, ‖Φ (t, x)‖ ∂μ) = ‖f t‖ * (s.re + t) ^ (-ρ) * Real.Gamma ρ := by
    have hb : 0 < s.re + t := by linarith
    have hfun : (fun x => ‖Φ (t, x)‖) =ᵐ[μ]
        fun x => x ^ (ρ - 1) * Real.exp (-((s.re + t) * x)) * ‖f t‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hre : ((-(s + (t : ℂ))) * (x : ℂ)).re = -((s.re + t) * x) := by
        rw [mul_re, neg_re, add_re, ofReal_re, ofReal_im, ofReal_re, mul_zero, sub_zero,
          neg_mul]
      dsimp [Φ]
      rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp, hre,
        sub_re, ofReal_re, one_re, mul_assoc]
    rw [integral_congr_ae hfun, integral_mul_const, Real.integral_rpow_mul_exp_neg_mul_Ioi hρ hb,
      one_div, Real.inv_rpow hb.le, ← Real.rpow_neg hb.le]
    ring
  have hint : Integrable (fun t => ‖f t‖ * (s.re + t) ^ (-ρ) * Real.Gamma ρ) μ :=
    (integrableOn_norm_mul_add_rpow_of_isBigO hρ hf ha hO hs).mul_const (Real.Gamma ρ)
  refine (integrable_prod_iff hmeas).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hinner t ht
  · refine hint.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hnorm t ht).symm
/-- GAPS entry 9.2. For `Re s > 0` and `f(t) = O(t^a)` with `a < ρ - 1`,
`∫_0^∞ (s+t)^{-ρ} f(t) dt` equals the iterated Laplace integral. Synopsis 9.2. -/
theorem integral_neg_cpow_smul_eq_iterated_laplace {ρ a : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) (ha : a < ρ - 1)
    (hO : f =O[atTop] fun t => t ^ a) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), (s + t) ^ (-ρ : ℂ) • f t =
      (Complex.Gamma ρ)⁻¹ *
        ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((ρ : ℂ) - 1) * cexp (-s * x) *
          ∫ t in Ioi (0 : ℝ), cexp (-(x * t : ℂ)) * f t := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let Φ : ℝ × ℝ → ℂ := fun p =>
    (p.2 : ℂ) ^ ((ρ : ℂ) - 1) * cexp (-(s + p.1) * p.2) * f p.1
  have hi := integrable_stieltjes_laplace_kernel hρ hf ha hO hs
  calc
    ∫ t in Ioi (0 : ℝ), (s + t) ^ (-ρ : ℂ) • f t
        = ∫ t, (Complex.Gamma ρ)⁻¹ *
            ((∫ x, (x : ℂ) ^ ((ρ : ℂ) - 1) * cexp (-(s + t) * x) ∂μ) * f t) ∂μ := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have hz : 0 < (s + t).re := by
            rw [mem_Ioi] at ht; rw [add_re, ofReal_re]
            linarith
          rw [smul_eq_mul, cpow_neg_eq_Gamma_inv_integral hρ hz, mul_assoc]
    _ = (Complex.Gamma ρ)⁻¹ * ∫ t, ∫ x, Φ (t, x) ∂μ ∂μ := by
          rw [integral_const_mul]; congr 1
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ht
          rw [← integral_mul_const]
    _ = (Complex.Gamma ρ)⁻¹ * ∫ x, ∫ t, Φ (t, x) ∂μ ∂μ := by
          rw [integral_integral_swap hi]
    _ = (Complex.Gamma ρ)⁻¹ *
          ∫ x, (x : ℂ) ^ ((ρ : ℂ) - 1) * cexp (-s * x) *
            ∫ t, cexp (-(x * t : ℂ)) * f t ∂μ ∂μ := by
          congr 1
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _hx
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ht => ?_
          dsimp [Φ]
          have hexp : cexp (-(s + (t : ℂ)) * (x : ℂ)) =
              cexp (-s * (x : ℂ)) * cexp (-(x * t : ℂ)) := by
            rw [← Complex.exp_add]; exact congrArg cexp (by ring)
          rw [hexp]; ring

end SFIT.Stieltjes
