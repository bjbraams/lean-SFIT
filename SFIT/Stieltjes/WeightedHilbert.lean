/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Stieltjes.FiniteHilbert
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Weighted finite Hilbert transforms and the airfoil equation

GAPS entries 9.12, 9.13 and 9.15, Synopsis 9.12, 9.13 and 9.15. The inverse square-root
weight gives a nonzero null vector in every `Lᵖ` with `p < 2`. The two Chebyshev pairs
`hasHilbertTransformAt_chebyshevT_div_sqrt` and `hasHilbertTransformAt_sqrt_mul_chebyshevU`
use principal values on `(-1,1)` with kernel `1/(π(x-y))`. The last section gives the
Tricomi inversion formulas for the airfoil equation.

King, *Hilbert Transforms*, Vol. 1, §11.4, (11.53)–(11.63), pp. 530–531.
Tricomi, *Integral Equations*, §4.3.
-/

public section

open MeasureTheory Filter Set Polynomial
open intervalIntegral hiding integral_indicator
open scoped Real ENNReal Topology Interval
open Real

namespace SFIT.Stieltjes

open SFIT.Hilbert (HasHilbertTransformAt hilbertTruncated hasHilbertTransformAt_iff)
open DLMF.Legendre (legendrePolynomial)

/-! ### Synopsis 9.12 -/

/-- GAPS 9.12, Synopsis 9.12: `y ↦ (1 + y) ^ r` is interval integrable on `(-1, 1)` for `r > -1`. -/
private theorem intervalIntegrable_one_add_rpow {r : ℝ} (hr : -1 < r) :
    IntervalIntegrable (fun y => (1 + y) ^ r) volume (-1) 1 := by
  have h := (intervalIntegrable_rpow' (a := (0 : ℝ)) (b := (2 : ℝ)) hr).comp_add_right (1 : ℝ)
  have h0 : (0 : ℝ) - 1 = -1 := by ring
  have h1 : (2 : ℝ) - 1 = 1 := by ring
  rw [h0, h1] at h
  have hfun : (fun y : ℝ => (y + 1) ^ r) = fun y => (1 + y) ^ r := by
    ext y
    rw [add_comm]
  rwa [hfun] at h

/-- GAPS 9.12, Synopsis 9.12: `y ↦ (1 - y) ^ r` is interval integrable on `(-1, 1)` for `r > -1`. -/
private theorem intervalIntegrable_one_sub_rpow {r : ℝ} (hr : -1 < r) :
    IntervalIntegrable (fun y => (1 - y) ^ r) volume (-1) 1 := by
  have h := (intervalIntegrable_rpow' (a := (0 : ℝ)) (b := (2 : ℝ)) hr).comp_sub_left (1 : ℝ)
  have h1 : (1 : ℝ) - 0 = 1 := by ring
  have h2 : (1 : ℝ) - 2 = -1 := by ring
  rw [h1, h2] at h
  exact h.symm

/-- GAPS entry 9.12: `y ↦ (1 - |y|) ^ r` is interval integrable on `(-1, 1)` for `r > -1`.
Synopsis 9.12. -/
private theorem intervalIntegrable_one_sub_abs_rpow {r : ℝ} (hr : -1 < r) :
    IntervalIntegrable (fun y => (1 - |y|) ^ r) volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hL : IntegrableOn (fun y => (1 - |y|) ^ r) (Ioc (-1 : ℝ) 0) := by
    have h0 : IntegrableOn (fun y => (1 + y) ^ r) (Ioc (-1 : ℝ) (0 : ℝ)) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
      exact (intervalIntegrable_one_add_rpow hr).mono_set (by
        rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact Icc_subset_Icc_right (by norm_num))
    refine h0.congr_fun (fun y hy => ?_) measurableSet_Ioc
    rw [mem_Ioc] at hy
    rw [abs_of_nonpos hy.2, sub_neg_eq_add]
  have hR : IntegrableOn (fun y => (1 - |y|) ^ r) (Ioc (0 : ℝ) 1) := by
    have h0 : IntegrableOn (fun y => (1 - y) ^ r) (Ioc (0 : ℝ) (1 : ℝ)) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact (intervalIntegrable_one_sub_rpow hr).mono_set (by
        rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact Icc_subset_Icc_left (by norm_num))
    refine h0.congr_fun (fun y hy => ?_) measurableSet_Ioc
    rw [mem_Ioc] at hy
    rw [abs_of_nonneg hy.1.le]
  rw [← Set.Ioc_union_Ioc_eq_Ioc (a := (-1 : ℝ)) (b := (0 : ℝ)) (c := (1 : ℝ))
    (by norm_num) (by norm_num)]
  exact hL.union hR

/-- GAPS 9.12, Synopsis 9.12: the inverse-square-root power is bounded by `(1 - |y|)^{-q/2}`. -/
private theorem inv_sqrt_norm_rpow_le {q y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (hq : 0 ≤ q) :
    ‖‖(√(1 - y ^ 2))⁻¹‖ ^ q‖ ≤ (1 - |y|) ^ (-q / 2) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q),
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (sqrt_nonneg _)), Real.sqrt_eq_rpow,
    ← Real.rpow_neg (le_of_lt (sqrt_pos.mp (sqrt_one_sub_sq_pos hy))) (1 / 2),
    ← Real.rpow_mul (le_of_lt (sqrt_pos.mp (sqrt_one_sub_sq_pos hy))) (-(1 / 2)) q]
  have hbase : 0 < 1 - |y| := by
    rw [sub_pos]
    exact abs_lt.2 ⟨hy.1, hy.2⟩
  have hle : 1 - |y| ≤ 1 - y ^ 2 := by
    have hfac : 1 - y ^ 2 = (1 - |y|) * (1 + |y|) := by
      rw [← sq_abs]
      ring
    rw [hfac]
    nlinarith [abs_nonneg y]
  have hexp : -(1 / 2) * q = -q / 2 := by ring
  rw [hexp]
  exact Real.rpow_le_rpow_of_nonpos hbase hle (by linarith : -q / 2 ≤ 0)

/-- GAPS entry 9.12: `(1 - y²)^{-1/2}` lies in `L^p(-1, 1)` for every `p < 2`, including `p = 0`.
Synopsis 9.12. -/
private theorem memLp_inv_sqrt_one_sub_sq {p : ℝ≥0∞} (hp : p < 2) :
    MemLp (fun y => (√(1 - y ^ 2))⁻¹) p (volume.restrict (Ioo (-1 : ℝ) (1 : ℝ))) := by
  have hcont : ContinuousOn (fun y => (√(1 - y ^ 2))⁻¹) (Ioo (-1 : ℝ) (1 : ℝ)) := by
    refine ContinuousOn.inv₀ (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.sub (continuousOn_id.pow 2))) ?_
    intro y hy
    exact (sqrt_one_sub_sq_pos hy).ne'
  by_cases hp0 : p = 0
  · rw [hp0, memLp_zero_iff_aestronglyMeasurable]
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  · have hp_top : p ≠ ∞ := (lt_of_lt_of_le hp le_top).ne
    have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have h2 : (2 : ℝ) = (2 : ℝ≥0∞).toReal := by simp
    have hq2 : p.toReal < 2 := by
      rw [h2]
      exact (ENNReal.toReal_lt_toReal hp_top (by simp)).2 hp
    set q := p.toReal
    have hint := intervalIntegrable_one_sub_abs_rpow (r := -q / 2) (by linarith)
    rw [← integrable_norm_rpow_iff (hcont.aestronglyMeasurable measurableSet_Ioo) hp0 hp_top]
    have hdom : Integrable (fun y : ℝ => (1 - |y|) ^ (-q / 2))
        (volume.restrict (Ioo (-1 : ℝ) (1 : ℝ))) := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)
        (by finiteness) (by finiteness)] at hint
      exact hint.integrable
    have hφ : AEStronglyMeasurable (fun y : ℝ => ‖(√(1 - y ^ 2))⁻¹‖ ^ q)
        (volume.restrict (Ioo (-1 : ℝ) (1 : ℝ))) := by
      have hrpow := hcont.rpow_const (p := q)
        fun y hy => Or.inl (inv_ne_zero (sqrt_one_sub_sq_pos hy).ne')
      refine (hrpow.aestronglyMeasurable measurableSet_Ioo).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y _
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (sqrt_nonneg _))]
    refine hdom.mono' hφ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact inv_sqrt_norm_rpow_le hy hq0.le

/-- Synopsis 9.12: `𝒯` is not injective on `L^p(-1, 1)` for `1 ≤ p < 2`: there is a nonzero
`f ∈ L^p(-1, 1)` (namely `(1 - y²)^{-1/2}`) with `𝒯f = 0` on `(-1, 1)`. GAPS entry 9.12; King,
*Hilbert Transforms*, Vol. 1, §11.2, p. 523. -/
theorem exists_ne_zero_hasHilbertTransformAt_indicator_eq_zero {p : ℝ≥0∞} (hp : p < 2) :
    ∃ f : ℝ → ℝ, MemLp f p (volume.restrict (Ioo (-1) 1)) ∧
      ¬ (f =ᵐ[volume.restrict (Ioo (-1) 1)] 0) ∧
      ∀ x ∈ Ioo (-1 : ℝ) 1, HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator f) 0 x := by
  refine ⟨fun y => (√(1 - y ^ 2))⁻¹, memLp_inv_sqrt_one_sub_sq hp, ?_, fun x hx =>
    hasHilbertTransformAt_indicator_inv_sqrt_one_sub_sq hx⟩
  intro h0
  have hint := integral_eq_zero_of_ae h0
  have heq : ∫ y in Ioo (-1 : ℝ) 1, (√(1 - y ^ 2))⁻¹ =
      ∫ y in (-1 : ℝ)..1, (√(1 - y ^ 2))⁻¹ := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
  exact Real.pi_ne_zero <| by
    rw [← integral_inv_sqrt_one_sub_sq, ← heq]
    exact hint

/-! ### Synopsis 9.13 -/

/-- GAPS entry 9.13, synopsis 9.13: a continuous numerator over `√(1 - y²)` is interval
integrable on `(-1, 1)`. -/
private theorem intervalIntegrable_div_sqrt_of_continuousOn {g : ℝ → ℝ}
    (hg : ContinuousOn g [[(-1 : ℝ), 1]]) :
    IntervalIntegrable (fun y => g y / √(1 - y ^ 2)) volume (-1) 1 := by
  simpa [div_eq_mul_inv] using intervalIntegrable_inv_sqrt_one_sub_sq.continuousOn_mul hg

/-- GAPS entry 9.13, synopsis 9.13: the indicator of that quotient is integrable on `ℝ`. -/
private theorem integrable_indicator_div_sqrt_of_continuousOn {g : ℝ → ℝ}
    (hg : ContinuousOn g [[(-1 : ℝ), 1]]) :
    Integrable ((Ioo (-1 : ℝ) 1).indicator fun y => g y / √(1 - y ^ 2)) := by
  rw [integrable_indicator_iff measurableSet_Ioo]
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).1
    (intervalIntegrable_div_sqrt_of_continuousOn hg)

/-- GAPS entry 9.13, synopsis 9.13: `∫_{-1}^1 T_n(y) (1 - y²)^{-1/2} dy = 0` for `n ≠ 0`. -/
private theorem integral_chebyshevT_div_sqrt_of_ne_zero {n : ℤ} (hn : n ≠ 0) :
    ∫ y in (-1 : ℝ)..1, (Chebyshev.T ℝ n).eval y / √(1 - y ^ 2) = 0 := by
  have hEq : (fun y => (Chebyshev.T ℝ n).eval y / √(1 - y ^ 2)) =
      fun y => (Chebyshev.T ℝ n).eval y * √(1 - y ^ 2)⁻¹ := by
    ext y
    rw [div_eq_mul_inv, ← Real.sqrt_inv]
  rw [hEq, ← Chebyshev.integral_measureT]
  exact Chebyshev.integral_eval_T_real_measureT_of_ne_zero hn

/-- GAPS entry 9.13, synopsis 9.13: `T_{n+2}(y) = 2 y T_{n+1}(y) - T_n(y)`. -/
private theorem chebyshevT_eval_add_two (n : ℤ) (y : ℝ) :
    (Chebyshev.T ℝ (n + 2)).eval y =
      2 * y * (Chebyshev.T ℝ (n + 1)).eval y - (Chebyshev.T ℝ n).eval y := by
  rw [Chebyshev.T_add_two]
  simp

/-- GAPS entry 9.13, synopsis 9.13: `U_{n+1}(y) = 2 y U_n(y) - U_{n-1}(y)`. -/
private theorem chebyshevU_eval_add_one (n : ℤ) (y : ℝ) :
    (Chebyshev.U ℝ (n + 1)).eval y =
      2 * y * (Chebyshev.U ℝ n).eval y - (Chebyshev.U ℝ (n - 1)).eval y := by
  rw [Chebyshev.U_add_one]
  simp

/-- GAPS entry 9.13, synopsis 9.13: `2 T_{n+1}(x) = U_{n+1}(x) - U_{n-1}(x)`. -/
private theorem two_mul_chebyshevT_eval_eq_U_sub (n : ℤ) (x : ℝ) :
    2 * (Chebyshev.T ℝ (n + 1)).eval x =
      (Chebyshev.U ℝ (n + 1)).eval x - (Chebyshev.U ℝ (n - 1)).eval x := by
  have h := congr_arg (fun p : ℝ[X] => p.eval x)
    (Chebyshev.two_mul_T_eq_U_sub_U ℝ (n - 1))
  simp only [eval_mul, eval_sub, eval_ofNat] at h
  have hidx : n - 1 + 2 = n + 1 := by ring
  rw [hidx] at h
  exact h

/-- GAPS entry 9.13, synopsis 9.13: `√(1 - y²) U_n(y) = (T_n(y) - T_{n+2}(y)) / (2 √(1 - y²))`
on `(-1, 1)`. -/
private theorem sqrt_mul_chebyshevU_eq {n : ℤ} {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    √(1 - y ^ 2) * (Chebyshev.U ℝ n).eval y =
      ((Chebyshev.T ℝ n).eval y - (Chebyshev.T ℝ (n + 2)).eval y) /
        (2 * √(1 - y ^ 2)) := by
  have hs : √(1 - y ^ 2) ≠ 0 := (sqrt_one_sub_sq_pos hy).ne'
  have hsq : √(1 - y ^ 2) * √(1 - y ^ 2) = 1 - y ^ 2 := by
    rw [← sq, sq_sqrt (le_of_lt (sqrt_pos.mp (sqrt_one_sub_sq_pos hy)))]
  have hT : 2 * (y * (Chebyshev.T ℝ (n + 1)).eval y) =
      (Chebyshev.T ℝ (n + 2)).eval y + (Chebyshev.T ℝ n).eval y := by
    have h := congr_arg (fun p : ℝ[X] => p.eval y) (Chebyshev.T_mul_T ℝ (n + 1) 1)
    simp only [Chebyshev.T_one, eval_add, eval_mul, eval_ofNat, eval_X, mul_assoc] at h
    have hsum : n + 1 + 1 = n + 2 := by ring
    have hdiff : n + 1 - 1 = n := by ring
    rw [hsum, hdiff, mul_comm ((Chebyshev.T ℝ (n + 1)).eval y) y] at h
    exact h
  have hlin : y * (Chebyshev.T ℝ (n + 1)).eval y =
      ((Chebyshev.T ℝ (n + 2)).eval y + (Chebyshev.T ℝ n).eval y) / 2 := by
    rw [← mul_div_cancel_left₀ (y * (Chebyshev.T ℝ (n + 1)).eval y) two_ne_zero, hT]
  have hU : (1 - y ^ 2) * (Chebyshev.U ℝ n).eval y =
      y * (Chebyshev.T ℝ (n + 1)).eval y - (Chebyshev.T ℝ (n + 2)).eval y := by
    simpa using congr_arg (fun p : ℝ[X] => p.eval y)
      (Chebyshev.one_sub_X_sq_mul_U_eq_pol_in_T ℝ n)
  have hpoly : √(1 - y ^ 2) * √(1 - y ^ 2) * (Chebyshev.U ℝ n).eval y =
      ((Chebyshev.T ℝ n).eval y - (Chebyshev.T ℝ (n + 2)).eval y) / 2 := by
    rw [hsq, hU, hlin]
    ring
  refine mul_left_cancel₀ hs ?_
  calc
    √(1 - y ^ 2) * (√(1 - y ^ 2) * (Chebyshev.U ℝ n).eval y) =
        ((Chebyshev.T ℝ n).eval y - (Chebyshev.T ℝ (n + 2)).eval y) / 2 := by
      rw [← mul_assoc, hpoly]
    _ = √(1 - y ^ 2) * (((Chebyshev.T ℝ n).eval y -
        (Chebyshev.T ℝ (n + 2)).eval y) / (2 * √(1 - y ^ 2))) := by
      field_simp [hs]

/-- GAPS entry 9.13, synopsis 9.13: `𝒯[y (1 - y²)^{-1/2}](x) = -1`, the `n = 1` Chebyshev case. -/
private theorem hasHilbertTransformAt_id_div_sqrt {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun y => y / √(1 - y ^ 2)) (-1) x := by
  have hint : IntegrableOn (fun y => (√(1 - y ^ 2))⁻¹) (Ioo (-1) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).1
      intervalIntegrable_inv_sqrt_one_sub_sq
  have h := hasHilbertTransformAt_indicator_mul_id hint
    (hasHilbertTransformAt_indicator_inv_sqrt_one_sub_sq hx)
  have hval : x * 0 - π⁻¹ * ∫ y in (-1 : ℝ)..1, (√(1 - y ^ 2))⁻¹ = -1 := by
    rw [integral_inv_sqrt_one_sub_sq, mul_zero, zero_sub, inv_mul_cancel₀ Real.pi_ne_zero]
  rw [hval] at h
  simpa [div_eq_mul_inv] using h

/-- GAPS entry 9.13, synopsis 9.13: the Chebyshev recurrence on the indicator of the cut. -/
private theorem indicator_chebyshevT_add_two (n : ℕ) :
    ((2 : ℝ) • (Ioo (-1 : ℝ) 1).indicator fun y =>
        y * (Chebyshev.T ℝ (n + 1)).eval y / √(1 - y ^ 2)) +
      -((Ioo (-1 : ℝ) 1).indicator fun y =>
        (Chebyshev.T ℝ n).eval y / √(1 - y ^ 2)) =
      (Ioo (-1 : ℝ) 1).indicator fun y =>
        (Chebyshev.T ℝ (n + 2)).eval y / √(1 - y ^ 2) := by
  ext y
  by_cases hy : y ∈ Ioo (-1 : ℝ) 1
  · simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, indicator_of_mem hy, smul_eq_mul]
    rw [chebyshevT_eval_add_two (n : ℤ) y]
    field_simp [(sqrt_one_sub_sq_pos hy).ne']
    ring
  · simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, indicator_of_notMem hy, smul_zero,
      neg_zero, add_zero]

/-- GAPS entry 9.13, synopsis 9.13: the Chebyshev recurrence lifts through `𝒯`. -/
private theorem hasHilbertTransformAt_chebyshevT_div_sqrt_succ {n : ℕ} {x : ℝ}
    (h0 : HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun y =>
        (Chebyshev.T ℝ n).eval y / √(1 - y ^ 2))
      (-(Chebyshev.U ℝ ((n : ℤ) - 1)).eval x) x)
    (h1 : HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun y =>
        (Chebyshev.T ℝ (n + 1)).eval y / √(1 - y ^ 2))
      (-(Chebyshev.U ℝ ((n + 1 : ℤ) - 1)).eval x) x) :
    HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun y =>
        (Chebyshev.T ℝ (n + 2)).eval y / √(1 - y ^ 2))
      (-(Chebyshev.U ℝ ((n + 2 : ℤ) - 1)).eval x) x := by
  have hidx1 : (n + 1 : ℤ) - 1 = n := by omega
  have hidx2 : (n + 2 : ℤ) - 1 = (n : ℤ) + 1 := by omega
  rw [hidx1] at h1
  rw [hidx2]
  set f1 : ℝ → ℝ := fun y => (Chebyshev.T ℝ (n + 1)).eval y / √(1 - y ^ 2)
  have hc1 : ContinuousOn (fun y => (Chebyshev.T ℝ (n + 1)).eval y) [[(-1 : ℝ), 1]] :=
    (Chebyshev.T ℝ (n + 1)).continuous.continuousOn.mono (subset_univ _)
  have hc0 : ContinuousOn (fun y => (Chebyshev.T ℝ n).eval y) [[(-1 : ℝ), 1]] :=
    (Chebyshev.T ℝ n).continuous.continuousOn.mono (subset_univ _)
  have hyc : ContinuousOn (fun y => y * (Chebyshev.T ℝ (n + 1)).eval y) [[(-1 : ℝ), 1]] :=
    (continuous_id.mul (Chebyshev.T ℝ (n + 1)).continuous).continuousOn.mono (subset_univ _)
  have hmul := hasHilbertTransformAt_indicator_mul_id
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).1
      (intervalIntegrable_div_sqrt_of_continuousOn hc1)) h1
  have hint1 : ∫ y in (-1 : ℝ)..1, f1 y = 0 := by
    simpa [f1] using integral_chebyshevT_div_sqrt_of_ne_zero (n := (n + 1 : ℤ)) (by omega)
  rw [hint1, mul_zero, sub_zero] at hmul
  have hyf : (fun y => y * f1 y) =
      fun y => y * (Chebyshev.T ℝ (n + 1)).eval y / √(1 - y ^ 2) := by
    ext y
    simp only [f1, mul_div_assoc]
  rw [hyf] at hmul
  have h2 := hmul.const_smul (2 : ℝ)
  have hadd := h2.add_of_memLp (le_rfl : (1 : ℝ≥0∞) ≤ 1) ENNReal.one_ne_top le_rfl
    ENNReal.one_ne_top
    (memLp_one_iff_integrable.2
      ((integrable_indicator_div_sqrt_of_continuousOn hyc).smul (2 : ℝ)))
    (memLp_one_iff_integrable.2
      ((integrable_indicator_div_sqrt_of_continuousOn hc0).neg)) h0.neg
  rw [indicator_chebyshevT_add_two n] at hadd
  simp only [smul_eq_mul, neg_neg] at hadd
  have hval : 2 * (x * -(Chebyshev.U ℝ (n : ℤ)).eval x) +
      (Chebyshev.U ℝ ((n : ℤ) - 1)).eval x =
      -(Chebyshev.U ℝ ((n : ℤ) + 1)).eval x := by
    rw [chebyshevU_eval_add_one (n : ℤ) x]
    ring
  rw [hval] at hadd
  exact hadd

/-- GAPS entry 9.13, synopsis 9.13: `𝒯[T_n (1 - y²)^{-1/2}](x) = -U_{n-1}(x)` for every `n`,
with the `n = 0` case the inverse-square-root weight. -/
private theorem hasHilbertTransformAt_chebyshevT_div_sqrt_nat (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun y =>
        (Chebyshev.T ℝ n).eval y / √(1 - y ^ 2))
      (-(Chebyshev.U ℝ ((n : ℤ) - 1)).eval x) x := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      simpa [Chebyshev.T_zero, Chebyshev.U_neg_one, eval_one, eval_zero, one_div] using
        hasHilbertTransformAt_indicator_inv_sqrt_one_sub_sq hx
    | 1 =>
      simpa [Chebyshev.T_one, Chebyshev.U_zero, eval_X, eval_one] using
        hasHilbertTransformAt_id_div_sqrt hx
    | n + 2 =>
      exact hasHilbertTransformAt_chebyshevT_div_sqrt_succ (ih n (by omega))
        (ih (n + 1) (by omega))

/-- Synopsis 9.13: `𝒯[T_n(y)(1 - y²)^{-1/2}](x) = -U_{n-1}(x)` for `n ≥ 1`, `-1 < x < 1`.
GAPS entry 9.13; King, *Hilbert Transforms*, Vol. 1, (11.14), p. 523. -/
theorem hasHilbertTransformAt_chebyshevT_div_sqrt {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun y =>
        (Chebyshev.T ℝ n).eval y / √(1 - y ^ 2))
      (-(Chebyshev.U ℝ (n - 1 : ℤ)).eval x) x := by
  cases n with
  | zero => cases hn
  | succ n =>
    exact hasHilbertTransformAt_chebyshevT_div_sqrt_nat (n + 1) hx

/-- GAPS entry 9.13, synopsis 9.13: `√(1 - y²) U_m` as a difference of weighted `T` on the cut. -/
private theorem indicator_sqrt_mul_chebyshevU (m : ℕ) :
    ((1 : ℝ) / 2) • ((Ioo (-1 : ℝ) 1).indicator (fun y =>
        (Chebyshev.T ℝ m).eval y / √(1 - y ^ 2)) +
      -((Ioo (-1 : ℝ) 1).indicator fun y =>
        (Chebyshev.T ℝ (m + 2)).eval y / √(1 - y ^ 2))) =
      (Ioo (-1 : ℝ) 1).indicator fun y =>
        √(1 - y ^ 2) * (Chebyshev.U ℝ (m : ℤ)).eval y := by
  ext y
  by_cases hy : y ∈ Ioo (-1 : ℝ) 1
  · simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, indicator_of_mem hy, smul_eq_mul]
    rw [sqrt_mul_chebyshevU_eq (n := (m : ℤ)) hy]
    field_simp [(sqrt_one_sub_sq_pos hy).ne']
    ring
  · simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, indicator_of_notMem hy, smul_zero,
      neg_zero, add_zero]

/-- Synopsis 9.13: `𝒯[(1 - y²)^{1/2} U_{n-1}(y)](x) = T_n(x)` for `n ≥ 1`, `-1 < x < 1`.
GAPS entry 9.13; King, *Hilbert Transforms*, Vol. 1, (11.15), p. 523. -/
theorem hasHilbertTransformAt_sqrt_mul_chebyshevU {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun y =>
        √(1 - y ^ 2) * (Chebyshev.U ℝ (n - 1 : ℤ)).eval y)
      ((Chebyshev.T ℝ n).eval x) x := by
  set m : ℕ := n - 1
  have hmZ : (m : ℤ) = (n : ℤ) - 1 := by rw [Nat.cast_sub hn]; simp
  have hca : ContinuousOn (fun y => (Chebyshev.T ℝ m).eval y) [[(-1 : ℝ), 1]] :=
    (Chebyshev.T ℝ m).continuous.continuousOn.mono (subset_univ _)
  have hcb : ContinuousOn (fun y => (Chebyshev.T ℝ (m + 2)).eval y) [[(-1 : ℝ), 1]] :=
    (Chebyshev.T ℝ (m + 2)).continuous.continuousOn.mono (subset_univ _)
  have ha := hasHilbertTransformAt_chebyshevT_div_sqrt_nat m hx
  have hb := hasHilbertTransformAt_chebyshevT_div_sqrt_nat (m + 2) hx
  have hsub := ha.add_of_memLp (le_rfl : (1 : ℝ≥0∞) ≤ 1) ENNReal.one_ne_top le_rfl
    ENNReal.one_ne_top
    (memLp_one_iff_integrable.2 (integrable_indicator_div_sqrt_of_continuousOn hca))
    (memLp_one_iff_integrable.2 (integrable_indicator_div_sqrt_of_continuousOn hcb).neg) hb.neg
  have hhalf := hsub.const_smul ((1 : ℝ) / 2)
  rw [indicator_sqrt_mul_chebyshevU m] at hhalf
  simp only [smul_eq_mul, neg_neg] at hhalf
  have hidx : ((m + 2 : ℕ) : ℤ) - 1 = (m : ℤ) + 1 := by omega
  rw [hidx] at hhalf
  have hval : ((1 : ℝ) / 2) * (-(Chebyshev.U ℝ ((m : ℤ) - 1)).eval x +
      (Chebyshev.U ℝ ((m : ℤ) + 1)).eval x) =
      (Chebyshev.T ℝ ((m : ℤ) + 1)).eval x := by
    have hcheb := two_mul_chebyshevT_eval_eq_U_sub (m : ℤ) x
    have hcomm : -(Chebyshev.U ℝ ((m : ℤ) - 1)).eval x +
        (Chebyshev.U ℝ ((m : ℤ) + 1)).eval x =
        (Chebyshev.U ℝ ((m : ℤ) + 1)).eval x -
          (Chebyshev.U ℝ ((m : ℤ) - 1)).eval x := by
      ring
    rw [hcomm, ← hcheb]
    ring
  rw [hval] at hhalf
  have hm1Z : (m : ℤ) + 1 = (n : ℤ) := by omega
  rw [hm1Z] at hhalf
  rw [← hmZ]
  exact hhalf

/-- Synopsis 9.13 (Neumann-type formula on the cut): for a polynomial `p` of degree `≤ n` and
`-1 < x < 1`, `𝒯[p P_n](x) = (2/π) p(x) 𝖰_n(x)` with
`𝖰_n(x) = ½ P_n(x) log((1 + x)/(1 - x)) - W_{n-1}(x)`,
`W_{n-1} = ∑_{j=1}^n P_{j-1} P_{n-j}/j`. The case `p = 1` is
`𝖰_n(x) = ½ p.v.∫_{-1}^1 P_n(t)/(x - t) dt`. GAPS entry 9.13; King, *Hilbert Transforms*,
Vol. 1, (11.16)–(11.17), pp. 523–524. -/
theorem hasHilbertTransformAt_mul_legendreP (n : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ n) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun t => (p * legendrePolynomial n).eval t)
      (2 / π * p.eval x * (1 / 2 * (legendrePolynomial n).eval x * Real.log ((1 + x) / (1 - x)) -
        ∑ j ∈ Finset.Icc 1 n,
          (legendrePolynomial (j - 1)).eval x * (legendrePolynomial (n - j)).eval x / j)) x := by
  sorry

/-! ### Synopsis 9.15 -/

/-- Synopsis 9.15 (Tricomi, integrability): for `g ∈ L^q(-1, 1)`, `q > 4/3`, every `C` and
every `1 < p < 4/3`, the function `f = C/√(1 - x²) - 𝒯[√(1 - s²) g]/√(1 - x²)` lies in
`L^p(-1, 1)`. GAPS 9.15, Synopsis 9.15; King, *Hilbert Transforms*, Vol. 1, §11.4,
(11.53)–(11.58), pp. 530–531. -/
theorem memLp_airfoilSolution {q : ℝ≥0∞} (hq : 4 / 3 < q) {g : ℝ → ℝ}
    (hg : MemLp g q (volume.restrict (Ioo (-1) 1))) (C : ℝ) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < 4 / 3) : MemLp (airfoilSolution C g) p (volume.restrict (Ioo (-1) 1)) := by
  sorry

/-- Synopsis 9.15 (Tricomi, existence): for `g ∈ L^q(-1, 1)`, `q > 4/3`, and every `C`, the
function `f = C/√(1 - x²) - 𝒯[√(1 - s²) g]/√(1 - x²)` solves the airfoil equation `𝒯f = g`
a.e. on `(-1, 1)`. GAPS 9.15, Synopsis 9.15; King, *Hilbert Transforms*, Vol. 1, §11.4,
(11.53)–(11.58), pp. 530–531. -/
theorem finiteHilbertTransform_airfoilSolution {q : ℝ≥0∞} (hq : 4 / 3 < q) {g : ℝ → ℝ}
    (hg : MemLp g q (volume.restrict (Ioo (-1) 1))) (C : ℝ) :
    finiteHilbertTransform (airfoilSolution C g) =ᵐ[volume.restrict (Ioo (-1) 1)] g := by
  sorry

/-- Synopsis 9.15 (Tricomi, uniqueness up to the null solution): if `f ∈ L^p(-1, 1)`, `p > 1`,
and `𝒯f = g` a.e. on `(-1, 1)`, then `f` is the airfoil solution with
`C = π⁻¹ ∫_{-1}^1 f`. GAPS entry 9.15; King, *Hilbert Transforms*, Vol. 1, §11.4, (11.59),
p. 531. -/
theorem eq_airfoilSolution_of_finiteHilbertTransform_eq {p : ℝ≥0∞} (hp : 1 < p)
    {f g : ℝ → ℝ} (hf : MemLp f p (volume.restrict (Ioo (-1) 1)))
    (hfg : finiteHilbertTransform f =ᵐ[volume.restrict (Ioo (-1) 1)] g) :
    f =ᵐ[volume.restrict (Ioo (-1) 1)] airfoilSolution (π⁻¹ * ∫ x in (-1)..1, f x) g := by
  sorry

/-- Synopsis 9.15 (Kutta form bounded at `-1`): for `g ∈ L^q(-1, 1)`, `q > 4/3`, the function
`f = -√((1 + x)/(1 - x)) 𝒯[√((1 - y)/(1 + y)) g]` is an airfoil solution, with constant
`C = π⁻¹ ∫_{-1}^1 √((1 - y)/(1 + y)) g(y) dy`. GAPS entry 9.15; King, *Hilbert Transforms*,
Vol. 1, (11.60)–(11.62), p. 531. -/
theorem kutta_eq_airfoilSolution {q : ℝ≥0∞} (hq : 4 / 3 < q) {g : ℝ → ℝ}
    (hg : MemLp g q (volume.restrict (Ioo (-1) 1))) :
    (fun x => -√((1 + x) / (1 - x)) *
        finiteHilbertTransform (fun y => √((1 - y) / (1 + y)) * g y) x) =ᵐ[volume.restrict
      (Ioo (-1) 1)] airfoilSolution (π⁻¹ * ∫ y in (-1)..1, √((1 - y) / (1 + y)) * g y) g := by
  sorry

/-- Synopsis 9.15 (solvability condition): if `f ∈ L^p(-1, 1)` with `p ≥ 2` and `𝒯f = g` a.e.
on `(-1, 1)`, then `∫_{-1}^1 g (1 - y²)^{-1/2} = 0`. GAPS 9.15, Synopsis 9.15; King,
*Hilbert Transforms*, Vol. 1, (11.63), p. 531. -/
theorem integral_div_sqrt_one_sub_sq_eq_zero_of_two_le {p : ℝ≥0∞} (hp : 2 ≤ p) {f g : ℝ → ℝ}
    (hf : MemLp f p (volume.restrict (Ioo (-1) 1)))
    (hfg : finiteHilbertTransform f =ᵐ[volume.restrict (Ioo (-1) 1)] g) :
    ∫ y in (-1 : ℝ)..1, g y / √(1 - y ^ 2) = 0 := by
  sorry

/-- Synopsis 9.15 (inversion for `p ≥ 2`): if `f ∈ L^p(-1, 1)` with `p ≥ 2` and `𝒯f = g` a.e.,
then `f = -√(1 - x²) 𝒯[g (1 - y²)^{-1/2}]` a.e. on `(-1, 1)`. GAPS 9.15, Synopsis 9.15; King,
*Hilbert Transforms*, Vol. 1, (11.63), p. 531. -/
theorem ae_eq_neg_sqrt_mul_finiteHilbertTransform_of_two_le {p : ℝ≥0∞} (hp : 2 ≤ p)
    {f g : ℝ → ℝ} (hf : MemLp f p (volume.restrict (Ioo (-1) 1)))
    (hfg : finiteHilbertTransform f =ᵐ[volume.restrict (Ioo (-1) 1)] g) :
    f =ᵐ[volume.restrict (Ioo (-1) 1)] fun x =>
      -√(1 - x ^ 2) * finiteHilbertTransform (fun y => g y / √(1 - y ^ 2)) x := by
  sorry

/-- Synopsis 9.15: `𝒯` is injective on `L^p(-1, 1)` for `p ≥ 2`. GAPS entry 9.15; King,
*Hilbert Transforms*, Vol. 1, §11.4, p. 531. -/
theorem ae_eq_zero_of_finiteHilbertTransform_eq_zero {p : ℝ≥0∞} (hp : 2 ≤ p) {f : ℝ → ℝ}
    (hf : MemLp f p (volume.restrict (Ioo (-1) 1)))
    (h0 : finiteHilbertTransform f =ᵐ[volume.restrict (Ioo (-1) 1)] 0) :
    f =ᵐ[volume.restrict (Ioo (-1) 1)] 0 := by
  sorry

end SFIT.Stieltjes
