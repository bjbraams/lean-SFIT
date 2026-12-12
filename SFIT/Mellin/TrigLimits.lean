/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.LeftRightNhds
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate

/-!
# Oscillatory Mellin limits

The improper integrals `∫₀^∞ x^{s-1} e^{ix} dx`, `∫₀^∞ x^{s-1} cos x dx` and
`∫₀^∞ x^{s-1} sin x dx`. Synopsis 6.12; GAPS entry 6.12.

* `tendsto_integral_cpow_mul_cexp_I`: for `0 < Re s < 1`, the value is `exp(i π s / 2) Γ(s)`.
* `tendsto_integral_cpow_mul_cos`: the value is `Γ(s) cos(π s / 2)`.
* `tendsto_integral_cpow_mul_sin`: for `-1 < Re s < 1`, the value is
  `π / (2 Γ(1-s) cos(π s / 2))`.
-/

public section

open Set MeasureTheory Complex Filter Topology intervalIntegral
open scoped Nat

namespace SFIT.Mellin

/-- GAPS entry 6.12. The principal value `(-I)^{-s}` is `exp(i π s / 2)`. -/
lemma cpow_neg_I_neg (s : ℂ) : (-I) ^ (-s) = cexp (I * Real.pi * s / 2) := by
  rw [cpow_def_of_ne_zero (neg_ne_zero.mpr I_ne_zero), log_neg_I]
  congr 1
  ring

/-- GAPS entry 6.12. The principal value `I^{-s}` is `exp(-i π s / 2)`. -/
lemma cpow_I_neg (s : ℂ) : I ^ (-s) = cexp (-I * Real.pi * s / 2) := by
  rw [cpow_def_of_ne_zero I_ne_zero, log_I]
  congr 1
  ring

/-- GAPS entry 6.12. `‖e^{-z x}/(-z)‖ ≤ 1` when `Re z ≥ 0` and `‖z‖ ≥ 1`. -/
lemma norm_cexp_neg_div_le {z : ℂ} {x : ℝ} (hx : 0 ≤ x) (hre : 0 ≤ z.re) (hn : 1 ≤ ‖z‖) :
    ‖cexp (-(z * x)) / -z‖ ≤ 1 := by
  have hz : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    linarith
  rw [norm_div, norm_neg, norm_exp]
  have hre' : (-(z * (x : ℂ))).re = -(z.re * x) := by
    simp [neg_re, mul_re, ofReal_re, ofReal_im]
  rw [hre']
  have hexp : Real.exp (-(z.re * x)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hnorm : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hn
  calc
    Real.exp (-(z.re * x)) / ‖z‖ ≤ 1 / ‖z‖ := by gcongr
    _ ≤ 1 := by rw [div_le_one hnorm]; exact hn

/-- GAPS entry 6.12. Derivative of `e^{-z y}/(-z)` is `e^{-z y}`. -/
lemma hasDerivAt_cexp_neg_div {z : ℂ} (hz : z ≠ 0) (x : ℝ) :
    HasDerivAt (fun y : ℝ => cexp (-(z * y)) / -z) (cexp (-(z * x))) x := by
  have hdiv :=
    (((hasDerivAt_const_mul (x := (x : ℂ)) z).neg.cexp).comp_ofReal).div_const (-z)
  simp only [Pi.neg_apply, mul_div_cancel_right₀ _ (neg_ne_zero.mpr hz)] at hdiv
  exact hdiv

/-- GAPS entry 6.12. Integration by parts for `x^{s-1} e^{-z x}` on an interval in `(0, ∞)`. -/
lemma integral_cpow_mul_cexp_neg_parts {s z : ℂ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hs : s ≠ 1) (hz : z ≠ 0) :
    ∫ x in a..b, (x : ℂ) ^ (s - 1) * cexp (-(z * x)) =
      (b : ℂ) ^ (s - 1) * (cexp (-(z * b)) / -z) -
        (a : ℂ) ^ (s - 1) * (cexp (-(z * a)) / -z) -
        ∫ x in a..b, ((s - 1) * (x : ℂ) ^ (s - 2)) * (cexp (-(z * x)) / -z) := by
  have h0 : ∀ x ∈ uIcc a b, x ≠ 0 := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact (ha.trans_le hx.1).ne'
  have hu : ∀ x ∈ uIcc a b, HasDerivAt (fun y : ℝ => (y : ℂ) ^ (s - 1))
      ((s - 1) * (x : ℂ) ^ (s - 2)) x := by
    intro x hx
    have hd := hasDerivAt_ofReal_cpow_const (h0 x hx) (sub_ne_zero.mpr hs)
    rwa [show (s - 1) - 1 = s - 2 by rw [sub_sub, one_add_one_eq_two]] at hd
  have hv : ∀ x ∈ uIcc a b, HasDerivAt (fun y : ℝ => cexp (-(z * y)) / -z)
      (cexp (-(z * x))) x := fun x _ => hasDerivAt_cexp_neg_div hz x
  have hu' : IntervalIntegrable (fun y : ℝ => (s - 1) * (y : ℂ) ^ (s - 2)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    intro y hy
    exact ((continuousAt_const.mul (continuousAt_ofReal_cpow_const y (s - 2)
      (Or.inr (h0 y hy)))).continuousWithinAt)
  have hv' : IntervalIntegrable (fun y : ℝ => cexp (-(z * y))) volume a b :=
    (continuous_exp.comp (continuous_const.mul continuous_ofReal).neg).intervalIntegrable a b
  exact integral_mul_deriv_eq_deriv_mul hu hv hu' hv'

/-- GAPS entry 6.12. `∫_a^b x^{p} dx ≤ a^{p+1}/(-(p+1))` for `p < -1` and `0 < a ≤ b`. -/
lemma integral_rpow_le_of_antitone {p a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : p < -1) :
    ∫ x in a..b, x ^ p ≤ a ^ (p + 1) / -(p + 1) := by
  have h0 : (0 : ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab]
    intro h
    exact (ha.trans_le h.1).false
  rw [integral_rpow (Or.inr ⟨by linarith, h0⟩)]
  have hden : p + 1 < 0 := by linarith
  rw [← neg_sub (a ^ (p + 1)) (b ^ (p + 1)), neg_div, ← div_neg]
  exact div_le_div_of_nonneg_right
    (sub_le_self _ (Real.rpow_nonneg (ha.trans_le hab).le _)) (neg_pos.mpr hden).le

/-- GAPS entry 6.12. The remainder after one integration by parts is `O(a^{Re s - 1})`. -/
lemma norm_integral_cpow_deriv_cexp_neg_le {s z : ℂ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hs₁ : s.re < 1) (hre : 0 ≤ z.re) (hn : 1 ≤ ‖z‖) :
    ‖∫ x in a..b, ((s - 1) * (x : ℂ) ^ (s - 2)) * (cexp (-(z * x)) / -z)‖ ≤
      ‖s - 1‖ * (a ^ (s.re - 1) / (1 - s.re)) := by
  have h0 : (0 : ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab]
    exact fun h => (ha.trans_le h.1).false
  have h0ne (y : ℝ) (hy : y ∈ uIcc a b) : y ≠ 0 := fun hy0 => h0 (hy0 ▸ hy)
  have hBd (x : ℝ) (hx : 0 < x) :
      ‖((s - 1) * (x : ℂ) ^ (s - 2)) * (cexp (-(z * x)) / -z)‖ ≤
        ‖s - 1‖ * x ^ (s.re - 2) := by
    rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hx]
    have hrexp : (s - 2).re = s.re - 2 := by
      rw [sub_re]
      norm_cast
    rw [hrexp]
    have hmul : (‖s - 1‖ * x ^ (s.re - 2)) * ‖cexp (-(z * x)) / -z‖ ≤
        (‖s - 1‖ * x ^ (s.re - 2)) * 1 :=
      mul_le_mul_of_nonneg_left (norm_cexp_neg_div_le hx.le hre hn)
        (mul_nonneg (norm_nonneg (s - 1)) (Real.rpow_nonneg hx.le (s.re - 2)))
    rwa [mul_one] at hmul
  have hint : IntervalIntegrable (fun x : ℝ =>
      ‖((s - 1) * (x : ℂ) ^ (s - 2)) * (cexp (-(z * x)) / -z)‖) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    intro y hy
    exact (continuous_norm.continuousAt.comp ((continuousAt_const.mul
      (continuousAt_ofReal_cpow_const y (s - 2) (Or.inr (h0ne y hy)))).mul
      (((continuous_exp.comp (continuous_const.mul continuous_ofReal).neg).div_const
        (-z)).continuousAt))).continuousWithinAt
  have hpow : IntervalIntegrable (fun x : ℝ => ‖s - 1‖ * x ^ (s.re - 2)) volume a b :=
    (intervalIntegrable_rpow (Or.inr h0)).const_mul ‖s - 1‖
  refine le_trans (norm_integral_le_integral_norm hab) ?_
  refine le_trans (integral_mono_on hab hint hpow fun x hx => hBd x (ha.trans_le hx.1)) ?_
  rw [intervalIntegral.integral_const_mul]
  refine le_trans (mul_le_mul_of_nonneg_left
    (integral_rpow_le_of_antitone ha hab (by linarith : s.re - 2 < -1)) (norm_nonneg _)) ?_
  have hnum : s.re - 2 + 1 = s.re - 1 := by ring
  have hden : -(s.re - 1) = 1 - s.re := by ring
  rw [hnum, hden]

/-- GAPS entry 6.12. Norm bound for `∫_a^b x^{s-1} e^{-z x} dx` when `‖z‖ ≥ 1` and `Re z ≥ 0`. -/
lemma norm_integral_cpow_mul_cexp_neg_le {s z : ℂ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hs₁ : s.re < 1) (hre : 0 ≤ z.re) (hn : 1 ≤ ‖z‖) :
    ‖∫ x in a..b, (x : ℂ) ^ (s - 1) * cexp (-(z * x))‖ ≤
      a ^ (s.re - 1) * (1 + ‖s - 1‖ / (1 - s.re)) + b ^ (s.re - 1) := by
  have hs : s ≠ 1 := by
    intro h
    rw [h, one_re] at hs₁
    exact lt_irrefl _ hs₁
  have hz : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    linarith
  rw [integral_cpow_mul_cexp_neg_parts ha hab hs hz]
  set bTerm := (b : ℂ) ^ (s - 1) * (cexp (-(z * b)) / -z)
  set aTerm := (a : ℂ) ^ (s - 1) * (cexp (-(z * a)) / -z)
  set rem := ∫ x in a..b, ((s - 1) * (x : ℂ) ^ (s - 2)) * (cexp (-(z * x)) / -z)
  have hB (x : ℝ) (hx : 0 < x) :
      ‖(x : ℂ) ^ (s - 1) * (cexp (-(z * x)) / -z)‖ ≤ x ^ (s.re - 1) := by
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hx.le _) (norm_cexp_neg_div_le hx.le hre hn)
  have haB : ‖aTerm‖ ≤ a ^ (s.re - 1) := hB a ha
  have hbB : ‖bTerm‖ ≤ b ^ (s.re - 1) := hB b (ha.trans_le hab)
  have hrem := norm_integral_cpow_deriv_cexp_neg_le ha hab hs₁ hre hn
  calc
    ‖bTerm - aTerm - rem‖ ≤ ‖bTerm - aTerm‖ + ‖rem‖ := norm_sub_le _ _
    _ ≤ ‖bTerm‖ + ‖aTerm‖ + ‖rem‖ := add_le_add_left (norm_sub_le bTerm aTerm) ‖rem‖
    _ ≤ b ^ (s.re - 1) + a ^ (s.re - 1) + ‖s - 1‖ * (a ^ (s.re - 1) / (1 - s.re)) :=
      add_le_add (add_le_add hbB haB) hrem
    _ = a ^ (s.re - 1) * (1 + ‖s - 1‖ / (1 - s.re)) + b ^ (s.re - 1) := by
      have hcomm : ‖s - 1‖ * (a ^ (s.re - 1) / (1 - s.re)) =
          a ^ (s.re - 1) * (‖s - 1‖ / (1 - s.re)) := by
        rw [div_eq_mul_inv, mul_comm ‖s - 1‖, mul_assoc, mul_comm ((1 - s.re)⁻¹),
          ← div_eq_mul_inv]
      have hfac : a ^ (s.re - 1) + a ^ (s.re - 1) * (‖s - 1‖ / (1 - s.re)) =
          a ^ (s.re - 1) * (1 + ‖s - 1‖ / (1 - s.re)) := by
        nth_rw 1 [← mul_one (a ^ (s.re - 1))]
        rw [← mul_add]
      rw [add_assoc, add_comm (b ^ (s.re - 1)), hcomm, hfac]

/-- GAPS entry 6.12. `x^p e^{-c x}` is integrable on `(a, ∞)` for `a > 0` and `c > 0`. -/
lemma integrableOn_rpow_mul_exp_neg_Ioi {p c a : ℝ} (ha : 0 < a) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => x ^ p * Real.exp (-c * x)) (Ioi a) := by
  have ho : (fun x => x ^ p * Real.exp (-c * x)) =o[atTop]
      (fun x => Real.exp (-(c / 2) * x)) := by
    refine ((isLittleO_rpow_exp_pos_mul_atTop p (half_pos hc)).mul_isBigO
      (Asymptotics.isBigO_refl (fun x : ℝ => Real.exp (-c * x)) atTop)).congr_right fun x => ?_
    rw [← Real.exp_add]
    ring
  have hO := ho.isBigO
  rw [Asymptotics.isBigO_iff'] at hO
  obtain ⟨C, _, hbound⟩ := hO
  rw [eventually_atTop] at hbound
  obtain ⟨A, hA⟩ := hbound
  let B := max A (a + 1)
  have hB : a ≤ B := le_trans (by linarith : a ≤ a + 1) (le_max_right _ _)
  have hcomp : IntegrableOn (fun x => x ^ p * Real.exp (-c * x)) (Ioc a B) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hB]
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hB]
    exact (continuousOn_id.rpow_const fun x hx =>
      Or.inl ((ha.trans_le (mem_Icc.mp hx).1).ne')).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have htail : IntegrableOn (fun x => x ^ p * Real.exp (-c * x)) (Ioi B) := by
    refine Integrable.mono'
      ((integrableOn_exp_mul_Ioi (by linarith : -(c / 2) < 0) B).integrable.const_mul C)
      (ContinuousOn.aestronglyMeasurable
        ((continuousOn_id.rpow_const fun x hx =>
          Or.inl ((lt_of_le_of_lt (ha.le.trans hB) hx).ne')).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hle := hA x ((le_max_left _ _).trans hx.le)
    have hx0 : 0 < x := (ha.le.trans hB).trans_lt hx
    simpa [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le p) (Real.exp_nonneg (-c * x))),
      abs_of_nonneg (Real.exp_nonneg (-(c / 2) * x))] using hle
  rw [← Ioc_union_Ioi_eq_Ioi hB]
  exact hcomp.union htail

/-- GAPS entry 6.12. `x^{s-1} e^{-z x}` is integrable on `(a, ∞)` for `a > 0` and `Re z > 0`. -/
lemma integrableOn_cpow_mul_cexp_neg_Ioi {s z : ℂ} {a : ℝ} (ha : 0 < a) (hz : 0 < z.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) * cexp (-(z * x))) (Ioi a) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (s - 1) * cexp (-(z * x)))
      (volume.restrict (Ioi a)) :=
    ContinuousOn.aestronglyMeasurable (fun x hx =>
      ((continuousAt_ofReal_cpow_const x (s - 1) (Or.inr (ha.trans hx).ne')).mul
        ((continuous_exp.comp (continuous_const.mul continuous_ofReal).neg).continuousAt)
          ).continuousWithinAt)
      measurableSet_Ioi
  rw [IntegrableOn, ← integrable_norm_iff hmeas]
  have hrpow := integrableOn_rpow_mul_exp_neg_Ioi (p := (s - 1).re) ha hz
  unfold IntegrableOn at hrpow
  refine Integrable.congr hrpow ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := ha.trans hx
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx0, norm_exp]
  have hre : (-(z * (x : ℂ))).re = -(z.re * x) := by
    rw [neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  rw [hre, ← neg_mul]

/-- GAPS entry 6.12. The tail `∫_a^∞ x^{s-1} e^{-z x} dx` is `O(a^{Re s - 1})`. -/
lemma norm_integral_Ioi_cpow_mul_cexp_neg_le {s z : ℂ} {a : ℝ} (ha : 0 < a) (hs₁ : s.re < 1)
    (hz : 0 < z.re) (hn : 1 ≤ ‖z‖) :
    ‖∫ x in Ioi a, (x : ℂ) ^ (s - 1) * cexp (-(z * x))‖ ≤
      a ^ (s.re - 1) * (1 + ‖s - 1‖ / (1 - s.re)) := by
  have hint : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) * cexp (-(z * x))) (Ioi a) :=
    integrableOn_cpow_mul_cexp_neg_Ioi ha hz
  have hpow : Tendsto (fun b : ℝ => b ^ (s.re - 1)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - s.re)).congr fun _ => by rw [neg_sub]
  have hlim := ((intervalIntegral_tendsto_integral_Ioi a hint tendsto_id).norm).sub hpow
  have hle0 : ‖∫ x in Ioi a, (x : ℂ) ^ (s - 1) * cexp (-(z * x))‖ - 0 ≤
      a ^ (s.re - 1) * (1 + ‖s - 1‖ / (1 - s.re)) :=
    le_of_tendsto hlim <| by
      filter_upwards [eventually_ge_atTop a] with b hb
      rw [id_eq]
      exact (sub_le_iff_le_add).mpr (norm_integral_cpow_mul_cexp_neg_le ha hb hs₁ hz.le hn)
  rw [sub_zero] at hle0
  exact hle0

/-- GAPS entry 6.12. `(ε - θ)^{-s} → (-θ)^{-s}` as `ε → 0⁺`, for `θ = ±I`. -/
lemma tendsto_sub_I_cpow {θ s : ℂ} (hθ : θ = I ∨ θ = -I) :
    Tendsto (fun ε : ℝ => ((ε : ℂ) - θ) ^ (-s)) (𝓝[>] 0) (𝓝 ((-θ) ^ (-s))) := by
  have hbase : Tendsto (fun ε : ℝ => (ε : ℂ) - θ) (𝓝[>] 0) (𝓝 ((0 : ℂ) - θ)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds (continuous_ofReal.tendsto (0 : ℝ))).sub
      (tendsto_const_nhds (x := θ))
  rw [show (0 : ℂ) - θ = -θ by rw [zero_sub]] at hbase
  refine hbase.cpow (tendsto_const_nhds (x := -s)) ?_
  rcases hθ with rfl | rfl <;>
    simp [mem_slitPlane_iff, neg_neg, neg_re, neg_im, I_re, I_im]

/-- GAPS entry 6.12. The damped Gamma integral tends to `(-θ)^{-s} Γ(s)`. -/
lemma tendsto_integral_cpow_mul_cexp_damped {s θ : ℂ} (hs₀ : 0 < s.re) (hθ : θ = I ∨ θ = -I) :
    Tendsto (fun ε : ℝ => ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * cexp (-(((ε : ℂ) - θ) * t)))
      (𝓝[>] 0) (𝓝 ((-θ) ^ (-s) * Gamma s)) := by
  have hre : ∀ ε : ℝ, 0 < ε → 0 < ((ε : ℂ) - θ).re := by
    intro ε hε
    rcases hθ with rfl | rfl <;> simp [sub_re, ofReal_re, hε]
  refine ((tendsto_sub_I_cpow hθ).mul_const (Gamma s)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hs₀ (hre ε hε), mul_comm]

/-- GAPS entry 6.12. On a finite interval, the damping `e^{-ε x}` may be removed. -/
lemma tendsto_integral_cpow_mul_cexp_nhdsGT {s θ : ℂ} (hs₀ : 0 < s.re) (hθ : θ = I ∨ θ = -I)
    {R : ℝ} (hR : 0 < R) :
    Tendsto (fun ε : ℝ => ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp (-(((ε : ℂ) - θ) * x)))
      (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp (θ * x))) := by
  refine tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (bound := fun x => x ^ (s.re - 1))
    (l := 𝓝[>] (0 : ℝ)) ?meas ?bound (intervalIntegrable_rpow' (by linarith : -1 < s.re - 1)) ?lim
  · filter_upwards [self_mem_nhdsWithin] with ε _
    rw [uIoc_of_le hR.le]
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    intro x hx
    exact ((continuousAt_ofReal_cpow_const x (s - 1) (Or.inr hx.1.ne')).mul
      ((continuous_exp.comp (continuous_const.mul continuous_ofReal).neg).continuousAt)
        ).continuousWithinAt
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine ae_of_all _ fun x hx => ?_
    rw [uIoc_of_le hR.le] at hx
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx.1, norm_exp]
    have hθre : θ.re = 0 := by rcases hθ with rfl | rfl <;> simp
    have hre : (-(((ε : ℂ) - θ) * x)).re = -ε * x := by
      simp [neg_re, mul_re, sub_re, ofReal_re, ofReal_im, hθre]
    rw [hre]
    have hexp : Real.exp (-ε * x) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [hε.le, hx.1.le]
    calc
      x ^ (s.re - 1) * Real.exp (-ε * x) ≤ x ^ (s.re - 1) * 1 := by
        gcongr
        exact Real.rpow_nonneg hx.1.le _
      _ = x ^ (s.re - 1) := mul_one _
  · refine ae_of_all _ fun x hx => ?_
    rw [uIoc_of_le hR.le] at hx
    have hεt : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (continuous_ofReal.tendsto (0 : ℝ))
    have harg := ((hεt.sub (tendsto_const_nhds (x := θ))).mul_const (x : ℂ)).neg
    have hpt : -((0 - θ) * (x : ℂ)) = θ * x := by
      rw [zero_sub, neg_mul, neg_neg]
    rw [hpt] at harg
    exact ((continuous_exp.tendsto _).comp harg).const_mul _

/-- GAPS entry 6.12. `‖θ‖ = 1` and `θ` is pure imaginary, for `θ = ±I`. -/
lemma one_le_norm_sub_I {ε : ℝ} {θ : ℂ} (hθ : θ = I ∨ θ = -I) : 1 ≤ ‖(ε : ℂ) - θ‖ := by
  have hsq : ‖(ε : ℂ) - θ‖ ^ 2 = ε ^ 2 + 1 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    rcases hθ with rfl | rfl
    · rw [sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im]
      ring
    · rw [sub_re, sub_im, ofReal_re, ofReal_im, neg_re, neg_im, I_re, I_im]
      ring
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ε, hsq]) (norm_nonneg _)

/-- GAPS entry 6.12. Distance from the partial integral of `x^{s-1} e^{θ x}` to its Gamma limit. -/
lemma norm_integral_cpow_mul_cexp_sub_le {s θ : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1)
    (hθ : θ = I ∨ θ = -I) {R : ℝ} (hR : 0 < R) :
    ‖(∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp (θ * x)) - (-θ) ^ (-s) * Gamma s‖ ≤
      R ^ (s.re - 1) * (1 + ‖s - 1‖ / (1 - s.re)) := by
  let L := (-θ) ^ (-s) * Gamma s
  let K := R ^ (s.re - 1) * (1 + ‖s - 1‖ / (1 - s.re))
  have hJ := tendsto_integral_cpow_mul_cexp_nhdsGT hs₀ hθ hR
  have hI := tendsto_integral_cpow_mul_cexp_damped hs₀ hθ
  have htail (ε : ℝ) (hε : 0 < ε) :
      ‖(∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * cexp (-(((ε : ℂ) - θ) * t))) -
          ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp (-(((ε : ℂ) - θ) * x))‖ ≤ K := by
    have hre : 0 < ((ε : ℂ) - θ).re := by
      rcases hθ with rfl | rfl <;> simp [sub_re, ofReal_re, hε]
    have hint := integrableOn_cpow_mul_exp_neg_mul_Ioi hs₀ hre
    rw [integral_of_le hR.le]
    have hsub : Ioc (0 : ℝ) R ⊆ Ioi (0 : ℝ) := fun x hx => hx.1
    have hdiff := setIntegral_sdiff (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) R)) hint hsub
    have hset : Ioi (0 : ℝ) \ Ioc (0 : ℝ) R = Ioi R := by
      ext x
      refine ⟨fun h => ?_, fun h => ⟨hR.trans h, fun hmem => (not_le_of_gt h) hmem.2⟩⟩
      have hxR : ¬ x ≤ R := fun hx => h.2 ⟨h.1, hx⟩
      exact lt_of_not_ge hxR
    rw [hset] at hdiff
    rw [← hdiff]
    exact norm_integral_Ioi_cpow_mul_cexp_neg_le hR hs₁ hre (one_le_norm_sub_I hθ)
  have hle (ε : ℝ) (hε : 0 < ε) :
      ‖(∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp (-(((ε : ℂ) - θ) * x))) - L‖ ≤
        K + ‖(∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * cexp (-(((ε : ℂ) - θ) * t))) - L‖ := by
    let J := ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp (-(((ε : ℂ) - θ) * x))
    let Iε := ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * cexp (-(((ε : ℂ) - θ) * t))
    calc
      ‖J - L‖ = ‖(J - Iε) + (Iε - L)‖ := by congr 1; ring
      _ ≤ ‖J - Iε‖ + ‖Iε - L‖ := norm_add_le _ _
      _ = ‖Iε - J‖ + ‖Iε - L‖ := by rw [← norm_neg, neg_sub]
      _ ≤ K + ‖Iε - L‖ := by gcongr; exact htail ε hε
  have hbound := (tendsto_const_nhds (x := K)).add
    ((hI.sub (tendsto_const_nhds (x := L))).norm)
  rw [sub_self, norm_zero, add_zero] at hbound
  suffices ‖(∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp (θ * x)) - L‖ ≤ K by
    dsimp [K, L] at this
    exact this
  exact le_of_tendsto_of_tendsto ((hJ.sub (tendsto_const_nhds (x := L))).norm) hbound
    (by filter_upwards [self_mem_nhdsWithin] with ε hε using hle ε hε)

/-- GAPS entry 6.12. Improper integral of `x^{s-1} e^{θ x}` for `θ = ±I`. -/
lemma tendsto_integral_cpow_mul_cexp_mul {s θ : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1)
    (hθ : θ = I ∨ θ = -I) :
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp (θ * x)) atTop
      (𝓝 ((-θ) ^ (-s) * Gamma s)) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  rw [← eventually_atTop]
  have hden : 0 < 1 - s.re := by linarith
  have hK : 0 < 1 + ‖s - 1‖ / (1 - s.re) := by
    have : 0 ≤ ‖s - 1‖ / (1 - s.re) := div_nonneg (norm_nonneg _) hden.le
    linarith
  have hsmall : Tendsto (fun R : ℝ => R ^ (s.re - 1) * (1 + ‖s - 1‖ / (1 - s.re))) atTop
      (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop hden).congr fun _ => by rw [neg_sub]).mul_const
      (1 + ‖s - 1‖ / (1 - s.re))
    rw [zero_mul] at h
    exact h
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hsmall.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)] with R hR hball
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hR.le _) hK.le)] at hball
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (norm_integral_cpow_mul_cexp_sub_le hs₀ hs₁ hθ hR) hball

/-- The oscillatory exponential pair (GAPS entry 6.12; synopsis 6.12): for `0 < Re s < 1`,
`∫₀^R x^{s-1} e^{ix} dx → e^{iπs/2} Γ(s)` as `R → ∞`. PK, (3.3.9), p. 91. -/
theorem tendsto_integral_cpow_mul_cexp_I {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp (x * I)) atTop
      (𝓝 (cexp (I * Real.pi * s / 2) * Gamma s)) := by
  have h := tendsto_integral_cpow_mul_cexp_mul hs₀ hs₁ (Or.inl rfl)
  rw [cpow_neg_I_neg] at h
  refine h.congr fun R => ?_
  refine integral_congr fun x _ => ?_
  rw [mul_comm I (x : ℂ)]

/-- GAPS entry 6.12. `x^{s-1} e^{θ x}` is interval integrable on `[0, R]` for `θ = ±I`. -/
lemma intervalIntegrable_cpow_mul_cexp_I {s θ : ℂ} (hs₀ : 0 < s.re) (hθ : θ = I ∨ θ = -I)
    {R : ℝ} (hR : 0 ≤ R) :
    IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (s - 1) * cexp (θ * x)) volume 0 R := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
  have hmeas : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (s - 1) * cexp (θ * x))
      (volume.restrict (Ioc 0 R)) :=
    ContinuousOn.aestronglyMeasurable (fun x hx =>
      ((continuousAt_ofReal_cpow_const x (s - 1) (Or.inr hx.1.ne')).mul
        ((continuous_exp.comp (continuous_const.mul continuous_ofReal)).continuousAt)
          ).continuousWithinAt) measurableSet_Ioc
  rw [IntegrableOn, ← integrable_norm_iff hmeas]
  have hrpow := (intervalIntegrable_rpow' (by linarith : -1 < s.re - 1) (a := 0) (b := R)).1
  unfold IntegrableOn at hrpow
  refine Integrable.congr hrpow ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx.1, norm_exp]
  have hre : (θ * (x : ℂ)).re = 0 := by
    rcases hθ with rfl | rfl <;> simp [mul_re, ofReal_re, ofReal_im, I_re, I_im, neg_re]
  have hrexp : (s - 1).re = s.re - 1 := by
    rw [sub_re, one_re]
  rw [hre, hrexp, Real.exp_zero, mul_one]

/-- The cosine pair (GAPS entry 6.12; synopsis 6.12): for `0 < Re s < 1`,
`∫₀^R x^{s-1} cos x dx → Γ(s) cos(πs/2)` as `R → ∞`. Sneddon, (4-1-12), p. 264. For real `s`
this is lean-DLMF's `DLMF.Gamma.Gamma_cos`. -/
theorem tendsto_integral_cpow_mul_cos {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * Real.cos x) atTop
      (𝓝 (Gamma s * Complex.cos (Real.pi * s / 2))) := by
  have hI := tendsto_integral_cpow_mul_cexp_mul hs₀ hs₁ (Or.inl rfl)
  have hJ := tendsto_integral_cpow_mul_cexp_mul hs₀ hs₁ (Or.inr rfl)
  rw [cpow_neg_I_neg] at hI
  rw [neg_neg, cpow_I_neg] at hJ
  have hsum := (hI.add hJ).const_mul ((2 : ℂ)⁻¹)
  have hlim : (2 : ℂ)⁻¹ * (cexp (I * Real.pi * s / 2) * Gamma s +
      cexp (-I * Real.pi * s / 2) * Gamma s) =
      Gamma s * Complex.cos (Real.pi * s / 2) := by
    rw [Complex.cos]
    have hφ : I * Real.pi * s / 2 = Real.pi * s / 2 * I := by ring
    have hψ : -I * Real.pi * s / 2 = -(Real.pi * s / 2 * I) := by ring
    rw [hφ, hψ]
    ring
  rw [hlim] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  rw [← intervalIntegral.integral_add (intervalIntegrable_cpow_mul_cexp_I hs₀ (Or.inl rfl) hR)
      (intervalIntegrable_cpow_mul_cexp_I hs₀ (Or.inr rfl) hR),
    ← intervalIntegral.integral_const_mul]
  refine integral_congr fun x _ => ?_
  rw [ofReal_cos, Complex.cos]
  have h1 : I * (x : ℂ) = (x : ℂ) * I := by ring
  have h2 : (-I) * (x : ℂ) = -((x : ℂ) * I) := by ring
  rw [h1, h2]
  ring

/-- GAPS entry 6.12. `cos(π s / 2) ≠ 0` for `-1 < Re s < 1`. -/
lemma cos_pi_mul_div_two_ne_zero {s : ℂ} (hs₀ : -1 < s.re) (hs₁ : s.re < 1) :
    Complex.cos (Real.pi * s / 2) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp h
  have hs' : s = 2 * (k : ℂ) + 1 := by
    have hπ : (↑Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    apply mul_left_cancel₀ hπ
    have hmul : (↑Real.pi * s / 2) * 2 = ↑Real.pi * s := by ring
    rw [← hmul, hk]
    ring
  have hre : s.re = 2 * (k : ℝ) + 1 := by
    have hkC : (k : ℂ) = ↑(k : ℝ) := by norm_cast
    have h2c : (2 : ℂ) = ↑(2 : ℝ) := by norm_cast
    have h1c : (1 : ℂ) = ↑(1 : ℝ) := by norm_cast
    rw [hs', hkC, h2c, h1c, ← ofReal_mul, ← ofReal_add, ofReal_re]
  have habs : 1 ≤ |s.re| := by
    rw [hre]
    rcases le_or_gt (0 : ℤ) k with hk0 | hk0
    · have hkR : (0 : ℝ) ≤ k := by exact_mod_cast hk0
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hk1 : k ≤ -1 := by omega
      have hkR : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
      rw [abs_of_nonpos (by linarith)]
      linarith
  exact (not_lt_of_ge habs) (abs_lt.mpr ⟨hs₀, hs₁⟩)

/-- GAPS entry 6.12. `sin(π s / 2) ≠ 0` for `-1 < Re s < 1` and `s ≠ 0`. -/
lemma sin_pi_mul_div_two_ne_zero {s : ℂ} (hs₀ : -1 < s.re) (hs₁ : s.re < 1) (hs : s ≠ 0) :
    Complex.sin (Real.pi * s / 2) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h
  have hs' : s = 2 * (k : ℂ) := by
    have hπ : (↑Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    apply mul_left_cancel₀ hπ
    have hmul : (↑Real.pi * s / 2) * 2 = ↑Real.pi * s := by ring
    rw [← hmul, hk]
    ring
  have hre : s.re = 2 * (k : ℝ) := by
    have hkC : (k : ℂ) = ↑(k : ℝ) := by norm_cast
    have h2c : (2 : ℂ) = ↑(2 : ℝ) := by norm_cast
    rw [hs', hkC, h2c, ← ofReal_mul, ofReal_re]
  have hlt : |s.re| < 1 := abs_lt.mpr ⟨hs₀, hs₁⟩
  rw [hre, abs_mul, abs_two] at hlt
  have hk0 : k = 0 := by
    by_contra hk1
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hk1
    have hmul : |(k : ℝ)| * 2 < 1 := by
      rw [mul_comm]
      exact hlt
    have : |(k : ℝ)| < 1 / 2 :=
      (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr hmul
    linarith
  exact hs (by simp [hs', hk0])

/-- GAPS entry 6.12. Reflection form of `Γ(s) sin(π s / 2)` on the strip, for `s ≠ 0`. -/
lemma gamma_mul_sin_eq_pi_div {s : ℂ} (hs₀ : -1 < s.re) (hs₁ : s.re < 1) (hs : s ≠ 0) :
    Gamma s * Complex.sin (Real.pi * s / 2) =
      Real.pi / (2 * Gamma (1 - s) * Complex.cos (Real.pi * s / 2)) := by
  have hcos := cos_pi_mul_div_two_ne_zero hs₀ hs₁
  have hsin := sin_pi_mul_div_two_ne_zero hs₀ hs₁ hs
  have hΓ1 : Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero fun m hsm => by
    have hre : (1 - s).re = -↑m := by rw [hsm, neg_re, ← ofReal_natCast, ofReal_re]
    rw [sub_re, one_re] at hre
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith [hs₁, hm]
  have htwo : Complex.sin (↑Real.pi * s) =
      2 * Complex.sin (Real.pi * s / 2) * Complex.cos (Real.pi * s / 2) := by
    rw [← Complex.sin_two_mul]
    congr 1
    ring
  have hsinπ : Complex.sin (↑Real.pi * s) ≠ 0 := by
    rw [htwo]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hsin) hcos
  have href := Complex.Gamma_mul_Gamma_one_sub s
  have hcancel : ↑Real.pi * Complex.sin (Real.pi * s / 2) /
      (2 * Complex.sin (Real.pi * s / 2) * Complex.cos (Real.pi * s / 2)) =
      ↑Real.pi / (2 * Complex.cos (Real.pi * s / 2)) := by
    have hord : 2 * Complex.sin (Real.pi * s / 2) * Complex.cos (Real.pi * s / 2) =
        (2 * Complex.cos (Real.pi * s / 2)) * Complex.sin (Real.pi * s / 2) := by ring
    rw [hord, div_eq_mul_inv, mul_inv_rev]
    set z := Complex.sin (Real.pi * s / 2)
    set w := 2 * Complex.cos (Real.pi * s / 2)
    have hassoc : ↑Real.pi * z * (z⁻¹ * w⁻¹) = ↑Real.pi * (z * z⁻¹) * w⁻¹ := by
      rw [← mul_assoc, mul_assoc ↑Real.pi z z⁻¹]
    rw [hassoc, mul_inv_cancel₀ hsin, mul_one, ← div_eq_mul_inv]
  have hback : ↑Real.pi / (2 * Gamma (1 - s) * Complex.cos (Real.pi * s / 2)) *
      Gamma (1 - s) = ↑Real.pi / (2 * Complex.cos (Real.pi * s / 2)) := by
    have hden : 2 * Gamma (1 - s) * Complex.cos (Real.pi * s / 2) =
        (2 * Complex.cos (Real.pi * s / 2)) * Gamma (1 - s) := by ring
    rw [hden, div_mul_eq_mul_div, div_eq_mul_inv, mul_inv_rev]
    set g := Gamma (1 - s)
    set w := 2 * Complex.cos (Real.pi * s / 2)
    have hassoc : ↑Real.pi * g * (g⁻¹ * w⁻¹) = ↑Real.pi * (g * g⁻¹) * w⁻¹ := by
      rw [← mul_assoc, mul_assoc ↑Real.pi g g⁻¹]
    rw [hassoc, mul_inv_cancel₀ hΓ1, mul_one, ← div_eq_mul_inv]
  apply mul_right_cancel₀ hΓ1
  calc
    Gamma s * Complex.sin (Real.pi * s / 2) * Gamma (1 - s)
        = Gamma s * Gamma (1 - s) * Complex.sin (Real.pi * s / 2) := by ring
    _ = ↑Real.pi / Complex.sin (↑Real.pi * s) * Complex.sin (Real.pi * s / 2) := by rw [href]
    _ = ↑Real.pi * Complex.sin (Real.pi * s / 2) / Complex.sin (↑Real.pi * s) := by ring
    _ = ↑Real.pi * Complex.sin (Real.pi * s / 2) /
          (2 * Complex.sin (Real.pi * s / 2) * Complex.cos (Real.pi * s / 2)) := by rw [htwo]
    _ = ↑Real.pi / (2 * Complex.cos (Real.pi * s / 2)) := hcancel
    _ = Real.pi / (2 * Gamma (1 - s) * Complex.cos (Real.pi * s / 2)) * Gamma (1 - s) :=
          hback.symm

/-- GAPS entry 6.12. `x^p → 0` as `x → 0⁺` when `p > 0`. -/
lemma tendsto_rpow_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ => x ^ p) (𝓝[>] 0) (𝓝 0) := by
  refine (Real.tendsto_exp_atBot.comp
    (Real.tendsto_log_nhdsGT_zero.const_mul_atBot hp)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Function.comp_apply, Real.rpow_def_of_pos hx, mul_comm]

/-- GAPS entry 6.12. `x^s sin x → 0` as `x → 0⁺` when `-1 < Re s`. -/
lemma tendsto_cpow_mul_sin_zero {s : ℂ} (hs : -1 < s.re) :
    Tendsto (fun a : ℝ => (a : ℂ) ^ s * (Real.sin a : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_rpow_nhdsGT_zero (by linarith : 0 < s.re + 1))
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ha, norm_real, Real.norm_eq_abs]
  have hsin : |Real.sin a| ≤ a :=
    le_of_le_of_eq (Real.abs_sin_le_abs (x := a)) (abs_of_nonneg ha.le)
  have hmul := mul_le_mul_of_nonneg_left hsin (Real.rpow_nonneg ha.le s.re)
  rw [← Real.rpow_add_one ha.ne' s.re] at hmul
  exact hmul

/-- GAPS entry 6.12. `x^s sin x → 0` as `x → ∞` when `Re s < 0`. -/
lemma tendsto_cpow_mul_sin_atTop {s : ℂ} (hs : s.re < 0) :
    Tendsto (fun R : ℝ => (R : ℂ) ^ s * (Real.sin R : ℂ)) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_rpow_neg_atTop (neg_pos.mpr hs)).congr fun _ => by rw [neg_neg])
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hR, norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hR.le _) (Real.abs_sin_le_one R)

/-- GAPS entry 6.12. `x^{s-1} sin x` is interval integrable on `[0, R]` for `-1 < Re s`. -/
lemma intervalIntegrable_cpow_mul_sin {s : ℂ} (hs : -1 < s.re) {R : ℝ} (hR : 0 ≤ R) :
    IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (s - 1) * Real.sin x) volume 0 R := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
  have hmeas : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (s - 1) * Real.sin x)
      (volume.restrict (Ioc 0 R)) :=
    ContinuousOn.aestronglyMeasurable (fun x hx =>
      ((continuousAt_ofReal_cpow_const x (s - 1) (Or.inr hx.1.ne')).mul
        ((continuous_ofReal.comp Real.continuous_sin).continuousAt)).continuousWithinAt)
      measurableSet_Ioc
  rw [IntegrableOn, ← integrable_norm_iff hmeas]
  have hrpow := (intervalIntegrable_rpow' hs (a := 0) (b := R)).1
  unfold IntegrableOn at hrpow
  refine Integrable.mono' hrpow hmeas.norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx.1, norm_real, Real.norm_eq_abs]
  have hrexp : (s - 1).re = s.re - 1 := by rw [sub_re, one_re]
  rw [hrexp]
  have hsin : |Real.sin x| ≤ x :=
    le_of_le_of_eq (Real.abs_sin_le_abs (x := x)) (abs_of_nonneg hx.1.le)
  have hmul : x ^ (s.re - 1) * |Real.sin x| ≤ x ^ (s.re - 1) * x :=
    mul_le_mul_of_nonneg_left hsin (Real.rpow_nonneg hx.1.le (s.re - 1))
  rw [← Real.rpow_add_one hx.1.ne' (s.re - 1)] at hmul
  have hadd : s.re - 1 + 1 = s.re := by ring
  rwa [hadd] at hmul

/-- GAPS entry 6.12. `x^s cos x` is interval integrable on `[0, R]` for `-1 < Re s`. -/
lemma intervalIntegrable_cpow_mul_cos {s : ℂ} (hs : -1 < s.re) {R : ℝ} (hR : 0 ≤ R) :
    IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ s * Real.cos x) volume 0 R := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
  have hmeas : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ s * Real.cos x)
      (volume.restrict (Ioc 0 R)) :=
    ContinuousOn.aestronglyMeasurable (fun x hx =>
      ((continuousAt_ofReal_cpow_const x s (Or.inr hx.1.ne')).mul
        ((continuous_ofReal.comp Real.continuous_cos).continuousAt)).continuousWithinAt)
      measurableSet_Ioc
  rw [IntegrableOn, ← integrable_norm_iff hmeas]
  have hrpow := (intervalIntegrable_rpow' hs (a := 0) (b := R)).1
  unfold IntegrableOn at hrpow
  refine Integrable.mono' hrpow hmeas.norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx.1, norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hx.1.le _) (Real.abs_cos_le_one x)

/-- GAPS entry 6.12. The integral from `0` to `a` vanishes as `a → 0⁺`. -/
lemma tendsto_intervalIntegral_nhdsGT_zero {f : ℝ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : IntervalIntegrable f volume 0 R) :
    Tendsto (fun a : ℝ => ∫ x in (0 : ℝ)..a, f x) (𝓝[>] 0) (𝓝 0) := by
  have hint : IntegrableOn f (uIcc 0 R) := by
    rw [uIcc_of_le hR.le]
    exact hf.1.congr_set_ae Ioc_ae_eq_Icc.symm
  have htend := (continuousOn_primitive_interval hint (0 : ℝ) left_mem_uIcc).tendsto
  rw [integral_same, Set.uIcc_of_le hR.le, nhdsWithin_Icc_eq_nhdsGE hR] at htend
  exact htend.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)

/-- GAPS entry 6.12. Moving the lower endpoint to `0` does not change the integral. -/
lemma tendsto_intervalIntegral_left_nhdsGT {f : ℝ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : IntervalIntegrable f volume 0 R) :
    Tendsto (fun a : ℝ => ∫ x in a..R, f x) (𝓝[>] 0)
      (𝓝 (∫ x in (0 : ℝ)..R, f x)) := by
  have hlow := tendsto_intervalIntegral_nhdsGT_zero hR hf
  have heq : (fun a : ℝ => (∫ x in (0 : ℝ)..R, f x) - ∫ x in (0 : ℝ)..a, f x) =ᶠ[𝓝[>] (0 : ℝ)]
      fun a : ℝ => ∫ x in a..R, f x := by
    filter_upwards [Ioo_mem_nhdsGT hR] with a ha
    have hsub : uIcc a R ⊆ uIcc 0 R := by
      rw [Set.uIcc_of_le ha.2.le, Set.uIcc_of_le hR.le]
      exact Icc_subset_Icc_left ha.1.le
    have hsub0 : uIcc 0 a ⊆ uIcc 0 R := by
      rw [Set.uIcc_of_le ha.1.le, Set.uIcc_of_le hR.le]
      exact Icc_subset_Icc_right ha.2.le
    have hadd := integral_add_adjacent_intervals (hf.mono_set hsub0) (hf.mono_set hsub)
    refine Eq.symm ?_
    rw [eq_sub_iff_add_eq, add_comm]
    exact hadd
  have hconst : Tendsto (fun _ : ℝ => ∫ x in (0 : ℝ)..R, f x) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in (0 : ℝ)..R, f x)) := tendsto_const_nhds
  have hdiff := hconst.sub hlow
  rw [sub_zero] at hdiff
  exact hdiff.congr' heq

/-- GAPS entry 6.12. Integration by parts for `x^{s-1} sin x` on an interval in `(0, ∞)`. -/
lemma integral_cpow_mul_sin_parts {s : ℂ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hs : s ≠ 0) :
    ∫ x in a..b, (x : ℂ) ^ (s - 1) * Real.sin x =
      (b : ℂ) ^ s / s * Real.sin b - (a : ℂ) ^ s / s * Real.sin a -
        ∫ x in a..b, (x : ℂ) ^ s / s * Real.cos x := by
  have h0 (x : ℝ) (hx : x ∈ uIcc a b) : x ≠ 0 := by
    rw [uIcc_of_le hab] at hx
    exact (ha.trans_le (mem_Icc.mp hx).1).ne'
  have hu : ∀ x ∈ uIcc a b, HasDerivAt (fun y : ℝ => (Real.sin y : ℂ)) (Real.cos x : ℂ) x :=
    fun x _ => (Real.hasDerivAt_sin x).ofReal_comp
  have hv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun y : ℝ => (y : ℂ) ^ s / s) ((x : ℂ) ^ (s - 1)) x := by
    intro x hx
    have hd := (hasDerivAt_ofReal_cpow_const (h0 x hx) hs).div_const s
    rw [mul_div_cancel_left₀ _ hs] at hd
    exact hd
  have hu' : IntervalIntegrable (fun y : ℝ => (Real.cos y : ℂ)) volume a b :=
    (continuous_ofReal.comp Real.continuous_cos).intervalIntegrable a b
  have hv' : IntervalIntegrable (fun y : ℝ => (y : ℂ) ^ (s - 1)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    intro y hy
    exact (continuousAt_ofReal_cpow_const y (s - 1) (Or.inr (h0 y hy))).continuousWithinAt
  have hmul := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hcomm : (∫ x in a..b, (x : ℂ) ^ (s - 1) * Real.sin x) =
      ∫ x in a..b, (Real.sin x : ℂ) * (x : ℂ) ^ (s - 1) :=
    integral_congr fun x _ => mul_comm _ _
  have hb : (Real.sin b : ℂ) * ((b : ℂ) ^ s / s) = (b : ℂ) ^ s / s * Real.sin b := by ring
  have ha' : (Real.sin a : ℂ) * ((a : ℂ) ^ s / s) = (a : ℂ) ^ s / s * Real.sin a := by ring
  have hi : ∫ x in a..b, (Real.cos x : ℂ) * ((x : ℂ) ^ s / s) =
      ∫ x in a..b, (x : ℂ) ^ s / s * Real.cos x :=
    integral_congr fun x _ => mul_comm _ _
  rw [hcomm, hmul, hb, ha', hi]

/-- GAPS entry 6.12. The integrated form of `x^{s-1} sin x` on `[0, R]`, for `-1 < Re s < 0`. -/
lemma integral_cpow_mul_sin_eq_parts {s : ℂ} (hs₀ : -1 < s.re) (hs₁ : s.re < 0) {R : ℝ}
    (hR : 0 < R) :
    ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * Real.sin x =
      ((R : ℂ) ^ s * Real.sin R) / s -
        (∫ x in (0 : ℝ)..R, (x : ℂ) ^ s * Real.cos x) / s := by
  have hs : s ≠ 0 := by
    intro h
    rw [h, zero_re] at hs₁
    exact lt_irrefl _ hs₁
  have hsinI := intervalIntegrable_cpow_mul_sin hs₀ hR.le
  have hcosI := intervalIntegrable_cpow_mul_cos hs₀ hR.le
  have hleft := tendsto_intervalIntegral_left_nhdsGT hR hsinI
  have hcosL := tendsto_intervalIntegral_left_nhdsGT hR hcosI
  have hbd := tendsto_cpow_mul_sin_zero hs₀
  have hright : Tendsto (fun a : ℝ =>
      (((R : ℂ) ^ s * Real.sin R) - ((a : ℂ) ^ s * Real.sin a)) / s -
        (∫ x in a..R, (x : ℂ) ^ s * Real.cos x) / s) (𝓝[>] 0)
      (𝓝 (((R : ℂ) ^ s * Real.sin R) / s -
        (∫ x in (0 : ℝ)..R, (x : ℂ) ^ s * Real.cos x) / s)) := by
    have hconst : Tendsto (fun _ : ℝ => (R : ℂ) ^ s * (Real.sin R : ℂ)) (𝓝[>] 0)
        (𝓝 ((R : ℂ) ^ s * (Real.sin R : ℂ))) := tendsto_const_nhds
    have hsub := (hconst.sub hbd).div_const s
    rw [sub_zero] at hsub
    exact hsub.sub (hcosL.div_const s)
  have heq : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      (∫ x in a..R, (x : ℂ) ^ (s - 1) * Real.sin x) =
        (((R : ℂ) ^ s * Real.sin R) - ((a : ℂ) ^ s * Real.sin a)) / s -
          (∫ x in a..R, (x : ℂ) ^ s * Real.cos x) / s := by
    filter_upwards [Ioo_mem_nhdsGT hR] with a ha
    have hparts := integral_cpow_mul_sin_parts ha.1 ha.2.le hs
    have hpull : ∫ x in a..R, (x : ℂ) ^ s / s * Real.cos x =
        (∫ x in a..R, (x : ℂ) ^ s * Real.cos x) / s := by
      rw [← intervalIntegral.integral_div]
      refine integral_congr fun x _ => ?_
      ring
    have hfac : (R : ℂ) ^ s / s * Real.sin R - (a : ℂ) ^ s / s * Real.sin a =
        (((R : ℂ) ^ s * Real.sin R) - ((a : ℂ) ^ s * Real.sin a)) / s := by ring
    rw [hparts, hpull, hfac]
  exact tendsto_nhds_unique (hleft.congr' heq) hright

/-- GAPS entry 6.12. The sine integral for `-1 < Re s < 0`, before reflection. -/
lemma tendsto_integral_cpow_mul_sin_of_re_neg {s : ℂ} (hs₀ : -1 < s.re) (hs₁ : s.re < 0) :
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * Real.sin x) atTop
      (𝓝 (Gamma s * Complex.sin (Real.pi * s / 2))) := by
  have hs : s ≠ 0 := by
    intro h
    rw [h, zero_re] at hs₁
    exact lt_irrefl _ hs₁
  have hre1₀ : 0 < (s + 1).re := by rw [add_re, one_re]; linarith
  have hre1₁ : (s + 1).re < 1 := by rw [add_re, one_re]; linarith
  have hcos := (tendsto_integral_cpow_mul_cos hre1₀ hre1₁).congr fun R =>
    integral_congr fun _ _ => by rw [add_sub_cancel_right]
  have hsub := (tendsto_cpow_mul_sin_atTop hs₁).div_const s |>.sub (hcos.div_const s)
  rw [zero_div] at hsub
  have hval : 0 - Gamma (s + 1) * Complex.cos (Real.pi * (s + 1) / 2) / s =
      Gamma s * Complex.sin (Real.pi * s / 2) := by
    rw [zero_sub]
    have harg : ↑Real.pi * (s + 1) / 2 = ↑Real.pi * s / 2 + ↑Real.pi / 2 := by ring
    have hsign : -(Gamma (s + 1) * -Complex.sin (Real.pi * s / 2) / s) =
        Gamma (s + 1) * Complex.sin (Real.pi * s / 2) / s := by ring
    rw [harg, cos_add_pi_div_two, hsign, Gamma_add_one s hs]
    have hassoc : s * Gamma s * Complex.sin (Real.pi * s / 2) =
        s * (Gamma s * Complex.sin (Real.pi * s / 2)) := by ring
    rw [hassoc, mul_div_cancel_left₀ _ hs]
  rw [hval] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (integral_cpow_mul_sin_eq_parts hs₀ hs₁ hR).symm

/-- GAPS entry 6.12. `x^{s-1} sin x` as a difference of exponentials on `[0, R]`. -/
lemma integral_cpow_mul_sin_eq_cexp {s : ℂ} (hs₀ : 0 < s.re) {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * Real.sin x =
      ((∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp ((-I) * x)) -
        (∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp (I * x))) * (I / 2) := by
  have hint := intervalIntegrable_cpow_mul_cexp_I hs₀ (Or.inl rfl) hR
  have hint' := intervalIntegrable_cpow_mul_cexp_I hs₀ (Or.inr rfl) hR
  rw [← intervalIntegral.integral_sub hint' hint, ← intervalIntegral.integral_mul_const]
  refine integral_congr fun x _ => ?_
  rw [ofReal_sin, Complex.sin]
  have h1 : -(x : ℂ) * I = (-I) * (x : ℂ) := by ring
  have h2 : (x : ℂ) * I = I * (x : ℂ) := by ring
  rw [h1, h2, div_eq_mul_inv,
    mul_assoc (cexp ((-I) * (x : ℂ)) - cexp (I * (x : ℂ))) I,
    ← div_eq_mul_inv, ← mul_assoc, mul_sub]

/-- GAPS entry 6.12. `Γ(s) sin(π s / 2)` as a difference of exponential values. -/
lemma gamma_mul_sin_eq_cexp (s : ℂ) :
    Gamma s * Complex.sin (Real.pi * s / 2) =
      (cexp (-I * Real.pi * s / 2) * Gamma s -
        cexp (I * Real.pi * s / 2) * Gamma s) * (I / 2) := by
  rw [Complex.sin]
  have hφ : -(Real.pi * s / 2) * I = -I * Real.pi * s / 2 := by ring
  have hψ : (Real.pi * s / 2) * I = I * Real.pi * s / 2 := by ring
  rw [hφ, hψ, div_eq_mul_inv,
    mul_assoc (cexp (-I * ↑Real.pi * s / 2) - cexp (I * ↑Real.pi * s / 2)) I,
    ← div_eq_mul_inv, ← mul_assoc, mul_sub, mul_comm (Gamma s), mul_comm (Gamma s)]

/-- GAPS entry 6.12. Distance from the partial sine integral to `Γ(s) sin(π s / 2)`. -/
lemma norm_integral_cpow_mul_sin_sub_le {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1)
    {R : ℝ} (hR : 0 < R) :
    ‖(∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * Real.sin x) -
        Gamma s * Complex.sin (Real.pi * s / 2)‖ ≤
      R ^ (s.re - 1) * (1 + ‖s - 1‖ / (1 - s.re)) := by
  have hI := norm_integral_cpow_mul_cexp_sub_le hs₀ hs₁ (Or.inl rfl) hR
  have hJ := norm_integral_cpow_mul_cexp_sub_le hs₀ hs₁ (Or.inr rfl) hR
  rw [cpow_neg_I_neg] at hI
  rw [neg_neg, cpow_I_neg] at hJ
  set J := ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp ((-I) * x)
  set Iint := ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp (I * x)
  set LJ := cexp (-I * Real.pi * s / 2) * Gamma s
  set LI := cexp (I * Real.pi * s / 2) * Gamma s
  set K := R ^ (s.re - 1) * (1 + ‖s - 1‖ / (1 - s.re))
  rw [integral_cpow_mul_sin_eq_cexp hs₀ hR.le, gamma_mul_sin_eq_cexp]
  have hfac : (J - Iint) * (I / 2) - (LJ - LI) * (I / 2) =
      ((J - LJ) - (Iint - LI)) * (I / 2) := by
    rw [← sub_mul]
    congr 1
    ring
  rw [hfac, norm_mul]
  have hcast : (2 : ℂ) = ↑(2 : ℝ) := by norm_cast
  have hn : ‖I / 2‖ = 1 / 2 := by
    rw [norm_div, norm_I, hcast, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hn]
  refine le_trans (mul_le_mul_of_nonneg_right (norm_sub_le (J - LJ) (Iint - LI))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)) ?_
  have hsum := add_le_add hJ hI
  have hmul := mul_le_mul_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have htwo : (K + K) * (1 / 2) = K := by ring
  rwa [htwo] at hmul

/-- GAPS entry 6.12. The sine integral for `0 < Re s < 1`, before reflection. -/
lemma tendsto_integral_cpow_mul_sin_of_re_pos {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * Real.sin x) atTop
      (𝓝 (Gamma s * Complex.sin (Real.pi * s / 2))) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  rw [← eventually_atTop]
  have hden : 0 < 1 - s.re := by linarith
  have hK : 0 < 1 + ‖s - 1‖ / (1 - s.re) := by
    have : 0 ≤ ‖s - 1‖ / (1 - s.re) := div_nonneg (norm_nonneg _) hden.le
    linarith
  have hsmall : Tendsto (fun R : ℝ => R ^ (s.re - 1) * (1 + ‖s - 1‖ / (1 - s.re))) atTop
      (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop hden).congr fun _ => by rw [neg_sub]).mul_const
      (1 + ‖s - 1‖ / (1 - s.re))
    rw [zero_mul] at h
    exact h
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hsmall.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)] with R hR hball
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hR.le _) hK.le)] at hball
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (norm_integral_cpow_mul_sin_sub_le hs₀ hs₁ hR) hball

/-- GAPS entry 6.12. Partial sine integrals are continuous in the exponent down to `Re s = 0`. -/
lemma tendsto_integral_cpow_mul_sin_param {s : ℂ} (hre : s.re = 0) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun σ : ℝ => ∫ x in (0 : ℝ)..R, (x : ℂ) ^ ((s + ↑σ) - 1) * Real.sin x)
      (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * Real.sin x)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ => max R 1) (l := 𝓝[>] (0 : ℝ)) ?meas ?bound intervalIntegrable_const ?lim
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with σ _
    rw [uIoc_of_le hR.le]
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    intro x hx
    exact ((continuousAt_ofReal_cpow_const x (s + σ - 1) (Or.inr hx.1.ne')).mul
      ((continuous_ofReal.comp Real.continuous_sin).continuousAt)).continuousWithinAt
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with σ hσ
    refine ae_of_all _ fun x hx => ?_
    rw [uIoc_of_le hR.le] at hx
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx.1, norm_real, Real.norm_eq_abs]
    have hreσ : (s + ↑σ - 1).re = σ - 1 := by
      rw [sub_re, add_re, ofReal_re, hre, zero_add, one_re]
    rw [hreσ]
    have hsin : |Real.sin x| ≤ x :=
      le_of_le_of_eq (Real.abs_sin_le_abs (x := x)) (abs_of_nonneg hx.1.le)
    have hmul : x ^ (σ - 1) * |Real.sin x| ≤ x ^ (σ - 1) * x :=
      mul_le_mul_of_nonneg_left hsin (Real.rpow_nonneg hx.1.le (σ - 1))
    rw [← Real.rpow_add_one hx.1.ne' (σ - 1)] at hmul
    have hadd : σ - 1 + 1 = σ := by ring
    rw [hadd] at hmul
    refine le_trans hmul ?_
    by_cases hx1 : x ≤ 1
    · exact (Real.rpow_le_one hx.1.le hx1 hσ.1.le).trans (le_max_right _ _)
    · have hx1' : 1 ≤ x := le_of_not_ge hx1
      have hσ1 : σ ≤ 1 := le_of_lt (hσ.2.trans (by norm_num : (1 / 2 : ℝ) < 1))
      have hle := Real.rpow_le_rpow_of_exponent_le hx1' hσ1
      rw [Real.rpow_one] at hle
      exact hle.trans (hx.2.trans (le_max_left _ _))
  · refine ae_of_all _ fun x hx => ?_
    rw [uIoc_of_le hR.le] at hx
    have harg : Tendsto (fun σ : ℝ => s + ↑σ - 1) (𝓝[>] 0) (𝓝 (s + 0 - 1)) :=
      ((tendsto_nhdsWithin_of_tendsto_nhds (continuous_ofReal.tendsto (0 : ℝ))).const_add
        s).sub_const 1
    rw [add_zero] at harg
    have hpow := (tendsto_const_nhds (x := (x : ℂ))).cpow harg
      (mem_slitPlane_iff.mpr (Or.inl (by rw [ofReal_re]; exact hx.1)))
    exact hpow.mul_const _

/-- GAPS entry 6.12. `Γ(s) sin(π s / 2)` is continuous from the right on the line `Re s = 0`. -/
lemma tendsto_gamma_mul_sin_param {s : ℂ} (hre : s.re = 0) (hs : s ≠ 0) :
    Tendsto (fun σ : ℝ => Gamma (s + ↑σ) * Complex.sin (Real.pi * (s + ↑σ) / 2)) (𝓝[>] 0)
      (𝓝 (Gamma s * Complex.sin (Real.pi * s / 2))) := by
  have hΓ : ContinuousAt Gamma s := (differentiableAt_Gamma s fun m hsm => by
    have hre' : s.re = -(m : ℝ) := by rw [hsm, neg_re, ← ofReal_natCast, ofReal_re]
    rw [hre] at hre'
    have hm : (m : ℝ) = 0 := by linarith
    have hm0 : m = 0 := Nat.cast_eq_zero.mp hm
    rw [hm0, Nat.cast_zero, neg_zero] at hsm
    exact hs hsm).continuousAt
  have hparam : Tendsto (fun σ : ℝ => s + ↑σ) (𝓝[>] 0) (𝓝 (s + 0)) :=
    tendsto_const_nhds.add
      (tendsto_nhdsWithin_of_tendsto_nhds (continuous_ofReal.tendsto (0 : ℝ)))
  rw [add_zero] at hparam
  have harg := (hparam.mul_const (↑Real.pi)).div_const 2
  have hcomm : s * ↑Real.pi / 2 = ↑Real.pi * s / 2 := by ring
  rw [hcomm] at harg
  have hsin := (continuous_sin.continuousAt (x := ↑Real.pi * s / 2)).tendsto.comp harg
  have hswap : ∀ σ : ℝ, Complex.sin (↑Real.pi * (s + ↑σ) / 2) =
      Complex.sin ((s + ↑σ) * ↑Real.pi / 2) := fun σ => by
    congr 1
    ring
  exact ((hΓ.tendsto.comp hparam).mul hsin).congr fun σ => by
    rw [Function.comp_apply, Function.comp_apply, hswap]

/-- GAPS entry 6.12. On `Re s = 0`, `s ≠ 0`, the partial sine integral is within `C R^{-1/2}`. -/
lemma norm_integral_cpow_mul_sin_re_zero_le {s : ℂ} (hre : s.re = 0) (hs : s ≠ 0) {R : ℝ}
    (hR : 1 ≤ R) :
    ‖(∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * Real.sin x) -
        Gamma s * Complex.sin (Real.pi * s / 2)‖ ≤
      (1 + 2 * (‖s - 1‖ + 1 / 2)) * R ^ (-(1 / 2 : ℝ)) := by
  let C : ℝ := 1 + 2 * (‖s - 1‖ + 1 / 2)
  have hR0 : 0 < R := by linarith
  have hI := tendsto_integral_cpow_mul_sin_param hre hR0
  have hV := tendsto_gamma_mul_sin_param hre hs
  have hφ := ((hI.sub hV).norm)
  have hle :
      (fun σ : ℝ => ‖(∫ x in (0 : ℝ)..R, (x : ℂ) ^ ((s + ↑σ) - 1) * Real.sin x) -
          Gamma (s + ↑σ) * Complex.sin (Real.pi * (s + ↑σ) / 2)‖) ≤ᶠ[𝓝[>] (0 : ℝ)]
        fun _ : ℝ => C * R ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with σ hσ
    have hs₀ : 0 < (s + ↑σ).re := by rw [add_re, ofReal_re, hre, zero_add]; exact hσ.1
    have hs₁ : (s + ↑σ).re < 1 := by rw [add_re, ofReal_re, hre, zero_add]; linarith [hσ.2]
    have hbound := norm_integral_cpow_mul_sin_sub_le hs₀ hs₁ hR0
    have hreσ : (s + ↑σ).re = σ := by rw [add_re, ofReal_re, hre, zero_add]
    rw [hreσ] at hbound
    have hsplit : s + ↑σ - 1 = (s - 1) + ↑σ := by ring
    have hσn : ‖(σ : ℂ)‖ ≤ 1 / 2 := by
      rw [norm_real, Real.norm_eq_abs, abs_of_nonneg hσ.1.le]
      linarith [hσ.2]
    have hnum : ‖s + ↑σ - 1‖ ≤ ‖s - 1‖ + 1 / 2 := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add_right hσn _)
    have hhalf : (1 / 2 : ℝ) ≤ 1 - σ := by linarith [hσ.2]
    have hinv : (1 - σ)⁻¹ ≤ 2 := by
      have hpos : (0 : ℝ) < 1 - σ := by linarith
      have hinv' := (inv_le_inv₀ hpos (by norm_num : (0 : ℝ) < 1 / 2)).mpr hhalf
      have h2 : ((1 : ℝ) / 2)⁻¹ = 2 := by norm_num
      rwa [h2] at hinv'
    have hfr : ‖s + ↑σ - 1‖ / (1 - σ) ≤ (‖s - 1‖ + 1 / 2) * 2 := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hnum hinv (inv_nonneg.mpr (by linarith))
        (add_nonneg (norm_nonneg _) (by norm_num))
    have hK : 1 + ‖s + ↑σ - 1‖ / (1 - σ) ≤ C := by
      dsimp [C]
      linarith
    have hpow : R ^ (σ - 1) ≤ R ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hR (by linarith)
    have hC0 : (0 : ℝ) ≤ C := by
      dsimp [C]
      positivity
    refine le_trans hbound ?_
    rw [mul_comm]
    exact mul_le_mul hK hpow (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ R) (σ - 1)) hC0
  have hconst : Tendsto (fun _ : ℝ => C * R ^ (-(1 / 2 : ℝ))) (𝓝[>] 0)
      (𝓝 (C * R ^ (-(1 / 2 : ℝ)))) := tendsto_const_nhds
  simpa [C] using le_of_tendsto_of_tendsto hφ hconst hle

/-- GAPS entry 6.12. The sine integral on the line `Re s = 0`, `s ≠ 0`, before reflection. -/
lemma tendsto_integral_cpow_mul_sin_of_re_zero {s : ℂ} (hre : s.re = 0) (hs : s ≠ 0) :
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * Real.sin x) atTop
      (𝓝 (Gamma s * Complex.sin (Real.pi * s / 2))) := by
  let C : ℝ := 1 + 2 * (‖s - 1‖ + 1 / 2)
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  rw [← eventually_atTop]
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hsmall : Tendsto (fun R : ℝ => C * R ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C
    rwa [mul_zero] at h
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hsmall.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)] with R hR hball
  have hle := norm_integral_cpow_mul_sin_re_zero_le hre hs hR
  have hCeq : 1 + 2 * (‖s - 1‖ + 1 / 2) = C := by
    dsimp [C]
  rw [hCeq] at hle
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg hC (Real.rpow_nonneg (le_trans (by norm_num) hR) (-(1 / 2 : ℝ))))]
    at hball
  rw [dist_eq_norm]
  exact lt_of_le_of_lt hle hball

/-- GAPS entry 6.12. The Dirichlet integral `∫ sin x / x`, as a complex power at `s = 0`. -/
lemma tendsto_integral_cpow_mul_sin_at_zero :
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, (x : ℂ) ^ ((0 : ℂ) - 1) * Real.sin x) atTop
      (𝓝 (Real.pi / (2 * Gamma (1 - 0) * Complex.cos (Real.pi * (0 : ℂ) / 2)))) := by
  have hdir := (continuous_ofReal.tendsto (Real.pi / 2)).comp
    TauCeti.Contour.tendsto_integral_sin_div_atTop
  have hval : (↑(Real.pi / 2) : ℂ) =
      Real.pi / (2 * Gamma (1 - 0) * Complex.cos (Real.pi * (0 : ℂ) / 2)) := by
    rw [sub_zero, Gamma_one, mul_zero, zero_div, Complex.cos_zero, mul_one, mul_one,
      ofReal_div, ofReal_ofNat]
  rw [hval] at hdir
  refine hdir.congr fun R => ?_
  rw [Function.comp_apply, ← intervalIntegral.integral_ofReal]
  refine integral_congr fun x _ => ?_
  rw [zero_sub, cpow_neg_one, ← ofReal_inv, mul_comm, ← ofReal_mul, ← div_eq_mul_inv]

/-- The sine pair (GAPS entry 6.12; synopsis 6.12): for `-1 < Re s < 1`,
`∫₀^R x^{s-1} sin x dx → π / (2 Γ(1-s) cos(πs/2))` as `R → ∞`; this junk-free form takes the
correct value `π/2` at `s = 0`, where `Γ(s) sin(πs/2)` would give `0`. Sneddon, (4-1-13),
p. 264. For real `s` this is lean-DLMF's `DLMF.Gamma.Gamma_sin`. -/
theorem tendsto_integral_cpow_mul_sin {s : ℂ} (hs₀ : -1 < s.re) (hs₁ : s.re < 1) :
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * Real.sin x) atTop
      (𝓝 (Real.pi / (2 * Gamma (1 - s) * Complex.cos (Real.pi * s / 2)))) := by
  by_cases hs0 : s = 0
  · subst hs0
    exact tendsto_integral_cpow_mul_sin_at_zero
  · rw [← gamma_mul_sin_eq_pi_div hs₀ hs₁ hs0]
    by_cases hpos : 0 < s.re
    · exact tendsto_integral_cpow_mul_sin_of_re_pos hpos hs₁
    · by_cases hneg : s.re < 0
      · exact tendsto_integral_cpow_mul_sin_of_re_neg hs₀ hneg
      · exact tendsto_integral_cpow_mul_sin_of_re_zero
          (le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)) hs0

end SFIT.Mellin
