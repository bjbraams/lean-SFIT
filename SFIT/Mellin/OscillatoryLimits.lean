/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.LeftRightNhds
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate

/-!
# Oscillatory exponential and cosine Mellin limits

On the strip `0 < Re s < 1`, `tendsto_integral_cpow_mul_cexp_I` evaluates the exponential
integral by damping and a uniform bound on the tail. Combining opposite signs yields
`tendsto_integral_cpow_mul_cos` with value `Γ(s) cos(π s / 2)`.

GAPS 6.12, Synopsis 6.12.

## Main results

* `SFIT.Mellin.tendsto_integral_cpow_mul_cexp_I`: `∫₀^R x^{s-1} e^{ix} dx → e^{iπs/2} Γ(s)`.
* `SFIT.Mellin.tendsto_integral_cpow_mul_cos`: `∫₀^R x^{s-1} cos x dx → Γ(s) cos(πs/2)`.
-/

public section

open Set MeasureTheory Complex Filter Topology intervalIntegral
open scoped Nat

namespace SFIT.Mellin

/-- The principal value `(-I)^{-s}` is `exp(i π s / 2)`. GAPS 6.12, Synopsis 6.12. -/
private lemma cpow_neg_I_neg (s : ℂ) : (-I) ^ (-s) = cexp (I * Real.pi * s / 2) := by
  rw [cpow_def_of_ne_zero (neg_ne_zero.mpr I_ne_zero), log_neg_I]
  congr 1
  ring

/-- The principal value `I^{-s}` is `exp(-i π s / 2)`. GAPS 6.12, Synopsis 6.12. -/
private lemma cpow_I_neg (s : ℂ) : I ^ (-s) = cexp (-I * Real.pi * s / 2) := by
  rw [cpow_def_of_ne_zero I_ne_zero, log_I]
  congr 1
  ring

/-- `‖e^{-z x}/(-z)‖ ≤ 1` when `Re z ≥ 0` and `‖z‖ ≥ 1`. GAPS 6.12, Synopsis 6.12. -/
private lemma norm_cexp_neg_div_le {z : ℂ} {x : ℝ} (hx : 0 ≤ x) (hre : 0 ≤ z.re) (hn : 1 ≤ ‖z‖) :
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

/-- Derivative of `e^{-z y}/(-z)` is `e^{-z y}`. GAPS 6.12, Synopsis 6.12. -/
private lemma hasDerivAt_cexp_neg_div {z : ℂ} (hz : z ≠ 0) (x : ℝ) :
    HasDerivAt (fun y : ℝ => cexp (-(z * y)) / -z) (cexp (-(z * x))) x := by
  have hdiv :=
    (((hasDerivAt_const_mul (x := (x : ℂ)) z).neg.cexp).comp_ofReal).div_const (-z)
  simp only [Pi.neg_apply, mul_div_cancel_right₀ _ (neg_ne_zero.mpr hz)] at hdiv
  exact hdiv

/-- Integration by parts for `x^{s-1} e^{-z x}` on an interval in `(0, ∞)`. GAPS 6.12,
Synopsis 6.12. -/
private lemma integral_cpow_mul_cexp_neg_parts {s z : ℂ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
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

/-- `∫_a^b x^{p} dx ≤ a^{p+1}/(-(p+1))` for `p < -1` and `0 < a ≤ b`. GAPS 6.12, Synopsis 6.12. -/
private lemma integral_rpow_le_of_antitone {p a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : p < -1) :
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

/-- The remainder after one integration by parts is `O(a^{Re s - 1})`. GAPS 6.12, Synopsis 6.12. -/
private lemma norm_integral_cpow_deriv_cexp_neg_le {s z : ℂ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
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

/-- Norm bound for `∫_a^b x^{s-1} e^{-z x} dx` when `‖z‖ ≥ 1` and `Re z ≥ 0`. GAPS 6.12,
Synopsis 6.12. -/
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

/-- `x^p e^{-c x}` is integrable on `(a, ∞)` for `a > 0` and `c > 0`. GAPS 6.12, Synopsis 6.12. -/
private lemma integrableOn_rpow_mul_exp_neg_Ioi {p c a : ℝ} (ha : 0 < a) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => x ^ p * Real.exp (-c * x)) (Ioi a) := by
  have ho : (fun x => x ^ p * Real.exp (-c * x)) =o[atTop]
      (fun x => Real.exp (-(c / 2) * x)) := by
    refine ((isLittleO_rpow_exp_pos_mul_atTop p (half_pos hc)).mul_isBigO
      (Asymptotics.isBigO_refl (fun x : ℝ => Real.exp (-c * x)) atTop)).congr_right fun x => ?_
    rw [← Real.exp_add]
    ring_nf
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

/-- `x^{s-1} e^{-z x}` is integrable on `(a, ∞)` for `a > 0` and `Re z > 0`. GAPS 6.12,
Synopsis 6.12. -/
private lemma integrableOn_cpow_mul_cexp_neg_Ioi {s z : ℂ} {a : ℝ} (ha : 0 < a) (hz : 0 < z.re) :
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

/-- The tail `∫_a^∞ x^{s-1} e^{-z x} dx` is `O(a^{Re s - 1})`. GAPS 6.12, Synopsis 6.12. -/
private lemma norm_integral_Ioi_cpow_mul_cexp_neg_le {s z : ℂ} {a : ℝ} (ha : 0 < a) (hs₁ : s.re < 1)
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

/-- `(ε - θ)^{-s} → (-θ)^{-s}` as `ε → 0⁺`, for `θ = ±I`. GAPS 6.12, Synopsis 6.12. -/
private lemma tendsto_sub_I_cpow {θ s : ℂ} (hθ : θ = I ∨ θ = -I) :
    Tendsto (fun ε : ℝ => ((ε : ℂ) - θ) ^ (-s)) (𝓝[>] 0) (𝓝 ((-θ) ^ (-s))) := by
  have hbase : Tendsto (fun ε : ℝ => (ε : ℂ) - θ) (𝓝[>] 0) (𝓝 ((0 : ℂ) - θ)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds (continuous_ofReal.tendsto (0 : ℝ))).sub
      (tendsto_const_nhds (x := θ))
  rw [show (0 : ℂ) - θ = -θ by rw [zero_sub]] at hbase
  refine hbase.cpow (tendsto_const_nhds (x := -s)) ?_
  rcases hθ with rfl | rfl <;>
    simp [mem_slitPlane_iff, neg_neg, neg_re, neg_im, I_re, I_im]

/-- The damped Gamma integral tends to `(-θ)^{-s} Γ(s)`. GAPS 6.12, Synopsis 6.12. -/
private lemma tendsto_integral_cpow_mul_cexp_damped {s θ : ℂ} (hs₀ : 0 < s.re)
    (hθ : θ = I ∨ θ = -I) :
    Tendsto (fun ε : ℝ => ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * cexp (-(((ε : ℂ) - θ) * t)))
      (𝓝[>] 0) (𝓝 ((-θ) ^ (-s) * Gamma s)) := by
  have hre : ∀ ε : ℝ, 0 < ε → 0 < ((ε : ℂ) - θ).re := by
    intro ε hε
    rcases hθ with rfl | rfl <;> simp [sub_re, ofReal_re, hε]
  refine ((tendsto_sub_I_cpow hθ).mul_const (Gamma s)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hs₀ (hre ε hε), mul_comm]

/-- On a finite interval, the damping `e^{-ε x}` may be removed. GAPS 6.12, Synopsis 6.12. -/
private lemma tendsto_integral_cpow_mul_cexp_nhdsGT {s θ : ℂ} (hs₀ : 0 < s.re) (hθ : θ = I ∨ θ = -I)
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

/-- `‖θ‖ = 1` and `θ` is pure imaginary, for `θ = ±I`. GAPS 6.12, Synopsis 6.12. -/
private lemma one_le_norm_sub_I {ε : ℝ} {θ : ℂ} (hθ : θ = I ∨ θ = -I) : 1 ≤ ‖(ε : ℂ) - θ‖ := by
  have hsq : ‖(ε : ℂ) - θ‖ ^ 2 = ε ^ 2 + 1 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    rcases hθ with rfl | rfl
    · rw [sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im]
      ring
    · rw [sub_re, sub_im, ofReal_re, ofReal_im, neg_re, neg_im, I_re, I_im]
      ring
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ε, hsq]) (norm_nonneg _)

/-- Distance from the partial integral of `x^{s-1} e^{θ x}` to its Gamma limit. GAPS 6.12,
Synopsis 6.12. -/
private lemma norm_integral_cpow_mul_cexp_sub_le {s θ : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1)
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

/-- A power bound on the error implies convergence at infinity for every negative exponent.
This controls the oscillatory Mellin tails in GAPS 6.12, Synopsis 6.12. -/
private lemma tendsto_of_norm_sub_le_rpow_mul {f : ℝ → ℂ} {L : ℂ} {p C : ℝ} (hp : p < 0)
    (h : ∀ᶠ R in atTop, ‖f R - L‖ ≤ R ^ p * C) :
    Tendsto f atTop (𝓝 L) := by
  have hsmall := (tendsto_rpow_neg_atTop (neg_pos.mpr hp)).mul_const C
  rw [neg_neg, zero_mul] at hsmall
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h, hsmall.eventually (gt_mem_nhds hε)] with R hR hεR
  rw [dist_eq_norm]
  exact hR.trans_lt hεR

/-- Improper integral of `x^{s-1} e^{θ x}` for `θ = ±I`. GAPS 6.12, Synopsis 6.12. -/
private lemma tendsto_integral_cpow_mul_cexp_mul {s θ : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1)
    (hθ : θ = I ∨ θ = -I) :
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp (θ * x)) atTop
      (𝓝 ((-θ) ^ (-s) * Gamma s)) := by
  refine tendsto_of_norm_sub_le_rpow_mul (sub_neg.mpr hs₁)
    (C := 1 + ‖s - 1‖ / (1 - s.re)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact norm_integral_cpow_mul_cexp_sub_le hs₀ hs₁ hθ hR

/-- The oscillatory exponential pair: for `0 < Re s < 1`, `∫₀^R x^{s-1} e^{ix} dx → e^{iπs/2} Γ(s)`
as `R → ∞`. GAPS 6.12, Synopsis 6.12; PK, (3.3.9), p. 91. -/
theorem tendsto_integral_cpow_mul_cexp_I {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp (x * I)) atTop
      (𝓝 (cexp (I * Real.pi * s / 2) * Gamma s)) := by
  have h := tendsto_integral_cpow_mul_cexp_mul hs₀ hs₁ (Or.inl rfl)
  rw [cpow_neg_I_neg] at h
  refine h.congr fun R => ?_
  refine integral_congr fun x _ => ?_
  rw [mul_comm I (x : ℂ)]

/-- `x^{s-1} e^{θ x}` is interval integrable on `[0, R]` for `θ = ±I`. GAPS 6.12, Synopsis 6.12. -/
private lemma intervalIntegrable_cpow_mul_cexp_I {s θ : ℂ} (hs₀ : 0 < s.re) (hθ : θ = I ∨ θ = -I)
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

/-- The cosine pair: for `0 < Re s < 1`, `∫₀^R x^{s-1} cos x dx → Γ(s) cos(πs/2)` as `R → ∞`.
Sneddon, (4-1-12), p. 264. For real `s` this is lean-DLMF's `DLMF.Gamma.Gamma_cos`. GAPS 6.12,
Synopsis 6.12. -/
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
    ring_nf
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
  ring_nf

end SFIT.Mellin
