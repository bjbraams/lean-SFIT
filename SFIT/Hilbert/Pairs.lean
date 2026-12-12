/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Hilbert.Poles
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import TauCeti.Analysis.SpecialFunctions.Dawson
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Upper
public import DLMF.Struve.Basic.Functions
public import DLMF.Bessel.Basic.Definitions
public import DLMF.ExpIntegrals.Basic.Functions
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Hilbert transform pairs

Elementary and special-function pairs (GAPS and Synopsis 8.15–8.16) are principal
values at the stated points, except the bounded oscillatory pairs, which hold as double limits
of the doubly truncated integrals (`HasHilbertTransformAtSymm`).

The special functions are Mathlib's `Complex.besselJ`, TauCeti's `TauCeti.dawson` and
`Complex.upperIncompleteGamma` (so `E₁(z) = Γ(0, z)`), and lean-DLMF's `DLMF.Struve.struveH`,
`DLMF.Bessel.besselY` and `DLMF.Confluent.Real.expIntegralEi`, used with their DLMF
normalizations.

## Main results

* `hasHilbertTransformAt_indicator_Icc` (proved): `H 𝟙_{[a, b]} (x) = π⁻¹ log(|x - a|/|x - b|)`
  for `x ≠ a, b`, inside and outside the interval.
* `hasHilbertTransformAtSymm_one` (proved): the constant `1` has symmetric Hilbert transform `0`.
* `hasHilbertTransformAt_inv_add_mul_I` (proved): `H((t + iα)⁻¹) = -i sgn(α) (x + iα)⁻¹`.
* `hasHilbertTransformAt_div_sq_add_sq` and `hasHilbertTransformAt_id_div_sq_add_sq` (proved).
* `hasHilbertTransformAtSymm_cos`, `hasHilbertTransformAtSymm_sin` and
  `hasHilbertTransformAtSymm_exp_mul_I` (proved). The passage `R → ∞` uses TauCeti's Dirichlet
  integral `TauCeti.Contour.tendsto_integral_sin_mul_div_atTop`.
* The remaining pairs are admitted.

Sources: King, *Hilbert Transforms*, Vol. 1, (1.6)–(1.7), p. 4, (3.105)–(3.115), pp. 102–103,
(4.148), p. 166, (5.29), p. 256, (5.33), p. 257, (5.88)–(5.90), p. 267, (5.99)–(5.100), p. 269,
(5.111), p. 271, (9.78), p. 454, (9.106)–(9.108), pp. 460–461, (9.112), p. 461; Grafakos,
*Classical Fourier Analysis*, Example 5.1.3, p. 315, and Exercise 5.1.3, p. 330.
-/

public section

open MeasureTheory Filter Set Complex
open scoped Real Topology ENNReal NNReal Interval

namespace SFIT.Hilbert

/-- GAPS and Synopsis 8.15: `t + iβ` stays off zero for real `t` when `β ≠ 0`. -/
theorem coe_add_mul_I_ne_zero {β t : ℝ} (hβ : β ≠ 0) : (t : ℂ) + β * I ≠ 0 := by
  intro h
  have him : ((t : ℂ) + β * I).im = 0 := by rw [h, zero_im]
  simp only [add_im, ofReal_im, mul_I_im, ofReal_re, zero_add] at him
  exact hβ him

/-- GAPS and Synopsis 8.15: `(2 i)⁻¹ (2 b i) = b`. -/
theorem inv_two_I_mul_two_mul_I {b : ℝ} :
    (2 * I)⁻¹ * (2 * (b : ℂ) * I) = (b : ℂ) := by
  have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
  have hr : 2 * (b : ℂ) * I = (b : ℂ) * (2 * I) := by
    rw [mul_left_comm, mul_assoc]
  rw [hr, ← mul_assoc, mul_comm ((2 * I)⁻¹), mul_assoc, inv_mul_cancel₀ h2I, mul_one]

/-- GAPS and Synopsis 8.15: `(t - i b)(t + i b) = t² + b²`. -/
theorem mul_add_neg_I_add_I {b t : ℝ} :
    ((t : ℂ) + ((-b : ℝ) : ℂ) * I) * ((t : ℂ) + (b : ℂ) * I) =
      (t : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
  ring_nf
  rw [ofReal_neg, I_sq]
  have htail : -(b : ℂ) * (-1) * (b : ℂ) = (b : ℂ) ^ 2 := by
    rw [neg_mul_neg, mul_one, pow_two]
  have hI : (t : ℂ) * -(b : ℂ) * I + (t : ℂ) * I * (b : ℂ) = 0 := by
    calc
      (t : ℂ) * -(b : ℂ) * I + (t : ℂ) * I * (b : ℂ)
          = -((t : ℂ) * (b : ℂ)) * I + (t : ℂ) * I * (b : ℂ) := by rw [mul_neg]
      _ = -((t : ℂ) * (b : ℂ) * I) + (t : ℂ) * I * (b : ℂ) := by rw [neg_mul]
      _ = -((t : ℂ) * (b : ℂ) * I) + (t : ℂ) * (b : ℂ) * I := by
        rw [mul_right_comm (t : ℂ) I (b : ℂ)]
      _ = 0 := by rw [neg_add_cancel]
  rw [htail, hI, zero_add]

/-- GAPS and Synopsis 8.15: difference of the two poles at `± i b`. -/
theorem sub_add_I_add_neg_I {b t : ℝ} :
    ((t : ℂ) + (b : ℂ) * I) - ((t : ℂ) + ((-b : ℝ) : ℂ) * I) = 2 * (b : ℂ) * I := by
  rw [ofReal_neg]
  ring

/-- GAPS and Synopsis 8.15: sum of the two poles at `± i b`. -/
theorem add_add_neg_I_add_I {b t : ℝ} :
    ((t : ℂ) + ((-b : ℝ) : ℂ) * I) + ((t : ℂ) + (b : ℂ) * I) = 2 * (t : ℂ) := by
  rw [ofReal_neg]
  ring

/-- GAPS and Synopsis 8.15: `b / (b² + t²)` as a difference of complex reciprocals. -/
theorem ofReal_div_sq_add_sq_eq (b t : ℝ) (hb : 0 < b) :
    ((b / (b ^ 2 + t ^ 2) : ℝ) : ℂ) =
      (2 * I)⁻¹ *
        (((t : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹ - ((t : ℂ) + (b : ℂ) * I)⁻¹) := by
  have h1 := coe_add_mul_I_ne_zero (neg_ne_zero.mpr hb.ne') (t := t)
  have h2 := coe_add_mul_I_ne_zero hb.ne' (t := t)
  rw [inv_sub_inv h1 h2, sub_add_I_add_neg_I, mul_add_neg_I_add_I, mul_div,
    inv_two_I_mul_two_mul_I]
  have hden : (t : ℂ) ^ 2 + (b : ℂ) ^ 2 = (b : ℂ) ^ 2 + (t : ℂ) ^ 2 := by rw [add_comm]
  rw [hden, ofReal_div, ofReal_add, ofReal_pow, ofReal_pow]

/-- GAPS and Synopsis 8.15: `t / (b² + t²)` as a sum of complex reciprocals. -/
theorem ofReal_id_div_sq_add_sq_eq (b t : ℝ) (hb : 0 < b) :
    ((t / (b ^ 2 + t ^ 2) : ℝ) : ℂ) =
      (2 : ℂ)⁻¹ *
        (((t : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹ + ((t : ℂ) + (b : ℂ) * I)⁻¹) := by
  have h1 := coe_add_mul_I_ne_zero (neg_ne_zero.mpr hb.ne') (t := t)
  have h2 := coe_add_mul_I_ne_zero hb.ne' (t := t)
  have htwo : (2 : ℂ) ≠ 0 := by norm_num
  rw [inv_add_inv h1 h2, add_add_neg_I_add_I, mul_add_neg_I_add_I, mul_div]
  have hc : (2 : ℂ)⁻¹ * (2 * (t : ℂ)) = (t : ℂ) := by
    rw [← mul_assoc, inv_mul_cancel₀ htwo, one_mul]
  rw [hc]
  have hden : (t : ℂ) ^ 2 + (b : ℂ) ^ 2 = (b : ℂ) ^ 2 + (t : ℂ) ^ 2 := by rw [add_comm]
  rw [hden, ofReal_div, ofReal_add, ofReal_pow, ofReal_pow]

/-- GAPS and Synopsis 8.15: scalar arithmetic for `H(b / (b² + ·²))`. -/
theorem smul_lorentz_sub {b x : ℝ} (hb : 0 < b) :
    (2 * I)⁻¹ • (I * ((x : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹ +
        -(-I * ((x : ℂ) + (b : ℂ) * I)⁻¹)) =
      ((x / (b ^ 2 + x ^ 2) : ℝ) : ℂ) := by
  rw [smul_eq_mul]
  have hI : -(-I * ((x : ℂ) + (b : ℂ) * I)⁻¹) =
      I * ((x : ℂ) + (b : ℂ) * I)⁻¹ := by
    rw [neg_mul, neg_neg]
  rw [hI, ← mul_add]
  have h1 := coe_add_mul_I_ne_zero (neg_ne_zero.mpr hb.ne') (t := x)
  have h2 := coe_add_mul_I_ne_zero hb.ne' (t := x)
  rw [inv_add_inv h1 h2, add_add_neg_I_add_I (b := b) (t := x),
    mul_add_neg_I_add_I (b := b) (t := x), ← mul_assoc, mul_div]
  have hc : (2 * I)⁻¹ * I * (2 * (x : ℂ)) = (x : ℂ) := by
    have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
    have hcomm : I * (2 * (x : ℂ)) = (2 * I) * (x : ℂ) := by
      calc
        I * (2 * (x : ℂ)) = (2 * (x : ℂ)) * I := by rw [mul_comm]
        _ = 2 * ((x : ℂ) * I) := by rw [mul_assoc]
        _ = 2 * (I * (x : ℂ)) := by rw [mul_comm (x : ℂ) I]
        _ = (2 * I) * (x : ℂ) := by rw [← mul_assoc]
    calc
      (2 * I)⁻¹ * I * (2 * (x : ℂ)) = (2 * I)⁻¹ * (I * (2 * (x : ℂ))) := by
        rw [mul_assoc]
      _ = (2 * I)⁻¹ * ((2 * I) * (x : ℂ)) := by rw [hcomm]
      _ = ((2 * I)⁻¹ * (2 * I)) * (x : ℂ) := by rw [← mul_assoc]
      _ = (x : ℂ) := by rw [inv_mul_cancel₀ h2I, one_mul]
  rw [hc]
  have hden : (x : ℂ) ^ 2 + (b : ℂ) ^ 2 = (b : ℂ) ^ 2 + (x : ℂ) ^ 2 := by rw [add_comm]
  rw [hden, ofReal_div, ofReal_add, ofReal_pow, ofReal_pow]

/-- GAPS and Synopsis 8.15: scalar arithmetic for `H(· / (b² + ·²))`. -/
theorem smul_lorentz_add {b x : ℝ} (hb : 0 < b) :
    (2 : ℂ)⁻¹ • (I * ((x : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹ +
        -I * ((x : ℂ) + (b : ℂ) * I)⁻¹) =
      ((-(b / (b ^ 2 + x ^ 2)) : ℝ) : ℂ) := by
  rw [smul_eq_mul]
  have hI : -I * ((x : ℂ) + (b : ℂ) * I)⁻¹ =
      -(I * ((x : ℂ) + (b : ℂ) * I)⁻¹) := by
    rw [neg_mul]
  rw [hI, ← sub_eq_add_neg, ← mul_sub]
  have h1 := coe_add_mul_I_ne_zero (neg_ne_zero.mpr hb.ne') (t := x)
  have h2 := coe_add_mul_I_ne_zero hb.ne' (t := x)
  rw [inv_sub_inv h1 h2, sub_add_I_add_neg_I (b := b) (t := x),
    mul_add_neg_I_add_I (b := b) (t := x), ← mul_assoc, mul_div]
  have htwo : (2 : ℂ) ≠ 0 := by norm_num
  have hc : (2 : ℂ)⁻¹ * I * (2 * (b : ℂ) * I) = -(b : ℂ) := by
    calc
      (2 : ℂ)⁻¹ * I * (2 * (b : ℂ) * I) = (2 : ℂ)⁻¹ * (I * (2 * (b : ℂ) * I)) := by
        rw [mul_assoc]
      _ = (2 : ℂ)⁻¹ * ((2 * (b : ℂ) * I) * I) := by rw [mul_comm I (2 * (b : ℂ) * I)]
      _ = (2 : ℂ)⁻¹ * (2 * (b : ℂ) * (I * I)) := by rw [mul_assoc]
      _ = (2 : ℂ)⁻¹ * (2 * (b : ℂ) * (-1)) := by rw [I_mul_I]
      _ = (2 : ℂ)⁻¹ * -(2 * (b : ℂ)) := by rw [mul_neg_one]
      _ = -((2 : ℂ)⁻¹ * (2 * (b : ℂ))) := by rw [mul_neg]
      _ = -(b : ℂ) := by rw [← mul_assoc, inv_mul_cancel₀ htwo, one_mul]
  rw [hc]
  have hden : (x : ℂ) ^ 2 + (b : ℂ) ^ 2 = (b : ℂ) ^ 2 + (x : ℂ) ^ 2 := by rw [add_comm]
  rw [hden]
  conv_rhs => rw [← neg_div, ofReal_div, ofReal_neg, ofReal_add, ofReal_pow, ofReal_pow]

/-- GAPS entry 8.15: a real Hilbert transform follows from the complex one of its coercion.
Synopsis 8.15. -/
theorem hilbertTruncated_ofReal (f : ℝ → ℝ) (ε x : ℝ) :
    hilbertTruncated (fun t : ℝ => (f t : ℂ)) ε x =
      (hilbertTruncated (E := ℝ) f ε x : ℂ) := by
  have hC : hilbertTruncated (fun t : ℝ => (f t : ℂ)) ε x =
      π⁻¹ • ∫ y in {y : ℝ | ε < |x - y|}, (x - y)⁻¹ • (f y : ℂ) :=
    hilbertTruncated_def (fun t : ℝ => (f t : ℂ)) ε x
  have hR : hilbertTruncated (E := ℝ) f ε x =
      π⁻¹ • ∫ y in {y : ℝ | ε < |x - y|}, (x - y)⁻¹ • f y :=
    hilbertTruncated_def f ε x
  have hS : MeasurableSet {y : ℝ | ε < |x - y|} := measurableSet_lt_abs_sub ε x
  rw [hC, hR, ← integral_indicator hS, ← integral_indicator hS]
  have hL : ∀ y, {y | ε < |x - y|}.indicator (fun y => (x - y)⁻¹ • (f y : ℂ)) y =
      ((({y | ε < |x - y|}.indicator (fun y => (x - y)⁻¹ • f y) y : ℝ) : ℂ)) := by
    intro y
    by_cases hy : y ∈ {y : ℝ | ε < |x - y|}
    · rw [indicator_of_mem hy, indicator_of_mem hy, RCLike.real_smul_eq_coe_mul, smul_eq_mul]
      exact (RCLike.ofReal_mul ((x - y)⁻¹) (f y)).symm
    · rw [indicator_of_notMem hy, indicator_of_notMem hy]
      exact ofReal_zero.symm
  simp_rw [hL]
  rw [integral_complex_ofReal, RCLike.real_smul_eq_coe_mul, smul_eq_mul]
  exact (RCLike.ofReal_mul (π⁻¹) _).symm

/-- GAPS and Synopsis 8.15: transfer a real Hilbert transform through the coercion `ℝ → ℂ`. -/
theorem hasHilbertTransformAt_ofReal {f : ℝ → ℝ} {L x : ℝ}
    (h : HasHilbertTransformAt (fun t : ℝ => (f t : ℂ)) (L : ℂ) x) :
    HasHilbertTransformAt f L x := by
  rw [HasHilbertTransformAt, ← Filter.tendsto_ofReal_iff]
  exact h.congr fun ε => hilbertTruncated_ofReal f ε x

/-- GAPS entry 8.15: the truncated kernel of `(t + iα)⁻¹` is integrable for every `ε > 0`.
Synopsis 8.15. -/
theorem integrableOn_hilbertKernel_inv_add_mul_I {α x ε : ℝ} (hα : α ≠ 0) (hε : 0 < ε) :
    IntegrableOn (fun y : ℝ => (x - y)⁻¹ • ((y : ℂ) + α * I)⁻¹)
      {y : ℝ | ε < |x - y|} := by
  let z : ℂ := ↑x + α * I
  have hz : z.im ≠ 0 := by simpa [z, add_im, ofReal_im, mul_I_im, ofReal_re] using hα
  let S : Set ℝ := {u | ε < |u|}
  have hS : MeasurableSet S := measurableSet_abs_gt ε
  have hint : Integrable (S.indicator fun u : ℝ => (↑u)⁻¹ * (z - ↑u)⁻¹) :=
    (integrableOn_inv_mul_inv_sub hz hε).integrable_indicator hS
  have hcong : S.indicator (fun u => (↑u)⁻¹ * (z - ↑u)⁻¹) =
      S.indicator (fun u => (↑u)⁻¹ * ((↑(x - u) : ℂ) + α * I)⁻¹) := by
    ext u
    by_cases hu : u ∈ S
    · rw [indicator_of_mem hu, indicator_of_mem hu]
      simp only [z, ofReal_sub]
      ring
    · rw [indicator_of_notMem hu, indicator_of_notMem hu]
  have hsub : Integrable (fun y =>
      S.indicator (fun u => (↑u)⁻¹ * ((↑(x - u) : ℂ) + α * I)⁻¹) (x - y)) :=
    ((hint.congr (EventuallyEq.of_eq hcong)).comp_sub_left x)
  have hfun : (fun y : ℝ =>
      S.indicator (fun u => (↑u)⁻¹ * ((↑(x - u) : ℂ) + α * I)⁻¹) (x - y)) =
      {y | x - y ∈ S}.indicator (fun y => (x - y)⁻¹ • ((y : ℂ) + α * I)⁻¹) := by
    ext y
    by_cases hy : x - y ∈ S
    · have hy' : y ∈ {y : ℝ | x - y ∈ S} := by simpa [mem_ofPred_eq] using hy
      rw [indicator_of_mem hy, indicator_of_mem hy', RCLike.real_smul_eq_coe_mul]
      have hyy : x - (x - y) = y := by ring
      rw [hyy]
      exact congrArg (fun w => w * ((y : ℂ) + α * I)⁻¹)
        (RCLike.ofReal_inv (x - y)).symm
    · have hy' : y ∉ {y : ℝ | x - y ∈ S} := by simpa [mem_ofPred_eq] using hy
      rw [indicator_of_notMem hy, indicator_of_notMem hy']
  rw [hfun] at hsub
  have hdom : {y : ℝ | x - y ∈ S} = {y | ε < |x - y|} := by
    ext y
    simp [S, mem_ofPred_eq]
  have hmeas : MeasurableSet {y : ℝ | x - y ∈ S} :=
    hS.preimage (continuous_const.sub continuous_id).measurable
  rw [hdom] at hsub
  rw [hdom] at hmeas
  exact (integrable_indicator_iff hmeas).1 hsub

/-- GAPS and Synopsis 8.15: the kernel of `(t + iα)⁻¹` is integrable for every small `ε > 0`. -/
theorem eventually_integrableOn_inv_add_mul_I {α x : ℝ} (hα : α ≠ 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, IntegrableOn (fun y => (x - y)⁻¹ • ((y : ℂ) + α * I)⁻¹)
      {y | ε < |x - y|} := by
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact integrableOn_hilbertKernel_inv_add_mul_I hα (by simpa [mem_Ioi] using hε)

/-- The two poles at heights `±b` have opposite Hilbert multipliers for `b > 0`.
GAPS and Synopsis 8.15, King, Vol. 1, (5.88)–(5.90), p. 267. -/
private theorem hasHilbertTransformAt_pole_pair {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasHilbertTransformAt (fun t : ℝ => ((t : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹)
        (I * ((x : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹) x ∧
      HasHilbertTransformAt (fun t : ℝ => ((t : ℂ) + b * I)⁻¹)
        (-I * ((x : ℂ) + b * I)⁻¹) x := by
  have hb0 : b ≠ 0 := hb.ne'
  have hminus := hasHilbertTransformAt_inv_add_mul_I (neg_ne_zero.mpr hb0) x
  have hplus := hasHilbertTransformAt_inv_add_mul_I hb0 x
  have hminusL : -I * Real.sign (-b) * ((x : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹ =
      I * ((x : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹ := by
    have hs : (Real.sign (-b) : ℂ) = -1 := by
      rw [Real.sign_neg, Real.sign_of_pos hb, ofReal_neg, ofReal_one]
    have hI : -I * (-1 : ℂ) = I := by rw [neg_mul_neg, mul_one]
    rw [hs, hI]
  have hplusL : -I * Real.sign b * ((x : ℂ) + b * I)⁻¹ =
      -I * ((x : ℂ) + b * I)⁻¹ := by
    rw [Real.sign_of_pos hb, ofReal_one, mul_one]
  rw [hminusL] at hminus
  rw [hplusL] at hplus
  exact ⟨hminus, hplus⟩

/-- Synopsis 8.15: for `b > 0`, `H(b/(b² + t²))(x) = x/(b² + x²)` at every `x`. GAPS entry 8.15;
King, *Hilbert Transforms*, Vol. 1, (1.6), p. 4. -/
theorem hasHilbertTransformAt_div_sq_add_sq {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasHilbertTransformAt (fun t : ℝ => b / (b ^ 2 + t ^ 2)) (x / (b ^ 2 + x ^ 2)) x := by
  obtain ⟨hminus, hplus⟩ := hasHilbertTransformAt_pole_pair hb x
  have hb0 := hb.ne'
  have hintm := eventually_integrableOn_inv_add_mul_I (neg_ne_zero.mpr hb0) (x := x)
  have hintp := eventually_integrableOn_inv_add_mul_I hb0 (x := x)
  have hintneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn
      (fun y => (x - y)⁻¹ • -((y : ℂ) + b * I)⁻¹) {y | ε < |x - y|} := by
    filter_upwards [hintp] with ε hε
    simpa [smul_neg] using hε.neg
  have hsmul := (hminus.add hplus.neg hintm hintneg).const_smul (2 * I)⁻¹
  have hfun : (fun t : ℝ => ((b / (b ^ 2 + t ^ 2) : ℝ) : ℂ)) =
      (2 * I)⁻¹ • ((fun t : ℝ => ((t : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹) +
        -(fun t : ℝ => ((t : ℂ) + (b : ℂ) * I)⁻¹)) := by
    funext t
    rw [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, ← sub_eq_add_neg]
    exact ofReal_div_sq_add_sq_eq b t hb
  have hH : HasHilbertTransformAt (fun t : ℝ => ((b / (b ^ 2 + t ^ 2) : ℝ) : ℂ))
      ((x / (b ^ 2 + x ^ 2) : ℝ) : ℂ) x := by
    rw [hfun, ← smul_lorentz_sub (x := x) hb]
    exact hsmul
  exact hasHilbertTransformAt_ofReal hH

/-- Synopsis 8.15: for `b > 0`, `H(t/(b² + t²))(x) = -b/(b² + x²)` at every `x`. GAPS entry
8.15; King, *Hilbert Transforms*, Vol. 1, (1.7), p. 4. -/
theorem hasHilbertTransformAt_id_div_sq_add_sq {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasHilbertTransformAt (fun t : ℝ => t / (b ^ 2 + t ^ 2)) (-(b / (b ^ 2 + x ^ 2))) x := by
  obtain ⟨hminus, hplus⟩ := hasHilbertTransformAt_pole_pair hb x
  have hb0 := hb.ne'
  have hintm := eventually_integrableOn_inv_add_mul_I (neg_ne_zero.mpr hb0) (x := x)
  have hintp := eventually_integrableOn_inv_add_mul_I hb0 (x := x)
  have hsmul := (hminus.add hplus hintm hintp).const_smul (2 : ℂ)⁻¹
  have hfun : (fun t : ℝ => ((t / (b ^ 2 + t ^ 2) : ℝ) : ℂ)) =
      (2 : ℂ)⁻¹ • ((fun t : ℝ => ((t : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹) +
        (fun t : ℝ => ((t : ℂ) + (b : ℂ) * I)⁻¹)) := by
    funext t
    rw [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact ofReal_id_div_sq_add_sq_eq b t hb
  have hH : HasHilbertTransformAt (fun t : ℝ => ((t / (b ^ 2 + t ^ 2) : ℝ) : ℂ))
      ((-(b / (b ^ 2 + x ^ 2)) : ℝ) : ℂ) x := by
    rw [hfun, ← smul_lorentz_add (x := x) hb]
    exact hsmul
  exact hasHilbertTransformAt_ofReal hH

/-- GAPS and Synopsis 8.15: an odd integrand integrates to `0` on `{ε < |u| ≤ R}`. -/
theorem integral_abs_trunc_eq_zero_of_odd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hodd : Function.Odd g) (ε R : ℝ) :
    ∫ u in {u : ℝ | ε < |u| ∧ |u| ≤ R}, g u = 0 := by
  let S : Set ℝ := {u | ε < |u| ∧ |u| ≤ R}
  rw [← integral_indicator (measurableSet_abs_trunc ε R)]
  refine MeasureTheory.integral_eq_zero_of_odd ?_
  intro u
  by_cases hu : u ∈ S
  · have hnu : -u ∈ S := by simpa [S, mem_ofPred_eq, abs_neg] using hu
    rw [indicator_of_mem hnu, indicator_of_mem hu]; exact hodd u
  · have hnu : -u ∉ S := by simpa [S, mem_ofPred_eq, abs_neg] using hu
    rw [indicator_of_notMem hnu, indicator_of_notMem hu, neg_zero]
/-- GAPS and Synopsis 8.15: `f(u) / u` is integrable on `{ε < |u| ≤ R}` for `ε > 0`. -/
theorem integrableOn_div_abs_trunc {f : ℝ → ℝ} {ε R : ℝ} (hε : 0 < ε) (hf : Continuous f) :
    IntegrableOn (fun u => f u / u) {u | ε < |u| ∧ |u| ≤ R} := by
  have hK : IsCompact (Icc (-|R|) |R| ∩ {u : ℝ | ε ≤ |u|}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have hcont : ContinuousOn (fun u => f u / u)
      (Icc (-|R|) |R| ∩ {u | ε ≤ |u|}) := by
    refine ContinuousOn.div (hf.continuousOn.mono inter_subset_left)
      (continuous_id.continuousOn.mono inter_subset_left) ?_
    intro u hu h0
    have hεu : ε ≤ |u| := by simpa [mem_ofPred_eq] using hu.2
    rw [h0, abs_zero] at hεu
    exact not_le_of_gt hε hεu
  refine (hcont.integrableOn_compact hK).mono_set ?_
  intro u hu
  have h : ε < |u| ∧ |u| ≤ R := by simpa [mem_ofPred_eq] using hu
  have hR0 : 0 ≤ R := (abs_nonneg u).trans h.2
  refine ⟨?_, by simpa [mem_ofPred_eq] using h.1.le⟩
  rw [mem_Icc, abs_of_nonneg hR0]
  exact abs_le.mp h.2
/-- GAPS and Synopsis 8.15: the substitution `u = x - y` in a truncated Hilbert kernel. -/
theorem integral_hilbertKernel_sub (f : ℝ → ℝ) (ε R x : ℝ) :
    ∫ y in {y | ε < |x - y| ∧ |x - y| ≤ R}, (x - y)⁻¹ • f y =
      ∫ u in {u | ε < |u| ∧ |u| ≤ R}, u⁻¹ • f (x - u) := by
  let S : Set ℝ := {u | ε < |u| ∧ |u| ≤ R}
  have hS : MeasurableSet S := measurableSet_abs_trunc ε R
  have hs : MeasurableSet {y : ℝ | x - y ∈ S} :=
    hS.preimage (continuous_const.sub continuous_id).measurable
  have hpt : ∀ y, {y | x - y ∈ S}.indicator (fun y => (x - y)⁻¹ • f y) y =
      S.indicator (fun u => u⁻¹ • f (x - u)) (x - y) := by
    intro y
    by_cases hy : x - y ∈ S
    · rw [indicator_of_mem (by simpa [mem_ofPred_eq] using hy), indicator_of_mem hy,
        sub_sub_cancel]
    · rw [indicator_of_notMem (by simpa [mem_ofPred_eq] using hy), indicator_of_notMem hy]
  rw [show {y : ℝ | ε < |x - y| ∧ |x - y| ≤ R} = {y | x - y ∈ S} by
      ext y; simp only [S, mem_ofPred_eq], ← integral_indicator hs, funext hpt,
    integral_sub_left_eq_self _ volume x, integral_indicator hS]
/-- GAPS and Synopsis 8.15: `sin (a u) / u` is even, so the truncation integral doubles. -/
theorem integral_abs_trunc_sin_div (a : ℝ) {ε R : ℝ} (hε : 0 < ε) (hR : ε ≤ R) :
    ∫ u in {u | ε < |u| ∧ |u| ≤ R}, Real.sin (a * u) / u =
      2 * ∫ u in ε..R, Real.sin (a * u) / u := by
  set φ : ℝ → ℝ := fun u => Real.sin (a * u) / u
  have hint : IntegrableOn φ {u | ε < |u| ∧ |u| ≤ R} :=
    integrableOn_div_abs_trunc hε (Real.continuous_sin.comp (continuous_id.const_mul a))
  have hsubL : Ico (-R) (-ε) ⊆ {u | ε < |u| ∧ |u| ≤ R} := by
    intro u hu
    rcases hu with ⟨hlo, hhi⟩
    have hu0 : u < 0 := hhi.trans (neg_lt_zero.2 hε)
    rw [mem_ofPred_eq, abs_of_neg hu0]
    exact ⟨by linarith, by linarith⟩
  have hsubR : Ioc ε R ⊆ {u | ε < |u| ∧ |u| ≤ R} := by
    intro u hu
    rcases hu with ⟨hgt, hle⟩
    rw [mem_ofPred_eq, abs_of_pos (hε.trans hgt)]
    exact ⟨hgt, hle⟩
  have hdisj : Disjoint (Ioc ε R) (Ico (-R) (-ε)) := by
    rw [disjoint_left]; intro u hu hv; linarith [hε, hu.1, hv.2]
  rw [abs_trunc_eq_union hε, setIntegral_union hdisj measurableSet_Ico
    (hint.mono_set hsubR) (hint.mono_set hsubL)]
  have hev : ∀ u, φ (-u) = φ u := fun u => by
    unfold φ; rw [mul_neg, Real.sin_neg, neg_div_neg_eq]
  have hcomp := intervalIntegral.integral_comp_neg (a := ε) (b := R) φ
  rw [intervalIntegral.integral_congr fun u _ => hev u] at hcomp
  rw [← intervalIntegral.integral_of_le hR, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_neg hR), ← hcomp]
  ring
/-- GAPS and Synopsis 8.15: translated truncated kernels of `cos (a ·)` and `sin (a ·)`. -/
theorem integral_abs_trunc_cos_sin (a x : ℝ) {ε R : ℝ} (hε : 0 < ε) (hR : ε ≤ R) :
    (∫ u in {u | ε < |u| ∧ |u| ≤ R}, u⁻¹ • Real.cos (a * (x - u)) =
      Real.sin (a * x) * (2 * ∫ u in ε..R, Real.sin (a * u) / u)) ∧
    (∫ u in {u | ε < |u| ∧ |u| ≤ R}, u⁻¹ • Real.sin (a * (x - u)) =
      -Real.cos (a * x) * (2 * ∫ u in ε..R, Real.sin (a * u) / u)) := by
  let S : Set ℝ := {u | ε < |u| ∧ |u| ≤ R}
  have hS : MeasurableSet S := measurableSet_abs_trunc ε R
  have hcos : IntegrableOn (fun u => Real.cos (a * u) / u) S :=
    integrableOn_div_abs_trunc (R := R) hε (Real.continuous_cos.comp (continuous_id.const_mul a))
  have hsin : IntegrableOn (fun u => Real.sin (a * u) / u) S :=
    integrableOn_div_abs_trunc (R := R) hε (Real.continuous_sin.comp (continuous_id.const_mul a))
  have hodd : ∀ c : ℝ, Function.Odd fun u => c * (Real.cos (a * u) / u) := fun c u => by
    dsimp; rw [mul_neg, Real.cos_neg, div_neg, mul_neg]
  have hptC : ∀ u, u⁻¹ • Real.cos (a * (x - u)) =
      Real.cos (a * x) * (Real.cos (a * u) / u) +
        Real.sin (a * x) * (Real.sin (a * u) / u) := fun u => by
    rw [smul_eq_mul, mul_sub, Real.cos_sub, div_eq_mul_inv, div_eq_mul_inv]; ring
  have hptS : ∀ u, u⁻¹ • Real.sin (a * (x - u)) =
      Real.sin (a * x) * (Real.cos (a * u) / u) -
        Real.cos (a * x) * (Real.sin (a * u) / u) := fun u => by
    rw [smul_eq_mul, mul_sub, Real.sin_sub, div_eq_mul_inv, div_eq_mul_inv]; ring
  have htwice := integral_abs_trunc_sin_div a hε hR
  refine ⟨?_, ?_⟩
  · rw [setIntegral_congr_fun hS fun u _ => hptC u,
      integral_add (hcos.const_mul (Real.cos (a * x))) (hsin.const_mul (Real.sin (a * x))),
      integral_abs_trunc_eq_zero_of_odd (hodd (Real.cos (a * x))) ε R, zero_add,
      integral_const_mul, htwice]
  · rw [setIntegral_congr_fun hS fun u _ => hptS u,
      integral_sub (hcos.const_mul (Real.sin (a * x))) (hsin.const_mul (Real.cos (a * x))),
      integral_abs_trunc_eq_zero_of_odd (hodd (Real.sin (a * x))) ε R, zero_sub,
      integral_const_mul, htwice, neg_mul]
/-- GAPS and Synopsis 8.15: `|sin (a u) / u| ≤ |a|`. -/
theorem abs_sin_mul_div_le (a u : ℝ) : |Real.sin (a * u) / u| ≤ |a| := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · rw [abs_div, div_le_iff₀ (abs_pos.mpr hu)]
    exact Real.abs_sin_le_abs.trans_eq (abs_mul a u)
/-- GAPS and Synopsis 8.15: `∫_0^ε sin (a u) / u du → 0` as `ε → 0+`. -/
theorem tendsto_integral_sin_mul_div_nhdsGT (a : ℝ) :
    Tendsto (fun ε : ℝ => ∫ u in (0 : ℝ)..ε, Real.sin (a * u) / u) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero_norm (a := fun ε => |a| * |ε|) (fun ε => ?_) ?_
  · have hle : ‖∫ u in (0 : ℝ)..ε, Real.sin (a * u) / u‖ ≤ |a| * |ε - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => by
        rw [Real.norm_eq_abs]; exact abs_sin_mul_div_le a u
    rwa [sub_zero] at hle
  · simpa [abs_zero, mul_zero] using tendsto_const_nhds.mul
      ((continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
/-- GAPS and Synopsis 8.15: `∫_ε^R sin (a u) / u du → π / 2` as `ε → 0+` and `R → ∞`. -/
theorem tendsto_integral_sin_mul_div_nhdsGT_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun p : ℝ × ℝ => ∫ u in p.1..p.2, Real.sin (a * u) / u)
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 (π / 2)) := by
  have hint : ∀ b c, IntervalIntegrable (fun u => Real.sin (a * u) / u) volume b c := by
    intro b c
    have hmeas : Measurable (fun u : ℝ => Real.sin (a * u) / u) :=
      (Real.continuous_sin.comp (continuous_id.const_mul a)).measurable.div measurable_id
    refine (intervalIntegrable_const (c := |a|)).mono_fun' hmeas.aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    dsimp
    exact abs_sin_mul_div_le a u
  have hsub : ∀ p : ℝ × ℝ, ∫ u in p.1..p.2, Real.sin (a * u) / u =
      (∫ u in (0 : ℝ)..p.2, Real.sin (a * u) / u) -
        ∫ u in (0 : ℝ)..p.1, Real.sin (a * u) / u := by
    intro p
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 p.1) (hint p.1 p.2)]
    ring
  have hlim := ((TauCeti.Contour.tendsto_integral_sin_mul_div_atTop ha).comp tendsto_snd).sub
    ((tendsto_integral_sin_mul_div_nhdsGT a).comp tendsto_fst)
  simpa [sub_zero] using hlim.congr fun p => (hsub p).symm
/-- GAPS and Synopsis 8.15: eventually `0 < ε ≤ R` on the symmetric truncation filter. -/
theorem eventually_pos_le_atTop :
    ∀ᶠ p : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ atTop, 0 < p.1 ∧ p.1 ≤ p.2 := by
  refine mem_of_superset
    (prod_mem_prod (Ioo_mem_nhdsGT one_pos) (Ici_mem_atTop (1 : ℝ))) ?_
  intro p hp
  have h := mem_prod.mp hp
  exact ⟨(mem_Ioo.mp h.1).1, (mem_Ioo.mp h.1).2.le.trans (mem_Ici.mp h.2)⟩
/-- GAPS and Synopsis 8.15: a sine-integral truncation passes to the symmetric Hilbert limit. -/
theorem hasHilbertTransformAtSymm_of_sin_div {f : ℝ → ℝ} {a L c x : ℝ} (ha : 0 < a)
    (hc : c * (π / 2) = L)
    (htrunc : ∀ {ε R : ℝ}, 0 < ε → ε ≤ R → hilbertTruncatedSymm f ε R x =
      c * ∫ u in ε..R, Real.sin (a * u) / u) : HasHilbertTransformAtSymm f L x := by
  rw [HasHilbertTransformAtSymm]
  have hmul : Tendsto (fun p : ℝ × ℝ => c * ∫ u in p.1..p.2, Real.sin (a * u) / u)
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 (c * (π / 2))) :=
    tendsto_const_nhds.mul (tendsto_integral_sin_mul_div_nhdsGT_atTop ha)
  rw [hc] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_pos_le_atTop] with p hp
  exact (htrunc hp.1 hp.2).symm
/-- GAPS and Synopsis 8.15: the symmetric truncation of `cos (a ·)` is a sine integral. -/
theorem hilbertTruncatedSymm_cos (a x : ℝ) {ε R : ℝ} (hε : 0 < ε) (hR : ε ≤ R) :
    hilbertTruncatedSymm (fun t => Real.cos (a * t)) ε R x =
      ((2 / π) * Real.sin (a * x)) * ∫ u in ε..R, Real.sin (a * u) / u := by
  rw [hilbertTruncatedSymm_def, smul_eq_mul,
    integral_hilbertKernel_sub (fun t => Real.cos (a * t)) ε R x,
    (integral_abs_trunc_cos_sin a x hε hR).1, div_eq_mul_inv]
  ring
/-- GAPS and Synopsis 8.15: the symmetric truncation of `sin (a ·)` is a sine integral. -/
theorem hilbertTruncatedSymm_sin (a x : ℝ) {ε R : ℝ} (hε : 0 < ε) (hR : ε ≤ R) :
    hilbertTruncatedSymm (fun t => Real.sin (a * t)) ε R x =
      ((-(2 / π)) * Real.cos (a * x)) * ∫ u in ε..R, Real.sin (a * u) / u := by
  rw [hilbertTruncatedSymm_def, smul_eq_mul,
    integral_hilbertKernel_sub (fun t => Real.sin (a * t)) ε R x,
    (integral_abs_trunc_cos_sin a x hε hR).2, div_eq_mul_inv]
  ring
/-- GAPS and Synopsis 8.15: symmetric truncations commute with coercion to `ℂ`. -/
theorem hilbertTruncatedSymm_ofReal (f : ℝ → ℝ) (ε R x : ℝ) :
    hilbertTruncatedSymm (fun t => (f t : ℂ)) ε R x =
      ofReal (hilbertTruncatedSymm f ε R x) := by
  let S : Set ℝ := {y | ε < |x - y| ∧ |x - y| ≤ R}
  have hS : MeasurableSet S :=
    (measurableSet_abs_trunc ε R).preimage (continuous_const.sub continuous_id).measurable
  rw [hilbertTruncatedSymm_def, hilbertTruncatedSymm_def, ← integral_indicator hS,
    ← integral_indicator hS]
  have hL : ∀ y, S.indicator (fun y => (x - y)⁻¹ • (f y : ℂ)) y =
      ((S.indicator (fun y => (x - y)⁻¹ • f y) y : ℝ) : ℂ) := by
    intro y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, indicator_of_mem hy, RCLike.real_smul_eq_coe_mul, smul_eq_mul]
      exact (RCLike.ofReal_mul ((x - y)⁻¹) (f y)).symm
    · rw [indicator_of_notMem hy, indicator_of_notMem hy]
      exact ofReal_zero.symm
  rw [funext hL, integral_complex_ofReal, RCLike.real_smul_eq_coe_mul, smul_eq_mul]
  exact (RCLike.ofReal_mul (π⁻¹) _).symm
/-- GAPS and Synopsis 8.15: symmetric truncations commute with a complex scalar. -/
theorem hilbertTruncatedSymm_const_smul (c : ℂ) (f : ℝ → ℂ) (ε R x : ℝ) :
    hilbertTruncatedSymm (c • f) ε R x = c • hilbertTruncatedSymm f ε R x := by
  simp only [hilbertTruncatedSymm, Pi.smul_apply, smul_comm _ c, integral_smul]
/-- GAPS and Synopsis 8.15: a continuous integrand is integrable on a symmetric truncation. -/
theorem integrableOn_hilbertKernel_symm {f : ℝ → ℂ} (hf : Continuous f) {ε R x : ℝ}
    (hε : 0 < ε) :
    IntegrableOn (fun y => (x - y)⁻¹ • f y) {y | ε < |x - y| ∧ |x - y| ≤ R} := by
  have hK : IsCompact (Icc (x - |R|) (x + |R|) ∩ {y : ℝ | ε ≤ |x - y|}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const
      (continuous_abs.comp (continuous_const.sub continuous_id)))
  have hcont : ContinuousOn (fun y => (x - y)⁻¹ • f y)
      (Icc (x - |R|) (x + |R|) ∩ {y | ε ≤ |x - y|}) := by
    have hinv : ContinuousOn (fun y : ℝ => (x - y)⁻¹)
        (Icc (x - |R|) (x + |R|) ∩ {y | ε ≤ |x - y|}) := by
      refine ContinuousOn.inv₀ ((continuous_const.sub continuous_id).continuousOn.mono
        inter_subset_left) fun y hy h0 => ?_
      have hεy : ε ≤ |x - y| := by simpa [mem_ofPred_eq] using hy.2
      rw [h0, abs_zero] at hεy
      exact not_le_of_gt hε hεy
    exact hinv.smul (hf.continuousOn.mono inter_subset_left)
  refine (hcont.integrableOn_compact hK).mono_set ?_
  intro y hy
  have h : ε < |x - y| ∧ |x - y| ≤ R := by simpa [mem_ofPred_eq] using hy
  have hR0 : 0 ≤ R := (abs_nonneg (x - y)).trans h.2
  have hab := abs_le.mp h.2
  refine ⟨?_, by simpa [mem_ofPred_eq] using h.1.le⟩
  rw [mem_Icc, abs_of_nonneg hR0]
  exact ⟨by linarith [hab.1], by linarith [hab.2]⟩
/-- GAPS and Synopsis 8.15: a continuous integrand is eventually integrable on truncations. -/
theorem eventually_integrableOn_hilbertKernel_symm {f : ℝ → ℂ} (hf : Continuous f) (x : ℝ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ atTop, IntegrableOn (fun y => (x - y)⁻¹ • f y)
      {y | p.1 < |x - y| ∧ |x - y| ≤ p.2} := by
  filter_upwards [prod_mem_prod self_mem_nhdsWithin univ_mem] with p hp
  exact integrableOn_hilbertKernel_symm hf (mem_Ioi.mp (mem_prod.mp hp).1)
/-- Synopsis 8.15: for `a > 0`, `H(cos(at))(x) = sin(ax)` as a double limit of doubly truncated
integrals. GAPS entry 8.15; King, *Hilbert Transforms*, Vol. 1, (3.105), p. 102. -/
theorem hasHilbertTransformAtSymm_cos {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasHilbertTransformAtSymm (fun t => Real.cos (a * t)) (Real.sin (a * x)) x := by
  refine hasHilbertTransformAtSymm_of_sin_div (c := (2 / π) * Real.sin (a * x)) ha ?_ ?_
  · have hpi : (2 / π) * (π / 2) = (1 : ℝ) := by field_simp
    rw [mul_right_comm, hpi, one_mul]
  · intro ε R hε hR
    exact hilbertTruncatedSymm_cos a x hε hR
/-- Synopsis 8.15: for `a > 0`, `H(sin(at))(x) = -cos(ax)` as a double limit of doubly truncated
integrals. GAPS entry 8.15; King, *Hilbert Transforms*, Vol. 1, (3.106), p. 102. -/
theorem hasHilbertTransformAtSymm_sin {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasHilbertTransformAtSymm (fun t => Real.sin (a * t)) (-Real.cos (a * x)) x := by
  refine hasHilbertTransformAtSymm_of_sin_div (c := (-(2 / π)) * Real.cos (a * x)) ha ?_ ?_
  · have hpi : (2 / π) * (π / 2) = (1 : ℝ) := by field_simp
    rw [mul_right_comm, neg_mul, hpi, neg_one_mul]
  · intro ε R hε hR
    exact hilbertTruncatedSymm_sin a x hε hR
/-- Synopsis 8.15: for `a > 0`, `H(e^{iat})(x) = -i e^{iax}` as a double limit of doubly
truncated integrals. GAPS entry 8.15; King, *Hilbert Transforms*, Vol. 1, (3.107), p. 102. -/
theorem hasHilbertTransformAtSymm_exp_mul_I {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasHilbertTransformAtSymm (fun t : ℝ => cexp (a * t * I)) (-I * cexp (a * x * I)) x := by
  have harg : ∀ t : ℝ, (a * t * I : ℂ) = ((a * t : ℝ) : ℂ) * I := fun t => by
    push_cast; rfl
  have hfun : (fun t : ℝ => cexp (a * t * I)) =
      (fun t => (Real.cos (a * t) : ℂ)) + I • fun t => (Real.sin (a * t) : ℂ) := by
    funext t
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, harg, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    ring
  have hval : (Real.sin (a * x) : ℂ) + I • ((-Real.cos (a * x) : ℝ) : ℂ) =
      -I * cexp (a * x * I) := by
    rw [smul_eq_mul, ofReal_neg, harg, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    refine Complex.ext ?_ ?_
    · simpa [mul_re, add_re, I_re, I_im, neg_re] using
        add_comm (sin (↑a * ↑x)).re (cos (↑a * ↑x)).im
    · simp [mul_im, add_im, I_re, I_im, neg_im]
  have hcosR := hasHilbertTransformAtSymm_cos ha x
  have hsinR := hasHilbertTransformAtSymm_sin ha x
  rw [HasHilbertTransformAtSymm] at hcosR hsinR
  have hcos : HasHilbertTransformAtSymm (fun t => (Real.cos (a * t) : ℂ))
      ((Real.sin (a * x) : ℝ) : ℂ) x := by
    rw [HasHilbertTransformAtSymm]
    exact (hcosR.ofReal).congr fun p => (hilbertTruncatedSymm_ofReal _ p.1 p.2 x).symm
  have hsin0 : HasHilbertTransformAtSymm (fun t => (Real.sin (a * t) : ℂ))
      ((-Real.cos (a * x) : ℝ) : ℂ) x := by
    rw [HasHilbertTransformAtSymm]
    exact (hsinR.ofReal).congr fun p => (hilbertTruncatedSymm_ofReal _ p.1 p.2 x).symm
  have hsin : HasHilbertTransformAtSymm (I • fun t => (Real.sin (a * t) : ℂ))
      (I • ((-Real.cos (a * x) : ℝ) : ℂ)) x := by
    simpa only [HasHilbertTransformAtSymm, hilbertTruncatedSymm_const_smul] using
      Tendsto.const_smul hsin0 I
  have hfi := eventually_integrableOn_hilbertKernel_symm
    (f := fun y => (Real.cos (a * y) : ℂ))
    (continuous_ofReal.comp (Real.continuous_cos.comp (continuous_id.const_mul a))) x
  have hgi := eventually_integrableOn_hilbertKernel_symm
    (f := fun y => I • (Real.sin (a * y) : ℂ))
    ((continuous_ofReal.comp
      (Real.continuous_sin.comp (continuous_id.const_mul a))).const_smul I) x
  rw [hfun, ← hval]
  rw [HasHilbertTransformAtSymm] at hcos hsin ⊢
  refine (hcos.add hsin).congr' ?_
  filter_upwards [hfi, hgi] with p hp hq
  simp only [hilbertTruncatedSymm, Pi.add_apply, Pi.smul_apply, smul_add,
    integral_add hp hq]
/-! ### Special-function pairs (synopsis 8.16) -/
/-- Synopsis 8.16: for `a > 0`, `H(e^{-at²})(x) = (2/√π) F(√a x)`, `F` Dawson's integral, at
every `x`. GAPS entry 8.16; King, *Hilbert Transforms*, Vol. 1, (4.148), p. 166, (5.29), p. 256,
and (5.33), p. 257. -/
theorem hasHilbertTransformAt_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasHilbertTransformAt (fun t : ℝ => (Real.exp (-a * t ^ 2) : ℂ))
      (2 / √π * TauCeti.dawson (√a * x)) x := by
  -- BLOCKED: TauCeti.dawson is a segment integral, not a real-line Hilbert formula
  sorry
/-- Synopsis 8.16: for `a > 0`, `H[J₀(a ·)] = 𝐇₀(a ·)` at every `x`. GAPS entry 8.16; King,
*Hilbert Transforms*, Vol. 1, (9.78), p. 454. -/
theorem hasHilbertTransformAt_besselJ_zero {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasHilbertTransformAt (fun t : ℝ => Complex.besselJ 0 (a * t))
      (DLMF.Struve.struveH 0 (a * x)) x := by
  -- BLOCKED: no proved Mathlib or TauCeti identity rewrites this Hilbert pair
  sorry
/-- Synopsis 8.16: for `a > 0`, `H[𝐇₀(a ·)] = -J₀(a ·)` at every `x`. GAPS entry 8.16; King,
*Hilbert Transforms*, Vol. 1, (9.78), p. 454. -/
theorem hasHilbertTransformAt_struveH_zero {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasHilbertTransformAt (fun t : ℝ => DLMF.Struve.struveH 0 (a * t))
      (-Complex.besselJ 0 (a * x)) x := by
  -- BLOCKED: no proved Mathlib or TauCeti identity rewrites this Hilbert pair
  sorry
/-- Synopsis 8.16: for `Re ν > -1/2`, `a > 0` and `x ≠ 0`,
`H[|t|^{-ν} J_ν(a|t|)](x) = sgn(x) |x|^{-ν} 𝐇_ν(a|x|)`. GAPS entry 8.16; King, *Hilbert
Transforms*, Vol. 1, (9.106), p. 460. -/
theorem hasHilbertTransformAt_rpow_neg_besselJ {ν : ℂ} (hν : -1 / 2 < ν.re) {a : ℝ}
    (ha : 0 < a) {x : ℝ} (hx : x ≠ 0) :
    HasHilbertTransformAt (fun t : ℝ => ((|t| : ℝ) : ℂ) ^ (-ν) * Complex.besselJ ν (a * |t|))
      (Real.sign x * ((|x| : ℝ) : ℂ) ^ (-ν) * DLMF.Struve.struveH ν (a * |x|)) x := by
  -- BLOCKED: no proved Mathlib or TauCeti identity rewrites this Hilbert pair
  sorry
/-- Synopsis 8.16: for `-1/2 < Re ν < 1/2`, `a > 0` and `x ≠ 0`,
`H[|t|^ν Y_ν(a|t|)](x) = -sgn(x) |x|^ν J_ν(a|x|)`. GAPS entry 8.16; King, *Hilbert
Transforms*, Vol. 1, (9.107), p. 460. -/
theorem hasHilbertTransformAt_rpow_besselY {ν : ℂ} (hν : -1 / 2 < ν.re) (hν' : ν.re < 1 / 2)
    {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ≠ 0) :
    HasHilbertTransformAt (fun t : ℝ => ((|t| : ℝ) : ℂ) ^ ν * DLMF.Bessel.besselY ν (a * |t|))
      (-(Real.sign x * ((|x| : ℝ) : ℂ) ^ ν * Complex.besselJ ν (a * |x|))) x := by
  -- BLOCKED: no proved Mathlib or TauCeti identity rewrites this Hilbert pair
  sorry
/-- Synopsis 8.16: for `-1/2 < Re ν < 1/2`, `a > 0` and `x ≠ 0`,
`H[sgn(t) |t|^ν J_ν(a|t|)](x) = |x|^ν Y_ν(a|x|)`. GAPS entry 8.16; King, *Hilbert Transforms*,
Vol. 1, (9.108), p. 461. -/
theorem hasHilbertTransformAt_sign_mul_rpow_besselJ {ν : ℂ} (hν : -1 / 2 < ν.re)
    (hν' : ν.re < 1 / 2) {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ≠ 0) :
    HasHilbertTransformAt
      (fun t : ℝ => Real.sign t * ((|t| : ℝ) : ℂ) ^ ν * Complex.besselJ ν (a * |t|))
      (((|x| : ℝ) : ℂ) ^ ν * DLMF.Bessel.besselY ν (a * |x|)) x := by
  -- BLOCKED: no proved Mathlib or TauCeti identity rewrites this Hilbert pair
  sorry
/-- Synopsis 8.16: for `a > 0` and `x > 0`, `H[e^{-at} 𝟙_{[0,∞)}](x) = π⁻¹ e^{-ax} Ei(ax)`.
GAPS entry 8.16; King, *Hilbert Transforms*, Vol. 1, (5.99), p. 269. -/
theorem hasHilbertTransformAt_indicator_exp_neg_of_pos {a : ℝ} (ha : 0 < a) {x : ℝ}
    (hx : 0 < x) :
    HasHilbertTransformAt ((Ici 0).indicator fun t => Real.exp (-a * t))
      (π⁻¹ * Real.exp (-a * x) * DLMF.Confluent.Real.expIntegralEi (a * x)) x := by
  -- BLOCKED: no proved Mathlib or TauCeti identity rewrites this Hilbert pair
  sorry
/-- Synopsis 8.16: for `a > 0` and `x < 0`, `H[e^{-at} 𝟙_{[0,∞)}](x) = -π⁻¹ e^{a|x|} E₁(a|x|)`,
with `E₁(z) = Γ(0, z)`. GAPS entry 8.16; King, *Hilbert Transforms*, Vol. 1, (5.100), p. 269. -/
theorem hasHilbertTransformAt_indicator_exp_neg_of_neg {a : ℝ} (ha : 0 < a) {x : ℝ}
    (hx : x < 0) :
    HasHilbertTransformAt ((Ici 0).indicator fun t => Real.exp (-a * t))
      (-(π⁻¹ * Real.exp (a * |x|) * (Complex.upperIncompleteGamma 0 (a * |x|)).re)) x := by
  -- BLOCKED: no proved Mathlib or TauCeti identity rewrites this Hilbert pair
  sorry
/-- Synopsis 8.16: for `x > 0`, `H[𝟙_{[0,∞)}(t)/(1 + t)](x) = log x/(π(1 + x))`. GAPS entry
8.16; King, *Hilbert Transforms*, Vol. 1, (5.111), p. 271. -/
theorem hasHilbertTransformAt_indicator_inv_one_add {x : ℝ} (hx : 0 < x) :
    HasHilbertTransformAt ((Ici 0).indicator fun t => (1 + t)⁻¹)
      (Real.log x / (π * (1 + x))) x := by
  sorry
end SFIT.Hilbert
