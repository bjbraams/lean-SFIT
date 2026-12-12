/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Fourier.Basic
import SFIT.Fourier.L2
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Heisenberg's uncertainty inequality

Heisenberg's inequality for Schwartz functions `f ∈ 𝓢(V, ℂ)` on a nontrivial finite-dimensional
real inner product space `V`, `n = dim V`, with the Fourier transform `𝓕` normalized by
`e^{-2πi⟪x, ξ⟫}`. The proof integrates by parts along each vector of an orthonormal basis,
applies Cauchy–Schwarz and Plancherel, sums over the basis, and moves the centres by
translation and modulation. Synopsis 2.4, GAPS.md entry 2.4. Stein–Shakarchi, Theorem 4.1,
p. 158.

## Main results

* `SFIT.Fourier.integral_norm_sq_eq_neg_two_re_inner_lineDeriv`: integration by parts on a line.
* `SFIT.Fourier.integral_norm_sq_le_mul_sqrt`: the one-direction inequality.
* `SFIT.Fourier.sq_integral_norm_sq_le_of_center_zero`: the inequality centred at the origin.
* `SFIT.Fourier.sq_integral_norm_sq_le`: the inequality with arbitrary centres `y` and `z`.
* `SFIT.Fourier.sq_integral_norm_sq_eq_iff`: the equality case on `ℝ` (admitted).
-/

public noncomputable section

open MeasureTheory Module Filter Topology Set FourierTransform
open scoped FourierTransform Real ENNReal SchwartzMap

namespace SFIT.Fourier

/-! ### Heisenberg's inequality -/

section Heisenberg

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

open SchwartzMap
open scoped LineDeriv ComplexConjugate RealInnerProductSpace

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The coefficient `y ↦ ↑⟪y, v⟫` has temperate growth. GAPS.md entry 2.4, Synopsis 2.4. -/
theorem hasTemperateGrowth_ofReal_inner (v : V) :
    (fun y : V => (⟪y, v⟫ : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp (Function.hasTemperateGrowth_inner_left v)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Multiplication by the character `𝐞 ⟪·, c⟫` has temperate growth.
GAPS.md entry 2.4, Synopsis 2.4. -/
theorem hasTemperateGrowth_fourierChar_inner (c : V) :
    (fun x : V => (𝐞 ⟪x, c⟫ : ℂ)).HasTemperateGrowth := by
  have hlin : (fun x : V => 2 * π * ⟪x, c⟫).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (2 * π)).mul
      (Function.hasTemperateGrowth_inner_left c)
  have hcomp := Complex.hasTemperateGrowth_exp_mul_I.comp hlin
  convert hcomp using 1
  ext x
  rw [Function.comp_apply, Real.fourierChar_apply, Complex.ofReal_mul, Complex.ofReal_mul]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Directional derivative of `x ↦ ↑⟪x, v⟫ * star (f x)`.
GAPS.md entry 2.4, Synopsis 2.4. -/
private theorem lineDerivOp_inner_mul_conj_apply (f : 𝓢(V, ℂ)) (v x : V) :
    ∂_{v} (smulLeftCLM ℂ (fun y : V => (⟪y, v⟫ : ℂ)) (conjCLM f)) x =
      (‖v‖ ^ 2 : ℂ) * star (f x) + (⟪x, v⟫ : ℂ) * star (∂_{v} f x) := by
  have hg : (fun y : V => (⟪y, v⟫ : ℂ)).HasTemperateGrowth :=
    hasTemperateGrowth_ofReal_inner v
  set u := smulLeftCLM ℂ (fun y : V => (⟪y, v⟫ : ℂ)) (conjCLM f)
  let c : V → ℂ := fun y => (⟪y, v⟫ : ℂ)
  let d : V → ℂ := fun y => star (f y)
  have hc : HasFDerivAt c (Complex.ofRealCLM.comp (innerSL ℝ v)) x := by
    simpa [c, Function.comp_def, innerSL_apply_apply, real_inner_comm] using
      Complex.ofRealCLM.hasFDerivAt.comp x (innerSL ℝ v).hasFDerivAt
  have hd : HasFDerivAt d
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (⇑f) x)) x := by
    simpa [d, Function.comp_def, Complex.conjCLE_apply] using
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x (f.hasFDerivAt x)
  have hu : (u : V → ℂ) = c * d := by
    ext y
    rw [smulLeftCLM_apply_apply hg, conjCLM_apply, smul_eq_mul, Pi.mul_apply]
    simp only [c, d, Complex.star_def]
  rw [lineDerivOp_apply_eq_fderiv, hu, (hc.mul hd).fderiv, add_apply, smul_apply,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, Complex.ofRealCLM_apply, smul_eq_mul, smul_eq_mul]
  simp only [c, d, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    lineDerivOp_apply_eq_fderiv, real_inner_self_eq_norm_sq, Complex.star_def]
  rw [add_comm]
  congr 1
  rw [mul_comm]
  exact congrArg (fun t => t * (starRingEnd ℂ) (f x)) (Complex.ofReal_pow ‖v‖ 2)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- For a unit direction, the differentiated weight times `f` is the mass density plus the
conjugate of the uncertainty integrand. GAPS.md entry 2.4, Synopsis 2.4. -/
private theorem lineDeriv_inner_mul_conj_mul_apply (f : 𝓢(V, ℂ)) {v : V} (hv : ‖v‖ = 1) (x : V) :
    ∂_{v} (smulLeftCLM ℂ (fun y : V => (⟪y, v⟫ : ℂ)) (conjCLM f)) x * f x =
      (‖f x‖ ^ 2 : ℂ) + conj ((⟪x, v⟫ : ℂ) * ∂_{v} f x * star (f x)) := by
  rw [lineDerivOp_inner_mul_conj_apply, hv]
  have hone : ((1 : ℝ) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, one_pow, Complex.ofReal_one]
  rw [hone, one_mul, add_mul]
  have hstar : star (f x) * f x = (‖f x‖ ^ 2 : ℂ) := by
    rw [Complex.star_def]
    exact RCLike.conj_mul (f x)
  have hconj : ((⟪x, v⟫ : ℂ) * star (∂_{v} f x)) * f x =
      conj ((⟪x, v⟫ : ℂ) * ∂_{v} f x * star (f x)) := by
    rw [Complex.star_def, (starRingEnd ℂ).map_mul, (starRingEnd ℂ).map_mul,
      Complex.conj_ofReal, RCLike.conj_conj, mul_assoc]
  rw [hstar, hconj]

/-- Twice the real part of the weighted derivative pairing is the negative `L²` mass.
GAPS.md entry 2.4, Synopsis 2.4. -/
private theorem integral_inner_lineDeriv_add_conj (f : 𝓢(V, ℂ)) {v : V} (hv : ‖v‖ = 1) :
    (∫ x, (⟪x, v⟫ : ℂ) * ∂_{v} f x * star (f x)) +
        conj (∫ x, (⟪x, v⟫ : ℂ) * ∂_{v} f x * star (f x)) =
      -((∫ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  have hg : (fun y : V => (⟪y, v⟫ : ℂ)).HasTemperateGrowth :=
    hasTemperateGrowth_ofReal_inner v
  set u := smulLeftCLM ℂ (fun y : V => (⟪y, v⟫ : ℂ)) (conjCLM f)
  set z : V → ℂ := fun x => (⟪x, v⟫ : ℂ) * ∂_{v} f x * star (f x)
  have hz : (fun x => u x * ∂_{v} f x) = z := by
    ext x
    rw [smulLeftCLM_apply_apply hg, conjCLM_apply, smul_eq_mul, mul_right_comm]
    simp only [z, Complex.star_def]
  have hzu : Integrable z volume := by
    rw [← hz]
    exact SchwartzMap.integrable_mul (μ := volume) u (∂_{v} f)
  have hmass : Integrable (fun x => (‖f x‖ ^ 2 : ℂ)) volume := by
    have hint := f.integrable_norm_pow_mul_norm_sq (μ := volume) 0
    simp only [pow_zero, one_mul] at hint
    refine (Complex.ofRealCLM.integrable_comp hint).congr (ae_of_all volume fun x => ?_)
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_pow]
  have hconj : Integrable (fun x => conj (z x)) volume :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hzu
  have hibp :=
    SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left (μ := volume) u f v
  have hpt : ∀ x, ∂_{v} u x * f x = (‖f x‖ ^ 2 : ℂ) + conj (z x) :=
    fun x => lineDeriv_inner_mul_conj_mul_apply f hv x
  have hEq : ∫ x, z x = -∫ x, (Complex.ofReal (‖f x‖ ^ 2) + conj (z x)) := by
    calc ∫ x, z x = ∫ x, u x * ∂_{v} f x := by
          rw [integral_congr_ae (ae_of_all volume fun x => (congrFun hz x).symm)]
      _ = -∫ x, ∂_{v} u x * f x := hibp
      _ = -∫ x, ((‖f x‖ ^ 2 : ℂ) + conj (z x)) := by
          rw [integral_congr_ae (ae_of_all volume hpt)]
      _ = -∫ x, (Complex.ofReal (‖f x‖ ^ 2) + conj (z x)) := by
          refine congrArg Neg.neg (integral_congr_ae (ae_of_all volume fun x => ?_))
          exact congrArg (· + conj (z x)) (Complex.ofReal_pow ‖f x‖ 2).symm
  have hmassInt : ∫ x, Complex.ofReal (‖f x‖ ^ 2) =
      Complex.ofReal (∫ x, ‖f x‖ ^ 2) := integral_ofReal
  have hmass' : Integrable (fun x => Complex.ofReal (‖f x‖ ^ 2)) volume := by
    refine hmass.congr (ae_of_all volume fun x =>
      (Complex.ofReal_pow ‖f x‖ 2).symm)
  rw [integral_add hmass' hconj, hmassInt, integral_conj] at hEq
  nth_rw 1 [hEq]
  rw [neg_add, add_assoc, neg_add_cancel, add_zero]

/-- Integration by parts on a unit line: the `L²` mass equals `-2` times the real part of the
weighted derivative pairing. GAPS.md entry 2.4, Synopsis 2.4. -/
theorem integral_norm_sq_eq_neg_two_re_inner_lineDeriv (f : 𝓢(V, ℂ)) {v : V}
    (hv : ‖v‖ = 1) :
    ∫ x, ‖f x‖ ^ 2 =
      -2 * (∫ x, (⟪x, v⟫ : ℂ) * ∂_{v} f x * star (f x)).re := by
  have hsum := integral_inner_lineDeriv_add_conj f hv
  rw [RCLike.add_conj] at hsum
  have hre : 2 * (∫ x, (⟪x, v⟫ : ℂ) * ∂_{v} f x * star (f x)).re =
      -(∫ x, ‖f x‖ ^ 2) := by
    apply Complex.ofReal_injective
    calc ↑(2 * (∫ x, (⟪x, v⟫ : ℂ) * ∂_{v} f x * star (f x)).re)
        = (2 : ℂ) * ↑((∫ x, (⟪x, v⟫ : ℂ) * ∂_{v} f x * star (f x)).re) := by
          rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
      _ = -((∫ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := hsum
      _ = ↑(-(∫ x, ‖f x‖ ^ 2)) := (Complex.ofReal_neg _).symm
  linarith

/-- The `L²` norm is the square root of the integral of the squared norm.
GAPS.md entry 2.4, Synopsis 2.4. -/
private theorem norm_memLp_toLp_two (g : V → ℂ) (hg : MemLp g 2 (volume : Measure V)) :
    ‖hg.toLp g‖ = Real.sqrt (∫ x, ‖g x‖ ^ 2) := by
  rw [Lp.norm_def, eLpNorm_congr_ae hg.coeFn_toLp,
    hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal
      (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)]
  rw [ENNReal.toReal_ofNat, inv_eq_one_div]
  have hpow : ∫ x, ‖g x‖ ^ (2 : ℝ) = ∫ x, ‖g x‖ ^ 2 :=
    integral_congr_ae (ae_of_all volume fun x => Real.rpow_natCast _ _)
  rw [hpow]
  exact (Real.sqrt_eq_rpow _).symm

/-- `x ↦ ↑(|⟪x, v⟫| ‖f x‖)` lies in `L²`. GAPS.md entry 2.4, Synopsis 2.4. -/
private theorem memLp_abs_inner_norm (f : 𝓢(V, ℂ)) (v : V) :
    MemLp (fun x => (|⟪x, v⟫| * ‖f x‖ : ℂ)) 2 (volume : Measure V) := by
  have hcont : Continuous fun x : V => |⟪v, x⟫| * ‖f x‖ :=
    ((innerSL ℝ v).continuous.abs).mul f.continuous.norm
  have hmeas : AEStronglyMeasurable (fun x => (|⟪x, v⟫| * ‖f x‖ : ℂ)) volume := by
    refine (Complex.ofRealCLM.continuous.comp hcont).aestronglyMeasurable.congr
      (ae_of_all volume fun x => ?_)
    rw [Function.comp_apply, real_inner_comm x v, Complex.ofRealCLM_apply,
      Complex.ofReal_mul]
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hdom := (f.integrable_norm_pow_mul_norm_sq (μ := volume) 2).const_mul (‖v‖ ^ 2)
  refine hdom.mono' (hmeas.norm.pow 2) (ae_of_all volume fun x => ?_)
  have hsq : ‖‖(|⟪x, v⟫| * ‖f x‖ : ℂ)‖ ^ 2‖ = ⟪x, v⟫ ^ 2 * ‖f x‖ ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (abs_nonneg _), abs_of_nonneg (norm_nonneg _), mul_pow, sq_abs]
  rw [hsq]
  have hinner : |⟪x, v⟫| ≤ ‖x‖ * ‖v‖ := by
    have hineq := norm_inner_le_norm (𝕜 := ℝ) x v
    rwa [Real.norm_eq_abs] at hineq
  have hsqle : ⟪x, v⟫ ^ 2 ≤ (‖x‖ * ‖v‖) ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact hinner
  calc ⟪x, v⟫ ^ 2 * ‖f x‖ ^ 2 ≤ (‖x‖ * ‖v‖) ^ 2 * ‖f x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hsqle (sq_nonneg _)
    _ = ‖v‖ ^ 2 * (‖x‖ ^ 2 * ‖f x‖ ^ 2) := by ring

/-- `x ↦ ↑‖∂_v f x‖` lies in `L²`. GAPS.md entry 2.4, Synopsis 2.4. -/
private theorem memLp_lineDeriv_norm (f : 𝓢(V, ℂ)) (v : V) :
    MemLp (fun x => (‖∂_{v} f x‖ : ℂ)) 2 (volume : Measure V) := by
  have hmeas : AEStronglyMeasurable (fun x => (‖∂_{v} f x‖ : ℂ)) volume := by
    refine ((Complex.ofRealCLM.continuous.comp
      (∂_{v} f).continuous.norm).aestronglyMeasurable).congr
      (ae_of_all volume fun x => ?_)
    rw [Function.comp_apply, Complex.ofRealCLM_apply]
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hint := (∂_{v} f).integrable_norm_pow_mul_norm_sq (μ := volume) 0
  simp only [pow_zero, one_mul] at hint
  refine hint.congr (ae_of_all volume fun x => ?_)
  have hpt : ‖(‖∂_{v} f x‖ : ℂ)‖ ^ 2 = ‖∂_{v} f x‖ ^ 2 := by
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact hpt.symm

/-- The squared norm of `|⟪·, v⟫| ‖f‖` is the weighted mass along `v`.
GAPS.md entry 2.4, Synopsis 2.4. -/
private theorem integral_norm_sq_abs_inner (f : 𝓢(V, ℂ)) (v : V) :
    ∫ x, ‖(|⟪x, v⟫| * ‖f x‖ : ℂ)‖ ^ 2 = ∫ x, ⟪x, v⟫ ^ 2 * ‖f x‖ ^ 2 := by
  refine integral_congr_ae (ae_of_all volume fun x => ?_)
  simp only [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (abs_nonneg _), abs_of_nonneg (norm_nonneg _), mul_pow, sq_abs]

/-- The squared norm of `↑‖∂_v f‖` is the squared norm of the derivative.
GAPS.md entry 2.4, Synopsis 2.4. -/
private theorem integral_norm_sq_lineDeriv_norm (f : 𝓢(V, ℂ)) (v : V) :
    ∫ x, ‖(‖∂_{v} f x‖ : ℂ)‖ ^ 2 = ∫ x, ‖∂_{v} f x‖ ^ 2 := by
  refine integral_congr_ae (ae_of_all volume fun x => ?_)
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]

/-- Cauchy–Schwarz bounds the weighted derivative pairing by the two quadratic weights.
GAPS.md entry 2.4, Synopsis 2.4. -/
private theorem norm_integral_inner_lineDeriv_le (f : 𝓢(V, ℂ)) (v : V) :
    ‖∫ x, (⟪x, v⟫ : ℂ) * ∂_{v} f x * star (f x)‖ ≤
      Real.sqrt (∫ x, ⟪x, v⟫ ^ 2 * ‖f x‖ ^ 2) *
        Real.sqrt (∫ x, ‖∂_{v} f x‖ ^ 2) := by
  let a : V → ℂ := fun x => (|⟪x, v⟫| * ‖f x‖ : ℂ)
  let b : V → ℂ := fun x => (‖∂_{v} f x‖ : ℂ)
  have ha : MemLp a 2 volume := memLp_abs_inner_norm f v
  have hb : MemLp b 2 volume := memLp_lineDeriv_norm f v
  have hcoe : ∫ x, (ha.toLp a : V → ℂ) x * (hb.toLp b : V → ℂ) x = ∫ x, a x * b x := by
    refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x hxa hxb
    rw [hxa, hxb]
  calc ‖∫ x, (⟪x, v⟫ : ℂ) * ∂_{v} f x * star (f x)‖
      ≤ ∫ x, ‖(⟪x, v⟫ : ℂ) * ∂_{v} f x * star (f x)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x, |⟪x, v⟫| * ‖f x‖ * ‖∂_{v} f x‖ := by
        refine integral_congr_ae (ae_of_all volume fun x => ?_)
        have hpt : ‖(⟪x, v⟫ : ℂ) * ∂_{v} f x * star (f x)‖ =
            |⟪x, v⟫| * ‖f x‖ * ‖∂_{v} f x‖ := by
          simp only [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
          rw [mul_right_comm |⟪x, v⟫| ‖∂_{v} f x‖ ‖f x‖]
        exact hpt
    _ = ‖∫ x, a x * b x‖ := by
        have hnn : 0 ≤ ∫ x, |⟪x, v⟫| * ‖f x‖ * ‖∂_{v} f x‖ :=
          integral_nonneg fun _ => mul_nonneg
            (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (norm_nonneg _)
        have hmul : ∀ x, a x * b x = Complex.ofReal
            (|⟪x, v⟫| * ‖f x‖ * ‖∂_{v} f x‖) := by
          intro x
          simp only [a, b, ← Complex.ofReal_mul]
        have hint := (integral_congr_ae (ae_of_all volume hmul)).trans
          (integral_ofReal (f := fun x => |⟪x, v⟫| * ‖f x‖ * ‖∂_{v} f x‖))
        rw [hint]
        exact (Complex.norm_of_nonneg hnn).symm
    _ = ‖∫ x, (ha.toLp a : V → ℂ) x * (hb.toLp b : V → ℂ) x‖ := by rw [hcoe]
    _ ≤ ‖ha.toLp a‖ * ‖hb.toLp b‖ := norm_integral_mul_le_Lp _ _
    _ = Real.sqrt (∫ x, ‖a x‖ ^ 2) * Real.sqrt (∫ x, ‖b x‖ ^ 2) := by
        rw [norm_memLp_toLp_two a ha, norm_memLp_toLp_two b hb]
    _ = Real.sqrt (∫ x, ⟪x, v⟫ ^ 2 * ‖f x‖ ^ 2) *
          Real.sqrt (∫ x, ‖∂_{v} f x‖ ^ 2) := by
        rw [integral_norm_sq_abs_inner f v, integral_norm_sq_lineDeriv_norm f v]

/-- Plancherel converts the `L²` norm of a line derivative into the quadratic frequency weight.
GAPS.md entry 2.4, Synopsis 2.4. -/
theorem integral_norm_sq_lineDerivOp_eq (f : 𝓢(V, ℂ)) (v : V) :
    ∫ x, ‖∂_{v} f x‖ ^ 2 =
      (2 * π) ^ 2 * ∫ ξ, ⟪ξ, v⟫ ^ 2 * ‖𝓕 f ξ‖ ^ 2 := by
  have hpt : ∀ ξ, ‖𝓕 (∂_{v} f) ξ‖ ^ 2 =
      (2 * π) ^ 2 * (⟪ξ, v⟫ ^ 2 * ‖𝓕 f ξ‖ ^ 2) := by
    intro ξ
    rw [fourier_lineDerivOp_apply, norm_smul]
    have hcoef : ‖(2 * π * Complex.I) * (⟪ξ, v⟫ : ℂ)‖ = 2 * π * |⟪ξ, v⟫| := by
      simp only [Complex.norm_mul, Complex.norm_I, Complex.norm_two, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le, mul_one]
    have hsq : (2 * π * |⟪ξ, v⟫|) ^ 2 = (2 * π) ^ 2 * ⟪ξ, v⟫ ^ 2 := by
      conv_lhs => rw [mul_pow, sq_abs]
    rw [hcoef]
    conv_lhs => rw [mul_pow]
    rw [hsq, mul_assoc]
  rw [← integral_norm_sq_fourier (∂_{v} f),
    integral_congr_ae (ae_of_all volume hpt), integral_const_mul]

/-- One-dimensional Heisenberg inequality in an unsquared form, for a unit direction.
GAPS.md entry 2.4, Synopsis 2.4. -/
theorem integral_norm_sq_le_mul_sqrt (f : 𝓢(V, ℂ)) {v : V} (hv : ‖v‖ = 1) :
    ∫ x, ‖f x‖ ^ 2 ≤ 4 * π * Real.sqrt (∫ x, ⟪x, v⟫ ^ 2 * ‖f x‖ ^ 2) *
      Real.sqrt (∫ ξ, ⟪ξ, v⟫ ^ 2 * ‖𝓕 f ξ‖ ^ 2) := by
  set mass : ℝ := ∫ x, ‖f x‖ ^ 2
  set Z : ℂ := ∫ x, (⟪x, v⟫ : ℂ) * ∂_{v} f x * star (f x)
  set derivSq : ℝ := ∫ x, ‖∂_{v} f x‖ ^ 2
  have hmass : mass = -2 * Z.re := integral_norm_sq_eq_neg_two_re_inner_lineDeriv f hv
  have hcs : ‖Z‖ ≤ Real.sqrt (∫ x, ⟪x, v⟫ ^ 2 * ‖f x‖ ^ 2) * Real.sqrt derivSq :=
    norm_integral_inner_lineDeriv_le f v
  have hpl : derivSq = (2 * π) ^ 2 * ∫ ξ, ⟪ξ, v⟫ ^ 2 * ‖𝓕 f ξ‖ ^ 2 :=
    integral_norm_sq_lineDerivOp_eq f v
  have hmass0 : 0 ≤ mass := integral_nonneg fun _ => sq_nonneg _
  calc mass = |mass| := (abs_of_nonneg hmass0).symm
    _ = |-2 * Z.re| := by rw [hmass]
    _ = 2 * |Z.re| := by rw [abs_mul, abs_neg, abs_of_pos two_pos]
    _ ≤ 2 * ‖Z‖ := by gcongr; exact RCLike.abs_re_le_norm Z
    _ ≤ 2 * (Real.sqrt (∫ x, ⟪x, v⟫ ^ 2 * ‖f x‖ ^ 2) * Real.sqrt derivSq) := by
        gcongr
    _ = 2 * Real.sqrt (∫ x, ⟪x, v⟫ ^ 2 * ‖f x‖ ^ 2) *
          Real.sqrt ((2 * π) ^ 2 * ∫ ξ, ⟪ξ, v⟫ ^ 2 * ‖𝓕 f ξ‖ ^ 2) := by
        rw [hpl, mul_assoc]
    _ = 2 * Real.sqrt (∫ x, ⟪x, v⟫ ^ 2 * ‖f x‖ ^ 2) *
          ((2 * π) * Real.sqrt (∫ ξ, ⟪ξ, v⟫ ^ 2 * ‖𝓕 f ξ‖ ^ 2)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 2 * π)]
    _ = 4 * π * Real.sqrt (∫ x, ⟪x, v⟫ ^ 2 * ‖f x‖ ^ 2) *
          Real.sqrt (∫ ξ, ⟪ξ, v⟫ ^ 2 * ‖𝓕 f ξ‖ ^ 2) := by ring

/-- An orthonormal expansion interchanges the sum of quadratic weights with `‖x‖ ^ 2`.
GAPS.md entry 2.4, Synopsis 2.4. -/
theorem integral_sum_sq_inner_mul (b : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V)
    {g : V → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x)
    (hint : Integrable (fun x => ‖x‖ ^ 2 * g x) volume) :
    ∑ i, ∫ x, ⟪x, b i⟫ ^ 2 * g x = ∫ x, ‖x‖ ^ 2 * g x := by
  have hpt : ∀ x, ∑ i, ⟪x, b i⟫ ^ 2 * g x = ‖x‖ ^ 2 * g x := by
    intro x
    rw [← Finset.sum_mul, b.sum_sq_inner_left]
  rw [← integral_finsetSum]
  · exact integral_congr_ae (ae_of_all volume hpt)
  · intro i _
    refine hint.mono' ?_ (ae_of_all volume fun x => ?_)
    · refine (((innerSL ℝ (b i)).continuous.pow 2).mul hg).aestronglyMeasurable.congr
        (ae_of_all volume fun x => ?_)
      rw [Pi.mul_apply, Pi.pow_apply, innerSL_apply_apply, real_inner_comm x (b i)]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hg0 x))]
    refine mul_le_mul_of_nonneg_right ?_ (hg0 x)
    rw [sq_le_sq, abs_of_nonneg (norm_nonneg _)]
    have hineq : ‖⟪x, b i⟫‖ ≤ ‖x‖ * ‖b i‖ :=
      norm_inner_le_norm (𝕜 := ℝ) x (b i)
    rw [b.orthonormal.norm_eq_one i, mul_one, Real.norm_eq_abs] at hineq
    exact hineq

/-- Summing the coordinate inequalities gives Heisenberg's inequality centred at the origin.
GAPS.md entry 2.4, Synopsis 2.4. -/
theorem sum_coord_integral_norm_sq_le (f : 𝓢(V, ℂ)) :
    (finrank ℝ V : ℝ) * ∫ x, ‖f x‖ ^ 2 ≤ 4 * π *
      Real.sqrt (∫ x, ‖x‖ ^ 2 * ‖f x‖ ^ 2) *
      Real.sqrt (∫ ξ, ‖ξ‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2) := by
  let b := stdOrthonormalBasis ℝ V
  set n : ℕ := finrank ℝ V
  set mass : ℝ := ∫ x, ‖f x‖ ^ 2
  set A : ℝ := ∫ x, ‖x‖ ^ 2 * ‖f x‖ ^ 2
  set D : ℝ := ∫ ξ, ‖ξ‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2
  let Ai : Fin n → ℝ := fun i => ∫ x, ⟪x, b i⟫ ^ 2 * ‖f x‖ ^ 2
  let Di : Fin n → ℝ := fun i => ∫ ξ, ⟪ξ, b i⟫ ^ 2 * ‖𝓕 f ξ‖ ^ 2
  have hle : ∀ i, mass ≤ 4 * π * Real.sqrt (Ai i) * Real.sqrt (Di i) := by
    intro i
    simpa [Ai, Di, mass] using
      integral_norm_sq_le_mul_sqrt f (b.orthonormal.norm_eq_one i)
  have hAi : ∑ i, Ai i = A := by
    simpa [Ai, A] using integral_sum_sq_inner_mul b (f.continuous.norm.pow 2)
      (fun _ => sq_nonneg _) (f.integrable_norm_pow_mul_norm_sq (μ := volume) 2)
  have hDi : ∑ i, Di i = D := by
    simpa [Di, D] using integral_sum_sq_inner_mul b ((𝓕 f).continuous.norm.pow 2)
      (fun _ => sq_nonneg _)
      ((𝓕 f).integrable_norm_pow_mul_norm_sq (μ := volume) 2)
  have hcs : ∑ i, Real.sqrt (Ai i) * Real.sqrt (Di i) ≤
      Real.sqrt (∑ i, Ai i) * Real.sqrt (∑ i, Di i) :=
    Real.sum_sqrt_mul_sqrt_le Finset.univ
      (fun _ => integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun _ => integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  calc (n : ℝ) * mass = ∑ i : Fin n, mass := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ i, 4 * π * Real.sqrt (Ai i) * Real.sqrt (Di i) :=
        Finset.sum_le_sum fun i _ => hle i
    _ = 4 * π * ∑ i, Real.sqrt (Ai i) * Real.sqrt (Di i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => ?_
        ring
    _ ≤ 4 * π * (Real.sqrt (∑ i, Ai i) * Real.sqrt (∑ i, Di i)) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = 4 * π * Real.sqrt A * Real.sqrt D := by rw [hAi, hDi]; ring

/-- Heisenberg's inequality centred at the origin. GAPS.md entry 2.4, Synopsis 2.4. -/
theorem sq_integral_norm_sq_le_of_center_zero [Nontrivial V] (f : 𝓢(V, ℂ)) :
    (∫ x, ‖f x‖ ^ 2) ^ 2 ≤ (4 * π / finrank ℝ V) ^ 2 *
      (∫ x, ‖x‖ ^ 2 * ‖f x‖ ^ 2) * (∫ ξ, ‖ξ‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2) := by
  set n : ℕ := finrank ℝ V
  set mass : ℝ := ∫ x, ‖f x‖ ^ 2
  set A : ℝ := ∫ x, ‖x‖ ^ 2 * ‖f x‖ ^ 2
  set D : ℝ := ∫ ξ, ‖ξ‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hsum := sum_coord_integral_norm_sq_le f
  have hdiv : mass ≤ (4 * π / n) * Real.sqrt A * Real.sqrt D := by
    have hrewrite : (4 * π / n) * Real.sqrt A * Real.sqrt D =
        (4 * π * Real.sqrt A * Real.sqrt D) / n := by ring
    rw [hrewrite, le_div_iff₀ hn, mul_comm]
    simpa [n, mass, A, D] using hsum
  have hsq := pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) hdiv 2
  rw [mul_pow, mul_pow,
    Real.sq_sqrt (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)),
    Real.sq_sqrt (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hsq
  simpa [n, mass, A, D] using hsq

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The translated and modulated function `x ↦ 𝐞 ⟪x, -z⟫ f(x + y)`.
GAPS.md entry 2.4, Synopsis 2.4. -/
private theorem smulLeftCLM_fourierChar_compSubConstCLM_apply (f : 𝓢(V, ℂ)) (y z x : V) :
    smulLeftCLM ℂ (fun t : V => (𝐞 ⟪t, -z⟫ : ℂ)) (f.compSubConstCLM ℂ (-y)) x =
      𝐞 ⟪x, -z⟫ • f (x + y) := by
  rw [smulLeftCLM_apply_apply (hasTemperateGrowth_fourierChar_inner (-z)),
    compSubConstCLM_apply, sub_neg_eq_add, ← Circle.smul_def]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Modulation does not change the pointwise norm of a translate.
GAPS.md entry 2.4, Synopsis 2.4. -/
private theorem norm_smulLeftCLM_fourierChar_compSubConstCLM_apply (f : 𝓢(V, ℂ))
    (y z x : V) :
    ‖smulLeftCLM ℂ (fun t : V => (𝐞 ⟪t, -z⟫ : ℂ)) (f.compSubConstCLM ℂ (-y)) x‖ =
      ‖f (x + y)‖ := by
  rw [smulLeftCLM_fourierChar_compSubConstCLM_apply, Circle.norm_smul]

/-- Translation in space and modulation move the quadratic frequency weight.
GAPS.md entry 2.4, Synopsis 2.4. -/
theorem norm_fourier_translate_modulate (f : 𝓢(V, ℂ)) (y z ξ : V) :
    ‖𝓕 (smulLeftCLM ℂ (fun x : V => (𝐞 ⟪x, -z⟫ : ℂ)) (f.compSubConstCLM ℂ (-y))) ξ‖ =
      ‖𝓕 f (ξ + z)‖ := by
  have hg : (smulLeftCLM ℂ (fun x : V => (𝐞 ⟪x, -z⟫ : ℂ)) (f.compSubConstCLM ℂ (-y)) :
      V → ℂ) = fun x => 𝐞 ⟪x, -z⟫ • f (x + y) :=
    funext (smulLeftCLM_fourierChar_compSubConstCLM_apply f y z)
  rw [SchwartzMap.fourier_coe, hg, TauCeti.fourier_fourierChar_smul, sub_neg_eq_add]
  have htr : (fun x => f (x + y)) = fun x => (f.compSubConstCLM ℂ (-y) : V → ℂ) x := by
    ext x
    rw [compSubConstCLM_apply, sub_neg_eq_add]
  rw [htr, ← SchwartzMap.fourier_coe, SchwartzMap.fourier_compSubConstCLM_apply,
    Circle.norm_smul]

/-- Translation and modulation preserve the squared `L²` mass.
GAPS.md entry 2.4, Synopsis 2.4. -/
theorem integral_norm_sq_translate_modulate (f : 𝓢(V, ℂ)) (y z : V) :
    ∫ x, ‖smulLeftCLM ℂ (fun t : V => (𝐞 ⟪t, -z⟫ : ℂ))
        (f.compSubConstCLM ℂ (-y)) x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [← integral_add_right_eq_self (fun u => ‖f u‖ ^ 2) y]
  refine integral_congr_ae (ae_of_all volume fun x => ?_)
  exact congrArg (· ^ 2) (norm_smulLeftCLM_fourierChar_compSubConstCLM_apply f y z x)

/-- Translation and modulation move the spatial quadratic weight to `y`.
GAPS.md entry 2.4, Synopsis 2.4. -/
theorem integral_sq_norm_translate_modulate (f : 𝓢(V, ℂ)) (y z : V) :
    ∫ x, ‖x‖ ^ 2 * ‖smulLeftCLM ℂ (fun t : V => (𝐞 ⟪t, -z⟫ : ℂ))
        (f.compSubConstCLM ℂ (-y)) x‖ ^ 2 =
      ∫ x, ‖x - y‖ ^ 2 * ‖f x‖ ^ 2 := by
  have hpt : ∀ x, ‖x‖ ^ 2 * ‖smulLeftCLM ℂ (fun t : V => (𝐞 ⟪t, -z⟫ : ℂ))
      (f.compSubConstCLM ℂ (-y)) x‖ ^ 2 = ‖(x + y) - y‖ ^ 2 * ‖f (x + y)‖ ^ 2 := by
    intro x
    rw [add_sub_cancel_right, norm_smulLeftCLM_fourierChar_compSubConstCLM_apply]
  rw [← integral_add_right_eq_self (fun u => ‖u - y‖ ^ 2 * ‖f u‖ ^ 2) y]
  exact integral_congr_ae (ae_of_all volume hpt)

/-- Translation and modulation move the frequency quadratic weight to `z`.
GAPS.md entry 2.4, Synopsis 2.4. -/
theorem integral_sq_freq_translate_modulate (f : 𝓢(V, ℂ)) (y z : V) :
    ∫ ξ, ‖ξ‖ ^ 2 * ‖𝓕 (smulLeftCLM ℂ (fun t : V => (𝐞 ⟪t, -z⟫ : ℂ))
        (f.compSubConstCLM ℂ (-y))) ξ‖ ^ 2 =
      ∫ ξ, ‖ξ - z‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2 := by
  have hpt : ∀ ξ, ‖ξ‖ ^ 2 * ‖𝓕 (smulLeftCLM ℂ (fun t : V => (𝐞 ⟪t, -z⟫ : ℂ))
      (f.compSubConstCLM ℂ (-y))) ξ‖ ^ 2 =
      ‖(ξ + z) - z‖ ^ 2 * ‖𝓕 f (ξ + z)‖ ^ 2 := by
    intro ξ
    rw [add_sub_cancel_right, norm_fourier_translate_modulate]
  rw [← integral_add_right_eq_self (fun η => ‖η - z‖ ^ 2 * ‖𝓕 f η‖ ^ 2) z]
  exact integral_congr_ae (ae_of_all volume hpt)

/-- **Heisenberg's uncertainty principle** (Synopsis 2.4; `GAPS.md` entry 2.4): for
`f ∈ 𝓢(V)`, `n = dim V ≥ 1` and `y, z ∈ V`,
`‖f‖₂² ≤ (4π/n) (∫ ‖x - y‖² |f|²)^{1/2} (∫ ‖ξ - z‖² |𝓕 f|²)^{1/2}`, stated in squared form.
Grafakos, *Classical Fourier Analysis*, Exercise 2.2.13, p. 118; Stein–Shakarchi, *Fourier
Analysis*, Theorem 4.1, p. 158. -/
theorem sq_integral_norm_sq_le [Nontrivial V] (f : 𝓢(V, ℂ)) (y z : V) :
    (∫ x, ‖f x‖ ^ 2) ^ 2 ≤ (4 * π / finrank ℝ V) ^ 2 *
      (∫ x, ‖x - y‖ ^ 2 * ‖f x‖ ^ 2) * (∫ ξ, ‖ξ - z‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2) := by
  set g := smulLeftCLM ℂ (fun t : V => (𝐞 ⟪t, -z⟫ : ℂ)) (f.compSubConstCLM ℂ (-y))
  have hzero := sq_integral_norm_sq_le_of_center_zero g
  rw [← integral_norm_sq_translate_modulate f y z,
    ← integral_sq_norm_translate_modulate f y z,
    ← integral_sq_freq_translate_modulate f y z]
  exact hzero

/-- **The equality case of Heisenberg's inequality** (Synopsis 2.4; `GAPS.md` entry 2.4): for
`f ∈ 𝓢(ℝ)`, equality `‖f‖₂⁴ = 16π² ∫ x²|f|² ∫ ξ²|𝓕 f|²` holds iff `f` is a Gaussian
`A e^{-Bx²}` with `B > 0`. The case `f = 0` is covered by `A = 0`.
Stein–Shakarchi, *Fourier Analysis*, Theorem 4.1, p. 158. -/
theorem sq_integral_norm_sq_eq_iff (f : 𝓢(ℝ, ℂ)) :
    (∫ x, ‖f x‖ ^ 2) ^ 2 = (4 * π) ^ 2 *
        (∫ x, x ^ 2 * ‖f x‖ ^ 2) * (∫ ξ, ξ ^ 2 * ‖𝓕 f ξ‖ ^ 2) ↔
      ∃ (A : ℂ) (B : ℝ), 0 < B ∧ ∀ x, f x = A * Real.exp (-(B * x ^ 2)) := by
  sorry

end Heisenberg

end SFIT.Fourier
