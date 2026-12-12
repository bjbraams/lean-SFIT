/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Hilbert.Basic
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import SFIT.Hilbert.Pairs
import SFIT.Hilbert.L2
import DLMF.AlgebraicAnalytic.Transforms.Hilbert
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Poisson and conjugate Poisson integrals

For `y > 0` let `P_y = cauchyPDFReal 0 y` and `Q_y = conjugatePoissonKernel y`. For
`f ∈ Lᵖ(ℝ)`, `1 ≤ p < ∞`, the Cauchy integral `F(z) = (i/π) ∫ f(t)/(z - t) dt` is holomorphic
in the upper half-plane and equals `P_y * f + i Q_y * f` at `z = x + iy`; the conjugate Poisson
integrals `Q_y * f` converge to `Hf` almost everywhere as `y → 0+` (synopsis 8.7).

The almost-everywhere convergence is imported from lean-DLMF
(`DLMF.AlgebraicAnalytic.ae_tendsto_conjugatePoisson_hilbertTransform`, whose kernel
`(t - x)/((t - x)² + y²)` is `-π Q_y(x - t)`).

## Main results

* `ae_tendsto_conjugatePoisson_hilbertTransform`, `differentiableOn_cauchyIntegral`,
  `cauchyIntegral_eq`, `hasHilbertTransformAt_cauchyPDFReal`,
  `fourier_conjugatePoissonKernel` (proved; GAPS entry 8.7).
* Admitted: `tendsto_eLpNorm_conjugatePoisson_sub_hilbertTruncated`,
  `integral_conjugatePoissonKernel_mul_eq` (8.7).

Sources: Grafakos, *Classical Fourier Analysis*, (5.1.16)–(5.1.19) and Theorem 5.1.5,
pp. 317–318, (5.1.31) and (5.1.36), pp. 323–324, and Exercise 5.1.8, p. 331.
-/

public section

open MeasureTheory Filter Set Complex
open scoped Real Topology ENNReal NNReal FourierTransform ComplexConjugate

namespace SFIT.Hilbert

/-- Synopsis 8.7: for complex-valued `f ∈ Lᵖ`, `1 ≤ p < ∞`, the conjugate Poisson integrals
`(Q_y * f)(x) = ∫ Q_y(x - t) f(t) dt` converge to `Hf(x)` as `y → 0+`, for almost every `x`.
GAPS entry 8.7; Grafakos, Theorem 5.1.12, p. 323, and (5.1.36), p. 324. -/
theorem ae_tendsto_conjugatePoisson_hilbertTransform {f : ℝ → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (hf : MemLp f p) :
    ∀ᵐ x, Tendsto (fun y => ∫ t, (conjugatePoissonKernel y (x - t) : ℂ) * f t) (𝓝[>] 0)
      (𝓝 (hilbertTransform f x)) := by
  filter_upwards [DLMF.AlgebraicAnalytic.ae_tendsto_conjugatePoisson_hilbertTransform hp hp' hf,
    DLMF.AlgebraicAnalytic.ae_tendsto_hilbertTruncated hp hp' hf] with x hx hx'
  rw [hilbertTransform_eq_neg_dlmf ⟨_, hasHilbertTransformAt_neg_dlmf hx'⟩]
  refine (Tendsto.neg hx).congr fun y => ?_
  rw [← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [conjugatePoissonKernel_def]
  push_cast
  ring

/-- GAPS entry 8.7: `z - t` stays off zero for real `t` when `z` is in the upper half-plane.
Synopsis 8.7. -/
private theorem sub_ofReal_ne_zero_of_im_pos {z : ℂ} (hz : 0 < z.im) (t : ℝ) : z - ↑t ≠ 0 := by
  intro h
  have him : (z - ↑t).im = 0 := by simpa using congrArg Complex.im h
  simp only [Complex.sub_im, ofReal_im, sub_zero] at him
  exact hz.ne' him

/-- GAPS and Synopsis 8.7: `|1 / (z - t)| = 1 / √((z.re - t)² + z.im²)`. -/
private theorem norm_inv_sub_ofReal (z : ℂ) (t : ℝ) :
    ‖(z - ↑t)⁻¹‖ = ((z.re - t) ^ 2 + z.im ^ 2).sqrt⁻¹ := by
  rw [norm_inv, Complex.norm_eq_sqrt_sq_add_sq, Complex.sub_re, Complex.ofReal_re,
    Complex.sub_im, Complex.ofReal_im, sub_zero]

/-- GAPS and Synopsis 8.7: the Cauchy kernel splits into the Poisson and conjugate Poisson kernels.
For `y > 0`, `(i/π) / (u + i y) = P_y(u) + i Q_y(u)`. -/
private theorem div_I_div_pi_eq_cauchyPDFReal_add_I_conjugatePoissonKernel
    {u : ℝ} {y : ℝ≥0} (hy : 0 < y) :
    (I / π) / ((u : ℂ) + (y : ℝ) * I) =
      (ProbabilityTheory.cauchyPDFReal 0 y u : ℂ) +
        I * (conjugatePoissonKernel (y : ℝ) u : ℂ) := by
  have hy0 : (y : ℝ) ≠ 0 := by exact_mod_cast hy.ne'
  have hden : (u : ℝ) ^ 2 + (y : ℝ) ^ 2 ≠ 0 := by positivity
  rw [ProbabilityTheory.cauchyPDFReal_def, conjugatePoissonKernel, sub_zero]
  have hz : (u : ℂ) + (y : ℝ) * I ≠ 0 := by
    intro h
    apply_fun Complex.im at h
    simp [hy0] at h
  have hconj : conj ((u : ℂ) + (y : ℝ) * I) = (u : ℂ) - (y : ℝ) * I := by
    refine Complex.ext ?_ ?_
    · simp [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
    · simp [Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
  have hmul : ((u : ℂ) + (y : ℝ) * I) * ((u : ℂ) - (y : ℝ) * I) =
      ((u ^ 2 + (y : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [← hconj, Complex.mul_conj, Complex.normSq_add_mul_I]
  have hdenC : ((u ^ 2 + (y : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden
  have hinv : ((u : ℂ) + (y : ℝ) * I)⁻¹ =
      ((u : ℂ) - (y : ℝ) * I) * ((u ^ 2 + (y : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ := by
    apply mul_left_cancel₀ hz
    rw [← mul_assoc, hmul, mul_inv_cancel₀ hdenC]
    exact mul_inv_cancel₀ hz
  have hnum : I * ((u : ℂ) - (y : ℝ) * I) = (y : ℝ) + I * (u : ℂ) := by
    rw [mul_sub, mul_left_comm I ((y : ℝ) : ℂ) I, Complex.I_mul_I, mul_neg_one, sub_neg_eq_add,
      add_comm]
  rw [div_eq_mul_inv, hinv, div_eq_mul_inv, mul_assoc,
    mul_left_comm ((π : ℂ)⁻¹) ((u : ℂ) - (y : ℝ) * I), ← mul_assoc, hnum, add_mul]
  push_cast
  rw [div_eq_mul_inv]
  ring_nf

/-- GAPS and Synopsis 8.7: scaling identity `(a² + y²)^(-q/2) = y^(-q) (1 + ((a/y)²))^(-q/2)`. -/
private theorem rpow_neg_sq_add_sq_eq_mul {x y t q : ℝ} (hy : 0 < y) :
    ((x - t) ^ 2 + y ^ 2) ^ (-q / 2) =
      (y ^ 2) ^ (-q / 2) * (1 + ‖(t - x) / y‖ ^ 2) ^ (-q / 2) := by
  have hbase : (x - t) ^ 2 + y ^ 2 = y ^ 2 * (1 + ((x - t) / y) ^ 2) := by
    field_simp [hy.ne']
    ring
  have hnorm : ((x - t) / y) ^ 2 = ‖(t - x) / y‖ ^ 2 := by
    rw [← neg_sub t x, neg_div, neg_sq, Real.norm_eq_abs, ← sq_abs]
  rw [hbase, Real.mul_rpow (sq_nonneg y) (by positivity : 0 ≤ 1 + ((x - t) / y) ^ 2), hnorm]

/-- GAPS and Synopsis 8.7: `t ↦ ((x - t)² + y²)^(-q/2)` is integrable for `q > 1` and `y > 0`. -/
private theorem integrable_rpow_neg_sq_add_sq {x y q : ℝ} (hy : 0 < y) (hq : 1 < q) :
    Integrable (fun t : ℝ => ((x - t) ^ 2 + y ^ 2) ^ (-q / 2)) := by
  have h0 : Integrable (fun s : ℝ => (1 + ‖s‖ ^ 2) ^ (-q / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (μ := volume)
      (by simpa [Module.finrank_self] using hq)
  have h1 : Integrable (fun t : ℝ => (1 + ‖t / y‖ ^ 2) ^ (-q / 2)) := h0.comp_div hy.ne'
  have h2 : Integrable (fun t : ℝ => (1 + ‖(t - x) / y‖ ^ 2) ^ (-q / 2)) :=
    h1.comp_add_right (-x)
  refine (h2.const_mul ((y ^ 2) ^ (-q / 2))).congr (Eventually.of_forall fun t => ?_)
  exact (rpow_neg_sq_add_sq_eq_mul (x := x) (y := y) (t := t) (q := q) hy).symm

/-- GAPS entry 8.7: `t ↦ 1/√((x - t)² + y²)` lies in the Hölder conjugate of `Lᵖ`, `1 ≤ p < ∞`.
Synopsis 8.7. -/
private theorem memLp_inv_sqrt_sq_add_sq {x y : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hy : 0 < y) :
    MemLp (fun t : ℝ => ((x - t) ^ 2 + y ^ 2).sqrt⁻¹) (ENNReal.conjExponent p) := by
  by_cases hp1 : p = 1
  · subst hp1
    have hC : ∀ t, ‖((x - t) ^ 2 + y ^ 2).sqrt⁻¹‖ ≤ y⁻¹ := by
      intro t
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
      have hs : 0 < ((x - t) ^ 2 + y ^ 2).sqrt := by positivity
      rw [inv_le_inv₀ hs hy]
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (x - t)])
    have hcont : Continuous fun t : ℝ => ((x - t) ^ 2 + y ^ 2).sqrt⁻¹ :=
      Continuous.inv₀ (Continuous.sqrt (by fun_prop)) fun t =>
        (Real.sqrt_pos.2 (by positivity)).ne'
    rw [ENNReal.conjExponent, tsub_self, ENNReal.inv_zero, add_top]
    exact memLp_top_of_bound hcont.aestronglyMeasurable y⁻¹ (Eventually.of_forall hC)
  · have : ENNReal.HolderConjugate p (ENNReal.conjExponent p) :=
      ENNReal.HolderConjugate.conjExponent hp
    have hp1' : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
    have hq_ne_top : ENNReal.conjExponent p ≠ ∞ := by
      intro h
      exact hp1'.ne'
        ((ENNReal.HolderConjugate.eq_top_iff_eq_one (ENNReal.conjExponent p) p).1 h)
    have hq_gt : 1 < ENNReal.conjExponent p :=
      (ENNReal.HolderConjugate.lt_top_iff_one_lt p (ENNReal.conjExponent p)).mp
        (lt_top_iff_ne_top.mpr hp')
    have hq_real : 1 < (ENNReal.conjExponent p).toReal := by
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_lt_toReal (by simp) hq_ne_top).2 hq_gt
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ => ((x - t) ^ 2 + y ^ 2).sqrt⁻¹) volume := by
      apply Continuous.aestronglyMeasurable
      exact Continuous.inv₀ (Continuous.sqrt (by fun_prop)) fun t =>
        (Real.sqrt_pos.2 (by positivity)).ne'
    rw [← integrable_norm_rpow_iff hmeas
      (ENNReal.HolderConjugate.ne_zero (ENNReal.conjExponent p) p) hq_ne_top]
    refine (integrable_rpow_neg_sq_add_sq (x := x) hy hq_real).congr
      (Eventually.of_forall fun t => ?_)
    dsimp
    have ha : 0 ≤ (x - t) ^ 2 + y ^ 2 := by positivity
    rw [abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), Real.sqrt_eq_rpow,
      ← Real.rpow_neg ha (1 / 2),
      ← Real.rpow_mul ha (-(1 / 2)) (ENNReal.conjExponent p).toReal]
    congr 1
    ring

/-- GAPS and Synopsis 8.7: `|f|` times the Cauchy kernel `1/√((x - t)² + y²)` is integrable. -/
private theorem integrable_abs_mul_inv_sqrt_sq_add_sq {f : ℝ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (hf : MemLp f p) {x y : ℝ} (hy : 0 < y) :
    Integrable (fun t => |f t| * ((x - t) ^ 2 + y ^ 2).sqrt⁻¹) := by
  have : ENNReal.HolderConjugate p (ENNReal.conjExponent p) :=
    ENNReal.HolderConjugate.conjExponent hp
  have hint := hf.integrable_mul (memLp_inv_sqrt_sq_add_sq hp hp' hy (x := x))
  refine hint.norm.congr (Eventually.of_forall fun t => ?_)
  simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]

/-- GAPS entry 8.7: for `f ∈ Lᵖ`, `1 ≤ p < ∞`, and `Im z > 0`, `t ↦ f(t)/(z - t)` is integrable.
Synopsis 8.7. -/
private theorem integrable_div_sub_of_memLp {f : ℝ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hf : MemLp f p) {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun t : ℝ => (f t : ℂ) / (z - ↑t)) := by
  have hint := integrable_abs_mul_inv_sqrt_sq_add_sq hp hp' hf (x := z.re) hz
  refine hint.mono' ?_ (Eventually.of_forall fun t => ?_)
  · have hcont : Continuous (fun t : ℝ => (z - ↑t)⁻¹) :=
      Continuous.inv₀ (by fun_prop) fun t => sub_ofReal_ne_zero_of_im_pos hz t
    exact ((hf.ofReal (K := ℂ)).aestronglyMeasurable.mul
      hcont.aestronglyMeasurable).congr (Eventually.of_forall fun t =>
        (div_eq_mul_inv (f t : ℂ) (z - ↑t)).symm)
  · apply le_of_eq
    rw [div_eq_mul_inv, norm_mul, norm_inv_sub_ofReal, Complex.norm_real, Real.norm_eq_abs]

/-- GAPS and Synopsis 8.7: the Poisson kernel is at most `π⁻¹` times `1/√(u² + y²)`. -/
private theorem cauchyPDFReal_le_pi_inv_mul_inv_sqrt {y : ℝ≥0} (hy : 0 < y) (u : ℝ) :
    ProbabilityTheory.cauchyPDFReal 0 y u ≤
      π⁻¹ * ((u ^ 2 + (y : ℝ) ^ 2).sqrt⁻¹) := by
  have hy0 : 0 < (y : ℝ) := by exact_mod_cast hy
  have hs : 0 < (u ^ 2 + (y : ℝ) ^ 2).sqrt := by positivity
  rw [ProbabilityTheory.cauchyPDFReal_def, sub_zero]
  have hyk : (y : ℝ) ≤ (u ^ 2 + (y : ℝ) ^ 2).sqrt :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg u])
  have hsq : ((u ^ 2 + (y : ℝ) ^ 2).sqrt⁻¹) ^ 2 = (u ^ 2 + (y : ℝ) ^ 2)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  rw [← hsq]
  have hk : 0 ≤ ((u ^ 2 + (y : ℝ) ^ 2).sqrt⁻¹) := by positivity
  have hmul : (y : ℝ) * ((u ^ 2 + (y : ℝ) ^ 2).sqrt⁻¹) ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one₀ hs).2 hyk
  calc
    π⁻¹ * (y : ℝ) * (((u ^ 2 + (y : ℝ) ^ 2).sqrt⁻¹) ^ 2)
        = π⁻¹ * (((y : ℝ) * ((u ^ 2 + (y : ℝ) ^ 2).sqrt⁻¹)) *
            ((u ^ 2 + (y : ℝ) ^ 2).sqrt⁻¹)) := by ring
    _ ≤ π⁻¹ * (1 * ((u ^ 2 + (y : ℝ) ^ 2).sqrt⁻¹)) := by gcongr
    _ = π⁻¹ * ((u ^ 2 + (y : ℝ) ^ 2).sqrt⁻¹) := by ring

/-- GAPS and Synopsis 8.7: the conjugate Poisson kernel is at most `π⁻¹` times `1/√(u² + y²)`. -/
private theorem abs_conjugatePoissonKernel_le_pi_inv_mul_inv_sqrt (y u : ℝ) :
    |conjugatePoissonKernel y u| ≤ π⁻¹ * ((u ^ 2 + y ^ 2).sqrt⁻¹) := by
  rcases eq_or_ne (u ^ 2 + y ^ 2) 0 with h0 | h0
  · have hu : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg y, h0]
    have hy : y = 0 := by nlinarith [sq_nonneg u, sq_nonneg y, h0]
    simp [hu, hy]
  · have hpos : 0 < u ^ 2 + y ^ 2 :=
      lt_of_le_of_ne (add_nonneg (sq_nonneg u) (sq_nonneg y)) (Ne.symm h0)
    have hs : 0 < (u ^ 2 + y ^ 2).sqrt := Real.sqrt_pos.2 hpos
    rw [conjugatePoissonKernel, abs_mul, abs_of_pos (inv_pos.2 Real.pi_pos), abs_div,
      abs_of_pos hpos]
    have hyk : |u| * (u ^ 2 + y ^ 2).sqrt⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one₀ hs]
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg y, sq_abs u])
    have hsq : ((u ^ 2 + y ^ 2).sqrt⁻¹) ^ 2 = (u ^ 2 + y ^ 2)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hpos.le]
    calc
      π⁻¹ * (|u| / (u ^ 2 + y ^ 2))
          = π⁻¹ * (|u| * ((u ^ 2 + y ^ 2).sqrt⁻¹) ^ 2) := by rw [hsq, div_eq_mul_inv]
      _ = π⁻¹ * ((|u| * (u ^ 2 + y ^ 2).sqrt⁻¹) * (u ^ 2 + y ^ 2).sqrt⁻¹) := by ring
      _ ≤ π⁻¹ * (1 * (u ^ 2 + y ^ 2).sqrt⁻¹) := by gcongr
      _ = π⁻¹ * (u ^ 2 + y ^ 2).sqrt⁻¹ := by ring

/-- GAPS entry 8.7: `t ↦ P_y(x - t) f(t)` is integrable for `f ∈ Lᵖ`, `1 ≤ p < ∞`, and `y > 0`.
Synopsis 8.7. -/
private theorem integrable_cauchyPDFReal_mul {f : ℝ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hf : MemLp f p) {y : ℝ≥0} (hy : 0 < y) (x : ℝ) :
    Integrable (fun t => ProbabilityTheory.cauchyPDFReal 0 y (x - t) * f t) := by
  have hint := integrable_abs_mul_inv_sqrt_sq_add_sq hp hp' hf (x := x) (y := (y : ℝ))
    (by exact_mod_cast hy)
  refine (hint.const_mul π⁻¹).mono' ?_ (Eventually.of_forall fun t => ?_)
  · have hform : ∀ t, ProbabilityTheory.cauchyPDFReal 0 y (x - t) =
        π⁻¹ * (y : ℝ) * ((x - t) ^ 2 + (y : ℝ) ^ 2)⁻¹ := by
      intro t
      rw [ProbabilityTheory.cauchyPDFReal_def, sub_zero]
    have hden : Continuous fun t : ℝ => (x - t) ^ 2 + (y : ℝ) ^ 2 :=
      ((continuous_const.sub continuous_id).pow 2).add continuous_const
    have hcont : Continuous fun t : ℝ =>
        π⁻¹ * (y : ℝ) * ((x - t) ^ 2 + (y : ℝ) ^ 2)⁻¹ := by
      refine continuous_const.mul (hden.inv₀ fun t => ?_)
      positivity
    exact (hcont.aestronglyMeasurable.congr (Eventually.of_forall fun t => (hform t).symm)).mul
      hf.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul,
      abs_of_pos (ProbabilityTheory.cauchyPDF_pos 0 hy.ne' (x - t))]
    calc
      ProbabilityTheory.cauchyPDFReal 0 y (x - t) * |f t|
          ≤ (π⁻¹ * (((x - t) ^ 2 + (y : ℝ) ^ 2).sqrt⁻¹)) * |f t| := by
            gcongr
            exact cauchyPDFReal_le_pi_inv_mul_inv_sqrt hy (x - t)
      _ = π⁻¹ * (|f t| * (((x - t) ^ 2 + (y : ℝ) ^ 2).sqrt⁻¹)) := by ring

/-- GAPS entry 8.7: `t ↦ Q_y(x - t) f(t)` is integrable for `f ∈ Lᵖ`, `1 ≤ p < ∞`, and `y > 0`.
Synopsis 8.7. -/
private theorem integrable_conjugatePoissonKernel_mul {f : ℝ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (hf : MemLp f p) {y : ℝ≥0} (hy : 0 < y) (x : ℝ) :
    Integrable (fun t => conjugatePoissonKernel (y : ℝ) (x - t) * f t) := by
  have hy0 : 0 < (y : ℝ) := by exact_mod_cast hy
  have hint := integrable_abs_mul_inv_sqrt_sq_add_sq hp hp' hf (x := x) hy0
  refine (hint.const_mul π⁻¹).mono' ?_ (Eventually.of_forall fun t => ?_)
  · have hcont : Continuous fun t : ℝ => conjugatePoissonKernel (y : ℝ) (x - t) := by
      refine continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun t => ?_)
      positivity
    exact (hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  · rw [Real.norm_eq_abs, abs_mul]
    calc
      |conjugatePoissonKernel (y : ℝ) (x - t)| * |f t|
          ≤ (π⁻¹ * (((x - t) ^ 2 + (y : ℝ) ^ 2).sqrt⁻¹)) * |f t| := by
            gcongr
            exact abs_conjugatePoissonKernel_le_pi_inv_mul_inv_sqrt (y : ℝ) (x - t)
      _ = π⁻¹ * (|f t| * (((x - t) ^ 2 + (y : ℝ) ^ 2).sqrt⁻¹)) := by ring

/-- GAPS and Synopsis 8.7: multiplying the split Cauchy kernel by a real value `c`. -/
private theorem mul_div_I_pi_sub_ofReal {c x : ℝ} {y : ℝ≥0} (hy : 0 < y) (t : ℝ) :
    (I / π) * ((c : ℂ) / (↑x + (y : ℝ) * I - ↑t)) =
      ((ProbabilityTheory.cauchyPDFReal 0 y (x - t) * c : ℝ) : ℂ) +
        I * ((conjugatePoissonKernel (y : ℝ) (x - t) * c : ℝ) : ℂ) := by
  have hw : ↑x + (y : ℝ) * I - ↑t = ↑(x - t) + (y : ℝ) * I := by
    push_cast
    ring
  rw [hw, div_eq_mul_inv (c : ℂ), mul_left_comm, ← div_eq_mul_inv,
    div_I_div_pi_eq_cauchyPDFReal_add_I_conjugatePoissonKernel hy, mul_add]
  push_cast
  ring_nf

/-- GAPS and Synopsis 8.7: the closed ball of radius `z₀.im / 2` lies in the upper half-plane. -/
private theorem im_pos_of_mem_closedBall_half_im {z₀ z : ℂ} (hz₀ : 0 < z₀.im)
    (hz : z ∈ Metric.closedBall z₀ (z₀.im / 2)) : 0 < z.im := by
  have hball : ‖z - z₀‖ ≤ z₀.im / 2 := mem_closedBall_iff_norm.mp hz
  have him : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
    simpa [Complex.sub_im] using abs_im_le_norm (z - z₀)
  have habs : |z.im - z₀.im| ≤ z₀.im / 2 := him.trans hball
  rw [abs_le] at habs
  linarith

/-- GAPS entry 8.7: on that ball, `‖(z - t)⁻²‖` is bounded by a multiple of the Cauchy kernel.
Synopsis 8.7. -/
private theorem norm_inv_sq_sub_ofReal_le {z₀ z : ℂ} (hz₀ : 0 < z₀.im)
    (hz : z ∈ Metric.closedBall z₀ (z₀.im / 2)) (t : ℝ) :
    ‖((z - ↑t) ^ 2)⁻¹‖ ≤
      (4 / z₀.im) * ((z₀.re - t) ^ 2 + z₀.im ^ 2).sqrt⁻¹ := by
  have hball : ‖z - z₀‖ ≤ z₀.im / 2 := mem_closedBall_iff_norm.mp hz
  have hρ : z₀.im ≤ ‖z₀ - ↑t‖ := by
    simpa [Complex.sub_im, abs_of_pos hz₀] using abs_im_le_norm (z₀ - ↑t)
  have hge : ‖z₀ - ↑t‖ / 2 ≤ ‖z - ↑t‖ := by
    have htri : ‖z₀ - ↑t‖ ≤ ‖z - z₀‖ + ‖z - ↑t‖ := by
      calc
        ‖z₀ - ↑t‖ = ‖(z₀ - z) + (z - ↑t)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖z₀ - z‖ + ‖z - ↑t‖ := norm_add_le _ _
        _ = ‖z - z₀‖ + ‖z - ↑t‖ := by rw [norm_sub_rev]
    linarith
  have hinv : ‖z - ↑t‖⁻¹ ≤ 2 * ‖z₀ - ↑t‖⁻¹ := by
    have hhalf : 0 < ‖z₀ - ↑t‖ / 2 := by linarith
    calc
      ‖z - ↑t‖⁻¹ ≤ (‖z₀ - ↑t‖ / 2)⁻¹ := inv_anti₀ hhalf hge
      _ = 2 * ‖z₀ - ↑t‖⁻¹ := by rw [inv_div, div_eq_mul_inv]
  have hsq : ‖z - ↑t‖⁻¹ ^ 2 ≤ (2 * ‖z₀ - ↑t‖⁻¹) ^ 2 := by
    simpa [sq] using mul_self_le_mul_self (inv_nonneg.2 (norm_nonneg _)) hinv
  calc
    ‖((z - ↑t) ^ 2)⁻¹‖ = ‖z - ↑t‖⁻¹ ^ 2 := by rw [norm_inv, norm_pow, ← inv_pow]
    _ ≤ (2 * ‖z₀ - ↑t‖⁻¹) ^ 2 := hsq
    _ = 4 * (‖z₀ - ↑t‖⁻¹ * ‖z₀ - ↑t‖⁻¹) := by ring
    _ ≤ 4 * (‖z₀ - ↑t‖⁻¹ * z₀.im⁻¹) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hz₀ hρ) (inv_nonneg.2 (norm_nonneg _))
    _ = (4 / z₀.im) * ‖z₀ - ↑t‖⁻¹ := by ring
    _ = (4 / z₀.im) * ((z₀.re - t) ^ 2 + z₀.im ^ 2).sqrt⁻¹ := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
        Complex.ofReal_im, sub_zero]

/-- GAPS and Synopsis 8.7: derivative of `w ↦ c / (w - t)` in the upper half-plane. -/
private theorem hasDerivAt_const_div_sub_ofReal {c : ℂ} {t : ℝ} {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun w : ℂ => c / (w - ↑t)) (c * -((z - ↑t) ^ 2)⁻¹) z := by
  have hne : z - ↑t ≠ 0 := sub_ofReal_ne_zero_of_im_pos hz t
  have hsub : HasDerivAt (fun w : ℂ => w - ↑t) (1 : ℂ) z := (hasDerivAt_id z).sub_const ↑t
  have hinv := hsub.inv hne
  refine ((hinv.congr_deriv ?_).const_mul c).congr_of_eventuallyEq ?_
  · rw [neg_div, div_eq_mul_inv, one_mul]
  · exact Eventually.of_forall fun _ => div_eq_mul_inv _ _

/-- GAPS entry 8.7: `z ↦ ∫ f(t)/(z - t) dt` is complex-differentiable in the upper half-plane.
Synopsis 8.7. -/
private theorem differentiableAt_integral_div_sub {f : ℝ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (hf : MemLp f p) {z₀ : ℂ} (hz₀ : 0 < z₀.im) :
    DifferentiableAt ℂ (fun z : ℂ => ∫ t : ℝ, (f t : ℂ) / (z - ↑t)) z₀ := by
  have hr : 0 < z₀.im / 2 := by positivity
  let s : Set ℂ := Metric.closedBall z₀ (z₀.im / 2)
  have hs : s ∈ 𝓝 z₀ := Metric.closedBall_mem_nhds z₀ hr
  let k : ℝ → ℝ := fun t => ((z₀.re - t) ^ 2 + z₀.im ^ 2).sqrt⁻¹
  have hint : Integrable (fun t => |f t| * k t) :=
    integrable_abs_mul_inv_sqrt_sq_add_sq hp hp' hf (x := z₀.re) hz₀
  let bound : ℝ → ℝ := fun t => (4 / z₀.im) * |f t| * k t
  have hbound : Integrable bound := by simpa [bound, mul_assoc] using hint.const_mul (4 / z₀.im)
  let F' : ℂ → ℝ → ℂ →L[ℂ] ℂ := fun z t =>
    ContinuousLinearMap.toSpanSingleton ℂ ((f t : ℂ) * -((z - ↑t) ^ 2)⁻¹)
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := F') (bound := bound) (s := s) hs
    ?_ ?_ ?_ ?_ hbound ?_).differentiableAt
  · filter_upwards [hs] with z hz
    have hz_im : 0 < z.im := im_pos_of_mem_closedBall_half_im hz₀ hz
    have hcont : Continuous fun t : ℝ => (z - ↑t)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun t => sub_ofReal_ne_zero_of_im_pos hz_im t
    exact ((hf.ofReal (K := ℂ)).aestronglyMeasurable.mul hcont.aestronglyMeasurable).congr
      (Eventually.of_forall fun t => (div_eq_mul_inv (f t : ℂ) (z - ↑t)).symm)
  · exact integrable_div_sub_of_memLp hp hp' hf hz₀
  · have hcont : Continuous fun t : ℝ => -((z₀ - ↑t) ^ 2)⁻¹ := by
      refine Continuous.neg (Continuous.inv₀ ?_ fun t => ?_)
      · fun_prop
      · exact pow_ne_zero 2 (sub_ofReal_ne_zero_of_im_pos hz₀ t)
    exact (ContinuousLinearMap.toSpanSingletonLIE ℂ ℂ).continuous.comp_aestronglyMeasurable
      ((hf.ofReal (K := ℂ)).aestronglyMeasurable.mul hcont.aestronglyMeasurable)
  · refine Eventually.of_forall fun t z hz => ?_
    rw [ContinuousLinearMap.norm_toSpanSingleton, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_eq_abs]
    calc
      |f t| * ‖((z - ↑t) ^ 2)⁻¹‖ ≤ |f t| * ((4 / z₀.im) * k t) :=
        mul_le_mul_of_nonneg_left (norm_inv_sq_sub_ofReal_le hz₀ hz t) (abs_nonneg _)
      _ = bound t := by
        dsimp only [bound]
        ring
  · refine Eventually.of_forall fun t z hz => ?_
    exact (hasDerivAt_const_div_sub_ofReal (c := (f t : ℂ))
      (im_pos_of_mem_closedBall_half_im hz₀ hz)).hasFDerivAt

/-- Synopsis 8.7: for real `f ∈ Lᵖ`, `1 ≤ p < ∞`, the Cauchy integral
`F(z) = (i/π) ∫ f(t)/(z - t) dt` is holomorphic in the upper half-plane. GAPS entry 8.7;
Grafakos, (5.1.16), p. 317. -/
theorem differentiableOn_cauchyIntegral {f : ℝ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hf : MemLp f p) :
    DifferentiableOn ℂ (fun z : ℂ => (I / π) * ∫ t : ℝ, (f t : ℂ) / (z - t)) {z | 0 < z.im} := by
  refine DifferentiableOn.const_mul ?_ (I / π)
  intro z₀ hz₀
  exact (differentiableAt_integral_div_sub hp hp' hf hz₀).differentiableWithinAt

/-- Synopsis 8.7: for real `f ∈ Lᵖ`, `1 ≤ p < ∞`, and `y > 0`, the Cauchy integral at
`z = x + iy` is `(P_y * f)(x) + i (Q_y * f)(x)`. GAPS entry 8.7; Grafakos, (5.1.16)–(5.1.19),
p. 317. -/
theorem cauchyIntegral_eq {f : ℝ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) (hf : MemLp f p)
    {y : ℝ≥0} (hy : 0 < y) (x : ℝ) :
    (I / π) * ∫ t : ℝ, (f t : ℂ) / ((x + y * I) - t) =
      ((∫ t, ProbabilityTheory.cauchyPDFReal 0 y (x - t) * f t : ℝ) : ℂ) +
        I * ((∫ t, conjugatePoissonKernel y (x - t) * f t : ℝ) : ℂ) := by
  have hP := integrable_cauchyPDFReal_mul hp hp' hf hy x
  have hQ := integrable_conjugatePoissonKernel_mul hp hp' hf hy x
  have hPc : Integrable (fun t =>
      Complex.ofReal (ProbabilityTheory.cauchyPDFReal 0 y (x - t) * f t)) :=
    hP.ofReal (𝕜 := ℂ)
  have hIc : Integrable (fun t =>
      I * Complex.ofReal (conjugatePoissonKernel (y : ℝ) (x - t) * f t)) :=
    (hQ.ofReal (𝕜 := ℂ)).const_mul I
  have hpt : ∀ t, (I / π) * ((f t : ℂ) / (↑x + (y : ℝ) * I - ↑t)) =
      Complex.ofReal (ProbabilityTheory.cauchyPDFReal 0 y (x - t) * f t) +
        I * Complex.ofReal (conjugatePoissonKernel (y : ℝ) (x - t) * f t) :=
    fun t => mul_div_I_pi_sub_ofReal hy t
  rw [← integral_const_mul, integral_congr_ae (Eventually.of_forall hpt), integral_add hPc hIc,
    integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]

/-- Synopsis 8.7: for real `f ∈ Lᵖ`, `1 ≤ p < ∞`, the difference between the conjugate Poisson
integral `Q_y * f` and the truncation `H^{(y)} f` tends to `0` in `Lᵖ` as `y → 0+`. GAPS entry
8.7; Grafakos, (5.1.31), p. 323. -/
theorem tendsto_eLpNorm_conjugatePoisson_sub_hilbertTruncated {f : ℝ → ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≠ ∞) (hf : MemLp f p) :
    Tendsto (fun y => eLpNorm (fun x => (∫ t, conjugatePoissonKernel y (x - t) * f t) -
      hilbertTruncated f y x) p) (𝓝[>] 0) (𝓝 0) := by
  sorry

/-- Synopsis 8.7: the conjugate Poisson kernel is the Hilbert transform of the Poisson kernel:
for `y > 0` the principal value of `P_y` exists at every `x` and equals `Q_y(x)`. GAPS entry
8.7; Grafakos, (5.1.18), p. 317. -/
theorem hasHilbertTransformAt_cauchyPDFReal {y : ℝ≥0} (hy : 0 < y) (x : ℝ) :
    HasHilbertTransformAt (fun t => ProbabilityTheory.cauchyPDFReal 0 y t)
      (conjugatePoissonKernel y x) x := by
  have hb : 0 < (y : ℝ) := by exact_mod_cast hy
  have h :=
    (hasHilbertTransformAt_div_sq_add_sq hb x).const_smul (π⁻¹ : ℝ)
  have hfun : (fun t => ProbabilityTheory.cauchyPDFReal 0 y t) =
      π⁻¹ • fun t : ℝ => (y : ℝ) / ((y : ℝ) ^ 2 + t ^ 2) := by
    ext t
    rw [ProbabilityTheory.cauchyPDFReal_def, sub_zero, Pi.smul_apply, smul_eq_mul,
      div_eq_mul_inv, ← mul_assoc, add_comm (t ^ 2) ((y : ℝ) ^ 2)]
  have hval : conjugatePoissonKernel y x =
      π⁻¹ • (x / ((y : ℝ) ^ 2 + x ^ 2)) := by
    rw [conjugatePoissonKernel_def, smul_eq_mul, add_comm (x ^ 2) ((y : ℝ) ^ 2)]
  rw [hfun, hval]
  exact h

/-- GAPS entry 8.7: coercing a real principal value to `ℂ` preserves it. Synopsis 8.7. -/
private theorem hasHilbertTransformAt_complex_of_real {f : ℝ → ℝ} {L x : ℝ}
    (h : HasHilbertTransformAt f L x) :
    HasHilbertTransformAt (fun t => (f t : ℂ)) (L : ℂ) x := by
  rw [HasHilbertTransformAt]
  refine (tendsto_ofReal_iff.mpr ?_).congr fun ε => (hilbertTruncated_ofReal f ε x).symm
  simpa [HasHilbertTransformAt] using h

/-- GAPS entry 8.7: the Hilbert transform of the Poisson kernel `P_y` is the conjugate Poisson
kernel `Q_y` at every real point. Synopsis 8.7. -/
private theorem hilbertTransform_cauchyPDFReal_eq {y : ℝ} (hy : 0 < y) (x : ℝ) :
    hilbertTransform (fun t => (ProbabilityTheory.cauchyPDFReal 0 ⟨y, hy.le⟩ t : ℂ)) x =
      (conjugatePoissonKernel y x : ℂ) := by
  have hy0 : 0 < (⟨y, hy.le⟩ : ℝ≥0) := NNReal.coe_pos.mp hy
  exact (hasHilbertTransformAt_complex_of_real
    (hasHilbertTransformAt_cauchyPDFReal hy0 x)).hilbertTransform_eq

/-- GAPS entry 8.7: the Fourier integral of the Poisson kernel `P_y` is the two-sided exponential
`ξ ↦ exp(-(2 π y |ξ|))`. Synopsis 8.7. -/
private theorem fourier_cauchyPDFReal_eq_exp_neg {y : ℝ} (hy : 0 < y) (ξ : ℝ) :
    𝓕 (fun x : ℝ => (ProbabilityTheory.cauchyPDFReal 0 ⟨y, hy.le⟩ x : ℂ)) ξ =
      cexp (-(2 * π * y * |ξ|)) := by
  let γ : ℝ≥0 := ⟨y, hy.le⟩
  have hγ : γ ≠ 0 := by
    intro h
    exact hy.ne' (congrArg Subtype.val h)
  let e : ℝ → ℂ := fun x => (Real.exp (-(2 * Real.pi * γ * |x|)) : ℂ)
  have hcont : Continuous e := by fun_prop
  have ha : 0 < 2 * Real.pi * (γ : ℝ) := by positivity
  have hint : Integrable e := by
    refine ((TauCeti.integrable_exp_neg_mul_abs ha).ofReal (𝕜 := ℂ)).congr
      (Eventually.of_forall fun x => ?_)
    simp only [e]
    congr 1
  have hFf : 𝓕 e = fun x => (ProbabilityTheory.cauchyPDFReal 0 γ x : ℂ) :=
    funext (TauCeti.Probability.fourier_exp_neg_mul_abs_eq_cauchyPDFReal_zero_loc hγ)
  have hintF : Integrable (𝓕 e) := by
    rw [hFf]
    exact (ProbabilityTheory.integrable_cauchyPDFReal (0 : ℝ)).ofReal (𝕜 := ℂ)
  have hinv := hcont.fourierInv_fourier_eq hint hintF
  have hneg : 𝓕 (𝓕 e) ξ = e (-ξ) := by
    calc
      𝓕 (𝓕 e) ξ = 𝓕⁻ (𝓕 e) (-ξ) := by
        simpa [neg_neg] using (Real.fourierInv_eq_fourier_neg (𝓕 e) (-ξ)).symm
      _ = e (-ξ) := by simp [hinv]
  rw [hFf.symm, hneg]
  simp only [e, abs_neg, Complex.ofReal_exp]
  congr 1
  have hcoe : (γ : ℝ) = y := rfl
  rw [hcoe]
  push_cast
  ring

/-- GAPS entry 8.7: the Poisson kernel lies in `L²`, and its `L²` Fourier transform is the
two-sided exponential. Synopsis 8.7. -/
private theorem fourier_cauchyPDFReal_toLp {y : ℝ} (hy : 0 < y) :
    ∃ h : MemLp (fun x => (ProbabilityTheory.cauchyPDFReal 0 ⟨y, hy.le⟩ x : ℂ)) 2,
      ⇑(𝓕 (h.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
        fun ξ => cexp (-(2 * π * y * |ξ|)) := by
  let γ : ℝ≥0 := ⟨y, hy.le⟩
  have hγ : γ ≠ 0 := by
    intro h
    exact hy.ne' (congrArg Subtype.val h)
  let e : ℝ → ℂ := fun x => (Real.exp (-(2 * Real.pi * γ * |x|)) : ℂ)
  have ha : 0 < 2 * Real.pi * (γ : ℝ) := by positivity
  have hint : Integrable e := by
    refine ((TauCeti.integrable_exp_neg_mul_abs ha).ofReal (𝕜 := ℂ)).congr
      (Eventually.of_forall fun x => ?_)
    simp only [e]
    congr 1
  have he2 : MemLp e 2 := by
    refine ((TauCeti.memLp_exp_neg_mul_abs ha 2).ofReal (K := ℂ)).ae_eq
      (Eventually.of_forall fun x => ?_)
    simp only [e]
    congr 1
  have hF : 𝓕 e = fun x => (ProbabilityTheory.cauchyPDFReal 0 γ x : ℂ) :=
    funext (TauCeti.Probability.fourier_exp_neg_mul_abs_eq_cauchyPDFReal_zero_loc hγ)
  have h2 : MemLp (fun x => (ProbabilityTheory.cauchyPDFReal 0 γ x : ℂ)) 2 := by
    simpa [hF] using hint.memLp_fourier_two he2
  have hintP : Integrable (fun x => (ProbabilityTheory.cauchyPDFReal 0 γ x : ℂ)) :=
    (ProbabilityTheory.integrable_cauchyPDFReal (0 : ℝ)).ofReal (𝕜 := ℂ)
  refine ⟨h2, ?_⟩
  filter_upwards [hintP.coeFn_fourier_toLp h2] with ξ hξ
  rw [hξ, fourier_cauchyPDFReal_eq_exp_neg hy]

/-- Synopsis 8.7: for `y > 0`, `Q_y ∈ L²` and its (`L²`) Fourier transform is
`ξ ↦ -i sgn(ξ) e^{-2πy|ξ|}`. GAPS entry 8.7; Grafakos, (5.1.19), p. 318. -/
theorem fourier_conjugatePoissonKernel {y : ℝ} (hy : 0 < y) :
    ∃ h : MemLp (fun x => (conjugatePoissonKernel y x : ℂ)) 2,
      ⇑(𝓕 (h.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
        fun ξ => -I * Real.sign ξ * cexp (-(2 * π * y * |ξ|)) := by
  obtain ⟨hP, hFP⟩ := fourier_cauchyPDFReal_toLp hy
  let p : ℝ → ℂ := fun t => (ProbabilityTheory.cauchyPDFReal 0 ⟨y, hy.le⟩ t : ℂ)
  let q : ℝ → ℂ := fun x => (conjugatePoissonKernel y x : ℂ)
  have hpoint : hilbertTransform p = q := funext (hilbertTransform_cauchyPDFReal_eq hy)
  have hQ : MemLp q 2 :=
    (memLp_hilbertTransform_two hP).ae_eq (EventuallyEq.of_eq hpoint)
  refine ⟨hQ, ?_⟩
  have hHT : (memLp_hilbertTransform_two hP).toLp (hilbertTransform p) =
      TauCeti.rieszTransform ℂ (1 : ℝ) (hP.toLp p) := by
    refine Lp.ext ?_
    filter_upwards [(memLp_hilbertTransform_two hP).coeFn_toLp,
      hilbertTransform_ae_eq_rieszTransform hP] with x hx₁ hx₂
    rw [hx₁, hx₂]
  rw [MemLp.toLp_congr hQ (memLp_hilbertTransform_two hP) (EventuallyEq.of_eq hpoint.symm),
    hHT, TauCeti.fourier_rieszTransform]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (TauCeti.rieszSymbolLp (1 : ℝ))
      (𝓕 (hP.toLp p)), TauCeti.coeFn_rieszSymbolLp (1 : ℝ), hFP] with ξ hmul hsym hF
  rw [hmul, Pi.smul_apply', hsym, hF, TauCeti.rieszSymbol_real, smul_eq_mul]
  simp only [one_mul]

/-- Synopsis 8.7: for complex-valued `f ∈ Lᵖ`, `1 < p < ∞`, and `y > 0`,
`f * Q_y = (Hf) * P_y`. GAPS entry 8.7; Grafakos, Exercise 5.1.8, p. 331. -/
theorem integral_conjugatePoissonKernel_mul_eq {f : ℝ → ℂ} {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p ≠ ∞) (hf : MemLp f p) {y : ℝ≥0} (hy : 0 < y) (x : ℝ) :
    ∫ t, (conjugatePoissonKernel y (x - t) : ℂ) * f t =
      ∫ t, (ProbabilityTheory.cauchyPDFReal 0 y (x - t) : ℂ) * hilbertTransform f t := by
  sorry

end SFIT.Hilbert
