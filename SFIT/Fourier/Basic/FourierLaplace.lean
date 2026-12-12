/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# The Fourier–Laplace transform

The phase is complex linear in frequency. The transform agrees with the Fourier transform
on real frequencies by `fourierLaplace_apply_coe`. We bound the phase for use in differentiating
the integral. Synopsis 2.7, GAPS.md entry 2.7. Grafakos, Theorem 2.3.21, p. 129.
-/

public noncomputable section

open MeasureTheory Module Filter Topology Set FourierTransform
open scoped FourierTransform Real ENNReal

namespace SFIT.Fourier

section Entire

variable {ι : Type*} [Fintype ι]

open Metric
open scoped RealInnerProductSpace

/-- The complex linear phase `ζ ↦ -2πi ∑ i, ζ i * x i`.
GAPS.md entry 2.7, Synopsis 2.7. -/
@[expose]
def fourierPhaseCLM (x : EuclideanSpace ℝ ι) : (ι → ℂ) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ζ => -(2 * π * Complex.I) * ∑ i, ζ i * (x i : ℂ)
      map_add' := fun ζ η => by
        simp only [Pi.add_apply]
        have hsum : ∑ i, (ζ i + η i) * (x i : ℂ) =
            ∑ i, ζ i * (x i : ℂ) + ∑ i, η i * (x i : ℂ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => add_mul _ _ _
        rw [hsum, mul_add]
      map_smul' := fun c ζ => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hsum : ∑ i, (c * ζ i) * (x i : ℂ) = c * ∑ i, ζ i * (x i : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
        rw [hsum, mul_left_comm] }

/-- Evaluation of the Fourier phase. GAPS.md entry 2.7, Synopsis 2.7. -/
theorem fourierPhaseCLM_apply (x : EuclideanSpace ℝ ι) (ζ : ι → ℂ) :
    fourierPhaseCLM x ζ = -(2 * π * Complex.I) * ∑ i, ζ i * (x i : ℂ) := by
  simp only [fourierPhaseCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]

/-- The phase is bounded by the Euclidean norm of the base point.
GAPS.md entry 2.7, Synopsis 2.7. -/
theorem norm_fourierPhaseCLM_le (x : EuclideanSpace ℝ ι) :
    ‖fourierPhaseCLM x‖ ≤ 2 * π * Fintype.card ι * ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ζ => ?_
  rw [fourierPhaseCLM_apply, norm_mul]
  have hcoef : ‖-(2 * π * Complex.I)‖ = 2 * π := by
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_two,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le]
  rw [hcoef]
  have hsum : ‖∑ i, ζ i * (x i : ℂ)‖ ≤ Fintype.card ι * (‖ζ‖ * ‖x‖) := by
    calc ‖∑ i, ζ i * (x i : ℂ)‖
        ≤ ∑ i, ‖ζ i * (x i : ℂ)‖ := norm_sum_le _ _
      _ = ∑ i, ‖ζ i‖ * ‖(x i : ℂ)‖ := by
          simp only [Complex.norm_mul]
      _ ≤ ∑ i, ‖ζ‖ * ‖x‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Complex.norm_real]
          exact mul_le_mul (norm_le_pi_norm ζ i) (PiLp.norm_apply_le x i)
            (norm_nonneg _) (norm_nonneg _)
      _ = Fintype.card ι * (‖ζ‖ * ‖x‖) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hmul : (2 * π) * (Fintype.card ι * (‖ζ‖ * ‖x‖)) =
      2 * π * Fintype.card ι * ‖x‖ * ‖ζ‖ := by ring
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (le_of_eq hmul)

/-- The real part of the phase grows at most linearly in `‖ζ‖` and `‖x‖`.
GAPS.md entry 2.7, Synopsis 2.7. -/
theorem re_fourierPhaseCLM_apply_le (x : EuclideanSpace ℝ ι) (ζ : ι → ℂ) :
    (fourierPhaseCLM x ζ).re ≤ 2 * π * Fintype.card ι * ‖ζ‖ * ‖x‖ := by
  calc (fourierPhaseCLM x ζ).re
      ≤ ‖fourierPhaseCLM x ζ‖ :=
        (le_abs_self _).trans (Complex.abs_re_le_norm _)
    _ ≤ ‖fourierPhaseCLM x‖ * ‖ζ‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (2 * π * Fintype.card ι * ‖x‖) * ‖ζ‖ :=
        mul_le_mul_of_nonneg_right (norm_fourierPhaseCLM_le x) (norm_nonneg _)
    _ = 2 * π * Fintype.card ι * ‖ζ‖ * ‖x‖ := by
        rw [mul_right_comm (2 * π * Fintype.card ι) ‖x‖ ‖ζ‖]

/-- Exponentiating the phase is continuous in the real base point.
GAPS.md entry 2.7, Synopsis 2.7. -/
theorem continuous_exp_fourierPhase (ζ : ι → ℂ) :
    Continuous fun x : EuclideanSpace ℝ ι => Complex.exp (fourierPhaseCLM x ζ) := by
  have hlin : Continuous fun x : EuclideanSpace ℝ ι =>
      -(2 * π * Complex.I) * ∑ i, ζ i * (x i : ℂ) :=
    continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
      continuous_const.mul (Complex.ofRealCLM.continuous.comp
        (PiLp.continuous_apply (2 : ℝ≥0∞) (fun _ : ι => ℝ) i)))
  refine (Complex.continuous_exp.comp hlin).congr fun x => ?_
  rw [Function.comp_apply, fourierPhaseCLM_apply]

/-- The Fourier–Laplace integral `∫ exp(-2πi ∑ ζ i x i) f x` on real Euclidean space.
Complex frequencies are arbitrary and a nonintegrable integrand gives zero.
Grafakos, Theorem 2.3.21, p. 129.
GAPS.md entry 2.7, Synopsis 2.7. -/
@[expose]
def fourierLaplace (f : EuclideanSpace ℝ ι → ℂ) (ζ : ι → ℂ) : ℂ :=
  ∫ x, Complex.exp (fourierPhaseCLM x ζ) * f x

/-- The Fourier–Laplace kernel uses the bilinear phase without complex conjugation.
Synopsis 2.7, GAPS.md entry 2.7. Grafakos, Theorem 2.3.21, p. 129. -/
theorem fourierLaplace_def (f : EuclideanSpace ℝ ι → ℂ) (ζ : ι → ℂ) :
    fourierLaplace f ζ = ∫ x, Complex.exp (fourierPhaseCLM x ζ) * f x := rfl

/-- At zero frequency the Fourier–Laplace integral reduces to the integral of the input.
Synopsis 2.7, GAPS.md entry 2.7. Grafakos, Theorem 2.3.21, p. 129. -/
@[simp]
theorem fourierLaplace_zero (f : EuclideanSpace ℝ ι → ℂ) :
    fourierLaplace f 0 = ∫ x, f x := by
  simp [fourierLaplace_def]

/-- On the real slice, the Fourier–Laplace integral is the Fourier transform.
GAPS.md entry 2.7, Synopsis 2.7. -/
theorem fourierLaplace_apply_coe (f : EuclideanSpace ℝ ι → ℂ)
    (ξ : EuclideanSpace ℝ ι) :
    fourierLaplace f (fun i => (ξ i : ℂ)) = 𝓕 f ξ := by
  rw [fourierLaplace, Real.fourier_eq']
  refine integral_congr_ae (ae_of_all volume fun x => ?_)
  have hmul : Complex.exp (fourierPhaseCLM x (fun i => (ξ i : ℂ))) * f x =
      Complex.exp (↑(-2 * π * ⟪x, ξ⟫) * Complex.I) * f x := by
    congr 1
    rw [fourierPhaseCLM_apply]
    have hsum : ∑ i, (ξ i : ℂ) * (x i : ℂ) = (⟪x, ξ⟫ : ℂ) := by
      rw [PiLp.inner_apply]
      exact (Finset.sum_congr rfl fun i _ =>
        (Complex.ofReal_mul (ξ i) (x i)).symm.trans
          (congrArg Complex.ofReal
            ((mul_comm (ξ i) (x i)).trans
              (Real.inner_apply (x i) (ξ i)).symm))).trans
        (Complex.ofReal_sum _ _).symm
    rw [hsum]
    congr 1
    push_cast
    ring
  exact hmul.trans (smul_eq_mul _ _).symm

/-- The Fourier–Laplace integrand is almost strongly measurable.
GAPS.md entry 2.7, Synopsis 2.7. -/
theorem aestronglyMeasurable_cexp_fourierPhaseCLM_mul {f : EuclideanSpace ℝ ι → ℂ}
    (hf : AEStronglyMeasurable f volume) (ζ : ι → ℂ) :
    AEStronglyMeasurable (fun x => Complex.exp (fourierPhaseCLM x ζ) * f x) volume :=
  (continuous_exp_fourierPhase ζ).aestronglyMeasurable.mul hf

end Entire

end SFIT.Fourier
