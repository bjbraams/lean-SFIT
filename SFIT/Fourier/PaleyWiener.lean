/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Fourier.Basic
import DLMFMathlib.Analysis.Fourier.L1Uniqueness
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Compact Fourier support and Paley–Wiener theorems

`differentiable_fourierLaplace` gives the entire extension for compactly supported integrable
functions. Analytic continuation along lines then proves that a function with both supports
compact vanishes almost everywhere in positive dimension, using lean-DLMF's
`MeasureTheory.Integrable.ae_eq_zero_of_fourier_eq_zero` for the final step.
The interval, half-line and strip theorems relate support and exponential decay
to holomorphic extension of L² functions. Synopsis 2.7–2.10, GAPS.md entries 2.7–2.9.
Grafakos, Theorem 2.3.21, p. 129. Zayed, Theorems 12.17–12.19, pp. 242–243.
-/

public noncomputable section

open MeasureTheory Module Filter Topology Set FourierTransform
open scoped FourierTransform Real ENNReal SchwartzMap

namespace SFIT.Fourier

section Entire

variable {ι : Type*} [Fintype ι]

open Metric
open scoped RealInnerProductSpace

/-- The derivative of the Fourier–Laplace integrand is almost strongly measurable.
GAPS.md entry 2.7, Synopsis 2.7. -/
theorem aestronglyMeasurable_fourierLaplace_fderiv {f : EuclideanSpace ℝ ι → ℂ}
    (hf : AEStronglyMeasurable f volume) (ζ : ι → ℂ) :
    AEStronglyMeasurable
      (fun x => f x • (Complex.exp (fourierPhaseCLM x ζ) • fourierPhaseCLM x))
      volume := by
  have hsub : ∀ x y : EuclideanSpace ℝ ι,
      fourierPhaseCLM x - fourierPhaseCLM y = fourierPhaseCLM (x - y) := by
    intro x y
    ext ζ'
    rw [sub_apply, fourierPhaseCLM_apply, fourierPhaseCLM_apply, fourierPhaseCLM_apply]
    simp only [PiLp.sub_apply, Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib]
  have hnn : 0 ≤ 2 * π * Fintype.card ι := by positivity
  have hlip : LipschitzWith (Real.toNNReal (2 * π * Fintype.card ι))
      (fourierPhaseCLM : EuclideanSpace ℝ ι → (ι → ℂ) →L[ℂ] ℂ) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm, hsub, Real.coe_toNNReal _ hnn]
      exact norm_fourierPhaseCLM_le (x - y)
  have hcont : Continuous fun x : EuclideanSpace ℝ ι =>
      Complex.exp (fourierPhaseCLM x ζ) • fourierPhaseCLM x :=
    (continuous_exp_fourierPhase ζ).smul hlip.continuous
  exact hf.smul hcont.aestronglyMeasurable

/-- A point of a closed ball about the origin has norm at most the radius.
GAPS.md entry 2.7, Synopsis 2.7. -/
theorem norm_le_of_tsupport_subset_closedBall {f : EuclideanSpace ℝ ι → ℂ} {R : ℝ}
    (hsupp : tsupport f ⊆ closedBall 0 R) {x : EuclideanSpace ℝ ι} (hx : f x ≠ 0) :
    ‖x‖ ≤ R := by
  have hxt : x ∈ tsupport f := subset_tsupport f (Function.mem_support.mpr hx)
  have hball : x ∈ closedBall 0 R := hsupp hxt
  rwa [mem_closedBall_iff_norm, sub_zero] at hball

/-- The Fourier–Laplace integrand is dominated by an exponential multiple of `‖f‖`.
GAPS.md entry 2.7, Synopsis 2.7. -/
theorem norm_exp_fourierPhase_mul_le {f : EuclideanSpace ℝ ι → ℂ} {R : ℝ}
    (hsupp : tsupport f ⊆ closedBall 0 R) (ζ : ι → ℂ) (x : EuclideanSpace ℝ ι) :
    ‖Complex.exp (fourierPhaseCLM x ζ) * f x‖ ≤
      Real.exp (2 * π * Fintype.card ι * ‖ζ‖ * R) * ‖f x‖ := by
  rw [norm_mul, Complex.norm_exp]
  by_cases hx : f x = 0
  · rw [hx, norm_zero, mul_zero]
    positivity
  · have hxR : ‖x‖ ≤ R := norm_le_of_tsupport_subset_closedBall hsupp hx
    have hre : (fourierPhaseCLM x ζ).re ≤ 2 * π * Fintype.card ι * ‖ζ‖ * R :=
      (re_fourierPhase_le x ζ).trans
        (mul_le_mul_of_nonneg_left hxR (by positivity))
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hre) (norm_nonneg _)

/-- The Fourier–Laplace integrand of a compactly supported integrable function is integrable.
GAPS.md entry 2.7, Synopsis 2.7. -/
theorem integrable_fourierIntegrand {f : EuclideanSpace ℝ ι → ℂ} {R : ℝ}
    (hsupp : tsupport f ⊆ closedBall 0 R) (hf : Integrable f) (ζ : ι → ℂ) :
    Integrable (fun x => Complex.exp (fourierPhaseCLM x ζ) * f x) volume := by
  refine (hf.norm.const_mul (Real.exp (2 * π * Fintype.card ι * ‖ζ‖ * R))).mono'
    (aestronglyMeasurable_fourierIntegrand hf.aestronglyMeasurable ζ)
    (ae_of_all volume fun x => norm_exp_fourierPhase_mul_le hsupp ζ x)

/-- A point of the unit ball about `ζ₀` has norm at most `‖ζ₀‖ + 1`.
GAPS.md entry 2.7, Synopsis 2.7. -/
theorem norm_le_add_one_of_mem_ball (ζ₀ ζ : ι → ℂ) (hζ : ζ ∈ ball ζ₀ 1) :
    ‖ζ‖ ≤ ‖ζ₀‖ + 1 := by
  have hlt : ‖ζ - ζ₀‖ < 1 := by
    rw [mem_ball, dist_eq_norm] at hζ
    exact hζ
  have hsum : ‖ζ‖ ≤ ‖ζ₀‖ + ‖ζ - ζ₀‖ := by
    simpa [add_sub_cancel] using norm_add_le ζ₀ (ζ - ζ₀)
  linarith

/-- The derivative of the integrand is dominated on a unit ball in the complex domain.
GAPS.md entry 2.7, Synopsis 2.7. -/
theorem norm_fourierLaplace_fderiv_le {f : EuclideanSpace ℝ ι → ℂ} {R : ℝ}
    (hsupp : tsupport f ⊆ closedBall 0 R) {ζ₀ ζ : ι → ℂ} (hζ : ‖ζ‖ ≤ ‖ζ₀‖ + 1)
    (x : EuclideanSpace ℝ ι) :
    ‖f x • (Complex.exp (fourierPhaseCLM x ζ) • fourierPhaseCLM x)‖ ≤
      Real.exp (2 * π * Fintype.card ι * (‖ζ₀‖ + 1) * R) *
        (2 * π * Fintype.card ι * R) * ‖f x‖ := by
  by_cases hx : f x = 0
  · rw [hx]
    refine (ContinuousLinearMap.opNorm_smul_le (0 : ℂ)
      (Complex.exp (fourierPhaseCLM x ζ) • fourierPhaseCLM x)).trans ?_
    simp only [norm_zero, zero_mul, mul_zero, le_refl]
  · have hxR : ‖x‖ ≤ R := norm_le_of_tsupport_subset_closedBall hsupp hx
    set c : ℝ := 2 * π * Fintype.card ι
    have hc : 0 ≤ c := by positivity
    calc ‖f x • (Complex.exp (fourierPhaseCLM x ζ) • fourierPhaseCLM x)‖
        ≤ ‖f x‖ * ‖Complex.exp (fourierPhaseCLM x ζ) • fourierPhaseCLM x‖ :=
          ContinuousLinearMap.opNorm_smul_le _ _
      _ ≤ ‖f x‖ * (‖Complex.exp (fourierPhaseCLM x ζ)‖ * ‖fourierPhaseCLM x‖) := by
          exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_smul_le _ _)
            (norm_nonneg _)
      _ = ‖f x‖ * (Real.exp (fourierPhaseCLM x ζ).re * ‖fourierPhaseCLM x‖) := by
          rw [Complex.norm_exp]
      _ ≤ ‖f x‖ * (Real.exp (c * ‖ζ‖ * ‖x‖) * (c * ‖x‖)) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          refine mul_le_mul (Real.exp_le_exp.mpr ?_) ?_ (norm_nonneg _)
            (Real.exp_nonneg _)
          · simpa [c, mul_assoc] using re_fourierPhase_le x ζ
          · simpa [c] using norm_fourierPhaseCLM_le x
      _ ≤ ‖f x‖ * (Real.exp (c * (‖ζ₀‖ + 1) * R) * (c * R)) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          refine mul_le_mul (Real.exp_le_exp.mpr ?_) ?_ (mul_nonneg hc (norm_nonneg _))
            (Real.exp_nonneg _)
          · have hmul : ‖ζ‖ * ‖x‖ ≤ (‖ζ₀‖ + 1) * R :=
              mul_le_mul hζ hxR (norm_nonneg _) (by positivity)
            simpa [c, mul_assoc] using mul_le_mul_of_nonneg_left hmul hc
          · exact mul_le_mul_of_nonneg_left hxR hc
      _ = Real.exp (2 * π * Fintype.card ι * (‖ζ₀‖ + 1) * R) *
            (2 * π * Fintype.card ι * R) * ‖f x‖ := by
          have hcdef : c = 2 * π * Fintype.card ι := rfl
          rw [hcdef, mul_comm ‖f x‖]

/-- The dominating function of the derivative is integrable.
GAPS.md entry 2.7, Synopsis 2.7. -/
theorem integrable_fourierLaplace_bound {f : EuclideanSpace ℝ ι → ℂ} (hf : Integrable f)
    (ζ₀ : ι → ℂ) (R : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ ι =>
      Real.exp (2 * π * Fintype.card ι * (‖ζ₀‖ + 1) * R) *
        (2 * π * Fintype.card ι * R) * ‖f x‖) volume :=
  hf.norm.const_mul _

/-- Differentiation under the integral sign for the Fourier–Laplace transform.
GAPS.md entry 2.7, Synopsis 2.7. -/
theorem hasFDerivAt_fourierLaplace {f : EuclideanSpace ℝ ι → ℂ} (hf : Integrable f)
    (hc : HasCompactSupport f) (ζ₀ : ι → ℂ) :
    HasFDerivAt (fourierLaplace f)
      (∫ x, f x • (Complex.exp (fourierPhaseCLM x ζ₀) • fourierPhaseCLM x)) ζ₀ := by
  obtain ⟨R, _, hsupp⟩ := hc.isCompact.isBounded.subset_closedBall_lt 0 0
  let bound : EuclideanSpace ℝ ι → ℝ := fun x =>
    Real.exp (2 * π * Fintype.card ι * (‖ζ₀‖ + 1) * R) *
      (2 * π * Fintype.card ι * R) * ‖f x‖
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (s := ball ζ₀ 1)
    (F := fun ζ x => Complex.exp (fourierPhaseCLM x ζ) * f x)
    (F' := fun ζ x => f x • (Complex.exp (fourierPhaseCLM x ζ) • fourierPhaseCLM x))
    (bound := bound) (ball_mem_nhds ζ₀ zero_lt_one)
    (Eventually.of_forall fun ζ =>
      aestronglyMeasurable_fourierIntegrand hf.aestronglyMeasurable ζ)
    (integrable_fourierIntegrand hsupp hf ζ₀)
    (aestronglyMeasurable_fourierLaplace_fderiv hf.aestronglyMeasurable ζ₀)
    (ae_of_all volume fun x ζ hζ => norm_fourierLaplace_fderiv_le hsupp
      (norm_le_add_one_of_mem_ball ζ₀ ζ hζ) x)
    (integrable_fourierLaplace_bound hf ζ₀ R)
    (ae_of_all volume fun x ζ _ =>
      (fourierPhaseCLM x).hasFDerivAt.cexp.mul_const (f x))

/-- The Fourier–Laplace integral is entire. GAPS.md entry 2.7, Synopsis 2.7. -/
theorem differentiable_fourierLaplace {f : EuclideanSpace ℝ ι → ℂ} (hf : Integrable f)
    (hc : HasCompactSupport f) : Differentiable ℂ (fourierLaplace f) := by
  intro ζ₀
  exact (hasFDerivAt_fourierLaplace hf hc ζ₀).differentiableAt

end Entire

/-- **The transform of a compactly supported function is entire** (Synopsis 2.7(a); `GAPS.md`
entry 2.7): if `f ∈ L¹(ℝⁿ)` has compact support, then `𝓕 f` is the restriction to `ℝⁿ` of an
entire function on `ℂⁿ`. Grafakos, *Classical Fourier Analysis*, Theorem 2.3.21, p. 129;
Stein–Shakarchi, *Fourier Analysis*, Exercise 21, pp. 167–168, for `n = 1`. -/
theorem exists_differentiable_fourier_of_hasCompactSupport {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℂ} (hf : Integrable f) (hc : HasCompactSupport f) :
    ∃ U : (ι → ℂ) → ℂ, Differentiable ℂ U ∧
      ∀ ξ : EuclideanSpace ℝ ι, U (fun i => (ξ i : ℂ)) = 𝓕 f ξ :=
  ⟨fourierLaplace f, differentiable_fourierLaplace hf hc, fourierLaplace_apply_coe f⟩

section Compact

open scoped RealInnerProductSpace

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : V → E}

/-- Along an affine line the Fourier integral has an entire extension. The derivative
of the scalar kernel is uniformly bounded on the support times each closed disk.
Synopsis 2.7, GAPS.md entry 2.7. Grafakos, Theorem 2.3.21, p. 129. -/
theorem analyticOnNhd_fourier_line (hf : Integrable f) (hc : HasCompactSupport f)
    (ξ v : V) : AnalyticOnNhd ℝ (fun t : ℝ => 𝓕 f (ξ + t • v)) univ := by
  let A (x : V) := (↑(-2 * π * ⟪x, ξ⟫) : ℂ) * Complex.I
  let B (x : V) := (↑(-2 * π * ⟪x, v⟫) : ℂ) * Complex.I
  let K (z : ℂ) (x : V) := Complex.exp (A x + z * B x)
  let F (z : ℂ) := ∫ x, K z x • f x
  have hK (z : ℂ) : Continuous (K z) := by unfold K A B; fun_prop
  have hF : Differentiable ℂ F := by
    intro z
    obtain ⟨C, hC⟩ := hc.isCompact.exists_bound_of_continuousOn (hK z).continuousOn
    obtain ⟨D, hD⟩ := ((isCompact_closedBall z 1).prod hc.isCompact).exists_bound_of_continuousOn
      (f := fun p : ℂ × V => K p.1 p.2 * B p.2) (by unfold K A B; fun_prop)
    have hi : Integrable fun x => K z x • f x := by
      refine (hf.norm.const_mul C).mono' ((hK z).aestronglyMeasurable.smul hf.1)
        (ae_of_all _ fun x => ?_)
      by_cases hx : f x = 0
      · simp [hx]
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hC x (subset_tsupport f hx)) (norm_nonneg _)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w x => K w x • f x) (F' := fun w x => (K w x * B x) • f x)
      (Metric.closedBall_mem_nhds z zero_lt_one)
      (Eventually.of_forall fun w => (hK w).aestronglyMeasurable.smul hf.1) hi
      (((hK z).mul (by unfold B; fun_prop)).aestronglyMeasurable.smul hf.1)
      (ae_of_all _ fun x w hw => ?_) (hf.norm.const_mul D)
      (ae_of_all _ fun x w _ => ?_)).2.differentiableAt
    · by_cases hx : f x = 0
      · simp [hx]
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hD (w, x) ⟨hw, subset_tsupport f hx⟩) (norm_nonneg _)
    · simpa only [one_mul] using
        (((hasDerivAt_id' w).mul_const (B x)).const_add (A x)).cexp.smul_const (f x)
  have he : (fun t : ℝ => 𝓕 f (ξ + t • v)) = F ∘ Complex.ofRealCLM := by
    funext t
    rw [Real.fourier_eq']
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [K, A, B, Complex.ofRealCLM_apply]
    rw [inner_add_right, real_inner_smul_right]
    push_cast
    ring_nf
  rw [he]
  exact fun t _ => ((hF.analyticAt _).restrictScalars (𝕜 := ℝ)).comp
    (Complex.ofRealCLM.analyticAt t)

end Compact

/-- **`f` and `𝓕 f` cannot both have compact support** (Synopsis 2.7(b); `GAPS.md` entry 2.7):
on a nontrivial space `V`, if `f ∈ L¹(V; E)` and both supports are compact, then `f = 0`
almost everywhere.
Stein–Shakarchi, *Fourier Analysis*, Exercise 21, pp. 167–168. -/
theorem ae_eq_zero_of_hasCompactSupport_fourier {V E : Type*} [NormedAddCommGroup V]
    [Nontrivial V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : V → E} (hf : Integrable f)
    (hc : HasCompactSupport f) (hc' : HasCompactSupport (𝓕 f)) : f =ᵐ[volume] 0 := by
  have hn : ∃ x, x ∉ tsupport (𝓕 f) := by
    by_contra! h
    exact hc'.isCompact.ne_univ (Set.eq_univ_of_forall h)
  obtain ⟨x, hx⟩ := hn
  have hz : 𝓕 f = 0 := by
    funext ξ
    have ht : Tendsto (fun t : ℝ => ξ + t • (x - ξ)) (𝓝 1) (𝓝 x) := by
      simpa using! (continuous_const.add (continuous_id.smul continuous_const) :
        Continuous fun t : ℝ => ξ + t • (x - ξ)).tendsto 1
    have h := (analyticOnNhd_fourier_line hf hc ξ (x - ξ)).eq_of_eventuallyEq
      (g := fun _ => (0 : E)) (fun _ _ => analyticAt_const)
      ((notMem_tsupport_iff_eventuallyEq.mp hx).comp_tendsto ht)
    simpa using congrFun h 0
  exact hf.ae_eq_zero_of_fourier_eq_zero hz

/-! ### Paley–Wiener theorems -/

/-- **The Paley–Wiener theorem** (Synopsis 2.8; `GAPS.md` entry 2.8): for `R > 0`, an entire
function `F` of exponential type at most `2πR` whose restriction to `ℝ` is square integrable is
exactly a function `F(z) = ∫_{-R}^{R} φ(ξ) e^{2πizξ} dξ` with `φ ∈ L²(-R, R)`. Zayed, *Handbook
of Function and Generalized Function Transformations*, Theorem 12.19, p. 243. -/
theorem paleyWiener {R : ℝ} (hR : 0 < R) {F : ℂ → ℂ} :
    (Differentiable ℂ F ∧ HasExponentialTypeLE F (2 * π * R) ∧
        MemLp (fun x : ℝ => F x) 2) ↔
      ∃ φ : ℝ → ℂ, MemLp φ 2 (volume.restrict (Icc (-R) R)) ∧
        ∀ z, F z = ∫ ξ in -R..R, φ ξ * Complex.exp (2 * π * Complex.I * z * ξ) := by
  sorry

/-- **Support of the transform in the Paley–Wiener theorem** (Synopsis 2.8; `GAPS.md`
entry 2.8): under the hypotheses of `SFIT.Fourier.paleyWiener`, the `L²` transform of `F|ℝ`
vanishes almost everywhere outside `[-R, R]`. Zayed, Theorem 12.19, p. 243. -/
theorem paleyWiener_fourier {R : ℝ} (hR : 0 < R) {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hτ : HasExponentialTypeLE F (2 * π * R))
    (h2 : MemLp (fun x : ℝ => F x) 2) :
    ∀ᵐ ξ ∂volume, R < |ξ| → ((𝓕 (h2.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ = 0 := by
  sorry

/-- **The Paley–Wiener theorem for a half-line** (Synopsis 2.9; `GAPS.md` entry 2.9): for
`f ∈ L²(ℝ)`, `𝓕 f = 0` almost everywhere on `(-∞, 0)` iff there is `F` holomorphic on the upper
half-plane with `sup_{y>0} ‖F(· + iy)‖₂ < ∞` and `F(· + iy) → f` in `L²` as `y → 0⁺`. The sign
follows the example `f(x) = (x + i)⁻¹`. Zayed, Theorem 12.18, p. 242 (whose printed sign
belongs to the opposite kernel). -/
theorem fourier_ae_eq_zero_Iio_iff (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (∀ᵐ ξ ∂volume, ξ < 0 → ((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ = 0) ↔
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z | 0 < z.im} ∧
        (∃ C : ℝ≥0∞, C < ⊤ ∧
          ∀ y : ℝ, 0 < y → eLpNorm (fun x : ℝ => F (x + y * Complex.I)) 2 volume ≤ C) ∧
        Tendsto (fun y : ℝ => eLpNorm (fun x : ℝ => F (x + y * Complex.I) - f x) 2 volume)
          (𝓝[>] 0) (𝓝 0) := by
  sorry

/-- **The Paley–Wiener theorem for a strip** (Synopsis 2.10; `GAPS.md` entry 2.9): for
`f ∈ L²(ℝ)` and `a > 0`, `e^{2πa|ξ|} 𝓕 f(ξ)` is square integrable iff `f` agrees almost
everywhere with the restriction of a function `F` holomorphic on `|Im z| < a` with
`sup_{|y|<a} ‖F(· + iy)‖₂ < ∞`. Zayed, Theorem 12.17, p. 242. -/
theorem memLp_exp_mul_fourier_iff (f : Lp ℂ 2 (volume : Measure ℝ)) {a : ℝ} (ha : 0 < a) :
    MemLp (fun ξ => Real.exp (2 * π * a * |ξ|) •
        ((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ) 2 ↔
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z | |z.im| < a} ∧
        (∀ᵐ x : ℝ ∂volume, F x = f x) ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ y : ℝ, |y| < a →
          eLpNorm (fun x : ℝ => F (x + y * Complex.I)) 2 volume ≤ C := by
  sorry

end SFIT.Fourier
