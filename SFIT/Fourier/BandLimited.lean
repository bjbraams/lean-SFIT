/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Distribution.Support
public import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.TestFunction
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Reproducing kernels for band-limited bounded functions

Let `V` be a finite-dimensional real inner product space of dimension `n`, `χ` a smooth bump equal
to one on the closed ball of radius `2`, and `K_R = 𝓕⁻ (χ (R⁻¹ •))` for `R > 0`. If
`f ∈ L^∞(V)` and the support of the distributional transform `𝓕 f` lies in the closed ball of
radius `R`, then `f = K_R ⋆ f` almost everywhere; the convolution is smooth, and
`‖D^m (K_R ⋆ f)‖ ≤ R^m ‖D^m K_1‖₁ ‖f‖_∞`. These are the ingredients of the Bernstein inequality,
`GAPS.md` entry 3.10, Synopsis 3.10, proved in `SFIT.Fourier.Distribution`.

The step `𝓕 f · χ (R⁻¹ •) = 𝓕 f` needs only the vanishing of `𝓕 f` on real compactly supported
test functions away from its support; it goes through TauCeti's restriction
`TemperedDistribution.toDistribution` and the localization principle
`Distribution.map_eq_zero_of_disjoint_dsupport`, and then through `TemperedDistribution.ext_real`.
The identification of the multiplier with convolution is TauCeti's
`TemperedDistribution.ae_eq_fourierInv_convolution_of_fourierMultiplierCLM_eq`, and smoothness of
the convolution is TauCeti's `MeasureTheory.contDiff_convolution_left_of_dominated`. The kernel
scaling and the derivative bound adapt the private kernel lemmas of TauCeti's
`TauCeti.Analysis.Holder.Zygmund`, and the cutoff follows the private cutoff of
`TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein`.

## Main results

* `SFIT.Fourier.smulLeftCLM_bandSymbol_eq_self`,
  `SFIT.Fourier.fourierMultiplierCLM_bandSymbol_eq_self`: the reproducing identity.
* `SFIT.Fourier.ae_eq_bandKernel_convolution`, `SFIT.Fourier.contDiff_bandKernel_convolution`,
  `SFIT.Fourier.norm_iteratedFDeriv_bandKernel_convolution_le`,
  `SFIT.Fourier.integral_norm_iteratedFDeriv_bandKernel`.
-/

public noncomputable section

open MeasureTheory Module Set TemperedDistribution ContinuousLinearMap
open scoped FourierTransform SchwartzMap ContDiff Convolution

namespace SFIT.Fourier

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A tempered distribution `u` vanishes on a real compactly supported Schwartz function whose
support is disjoint from the support of `u`. GAPS.md entry 3.10, Synopsis 3.10. -/
theorem apply_postcompCLM_ofRealCLM_eq_zero_of_disjoint {u : 𝓢'(V, ℂ)} {ψ : 𝓢(V, ℝ)}
    (hψ : HasCompactSupport ψ) (h : Disjoint (tsupport ψ) (Distribution.dsupport u)) :
    u (ψ.postcompCLM Complex.ofRealCLM) = 0 := by
  have h' := Distribution.map_eq_zero_of_disjoint_dsupport
    (toDistribution (⊤ : TopologicalSpace.Opens V) u) (φ := ψ.toTestFunction hψ (subset_univ _))
    ?_
  · simpa using h'
  · exact h.mono (by simp) (dsupport_toDistribution_subset u)


/-- The smooth bump function on `V` equal to one on the closed ball of radius `2` and supported in
the ball of radius `3`. GAPS.md entry 3.10, Synopsis 3.10. -/
@[expose] def bandBump : ContDiffBump (0 : V) := ⟨2, 3, two_pos, by norm_num⟩

/-- The real cutoff `ξ ↦ χ (R⁻¹ • ξ)`, with `χ = bandBump`, as a Schwartz function; it equals
one on the closed ball of radius `2 R`.
GAPS.md entry 3.10, Synopsis 3.10. -/
@[expose] def bandCutoff {R : ℝ} (hR : 0 < R) : 𝓢(V, ℝ) :=
  HasCompactSupport.toSchwartzMap (f := fun ξ ↦ (bandBump : ContDiffBump (0 : V)) (R⁻¹ • ξ))
    (bandBump.hasCompactSupport.comp_smul (inv_ne_zero hR.ne'))
    (bandBump.contDiff.comp (contDiff_const_smul _))

/-- The defining formula of `bandCutoff`. GAPS.md entry 3.10, Synopsis 3.10. -/
theorem bandCutoff_apply {R : ℝ} (hR : 0 < R) (ξ : V) :
    bandCutoff hR ξ = (bandBump : ContDiffBump (0 : V)) (R⁻¹ • ξ) :=
  rfl

/-- The cutoff `χ (R⁻¹ •)` equals one on the closed ball of radius `2 R`.
GAPS.md entry 3.10, Synopsis 3.10. -/
theorem bandCutoff_eq_one {R : ℝ} (hR : 0 < R) {ξ : V} (hξ : ‖ξ‖ ≤ 2 * R) :
    bandCutoff hR ξ = 1 := by
  rw [bandCutoff_apply]
  refine bandBump.one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR,
    inv_mul_le_iff₀ hR]
  exact hξ.trans_eq (by simp [bandBump, mul_comm])

/-- The function `χ (R⁻¹ •) - 1` vanishes near the closed ball of radius `R`.
GAPS.md entry 3.10, Synopsis 3.10. -/
theorem tsupport_bandCutoff_sub_one_subset {R : ℝ} (hR : 0 < R) :
    tsupport (⇑(bandCutoff (V := V) hR) - 1) ⊆ (Metric.closedBall 0 R)ᶜ := by
  have hsupp : Function.support (⇑(bandCutoff (V := V) hR) - 1) ⊆ (Metric.ball 0 (2 * R))ᶜ := by
    intro ξ hξ hball
    exact hξ (by simp [bandCutoff_eq_one hR (mem_ball_zero_iff.1 hball).le])
  refine (closure_minimal hsupp Metric.isOpen_ball.isClosed_compl).trans ?_
  exact Set.compl_subset_compl.2 (Metric.closedBall_subset_ball (by linarith))

/-- The cutoff `ξ ↦ χ (R⁻¹ • ξ)` as a complex Schwartz function, the symbol of the reproducing
multiplier at scale `R`. GAPS.md entry 3.10, Synopsis 3.10. -/
@[expose] def bandSymbol {R : ℝ} (hR : 0 < R) : 𝓢(V, ℂ) :=
  (bandCutoff hR).postcompCLM Complex.ofRealCLM

/-- The defining formula of `bandSymbol`. GAPS.md entry 3.10, Synopsis 3.10. -/
theorem bandSymbol_apply {R : ℝ} (hR : 0 < R) (ξ : V) :
    bandSymbol hR ξ = (bandCutoff hR ξ : ℂ) :=
  rfl

/-- Multiplication by `χ (R⁻¹ •)` fixes a tempered distribution supported in the closed ball
of radius `R`. GAPS.md entry 3.10, Synopsis 3.10. -/
theorem smulLeftCLM_bandSymbol_eq_self {R : ℝ} (hR : 0 < R) {u : 𝓢'(V, ℂ)}
    (hu : Distribution.dsupport u ⊆ Metric.closedBall 0 R) :
    smulLeftCLM ℂ (bandSymbol hR) u = u := by
  have hg := (bandCutoff (V := V) hR).hasTemperateGrowth
  have hgC := (bandSymbol (V := V) hR).hasTemperateGrowth
  refine ext_real fun φ hφ ↦ ?_
  set ψ : 𝓢(V, ℝ) := SchwartzMap.smulLeftCLM ℝ (bandCutoff hR) φ - φ
  have hψ : SchwartzMap.smulLeftCLM ℂ (bandSymbol hR) (φ.postcompCLM Complex.ofRealCLM) -
      φ.postcompCLM Complex.ofRealCLM = ψ.postcompCLM Complex.ofRealCLM := by
    ext x
    simp [ψ, SchwartzMap.smulLeftCLM_apply_apply hg, SchwartzMap.smulLeftCLM_apply_apply hgC,
      bandSymbol_apply]
  have hψx : ∀ x, ψ x = (bandCutoff hR x - 1) * φ x := fun x ↦ by
    simp [ψ, SchwartzMap.smulLeftCLM_apply_apply hg, sub_mul]
  have hψc : HasCompactSupport ψ :=
    hφ.mono fun x hx ↦ by
      rw [Function.mem_support, hψx] at hx
      exact right_ne_zero_of_mul hx
  have hψs : tsupport ψ ⊆ tsupport (⇑(bandCutoff (V := V) hR) - 1) :=
    closure_mono fun x hx ↦ by
      rw [Function.mem_support, hψx] at hx
      exact left_ne_zero_of_mul hx
  rw [smulLeftCLM_apply_apply, ← sub_eq_zero, ← map_sub, hψ]
  exact apply_postcompCLM_ofRealCLM_eq_zero_of_disjoint hψc
    (Set.disjoint_of_subset_left (hψs.trans (tsupport_bandCutoff_sub_one_subset hR))
      (Set.disjoint_compl_left_iff_subset.2 hu))


section Measure

variable [MeasurableSpace V] [BorelSpace V]

/-- The Fourier multiplier with symbol `χ (R⁻¹ •)` fixes a tempered distribution whose transform
is supported in the closed ball of radius `R`. GAPS.md entry 3.10, Synopsis 3.10. -/
theorem fourierMultiplierCLM_bandSymbol_eq_self {R : ℝ} (hR : 0 < R) {u : 𝓢'(V, ℂ)}
    (hu : Distribution.dsupport ⇑(𝓕 u : 𝓢'(V, ℂ)) ⊆ Metric.closedBall 0 R) :
    fourierMultiplierCLM ℂ (bandSymbol hR) u = u := by
  rw [fourierMultiplierCLM_apply, smulLeftCLM_bandSymbol_eq_self hR hu,
    FourierTransform.fourierInv_fourier_eq]

/-- The Schwartz kernel `K_R = 𝓕⁻ (χ (R⁻¹ •))`, which reproduces functions whose transform is
supported in the closed ball of radius `R`. GAPS.md entry 3.10, Synopsis 3.10. -/
@[expose] def bandKernel {R : ℝ} (hR : 0 < R) : 𝓢(V, ℂ) :=
  𝓕⁻ (bandSymbol (V := V) hR)

/-- An `L^∞` function whose transform is supported in the closed ball of radius `R` agrees almost
everywhere with its convolution against `K_R`. GAPS.md entry 3.10, Synopsis 3.10. -/
theorem ae_eq_bandKernel_convolution {R : ℝ} (hR : 0 < R)
    {f : Lp ℂ ⊤ (volume : Measure V)}
    (hs : Distribution.dsupport ⇑(𝓕 (f : 𝓢'(V, ℂ)) : 𝓢'(V, ℂ)) ⊆ Metric.closedBall 0 R) :
    f =ᵐ[volume] ⇑(bandKernel hR) ⋆[lsmul ℝ ℂ] (f : V → ℂ) := by
  have h := ae_eq_fourierInv_convolution_of_fourierMultiplierCLM_eq
    (fourierMultiplierCLM_bandSymbol_eq_self hR hs)
  rw [bandKernel, SchwartzMap.fourierInv_coe]
  exact h


/-- The convolution of `K_R` with an `L^∞` function is smooth. GAPS.md entry 3.10, Synopsis 3.10. -/
theorem contDiff_bandKernel_convolution {R : ℝ} (hR : 0 < R) (f : Lp ℂ ⊤ (volume : Measure V)) :
    ContDiff ℝ ∞ (⇑(bandKernel hR) ⋆[lsmul ℝ ℂ] (f : V → ℂ)) :=
  contDiff_convolution_left_of_dominated _ ((bandKernel hR).smooth ⊤)
    (fun n _ ↦ (bandKernel hR).exists_integrable_norm_iteratedFDeriv_add_le n)
    (Lp.aestronglyMeasurable f) (Lp.ae_norm_le_norm_top f)

/-- The kernel at scale `R` is the `L¹`-normalised dilate `R^n K_1 (R ·)` of the kernel at scale
`1`. GAPS.md entry 3.10, Synopsis 3.10. -/
theorem bandKernel_apply {R : ℝ} (hR : 0 < R) (y : V) :
    bandKernel hR y = (R ^ finrank ℝ V) • bandKernel one_pos (R • y) := by
  have hsym : ⇑(bandSymbol (V := V) hR) = fun ξ ↦ bandSymbol (V := V) one_pos (R⁻¹ • ξ) := by
    ext ξ
    simp [bandSymbol_apply, bandCutoff_apply]
  rw [bandKernel, bandKernel, SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, hsym,
    TauCeti.fourierInv_comp_smul, inv_inv, inv_pow, abs_inv, inv_inv, abs_of_pos (by positivity)]

/-- The derivatives of the kernel scale as `‖D^m K_R y‖ = R^n R^m ‖D^m K_1 (R y)‖`.
GAPS.md entry 3.10, Synopsis 3.10. -/
theorem norm_iteratedFDeriv_bandKernel {R : ℝ} (hR : 0 < R) (m : ℕ) (y : V) :
    ‖iteratedFDeriv ℝ m (bandKernel hR) y‖ = R ^ finrank ℝ V *
      (R ^ m * ‖iteratedFDeriv ℝ m (bandKernel (V := V) one_pos) (R • y)‖) := by
  have hK : ContDiff ℝ m (bandKernel (V := V) one_pos) :=
    ((bandKernel one_pos).smooth ⊤).of_le (by exact_mod_cast le_top)
  have hdil : ⇑(bandKernel (V := V) hR) =
      fun y ↦ (R ^ finrank ℝ V) • bandKernel (V := V) one_pos (R • y) :=
    funext (bandKernel_apply hR)
  rw [hdil, iteratedFDeriv_const_smul_apply' (f := fun y ↦ bandKernel (V := V) one_pos (R • y))
      (hK.comp (contDiff_const_smul _)).contDiffAt,
    iteratedFDeriv_comp_const_smul _ hK, norm_smul, norm_smul, norm_pow, norm_pow,
    Real.norm_of_nonneg hR.le]

/-- The `L¹` norms of the derivatives of the kernel scale as `‖D^m K_R‖₁ = R^m ‖D^m K_1‖₁`.
GAPS.md entry 3.10, Synopsis 3.10. -/
theorem integral_norm_iteratedFDeriv_bandKernel {R : ℝ} (hR : 0 < R) (m : ℕ) :
    ∫ y, ‖iteratedFDeriv ℝ m (bandKernel (V := V) hR) y‖ =
      R ^ m * ∫ y, ‖iteratedFDeriv ℝ m (bandKernel (V := V) one_pos) y‖ := by
  simp_rw [norm_iteratedFDeriv_bandKernel hR m]
  rw [integral_const_mul, integral_const_mul,
    Measure.integral_comp_smul volume
      (fun z ↦ ‖iteratedFDeriv ℝ m (bandKernel (V := V) one_pos) z‖), smul_eq_mul,
    abs_of_pos (by positivity)]
  field_simp

/-- The derivatives of the convolution satisfy `‖D^m (K_R ⋆ f)(x)‖ ≤ ‖D^m K_R‖₁ ‖f‖_∞`.
GAPS.md entry 3.10, Synopsis 3.10. -/
theorem norm_iteratedFDeriv_bandKernel_convolution_le {R : ℝ} (hR : 0 < R) (m : ℕ)
    (f : Lp ℂ ⊤ (volume : Measure V)) (x : V) :
    ‖iteratedFDeriv ℝ m (⇑(bandKernel hR) ⋆[lsmul ℝ ℂ] (f : V → ℂ)) x‖ ≤
      (∫ y, ‖iteratedFDeriv ℝ m (bandKernel (V := V) hR) y‖) * ‖f‖ := by
  let L := ((compContinuousMultilinearMapL ℝ (fun _ : Fin m ↦ V) ℂ ℂ).comp
    (lsmul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ).flip).flip
  have hL : ∀ A b, ‖L A b‖ ≤ ‖A‖ * ‖b‖ := fun A b ↦ by
    simp only [L, flip_apply, comp_apply, compContinuousMultilinearMapL_apply]
    calc ‖((lsmul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ).flip b).compContinuousMultilinearMap A‖
        ≤ ‖(lsmul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ).flip b‖ * ‖A‖ :=
          norm_compContinuousMultilinearMap_le _ _
      _ ≤ ‖b‖ * ‖A‖ := by
          gcongr
          exact opNorm_le_bound _ (norm_nonneg b) fun a ↦ by
            rw [flip_apply, lsmul_apply, norm_smul, mul_comm]
      _ = ‖A‖ * ‖b‖ := mul_comm _ _
  have hc : Continuous (iteratedFDeriv ℝ m ⇑(bandKernel (V := V) hR)) :=
    (bandKernel (V := V) hR).smooth'.continuous_iteratedFDeriv (by simp)
  have hK : Integrable (iteratedFDeriv ℝ m ⇑(bandKernel (V := V) hR)) volume :=
    (integrable_norm_iff hc.aestronglyMeasurable).1
      ((bandKernel (V := V) hR).integrable_norm_iteratedFDeriv m)
  rw [iteratedFDeriv_convolution_left_of_dominated _ ((bandKernel hR).smooth ⊤)
    (fun n _ ↦ (bandKernel hR).exists_integrable_norm_iteratedFDeriv_add_le n)
    (Lp.aestronglyMeasurable f) (Lp.ae_norm_le_norm_top f) (N := ⊤) (by simp)]
  refine (norm_convolution_le_integral_norm_mul_norm L hK f x).trans ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_left (by positivity)
    (opNorm_le_bound₂ L zero_le_one fun A b ↦ by rw [one_mul]; exact hL A b)


end Measure

end SFIT.Fourier
