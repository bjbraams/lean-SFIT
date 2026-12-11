/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Fourier.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Inversion
import DLMFMathlib.Analysis.Fourier.DirichletJordan

/-!
# Inversion and uniqueness on `L¹`, and the Dirichlet–Jordan theorem

For integrable `f : V → E` on a finite-dimensional real inner product space, with Mathlib's
transform `𝓕 f (w) = ∫ e^{-2πi⟪v, w⟫} f(v) dv`:

* `SFIT.Fourier.ae_fourierInv_fourier_eq`: if also `𝓕 f` is integrable, then
  `𝓕⁻ (𝓕 f) = f` almost everywhere (Synopsis 1.9(a)).
* `SFIT.Fourier.integrable_fourier_of_nonneg`: a positive-definite criterion, `f ∈ L¹`
  continuous at `0` with `𝓕 f ≥ 0` has `𝓕 f ∈ L¹` and `f 0 = ∫ 𝓕 f` (Synopsis 1.9(c)).
* `SFIT.Fourier.tendsto_intervalIntegral_fourier_of_boundedVariationOn`: the Dirichlet–Jordan
  theorem, `lim_{R→∞} ∫_{-R}^{R} 𝓕 f(ξ) e^{2πixξ} dξ = (f(x+0) + f(x-0))/2` for `f ∈ L¹(ℝ)` of
  bounded variation near `x` (Synopsis 1.10).

Uniqueness on `L¹` (Synopsis 1.9(b)) is lean-DLMF's proved
`MeasureTheory.Integrable.ae_eq_zero_of_fourier_eq_zero` and `ae_eq_of_fourier_eq`
(`DLMFMathlib.Analysis.Fourier.L1Uniqueness`), for general `V` and `E`; the pointwise
inversion at points of continuity is Mathlib's
`MeasureTheory.Integrable.fourierInv_fourier_eq`. The one-sided limits of a function of bounded
variation exist by Mathlib's `BoundedVariationOn.exists_tendsto_right` and
`BoundedVariationOn.exists_tendsto_left`.

The almost-everywhere inversion goes through Tau Ceti's identification of the distributional
Fourier transform of an `Lᵖ` function (`MeasureTheory.Lp.fourier_toTemperedDistribution_apply`,
`MeasureTheory.Lp.ae_eq_fourierInv_of_fourier_eq`). The Dirichlet–Jordan theorem combines Tau
Ceti's sinc formula for truncated inverse integrals
(`MeasureTheory.Integrable.intervalIntegral_fourierInv_fourier_eq_integral_sinc`) with
lean-DLMF's Dirichlet–Jordan limit `Real.tendsto_integral_mul_sin_div_of_boundedVariationOn`
(`DLMFMathlib.Analysis.Fourier.DirichletJordan`).

`GAPS.md` entries 1.9 and 1.10. Grafakos, *Classical Fourier Analysis*, Exercise 2.2.6(c) and
Exercise 2.2.7(b), p. 117; Bochner–Chandrasekharan, *Fourier Transforms*, Chapter I, §§5–6,
pp. 10–11; Debnath–Bhatta, *Integral Transforms and Their Applications*, Theorem 2.2.1, p. 17.
-/

public noncomputable section

open MeasureTheory Filter Topology Complex
open scoped FourierTransform Real ComplexOrder SchwartzMap

namespace SFIT.Fourier

section Inversion

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Almost-everywhere Fourier inversion on `L¹`** (Synopsis 1.9(a); `GAPS.md` entry 1.9). If
`f` and `𝓕 f` are integrable, then `∫ 𝓕 f(ξ) e^{2πi⟪x, ξ⟫} dξ = f(x)` for almost every `x`. No
continuity of `f` is assumed. Grafakos, *Classical Fourier Analysis*, Exercise 2.2.6(c), p. 117;
Bochner–Chandrasekharan, *Fourier Transforms*, Chapter I, §5, p. 10. -/
theorem ae_fourierInv_fourier_eq {f : V → E} (hf : Integrable f) (hf' : Integrable (𝓕 f)) :
    𝓕⁻ (𝓕 f) =ᵐ[volume] f := by
  set u : Lp E 1 (volume : Measure V) := hf.toL1 f
  set v : Lp E 1 (volume : Measure V) := hf'.toL1 (𝓕 f)
  have h : 𝓕 (u : 𝓢'(V, E)) = (v : 𝓢'(V, E)) := by
    ext φ
    rw [Lp.fourier_toTemperedDistribution_apply u hf (hf.coeFn_toL1),
      Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hf'.coeFn_toL1.mono fun x hx => by simp only [v, hx])
  have hinv : 𝓕⁻ (v : V → E) = 𝓕⁻ (𝓕 f) := funext (Real.fourierInv_congr_ae hf'.coeFn_toL1)
  have hu := Lp.ae_eq_fourierInv_of_fourier_eq h
  rw [hinv] at hu
  exact hu.symm.trans hf.coeFn_toL1

/-- **The positive-definite inversion criterion** (Synopsis 1.9(c); `GAPS.md` entry 1.9). If
`f ∈ L¹(V)` is continuous at `0` and `𝓕 f(ξ) ≥ 0` for every `ξ`, then `𝓕 f` is integrable and
`f(0) = ∫ 𝓕 f`. The synopsis also assumes `f ∈ L^∞`; that hypothesis is not needed. Grafakos,
*Classical Fourier Analysis*, Exercise 2.2.7(b), p. 117. -/
theorem integrable_fourier_of_nonneg {f : V → ℂ} (hf : Integrable f)
    (h0 : ContinuousAt f 0) (hpos : ∀ ξ, 0 ≤ 𝓕 f ξ) :
    Integrable (𝓕 f) ∧ ∫ ξ, 𝓕 f ξ = f 0 := by
  sorry

end Inversion

/-! ### The Dirichlet–Jordan theorem -/

/-- The Dirichlet kernel identity `2R sinc(2πRu) = sin(2πRu)/(πu)` for `u ≠ 0`. -/
theorem two_mul_mul_sinc_eq_sin_div {R u : ℝ} (hu : u ≠ 0) :
    2 * R * Real.sinc (2 * π * R * u) = Real.sin (2 * π * R * u) / (π * u) := by
  rcases eq_or_ne R 0 with rfl | hR
  · simp
  · rw [Real.sinc_of_ne_zero (by positivity)]
    field_simp

/-- **The Dirichlet–Jordan theorem for Fourier integrals** (Synopsis 1.10; `GAPS.md`
entry 1.10). Let `f ∈ L¹(ℝ)`, `δ > 0`, and let `f` have bounded variation on `[x - δ, x + δ]`,
with one-sided limits `f(x+0) = a` and `f(x-0) = b` (which exist by
`BoundedVariationOn.exists_tendsto_right` and `exists_tendsto_left`). Then the symmetric partial
inverse integrals converge: `∫_{-R}^{R} e^{2πixξ} 𝓕 f(ξ) dξ → (a + b)/2` as `R → ∞`. The limit
must be taken symmetrically. Debnath–Bhatta, *Integral Transforms and Their Applications*,
Theorem 2.2.1, p. 17, under Jordan's bounded-variation criterion. -/
theorem tendsto_intervalIntegral_fourier_of_boundedVariationOn {f : ℝ → ℂ}
    (hf : Integrable f) {x δ : ℝ} (hδ : 0 < δ)
    (hbv : BoundedVariationOn f (Set.Icc (x - δ) (x + δ))) {a b : ℂ}
    (ha : Tendsto f (𝓝[>] x) (𝓝 a)) (hb : Tendsto f (𝓝[<] x) (𝓝 b)) :
    Tendsto (fun R : ℝ => ∫ ξ in -R..R, Complex.exp (2 * π * Complex.I * x * ξ) * 𝓕 f ξ)
      atTop (𝓝 ((a + b) / 2)) := by
  refine (Real.tendsto_integral_mul_sin_div_of_boundedVariationOn hf hδ hbv ha hb).comp
    (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < 2 * π)) |>.congr fun R => ?_
  dsimp only [Function.comp_apply, id]
  have hlhs : (∫ ξ in -R..R, Complex.exp (2 * π * Complex.I * x * ξ) * 𝓕 f ξ) =
      ∫ t in -R..R, 𝐞 (t * x) • 𝓕 f t :=
    intervalIntegral.integral_congr fun ξ _ => by
      rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
      congr 2
      push_cast
      ring
  rw [hlhs, hf.intervalIntegral_fourierInv_fourier_eq_integral_sinc x R,
    ← integral_sub_left_eq_self _ volume x]
  refine integral_congr_ae ?_
  filter_upwards [volume.ae_ne 0] with u hu
  rw [smul_eq_mul, mul_comm, sub_sub_cancel, ← two_mul_mul_sinc_eq_sin_div hu]
  push_cast
  ring

end SFIT.Fourier
