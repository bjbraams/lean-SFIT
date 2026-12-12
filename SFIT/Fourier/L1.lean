/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Fourier.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Inversion
import DLMFMathlib.Analysis.Fourier.DirichletJordan

/-!
# Inversion and uniqueness on `L¹`, and the Dirichlet–Jordan theorem

For integrable `f : V → E` on a finite-dimensional real inner product space, with Mathlib's
transform `𝓕 f (w) = ∫ e^{-2πi⟪v, w⟫} f(v) dv`:

* `SFIT.Fourier.ae_fourierInv_fourier_eq`: if also `𝓕 f` is integrable, then
  `𝓕⁻ (𝓕 f) = f` almost everywhere (Synopsis 1.9(a)).
* `SFIT.Fourier.integrable_fourier_of_nonneg`, `SFIT.Fourier.integral_fourier_eq_of_nonneg`:
  a positive-definite criterion, `f ∈ L¹` continuous at `0` with `𝓕 f ≥ 0` has `𝓕 f ∈ L¹`
  and `∫ 𝓕 f = f 0` (Synopsis 1.9(c)).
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

open GaussianFourier MeasureTheory Filter Topology Complex Module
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

/-! ### The positive-definite inversion criterion -/

/-- Damping a nonnegative Fourier value by a real Gaussian keeps it real.
GAPS 1.9, Synopsis 1.9(c). -/
private theorem cexp_neg_mul_sq_mul_fourier_eq_ofReal {f : V → ℂ} {ξ : V} (hpos : 0 ≤ 𝓕 f ξ)
    (t : ℝ) : Complex.exp (-t * ‖ξ‖ ^ 2) * 𝓕 f ξ =
      (Real.exp (-t * ‖ξ‖ ^ 2) * (𝓕 f ξ).re : ℂ) := by
  conv_lhs => rw [Complex.eq_re_of_ofReal_le hpos]
  push_cast
  rfl

/-- The norm of that damping is the corresponding real product. GAPS 1.9, Synopsis 1.9(c). -/
private theorem norm_cexp_neg_mul_sq_mul_fourier {f : V → ℂ} {ξ : V} (hpos : 0 ≤ 𝓕 f ξ)
    (t : ℝ) :
    ‖Complex.exp (-t * ‖ξ‖ ^ 2) * 𝓕 f ξ‖ = Real.exp (-t * ‖ξ‖ ^ 2) * (𝓕 f ξ).re := by
  rw [cexp_neg_mul_sq_mul_fourier_eq_ofReal hpos t, ← Complex.ofReal_mul]
  exact Complex.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (nonneg_iff.mp hpos).1)

/-- Gaussian damping does not increase the norm of a nonnegative Fourier value.
GAPS 1.9, Synopsis 1.9(c). -/
private theorem norm_cexp_neg_mul_sq_mul_fourier_le {f : V → ℂ} {ξ : V} (hpos : 0 ≤ 𝓕 f ξ)
    {t : ℝ} (ht : 0 ≤ t) : ‖Complex.exp (-t * ‖ξ‖ ^ 2) * 𝓕 f ξ‖ ≤ ‖𝓕 f ξ‖ := by
  rw [norm_cexp_neg_mul_sq_mul_fourier hpos t, ← Complex.re_eq_norm.2 hpos]
  refine mul_le_of_le_one_left (nonneg_iff.mp hpos).1 ?_
  exact Real.exp_le_one_iff.mpr <| mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sq_nonneg _)

/-- A centred complex Gaussian `exp(-b‖v‖²)` with `b > 0` is integrable. GAPS 1.9. -/
private theorem integrable_cexp_neg_ofReal_mul_sq_norm {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : V ↦ Complex.exp (-(b : ℂ) * ‖v‖ ^ 2)) := by
  refine (integrable_cexp_neg_mul_sq_norm_add (show 0 < (b : ℂ).re by simpa using hb)
    (0 : ℂ) (0 : V)).congr
    (ae_of_all _ fun v ↦ ?_)
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, add_zero]

/-- **Gaussian summability** (Synopsis 1.9(c); `GAPS.md` entry 1.9). For `c > 0` and integrable
`f`, damping `𝓕 f` by `exp(-c⁻¹ ‖·‖²)` gives the integral of `f` against the Gaussian
approximate identity `(πc)^{n/2} exp(-π²c‖x‖²)`, `n = dim V`. -/
theorem integral_cexp_neg_inv_sq_mul_fourier_eq {f : V → ℂ} (hf : Integrable f) {c : ℝ}
    (hc : 0 < c) :
    ∫ ξ : V, Complex.exp (-c⁻¹ * ‖ξ‖ ^ 2) * 𝓕 f ξ =
      ∫ x : V, ((π * c : ℂ) ^ (finrank ℝ V / 2 : ℂ) *
        Complex.exp (-π ^ 2 * c * ‖x‖ ^ 2)) * f x := by
  have hbre : 0 < (Complex.ofReal c⁻¹).re := by
    rw [Complex.ofReal_re]
    exact inv_pos.mpr hc
  let g : V → ℂ := fun v ↦ Complex.exp (-(c⁻¹ : ℝ) * ‖v‖ ^ 2)
  have J : Integrable g := integrable_cexp_neg_ofReal_mul_sq_norm (inv_pos.mpr hc)
  have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
    Real.continuous_fourierChar
    (by simpa only [innerₗ_apply_apply] using continuous_inner) hf J
  have hgauss (x : V) : 𝓕 g x =
      (π * c : ℂ) ^ (finrank ℝ V / 2 : ℂ) * Complex.exp (-π ^ 2 * c * ‖x‖ ^ 2) := by
    rw [fourier_gaussian_innerProductSpace hbre x]
    have hbase : (π : ℂ) / ↑(c⁻¹) = (π * c : ℂ) := by
      rw [Complex.ofReal_inv, div_inv_eq_mul]
    have hexp : (-π ^ 2 * ‖x‖ ^ 2 / ↑(c⁻¹) : ℂ) = (-π ^ 2 * c * ‖x‖ ^ 2 : ℂ) := by
      rw [Complex.ofReal_inv, div_inv_eq_mul]
      ring
    rw [hbase, hexp]
  have hbridge (φ : V → ℂ) (ξ : V) :
      VectorFourier.fourierIntegral 𝐞 volume (innerₗ V) φ ξ = 𝓕 φ ξ := by
    rw [Real.fourier_eq]
    simp only [VectorFourier.fourierIntegral, innerₗ_apply_apply]
  calc ∫ ξ, Complex.exp (-c⁻¹ * ‖ξ‖ ^ 2) * 𝓕 f ξ
      = ∫ ξ, 𝓕 f ξ * g ξ := by
        refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
        simp only [g, Complex.ofReal_inv, mul_comm]
    _ = ∫ x, f x * 𝓕 g x := by
        simpa only [hbridge, flip_innerₗ, smul_eq_mul] using hflip
    _ = ∫ x, ((π * c : ℂ) ^ (finrank ℝ V / 2 : ℂ) *
          Complex.exp (-π ^ 2 * c * ‖x‖ ^ 2)) * f x := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [hgauss x, mul_comm]

/-- `n ↦ (n + 1)⁻¹` tends to zero: Mathlib's `tendsto_one_div_add_atTop_nhds_zero_nat`. -/
private theorem tendsto_inv_natCast_add_one :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- The Gaussian damping of the transform of an integrable function is integrable.
GAPS 1.9, Synopsis 1.9(c). -/
private theorem integrable_cexp_neg_inv_nat_mul_fourier {f : V → ℂ} (hf : Integrable f)
    (n : ℕ) :
    Integrable (fun ξ : V ↦ Complex.exp (-((n : ℝ) + 1)⁻¹ * ‖ξ‖ ^ 2) * 𝓕 f ξ) := by
  have J := integrable_cexp_neg_ofReal_mul_sq_norm (V := V)
    (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)
  exact J.mul_bdd hf.continuous_fourier.aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ Real.norm_fourier_le_integral_norm f ξ)

/-- Along `c = n + 1`, the damped integrals tend to `f 0`. GAPS 1.9, Synopsis 1.9(c). -/
private theorem tendsto_integral_cexp_neg_inv_nat_mul_fourier {f : V → ℂ} (hf : Integrable f)
    (h0 : ContinuousAt f 0) :
    Tendsto (fun n : ℕ ↦ ∫ ξ : V, Complex.exp (-((n : ℝ) + 1)⁻¹ * ‖ξ‖ ^ 2) * 𝓕 f ξ)
      atTop (𝓝 (f 0)) := by
  have H : Tendsto (fun c : ℝ ↦ ∫ w : V, ((π * c : ℂ) ^ (finrank ℝ V / 2 : ℂ) *
      Complex.exp (-π ^ 2 * c * ‖w‖ ^ 2)) * f w) atTop (𝓝 (f 0)) := by
    simpa only [zero_sub, norm_neg, smul_eq_mul] using
      Real.tendsto_integral_gaussian_smul' hf (v := (0 : V)) h0
  refine (H.comp (tendsto_atTop_add_const_right atTop (1 : ℝ)
    tendsto_natCast_atTop_atTop)).congr fun n ↦ ?_
  exact (integral_cexp_neg_inv_sq_mul_fourier_eq hf (by positivity)).symm

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The real Gaussian factor `exp(-(n+1)⁻¹‖ξ‖²)` tends to one. GAPS 1.9. -/
private theorem tendsto_exp_neg_inv_nat_mul_sq (ξ : V) :
    Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) + 1)⁻¹ * ‖ξ‖ ^ 2)) atTop (𝓝 1) := by
  have hreal := tendsto_inv_natCast_add_one.neg.mul_const (‖ξ‖ ^ 2)
  rw [neg_zero, zero_mul] at hreal
  have h := (Real.continuous_exp.tendsto (0 : ℝ)).comp hreal
  rw [Real.exp_zero] at h
  exact h

/-- The Gaussian damping of `𝓕 f` tends to `𝓕 f` pointwise. GAPS 1.9, Synopsis 1.9(c). -/
private theorem tendsto_cexp_neg_inv_nat_mul_fourier {f : V → ℂ} (ξ : V) :
    Tendsto (fun n : ℕ ↦ Complex.exp (-((n : ℝ) + 1)⁻¹ * ‖ξ‖ ^ 2) * 𝓕 f ξ) atTop
      (𝓝 (𝓕 f ξ)) := by
  have h := ((Complex.continuous_ofReal.tendsto 1).comp
    (tendsto_exp_neg_inv_nat_mul_sq ξ)).mul_const (𝓕 f ξ)
  rw [Complex.ofReal_one, one_mul] at h
  refine h.congr fun n ↦ ?_
  simp only [Function.comp_apply, Complex.ofReal_exp]
  push_cast
  rfl

/-- The norms of the damped transform increase to `‖𝓕 f‖` where `𝓕 f ≥ 0`.
GAPS 1.9, Synopsis 1.9(c). -/
private theorem tendsto_eNorm_cexp_neg_inv_nat_mul_fourier {f : V → ℂ} {ξ : V}
    (hpos : 0 ≤ 𝓕 f ξ) :
    Tendsto (fun n : ℕ ↦ ‖Complex.exp (-((n : ℝ) + 1)⁻¹ * ‖ξ‖ ^ 2) * 𝓕 f ξ‖ₑ) atTop
      (𝓝 ‖𝓕 f ξ‖ₑ) := by
  have hmul := (tendsto_exp_neg_inv_nat_mul_sq ξ).mul_const (𝓕 f ξ).re
  rw [one_mul] at hmul
  have h := (ENNReal.continuous_ofReal.tendsto ((𝓕 f ξ).re)).comp hmul
  rw [Complex.re_eq_norm.2 hpos, ofReal_norm] at h
  refine h.congr fun n ↦ ?_
  rw [Function.comp_apply, ← ofReal_norm, norm_cexp_neg_mul_sq_mul_fourier hpos,
    Complex.re_eq_norm.2 hpos]

/-- The damped norms are monotone in `n` where `𝓕 f ≥ 0`. GAPS 1.9, Synopsis 1.9(c). -/
private theorem monotone_eNorm_cexp_neg_inv_nat_mul_fourier {f : V → ℂ} {ξ : V}
    (hpos : 0 ≤ 𝓕 f ξ) :
    Monotone fun n : ℕ ↦ ‖Complex.exp (-((n : ℝ) + 1)⁻¹ * ‖ξ‖ ^ 2) * 𝓕 f ξ‖ₑ := by
  intro m n hmn
  simp only [← ofReal_norm, norm_cexp_neg_mul_sq_mul_fourier hpos]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (nonneg_iff.mp hpos).1)
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ?_) (sq_nonneg _))
  exact inv_anti₀ (by positivity) (by simpa using hmn)

/-- The real parts of the damped integrals are the integrals of the damped norms.
GAPS 1.9, Synopsis 1.9(c). -/
private theorem re_integral_cexp_neg_inv_nat_mul_fourier {f : V → ℂ} (hf : Integrable f)
    (hpos : ∀ ξ, 0 ≤ 𝓕 f ξ) (n : ℕ) :
    (∫ ξ, Complex.exp (-((n : ℝ) + 1)⁻¹ * ‖ξ‖ ^ 2) * 𝓕 f ξ).re =
      ∫ ξ, ‖Complex.exp (-((n : ℝ) + 1)⁻¹ * ‖ξ‖ ^ 2) * 𝓕 f ξ‖ := by
  rw [← RCLike.re_eq_complex_re, ← integral_re (integrable_cexp_neg_inv_nat_mul_fourier hf n)]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [RCLike.re_eq_complex_re, norm_cexp_neg_mul_sq_mul_fourier (hpos ξ),
    cexp_neg_mul_sq_mul_fourier_eq_ofReal (hpos ξ), ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **The positive-definite criterion, integrability** (Synopsis 1.9(c); `GAPS.md` entry 1.9).
If `f ∈ L¹(V)` is continuous at `0` and `𝓕 f(ξ) ≥ 0` for every `ξ`, then `𝓕 f` is integrable.
The synopsis also assumes `f ∈ L^∞`; that hypothesis is not needed. Grafakos, *Classical
Fourier Analysis*, Exercise 2.2.7(b), p. 117. -/
theorem integrable_fourier_of_nonneg {f : V → ℂ} (hf : Integrable f)
    (h0 : ContinuousAt f 0) (hpos : ∀ ξ, 0 ≤ 𝓕 f ξ) : Integrable (𝓕 f) := by
  let F : ℕ → V → ℂ := fun n ξ ↦ Complex.exp (-((n : ℝ) + 1)⁻¹ * ‖ξ‖ ^ 2) * 𝓕 f ξ
  have hint : ∀ n, Integrable (F n) := integrable_cexp_neg_inv_nat_mul_fourier hf
  have hre : Tendsto (fun n ↦ ∫ ξ, ‖F n ξ‖) atTop (𝓝 (f 0).re) :=
    ((Complex.continuous_re.tendsto (f 0)).comp
      (tendsto_integral_cexp_neg_inv_nat_mul_fourier hf h0)).congr fun n ↦
        re_integral_cexp_neg_inv_nat_mul_fourier hf hpos n
  have hlin := lintegral_tendsto_of_tendsto_of_monotone
    (fun n ↦ (hint n).aestronglyMeasurable.eNorm)
    (ae_of_all _ fun ξ ↦ monotone_eNorm_cexp_neg_inv_nat_mul_fourier (hpos ξ))
    (ae_of_all _ fun ξ ↦ tendsto_eNorm_cexp_neg_inv_nat_mul_fourier (hpos ξ))
  have hlin' : Tendsto (fun n ↦ ∫⁻ ξ, ‖F n ξ‖ₑ) atTop (𝓝 (ENNReal.ofReal (f 0).re)) := by
    refine ((ENNReal.continuous_ofReal.tendsto (f 0).re).comp hre).congr fun n ↦ ?_
    simpa [Function.comp_apply] using ofReal_integral_norm_eq_lintegral_eNorm (hint n)
  refine ⟨hf.continuous_fourier.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, tendsto_nhds_unique hlin hlin']
  exact ENNReal.ofReal_lt_top

/-- **The positive-definite inversion criterion** (Synopsis 1.9(c); `GAPS.md` entry 1.9). If
`f ∈ L¹(V)` is continuous at `0` and `𝓕 f(ξ) ≥ 0` for every `ξ`, then `f(0) = ∫ 𝓕 f`, the
integral being a Lebesgue integral by `integrable_fourier_of_nonneg`. Grafakos, *Classical
Fourier Analysis*, Exercise 2.2.7(b), p. 117. -/
theorem integral_fourier_eq_of_nonneg {f : V → ℂ} (hf : Integrable f)
    (h0 : ContinuousAt f 0) (hpos : ∀ ξ, 0 ≤ 𝓕 f ξ) : ∫ ξ, 𝓕 f ξ = f 0 := by
  refine tendsto_nhds_unique (tendsto_integral_cexp_neg_inv_nat_mul_fourier hf h0) ?_ |>.symm
  refine tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖𝓕 f ξ‖)
    (fun n ↦ (integrable_cexp_neg_inv_nat_mul_fourier hf n).aestronglyMeasurable)
    (integrable_fourier_of_nonneg hf h0 hpos).norm ?_ ?_
  · intro n
    exact ae_of_all _ fun ξ ↦
      norm_cexp_neg_mul_sq_mul_fourier_le (hpos ξ) (inv_nonneg.mpr (by positivity))
  · exact ae_of_all _ fun ξ ↦ tendsto_cexp_neg_inv_nat_mul_fourier ξ

end Inversion

/-! ### The Dirichlet–Jordan theorem -/

/-- The Dirichlet kernel identity `2R sinc(2πRu) = sin(2πRu)/(πu)` for `u ≠ 0`.
GAPS and Synopsis 1.10. -/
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
