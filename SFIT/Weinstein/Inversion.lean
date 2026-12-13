/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Weinstein.Decay
public import SFIT.Hankel.Inversion

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.Inversion

/-!
# Inversion and Plancherel for the Weinstein transform

Notation as in `SFIT.Weinstein.Basic.Kernel`: `x = (x', x_d) ∈ E × ℝ`, `d - 1 = finrank ℝ E`,
`μ_α = weinsteinMeasure E α` with constant `A_α = (2π)^{-(d-1)/2} / (2^α Γ(α+1))`,
`Λ_α = weinsteinKernel α`, `𝓕_α = weinsteinTransform α` and `𝒥_α = SFIT.Hankel.besselJNormalized α`.

## Main results

* `SFIT.Weinstein.weinsteinTransform_weinsteinTransform_neg_fst` (16.6(ii)): inversion on `𝒮_*`,
  `𝓕_α (ξ ↦ 𝓕_α φ (-ξ', ξ_d)) = φ` on `x_d > 0`.
* `SFIT.Weinstein.integral_mul_conj_weinsteinTransform` (16.6(iii), Synopsis 16.8): Plancherel on
  `𝒮_*`.
* `SFIT.Weinstein.weinsteinTransform_inversion` (16.6(i)): almost-everywhere inversion for
  `φ ∈ L¹_α` with `𝓕_α φ ∈ L¹_α`.
* `SFIT.Weinstein.weinsteinTransform_mem_weinsteinSchwartz` (16.6(ii)) and
  `SFIT.Weinstein.exists_linearIsometryEquiv_eq_weinsteinTransform` (16.6(iii)) are admitted.

On `𝒮_*` the transform decays rapidly (`SFIT.Weinstein.Decay`), so Fubini splits the inversion
integral into Fourier inversion in `x'` (Mathlib's `Integrable.fourierInv_fourier_eq`, after the
rescaling `ξ' = 2π v`) and the inversion of the normalized Hankel transform in `x_d`
(`SFIT.Hankel.integral_rpow_mul_besselJNormalized_mul_integral`, from Hankel's inversion theorem
10.2 with `ν = α`). The `L¹` statement follows by duality against `𝒮_*` and the fundamental lemma
of the calculus of variations.

Synopsis 16.6 and 16.8; GAPS entry 16.6 (family 16.6, 16.8). Upadhyay–Sartaj, §4, pp. 34–38.
-/

public section

open MeasureTheory Set Filter Complex
open scoped RealInnerProductSpace Topology SchwartzMap ContDiff FourierTransform

noncomputable section

namespace SFIT.Weinstein

open SFIT.Hankel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Fourier inversion with the kernel `e^{-i ⟪u, w⟫}`: if `T` is continuous and integrable on `E`,
`P (w) = ∫ e^{-i ⟪u, w⟫} T (u) du` and `P` is integrable, then
`∫ e^{i ⟪w, x⟫} P (w) dw = (2π)^{d-1} T (x)`, from Mathlib's `Integrable.fourierInv_fourier_eq`
after the rescaling `w = 2π v`. GAPS entry 16.6; Synopsis 16.6. -/
theorem integral_cexp_inner_mul_of_integral_cexp_neg {T P : E → ℂ} (hT : Continuous T)
    (hTi : Integrable T) (hP : ∀ w, ∫ u, exp (-(I * ⟪u, w⟫)) * T u = P w) (hPi : Integrable P)
    (x : E) : ∫ w, exp (I * ⟪w, x⟫) * P w =
      ((2 * Real.pi) ^ Module.finrank ℝ E : ℝ) * T x := by
  have hF : ∀ v, 𝓕 T v = P ((2 * Real.pi) • v) := fun v ↦ by
    rw [← hP, integral_cexp_inner_mul_eq_fourier_apply, smul_smul,
      inv_mul_cancel₀ (by positivity), one_smul]
  have hFi : Integrable (𝓕 T) := by
    rw [funext hF]
    exact hPi.comp_smul (by positivity)
  have hinv := hTi.fourierInv_fourier_eq hFi hT.continuousAt (v := x)
  rw [Real.fourierInv_eq'] at hinv
  simp only [hF] at hinv
  have hc := Measure.integral_comp_smul (μ := (volume : Measure E))
    (fun w ↦ exp (I * ⟪w, x⟫) * P w) (2 * Real.pi)
  have e : (fun v : E ↦ exp (I * ⟪(2 * Real.pi) • v, x⟫) * P ((2 * Real.pi) • v)) =
      fun v ↦ exp ((↑(2 * Real.pi * ⟪v, x⟫)) * I) • P ((2 * Real.pi) • v) := by
    funext v
    rw [smul_eq_mul, real_inner_smul_left]
    congr 2
    push_cast
    ring
  rw [e, hinv] at hc
  rw [hc, abs_inv, abs_pow, abs_of_pos (by positivity), Complex.real_smul, ← mul_assoc,
    ← ofReal_mul, mul_inv_cancel₀ (by positivity), ofReal_one, one_mul]

/-- For `α > -1/2` and `m > 2α + 2`, `y^{2α+1} (1 + |y|)^{-m}` is integrable on `(0, ∞)`. GAPS entry
16.6; Synopsis 16.6. -/
theorem integrableOn_rpow_mul_one_add_abs_rpow {α : ℝ} (hα : -1 / 2 < α) {m : ℕ}
    (hm : 2 * α + 2 < (m : ℝ)) :
    IntegrableOn (fun y : ℝ ↦ ((y ^ (2 * α + 1) : ℝ) : ℂ) * (((1 + |y|) ^ (-(m : ℝ)) : ℝ) : ℂ))
      (Ioi 0) :=
  integrable_weinsteinWeight_iff.mp (integrable_one_add_abs_rpow_weinsteinWeight hα hm).ofReal

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `|g (x)| ≤ C₀ (1 + ‖x'‖)^{-k} (1 + |x_d|)^{-m}`, then for `y > 0`
`|y^{2α+1} 𝒥_α (y s) g (u, y)| ≤ (1 + ‖u‖)^{-k} C₀ y^{2α+1} (1 + |y|)^{-m}`, since `|𝒥_α| ≤ 1` on
the real line. GAPS entry 16.6; Synopsis 16.6. -/
theorem norm_rpow_mul_besselJNormalized_mul_le {α : ℝ} (hα : -1 / 2 < α) {g : 𝓢(E × ℝ, ℂ)}
    {C₀ : ℝ} {k m : ℕ}
    (hC₀ : ∀ x : E × ℝ, ‖g x‖ ≤ C₀ * ((1 + ‖x.1‖) ^ (-(k : ℝ)) * (1 + |x.2|) ^ (-(m : ℝ))))
    (u : E) (s : ℝ) {y : ℝ} (hy : 0 < y) :
    ‖((y ^ (2 * α + 1) : ℝ) : ℂ) * besselJNormalized α (y * s) * g (u, y)‖ ≤
      (1 + ‖u‖) ^ (-(k : ℝ)) *
        (C₀ * ‖((y ^ (2 * α + 1) : ℝ) : ℂ) * (((1 + |y|) ^ (-(m : ℝ)) : ℝ) : ℂ)‖) := by
  have hj : ‖besselJNormalized α ((y : ℂ) * s)‖ ≤ 1 := by
    rw [← ofReal_mul]; exact norm_besselJNormalized_real_le_one hα _
  have hg := hC₀ (u, y)
  have hp : 0 ≤ y ^ (2 * α + 1) := Real.rpow_nonneg hy.le _
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + |y|) _)]
  calc y ^ (2 * α + 1) * ‖besselJNormalized α (↑y * ↑s)‖ * ‖g (u, y)‖
      ≤ y ^ (2 * α + 1) * 1 * (C₀ * ((1 + ‖u‖) ^ (-(k : ℝ)) * (1 + |y|) ^ (-(m : ℝ)))) := by
        gcongr
    _ = _ := by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Decay in `u` of the partial normalized Hankel transform of a Schwartz function `g`:
`|∫₀^∞ y^{2α+1} 𝒥_α (y s) g (u, y) dy| ≤ C (1 + ‖u‖)^{-k}` uniformly in `s`. GAPS entry 16.6;
Synopsis 16.6. -/
theorem exists_norm_integral_rpow_mul_besselJNormalized_le {α : ℝ} (hα : -1 / 2 < α)
    (g : 𝓢(E × ℝ, ℂ)) (k : ℕ) : ∃ C, ∀ (u : E) (s : ℝ),
      ‖∫ y in Ioi (0 : ℝ), ((y ^ (2 * α + 1) : ℝ) : ℂ) * besselJNormalized α (y * s) * g (u, y)‖
        ≤ C * (1 + ‖u‖) ^ (-(k : ℝ)) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * α + 2)
  obtain ⟨C₀, hC₀⟩ := exists_norm_le_decay g k m
  have hb := (integrableOn_rpow_mul_one_add_abs_rpow hα hm).norm.const_mul C₀
  refine ⟨∫ y in Ioi (0 : ℝ), C₀ * ‖((y ^ (2 * α + 1) : ℝ) : ℂ) *
    (((1 + |y|) ^ (-(m : ℝ)) : ℝ) : ℂ)‖, fun u s ↦ ?_⟩
  rw [mul_comm _ ((1 + ‖u‖) ^ _), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hb.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact norm_rpow_mul_besselJNormalized_mul_le hα hC₀ u s hy

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Continuity in `u` of the partial normalized Hankel transform
`u ↦ ∫₀^∞ y^{2α+1} 𝒥_α (y s) g (u, y) dy` of a Schwartz function `g`, by dominated convergence.
GAPS entry 16.6; Synopsis 16.6. -/
theorem continuous_integral_rpow_mul_besselJNormalized {α : ℝ} (hα : -1 / 2 < α)
    (g : 𝓢(E × ℝ, ℂ)) (s : ℝ) : Continuous fun u : E ↦
      ∫ y in Ioi (0 : ℝ), ((y ^ (2 * α + 1) : ℝ) : ℂ) * besselJNormalized α (y * s) * g (u, y) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * α + 2)
  obtain ⟨C₀, hC₀⟩ := exists_norm_le_decay g 0 m
  have hb := (integrableOn_rpow_mul_one_add_abs_rpow hα hm).norm.const_mul C₀
  have hcont : ∀ y : ℝ, Continuous fun u : E ↦
      ((y ^ (2 * α + 1) : ℝ) : ℂ) * besselJNormalized α (y * s) * g (u, y) := fun y ↦
    continuous_const.mul (g.continuous.comp (by fun_prop))
  refine continuous_of_dominated (fun u ↦ ?_) (fun u ↦ ?_) hb (ae_of_all _ hcont)
  · refine Continuous.aestronglyMeasurable ?_
    exact ((continuous_ofReal.comp (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))).mul
      ((differentiable_besselJNormalized _).continuous.comp (by fun_prop))).mul
      (g.continuous.comp (by fun_prop))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have := norm_rpow_mul_besselJNormalized_mul_le hα hC₀ u s hy
    simpa using this

/-- Fubini for the transform of `φ ∈ 𝒮_*` with even representative `g`, inner integral in `x_d`:
`𝓕_α φ (η) = A_α ∫_E e^{-i ⟪u, η'⟫} ∫₀^∞ y^{2α+1} 𝒥_α (y η_d) g (u, y) dy du`. GAPS entry 16.6;
Synopsis 16.6. -/
theorem weinsteinTransform_eq_integral_cexp_mul {α : ℝ} (hα : -1 / 2 < α) {φ : E × ℝ → ℂ}
    {g : 𝓢(E × ℝ, ℂ)} (hφg : ∀ x, 0 < x.2 → φ x = g x) (η : E × ℝ) :
    weinsteinTransform α φ η = ((((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ /
        (2 ^ α * Real.Gamma (α + 1)) : ℝ) : ℂ) *
      ∫ u, exp (-(I * ⟪u, η.1⟫)) * ∫ y in Ioi (0 : ℝ),
        ((y ^ (2 * α + 1) : ℝ) : ℂ) * besselJNormalized α (y * η.2) * g (u, y) := by
  have hα1 : -1 < α := by linarith
  have h2 : weinsteinTransform α φ η =
      ∫ x, weinsteinKernel α x (η.1, (η.2 : ℂ)) * g x ∂weinsteinMeasure E α := by
    refine integral_congr_ae ?_
    filter_upwards [ae_weinsteinMeasure_snd_pos α] with x hx
    rw [hφg x hx]
  rw [h2, integral_weinsteinMeasure_eq_integral_integral hα1
    (integrable_weinsteinKernel_mul hα η (integrable_schwartz_weinsteinMeasure hα g))]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [weinsteinKernel_def]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For a Schwartz function `g` on `E × ℝ`, `u ∈ E` and `β > 0`, `y ↦ y^β g (u, y)` is integrable
on `(0, ∞)`. GAPS entry 16.6; Synopsis 16.6. -/
theorem integrableOn_rpow_mul_schwartz_slice (g : 𝓢(E × ℝ, ℂ)) (u : E) {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun y : ℝ ↦ ((y ^ β : ℝ) : ℂ) * g (u, y)) (Ioi 0) := by
  have hα : -1 / 2 < (β - 1) / 2 := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * ((β - 1) / 2) + 2)
  obtain ⟨C₀, hC₀⟩ := exists_norm_le_decay g 0 m
  have hb := (integrableOn_rpow_mul_one_add_abs_rpow hα hm).norm.const_mul C₀
  rw [show 2 * ((β - 1) / 2) + 1 = β by ring] at hb
  refine hb.mono' ((continuous_ofReal.comp (continuous_id.rpow_const fun _ ↦
    Or.inr hβ.le)).mul (g.continuous.comp (by fun_prop))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
  have h := hC₀ (u, y)
  simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, one_mul] at h
  simp only [norm_mul, Complex.norm_real]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + |y|) _)]
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)

/-- For `α > -1/2`, `φ ∈ 𝒮_*` and real `s`, the slice `w ↦ 𝓕_α φ (w, s)` is integrable on `E`.
GAPS entry 16.6; Synopsis 16.6. -/
theorem integrable_weinsteinTransform_slice {α : ℝ} (hα : -1 / 2 < α) {φ : E × ℝ → ℂ}
    (hφ : φ ∈ weinsteinSchwartz E) (s : ℝ) :
    Integrable (fun w : E ↦ weinsteinTransform α φ (w, s)) := by
  obtain ⟨C, hC⟩ := exists_norm_weinsteinTransform_le_decay hα hφ
    (Module.finrank ℝ E + 1) 0
  have hφi := memLp_one_iff_integrable.mp (memLp_of_mem_weinsteinSchwartz hα (p := 1) hφ)
  refine ((integrable_one_add_norm (μ := (volume : Measure E))
    (r := ((Module.finrank ℝ E + 1 : ℕ) : ℝ)) (by push_cast; linarith)).const_mul C).mono'
    ((continuous_weinsteinTransform hα hφi).comp (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun w ↦ ?_)
  have h := hC (w, s)
  simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at h
  exact h

/-- For `α > -1/2` and `φ ∈ 𝒮_*`, `ξ ↦ 𝓕_α φ (-ξ', ξ_d)` is in `L¹_α`. GAPS entry 16.6;
Synopsis 16.6. -/
theorem integrable_weinsteinTransform_neg_fst {α : ℝ} (hα : -1 / 2 < α) {φ : E × ℝ → ℂ}
    (hφ : φ ∈ weinsteinSchwartz E) :
    Integrable (fun ξ : E × ℝ ↦ weinsteinTransform α φ (-ξ.1, ξ.2)) (weinsteinMeasure E α) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * α + 2)
  obtain ⟨C, hC⟩ := exists_norm_weinsteinTransform_le_decay hα hφ (Module.finrank ℝ E + 1) m
  have hφi := memLp_one_iff_integrable.mp (memLp_of_mem_weinsteinSchwartz hα (p := 1) hφ)
  refine ((integrable_decay_weinsteinMeasure hα hm).const_mul C).mono'
    ((continuous_weinsteinTransform hα hφi).comp (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ ?_)
  have h := hC (-ξ.1, ξ.2)
  rwa [norm_neg] at h

/-- Fourier inversion in `x'` for the transform of `φ ∈ 𝒮_*` with even representative `g`:
`∫_E e^{i ⟪w, u⟫} 𝓕_α φ (w, s) dw = A_α (2π)^{d-1} ∫₀^∞ y^{2α+1} 𝒥_α (y s) g (u, y) dy`. GAPS entry
16.6; Synopsis 16.6. -/
theorem integral_cexp_inner_mul_weinsteinTransform {α : ℝ} (hα : -1 / 2 < α) {φ : E × ℝ → ℂ}
    {g : 𝓢(E × ℝ, ℂ)} (hφ : φ ∈ weinsteinSchwartz E) (hφg : ∀ x, 0 < x.2 → φ x = g x)
    (u : E) (s : ℝ) :
    ∫ w, exp (I * ⟪w, u⟫) * weinsteinTransform α φ (w, s) =
      ((((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ /
        (2 ^ α * Real.Gamma (α + 1)) : ℝ) : ℂ) * ((2 * Real.pi) ^ Module.finrank ℝ E : ℝ) *
      ∫ y in Ioi (0 : ℝ), ((y ^ (2 * α + 1) : ℝ) : ℂ) * besselJNormalized α (y * s) * g (u, y) := by
  set A : ℂ := ((((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ /
    (2 ^ α * Real.Gamma (α + 1)) : ℝ) : ℂ)
  have hA : A ≠ 0 := ofReal_ne_zero.mpr (weinsteinConstant_pos (E := E) (by linarith)).ne'
  obtain ⟨C, hC⟩ := exists_norm_integral_rpow_mul_besselJNormalized_le hα g
    (Module.finrank ℝ E + 1)
  have hTi : Integrable fun u : E ↦ ∫ y in Ioi (0 : ℝ),
      ((y ^ (2 * α + 1) : ℝ) : ℂ) * besselJNormalized α (y * s) * g (u, y) :=
    ((integrable_one_add_norm (μ := (volume : Measure E))
      (r := ((Module.finrank ℝ E + 1 : ℕ) : ℝ)) (by push_cast; linarith)).const_mul C).mono'
      (continuous_integral_rpow_mul_besselJNormalized hα g s).aestronglyMeasurable
      (ae_of_all _ fun u ↦ hC u s)
  have hP : ∀ w : E, weinsteinTransform α φ (w, s) = A * ∫ u, exp (-(I * ⟪u, w⟫)) *
      ∫ y in Ioi (0 : ℝ), ((y ^ (2 * α + 1) : ℝ) : ℂ) * besselJNormalized α (y * s) * g (u, y) :=
    fun w ↦ weinsteinTransform_eq_integral_cexp_mul hα hφg (w, s)
  have h := integral_cexp_inner_mul_of_integral_cexp_neg
    (continuous_integral_rpow_mul_besselJNormalized hα g s) hTi (fun w ↦ rfl)
    (((integrable_weinsteinTransform_slice hα hφ s).const_mul A⁻¹).congr
      (ae_of_all _ fun w ↦ by
        dsimp only; rw [hP w, ← mul_assoc, inv_mul_cancel₀ hA, one_mul])) u
  simp only [hP, mul_left_comm _ A, integral_const_mul, h]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The normalizing constants match: `A_α² (2π)^{d-1} (2^α Γ(α+1))² = 1` for `α > -1`. GAPS entry
16.6; Synopsis 16.6. -/
theorem weinsteinConstant_sq_mul {α : ℝ} (hα : -1 < α) :
    (((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ / (2 ^ α * Real.Gamma (α + 1))) ^ 2 *
      (2 * Real.pi) ^ Module.finrank ℝ E * (2 ^ α * Real.Gamma (α + 1)) ^ 2 = 1 := by
  have hG := Real.Gamma_pos_of_pos (show 0 < α + 1 by linarith)
  have hp : ((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2)) ^ 2 =
      (2 * Real.pi) ^ Module.finrank ℝ E := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have h2 : 0 < (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) := by positivity
  rw [div_pow, inv_pow, hp]
  field_simp

/-- The inner `x'`-integral of the inversion integral on `𝒮_*`:
`∫_E Λ_α ((w, s), x) 𝓕_α φ (-w, s) dw = A_α (2π)^{d-1} 𝒥_α (s x_d)
∫₀^∞ y^{2α+1} 𝒥_α (y s) g (x', y) dy`. GAPS entry 16.6; Synopsis 16.6. -/
theorem integral_weinsteinKernel_mul_weinsteinTransform_neg_fst {α : ℝ} (hα : -1 / 2 < α)
    {φ : E × ℝ → ℂ} {g : 𝓢(E × ℝ, ℂ)} (hφ : φ ∈ weinsteinSchwartz E)
    (hφg : ∀ x, 0 < x.2 → φ x = g x) (x : E × ℝ) (s : ℝ) :
    ∫ w, weinsteinKernel α (w, s) (x.1, (x.2 : ℂ)) * weinsteinTransform α φ (-w, s) =
      ((((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ /
        (2 ^ α * Real.Gamma (α + 1)) : ℝ) : ℂ) * ((2 * Real.pi) ^ Module.finrank ℝ E : ℝ) *
      (besselJNormalized α (s * x.2) * ∫ y in Ioi (0 : ℝ),
        ((y ^ (2 * α + 1) : ℝ) : ℂ) * besselJNormalized α (y * s) * g (x.1, y)) := by
  have hneg := integral_neg_eq_self
    (fun w : E ↦ exp (I * ⟪w, x.1⟫) * weinsteinTransform α φ (w, s)) volume
  rw [integral_cexp_inner_mul_weinsteinTransform hα hφ hφg x.1 s] at hneg
  have e : ∫ w, weinsteinKernel α (w, s) (x.1, (x.2 : ℂ)) * weinsteinTransform α φ (-w, s) =
      besselJNormalized α (s * x.2) *
        ∫ w : E, exp (I * ⟪-w, x.1⟫) * weinsteinTransform α φ (-w, s) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    simp only [weinsteinKernel_def, inner_neg_left, ofReal_neg, mul_neg]
    ring
  rw [e, hneg]
  ring

/-- Inversion on `𝒮_*`: the inverse transform is `𝓕_α⁻¹ φ (ξ) = 𝓕_α φ (-ξ', ξ_d)`, so
`𝓕_α (ξ ↦ 𝓕_α φ (-ξ', ξ_d)) = φ` on `x_d > 0`. Fubini reduces it to Fourier inversion in `x'`
(`integral_cexp_inner_mul_weinsteinTransform`) and the normalized Hankel inversion
`SFIT.Hankel.integral_rpow_mul_besselJNormalized_mul_integral` in `x_d`; the decay of `𝓕_α φ`
(`exists_norm_weinsteinTransform_le_decay`) makes every integral absolutely convergent. Synopsis
16.6; GAPS entry 16.6(ii); Upadhyay–Sartaj, Theorem 4.2, p. 37. -/
theorem weinsteinTransform_weinsteinTransform_neg_fst {α : ℝ} (hα : -1 / 2 < α)
    {φ : E × ℝ → ℂ} (hφ : φ ∈ weinsteinSchwartz E) {x : E × ℝ} (hx : 0 < x.2) :
    weinsteinTransform α (fun ξ ↦ weinsteinTransform α φ (-ξ.1, ξ.2)) x = φ x := by
  have hα1 : -1 < α := by linarith
  obtain ⟨g, hg, hφg⟩ := id hφ
  set A : ℝ := ((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ / (2 ^ α * Real.Gamma (α + 1))
  set K : ℂ := (A : ℂ) * ((2 * Real.pi) ^ Module.finrank ℝ E : ℝ)
  have hK : K ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr (weinsteinConstant_pos (E := E) hα1).ne')
    (ofReal_ne_zero.mpr (by positivity))
  have hint := integrable_weinsteinKernel_mul hα x (integrable_weinsteinTransform_neg_fst hα hφ)
  have hinner : ∀ s : ℝ, ∫ w, weinsteinKernel α (w, s) (x.1, (x.2 : ℂ)) *
      weinsteinTransform α φ (-w, s) = K * (besselJNormalized α (s * x.2) * ∫ y in Ioi (0 : ℝ),
        ((y ^ (2 * α + 1) : ℝ) : ℂ) * besselJNormalized α (y * s) * g (x.1, y)) :=
    integral_weinsteinKernel_mul_weinsteinTransform_neg_fst hα hφ hφg x
  have hi := integrable_weinsteinWeight_iff.mp
    (integrable_prod_of_integrable_weinsteinMeasure hα1 hint).integral_prod_right
  simp only [hinner] at hi
  have hi' := hi.const_mul K⁻¹
  rw [weinsteinTransform_def, integral_weinsteinMeasure_eq_integral_integral_swap hα1 hint]
  simp only [hinner]
  have hrw : ∀ s : ℝ, ((s ^ (2 * α + 1) : ℝ) : ℂ) * (K * (besselJNormalized α (s * x.2) *
      ∫ y in Ioi (0 : ℝ), ((y ^ (2 * α + 1) : ℝ) : ℂ) * besselJNormalized α (y * s) * g (x.1, y)))
      = K * (((s ^ (2 * α + 1) : ℝ) : ℂ) * besselJNormalized α (s * x.2) *
      ∫ y in Ioi (0 : ℝ), ((y ^ (2 * α + 1) : ℝ) : ℂ) * besselJNormalized α (y * s) * g (x.1, y)) :=
    fun s ↦ by ring
  simp only [hrw, integral_const_mul] at hi' ⊢
  simp only [← mul_assoc, inv_mul_cancel₀ hK, one_mul] at hi'
  rw [integral_rpow_mul_besselJNormalized_mul_integral (by linarith)
    (integrableOn_rpow_mul_schwartz_slice g x.1 (by linarith)) hx
    ((g.smooth 1).comp (contDiff_const.prodMk contDiff_id)).contDiffAt hi', hφg x hx]
  have hc := weinsteinConstant_sq_mul (E := E) hα1
  have hc' := congrArg (fun z : ℝ ↦ (z : ℂ)) hc
  simp only [K, A]
  push_cast at hc' ⊢
  linear_combination g x * hc'

/-- `𝒥_α` is real on the real axis: `conj (𝒥_α (t)) = 𝒥_α (t)` for real `α` and `t`, from its power
series. GAPS entry 16.6; Synopsis 16.6. -/
theorem conj_besselJNormalized_ofReal (α t : ℝ) :
    (starRingEnd ℂ) (besselJNormalized α t) = besselJNormalized α t := by
  have h := hasSum_besselJNormalized (α : ℂ) (t : ℂ)
  have hc := (h.map (starRingEnd ℂ) continuous_conj)
  refine (hc.unique ?_)
  convert h using 1
  funext k
  simp only [Function.comp_apply, map_mul, map_div₀, map_pow, map_neg, map_one, map_natCast,
    conj_ofReal, map_ofNat, ← Complex.Gamma_conj, map_add]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `conj (Λ_α (ξ, x)) = Λ_α ((-ξ', ξ_d), x)` for real `α`, `ξ` and `x`. GAPS entry 16.6;
Synopsis 16.6. -/
theorem conj_weinsteinKernel (α : ℝ) (ξ x : E × ℝ) :
    (starRingEnd ℂ) (weinsteinKernel α ξ (x.1, (x.2 : ℂ))) =
      weinsteinKernel α (-ξ.1, ξ.2) (x.1, (x.2 : ℂ)) := by
  simp only [weinsteinKernel_def, map_mul, ← Complex.exp_conj, map_neg, map_mul, conj_I,
    conj_ofReal, inner_neg_left, ofReal_neg, ← ofReal_mul, conj_besselJNormalized_ofReal]
  ring_nf

/-- `μ_α` is invariant under `(ξ', ξ_d) ↦ (-ξ', ξ_d)`: `∫ F (-ξ', ξ_d) dμ_α = ∫ F dμ_α` for every
`F` (both sides are `0` when `F` is not integrable). GAPS entry 16.6; Synopsis 16.6. -/
theorem integral_weinsteinMeasure_neg_fst (α : ℝ) (F : E × ℝ → ℂ) :
    ∫ ξ, F (-ξ.1, ξ.2) ∂weinsteinMeasure E α = ∫ ξ, F ξ ∂weinsteinMeasure E α := by
  have hmp : MeasurePreserving (Prod.map (Neg.neg : E → E) (id : ℝ → ℝ))
      ((volume : Measure E).prod ((volume.restrict (Ioi 0)).withDensity
        fun t ↦ ENNReal.ofReal (t ^ (2 * α + 1))))
      ((volume : Measure E).prod ((volume.restrict (Ioi 0)).withDensity
        fun t ↦ ENNReal.ofReal (t ^ (2 * α + 1)))) :=
    (Measure.measurePreserving_neg _).prod (MeasurePreserving.id _)
  have he := hmp.integral_comp'
    (f := (MeasurableEquiv.neg E).prodCongr (MeasurableEquiv.refl ℝ)) F
  rw [weinsteinMeasure_def, integral_smul_measure, integral_smul_measure]
  congr 1

/-- For `α > -1/2` and `φ ∈ 𝒮_*`, `𝓕_α φ ∈ L¹_α`. GAPS entry 16.6; Synopsis 16.6. -/
theorem integrable_weinsteinTransform {α : ℝ} (hα : -1 / 2 < α) {φ : E × ℝ → ℂ}
    (hφ : φ ∈ weinsteinSchwartz E) :
    Integrable (weinsteinTransform α φ) (weinsteinMeasure E α) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * α + 2)
  obtain ⟨C, hC⟩ := exists_norm_weinsteinTransform_le_decay hα hφ (Module.finrank ℝ E + 1) m
  have hφi := memLp_one_iff_integrable.mp (memLp_of_mem_weinsteinSchwartz hα (p := 1) hφ)
  exact ((integrable_decay_weinsteinMeasure hα hm).const_mul C).mono'
    (continuous_weinsteinTransform hα hφi).aestronglyMeasurable (ae_of_all _ hC)

/-- For `α > -1/2` and `ψ ∈ 𝒮_*`, `𝓕_α (conj (𝓕_α ψ)) = conj ψ` on `x_d > 0`. GAPS entry 16.6;
Synopsis 16.6. -/
theorem weinsteinTransform_conj_weinsteinTransform {α : ℝ} (hα : -1 / 2 < α) {ψ : E × ℝ → ℂ}
    (hψ : ψ ∈ weinsteinSchwartz E) {x : E × ℝ} (hx : 0 < x.2) :
    weinsteinTransform α (fun ξ ↦ (starRingEnd ℂ) (weinsteinTransform α ψ ξ)) x =
      (starRingEnd ℂ) (ψ x) := by
  rw [← weinsteinTransform_weinsteinTransform_neg_fst hα hψ hx, weinsteinTransform_def,
    weinsteinTransform_def, ← integral_conj]
  refine (integral_weinsteinMeasure_neg_fst α _).symm.trans
    (integral_congr_ae (ae_of_all _ fun ξ ↦ ?_))
  simp only [map_mul, conj_weinsteinKernel]

/-- Plancherel on `𝒮_*`: `∫ φ conj ψ dμ_α = ∫ 𝓕_α φ conj (𝓕_α ψ) dμ_α`, from the multiplication
formula `integral_weinsteinTransform_mul` and inversion on `𝒮_*`. Synopsis 16.8; GAPS entry
16.6(iii); Upadhyay–Sartaj, Proposition 4.6, p. 37. -/
theorem integral_mul_conj_weinsteinTransform {α : ℝ} (hα : -1 / 2 < α) {φ ψ : E × ℝ → ℂ}
    (hφ : φ ∈ weinsteinSchwartz E) (hψ : ψ ∈ weinsteinSchwartz E) :
    ∫ x, φ x * (starRingEnd ℂ) (ψ x) ∂weinsteinMeasure E α =
      ∫ ξ, weinsteinTransform α φ ξ * (starRingEnd ℂ) (weinsteinTransform α ψ ξ)
        ∂weinsteinMeasure E α := by
  have hφi := memLp_one_iff_integrable.mp (memLp_of_mem_weinsteinSchwartz hα (p := 1) hφ)
  have hb : Integrable (fun ξ ↦ (starRingEnd ℂ) (weinsteinTransform α ψ ξ))
      (weinsteinMeasure E α) :=
    conjCLE.toContinuousLinearMap.integrable_comp (integrable_weinsteinTransform hα hψ)
  rw [integral_weinsteinTransform_mul hα hφi hb]
  refine integral_congr_ae ?_
  filter_upwards [ae_weinsteinMeasure_snd_pos α] with x hx
  rw [weinsteinTransform_conj_weinsteinTransform hα hψ hx]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `conj (Λ_α (x, ξ)) = Λ_α (x, (-ξ', ξ_d))` for real `α`, `x` and `ξ`. GAPS entry 16.6;
Synopsis 16.6. -/
theorem conj_weinsteinKernel_right (α : ℝ) (x ξ : E × ℝ) :
    (starRingEnd ℂ) (weinsteinKernel α x (ξ.1, (ξ.2 : ℂ))) =
      weinsteinKernel α x (-ξ.1, (ξ.2 : ℂ)) := by
  simp only [weinsteinKernel_def, map_mul, ← Complex.exp_conj, map_neg, conj_I,
    conj_ofReal, inner_neg_right, ofReal_neg, ← ofReal_mul, conj_besselJNormalized_ofReal]
  ring_nf

/-- Duality for the inversion integral: for `α > -1/2`, `φ ∈ L¹_α` with `𝓕_α φ ∈ L¹_α` and
`ψ ∈ 𝒮_*`, `∫ ψ (x) ∫ conj (Λ_α (x, ξ)) 𝓕_α φ (ξ) dμ_α (ξ) dμ_α (x) = ∫ φ ψ dμ_α`, by Fubini, the
multiplication formula and inversion on `𝒮_*`. GAPS entry 16.6; Synopsis 16.6. -/
theorem integral_mul_integral_conj_weinsteinKernel {α : ℝ} (hα : -1 / 2 < α) {φ ψ : E × ℝ → ℂ}
    (hφ : Integrable φ (weinsteinMeasure E α))
    (hFφ : Integrable (weinsteinTransform α φ) (weinsteinMeasure E α))
    (hψ : ψ ∈ weinsteinSchwartz E) :
    ∫ x, ψ x * ∫ ξ, (starRingEnd ℂ) (weinsteinKernel α x (ξ.1, (ξ.2 : ℂ))) *
      weinsteinTransform α φ ξ ∂weinsteinMeasure E α ∂weinsteinMeasure E α =
      ∫ x, φ x * ψ x ∂weinsteinMeasure E α := by
  have : SFinite (weinsteinMeasure E α) := by rw [weinsteinMeasure_def]; infer_instance
  have hψi := memLp_one_iff_integrable.mp (memLp_of_mem_weinsteinSchwartz hα (p := 1) hψ)
  let F := fun x ξ : E × ℝ ↦ (starRingEnd ℂ) (weinsteinKernel α x (ξ.1, (ξ.2 : ℂ))) *
    (ψ x * weinsteinTransform α φ ξ)
  have hi : Integrable (Function.uncurry F)
      ((weinsteinMeasure E α).prod (weinsteinMeasure E α)) :=
    (hψi.mul_prod hFφ).bdd_mul
      (continuous_conj.comp (continuous_weinsteinKernel α)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [Complex.norm_conj]; exact norm_weinsteinKernel_le_one hα p.1 p.2)
  have h1 : ∫ x, ψ x * ∫ ξ, (starRingEnd ℂ) (weinsteinKernel α x (ξ.1, (ξ.2 : ℂ))) *
      weinsteinTransform α φ ξ ∂weinsteinMeasure E α ∂weinsteinMeasure E α =
      ∫ x, ∫ ξ, F x ξ ∂weinsteinMeasure E α ∂weinsteinMeasure E α := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [F]
    ring
  have h2 : ∫ ξ, ∫ x, F x ξ ∂weinsteinMeasure E α ∂weinsteinMeasure E α =
      ∫ ξ, weinsteinTransform α φ ξ * weinsteinTransform α ψ (-ξ.1, ξ.2) ∂weinsteinMeasure E α := by
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [weinsteinTransform_def α ψ (-ξ.1, ξ.2), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [F, conj_weinsteinKernel_right]
    ring
  rw [h1, integral_integral_swap hi, h2, integral_weinsteinTransform_mul hα hφ
    (integrable_weinsteinTransform_neg_fst hα hψ)]
  refine integral_congr_ae ?_
  filter_upwards [ae_weinsteinMeasure_snd_pos α] with x hx
  rw [weinsteinTransform_weinsteinTransform_neg_fst hα hψ hx]

/-- For `α ≥ -1/2` the Weinstein measure is locally finite. GAPS entry 16.1; Synopsis 16.1. -/
theorem isLocallyFiniteMeasure_weinsteinMeasure {α : ℝ} (hα : -1 / 2 ≤ α) :
    IsLocallyFiniteMeasure (weinsteinMeasure E α) := by
  have : IsLocallyFiniteMeasure ((volume.restrict (Ioi (0 : ℝ))).withDensity
      fun t ↦ ENNReal.ofReal (t ^ (2 * α + 1))) :=
    IsLocallyFiniteMeasure.withDensity_ofReal
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))
  rw [weinsteinMeasure_def]
  exact Measure.isLocallyFiniteMeasure_smul _ ENNReal.ofReal_ne_top

/-- For `α > -1/2` and `Φ ∈ L¹_α`, `x ↦ ∫ conj (Λ_α (x, ξ)) Φ (ξ) dμ_α (ξ)` is continuous. GAPS
entry 16.6; Synopsis 16.6. -/
theorem continuous_integral_conj_weinsteinKernel_mul {α : ℝ} (hα : -1 / 2 < α) {Φ : E × ℝ → ℂ}
    (hΦ : Integrable Φ (weinsteinMeasure E α)) :
    Continuous fun x : E × ℝ ↦ ∫ ξ, (starRingEnd ℂ) (weinsteinKernel α x (ξ.1, (ξ.2 : ℂ))) *
      Φ ξ ∂weinsteinMeasure E α := by
  refine continuous_of_dominated (fun x ↦ ?_) (fun x ↦ ae_of_all _ fun ξ ↦ ?_) hΦ.norm
    (ae_of_all _ fun ξ ↦ ?_)
  · exact (continuous_conj.comp ((continuous_weinsteinKernel α).comp
      (continuous_const.prodMk continuous_id))).aestronglyMeasurable.mul hΦ.aestronglyMeasurable
  · rw [norm_mul, Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_weinsteinKernel_le_one hα x ξ)
  · exact (continuous_conj.comp ((continuous_weinsteinKernel α).comp
      (continuous_id.prodMk continuous_const))).mul continuous_const

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A smooth compactly supported real function `g` with support in `{x_d > 0}` agrees on
`x_d > 0` with the Schwartz function `g (x', x_d) + g (x', -x_d)`, which is even in `x_d`. GAPS
entry 16.6; Synopsis 16.6. -/
theorem exists_schwartz_eq_of_tsupport_subset {g : E × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgs : HasCompactSupport g) (hgU : tsupport g ⊆ {x | 0 < x.2}) :
    ∃ G : 𝓢(E × ℝ, ℂ), (∀ x, G (x.1, -x.2) = G x) ∧ ∀ x, 0 < x.2 → G x = g x := by
  let R : E × ℝ ≃ₜ E × ℝ := (Homeomorph.refl E).prodCongr (Homeomorph.neg ℝ)
  have hR : ∀ x, R x = (x.1, -x.2) := fun _ ↦ rfl
  have hcs : HasCompactSupport fun x : E × ℝ ↦ ((g x + g (x.1, -x.2) : ℝ) : ℂ) := by
    refine HasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) ?_ ofReal_zero
    exact hgs.add (by simpa [Function.comp_def, hR] using hgs.comp_homeomorph R)
  have hsm : ContDiff ℝ ∞ fun x : E × ℝ ↦ ((g x + g (x.1, -x.2) : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp (hg.add (hg.comp (by fun_prop)))
  refine ⟨hcs.toSchwartzMap hsm, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [HasCompactSupport.toSchwartzMap_toFun, neg_neg, add_comm]
  · have h0 : g (x.1, -x.2) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by
      have := hgU h
      simp only [mem_ofPred_eq] at this
      linarith
    simp [h0]

/-- Inversion: for `α > -1/2`, `φ ∈ L¹_α` with `𝓕_α φ ∈ L¹_α`,
`φ (x) = ∫ conj (Λ_α (x, ξ)) 𝓕_α φ (ξ) dμ_α (ξ)` for `μ_α`-almost every `x`. The difference of the
two sides is locally integrable and, by `integral_mul_integral_conj_weinsteinKernel`, annihilates
every smooth compactly supported function on `{x_d > 0}`, so it vanishes almost everywhere
(`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`). Synopsis 16.6; GAPS entry 16.6(i);
Upadhyay–Sartaj, (4.18), p. 34. -/
theorem weinsteinTransform_inversion {α : ℝ} (hα : -1 / 2 < α) {φ : E × ℝ → ℂ}
    (hφ : Integrable φ (weinsteinMeasure E α))
    (hFφ : Integrable (weinsteinTransform α φ) (weinsteinMeasure E α)) :
    ∀ᵐ x ∂weinsteinMeasure E α, φ x =
      ∫ ξ, (starRingEnd ℂ) (weinsteinKernel α x (ξ.1, (ξ.2 : ℂ))) * weinsteinTransform α φ ξ
        ∂weinsteinMeasure E α := by
  have := isLocallyFiniteMeasure_weinsteinMeasure (E := E) hα.le
  set f := fun x : E × ℝ ↦ ∫ ξ, (starRingEnd ℂ) (weinsteinKernel α x (ξ.1, (ξ.2 : ℂ))) *
    weinsteinTransform α φ ξ ∂weinsteinMeasure E α
  have hfc : Continuous f := continuous_integral_conj_weinsteinKernel_mul hα hFφ
  have hfb : ∀ x, ‖f x‖ ≤ ∫ ξ, ‖weinsteinTransform α φ ξ‖ ∂weinsteinMeasure E α := fun x ↦
    norm_integral_le_of_norm_le hFφ.norm (ae_of_all _ fun ξ ↦ by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_weinsteinKernel_le_one hα x ξ))
  have hU : IsOpen {x : E × ℝ | 0 < x.2} := isOpen_lt continuous_const continuous_snd
  have hD := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hφ.locallyIntegrable.sub hfc.locallyIntegrable).locallyIntegrableOn _) fun g hg hgs hgU ↦ by
      obtain ⟨G, hGe, hGg⟩ := exists_schwartz_eq_of_tsupport_subset hg hgs hgU
      obtain ⟨C, hC⟩ := exists_norm_le_decay G 0 0
      have hGb : ∀ x, ‖G x‖ ≤ C := fun x ↦ by simpa using hC x
      have h1 : Integrable (fun x ↦ G x * φ x) (weinsteinMeasure E α) :=
        hφ.bdd_mul G.continuous.aestronglyMeasurable (ae_of_all _ hGb)
      have h2 : Integrable (fun x ↦ G x * f x) (weinsteinMeasure E α) :=
        (integrable_schwartz_weinsteinMeasure hα G).mul_bdd hfc.aestronglyMeasurable
          (ae_of_all _ hfb)
      have hdual := integral_mul_integral_conj_weinsteinKernel hα hφ hFφ ⟨G, hGe, fun _ _ ↦ rfl⟩
      calc ∫ x, g x • (φ - f) x ∂weinsteinMeasure E α
          = ∫ x, (G x * φ x - G x * f x) ∂weinsteinMeasure E α := by
            refine integral_congr_ae ?_
            filter_upwards [ae_weinsteinMeasure_snd_pos α] with x hx
            rw [Pi.sub_apply, hGg x hx, Complex.real_smul]
            ring
        _ = 0 := by
            rw [integral_sub h1 h2, sub_eq_zero, hdual]
            simp only [mul_comm]
  filter_upwards [hD, ae_weinsteinMeasure_snd_pos α] with x h1 h2
  exact sub_eq_zero.mp (h1 h2)

/-- `𝓕_α` maps `𝒮_*` into itself. Synopsis 16.6; GAPS entry 16.6(ii); Upadhyay–Sartaj,
Theorem 4.2, p. 37. -/
theorem weinsteinTransform_mem_weinsteinSchwartz {α : ℝ} (hα : -1 / 2 < α) {φ : E × ℝ → ℂ}
    (hφ : φ ∈ weinsteinSchwartz E) : weinsteinTransform α φ ∈ weinsteinSchwartz E := by
  -- BLOCKED: the candidate representative is `𝓕_α φ` itself, which is even in `ξ_d`, and
  -- `exists_norm_weinsteinTransform_le_decay` gives its decay, but not that of its derivatives.
  -- Missing: smoothness of `𝓕_α φ` by differentiation under the integral, which needs the
  -- derivative bounds `norm_iteratedDeriv_besselJNormalized_le` (16.3(iii), admitted), and
  -- decay of every derivative, which needs the second operational rule
  -- `Δ_{α,ξ} 𝓕_α φ = -𝓕_α (‖x‖² φ)` together with `𝒮_*`-stability of `x ↦ ‖x‖² φ (x)`.
  sorry

/-- The `L²` extension: `𝓕_α` extends from `𝒮_*` to a linear isometry equivalence of `L²_α`.
Synopsis 16.8; GAPS entry 16.6(iii); Upadhyay–Sartaj, Theorem 4.3, p. 38. -/
theorem exists_linearIsometryEquiv_eq_weinsteinTransform {α : ℝ} (hα : -1 / 2 < α) :
    ∃ U : Lp ℂ 2 (weinsteinMeasure E α) ≃ₗᵢ[ℂ] Lp ℂ 2 (weinsteinMeasure E α),
      ∀ φ ∈ weinsteinSchwartz E, ∀ hφ : MemLp φ 2 (weinsteinMeasure E α),
        (U (hφ.toLp φ) : E × ℝ → ℂ) =ᵐ[weinsteinMeasure E α] weinsteinTransform α φ := by
  -- BLOCKED: `integral_mul_conj_weinsteinTransform` makes `𝓕_α` isometric on `𝒮_*`, but extending
  -- it to `L²_α` needs the density of `𝒮_*` (`dense_weinsteinSchwartz`, 16.1, admitted), and
  -- surjectivity needs a dense image, for which `weinsteinTransform_mem_weinsteinSchwartz`
  -- (admitted) together with `weinsteinTransform_weinsteinTransform_neg_fst` would suffice.
  sorry

end SFIT.Weinstein
