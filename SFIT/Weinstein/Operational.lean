/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Weinstein.Transform
public import Mathlib.Analysis.Distribution.FourierMultiplier

import SFIT.Hankel.Basic.Calculus

/-!
# The operational rule of the Weinstein transform

Notation as in `SFIT.Weinstein.Basic.Kernel`: `x = (x', x_d) ∈ E × ℝ`, `μ_α = weinsteinMeasure E α`
with constant `A_α`, `Λ_α = weinsteinKernel α`, `𝓕_α = weinsteinTransform α`,
`𝒥_α = SFIT.Hankel.besselJNormalized α` and `L_α h = h'' + (2α+1)/y h'`.

## Main results

* `SFIT.Weinstein.weinsteinTransform_weinsteinOperator`: `𝓕_α (Δ_α φ) = -‖ξ‖² 𝓕_α φ` for
  `φ ∈ 𝒮_*`.
* `SFIT.Weinstein.integral_weinsteinKernel_mul_laplacian`: the `x'` part, from Mathlib's Fourier
  rule `SchwartzMap.laplacian_eq_fourierMultiplierCLM` on each slice `x_d = y`.
* `SFIT.Weinstein.integral_weinsteinKernel_mul_besselOperator`: the `x_d` part, from
  `SFIT.Weinstein.integral_rpow_mul_besselOperator` (the weighted Wronskian and the Bessel
  equation `SFIT.Hankel.deriv_deriv_besselJNormalized_add`) on each line `x' = u`.
* `SFIT.Weinstein.integral_weinsteinMeasure_eq_integral_integral` and its `_swap` form: Fubini for
  `μ_α`.

The term `(2α+1)/x_d ∂_{x_d} φ` is integrable because the derivative of an even Schwartz function
vanishes on `x_d = 0` (`SFIT.Weinstein.exists_norm_div_le_decay`).

GAPS entry 16.9; Synopsis 16.9; Upadhyay–Sartaj, Proposition 4.5, p. 36.
-/

public section

open MeasureTheory Set Filter Complex
open scoped RealInnerProductSpace Topology SchwartzMap Laplacian FourierTransform

noncomputable section

namespace SFIT.Weinstein

open SFIT.Hankel

/-- For real `α > -1/2` and real `s`, `|𝒥_α'(s)| ≤ |s| / (2(α+1))`, from `𝒥_α'(z) = -z/(2(α+1))
𝒥_{α+1}(z)` and `|𝒥_{α+1}| ≤ 1` on the real line. GAPS entry 16.9; Synopsis 16.9. -/
theorem norm_deriv_besselJNormalized_le {α : ℝ} (hα : -1 / 2 < α) (s : ℝ) :
    ‖deriv (besselJNormalized α) (s : ℂ)‖ ≤ |s| / (2 * (α + 1)) := by
  have hα1 : 0 < α + 1 := by linarith
  have hG : Gamma ((α : ℂ) + 1 + 1) = ((α : ℂ) + 1) * Gamma ((α : ℂ) + 1) :=
    Gamma_add_one _ (by
      intro h; have := congrArg re h; simp only [add_re, ofReal_re, one_re, zero_re] at this
      linarith)
  have hJ := norm_besselJNormalized_real_le_one (α := α + 1) (by linarith) s
  rw [(hasDerivAt_besselJNormalized (α : ℂ) s).deriv]
  rw [besselJNormalized_def', show ((α + 1 : ℝ) : ℂ) + 1 = (α : ℂ) + 1 + 1 by push_cast; ring,
    hG, show (α : ℂ) + 1 + 1 = (α : ℂ) + 2 by ring] at hJ
  have hn : ‖((α : ℂ) + 1)‖ = α + 1 := by
    rw [show (α : ℂ) + 1 = ((α + 1 : ℝ) : ℂ) by push_cast; ring, norm_real,
      Real.norm_of_nonneg hα1.le]
  rw [norm_mul, norm_mul, norm_neg, norm_div, norm_real, Real.norm_eq_abs,
    show ‖(2 : ℂ)‖ = 2 by simp]
  rw [norm_mul, norm_mul, hn] at hJ
  have h0 : 0 ≤ ‖Gamma ((α : ℂ) + 1)‖ * ‖regularizedHGFun 0 {(α : ℂ) + 2} (-((s : ℂ) ^ 2 / 4))‖ :=
    by positivity
  rw [le_div_iff₀ (by positivity)]
  nlinarith [abs_nonneg s]


/-- The derivative of the weight `y^{2α+1}` at `y > 0`, written as `(2α+1)/y · y^{2α+1}`. GAPS entry
16.9; Synopsis 16.9. -/
theorem hasDerivAt_ofReal_rpow_weight (α : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun s : ℝ ↦ ((s ^ (2 * α + 1) : ℝ) : ℂ))
      (((2 * α + 1) / y : ℝ) * ((y ^ (2 * α + 1) : ℝ) : ℂ)) y := by
  have h := (Real.hasDerivAt_rpow_const (p := 2 * α + 1) (Or.inl hy.ne')).ofReal_comp
  convert h using 1
  rw [← ofReal_mul]
  congr 1
  rw [show 2 * α + 1 - 1 = 2 * α by ring, Real.rpow_add hy, Real.rpow_one]
  field_simp

/-- For `α > -1/2` and `F` continuous at `0`, `y^{2α+1} F(y) → 0` as `y → 0⁺`. GAPS entry 16.9;
Synopsis 16.9. -/
theorem tendsto_weinsteinWronskian_nhdsGT {α : ℝ} (hα : -1 / 2 < α) {F : ℝ → ℂ}
    (hF : ContinuousAt F 0) :
    Tendsto (fun y : ℝ ↦ ((y ^ (2 * α + 1) : ℝ) : ℂ) * F y) (𝓝[>] 0) (𝓝 0) := by
  have hp : Tendsto (fun y : ℝ ↦ ((y ^ (2 * α + 1) : ℝ) : ℂ)) (𝓝 0) (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 (2 * α + 1) (Or.inr (by linarith))).tendsto)
    rw [Real.zero_rpow (by linarith)] at this
    have h := (continuous_ofReal.tendsto 0).comp this
    rwa [ofReal_zero] at h
  simpa using (hp.mul hF.tendsto).mono_left nhdsWithin_le_nhds

/-- At `∞` the weighted Wronskian `y^{2α+1} (𝒥_α(ηy) h' - (d/dy) 𝒥_α(ηy) h)` tends to `0` when
`y^{2α+1} h'(y) → 0` and `y^{2α+2} h(y) → 0`, since `|𝒥_α| ≤ 1` and `|𝒥_α'(s)| ≤ |s|/(2(α+1))` on
the real line. GAPS entry 16.9; Synopsis 16.9. -/
theorem tendsto_weinsteinWronskian_atTop {α : ℝ} (hα : -1 / 2 < α) (η : ℝ) {h h₁ : ℝ → ℂ}
    (ht₁ : Tendsto (fun y : ℝ ↦ ((y ^ (2 * α + 1) : ℝ) : ℂ) * h₁ y) atTop (𝓝 0))
    (ht : Tendsto (fun y : ℝ ↦ ((y ^ (2 * α + 1) : ℝ) : ℂ) * (y * h y)) atTop (𝓝 0)) :
    Tendsto (fun s : ℝ ↦ ((s ^ (2 * α + 1) : ℝ) : ℂ) * (besselJNormalized α (s * η) * h₁ s -
      deriv (fun r : ℝ ↦ besselJNormalized α (r * η)) s * h s)) atTop (𝓝 0) := by
  set u : ℝ → ℂ := fun s ↦ besselJNormalized α (s * η)
  set v : ℝ → ℂ := deriv u
  have hvfun : v = fun s : ℝ ↦ (η : ℂ) * deriv (besselJNormalized α) ((s : ℂ) * η) :=
    funext fun s ↦ (hasDerivAt_besselJNormalized_mul_real α η s).deriv
  have hC := ht₁.norm.add (ht.norm.const_mul (η ^ 2 / (2 * (α + 1))))
  rw [norm_zero, mul_zero, add_zero] at hC
  refine squeeze_zero_norm' ?_ hC
  filter_upwards [eventually_gt_atTop 0] with y hy
  have hu1 : ‖u y‖ ≤ 1 := by
    simpa [u] using norm_besselJNormalized_real_le_one hα (y * η)
  have hv1 : ‖v y‖ ≤ η ^ 2 * y / (2 * (α + 1)) := by
    rw [hvfun]
    have := norm_deriv_besselJNormalized_le hα (y * η)
    push_cast at this
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    calc |η| * ‖deriv (besselJNormalized α) (y * η)‖ ≤ |η| * (|y * η| / (2 * (α + 1))) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg η)
      _ = η ^ 2 * y / (2 * (α + 1)) := by
        rw [abs_mul, abs_of_pos hy, ← mul_div_assoc]
        congr 1
        rw [mul_left_comm, ← sq, sq_abs]
        ring
  rw [mul_sub]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hy]
  have hP := abs_nonneg (y ^ (2 * α + 1))
  have e1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg (h₁ y)) hu1) hP
  have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv1 (norm_nonneg (h y))) hP
  calc _ ≤ _ := add_le_add e1 e2
    _ = _ := by ring

/-- Symmetry of the Bessel operator `L_α h = h'' + (2α+1)/y h'` against the weight `y^{2α+1}` and
the kernel `𝒥_α(η y)`: for `α > -1/2`, real `η` and `h` twice differentiable with `y^{2α+1} h'(y) →
0` and `y^{2α+2} h(y) → 0` at `∞` and both integrals absolutely convergent, `∫₀^∞ y^{2α+1} 𝒥_α(ηy)
L_α h(y) dy = -η² ∫₀^∞ y^{2α+1} 𝒥_α(ηy) h(y) dy`. The weighted Wronskian `y^{2α+1} (𝒥_α(ηy) h' -
(d/dy) 𝒥_α(ηy) h)` has this integrand as derivative by the Bessel equation and vanishes at both
ends. GAPS entry 16.9; Synopsis 16.9. -/
theorem integral_rpow_mul_besselOperator {α : ℝ} (hα : -1 / 2 < α) (η : ℝ) {h h₁ h₂ : ℝ → ℂ}
    (hd : ∀ y, HasDerivAt h (h₁ y) y) (hd₁ : ∀ y, HasDerivAt h₁ (h₂ y) y)
    (hi₁ : IntegrableOn (fun y : ℝ ↦ ((y ^ (2 * α + 1) : ℝ) : ℂ) * besselJNormalized α (y * η) *
      (h₂ y + ((2 * α + 1) / y : ℝ) * h₁ y)) (Ioi 0))
    (hi₂ : IntegrableOn (fun y : ℝ ↦ ((y ^ (2 * α + 1) : ℝ) : ℂ) *
      besselJNormalized α (y * η) * h y) (Ioi 0))
    (ht₁ : Tendsto (fun y : ℝ ↦ ((y ^ (2 * α + 1) : ℝ) : ℂ) * h₁ y) atTop (𝓝 0))
    (ht : Tendsto (fun y : ℝ ↦ ((y ^ (2 * α + 1) : ℝ) : ℂ) * (y * h y)) atTop (𝓝 0)) :
    ∫ y in Ioi (0 : ℝ), ((y ^ (2 * α + 1) : ℝ) : ℂ) * besselJNormalized α (y * η) *
        (h₂ y + ((2 * α + 1) / y : ℝ) * h₁ y) =
      -(η : ℂ) ^ 2 * ∫ y in Ioi (0 : ℝ), ((y ^ (2 * α + 1) : ℝ) : ℂ) *
        besselJNormalized α (y * η) * h y := by
  set u : ℝ → ℂ := fun s ↦ besselJNormalized α (s * η)
  set v : ℝ → ℂ := deriv u
  set p : ℝ → ℂ := fun s ↦ ((s ^ (2 * α + 1) : ℝ) : ℂ)
  have hu (s : ℝ) : HasDerivAt u (v s) s :=
    (hasDerivAt_besselJNormalized_mul_real α η s).differentiableAt.hasDerivAt
  have hvfun : v = fun s : ℝ ↦ (η : ℂ) * deriv (besselJNormalized α) ((s : ℂ) * η) :=
    funext fun s ↦ (hasDerivAt_besselJNormalized_mul_real α η s).deriv
  have hv (s : ℝ) : HasDerivAt v (deriv v s) s := by
    rw [hvfun]
    exact ((hasDerivAt_deriv_besselJNormalized_mul_real α η s).const_mul _).differentiableAt
      |>.hasDerivAt
  set W : ℝ → ℂ := fun s ↦ p s * (u s * h₁ s - v s * h s)
  have hW : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt W
      (p y * u y * (h₂ y + ((2 * α + 1) / y : ℝ) * h₁ y) + (η : ℂ) ^ 2 * (p y * u y * h y))
      y := by
    intro y (hy : 0 < y)
    have hode := deriv_deriv_besselJNormalized_add α η hy
    have h1 := (hasDerivAt_ofReal_rpow_weight α hy).mul
      (((hu y).mul (hd₁ y)).sub ((hv y).mul (hd y)))
    refine h1.congr_deriv ?_
    simp only [Pi.mul_apply, Pi.sub_apply]
    rw [show (((2 * α + 1) / y : ℝ) : ℂ) = (2 * α + 1) / y by push_cast; ring]
    simp only [v, u, p] at hode ⊢
    linear_combination (-((y ^ (2 * α + 1) : ℝ) : ℂ) * h y) * hode
  have h0 : Tendsto W (𝓝[>] 0) (𝓝 0) :=
    tendsto_weinsteinWronskian_nhdsGT hα (((hu 0).continuousAt.mul (hd₁ 0).continuousAt).sub
      ((hv 0).continuousAt.mul (hd 0).continuousAt))
  have hinf : Tendsto W atTop (𝓝 0) := tendsto_weinsteinWronskian_atTop hα η ht₁ ht
  have hint := hi₁.add (hi₂.const_mul ((η : ℂ) ^ 2))
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto_nhdsGT hW hint h0 hinf
  rw [sub_zero, integral_add hi₁ (hi₂.const_mul _), integral_const_mul] at hI
  linear_combination hI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For any `f : E → ℂ`, `∫_E e^{-i ⟪u, w⟫} f(u) du` is Mathlib's Fourier transform `𝓕 f` at
`w / (2π)` (both sides are `0` when `f` is not integrable). GAPS entries 16.6 and 16.9; Synopsis
16.6 and 16.9. -/
theorem integral_cexp_inner_mul_eq_fourier_apply (f : E → ℂ) (w : E) :
    ∫ u, exp (-(I * ⟪u, w⟫)) * f u = 𝓕 f ((2 * Real.pi)⁻¹ • w) := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [smul_eq_mul, inner_smul_right]
  congr 2
  push_cast
  field_simp

/-- `∫_E e^{-i ⟪u, w⟫} f(u) du` is Mathlib's Fourier transform `𝓕 f` at `w / (2π)`. GAPS entry 16.9;
Synopsis 16.9. -/
theorem integral_cexp_inner_mul_eq_fourier (f : 𝓢(E, ℂ)) (w : E) :
    ∫ u, exp (-(I * ⟪u, w⟫)) * f u = 𝓕 f ((2 * Real.pi)⁻¹ • w) := by
  rw [SchwartzMap.fourier_coe]
  exact integral_cexp_inner_mul_eq_fourier_apply f w

/-- The Fourier rule for the Laplacian with kernel `e^{-i ⟪u, w⟫}`: for a Schwartz function `f` on
`E`, `∫ e^{-i ⟪u, w⟫} Δf(u) du = -‖w‖² ∫ e^{-i ⟪u, w⟫} f(u) du`, from Mathlib's
`SchwartzMap.laplacian_eq_fourierMultiplierCLM`. GAPS entry 16.9; Synopsis 16.9. -/
theorem integral_cexp_inner_mul_laplacian (f : 𝓢(E, ℂ)) (w : E) :
    ∫ u, exp (-(I * ⟪u, w⟫)) * Δ f u = -((‖w‖ ^ 2 : ℝ) : ℂ) * ∫ u, exp (-(I * ⟪u, w⟫)) * f u := by
  rw [integral_cexp_inner_mul_eq_fourier, integral_cexp_inner_mul_eq_fourier,
    SchwartzMap.laplacian_eq_fourierMultiplierCLM, SchwartzMap.fourierMultiplierCLM_apply]
  have hg : (fun x : E ↦ ‖x‖ ^ 2).HasTemperateGrowth := by fun_prop
  simp only [FourierTransform.fourier_smul, FourierTransform.fourier_fourierInv_eq]
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg, norm_smul]
  rw [smul_smul, real_smul, Real.norm_of_nonneg (by positivity)]
  congr 1
  push_cast
  field_simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
open LineDeriv in
/-- Line derivatives commute with slicing: if `S(u) = F(u, s)` then `∂_v S (u) = ∂_{(v,0)} F (u,
s)`. GAPS entry 16.9; Synopsis 16.9. -/
theorem lineDerivOp_schwartz_slice {F : 𝓢(E × ℝ, ℂ)} {S : 𝓢(E, ℂ)} {s : ℝ}
    (hS : ∀ u, S u = F (u, s))
    (v : E) (u : E) : (∂_{v} S) u = (∂_{((v, 0) : E × ℝ)} F) (u, s) := by
  rw [SchwartzMap.lineDerivOp_apply, SchwartzMap.lineDerivOp_apply, lineDeriv, lineDeriv]
  congr 1
  funext t
  rw [hS]
  congr 1
  ext <;> simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A slice `u ↦ F(u, s)` of a Schwartz function on `E × ℝ` is a Schwartz function on `E`. GAPS
entry 16.9; Synopsis 16.9. -/
theorem exists_schwartz_slice (F : 𝓢(E × ℝ, ℂ)) (s : ℝ) : ∃ S : 𝓢(E, ℂ), ∀ u, S u = F (u, s) := by
  have hg : (fun u : E ↦ ((u, s) : E × ℝ)).HasTemperateGrowth := by
    have h := (ContinuousLinearMap.inl ℝ E ℝ).hasTemperateGrowth.add
      (Function.HasTemperateGrowth.const ((0 : E), s))
    convert h using 1
    funext u
    ext <;> simp
  refine ⟨SchwartzMap.compCLM ℝ hg ⟨1, 1, fun u ↦ ?_⟩ F, fun u ↦ rfl⟩
  rw [pow_one, one_mul]
  exact (norm_fst_le (u, s)).trans (le_add_of_nonneg_left zero_le_one)

omit [MeasurableSpace E] [BorelSpace E] in
open LineDeriv in
/-- The Laplacian in the first variable of a Schwartz function on `E × ℝ` is the sum of the second
line derivatives along `(e_i, 0)` for the standard orthonormal basis `(e_i)` of `E`. GAPS entry
16.9; Synopsis 16.9. -/
theorem laplacian_schwartz_slice {F : 𝓢(E × ℝ, ℂ)} (s : ℝ) (u : E) :
    Δ (fun y : E ↦ F (y, s)) u = ∑ i, (∂_{((stdOrthonormalBasis ℝ E i, 0) : E × ℝ)}
      (∂_{((stdOrthonormalBasis ℝ E i, 0) : E × ℝ)} F)) (u, s) := by
  obtain ⟨S, hS⟩ := exists_schwartz_slice F s
  have hfun : (fun y : E ↦ F (y, s)) = S := funext fun y ↦ (hS y).symm
  rw [hfun, ← SchwartzMap.laplacian_apply, SchwartzMap.laplacian_eq_sum (stdOrthonormalBasis ℝ E),
    sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact lineDerivOp_schwartz_slice (lineDerivOp_schwartz_slice hS _) _ _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
open LineDeriv in
/-- The derivative in the last variable of a Schwartz function on `E × ℝ` is its line derivative
along `(0, 1)`. GAPS entry 16.9; Synopsis 16.9. -/
theorem hasDerivAt_schwartz_snd (F : 𝓢(E × ℝ, ℂ)) (u : E) (t : ℝ) :
    HasDerivAt (fun s ↦ F (u, s)) ((∂_{((0 : E), (1 : ℝ))} F) (u, t)) t := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  exact (F.differentiableAt.hasFDerivAt).comp_hasDerivAt t
    ((hasDerivAt_const t u).prodMk (hasDerivAt_id t))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
open LineDeriv in
/-- A Schwartz function on `E × ℝ` that is even in the last variable has vanishing derivative in
that variable on `{x_d = 0}`. GAPS entry 16.9; Synopsis 16.9. -/
theorem lineDerivOp_snd_eq_zero_of_even {F : 𝓢(E × ℝ, ℂ)} (hF : ∀ x, F (x.1, -x.2) = F x)
    (u : E) : (∂_{((0 : E), (1 : ℝ))} F) (u, 0) = 0 := by
  have h1 := hasDerivAt_schwartz_snd F u 0
  have h2 := (hasDerivAt_schwartz_snd F u (-0)).scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have hfun : ((fun s ↦ F (u, s)) ∘ fun s : ℝ ↦ -s) = fun s ↦ F (u, s) :=
    funext fun s ↦ hF (u, s)
  rw [hfun, neg_zero, neg_one_smul] at h2
  have := h1.unique h2
  linear_combination this / 2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Product decay of a Schwartz function on `E × ℝ`: `|F(x)| ≤ C (1 + ‖x'‖)^{-k} (1 + |x_d|)^{-m}`.
GAPS entry 16.9; Synopsis 16.9. -/
theorem exists_norm_le_decay (F : 𝓢(E × ℝ, ℂ)) (k m : ℕ) : ∃ C, ∀ x : E × ℝ,
    ‖F x‖ ≤ C * ((1 + ‖x.1‖) ^ (-(k : ℝ)) * (1 + |x.2|) ^ (-(m : ℝ))) := by
  refine ⟨2 ^ (k + m) * (Finset.Iic (k + m, 0)).sup
    (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) F, fun x ↦ ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k + m, 0)) le_rfl le_rfl F x
  rw [norm_iteratedFDeriv_zero] at h
  have h1 : (1 + ‖x.1‖) ^ k * (1 + |x.2|) ^ m ≤ (1 + ‖x‖) ^ (k + m) := by
    rw [pow_add]
    have := norm_snd_le x
    rw [Real.norm_eq_abs] at this
    gcongr
    exact norm_fst_le x
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast,
    Real.rpow_natCast, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc ‖F x‖ * ((1 + ‖x.1‖) ^ k * (1 + |x.2|) ^ m) ≤ ‖F x‖ * (1 + ‖x‖) ^ (k + m) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ ≤ _ := by rw [mul_comm]; exact h

/-- Integrability against `t^{2α+1} dt` on `(0, ∞)` is integrability of `t^{2α+1} f(t)` on `(0, ∞)`.
GAPS entry 16.9; Synopsis 16.9. -/
theorem integrable_weinsteinWeight_iff {α : ℝ} {f : ℝ → ℂ} :
    Integrable f ((volume.restrict (Ioi 0)).withDensity fun t ↦ ENNReal.ofReal (t ^ (2 * α + 1)))
      ↔ IntegrableOn (fun y : ℝ ↦ ((y ^ (2 * α + 1) : ℝ) : ℂ) * f y) (Ioi 0) := by
  have hρ : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (2 * α + 1)) :=
    (measurable_id.pow_const _).ennreal_ofReal
  rw [integrable_withDensity_iff_integrable_smul' hρ
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), IntegrableOn]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hy.le _), real_smul]

/-- The integral against `t^{2α+1} dt` on `(0, ∞)` is `∫₀^∞ t^{2α+1} f(t) dt`. GAPS entry 16.9;
Synopsis 16.9. -/
theorem integral_weinsteinWeight (α : ℝ) (f : ℝ → ℂ) :
    ∫ y, f y ∂(volume.restrict (Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (t ^ (2 * α + 1))) =
      ∫ y in Ioi (0 : ℝ), ((y ^ (2 * α + 1) : ℝ) : ℂ) * f y := by
  have hρ : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (2 * α + 1)) :=
    (measurable_id.pow_const _).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hρ
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hy.le _), real_smul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The constant `A_α = (2π)^{-(d-1)/2} / (2^α Γ(α+1))` of `μ_α` is positive for `α > -1`. GAPS
entry 16.9; Synopsis 16.9. -/
theorem weinsteinConstant_pos {α : ℝ} (hα : -1 < α) :
    0 < ((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ / (2 ^ α * Real.Gamma (α + 1)) := by
  have := Real.Gamma_pos_of_pos (show 0 < α + 1 by linarith)
  positivity

/-- For `α > -1`, integrability against `μ_α` is integrability against the unnormalized product
measure `dx' ⊗ t^{2α+1} dt`. GAPS entry 16.9; Synopsis 16.9. -/
theorem integrable_prod_of_integrable_weinsteinMeasure {α : ℝ} (hα : -1 < α) {F : E × ℝ → ℂ}
    (hF : Integrable F (weinsteinMeasure E α)) :
    Integrable F ((volume : Measure E).prod
      ((volume.restrict (Ioi 0)).withDensity fun t ↦ ENNReal.ofReal (t ^ (2 * α + 1)))) := by
  rw [weinsteinMeasure_def, integrable_smul_measure (by
    simpa using weinsteinConstant_pos (E := E) hα) ENNReal.ofReal_ne_top] at hF
  exact hF

/-- Fubini for `μ_α`, inner integral in `x_d`: for `α > -1` and `F ∈ L¹_α`, `∫ F dμ_α = A_α ∫_E ∫₀^∞
y^{2α+1} F(u, y) dy du`. GAPS entry 16.9; Synopsis 16.9. -/
theorem integral_weinsteinMeasure_eq_integral_integral {α : ℝ} (hα : -1 < α) {F : E × ℝ → ℂ}
    (hF : Integrable F (weinsteinMeasure E α)) :
    ∫ x, F x ∂weinsteinMeasure E α =
      ((((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ /
        (2 ^ α * Real.Gamma (α + 1)) : ℝ) : ℂ) *
        ∫ u, ∫ y in Ioi (0 : ℝ), ((y ^ (2 * α + 1) : ℝ) : ℂ) * F (u, y) := by
  have hF' := integrable_prod_of_integrable_weinsteinMeasure hα hF
  rw [weinsteinMeasure_def, integral_smul_measure, integral_prod _ hF',
    ENNReal.toReal_ofReal (weinsteinConstant_pos (E := E) hα).le, real_smul]
  simp only [integral_weinsteinWeight]

/-- Fubini for `μ_α`, inner integral in `x'`: for `α > -1` and `F ∈ L¹_α`, `∫ F dμ_α = A_α ∫₀^∞
y^{2α+1} ∫_E F(u, y) du dy`. GAPS entry 16.9; Synopsis 16.9. -/
theorem integral_weinsteinMeasure_eq_integral_integral_swap {α : ℝ} (hα : -1 < α)
    {F : E × ℝ → ℂ} (hF : Integrable F (weinsteinMeasure E α)) :
    ∫ x, F x ∂weinsteinMeasure E α =
      ((((2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2))⁻¹ /
        (2 ^ α * Real.Gamma (α + 1)) : ℝ) : ℂ) *
        ∫ y in Ioi (0 : ℝ), ((y ^ (2 * α + 1) : ℝ) : ℂ) * ∫ u, F (u, y) := by
  have hF' := integrable_prod_of_integrable_weinsteinMeasure hα hF
  rw [weinsteinMeasure_def, integral_smul_measure, integral_prod_symm _ hF',
    ENNReal.toReal_ofReal (weinsteinConstant_pos (E := E) hα).le, real_smul,
    integral_weinsteinWeight]

/-- For `α > -1/2` and `m > 2α + 2`, `(1 + ‖x'‖)^{-(d)} (1 + |x_d|)^{-m}` is `μ_α`-integrable, with
`d = finrank ℝ E + 1`. GAPS entry 16.9; Synopsis 16.9. -/
theorem integrable_decay_weinsteinMeasure {α : ℝ} (hα : -1 / 2 < α) {m : ℕ}
    (hm : 2 * α + 2 < (m : ℝ)) :
    Integrable (fun x : E × ℝ ↦ (1 + ‖x.1‖) ^ (-((Module.finrank ℝ E + 1 : ℕ) : ℝ)) *
      (1 + |x.2|) ^ (-(m : ℝ))) (weinsteinMeasure E α) := by
  rw [weinsteinMeasure_def]
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  exact (integrable_one_add_norm (by push_cast; linarith)).mul_prod
    (integrable_one_add_abs_rpow_weinsteinWeight hα hm)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
open LineDeriv in
/-- For a Schwartz function on `E × ℝ` even in the last variable, `∂_{x_d} F (x) / x_d` has product
decay on `{x_d > 0}`: near `x_d = 0` by the mean value theorem, since `∂_{x_d} F` vanishes there.
GAPS entry 16.9; Synopsis 16.9. -/
theorem exists_norm_div_le_decay {F : 𝓢(E × ℝ, ℂ)} (hF : ∀ x, F (x.1, -x.2) = F x) (k m : ℕ) :
    ∃ C, ∀ x : E × ℝ, 0 < x.2 → ‖(∂_{((0 : E), (1 : ℝ))} F) x / (x.2 : ℂ)‖ ≤
      C * ((1 + ‖x.1‖) ^ (-(k : ℝ)) * (1 + |x.2|) ^ (-(m : ℝ))) := by
  obtain ⟨C₁, hC₁⟩ := exists_norm_le_decay (∂_{((0 : E), (1 : ℝ))} F) k m
  obtain ⟨C₂, hC₂⟩ := exists_norm_le_decay (∂_{((0 : E), (1 : ℝ))}
    (∂_{((0 : E), (1 : ℝ))} F)) k 0
  refine ⟨max C₁ 0 + 2 ^ m * max C₂ 0, fun x hx ↦ ?_⟩
  have hD : 0 ≤ (1 + ‖x.1‖) ^ (-(k : ℝ)) * (1 + |x.2|) ^ (-(m : ℝ)) := by positivity
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le, div_le_iff₀ hx]
  rcases le_or_gt 1 x.2 with h1 | h1
  · calc ‖(∂_{((0 : E), (1 : ℝ))} F) x‖ ≤ max C₁ 0 *
          ((1 + ‖x.1‖) ^ (-(k : ℝ)) * (1 + |x.2|) ^ (-(m : ℝ))) :=
          (hC₁ x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hD)
      _ ≤ max C₁ 0 * ((1 + ‖x.1‖) ^ (-(k : ℝ)) * (1 + |x.2|) ^ (-(m : ℝ))) * x.2 :=
        le_mul_of_one_le_right (mul_nonneg (le_max_right _ _) hD) h1
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_right (by positivity)
  · have hb (s : ℝ) : ‖(∂_{((0 : E), (1 : ℝ))} (∂_{((0 : E), (1 : ℝ))} F)) (x.1, s)‖ ≤
        max C₂ 0 * (1 + ‖x.1‖) ^ (-(k : ℝ)) := by
      have := hC₂ (x.1, s)
      simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun s ↦ (∂_{((0 : E), (1 : ℝ))} F) (x.1, s))
      (fun s _ ↦ (hasDerivAt_schwartz_snd _ x.1 s).hasDerivWithinAt)
      (fun s _ ↦ hb s) x.2 ⟨hx.le, le_rfl⟩
    simp only [lineDerivOp_snd_eq_zero_of_even hF, sub_zero] at hmvt
    have h2 : 1 ≤ 2 ^ m * (1 + |x.2|) ^ (-(m : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
        le_div_iff₀ (by positivity), one_mul, abs_of_pos hx]
      exact pow_le_pow_left₀ (by positivity) (by linarith) m
    have hk : 0 ≤ (1 + ‖x.1‖) ^ (-(k : ℝ)) := by positivity
    calc ‖(∂_{((0 : E), (1 : ℝ))} F) x‖ ≤ max C₂ 0 * (1 + ‖x.1‖) ^ (-(k : ℝ)) * x.2 := hmvt
      _ ≤ 2 ^ m * max C₂ 0 * ((1 + ‖x.1‖) ^ (-(k : ℝ)) * (1 + |x.2|) ^ (-(m : ℝ))) * x.2 := by
        refine mul_le_mul_of_nonneg_right ?_ hx.le
        have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (le_max_right C₂ 0) hk)
        rw [mul_one] at this
        exact this.trans_eq (by ring)
      _ ≤ _ := by nlinarith [le_max_right C₁ 0, mul_nonneg hD hx.le]

omit [MeasurableSpace E] [BorelSpace E] in
open LineDeriv in
/-- On `{x_d > 0}`, the Weinstein operator of a function agreeing there with a Schwartz function `g`
is the partial Laplacian of `g` plus `∂²_{x_d} g + (2α+1)/x_d ∂_{x_d} g`. GAPS entry 16.9; Synopsis
16.9. -/
theorem weinsteinOperator_eq_of_eqOn {α : ℝ} {φ : E × ℝ → ℂ} {g : 𝓢(E × ℝ, ℂ)}
    (hφ : ∀ x, 0 < x.2 → φ x = g x) {x : E × ℝ} (hx : 0 < x.2) :
    weinsteinOperator α φ x = ∑ i, (∂_{((stdOrthonormalBasis ℝ E i, 0) : E × ℝ)}
      (∂_{((stdOrthonormalBasis ℝ E i, 0) : E × ℝ)} g)) x +
      ((∂_{((0 : E), (1 : ℝ))} (∂_{((0 : E), (1 : ℝ))} g)) x +
        ((2 * α + 1) / x.2 : ℝ) * (∂_{((0 : E), (1 : ℝ))} g) x) := by
  have h1 : (fun y : E ↦ φ (y, x.2)) = fun y ↦ g (y, x.2) := funext fun y ↦ hφ (y, x.2) hx
  have h2 : deriv (fun t ↦ φ (x.1, t)) =ᶠ[𝓝 x.2]
      fun t ↦ (∂_{((0 : E), (1 : ℝ))} g) (x.1, t) := by
    filter_upwards [lt_mem_nhds hx] with t ht
    rw [← (hasDerivAt_schwartz_snd g x.1 t).deriv]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [lt_mem_nhds ht] with s hs
    exact hφ (x.1, s) hs
  rw [weinsteinOperator_def, h1, laplacian_schwartz_slice, h2.deriv_eq, h2.eq_of_nhds,
    (hasDerivAt_schwartz_snd _ x.1 x.2).deriv, add_assoc]

/-- `μ_α`-almost every point has `x_d > 0`. GAPS entry 16.1; Synopsis 16.1. -/
theorem ae_weinsteinMeasure_snd_pos (α : ℝ) : ∀ᵐ x ∂weinsteinMeasure E α, 0 < x.2 := by
  rw [ae_iff]
  simpa only [not_lt] using weinsteinMeasure_snd_le_zero (E := E) α

/-- For `α > -1/2`, real `ξ` and `f ∈ L¹_α`, `Λ_α(·, ξ) f ∈ L¹_α`. GAPS entry 16.5; Synopsis 16.5.
-/
theorem integrable_weinsteinKernel_mul {α : ℝ} (hα : -1 / 2 < α) (ξ : E × ℝ) {f : E × ℝ → ℂ}
    (hf : Integrable f (weinsteinMeasure E α)) :
    Integrable (fun x ↦ weinsteinKernel α x (ξ.1, (ξ.2 : ℂ)) * f x) (weinsteinMeasure E α) :=
  hf.bdd_mul ((continuous_weinsteinKernel α).comp
    (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ norm_weinsteinKernel_le_one hα x ξ)

/-- For `α > -1/2`, every Schwartz function on `E × ℝ` is `μ_α`-integrable. GAPS entry 16.1;
Synopsis 16.1. -/
theorem integrable_schwartz_weinsteinMeasure {α : ℝ} (hα : -1 / 2 < α) (F : 𝓢(E × ℝ, ℂ)) :
    Integrable F (weinsteinMeasure E α) := by
  have := weinsteinMeasure_hasTemperateGrowth (E := E) hα
  exact F.integrable

open LineDeriv in
/-- For `α > -1/2` and a Schwartz function `F` even in the last variable, `(2α+1)/x_d ∂_{x_d} F` is
`μ_α`-integrable. GAPS entry 16.9; Synopsis 16.9. -/
theorem integrable_div_lineDerivOp_snd {α : ℝ} (hα : -1 / 2 < α) {F : 𝓢(E × ℝ, ℂ)}
    (hF : ∀ x, F (x.1, -x.2) = F x) :
    Integrable (fun x : E × ℝ ↦ (((2 * α + 1) / x.2 : ℝ) : ℂ) * (∂_{((0 : E), (1 : ℝ))} F) x)
      (weinsteinMeasure E α) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * α + 2)
  obtain ⟨C, hC⟩ := exists_norm_div_le_decay hF (Module.finrank ℝ E + 1) m
  refine Integrable.mono' ((integrable_decay_weinsteinMeasure hα hm).const_mul (|2 * α + 1| * C))
    ?_ ?_
  · exact (((measurable_const.div measurable_snd).complex_ofReal).aestronglyMeasurable).mul
      (∂_{((0 : E), (1 : ℝ))} F).continuous.aestronglyMeasurable
  · filter_upwards [ae_weinsteinMeasure_snd_pos α] with x hx
    have h := hC x hx
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le, abs_of_pos hx] at h
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hx, mul_assoc,
      div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

open LineDeriv in
/-- The `x'`-integral of `Λ_α` times the partial Laplacian of a Schwartz function `g` on a slice
`x_d = y` is `-‖ξ'‖²` times that of `Λ_α g`. GAPS entry 16.9; Synopsis 16.9. -/
theorem integral_weinsteinKernel_mul_laplacian_slice (α : ℝ) (ξ : E × ℝ) (g : 𝓢(E × ℝ, ℂ))
    (y : ℝ) :
    ∫ u, weinsteinKernel α (u, y) (ξ.1, (ξ.2 : ℂ)) * ∑ i,
        (∂_{((stdOrthonormalBasis ℝ E i, 0) : E × ℝ)}
          (∂_{((stdOrthonormalBasis ℝ E i, 0) : E × ℝ)} g)) (u, y) =
      -((‖ξ.1‖ ^ 2 : ℝ) : ℂ) * ∫ u, weinsteinKernel α (u, y) (ξ.1, (ξ.2 : ℂ)) * g (u, y) := by
  obtain ⟨S, hS⟩ := exists_schwartz_slice g y
  have hΔ (u : E) : ∑ i, (∂_{((stdOrthonormalBasis ℝ E i, 0) : E × ℝ)}
      (∂_{((stdOrthonormalBasis ℝ E i, 0) : E × ℝ)} g)) (u, y) = Δ S u := by
    rw [← laplacian_schwartz_slice, SchwartzMap.laplacian_apply, funext fun v ↦ (hS v).symm]
  simp only [weinsteinKernel_def, hΔ, ← hS, mul_comm (exp _) (besselJNormalized _ _),
    mul_assoc, integral_const_mul, integral_cexp_inner_mul_laplacian]
  ring

open LineDeriv in
/-- The `x'` part of the operational rule: for `α > -1/2` and a Schwartz function `g`, `∫ Λ_α(·, ξ)
Δ_{x'} g dμ_α = -‖ξ'‖² ∫ Λ_α(·, ξ) g dμ_α`. GAPS entry 16.9; Synopsis 16.9. -/
theorem integral_weinsteinKernel_mul_laplacian {α : ℝ} (hα : -1 / 2 < α) (ξ : E × ℝ)
    (g : 𝓢(E × ℝ, ℂ)) :
    ∫ x, weinsteinKernel α x (ξ.1, (ξ.2 : ℂ)) * ∑ i,
        (∂_{((stdOrthonormalBasis ℝ E i, 0) : E × ℝ)}
          (∂_{((stdOrthonormalBasis ℝ E i, 0) : E × ℝ)} g)) x ∂weinsteinMeasure E α =
      -((‖ξ.1‖ ^ 2 : ℝ) : ℂ) *
        ∫ x, weinsteinKernel α x (ξ.1, (ξ.2 : ℂ)) * g x ∂weinsteinMeasure E α := by
  have hα1 : -1 < α := by linarith
  have hG := integrable_weinsteinKernel_mul hα ξ (integrable_schwartz_weinsteinMeasure hα
    (∑ i, (∂_{((stdOrthonormalBasis ℝ E i, 0) : E × ℝ)}
      (∂_{((stdOrthonormalBasis ℝ E i, 0) : E × ℝ)} g))))
  simp only [sum_apply] at hG
  rw [integral_weinsteinMeasure_eq_integral_integral_swap hα1 hG,
    integral_weinsteinMeasure_eq_integral_integral_swap hα1
      (integrable_weinsteinKernel_mul hα ξ (integrable_schwartz_weinsteinMeasure hα g))]
  simp only [integral_weinsteinKernel_mul_laplacian_slice, mul_left_comm _ (-_ : ℂ),
    integral_const_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For `r ≥ 0`, `y^r F(u, y) → 0` as `y → ∞` for a Schwartz function `F` on `E × ℝ`. GAPS entry
16.9; Synopsis 16.9. -/
theorem tendsto_rpow_mul_schwartz_atTop (F : 𝓢(E × ℝ, ℂ)) (u : E) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun y : ℝ ↦ ((y ^ r : ℝ) : ℂ) * F (u, y)) atTop (𝓝 0) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (r + 1)
  obtain ⟨C, hC⟩ := exists_norm_le_decay F 0 m
  have hlim : Tendsto (fun y : ℝ ↦ C * (1 + y) ^ (-((m : ℝ) - r))) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (show 0 < (m : ℝ) - r by linarith)).comp
      (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    simpa using this.const_mul C
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with y hy
  have h := hC (u, y)
  simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, one_mul, abs_of_pos hy] at h
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hy.le _)]
  have h1 : y ^ r ≤ (1 + y) ^ r := Real.rpow_le_rpow hy.le (by linarith) hr
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans h
    exact nonneg_of_mul_nonneg_left this (by positivity)
  calc y ^ r * ‖F (u, y)‖ ≤ (1 + y) ^ r * (C * (1 + y) ^ (-(m : ℝ))) :=
        mul_le_mul h1 h (norm_nonneg _) (by positivity)
    _ = C * (1 + y) ^ (-((m : ℝ) - r)) := by
      rw [mul_left_comm, ← Real.rpow_add (by linarith)]
      ring_nf

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Dropping the unimodular factor `e^{-i ⟪u, ξ'⟫}` of `Λ_α((u, y), ξ)` preserves integrability in
`y`. GAPS entry 16.9; Synopsis 16.9. -/
theorem integrableOn_of_weinsteinKernel_mul {α : ℝ} (ξ : E × ℝ) (u : E) {f : ℝ → ℂ}
    (hf : IntegrableOn (fun y : ℝ ↦ ((y ^ (2 * α + 1) : ℝ) : ℂ) *
      (weinsteinKernel α (u, y) (ξ.1, (ξ.2 : ℂ)) * f y)) (Ioi 0)) :
    IntegrableOn (fun y : ℝ ↦ ((y ^ (2 * α + 1) : ℝ) : ℂ) *
      besselJNormalized α (y * ξ.2) * f y) (Ioi 0) := by
  refine IntegrableOn.congr_fun (Integrable.const_mul hf (exp (I * ⟪u, ξ.1⟫)))
    (fun y _ ↦ ?_) measurableSet_Ioi
  simp only [weinsteinKernel_def]
  rw [show exp (I * ⟪u, ξ.1⟫) * (((y ^ (2 * α + 1) : ℝ) : ℂ) * (exp (-(I * ⟪u, ξ.1⟫)) *
    besselJNormalized α (y * ξ.2) * f y)) = (exp (I * ⟪u, ξ.1⟫) * exp (-(I * ⟪u, ξ.1⟫))) *
      (((y ^ (2 * α + 1) : ℝ) : ℂ) * besselJNormalized α (y * ξ.2) * f y) by ring,
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
open LineDeriv in
/-- The `x_d` part of the operational rule on a line `x' = u`: under absolute convergence, `∫₀^∞
y^{2α+1} Λ_α L_α g dy = -ξ_d² ∫₀^∞ y^{2α+1} Λ_α g dy` for a Schwartz function `g`. GAPS entry 16.9;
Synopsis 16.9. -/
theorem integral_weinsteinKernel_mul_besselOperator_slice {α : ℝ} (hα : -1 / 2 < α)
    (ξ : E × ℝ) (g : 𝓢(E × ℝ, ℂ)) (u : E)
    (hi₁ : IntegrableOn (fun y : ℝ ↦ ((y ^ (2 * α + 1) : ℝ) : ℂ) *
      (weinsteinKernel α (u, y) (ξ.1, (ξ.2 : ℂ)) *
        ((∂_{((0 : E), (1 : ℝ))} (∂_{((0 : E), (1 : ℝ))} g)) (u, y) +
          ((2 * α + 1) / y : ℝ) * (∂_{((0 : E), (1 : ℝ))} g) (u, y)))) (Ioi 0))
    (hi₂ : IntegrableOn (fun y : ℝ ↦ ((y ^ (2 * α + 1) : ℝ) : ℂ) *
      (weinsteinKernel α (u, y) (ξ.1, (ξ.2 : ℂ)) * g (u, y))) (Ioi 0)) :
    ∫ y in Ioi (0 : ℝ), ((y ^ (2 * α + 1) : ℝ) : ℂ) *
      (weinsteinKernel α (u, y) (ξ.1, (ξ.2 : ℂ)) *
        ((∂_{((0 : E), (1 : ℝ))} (∂_{((0 : E), (1 : ℝ))} g)) (u, y) +
          ((2 * α + 1) / y : ℝ) * (∂_{((0 : E), (1 : ℝ))} g) (u, y))) =
      -(ξ.2 : ℂ) ^ 2 * ∫ y in Ioi (0 : ℝ), ((y ^ (2 * α + 1) : ℝ) : ℂ) *
        (weinsteinKernel α (u, y) (ξ.1, (ξ.2 : ℂ)) * g (u, y)) := by
  have ht : Tendsto (fun y : ℝ ↦ ((y ^ (2 * α + 1) : ℝ) : ℂ) * (y * g (u, y))) atTop (𝓝 0) := by
    refine (tendsto_rpow_mul_schwartz_atTop g u (r := 2 * α + 2) (by linarith)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [show 2 * α + 2 = 2 * α + 1 + 1 by ring, Real.rpow_add hy, Real.rpow_one]
    push_cast
    ring
  have h := integral_rpow_mul_besselOperator hα ξ.2 (hasDerivAt_schwartz_snd g u)
    (hasDerivAt_schwartz_snd _ u) (integrableOn_of_weinsteinKernel_mul ξ u hi₁)
    (integrableOn_of_weinsteinKernel_mul ξ u hi₂)
    (tendsto_rpow_mul_schwartz_atTop _ u (by linarith)) ht
  simp only [weinsteinKernel_def, mul_left_comm _ (exp _), mul_assoc, integral_const_mul]
  simp only [← mul_assoc] at h ⊢
  rw [h]
  ring

open LineDeriv in
/-- The `x_d` part of the operational rule: for `α > -1/2` and a Schwartz function `g` even in the
last variable, `∫ Λ_α(·, ξ) L_α g dμ_α = -ξ_d² ∫ Λ_α(·, ξ) g dμ_α`. GAPS entry 16.9; Synopsis 16.9.
-/
theorem integral_weinsteinKernel_mul_besselOperator {α : ℝ} (hα : -1 / 2 < α) (ξ : E × ℝ)
    {g : 𝓢(E × ℝ, ℂ)} (hg : ∀ x, g (x.1, -x.2) = g x) :
    ∫ x, weinsteinKernel α x (ξ.1, (ξ.2 : ℂ)) *
        ((∂_{((0 : E), (1 : ℝ))} (∂_{((0 : E), (1 : ℝ))} g)) x +
          ((2 * α + 1) / x.2 : ℝ) * (∂_{((0 : E), (1 : ℝ))} g) x) ∂weinsteinMeasure E α =
      -(ξ.2 : ℂ) ^ 2 *
        ∫ x, weinsteinKernel α x (ξ.1, (ξ.2 : ℂ)) * g x ∂weinsteinMeasure E α := by
  have hα1 : -1 < α := by linarith
  have hL := integrable_weinsteinKernel_mul hα ξ ((integrable_schwartz_weinsteinMeasure hα
    (∂_{((0 : E), (1 : ℝ))} (∂_{((0 : E), (1 : ℝ))} g))).add
      (integrable_div_lineDerivOp_snd hα hg))
  simp only [Pi.add_apply] at hL
  have h0 := integrable_weinsteinKernel_mul hα ξ (integrable_schwartz_weinsteinMeasure hα g)
  rw [integral_weinsteinMeasure_eq_integral_integral hα1 hL,
    integral_weinsteinMeasure_eq_integral_integral hα1 h0, mul_left_comm]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(integrable_prod_of_integrable_weinsteinMeasure hα1 hL).prod_right_ae,
    (integrable_prod_of_integrable_weinsteinMeasure hα1 h0).prod_right_ae] with u hu hu0
  exact integral_weinsteinKernel_mul_besselOperator_slice hα ξ g u
    (integrable_weinsteinWeight_iff.mp hu) (integrable_weinsteinWeight_iff.mp hu0)

open LineDeriv in
/-- The operational rule: for `α > -1/2`, `φ ∈ 𝒮_*` and real `ξ`,
`𝓕_α (Δ_α φ) (ξ) = -‖ξ‖² 𝓕_α φ (ξ)`. Synopsis 16.9; GAPS entry 16.9; Upadhyay–Sartaj,
Proposition 4.5, p. 36. -/
theorem weinsteinTransform_weinsteinOperator {α : ℝ} (hα : -1 / 2 < α) {φ : E × ℝ → ℂ}
    (hφ : φ ∈ weinsteinSchwartz E) (ξ : E × ℝ) :
    weinsteinTransform α (weinsteinOperator α φ) ξ =
      -((‖ξ.1‖ ^ 2 + ξ.2 ^ 2 : ℝ) : ℂ) * weinsteinTransform α φ ξ := by
  obtain ⟨g, hg, hφg⟩ := hφ
  have h1 : weinsteinTransform α (weinsteinOperator α φ) ξ =
      ∫ x, (weinsteinKernel α x (ξ.1, (ξ.2 : ℂ)) * ∑ i,
        (∂_{((stdOrthonormalBasis ℝ E i, 0) : E × ℝ)}
          (∂_{((stdOrthonormalBasis ℝ E i, 0) : E × ℝ)} g)) x +
        weinsteinKernel α x (ξ.1, (ξ.2 : ℂ)) *
        ((∂_{((0 : E), (1 : ℝ))} (∂_{((0 : E), (1 : ℝ))} g)) x +
          ((2 * α + 1) / x.2 : ℝ) * (∂_{((0 : E), (1 : ℝ))} g) x)) ∂weinsteinMeasure E α := by
    refine integral_congr_ae ?_
    filter_upwards [ae_weinsteinMeasure_snd_pos α] with x hx
    rw [weinsteinOperator_eq_of_eqOn hφg hx, mul_add]
  have h2 : weinsteinTransform α φ ξ =
      ∫ x, weinsteinKernel α x (ξ.1, (ξ.2 : ℂ)) * g x ∂weinsteinMeasure E α := by
    refine integral_congr_ae ?_
    filter_upwards [ae_weinsteinMeasure_snd_pos α] with x hx
    rw [hφg x hx]
  have hG := integrable_weinsteinKernel_mul hα ξ (integrable_schwartz_weinsteinMeasure hα
    (∑ i, (∂_{((stdOrthonormalBasis ℝ E i, 0) : E × ℝ)}
      (∂_{((stdOrthonormalBasis ℝ E i, 0) : E × ℝ)} g))))
  simp only [sum_apply] at hG
  have hL := integrable_weinsteinKernel_mul hα ξ ((integrable_schwartz_weinsteinMeasure hα
    (∂_{((0 : E), (1 : ℝ))} (∂_{((0 : E), (1 : ℝ))} g))).add
      (integrable_div_lineDerivOp_snd hα hg))
  simp only [Pi.add_apply] at hL
  rw [h1, h2, integral_add hG hL, integral_weinsteinKernel_mul_laplacian hα,
    integral_weinsteinKernel_mul_besselOperator hα ξ hg]
  push_cast
  ring

end SFIT.Weinstein
