/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.FractionalIntegral.Basic
public import Mathlib.Analysis.MellinTransform

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.MellinTransform.Convolution
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate

/-!
# Laplace and Mellin transforms of fractional integrals

* `integral_exp_mul_riemannLiouvilleIntegral`: `𝓛 [I^α_+ f] (s) = s^{-α} 𝓛 f (s)` for
  `re s > σ` when `∫_0^∞ ‖f(t)‖ e^{-σ t} dt < ∞` (GAPS entry 13.3). It is stated with
  explicit integrals; section 4's Laplace transform is not imported here. The proof is Fubini
  on `0 < u < t < ∞` and TauCeti's Gamma integral
  `Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos`.
* `hasMellin_riemannLiouvilleIntegral`, `hasMellin_weylIntegral`: the Mellin transforms of
  `I^α_{0+} f` and `I^α_- f` (GAPS entry 13.5). Each identity is a Beta integral after the
  scaling `t = x u`, through TauCeti's `TauCeti.hasMellin_integral_mul_comp_mul`.

Synopsis 13.3 and 13.5; GAPS entries 13.3 and 13.5. Debnath–Bhatta, §6.2, (6.2.1)–(6.2.8),
p. 312, (8.5.13), p. 383, and (8.5.27)–(8.5.28), p. 386.
-/

public noncomputable section

open MeasureTheory Set

namespace SFIT.FractionalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Translation `r ↦ u + r` sends `(0, ∞)` onto `(u, ∞)`. GAPS and Synopsis 13.3. -/
private theorem integral_Ioi_comp_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : ℝ) (g : ℝ → F) :
    ∫ t in Ioi u, g t = ∫ r in Ioi 0, g (u + r) := by
  have himg : (fun r : ℝ ↦ u + r) '' Ioi 0 = Ioi u := by
    ext t
    constructor
    · rintro ⟨r, hr, rfl⟩
      rw [mem_Ioi] at hr ⊢
      linarith
    · intro ht
      refine ⟨t - u, ?_, ?_⟩
      · rw [mem_Ioi] at ht ⊢
        linarith
      · ring
  have hinj : InjOn (fun r : ℝ ↦ u + r) (Ioi 0) := fun _ _ _ _ h ↦ add_left_cancel h
  rw [← himg, integral_image_eq_integral_abs_deriv_smul (f := fun r : ℝ ↦ u + r)
    (f' := fun _ ↦ (1 : ℝ)) measurableSet_Ioi
    (fun r _ ↦ ((hasDerivAt_id r).const_add u).hasDerivWithinAt (s := Ioi 0)) hinj]
  simp only [abs_one, one_smul]

/-- The norm of `e^{-s t} (t - u)^{α - 1}` on `t > u`, and `0` otherwise. GAPS entry 13.3.
Synopsis 13.3. -/
private theorem norm_exp_mul_kernel (α s : ℂ) (t u : ℝ) :
    ‖Complex.exp (-(s * t)) * riemannLiouvilleKernel α (t, u)‖ =
      (Ioi u).indicator (fun t ↦ Real.exp (-(s.re * t)) * (t - u) ^ (α.re - 1)) t := by
  by_cases htu : u < t
  · rw [riemannLiouvilleKernel]
    simp only [htu, ↓reduceIte]
    rw [norm_mul, Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr htu),
      indicator_of_mem (mem_Ioi.mpr htu)]
    have hre : (-(s * t)).re = -(s.re * t) := by
      rw [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
    rw [hre, Complex.sub_re, Complex.one_re]
  · rw [riemannLiouvilleKernel]
    simp only [htu, ↓reduceIte, mul_zero, norm_zero,
      indicator_of_notMem (mt mem_Ioi.mp htu)]

/-- Integrating the norm in `t > u` recovers `e^{-(re s) u} Γ(re α) (re s)^{-re α}`.
GAPS and Synopsis 13.3. -/
private theorem integral_norm_exp_mul_kernel {α s : ℂ} (hα : 0 < α.re) (hs : 0 < s.re) {u : ℝ}
    (hu : 0 < u) :
    ∫ t in Ioi (0 : ℝ), ‖Complex.exp (-(s * t)) * riemannLiouvilleKernel α (t, u)‖ =
      Real.exp (-(s.re * u)) * Real.Gamma α.re * s.re ^ (-α.re) := by
  set g : ℝ → ℝ := fun t ↦ Real.exp (-(s.re * t)) * (t - u) ^ (α.re - 1)
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      ‖Complex.exp (-(s * t)) * riemannLiouvilleKernel α (t, u)‖ = (Ioi u).indicator g t :=
    fun t _ ↦ norm_exp_mul_kernel α s t u
  have hsub : Ioi u ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hu.le
  have hind : (Ioi (0 : ℝ)).indicator ((Ioi u).indicator g) = (Ioi u).indicator g := by
    rw [indicator_indicator, inter_eq_right.mpr hsub]
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, ← integral_indicator measurableSet_Ioi, hind,
    integral_indicator measurableSet_Ioi, integral_Ioi_comp_add u g]
  have hcongr : ∀ r ∈ Ioi (0 : ℝ), g (u + r) =
      Real.exp (-(s.re * u)) * (r ^ (α.re - 1) * Real.exp (-(s.re * r))) := by
    intro r _
    have hexp : Real.exp (-(s.re * (u + r))) =
        Real.exp (-(s.re * u)) * Real.exp (-(s.re * r)) := by
      rw [show s.re * (u + r) = s.re * u + s.re * r by ring, neg_add, Real.exp_add]
    simp only [g, add_sub_cancel_left, hexp]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hα hs, one_div, ← Real.rpow_neg_eq_inv_rpow,
    mul_assoc, mul_comm (s.re ^ (-α.re)) (Real.Gamma α.re)]

/-- For `0 < re α` and `0 < re s`, the inner Laplace integral is
`∫_{t > u} e^{-s t} (t - u)^{α - 1} dt = e^{-s u} Γ(α) s^{-α}`. GAPS and Synopsis 13.3. -/
private theorem integral_exp_mul_kernel {α s : ℂ} (hα : 0 < α.re) (hs : 0 < s.re) {u : ℝ}
    (hu : 0 < u) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-(s * t)) * riemannLiouvilleKernel α (t, u) =
      Complex.exp (-(s * u)) * Complex.Gamma α * s ^ (-α) := by
  set g : ℝ → ℂ := fun t ↦ Complex.exp (-(s * t)) * ((t - u : ℝ) : ℂ) ^ (α - 1)
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      Complex.exp (-(s * t)) * riemannLiouvilleKernel α (t, u) = (Ioi u).indicator g t := by
    intro t _
    by_cases htu : u < t
    · simp only [g, riemannLiouvilleKernel, htu, ↓reduceIte,
        indicator_of_mem (mem_Ioi.mpr htu)]
    · simp only [riemannLiouvilleKernel, htu, ↓reduceIte, mul_zero,
        indicator_of_notMem (mt mem_Ioi.mp htu)]
  have hsub : Ioi u ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hu.le
  have hind : (Ioi (0 : ℝ)).indicator ((Ioi u).indicator g) = (Ioi u).indicator g := by
    rw [indicator_indicator, inter_eq_right.mpr hsub]
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, ← integral_indicator measurableSet_Ioi, hind,
    integral_indicator measurableSet_Ioi, integral_Ioi_comp_add u g]
  have hcongr : ∀ r ∈ Ioi (0 : ℝ), g (u + r) =
      Complex.exp (-(s * u)) * (((r : ℝ) : ℂ) ^ (α - 1) * Complex.exp (-(s * r))) := by
    intro r _
    simp only [g, add_sub_cancel_left]
    have hcast : ((u + r : ℝ) : ℂ) = (u : ℂ) + r := by
      push_cast
      rfl
    rw [hcast]
    have hsum : s * ((u : ℂ) + r) = s * u + s * r := by ring
    rw [hsum, neg_add, Complex.exp_add, mul_assoc, mul_comm (Complex.exp (-(s * r)))]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hα hs, mul_assoc]

omit [CompleteSpace E] in
/-- The weight `e^{-(re s) t} ‖f t‖` is integrable when `σ < re s`. GAPS and Synopsis 13.3. -/
private theorem integrableOn_exp_re_mul_norm {s : ℂ} {σ : ℝ} (hs : σ < s.re) {f : ℝ → E}
    (hf : IntegrableOn (fun t ↦ Real.exp (-(σ * t)) • f t) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-(s.re * t)) * ‖f t‖) (Ioi 0) := by
  have hg : (fun t ↦ Real.exp (-(s.re * t)) * ‖f t‖) =
      fun t ↦ Real.exp ((σ - s.re) * t) * ‖Real.exp (-(σ * t)) • f t‖ := by
    funext t
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
    congr 1
    rw [sub_mul, sub_eq_add_neg, add_assoc, add_left_comm (σ * t), add_neg_cancel, add_zero]
  rw [hg]
  refine hf.norm.mono_nonneg ?_ ?_ ?_
  · exact ((by fun_prop : Measurable fun t : ℝ ↦ Real.exp ((σ - s.re) * t)).aestronglyMeasurable.mul
      hf.norm.aestronglyMeasurable)
  · filter_upwards with t
    exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.le)
        (mem_Ioi.mp ht).le))

omit [CompleteSpace E] in
/-- Absolute convergence of `e^{-s t} (t - u)^{α - 1} • f u` on `(0, ∞)²`. GAPS entry 13.3.
Synopsis 13.3. -/
private theorem integrable_exp_kernel_smul {α s : ℂ} (hα : 0 < α.re) (hs : 0 < s.re) {f : ℝ → E}
    (hf : IntegrableOn (fun t ↦ Real.exp (-(s.re * t)) * ‖f t‖) (Ioi 0))
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi 0))) :
    Integrable (fun p : ℝ × ℝ ↦
        (Complex.exp (-(s * p.1)) * riemannLiouvilleKernel α p) • f p.2)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  set μ := volume.restrict (Ioi (0 : ℝ))
  set K : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (-(s * p.1)) * riemannLiouvilleKernel α p
  set C : ℝ := Real.Gamma α.re * s.re ^ (-α.re)
  have hC : 0 < C := mul_pos (Real.Gamma_pos_of_pos hα) (Real.rpow_pos_of_pos hs _)
  have hK : Measurable K :=
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦ Complex.exp (-(s * p.1))).mul
      (measurable_riemannLiouvilleKernel α)
  refine integrable_prod_smul_of_integral_norm hK hm (w := fun u ↦ Real.exp (-(s.re * u)) * C)
    ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hint := integral_norm_exp_mul_kernel hα hs hu
    refine ⟨Integrable.of_integral_ne_zero ?_, ?_⟩
    · rw [hint]
      positivity
    · rw [hint, mul_assoc]
  · exact (hf.smul C).congr (ae_of_all _ fun u ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, mul_assoc])

omit [CompleteSpace E] in
/-- On `(0, ∞)` the kernel section is the interval integral in `I^α_{0+}`. GAPS entry 13.3.
Synopsis 13.3. -/
private theorem integral_riemannLiouvilleKernel_Ioi {α : ℂ} {t : ℝ} (ht : 0 < t) (f : ℝ → E) :
    ∫ u in Ioi (0 : ℝ), riemannLiouvilleKernel α (t, u) • f u =
      ∫ u in (0 : ℝ)..t, ((t - u : ℝ) : ℂ) ^ (α - 1) • f u := by
  have hW : (fun u ↦ riemannLiouvilleKernel α (t, u) • f u) =
      (Iio t).indicator (fun u ↦ ((t - u : ℝ) : ℂ) ^ (α - 1) • f u) := by
    funext u
    by_cases hu : u < t <;> simp [riemannLiouvilleKernel, hu]
  have hC : Iio t ∩ Ioi (0 : ℝ) = Ioo 0 t := by
    ext u
    simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_Ioo]
    exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩
  rw [hW, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, hC,
    intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]

omit [CompleteSpace E] in
/-- The `t`-section of the Laplace kernel is `Γ(α) e^{-s t} • I^α_{0+} f (t)`. GAPS entry 13.3.
Synopsis 13.3. -/
private theorem integral_exp_kernel_section {α s : ℂ} (hα : 0 < α.re) {t : ℝ} (ht : 0 < t)
    (f : ℝ → E) :
    ∫ u in Ioi (0 : ℝ),
        (Complex.exp (-(s * t)) * riemannLiouvilleKernel α (t, u)) • f u =
      Complex.Gamma α • (Complex.exp (-(s * t)) • riemannLiouvilleIntegral α 0 f t) := by
  have hΓ : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hα
  simp_rw [mul_smul, integral_smul]
  rw [integral_riemannLiouvilleKernel_Ioi ht, riemannLiouvilleIntegral_def, smul_smul, smul_smul]
  congr 1
  field_simp [hΓ]

/-- The `u`-section integrates to `e^{-s u} Γ(α) s^{-α} • f u`. GAPS and Synopsis 13.3. -/
private theorem integral_exp_kernel_section_u {α s : ℂ} (hα : 0 < α.re) (hs : 0 < s.re) {u : ℝ}
    (hu : 0 < u) (f : ℝ → E) :
    ∫ t in Ioi (0 : ℝ),
        (Complex.exp (-(s * t)) * riemannLiouvilleKernel α (t, u)) • f u =
      (Complex.exp (-(s * u)) * Complex.Gamma α * s ^ (-α)) • f u := by
  rw [integral_smul_const, integral_exp_mul_kernel hα hs hu]

/-- The Laplace transform of a fractional integral: let `0 < re α`, `0 ≤ σ < re s`, and let `f`
satisfy `∫_0^∞ ‖f(t)‖ e^{-σ t} dt < ∞`. Then `t ↦ e^{-s t} I^α_{0+} f (t)` is integrable on
`(0, ∞)` and `∫_0^∞ e^{-s t} I^α_{0+} f (t) dt = s^{-α} ∫_0^∞ e^{-s t} f(t) dt`, with the
principal branch of `s^{-α}`. Synopsis 13.3; GAPS entry 13.3; Debnath–Bhatta, (6.2.1)–(6.2.8),
p. 312. -/
theorem integral_exp_mul_riemannLiouvilleIntegral {α s : ℂ} (hα : 0 < α.re) {σ : ℝ}
    (hσ : 0 ≤ σ) (hs : σ < s.re) {f : ℝ → E}
    (hf : IntegrableOn (fun t ↦ Real.exp (-(σ * t)) • f t) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s * t)) • riemannLiouvilleIntegral α 0 f t)
        (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Complex.exp (-(s * t)) • riemannLiouvilleIntegral α 0 f t =
        s ^ (-α) • ∫ t in Ioi (0 : ℝ), Complex.exp (-(s * t)) • f t := by
  have hs0 : 0 < s.re := lt_of_le_of_lt hσ hs
  have hΓ : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hα
  set μ := volume.restrict (Ioi (0 : ℝ))
  set K : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (-(s * p.1)) * riemannLiouvilleKernel α p
  have hm : AEStronglyMeasurable f μ :=
    (aestronglyMeasurable_smul_iff₀
        (by fun_prop : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-(σ * t))) μ)
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).ne')).1
      hf.aestronglyMeasurable
  have hG := integrable_exp_kernel_smul hα hs0 (integrableOn_exp_re_mul_norm hs hf) hm
  have hsec : (fun t ↦ ∫ u, K (t, u) • f u ∂μ) =ᵐ[μ] fun t ↦
      Complex.Gamma α • (Complex.exp (-(s * t)) • riemannLiouvilleIntegral α 0 f t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa [K] using integral_exp_kernel_section hα ht f
  have hint : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s * t)) •
      riemannLiouvilleIntegral α 0 f t) (Ioi (0 : ℝ)) := by
    refine ((hG.integral_prod_left.congr hsec).smul (Complex.Gamma α)⁻¹).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    simp only [Pi.smul_apply, smul_smul, inv_mul_cancel_left₀ hΓ]
  refine ⟨hint, ?_⟩
  have hswap := integral_integral_swap (f := fun t u ↦ K (t, u) • f u) hG
  have hL : ∫ t, ∫ u, K (t, u) • f u ∂μ ∂μ =
      Complex.Gamma α • ∫ (t : ℝ) in Ioi (0 : ℝ), Complex.exp (-(s * t)) •
        riemannLiouvilleIntegral α 0 f t := by
    rw [integral_congr_ae hsec, integral_smul]
  have hR : ∫ u, ∫ t, K (t, u) • f u ∂μ ∂μ =
      (Complex.Gamma α * s ^ (-α)) •
        ∫ (u : ℝ) in Ioi (0 : ℝ), Complex.exp (-(s * u)) • f u := by
    have huae : (fun u : ℝ ↦ ∫ t, K (t, u) • f u ∂μ) =ᵐ[μ]
        (fun u : ℝ ↦ (Complex.exp (-(s * u)) * Complex.Gamma α * s ^ (-α)) • f u) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      simpa [K] using integral_exp_kernel_section_u hα hs0 hu f
    have hfact : (fun u : ℝ ↦
          (Complex.exp (-(s * u)) * Complex.Gamma α * s ^ (-α)) • f u) =
        fun u : ℝ ↦ (Complex.Gamma α * s ^ (-α)) • (Complex.exp (-(s * u)) • f u) := by
      funext u
      rw [smul_smul]
      congr 1
      rw [mul_assoc, mul_comm (Complex.exp (-(s * u)))]
    rw [integral_congr_ae huae, hfact, integral_smul]
  have hEq : Complex.Gamma α • ∫ (t : ℝ) in Ioi (0 : ℝ), Complex.exp (-(s * t)) •
        riemannLiouvilleIntegral α 0 f t =
      (Complex.Gamma α * s ^ (-α)) •
        ∫ (t : ℝ) in Ioi (0 : ℝ), Complex.exp (-(s * t)) • f t := by
    rw [← hL, hswap, hR]
  have hcancel := congrArg (fun v : E ↦ (Complex.Gamma α)⁻¹ • v) hEq
  rwa [inv_smul_smul₀ hΓ, smul_smul, inv_mul_cancel_left₀ hΓ] at hcancel

open Complex TauCeti

/-- `y ↦ 1/y` sends `(0, 1)` onto `(1, ∞)`. GAPS and Synopsis 13.5. -/
private theorem inv_image_Ioo_eq_Ioi :
    (fun y : ℝ ↦ y⁻¹) '' Ioo (0 : ℝ) 1 = Ioi 1 := by
  ext t
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact mem_Ioi.mpr ((one_lt_inv₀ hy.1).mpr hy.2)
  · intro ht
    have ht1 : 1 < t := mem_Ioi.mp ht
    exact ⟨t⁻¹, ⟨inv_pos.mpr (zero_lt_one.trans ht1), inv_lt_one_of_one_lt₀ ht1⟩, inv_inv t⟩

/-- Inversion `t = 1/y` on `(1, ∞)`, with Jacobian `y⁻²`. GAPS and Synopsis 13.5. -/
private theorem integral_Ioi_one_comp_inv (g : ℝ → ℂ) :
    ∫ t in Ioi (1 : ℝ), g t = ∫ y in Ioo (0 : ℝ) 1, (y ^ 2)⁻¹ • g y⁻¹ := by
  have hinj : InjOn (fun y : ℝ ↦ y⁻¹) (Ioo 0 1) := fun _ _ _ _ h ↦ inv_injective h
  rw [← inv_image_Ioo_eq_Ioi, integral_image_eq_integral_abs_deriv_smul
    (f := fun y : ℝ ↦ y⁻¹) (f' := fun y ↦ -((y ^ 2)⁻¹)) measurableSet_Ioo
    (fun y hy ↦ (hasDerivAt_inv (mem_Ioo.mp hy).1.ne').hasDerivWithinAt (s := Ioo 0 1)) hinj]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
  rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hy.1))]

/-- The same inversion preserves integrability. GAPS and Synopsis 13.5. -/
private theorem integrableOn_Ioi_one_comp_inv {g : ℝ → ℂ}
    (hg : IntegrableOn (fun y : ℝ ↦ (y ^ 2)⁻¹ • g y⁻¹) (Ioo (0 : ℝ) 1)) :
    IntegrableOn g (Ioi 1) := by
  have hinj : InjOn (fun y : ℝ ↦ y⁻¹) (Ioo 0 1) := fun _ _ _ _ h ↦ inv_injective h
  rw [← inv_image_Ioo_eq_Ioi, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun y hy ↦ (hasDerivAt_inv (mem_Ioo.mp hy).1.ne').hasDerivWithinAt (s := Ioo 0 1)) hinj]
  refine hg.congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
  rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hy.1))]

/-- The kernel `1_{t > 1} (t - 1)^{α - 1}` of the scaled Weyl integral. GAPS and Synopsis 13.5. -/
private def weylMellinKernel (α : ℂ) : ℝ → ℂ :=
  (Ioi (1 : ℝ)).indicator (fun t ↦ ((t - 1 : ℝ) : ℂ) ^ (α - 1))

/-- The kernel `1_{(0, 1)} (1 - u)^{α - 1}` of the scaled Riemann–Liouville integral.
GAPS and Synopsis 13.5. -/
private def rlMellinKernel (α : ℂ) : ℝ → ℂ :=
  (Ioo (0 : ℝ) 1).indicator (fun u ↦ (1 - (u : ℂ)) ^ (α - 1))

/-- The inverted Weyl kernel is the Beta integrand. GAPS and Synopsis 13.5. -/
private theorem weylKernel_pull_beta {α s : ℂ} {y : ℝ} (hy : 0 < y) (hy1 : y < 1) :
    (y ^ 2)⁻¹ • (((y⁻¹ : ℝ) : ℂ) ^ ((1 - s - α) - 1) *
        ((y⁻¹ - 1 : ℝ) : ℂ) ^ (α - 1)) =
      (y : ℂ) ^ (s - 1) * (1 - (y : ℂ)) ^ (α - 1) := by
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have h1y : 0 ≤ 1 - y := (sub_pos.mpr hy1).le
  have hsub : (y⁻¹ - 1 : ℝ) = (1 - y) / y := by rw [inv_eq_one_div]; field_simp
  rw [RCLike.real_smul_eq_coe_mul, hsub, ofReal_inv y, ofReal_div (1 - y) y]
  rw [inv_cpow_ofReal_nonneg hy.le ((1 - s - α) - 1), ← cpow_neg (y : ℂ) ((1 - s - α) - 1)]
  rw [div_cpow_ofReal_nonneg h1y hy.le (α - 1), ofReal_sub, ofReal_one, div_eq_mul_inv,
    ← cpow_neg (y : ℂ) (α - 1)]
  conv_lhs =>
    enter [1]
    simp only [map_inv₀, map_pow]
    rw [← cpow_natCast _ 2, ← cpow_neg, show algebraMap ℝ ℂ y = (y : ℂ) from rfl]
  rw [mul_left_comm ((y : ℂ) ^ (-((1 - s - α) - 1))) ((1 - (y : ℂ)) ^ (α - 1))
    ((y : ℂ) ^ (-(α - 1)))]
  rw [mul_left_comm _ ((1 - (y : ℂ)) ^ (α - 1))]
  conv_lhs =>
    enter [2]
    rw [← mul_assoc, ← cpow_add _ _ hy0, ← cpow_add _ _ hy0]
  rw [mul_comm]
  congr 1
  ring_nf

/-- `x * x^{α - 1} = x^α` for positive real `x`, on the principal branch. GAPS entry 13.5.
Synopsis 13.5. -/
private theorem ofReal_mul_cpow_pred {x : ℝ} (hx : 0 < x) (α : ℂ) :
    (x : ℂ) * (x : ℂ) ^ (α - 1) = (x : ℂ) ^ α := by
  nth_rw 1 [← cpow_one (x : ℂ)]
  rw [← cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'), add_comm, sub_add_cancel]

/-- Scaling `t = x u` turns the Weyl integrand into a factor `x^α`. GAPS and Synopsis 13.5. -/
private theorem integral_weyl_scale {α : ℂ} {x : ℝ} (hx : 0 < x) (f : ℝ → ℂ) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) * f (x + t) =
      (x : ℂ) ^ α * ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (α - 1) * f (x * (1 + u)) := by
  have hsub := integral_comp_mul_left_Ioi'
    (fun t : ℝ ↦ (t : ℂ) ^ (α - 1) * f (x + t)) 0 hx
  rw [mul_zero] at hsub
  rw [← hsub, RCLike.real_smul_eq_coe_mul]
  have hpt : ∀ u ∈ Ioi (0 : ℝ), ((x * u : ℝ) : ℂ) ^ (α - 1) * f (x + x * u) =
      (x : ℂ) ^ (α - 1) * ((u : ℂ) ^ (α - 1) * f (x * (1 + u))) := by
    intro u hu
    have hsum : x + x * u = x * (1 + u) := by ring
    have hmul : ((x * u : ℝ) : ℂ) = (x : ℂ) * (u : ℂ) := by push_cast; rfl
    rw [hsum, hmul, mul_cpow_ofReal_nonneg hx.le (le_of_lt hu), mul_assoc]
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, ← mul_assoc]
  congr 1
  exact ofReal_mul_cpow_pred hx α

/-- The further shift `u = v - 1` is the kernel `1_{v > 1} (v - 1)^{α - 1}`. GAPS entry 13.5.
Synopsis 13.5. -/
private theorem integral_weyl_mul_kernel (α : ℂ) (x : ℝ) (f : ℝ → ℂ) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (α - 1) * f (x * (1 + u)) =
      ∫ u in Ioi (0 : ℝ), weylMellinKernel α u * f (x * u) := by
  set g : ℝ → ℂ := fun v ↦ ((v - 1 : ℝ) : ℂ) ^ (α - 1) * f (x * v)
  have hshift := integral_Ioi_comp_add (1 : ℝ) g
  have hpt : ∀ r ∈ Ioi (0 : ℝ), g (1 + r) = (r : ℂ) ^ (α - 1) * f (x * (1 + r)) := by
    intro r _
    simp only [g, add_sub_cancel_left]
  rw [setIntegral_congr_fun measurableSet_Ioi hpt] at hshift
  rw [← hshift]
  have hind : (fun u : ℝ ↦ weylMellinKernel α u * f (x * u)) = (Ioi (1 : ℝ)).indicator g := by
    funext u
    by_cases hu : 1 < u
    · simp only [weylMellinKernel, g, indicator_of_mem (mem_Ioi.mpr hu)]
    · simp only [weylMellinKernel, indicator_of_notMem (mt mem_Ioi.mp hu), zero_mul]

  rw [hind, setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)]

/-- Mellin transform of `1_{t > 1} (t - 1)^{α - 1}` at `1 - s - α`. GAPS and Synopsis 13.5. -/
private theorem hasMellin_weylMellinKernel {α s : ℂ} (hα : 0 < α.re) (hs : 0 < s.re) :
    HasMellin (weylMellinKernel α) (1 - s - α) (Gamma s * Gamma α / Gamma (s + α)) := by
  set β : ℝ → ℂ := fun y ↦ (y : ℂ) ^ (s - 1) * (1 - (y : ℂ)) ^ (α - 1)
  have hintβ : IntegrableOn β (Ioo (0 : ℝ) 1) := by
    have h := betaIntegral_convergent hs hα
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
    exact h.mono_set Ioo_subset_Ioc_self
  have hpull : ∀ y ∈ Ioo (0 : ℝ) 1, (y ^ 2)⁻¹ • (((y⁻¹ : ℝ) : ℂ) ^ ((1 - s - α) - 1) *
      ((y⁻¹ - 1 : ℝ) : ℂ) ^ (α - 1)) = β y := fun y hy ↦ weylKernel_pull_beta hy.1 hy.2
  set g : ℝ → ℂ := fun t ↦ (t : ℂ) ^ ((1 - s - α) - 1) * ((t - 1 : ℝ) : ℂ) ^ (α - 1)
  have hintg : IntegrableOn g (Ioi 1) :=
    integrableOn_Ioi_one_comp_inv (hintβ.congr_fun (fun y hy ↦ (hpull y hy).symm)
      measurableSet_Ioo)
  have hval : ∫ t in Ioi 1, g t = betaIntegral s α := by
    rw [integral_Ioi_one_comp_inv g, setIntegral_congr_fun measurableSet_Ioo hpull, betaIntegral,
      intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  rw [weylMellinKernel]
  refine ⟨?_, ?_⟩
  · rw [mellinConvergent_indicator_Ioi_iff zero_le_one]
    exact hintg
  · rw [mellin_indicator_Ioi _ zero_le_one]
    have hg : ∀ u : ℝ, (u : ℂ) ^ ((1 - s - α) - 1) • ((u - 1 : ℝ) : ℂ) ^ (α - 1) = g u :=
      fun _ ↦ smul_eq_mul _ _
    rw [setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ hg u, hval,
      betaIntegral_eq_Gamma_mul_div s α hs hα]

/-- Scaling `t = x u` turns `I^α_{0+}` into `x^α` times the kernel integral. GAPS entry 13.5.
Synopsis 13.5. -/
private theorem integral_rl_scale {α : ℂ} {x : ℝ} (hx : 0 < x) (f : ℝ → ℂ) :
    ∫ t in (0 : ℝ)..x, ((x - t : ℝ) : ℂ) ^ (α - 1) * f t =
      (x : ℂ) ^ α * ∫ u in Ioi (0 : ℝ), rlMellinKernel α u * f (x * u) := by
  set g : ℝ → ℂ := fun t ↦ ((x - t : ℝ) : ℂ) ^ (α - 1) * f t
  have hsub := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) g x
  rw [mul_zero, mul_one] at hsub
  rw [← hsub, RCLike.real_smul_eq_coe_mul, intervalIntegral.integral_of_le zero_le_one]
  have hpt : ∀ u ∈ Ioo (0 : ℝ) 1, g (x * u) =
      (x : ℂ) ^ (α - 1) * ((1 - (u : ℂ)) ^ (α - 1) * f (x * u)) := by
    intro u hu
    have h1u : 0 ≤ 1 - u := (sub_pos.mpr hu.2).le
    simp only [g]
    rw [show x - x * u = x * (1 - u) by ring, ofReal_mul, mul_cpow_ofReal_nonneg hx.le h1u,
      ofReal_sub, ofReal_one, mul_assoc]
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_fun measurableSet_Ioo hpt,
    integral_const_mul, ← mul_assoc]
  congr 1
  exact ofReal_mul_cpow_pred hx α

  have hfun : (fun u : ℝ ↦ rlMellinKernel α u * f (x * u)) =
      (Ioo (0 : ℝ) 1).indicator (fun u ↦ (1 - (u : ℂ)) ^ (α - 1) * f (x * u)) := by
    funext u
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · simp only [rlMellinKernel, indicator_of_mem hu]
    · simp only [rlMellinKernel, indicator_of_notMem hu, zero_mul]
  rw [hfun, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self]

/-- Mellin transform of `1_{(0, 1)} (1 - u)^{α - 1}` at `1 - s - α`. GAPS and Synopsis 13.5. -/
private theorem hasMellin_rlMellinKernel {α s : ℂ} (hα : 0 < α.re) (hs : s.re + α.re < 1) :
    HasMellin (rlMellinKernel α) (1 - s - α)
      (Gamma (1 - s - α) * Gamma α / Gamma (1 - s)) := by
  have hσ : 0 < (1 - s - α).re := by
    rw [sub_re, sub_re, one_re]
    linarith
  set β : ℝ → ℂ := fun t ↦ (t : ℂ) ^ ((1 - s - α) - 1) * (1 - (t : ℂ)) ^ (α - 1)
  have hintβ : IntegrableOn β (Ioo (0 : ℝ) 1) := by
    have h := betaIntegral_convergent hσ hα
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
    exact h.mono_set Ioo_subset_Ioc_self
  have hfun : (fun t : ℝ ↦ (t : ℂ) ^ ((1 - s - α) - 1) * rlMellinKernel α t) =
      (Ioo (0 : ℝ) 1).indicator β := by
    funext t
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · simp only [rlMellinKernel, β, indicator_of_mem ht]
    · simp only [rlMellinKernel, indicator_of_notMem ht, mul_zero]

  have hval : ∫ t in Ioo (0 : ℝ) 1, β t = betaIntegral (1 - s - α) α := by
    rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  rw [HasMellin, MellinConvergent, mellin]
  simp only [smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [hfun, integrableOn_indicator_iff measurableSet_Ioo.nullMeasurableSet,
      inter_eq_left.mpr Ioo_subset_Ioi_self]
    exact hintβ
  · rw [hfun, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
      hval, betaIntegral_eq_Gamma_mul_div (1 - s - α) α hσ hα,
      show (1 - s - α) + α = 1 - s by ring]

/-- The Mellin transform of `I^α_{0+} f`: for `0 < re α`, `re s + re α < 1` and `f` with
`∫_0^∞ |f(t)| t^{re (s+α) - 1} dt < ∞`, the Mellin transform of `I^α_{0+} f` converges absolutely
at `s` and equals `Γ(1 - α - s) / Γ(1 - s) · 𝓜 f (s + α)`. Synopsis 13.5; GAPS entry 13.5;
Debnath–Bhatta, (8.5.27), p. 386. -/
theorem hasMellin_riemannLiouvilleIntegral {α s : ℂ} (hα : 0 < α.re)
    (hs : s.re + α.re < 1) {f : ℝ → ℂ} (hf : MellinConvergent f (s + α)) :
    HasMellin (riemannLiouvilleIntegral α 0 f) s
      (Complex.Gamma (1 - α - s) / Complex.Gamma (1 - s) * mellin f (s + α)) := by
  set K := rlMellinKernel α
  have hK := hasMellin_rlMellinKernel hα hs
  have hσ : 1 - (s + α) = 1 - s - α := by ring
  have hmul := hasMellin_integral_mul_comp_mul (f := K) (by simpa [hσ] using hK.1) hf
  rw [hσ, hK.2] at hmul
  have hF : HasMellin (fun x : ℝ ↦ (x : ℂ) ^ α • ∫ t in Ioi 0, K t * f (x * t)) s
      (Gamma (1 - s - α) * Gamma α / Gamma (1 - s) * mellin f (s + α)) := by
    refine ⟨MellinConvergent.cpow_smul.mpr hmul.1, ?_⟩
    rw [mellin_cpow_smul]
    simpa [smul_eq_mul] using hmul.2
  have hΓ : Gamma α ≠ 0 := Gamma_ne_zero_of_re_pos hα
  have hΓ1 : Gamma (1 - s) ≠ 0 := by
    refine Gamma_ne_zero_of_re_pos ?_
    rw [sub_re, one_re]
    linarith
  have hsmul := hasMellin_const_smul hF.1 (Gamma α)⁻¹
  rw [smul_eq_mul, hF.2] at hsmul
  have hcancel : (Gamma α)⁻¹ *
      (Gamma (1 - s - α) * Gamma α / Gamma (1 - s) * mellin f (s + α)) =
      Gamma (1 - α - s) / Gamma (1 - s) * mellin f (s + α) := by
    rw [show 1 - s - α = 1 - α - s by ring]
    field_simp [hΓ, hΓ1]
  rw [hcancel] at hsmul
  refine (hasMellin_congr fun x hx ↦ ?_).mp hsmul
  rw [riemannLiouvilleIntegral_def]
  simp only [smul_eq_mul]
  rw [integral_rl_scale hx f]

/-- The Mellin transform of the Weyl integral `I^α_- f`: for `0 < re α`, `0 < re s` and `f` with
`∫_0^∞ |f(t)| t^{re (s+α) - 1} dt < ∞`, the Mellin transform of `I^α_- f` converges absolutely at
`s` and equals `Γ(s) / Γ(s + α) · 𝓜 f (s + α)`. Synopsis 13.5; GAPS entry 13.5; Debnath–Bhatta,
(8.5.13), p. 383, and (8.5.28), p. 386. -/
theorem hasMellin_weylIntegral {α s : ℂ} (hα : 0 < α.re) (hs : 0 < s.re) {f : ℝ → ℂ}
    (hf : MellinConvergent f (s + α)) :
    HasMellin (weylIntegral α f) s
      (Complex.Gamma s / Complex.Gamma (s + α) * mellin f (s + α)) := by
  set K := weylMellinKernel α
  have hK := hasMellin_weylMellinKernel hα hs
  have hσ : 1 - (s + α) = 1 - s - α := by ring
  have hmul := hasMellin_integral_mul_comp_mul (f := K) (by simpa [hσ] using hK.1) hf
  rw [hσ, hK.2] at hmul
  have hF : HasMellin (fun x : ℝ ↦ (x : ℂ) ^ α • ∫ t in Ioi 0, K t * f (x * t)) s
      (Gamma s * Gamma α / Gamma (s + α) * mellin f (s + α)) := by
    refine ⟨MellinConvergent.cpow_smul.mpr hmul.1, ?_⟩
    rw [mellin_cpow_smul]
    simpa [smul_eq_mul] using hmul.2
  have hΓ : Gamma α ≠ 0 := Gamma_ne_zero_of_re_pos hα
  have hΓsα : Gamma (s + α) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by rw [add_re]; exact add_pos hs hα)
  have hsmul := hasMellin_const_smul hF.1 (Gamma α)⁻¹
  rw [smul_eq_mul, hF.2] at hsmul
  have hcancel : (Gamma α)⁻¹ * (Gamma s * Gamma α / Gamma (s + α) * mellin f (s + α)) =
      Gamma s / Gamma (s + α) * mellin f (s + α) := by
    field_simp [hΓ, hΓsα]
  rw [hcancel] at hsmul
  refine (hasMellin_congr fun x hx ↦ ?_).mp hsmul
  rw [weylIntegral_def]
  simp only [smul_eq_mul]
  rw [integral_weyl_scale hx f, integral_weyl_mul_kernel α x f]

end SFIT.FractionalIntegral
