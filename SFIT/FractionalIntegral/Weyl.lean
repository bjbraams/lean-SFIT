/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.FractionalIntegral.Basic
public import SFIT.FractionalIntegral.WeylConvergence

import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.Analysis.SpecialFunctions.Beta.Complex
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# The Weyl fractional integral

For `f` on `(0, ∞)` and `0 < re α`, `I^α_- f (x) = Γ(α)⁻¹ ∫_0^∞ t^{α-1} f (x + t) dt`.

## Main results

* `ae_integrableOn_weylIntegrand`: absolute convergence for a.e. `x > a` when the weighted
  integral converges (GAPS entry 13.4(i)).
* `lintegral_weylIntegrand_eq_top`: divergence on `(a, ∞)` when the weighted integral diverges
  (GAPS entry 13.4(i)).
* `weylIntegral_weylIntegral`: the semigroup law under absolute convergence (13.4(ii)).
* `weylIntegral_eq_riemannLiouvilleIntegral_inv`: the inversion `y ↦ 1/y` relating `I^α_-` and
  `I^α_{0+}` (13.4(iii)).
* `integral_mul_riemannLiouvilleIntegral_eq`: the duality `∫ f I^α_+ φ = ∫ φ I^α_- f`
  (13.4(iv)).
* `weylIntegral_exp`, `weylIntegral_cpow_neg`: the exponential and power examples (13.4(v)),
  proved from TauCeti's complex Gamma and Beta integrals
  `Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos` and `Complex.integral_cpow_mul_add_cpow`.

Synopsis 13.4; GAPS entry 13.4. Rubin, (2.2.2), (2.2.3), Example 2.11, p. 40, Lemma 2.12 and the
power formula, p. 41, and (2.2.8)–(2.2.10), p. 42; Debnath–Bhatta, (8.5.3)–(8.5.4) and (8.5.7),
p. 382.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace SFIT.FractionalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

open Complex

/-- The map `y ↦ y⁻¹ - x` sends `(0, x⁻¹)` onto `(0, ∞)`. GAPS and Synopsis 13.4(iii). -/
private theorem image_inv_sub_Ioo {x : ℝ} (hx : 0 < x) :
    (fun y : ℝ ↦ y⁻¹ - x) '' Ioo 0 x⁻¹ = Ioi 0 := by
  ext t
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hlt := inv_strictAnti₀ hy.1 hy.2
    rw [inv_inv] at hlt
    exact sub_pos.mpr hlt
  · intro ht
    rw [mem_Ioi] at ht
    have hxt : 0 < x + t := add_pos hx ht
    refine ⟨(x + t)⁻¹, ⟨inv_pos.mpr hxt, inv_strictAnti₀ hx (lt_add_of_pos_right x ht)⟩, ?_⟩
    dsimp
    rw [inv_inv, add_sub_cancel_left]

omit [CompleteSpace E] in
/-- Pulling the Weyl kernel back along `y ↦ y⁻¹ - x` produces the Riemann–Liouville kernel of
`y ↦ y ^ (-α - 1) • v`, up to the factor `x ^ (α - 1)`. GAPS and Synopsis 13.4(iii). -/
private theorem smul_weyl_pull {α : ℂ} {x y : ℝ} (hx : 0 < x) (hy : y ∈ Ioo 0 x⁻¹) (v : E) :
    (y ^ 2)⁻¹ • (((y⁻¹ - x : ℝ) : ℂ) ^ (α - 1) • v) =
      ((x : ℝ) : ℂ) ^ (α - 1) •
        ((((x⁻¹ - y : ℝ) : ℂ) ^ (α - 1)) • (((y : ℝ) : ℂ) ^ (-α - 1) • v)) := by
  have hy0 : 0 < y := hy.1
  have hxy : 0 < x⁻¹ - y := sub_pos.mpr hy.2
  have h1 : y⁻¹ - x = (1 - x * y) / y := by field_simp
  have h2 : 1 - x * y = x * (x⁻¹ - y) := by field_simp
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
  have hscal : (((y ^ 2)⁻¹ : ℝ) : ℂ) * (((y⁻¹ - x : ℝ) : ℂ) ^ (α - 1)) =
      ((x : ℝ) : ℂ) ^ (α - 1) *
        (((x⁻¹ - y : ℝ) : ℂ) ^ (α - 1) * ((y : ℝ) : ℂ) ^ (-α - 1)) := by
    have hy2 : (((y ^ 2)⁻¹ : ℝ) : ℂ) = (y : ℂ) ^ (-2 : ℂ) := by
      rw [show (y ^ 2)⁻¹ = y ^ (-2 : ℝ) by rw [← Real.rpow_two, ← Real.rpow_neg hy0.le],
        Complex.ofReal_cpow hy0.le]
      simp
    have hpow : (((y⁻¹ - x : ℝ) : ℂ) ^ (α - 1)) =
        ((x : ℝ) : ℂ) ^ (α - 1) * (((x⁻¹ - y : ℝ) : ℂ) ^ (α - 1)) *
          (y : ℂ) ^ (1 - α) := by
      rw [h1, h2, Complex.ofReal_div,
        div_cpow_ofReal_nonneg (mul_nonneg hx.le hxy.le) hy0.le, Complex.ofReal_mul,
        mul_cpow_ofReal_nonneg hx.le hxy.le, div_eq_mul_inv, ← cpow_neg]
      rw [show -(α - 1) = 1 - α by ring]
    rw [hy2, hpow, mul_left_comm ((y : ℂ) ^ (-2 : ℂ)), ← cpow_add (-2) (1 - α) hyC]
    have : (-2 : ℂ) + (1 - α) = -α - 1 := by ring
    rw [this]
    ring
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  exact (congrArg (· • v) hscal).trans (by rw [← smul_smul, ← smul_smul])

omit [CompleteSpace E] in
/-- The same translation for a Bochner integrand. GAPS and Synopsis 13.4(iv). -/
private theorem integral_weyl_shift (α : ℂ) (x : ℝ) (f : ℝ → E) :
    ∫ t in Ioi 0, ((t : ℝ) : ℂ) ^ (α - 1) • f (x + t) =
      ∫ y in Ioi x, ((y - x : ℝ) : ℂ) ^ (α - 1) • f y := by
  have himg : (fun t : ℝ ↦ x + t) '' Ioi 0 = Ioi x := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [mem_Ioi] at ht ⊢
      linarith
    · intro hy
      rw [mem_Ioi] at hy
      exact ⟨y - x, by rw [mem_Ioi]; linarith, add_sub_cancel x y⟩
  have hinj : InjOn (fun t : ℝ ↦ x + t) (Ioi 0) := fun _ _ _ _ h => add_left_cancel h
  rw [← himg]
  simpa [abs_one, one_smul, add_sub_cancel_left] using
    (integral_image_eq_integral_abs_deriv_smul (f := fun t : ℝ ↦ x + t)
      (f' := fun _ ↦ (1 : ℝ)) measurableSet_Ioi
      (fun t _ ↦ ((hasDerivAt_id t).const_add x).hasDerivWithinAt (s := Ioi 0)) hinj
      (fun y ↦ ((y - x : ℝ) : ℂ) ^ (α - 1) • f y)).symm

/-- The shear `(t, s) ↦ (s, t + s)` on the plane. It sends the open quadrant onto the triangle
`0 < s < u`. GAPS entry 13.4; synopsis 13.4. -/
private def weylShear : (ℝ × ℝ) ≃ᵐ ℝ × ℝ where
  toFun p := (p.2, p.1 + p.2)
  invFun p := (p.2 - p.1, p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := measurable_snd.prodMk (measurable_fst.add measurable_snd)
  measurable_invFun := (measurable_snd.sub measurable_fst).prodMk measurable_fst

/-- The Weyl shear records the inner variable and total displacement.
GAPS and Synopsis 13.4(ii), Rubin (2.2.8), p. 42. -/
@[simp] private theorem weylShear_apply (p : ℝ × ℝ) : weylShear p = (p.2, p.1 + p.2) := rfl

/-- The open triangle `{0 < y < x}`. GAPS and Synopsis 13.4(iv). -/
private theorem measurableSet_dualityTriangle :
    MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} := by
  have h1 : MeasurableSet {p : ℝ × ℝ | 0 < p.2} := by
    convert (measurableSet_Ioi (a := (0 : ℝ))).preimage measurable_snd using 1
    ext p
    simp [mem_preimage, mem_Ioi]
  have h2 : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    measurableSet_lt measurable_snd measurable_fst
  convert h1.inter h2 using 1
  ext p
  simp

/-- The open triangle `{0 < s < u}`, in coordinates `(s, u)`. GAPS entry 13.4; synopsis 13.4. -/
private theorem measurableSet_weylTriangle :
    MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} := by
  have h := measurableSet_dualityTriangle.preimage measurable_swap
  convert h using 1
  ext p
  simp

/-- The shear sends `(0, ∞)²` onto `{0 < s < u}`. GAPS entry 13.4; synopsis 13.4. -/
private theorem weylShear_image_Ioi :
    weylShear '' (Ioi 0 ×ˢ Ioi 0) = {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [mem_prod, mem_Ioi, mem_Ioi] at hq
    exact ⟨hq.2, lt_add_of_pos_left q.2 hq.1⟩
  · intro hp
    refine ⟨(p.2 - p.1, p.1), ?_, ?_⟩
    · rw [mem_prod, mem_Ioi, mem_Ioi]
      exact ⟨sub_pos.mpr hp.2, hp.1⟩
    · simp [sub_add_cancel]

/-- The kernel `(u - s)^{α - 1} s^{β - 1}` on `{0 < s < u}`, as a function of `(s, u)`, and `0`
elsewhere. GAPS entry 13.4; synopsis 13.4. -/
private def weylTriangleKernel (α β : ℂ) (p : ℝ × ℝ) : ℂ :=
  if 0 < p.1 ∧ p.1 < p.2 then
    ((p.2 - p.1 : ℝ) : ℂ) ^ (α - 1) * ((p.1 : ℝ) : ℂ) ^ (β - 1)
  else 0

/-- The product of powers on the open Weyl triangle, extended by zero, is measurable.
GAPS and Synopsis 13.4(ii), Rubin (2.2.8), p. 42. -/
private theorem measurable_weylTriangleKernel (α β : ℂ) :
    Measurable (weylTriangleKernel α β) := by
  unfold weylTriangleKernel
  refine Measurable.ite measurableSet_weylTriangle ?_ measurable_const
  fun_prop

/-- The section of the triangle kernel integrates to the real Beta weight. GAPS entry 13.4;
synopsis 13.4. -/
private theorem integral_norm_weylTriangleKernel {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re)
    {u : ℝ} (hu : 0 < u) :
    ∫ s in Ioi 0, ‖weylTriangleKernel α β (s, u)‖ =
      Real.Gamma α.re * Real.Gamma β.re / Real.Gamma (α.re + β.re) *
        u ^ (α.re + β.re - 1) := by
  have hinter : Ioi (0 : ℝ) ∩ Ioo 0 u = Ioo 0 u := by
    ext s
    simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, h⟩⟩
  have hind : (fun s ↦ ‖weylTriangleKernel α β (s, u)‖) =
      (Ioo 0 u).indicator (fun s ↦ (u - s) ^ (α.re - 1) * s ^ (β.re - 1)) := by
    funext s
    by_cases hs : 0 < s ∧ s < u
    · rw [indicator_of_mem (mem_Ioo.mpr hs), weylTriangleKernel, ite_eq_left hs, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hs.2),
        Complex.norm_cpow_eq_rpow_re_of_pos hs.1, Complex.sub_re, Complex.sub_re,
        Complex.one_re]
    · rw [indicator_of_notMem (by rwa [mem_Ioo] : s ∉ Ioo 0 u), weylTriangleKernel,
        ite_eq_right hs, norm_zero]
  have hr := integral_Ioo_sub_rpow_mul_sub_rpow hα hβ hu
  simp only [sub_zero] at hr
  rw [hind, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_comm, hinter, hr]

/-- The complex Beta slice of the triangle kernel. GAPS entry 13.4; synopsis 13.4. -/
private theorem integral_weylTriangleKernel {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re)
    {u : ℝ} (hu : 0 < u) :
    ∫ s in Ioi (0 : ℝ), weylTriangleKernel α β (s, u) =
      Complex.Gamma α * Complex.Gamma β / Complex.Gamma (α + β) *
        ((u : ℝ) : ℂ) ^ (α + β - 1) := by
  have hinter : Ioi (0 : ℝ) ∩ Ioo 0 u = Ioo 0 u := by
    ext s
    simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, h⟩⟩
  have hind : (fun s ↦ weylTriangleKernel α β (s, u)) = (Ioo 0 u).indicator
      (fun s ↦ ((u - s : ℝ) : ℂ) ^ (α - 1) * ((s : ℝ) : ℂ) ^ (β - 1)) := by
    funext s
    by_cases hs : 0 < s ∧ s < u
    · simp [weylTriangleKernel, hs]
    · rw [weylTriangleKernel, ite_eq_right hs, indicator_of_notMem (by rwa [mem_Ioo])]
  have hbeta := integral_sub_cpow_mul_sub_cpow hα hβ hu
  simp only [sub_zero] at hbeta
  rw [hind, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_comm, hinter, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hu.le, hbeta]

omit [CompleteSpace E] in
/-- Absolute integrability of `(u - s)^{α - 1} s^{β - 1} • f(x + u)` on the quadrant, from the
weight `u^{re(α+β) - 1} ‖f(x + u)‖`. GAPS entry 13.4; synopsis 13.4. -/
private theorem integrable_weylTriangleKernel_smul {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re)
    {x : ℝ} {f : ℝ → E} (hm : AEStronglyMeasurable f)
    (hf : IntegrableOn (fun t ↦ t ^ (α.re + β.re - 1) * ‖f (x + t)‖) (Ioi 0)) :
    Integrable (fun p : ℝ × ℝ ↦ weylTriangleKernel α β p • f (x + p.2))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  set μ := volume.restrict (Ioi (0 : ℝ))
  set C := Real.Gamma α.re * Real.Gamma β.re / Real.Gamma (α.re + β.re)
  have hC : 0 < C := div_pos (mul_pos (Real.Gamma_pos_of_pos hα) (Real.Gamma_pos_of_pos hβ))
    (Real.Gamma_pos_of_pos (add_pos hα hβ))
  have hm' : AEStronglyMeasurable (fun u ↦ f (x + u)) μ :=
    (hm.comp_measurePreserving (measurePreserving_add_left volume x)).mono_measure
      Measure.restrict_le_self
  refine integrable_prod_smul_of_integral_norm (measurable_weylTriangleKernel α β) hm'
    (w := fun u ↦ C * u ^ (α.re + β.re - 1)) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    refine ⟨Integrable.of_integral_ne_zero ?_, integral_norm_weylTriangleKernel hα hβ hu⟩
    rw [integral_norm_weylTriangleKernel hα hβ hu]
    exact (mul_pos hC (Real.rpow_pos_of_pos hu _)).ne'
  · exact (hf.const_mul C).congr (ae_of_all _ fun _ ↦ by simp [mul_assoc])

/-- The iterated triangle integral is the Beta weight times `u^{α+β-1} • f(x + u)`.
GAPS entry 13.4; synopsis 13.4. -/
private theorem integral_weylTriangleKernel_beta {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re)
    {x : ℝ} (f : ℝ → E)
    (hH : Integrable (fun p : ℝ × ℝ ↦ weylTriangleKernel α β p • f (x + p.2))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))) :
    ∫ p, weylTriangleKernel α β p • f (x + p.2)
        ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) =
      (Complex.Gamma α * Complex.Gamma β / Complex.Gamma (α + β)) •
        ∫ u in Ioi 0, ((u : ℝ) : ℂ) ^ (α + β - 1) • f (x + u) := by
  set μ := volume.restrict (Ioi (0 : ℝ))
  rw [integral_prod_symm _ hH]
  have hpt : ∀ u ∈ Ioi (0 : ℝ), ∫ s, weylTriangleKernel α β (s, u) • f (x + u) ∂μ =
      (Complex.Gamma α * Complex.Gamma β / Complex.Gamma (α + β)) •
        (((u : ℝ) : ℂ) ^ (α + β - 1) • f (x + u)) := by
    intro u hu
    rw [integral_smul_const, integral_weylTriangleKernel hα hβ hu, mul_smul]
  have hcongr : (fun u ↦ ∫ s, weylTriangleKernel α β (s, u) • f (x + u) ∂μ) =ᵐ[μ]
      fun u ↦ (Complex.Gamma α * Complex.Gamma β / Complex.Gamma (α + β)) •
        (((u : ℝ) : ℂ) ^ (α + β - 1) • f (x + u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using hpt u hu
  rw [integral_congr_ae hcongr, integral_smul]

omit [CompleteSpace E] in
/-- Shearing identifies the quadrant integrand `t^{α-1} s^{β-1} • f(x + t + s)` with the triangle
kernel, and preserves the integral. GAPS entry 13.4; synopsis 13.4. -/
private theorem integral_weylQuadrant_eq_triangle {α β : ℂ} {x : ℝ} {f : ℝ → E}
    (hH : Integrable (fun p : ℝ × ℝ ↦ weylTriangleKernel α β p • f (x + p.2))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))) :
    Integrable (fun p : ℝ × ℝ ↦
        (((p.1 : ℝ) : ℂ) ^ (α - 1) * ((p.2 : ℝ) : ℂ) ^ (β - 1)) • f (x + p.1 + p.2))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) ∧
    ∫ p, weylTriangleKernel α β p • f (x + p.2)
        ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) =
      ∫ p, (((p.1 : ℝ) : ℂ) ^ (α - 1) * ((p.2 : ℝ) : ℂ) ^ (β - 1)) • f (x + p.1 + p.2)
        ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  set μ := volume.restrict (Ioi (0 : ℝ)) with hμdef
  set H : ℝ × ℝ → E := fun p ↦ weylTriangleKernel α β p • f (x + p.2)
  set G : ℝ × ℝ → E := fun p ↦
    (((p.1 : ℝ) : ℂ) ^ (α - 1) * ((p.2 : ℝ) : ℂ) ^ (β - 1)) • f (x + p.1 + p.2)
  set quad : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0 with hquad
  set tri : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2}
  have hμ : μ.prod μ = (volume.prod volume).restrict quad := by
    rw [hμdef, hquad, Measure.prod_restrict]
  have hHquad : IntegrableOn H quad (volume.prod volume) := by
    rw [IntegrableOn, ← hμ]; exact hH
  have hsub : tri ⊆ quad := fun p hp ↦ ⟨hp.1, hp.1.trans hp.2⟩
  have htri : IntegrableOn H tri (volume.prod volume) := hHquad.mono_set hsub
  have hmp : MeasurePreserving (⇑weylShear) (volume.prod volume) (volume.prod volume) :=
    (measurePreserving_prod_add_swap_right (volume : Measure ℝ) volume).congr
      weylShear.measurable (ae_of_all _ fun p ↦ by simp [weylShear_apply])
  have hOn : IntegrableOn (H ∘ ⇑weylShear) quad (volume.prod volume) :=
    (hmp.integrableOn_image weylShear.measurableEmbedding (s := quad)).mp
      (by rwa [weylShear_image_Ioi])
  have heq : EqOn (H ∘ ⇑weylShear) G quad := by
    intro p hp
    rw [mem_prod, mem_Ioi, mem_Ioi] at hp
    have hlt : p.2 < p.1 + p.2 := lt_add_of_pos_left _ hp.1
    have hc : 0 < (weylShear p).1 ∧ (weylShear p).1 < (weylShear p).2 := by
      rw [weylShear_apply]; exact ⟨hp.2, hlt⟩
    simp only [Function.comp_apply, H, G, weylTriangleKernel]
    rw [ite_eq_left hc]
    simp [weylShear_apply, add_sub_cancel_right, add_assoc]
  refine ⟨?_, ?_⟩
  · have hGquad : IntegrableOn G quad (volume.prod volume) :=
      hOn.congr_fun heq (measurableSet_Ioi.prod measurableSet_Ioi)
    rwa [IntegrableOn, ← hμ] at hGquad
  · have hzero : ∀ p ∈ quad \ tri, H p = 0 := by
      intro p hp
      have hnot : ¬ (0 < p.1 ∧ p.1 < p.2) := hp.2
      simp [H, weylTriangleKernel, ite_eq_right hnot, zero_smul]
    have hint := hmp.setIntegral_image_emb weylShear.measurableEmbedding H quad
    rw [weylShear_image_Ioi] at hint
    have hset : MeasurableSet quad := by rw [hquad]; exact measurableSet_Ioi.prod measurableSet_Ioi
    have hHtri :
        ∫ p in quad, H p ∂(volume.prod volume) = ∫ p in tri, H p ∂(volume.prod volume) :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hset hsub hzero
    have hHG : ∫ p in quad, (H ∘ ⇑weylShear) p ∂(volume.prod volume) =
        ∫ p in quad, G p ∂(volume.prod volume) := setIntegral_congr_fun hset heq
    calc ∫ p, H p ∂(μ.prod μ) = ∫ p in quad, H p ∂(volume.prod volume) := by rw [← hμ]
      _ = ∫ p in tri, H p ∂(volume.prod volume) := hHtri
      _ = ∫ p in quad, (H ∘ ⇑weylShear) p ∂(volume.prod volume) := hint
      _ = ∫ p in quad, G p ∂(volume.prod volume) := hHG
      _ = ∫ p, G p ∂(μ.prod μ) := by rw [← hμ]

omit [CompleteSpace E] in
/-- For each `t > 0`, the inner integral in `s` is `Γ(β)` times the order-`β` Weyl integrand.
GAPS entry 13.4; synopsis 13.4. -/
private theorem integral_weylProduct_inner {α β : ℂ} (hβ : 0 < β.re) {t x : ℝ} (_ht : 0 < t)
    (f : ℝ → E) :
    ∫ s in Ioi 0, (((t : ℝ) : ℂ) ^ (α - 1) * ((s : ℝ) : ℂ) ^ (β - 1)) • f (x + t + s) =
      (Complex.Gamma β) • (((t : ℝ) : ℂ) ^ (α - 1) • weylIntegral β f (x + t)) := by
  rw [weylIntegral_def]
  have hpull : ∫ s in Ioi 0,
      (((t : ℝ) : ℂ) ^ (α - 1) * ((s : ℝ) : ℂ) ^ (β - 1)) • f (x + t + s) =
      ((t : ℝ) : ℂ) ^ (α - 1) •
        ∫ s in Ioi 0, ((s : ℝ) : ℂ) ^ (β - 1) • f (x + t + s) := by
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
    rw [mul_smul]
  symm
  calc (Complex.Gamma β) • (((t : ℝ) : ℂ) ^ (α - 1) •
        ((Complex.Gamma β)⁻¹ • ∫ s in Ioi 0, ((s : ℝ) : ℂ) ^ (β - 1) • f (x + t + s)))
      = ((t : ℝ) : ℂ) ^ (α - 1) •
          ∫ s in Ioi 0, ((s : ℝ) : ℂ) ^ (β - 1) • f (x + t + s) := by
        rw [smul_smul, smul_smul, mul_assoc, mul_left_comm,
          mul_inv_cancel₀ (Complex.Gamma_ne_zero_of_re_pos hβ), mul_one]
    _ = _ := hpull.symm

/-- The semigroup law of the Weyl integral: for `0 < re α`, `0 < re β`, real `x` and an a.e.
strongly measurable `f` with `∫_0^∞ t^{re (α+β) - 1} ‖f(x + t)‖ dt < ∞`,
`I^α_- I^β_- f (x) = I^{α+β}_- f (x)`. Synopsis 13.4; GAPS entry 13.4(ii); Rubin, (2.2.8),
p. 42; Debnath–Bhatta, (8.5.7), p. 382. -/
theorem weylIntegral_weylIntegral {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) {x : ℝ}
    {f : ℝ → E} (hm : AEStronglyMeasurable f)
    (hf : IntegrableOn (fun t ↦ t ^ (α.re + β.re - 1) * ‖f (x + t)‖) (Ioi 0)) :
    weylIntegral α (weylIntegral β f) x = weylIntegral (α + β) f x := by
  set μ := volume.restrict (Ioi (0 : ℝ))
  set G : ℝ × ℝ → E := fun p ↦
    (((p.1 : ℝ) : ℂ) ^ (α - 1) * ((p.2 : ℝ) : ℂ) ^ (β - 1)) • f (x + p.1 + p.2)
  have hH := integrable_weylTriangleKernel_smul hα hβ hm hf
  obtain ⟨hG, hInt⟩ := integral_weylQuadrant_eq_triangle (f := f) hH
  have hBeta := integral_weylTriangleKernel_beta hα hβ f hH
  have hOuter : ∫ p, G p ∂(μ.prod μ) =
      (Complex.Gamma β) •
        ∫ t in Ioi 0, ((t : ℝ) : ℂ) ^ (α - 1) • weylIntegral β f (x + t) := by
    rw [integral_prod _ hG]
    have hpt : (fun t ↦ ∫ s, G (t, s) ∂μ) =ᵐ[μ] fun t ↦
        (Complex.Gamma β) • (((t : ℝ) : ℂ) ^ (α - 1) • weylIntegral β f (x + t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simpa [G] using integral_weylProduct_inner hβ ht f
    rw [integral_congr_ae hpt, integral_smul]
  have hαβ : 0 < (α + β).re := by simp; linarith
  rw [weylIntegral_def, weylIntegral_def]
  have hback : ∫ t in Ioi 0, ((t : ℝ) : ℂ) ^ (α - 1) • weylIntegral β f (x + t) =
      (Complex.Gamma β)⁻¹ • ∫ p, G p ∂(μ.prod μ) := by
    calc ∫ t in Ioi 0, ((t : ℝ) : ℂ) ^ (α - 1) • weylIntegral β f (x + t)
        = (Complex.Gamma β)⁻¹ • ((Complex.Gamma β) •
            ∫ t in Ioi 0, ((t : ℝ) : ℂ) ^ (α - 1) • weylIntegral β f (x + t)) := by
          rw [smul_smul, inv_mul_cancel₀ (Complex.Gamma_ne_zero_of_re_pos hβ), one_smul]
      _ = (Complex.Gamma β)⁻¹ • ∫ p, G p ∂(μ.prod μ) := by rw [hOuter]
  rw [hback, ← hInt, hBeta, smul_smul, smul_smul]
  congr 1
  field_simp [Complex.Gamma_ne_zero_of_re_pos hα, Complex.Gamma_ne_zero_of_re_pos hβ,
    Complex.Gamma_ne_zero_of_re_pos hαβ]

omit [CompleteSpace E] in
/-- The Weyl integral through the inversion `y ↦ 1/y`: for `x > 0` and every `α`,
`I^α_- f (x) = x^{α-1} I^α_{0+} f₁ (1/x)` with `f₁ (y) = y^{-α-1} f (1/y)`, both sides as Bochner
integrals (they converge together or are both the junk value). Synopsis 13.4; GAPS entry
13.4(iii); Rubin, (2.2.3), p. 40. -/
theorem weylIntegral_eq_riemannLiouvilleIntegral_inv (α : ℂ) (f : ℝ → E) {x : ℝ}
    (hx : 0 < x) :
    weylIntegral α f x = ((x : ℝ) : ℂ) ^ (α - 1) •
      riemannLiouvilleIntegral α 0 (fun y ↦ ((y : ℝ) : ℂ) ^ (-α - 1) • f y⁻¹) x⁻¹ := by
  set φ : ℝ → ℝ := fun y ↦ y⁻¹ - x
  set φ' : ℝ → ℝ := fun y ↦ -(y ^ 2)⁻¹
  have himg : φ '' Ioo 0 x⁻¹ = Ioi 0 := image_inv_sub_Ioo hx
  have hder : ∀ y ∈ Ioo 0 x⁻¹, HasDerivWithinAt φ (φ' y) (Ioo 0 x⁻¹) y := by
    intro y hy
    simpa [φ, φ'] using
      (hasDerivWithinAt_inv hy.1.ne' (Ioo 0 x⁻¹)).sub_const x
  have hinj : InjOn φ (Ioo 0 x⁻¹) := by
    intro y₁ hy₁ y₂ hy₂ h
    have : y₁⁻¹ = y₂⁻¹ := by simpa [φ] using h
    rw [← inv_inv y₁, ← inv_inv y₂, this]
  have hint := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder hinj
    (fun t : ℝ ↦ ((t : ℝ) : ℂ) ^ (α - 1) • f (x + t))
  rw [himg] at hint
  have hint' :
      ∫ t in Ioi (0 : ℝ), ((t : ℝ) : ℂ) ^ (α - 1) • f (x + t) =
        ((x : ℝ) : ℂ) ^ (α - 1) • ∫ y in Ioo 0 x⁻¹,
          (((x⁻¹ - y : ℝ) : ℂ) ^ (α - 1)) • (((y : ℝ) : ℂ) ^ (-α - 1) • f y⁻¹) := by
    rw [hint]
    refine Eq.trans (setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_) (integral_smul _ _)
    have habs : |φ' y| = (y ^ 2)⁻¹ := by
      simp [φ', abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg y))]
    rw [habs]
    have hφ : φ y = y⁻¹ - x := by simp [φ]
    have hxφ : x + φ y = y⁻¹ := by simp [φ]
    rw [hφ, hxφ]
    exact smul_weyl_pull hx hy (f y⁻¹)
  rw [weylIntegral_def, riemannLiouvilleIntegral_def, hint', ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (inv_pos.mpr hx).le, smul_smul, mul_comm, ← smul_smul]

/-- The integrand `f(x) (x - y)^{α - 1} φ(y)` on `{0 < y < x}`, and `0` elsewhere.
GAPS and Synopsis 13.4(iv). -/
private def dualityKernel (α : ℂ) (f φ : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  if 0 < p.2 ∧ p.2 < p.1 then f p.1 * ((p.1 - p.2 : ℝ) : ℂ) ^ (α - 1) * φ p.2 else 0

/-- The triangle integrand is integrable on the plane when its norm is integrable on the triangle.
GAPS and Synopsis 13.4(iv). -/
private theorem integrable_dualityKernel {α : ℂ} {f φ : ℝ → ℂ}
    (hfm : AEStronglyMeasurable f) (hφm : AEStronglyMeasurable φ)
    (h : IntegrableOn (fun p : ℝ × ℝ ↦ ‖f p.1‖ * (p.1 - p.2) ^ (α.re - 1) * ‖φ p.2‖)
      {p | 0 < p.2 ∧ p.2 < p.1}) :
    Integrable (dualityKernel α f φ) := by
  have hs := measurableSet_dualityTriangle
  have hK : Measurable fun p : ℝ × ℝ ↦
      if 0 < p.2 ∧ p.2 < p.1 then ((p.1 - p.2 : ℝ) : ℂ) ^ (α - 1) else 0 := by
    refine Measurable.ite hs ?_ measurable_const
    fun_prop
  have hAESM : AEStronglyMeasurable (dualityKernel α f φ) := by
    have heq : dualityKernel α f φ = fun p ↦
        (if 0 < p.2 ∧ p.2 < p.1 then ((p.1 - p.2 : ℝ) : ℂ) ^ (α - 1) else 0) *
          (f p.1 * φ p.2) := by
      ext p
      by_cases hp : 0 < p.2 ∧ p.2 < p.1
      · rw [dualityKernel, ite_eq_left hp]
        simp only [ite_eq_left hp]
        ring
      · simp only [dualityKernel, ite_eq_right hp, zero_mul]
    rw [heq]
    exact hK.aestronglyMeasurable.mul (hfm.comp_fst.mul hφm.comp_snd)
  refine (integrable_norm_iff hAESM).mp ?_
  have hnorm : (fun p ↦ ‖dualityKernel α f φ p‖) =
      {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}.indicator
        (fun p ↦ ‖f p.1‖ * (p.1 - p.2) ^ (α.re - 1) * ‖φ p.2‖) := by
    ext p
    by_cases hp : 0 < p.2 ∧ p.2 < p.1
    · rw [indicator_of_mem hp, dualityKernel, ite_eq_left hp, norm_mul, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hp.2),
        Complex.sub_re, Complex.one_re]
    · rw [indicator_of_notMem hp, dualityKernel, ite_eq_right hp, norm_zero]
  rw [hnorm, integrable_indicator_iff hs]
  exact h

/-- The `x`-section of the duality kernel is the Riemann–Liouville integrand.
GAPS and Synopsis 13.4(iv). -/
private theorem integral_fst_dualityKernel {α : ℂ} {f φ : ℝ → ℂ} {x : ℝ} (hx : 0 < x) :
    ∫ y, dualityKernel α f φ (x, y) =
      f x * ∫ y in (0 : ℝ)..x, ((x - y : ℝ) : ℂ) ^ (α - 1) * φ y := by
  have hW : (fun y ↦ dualityKernel α f φ (x, y)) =
      (Ioo 0 x).indicator (fun y ↦ f x * (((x - y : ℝ) : ℂ) ^ (α - 1) * φ y)) := by
    funext y
    by_cases hy : y ∈ Ioo 0 x
    · have hy' := hy
      rw [mem_Ioo] at hy'
      rw [indicator_of_mem hy, dualityKernel, ite_eq_left ⟨hy'.1, hy'.2⟩, mul_assoc]
    · rw [indicator_of_notMem hy, dualityKernel]
      split_ifs with h
      · exact absurd (mem_Ioo.mpr h) hy
      · rfl
  rw [hW, integral_indicator measurableSet_Ioo, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.le]

/-- The `y`-section of the duality kernel is the translated Weyl integrand.
GAPS and Synopsis 13.4(iv). -/
private theorem integral_snd_dualityKernel {α : ℂ} {f φ : ℝ → ℂ} {y : ℝ} (hy : 0 < y) :
    ∫ x, dualityKernel α f φ (x, y) =
      φ y * ∫ x in Ioi y, ((x - y : ℝ) : ℂ) ^ (α - 1) * f x := by
  have hW : (fun x ↦ dualityKernel α f φ (x, y)) =
      (Ioi y).indicator (fun x ↦ f x * ((x - y : ℝ) : ℂ) ^ (α - 1) * φ y) := by
    funext x
    by_cases hx : x ∈ Ioi y
    · rw [indicator_of_mem hx, dualityKernel]
      rw [mem_Ioi] at hx
      rw [ite_eq_left ⟨hy, hx⟩]
    · rw [indicator_of_notMem hx, dualityKernel]
      split_ifs with h
      · exact absurd (mem_Ioi.mpr h.2) hx
      · rfl
  rw [hW, integral_indicator measurableSet_Ioi, integral_mul_const,
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ mul_comm (f x) _, mul_comm]

/-- An `x`-section off the half-line vanishes. GAPS and Synopsis 13.4(iv). -/
private theorem integral_dualityKernel_fst_of_not_pos {α : ℂ} {f φ : ℝ → ℂ} {x : ℝ}
    (hx : x ∉ Ioi 0) : ∫ y, dualityKernel α f φ (x, y) = 0 := by
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
  have hx' : ¬ 0 < x := by simpa [mem_Ioi] using hx
  by_cases h : 0 < y ∧ y < x
  · exact absurd (h.1.trans h.2) hx'
  · simp [dualityKernel, h]

/-- A `y`-section off the half-line vanishes. GAPS and Synopsis 13.4(iv). -/
private theorem integral_dualityKernel_snd_of_not_pos {α : ℂ} {f φ : ℝ → ℂ} {y : ℝ}
    (hy : y ∉ Ioi 0) : ∫ x, dualityKernel α f φ (x, y) = 0 := by
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
  have hy' : ¬ 0 < y := by simpa [mem_Ioi] using hy
  by_cases h : 0 < y ∧ y < x
  · exact absurd h.1 hy'
  · simp [dualityKernel, h]

/-- Duality of the left and right integrals on the half-line: if the triangle integrand
`‖f(x)‖ (x - y)^{re α - 1} ‖φ(y)‖` is integrable on `{0 < y < x}`, then
`∫_0^∞ f(x) I^α_{0+} φ(x) dx = ∫_0^∞ φ(x) I^α_- f(x) dx`. Synopsis 13.4; GAPS entry 13.4(iv);
Rubin, (2.2.10), p. 42. -/
theorem integral_mul_riemannLiouvilleIntegral_eq {α : ℂ} (hα : 0 < α.re) {f φ : ℝ → ℂ}
    (hfm : AEStronglyMeasurable f) (hφm : AEStronglyMeasurable φ)
    (h : IntegrableOn (fun p : ℝ × ℝ ↦ ‖f p.1‖ * (p.1 - p.2) ^ (α.re - 1) * ‖φ p.2‖)
      {p | 0 < p.2 ∧ p.2 < p.1}) :
    ∫ x in Ioi 0, f x * riemannLiouvilleIntegral α 0 φ x =
      ∫ x in Ioi 0, φ x * weylIntegral α f x := by
  have _hα : 0 < α.re := hα
  have hG := integrable_dualityKernel hfm hφm h
  have hL : ∫ x in Ioi 0, f x * riemannLiouvilleIntegral α 0 φ x =
      (Complex.Gamma α)⁻¹ * ∫ x, ∫ y, dualityKernel α f φ (x, y) := by
    have hpt : ∀ x ∈ Ioi 0, f x * riemannLiouvilleIntegral α 0 φ x =
        (Complex.Gamma α)⁻¹ * ∫ y, dualityKernel α f φ (x, y) := by
      intro x hx
      rw [riemannLiouvilleIntegral_def, smul_eq_mul]
      have hI : ∫ y in (0 : ℝ)..x, ((x - y : ℝ) : ℂ) ^ (α - 1) • φ y =
          ∫ y in (0 : ℝ)..x, ((x - y : ℝ) : ℂ) ^ (α - 1) * φ y :=
        intervalIntegral.integral_congr fun _ _ ↦ smul_eq_mul _ _
      rw [hI, integral_fst_dualityKernel (mem_Ioi.mp hx), mul_left_comm]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
    exact congrArg (fun z ↦ (Complex.Gamma α)⁻¹ * z)
      (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx ↦ integral_dualityKernel_fst_of_not_pos hx))
  have hR : ∫ y in Ioi 0, φ y * weylIntegral α f y =
      (Complex.Gamma α)⁻¹ * ∫ y, ∫ x, dualityKernel α f φ (x, y) := by
    have hpt : ∀ y ∈ Ioi 0, φ y * weylIntegral α f y =
        (Complex.Gamma α)⁻¹ * ∫ x, dualityKernel α f φ (x, y) := by
      intro y hy
      rw [weylIntegral_def, smul_eq_mul, integral_weyl_shift α y f]
      have hI : ∫ x in Ioi y, ((x - y : ℝ) : ℂ) ^ (α - 1) • f x =
          ∫ x in Ioi y, ((x - y : ℝ) : ℂ) ^ (α - 1) * f x :=
        setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ smul_eq_mul _ _
      rw [hI, integral_snd_dualityKernel (mem_Ioi.mp hy), mul_left_comm]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
    exact congrArg (fun z ↦ (Complex.Gamma α)⁻¹ * z)
      (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy ↦ integral_dualityKernel_snd_of_not_pos hy))
  rw [hL, hR, integral_integral_swap (f := fun x y ↦ dualityKernel α f φ (x, y)) hG]

/-- The Weyl integral of an exponential: for `0 < re α`, `0 < re a` and every `x`,
`I^α_- [e^{-a y}] (x) = a^{-α} e^{-a x}` with the principal branch. Synopsis 13.4; GAPS entry
13.4(v); Rubin, Example 2.11, p. 40; Debnath–Bhatta, (8.5.3), p. 382. -/
theorem weylIntegral_exp {α a : ℂ} (hα : 0 < α.re) (ha : 0 < a.re) (x : ℝ) :
    weylIntegral α (fun y ↦ Complex.exp (-(a * y))) x = a ^ (-α) * Complex.exp (-(a * x)) := by
  rw [weylIntegral_def, smul_eq_mul]
  have h : ∫ t in Ioi (0 : ℝ), ((t : ℝ) : ℂ) ^ (α - 1) • Complex.exp (-(a * ((x + t : ℝ) : ℂ))) =
      Complex.exp (-(a * x)) * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) * Complex.exp (-(a * t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [smul_eq_mul, Complex.ofReal_add, mul_add, neg_add, Complex.exp_add]
    ring
  rw [h, Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hα ha]
  field_simp [Complex.Gamma_ne_zero_of_re_pos hα]

/-- The Weyl integral of a power: for `0 < re α < re μ` and `x > 0`,
`I^α_- [y^{-μ}] (x) = Γ(μ - α) / Γ(μ) · x^{α-μ}`. Synopsis 13.4; GAPS entry 13.4(v); Rubin,
p. 41; Debnath–Bhatta, (8.5.4), p. 382. -/
theorem weylIntegral_cpow_neg {α μ : ℂ} (hα : 0 < α.re) (hαμ : α.re < μ.re) {x : ℝ}
    (hx : 0 < x) :
    weylIntegral α (fun y ↦ ((y : ℝ) : ℂ) ^ (-μ)) x =
      Complex.Gamma (μ - α) / Complex.Gamma μ * ((x : ℝ) : ℂ) ^ (α - μ) := by
  have hb : 0 < (μ - α).re := by simp; linarith
  have h := Complex.integral_cpow_mul_add_cpow hα hb hx
  rw [show α + (μ - α) = μ by ring, show -(μ - α) = α - μ by ring] at h
  rw [weylIntegral_def, smul_eq_mul]
  simp only [smul_eq_mul]
  rw [h]
  field_simp [Complex.Gamma_ne_zero_of_re_pos hα]

end SFIT.FractionalIntegral
