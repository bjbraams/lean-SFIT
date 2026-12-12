/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import SFIT.Mellin.TrigLimits
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.MellinTransform.Convolution
import TauCeti.Analysis.SpecialFunctions.Gamma.MellinBarnes
import SFIT.Mellin.Basic.WeightedNorm

/-!
# Relations of the Mellin transform with other transforms

The Mellin transform of an integral `∫₀^∞ h(xt) f(t) dt` with an improperly convergent kernel
(cosine, sine and Hankel kernels), and the absolutely convergent Laplace and Stieltjes
relations. The cosine, sine and Hankel transforms are written inline as integrals.

The one-sided Hilbert transform in `X²_σ`, GAPS 6.11 (ii), needs the unitary map `𝓜_σ` of the
Mellin–Plancherel theorem, which is not yet defined; it is deferred.

GAPS.md, entry 6.11 (synopsis 6.11): BMS, Appendix I, items 1–4, 8 and 9, pp. 557–558;
Oberhettinger, Introduction, pp. 3–4.

## Main results

* `SFIT.Mellin.hasMellin_exp_neg`: `𝓜[e^{-x}] = Γ` (proved).
* `SFIT.Mellin.tendsto_mellin_integral_kernel_mul`: improper product kernels (proved).
* `SFIT.Mellin.tendsto_mellin_cosTransform`, `..._sinTransform`: the cosine and sine instances
  (proved).
* `SFIT.Mellin.tendsto_mellin_hankelTransform`: the Hankel instance (admitted).
* `SFIT.Mellin.hasMellin_integral_exp_neg_mul`: the Laplace relation (proved).
* `SFIT.Mellin.hasMellin_integral_add_cpow_neg`: the Stieltjes relation (proved).
-/

public section

open Set MeasureTheory Complex Filter Topology

namespace SFIT.Mellin

/-- Euler's integral as a Mellin pair: `𝓜[e^{-x}](s) = Γ(s)` for `Re s > 0`, with absolute
convergence (PK, (3.3.1), p. 89). GAPS and Synopsis 6.11. -/
theorem hasMellin_exp_neg {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun t : ℝ => (Real.exp (-t) : ℂ)) s (Gamma s) := by
  refine ⟨(GammaIntegral_convergent hs).congr_fun (fun t _ => by simp [mul_comm])
    measurableSet_Ioi, ?_⟩
  rw [Gamma_eq_integral hs, GammaIntegral, mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp [mul_comm]

/-- GAPS and Synopsis 6.11. `t⁻¹ (y / t)^{s-1} = t^{-s} y^{s-1}` for `t > 0` and `y ≥ 0`. -/
lemma inv_mul_div_cpow_eq {s : ℂ} {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) :
    (t : ℂ)⁻¹ * ((y / t : ℝ) : ℂ) ^ (s - 1) =
      (t : ℂ) ^ (-s) * (y : ℂ) ^ (s - 1) := by
  have htC : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hcast : ((y / t : ℝ) : ℂ) = (y : ℂ) / (t : ℂ) := by
    push_cast
    ring
  have hdiv : ((y / t : ℝ) : ℂ) ^ (s - 1) =
      (y : ℂ) ^ (s - 1) * ((t : ℂ) ^ (s - 1))⁻¹ := by
    rw [hcast, div_cpow_ofReal_nonneg hy ht.le, div_eq_mul_inv]
  have hpow : (t : ℂ) ^ (s - 1) * (t : ℂ) = (t : ℂ) ^ s := by
    nth_rw 2 [← cpow_one (t : ℂ)]
    rw [← cpow_add _ _ htC]
    congr 1
    ring
  rw [hdiv]
  calc
    (t : ℂ)⁻¹ * ((y : ℂ) ^ (s - 1) * ((t : ℂ) ^ (s - 1))⁻¹)
        = (y : ℂ) ^ (s - 1) * ((t : ℂ) ^ (s - 1) * (t : ℂ))⁻¹ := by
          rw [mul_left_comm, ← mul_inv_rev]
    _ = (y : ℂ) ^ (s - 1) * ((t : ℂ) ^ s)⁻¹ := by rw [hpow]
    _ = (t : ℂ) ^ (-s) * (y : ℂ) ^ (s - 1) := by rw [cpow_neg, mul_comm]

/-- GAPS and Synopsis 6.11. Scaling a partial Mellin integral: for `t > 0` and `R ≥ 0`,
`∫₀^R x^{s-1} h(x t) dx = t^{-s} ∫₀^{R t} y^{s-1} h(y) dy`. -/
lemma intervalIntegral_cpow_mul_comp_mul {h : ℝ → ℂ} {s : ℂ} {t R : ℝ} (ht : 0 < t)
    (hR : 0 ≤ R) :
    ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * h (x * t) =
      (t : ℂ) ^ (-s) * ∫ y in (0 : ℝ)..(R * t), (y : ℂ) ^ (s - 1) * h y := by
  have ht0 : t ≠ 0 := ht.ne'
  have hRt : 0 ≤ R * t := mul_nonneg hR ht.le
  have hEq : EqOn (fun x : ℝ => (x : ℂ) ^ (s - 1) * h (x * t))
      (fun x : ℝ => (((x * t) / t : ℝ) : ℂ) ^ (s - 1) * h (x * t)) (uIcc 0 R) := by
    intro x _
    simp only [mul_div_cancel_right₀ x ht0]
  rw [intervalIntegral.integral_congr hEq,
    intervalIntegral.integral_comp_mul_right
      (f := fun y : ℝ => ((y / t : ℝ) : ℂ) ^ (s - 1) * h y) (c := t) ht0, zero_mul,
    RCLike.real_smul_eq_coe_mul, ← intervalIntegral.integral_const_mul]
  refine Eq.trans (intervalIntegral.integral_congr fun y hy => ?_)
    (intervalIntegral.integral_const_mul ((t : ℂ) ^ (-s)) _)
  rw [uIcc_of_le hRt] at hy
  have hpow := inv_mul_div_cpow_eq (s := s) ht hy.1
  have hpow' : ((t⁻¹ : ℝ) : ℂ) * ((y / t : ℝ) : ℂ) ^ (s - 1) =
      (t : ℂ) ^ (-s) * (y : ℂ) ^ (s - 1) := by
    rw [ofReal_inv]
    exact hpow
  have hassoc : ((t⁻¹ : ℝ) : ℂ) * (((y / t : ℝ) : ℂ) ^ (s - 1) * h y) =
      (((t⁻¹ : ℝ) : ℂ) * ((y / t : ℝ) : ℂ) ^ (s - 1)) * h y := (mul_assoc _ _ _).symm
  exact (hassoc.trans (congr_arg (· * h y) hpow')).trans (mul_assoc _ _ _)

/-- GAPS entry 6.11. `(x, t) ↦ h(x t)` is a.e.-strongly measurable on `(0, R] × (0, ∞)` when `h`
is a.e.-strongly measurable on `(0, ∞)`. Synopsis 6.11. -/
lemma aestronglyMeasurable_comp_mul_Ioc {h : ℝ → ℂ} {R : ℝ}
    (hh : AEStronglyMeasurable h (volume.restrict (Ioi 0))) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => h (p.1 * p.2))
      ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioi 0))) := by
  let h' := hh.mk h
  have hm : StronglyMeasurable (fun p : ℝ × ℝ => h' (p.1 * p.2)) :=
    hh.stronglyMeasurable_mk.comp_measurable (measurable_fst.mul measurable_snd)
  refine hm.aestronglyMeasurable.congr (ae_iff.mpr ?_)
  have hnull : volume ({y | h y ≠ h' y} ∩ Ioi 0) = 0 := by
    rw [← Measure.restrict_apply' measurableSet_Ioi]
    exact ae_iff.mp hh.ae_eq_mk
  obtain ⟨N, hDN, hNm, hN0⟩ := exists_measurable_superset_of_null hnull
  let M : Set (ℝ × ℝ) := (fun p => p.1 * p.2) ⁻¹' N
  let rect : Set (ℝ × ℝ) := Ioc (0 : ℝ) R ×ˢ Ioi (0 : ℝ)
  have hrect : MeasurableSet rect := measurableSet_Ioc.prod measurableSet_Ioi
  have hMm : MeasurableSet (M ∩ rect) :=
    (hNm.preimage (measurable_fst.mul measurable_snd)).inter hrect
  have hslice (x : ℝ) : volume (Prod.mk x ⁻¹' (M ∩ rect)) = 0 := by
    by_cases hx : x ∈ Ioc (0 : ℝ) R
    · have hsubset : Prod.mk x ⁻¹' (M ∩ rect) ⊆ (· * x) ⁻¹' N := by
        intro t ht
        have hmem : (x, t) ∈ M ∩ rect := mem_preimage.mp ht
        have hM : (x, t) ∈ M := mem_of_mem_inter_left hmem
        have hxt : x * t ∈ N :=
          (mem_preimage (f := fun p : ℝ × ℝ => p.1 * p.2) (s := N)).mp hM
        rwa [mul_comm x t] at hxt
      exact measure_mono_null hsubset
        (by rw [Real.volume_preimage_mul_right hx.1.ne', hN0, mul_zero])
    · have hempty : Prod.mk x ⁻¹' (M ∩ rect) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro t ht
        exact hx (mem_prod.mp (mem_of_mem_inter_right (mem_preimage.mp ht))).1
      rw [hempty, measure_empty]
  have hprod : (volume.prod volume) (M ∩ rect) = 0 := by
    rw [Measure.prod_apply hMm]
    simp only [hslice, lintegral_zero]
  have hsub : {p | h (p.1 * p.2) ≠ h' (p.1 * p.2)} ∩ rect ⊆ M ∩ rect := by
    rintro p ⟨hpne, hp⟩
    exact ⟨hDN ⟨hpne, mul_pos (mem_prod.mp hp).1.1 (mem_prod.mp hp).2⟩, hp⟩
  rw [Measure.prod_restrict, Measure.restrict_apply' hrect]
  refine measure_mono_null ?_ hprod
  intro p hp
  exact hsub ⟨fun heq => hp.1 heq.symm, hp.2⟩

/-- GAPS entry 6.11. The complex kernel is product-integrable on `(0, R] × (0, ∞)` when its norm
is. Synopsis 6.11. -/
lemma integrable_cpow_mul_h_f {h f : ℝ → ℂ} {s : ℂ} {R : ℝ}
    (hh : LocallyIntegrableOn h (Ioi 0))
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hdouble : Integrable (Function.uncurry fun x t : ℝ =>
      x ^ (s.re - 1) * ‖h (x * t) * f t‖)
      ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioi 0)))) :
    Integrable (Function.uncurry fun x t : ℝ =>
      (x : ℂ) ^ (s - 1) * (h (x * t) * f t))
      ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioi 0))) := by
  let μ : Measure (ℝ × ℝ) :=
    (volume.restrict (Ioc (0 : ℝ) R)).prod (volume.restrict (Ioi (0 : ℝ)))
  have hpow : AEStronglyMeasurable (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (s - 1)) μ :=
    (ContinuousOn.aestronglyMeasurable (s := Ioc (0 : ℝ) R) (fun x hx =>
      (continuousAt_ofReal_cpow_const x (s - 1) (Or.inr hx.1.ne')).continuousWithinAt)
      measurableSet_Ioc).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hh' := aestronglyMeasurable_comp_mul_Ioc (R := R) hh.aestronglyMeasurable
  have hf' := hf.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd
    (μ := volume.restrict (Ioc (0 : ℝ) R)) (ν := volume.restrict (Ioi (0 : ℝ))))
  have hmeas := hpow.mul (hh'.mul hf')
  refine hdouble.congr' hmeas ?_
  have hrect : MeasurableSet (Ioc (0 : ℝ) R ×ˢ Ioi (0 : ℝ)) :=
    measurableSet_Ioc.prod measurableSet_Ioi
  have hae : ∀ᵐ p ∂μ, p ∈ Ioc (0 : ℝ) R ×ˢ Ioi (0 : ℝ) := by
    unfold μ
    rw [Measure.prod_restrict]
    exact ae_restrict_mem hrect
  filter_upwards [hae] with p hp
  have hx0 : 0 < p.1 := (mem_prod.mp hp).1.1
  dsimp only [Function.uncurry_def]
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) (norm_nonneg _)),
    norm_mul, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hx0, sub_re, one_re]

/-- GAPS entry 6.11. Fubini and the scaling substitution write the partial Mellin integral as
`∫ t^{-s} f(t) (∫₀^{R t} y^{s-1} h(y) dy) dt`. Synopsis 6.11. -/
lemma intervalIntegral_kernel_mul_eq {h f : ℝ → ℂ} {s : ℂ} {R : ℝ} (hR : 0 < R)
    (hh : LocallyIntegrableOn h (Ioi 0)) (hf : MellinConvergent f (1 - s))
    (hdouble : Integrable (Function.uncurry fun x t : ℝ =>
      x ^ (s.re - 1) * ‖h (x * t) * f t‖)
      ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioi 0)))) :
    ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * ∫ t in Ioi (0 : ℝ), h (x * t) * f t =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-s) * f t *
        ∫ y in (0 : ℝ)..(R * t), (y : ℂ) ^ (s - 1) * h y := by
  have hint := integrable_cpow_mul_h_f hh (aestronglyMeasurable_of_mellinConvergent hf) hdouble
  have hint' : Integrable (Function.uncurry fun x t : ℝ =>
      (x : ℂ) ^ (s - 1) * (h (x * t) * f t))
      ((volume.restrict (uIoc (0 : ℝ) R)).prod (volume.restrict (Ioi 0))) := by
    rw [uIoc_of_le (le_of_lt hR)]
    exact hint
  have hL : ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * ∫ t in Ioi 0, h (x * t) * f t =
      ∫ x in (0 : ℝ)..R, ∫ t, (x : ℂ) ^ (s - 1) * (h (x * t) * f t)
        ∂(volume.restrict (Ioi 0)) := by
    refine intervalIntegral.integral_congr fun _ _ => ?_
    rw [← integral_const_mul]
  rw [hL, intervalIntegral_integral_swap hint']
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hassoc : ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * (h (x * t) * f t) =
      ∫ x in (0 : ℝ)..R, ((x : ℂ) ^ (s - 1) * h (x * t)) * f t :=
    intervalIntegral.integral_congr fun _ _ => (mul_assoc _ _ _).symm
  rw [hassoc, intervalIntegral.integral_mul_const,
    intervalIntegral_cpow_mul_comp_mul ht (le_of_lt hR), mul_assoc,
    mul_comm (∫ y in (0 : ℝ)..(R * t), (y : ℂ) ^ (s - 1) * h y) (f t), ← mul_assoc]

/-- GAPS entry 6.11. The scaled partial integrand is a.e.-strongly measurable on `(0, ∞)`.
Synopsis 6.11. -/
lemma aestronglyMeasurable_scaled_partial {h f : ℝ → ℂ} {s : ℂ} {R : ℝ} (hR : 0 < R)
    (hh : LocallyIntegrableOn h (Ioi 0))
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hdouble : Integrable (Function.uncurry fun x t : ℝ =>
      x ^ (s.re - 1) * ‖h (x * t) * f t‖)
      ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioi 0)))) :
    AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-s) * f t *
        ∫ y in (0 : ℝ)..(R * t), (y : ℂ) ^ (s - 1) * h y)
      (volume.restrict (Ioi (0 : ℝ))) := by
  have hint := integrable_cpow_mul_h_f hh hf hdouble
  refine hint.integral_prod_right.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [← intervalIntegral.integral_of_le (le_of_lt hR)]
  refine Eq.trans (intervalIntegral.integral_congr
      (g := fun x : ℝ => (x : ℂ) ^ (s - 1) * (h (x * t) * f t)) fun _ _ => rfl) ?_
  · have hassoc : ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * (h (x * t) * f t) =
        ∫ x in (0 : ℝ)..R, ((x : ℂ) ^ (s - 1) * h (x * t)) * f t :=
      intervalIntegral.integral_congr fun _ _ => (mul_assoc _ _ _).symm
    rw [hassoc, intervalIntegral.integral_mul_const,
      intervalIntegral_cpow_mul_comp_mul ht (le_of_lt hR), mul_assoc,
      mul_comm (∫ y in (0 : ℝ)..(R * t), (y : ℂ) ^ (s - 1) * h y) (f t), ← mul_assoc]

/-- GAPS entry 6.11. `t ↦ C t^{-Re s} ‖f t‖` is integrable on `(0, ∞)` when `f ∈ X_{1-Re s}`.
Synopsis 6.11. -/
lemma integrable_mellin_weight_norm {f : ℝ → ℂ} {s : ℂ} (hf : MellinConvergent f (1 - s))
    (C : ℝ) :
    Integrable (fun t : ℝ => C * t ^ (-s.re) * ‖f t‖) (volume.restrict (Ioi 0)) := by
  have hmeas := aestronglyMeasurable_of_mellinConvergent hf
  have hiff := mellin_convergent_iff_norm (T := Ioi (0 : ℝ)) (s := 1 - s) subset_rfl
    measurableSet_Ioi hmeas
  have hsre : (1 - s).re - 1 = -s.re := by
    rw [sub_re, one_re]
    ring
  have hint : IntegrableOn (fun t : ℝ => t ^ (-s.re) * ‖f t‖) (Ioi (0 : ℝ)) := by
    rw [← hsre]
    exact hiff.mp hf
  refine (hint.integrable.const_mul C).congr ?_
  filter_upwards with _
  ring

/-- GAPS entry 6.11. Dominated convergence passes `R → ∞` under the integral against `f`, using the
Mellin weight of `𝓜f(1-s)`. Synopsis 6.11. -/
lemma tendsto_integral_scaled_partial {h f : ℝ → ℂ} {H s : ℂ}
    (hh : LocallyIntegrableOn h (Ioi 0))
    (hbdd : ∃ C, ∀ R > 0, ‖∫ y in (0 : ℝ)..R, (y : ℂ) ^ (s - 1) * h y‖ ≤ C)
    (hH : Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..R, (y : ℂ) ^ (s - 1) * h y) atTop (𝓝 H))
    (hf : MellinConvergent f (1 - s))
    (hdouble : ∀ R > 0, Integrable (Function.uncurry fun x t : ℝ =>
      x ^ (s.re - 1) * ‖h (x * t) * f t‖) ((volume.restrict (Ioc 0 R)).prod
        (volume.restrict (Ioi 0)))) :
    Tendsto (fun R : ℝ => ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-s) * f t *
        ∫ y in (0 : ℝ)..(R * t), (y : ℂ) ^ (s - 1) * h y) atTop
      (𝓝 (H * mellin f (1 - s))) := by
  obtain ⟨C, hC⟩ := hbdd
  have hmeas := aestronglyMeasurable_of_mellinConvergent hf
  have hdom := integrable_mellin_weight_norm hf C
  have hs : (1 - s) - 1 = -s := by ring
  have hInt : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-s) * f t * H =
      H * mellin f (1 - s) := by
    rw [integral_mul_const, mul_comm]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [hs, smul_eq_mul]
  rw [← hInt]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => C * t ^ (-s.re) * ‖f t‖) ?_ ?_ hdom ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact aestronglyMeasurable_scaled_partial hR hh hmeas (hdouble R hR)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    calc
      ‖(t : ℂ) ^ (-s) * f t *
          ∫ y in (0 : ℝ)..(R * t), (y : ℂ) ^ (s - 1) * h y‖
        = t ^ (-s.re) * ‖f t‖ *
            ‖∫ y in (0 : ℝ)..(R * t), (y : ℂ) ^ (s - 1) * h y‖ := by
          rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht, neg_re]
      _ ≤ t ^ (-s.re) * ‖f t‖ * C :=
          mul_le_mul_of_nonneg_left (hC (R * t) (mul_pos hR ht))
            (mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _))
      _ = C * t ^ (-s.re) * ‖f t‖ := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact tendsto_const_nhds.mul (hH.comp
      ((tendsto_mul_const_atTop_of_pos ht).mpr tendsto_id))

/-- Improper product kernels (GAPS entry 6.11 (i); synopsis 6.11): let `h` be locally integrable
on `(0, ∞)` with bounded partial Mellin integrals
`∫₀^R y^{s-1} h(y) dy → H` as `R → ∞`, let `f ∈ X_{1-Re s}`, and let
`x^{Re s - 1} |h(xt) f(t)|` be integrable on `(0, R] × (0, ∞)` for every `R`. Then
`∫₀^R x^{s-1} ∫₀^∞ h(xt) f(t) dt dx → H 𝓜f(1-s)` as `R → ∞`. BMS, Appendix I, item 1,
p. 557. -/
theorem tendsto_mellin_integral_kernel_mul {h f : ℝ → ℂ} {H s : ℂ}
    (hh : LocallyIntegrableOn h (Ioi 0))
    (hbdd : ∃ C, ∀ R > 0, ‖∫ y in (0 : ℝ)..R, (y : ℂ) ^ (s - 1) * h y‖ ≤ C)
    (hH : Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..R, (y : ℂ) ^ (s - 1) * h y) atTop (𝓝 H))
    (hf : MellinConvergent f (1 - s))
    (hdouble : ∀ R > 0, Integrable (Function.uncurry fun x t : ℝ =>
      x ^ (s.re - 1) * ‖h (x * t) * f t‖) ((volume.restrict (Ioc 0 R)).prod
        (volume.restrict (Ioi 0)))) :
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R,
        (x : ℂ) ^ (s - 1) * ∫ t in Ioi 0, h (x * t) * f t) atTop
      (𝓝 (H * mellin f (1 - s))) := by
  refine (tendsto_integral_scaled_partial hh hbdd hH hf hdouble).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (intervalIntegral_kernel_mul_eq hR hh hf (hdouble R hR)).symm

/-- GAPS and Synopsis 6.11. On `(0, R]` with `R ≤ 1` and `|g| ≤ 1`, `∫ x^{s-1} g(x) dx` is at most
`1 / Re s`. -/
lemma norm_integral_cpow_mul_head {g : ℝ → ℝ} {s : ℂ} {R : ℝ} (hs : 0 < s.re) (hR : 0 < R)
    (hR1 : R ≤ 1) (hg : ∀ x, |g x| ≤ 1) :
    ‖∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * (g x : ℂ)‖ ≤ 1 / s.re := by
  have hr : -1 < s.re - 1 := by linarith
  have hint := intervalIntegral.intervalIntegrable_rpow' hr (a := 0) (b := R)
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le (le_of_lt hR)
    (Eventually.of_forall fun _ hx => ?_) hint) ?_
  · rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx.1, norm_real, Real.norm_eq_abs, sub_re, one_re]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hx.1.le _) (hg _)
  · rw [integral_rpow (Or.inl hr)]
    have hexp : s.re - 1 + 1 = s.re := by ring
    rw [hexp, Real.zero_rpow (ne_of_gt hs), sub_zero]
    exact div_le_div_of_nonneg_right (Real.rpow_le_one (le_of_lt hR) hR1 hs.le) hs.le

/-- GAPS entry 6.11. `x^{s-1} g(x)` is interval integrable on `[0, R]` when `|g| ≤ 1`, `g` is
continuous and `0 < Re s`. Synopsis 6.11. -/
lemma intervalIntegrable_cpow_mul_of_abs_le_one {g : ℝ → ℝ} {s : ℂ} {R : ℝ} (hs : 0 < s.re)
    (hR : 0 ≤ R) (hg : ∀ x, |g x| ≤ 1) (hcont : Continuous g) :
    IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (s - 1) * (g x : ℂ)) volume 0 R := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
  have hmeas : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (s - 1) * (g x : ℂ))
      (volume.restrict (Ioc 0 R)) :=
    ContinuousOn.aestronglyMeasurable (fun x hx =>
      ((continuousAt_ofReal_cpow_const x (s - 1) (Or.inr hx.1.ne')).mul
        ((continuous_ofReal.comp hcont).continuousAt)).continuousWithinAt) measurableSet_Ioc
  rw [IntegrableOn, ← integrable_norm_iff hmeas]
  refine ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re - 1)
    (a := 0) (b := R)).1).mono' hmeas.norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul,
    norm_cpow_eq_rpow_re_of_pos hx.1, norm_real, Real.norm_eq_abs, sub_re, one_re]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hx.1.le _) (hg x)

/-- GAPS and Synopsis 6.11. On `[1, R]`, each damped factor `∫ x^{s-1} e^{∓ i x} dx` is at most
`2 + ‖s-1‖ / (1 - Re s)`. -/
lemma norm_integral_cpow_mul_cexp_I_tail {s θ : ℂ} {R : ℝ} (hR : 1 ≤ R) (hs : s.re < 1)
    (hθ : θ = I ∨ θ = -I) :
    ‖∫ x in (1 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp (-(θ * x))‖ ≤
      2 + ‖s - 1‖ / (1 - s.re) := by
  have hre : 0 ≤ θ.re := by rcases hθ with rfl | rfl <;> simp
  have hn : 1 ≤ ‖θ‖ := by rcases hθ with rfl | rfl <;> simp
  have hbound := norm_integral_cpow_mul_cexp_neg_le (a := 1) (b := R) (z := θ) one_pos hR hs hre hn
  have h1 : (1 : ℝ) ^ (s.re - 1) = 1 := Real.one_rpow _
  have hRp : R ^ (s.re - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith : s.re - 1 ≤ 0)
  refine hbound.trans ?_
  calc
    (1 : ℝ) ^ (s.re - 1) * (1 + ‖s - 1‖ / (1 - s.re)) + R ^ (s.re - 1)
        = 1 + ‖s - 1‖ / (1 - s.re) + R ^ (s.re - 1) := by rw [h1, one_mul]
    _ ≤ 1 + ‖s - 1‖ / (1 - s.re) + 1 := add_le_add_right hRp _
    _ = 2 + ‖s - 1‖ / (1 - s.re) := by ring

/-- GAPS and Synopsis 6.11. `x^{s-1} e^{∓ i x}` is interval integrable on `[1, R]`. -/
lemma intervalIntegrable_cpow_mul_cexp_on_Icc {s θ : ℂ} {R : ℝ} (hR : 1 ≤ R) :
    IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (s - 1) * cexp (-(θ * x))) volume 1 R := by
  refine ContinuousOn.intervalIntegrable_of_Icc hR fun x hx => ?_
  have hx0 : x ≠ 0 := (one_pos.trans_le hx.1).ne'
  exact ((continuousAt_ofReal_cpow_const x (s - 1) (Or.inr hx0)).mul
    ((continuous_exp.comp (((continuous_const : Continuous (fun _ : ℝ => θ)).mul
      continuous_ofReal).neg)).continuousAt)).continuousWithinAt

/-- GAPS entry 6.11. On `[1, R]`, `∫ x^{s-1} cos x dx` is at most `2 + ‖s-1‖ / (1 - Re s)`.
Synopsis 6.11. -/
lemma norm_integral_cpow_mul_cos_tail {s : ℂ} {R : ℝ} (hR : 1 ≤ R) (hs : s.re < 1) :
    ‖∫ x in (1 : ℝ)..R, (x : ℂ) ^ (s - 1) * (Real.cos x : ℂ)‖ ≤
      2 + ‖s - 1‖ / (1 - s.re) := by
  let B := 2 + ‖s - 1‖ / (1 - s.re)
  have hI := intervalIntegrable_cpow_mul_cexp_on_Icc (s := s) (θ := -I) hR
  have hJ := intervalIntegrable_cpow_mul_cexp_on_Icc (s := s) (θ := I) hR
  have hBI := norm_integral_cpow_mul_cexp_I_tail hR hs (Or.inr rfl)
  have hBJ := norm_integral_cpow_mul_cexp_I_tail hR hs (Or.inl rfl)
  have heq : ∫ x in (1 : ℝ)..R, (x : ℂ) ^ (s - 1) * (Real.cos x : ℂ) =
      (2 : ℂ)⁻¹ * ((∫ x in (1 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp (-((-I) * x))) +
        ∫ x in (1 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp (-(I * x))) := by
    rw [← intervalIntegral.integral_add hI hJ, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [ofReal_cos, Complex.cos]
    have hpos : (x : ℂ) * I = -((-I) * (x : ℂ)) := by ring
    have hneg : (-(x : ℂ)) * I = -(I * (x : ℂ)) := by ring
    rw [hpos, hneg]
    ring
  rw [heq]
  have hhalf : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by
    rw [norm_inv]
    norm_num
  calc
    ‖(2 : ℂ)⁻¹ * ((∫ x in (1 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp (-((-I) * x))) +
        ∫ x in (1 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp (-(I * x)))‖
      ≤ ‖(2 : ℂ)⁻¹‖ * ‖(∫ x in (1 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp (-((-I) * x))) +
          ∫ x in (1 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp (-(I * x))‖ := norm_mul_le _ _
    _ ≤ (2 : ℝ)⁻¹ * (‖∫ x in (1 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp (-((-I) * x))‖ +
        ‖∫ x in (1 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp (-(I * x))‖) := by
          rw [hhalf]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ (2 : ℝ)⁻¹ * (B + B) :=
          mul_le_mul_of_nonneg_left (add_le_add hBI hBJ) (by positivity)
    _ = B := by ring

/-- GAPS entry 6.11. On `[1, R]`, `∫ x^{s-1} sin x dx` is at most `2 + ‖s-1‖ / (1 - Re s)`.
Synopsis 6.11. -/
lemma norm_integral_cpow_mul_sin_tail {s : ℂ} {R : ℝ} (hR : 1 ≤ R) (hs : s.re < 1) :
    ‖∫ x in (1 : ℝ)..R, (x : ℂ) ^ (s - 1) * (Real.sin x : ℂ)‖ ≤
      2 + ‖s - 1‖ / (1 - s.re) := by
  let B := 2 + ‖s - 1‖ / (1 - s.re)
  have hI := intervalIntegrable_cpow_mul_cexp_on_Icc (s := s) (θ := I) hR
  have hJ := intervalIntegrable_cpow_mul_cexp_on_Icc (s := s) (θ := -I) hR
  have hBI := norm_integral_cpow_mul_cexp_I_tail hR hs (Or.inl rfl)
  have hBJ := norm_integral_cpow_mul_cexp_I_tail hR hs (Or.inr rfl)
  have heq : ∫ x in (1 : ℝ)..R, (x : ℂ) ^ (s - 1) * (Real.sin x : ℂ) =
      (I / 2) * ((∫ x in (1 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp (-(I * x))) -
        ∫ x in (1 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp (-((-I) * x))) := by
    rw [← intervalIntegral.integral_sub hI hJ, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [ofReal_sin, Complex.sin]
    have hneg : (-(x : ℂ)) * I = -(I * (x : ℂ)) := by ring
    have hpos : (x : ℂ) * I = -((-I) * (x : ℂ)) := by ring
    rw [hneg, hpos]
    ring
  rw [heq]
  have hhalf : ‖I / 2‖ = (2 : ℝ)⁻¹ := by
    rw [norm_div, norm_I]
    norm_num
  calc
    ‖(I / 2) * ((∫ x in (1 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp (-(I * x))) -
        ∫ x in (1 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp (-((-I) * x)))‖
      ≤ ‖I / 2‖ * ‖(∫ x in (1 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp (-(I * x))) -
          ∫ x in (1 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp (-((-I) * x))‖ := norm_mul_le _ _
    _ ≤ (2 : ℝ)⁻¹ * (‖∫ x in (1 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp (-(I * x))‖ +
        ‖∫ x in (1 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp (-((-I) * x))‖) := by
          rw [hhalf]
          exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ ≤ (2 : ℝ)⁻¹ * (B + B) :=
          mul_le_mul_of_nonneg_left (add_le_add hBI hBJ) (by positivity)
    _ = B := by ring

/-- GAPS entry 6.11. Partial integrals of `x^{s-1} g(x)` stay bounded for `0 < Re s < 1` when
`|g| ≤ 1` and the tail on `[1, R]` obeys the exponential bound. Synopsis 6.11. -/
lemma exists_bound_integral_cpow_mul_bounded {g : ℝ → ℝ} {s : ℂ} (hs₀ : 0 < s.re)
    (hs₁ : s.re < 1) (hg : ∀ x, |g x| ≤ 1) (hcont : Continuous g)
    (htail : ∀ {R : ℝ}, 1 ≤ R → ‖∫ x in (1 : ℝ)..R, (x : ℂ) ^ (s - 1) * (g x : ℂ)‖ ≤
      2 + ‖s - 1‖ / (1 - s.re)) :
    ∃ C, ∀ R > 0, ‖∫ y in (0 : ℝ)..R, (y : ℂ) ^ (s - 1) * (g y : ℂ)‖ ≤ C := by
  let C := 1 / s.re + 2 + ‖s - 1‖ / (1 - s.re)
  refine ⟨C, fun R hR => ?_⟩
  by_cases hR1 : R ≤ 1
  · have hden : 0 ≤ 1 - s.re := by linarith
    calc
      ‖∫ y in (0 : ℝ)..R, (y : ℂ) ^ (s - 1) * (g y : ℂ)‖ ≤ 1 / s.re :=
        norm_integral_cpow_mul_head hs₀ hR hR1 hg
      _ ≤ 1 / s.re + (2 + ‖s - 1‖ / (1 - s.re)) :=
        le_add_of_nonneg_right
          (add_nonneg (by positivity) (div_nonneg (norm_nonneg _) hden))
      _ = C := by ring
  · have hRle : 1 ≤ R := (lt_of_not_ge hR1).le
    have h01 := intervalIntegrable_cpow_mul_of_abs_le_one hs₀ zero_le_one hg hcont
    have h1R : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (s - 1) * (g x : ℂ)) volume 1 R := by
      refine ContinuousOn.intervalIntegrable_of_Icc hRle ?_
      intro x hx
      have hx0 : x ≠ 0 := (one_pos.trans_le hx.1).ne'
      exact ((continuousAt_ofReal_cpow_const x (s - 1) (Or.inr hx0)).mul
        ((continuous_ofReal.comp hcont).continuousAt)).continuousWithinAt
    rw [← intervalIntegral.integral_add_adjacent_intervals h01 h1R]
    refine le_trans (norm_add_le _ _) ?_
    calc
      ‖∫ x in (0 : ℝ)..1, (x : ℂ) ^ (s - 1) * (g x : ℂ)‖ +
          ‖∫ x in (1 : ℝ)..R, (x : ℂ) ^ (s - 1) * (g x : ℂ)‖
        ≤ 1 / s.re + (2 + ‖s - 1‖ / (1 - s.re)) :=
          add_le_add (norm_integral_cpow_mul_head hs₀ one_pos le_rfl hg) (htail hRle)
      _ = C := by ring

/-- GAPS and Synopsis 6.11. `x^{Re s - 1} |g(x t) f(t)|` is integrable on `(0, R] × (0, ∞)` when
`|g| ≤ 1`, `g` is continuous and `f ∈ X_1`. -/
lemma integrable_cpow_mul_norm_ofReal {f : ℝ → ℂ} {g : ℝ → ℝ} {s : ℂ} {R : ℝ}
    (hs : 0 < s.re) (hf : MellinConvergent f 1) (hg : ∀ x, |g x| ≤ 1)
    (hcont : Continuous g) :
    Integrable (Function.uncurry fun x t : ℝ =>
      x ^ (s.re - 1) * ‖(g (x * t) : ℂ) * f t‖)
      ((volume.restrict (Ioc (0 : ℝ) R)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hx : Integrable (fun x : ℝ => x ^ (s.re - 1)) (volume.restrict (Ioc (0 : ℝ) R)) :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re - 1)
      (a := 0) (b := R)).1
  have ht : Integrable (fun t : ℝ => ‖f t‖) (volume.restrict (Ioi (0 : ℝ))) := by
    refine (hf.congr ?_).norm
    filter_upwards with t
    rw [sub_self, cpow_zero, one_smul]
  have hprod := hx.mul_prod ht
  let μ : Measure (ℝ × ℝ) :=
    (volume.restrict (Ioc (0 : ℝ) R)).prod (volume.restrict (Ioi (0 : ℝ)))
  have hpow : AEStronglyMeasurable (fun p : ℝ × ℝ => p.1 ^ (s.re - 1)) μ :=
    (ContinuousOn.aestronglyMeasurable (s := Ioc (0 : ℝ) R) (fun x hx =>
      (Real.continuousAt_rpow_const x (s.re - 1) (Or.inl hx.1.ne')).continuousWithinAt)
      measurableSet_Ioc).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hg' : AEStronglyMeasurable (fun p : ℝ × ℝ => (g (p.1 * p.2) : ℂ)) μ :=
    (continuous_ofReal.comp (hcont.comp (continuous_fst.mul continuous_snd))).aestronglyMeasurable
  have hf' := (aestronglyMeasurable_of_mellinConvergent hf).comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Ioc (0 : ℝ) R))
      (ν := volume.restrict (Ioi (0 : ℝ))))
  refine hprod.mono' (hpow.mul (hg'.mul hf').norm) ?_
  have hrect : MeasurableSet (Ioc (0 : ℝ) R ×ˢ Ioi (0 : ℝ)) :=
    measurableSet_Ioc.prod measurableSet_Ioi
  have hae : ∀ᵐ p ∂μ, p ∈ Ioc (0 : ℝ) R ×ˢ Ioi (0 : ℝ) := by
    unfold μ
    rw [Measure.prod_restrict]
    exact ae_restrict_mem hrect
  filter_upwards [hae] with p hp
  have hx0 : 0 < p.1 := (mem_prod.mp hp).1.1
  rw [Function.uncurry_def, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) (norm_nonneg _)), norm_mul, norm_real,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) (hg (p.1 * p.2)))
    (Real.rpow_nonneg hx0.le _)

/-- The cosine relation (GAPS entry 6.11 (i); synopsis 6.11): for `0 < Re s < 1` and
`f ∈ X_{1-Re s} ∩ X_1`,
`∫₀^R x^{s-1} ∫₀^∞ cos(xt) f(t) dt dx → Γ(s) cos(πs/2) 𝓜f(1-s)` as `R → ∞`. BMS, Appendix I,
item 2, p. 557. -/
theorem tendsto_mellin_cosTransform {f : ℝ → ℂ} {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1)
    (hf : MellinConvergent f (1 - s)) (hf₁ : MellinConvergent f 1) :
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R,
        (x : ℂ) ^ (s - 1) * ∫ t in Ioi 0, (Real.cos (x * t) : ℂ) * f t) atTop
      (𝓝 (Gamma s * Complex.cos (Real.pi * s / 2) * mellin f (1 - s))) := by
  exact tendsto_mellin_integral_kernel_mul
    ((continuous_ofReal.comp Real.continuous_cos).locallyIntegrable.locallyIntegrableOn (Ioi 0))
    (exists_bound_integral_cpow_mul_bounded hs₀ hs₁ (fun x => Real.abs_cos_le_one x)
      Real.continuous_cos (fun {_} hR => norm_integral_cpow_mul_cos_tail hR hs₁))
    (tendsto_integral_cpow_mul_cos hs₀ hs₁) hf
    (fun R _ => integrable_cpow_mul_norm_ofReal (R := R) hs₀ hf₁
      (fun x => Real.abs_cos_le_one x) Real.continuous_cos)

/-- The sine relation (GAPS entry 6.11 (i); synopsis 6.11): for `0 < Re s < 1` and
`f ∈ X_{1-Re s} ∩ X_1`,
`∫₀^R x^{s-1} ∫₀^∞ sin(xt) f(t) dt dx → π / (2 Γ(1-s) cos(πs/2)) 𝓜f(1-s)` as `R → ∞`. The
multiplier is `Γ(s) sin(πs/2)` written without the Gamma pole. BMS, Appendix I, item 3,
p. 557. -/
theorem tendsto_mellin_sinTransform {f : ℝ → ℂ} {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1)
    (hf : MellinConvergent f (1 - s)) (hf₁ : MellinConvergent f 1) :
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R,
        (x : ℂ) ^ (s - 1) * ∫ t in Ioi 0, (Real.sin (x * t) : ℂ) * f t) atTop
      (𝓝 (Real.pi / (2 * Gamma (1 - s) * Complex.cos (Real.pi * s / 2)) * mellin f (1 - s))) := by
  exact tendsto_mellin_integral_kernel_mul
    ((continuous_ofReal.comp Real.continuous_sin).locallyIntegrable.locallyIntegrableOn (Ioi 0))
    (exists_bound_integral_cpow_mul_bounded hs₀ hs₁ (fun x => Real.abs_sin_le_one x)
      Real.continuous_sin (fun {_} hR => norm_integral_cpow_mul_sin_tail hR hs₁))
    (tendsto_integral_cpow_mul_sin (by linarith : -1 < s.re) hs₁) hf
    (fun R _ => integrable_cpow_mul_norm_ofReal (R := R) hs₀ hf₁
      (fun x => Real.abs_sin_le_one x) Real.continuous_sin)

/-- The Hankel relation (GAPS entry 6.11 (i); synopsis 6.11): for `-Re ν - 1/2 < Re s < 1`,
`f ∈ X_{1-Re s}` and `x^{Re s - 1} |√(xt) J_ν(xt) f(t)|` integrable on `(0, R] × (0, ∞)` for
every `R`, `∫₀^R x^{s-1} ∫₀^∞ √(xt) J_ν(xt) f(t) dt dx →
2^{s-1/2} Γ((2ν+2s+1)/4) / Γ((2ν-2s+3)/4) 𝓜f(1-s)`. Here `J_ν` is Mathlib's `Complex.besselJ`.
BMS, Appendix I, item 4, p. 557. -/
theorem tendsto_mellin_hankelTransform {f : ℝ → ℂ} {ν s : ℂ} (hs₀ : -ν.re - 1 / 2 < s.re)
    (hs₁ : s.re < 1) (hf : MellinConvergent f (1 - s))
    (hdouble : ∀ R > 0, Integrable (Function.uncurry fun x t : ℝ =>
      x ^ (s.re - 1) * ‖(Real.sqrt (x * t) : ℂ) * besselJ ν (x * t) * f t‖)
        ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioi 0)))) :
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R,
        (x : ℂ) ^ (s - 1) * ∫ t in Ioi 0, (Real.sqrt (x * t) : ℂ) * besselJ ν (x * t) * f t)
      atTop (𝓝 ((2 : ℂ) ^ (s - 1 / 2) * Gamma ((2 * ν + 2 * s + 1) / 4) /
        Gamma ((2 * ν - 2 * s + 3) / 4) * mellin f (1 - s))) := by
  -- BLOCKED: needs the kernel lemma and Weber's integral for `√(xt) J_ν(xt)`.
  sorry

/-- The Laplace relation (GAPS entry 6.11 (iii); synopsis 6.11): for `Re s > 0` and
`f ∈ X_{1-Re s}`, the Mellin transform of `x ↦ ∫₀^∞ e^{-xt} f(t) dt` converges absolutely at `s`
and equals `Γ(s) 𝓜f(1-s)`. BMS, Appendix I, item 9, p. 558. From TauCeti's
`TauCeti.hasMellin_integral_mul_comp_mul`. -/
theorem hasMellin_integral_exp_neg_mul {f : ℝ → ℂ} {s : ℂ} (hs : 0 < s.re)
    (hf : MellinConvergent f (1 - s)) :
    HasMellin (fun x : ℝ => ∫ t in Ioi 0, (Real.exp (-(x * t)) : ℂ) * f t) s
      (Gamma s * mellin f (1 - s)) := by
  have h := TauCeti.hasMellin_integral_mul_comp_mul hf (hasMellin_exp_neg hs).1
  rw [(hasMellin_exp_neg hs).2, mul_comm] at h
  refine (TauCeti.hasMellin_congr fun x _ => ?_).mp h
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  ring

/-- The Stieltjes relation (GAPS entry 6.11 (iii); synopsis 6.11): for `0 < Re s < Re ρ` and
`f ∈ X_{Re s - Re ρ + 1}`, the Mellin transform of `x ↦ ∫₀^∞ (x+t)^{-ρ} f(t) dt` converges
absolutely at `s` and equals `Γ(s) Γ(ρ-s) / Γ(ρ) · 𝓜f(s-ρ+1)`. BMS, Appendix I, item 8,
p. 558. From TauCeti's `TauCeti.hasMellin_integral_mul_div` and
`Complex.hasMellin_one_add_cpow_neg`. -/
theorem hasMellin_integral_add_cpow_neg {f : ℝ → ℂ} {ρ s : ℂ} (hs₀ : 0 < s.re)
    (hs₁ : s.re < ρ.re) (hf : MellinConvergent f (s - ρ + 1)) :
    HasMellin (fun x : ℝ => ∫ t in Ioi 0, ((x + t : ℝ) : ℂ) ^ (-ρ) * f t) s
      (Gamma s * Gamma (ρ - s) / Gamma ρ * mellin f (s - ρ + 1)) := by
  have hF : MellinConvergent (fun t : ℝ => (t : ℂ) ^ (1 - ρ) • f t) s :=
    MellinConvergent.cpow_smul.mpr (by rwa [show s + (1 - ρ) = s - ρ + 1 by ring])
  have hmF : mellin (fun t : ℝ => (t : ℂ) ^ (1 - ρ) • f t) s = mellin f (s - ρ + 1) := by
    rw [mellin_cpow_smul]; congr 1; ring
  have hg := hasMellin_one_add_cpow_neg hs₀ hs₁
  have h := TauCeti.hasMellin_integral_mul_div (f := fun t : ℝ => (t : ℂ) ^ (1 - ρ) • f t) hF hg.1
  rw [hmF, hg.2, mul_comm] at h
  refine (TauCeti.hasMellin_congr fun x hx => ?_).mp h
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
  have ht0 : (0 : ℝ) < t := ht
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht0.ne'
  have hsplit : ((x + t : ℝ) : ℂ) ^ (-ρ) = (t : ℂ) ^ (-ρ) * (1 + ((x / t : ℝ) : ℂ)) ^ (-ρ) := by
    have e : ((x + t : ℝ) : ℂ) = (t : ℂ) * ((1 + x / t : ℝ) : ℂ) := by
      push_cast; field_simp; ring
    rw [e, mul_cpow_ofReal_nonneg ht0.le (by positivity)]
    push_cast
    ring
  rw [hsplit, smul_eq_mul, show (1 - ρ) = (-ρ) + 1 by ring, cpow_add _ _ ht', cpow_one]
  push_cast
  field_simp

end SFIT.Mellin
