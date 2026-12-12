/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Fourier.Basic
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Plancherel identities and truncation in L²

For Hilbert-valued functions on a finite-dimensional real inner product space, the inverse
unitary transform is reflection of the forward transform. Consequently the square of the
transform is reflection and its fourth power is the identity. We also prove the bilinear
pairing identity and convergence in L² of the integral transforms of truncations to balls.
The latter uses TauCeti's `MeasureTheory.Integrable.coeFn_fourier_toLp` on L¹ ∩ L².

Synopsis 2.1–2.2, GAPS.md entry 2.1. Grafakos, §2.2.4, pp. 113–114.
-/

public noncomputable section

open MeasureTheory Module Filter Topology Set FourierTransform
open scoped FourierTransform Real ENNReal SchwartzMap

namespace SFIT.Fourier

/-! ### Plancherel: truncation and the identities on `L²` -/

section Plancherel

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Negation on the domain. GAPS.md entry 2.1, Synopsis 2.1. -/
abbrev negV : V ≃ₗᵢ[ℝ] V := LinearIsometryEquiv.neg ℝ

/-- Pointwise value of domain negation. GAPS.md entry 2.1, Synopsis 2.1. -/
theorem negV_apply (x : V) : negV x = -x :=
  congr_fun LinearIsometryEquiv.coe_neg x

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E]

/-- Negation preserves Lebesgue measure on `V`. GAPS.md entry 2.1, Synopsis 2.1. -/
theorem measurePreserving_neg :
    MeasurePreserving (⇑negV) (volume : Measure V) (volume : Measure V) :=
  negV.measurePreserving

/-- Reflection `f ↦ (fun x ↦ f (-x))` as a map on `L²`. GAPS.md entry 2.1, Synopsis 2.1. -/
abbrev reflectLp : Lp E 2 (volume : Measure V) → Lp E 2 (volume : Measure V) :=
  Lp.compMeasurePreserving (⇑negV) measurePreserving_neg

/-- Reflection is an involution of `L²`. GAPS.md entry 2.1, Synopsis 2.1. -/
theorem reflectLp_reflectLp (f : Lp E 2 (volume : Measure V)) :
    reflectLp (reflectLp f) = f := by
  refine Lp.ext ?_
  calc
    (reflectLp (reflectLp f) : V → E) =ᵐ[volume] (reflectLp f : V → E) ∘ ⇑negV :=
      Lp.coeFn_compMeasurePreserving (reflectLp f) measurePreserving_neg
    _ =ᵐ[volume] ((f : V → E) ∘ ⇑negV) ∘ ⇑negV :=
      measurePreserving_neg.quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving f measurePreserving_neg)
    _ =ᵐ[volume] (f : V → E) := by
      filter_upwards with x
      rw [Function.comp_apply, Function.comp_apply, negV_apply, negV_apply, neg_neg]

/-- The coercion of a reflected `L²` function is the pointwise reflection.
GAPS.md entry 2.1, Synopsis 2.1. -/
theorem coeFn_reflectLp (f : Lp E 2 (volume : Measure V)) :
    (reflectLp f : V → E) =ᵐ[volume] fun x => (f : V → E) (-x) := by
  filter_upwards [Lp.coeFn_compMeasurePreserving f measurePreserving_neg] with x hx
  rw [hx, Function.comp_apply, negV_apply]

variable [InnerProductSpace ℂ E] [CompleteSpace E]

/-- On a Schwartz function, `𝓕⁻¹` agrees with reflection of `𝓕` in `L²`.
GAPS.md entry 2.1, Synopsis 2.1. -/
theorem fourierInv_toLp_eq_reflectLp (φ : 𝓢(V, E)) :
    𝓕⁻ (φ.toLp 2) = reflectLp (𝓕 (φ.toLp 2)) := by
  apply Lp.ext
  rw [SchwartzMap.toLp_fourierInv_eq φ, SchwartzMap.toLp_fourier_eq φ]
  have hL : ((𝓕⁻ φ).toLp 2 : V → E) =ᵐ[volume]
      fun x => ((𝓕 φ : 𝓢(V, E)) : V → E) (-x) := by
    filter_upwards [(𝓕⁻ φ).coeFn_toLp 2] with x hx
    rw [hx, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
    rfl
  have hR : (reflectLp ((𝓕 φ).toLp 2) : V → E) =ᵐ[volume]
      fun x => ((𝓕 φ : 𝓢(V, E)) : V → E) (-x) := by
    refine (Lp.coeFn_compMeasurePreserving ((𝓕 φ).toLp 2) measurePreserving_neg).trans ?_
    refine (measurePreserving_neg.quasiMeasurePreserving.ae_eq_comp
      ((𝓕 φ).coeFn_toLp 2)).trans ?_
    filter_upwards with x
    rw [Function.comp_apply, negV_apply]
  exact hL.trans hR.symm

/-- `𝓕⁻¹ f = reflect (𝓕 f)` in `L²`, by density of Schwartz functions.
GAPS.md entry 2.1, Synopsis 2.1. -/
theorem fourierInv_eq_reflectLp (f : Lp E 2 (volume : Measure V)) : 𝓕⁻ f = reflectLp (𝓕 f) := by
  let L : Lp E 2 (volume : Measure V) →L[ℂ] Lp E 2 (volume : Measure V) :=
    fourierInvCLM ℂ _
  have hcont : Continuous fun g : Lp E 2 (volume : Measure V) => reflectLp (𝓕 g) :=
    (Lp.isometry_compMeasurePreserving measurePreserving_neg).continuous.comp
      (fourierCLM ℂ (Lp E 2 (volume : Measure V))).continuous
  have hagree : ⇑L ∘ ⇑(SchwartzMap.toLpCLM ℝ E 2 (volume : Measure V)) =
      (fun g : Lp E 2 (volume : Measure V) => reflectLp (𝓕 g)) ∘
        ⇑(SchwartzMap.toLpCLM ℝ E 2 (volume : Measure V)) := by
    funext φ
    rw [Function.comp_apply, Function.comp_apply, SchwartzMap.toLpCLM_apply,
      FourierTransform.fourierInvCLM_apply]
    exact fourierInv_toLp_eq_reflectLp φ
  have hfun := (SchwartzMap.denseRange_toLpCLM (F := E) (p := 2) (μ := (volume : Measure V))
      ENNReal.ofNat_ne_top).equalizer L.continuous hcont hagree
  exact congrFun hfun f

/-- `𝓕 (𝓕 f)` is the reflection of `f` in `L²`. GAPS.md entry 2.1, Synopsis 2.1. -/
theorem fourier_fourier_eq_reflectLp (f : Lp E 2 (volume : Measure V)) :
    𝓕 (𝓕 f) = reflectLp f := by
  have h : reflectLp (𝓕 (𝓕 f)) = f := by
    simpa using (fourierInv_eq_reflectLp (𝓕 f)).symm
  rw [← reflectLp_reflectLp (𝓕 (𝓕 f)), h]

/-- Cauchy–Schwarz for the integral of a product of two `L²` functions.
GAPS.md entry 2.1, Synopsis 2.1. -/
theorem norm_integral_mul_le_Lp (f g : Lp ℂ 2 (volume : Measure V)) :
    ‖∫ x, (f : V → ℂ) x * (g : V → ℂ) x‖ ≤ ‖f‖ * ‖g‖ := by
  have h_eq : ∫ x, (f : V → ℂ) x * (g : V → ℂ) x = inner ℂ (star f) g := by
    rw [L2.inner_def (𝕜 := ℂ)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_star f] with x hx
    rw [RCLike.inner_apply', hx, ← Complex.star_def, Pi.star_apply, star_star]
  have hnorm : ‖star f‖ = ‖f‖ := by
    simp only [Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_star f), eLpNorm_star]
  rw [h_eq, ← hnorm]
  exact norm_inner_le_norm (star f) g

/-- The product integral is Lipschitz in the right factor. GAPS.md entry 2.1, Synopsis 2.1. -/
theorem norm_integral_mul_sub_right_Lp (f g g' : Lp ℂ 2 (volume : Measure V)) :
    ‖(∫ x, (f : V → ℂ) x * (g : V → ℂ) x) -
        ∫ x, (f : V → ℂ) x * (g' : V → ℂ) x‖ ≤ ‖f‖ * ‖g - g'‖ := by
  have hg : Integrable (fun x => (f : V → ℂ) x * (g : V → ℂ) x) :=
    (Lp.memLp f).integrable_mul (Lp.memLp g)
  have hg' : Integrable (fun x => (f : V → ℂ) x * (g' : V → ℂ) x) :=
    (Lp.memLp f).integrable_mul (Lp.memLp g')
  rw [← integral_sub hg hg']
  have h_ae : (fun x => (f : V → ℂ) x * (g : V → ℂ) x -
      (f : V → ℂ) x * (g' : V → ℂ) x) =ᵐ[volume]
      fun x => (f : V → ℂ) x * ((g - g' : Lp ℂ 2 (volume : Measure V)) : V → ℂ) x := by
    filter_upwards [Lp.coeFn_sub g g'] with x hx
    rw [hx, Pi.sub_apply, mul_sub]
  rw [integral_congr_ae h_ae]
  exact norm_integral_mul_le_Lp f (g - g')

/-- The product integral is Lipschitz in the left factor. GAPS.md entry 2.1, Synopsis 2.1. -/
theorem norm_integral_mul_sub_left_Lp (f f' g : Lp ℂ 2 (volume : Measure V)) :
    ‖(∫ x, (f : V → ℂ) x * (g : V → ℂ) x) -
        ∫ x, (f' : V → ℂ) x * (g : V → ℂ) x‖ ≤ ‖f - f'‖ * ‖g‖ := by
  have hf : Integrable (fun x => (f : V → ℂ) x * (g : V → ℂ) x) :=
    (Lp.memLp f).integrable_mul (Lp.memLp g)
  have hf' : Integrable (fun x => (f' : V → ℂ) x * (g : V → ℂ) x) :=
    (Lp.memLp f').integrable_mul (Lp.memLp g)
  rw [← integral_sub hf hf']
  have h_ae : (fun x => (f : V → ℂ) x * (g : V → ℂ) x -
      (f' : V → ℂ) x * (g : V → ℂ) x) =ᵐ[volume]
      fun x => ((f - f' : Lp ℂ 2 (volume : Measure V)) : V → ℂ) x * (g : V → ℂ) x := by
    filter_upwards [Lp.coeFn_sub f f'] with x hx
    rw [hx, Pi.sub_apply, sub_mul]
  rw [integral_congr_ae h_ae]
  exact norm_integral_mul_le_Lp (f - f') g

/-- `g ↦ ∫ f g` is continuous on `L²`. GAPS.md entry 2.1, Synopsis 2.1. -/
theorem continuous_integral_mul_left_Lp (f : Lp ℂ 2 (volume : Measure V)) :
    Continuous fun g : Lp ℂ 2 (volume : Measure V) =>
      ∫ x, (f : V → ℂ) x * (g : V → ℂ) x := by
  refine (LipschitzWith.of_dist_le_mul (K := ‖f‖₊) fun g g' => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, Lp.coe_nnNorm]
  exact norm_integral_mul_sub_right_Lp f g g'

/-- `f ↦ ∫ f g` is continuous on `L²`. GAPS.md entry 2.1, Synopsis 2.1. -/
theorem continuous_integral_mul_right_Lp (g : Lp ℂ 2 (volume : Measure V)) :
    Continuous fun f : Lp ℂ 2 (volume : Measure V) =>
      ∫ x, (f : V → ℂ) x * (g : V → ℂ) x := by
  refine (LipschitzWith.of_dist_le_mul (K := ‖g‖₊) fun f f' => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, Lp.coe_nnNorm, mul_comm]
  exact norm_integral_mul_sub_left_Lp f f' g

/-- The multiplication formula for Schwartz functions, read in `L²`.
GAPS.md entry 2.1, Synopsis 2.1. -/
theorem integral_mul_fourier_toLp (φ ψ : 𝓢(V, ℂ)) :
    ∫ x, (φ.toLp 2 : V → ℂ) x *
        ((𝓕 (ψ.toLp 2) : Lp ℂ 2 (volume : Measure V)) : V → ℂ) x =
      ∫ x, ((𝓕 (φ.toLp 2) : Lp ℂ 2 (volume : Measure V)) : V → ℂ) x *
        (ψ.toLp 2 : V → ℂ) x := by
  rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  have hL : ∫ x, (φ.toLp 2 : V → ℂ) x * ((𝓕 ψ).toLp 2 : V → ℂ) x =
      ∫ x, φ x * (𝓕 ψ) x := by
    refine integral_congr_ae ?_
    filter_upwards [φ.coeFn_toLp 2, (𝓕 ψ).coeFn_toLp 2] with x hφ hψ
    rw [hφ, hψ]
  have hR : ∫ x, ((𝓕 φ).toLp 2 : V → ℂ) x * (ψ.toLp 2 : V → ℂ) x =
      ∫ x, (𝓕 φ) x * ψ x := by
    refine integral_congr_ae ?_
    filter_upwards [(𝓕 φ).coeFn_toLp 2, ψ.coeFn_toLp 2] with x hφ hψ
    rw [hφ, hψ]
  rw [hL, hR]
  exact (SchwartzMap.integral_fourier_mul_eq φ ψ).symm

/-- `∫ ψ • 𝓕 f = ∫ 𝓕 ψ • f` for integrable `f` and Schwartz `ψ`.
GAPS.md entry 2.1, Synopsis 2.1. -/
theorem integral_smul_fourier_eq {f : V → E} (hf : Integrable f) (ψ : 𝓢(V, ℂ)) :
    ∫ ξ, ψ ξ • 𝓕 f ξ = ∫ x, (𝓕 ψ) x • f x := by
  simpa [flip_innerₗ] using!
    VectorFourier.integral_bilin_fourierIntegral_eq_flip
      ((ContinuousLinearMap.lsmul ℂ ℂ).flip) (e := 𝐞) (μ := (volume : Measure V))
      (ν := (volume : Measure V)) (L := innerₗ V) Real.continuous_fourierChar
      continuous_inner hf ψ.integrable

/-- The same identity for the `L²` transform, read as a tempered distribution.
GAPS.md entry 2.1, Synopsis 2.1. -/
theorem integral_smul_fourierLp_eq {f : V → E} (hf : MemLp f 2) (ψ : 𝓢(V, ℂ)) :
    ∫ x, ψ x • ((𝓕 (hf.toLp f) : Lp E 2 (volume : Measure V)) : V → E) x =
      ∫ x, (𝓕 ψ) x • (hf.toLp f : V → E) x := by
  suffices Lp.toTemperedDistribution (𝓕 (hf.toLp f)) ψ =
      Lp.toTemperedDistribution (hf.toLp f) (𝓕 ψ) by
    simpa [Lp.toTemperedDistribution_apply] using this
  have h := Lp.fourier_toTemperedDistribution_eq (hf.toLp f)
  rw [← TemperedDistribution.fourier_apply]
  exact congr_arg (fun T : 𝓢'(V, E) => T ψ) h.symm

/-- On `L¹ ∩ L²`, the integral Fourier transform and the `L²` transform agree almost everywhere.
GAPS.md entry 2.1, Synopsis 2.1. -/
theorem fourier_ae_eq_coe_fourierLp {f : V → E} (hf1 : MemLp f 1) (hf2 : MemLp f 2) :
    𝓕 f =ᵐ[volume] (𝓕 (hf2.toLp f) : Lp E 2 (volume : Measure V)) := by
  -- TauCeti identifies the integral transform with the unitary extension.
  exact ((memLp_one_iff_integrable.mp hf1).coeFn_fourier_toLp hf2).symm

/-- Replacing `f` by its truncation changes the `L²` Fourier transform by the tail.
GAPS.md entry 2.1, Synopsis 2.1. -/
theorem eLpNorm_fourier_sub_indicator {f : V → E} (hf : MemLp f 2) (N : ℝ) :
    eLpNorm (𝓕 ((Metric.ball (0 : V) N).indicator f) -
        ⇑(𝓕 (hf.toLp f) : Lp E 2 (volume : Measure V))) 2 volume =
      eLpNorm ((Metric.ball (0 : V) N)ᶜ.indicator f) 2 volume := by
  set s := Metric.ball (0 : V) N
  have h2 : MemLp (s.indicator f) 2 := hf.indicator measurableSet_ball.nullMeasurableSet
  have h1 : MemLp (s.indicator f) 1 :=
    h2.mono_exponent_of_measure_support_ne_top
      (fun _ hx => indicator_of_notMem (s := s) (f := f) hx) measure_ball_ne_top
      fact_one_le_two_ennreal.out
  set u : Lp E 2 (volume : Measure V) := h2.toLp (s.indicator f)
  set v : Lp E 2 (volume : Measure V) := hf.toLp f
  have hae : 𝓕 (s.indicator f) -
      ((𝓕 v : Lp E 2 (volume : Measure V)) : V → E) =ᵐ[volume]
      ((𝓕 (u - v) : Lp E 2 (volume : Measure V)) : V → E) := by
    filter_upwards [fourier_ae_eq_coe_fourierLp h1 h2,
      (Lp.coeFn_sub (𝓕 u) (𝓕 v)).symm] with x hx hsub
    rw [Pi.sub_apply, hx, ← Pi.sub_apply, hsub, ← fourier_sub]
  refine (eLpNorm_congr_ae hae).trans ?_
  have hnorm : eLpNorm (⇑(𝓕 (u - v) : Lp E 2 (volume : Measure V))) 2 volume =
      eLpNorm (⇑(u - v)) 2 volume :=
    (ENNReal.toReal_eq_toReal_iff' (Lp.memLp (𝓕 (u - v))).ne
      (Lp.memLp (u - v)).ne).mp <| by
      rw [← Lp.norm_def, ← Lp.norm_def, Lp.norm_fourier_eq]
  refine hnorm.trans ?_
  have hfun : ⇑(u - v) =ᵐ[volume] -(sᶜ.indicator f) := by
    filter_upwards [Lp.coeFn_sub u v, h2.coeFn_toLp, hf.coeFn_toLp] with x hsub hu hv
    rw [hsub, Pi.sub_apply, Pi.neg_apply, hu, hv]
    by_cases hx : x ∈ s
    · simp [hx, indicator_of_mem, indicator_of_notMem]
    · simp [hx, indicator_of_notMem, indicator_of_mem]
  rw [eLpNorm_congr_ae hfun, eLpNorm_neg]

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
/-- The tails outside large balls vanish in `L²`. GAPS.md entry 2.1, Synopsis 2.1. -/
theorem tendsto_eLpNorm_indicator_compl_ball {f : V → E} (hf : MemLp f 2) :
    Tendsto (fun N : ℝ => eLpNorm ((Metric.ball (0 : V) N)ᶜ.indicator f) 2 volume)
      atTop (𝓝 0) := by
  have hmem (N : ℝ) : MemLp ((Metric.ball (0 : V) N)ᶜ.indicator f) 2 :=
    hf.indicator measurableSet_ball.compl.nullMeasurableSet
  have hformula (N : ℝ) : eLpNorm ((Metric.ball (0 : V) N)ᶜ.indicator f) 2 volume =
      ENNReal.ofReal ((∫ x, ‖((Metric.ball (0 : V) N)ᶜ.indicator f) x‖ ^ 2) ^ (2 : ℝ)⁻¹) := by
    simpa [ENNReal.toReal_ofNat] using
      (hmem N).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  have hint_eq (N : ℝ) : ∫ x, ‖((Metric.ball (0 : V) N)ᶜ.indicator f) x‖ ^ 2 =
      ∫ x in (Metric.ball (0 : V) N)ᶜ, ‖f x‖ ^ 2 := by
    have hfun : (fun x => ‖((Metric.ball (0 : V) N)ᶜ.indicator f) x‖ ^ 2) =
        ((Metric.ball (0 : V) N)ᶜ).indicator (fun x => ‖f x‖ ^ 2) := by
      ext x
      rw [norm_indicator_eq_indicator_norm]
      by_cases hx : x ∈ (Metric.ball (0 : V) N)ᶜ
      · simp [hx]
      · simp [hx]
    rw [hfun, integral_indicator measurableSet_ball.compl]
  have hanti : Antitone (fun N : ℝ => (Metric.ball (0 : V) N)ᶜ) :=
    fun _ _ hab => compl_subset_compl.mpr (Metric.ball_subset_ball hab)
  have hempty : ⋂ N : ℝ, (Metric.ball (0 : V) N)ᶜ = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right,
      Set.mem_empty_iff_false, iff_false, not_forall]
    exact ⟨‖x‖ + 1, not_not_intro (lt_add_one ‖x‖)⟩
  have hint : Integrable (fun x => ‖f x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have h_int : Tendsto (fun N : ℝ => ∫ x in (Metric.ball (0 : V) N)ᶜ, ‖f x‖ ^ 2)
      atTop (𝓝 0) := by
    simpa [hempty, setIntegral_empty] using
      tendsto_setIntegral_of_antitone (f := fun x => ‖f x‖ ^ 2)
        (fun _ => measurableSet_ball.compl) hanti ⟨0, hint.integrableOn⟩
  have hsqrt : Tendsto (fun N => Real.sqrt (∫ x in (Metric.ball (0 : V) N)ᶜ, ‖f x‖ ^ 2))
      atTop (𝓝 0) := by
    simpa [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h_int
  have hfinal := (ENNReal.continuous_ofReal.tendsto 0).comp hsqrt
  simp only [Function.comp_def, ENNReal.ofReal_zero] at hfinal
  refine hfinal.congr fun N => ?_
  rw [hformula N, hint_eq N, inv_eq_one_div, ← Real.sqrt_eq_rpow]

/-- **Plancherel by truncation** (Synopsis 2.1(a); `GAPS.md` entry 2.1): for `f ∈ L²(V; E)`,
the Fourier integrals of the truncations `f 1_{B(0,N)} ∈ L¹ ∩ L²` converge in `L²` to the `L²`
transform of `f` as `N → ∞`. Grafakos, *Classical Fourier Analysis*, §2.2.4, pp. 113–114;
Serov, Theorem 17.5, p. 145. -/
theorem tendsto_eLpNorm_fourier_indicator_ball_sub {f : V → E} (hf : MemLp f 2) :
    Tendsto (fun N : ℝ => eLpNorm (𝓕 ((Metric.ball (0 : V) N).indicator f) -
      ⇑(𝓕 (hf.toLp f) : Lp E 2 (volume : Measure V))) 2 volume) atTop (𝓝 0) := by
  simp_rw [eLpNorm_fourier_sub_indicator hf]
  exact tendsto_eLpNorm_indicator_compl_ball hf

/-- **The inverse `L²` transform is the reflected transform** (Synopsis 2.2; `GAPS.md`
entry 2.1): `𝓕⁻¹ f = 𝓕 f(-·)` almost everywhere, for `f ∈ L²(V; E)`. Grafakos, *Classical
Fourier Analysis*, pp. 113–114. -/
theorem coeFn_fourierInv_Lp (f : Lp E 2 (volume : Measure V)) :
    ((𝓕⁻ f : Lp E 2 (volume : Measure V)) : V → E) =ᵐ[volume]
      fun x => ((𝓕 f : Lp E 2 (volume : Measure V)) : V → E) (-x) := by
  rw [fourierInv_eq_reflectLp]
  exact coeFn_reflectLp (𝓕 f)

/-- **`𝓕²` is the reflection on `L²`** (Synopsis 2.2; `GAPS.md` entry 2.1): `𝓕(𝓕 f) = f(-·)`
almost everywhere, for `f ∈ L²(V; E)`. Grafakos, *Classical Fourier Analysis*, Exercise 2.2.3,
p. 116, extended by density. -/
theorem coeFn_fourier_fourier_Lp (f : Lp E 2 (volume : Measure V)) :
    ((𝓕 (𝓕 f) : Lp E 2 (volume : Measure V)) : V → E) =ᵐ[volume]
      fun x => (f : V → E) (-x) := by
  rw [fourier_fourier_eq_reflectLp]
  exact coeFn_reflectLp f

/-- **`𝓕⁴ = I` on `L²`** (Synopsis 2.2; `GAPS.md` entry 2.1). Stein–Shakarchi, *Fourier
Analysis*, Exercise 6, p. 163. -/
theorem fourier_fourier_fourier_fourier_Lp (f : Lp E 2 (volume : Measure V)) :
    𝓕 (𝓕 (𝓕 (𝓕 f))) = f := by
  rw [fourier_fourier_eq_reflectLp, fourier_fourier_eq_reflectLp, reflectLp_reflectLp]

/-- **The multiplication formula on `L²`** (Synopsis 2.2; `GAPS.md` entry 2.1): for
`f, g ∈ L²(V)`, `∫ f · 𝓕 g = ∫ 𝓕 f · g`, both integrands being integrable as products of two
`L²` functions. Grafakos, *Classical Fourier Analysis*, Exercise 2.2.8, p. 117. -/
theorem integral_mul_fourier_Lp (f g : Lp ℂ 2 (volume : Measure V)) :
    ∫ x, (f : V → ℂ) x * ((𝓕 g : Lp ℂ 2 (volume : Measure V)) : V → ℂ) x =
      ∫ x, ((𝓕 f : Lp ℂ 2 (volume : Measure V)) : V → ℂ) x * (g : V → ℂ) x := by
  refine (SchwartzMap.denseRange_toLpCLM (F := ℂ) (p := 2) (μ := (volume : Measure V))
      ENNReal.ofNat_ne_top).induction_on f (isClosed_eq ?_ ?_) ?_
  · exact continuous_integral_mul_right_Lp (𝓕 g)
  · exact (continuous_integral_mul_right_Lp g).comp
      (fourierCLM ℂ (Lp ℂ 2 (volume : Measure V))).continuous
  · intro φ
    refine (SchwartzMap.denseRange_toLpCLM (F := ℂ) (p := 2) (μ := (volume : Measure V))
        ENNReal.ofNat_ne_top).induction_on g (isClosed_eq ?_ ?_) ?_
    · exact (continuous_integral_mul_left_Lp (φ.toLp 2)).comp
        (fourierCLM ℂ (Lp ℂ 2 (volume : Measure V))).continuous
    · exact continuous_integral_mul_left_Lp (𝓕 (φ.toLp 2))
    · intro ψ
      exact integral_mul_fourier_toLp φ ψ

end Plancherel

end SFIT.Fourier
