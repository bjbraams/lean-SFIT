/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Fourier.Basic
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.InnerProductSpace.PiL2
import SFIT.Fourier.Pairs
import TauCeti.Analysis.Fourier.Uniqueness
public import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# The Fourier transform on `L²`: Plancherel identities, uncertainty, Paley–Wiener, sampling

With Mathlib's unitary `L²` transform `𝓕 : L²(V; E) ≃ₗᵢ[ℂ] L²(V; E)`
(`MeasureTheory.Lp.fourierTransformₗᵢ`) this file states:

* (Synopsis 2.1–2.2) the truncation formula `𝓕(f 1_{B(0,N)}) → 𝓕 f` in `L²`, and the identities
  `𝓕⁻¹ f = 𝓕 f(-·)`, `𝓕² f = f(-·)`, `𝓕⁴ = I` and `∫ f 𝓕g = ∫ 𝓕f g`;
* (Synopsis 2.4) Heisenberg's inequality on `𝓢(V)` with its equality case on `ℝ`;
* (Synopsis 2.7) the entire extension of the transform of a compactly supported `L¹` function,
  and the impossibility of compact support for both `f` and `𝓕 f`;
* (Synopsis 2.8–2.10) the Paley–Wiener theorems for an interval, a half-line and a strip;
* (Synopsis 2.11) the sampling theorem, Parseval's identity for samples and oversampling.

The identities `𝓕⁻¹ f = 𝓕 f(-·)`, `𝓕² f = f(-·)`, `𝓕⁴ = I`, `∫ f · 𝓕 g = ∫ 𝓕 f · g` and
the truncation limit `𝓕(f 1_{B(0,N)}) → 𝓕 f` in `L²` are proved. Heisenberg's inequality and the
entire extension of a compactly supported integrable function are proved. The equality case of
Heisenberg's inequality, the compact-support uniqueness statement, the Paley–Wiener theorems and
oversampling are admitted. The sinc expansion follows from TauCeti's
`MeasureTheory.MemLp.hasSum_fourierCoeff_mul` on the unit circle. The energy identity for the
samples uses Mathlib's `hasSum_sq_fourierCoeffOn` and Plancherel.

`GAPS.md` entries 2.1, 2.4, 2.7, 2.8, 2.9 and 2.11. Grafakos, *Classical Fourier Analysis*,
§2.2.4, pp. 113–114, Exercises 2.2.8 and 2.2.13, pp. 117–118, Theorem 2.3.21, p. 129;
Stein–Shakarchi, *Fourier Analysis*, Theorem 4.1, p. 158, Exercises 6, 20 and 21, pp. 163–168;
Zayed, *Handbook of Function and Generalized Function Transformations*, Theorems 12.17–12.19,
pp. 242–243.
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
  have hInt : Integrable f := memLp_one_iff_integrable.mp hf1
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (VectorFourier.fourierIntegral_continuous (e := 𝐞) (μ := (volume : Measure V))
      (L := innerₗ V) Real.continuous_fourierChar continuous_inner hInt).locallyIntegrable
  · exact (Lp.memLp (𝓕 (hf2.toLp f))).locallyIntegrable fact_one_le_two_ennreal.out
  · intro g g_diff g_cpt
    have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := g_cpt.comp_left rfl
    have hg₂ : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ g) :=
      (Complex.ofRealCLM.contDiff (n := (⊤ : ℕ∞))).comp g_diff
    set ψ : 𝓢(V, ℂ) := hg₁.toSchwartzMap hg₂
    have hψ : ∀ x, ψ x = (g x : ℂ) := by
      intro x
      rw [HasCompactSupport.toSchwartzMap_toFun, Function.comp_apply, Complex.ofRealCLM_apply]
    have hrewrite (u : V → E) :
        (fun x => g x • u x) =ᵐ[volume] fun x => ψ x • u x := by
      filter_upwards with x
      rw [hψ]
      exact (RCLike.real_smul_eq_coe_smul (g x) (u x)).symm
    rw [integral_congr_ae (hrewrite (𝓕 f)), integral_congr_ae
      (hrewrite (⇑(𝓕 (hf2.toLp f) : Lp E 2 (volume : Measure V))))]
    rw [integral_smul_fourier_eq hInt ψ, integral_smul_fourierLp_eq hf2 ψ]
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp] with x hx
    rw [hx]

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

/-! ### Heisenberg's inequality -/

section Heisenberg

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

open SchwartzMap
open scoped LineDeriv ComplexConjugate RealInnerProductSpace

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The coefficient `y ↦ ↑⟪y, v⟫` has temperate growth. GAPS.md entry 2.4, Synopsis 2.4. -/
theorem inner_coe_hasTemperateGrowth (v : V) :
    (fun y : V => (⟪y, v⟫ : ℂ)).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp (Function.hasTemperateGrowth_inner_left v)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Multiplication by the character `𝐞 ⟪·, c⟫` has temperate growth.
GAPS.md entry 2.4, Synopsis 2.4. -/
theorem fourierChar_inner_hasTemperateGrowth (c : V) :
    (fun x : V => (𝐞 ⟪x, c⟫ : ℂ)).HasTemperateGrowth := by
  have hlin : (fun x : V => 2 * π * ⟪x, c⟫).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (2 * π)).mul
      (Function.hasTemperateGrowth_inner_left c)
  have hcomp := Complex.hasTemperateGrowth_exp_mul_I.comp hlin
  convert hcomp using 1
  ext x
  rw [Function.comp_apply, Real.fourierChar_apply, Complex.ofReal_mul, Complex.ofReal_mul]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Directional derivative of `x ↦ ↑⟪x, v⟫ * star (f x)`.
GAPS.md entry 2.4, Synopsis 2.4. -/
theorem lineDerivOp_inner_mul_conj_apply (f : 𝓢(V, ℂ)) (v x : V) :
    ∂_{v} (smulLeftCLM ℂ (fun y : V => (⟪y, v⟫ : ℂ)) (conjCLM f)) x =
      (‖v‖ ^ 2 : ℂ) * star (f x) + (⟪x, v⟫ : ℂ) * star (∂_{v} f x) := by
  have hg : (fun y : V => (⟪y, v⟫ : ℂ)).HasTemperateGrowth :=
    inner_coe_hasTemperateGrowth v
  set u := smulLeftCLM ℂ (fun y : V => (⟪y, v⟫ : ℂ)) (conjCLM f)
  let c : V → ℂ := fun y => (⟪y, v⟫ : ℂ)
  let d : V → ℂ := fun y => star (f y)
  have hc : HasFDerivAt c (Complex.ofRealCLM.comp (innerSL ℝ v)) x := by
    simpa [c, Function.comp_def, innerSL_apply_apply, real_inner_comm] using
      Complex.ofRealCLM.hasFDerivAt.comp x (innerSL ℝ v).hasFDerivAt
  have hd : HasFDerivAt d
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (⇑f) x)) x := by
    simpa [d, Function.comp_def, Complex.conjCLE_apply] using
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x (f.hasFDerivAt x)
  have hu : (u : V → ℂ) = c * d := by
    ext y
    rw [smulLeftCLM_apply_apply hg, conjCLM_apply, smul_eq_mul, Pi.mul_apply]
    simp only [c, d, Complex.star_def]
  rw [lineDerivOp_apply_eq_fderiv, hu, (hc.mul hd).fderiv, add_apply, smul_apply,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, Complex.ofRealCLM_apply, smul_eq_mul, smul_eq_mul]
  simp only [c, d, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    lineDerivOp_apply_eq_fderiv, real_inner_self_eq_norm_sq, Complex.star_def]
  rw [add_comm]
  congr 1
  rw [mul_comm]
  exact congrArg (fun t => t * (starRingEnd ℂ) (f x)) (Complex.ofReal_pow ‖v‖ 2)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- For a unit direction, the differentiated weight times `f` is the mass density plus the
conjugate of the uncertainty integrand. GAPS.md entry 2.4, Synopsis 2.4. -/
theorem lineDeriv_inner_mul_conj_mul_apply (f : 𝓢(V, ℂ)) {v : V} (hv : ‖v‖ = 1) (x : V) :
    ∂_{v} (smulLeftCLM ℂ (fun y : V => (⟪y, v⟫ : ℂ)) (conjCLM f)) x * f x =
      (‖f x‖ ^ 2 : ℂ) + conj ((⟪x, v⟫ : ℂ) * ∂_{v} f x * star (f x)) := by
  rw [lineDerivOp_inner_mul_conj_apply, hv]
  have hone : ((1 : ℝ) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, one_pow, Complex.ofReal_one]
  rw [hone, one_mul, add_mul]
  have hstar : star (f x) * f x = (‖f x‖ ^ 2 : ℂ) := by
    rw [Complex.star_def]
    exact RCLike.conj_mul (f x)
  have hconj : ((⟪x, v⟫ : ℂ) * star (∂_{v} f x)) * f x =
      conj ((⟪x, v⟫ : ℂ) * ∂_{v} f x * star (f x)) := by
    rw [Complex.star_def, (starRingEnd ℂ).map_mul, (starRingEnd ℂ).map_mul,
      Complex.conj_ofReal, RCLike.conj_conj, mul_assoc]
  rw [hstar, hconj]

/-- Twice the real part of the weighted derivative pairing is the negative `L²` mass.
GAPS.md entry 2.4, Synopsis 2.4. -/
theorem integral_inner_lineDeriv_add_conj (f : 𝓢(V, ℂ)) {v : V} (hv : ‖v‖ = 1) :
    (∫ x, (⟪x, v⟫ : ℂ) * ∂_{v} f x * star (f x)) +
        conj (∫ x, (⟪x, v⟫ : ℂ) * ∂_{v} f x * star (f x)) =
      -((∫ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
  have hg : (fun y : V => (⟪y, v⟫ : ℂ)).HasTemperateGrowth :=
    inner_coe_hasTemperateGrowth v
  set u := smulLeftCLM ℂ (fun y : V => (⟪y, v⟫ : ℂ)) (conjCLM f)
  set z : V → ℂ := fun x => (⟪x, v⟫ : ℂ) * ∂_{v} f x * star (f x)
  have hz : (fun x => u x * ∂_{v} f x) = z := by
    ext x
    rw [smulLeftCLM_apply_apply hg, conjCLM_apply, smul_eq_mul, mul_right_comm]
    simp only [z, Complex.star_def]
  have hzu : Integrable z volume := by
    rw [← hz]
    exact SchwartzMap.integrable_mul (μ := volume) u (∂_{v} f)
  have hmass : Integrable (fun x => (‖f x‖ ^ 2 : ℂ)) volume := by
    have hint := f.integrable_norm_pow_mul_norm_sq (μ := volume) 0
    simp only [pow_zero, one_mul] at hint
    refine (Complex.ofRealCLM.integrable_comp hint).congr (ae_of_all volume fun x => ?_)
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_pow]
  have hconj : Integrable (fun x => conj (z x)) volume :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hzu
  have hibp :=
    SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left (μ := volume) u f v
  have hpt : ∀ x, ∂_{v} u x * f x = (‖f x‖ ^ 2 : ℂ) + conj (z x) :=
    fun x => lineDeriv_inner_mul_conj_mul_apply f hv x
  have hEq : ∫ x, z x = -∫ x, (Complex.ofReal (‖f x‖ ^ 2) + conj (z x)) := by
    calc ∫ x, z x = ∫ x, u x * ∂_{v} f x := by
          rw [integral_congr_ae (ae_of_all volume fun x => (congrFun hz x).symm)]
      _ = -∫ x, ∂_{v} u x * f x := hibp
      _ = -∫ x, ((‖f x‖ ^ 2 : ℂ) + conj (z x)) := by
          rw [integral_congr_ae (ae_of_all volume hpt)]
      _ = -∫ x, (Complex.ofReal (‖f x‖ ^ 2) + conj (z x)) := by
          refine congrArg Neg.neg (integral_congr_ae (ae_of_all volume fun x => ?_))
          exact congrArg (· + conj (z x)) (Complex.ofReal_pow ‖f x‖ 2).symm
  have hmassInt : ∫ x, Complex.ofReal (‖f x‖ ^ 2) =
      Complex.ofReal (∫ x, ‖f x‖ ^ 2) := integral_ofReal
  have hmass' : Integrable (fun x => Complex.ofReal (‖f x‖ ^ 2)) volume := by
    refine hmass.congr (ae_of_all volume fun x =>
      (Complex.ofReal_pow ‖f x‖ 2).symm)
  rw [integral_add hmass' hconj, hmassInt, integral_conj] at hEq
  nth_rw 1 [hEq]
  rw [neg_add, add_assoc, neg_add_cancel, add_zero]

/-- Integration by parts on a unit line: the `L²` mass equals `-2` times the real part of the
weighted derivative pairing. GAPS.md entry 2.4, Synopsis 2.4. -/
theorem integral_norm_sq_eq_neg_two_re_inner_lineDeriv (f : 𝓢(V, ℂ)) {v : V}
    (hv : ‖v‖ = 1) :
    ∫ x, ‖f x‖ ^ 2 =
      -2 * (∫ x, (⟪x, v⟫ : ℂ) * ∂_{v} f x * star (f x)).re := by
  have hsum := integral_inner_lineDeriv_add_conj f hv
  rw [RCLike.add_conj] at hsum
  have hre : 2 * (∫ x, (⟪x, v⟫ : ℂ) * ∂_{v} f x * star (f x)).re =
      -(∫ x, ‖f x‖ ^ 2) := by
    apply Complex.ofReal_injective
    calc ↑(2 * (∫ x, (⟪x, v⟫ : ℂ) * ∂_{v} f x * star (f x)).re)
        = (2 : ℂ) * ↑((∫ x, (⟪x, v⟫ : ℂ) * ∂_{v} f x * star (f x)).re) := by
          rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
      _ = -((∫ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := hsum
      _ = ↑(-(∫ x, ‖f x‖ ^ 2)) := (Complex.ofReal_neg _).symm
  linarith

/-- The `L²` norm is the square root of the integral of the squared norm.
GAPS.md entry 2.4, Synopsis 2.4. -/
theorem norm_memLp_toLp_two (g : V → ℂ) (hg : MemLp g 2 (volume : Measure V)) :
    ‖hg.toLp g‖ = Real.sqrt (∫ x, ‖g x‖ ^ 2) := by
  rw [Lp.norm_def, eLpNorm_congr_ae hg.coeFn_toLp,
    hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal
      (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)]
  rw [ENNReal.toReal_ofNat, inv_eq_one_div]
  have hpow : ∫ x, ‖g x‖ ^ (2 : ℝ) = ∫ x, ‖g x‖ ^ 2 :=
    integral_congr_ae (ae_of_all volume fun x => Real.rpow_natCast _ _)
  rw [hpow]
  exact (Real.sqrt_eq_rpow _).symm

/-- `x ↦ ↑(|⟪x, v⟫| ‖f x‖)` lies in `L²`. GAPS.md entry 2.4, Synopsis 2.4. -/
theorem memLp_abs_inner_norm (f : 𝓢(V, ℂ)) (v : V) :
    MemLp (fun x => (|⟪x, v⟫| * ‖f x‖ : ℂ)) 2 (volume : Measure V) := by
  have hcont : Continuous fun x : V => |⟪v, x⟫| * ‖f x‖ :=
    ((innerSL ℝ v).continuous.abs).mul f.continuous.norm
  have hmeas : AEStronglyMeasurable (fun x => (|⟪x, v⟫| * ‖f x‖ : ℂ)) volume := by
    refine (Complex.ofRealCLM.continuous.comp hcont).aestronglyMeasurable.congr
      (ae_of_all volume fun x => ?_)
    rw [Function.comp_apply, real_inner_comm x v, Complex.ofRealCLM_apply,
      Complex.ofReal_mul]
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hdom := (f.integrable_norm_pow_mul_norm_sq (μ := volume) 2).const_mul (‖v‖ ^ 2)
  refine hdom.mono' (hmeas.norm.pow 2) (ae_of_all volume fun x => ?_)
  have hsq : ‖‖(|⟪x, v⟫| * ‖f x‖ : ℂ)‖ ^ 2‖ = ⟪x, v⟫ ^ 2 * ‖f x‖ ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (abs_nonneg _), abs_of_nonneg (norm_nonneg _), mul_pow, sq_abs]
  rw [hsq]
  have hinner : |⟪x, v⟫| ≤ ‖x‖ * ‖v‖ := by
    have hineq := norm_inner_le_norm (𝕜 := ℝ) x v
    rwa [Real.norm_eq_abs] at hineq
  have hsqle : ⟪x, v⟫ ^ 2 ≤ (‖x‖ * ‖v‖) ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact hinner
  calc ⟪x, v⟫ ^ 2 * ‖f x‖ ^ 2 ≤ (‖x‖ * ‖v‖) ^ 2 * ‖f x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hsqle (sq_nonneg _)
    _ = ‖v‖ ^ 2 * (‖x‖ ^ 2 * ‖f x‖ ^ 2) := by ring

/-- `x ↦ ↑‖∂_v f x‖` lies in `L²`. GAPS.md entry 2.4, Synopsis 2.4. -/
theorem memLp_lineDeriv_norm (f : 𝓢(V, ℂ)) (v : V) :
    MemLp (fun x => (‖∂_{v} f x‖ : ℂ)) 2 (volume : Measure V) := by
  have hmeas : AEStronglyMeasurable (fun x => (‖∂_{v} f x‖ : ℂ)) volume := by
    refine ((Complex.ofRealCLM.continuous.comp
      (∂_{v} f).continuous.norm).aestronglyMeasurable).congr
      (ae_of_all volume fun x => ?_)
    rw [Function.comp_apply, Complex.ofRealCLM_apply]
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hint := (∂_{v} f).integrable_norm_pow_mul_norm_sq (μ := volume) 0
  simp only [pow_zero, one_mul] at hint
  refine hint.congr (ae_of_all volume fun x => ?_)
  have hpt : ‖(‖∂_{v} f x‖ : ℂ)‖ ^ 2 = ‖∂_{v} f x‖ ^ 2 := by
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact hpt.symm

/-- The squared norm of `|⟪·, v⟫| ‖f‖` is the weighted mass along `v`.
GAPS.md entry 2.4, Synopsis 2.4. -/
theorem integral_norm_sq_abs_inner (f : 𝓢(V, ℂ)) (v : V) :
    ∫ x, ‖(|⟪x, v⟫| * ‖f x‖ : ℂ)‖ ^ 2 = ∫ x, ⟪x, v⟫ ^ 2 * ‖f x‖ ^ 2 := by
  refine integral_congr_ae (ae_of_all volume fun x => ?_)
  simp only [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (abs_nonneg _), abs_of_nonneg (norm_nonneg _), mul_pow, sq_abs]

/-- The squared norm of `↑‖∂_v f‖` is the squared norm of the derivative.
GAPS.md entry 2.4, Synopsis 2.4. -/
theorem integral_norm_sq_lineDeriv_norm (f : 𝓢(V, ℂ)) (v : V) :
    ∫ x, ‖(‖∂_{v} f x‖ : ℂ)‖ ^ 2 = ∫ x, ‖∂_{v} f x‖ ^ 2 := by
  refine integral_congr_ae (ae_of_all volume fun x => ?_)
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]

/-- Cauchy–Schwarz bounds the weighted derivative pairing by the two quadratic weights.
GAPS.md entry 2.4, Synopsis 2.4. -/
theorem norm_integral_inner_lineDeriv_le (f : 𝓢(V, ℂ)) (v : V) :
    ‖∫ x, (⟪x, v⟫ : ℂ) * ∂_{v} f x * star (f x)‖ ≤
      Real.sqrt (∫ x, ⟪x, v⟫ ^ 2 * ‖f x‖ ^ 2) *
        Real.sqrt (∫ x, ‖∂_{v} f x‖ ^ 2) := by
  let a : V → ℂ := fun x => (|⟪x, v⟫| * ‖f x‖ : ℂ)
  let b : V → ℂ := fun x => (‖∂_{v} f x‖ : ℂ)
  have ha : MemLp a 2 volume := memLp_abs_inner_norm f v
  have hb : MemLp b 2 volume := memLp_lineDeriv_norm f v
  have hcoe : ∫ x, (ha.toLp a : V → ℂ) x * (hb.toLp b : V → ℂ) x = ∫ x, a x * b x := by
    refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x hxa hxb
    rw [hxa, hxb]
  calc ‖∫ x, (⟪x, v⟫ : ℂ) * ∂_{v} f x * star (f x)‖
      ≤ ∫ x, ‖(⟪x, v⟫ : ℂ) * ∂_{v} f x * star (f x)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x, |⟪x, v⟫| * ‖f x‖ * ‖∂_{v} f x‖ := by
        refine integral_congr_ae (ae_of_all volume fun x => ?_)
        have hpt : ‖(⟪x, v⟫ : ℂ) * ∂_{v} f x * star (f x)‖ =
            |⟪x, v⟫| * ‖f x‖ * ‖∂_{v} f x‖ := by
          simp only [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
          rw [mul_right_comm |⟪x, v⟫| ‖∂_{v} f x‖ ‖f x‖]
        exact hpt
    _ = ‖∫ x, a x * b x‖ := by
        have hnn : 0 ≤ ∫ x, |⟪x, v⟫| * ‖f x‖ * ‖∂_{v} f x‖ :=
          integral_nonneg fun _ => mul_nonneg
            (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (norm_nonneg _)
        have hmul : ∀ x, a x * b x = Complex.ofReal
            (|⟪x, v⟫| * ‖f x‖ * ‖∂_{v} f x‖) := by
          intro x
          simp only [a, b, ← Complex.ofReal_mul]
        have hint := (integral_congr_ae (ae_of_all volume hmul)).trans
          (integral_ofReal (f := fun x => |⟪x, v⟫| * ‖f x‖ * ‖∂_{v} f x‖))
        rw [hint]
        exact (Complex.norm_of_nonneg hnn).symm
    _ = ‖∫ x, (ha.toLp a : V → ℂ) x * (hb.toLp b : V → ℂ) x‖ := by rw [hcoe]
    _ ≤ ‖ha.toLp a‖ * ‖hb.toLp b‖ := norm_integral_mul_le_Lp _ _
    _ = Real.sqrt (∫ x, ‖a x‖ ^ 2) * Real.sqrt (∫ x, ‖b x‖ ^ 2) := by
        rw [norm_memLp_toLp_two a ha, norm_memLp_toLp_two b hb]
    _ = Real.sqrt (∫ x, ⟪x, v⟫ ^ 2 * ‖f x‖ ^ 2) *
          Real.sqrt (∫ x, ‖∂_{v} f x‖ ^ 2) := by
        rw [integral_norm_sq_abs_inner f v, integral_norm_sq_lineDeriv_norm f v]

/-- Plancherel converts the `L²` norm of a line derivative into the quadratic frequency weight.
GAPS.md entry 2.4, Synopsis 2.4. -/
theorem integral_norm_sq_lineDerivOp_eq (f : 𝓢(V, ℂ)) (v : V) :
    ∫ x, ‖∂_{v} f x‖ ^ 2 =
      (2 * π) ^ 2 * ∫ ξ, ⟪ξ, v⟫ ^ 2 * ‖𝓕 f ξ‖ ^ 2 := by
  have hpt : ∀ ξ, ‖𝓕 (∂_{v} f) ξ‖ ^ 2 =
      (2 * π) ^ 2 * (⟪ξ, v⟫ ^ 2 * ‖𝓕 f ξ‖ ^ 2) := by
    intro ξ
    rw [fourier_lineDerivOp_apply, norm_smul]
    have hcoef : ‖(2 * π * Complex.I) * (⟪ξ, v⟫ : ℂ)‖ = 2 * π * |⟪ξ, v⟫| := by
      simp only [Complex.norm_mul, Complex.norm_I, Complex.norm_two, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le, mul_one]
    have hsq : (2 * π * |⟪ξ, v⟫|) ^ 2 = (2 * π) ^ 2 * ⟪ξ, v⟫ ^ 2 := by
      conv_lhs => rw [mul_pow, sq_abs]
    rw [hcoef]
    conv_lhs => rw [mul_pow]
    rw [hsq, mul_assoc]
  rw [← integral_norm_sq_fourier (∂_{v} f),
    integral_congr_ae (ae_of_all volume hpt), integral_const_mul]

/-- One-dimensional Heisenberg inequality in an unsquared form, for a unit direction.
GAPS.md entry 2.4, Synopsis 2.4. -/
theorem integral_norm_sq_le_mul_sqrt (f : 𝓢(V, ℂ)) {v : V} (hv : ‖v‖ = 1) :
    ∫ x, ‖f x‖ ^ 2 ≤ 4 * π * Real.sqrt (∫ x, ⟪x, v⟫ ^ 2 * ‖f x‖ ^ 2) *
      Real.sqrt (∫ ξ, ⟪ξ, v⟫ ^ 2 * ‖𝓕 f ξ‖ ^ 2) := by
  set mass : ℝ := ∫ x, ‖f x‖ ^ 2
  set Z : ℂ := ∫ x, (⟪x, v⟫ : ℂ) * ∂_{v} f x * star (f x)
  set derivSq : ℝ := ∫ x, ‖∂_{v} f x‖ ^ 2
  have hmass : mass = -2 * Z.re := integral_norm_sq_eq_neg_two_re_inner_lineDeriv f hv
  have hcs : ‖Z‖ ≤ Real.sqrt (∫ x, ⟪x, v⟫ ^ 2 * ‖f x‖ ^ 2) * Real.sqrt derivSq :=
    norm_integral_inner_lineDeriv_le f v
  have hpl : derivSq = (2 * π) ^ 2 * ∫ ξ, ⟪ξ, v⟫ ^ 2 * ‖𝓕 f ξ‖ ^ 2 :=
    integral_norm_sq_lineDerivOp_eq f v
  have hmass0 : 0 ≤ mass := integral_nonneg fun _ => sq_nonneg _
  calc mass = |mass| := (abs_of_nonneg hmass0).symm
    _ = |-2 * Z.re| := by rw [hmass]
    _ = 2 * |Z.re| := by rw [abs_mul, abs_neg, abs_of_pos two_pos]
    _ ≤ 2 * ‖Z‖ := by gcongr; exact RCLike.abs_re_le_norm Z
    _ ≤ 2 * (Real.sqrt (∫ x, ⟪x, v⟫ ^ 2 * ‖f x‖ ^ 2) * Real.sqrt derivSq) := by
        gcongr
    _ = 2 * Real.sqrt (∫ x, ⟪x, v⟫ ^ 2 * ‖f x‖ ^ 2) *
          Real.sqrt ((2 * π) ^ 2 * ∫ ξ, ⟪ξ, v⟫ ^ 2 * ‖𝓕 f ξ‖ ^ 2) := by
        rw [hpl, mul_assoc]
    _ = 2 * Real.sqrt (∫ x, ⟪x, v⟫ ^ 2 * ‖f x‖ ^ 2) *
          ((2 * π) * Real.sqrt (∫ ξ, ⟪ξ, v⟫ ^ 2 * ‖𝓕 f ξ‖ ^ 2)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 2 * π)]
    _ = 4 * π * Real.sqrt (∫ x, ⟪x, v⟫ ^ 2 * ‖f x‖ ^ 2) *
          Real.sqrt (∫ ξ, ⟪ξ, v⟫ ^ 2 * ‖𝓕 f ξ‖ ^ 2) := by ring

/-- An orthonormal expansion interchanges the sum of quadratic weights with `‖x‖ ^ 2`.
GAPS.md entry 2.4, Synopsis 2.4. -/
theorem integral_sum_sq_inner_mul (b : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V)
    {g : V → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x)
    (hint : Integrable (fun x => ‖x‖ ^ 2 * g x) volume) :
    ∑ i, ∫ x, ⟪x, b i⟫ ^ 2 * g x = ∫ x, ‖x‖ ^ 2 * g x := by
  have hpt : ∀ x, ∑ i, ⟪x, b i⟫ ^ 2 * g x = ‖x‖ ^ 2 * g x := by
    intro x
    rw [← Finset.sum_mul, b.sum_sq_inner_left]
  rw [← integral_finsetSum]
  · exact integral_congr_ae (ae_of_all volume hpt)
  · intro i _
    refine hint.mono' ?_ (ae_of_all volume fun x => ?_)
    · refine (((innerSL ℝ (b i)).continuous.pow 2).mul hg).aestronglyMeasurable.congr
        (ae_of_all volume fun x => ?_)
      rw [Pi.mul_apply, Pi.pow_apply, innerSL_apply_apply, real_inner_comm x (b i)]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hg0 x))]
    refine mul_le_mul_of_nonneg_right ?_ (hg0 x)
    rw [sq_le_sq, abs_of_nonneg (norm_nonneg _)]
    have hineq : ‖⟪x, b i⟫‖ ≤ ‖x‖ * ‖b i‖ :=
      norm_inner_le_norm (𝕜 := ℝ) x (b i)
    rw [b.orthonormal.norm_eq_one i, mul_one, Real.norm_eq_abs] at hineq
    exact hineq

/-- Summing the coordinate inequalities gives Heisenberg's inequality centred at the origin.
GAPS.md entry 2.4, Synopsis 2.4. -/
theorem sum_coord_integral_norm_sq_le [Nontrivial V] (f : 𝓢(V, ℂ)) :
    (finrank ℝ V : ℝ) * ∫ x, ‖f x‖ ^ 2 ≤ 4 * π *
      Real.sqrt (∫ x, ‖x‖ ^ 2 * ‖f x‖ ^ 2) *
      Real.sqrt (∫ ξ, ‖ξ‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2) := by
  let b := stdOrthonormalBasis ℝ V
  set n : ℕ := finrank ℝ V
  set mass : ℝ := ∫ x, ‖f x‖ ^ 2
  set A : ℝ := ∫ x, ‖x‖ ^ 2 * ‖f x‖ ^ 2
  set D : ℝ := ∫ ξ, ‖ξ‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2
  let Ai : Fin n → ℝ := fun i => ∫ x, ⟪x, b i⟫ ^ 2 * ‖f x‖ ^ 2
  let Di : Fin n → ℝ := fun i => ∫ ξ, ⟪ξ, b i⟫ ^ 2 * ‖𝓕 f ξ‖ ^ 2
  have hle : ∀ i, mass ≤ 4 * π * Real.sqrt (Ai i) * Real.sqrt (Di i) := by
    intro i
    simpa [Ai, Di, mass] using
      integral_norm_sq_le_mul_sqrt f (b.orthonormal.norm_eq_one i)
  have hAi : ∑ i, Ai i = A := by
    simpa [Ai, A] using integral_sum_sq_inner_mul b (f.continuous.norm.pow 2)
      (fun _ => sq_nonneg _) (f.integrable_norm_pow_mul_norm_sq (μ := volume) 2)
  have hDi : ∑ i, Di i = D := by
    simpa [Di, D] using integral_sum_sq_inner_mul b ((𝓕 f).continuous.norm.pow 2)
      (fun _ => sq_nonneg _)
      ((𝓕 f).integrable_norm_pow_mul_norm_sq (μ := volume) 2)
  have hcs : ∑ i, Real.sqrt (Ai i) * Real.sqrt (Di i) ≤
      Real.sqrt (∑ i, Ai i) * Real.sqrt (∑ i, Di i) :=
    Real.sum_sqrt_mul_sqrt_le Finset.univ
      (fun _ => integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun _ => integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  calc (n : ℝ) * mass = ∑ i : Fin n, mass := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ i, 4 * π * Real.sqrt (Ai i) * Real.sqrt (Di i) :=
        Finset.sum_le_sum fun i _ => hle i
    _ = 4 * π * ∑ i, Real.sqrt (Ai i) * Real.sqrt (Di i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => ?_
        ring
    _ ≤ 4 * π * (Real.sqrt (∑ i, Ai i) * Real.sqrt (∑ i, Di i)) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = 4 * π * Real.sqrt A * Real.sqrt D := by rw [hAi, hDi]; ring

/-- Heisenberg's inequality centred at the origin. GAPS.md entry 2.4, Synopsis 2.4. -/
theorem sq_integral_norm_sq_le_zero [Nontrivial V] (f : 𝓢(V, ℂ)) :
    (∫ x, ‖f x‖ ^ 2) ^ 2 ≤ (4 * π / finrank ℝ V) ^ 2 *
      (∫ x, ‖x‖ ^ 2 * ‖f x‖ ^ 2) * (∫ ξ, ‖ξ‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2) := by
  set n : ℕ := finrank ℝ V
  set mass : ℝ := ∫ x, ‖f x‖ ^ 2
  set A : ℝ := ∫ x, ‖x‖ ^ 2 * ‖f x‖ ^ 2
  set D : ℝ := ∫ ξ, ‖ξ‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hsum := sum_coord_integral_norm_sq_le f
  have hdiv : mass ≤ (4 * π / n) * Real.sqrt A * Real.sqrt D := by
    have hrewrite : (4 * π / n) * Real.sqrt A * Real.sqrt D =
        (4 * π * Real.sqrt A * Real.sqrt D) / n := by ring
    rw [hrewrite, le_div_iff₀ hn, mul_comm]
    simpa [n, mass, A, D] using hsum
  have hsq := pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) hdiv 2
  rw [mul_pow, mul_pow,
    Real.sq_sqrt (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)),
    Real.sq_sqrt (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hsq
  simpa [n, mass, A, D] using hsq

/-- Translation in space and modulation move the quadratic frequency weight.
GAPS.md entry 2.4, Synopsis 2.4. -/
theorem norm_fourier_translate_modulate (f : 𝓢(V, ℂ)) (y z ξ : V) :
    ‖𝓕 (smulLeftCLM ℂ (fun x : V => (𝐞 ⟪x, -z⟫ : ℂ)) (f.compSubConstCLM ℂ (-y))) ξ‖ =
      ‖𝓕 f (ξ + z)‖ := by
  have hchar := fourierChar_inner_hasTemperateGrowth (-z)
  set g := smulLeftCLM ℂ (fun x : V => (𝐞 ⟪x, -z⟫ : ℂ)) (f.compSubConstCLM ℂ (-y))
  have hg : (g : V → ℂ) = fun x => 𝐞 ⟪x, -z⟫ • f (x + y) := by
    ext x
    erw [smulLeftCLM_apply_apply hchar, compSubConstCLM_apply, sub_neg_eq_add,
      ← Circle.smul_def]
  rw [SchwartzMap.fourier_coe, hg, TauCeti.fourier_fourierChar_smul, sub_neg_eq_add]
  have htr : (fun x => f (x + y)) = fun x => (f.compSubConstCLM ℂ (-y) : V → ℂ) x := by
    ext x
    rw [compSubConstCLM_apply, sub_neg_eq_add]
  rw [htr, ← SchwartzMap.fourier_coe, SchwartzMap.fourier_compSubConstCLM_apply,
    Circle.norm_smul]

/-- Translation and modulation preserve the squared `L²` mass.
GAPS.md entry 2.4, Synopsis 2.4. -/
theorem integral_norm_sq_translate_modulate (f : 𝓢(V, ℂ)) (y z : V) :
    ∫ x, ‖smulLeftCLM ℂ (fun t : V => (𝐞 ⟪t, -z⟫ : ℂ))
        (f.compSubConstCLM ℂ (-y)) x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have hpt : ∀ x, ‖smulLeftCLM ℂ (fun t : V => (𝐞 ⟪t, -z⟫ : ℂ))
      (f.compSubConstCLM ℂ (-y)) x‖ = ‖f (x + y)‖ := by
    intro x
    erw [smulLeftCLM_apply_apply (fourierChar_inner_hasTemperateGrowth (-z)),
      compSubConstCLM_apply, sub_neg_eq_add, norm_smul, Circle.norm_coe, one_mul]
  rw [← integral_add_right_eq_self (fun u => ‖f u‖ ^ 2) y]
  refine integral_congr_ae (ae_of_all volume fun x => ?_)
  exact congrArg (fun t => t ^ 2) (hpt x)

/-- Translation and modulation move the spatial quadratic weight to `y`.
GAPS.md entry 2.4, Synopsis 2.4. -/
theorem integral_sq_norm_translate_modulate (f : 𝓢(V, ℂ)) (y z : V) :
    ∫ x, ‖x‖ ^ 2 * ‖smulLeftCLM ℂ (fun t : V => (𝐞 ⟪t, -z⟫ : ℂ))
        (f.compSubConstCLM ℂ (-y)) x‖ ^ 2 =
      ∫ x, ‖x - y‖ ^ 2 * ‖f x‖ ^ 2 := by
  have hpt : ∀ x, ‖x‖ ^ 2 * ‖smulLeftCLM ℂ (fun t : V => (𝐞 ⟪t, -z⟫ : ℂ))
      (f.compSubConstCLM ℂ (-y)) x‖ ^ 2 = ‖(x + y) - y‖ ^ 2 * ‖f (x + y)‖ ^ 2 := by
    intro x
    have hnorm : ‖smulLeftCLM ℂ (fun t : V => (𝐞 ⟪t, -z⟫ : ℂ))
        (f.compSubConstCLM ℂ (-y)) x‖ = ‖f (x + y)‖ := by
      erw [smulLeftCLM_apply_apply (fourierChar_inner_hasTemperateGrowth (-z)),
        compSubConstCLM_apply, sub_neg_eq_add, norm_smul, Circle.norm_coe, one_mul]
    have hshift : ‖x‖ = ‖(x + y) - y‖ := by rw [add_sub_cancel_right]
    rw [hshift, hnorm]
  rw [← integral_add_right_eq_self (fun u => ‖u - y‖ ^ 2 * ‖f u‖ ^ 2) y]
  exact integral_congr_ae (ae_of_all volume hpt)

/-- Translation and modulation move the frequency quadratic weight to `z`.
GAPS.md entry 2.4, Synopsis 2.4. -/
theorem integral_sq_freq_translate_modulate (f : 𝓢(V, ℂ)) (y z : V) :
    ∫ ξ, ‖ξ‖ ^ 2 * ‖𝓕 (smulLeftCLM ℂ (fun t : V => (𝐞 ⟪t, -z⟫ : ℂ))
        (f.compSubConstCLM ℂ (-y))) ξ‖ ^ 2 =
      ∫ ξ, ‖ξ - z‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2 := by
  have hpt : ∀ ξ, ‖ξ‖ ^ 2 * ‖𝓕 (smulLeftCLM ℂ (fun t : V => (𝐞 ⟪t, -z⟫ : ℂ))
      (f.compSubConstCLM ℂ (-y))) ξ‖ ^ 2 =
      ‖(ξ + z) - z‖ ^ 2 * ‖𝓕 f (ξ + z)‖ ^ 2 := by
    intro ξ
    have hshift : ‖ξ‖ = ‖(ξ + z) - z‖ := by rw [add_sub_cancel_right]
    rw [hshift, norm_fourier_translate_modulate]
  rw [← integral_add_right_eq_self (fun η => ‖η - z‖ ^ 2 * ‖𝓕 f η‖ ^ 2) z]
  exact integral_congr_ae (ae_of_all volume hpt)

/-- **Heisenberg's uncertainty principle** (Synopsis 2.4; `GAPS.md` entry 2.4): for
`f ∈ 𝓢(V)`, `n = dim V ≥ 1` and `y, z ∈ V`,
`‖f‖₂² ≤ (4π/n) (∫ ‖x - y‖² |f|²)^{1/2} (∫ ‖ξ - z‖² |𝓕 f|²)^{1/2}`, stated in squared form.
Grafakos, *Classical Fourier Analysis*, Exercise 2.2.13, p. 118; Stein–Shakarchi, *Fourier
Analysis*, Theorem 4.1, p. 158. -/
theorem sq_integral_norm_sq_le [Nontrivial V] (f : 𝓢(V, ℂ)) (y z : V) :
    (∫ x, ‖f x‖ ^ 2) ^ 2 ≤ (4 * π / finrank ℝ V) ^ 2 *
      (∫ x, ‖x - y‖ ^ 2 * ‖f x‖ ^ 2) * (∫ ξ, ‖ξ - z‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2) := by
  set g := smulLeftCLM ℂ (fun t : V => (𝐞 ⟪t, -z⟫ : ℂ)) (f.compSubConstCLM ℂ (-y))
  have hzero := sq_integral_norm_sq_le_zero g
  rw [← integral_norm_sq_translate_modulate f y z,
    ← integral_sq_norm_translate_modulate f y z,
    ← integral_sq_freq_translate_modulate f y z]
  exact hzero

/-- **The equality case of Heisenberg's inequality** (Synopsis 2.4; `GAPS.md` entry 2.4): for
nonzero `f ∈ 𝓢(ℝ)`, equality `‖f‖₂⁴ = 16π² ∫ x²|f|² ∫ ξ²|𝓕 f|²` holds iff `f` is a Gaussian
`A e^{-Bx²}` with `B > 0`. Stein–Shakarchi, *Fourier Analysis*, Theorem 4.1, p. 158. -/
theorem sq_integral_norm_sq_eq_iff (f : 𝓢(ℝ, ℂ)) (hf : f ≠ 0) :
    (∫ x, ‖f x‖ ^ 2) ^ 2 = (4 * π) ^ 2 *
        (∫ x, x ^ 2 * ‖f x‖ ^ 2) * (∫ ξ, ξ ^ 2 * ‖𝓕 f ξ‖ ^ 2) ↔
      ∃ (A : ℂ) (B : ℝ), 0 < B ∧ ∀ x, f x = A * Real.exp (-(B * x ^ 2)) := by
  sorry

end Heisenberg

/-! ### Compact support -/

section Entire

variable {ι : Type*} [Fintype ι]

open Metric
open scoped RealInnerProductSpace

/-- The complex linear phase `ζ ↦ -2πi ∑ i, ζ i * x i`.
GAPS.md entry 2.7, Synopsis 2.7. -/
def fourierPhaseCLM (x : EuclideanSpace ℝ ι) : (ι → ℂ) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ζ => -(2 * π * Complex.I) * ∑ i, ζ i * (x i : ℂ)
      map_add' := fun ζ η => by
        simp only [Pi.add_apply]
        have hsum : ∑ i, (ζ i + η i) * (x i : ℂ) =
            ∑ i, ζ i * (x i : ℂ) + ∑ i, η i * (x i : ℂ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => add_mul _ _ _
        rw [hsum, mul_add]
      map_smul' := fun c ζ => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hsum : ∑ i, (c * ζ i) * (x i : ℂ) = c * ∑ i, ζ i * (x i : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
        rw [hsum, mul_left_comm] }

/-- Evaluation of the Fourier phase. GAPS.md entry 2.7, Synopsis 2.7. -/
theorem fourierPhaseCLM_apply (x : EuclideanSpace ℝ ι) (ζ : ι → ℂ) :
    fourierPhaseCLM x ζ = -(2 * π * Complex.I) * ∑ i, ζ i * (x i : ℂ) := by
  simp only [fourierPhaseCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]

/-- The phase is bounded by the Euclidean norm of the base point.
GAPS.md entry 2.7, Synopsis 2.7. -/
theorem norm_fourierPhaseCLM_le (x : EuclideanSpace ℝ ι) :
    ‖fourierPhaseCLM x‖ ≤ 2 * π * Fintype.card ι * ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ζ => ?_
  rw [fourierPhaseCLM_apply, norm_mul]
  have hcoef : ‖-(2 * π * Complex.I)‖ = 2 * π := by
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_two,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le]
  rw [hcoef]
  have hsum : ‖∑ i, ζ i * (x i : ℂ)‖ ≤ Fintype.card ι * (‖ζ‖ * ‖x‖) := by
    calc ‖∑ i, ζ i * (x i : ℂ)‖
        ≤ ∑ i, ‖ζ i * (x i : ℂ)‖ := norm_sum_le _ _
      _ = ∑ i, ‖ζ i‖ * ‖(x i : ℂ)‖ := by
          simp only [Complex.norm_mul]
      _ ≤ ∑ i, ‖ζ‖ * ‖x‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Complex.norm_real]
          exact mul_le_mul (norm_le_pi_norm ζ i) (PiLp.norm_apply_le x i)
            (norm_nonneg _) (norm_nonneg _)
      _ = Fintype.card ι * (‖ζ‖ * ‖x‖) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hmul : (2 * π) * (Fintype.card ι * (‖ζ‖ * ‖x‖)) =
      2 * π * Fintype.card ι * ‖x‖ * ‖ζ‖ := by ring
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (le_of_eq hmul)

/-- The real part of the phase grows at most linearly in `‖ζ‖` and `‖x‖`.
GAPS.md entry 2.7, Synopsis 2.7. -/
theorem re_fourierPhase_le (x : EuclideanSpace ℝ ι) (ζ : ι → ℂ) :
    (fourierPhaseCLM x ζ).re ≤ 2 * π * Fintype.card ι * ‖ζ‖ * ‖x‖ := by
  calc (fourierPhaseCLM x ζ).re
      ≤ ‖fourierPhaseCLM x ζ‖ :=
        (le_abs_self _).trans (Complex.abs_re_le_norm _)
    _ ≤ ‖fourierPhaseCLM x‖ * ‖ζ‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (2 * π * Fintype.card ι * ‖x‖) * ‖ζ‖ :=
        mul_le_mul_of_nonneg_right (norm_fourierPhaseCLM_le x) (norm_nonneg _)
    _ = 2 * π * Fintype.card ι * ‖ζ‖ * ‖x‖ := by
        rw [mul_right_comm (2 * π * Fintype.card ι) ‖x‖ ‖ζ‖]

/-- Exponentiating the phase is continuous in the real base point.
GAPS.md entry 2.7, Synopsis 2.7. -/
theorem continuous_exp_fourierPhase (ζ : ι → ℂ) :
    Continuous fun x : EuclideanSpace ℝ ι => Complex.exp (fourierPhaseCLM x ζ) := by
  have hlin : Continuous fun x : EuclideanSpace ℝ ι =>
      -(2 * π * Complex.I) * ∑ i, ζ i * (x i : ℂ) :=
    continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
      continuous_const.mul (Complex.ofRealCLM.continuous.comp
        (PiLp.continuous_apply (2 : ℝ≥0∞) (fun _ : ι => ℝ) i)))
  refine (Complex.continuous_exp.comp hlin).congr fun x => ?_
  rw [Function.comp_apply, fourierPhaseCLM_apply]

/-- The Fourier–Laplace integral `∫ exp(-2πi ∑ ζ i x i) f x`.
GAPS.md entry 2.7, Synopsis 2.7. -/
def fourierLaplace (f : EuclideanSpace ℝ ι → ℂ) (ζ : ι → ℂ) : ℂ :=
  ∫ x, Complex.exp (fourierPhaseCLM x ζ) * f x

/-- On the real slice, the Fourier–Laplace integral is the Fourier transform.
GAPS.md entry 2.7, Synopsis 2.7. -/
theorem fourierLaplace_apply_coe (f : EuclideanSpace ℝ ι → ℂ)
    (ξ : EuclideanSpace ℝ ι) :
    fourierLaplace f (fun i => (ξ i : ℂ)) = 𝓕 f ξ := by
  rw [fourierLaplace, Real.fourier_eq']
  refine integral_congr_ae (ae_of_all volume fun x => ?_)
  have hmul : Complex.exp (fourierPhaseCLM x (fun i => (ξ i : ℂ))) * f x =
      Complex.exp (↑(-2 * π * ⟪x, ξ⟫) * Complex.I) * f x := by
    congr 1
    rw [fourierPhaseCLM_apply]
    have hsum : ∑ i, (ξ i : ℂ) * (x i : ℂ) = (⟪x, ξ⟫ : ℂ) := by
      rw [PiLp.inner_apply]
      exact (Finset.sum_congr rfl fun i _ =>
        (Complex.ofReal_mul (ξ i) (x i)).symm.trans
          (congrArg Complex.ofReal
            ((mul_comm (ξ i) (x i)).trans
              (Real.inner_apply (x i) (ξ i)).symm))).trans
        (Complex.ofReal_sum _ _).symm
    rw [hsum]
    congr 1
    push_cast
    ring
  exact hmul.trans (smul_eq_mul _ _).symm

/-- The Fourier–Laplace integrand is almost strongly measurable.
GAPS.md entry 2.7, Synopsis 2.7. -/
theorem aestronglyMeasurable_fourierIntegrand {f : EuclideanSpace ℝ ι → ℂ}
    (hf : AEStronglyMeasurable f volume) (ζ : ι → ℂ) :
    AEStronglyMeasurable (fun x => Complex.exp (fourierPhaseCLM x ζ) * f x) volume :=
  (continuous_exp_fourierPhase ζ).aestronglyMeasurable.mul hf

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

/-- **`f` and `𝓕 f` cannot both have compact support** (Synopsis 2.7(b); `GAPS.md` entry 2.7):
if `f ∈ L¹(V; E)` and both `f` and `𝓕 f` have compact support, then `f = 0` almost everywhere.
Stein–Shakarchi, *Fourier Analysis*, Exercise 21, pp. 167–168. -/
theorem ae_eq_zero_of_hasCompactSupport_fourier {V E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : V → E} (hf : Integrable f)
    (hc : HasCompactSupport f) (hc' : HasCompactSupport (𝓕 f)) : f =ᵐ[volume] 0 := by
  sorry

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

/-! ### The sampling theorem -/

open scoped RealInnerProductSpace

/-- Quadratic decay ensures both integrability and square integrability.
Synopsis 2.11, GAPS.md entry 2.11. Stein–Shakarchi, Exercise 20, p. 167. -/
private theorem sampling_integrable {f : ℝ → ℂ} (hc : Continuous f) {A : ℝ}
    (hA : ∀ x, ‖f x‖ ≤ A * (1 + x ^ 2)⁻¹) : Integrable f ∧ MemLp f 2 := by
  have hd : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) := by
    have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume)
      (r := 2) (by simp)
    norm_num [Real.norm_eq_abs, Real.rpow_neg_one] at h
    exact h
  have h1 := (hd.const_mul A).mono' hc.aestronglyMeasurable (ae_of_all _ hA)
  refine ⟨h1, (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr ?_⟩
  refine (h1.norm.const_mul A).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  have ha : 0 ≤ A := by simpa using (norm_nonneg _).trans (hA 0)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right ((hA x).trans (mul_le_of_le_one_right ha
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))))) (norm_nonneg _)

/-- A continuous transform supported on the sampling interval belongs to L¹ and L².
Synopsis 2.11, GAPS.md entry 2.11. Stein–Shakarchi, Exercise 20, p. 167. -/
private theorem sampling_fourier {f : ℝ → ℂ} (hf : Integrable f)
    (hs : ∀ ξ, 1 / 2 < |ξ| → 𝓕 f ξ = 0) : Integrable (𝓕 f) ∧ MemLp (𝓕 f) 2 := by
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous (e := 𝐞) (μ := (volume : Measure ℝ))
      (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner hf
  have hk : HasCompactSupport (𝓕 f) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2))
      fun x hx => abs_le.mp (le_of_not_gt fun h => hx (hs x h))
  exact ⟨hc.integrable_of_hasCompactSupport hk, hc.memLp_of_hasCompactSupport hk⟩

/-- Fourier inversion reduces to the frequency interval of length one.
Synopsis 2.11, GAPS.md entry 2.11. Stein–Shakarchi, Exercise 20, p. 167. -/
private theorem sampling_integral {f : ℝ → ℂ} (hc : Continuous f) (hf : Integrable f)
    (hs : ∀ ξ, 1 / 2 < |ξ| → 𝓕 f ξ = 0) (x : ℝ) :
    (∫ ξ in -(1 / 2 : ℝ)..1 / 2, Complex.exp (2 * π * Complex.I * x * ξ) * 𝓕 f ξ) = f x := by
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero, ← congrFun
      (hc.fourierInv_fourier_eq hf (sampling_fourier hf hs).1) x,
    Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  · refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only
    rw [smul_eq_mul]
    push_cast
    ring_nf
  · intro ξ hξ
    rw [hs ξ (lt_of_not_ge (mt abs_le.mp hξ)), mul_zero]

/-- Explicit Fourier coefficients on the frequency interval of length one.
Synopsis 2.11, GAPS.md entry 2.11. Stein–Shakarchi, Exercise 20, p. 167. -/
private theorem sampling_coeff (g : ℝ → ℂ) (n : ℤ) :
    fourierCoeffOn (by norm_num : -(1 / 2 : ℝ) < 1 / 2) g n =
      ∫ ξ in -(1 / 2 : ℝ)..1 / 2, Complex.exp (2 * π * Complex.I * (-n) * ξ) * g ξ := by
  rw [fourierCoeffOn_eq_integral, show (1 / 2 : ℝ) - -(1 / 2) = 1 by norm_num,
    div_one, one_smul]
  refine intervalIntegral.integral_congr fun ξ _ => ?_
  rw [fourier_coe_apply, Complex.ofReal_one, div_one, Int.cast_neg, smul_eq_mul]

/-- **The sampling theorem** (Synopsis 2.11; `GAPS.md` entry 2.11): if `f : ℝ → ℂ` is continuous,
`|f(x)| ≤ A (1 + x²)⁻¹`, and `𝓕 f(ξ) = 0` for `|ξ| > 1 / 2`, then
`f(x) = ∑_{n ∈ ℤ} f(n) sinc(π(x - n))` for every `x`, the series converging absolutely.
Stein–Shakarchi, *Fourier Analysis*, Exercise 20, p. 167. -/
theorem hasSum_sinc_sampling {f : ℝ → ℂ} (hc : Continuous f) {A : ℝ}
    (hA : ∀ x, ‖f x‖ ≤ A * (1 + x ^ 2)⁻¹) (hs : ∀ ξ, 1 / 2 < |ξ| → 𝓕 f ξ = 0) (x : ℝ) :
    HasSum (fun n : ℤ => f n * Real.sinc (π * (x - n))) (f x) := by
  have hf := (sampling_integrable hc hA).1
  let g (ξ : ℝ) := Complex.exp (2 * π * Complex.I * x * ξ)
  let a := -(1 / 2 : ℝ)
  have ha : a + 1 = 1 / 2 := by norm_num [a]
  have hg : MemLp g 2 (volume.restrict (Ioc a (a + 1))) := by
    refine MemLp.of_bound (by unfold g; fun_prop) 1 (ae_of_all _ fun ξ => ?_)
    simp [g, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hF := (sampling_fourier hf hs).2.restrict (Ioc a (a + 1))
  -- TauCeti gives the coefficient of order zero of the product on the circle.
  have h := hF.memLp_liftIoc.haarAddCircle.hasSum_fourierCoeff_mul
    hg.memLp_liftIoc.haarAddCircle 0
  have hprod : AddCircle.liftIoc 1 a (𝓕 f) * AddCircle.liftIoc 1 a g =
      AddCircle.liftIoc 1 a (𝓕 f * g) := rfl
  rw [hprod] at h
  simp only [fourierCoeff_liftIoc_eq, ha, zero_sub, a, sampling_coeff] at h
  have h0 : (∫ ξ in -(1 / 2 : ℝ)..1 / 2,
      Complex.exp (2 * π * Complex.I * (-(↑(0 : ℤ)) : ℂ) * ξ) * (𝓕 f * g) ξ) = f x := by
    simpa [g, mul_comm] using sampling_integral hc hf hs x
  rw [h0] at h
  refine ((Equiv.neg ℤ).hasSum_iff.mpr h).congr_fun fun n => ?_
  simp only [Function.comp_apply, Equiv.neg_apply, Int.cast_neg, Complex.ofReal_neg, neg_neg,
    ← Complex.ofReal_intCast]
  rw [sampling_integral hc hf hs]
  congr 1
  have hi := fourier_indicator_Icc_symm (a := 1 / 2) (by norm_num) (-(x - n))
  rw [Real.fourier_real_eq_integral_exp_smul] at hi
  simp_rw [← Set.indicator_smul] at hi
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)] at hi
  norm_num [show ∀ y : ℝ, 2 * π * (1 / 2) * y = π * y by intro; ring] at hi
  rw [← neg_sub x (n : ℝ), mul_neg, Real.sinc_neg] at hi
  rw [← hi]
  refine intervalIntegral.integral_congr fun ξ _ => ?_
  unfold g
  rw [← Complex.exp_add]
  push_cast
  ring_nf

/-- **Parseval's identity for the samples** (Synopsis 2.11; `GAPS.md` entry 2.11): under the
hypotheses of `SFIT.Fourier.hasSum_sinc_sampling`, `∫ |f|² = ∑_{n ∈ ℤ} |f(n)|²`.
Stein–Shakarchi, *Fourier Analysis*, Exercise 20, p. 167. -/
theorem hasSum_norm_sq_sampling {f : ℝ → ℂ} (hc : Continuous f) {A : ℝ}
    (hA : ∀ x, ‖f x‖ ≤ A * (1 + x ^ 2)⁻¹) (hs : ∀ ξ, 1 / 2 < |ξ| → 𝓕 f ξ = 0) :
    HasSum (fun n : ℤ => ‖f n‖ ^ 2) (∫ x, ‖f x‖ ^ 2) := by
  obtain ⟨hf, h2⟩ := sampling_integrable hc hA
  have h := hasSum_sq_fourierCoeffOn (by norm_num : -(1 / 2 : ℝ) < 1 / 2)
    ((sampling_fourier hf hs).2.restrict _)
  rw [show (1 / 2 : ℝ) - -(1 / 2) = 1 by norm_num, inv_one, one_smul,
    intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero] at h
  · have hh := Lp.inner_fourier_eq (h2.toLp f) (h2.toLp f)
    rw [L2.inner_def, L2.inner_def] at hh
    simp_rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at hh
    simp_rw [← Complex.ofReal_pow, integral_complex_ofReal,
      Complex.ofReal_inj] at hh
    have he : (∫ x, ‖𝓕 f x‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
      refine Eq.trans (integral_congr_ae ?_) (hh.trans (integral_congr_ae ?_))
      · filter_upwards [fourier_ae_eq_coe_fourierLp (memLp_one_iff_integrable.mpr hf) h2]
          with x hx using by rw [hx]
      · filter_upwards [h2.coeFn_toLp] with x hx using by rw [hx]
    rw [he] at h
    refine ((Equiv.neg ℤ).hasSum_iff.mpr h).congr_fun fun n => ?_
    simp only [Function.comp_apply, Equiv.neg_apply, sampling_coeff, Int.cast_neg,
      Complex.ofReal_neg, neg_neg, ← Complex.ofReal_intCast]
    rw [sampling_integral hc hf hs]
  · intro ξ hξ
    rw [hs ξ (lt_of_not_ge (mt abs_le.mp hξ)), norm_zero, zero_pow (by decide)]

/-- **Oversampling** (Synopsis 2.11; `GAPS.md` entry 2.11): under the hypotheses of
`SFIT.Fourier.hasSum_sinc_sampling` and for `c > 1`,
`f(x) = ∑_{n ∈ ℤ} c⁻¹ f(n/c) K_c(x - n/c)` with the oversampling kernel
`K_c(y) = (cos πy - cos πcy)/(π²(c - 1)y²)` (`SFIT.Fourier.oversamplingKernel`).
Stein–Shakarchi, *Fourier Analysis*, Exercise 20, p. 167. -/
theorem hasSum_oversampling {f : ℝ → ℂ} (hc : Continuous f) {A : ℝ}
    (hA : ∀ x, ‖f x‖ ≤ A * (1 + x ^ 2)⁻¹) (hs : ∀ ξ, 1 / 2 < |ξ| → 𝓕 f ξ = 0)
    {c : ℝ} (hc1 : 1 < c) (x : ℝ) :
    HasSum (fun n : ℤ => c⁻¹ * f (n / c) * oversamplingKernel c (x - n / c)) (f x) := by
  sorry

end SFIT.Fourier
