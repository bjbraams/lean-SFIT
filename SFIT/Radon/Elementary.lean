/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Radon.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Data.Nat.Choose.Multinomial

import SFIT.Radon.Explicit
import SFIT.Fourier.L1
import DLMFMathlib.Analysis.Fourier.L1Uniqueness
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Elementary properties of the Radon transform and the projection-slice theorem

The convolution and uniqueness proofs use lean-DLMF's almost-everywhere uniqueness on L¹
(`DLMFMathlib.Analysis.Fourier.L1Uniqueness`) with Mathlib's Fourier convolution rule.

For `f ∈ L¹(E)` and a unit vector `θ`:

* `integrable_radonTransform`: slicing, `∫ ‖R f (θ, ·)‖ ≤ ‖f‖₁` and `∫ R f (θ, p) dp = ∫ f`
  (GAPS entry 14.1(i));
* `radonTransform_neg` (in the foundational layer): `R f (-θ, -p) = R f (θ, p)` (14.1(ii));
* `radonTransform_comp_add`: translation, `R [f (· + t)] (θ, p) = R f (θ, p + ⟪t, θ⟫)`
  (14.1(iii));
* `radonTransform_fderiv`, `radonTransform_laplacian`: derivatives of Schwartz functions
  (14.1(iv)), proved by differentiation under the integral on `θ^⊥`;
* `integral_smul_radonTransform`: `∫ g(p) R f (θ, p) dp = ∫ g(⟪x, θ⟫) f(x) dx` (14.1(v));
* `exists_isHomogeneous_integral_radonTransform`: moments are homogeneous polynomials
  (14.1(vi));
* `fourier_radonTransform`: the projection-slice theorem `𝓕 [R f (θ, ·)] (σ) = 𝓕 f (σ θ)`
  (GAPS entry 14.2(i));
* `ae_radonTransform_eq_fourierInv`: inversion along a line (14.2(ii));
* `radonTransform_convolution`: convolution (14.2(iii));
* `ae_eq_zero_of_radonTransform`: uniqueness (14.2(iv)). The hypothesis
  `0 < finrank` excludes the zero-dimensional counterexample.

Synopsis 14.1 and 14.2; GAPS entries 14.1 and 14.2. Rubin, (4.1.2)–(4.1.11), pp. 121–124, and
Theorem 4.39 and Corollary 4.40, p. 151; Helgason, (1)–(5), pp. 3–4, Lemma 2.1, p. 3, and
Lemma 2.3, p. 5; Natterer, §II.1, p. 9, Theorems 1.1, p. 11, and 1.2, p. 13.
-/

public noncomputable section

open MeasureTheory Set LineDeriv
open scoped RealInnerProductSpace FourierTransform SchwartzMap LineDeriv

namespace SFIT.Radon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Slicing: for `f ∈ L¹(E)` and unit `θ`, the slices `y ↦ f (p θ + y)` are integrable for
almost every `p`, `R f (θ, ·) ∈ L¹(ℝ)` with `∫ ‖R f (θ, p)‖ dp ≤ ∫ ‖f‖`, and
`∫ R f (θ, p) dp = ∫ f`. Synopsis 14.1; GAPS entry 14.1(i); Rubin, (4.1.3), p. 121; Natterer,
§II.1, p. 9 and p. 16. -/
theorem integrable_radonTransform {f : E → F} (hf : Integrable f) {θ : E} (hθ : ‖θ‖ = 1) :
    (∀ᵐ p : ℝ, Integrable (fun y ↦ f (p • θ + y)) (hyperplaneMeasure θ)) ∧
      Integrable (radonTransform f θ) ∧
      ∫ p, ‖radonTransform f θ p‖ ≤ ∫ x, ‖f x‖ ∧
      ∫ p, radonTransform f θ p = ∫ x, f x :=
  ⟨(integrable_radonTransform_and_integral_eq hf hθ).1,
    (integrable_radonTransform_and_integral_eq hf hθ).2.1,
    integral_norm_radonTransform_le hf hθ, (integrable_radonTransform_and_integral_eq hf hθ).2.2⟩

/-- Translation: for unit `θ` and `t ∈ E`, `R [f (· + t)] (θ, p) = R f (θ, p + ⟪t, θ⟫)`, for every
`f` and `p`. Synopsis 14.1; GAPS entry 14.1(iii); Rubin, (4.1.6), p. 122. -/
theorem radonTransform_comp_add (f : E → F) {θ : E} (hθ : ‖θ‖ = 1) (t : E) (p : ℝ) :
    radonTransform (fun x ↦ f (x + t)) θ p = radonTransform f θ (p + ⟪t, θ⟫) := by
  have hmem : t - ⟪t, θ⟫ • θ ∈ (ℝ ∙ θ)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hθ, real_inner_comm]
    ring
  simp only [radonTransform_eq_integral_subtype]
  rw [← integral_add_right_eq_self (fun y : (ℝ ∙ θ)ᗮ ↦ f ((p + ⟪t, θ⟫) • θ + y)) ⟨_, hmem⟩]
  congr 1
  funext y
  congr 1
  simp only [Submodule.coe_add, add_smul]
  abel

/-- Pairing with a function of the height: for unit `θ`, `g : ℝ → ℂ` and `f` such that
`x ↦ g (⟪x, θ⟫) • f x` is integrable, `∫ g(p) R f (θ, p) dp = ∫ g(⟪x, θ⟫) f(x) dx`.
Synopsis 14.1; GAPS entry 14.1(v); Rubin, (4.1.8), p. 123. -/
theorem integral_smul_radonTransform {f : E → F} {g : ℝ → ℂ} {θ : E} (hθ : ‖θ‖ = 1)
    (hfg : Integrable fun x ↦ g ⟪x, θ⟫ • f x) :
    ∫ p, g p • radonTransform f θ p = ∫ x, g ⟪x, θ⟫ • f x := by
  rw [← (integrable_radonTransform_and_integral_eq hfg hθ).2.2]
  congr 1
  funext p
  simp only [radonTransform_eq_integral_subtype]
  rw [← integral_smul]
  congr 1
  funext y
  rw [inner_smul_add_of_mem_orthogonal hθ p y.2]

/-- The projection-slice theorem: for `f ∈ L¹(E)`, unit `θ` and every `σ`, the one-dimensional
Fourier transform of `p ↦ R f (θ, p)` at `σ` is `𝓕 f (σ θ)`. Synopsis 14.2; GAPS entry 14.2(i);
Rubin, Theorem 4.39, p. 151; Natterer, Theorem 1.1, p. 11. -/
theorem fourier_radonTransform {f : E → F} (hf : Integrable f) {θ : E}
    (hθ : ‖θ‖ = 1) (σ : ℝ) :
    𝓕 (radonTransform f θ) σ = 𝓕 f (σ • θ) := by
  have hc : Continuous fun x : E ↦ ((Real.fourierChar (-(⟪x, θ⟫ * σ)) : Circle) : ℂ) := by
    fun_prop
  have hint : Integrable fun x : E ↦ ((Real.fourierChar (-(⟪x, θ⟫ * σ)) : Circle) : ℂ) • f x :=
    hf.norm.mono' (hc.aestronglyMeasurable.smul hf.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by simp [norm_smul])
  rw [Real.fourier_real_eq, Real.fourier_eq]
  simp only [Circle.smul_def]
  rw [integral_smul_radonTransform (g := fun p ↦ ((Real.fourierChar (-(p * σ)) : Circle) : ℂ))
    hθ hint]
  congr 1
  funext x
  rw [real_inner_smul_right, mul_comm σ]

/-- Integrable majorant for Schwartz slices of `θ^⊥`. GAPS and Synopsis 14.1. -/
def sliceDecayConst (f : 𝓢(E, ℂ)) (θ : E) : ℝ :=
  let k := Module.finrank ℝ (ℝ ∙ θ)ᗮ + 1
  2 ^ k * (Finset.Iic (k, 1)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) f

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A Schwartz derivative decays on the slice `q θ + y` by `sliceDecayConst`. GAPS entry 14.1.
Synopsis 14.1. -/
lemma slice_decay (f : 𝓢(E, ℂ)) {θ : E} (hθ : ‖θ‖ = 1) (q : ℝ) (y : (ℝ ∙ θ)ᗮ) (n : ℕ)
    (hn : n ≤ 1) :
    ‖iteratedFDeriv ℝ n f (q • θ + (y : E))‖ ≤ sliceDecayConst f θ *
      (1 + ‖y‖) ^ (-(Module.finrank ℝ (ℝ ∙ θ)ᗮ + 1 : ℝ)) := by
  let K := (ℝ ∙ θ)ᗮ
  let k : ℕ := Module.finrank ℝ K + 1
  let z : E := q • θ + y
  let C : ℝ := 2 ^ k * (Finset.Iic (k, 1)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) f
  have hC : sliceDecayConst f θ = C := by
    simp [sliceDecayConst, K, k, C]
  have hsemi := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 1))
    le_rfl hn f z
  have hsq : ‖(y : E)‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [norm_smul_add_sq_of_mem_orthogonal hθ q y.2, Submodule.norm_coe]
    exact le_add_of_nonneg_left (sq_nonneg q)
  have hyz : ‖(y : E)‖ ≤ ‖z‖ := by
    have habs : |‖(y : E)‖| ≤ |‖z‖| := (sq_le_sq).mp hsq
    simpa [abs_of_nonneg (norm_nonneg _)] using habs
  have hbase : 1 + ‖y‖ ≤ 1 + ‖z‖ := by
    rw [← Submodule.norm_coe]
    linarith
  have hpos : 0 < (1 + ‖z‖) ^ k := by positivity
  rw [mul_comm] at hsemi
  have hdiv : ‖iteratedFDeriv ℝ n f z‖ ≤ C * (1 + ‖z‖) ^ (-(k : ℝ)) := by
    have hle : ‖iteratedFDeriv ℝ n f z‖ ≤ C / (1 + ‖z‖) ^ k := (le_div_iff₀ hpos).mpr hsemi
    rw [div_eq_mul_inv, ← Real.rpow_natCast,
      ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + ‖z‖)] at hle
    exact hle
  have hpow : (1 + ‖z‖) ^ (-(k : ℝ)) ≤ (1 + ‖y‖) ^ (-(k : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hbase (neg_nonpos.mpr (Nat.cast_nonneg _))
  have hC0 : 0 ≤ C := by
    unfold C
    positivity
  rw [hC]
  have hle := hdiv.trans (mul_le_mul_of_nonneg_left hpow hC0)
  have hkcast : (k : ℝ) = Module.finrank ℝ (ℝ ∙ θ)ᗮ + 1 := by
    have hk' : k = Module.finrank ℝ K + 1 := rfl
    have hK : K = (ℝ ∙ θ)ᗮ := rfl
    rw [hk', hK, Nat.cast_add, Nat.cast_one]
  rw [hkcast] at hle
  exact hle

/-- The slice of a Schwartz function is integrable on `θ^⊥`. GAPS and Synopsis 14.1. -/
lemma integrable_slice (f : 𝓢(E, ℂ)) {θ : E} (hθ : ‖θ‖ = 1) (p : ℝ) :
    Integrable (fun y : (ℝ ∙ θ)ᗮ ↦ f (p • θ + y)) := by
  set K := (ℝ ∙ θ)ᗮ
  set k : ℕ := Module.finrank ℝ K + 1
  have hk : (Module.finrank ℝ K : ℝ) < (k : ℝ) := by
    exact_mod_cast Nat.lt_add_one (Module.finrank ℝ K)
  refine Integrable.mono'
      (g := fun y : K ↦ sliceDecayConst f θ * (1 + ‖y‖) ^ (-(k : ℝ)))
      ((integrable_one_add_norm (E := K) hk).const_mul (sliceDecayConst f θ)) ?_ ?_
  · fun_prop
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    simpa [norm_iteratedFDeriv_zero, k] using slice_decay f hθ p y 0 (Nat.zero_le _)

/-- The slice of a Schwartz derivative is integrable on `θ^⊥`. GAPS and Synopsis 14.1. -/
lemma integrable_slice_fderiv (f : 𝓢(E, ℂ)) {θ : E} (hθ : ‖θ‖ = 1) (p : ℝ) (v : E) :
    Integrable (fun y : (ℝ ∙ θ)ᗮ ↦ fderiv ℝ f (p • θ + y) v) := by
  set K := (ℝ ∙ θ)ᗮ
  set k : ℕ := Module.finrank ℝ K + 1
  have hk : (Module.finrank ℝ K : ℝ) < (k : ℝ) := by
    exact_mod_cast Nat.lt_add_one (Module.finrank ℝ K)
  refine Integrable.mono'
      (g := fun y : K ↦ ‖v‖ * sliceDecayConst f θ * (1 + ‖y‖) ^ (-(k : ℝ)))
      ((integrable_one_add_norm (E := K) hk).const_mul (‖v‖ * sliceDecayConst f θ)) ?_ ?_
  · have hpair : Continuous (fun y : K ↦ ((p • θ + (y : E), v) : E × E)) :=
      (continuous_const.add continuous_subtype_val).prodMk continuous_const
    exact (((f.smooth ⊤).continuous_fderiv_apply (by simp)).comp
      hpair).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    have hdec := slice_decay f hθ p y 1 le_rfl
    rw [norm_iteratedFDeriv_one] at hdec
    calc
      ‖(fderiv ℝ f (p • θ + y)) v‖ ≤ ‖fderiv ℝ f (p • θ + y)‖ * ‖v‖ :=
        (fderiv ℝ f (p • θ + y)).le_opNorm v
      _ ≤ sliceDecayConst f θ * (1 + ‖y‖) ^ (-(k : ℝ)) * ‖v‖ := by
        gcongr
        simpa [k] using hdec
      _ = ‖v‖ * sliceDecayConst f θ * (1 + ‖y‖) ^ (-(k : ℝ)) := by
        ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of a slice in an orthogonal direction is the ambient derivative.
GAPS and Synopsis 14.1. -/
lemma fderiv_slice_apply (f : 𝓢(E, ℂ)) {θ : E} (p : ℝ) {w : E} (hw : w ∈ (ℝ ∙ θ)ᗮ)
    (y : (ℝ ∙ θ)ᗮ) :
    fderiv ℝ (fun z : (ℝ ∙ θ)ᗮ ↦ f (p • θ + z)) y ⟨w, hw⟩ =
      fderiv ℝ f (p • θ + y) w := by
  let K := (ℝ ∙ θ)ᗮ
  have haff := (K.subtypeL.hasFDerivAt (x := y)).add_const (p • θ)
  have hcomp := (f.hasFDerivAt ((y : E) + p • θ)).comp y haff
  have hfun : (fun z : K ↦ f (p • θ + z)) =
      f ∘ fun z : K ↦ K.subtypeL z + p • θ := by
    ext z
    rw [Function.comp_apply, Submodule.subtypeL_apply, add_comm]
  rw [hfun, hcomp.fderiv, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    add_comm]

/-- The integral of an orthogonal derivative of a Schwartz slice vanishes. GAPS entry 14.1.
Synopsis 14.1. -/
lemma integral_fderiv_orthogonal_eq_zero (f : 𝓢(E, ℂ)) {θ : E} (hθ : ‖θ‖ = 1) (p : ℝ) {w : E}
    (hw : w ∈ (ℝ ∙ θ)ᗮ) : ∫ y : (ℝ ∙ θ)ᗮ, fderiv ℝ f (p • θ + y) w = 0 := by
  let K := (ℝ ∙ θ)ᗮ
  let g : K → ℂ := fun y ↦ f (p • θ + y)
  let wK : K := ⟨w, hw⟩
  have hfun : (fun y : K ↦ fderiv ℝ g y wK) =
      fun y : K ↦ fderiv ℝ f (p • θ + (y : E)) w := by
    ext y
    exact fderiv_slice_apply f p hw y
  have hdiff (y : K) : DifferentiableAt ℝ g y := by
    have hpath := (K.subtypeL.hasFDerivAt (x := y)).add_const (p • θ)
    have hcomp := (f.hasFDerivAt ((y : E) + p • θ)).comp y hpath
    have hg : g = f ∘ fun z : K ↦ (z : E) + p • θ := by
      ext z
      simp [g, add_comm]
    rw [hg]
    exact hcomp.differentiableAt
  have hzero : (fun y : K ↦ fderiv ℝ (fun _ : K ↦ (1 : ℂ)) y wK • g y) = 0 := by
    ext y
    simp [fderiv_const_apply]
  have hf'g : Integrable (fun y ↦ fderiv ℝ (fun _ : K ↦ (1 : ℂ)) y wK • g y) := by
    rw [hzero]
    exact integrable_zero K ℂ (volume : Measure K)
  have hone : (fun y : K ↦ (1 : ℂ) • fderiv ℝ g y wK) =
      fun y : K ↦ fderiv ℝ f (p • θ + (y : E)) w := by
    ext y
    rw [one_smul]
    exact congrFun hfun y
  have hfg' : Integrable (fun y ↦ (1 : ℂ) • fderiv ℝ g y wK) := by
    rw [hone]
    exact integrable_slice_fderiv f hθ p w
  have hone' : (fun y : K ↦ (1 : ℂ) • g y) = fun y : K ↦ f (p • θ + (y : E)) := by
    ext y
    simp [g]
  have hfg : Integrable (fun y ↦ (1 : ℂ) • g y) := by
    rw [hone']
    exact integrable_slice f hθ p
  have hint := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (v := wK)
    (f := fun _ : K ↦ (1 : ℂ)) (g := g) hf'g hfg' hfg
    (fun _ _ ↦ differentiableAt_const (1 : ℂ)) (fun y _ ↦ hdiff y)
  rw [hzero, integral_zero', neg_zero, hone] at hint
  exact hint

/-- Differentiation under the Radon integral in the normal direction. GAPS and Synopsis 14.1. -/
lemma hasDerivAt_radonTransform (f : 𝓢(E, ℂ)) {θ : E} (hθ : ‖θ‖ = 1) (p : ℝ) :
    HasDerivAt (radonTransform f θ) (radonTransform (fun x ↦ fderiv ℝ f x θ) θ p) p := by
  let K := (ℝ ∙ θ)ᗮ
  let F : ℝ → K → ℂ := fun q y ↦ f (q • θ + y)
  let F' : ℝ → K → ℂ := fun q y ↦ fderiv ℝ f (q • θ + y) θ
  set k : ℕ := Module.finrank ℝ K + 1
  set bound : K → ℝ := fun y ↦ sliceDecayConst f θ * (1 + ‖y‖) ^ (-(k : ℝ))
  have hR : radonTransform f θ = fun q ↦ ∫ y : K, F q y := by
    ext q
    simpa [F] using radonTransform_eq_integral_subtype f θ q
  have hR' : radonTransform (fun x ↦ fderiv ℝ f x θ) θ p = ∫ y : K, F' p y := by
    simpa [F'] using radonTransform_eq_integral_subtype (fun x ↦ fderiv ℝ f x θ) θ p
  have hderiv (q : ℝ) (y : K) : HasDerivAt (fun t ↦ F t y) (F' q y) q := by
    have hpath : HasDerivAt (fun t ↦ t • θ + (y : E)) θ q := by
      have h0 := ((hasDerivAt_id q).smul_const θ).add (hasDerivAt_const q (y : E))
      simp only [one_smul, add_zero] at h0
      exact h0
    have hcomp := (f.hasFDerivAt (q • θ + (y : E))).comp_hasDerivAt q hpath
    simpa [F, F', Function.comp_def] using hcomp
  have hpoint (q : ℝ) (y : K) : ‖F' q y‖ ≤ bound y := by
    have hdec := slice_decay f hθ q y 1 le_rfl
    rw [norm_iteratedFDeriv_one] at hdec
    have hop : ‖fderiv ℝ f (q • θ + y) θ‖ ≤ ‖fderiv ℝ f (q • θ + y)‖ := by
      simpa [hθ, mul_one] using (fderiv ℝ f (q • θ + y)).le_opNorm θ
    simpa [F', bound, k] using hop.trans hdec
  have hk : (Module.finrank ℝ K : ℝ) < (k : ℝ) := by
    exact_mod_cast Nat.lt_add_one (Module.finrank ℝ K)
  rw [hR, hR']
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure K))
    (s := Set.univ) (x₀ := p) (F := F) (F' := F') (bound := bound) Filter.univ_mem
    (Filter.Eventually.of_forall fun q ↦ (integrable_slice f hθ q).aestronglyMeasurable)
    (integrable_slice f hθ p) (integrable_slice_fderiv f hθ p θ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y q _ ↦ hpoint q y)
    ((integrable_one_add_norm (E := K) hk).const_mul (sliceDecayConst f θ))
    (Filter.Eventually.of_forall fun y q _ ↦ hderiv q y)).2

/-- Derivatives of Schwartz functions: for `f ∈ 𝓢(E, ℂ)`, unit `θ`, `v ∈ E` and every `p`,
`R (∂_v f) (θ, p) = ⟪v, θ⟫ ∂_p R f (θ, p)`. Synopsis 14.1; GAPS entry 14.1(iv); Helgason,
Lemma 2.1, p. 3; Rubin, (4.1.9), p. 123. -/
theorem radonTransform_fderiv (f : 𝓢(E, ℂ)) {θ : E} (hθ : ‖θ‖ = 1) (v : E) (p : ℝ) :
    radonTransform (fun x ↦ fderiv ℝ f x v) θ p = ⟪v, θ⟫ • deriv (radonTransform f θ) p := by
  set c : ℝ := ⟪v, θ⟫
  set w : E := v - c • θ
  have hw : w ∈ (ℝ ∙ θ)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hθ, real_inner_comm]
    ring
  have hv : v = c • θ + w := by
    unfold w
    abel
  have hsplit (x : E) : fderiv ℝ f x v =
      c • fderiv ℝ f x θ + fderiv ℝ f x w := by
    rw [hv, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul]
  rw [radonTransform_eq_integral_subtype]
  have hfun : (fun y : (ℝ ∙ θ)ᗮ ↦ fderiv ℝ f (p • θ + y) v) =
      fun y : (ℝ ∙ θ)ᗮ ↦ c • fderiv ℝ f (p • θ + y) θ + fderiv ℝ f (p • θ + y) w := by
    ext y
    exact hsplit _
  have h1 : Integrable (fun y : (ℝ ∙ θ)ᗮ ↦ c • fderiv ℝ f (p • θ + y) θ) :=
    (integrable_slice_fderiv f hθ p θ).smul c
  have h2 : Integrable (fun y : (ℝ ∙ θ)ᗮ ↦ fderiv ℝ f (p • θ + y) w) :=
    integrable_slice_fderiv f hθ p w
  rw [hfun, integral_add h1 h2,
    integral_smul c (fun y : (ℝ ∙ θ)ᗮ ↦ fderiv ℝ f (p • θ + y) θ),
    integral_fderiv_orthogonal_eq_zero f hθ p hw, add_zero,
    (hasDerivAt_radonTransform f hθ p).deriv, radonTransform_eq_integral_subtype]

/-- Directional derivative of a Schwartz function, as a Schwartz function. GAPS entry 14.1.
Synopsis 14.1. -/
def schwartzDirectional (f : 𝓢(E, ℂ)) (v : E) : 𝓢(E, ℂ) :=
  (SchwartzMap.evalCLM ℝ E ℂ v ∘L SchwartzMap.fderivCLM ℝ E ℂ) f

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Evaluation of `schwartzDirectional`. GAPS and Synopsis 14.1. -/
lemma schwartzDirectional_apply (f : 𝓢(E, ℂ)) (v x : E) :
    schwartzDirectional f v x = fderiv ℝ f x v := by
  simp [schwartzDirectional, SchwartzMap.fderivCLM_apply, SchwartzMap.evalCLM_apply_apply]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The second directional derivative is the second Fréchet derivative. GAPS and Synopsis 14.1. -/
lemma fderiv_schwartzDirectional_eq_iteratedFDeriv_two (f : 𝓢(E, ℂ)) (v x : E) :
    fderiv ℝ (schwartzDirectional f v) x v = iteratedFDeriv ℝ 2 f x ![v, v] := by
  have hcoe : (schwartzDirectional f v : E → ℂ) = fun y ↦ fderiv ℝ f y v := by
    ext y
    exact schwartzDirectional_apply f v y
  rw [hcoe, iteratedFDeriv_two_apply]
  have hu : DifferentiableAt ℝ (fun _ : E ↦ v) x := differentiableAt_const v
  have hc : DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y) x :=
    (((contDiff_infty_iff_fderiv).1 (f.smooth ⊤)).2.differentiable (by simp)) x
  have happ := fderiv_clm_apply hc hu
  rw [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add] at happ
  rw [happ, ContinuousLinearMap.flip_apply]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The Laplacian of a Schwartz function: for `f ∈ 𝓢(E, ℂ)`, an orthonormal basis `b` of `E`,
unit `θ` and every `p`, `R (Δ f) (θ, p) = ∂_p² R f (θ, p)` with
`Δ f (x) = ∑ᵢ D² f (x) (bᵢ, bᵢ)`. Synopsis 14.1; GAPS entry 14.1(iv); Helgason, Lemma 2.1, p. 3. -/
theorem radonTransform_laplacian {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (f : 𝓢(E, ℂ)) {θ : E} (hθ : ‖θ‖ = 1) (p : ℝ) :
    radonTransform (fun x ↦ ∑ i, iteratedFDeriv ℝ 2 f x ![b i, b i]) θ p =
      iteratedDeriv 2 (radonTransform f θ) p := by
  have hfun : (fun x ↦ ∑ i, iteratedFDeriv ℝ 2 f x ![b i, b i]) =
      fun x ↦ ∑ i, fderiv ℝ (schwartzDirectional f (b i)) x (b i) := by
    ext x
    refine Finset.sum_congr rfl fun i _ ↦
      (fderiv_schwartzDirectional_eq_iteratedFDeriv_two f (b i) x).symm
  have hint (i : ι) (_ : i ∈ Finset.univ) : Integrable (fun y : (ℝ ∙ θ)ᗮ ↦
      fderiv ℝ (schwartzDirectional f (b i)) (p • θ + y) (b i)) :=
    integrable_slice_fderiv (schwartzDirectional f (b i)) hθ p (b i)
  rw [hfun, radonTransform_eq_integral_subtype, integral_finsetSum Finset.univ hint]
  have hback (i : ι) :
      ∫ y : (ℝ ∙ θ)ᗮ, fderiv ℝ (schwartzDirectional f (b i)) (p • θ + y) (b i) =
        radonTransform (fun x ↦ fderiv ℝ (schwartzDirectional f (b i)) x (b i)) θ p :=
    (radonTransform_eq_integral_subtype
      (fun x ↦ fderiv ℝ (schwartzDirectional f (b i)) x (b i)) θ p).symm
  rw [Finset.sum_congr rfl fun i _ ↦ hback i]
  have hderiv_eq : deriv (radonTransform f θ) =
      radonTransform (fun x ↦ fderiv ℝ f x θ) θ := by
    ext q
    exact (hasDerivAt_radonTransform f hθ q).deriv
  have hdiff : DifferentiableAt ℝ (deriv (radonTransform f θ)) p := by
    have hline : (schwartzDirectional f θ : E → ℂ) = fun x ↦ fderiv ℝ f x θ := by
      ext x
      exact schwartzDirectional_apply f θ x
    rw [hderiv_eq, ← hline]
    exact (hasDerivAt_radonTransform (schwartzDirectional f θ) hθ p).differentiableAt
  have hcoef (i : ι) :
      ⟪b i, θ⟫ • deriv (radonTransform (schwartzDirectional f (b i)) θ) p =
        ⟪b i, θ⟫ ^ 2 • iteratedDeriv 2 (radonTransform f θ) p := by
    have hEq : radonTransform (schwartzDirectional f (b i)) θ =
        fun q ↦ ⟪b i, θ⟫ • deriv (radonTransform f θ) q := by
      ext q
      have hcoe : (schwartzDirectional f (b i) : E → ℂ) = fun x ↦ fderiv ℝ f x (b i) := by
        ext x
        exact schwartzDirectional_apply f (b i) x
      rw [hcoe]
      exact radonTransform_fderiv f hθ (b i) q
    rw [hEq, deriv_fun_const_smul _ hdiff, iteratedDeriv_succ, iteratedDeriv_one, smul_smul,
      ← pow_two]
  have hsum :
      ∑ i, radonTransform (fun x ↦ fderiv ℝ (schwartzDirectional f (b i)) x (b i)) θ p =
        ∑ i, ⟪b i, θ⟫ ^ 2 • iteratedDeriv 2 (radonTransform f θ) p := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [radonTransform_fderiv (schwartzDirectional f (b i)) hθ (b i) p, hcoef]
  rw [hsum, ← Finset.sum_smul, b.sum_sq_inner_right, hθ, one_pow, one_smul]

/-- Integrability of `x ↦ ⟪x, θ⟫ ^ k f(x)` for unit `θ`, by comparison with `‖x‖ ^ k ‖f x‖`.
Synopsis 14.1; GAPS entry 14.1(vi). -/
lemma integrable_inner_pow_mul {f : E → ℂ} {θ : E} (hθ : ‖θ‖ = 1) {k : ℕ}
    (hf : Integrable f) (hk : Integrable fun x ↦ ‖x‖ ^ k * ‖f x‖) :
    Integrable fun x ↦ (⟪x, θ⟫ : ℂ) ^ k * f x := by
  refine hk.mono' ?_ ?_
  · have hcont : Continuous fun x : E ↦ (⟪x, θ⟫ : ℂ) ^ k := by
      fun_prop
    exact hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · refine ae_of_all _ fun x ↦ ?_
    have hinner : |⟪x, θ⟫| ≤ ‖x‖ :=
      (abs_real_inner_le_norm x θ).trans_eq (by rw [hθ, mul_one])
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) hinner k) (norm_nonneg _)

/-- Integrability of a degree-`k` monomial in the coordinates `⟪x, b i⟫`, by comparison with
`‖x‖ ^ k ‖f x‖`. Synopsis 14.1; GAPS entry 14.1(vi). -/
lemma integrable_coordPow_mul (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    {f : E → ℂ} (hf : Integrable f) {k : ℕ}
    (hk : Integrable fun x ↦ ‖x‖ ^ k * ‖f x‖)
    {m : Fin (Module.finrank ℝ E) → ℕ} (hm : ∑ i, m i = k) :
    Integrable fun x ↦ (∏ i, (⟪x, b i⟫ : ℂ) ^ m i) * f x := by
  refine hk.mono' ?_ ?_
  · have hcont : Continuous fun x : E ↦ ∏ i, (⟪x, b i⟫ : ℂ) ^ m i := by
      fun_prop
    exact hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · refine ae_of_all _ fun x ↦ ?_
    have hinner (i) : |⟪x, b i⟫| ≤ ‖x‖ :=
      (abs_real_inner_le_norm x (b i)).trans_eq (by rw [b.norm_eq_one i, mul_one])
    rw [norm_mul, Complex.norm_prod]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc
      ∏ i, ‖(⟪x, b i⟫ : ℂ) ^ m i‖ = ∏ i, |⟪x, b i⟫| ^ m i := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∏ i, ‖x‖ ^ m i :=
        Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (abs_nonneg _) _)
          fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hinner i) (m i)
      _ = ‖x‖ ^ k := by rw [Finset.prod_pow_eq_pow_sum, hm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Multinomial expansion of `⟪x, θ⟫ ^ k` in the coordinates of an orthonormal basis.
Synopsis 14.1; GAPS entry 14.1(vi). -/
lemma inner_pow_eq_sum_antidiag (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (x θ : E) (k : ℕ) :
    (⟪x, θ⟫ : ℂ) ^ k =
      ∑ m ∈ Finset.piAntidiag Finset.univ k,
        (Nat.multinomial Finset.univ m : ℂ) *
          (∏ i, (b.repr θ i : ℂ) ^ m i) *
            (∏ i, (⟪x, b i⟫ : ℂ) ^ m i) := by
  have hlin : (⟪x, θ⟫ : ℂ) =
      ∑ i, (b.repr θ i : ℂ) * (⟪x, b i⟫ : ℂ) := by
    rw [← b.sum_inner_mul_inner x θ, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← b.repr_apply_apply θ i, Complex.ofReal_mul, mul_comm]
  rw [hlin, Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hprod :
      ∏ i, ((b.repr θ i : ℂ) * (⟪x, b i⟫ : ℂ)) ^ m i =
        (∏ i, (b.repr θ i : ℂ) ^ m i) * ∏ i, (⟪x, b i⟫ : ℂ) ^ m i := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [mul_pow]
  rw [hprod, ← mul_assoc]

/-- The degree-`k` moment polynomial of `f` in the coordinates of `b`. Its coefficient on the
monomial of exponents `m` is the multinomial coefficient times the integral of
`∏ i, ⟪x, b i⟫ ^ m i` against `f`, or the junk value `0` when that integrand is not integrable.
Synopsis 14.1; GAPS entry 14.1(vi). -/
noncomputable def radonMomentPolynomial (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (f : E → ℂ) (k : ℕ) : MvPolynomial (Fin (Module.finrank ℝ E)) ℂ :=
  ∑ m ∈ Finset.piAntidiag Finset.univ k,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m)
      ((Nat.multinomial Finset.univ m : ℂ) *
        ∫ x, (∏ i, (⟪x, b i⟫ : ℂ) ^ m i) * f x)

/-- `radonMomentPolynomial` is homogeneous of degree `k`, including the zero polynomial when no
multiindex has degree `k`. Synopsis 14.1; GAPS entry 14.1(vi). -/
lemma radonMomentPolynomial_isHomogeneous
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) (f : E → ℂ) (k : ℕ) :
    (radonMomentPolynomial b f k).IsHomogeneous k := by
  rw [radonMomentPolynomial]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  refine MvPolynomial.isHomogeneous_monomial _ ?_
  rw [Finsupp.degree_eq_sum]
  exact (Finset.mem_piAntidiag.mp hm).1

/-- Integrate the multinomial expansion of `⟪x, θ⟫ ^ k` against an integrable `f`.
Synopsis 14.1; GAPS entry 14.1(vi). -/
lemma integral_inner_pow_eq_sum_antidiag
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) {f : E → ℂ} (hf : Integrable f)
    {k : ℕ} (hk : Integrable fun x ↦ ‖x‖ ^ k * ‖f x‖) (θ : E) :
    ∫ x, (⟪x, θ⟫ : ℂ) ^ k * f x =
      ∑ m ∈ Finset.piAntidiag Finset.univ k,
        (Nat.multinomial Finset.univ m : ℂ) *
          (∫ x, (∏ i, (⟪x, b i⟫ : ℂ) ^ m i) * f x) *
            ∏ i, (b.repr θ i : ℂ) ^ m i := by
  have hterm (m) (hm : m ∈ Finset.piAntidiag Finset.univ k) :
      Integrable fun x ↦
        ((Nat.multinomial Finset.univ m : ℂ) *
            ((∏ i, (⟪x, b i⟫ : ℂ) ^ m i) * f x)) *
          ∏ i, (b.repr θ i : ℂ) ^ m i := by
    have hdeg : ∑ i, m i = k := (Finset.mem_piAntidiag.mp hm).1
    exact ((integrable_coordPow_mul b hf hk hdeg).const_mul _).mul_const _
  have hfun : (fun x ↦ (⟪x, θ⟫ : ℂ) ^ k * f x) =
      fun x ↦ ∑ m ∈ Finset.piAntidiag Finset.univ k,
        ((Nat.multinomial Finset.univ m : ℂ) *
            ((∏ i, (⟪x, b i⟫ : ℂ) ^ m i) * f x)) *
          ∏ i, (b.repr θ i : ℂ) ^ m i := by
    ext x
    rw [inner_pow_eq_sum_antidiag b x θ k, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    ring
  rw [hfun, integral_finsetSum _ hterm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [integral_mul_const, integral_const_mul]

/-- The moment `∫ p ^ k R f (θ, p) dp` is the moment polynomial evaluated at the coordinates of
unit `θ`. Synopsis 14.1; GAPS entry 14.1(vi). -/
lemma integral_pow_mul_radonTransform_eq_eval
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) {f : E → ℂ} (hf : Integrable f)
    {k : ℕ} (hk : Integrable fun x ↦ ‖x‖ ^ k * ‖f x‖) {θ : E} (hθ : ‖θ‖ = 1) :
    ∫ p : ℝ, (p : ℂ) ^ k * radonTransform f θ p =
      MvPolynomial.eval (fun i ↦ (b.repr θ i : ℂ)) (radonMomentPolynomial b f k) := by
  have hint : Integrable fun x ↦ (⟪x, θ⟫ : ℂ) ^ k • f x := by
    simpa [smul_eq_mul] using integrable_inner_pow_mul hθ hf hk
  have hmul : (fun p : ℝ ↦ (p : ℂ) ^ k * radonTransform f θ p) =
      fun p : ℝ ↦ (p : ℂ) ^ k • radonTransform f θ p := by
    ext p
    rw [smul_eq_mul]
  rw [hmul, integral_smul_radonTransform (g := fun p : ℝ ↦ (p : ℂ) ^ k) hθ hint]
  have hsmul : (fun x ↦ (⟪x, θ⟫ : ℂ) ^ k • f x) =
      fun x ↦ (⟪x, θ⟫ : ℂ) ^ k * f x := by
    ext x
    rw [smul_eq_mul]
  rw [hsmul, integral_inner_pow_eq_sum_antidiag b hf hk θ, radonMomentPolynomial,
    MvPolynomial.eval_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype (h := fun _ ↦ by simp)]
  simp only [Finsupp.coe_equivFunOnFinite_symm]

/-- Moments are homogeneous polynomials: if `x ↦ ‖x‖ ^ k f(x)` is integrable and `f` is
integrable, then there is a homogeneous polynomial `P` of degree `k` in the coordinates of an
orthonormal basis `b` with `∫ p^k R f (θ, p) dp = P (θ)` for every unit `θ`. Synopsis 14.1;
GAPS entry 14.1(vi); Helgason, Lemma 2.3, p. 5. -/
theorem exists_isHomogeneous_integral_radonTransform (b : OrthonormalBasis (Fin
    (Module.finrank ℝ E)) ℝ E) {f : E → ℂ} (hf : Integrable f) {k : ℕ}
    (hk : Integrable fun x ↦ ‖x‖ ^ k * ‖f x‖) :
    ∃ P : MvPolynomial (Fin (Module.finrank ℝ E)) ℂ, P.IsHomogeneous k ∧
      ∀ θ : E, ‖θ‖ = 1 →
        ∫ p : ℝ, (p : ℂ) ^ k * radonTransform f θ p =
          MvPolynomial.eval (fun i ↦ (b.repr θ i : ℂ)) P := by
  exact ⟨radonMomentPolynomial b f k, radonMomentPolynomial_isHomogeneous b f k,
    fun θ hθ ↦ integral_pow_mul_radonTransform_eq_eval b hf hk hθ⟩

/-- Inversion along a line: for `f ∈ L¹(E)`, unit `θ` with `σ ↦ 𝓕 f (σ θ)` integrable,
`R f (θ, p) = ∫ 𝓕 f (σ θ) e^{2π i p σ} dσ` for almost every `p`. Synopsis 14.2; GAPS entry
14.2(ii); Natterer, Theorem 1.1, p. 11. -/
theorem ae_radonTransform_eq_fourierInv [CompleteSpace F] {f : E → F} (hf : Integrable f)
    {θ : E} (hθ : ‖θ‖ = 1) (hint : Integrable fun σ : ℝ ↦ 𝓕 f (σ • θ)) :
    ∀ᵐ p : ℝ, radonTransform f θ p = 𝓕⁻ (fun σ : ℝ ↦ 𝓕 f (σ • θ)) p := by
  have hR : Integrable (radonTransform f θ) := (integrable_radonTransform hf hθ).2.1
  have hFt : 𝓕 (radonTransform f θ) = fun σ : ℝ ↦ 𝓕 f (σ • θ) := by
    ext σ
    exact fourier_radonTransform hf hθ σ
  have hinv := (SFIT.Fourier.ae_fourierInv_fourier_eq hR (by rwa [hFt])).symm
  exact hinv.trans (Filter.EventuallyEq.of_eq (l := ae volume)
    (congrArg (fun g : ℝ → F ↦ 𝓕⁻ g) hFt))

/-- The Radon transform of a convolution: for `f, g ∈ L¹(E)` and unit `θ`,
`R (f * g) (θ, ·) = R f (θ, ·) * R g (θ, ·)` almost everywhere. Synopsis 14.2; GAPS entry
14.2(iii); Natterer, Theorem 1.2, p. 13. -/
theorem radonTransform_convolution {f g : E → ℂ} (hf : Integrable f) (hg : Integrable g)
    {θ : E} (hθ : ‖θ‖ = 1) :
    radonTransform (convolution f g (ContinuousLinearMap.mul ℂ ℂ) volume) θ =ᵐ[volume]
      convolution (radonTransform f θ) (radonTransform g θ) (ContinuousLinearMap.mul ℂ ℂ)
        volume := by
  have hfθ := (integrable_radonTransform hf hθ).2.1
  have hgθ := (integrable_radonTransform hg hθ).2.1
  have hfg := hf.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hg
  have hu := (integrable_radonTransform hfg hθ).2.1
  have hv := hfθ.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hgθ
  apply hu.ae_eq_of_fourier_eq hv
  funext σ
  rw [fourier_radonTransform hfg hθ, Real.fourier_mul_convolution_eq hf hg,
    Real.fourier_mul_convolution_eq hfθ hgθ, fourier_radonTransform hf hθ,
    fourier_radonTransform hg hθ]

/-- Uniqueness: if `f ∈ L¹(E)`, `0 < finrank ℝ E`, and `R f (θ, ·) = 0` almost everywhere for
every unit `θ`, then `f = 0` almost everywhere. In dimension zero the unit sphere is empty.
The space has volume one, so the constant one would be a counterexample. Synopsis 14.2; GAPS entry
14.2(iv); Rubin, Corollary 4.40, p. 151. -/
theorem ae_eq_zero_of_radonTransform [CompleteSpace F] {f : E → F}
    (hdim : 0 < Module.finrank ℝ E) (hf : Integrable f)
    (h : ∀ θ : E, ‖θ‖ = 1 → radonTransform f θ =ᵐ[volume] 0) :
    f =ᵐ[volume] 0 := by
  apply hf.ae_eq_zero_of_fourier_eq_zero
  have hline (θ : E) (hθ : ‖θ‖ = 1) (σ : ℝ) : 𝓕 f (σ • θ) = 0 := by
    rw [← fourier_radonTransform hf hθ, Real.fourier_congr_ae (h θ hθ)]
    simp [Real.fourier_eq]
  funext ξ
  by_cases hξ : ξ = 0
  · have : Nontrivial E := Module.finrank_pos_iff.mp hdim
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    simpa [hξ] using hline _ (NormedSpace.norm_normalize hv) 0
  · simpa [NormedSpace.norm_smul_normalize] using
      hline _ (NormedSpace.norm_normalize hξ) ‖ξ‖

end SFIT.Radon
