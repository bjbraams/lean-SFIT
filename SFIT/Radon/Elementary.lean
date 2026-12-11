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

/-!
# Elementary properties of the Radon transform and the projection-slice theorem

For `f ∈ L¹(E)` and a unit vector `θ`:

* `integrable_radonTransform`: slicing, `∫ ‖R f (θ, ·)‖ ≤ ‖f‖₁` and `∫ R f (θ, p) dp = ∫ f`
  (GAPS entry 14.1(i));
* `radonTransform_neg` (in the foundational layer): `R f (-θ, -p) = R f (θ, p)` (14.1(ii));
* `radonTransform_comp_add`: translation, `R [f (· + t)] (θ, p) = R f (θ, p + ⟪t, θ⟫)`
  (14.1(iii));
* `radonTransform_fderiv`, `radonTransform_laplacian`: derivatives of Schwartz functions
  (14.1(iv)), admitted;
* `integral_smul_radonTransform`: `∫ g(p) R f (θ, p) dp = ∫ g(⟪x, θ⟫) f(x) dx` (14.1(v));
* `exists_isHomogeneous_integral_radonTransform`: moments are homogeneous polynomials
  (14.1(vi)), admitted;
* `fourier_radonTransform`: the projection-slice theorem `𝓕 [R f (θ, ·)] (σ) = 𝓕 f (σ θ)`
  (GAPS entry 14.2(i));
* `ae_radonTransform_eq_fourierInv`, `radonTransform_convolution`,
  `ae_eq_zero_of_radonTransform`: inversion along a line, convolution and uniqueness
  (14.2(ii)–(iv)), admitted.

Synopsis 14.1 and 14.2; GAPS entries 14.1 and 14.2. Rubin, (4.1.2)–(4.1.11), pp. 121–124, and
Theorem 4.39 and Corollary 4.40, p. 151; Helgason, (1)–(5), pp. 3–4, Lemma 2.1, p. 3, and
Lemma 2.3, p. 5; Natterer, §II.1, p. 9, Theorems 1.1, p. 11, and 1.2, p. 13.
-/

public noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace FourierTransform SchwartzMap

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
theorem fourier_radonTransform [CompleteSpace F] {f : E → F} (hf : Integrable f) {θ : E}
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

/-- Derivatives of Schwartz functions: for `f ∈ 𝓢(E, ℂ)`, unit `θ`, `v ∈ E` and every `p`,
`R (∂_v f) (θ, p) = ⟪v, θ⟫ ∂_p R f (θ, p)`. Synopsis 14.1; GAPS entry 14.1(iv); Helgason,
Lemma 2.1, p. 3; Rubin, (4.1.9), p. 123. -/
theorem radonTransform_fderiv (f : 𝓢(E, ℂ)) {θ : E} (hθ : ‖θ‖ = 1) (v : E) (p : ℝ) :
    radonTransform (fun x ↦ fderiv ℝ f x v) θ p = ⟪v, θ⟫ • deriv (radonTransform f θ) p := by
  sorry

/-- The Laplacian of a Schwartz function: for `f ∈ 𝓢(E, ℂ)`, an orthonormal basis `b` of `E`,
unit `θ` and every `p`, `R (Δ f) (θ, p) = ∂_p² R f (θ, p)` with
`Δ f (x) = ∑ᵢ D² f (x) (bᵢ, bᵢ)`. Synopsis 14.1; GAPS entry 14.1(iv); Helgason, Lemma 2.1, p. 3. -/
theorem radonTransform_laplacian {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (f : 𝓢(E, ℂ)) {θ : E} (hθ : ‖θ‖ = 1) (p : ℝ) :
    radonTransform (fun x ↦ ∑ i, iteratedFDeriv ℝ 2 f x ![b i, b i]) θ p =
      iteratedDeriv 2 (radonTransform f θ) p := by
  sorry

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
  sorry

/-- Inversion along a line: for `f ∈ L¹(E)`, unit `θ` with `σ ↦ 𝓕 f (σ θ)` integrable,
`R f (θ, p) = ∫ 𝓕 f (σ θ) e^{2π i p σ} dσ` for almost every `p`. Synopsis 14.2; GAPS entry
14.2(ii); Natterer, Theorem 1.1, p. 11. -/
theorem ae_radonTransform_eq_fourierInv [CompleteSpace F] {f : E → F} (hf : Integrable f)
    {θ : E} (hθ : ‖θ‖ = 1) (hint : Integrable fun σ : ℝ ↦ 𝓕 f (σ • θ)) :
    ∀ᵐ p : ℝ, radonTransform f θ p = 𝓕⁻ (fun σ : ℝ ↦ 𝓕 f (σ • θ)) p := by
  sorry

/-- The Radon transform of a convolution: for `f, g ∈ L¹(E)` and unit `θ`,
`R (f * g) (θ, ·) = R f (θ, ·) * R g (θ, ·)` almost everywhere. Synopsis 14.2; GAPS entry
14.2(iii); Natterer, Theorem 1.2, p. 13. -/
theorem radonTransform_convolution {f g : E → ℂ} (hf : Integrable f) (hg : Integrable g)
    {θ : E} (hθ : ‖θ‖ = 1) :
    radonTransform (convolution f g (ContinuousLinearMap.mul ℂ ℂ) volume) θ =ᵐ[volume]
      convolution (radonTransform f θ) (radonTransform g θ) (ContinuousLinearMap.mul ℂ ℂ)
        volume := by
  sorry

/-- Uniqueness: if `f ∈ L¹(E)` and `R f (θ, ·) = 0` almost everywhere for every unit `θ`, then
`f = 0` almost everywhere. Synopsis 14.2; GAPS entry 14.2(iv); Rubin, Corollary 4.40, p. 151. -/
theorem ae_eq_zero_of_radonTransform [CompleteSpace F] {f : E → F} (hf : Integrable f)
    (h : ∀ θ : E, ‖θ‖ = 1 → radonTransform f θ =ᵐ[volume] 0) : f =ᵐ[volume] 0 := by
  sorry

end SFIT.Radon
