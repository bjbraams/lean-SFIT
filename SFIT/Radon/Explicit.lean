/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Radon.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import DLMF.OrthogonalPolynomials.Basic.Definitions

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Radon transforms of explicit and of radial functions

* `radonTransform_gaussian`: `R [e^{-a ‖x‖²}] (θ, p) = (π / a)^{(n-1)/2} e^{-a p²}` for
  `re a > 0` (GAPS entry 14.11), proved by slicing and Mathlib's Gaussian integral
  `integral_cexp_neg_mul_sq_norm` on the hyperplane `θ^⊥`.
* `radonTransform_indicator_ball`, `radonTransform_rpow_sub_sq`, `radonTransform_add_sq_rpow`,
  `radonTransform_hermite`: the ball, the two Beta-type examples and the Hermite example (14.11),
  admitted. The Hermite example uses lean-DLMF's physicists' Hermite polynomials
  `DLMF.Confluent.hermitePolynomialHEval` (a definition).
* `radonTransform_radial`: the Radon transform of a radial function as a quadratic Weyl integral
  (GAPS entry 13.11), admitted.

Synopsis 14.11 and 13.11; GAPS entries 14.11 and 13.11. Natterer, §II.1, p. 12, and (1.4);
Rubin, §4.1, (4.1.12)–(4.1.15), pp. 124–125, and Lemma 4.17, p. 135; Deans in Poularikas,
§8.11, pp. 8-27–8-28.
-/

public noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace Real

namespace SFIT.Radon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The finite dimension of the hyperplane orthogonal to a unit vector. -/
theorem finrank_orthogonal_span_singleton_of_norm_eq_one {θ : E} (hθ : ‖θ‖ = 1) :
    Module.finrank ℝ (ℝ ∙ θ)ᗮ + 1 = Module.finrank ℝ E := by
  have hθ0 : θ ≠ 0 := by rintro rfl; simp at hθ
  rw [← Submodule.finrank_add_finrank_orthogonal (ℝ ∙ θ), finrank_span_singleton hθ0,
    add_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pythagoras for a point `p θ + y` with `y ⊥ θ` and `‖θ‖ = 1`. -/
theorem norm_smul_add_sq_of_mem_orthogonal {θ : E} (hθ : ‖θ‖ = 1) (p : ℝ) {y : E}
    (hy : y ∈ (ℝ ∙ θ)ᗮ) : ‖p • θ + y‖ ^ 2 = p ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left,
    (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hy, norm_smul, hθ,
    Real.norm_eq_abs, mul_one, sq_abs]
  ring

/-- The Radon transform of a complex Gaussian: for `re a > 0`, unit `θ` and every `p`,
`R [e^{-a ‖x‖²}] (θ, p) = (π / a)^{(n-1)/2} e^{-a p²}` with the principal branch.
Synopsis 14.11; GAPS entry 14.11; Natterer, §II.1, p. 12 (the synopsis has `a > 0`). -/
theorem radonTransform_gaussian {a : ℂ} (ha : 0 < a.re) {θ : E} (hθ : ‖θ‖ = 1) (p : ℝ) :
    radonTransform (fun x : E ↦ Complex.exp (-a * ‖x‖ ^ 2)) θ p =
      (π / a) ^ (((Module.finrank ℝ E : ℂ) - 1) / 2) * Complex.exp (-a * p ^ 2) := by
  rw [radonTransform_eq_integral_subtype]
  have h : ∀ y : (ℝ ∙ θ)ᗮ, Complex.exp (-a * (‖p • θ + (y : E)‖ : ℂ) ^ 2) =
      Complex.exp (-a * p ^ 2) * Complex.exp (-a * (‖y‖ : ℂ) ^ 2) := by
    intro y
    have := norm_smul_add_sq_of_mem_orthogonal hθ p y.2
    rw [← Complex.exp_add, ← Complex.ofReal_pow, this, Submodule.norm_coe]
    push_cast
    ring_nf
  simp_rw [h]
  rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sq_norm ha, mul_comm]
  congr 2
  rw [← finrank_orthogonal_span_singleton_of_norm_eq_one hθ]
  push_cast
  ring

/-- The Radon transform of the indicator of the ball of radius `a > 0`: for unit `θ` and every
`p`, `R 1_{B_a} (θ, p) = π^{(n-1)/2} / Γ((n+1)/2) · (a² - p²)_+^{(n-1)/2}`. Synopsis 14.11;
GAPS entry 14.11; Rubin, (4.1.12), p. 124. -/
theorem radonTransform_indicator_ball {a : ℝ} (ha : 0 < a) {θ : E} (hθ : ‖θ‖ = 1) (p : ℝ) :
    radonTransform ((Metric.ball (0 : E) a).indicator (1 : E → ℝ)) θ p =
      π ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) / Real.Gamma ((Module.finrank ℝ E + 1) / 2) *
        (max (a ^ 2 - p ^ 2) 0) ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) := by
  sorry

/-- The Radon transform of `(a² - ‖x‖²)_+^{λ/2 - 1}`: for `a > 0`, `re λ > 0`, unit `θ` and
`|p| < a`, it equals `c_λ (a² - p²)^{(λ + n - 3)/2}` with
`c_λ = π^{(n-1)/2} Γ(λ/2) / Γ((λ + n - 1)/2)`; for `|p| ≥ a` it vanishes. Synopsis 14.11; GAPS
entry 14.11; Rubin, (4.1.14), p. 125. -/
theorem radonTransform_rpow_sub_sq {a : ℝ} (ha : 0 < a) {lam : ℂ} (hl : 0 < lam.re) {θ : E}
    (hθ : ‖θ‖ = 1) (p : ℝ) :
    radonTransform (fun x : E ↦ if ‖x‖ < a then ((a ^ 2 - ‖x‖ ^ 2 : ℝ) : ℂ) ^ (lam / 2 - 1)
        else 0) θ p =
      if |p| < a then (π : ℂ) ^ (((Module.finrank ℝ E : ℂ) - 1) / 2) * Complex.Gamma (lam / 2) /
          Complex.Gamma ((lam + Module.finrank ℝ E - 1) / 2) *
          ((a ^ 2 - p ^ 2 : ℝ) : ℂ) ^ ((lam + Module.finrank ℝ E - 3) / 2)
        else 0 := by
  sorry

/-- The Radon transform of `(u + ‖x‖²)^{-(λ + n - 1)/2}`: for `u > 0`, `re λ > 0`, unit `θ` and
every `p`, it equals `c_λ (u + p²)^{-λ/2}` with
`c_λ = π^{(n-1)/2} Γ(λ/2) / Γ((λ + n - 1)/2)`. Synopsis 14.11; GAPS entry 14.11; Rubin,
(4.1.15), p. 125. -/
theorem radonTransform_add_sq_rpow {u : ℝ} (hu : 0 < u) {lam : ℂ} (hl : 0 < lam.re) {θ : E}
    (hθ : ‖θ‖ = 1) (p : ℝ) :
    radonTransform (fun x : E ↦ ((u + ‖x‖ ^ 2 : ℝ) : ℂ) ^ (-(lam + Module.finrank ℝ E - 1) / 2))
        θ p =
      (π : ℂ) ^ (((Module.finrank ℝ E : ℂ) - 1) / 2) * Complex.Gamma (lam / 2) /
          Complex.Gamma ((lam + Module.finrank ℝ E - 1) / 2) *
        ((u + p ^ 2 : ℝ) : ℂ) ^ (-lam / 2) := by
  sorry

/-- The Radon transform of a Hermite function in the plane: on `E = EuclideanSpace ℝ (Fin 2)`,
for `θ = (cos φ, sin φ)`, `l, k ≥ 0`, `c > 0` and every `p`,
`R [H_l(c x₁) H_k(c x₂) e^{-c² ‖x‖²}] (θ, p) = √π / c · cos^l φ sin^k φ H_{l+k}(c p) e^{-c² p²}`
with physicists' Hermite polynomials. Synopsis 14.11; GAPS entry 14.11; Deans in Poularikas,
§8.11, p. 8-28. -/
theorem radonTransform_hermite (l k : ℕ) {c : ℝ} (hc : 0 < c) (φ p : ℝ) :
    radonTransform (fun x : EuclideanSpace ℝ (Fin 2) ↦
        DLMF.Confluent.hermitePolynomialHEval l (c * x 0) *
          DLMF.Confluent.hermitePolynomialHEval k (c * x 1) *
          Complex.exp (-((c : ℂ) ^ 2 * ‖x‖ ^ 2)))
        (EuclideanSpace.equiv (Fin 2) ℝ |>.symm ![Real.cos φ, Real.sin φ]) p =
      ((Real.sqrt π / c : ℝ) : ℂ) * Real.cos φ ^ l * Real.sin φ ^ k *
        DLMF.Confluent.hermitePolynomialHEval (l + k) (c * p) *
        Complex.exp (-((c : ℂ) ^ 2 * p ^ 2)) := by
  sorry

/-- The Radon transform of a radial function: for `n ≥ 2`, `f (x) = f₀ (‖x‖)` with
`∫_{‖x‖ > a} ‖f (x)‖ ‖x‖⁻¹ dx < ∞` for every `a > 0`, and unit `θ`, for almost every `p`
`R f (θ, p) = |S^{n-2}| ∫_{|p|}^∞ (r² - p²)^{(n-3)/2} r f₀ (r) dr`, with
`|S^{n-2}| = 2 π^{(n-1)/2} / Γ((n-1)/2)`; this is `π^{(n-1)/2} I^{(n-1)/2}_{-,2} f₀ (|p|)`, and the
Abel transform for `n = 2`. Synopsis 13.11; GAPS entry 13.11; Rubin, Lemma 4.17, p. 135; Deans
in Poularikas, §8.11, (8.126), p. 8-27. -/
theorem radonTransform_radial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hn : 2 ≤ Module.finrank ℝ E) {f₀ : ℝ → F}
    (hf : ∀ a > 0, IntegrableOn (fun x : E ↦ ‖x‖⁻¹ • f₀ ‖x‖) {x | a < ‖x‖})
    {θ : E} (hθ : ‖θ‖ = 1) :
    ∀ᵐ p : ℝ, radonTransform (fun x ↦ f₀ ‖x‖) θ p =
      (2 * π ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) /
          Real.Gamma (((Module.finrank ℝ E : ℝ) - 1) / 2)) •
        ∫ r in Ioi |p|, ((r ^ 2 - p ^ 2) ^ (((Module.finrank ℝ E : ℝ) - 3) / 2) * r) • f₀ r := by
  sorry

end SFIT.Radon
