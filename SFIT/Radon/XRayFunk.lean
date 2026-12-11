/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Radon.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.RingTheory.MvPolynomial.Harmonic

/-!
# The X-ray transform and the Funk transform

* `integral_norm_xrayTransform_le`: `∫_{θ^⊥} ‖P f (θ, y)‖ dy ≤ ‖f‖₁` (GAPS entry 14.12),
  admitted.
* `fourier_xrayTransform`: the projection-slice theorem for the X-ray transform (14.12),
  admitted.
* `xrayBackprojection_xrayTransform`: `P^# P f = 2 ‖x‖^{1-n} * f` on `𝓢(E)` (14.12), admitted.
* `xrayTransform_eq_radonTransform`: in the plane, lines are hyperplanes (14.12), admitted.
* `funkTransform_harmonic`: the Funk transform on spherical harmonics (GAPS entry 14.13),
  admitted; it uses TauCeti's `MvPolynomial.harmonicSubmodule`.

Entry 14.14 (the singular value decomposition on the ball) is deferred: it needs the families
`η_ν`, `ζ_ν` of the synopsis, built from Jacobi, Gegenbauer and spherical-harmonic bases, which
have no definitions here.

Synopsis 14.12–14.14; GAPS entries 14.12 and 14.13. Natterer, §II.1, (1.2), Theorem 1.1 and
Theorem 1.5, pp. 9–15; Rubin, §6.1, Theorem 6.6, p. 282, and (6.1.6), p. 280.
-/

public noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace FourierTransform SchwartzMap

namespace SFIT.Radon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The `L¹` bound of the X-ray transform: for `f ∈ L¹(E)` and unit `θ`, `P f (θ, ·)` is
integrable on `θ^⊥` and `∫_{θ^⊥} ‖P f (θ, y)‖ dy ≤ ‖f‖₁`. Synopsis 14.12; GAPS entry 14.12;
Natterer, §II.1, p. 10. -/
theorem integral_norm_xrayTransform_le {f : E → F} (hf : Integrable f) {θ : E}
    (hθ : ‖θ‖ = 1) :
    Integrable (fun y : (ℝ ∙ θ)ᗮ ↦ xrayTransform f θ y) ∧
      ∫ y : (ℝ ∙ θ)ᗮ, ‖xrayTransform f θ y‖ ≤ ∫ x, ‖f x‖ := by
  sorry

/-- The projection-slice theorem for the X-ray transform: for `f ∈ L¹(E)`, unit `θ` and
`η ∈ θ^⊥`, the Fourier transform of `y ↦ P f (θ, y)` on `θ^⊥` at `η` is `𝓕 f (η)`.
Synopsis 14.12; GAPS entry 14.12; Natterer, Theorem 1.1, p. 11. -/
theorem fourier_xrayTransform [CompleteSpace F] {f : E → F} (hf : Integrable f) {θ : E}
    (hθ : ‖θ‖ = 1) (η : (ℝ ∙ θ)ᗮ) :
    𝓕 (fun y : (ℝ ∙ θ)ᗮ ↦ xrayTransform f θ y) η = 𝓕 f (η : E) := by
  sorry

/-- The X-ray backprojection of the X-ray transform: for `n ≥ 2`, `f ∈ 𝓢(E, ℂ)` and every `x`,
`P^# P f (x) = 2 ∫ ‖x - y‖^{1-n} f (y) dy`. Synopsis 14.12; GAPS entry 14.12; Natterer,
Theorem 1.5, p. 15. -/
theorem xrayBackprojection_xrayTransform (hn : 2 ≤ Module.finrank ℝ E) (f : 𝓢(E, ℂ)) (x : E) :
    xrayBackprojection (fun θ y ↦ xrayTransform f θ y) x =
      2 * ∫ y, ((‖x - y‖ ^ (1 - (Module.finrank ℝ E : ℝ)) : ℝ) : ℂ) * f y := by
  sorry

/-- In the plane the X-ray and Radon transforms agree: on `EuclideanSpace ℝ (Fin 2)`, for unit
`θ`, `θ^⊥ = (-θ₂, θ₁)` and every `y`, `P f (θ, y) = R f (θ^⊥, ⟪y, θ^⊥⟫)` when `y ⊥ θ`.
Synopsis 14.12; GAPS entry 14.12; Natterer, §II.1, p. 10. -/
theorem xrayTransform_eq_radonTransform (f : EuclideanSpace ℝ (Fin 2) → F)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : ‖θ‖ = 1) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : ⟪y, θ⟫ = 0) :
    xrayTransform f θ y =
      radonTransform f (EuclideanSpace.equiv (Fin 2) ℝ |>.symm ![-θ 1, θ 0])
        ⟪y, EuclideanSpace.equiv (Fin 2) ℝ |>.symm ![-θ 1, θ 0]⟫ := by
  sorry

/-- The Funk transform on spherical harmonics: for `n ≥ 3`, a harmonic homogeneous polynomial
`P` of degree `m` in the coordinates of an orthonormal basis `b`, and unit `θ`,
`𝓕 (P|_{S^{n-1}}) (θ) = f_m P (θ)` with `f_m = 0` for odd `m` and
`f_m = (-1)^{m/2} Γ((n-1)/2) Γ((m+1)/2) / (√π Γ((m+n-1)/2))` for even `m`. Synopsis 14.13; GAPS
entry 14.13; Rubin, Theorem 6.6, p. 282. -/
theorem funkTransform_harmonic (hn : 3 ≤ Module.finrank ℝ E) {m : ℕ}
    {P : MvPolynomial (Fin (Module.finrank ℝ E)) ℝ}
    (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin (Module.finrank ℝ E)) ℝ m)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) {θ : E} (hθ : ‖θ‖ = 1) :
    funkTransform (fun x ↦ (MvPolynomial.eval (b.repr x) P : ℂ)) θ =
      (if Even m then (-1) ^ (m / 2) * Complex.Gamma (((Module.finrank ℝ E : ℂ) - 1) / 2) *
          Complex.Gamma (((m : ℂ) + 1) / 2) /
          ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (((m : ℂ) + Module.finrank ℝ E - 1) / 2))
        else 0) * (MvPolynomial.eval (b.repr θ) P : ℂ) := by
  sorry

end SFIT.Radon
