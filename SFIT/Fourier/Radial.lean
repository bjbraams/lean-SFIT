/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Fourier.Basic
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# The Fourier transform of a radial function

Let `n = dim V ≥ 1` and `φ : (0, ∞) → ℂ` with `∫₀^∞ |φ(r)| r^{n-1} dr < ∞`. Then
`f(x) = φ(‖x‖)` is integrable on `V` and, for `ξ ≠ 0`,
`𝓕 f(ξ) = 2π ‖ξ‖^{1-n/2} ∫₀^∞ φ(r) J_{n/2-1}(2πr‖ξ‖) r^{n/2} dr`,
the integral converging absolutely.

The integrability of `f` is Mathlib's polar-coordinate criterion `integrable_fun_norm_addHaar`.
The Bessel integrand and the transform formula are admitted. The formula is proved in lean-SFVK
(`SFVK.MotionGroups.fourier_radial`, on `EuclideanSpace ℝ (Fin n)`); lean-SFVK is not a dependency
of this project, and Mathlib's `besselJ` has no bound that would compare the integrand with
`∫ |φ(r)| r^{n-1} dr`.

Synopsis 1.11; `GAPS.md` entry 1.11. Grafakos, *Classical Fourier Analysis*, Appendix B.5,
p. 577; Serov, Lemma 21.1, p. 193; Bochner–Chandrasekharan, *Fourier Transforms*, Chapter II,
§7, p. 67.
-/

public noncomputable section

open MeasureTheory Module Set
open scoped FourierTransform Real

namespace SFIT.Fourier

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- **Integrability of a radial function** (Synopsis 1.11): if
`∫₀^∞ |φ(r)| r^{n-1} dr < ∞`, `n = dim V ≥ 1`, then `x ↦ φ(‖x‖)` is integrable on `V`. This is
Mathlib's `integrable_fun_norm_addHaar`. Grafakos, *Classical Fourier Analysis*, Appendix B.5,
p. 577. GAPS 1.11. -/
theorem integrable_radial [Nontrivial V] {φ : ℝ → ℂ}
    (hφ : IntegrableOn (fun r => φ r * r ^ (finrank ℝ V - 1)) (Ioi 0)) :
    Integrable (fun x : V => φ ‖x‖) := by
  rw [integrable_fun_norm_addHaar]
  simpa only [Complex.real_smul, Complex.ofReal_pow, mul_comm] using hφ

/-- **The Bessel integrand of the radial formula is integrable** (Synopsis 1.11): under the
hypothesis of `SFIT.Fourier.integrable_radial` and for `ξ ≠ 0`,
`r ↦ φ(r) J_{n/2-1}(2πr‖ξ‖) r^{n/2}` is integrable on `(0, ∞)`, since
`|J_{n/2-1}(t)| t^{1-n/2}` is bounded on `(0, ∞)` for `n ≥ 1`. Grafakos, *Classical Fourier
Analysis*, Appendix B.5, p. 577. GAPS 1.11. -/
theorem integrableOn_radial_besselJ [Nontrivial V] {φ : ℝ → ℂ}
    (hφ : IntegrableOn (fun r => φ r * r ^ (finrank ℝ V - 1)) (Ioi 0)) {ξ : V} (hξ : ξ ≠ 0) :
    IntegrableOn (fun r : ℝ => φ r *
        Complex.besselJ ((finrank ℝ V : ℂ) / 2 - 1) (2 * π * ‖ξ‖ * r) *
          ((r ^ ((finrank ℝ V : ℝ) / 2) : ℝ) : ℂ)) (Ioi 0) := by
  -- BLOCKED: Mathlib's `besselJ` has no bound `|J_ν(t)| t^{1-n/2}` on `(0, ∞)`. Without it the
  -- comparison with `∫ |φ(r)| r^{n-1} dr` does not close.
  sorry

/-- **The Fourier transform of a radial function** (Synopsis 1.11; `GAPS.md` entry 1.11). Let
`n = dim V ≥ 1` and `∫₀^∞ |φ(r)| r^{n-1} dr < ∞`. Then for `ξ ≠ 0`,
`𝓕(φ(‖·‖))(ξ) = 2π ‖ξ‖^{1-n/2} ∫₀^∞ φ(r) J_{n/2-1}(2π‖ξ‖r) r^{n/2} dr`. At `ξ = 0` the
transform is `∫ φ(‖x‖) dx`. Grafakos, *Classical Fourier Analysis*, Appendix B.5, p. 577;
Serov, Lemma 21.1, p. 193; proved in lean-SFVK as `SFVK.MotionGroups.fourier_radial`. -/
theorem fourier_radial [Nontrivial V] (φ : ℝ → ℂ)
    (hφ : IntegrableOn (fun r => φ r * r ^ (finrank ℝ V - 1)) (Ioi 0)) {ξ : V} (hξ : ξ ≠ 0) :
    𝓕 (fun x : V => φ ‖x‖) ξ =
      2 * π * ((‖ξ‖ ^ (1 - (finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) *
        ∫ r in Ioi (0 : ℝ), φ r *
          Complex.besselJ ((finrank ℝ V : ℂ) / 2 - 1) (2 * π * ‖ξ‖ * r) *
            ((r ^ ((finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) := by
  -- BLOCKED: the reduction of a radial Fourier integral to `besselJ` is the angular integral in
  -- polar coordinates. lean-SFVK's `SFVK.MotionGroups.fourier_radial` is not a dependency, and
  -- Mathlib has no such formula.
  sorry

end SFIT.Fourier
