/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.IndexTransforms.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Plancherel theorems for the Kontorovich–Lebedev and Lebedev–Skalskaya transforms

GAPS entries 11.5 and 11.12; synopsis 11.5, 11.12. Sources: Yakubovich, (2.48)–(2.49), p. 49, and
Theorem 2.4, p. 54 (Kontorovich–Lebedev); Yakubovich, Theorem 6.5, p. 184 (Lebedev–Skalskaya);
Sneddon (6-4-1), p. 362.

Each Plancherel theorem gives a linear isometric equivalence agreeing almost everywhere with
the integral transform when the integral converges absolutely. Agreement on this dense class
determines the extension uniquely.

## Main results (admitted)

* `SFIT.IndexTransforms.exists_kontorovichLebedev_linearIsometryEquiv` (11.5).
* `SFIT.IndexTransforms.integral_mul_conj_eq_integral_kontorovichLebedev` (11.5, Parseval).
* `SFIT.IndexTransforms.exists_lebedevSkalskayaRe_linearIsometryEquiv` (11.12).
-/

public section

open Complex MeasureTheory Set Filter
open scoped Real ENNReal ComplexConjugate

namespace SFIT.IndexTransforms

/-- **Plancherel theorem for the Kontorovich–Lebedev transform**: there is a linear isometry of
`L²((0,∞), x dx)` onto `L²((0,∞), (2/π²) τ sinh(πτ) dτ)` which equals `𝓚f` almost everywhere
whenever `∫₀^∞ K_0(x) ‖f(x)‖ dx < ∞`. GAPS 11.5, Synopsis 11.5; Yakubovich, Theorem 2.4, p. 54. -/
theorem exists_kontorovichLebedev_linearIsometryEquiv :
    ∃ T : Lp ℂ 2 SFIT.Hankel.radialMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 kontorovichLebedevWeight,
      ∀ f : Lp ℂ 2 SFIT.Hankel.radialMeasure,
        IntegrableOn (fun x => besselKIndex 0 x * ‖f x‖) (Ioi 0) →
          (T f : ℝ → ℂ) =ᵐ[kontorovichLebedevWeight] kontorovichLebedev f := by
  sorry

/-- **Parseval relation for the Kontorovich–Lebedev transform**: for `f, g ∈ L²((0,∞), x dx)` whose
transforms converge absolutely (`∫ K_0 ‖f‖ < ∞`, `∫ K_0 ‖g‖ < ∞`),
`∫₀^∞ x f(x) conj g(x) dx = (2/π²) ∫₀^∞ τ sinh(πτ) 𝓚f(τ) conj 𝓚g(τ) dτ`. GAPS 11.5, Synopsis 11.5;
Yakubovich (2.49), p. 49. -/
theorem integral_mul_conj_eq_integral_kontorovichLebedev
    {f g : ℝ → ℂ} (hf : MemLp f 2 SFIT.Hankel.radialMeasure)
    (hg : MemLp g 2 SFIT.Hankel.radialMeasure)
    (hf' : IntegrableOn (fun x => besselKIndex 0 x * ‖f x‖) (Ioi 0))
    (hg' : IntegrableOn (fun x => besselKIndex 0 x * ‖g x‖) (Ioi 0)) :
    ∫ x in Ioi (0 : ℝ), (x : ℂ) * f x * conj (g x) =
      ∫ τ in Ioi (0 : ℝ), ((2 / π ^ 2 * τ * Real.sinh (π * τ) : ℝ) : ℂ) *
        kontorovichLebedev f τ * conj (kontorovichLebedev g τ) := by
  sorry

/-- **Plancherel theorem for the Lebedev–Skalskaya transform**: there is a linear isometry of
`L²(0, ∞)` onto `L²((0,∞), (4/π²) cosh(πτ) dτ)` which equals `𝓚^{Re} f` almost everywhere whenever
`∫₀^∞ K_{1/2}(x) ‖f(x)‖ dx < ∞`. GAPS 11.12, Synopsis 11.12; Yakubovich, Theorem 6.5, p. 184. -/
theorem exists_lebedevSkalskayaRe_linearIsometryEquiv :
    ∃ T : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) ≃ₗᵢ[ℂ] Lp ℂ 2 lebedevSkalskayaWeight,
      ∀ f : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))),
        IntegrableOn (fun x => besselKReal (1 / 2) 0 x * ‖f x‖) (Ioi 0) →
          (T f : ℝ → ℂ) =ᵐ[lebedevSkalskayaWeight] lebedevSkalskayaRe f := by
  sorry

end SFIT.IndexTransforms
