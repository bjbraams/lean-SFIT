/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Erdélyi–Kober operators and the quadratic Riemann–Liouville and Weyl operators

Operators on functions of `t > 0`, with values in a complex normed space `E`. For `0 < re α` and
`t > 0`:

* `erdelyiKoberIntegral α η f t`
  `= 2 t^{-2α-2η} / Γ(α) ∫_0^t (t² - r²)^{α-1} r^{2η+1} f(r) dr` (`I^α_η`);
* `erdelyiKoberIntegralRight α η f t`
  `= 2 t^{2η} / Γ(α) ∫_t^∞ (r² - t²)^{α-1} r^{-2α-2η+1} f(r) dr` (`K^α_η`);
* `riemannLiouvilleIntegralSq α f t = 2 / Γ(α) ∫_0^t (t² - r²)^{α-1} r f(r) dr` (`I^α_{+,2}`);
* `weylIntegralSq α f t = 2 / Γ(α) ∫_t^∞ (r² - t²)^{α-1} r f(r) dr` (`I^α_{-,2}`).

All powers are principal complex powers of positive reals.
The integrals are set integrals over `Ioo 0 t` and `Ioi t`; off integrability they are the junk
`0`, and for `t ≤ 0` the values are meaningless; all statements take `t > 0`. At
`α ∈ {0, -1, …}` the factor `Γ(α)⁻¹` vanishes.

GAPS 13.9, Synopsis 13.9; Rubin, §2.6.1, (2.6.1)–(2.6.7), pp. 64–65, and (2.6.8), p. 65.
-/

public noncomputable section

open MeasureTheory Set

namespace SFIT.FractionalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Erdélyi–Kober operator
`I^α_η f (t) = 2 t^{-2α-2η} / Γ(α) ∫_0^t (t² - r²)^{α-1} r^{2η+1} f(r) dr`, for `0 < re α` and
`t > 0`, with principal complex powers of positive reals. Synopsis 13.9; Rubin, (2.6.1),
p. 64. GAPS 13.9. -/
@[expose]
def erdelyiKoberIntegral (α η : ℂ) (f : ℝ → E) (t : ℝ) : E :=
  (2 * ((t : ℝ) : ℂ) ^ (-2 * α - 2 * η) / Complex.Gamma α) •
    ∫ r in Ioo 0 t, (((t ^ 2 - r ^ 2 : ℝ) : ℂ) ^ (α - 1) * ((r : ℝ) : ℂ) ^ (2 * η + 1)) • f r

/-- The defining formula of `erdelyiKoberIntegral`. GAPS and Synopsis 13.9. -/
theorem erdelyiKoberIntegral_def (α η : ℂ) (f : ℝ → E) (t : ℝ) :
    erdelyiKoberIntegral α η f t =
      (2 * ((t : ℝ) : ℂ) ^ (-2 * α - 2 * η) / Complex.Gamma α) •
        ∫ r in Ioo 0 t, (((t ^ 2 - r ^ 2 : ℝ) : ℂ) ^ (α - 1) * ((r : ℝ) : ℂ) ^ (2 * η + 1)) •
          f r := rfl

/-- The right-sided Erdélyi–Kober operator
`K^α_η f (t) = 2 t^{2η} / Γ(α) ∫_t^∞ (r² - t²)^{α-1} r^{-2α-2η+1} f(r) dr`, for `0 < re α` and
`t > 0`. Synopsis 13.9; Rubin, (2.6.2), p. 64. GAPS 13.9. -/
@[expose]
def erdelyiKoberIntegralRight (α η : ℂ) (f : ℝ → E) (t : ℝ) : E :=
  (2 * ((t : ℝ) : ℂ) ^ (2 * η) / Complex.Gamma α) •
    ∫ r in Ioi t, (((r ^ 2 - t ^ 2 : ℝ) : ℂ) ^ (α - 1) * ((r : ℝ) : ℂ) ^ (-2 * α - 2 * η + 1)) •
      f r

/-- The defining formula of `erdelyiKoberIntegralRight`. GAPS and Synopsis 13.9. -/
theorem erdelyiKoberIntegralRight_def (α η : ℂ) (f : ℝ → E) (t : ℝ) :
    erdelyiKoberIntegralRight α η f t =
      (2 * ((t : ℝ) : ℂ) ^ (2 * η) / Complex.Gamma α) •
        ∫ r in Ioi t, (((r ^ 2 - t ^ 2 : ℝ) : ℂ) ^ (α - 1) *
          ((r : ℝ) : ℂ) ^ (-2 * α - 2 * η + 1)) • f r := rfl

/-- The quadratic Riemann–Liouville operator
`I^α_{+,2} f (t) = 2 / Γ(α) ∫_0^t (t² - r²)^{α-1} r f(r) dr`, for `0 < re α` and `t > 0`.
Synopsis 13.9; Rubin, (2.6.8), p. 65. GAPS 13.9. -/
@[expose]
def riemannLiouvilleIntegralSq (α : ℂ) (f : ℝ → E) (t : ℝ) : E :=
  (2 / Complex.Gamma α) •
    ∫ r in Ioo 0 t, (((t ^ 2 - r ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ)) • f r

/-- The defining formula of `riemannLiouvilleIntegralSq`. GAPS and Synopsis 13.9. -/
theorem riemannLiouvilleIntegralSq_def (α : ℂ) (f : ℝ → E) (t : ℝ) :
    riemannLiouvilleIntegralSq α f t =
      (2 / Complex.Gamma α) •
        ∫ r in Ioo 0 t, (((t ^ 2 - r ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ)) • f r := rfl

/-- The quadratic Weyl operator
`I^α_{-,2} f (t) = 2 / Γ(α) ∫_t^∞ (r² - t²)^{α-1} r f(r) dr`, for `0 < re α` and `t > 0`.
Synopsis 13.9; Rubin, (2.6.8), p. 65. GAPS 13.9. -/
@[expose]
def weylIntegralSq (α : ℂ) (f : ℝ → E) (t : ℝ) : E :=
  (2 / Complex.Gamma α) •
    ∫ r in Ioi t, (((r ^ 2 - t ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ)) • f r

/-- The defining formula of `weylIntegralSq`. GAPS and Synopsis 13.9. -/
theorem weylIntegralSq_def (α : ℂ) (f : ℝ → E) (t : ℝ) :
    weylIntegralSq α f t =
      (2 / Complex.Gamma α) •
        ∫ r in Ioi t, (((r ^ 2 - t ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ)) • f r := rfl

end SFIT.FractionalIntegral
