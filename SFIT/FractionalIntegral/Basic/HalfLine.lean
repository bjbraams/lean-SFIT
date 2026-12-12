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
# Erdélyi–Kober operators and the Abel transform

Operators on functions of `t > 0`, with values in a complex normed space `E` (a real normed space
for the Abel transform). For `0 < re α` and `t > 0`:

* `erdelyiKoberIntegral α η f t`
  `= 2 t^{-2α-2η} / Γ(α) ∫_0^t (t² - r²)^{α-1} r^{2η+1} f(r) dr` (`I^α_η`);
* `erdelyiKoberIntegralRight α η f t`
  `= 2 t^{2η} / Γ(α) ∫_t^∞ (r² - t²)^{α-1} r^{-2α-2η+1} f(r) dr` (`K^α_η`);
* `riemannLiouvilleIntegralSq α f t = 2 / Γ(α) ∫_0^t (t² - r²)^{α-1} r f(r) dr` (`I^α_{+,2}`);
* `weylIntegralSq α f t = 2 / Γ(α) ∫_t^∞ (r² - t²)^{α-1} r f(r) dr` (`I^α_{-,2}`);
* `abelTransform f x = 2 ∫_x^∞ r (r² - x²)^{-1/2} f(r) dr` (`𝒜 f`).

All powers are principal complex powers of positive reals (real powers for the Abel transform).
The integrals are set integrals over `Ioo 0 t` and `Ioi t`; off integrability they are the junk
`0`, and for `t ≤ 0` the values are meaningless; all statements take `t > 0`. At
`α ∈ {0, -1, …}` the factor `Γ(α)⁻¹` vanishes.

Synopsis 13.9 and 13.10; GAPS entries 13.9 and 13.10. Rubin, §2.6.1, (2.6.1)–(2.6.7),
pp. 64–65; Deans in Poularikas, §8.10.2, (8.118c), pp. 8-23–8-24.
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

/-- The Abel transform of a radial profile,
`𝒜 f (x) = 2 ∫_x^∞ r (r² - x²)^{-1/2} f(r) dr`, a set integral over `(x, ∞)` with the real
power. It is meant for `x > 0`; it is the junk `0` where the integrand is not integrable.
Synopsis 13.10; Deans in Poularikas, (8.118c), p. 8-23. GAPS 13.10. -/
@[expose]
def abelTransform {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) (x : ℝ) :
    F :=
  (2 : ℝ) • ∫ r in Ioi x, (r * (r ^ 2 - x ^ 2) ^ (-(1 / 2 : ℝ))) • f r

/-- The defining formula of `abelTransform`. GAPS and Synopsis 13.10. -/
theorem abelTransform_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F)
    (x : ℝ) :
    abelTransform f x = (2 : ℝ) • ∫ r in Ioi x, (r * (r ^ 2 - x ^ 2) ^ (-(1 / 2 : ℝ))) • f r :=
  rfl

end SFIT.FractionalIntegral
