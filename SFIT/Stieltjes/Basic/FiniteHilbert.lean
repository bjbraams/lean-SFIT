/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Hilbert.Basic.PrincipalValue
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The finite Hilbert transform and Legendre polynomials

The finite Hilbert transform on `(-1, 1)` is
$$\mathcal T f(x) = \frac1\pi\,\mathrm{p.v.}\int_{-1}^1 \frac{f(y)}{x - y}\,dy
  = H(f \mathbf 1_{(-1,1)})(x),$$
the Hilbert transform of the restriction of `f` to `(-1, 1)` (King, *Hilbert Transforms*,
Vol. 1, (11.2), p. 521). Values outside `(-1, 1)` are those of `H` and are not used. Value
statements are made with `SFIT.Hilbert.HasHilbertTransformAt` for the indicator, because
`finiteHilbertTransform f x = 0` also holds, as a junk value, where the principal value fails
to exist.

The Legendre polynomial `P_n` is built from Mathlib's shifted Legendre polynomial:
`Polynomial.shiftedLegendre n` evaluates at `u` to `P_n(1 - 2u)`, so
`P_n(x) = shiftedLegendre n ((1 - x)/2)`.

## Main definitions

* `finiteHilbertTransform`, `legendreP`, and the airfoil solution formula `airfoilSolution` of
  synopsis 9.15.

GAPS entries 9.12, 9.13 and 9.15; synopsis 9.12–9.15.
-/

public section

noncomputable section

open Set Polynomial
open scoped Real

namespace SFIT.Stieltjes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The finite Hilbert transform `𝒯f(x) = π⁻¹ p.v.∫_{-1}^1 f(y)/(x - y) dy`, defined as
`H(f 𝟙_{(-1,1)})`; junk value `0` where the principal value does not exist. Synopsis 9.12;
King, *Hilbert Transforms*, Vol. 1, (11.2), p. 521. GAPS 9.12. -/
@[expose]
def finiteHilbertTransform (f : ℝ → E) : ℝ → E :=
  SFIT.Hilbert.hilbertTransform ((Ioo (-1 : ℝ) 1).indicator f)

/-- The defining formula of `finiteHilbertTransform`. GAPS and Synopsis 9.12. -/
theorem finiteHilbertTransform_apply (f : ℝ → E) (x : ℝ) :
    finiteHilbertTransform f x =
      SFIT.Hilbert.hilbertTransform ((Ioo (-1 : ℝ) 1).indicator f) x :=
  rfl

/-- The finite Hilbert transform only depends on the values of `f` on `(-1, 1)`.
GAPS and Synopsis 9.12. -/
theorem finiteHilbertTransform_congr {f g : ℝ → E} (h : EqOn f g (Ioo (-1) 1)) :
    finiteHilbertTransform f = finiteHilbertTransform g := by
  simp only [finiteHilbertTransform, indicator_congr h]

/-- The Legendre polynomial `P_n` on `[-1, 1]`, `P_n(x) = shiftedLegendre n ((1 - x)/2)`, with
real coefficients. Synopsis 9.13. GAPS 9.13. -/
@[expose]
def legendreP (n : ℕ) : ℝ[X] :=
  ((shiftedLegendre n).map (Int.castRingHom ℝ)).comp (C (1 / 2 : ℝ) * (1 - X))

/-- The defining formula of `legendreP`. GAPS and Synopsis 9.13. -/
theorem legendreP_def (n : ℕ) :
    legendreP n = ((shiftedLegendre n).map (Int.castRingHom ℝ)).comp (C (1 / 2 : ℝ) * (1 - X)) :=
  rfl

/-- The value of `legendreP n` at `x` is the value of `shiftedLegendre n` at `(1 - x)/2`.
GAPS and Synopsis 9.13. -/
theorem eval_legendreP (n : ℕ) (x : ℝ) :
    (legendreP n).eval x = ((shiftedLegendre n).map (Int.castRingHom ℝ)).eval ((1 - x) / 2) := by
  simp only [legendreP, eval_comp, eval_mul, eval_C, eval_sub, eval_one, eval_X]
  ring_nf

/-- The normalization `P_n(1) = 1`. GAPS and Synopsis 9.13. -/
@[simp]
theorem eval_one_legendreP (n : ℕ) : (legendreP n).eval 1 = 1 := by
  rw [eval_legendreP, sub_self, zero_div, ← coeff_zero_eq_eval_zero, coeff_map,
    coeff_shiftedLegendre]
  simp

/-- `P_0 = 1`. GAPS and Synopsis 9.13. -/
@[simp]
theorem legendreP_zero : legendreP 0 = 1 := by
  simp [legendreP, shiftedLegendre]

/-- `P_1 = X`. GAPS and Synopsis 9.13. -/
@[simp]
theorem legendreP_one : legendreP 1 = X := by
  simp only [legendreP, shiftedLegendre, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty]
  have h2 : (C (2⁻¹ : ℝ) : ℝ[X]) * 2 = 1 := by
    rw [← map_ofNat C 2, ← C_mul]; norm_num
  simp
  linear_combination (X - 1) * h2

/-- The airfoil solution formula of synopsis 9.15,
`f(x) = C/√(1 - x²) - 𝒯[√(1 - s²) g](x)/√(1 - x²)`. Outside `(-1, 1)` the square root vanishes
and the formula has the junk value `0`; it is only used on `(-1, 1)`. Synopsis 9.15; King,
*Hilbert Transforms*, Vol. 1, §11.4, (11.53)–(11.63), pp. 530–531. GAPS 9.15. -/
@[expose]
def airfoilSolution (C : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  C / √(1 - x ^ 2) - finiteHilbertTransform (fun s => √(1 - s ^ 2) * g s) x / √(1 - x ^ 2)

/-- The defining formula of `airfoilSolution`. GAPS and Synopsis 9.15. -/
theorem airfoilSolution_def (C : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    airfoilSolution C g x =
      C / √(1 - x ^ 2) - finiteHilbertTransform (fun s => √(1 - s ^ 2) * g s) x / √(1 - x ^ 2) :=
  rfl

end SFIT.Stieltjes
