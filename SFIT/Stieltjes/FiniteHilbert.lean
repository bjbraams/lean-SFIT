/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Stieltjes.Basic.FiniteHilbert
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import SFIT.Hilbert.Pairs

/-!
# The finite Hilbert transform: values, Chebyshev and Legendre relations, airfoil equation

Synopsis items 9.12, 9.13 and 9.15 for the finite Hilbert transform
`𝒯f(x) = π⁻¹ p.v.∫_{-1}^1 f(y)/(x - y) dy = H(f 𝟙_{(-1,1)})(x)`. Value statements are made with
`SFIT.Hilbert.HasHilbertTransformAt` for the restricted function, which also asserts existence
of the principal value.

## Main results

* Proved: `hasHilbertTransformAt_indicator_one` (`𝒯[1](x) = π⁻¹ log((1 + x)/(1 - x))`),
  `HasHilbertTransformAt.indicator_mul_id` (the rule `𝒯[yf] = x 𝒯f - π⁻¹ ∫_{-1}^1 f`).
* Admitted: a.e. existence and `L^p` boundedness, the values on `(1 - y²)^{∓1/2}`,
  non-injectivity for `p < 2`, the Chebyshev and Legendre relations, and the Tricomi inversion
  of the airfoil equation.

Sources: King, *Hilbert Transforms*, Vol. 1, Chapter 11, (11.2), p. 521, (11.9)–(11.18),
pp. 522–524, §11.4, (11.53)–(11.63), pp. 530–531; Tricomi, *Integral Equations*, §4.3.
The values `𝒯[1]` and `𝒯[yf]` reuse `SFIT.Hilbert.hasHilbertTransformAt_indicator_Icc` and
`SFIT.Hilbert.HasHilbertTransformAt.smul_id`.
-/

public section

open MeasureTheory Filter Set Polynomial
open scoped Real ENNReal

namespace SFIT.Stieltjes

open SFIT.Hilbert (HasHilbertTransformAt)

/-! ### Synopsis 9.12 -/

/-- Synopsis 9.12: `𝒯[1](x) = π⁻¹ log((1 + x)/(1 - x))` for `-1 < x < 1`, the principal value
existing. GAPS entry 9.12; King, *Hilbert Transforms*, Vol. 1, (11.9), p. 522. -/
theorem hasHilbertTransformAt_indicator_one {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ))
      (π⁻¹ * Real.log ((1 + x) / (1 - x))) x := by
  have h := SFIT.Hilbert.hasHilbertTransformAt_indicator_Icc (a := -1) (b := 1) (x := x)
    (by norm_num) (by linarith [hx.1]) (by linarith [hx.2])
  rw [abs_of_pos (by linarith [hx.1] : 0 < x - -1), abs_of_neg (by linarith [hx.2] : x - 1 < 0),
    sub_neg_eq_add, add_comm, neg_sub] at h
  exact (SFIT.Hilbert.hasHilbertTransformAt_congr_ae
    (indicator_ae_eq_of_ae_eq_set Ioo_ae_eq_Icc)).2 h

/-- Synopsis 9.12: if `f ∈ L¹(-1, 1)` and `𝒯f(x) = L`, then
`𝒯[y f](x) = x L - π⁻¹ ∫_{-1}^1 f`. GAPS entry 9.12; King, *Hilbert Transforms*, Vol. 1,
(11.18), p. 524. -/
theorem HasHilbertTransformAt.indicator_mul_id {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo (-1) 1))
    {L x : ℝ} (h : HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator f) L x) :
    HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun y => y * f y)
      (x * L - π⁻¹ * ∫ y in (-1 : ℝ)..1, f y) x := by
  have h' := h.smul_id ((integrable_indicator_iff measurableSet_Ioo).2 hf)
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num)] at h'
  convert h' using 1
  funext y
  by_cases hy : y ∈ Ioo (-1 : ℝ) 1 <;> simp [hy]

/-- Synopsis 9.12: for `f ∈ L^p(-1, 1)`, `1 ≤ p < ∞`, the principal value `𝒯f(x)` exists for
almost every `x`. GAPS entry 9.12; King, *Hilbert Transforms*, Vol. 1, §11.2, p. 521. -/
theorem ae_hasHilbertTransformAt_indicator {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {f : ℝ → ℝ}
    (hf : MemLp f p (volume.restrict (Ioo (-1) 1))) :
    ∀ᵐ x, ∃ L, HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator f) L x := by
  sorry

/-- Synopsis 9.12: for `1 < p < ∞`, `𝒯` is bounded on `L^p(-1, 1)`. GAPS entry 9.12; King,
*Hilbert Transforms*, Vol. 1, §11.2, p. 521. -/
theorem exists_eLpNorm_finiteHilbertTransform_le {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : ℝ → ℝ, MemLp f p (volume.restrict (Ioo (-1) 1)) →
      eLpNorm (finiteHilbertTransform f) p (volume.restrict (Ioo (-1) 1)) ≤
        C * eLpNorm f p (volume.restrict (Ioo (-1) 1)) := by
  sorry

/-- Synopsis 9.12: `𝒯[(1 - y²)^{-1/2}](x) = 0` for `-1 < x < 1`. GAPS entry 9.12; King,
*Hilbert Transforms*, Vol. 1, (11.11), p. 523. -/
theorem hasHilbertTransformAt_indicator_inv_sqrt_one_sub_sq {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun y => (√(1 - y ^ 2))⁻¹) 0 x := by
  sorry

/-- Synopsis 9.12: `𝒯[(1 - y²)^{1/2}](x) = x` for `-1 < x < 1`. GAPS entry 9.12; King,
*Hilbert Transforms*, Vol. 1, (11.12), p. 523. -/
theorem hasHilbertTransformAt_indicator_sqrt_one_sub_sq {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun y => √(1 - y ^ 2)) x x := by
  sorry

/-- Synopsis 9.12: `𝒯` is not injective on `L^p(-1, 1)` for `1 ≤ p < 2`: there is a nonzero
`f ∈ L^p(-1, 1)` (namely `(1 - y²)^{-1/2}`) with `𝒯f = 0` on `(-1, 1)`. GAPS entry 9.12; King,
*Hilbert Transforms*, Vol. 1, §11.2, p. 523. -/
theorem not_injective_finiteHilbertTransform {p : ℝ≥0∞} (hp : p < 2) :
    ∃ f : ℝ → ℝ, MemLp f p (volume.restrict (Ioo (-1) 1)) ∧
      ¬ (f =ᵐ[volume.restrict (Ioo (-1) 1)] 0) ∧
      ∀ x ∈ Ioo (-1 : ℝ) 1, HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator f) 0 x := by
  sorry

/-! ### Synopsis 9.13 -/

/-- Synopsis 9.13: `𝒯[T_n(y)(1 - y²)^{-1/2}](x) = -U_{n-1}(x)` for `n ≥ 1`, `-1 < x < 1`.
GAPS entry 9.13; King, *Hilbert Transforms*, Vol. 1, (11.14), p. 523. -/
theorem hasHilbertTransformAt_chebyshevT_div_sqrt {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun y =>
        (Chebyshev.T ℝ n).eval y / √(1 - y ^ 2))
      (-(Chebyshev.U ℝ (n - 1 : ℤ)).eval x) x := by
  sorry

/-- Synopsis 9.13: `𝒯[(1 - y²)^{1/2} U_{n-1}(y)](x) = T_n(x)` for `n ≥ 1`, `-1 < x < 1`.
GAPS entry 9.13; King, *Hilbert Transforms*, Vol. 1, (11.15), p. 523. -/
theorem hasHilbertTransformAt_sqrt_mul_chebyshevU {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun y =>
        √(1 - y ^ 2) * (Chebyshev.U ℝ (n - 1 : ℤ)).eval y)
      ((Chebyshev.T ℝ n).eval x) x := by
  sorry

/-- Synopsis 9.13 (Neumann-type formula on the cut): for a polynomial `p` of degree `≤ n` and
`-1 < x < 1`, `𝒯[p P_n](x) = (2/π) p(x) 𝖰_n(x)` with
`𝖰_n(x) = ½ P_n(x) log((1 + x)/(1 - x)) - W_{n-1}(x)`,
`W_{n-1} = ∑_{j=1}^n P_{j-1} P_{n-j}/j`. The case `p = 1` is
`𝖰_n(x) = ½ p.v.∫_{-1}^1 P_n(t)/(x - t) dt`. GAPS entry 9.13; King, *Hilbert Transforms*,
Vol. 1, (11.16)–(11.17), pp. 523–524. -/
theorem hasHilbertTransformAt_mul_legendreP (n : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ n) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun t => (p * legendreP n).eval t)
      (2 / π * p.eval x * (1 / 2 * (legendreP n).eval x * Real.log ((1 + x) / (1 - x)) -
        ∑ j ∈ Finset.Icc 1 n, (legendreP (j - 1)).eval x * (legendreP (n - j)).eval x / j)) x := by
  sorry

/-! ### Synopsis 9.15 -/

/-- Synopsis 9.15 (Tricomi, existence): for `g ∈ L^q(-1, 1)`, `q > 4/3`, and every `C`, the
function `f = C/√(1 - x²) - 𝒯[√(1 - s²) g]/√(1 - x²)` lies in `L^p(-1, 1)` for every
`1 < p < 4/3` and solves the airfoil equation `𝒯f = g` a.e. on `(-1, 1)`. GAPS entry 9.15;
King, *Hilbert Transforms*, Vol. 1, §11.4, (11.53)–(11.58), pp. 530–531. -/
theorem finiteHilbertTransform_airfoilSolution {q : ℝ≥0∞} (hq : 4 / 3 < q) {g : ℝ → ℝ}
    (hg : MemLp g q (volume.restrict (Ioo (-1) 1))) (C : ℝ) :
    (∀ p : ℝ≥0∞, 1 < p → p < 4 / 3 →
        MemLp (airfoilSolution C g) p (volume.restrict (Ioo (-1) 1))) ∧
      finiteHilbertTransform (airfoilSolution C g) =ᵐ[volume.restrict (Ioo (-1) 1)] g := by
  sorry

/-- Synopsis 9.15 (Tricomi, uniqueness up to the null solution): if `f ∈ L^p(-1, 1)`, `p > 1`,
and `𝒯f = g` a.e. on `(-1, 1)`, then `f` is the airfoil solution with
`C = π⁻¹ ∫_{-1}^1 f`. GAPS entry 9.15; King, *Hilbert Transforms*, Vol. 1, §11.4, (11.59),
p. 531. -/
theorem eq_airfoilSolution_of_finiteHilbertTransform_eq {p : ℝ≥0∞} (hp : 1 < p)
    {f g : ℝ → ℝ} (hf : MemLp f p (volume.restrict (Ioo (-1) 1)))
    (hfg : finiteHilbertTransform f =ᵐ[volume.restrict (Ioo (-1) 1)] g) :
    f =ᵐ[volume.restrict (Ioo (-1) 1)] airfoilSolution (π⁻¹ * ∫ x in (-1)..1, f x) g := by
  sorry

/-- Synopsis 9.15 (Kutta form bounded at `-1`): for `g ∈ L^q(-1, 1)`, `q > 4/3`, the function
`f = -√((1 + x)/(1 - x)) 𝒯[√((1 - y)/(1 + y)) g]` is an airfoil solution, with constant
`C = π⁻¹ ∫_{-1}^1 √((1 - y)/(1 + y)) g(y) dy`. GAPS entry 9.15; King, *Hilbert Transforms*,
Vol. 1, (11.60)–(11.62), p. 531. -/
theorem kutta_eq_airfoilSolution {q : ℝ≥0∞} (hq : 4 / 3 < q) {g : ℝ → ℝ}
    (hg : MemLp g q (volume.restrict (Ioo (-1) 1))) :
    (fun x => -√((1 + x) / (1 - x)) *
        finiteHilbertTransform (fun y => √((1 - y) / (1 + y)) * g y) x) =ᵐ[volume.restrict
      (Ioo (-1) 1)] airfoilSolution (π⁻¹ * ∫ y in (-1)..1, √((1 - y) / (1 + y)) * g y) g := by
  sorry

/-- Synopsis 9.15: if `f ∈ L^p(-1, 1)` with `p ≥ 2` and `𝒯f = g` a.e., then
`∫_{-1}^1 g (1 - y²)^{-1/2} = 0` and `f = -√(1 - x²) 𝒯[g (1 - y²)^{-1/2}]` a.e. on `(-1, 1)`.
GAPS entry 9.15; King, *Hilbert Transforms*, Vol. 1, (11.63), p. 531. -/
theorem integral_div_sqrt_eq_zero_and_eq_of_two_le {p : ℝ≥0∞} (hp : 2 ≤ p) {f g : ℝ → ℝ}
    (hf : MemLp f p (volume.restrict (Ioo (-1) 1)))
    (hfg : finiteHilbertTransform f =ᵐ[volume.restrict (Ioo (-1) 1)] g) :
    ∫ y in (-1 : ℝ)..1, g y / √(1 - y ^ 2) = 0 ∧
      f =ᵐ[volume.restrict (Ioo (-1) 1)] fun x =>
        -√(1 - x ^ 2) * finiteHilbertTransform (fun y => g y / √(1 - y ^ 2)) x := by
  sorry

/-- Synopsis 9.15: `𝒯` is injective on `L^p(-1, 1)` for `p ≥ 2`. GAPS entry 9.15; King,
*Hilbert Transforms*, Vol. 1, §11.4, p. 531. -/
theorem ae_eq_zero_of_finiteHilbertTransform_eq_zero {p : ℝ≥0∞} (hp : 2 ≤ p) {f : ℝ → ℝ}
    (hf : MemLp f p (volume.restrict (Ioo (-1) 1)))
    (h0 : finiteHilbertTransform f =ᵐ[volume.restrict (Ioo (-1) 1)] 0) :
    f =ᵐ[volume.restrict (Ioo (-1) 1)] 0 := by
  sorry

end SFIT.Stieltjes
