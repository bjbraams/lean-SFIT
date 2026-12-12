/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import DLMF.Bessel.Basic.Definitions
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DLMF.Bessel.KIntegralKernel
import DLMF.Bessel.KIntegralRep
import DLMF.Bessel.Basic.SecondKind
import Mathlib.Analysis.Complex.RealDeriv
import DLMFMathlib.Analysis.Integral.HyperbolicLaplace

/-!
# The Macdonald function at complex order on the positive axis

The kernels of the Kontorovich–Lebedev transform (synopsis 11.1) and of the Lebedev–Skalskaya
transforms (synopsis 11.12), as real-variable abbreviations of lean-DLMF's Macdonald function
`DLMF.Bessel.besselK` (DLMF normalization, every complex order, integer orders by the limit in
the order):

* `besselKIndex τ x = Re K_{iτ}(x)`, which is `K_{iτ}(x)` itself for `x > 0`;
* `besselKReal a τ x = Re K_{a+iτ}(x)` and `besselKImag a τ x = Im K_{a+iτ}(x)`.

For `x > 0` they have the integral representations
`K_{iτ}(x) = ∫₀^∞ e^{-x cosh u} cos(τu) du` (Yakubovich (1.98), p. 14),
`Re K_{a+iτ}(x) = ∫₀^∞ e^{-x cosh v} cosh(av) cos(τv) dv` and
`Im K_{a+iτ}(x) = ∫₀^∞ e^{-x cosh v} sinh(av) sin(τv) dv` (Yakubovich (6.1)–(6.2), p. 171),
from lean-DLMF's proved `DLMF.Bessel.besselK_eq_integral_cosh` (DLMF 10.32.9). For `x ≤ 0` the
values are the real and imaginary parts of lean-DLMF's continuation, which no theorem uses.

## Main results

* `SFIT.IndexTransforms.besselKIndex_eq_integral`, `ofReal_besselKIndex` (realness).
* `SFIT.IndexTransforms.besselKIndex_neg`: evenness in `τ`.
* `SFIT.IndexTransforms.abs_besselKIndex_le`: `|K_{iτ}(x)| ≤ K_0(x)`.
* `SFIT.IndexTransforms.besselKIndex_ode`: `x²K'' + xK' - (x² - τ²)K = 0` for every real `τ`,
  including `τ = 0`.
* `SFIT.IndexTransforms.hasDerivAt_mul_deriv_besselKIndex`: `(x K')' = (x - τ²/x) K`.
* `SFIT.IndexTransforms.continuousAt_besselKIndex`, `continuousOn_besselKIndex` (in `x`) and
  `continuous_besselKIndex` (in `τ`).
* `SFIT.IndexTransforms.besselKReal_eq_integral`, `besselKImag_eq_integral` and the bounds
  `abs_besselKReal_le`, `abs_besselKImag_le` by `K_a(x)` (synopsis 11.12).

GAPS 11.1 and 11.12.
-/

public section

open Complex MeasureTheory Set Filter
open scoped Real Topology

noncomputable section

namespace SFIT.IndexTransforms

/-- The kernel `K_{iτ}(x)` of the Kontorovich–Lebedev transform (synopsis 11.1; Yakubovich
(1.98), p. 14), the real part of lean-DLMF's `besselK (iτ) x`. For `x > 0` the Macdonald function
of imaginary order is real (`ofReal_besselKIndex`) and equals
`∫₀^∞ e^{-x cosh u} cos(τu) du` (`besselKIndex_eq_integral`); for `x ≤ 0` the value is not used.
GAPS 11.1. -/
@[expose]
def besselKIndex (τ x : ℝ) : ℝ := (DLMF.Bessel.besselK (τ * I) x).re

/-- The real kernel takes the real part of the Macdonald function of order `iτ`. GAPS 11.1,
Synopsis 11.1; Yakubovich (1.98), p. 14. -/
theorem besselKIndex_def (τ x : ℝ) : besselKIndex τ x = (DLMF.Bessel.besselK (τ * I) x).re :=
  rfl

/-- The real part `Re K_{a+iτ}(x)` of the Macdonald function, the kernel of the Lebedev–Skalskaya
transform `𝓚^{Re}` (synopsis 11.12; Yakubovich (6.1), p. 171). For `x > 0` it equals
`∫₀^∞ e^{-x cosh v} cosh(av) cos(τv) dv` (`besselKReal_eq_integral`). GAPS 11.12. -/
@[expose]
def besselKReal (a τ x : ℝ) : ℝ := (DLMF.Bessel.besselK (a + τ * I) x).re

/-- The cosine kernel takes the real part of `K` at order `a+iτ`. GAPS 11.12, Synopsis 11.12;
Yakubovich (6.1), p. 171. -/
theorem besselKReal_def (a τ x : ℝ) :
    besselKReal a τ x = (DLMF.Bessel.besselK (a + τ * I) x).re :=
  rfl

/-- The imaginary part `Im K_{a+iτ}(x)` of the Macdonald function, the kernel of the
Lebedev–Skalskaya transform `𝓚^{Im}` (synopsis 11.12; Yakubovich (6.2), p. 171). For `x > 0` it
equals `∫₀^∞ e^{-x cosh v} sinh(av) sin(τv) dv` (`besselKImag_eq_integral`). GAPS 11.12. -/
@[expose]
def besselKImag (a τ x : ℝ) : ℝ := (DLMF.Bessel.besselK (a + τ * I) x).im

/-- The sine kernel takes the imaginary part of `K` at order `a+iτ`. GAPS 11.12, Synopsis 11.12;
Yakubovich (6.2), p. 171. -/
theorem besselKImag_def (a τ x : ℝ) :
    besselKImag a τ x = (DLMF.Bessel.besselK (a + τ * I) x).im :=
  rfl

/-- `K_{iτ} = Re K_{0+iτ}`. GAPS 11.1, Synopsis 11.1. -/
theorem besselKIndex_eq_besselKReal (τ x : ℝ) : besselKIndex τ x = besselKReal 0 τ x := by
  simp [besselKIndex_def, besselKReal_def]

/-- **Evenness in the index**: `K_{-iτ}(x) = K_{iτ}(x)`, from `K_{-ν} = K_ν` (DLMF 10.27.3).
GAPS 11.1, Synopsis 11.1; Yakubovich (1.98), p. 14. -/
@[simp]
theorem besselKIndex_neg (τ x : ℝ) : besselKIndex (-τ) x = besselKIndex τ x := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · simp
  have hni : ∀ ν : ℂ, (ν = τ * I ∨ ν = -τ * I) → ∀ k : ℤ, ν ≠ k := by
    rintro ν hν k rfl
    rcases hν with h | h <;>
    · have := congrArg Complex.im h
      simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, neg_mul,
        neg_im, intCast_im] at this
      exact hτ (by linarith)
  rw [besselKIndex_def, besselKIndex_def, ofReal_neg,
    DLMF.Bessel.besselK_eq_of_not_int (hni _ (Or.inr rfl)),
    DLMF.Bessel.besselK_eq_of_not_int (hni _ (Or.inl rfl))]
  simp only [DLMF.Bessel.besselE_def, neg_mul, neg_neg, Complex.sin_neg]
  congr 1
  ring

/-- `|sinh(av)| |sin(τv)| ≤ cosh(av)`, from `Real.abs_sinh_le_cosh`. GAPS 11.12,
Synopsis 11.12. -/
private theorem abs_sinh_mul_abs_sin_le_cosh (a τ v : ℝ) :
    |Real.sinh (a * v)| * |Real.sin (τ * v)| ≤ Real.cosh (a * v) :=
  (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
    (Real.abs_sinh_le_cosh _)

/-- The majorant `t ↦ e^{-x cosh t} cosh(at)` is integrable on `ℝ` for `x > 0`. GAPS 11.12,
Synopsis 11.12. -/
theorem integrable_exp_neg_mul_cosh_mul_cosh (a : ℝ) {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : ℝ => Real.exp (-(x * Real.cosh t)) * Real.cosh (a * t)) := by
  refine (DLMF.Bessel.BesselKIntegral.integrable_exp_neg_mul_cosh_add (M := |a|) hx).mono'
    (by fun_prop) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  calc Real.cosh (a * t) ≤ Real.exp |a * t| := DLMF.Bessel.BesselKIntegral.cosh_le_exp_abs _
    _ = Real.exp (|a| * |t|) := by rw [abs_mul]

/-- Integrability of `e^{-x cosh v} cosh(av) cos(τv)` on `(0, ∞)` for `x > 0`. GAPS 11.12,
Synopsis 11.12. -/
theorem integrableOn_besselKReal_integrand (a τ : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun v : ℝ => Real.exp (-(x * Real.cosh v)) * Real.cosh (a * v) *
      Real.cos (τ * v)) (Ioi 0) := by
  refine ((integrable_exp_neg_mul_cosh_mul_cosh a hx).mono' (by fun_prop)
    (Eventually.of_forall fun t => ?_)).integrableOn
  rw [norm_mul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (by simpa using Real.abs_cos_le_one (τ * t))

/-- Integrability of `e^{-x cosh v} sinh(av) sin(τv)` on `(0, ∞)` for `x > 0`. GAPS 11.12,
Synopsis 11.12. -/
theorem integrableOn_besselKImag_integrand (a τ : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun v : ℝ => Real.exp (-(x * Real.cosh v)) * Real.sinh (a * v) *
      Real.sin (τ * v)) (Ioi 0) := by
  refine ((integrable_exp_neg_mul_cosh_mul_cosh a hx).mono' (by fun_prop)
    (Eventually.of_forall fun t => ?_)).integrableOn
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc,
    Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_sinh_mul_abs_sin_le_cosh a τ t) (Real.exp_pos _).le

/-- The integral representation of `K_{a+iτ}(x)`, `x > 0`, split into real and imaginary parts
(Yakubovich (6.1)–(6.2), p. 171), from `DLMF.Bessel.besselK_eq_integral_cosh`. GAPS 11.12,
Synopsis 11.12. -/
theorem besselK_add_mul_I_eq_integral (a τ : ℝ) {x : ℝ} (hx : 0 < x) :
    DLMF.Bessel.besselK (a + τ * I) x =
      ((∫ v in Ioi (0 : ℝ), Real.exp (-(x * Real.cosh v)) * Real.cosh (a * v) *
          Real.cos (τ * v) : ℝ) : ℂ) +
        I * ((∫ v in Ioi (0 : ℝ), Real.exp (-(x * Real.cosh v)) * Real.sinh (a * v) *
          Real.sin (τ * v) : ℝ) : ℂ) := by
  rw [DLMF.Bessel.besselK_eq_integral_cosh _ (by simpa using hx), ← integral_complex_ofReal,
    ← integral_complex_ofReal, ← integral_const_mul, ← integral_add]
  · refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    rw [show ((a : ℂ) + τ * I) * v = (a * v : ℝ) + ((τ * v : ℝ) : ℂ) * I by push_cast; ring,
      Complex.cosh_add, cosh_mul_I, sinh_mul_I, ← ofReal_cosh, ← ofReal_sinh, ← ofReal_cos,
      ← ofReal_sin]
    push_cast
    ring
  · exact (integrableOn_besselKReal_integrand a τ hx).ofReal
  · exact (integrableOn_besselKImag_integrand a τ hx).ofReal.const_mul I

/-- **Integral representation of `Re K_{a+iτ}`**: for `x > 0`,
`Re K_{a+iτ}(x) = ∫₀^∞ e^{-x cosh v} cosh(av) cos(τv) dv`. GAPS 11.12, Synopsis 11.12; Yakubovich
(6.1), p. 171. -/
theorem besselKReal_eq_integral (a τ : ℝ) {x : ℝ} (hx : 0 < x) :
    besselKReal a τ x = ∫ v in Ioi (0 : ℝ), Real.exp (-(x * Real.cosh v)) * Real.cosh (a * v) *
      Real.cos (τ * v) := by
  rw [besselKReal_def, besselK_add_mul_I_eq_integral a τ hx]
  simp

/-- **Integral representation of `Im K_{a+iτ}`**: for `x > 0`,
`Im K_{a+iτ}(x) = ∫₀^∞ e^{-x cosh v} sinh(av) sin(τv) dv`. GAPS 11.12, Synopsis 11.12; Yakubovich
(6.2), p. 171. -/
theorem besselKImag_eq_integral (a τ : ℝ) {x : ℝ} (hx : 0 < x) :
    besselKImag a τ x = ∫ v in Ioi (0 : ℝ), Real.exp (-(x * Real.cosh v)) * Real.sinh (a * v) *
      Real.sin (τ * v) := by
  rw [besselKImag_def, besselK_add_mul_I_eq_integral a τ hx]
  simp

/-- **Integral representation of `K_{iτ}`**: for `x > 0`,
`K_{iτ}(x) = ∫₀^∞ e^{-x cosh u} cos(τu) du`. GAPS 11.1, Synopsis 11.1; Yakubovich (1.98), p. 14. -/
theorem besselKIndex_eq_integral (τ : ℝ) {x : ℝ} (hx : 0 < x) :
    besselKIndex τ x = ∫ u in Ioi (0 : ℝ), Real.exp (-(x * Real.cosh u)) * Real.cos (τ * u) := by
  rw [besselKIndex_eq_besselKReal, besselKReal_eq_integral 0 τ hx]
  simp

/-- Integrability of `e^{-x cosh u} cos(τu)` on `(0, ∞)` for `x > 0`. GAPS 11.1, Synopsis 11.1. -/
theorem integrableOn_besselKIndex_integrand (τ : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u : ℝ => Real.exp (-(x * Real.cosh u)) * Real.cos (τ * u)) (Ioi 0) := by
  simpa using integrableOn_besselKReal_integrand 0 τ hx

/-- **Realness of `K_{iτ}`**: for `x > 0` the Macdonald function of imaginary order is real,
`K_{iτ}(x) = besselKIndex τ x`. GAPS 11.1, Synopsis 11.1; Yakubovich (1.98), p. 14. -/
theorem ofReal_besselKIndex (τ : ℝ) {x : ℝ} (hx : 0 < x) :
    (besselKIndex τ x : ℂ) = DLMF.Bessel.besselK (τ * I) x := by
  have h := besselK_add_mul_I_eq_integral 0 τ hx
  simp only [ofReal_zero, zero_add, zero_mul, Real.sinh_zero, mul_zero, zero_mul,
    integral_zero, ofReal_zero, mul_zero, add_zero] at h
  rw [h, besselKIndex_eq_besselKReal, besselKReal_eq_integral 0 τ hx]
  simp

/-- **The bound `|K_{iτ}(x)| ≤ K_0(x)`**: for `x > 0` and real `τ`. GAPS 11.1, Synopsis 11.1;
Yakubovich (1.100), p. 15, at `δ = 0`. -/
theorem abs_besselKIndex_le (τ : ℝ) {x : ℝ} (hx : 0 < x) :
    |besselKIndex τ x| ≤ besselKIndex 0 x := by
  have hint : IntegrableOn (fun u : ℝ => Real.exp (-(x * Real.cosh u))) (Ioi 0) := by
    simpa using integrableOn_besselKIndex_integrand 0 hx
  rw [besselKIndex_eq_integral τ hx, besselKIndex_eq_integral 0 hx]
  simp only [zero_mul, Real.cos_zero, mul_one]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) hint (Eventually.of_forall fun u => ?_))
  simp only [abs_mul, Real.abs_exp]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

/-- **Bound for `Re K_{a+iτ}`**: for `x > 0`, `|Re K_{a+iτ}(x)| ≤ K_a(x) = Re K_{a+0i}(x)`.
GAPS 11.12, Synopsis 11.12; Yakubovich (6.3), p. 171. -/
theorem abs_besselKReal_le (a τ : ℝ) {x : ℝ} (hx : 0 < x) :
    |besselKReal a τ x| ≤ besselKReal a 0 x := by
  rw [besselKReal_eq_integral a τ hx, besselKReal_eq_integral a 0 hx]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) (integrableOn_besselKReal_integrand a 0 hx)
    (Eventually.of_forall fun u => ?_))
  simp only [zero_mul, Real.cos_zero, mul_one, abs_mul, Real.abs_exp,
    abs_of_pos (Real.cosh_pos _)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

/-- **Bound for `Im K_{a+iτ}`**: for `x > 0`, `|Im K_{a+iτ}(x)| ≤ K_a(x) = Re K_{a+0i}(x)`.
GAPS 11.12, Synopsis 11.12; Yakubovich (6.3), p. 171. -/
theorem abs_besselKImag_le (a τ : ℝ) {x : ℝ} (hx : 0 < x) :
    |besselKImag a τ x| ≤ besselKReal a 0 x := by
  rw [besselKImag_eq_integral a τ hx, besselKReal_eq_integral a 0 hx]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) (integrableOn_besselKReal_integrand a 0 hx)
    (Eventually.of_forall fun u => ?_))
  simp only [zero_mul, Real.cos_zero, mul_one, abs_mul, Real.abs_exp]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_sinh_mul_abs_sin_le_cosh a τ u) (Real.exp_pos _).le

/-! ### Derivatives and the modified Bessel equation -/

/-- On the right half-plane `K_ν = ½ Ψ₀(ν, ·)`, with lean-DLMF's moment integral. GAPS 11.1,
Synopsis 11.1. -/
private theorem besselK_eq_half_moment (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    DLMF.Bessel.besselK ν z = 1 / 2 * DLMF.Bessel.besselKMoment 0 ν z := by
  rw [DLMF.Bessel.besselK_eq_half_integral ν hz]
  simp [DLMF.Bessel.besselKMoment, DLMF.Bessel.besselKKernel]

/-- The real part of `½ (-1)^j Ψ_j(iτ, ·)` has real derivative the real part of
`½ (-1)^{j+1} Ψ_{j+1}(iτ, ·)`. GAPS 11.1, Synopsis 11.1. -/
private theorem hasDerivAt_re_moment (j : ℕ) (ν : ℂ) (c : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => (c * DLMF.Bessel.besselKMoment j ν t).re)
      (c * -DLMF.Bessel.besselKMoment (j + 1) ν x).re x :=
  ((DLMF.Bessel.hasDerivAt_besselKMoment j ν (by simpa using hx)).const_mul c).real_of_complex

/-- **Derivative of `K_{iτ}`**: for `x > 0`, `K_{iτ}'(x) = Re(-½ Ψ₁(iτ, x))`, with lean-DLMF's
moment `Ψ₁(ν, x) = ∫_ℝ cosh t e^{-x cosh t + νt} dt`. GAPS 11.1, Synopsis 11.1. -/
theorem hasDerivAt_besselKIndex (τ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselKIndex τ)
      (1 / 2 * -DLMF.Bessel.besselKMoment 1 (τ * I) x).re x := by
  refine (hasDerivAt_re_moment 0 (τ * I) (1 / 2) hx).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with t ht
  rw [besselKIndex_def, besselK_eq_half_moment _ (by simpa using ht)]

/-- The derivative of `K_{iτ}` on `(0, ∞)`. GAPS 11.1, Synopsis 11.1. -/
theorem deriv_besselKIndex (τ : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (besselKIndex τ) x = (1 / 2 * -DLMF.Bessel.besselKMoment 1 (τ * I) x).re :=
  (hasDerivAt_besselKIndex τ hx).deriv

/-- The second derivative of `K_{iτ}`: for `x > 0`, `K_{iτ}''(x) = Re(½ Ψ₂(iτ, x))`. GAPS 11.1,
Synopsis 11.1. -/
theorem hasDerivAt_deriv_besselKIndex (τ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (besselKIndex τ))
      (1 / 2 * DLMF.Bessel.besselKMoment 2 (τ * I) x).re x := by
  have h := hasDerivAt_re_moment 1 (τ * I) (-(1 / 2)) hx
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hx] with t ht
    rw [deriv_besselKIndex τ ht]
    congr 1
    ring
  · congr 1
    ring

/-- **The modified Bessel equation for `K_{iτ}`**: for every real `τ`, including `τ = 0`, and
`x > 0`, `x² K_{iτ}''(x) + x K_{iτ}'(x) - (x² - τ²) K_{iτ}(x) = 0`. The proof uses lean-DLMF's
moment equation `DLMF.Bessel.besselKMoment_ode`, which holds for every complex order, and so avoids
the integer-order limit at `τ = 0`. GAPS 11.1, Synopsis 11.1; DLMF 10.25.1. -/
theorem besselKIndex_ode (τ : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ 2 * iteratedDeriv 2 (besselKIndex τ) x + x * deriv (besselKIndex τ) x -
      (x ^ 2 - τ ^ 2) * besselKIndex τ x = 0 := by
  have hx' : 0 < (x : ℂ).re := by simpa using hx
  rw [iteratedDeriv_succ, iteratedDeriv_one, (hasDerivAt_deriv_besselKIndex τ hx).deriv,
    deriv_besselKIndex τ hx, besselKIndex_def, besselK_eq_half_moment _ hx']
  have hode := DLMF.Bessel.besselKMoment_ode (τ * I) hx'
  have key : ((x ^ 2 : ℝ) : ℂ) * (1 / 2 * DLMF.Bessel.besselKMoment 2 (τ * I) x) +
      (x : ℂ) * (1 / 2 * -DLMF.Bessel.besselKMoment 1 (τ * I) x) -
      ((x ^ 2 - τ ^ 2 : ℝ) : ℂ) * (1 / 2 * DLMF.Bessel.besselKMoment 0 (τ * I) x) = 0 := by
    push_cast
    linear_combination (1 / 2 : ℂ) * hode +
      (1 / 2 : ℂ) * τ ^ 2 * DLMF.Bessel.besselKMoment 0 (τ * I) x * I_sq
  have := congrArg Complex.re key
  simpa only [sub_re, add_re, re_ofReal_mul, zero_re] using this

/-- **Self-adjoint form of the modified Bessel equation** for `K_{iτ}`: for `x > 0`,
`d/dx (x K_{iτ}'(x)) = (x - τ²/x) K_{iτ}(x)`. GAPS 11.1, Synopsis 11.1. -/
theorem hasDerivAt_mul_deriv_besselKIndex (τ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => t * deriv (besselKIndex τ) t)
      ((x - τ ^ 2 / x) * besselKIndex τ x) x := by
  have h := (hasDerivAt_id x).mul (hasDerivAt_deriv_besselKIndex τ hx)
  refine h.congr_deriv ?_
  have hode := besselKIndex_ode τ hx
  rw [iteratedDeriv_succ, iteratedDeriv_one, (hasDerivAt_deriv_besselKIndex τ hx).deriv] at hode
  simp only [id, one_mul]
  set B := (1 / 2 * DLMF.Bessel.besselKMoment 2 (τ * I) x).re
  field_simp
  linear_combination hode

/-! ### Continuity -/

/-- For `x > 0`, `K_{iτ}` is continuous at `x`. GAPS 11.2, Synopsis 11.2. -/
theorem continuousAt_besselKIndex (τ : ℝ) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (besselKIndex τ) x :=
  (hasDerivAt_besselKIndex τ hx).continuousAt

/-- `K_{iτ}` is continuous on `(0, ∞)`. GAPS 11.2, Synopsis 11.2. -/
theorem continuousOn_besselKIndex (τ : ℝ) : ContinuousOn (besselKIndex τ) (Ioi 0) :=
  fun _ hx => (continuousAt_besselKIndex τ hx).continuousWithinAt

/-- For `x > 0`, `τ ↦ K_{iτ}(x)` is continuous, by dominated convergence in the cosine
representation. GAPS 11.2, Synopsis 11.2. -/
theorem continuous_besselKIndex {x : ℝ} (hx : 0 < x) :
    Continuous fun τ : ℝ => besselKIndex τ x := by
  have h : Continuous fun τ : ℝ =>
      ∫ u in Ioi (0 : ℝ), Real.exp (-(x * Real.cosh u)) * Real.cos (τ * u) := by
    refine continuous_of_dominated (bound := fun u => Real.exp (-(x * Real.cosh u)))
      (fun τ => (by fun_prop : Continuous fun u : ℝ =>
        Real.exp (-(x * Real.cosh u)) * Real.cos (τ * u)).aestronglyMeasurable)
      (fun τ => Eventually.of_forall fun u => ?_)
      (by simpa [IntegrableOn] using integrableOn_besselKIndex_integrand 0 hx)
      (Eventually.of_forall fun u => by fun_prop)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  exact h.congr fun τ => (besselKIndex_eq_integral τ hx).symm

end SFIT.IndexTransforms
