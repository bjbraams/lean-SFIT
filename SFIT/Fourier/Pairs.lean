/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Fourier.Basic
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.Convolution
public import DLMF.Bessel.Basic.Definitions
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Classical Fourier pairs: Bessel, Macdonald, Poisson, hyperbolic and elementary

In the normalization `𝓕 f (ξ) = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx`, `n = dim V`:

* (Synopsis 1.12) the Bochner–Riesz functions `m_a = (1 - ‖x‖²)_+^a`, `Re a > -1`:
  `𝓕 m_a(ξ) = Γ(a+1) π^{-a} J_{n/2+a}(2π‖ξ‖) ‖ξ‖^{-n/2-a}` for `ξ ≠ 0`, with value
  `π^{n/2} Γ(a+1)/Γ(n/2+a+1)` at `0`; the improper transform of `J₀(2πx)` on `ℝ`;
* (Synopsis 1.14) `𝓕[(1 + x²)^{-ν-1/2}](ξ) = 2π^{ν+1/2} Γ(ν+1/2)⁻¹ |ξ|^ν K_ν(2π|ξ|)`, as a
  Lebesgue integral for `Re ν > 0` and as an improper integral for `-1/2 < Re ν ≤ 0`, with
  lean-DLMF's Macdonald function `DLMF.Bessel.besselK`;
* (Synopsis 1.13) `𝓕(e^{-2π‖x‖}) = Γ((n+1)/2) π^{-(n+1)/2} (1 + ‖ξ‖²)^{-(n+1)/2}`, and the
  Poisson kernel: `∫ P_t = 1`, `𝓕 P_t = e^{-2πt‖ξ‖}`, `P_s * P_t = P_{s+t}`;
* (Synopsis 1.15) `𝓕(sech^ν πx)(ξ) = 2^{ν-1} (π Γ(ν))⁻¹ Γ(ν/2 + iξ) Γ(ν/2 - iξ)` and
  `𝓕[sin πa / (2(cosh πx + cos πa))](ξ) = sinh 2πaξ / sinh 2πξ`;
* (Synopsis 1.16) `𝓕 1_{[-1,1]}(ξ) = 2 sinc(2πξ)` and `𝓕 (1 - |x|)_+ (ξ) = sinc(πξ)²`.

The integrability statements are proved; the transform identities are admitted in this file.

`GAPS.md` entries 1.12 and 1.13. Grafakos, *Classical Fourier Analysis*, Appendix B.5,
pp. 577–578, Exercise 2.2.11(b), p. 118, Exercises 2.4.4 and 2.4.6, pp. 143–144;
Oberhettinger, *Tables of Fourier Transforms*, Table I, entries 2.7 and 2.8, p. 8, and 7.1, 7.5,
7.7, p. 33; Davies, *Integral Transforms and Their Applications*, §7.1, example (iv), p. 115;
Stein–Shakarchi, *Fourier Analysis*, Exercise 2, pp. 161–162, and Problem 3(c), p. 171.
-/

public noncomputable section

open MeasureTheory Module Filter Topology Set
open scoped FourierTransform Real

namespace SFIT.Fourier

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-! ### Bochner–Riesz functions and the Bessel function `J₀` -/

/-- **Integrability of the Bochner–Riesz function** (Synopsis 1.12; `GAPS.md` entry 1.12): for
`Re a > -1`, `m_a = (1 - ‖x‖²)_+^a` is integrable on `V`. Grafakos, *Classical Fourier
Analysis*, Appendix B.5, p. 577. -/
theorem integrable_bochnerRiesz {a : ℂ} (ha : -1 < a.re) :
    Integrable (bochnerRiesz (V := V) a) := by
  sorry

/-- **Fourier transform of the Bochner–Riesz function** (Synopsis 1.12(a); `GAPS.md`
entry 1.12): for `Re a > -1` and `ξ ≠ 0`,
`𝓕 m_a(ξ) = Γ(a+1) π^{-a} J_{n/2+a}(2π‖ξ‖) ‖ξ‖^{-n/2-a}`, `n = dim V ≥ 1`. For `a = 0` this is
the transform of the indicator of the unit ball. Grafakos, *Classical Fourier Analysis*,
Appendix B.5, pp. 577–578; for `n = 1`, Oberhettinger, Table I, entry 2.8, p. 8. -/
theorem fourier_bochnerRiesz [Nontrivial V] {a : ℂ} (ha : -1 < a.re) {ξ : V} (hξ : ξ ≠ 0) :
    𝓕 (bochnerRiesz (V := V) a) ξ = Complex.Gamma (a + 1) / (π : ℂ) ^ a *
      Complex.besselJ ((finrank ℝ V : ℂ) / 2 + a) (2 * π * ‖ξ‖) /
        (‖ξ‖ : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + a) := by
  sorry

/-- **The Bochner–Riesz transform at the origin** (Synopsis 1.12(a)): for `Re a > -1`,
`∫ m_a = π^{n/2} Γ(a+1)/Γ(n/2+a+1)`; for `a = 0` this is the volume `π^{n/2}/Γ(n/2+1)` of the
unit ball. Grafakos, *Classical Fourier Analysis*, Appendix B.5, p. 578. -/
theorem fourier_bochnerRiesz_zero {a : ℂ} (ha : -1 < a.re) :
    𝓕 (bochnerRiesz (V := V) a) 0 = (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) *
      Complex.Gamma (a + 1) / Complex.Gamma ((finrank ℝ V : ℂ) / 2 + a + 1) := by
  sorry

/-- **The improper Fourier transform of `J₀(2πx)`** (Synopsis 1.12(b); `GAPS.md` entry 1.12):
for `|ξ| ≠ 1`, `lim_{R→∞} ∫_{-R}^{R} J₀(2πx) e^{-2πixξ} dx` is `π⁻¹ (1 - ξ²)^{-1/2}` for
`|ξ| < 1` and `0` for `|ξ| > 1`. The integral is not absolutely convergent. Davies, *Integral
Transforms and Their Applications*, §7.1, example (iv), p. 115. -/
theorem tendsto_intervalIntegral_besselJ_zero_fourier {ξ : ℝ} (hξ : |ξ| ≠ 1) :
    Tendsto (fun R : ℝ => ∫ x in -R..R,
        Complex.exp (-(2 * π * Complex.I * x * ξ)) * Complex.besselJ 0 (2 * π * x))
      atTop (𝓝 (if |ξ| < 1 then ((π * Real.sqrt (1 - ξ ^ 2))⁻¹ : ℂ) else 0)) := by
  sorry

/-! ### The Macdonald pair -/

/-- **Integrability of `(1 + x²)^{-ν-1/2}`** (Synopsis 1.14): for `Re ν > 0` the function is
integrable on `ℝ`; for `Re ν ≤ 0` it is not. Oberhettinger, *Tables of Fourier Transforms*,
Table I, entry 2.7, p. 8. -/
theorem integrable_one_add_sq_cpow {ν : ℂ} (hν : 0 < ν.re) :
    Integrable (fun x : ℝ => ((1 + x ^ 2 : ℝ) : ℂ) ^ (-ν - 1 / 2)) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume)
    (r := 2 * ν.re + 1) (by simp only [finrank_self, Nat.cast_one]; linarith)
  refine h.congr' ?_ (ae_of_all _ fun x => ?_)
  · exact (Continuous.aestronglyMeasurable (by
      refine Continuous.cpow (by fun_prop) continuous_const fun x => ?_
      exact Complex.ofReal_mem_slitPlane.2 (by positivity)))
  · rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Real.norm_eq_abs,
      abs_of_nonneg (by positivity), Real.norm_eq_abs, sq_abs]
    congr 1
    rw [Complex.sub_re, Complex.neg_re, show ((1 : ℂ) / 2).re = 1 / 2 by norm_num]
    ring

/-- **The Macdonald pair** (Synopsis 1.14; `GAPS.md` entry 1.12(c)): for `Re ν > 0` and
`ξ ≠ 0`, `𝓕[(1 + x²)^{-ν-1/2}](ξ) = 2π^{ν+1/2} Γ(ν+1/2)⁻¹ |ξ|^ν K_ν(2π|ξ|)`, with lean-DLMF's
Macdonald function `DLMF.Bessel.besselK` (DLMF 10.27.4). For `ν = 1/2` it is
`𝓕[(1 + x²)⁻¹] = π e^{-2π|ξ|}`. Oberhettinger, *Tables of Fourier Transforms*, Table I,
entry 2.7, p. 8. -/
theorem fourier_one_add_sq_cpow {ν : ℂ} (hν : 0 < ν.re) {ξ : ℝ} (hξ : ξ ≠ 0) :
    𝓕 (fun x : ℝ => ((1 + x ^ 2 : ℝ) : ℂ) ^ (-ν - 1 / 2)) ξ =
      2 * (π : ℂ) ^ (ν + 1 / 2) / Complex.Gamma (ν + 1 / 2) * ((|ξ| : ℝ) : ℂ) ^ ν *
        DLMF.Bessel.besselK ν (2 * π * ((|ξ| : ℝ) : ℂ)) := by
  sorry

/-- **The Macdonald pair as an improper integral** (Synopsis 1.14; `GAPS.md` entry 1.12(d)): for
`-1/2 < Re ν ≤ 0` and `ξ ≠ 0`, the function `(1 + x²)^{-ν-1/2}` is not integrable, but
`lim_{R→∞} ∫_{-R}^{R} e^{-2πixξ} (1 + x²)^{-ν-1/2} dx = 2π^{ν+1/2} Γ(ν+1/2)⁻¹ |ξ|^ν K_ν(2π|ξ|)`.
Oberhettinger, *Tables of Fourier Transforms*, Table I, entry 2.7, p. 8 (stated there for
`Re ν > -1/2`). -/
theorem tendsto_intervalIntegral_one_add_sq_cpow {ν : ℂ} (hν₁ : -(1 / 2) < ν.re)
    (hν₂ : ν.re ≤ 0) {ξ : ℝ} (hξ : ξ ≠ 0) :
    Tendsto (fun R : ℝ => ∫ x in -R..R,
        Complex.exp (-(2 * π * Complex.I * x * ξ)) * ((1 + x ^ 2 : ℝ) : ℂ) ^ (-ν - 1 / 2))
      atTop (𝓝 (2 * (π : ℂ) ^ (ν + 1 / 2) / Complex.Gamma (ν + 1 / 2) * ((|ξ| : ℝ) : ℂ) ^ ν *
        DLMF.Bessel.besselK ν (2 * π * ((|ξ| : ℝ) : ℂ)))) := by
  sorry

/-! ### The exponential and the Poisson kernel -/

/-- **Fourier transform of `e^{-2π‖x‖}`** (Synopsis 1.13; `GAPS.md` entry 1.13(a)):
`𝓕(e^{-2π‖x‖})(ξ) = Γ((n+1)/2) π^{-(n+1)/2} (1 + ‖ξ‖²)^{-(n+1)/2} = P_1(ξ)`, `n = dim V`.
Grafakos, *Classical Fourier Analysis*, Exercise 2.2.11(b), p. 118; Stein–Shakarchi, *Fourier
Analysis*, Lemma 2.4, p. 150, for `n = 1`. -/
theorem fourier_exp_neg_two_pi_norm (ξ : V) :
    𝓕 (fun x : V => (Real.exp (-(2 * π * ‖x‖)) : ℂ)) ξ =
      ((Real.Gamma ((finrank ℝ V + 1) / 2) * π ^ (-((finrank ℝ V + 1 : ℝ) / 2)) *
        (1 + ‖ξ‖ ^ 2) ^ (-((finrank ℝ V + 1 : ℝ) / 2)) : ℝ) : ℂ) := by
  sorry

/-- **The Poisson kernel has integral one** (Synopsis 1.13(b)): `∫ P_t = 1` for `t > 0`.
Grafakos, *Classical Fourier Analysis*, Exercise 2.2.11(b), p. 118. -/
theorem integral_poissonKernel {t : ℝ} (ht : 0 < t) : ∫ x : V, poissonKernel t x = 1 := by
  sorry

/-- **Fourier transform of the Poisson kernel** (Synopsis 1.13(b); `GAPS.md` entry 1.13): for
`t > 0`, `𝓕 P_t(ξ) = e^{-2πt‖ξ‖}`. Grafakos, *Classical Fourier Analysis*, Exercise 2.2.11(b),
p. 118. -/
theorem fourier_poissonKernel {t : ℝ} (ht : 0 < t) (ξ : V) :
    𝓕 (fun x : V => (poissonKernel t x : ℂ)) ξ = Real.exp (-(2 * π * t * ‖ξ‖)) := by
  sorry

/-- **The semigroup property of the Poisson kernel** (Synopsis 1.13(b); `GAPS.md` entry 1.13):
`P_s * P_t = P_{s+t}` for `s, t > 0`. Grafakos, *Classical Fourier Analysis*, Exercise 2.4.6,
p. 144. -/
theorem convolution_poissonKernel {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    convolution (poissonKernel s) (poissonKernel t) (ContinuousLinearMap.mul ℝ ℝ) volume =
      poissonKernel (V := V) (s + t) := by
  sorry

/-! ### Hyperbolic pairs on `ℝ` -/

/-- **Fourier transform of `sech^ν πx`** (Synopsis 1.15; `GAPS.md` entry 1.13(c)): for
`Re ν > 0`, `𝓕(cosh(πx)^{-ν})(ξ) = 2^{ν-1} (π Γ(ν))⁻¹ Γ(ν/2 + iξ) Γ(ν/2 - iξ)`. For `ν = 1`
this is the self-duality `𝓕(sech πx) = sech πξ`. Oberhettinger, *Tables of Fourier
Transforms*, Table I, entry 7.5, p. 33; Grafakos, *Classical Fourier Analysis*, Exercise 2.4.4,
p. 143, for `ν = 1`. -/
theorem fourier_cosh_pi_cpow_neg {ν : ℂ} (hν : 0 < ν.re) (ξ : ℝ) :
    𝓕 (fun x : ℝ => (Real.cosh (π * x) : ℂ) ^ (-ν)) ξ =
      2 ^ (ν - 1) / (π * Complex.Gamma ν) *
        (Complex.Gamma (ν / 2 + ξ * Complex.I) * Complex.Gamma (ν / 2 - ξ * Complex.I)) := by
  sorry

/-- **The ratio pair** (Synopsis 1.15; `GAPS.md` entry 1.13(c)): for `|a| < 1`,
`𝓕[sin πa / (2(cosh πx + cos πa))](ξ) = sinh(2πaξ)/sinh(2πξ)` for `ξ ≠ 0`, with value `a` at
`ξ = 0`. The synopsis assumes `0 ≤ a < 1`; both sides are odd in `a`. Oberhettinger, *Tables of
Fourier Transforms*, Table I, entry 7.7, p. 33; Stein–Shakarchi, *Fourier Analysis*,
Problem 3(c), p. 171. -/
theorem fourier_sin_div_cosh_add_cos {a : ℝ} (ha : |a| < 1) (ξ : ℝ) :
    𝓕 (fun x : ℝ => ((Real.sin (π * a) /
        (2 * (Real.cosh (π * x) + Real.cos (π * a))) : ℝ) : ℂ)) ξ =
      if ξ = 0 then (a : ℂ) else
        ((Real.sinh (2 * π * a * ξ) / Real.sinh (2 * π * ξ) : ℝ) : ℂ) := by
  sorry

/-! ### The indicator and the triangle -/

/-- **Fourier transform of the indicator of `[-1, 1]`** (Synopsis 1.16; `GAPS.md`
entry 1.13(d)): `𝓕 1_{[-1,1]}(ξ) = 2 sinc(2πξ)`, with `Real.sinc 0 = 1` giving the value `2` at
`ξ = 0`. Stein–Shakarchi, *Fourier Analysis*, Exercise 2, pp. 161–162. -/
theorem fourier_indicator_Icc (ξ : ℝ) :
    𝓕 ((Icc (-1 : ℝ) 1).indicator fun _ => (1 : ℂ)) ξ = 2 * Real.sinc (2 * π * ξ) := by
  sorry

/-- **Fourier transform of the triangle** (Synopsis 1.16; `GAPS.md` entry 1.13(d)):
`𝓕 (1 - |x|)_+ (ξ) = sinc(πξ)²`, the Fejér kernel. Stein–Shakarchi, *Fourier Analysis*,
Exercise 2, pp. 161–162. -/
theorem fourier_triangle (ξ : ℝ) :
    𝓕 (fun x : ℝ => ((max (1 - |x|) 0 : ℝ) : ℂ)) ξ = Real.sinc (π * ξ) ^ 2 := by
  sorry

end SFIT.Fourier
