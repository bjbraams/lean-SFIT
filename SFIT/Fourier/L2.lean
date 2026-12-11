/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Fourier.Basic
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Fourier transform on `L²`: Plancherel identities, uncertainty, Paley–Wiener, sampling

With Mathlib's unitary `L²` transform `𝓕 : L²(V; E) ≃ₗᵢ[ℂ] L²(V; E)`
(`MeasureTheory.Lp.fourierTransformₗᵢ`) this file states:

* (Synopsis 2.1–2.2) the truncation formula `𝓕(f 1_{B(0,N)}) → 𝓕 f` in `L²`, and the identities
  `𝓕⁻¹ f = 𝓕 f(-·)`, `𝓕² f = f(-·)`, `𝓕⁴ = I` and `∫ f 𝓕g = ∫ 𝓕f g`;
* (Synopsis 2.4) Heisenberg's inequality on `𝓢(V)` with its equality case on `ℝ`;
* (Synopsis 2.7) the entire extension of the transform of a compactly supported `L¹` function,
  and the impossibility of compact support for both `f` and `𝓕 f`;
* (Synopsis 2.8–2.10) the Paley–Wiener theorems for an interval, a half-line and a strip;
* (Synopsis 2.11) the sampling theorem, Parseval's identity for samples and oversampling.

All statements of this file are admitted.

`GAPS.md` entries 2.1, 2.4, 2.7, 2.8, 2.9 and 2.11. Grafakos, *Classical Fourier Analysis*,
§2.2.4, pp. 113–114, Exercises 2.2.8 and 2.2.13, pp. 117–118, Theorem 2.3.21, p. 129;
Stein–Shakarchi, *Fourier Analysis*, Theorem 4.1, p. 158, Exercises 6, 20 and 21, pp. 163–168;
Zayed, *Handbook of Function and Generalized Function Transformations*, Theorems 12.17–12.19,
pp. 242–243.
-/

public noncomputable section

open MeasureTheory Module Filter Topology Set
open scoped FourierTransform Real ENNReal SchwartzMap

namespace SFIT.Fourier

/-! ### Plancherel: truncation and the identities on `L²` -/

section Plancherel

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **Plancherel by truncation** (Synopsis 2.1(a); `GAPS.md` entry 2.1): for `f ∈ L²(V; E)`,
the Fourier integrals of the truncations `f 1_{B(0,N)} ∈ L¹ ∩ L²` converge in `L²` to the `L²`
transform of `f` as `N → ∞`. Grafakos, *Classical Fourier Analysis*, §2.2.4, pp. 113–114;
Serov, Theorem 17.5, p. 145. -/
theorem tendsto_eLpNorm_fourier_indicator_ball_sub {f : V → E} (hf : MemLp f 2) :
    Tendsto (fun N : ℝ => eLpNorm (𝓕 ((Metric.ball (0 : V) N).indicator f) -
      ⇑(𝓕 (hf.toLp f) : Lp E 2 (volume : Measure V))) 2 volume) atTop (𝓝 0) := by
  sorry

/-- **The inverse `L²` transform is the reflected transform** (Synopsis 2.2; `GAPS.md`
entry 2.1): `𝓕⁻¹ f = 𝓕 f(-·)` almost everywhere, for `f ∈ L²(V; E)`. Grafakos, *Classical
Fourier Analysis*, pp. 113–114. -/
theorem coeFn_fourierInv_Lp (f : Lp E 2 (volume : Measure V)) :
    ((𝓕⁻ f : Lp E 2 (volume : Measure V)) : V → E) =ᵐ[volume]
      fun x => ((𝓕 f : Lp E 2 (volume : Measure V)) : V → E) (-x) := by
  sorry

/-- **`𝓕²` is the reflection on `L²`** (Synopsis 2.2; `GAPS.md` entry 2.1): `𝓕(𝓕 f) = f(-·)`
almost everywhere, for `f ∈ L²(V; E)`. Grafakos, *Classical Fourier Analysis*, Exercise 2.2.3,
p. 116, extended by density. -/
theorem coeFn_fourier_fourier_Lp (f : Lp E 2 (volume : Measure V)) :
    ((𝓕 (𝓕 f) : Lp E 2 (volume : Measure V)) : V → E) =ᵐ[volume]
      fun x => (f : V → E) (-x) := by
  sorry

/-- **`𝓕⁴ = I` on `L²`** (Synopsis 2.2; `GAPS.md` entry 2.1). Stein–Shakarchi, *Fourier
Analysis*, Exercise 6, p. 163. -/
theorem fourier_fourier_fourier_fourier_Lp (f : Lp E 2 (volume : Measure V)) :
    𝓕 (𝓕 (𝓕 (𝓕 f))) = f := by
  sorry

/-- **The multiplication formula on `L²`** (Synopsis 2.2; `GAPS.md` entry 2.1): for
`f, g ∈ L²(V)`, `∫ f · 𝓕 g = ∫ 𝓕 f · g`, both integrands being integrable as products of two
`L²` functions. Grafakos, *Classical Fourier Analysis*, Exercise 2.2.8, p. 117. -/
theorem integral_mul_fourier_Lp (f g : Lp ℂ 2 (volume : Measure V)) :
    ∫ x, (f : V → ℂ) x * ((𝓕 g : Lp ℂ 2 (volume : Measure V)) : V → ℂ) x =
      ∫ x, ((𝓕 f : Lp ℂ 2 (volume : Measure V)) : V → ℂ) x * (g : V → ℂ) x := by
  sorry

end Plancherel

/-! ### Heisenberg's inequality -/

section Heisenberg

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- **Heisenberg's uncertainty principle** (Synopsis 2.4; `GAPS.md` entry 2.4): for
`f ∈ 𝓢(V)`, `n = dim V ≥ 1` and `y, z ∈ V`,
`‖f‖₂² ≤ (4π/n) (∫ ‖x - y‖² |f|²)^{1/2} (∫ ‖ξ - z‖² |𝓕 f|²)^{1/2}`, stated in squared form.
Grafakos, *Classical Fourier Analysis*, Exercise 2.2.13, p. 118; Stein–Shakarchi, *Fourier
Analysis*, Theorem 4.1, p. 158. -/
theorem sq_integral_norm_sq_le [Nontrivial V] (f : 𝓢(V, ℂ)) (y z : V) :
    (∫ x, ‖f x‖ ^ 2) ^ 2 ≤ (4 * π / finrank ℝ V) ^ 2 *
      (∫ x, ‖x - y‖ ^ 2 * ‖f x‖ ^ 2) * (∫ ξ, ‖ξ - z‖ ^ 2 * ‖𝓕 f ξ‖ ^ 2) := by
  sorry

/-- **The equality case of Heisenberg's inequality** (Synopsis 2.4; `GAPS.md` entry 2.4): for
nonzero `f ∈ 𝓢(ℝ)`, equality `‖f‖₂⁴ = 16π² ∫ x²|f|² ∫ ξ²|𝓕 f|²` holds iff `f` is a Gaussian
`A e^{-Bx²}` with `B > 0`. Stein–Shakarchi, *Fourier Analysis*, Theorem 4.1, p. 158. -/
theorem sq_integral_norm_sq_eq_iff (f : 𝓢(ℝ, ℂ)) (hf : f ≠ 0) :
    (∫ x, ‖f x‖ ^ 2) ^ 2 = (4 * π) ^ 2 *
        (∫ x, x ^ 2 * ‖f x‖ ^ 2) * (∫ ξ, ξ ^ 2 * ‖𝓕 f ξ‖ ^ 2) ↔
      ∃ (A : ℂ) (B : ℝ), 0 < B ∧ ∀ x, f x = A * Real.exp (-(B * x ^ 2)) := by
  sorry

end Heisenberg

/-! ### Compact support -/

/-- **The transform of a compactly supported function is entire** (Synopsis 2.7(a); `GAPS.md`
entry 2.7): if `f ∈ L¹(ℝⁿ)` has compact support, then `𝓕 f` is the restriction to `ℝⁿ` of an
entire function on `ℂⁿ`. Grafakos, *Classical Fourier Analysis*, Theorem 2.3.21, p. 129;
Stein–Shakarchi, *Fourier Analysis*, Exercise 21, pp. 167–168, for `n = 1`. -/
theorem exists_differentiable_fourier_of_hasCompactSupport {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℂ} (hf : Integrable f) (hc : HasCompactSupport f) :
    ∃ U : (ι → ℂ) → ℂ, Differentiable ℂ U ∧
      ∀ ξ : EuclideanSpace ℝ ι, U (fun i => (ξ i : ℂ)) = 𝓕 f ξ := by
  sorry

/-- **`f` and `𝓕 f` cannot both have compact support** (Synopsis 2.7(b); `GAPS.md` entry 2.7):
if `f ∈ L¹(V; E)` and both `f` and `𝓕 f` have compact support, then `f = 0` almost everywhere.
Stein–Shakarchi, *Fourier Analysis*, Exercise 21, pp. 167–168. -/
theorem ae_eq_zero_of_hasCompactSupport_fourier {V E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : V → E} (hf : Integrable f)
    (hc : HasCompactSupport f) (hc' : HasCompactSupport (𝓕 f)) : f =ᵐ[volume] 0 := by
  sorry

/-! ### Paley–Wiener theorems -/

/-- **The Paley–Wiener theorem** (Synopsis 2.8; `GAPS.md` entry 2.8): for `R > 0`, an entire
function `F` of exponential type at most `2πR` whose restriction to `ℝ` is square integrable is
exactly a function `F(z) = ∫_{-R}^{R} φ(ξ) e^{2πizξ} dξ` with `φ ∈ L²(-R, R)`. Zayed, *Handbook
of Function and Generalized Function Transformations*, Theorem 12.19, p. 243. -/
theorem paleyWiener {R : ℝ} (hR : 0 < R) {F : ℂ → ℂ} :
    (Differentiable ℂ F ∧ HasExponentialTypeLE F (2 * π * R) ∧
        MemLp (fun x : ℝ => F x) 2) ↔
      ∃ φ : ℝ → ℂ, MemLp φ 2 (volume.restrict (Icc (-R) R)) ∧
        ∀ z, F z = ∫ ξ in -R..R, φ ξ * Complex.exp (2 * π * Complex.I * z * ξ) := by
  sorry

/-- **Support of the transform in the Paley–Wiener theorem** (Synopsis 2.8; `GAPS.md`
entry 2.8): under the hypotheses of `SFIT.Fourier.paleyWiener`, the `L²` transform of `F|ℝ`
vanishes almost everywhere outside `[-R, R]`. Zayed, Theorem 12.19, p. 243. -/
theorem paleyWiener_fourier {R : ℝ} (hR : 0 < R) {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hτ : HasExponentialTypeLE F (2 * π * R))
    (h2 : MemLp (fun x : ℝ => F x) 2) :
    ∀ᵐ ξ ∂volume, R < |ξ| → ((𝓕 (h2.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ = 0 := by
  sorry

/-- **The Paley–Wiener theorem for a half-line** (Synopsis 2.9; `GAPS.md` entry 2.9): for
`f ∈ L²(ℝ)`, `𝓕 f = 0` almost everywhere on `(-∞, 0)` iff there is `F` holomorphic on the upper
half-plane with `sup_{y>0} ‖F(· + iy)‖₂ < ∞` and `F(· + iy) → f` in `L²` as `y → 0⁺`. The sign
follows the example `f(x) = (x + i)⁻¹`. Zayed, Theorem 12.18, p. 242 (whose printed sign
belongs to the opposite kernel). -/
theorem fourier_ae_eq_zero_Iio_iff (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (∀ᵐ ξ ∂volume, ξ < 0 → ((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ = 0) ↔
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z | 0 < z.im} ∧
        (∃ C : ℝ≥0∞, C < ⊤ ∧
          ∀ y : ℝ, 0 < y → eLpNorm (fun x : ℝ => F (x + y * Complex.I)) 2 volume ≤ C) ∧
        Tendsto (fun y : ℝ => eLpNorm (fun x : ℝ => F (x + y * Complex.I) - f x) 2 volume)
          (𝓝[>] 0) (𝓝 0) := by
  sorry

/-- **The Paley–Wiener theorem for a strip** (Synopsis 2.10; `GAPS.md` entry 2.9): for
`f ∈ L²(ℝ)` and `a > 0`, `e^{2πa|ξ|} 𝓕 f(ξ)` is square integrable iff `f` agrees almost
everywhere with the restriction of a function `F` holomorphic on `|Im z| < a` with
`sup_{|y|<a} ‖F(· + iy)‖₂ < ∞`. Zayed, Theorem 12.17, p. 242. -/
theorem memLp_exp_mul_fourier_iff (f : Lp ℂ 2 (volume : Measure ℝ)) {a : ℝ} (ha : 0 < a) :
    MemLp (fun ξ => Real.exp (2 * π * a * |ξ|) •
        ((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ) 2 ↔
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z | |z.im| < a} ∧
        (∀ᵐ x : ℝ ∂volume, F x = f x) ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ y : ℝ, |y| < a →
          eLpNorm (fun x : ℝ => F (x + y * Complex.I)) 2 volume ≤ C := by
  sorry

/-! ### The sampling theorem -/

/-- **The sampling theorem** (Synopsis 2.11; `GAPS.md` entry 2.11): if `f : ℝ → ℂ` is continuous,
`|f(x)| ≤ A (1 + x²)⁻¹`, and `𝓕 f(ξ) = 0` for `|ξ| > 1/2`, then
`f(x) = ∑_{n ∈ ℤ} f(n) sinc(π(x - n))` for every `x`, the series converging absolutely.
Stein–Shakarchi, *Fourier Analysis*, Exercise 20, p. 167. -/
theorem hasSum_sinc_sampling {f : ℝ → ℂ} (hc : Continuous f) {A : ℝ}
    (hA : ∀ x, ‖f x‖ ≤ A * (1 + x ^ 2)⁻¹) (hs : ∀ ξ, 1 / 2 < |ξ| → 𝓕 f ξ = 0) (x : ℝ) :
    HasSum (fun n : ℤ => f n * Real.sinc (π * (x - n))) (f x) := by
  sorry

/-- **Parseval's identity for the samples** (Synopsis 2.11; `GAPS.md` entry 2.11): under the
hypotheses of `SFIT.Fourier.hasSum_sinc_sampling`, `∫ |f|² = ∑_{n ∈ ℤ} |f(n)|²`.
Stein–Shakarchi, *Fourier Analysis*, Exercise 20, p. 167. -/
theorem hasSum_norm_sq_sampling {f : ℝ → ℂ} (hc : Continuous f) {A : ℝ}
    (hA : ∀ x, ‖f x‖ ≤ A * (1 + x ^ 2)⁻¹) (hs : ∀ ξ, 1 / 2 < |ξ| → 𝓕 f ξ = 0) :
    HasSum (fun n : ℤ => ‖f n‖ ^ 2) (∫ x, ‖f x‖ ^ 2) := by
  sorry

/-- **Oversampling** (Synopsis 2.11; `GAPS.md` entry 2.11): under the hypotheses of
`SFIT.Fourier.hasSum_sinc_sampling` and for `c > 1`,
`f(x) = ∑_{n ∈ ℤ} c⁻¹ f(n/c) K_c(x - n/c)` with the oversampling kernel
`K_c(y) = (cos πy - cos πcy)/(π²(c - 1)y²)` (`SFIT.Fourier.oversamplingKernel`).
Stein–Shakarchi, *Fourier Analysis*, Exercise 20, p. 167. -/
theorem hasSum_oversampling {f : ℝ → ℂ} (hc : Continuous f) {A : ℝ}
    (hA : ∀ x, ‖f x‖ ≤ A * (1 + x ^ 2)⁻¹) (hs : ∀ ξ, 1 / 2 < |ξ| → 𝓕 f ξ = 0)
    {c : ℝ} (hc1 : 1 < c) (x : ℝ) :
    HasSum (fun n : ℤ => c⁻¹ * f (n / c) * oversamplingKernel c (x - n / c)) (f x) := by
  sorry

end SFIT.Fourier
