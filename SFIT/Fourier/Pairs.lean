/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Fourier.Basic
public import SFIT.Fourier.BochnerRiesz
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.Convolution
public import DLMF.Bessel.Basic.Definitions
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Field

/-!
# Classical Fourier pairs: Macdonald, Poisson, hyperbolic and elementary

In the normalization `𝓕 f (ξ) = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx`, `n = dim V`:
* (Synopsis 1.14) `𝓕[(1 + x²)^{-ν-1/2}](ξ) = 2π^{ν+1/2} Γ(ν+1/2)⁻¹ |ξ|^ν K_ν(2π|ξ|)`, as a
  Lebesgue integral for `Re ν > 0` and as an improper integral for `-1/2 < Re ν ≤ 0`, with
  lean-DLMF's Macdonald function `DLMF.Bessel.besselK`;
* (Synopsis 1.13) `𝓕(e^{-2π‖x‖}) = Γ((n+1)/2) π^{-(n+1)/2} (1 + ‖ξ‖²)^{-(n+1)/2}`, and the
  Poisson kernel: `∫ P_t = 1`, `𝓕 P_t = e^{-2πt‖ξ‖}`, `P_s * P_t = P_{s+t}`;
* (Synopsis 1.15) `𝓕(sech^ν πx)(ξ) = 2^{ν-1} (π Γ(ν))⁻¹ Γ(ν/2 + iξ) Γ(ν/2 - iξ)` and
  `𝓕[sin πa / (2(cosh πx + cos πa))](ξ) = sinh 2πaξ / sinh 2πξ`;
* (Synopsis 1.16) `𝓕 1_{[-1,1]}(ξ) = 2 sinc(2πξ)` and `𝓕 (1 - |x|)_+ (ξ) = sinc(πξ)²`.

We prove integrability of the Macdonald input for `Re ν > 0` and `∫ P_t = 1`.
The transforms of `1_{[-1, 1]}` and of the triangle are proved by direct
integration; the remaining transform identities are admitted.

`GAPS.md` entries 1.12 and 1.13. Grafakos, *Classical Fourier Analysis*, Appendix B.5,
pp. 577–578, Exercise 2.2.11(b), p. 118, Exercises 2.4.4 and 2.4.6, pp. 143–144;
Oberhettinger, *Tables of Fourier Transforms*, Table I, entries 2.7 and 2.8, p. 8, and 7.1, 7.5,
7.7, p. 33; Davies, *Integral Transforms and Their Applications*, §7.1, example (iv), p. 115;
Stein–Shakarchi, *Fourier Analysis*, Exercise 2, pp. 161–162, and Problem 3(c), p. 171.
-/

public noncomputable section

open ContinuousLinearMap MeasureTheory Module Filter Topology Set intervalIntegral
open scoped Convolution FourierTransform Real

namespace SFIT.Fourier

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-! ### The Macdonald pair -/

/-- **Integrability of `(1 + x²)^{-ν-1/2}`** (Synopsis 1.14): for `Re ν > 0` the function is
integrable on `ℝ`; for `Re ν ≤ 0` it is not. Oberhettinger, *Tables of Fourier Transforms*,
Table I, entry 2.7, p. 8. GAPS 1.12. -/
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
  -- BLOCKED: the Macdonald integral representation is not in Mathlib. The imported
  -- `DLMF.Bessel.Basic.Definitions` defines `besselK` and does not prove this identity.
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
  -- BLOCKED: the same Macdonald identity as an improper integral. It is not in Mathlib, and
  -- the imported `DLMF.Bessel.Basic.Definitions` does not prove it.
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
  -- BLOCKED: the polar reduction of this Fourier integral to a gamma integral was not
  -- assembled for a general Euclidean space.
  sorry

/-- `∫ (1 + ‖x‖²)^{-(n+1)/2} dx = π^{(n+1)/2} / Γ((n+1)/2)`
(Synopsis 1.13; `GAPS.md` entry 1.13). -/
theorem integral_one_add_normSq_rpow [Nontrivial V] :
    ∫ x : V, (1 + ‖x‖ ^ 2) ^ (-((finrank ℝ V + 1 : ℝ) / 2)) =
      Real.pi ^ ((finrank ℝ V + 1 : ℝ) / 2) /
        Real.Gamma ((finrank ℝ V + 1 : ℝ) / 2) := by
  let n := finrank ℝ V
  have hn : n ≠ 0 := (Module.finrank_pos (R := ℝ) (M := V)).ne'
  have hn_def : n = finrank ℝ V := rfl
  have hpolar := integral_fun_norm_addHaar (volume : Measure V)
    (fun y : ℝ => (1 + y ^ 2) ^ (-((finrank ℝ V + 1 : ℝ) / 2)))
  rw [hpolar, nsmul_eq_mul, smul_eq_mul]
  have hint : ∫ y in Ioi (0 : ℝ), y ^ (n - 1) • (1 + y ^ 2) ^ (-((n + 1 : ℝ) / 2)) =
      ProbabilityTheory.beta ((n : ℝ) / 2) (1 / 2) / 2 := by
    have hcongr : ∫ y in Ioi (0 : ℝ),
          y ^ (n - 1) • (1 + y ^ 2) ^ (-((n + 1 : ℝ) / 2)) =
        ∫ y in Ioi (0 : ℝ), y ^ ((n : ℝ) - 1) * (1 + y ^ 2) ^
          (-(((n : ℝ) + 1) / 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
      have hcexp : (↑(n - 1) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn), Nat.cast_one]
      rw [smul_eq_mul, ← Real.rpow_natCast y (n - 1), hcexp]
    rw [hcongr]
    have hs : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have htail := integral_rpow_mul_one_add_sq_rpow_Ioi hs
      (by linarith : (n : ℝ) < (n : ℝ) + 1)
    have hparam : ((n : ℝ) + 1 - (n : ℝ)) / 2 = 1 / 2 := by ring
    rw [hparam] at htail
    exact htail
  rw [hint, volume_real_unitBall, ← hn_def, ProbabilityTheory.beta, Real.Gamma_one_half_eq]
  have hhalf : (n : ℝ) / 2 ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hn) two_ne_zero
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [Real.Gamma_add_one hhalf, Real.sqrt_eq_rpow]
  have hΓ1 : Real.Gamma ((n : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      zero_lt_two)).ne'
  have hΓ2 : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hhalf, hn0, hΓ1, hΓ2]
  rw [← Real.rpow_add Real.pi_pos]
  congr 1
  ring

/-- Scaling `x = t • y` in `∫ (t² + ‖x‖²)^e`, when `2e = -(n + 1)`
(Synopsis 1.13; `GAPS.md` entry 1.13). -/
theorem integral_sq_add_norm_scale {t e : ℝ} (ht : 0 < t)
    (he : (2 : ℝ) * e = -((finrank ℝ V : ℝ) + 1)) :
    ∫ x : V, (t ^ 2 + ‖x‖ ^ 2) ^ e =
      t ^ (-1 : ℝ) * ∫ x : V, (1 + ‖x‖ ^ 2) ^ e := by
  have hpow : t ^ finrank ℝ V ≠ 0 := pow_ne_zero _ ht.ne'
  have hjac := Measure.integral_comp_smul_of_nonneg (volume : Measure V)
    (fun x : V => (t ^ 2 + ‖x‖ ^ 2) ^ e) t (hR := ht.le)
  have hpt : ∀ x : V, (t ^ 2 + ‖t • x‖ ^ 2) ^ e =
      t ^ (-((finrank ℝ V : ℝ) + 1)) * (1 + ‖x‖ ^ 2) ^ e := by
    intro x
    have hnorm : ‖t • x‖ = t * ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.le]
    have hsum : t ^ 2 + (t * ‖x‖) ^ 2 = t ^ 2 * (1 + ‖x‖ ^ 2) := by ring
    rw [hnorm, hsum, Real.mul_rpow (sq_nonneg t) (by positivity)]
    have hte : (t ^ 2) ^ e = t ^ (-((finrank ℝ V : ℝ) + 1)) := by
      rw [← Real.rpow_natCast t 2]
      have htwo : (↑(2 : ℕ) : ℝ) = (2 : ℝ) := by norm_cast
      rw [htwo, (Real.rpow_mul ht.le (2 : ℝ) e).symm, he]
    rw [hte]
  have hscale : ∫ x : V, (t ^ 2 + ‖t • x‖ ^ 2) ^ e =
      t ^ (-((finrank ℝ V : ℝ) + 1)) * ∫ x : V, (1 + ‖x‖ ^ 2) ^ e := by
    rw [integral_congr_ae (ae_of_all _ hpt), MeasureTheory.integral_const_mul]
  calc
    ∫ x : V, (t ^ 2 + ‖x‖ ^ 2) ^ e =
        (t ^ finrank ℝ V) • ∫ x : V, (t ^ 2 + ‖t • x‖ ^ 2) ^ e := by
      rw [← smul_inv_smul₀ hpow (∫ x : V, (t ^ 2 + ‖x‖ ^ 2) ^ e), ← hjac]
    _ = (t ^ finrank ℝ V) •
        (t ^ (-((finrank ℝ V : ℝ) + 1)) * ∫ x : V, (1 + ‖x‖ ^ 2) ^ e) := by
      rw [hscale]
    _ = t ^ finrank ℝ V * t ^ (-((finrank ℝ V : ℝ) + 1)) *
        ∫ x : V, (1 + ‖x‖ ^ 2) ^ e := by rw [smul_eq_mul, mul_assoc]
    _ = t ^ (-1 : ℝ) * ∫ x : V, (1 + ‖x‖ ^ 2) ^ e := by
      rw [← Real.rpow_natCast t (finrank ℝ V), ← Real.rpow_add ht]
      congr 1
      ring_nf

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- On a one-point space, `P_t(0) = 1` (Synopsis 1.13; `GAPS.md` entry 1.13). -/
theorem poissonKernel_zero_of_subsingleton [Subsingleton V] {t : ℝ} (ht : 0 < t) :
    poissonKernel t (0 : V) = 1 := by
  rw [poissonKernel_def, Module.finrank_zero_of_subsingleton (R := ℝ) (M := V), Nat.cast_zero,
    norm_zero, zero_pow two_ne_zero, add_zero]
  repeat rw [zero_add]
  rw [Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]
  have htpow : (t ^ 2) ^ (-(1 / 2 : ℝ)) = t⁻¹ := by
    rw [← Real.rpow_natCast t 2]
    have htwo : (↑(2 : ℕ) : ℝ) = (2 : ℝ) := by norm_cast
    rw [htwo, (Real.rpow_mul ht.le (2 : ℝ) (-(1 / 2))).symm]
    have hexp : (2 : ℝ) * (-(1 / 2)) = -1 := by ring
    rw [hexp, Real.rpow_neg ht.le, Real.rpow_one]
  rw [htpow, ← Real.rpow_add Real.pi_pos]
  have hzero : (1 / 2 : ℝ) + -(1 / 2) = 0 := by ring
  rw [hzero, Real.rpow_zero, one_mul, mul_inv_cancel₀ ht.ne']

/-- **The Poisson kernel has integral one** (Synopsis 1.13(b)): `∫ P_t = 1` for `t > 0`.
Grafakos, *Classical Fourier Analysis*, Exercise 2.2.11(b), p. 118. GAPS 1.13. -/
theorem integral_poissonKernel {t : ℝ} (ht : 0 < t) : ∫ x : V, poissonKernel t x = 1 := by
  obtain hV | hV := subsingleton_or_nontrivial V
  · have : Subsingleton V := hV
    have : CompactSpace V := Subsingleton.compactSpace
    have : IsFiniteMeasure (volume : Measure V) := CompactSpace.isFiniteMeasure
    let : Unique V := uniqueOfSubsingleton (0 : V)
    rw [integral_unique, volume_real_univ_of_subsingleton, one_smul]
    have hpt : poissonKernel t (default : V) = poissonKernel t (0 : V) :=
      congr_arg (poissonKernel t) (Subsingleton.elim (default : V) (0 : V))
    refine hpt.trans ?_
    exact poissonKernel_zero_of_subsingleton ht
  · have : Nontrivial V := hV
    let n := finrank ℝ V
    let e : ℝ := -((n + 1 : ℝ) / 2)
    have hn_def : n = finrank ℝ V := rfl
    have he : (2 : ℝ) * e = -((n : ℝ) + 1) := by
      dsimp only [e]
      ring
    have hfun : ∀ x : V, poissonKernel t x =
        (Real.Gamma ((n + 1 : ℝ) / 2) * Real.pi ^ e) * t * (t ^ 2 + ‖x‖ ^ 2) ^ e := by
      intro x
      rw [poissonKernel_def, hn_def]
    have he' : (2 : ℝ) * e = -((finrank ℝ V : ℝ) + 1) := by
      rw [hn_def] at he
      exact he
    rw [funext hfun, MeasureTheory.integral_const_mul, integral_sq_add_norm_scale ht he',
      integral_one_add_normSq_rpow, ← hn_def]
    dsimp only [e]
    have hΓ : Real.Gamma ((n + 1 : ℝ) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    field_simp [hΓ, ht.ne']
    have hπ : Real.pi ^ (-((n + 1 : ℝ) / 2)) * Real.pi ^ ((n + 1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add Real.pi_pos]
      have hz : -((n + 1 : ℝ) / 2) + (n + 1 : ℝ) / 2 = 0 := by ring
      rw [hz, Real.rpow_zero]
    have ht1 : t * t ^ (-1 : ℝ) = 1 := by
      rw [Real.rpow_neg ht.le, Real.rpow_one, mul_inv_cancel₀ ht.ne']
    calc
      Real.pi ^ (-((n + 1 : ℝ) / 2)) * t * t ^ (-1 : ℝ) *
          Real.pi ^ ((n + 1 : ℝ) / 2) =
          (Real.pi ^ (-((n + 1 : ℝ) / 2)) * Real.pi ^ ((n + 1 : ℝ) / 2)) *
            (t * t ^ (-1 : ℝ)) := by ring
      _ = 1 := by rw [hπ, ht1, one_mul]

/-- **Fourier transform of the Poisson kernel** (Synopsis 1.13(b); `GAPS.md` entry 1.13): for
`t > 0`, `𝓕 P_t(ξ) = e^{-2πt‖ξ‖}`. Grafakos, *Classical Fourier Analysis*, Exercise 2.2.11(b),
p. 118. -/
theorem fourier_poissonKernel {t : ℝ} (ht : 0 < t) (ξ : V) :
    𝓕 (fun x : V => (poissonKernel t x : ℂ)) ξ = Real.exp (-(2 * π * t * ‖ξ‖)) := by
  -- BLOCKED: the Fourier transform of the Poisson kernel on a general Euclidean space is not
  -- in Mathlib.
  sorry

/-- **The semigroup property of the Poisson kernel** (Synopsis 1.13(b); `GAPS.md` entry 1.13):
`P_s * P_t = P_{s+t}` for `s, t > 0`. Grafakos, *Classical Fourier Analysis*, Exercise 2.4.6,
p. 144. -/
theorem convolution_poissonKernel {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    convolution (poissonKernel s) (poissonKernel t) (ContinuousLinearMap.mul ℝ ℝ) volume =
      poissonKernel (V := V) (s + t) := by
  -- BLOCKED: the semigroup law of the Poisson kernel on a general Euclidean space is not in
  -- Mathlib.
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
  -- BLOCKED: this residue evaluation of the Fourier integral is not in Mathlib.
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
  -- BLOCKED: this residue evaluation of the Fourier integral is not in Mathlib.
  sorry

/-! ### The indicator and the triangle -/

/-- The indicator of a bounded interval is integrable (Synopsis 1.16; `GAPS.md` entry 1.13(d)). -/
theorem integrable_indicator_Icc_one {a b : ℝ} :
    Integrable ((Icc a b).indicator fun _ : ℝ => (1 : ℂ)) :=
  (integrableOn_const (C := (1 : ℂ)) (s := Icc a b)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
    measurableSet_Icc

/-- Length of the intersection of `[-a, a]` and `[x - a, x + a]` (Synopsis 1.16; `GAPS.md`
entry 1.13(d)). -/
theorem sub_inf_sup_symm_interval (a x : ℝ) :
    a ⊓ (x + a) - (-a ⊔ (x - a)) = 2 * a - |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, inf_eq_left.mpr (by linarith), sup_eq_right.mpr (by linarith)]
    ring
  · rw [abs_of_nonpos hx, inf_eq_right.mpr (by linarith), sup_eq_left.mpr (by linarith)]
    ring

/-- Rescaling and reflecting the exponential on a symmetric interval.
Synopsis 1.16, GAPS.md entry 1.13(d). Stein–Shakarchi, Exercise 2, pp. 161–162. -/
theorem integral_exp_neg_two_pi_mul_I_symm {a ξ : ℝ} (hc : 2 * π * ξ ≠ 0) :
    (∫ x in -a..a, Complex.exp (↑(-2 * π * x * ξ) * Complex.I)) =
      (2 * π * ξ)⁻¹ • ∫ x in -(2 * π * ξ * a)..2 * π * ξ * a,
        Complex.exp (x * Complex.I) := by
  set c : ℝ := 2 * π * ξ
  have hint : ∫ x in -a..a, Complex.exp (↑(-2 * π * x * ξ) * Complex.I) =
      ∫ x in -a..a, Complex.exp (-(Complex.I * ↑(c * x))) := by
    refine integral_congr fun x _ ↦ ?_
    congr 1
    rw [Complex.ofReal_mul]
    dsimp only [c]
    push_cast
    ring
  rw [hint, integral_comp_mul_left (fun y : ℝ => Complex.exp (-(Complex.I * ↑y))) hc,
    mul_neg]
  have hsym : ∫ x in -(c * a)..c * a, Complex.exp (-(Complex.I * x)) =
      ∫ x in -(c * a)..c * a, Complex.exp (x * Complex.I) := by
    have harg : ∀ x : ℝ, -(Complex.I * ↑x) = Complex.I * ↑(-x) := by
      intro x; rw [Complex.ofReal_neg]; ring
    rw [integral_congr (fun x _ ↦ by rw [harg x]),
      integral_comp_neg (fun y : ℝ => Complex.exp (Complex.I * ↑y)), neg_neg]
    refine integral_congr fun x _ ↦ ?_
    rw [mul_comm]
  rw [hsym]

/-- **Fourier transform of the indicator of `[-a, a]`** (Synopsis 1.16; `GAPS.md`
entry 1.13(d)). For `a ≥ 0`, `𝓕 1_{[-a, a]}(ξ) = 2 a sinc(2 π a ξ)`. -/
theorem fourier_indicator_Icc_symm {a : ℝ} (ha : 0 ≤ a) (ξ : ℝ) :
    𝓕 ((Icc (-a) a).indicator fun _ => (1 : ℂ)) ξ = 2 * a * Real.sinc (2 * π * a * ξ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hsmul : ∫ v : ℝ, Complex.exp (↑(-2 * π * v * ξ) * Complex.I) •
      ((Icc (-a) a).indicator (fun _ => (1 : ℂ)) v) =
      ∫ v : ℝ, Complex.exp (↑(-2 * π * v * ξ) * Complex.I) *
        ((Icc (-a) a).indicator (fun _ => (1 : ℂ)) v) :=
    integral_congr_ae (ae_of_all _ fun _ ↦ smul_eq_mul _ _)
  rw [hsmul]
  have hfun : (fun x : ℝ => Complex.exp (↑(-2 * π * x * ξ) * Complex.I) *
        (Icc (-a) a).indicator (fun _ => (1 : ℂ)) x) =
      (Icc (-a) a).indicator (fun x => Complex.exp (↑(-2 * π * x * ξ) * Complex.I)) := by
    ext x
    by_cases hx : x ∈ Icc (-a) a <;> simp [hx]
  rw [hfun, MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← integral_of_le (by linarith : -a ≤ a)]
  by_cases hξ : ξ = 0
  · rw [hξ, show (2 * π * a * 0 : ℝ) = 0 by ring, Real.sinc_zero, Complex.ofReal_one,
      mul_one]
    have hexp : ∀ x : ℝ, Complex.exp (↑(-2 * π * x * (0 : ℝ)) * Complex.I) = 1 := by
      intro x
      rw [show (-2 * π * x * 0 : ℝ) = 0 by ring, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    rw [integral_congr (fun x _ ↦ hexp x), intervalIntegral.integral_const, sub_neg_eq_add,
      two_mul, Complex.real_smul, mul_one]
    exact Complex.ofReal_add a a
  · set c : ℝ := 2 * π * ξ
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hξ
    rw [integral_exp_neg_two_pi_mul_I_symm hc, integral_exp_mul_I_eq_sinc, Complex.real_smul]
    have hre : c⁻¹ * (2 * (c * a) * Real.sinc (c * a)) =
        2 * a * Real.sinc (2 * π * a * ξ) := by
      rw [show c * a = 2 * π * a * ξ by dsimp only [c]; ring]
      field_simp [hc]
      ring
    exact_mod_cast hre

/-- Convolution of the indicators of `[-a, a]` is the tent `(2a - |x|)_+` (Synopsis 1.16;
`GAPS.md` entry 1.13(d)). -/
theorem convolution_indicator_Icc_symm (a x : ℝ) :
    (((Icc (-a) a).indicator fun _ : ℝ => (1 : ℂ)) ⋆[mul ℂ ℂ]
        ((Icc (-a) a).indicator fun _ : ℝ => (1 : ℂ))) x =
      ((max (2 * a - |x|) 0 : ℝ) : ℂ) := by
  let f : ℝ → ℂ := (Icc (-a) a).indicator fun _ => 1
  rw [convolution_def]
  have hpt : ∀ t, f t * f (x - t) =
      (Icc (-a) a ∩ Icc (x - a) (x + a)).indicator (fun _ => (1 : ℂ)) t := by
    intro t
    by_cases h1 : t ∈ Icc (-a) a <;> by_cases h2 : x - t ∈ Icc (-a) a
    · have ht : t ∈ Icc (-a) a ∩ Icc (x - a) (x + a) := by
        refine ⟨h1, ?_⟩
        rw [mem_Icc] at h2 ⊢
        constructor <;> linarith
      simp [f, h1, h2, ht]
    · have ht : t ∉ Icc (-a) a ∩ Icc (x - a) (x + a) := by
        intro h
        have hmem : t ∈ Icc (x - a) (x + a) := h.2
        rw [mem_Icc] at h2 hmem
        exact h2 ⟨by linarith, by linarith⟩
      simp [f, h1, h2, ht]
    · have ht : t ∉ Icc (-a) a ∩ Icc (x - a) (x + a) := fun h ↦ h1 h.1
      simp [f, h1, h2, ht]
    · have ht : t ∉ Icc (-a) a ∩ Icc (x - a) (x + a) := fun h ↦ h1 h.1
      simp [f, h1, h2, ht]
  have hmul : (fun t ↦ (mul ℂ ℂ (f t)) (f (x - t))) =
      fun t ↦ (Icc (-a) a ∩ Icc (x - a) (x + a)).indicator (fun _ => (1 : ℂ)) t := by
    ext t
    rw [mul_apply', hpt t]
  rw [hmul, MeasureTheory.integral_indicator (measurableSet_Icc.inter measurableSet_Icc),
    setIntegral_const, Icc_inter_Icc, Real.volume_real_Icc, sub_inf_sup_symm_interval,
    Complex.real_smul, mul_one]

/-- **Fourier transform of the indicator of `[-1, 1]`** (Synopsis 1.16; `GAPS.md`
entry 1.13(d)): `𝓕 1_{[-1,1]}(ξ) = 2 sinc(2πξ)`, with `Real.sinc 0 = 1` giving the value `2` at
`ξ = 0`. Stein–Shakarchi, *Fourier Analysis*, Exercise 2, pp. 161–162. -/
theorem fourier_indicator_Icc (ξ : ℝ) :
    𝓕 ((Icc (-1 : ℝ) 1).indicator fun _ => (1 : ℂ)) ξ = 2 * Real.sinc (2 * π * ξ) := by
  simpa using fourier_indicator_Icc_symm (a := 1) (by norm_num) ξ

/-- **Fourier transform of the triangle** (Synopsis 1.16; `GAPS.md` entry 1.13(d)):
`𝓕 (1 - |x|)_+ (ξ) = sinc(πξ)²`, the Fejér kernel. Stein–Shakarchi, *Fourier Analysis*,
Exercise 2, pp. 161–162. -/
theorem fourier_triangle (ξ : ℝ) :
    𝓕 (fun x : ℝ => ((max (1 - |x|) 0 : ℝ) : ℂ)) ξ = Real.sinc (π * ξ) ^ 2 := by
  let f : ℝ → ℂ := (Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator fun _ => 1
  have hf : Integrable f := integrable_indicator_Icc_one
  have htent : (fun x : ℝ => ((max (1 - |x|) 0 : ℝ) : ℂ)) = f ⋆[mul ℂ ℂ] f := by
    ext x
    rw [convolution_indicator_Icc_symm]
    congr 1
    ring_nf
  rw [htent, Real.fourier_mul_convolution_eq hf hf ξ,
    fourier_indicator_Icc_symm (by positivity)]
  have hs : (2 * (1 / 2 : ℝ) * Real.sinc (2 * π * (1 / 2) * ξ) : ℂ) =
      (Real.sinc (π * ξ) : ℂ) := by
    have harg : 2 * π * (1 / 2) * ξ = π * ξ := by ring
    rw [harg]
    norm_num
  exact (congrArg (fun z : ℂ => z * z) hs).trans (pow_two _).symm

end SFIT.Fourier
