/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Wavelet family, continuous wavelet transform and admissibility constant

* `SFIT.Wavelet.waveletDilate ψ a b t = |a|^{-1/2} ψ ((t - b) / a)` (`ψ_{a,b}`). At `a = 0`,
  `Real.rpow` gives `0^{-1/2} = 0`, so `ψ_{0,b} = 0`; the line `a = 0` is null and every
  statement assumes `a ≠ 0` or integrates over it.
* `SFIT.Wavelet.waveletTransform ψ f a b = ∫ conj (ψ_{a,b} (t)) f (t) dt` (`W_ψ f (a, b)`), the
  Bochner integral, with junk value `0` if the integrand is not integrable (it is integrable for
  `ψ, f ∈ L²`).
* `SFIT.Wavelet.waveletAdmissibility ψ = ∫⁻ |𝓕 ψ (ξ)|² / |ξ| dξ` (`C_ψ`) for `ψ ∈ L²(ℝ)`, with
  Mathlib's `L²` Fourier transform (kernel `e^{-2π i x ξ}`); extended-valued, so `C_ψ = ∞` is a
  value. `SFIT.Wavelet.IsWavelet ψ` means `C_ψ < ∞`.
* The Haar, Mexican hat and Morlet functions `haarWavelet`, `mexicanHat`, `morlet` and
  `morletCorrected`.

The Fourier normalization differs from the synopsis's `e^{-i ω t}` convention: with
`ξ = ω / (2π)`, `C_ψ` is unchanged because `dξ / |ξ| = dω / |ω|` and `𝓕 ψ (ξ) = ψ̂ (ω)`.

Synopsis 15.1, 15.2 and 15.7; GAPS section 15, "Definitions needed". Debnath–Bhatta, §10.3,
(10.3.1)–(10.3.4), pp. 517–518, and Examples 10.3.1–10.3.3.
-/

public noncomputable section

open MeasureTheory Complex
open scoped ENNReal FourierTransform

namespace SFIT.Wavelet

/-- The wavelet family `ψ_{a,b} (t) = |a|^{-1/2} ψ ((t - b) / a)`. At `a = 0` it is `0`.
Synopsis 15.2; Debnath–Bhatta, (10.3.2), p. 517. -/
@[expose]
def waveletDilate (ψ : ℝ → ℂ) (a b t : ℝ) : ℂ :=
  ((|a| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ψ ((t - b) / a)

/-- The defining formula of `waveletDilate`. -/
theorem waveletDilate_def (ψ : ℝ → ℂ) (a b t : ℝ) :
    waveletDilate ψ a b t = ((|a| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ψ ((t - b) / a) := rfl

/-- The continuous wavelet transform `W_ψ f (a, b) = ∫ conj (ψ_{a,b} (t)) f (t) dt`, a Bochner
integral (junk value `0` when the integrand is not integrable). Synopsis 15.2; Debnath–Bhatta,
(10.3.3), p. 518. -/
@[expose]
def waveletTransform (ψ f : ℝ → ℂ) (a b : ℝ) : ℂ :=
  ∫ t, (starRingEnd ℂ) (waveletDilate ψ a b t) * f t

/-- The defining formula of `waveletTransform`. -/
theorem waveletTransform_def (ψ f : ℝ → ℂ) (a b : ℝ) :
    waveletTransform ψ f a b = ∫ t, (starRingEnd ℂ) (waveletDilate ψ a b t) * f t := rfl

/-- The admissibility constant `C_ψ = ∫ |𝓕 ψ (ξ)|² / |ξ| dξ ∈ [0, ∞]` of `ψ ∈ L²(ℝ)`, with the
`L²` Fourier transform. At `ξ = 0`, `‖0‖ₑ = 0` and the quotient is `∞` or `0/0 = 0`; a null set.
Synopsis 15.1; Debnath–Bhatta, (10.3.1), p. 517. -/
@[expose]
def waveletAdmissibility (ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ≥0∞ :=
  ∫⁻ ξ, ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ₑ ^ 2 / ‖ξ‖ₑ

/-- The defining formula of `waveletAdmissibility`. -/
theorem waveletAdmissibility_def (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    waveletAdmissibility ψ =
      ∫⁻ ξ, ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ₑ ^ 2 / ‖ξ‖ₑ := rfl

/-- `ψ ∈ L²(ℝ)` is an admissible wavelet: `C_ψ < ∞`. Synopsis 15.1. -/
@[expose]
def IsWavelet (ψ : Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  waveletAdmissibility ψ < ⊤

/-- The defining property of `IsWavelet`. -/
theorem isWavelet_iff (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    IsWavelet ψ ↔ waveletAdmissibility ψ < ⊤ := Iff.rfl

/-- The Haar wavelet `1_{[0,1/2)} - 1_{[1/2,1)}`. Synopsis 15.7; Debnath–Bhatta, Example
10.3.1, p. 518. -/
@[expose]
def haarWavelet (t : ℝ) : ℂ :=
  (Set.Ico (0 : ℝ) (1 / 2)).indicator 1 t - (Set.Ico (1 / 2 : ℝ) 1).indicator 1 t

/-- The defining formula of `haarWavelet`. -/
theorem haarWavelet_def (t : ℝ) :
    haarWavelet t =
      (Set.Ico (0 : ℝ) (1 / 2)).indicator 1 t - (Set.Ico (1 / 2 : ℝ) 1).indicator 1 t := rfl

/-- The Mexican hat wavelet `(1 - t²) e^{-t²/2}`. Synopsis 15.7; Debnath–Bhatta, Example
10.3.2, p. 519. -/
@[expose]
def mexicanHat (t : ℝ) : ℂ :=
  ((1 - t ^ 2) * Real.exp (-(t ^ 2) / 2) : ℝ)

/-- The defining formula of `mexicanHat`. -/
theorem mexicanHat_def (t : ℝ) : mexicanHat t = ((1 - t ^ 2) * Real.exp (-(t ^ 2) / 2) : ℝ) :=
  rfl

/-- The Morlet function `e^{i ω₀ t - t²/2}` (not admissible). Synopsis 15.7; Debnath–Bhatta,
Example 10.3.3, p. 519. -/
@[expose]
def morlet (ω₀ t : ℝ) : ℂ :=
  exp (I * ω₀ * t - t ^ 2 / 2)

/-- The defining formula of `morlet`. -/
theorem morlet_def (ω₀ t : ℝ) : morlet ω₀ t = exp (I * ω₀ * t - t ^ 2 / 2) := rfl

/-- The corrected Morlet wavelet `(e^{i ω₀ t} - e^{-ω₀²/2}) e^{-t²/2}`. Synopsis 15.7. -/
@[expose]
def morletCorrected (ω₀ t : ℝ) : ℂ :=
  (exp (I * ω₀ * t) - exp (-(ω₀ : ℂ) ^ 2 / 2)) * exp (-(t : ℂ) ^ 2 / 2)

/-- The defining formula of `morletCorrected`. -/
theorem morletCorrected_def (ω₀ t : ℝ) :
    morletCorrected ω₀ t = (exp (I * ω₀ * t) - exp (-(ω₀ : ℂ) ^ 2 / 2)) * exp (-(t : ℂ) ^ 2 / 2) :=
  rfl

/-- The wavelet family at `(a, b) = (1, 0)` is `ψ` itself. -/
@[simp]
theorem waveletDilate_one_zero (ψ : ℝ → ℂ) : waveletDilate ψ 1 0 = ψ := by
  funext t
  simp [waveletDilate_def]

/-- At `a = 0` the wavelet family is the junk value `0`. -/
@[simp]
theorem waveletDilate_zero_left (ψ : ℝ → ℂ) (b t : ℝ) : waveletDilate ψ 0 b t = 0 := by
  simp [waveletDilate_def]

/-- The pointwise modulus of the wavelet family. -/
theorem norm_waveletDilate (ψ : ℝ → ℂ) (a b t : ℝ) :
    ‖waveletDilate ψ a b t‖ = |a| ^ (-(1 / 2 : ℝ)) * ‖ψ ((t - b) / a)‖ := by
  rw [waveletDilate_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) _)]

/-- The wavelet transform is homogeneous in `f`. -/
theorem waveletTransform_const_mul (ψ f : ℝ → ℂ) (c : ℂ) (a b : ℝ) :
    waveletTransform ψ (fun t ↦ c * f t) a b = c * waveletTransform ψ f a b := by
  simp only [waveletTransform_def, ← integral_const_mul]
  congr 1
  funext t
  ring

/-- The wavelet transform is conjugate-homogeneous in `ψ`. -/
theorem waveletTransform_const_mul_left (ψ f : ℝ → ℂ) (c : ℂ) (a b : ℝ) :
    waveletTransform (fun t ↦ c * ψ t) f a b =
      (starRingEnd ℂ) c * waveletTransform ψ f a b := by
  simp only [waveletTransform_def, waveletDilate_def, ← integral_const_mul, map_mul]
  congr 1
  funext t
  ring

end SFIT.Wavelet
