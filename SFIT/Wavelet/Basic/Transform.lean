/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import TauCeti.Analysis.Fourier.LpSpace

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

We use the synopsis kernel `exp(-2πi t ξ)`. Debnath–Bhatta use unitary angular frequency,
so that their Fourier transform at `ω = 2πξ` equals ours at `ξ` divided by `√(2π)`.
Their factor `2π` in (19.2.8) cancels the square of this normalization.

Synopsis 15.1–15.3 and 15.7–15.9, GAPS section 15. Debnath–Bhatta, §19.2, pp. 594–600,
and §19.5, Exercise 2, pp. 612–613.
-/

public noncomputable section

open MeasureTheory Complex
open scoped ENNReal FourierTransform

namespace SFIT.Wavelet

/-- The wavelet family `ψ_{a,b} (t) = |a|^{-1/2} ψ ((t - b) / a)`. At `a = 0` it is `0`.
Synopsis 15.2; Debnath–Bhatta, Definition 19.2.2, p. 597. GAPS 15.2. -/
@[expose]
def waveletDilate (ψ : ℝ → ℂ) (a b t : ℝ) : ℂ :=
  ((|a| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ψ ((t - b) / a)

/-- The defining formula of `waveletDilate`. GAPS 15.2, Synopsis 15.2. -/
theorem waveletDilate_def (ψ : ℝ → ℂ) (a b t : ℝ) :
    waveletDilate ψ a b t = ((|a| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ψ ((t - b) / a) := rfl

/-- The continuous wavelet transform `W_ψ f (a, b) = ∫ conj (ψ_{a,b} (t)) f (t) dt`, a Bochner
integral (junk value `0` when the integrand is not integrable). GAPS 15.2, Synopsis 15.3.
Debnath–Bhatta, (19.2.4), p. 597. -/
@[expose]
def waveletTransform (ψ f : ℝ → ℂ) (a b : ℝ) : ℂ :=
  ∫ t, (starRingEnd ℂ) (waveletDilate ψ a b t) * f t

/-- The defining formula of `waveletTransform`. GAPS 15.2, Synopsis 15.3. -/
theorem waveletTransform_def (ψ f : ℝ → ℂ) (a b : ℝ) :
    waveletTransform ψ f a b = ∫ t, (starRingEnd ℂ) (waveletDilate ψ a b t) * f t := rfl

/-- The admissibility constant `C_ψ = ∫ |𝓕 ψ (ξ)|² / |ξ| dξ ∈ [0, ∞]` of `ψ ∈ L²(ℝ)`, with the
`L²` Fourier transform. At `ξ = 0`, `‖0‖ₑ = 0` and the quotient is `∞` or `0/0 = 0`; a null set.
Synopsis 15.1; Debnath–Bhatta, (19.2.8), p. 598. GAPS 15.1. -/
@[expose]
def waveletAdmissibility (ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ≥0∞ :=
  ∫⁻ ξ, ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ₑ ^ 2 / ‖ξ‖ₑ

/-- The defining formula of `waveletAdmissibility`. GAPS 15.1, Synopsis 15.1. -/
theorem waveletAdmissibility_def (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    waveletAdmissibility ψ =
      ∫⁻ ξ, ‖((𝓕 ψ : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ₑ ^ 2 / ‖ξ‖ₑ := rfl

/-- `ψ ∈ L²(ℝ)` is an admissible wavelet: `C_ψ < ∞`. Synopsis 15.1. GAPS 15.1. -/
@[expose]
def IsWavelet (ψ : Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  waveletAdmissibility ψ < ⊤

/-- The defining property of `IsWavelet`. GAPS 15.1, Synopsis 15.1. -/
theorem isWavelet_iff (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    IsWavelet ψ ↔ waveletAdmissibility ψ < ⊤ := Iff.rfl

/-- For `ψ ∈ L¹ ∩ L²`, the admissibility constant is computed from the `L¹` Fourier transform:
`C_ψ = ∫⁻ |𝓕 ψ (ξ)|² / |ξ| dξ`. Uses TauCeti's `Integrable.coeFn_fourier_toLp`. GAPS 15.1,
Synopsis 15.1; Debnath–Bhatta, (19.2.8), p. 598. -/
theorem waveletAdmissibility_toLp_eq_lintegral {ψ : ℝ → ℂ} (h1 : Integrable ψ)
    (h2 : MemLp ψ 2) :
    waveletAdmissibility (h2.toLp ψ) = ∫⁻ ξ, ‖𝓕 ψ ξ‖ₑ ^ 2 / ‖ξ‖ₑ := by
  rw [waveletAdmissibility_def]
  refine lintegral_congr_ae ?_
  filter_upwards [h1.coeFn_fourier_toLp h2] with ξ hξ
  rw [hξ]

/-- The Haar wavelet `1_{[0,1/2)} - 1_{[1/2,1)}`. Synopsis 15.7; Debnath–Bhatta, Example
19.2.1, p. 594. GAPS 15.7. -/
@[expose]
def haarWavelet (t : ℝ) : ℂ :=
  (Set.Ico (0 : ℝ) (1 / 2)).indicator 1 t - (Set.Ico (1 / 2 : ℝ) 1).indicator 1 t

/-- The defining formula of `haarWavelet`. GAPS 15.7, Synopsis 15.7. -/
theorem haarWavelet_def (t : ℝ) :
    haarWavelet t =
      (Set.Ico (0 : ℝ) (1 / 2)).indicator 1 t - (Set.Ico (1 / 2 : ℝ) 1).indicator 1 t := rfl

/-- The Mexican hat wavelet `(1 - t²) e^{-t²/2}`. GAPS 15.7(ii), Synopsis 15.8.
Debnath–Bhatta, §19.5, Exercise 2(b), p. 612. -/
@[expose]
def mexicanHat (t : ℝ) : ℂ :=
  ((1 - t ^ 2) * Real.exp (-(t ^ 2) / 2) : ℝ)

/-- The defining formula of `mexicanHat`. GAPS 15.7, Synopsis 15.8. -/
theorem mexicanHat_def (t : ℝ) : mexicanHat t = ((1 - t ^ 2) * Real.exp (-(t ^ 2) / 2) : ℝ) :=
  rfl

/-- The Morlet function `e^{i ω₀ t - t²/2}` (not admissible). GAPS 15.7(iii), Synopsis 15.9.
Debnath–Bhatta, §19.5, Exercise 2(c), p. 613. -/
@[expose]
def morlet (ω₀ t : ℝ) : ℂ :=
  exp (I * ω₀ * t - t ^ 2 / 2)

/-- The defining formula of `morlet`. GAPS 15.7, Synopsis 15.9. -/
theorem morlet_def (ω₀ t : ℝ) : morlet ω₀ t = exp (I * ω₀ * t - t ^ 2 / 2) := rfl

/-- The corrected Morlet wavelet `(e^{i ω₀ t} - e^{-ω₀²/2}) e^{-t²/2}`. Synopsis 15.9.
GAPS entry 15.7(iii), correcting Debnath–Bhatta, §19.5, Exercise 2(c), p. 613. -/
@[expose]
def morletCorrected (ω₀ t : ℝ) : ℂ :=
  (exp (I * ω₀ * t) - exp (-(ω₀ : ℂ) ^ 2 / 2)) * exp (-(t : ℂ) ^ 2 / 2)

/-- The defining formula of `morletCorrected`. GAPS 15.7, Synopsis 15.9. -/
theorem morletCorrected_def (ω₀ t : ℝ) :
    morletCorrected ω₀ t = (exp (I * ω₀ * t) - exp (-(ω₀ : ℂ) ^ 2 / 2)) * exp (-(t : ℂ) ^ 2 / 2) :=
  rfl

/-- The wavelet family at `(a, b) = (1, 0)` is `ψ` itself. GAPS 15.2, Synopsis 15.2. -/
@[simp]
theorem waveletDilate_one_zero (ψ : ℝ → ℂ) : waveletDilate ψ 1 0 = ψ := by
  funext t
  simp [waveletDilate_def]

/-- At `a = 0` the wavelet family is the junk value `0`. GAPS 15.2, Synopsis 15.2. -/
@[simp]
theorem waveletDilate_zero_left (ψ : ℝ → ℂ) (b t : ℝ) : waveletDilate ψ 0 b t = 0 := by
  simp [waveletDilate_def]

/-- At `a = 0` the wavelet transform is the junk value `0`. GAPS 15.2, Synopsis 15.3. -/
@[simp]
theorem waveletTransform_zero_left (ψ f : ℝ → ℂ) (b : ℝ) : waveletTransform ψ f 0 b = 0 := by
  simp [waveletTransform_def, waveletDilate_zero_left]

/-- The pointwise modulus of the wavelet family. GAPS 15.2, Synopsis 15.2. -/
theorem norm_waveletDilate (ψ : ℝ → ℂ) (a b t : ℝ) :
    ‖waveletDilate ψ a b t‖ = |a| ^ (-(1 / 2 : ℝ)) * ‖ψ ((t - b) / a)‖ := by
  rw [waveletDilate_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) _)]

/-- The wavelet transform is homogeneous in `f`. GAPS 15.2, Synopsis 15.3. -/
theorem waveletTransform_const_mul (ψ f : ℝ → ℂ) (c : ℂ) (a b : ℝ) :
    waveletTransform ψ (fun t ↦ c * f t) a b = c * waveletTransform ψ f a b := by
  simp only [waveletTransform_def, ← integral_const_mul]
  congr 1
  funext t
  ring

/-- The wavelet transform is conjugate-homogeneous in `ψ`. GAPS 15.2, Synopsis 15.3. -/
theorem waveletTransform_const_mul_left (ψ f : ℝ → ℂ) (c : ℂ) (a b : ℝ) :
    waveletTransform (fun t ↦ c * ψ t) f a b =
      (starRingEnd ℂ) c * waveletTransform ψ f a b := by
  simp only [waveletTransform_def, waveletDilate_def, ← integral_const_mul, map_mul]
  congr 1
  funext t
  ring

end SFIT.Wavelet
