/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Wavelet.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Admissibility, the wavelet transform, the Parseval formula and examples

* 15.1: `integral_eq_zero_of_waveletAdmissibility_lt_top`,
  `waveletAdmissibility_lt_top_of_integral_eq_zero`, `waveletAdmissibility_convolution_le`.
* 15.2: `eLpNorm_waveletDilate`, `waveletTransform_eq_integral_fourier`,
  `continuousOn_waveletTransform`, `norm_waveletTransform_le`, `waveletTransform_comp_sub`,
  `waveletTransform_dilate`.
* 15.4: `integral_waveletTransform_mul_conj`, `integral_waveletTransform_mul_conj_pos`,
  `waveletTransform_reproducing`.
* 15.7: the Haar, Mexican hat and Morlet examples.

All admitted. Entry 15.11 (the Bessel wavelet transform) is deferred: it rests on the Hankel
Plancherel theorem and Hankel translation of section 10 (GAPS items 10.4 and 10.14), another
area.

Synopsis 15.1–15.9; GAPS entries 15.1, 15.2, 15.4 and 15.7. Debnath–Bhatta, §10.3,
pp. 517–525, Theorems 10.3.1–10.3.3 and Examples 10.3.1–10.3.3.
-/

public noncomputable section

open MeasureTheory Complex
open scoped ENNReal FourierTransform Real

namespace SFIT.Wavelet

/-- Admissibility forces mean zero: if `ψ ∈ L¹ ∩ L²` and `C_ψ < ∞`, then `∫ ψ = 𝓕 ψ (0) = 0`.
Synopsis 15.1; GAPS entry 15.1(i); Debnath–Bhatta, §10.3, p. 517. -/
theorem integral_eq_zero_of_waveletAdmissibility_lt_top {ψ : ℝ → ℂ} (h1 : Integrable ψ)
    (h2 : MemLp ψ 2) (hC : waveletAdmissibility (h2.toLp ψ) < ⊤) : ∫ t, ψ t = 0 := by
  sorry

/-- Mean zero and a first moment give admissibility: if `ψ ∈ L¹ ∩ L²`, `t ψ (t)` is integrable
and `∫ ψ = 0`, then `C_ψ < ∞`. Synopsis 15.1; GAPS entry 15.1(ii); Debnath–Bhatta, §10.3,
p. 518. -/
theorem waveletAdmissibility_lt_top_of_integral_eq_zero {ψ : ℝ → ℂ} (h1 : Integrable ψ)
    (h2 : MemLp ψ 2) (hmom : Integrable fun t ↦ t * ψ t) (h0 : ∫ t, ψ t = 0) :
    waveletAdmissibility (h2.toLp ψ) < ⊤ := by
  sorry

/-- Convolution preserves admissibility: if `ψ ∈ L²` and `φ ∈ L¹`, then `ψ * φ ∈ L²` and
`C_{ψ * φ} ≤ ‖φ‖₁² C_ψ` (the synopsis also assumes `φ` bounded, which is not needed).
Synopsis 15.1; GAPS entry 15.1(iii); Debnath–Bhatta, §10.3, p. 518. -/
theorem waveletAdmissibility_convolution_le {ψ φ : ℝ → ℂ} (hψ : MemLp ψ 2)
    (hφ : Integrable φ) :
    ∃ h : MemLp (convolution ψ φ (ContinuousLinearMap.mul ℂ ℂ) volume) 2,
      waveletAdmissibility (h.toLp _) ≤
        ENNReal.ofReal (∫ t, ‖φ t‖) ^ 2 * waveletAdmissibility (hψ.toLp ψ) := by
  sorry

/-- The wavelet family has the norm of `ψ`: for `ψ ∈ L²` and `a ≠ 0`,
`‖ψ_{a,b}‖₂ = ‖ψ‖₂`. Synopsis 15.2; GAPS entry 15.2(i); Debnath–Bhatta, §10.3, p. 517. -/
theorem eLpNorm_waveletDilate (ψ : ℝ → ℂ) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    eLpNorm (waveletDilate ψ a b) 2 volume = eLpNorm ψ 2 volume := by
  sorry

/-- The wavelet transform on the Fourier side: for `ψ, f ∈ L²`, `a ≠ 0` and every `b`,
`W_ψ f (a, b) = |a|^{1/2} ∫ 𝓕 f (ξ) conj (𝓕 ψ (a ξ)) e^{2π i b ξ} dξ` with `L²` Fourier
transforms. Synopsis 15.2–15.3; GAPS entry 15.2(ii); Debnath–Bhatta, (10.3.5), p. 518. -/
theorem waveletTransform_eq_integral_fourier {ψ f : ℝ → ℂ} (hψ : MemLp ψ 2) (hf : MemLp f 2)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    waveletTransform ψ f a b = ((|a| ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      ∫ ξ, ((𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ *
        (starRingEnd ℂ) (((𝓕 (hψ.toLp ψ) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) (a * ξ)) *
        exp (2 * π * I * b * ξ) := by
  sorry

/-- Continuity of the wavelet transform: for `ψ, f ∈ L²`, `(a, b) ↦ W_ψ f (a, b)` is continuous
on `a ≠ 0`. Synopsis 15.2; GAPS entry 15.2(iii); Debnath–Bhatta, §10.3, p. 518. -/
theorem continuousOn_waveletTransform {ψ f : ℝ → ℂ} (hψ : MemLp ψ 2) (hf : MemLp f 2) :
    ContinuousOn (fun q : ℝ × ℝ ↦ waveletTransform ψ f q.1 q.2) {q | q.1 ≠ 0} := by
  sorry

/-- The Cauchy–Schwarz bound: for `ψ, f ∈ L²` and `a ≠ 0`,
`|W_ψ f (a, b)| ≤ ‖f‖₂ ‖ψ‖₂`. Synopsis 15.2; GAPS entry 15.2(iii); Debnath–Bhatta, §10.3,
p. 518. -/
theorem norm_waveletTransform_le {ψ f : ℝ → ℂ} (hψ : MemLp ψ 2) (hf : MemLp f 2) {a : ℝ}
    (ha : a ≠ 0) (b : ℝ) :
    ‖waveletTransform ψ f a b‖ ≤
      (eLpNorm f 2 volume).toReal * (eLpNorm ψ 2 volume).toReal := by
  sorry

/-- Translation covariance: `W_ψ [f (· - c)] (a, b) = W_ψ f (a, b - c)` for `a ≠ 0`.
Synopsis 15.2; GAPS entry 15.2(iv); Debnath–Bhatta, §10.3, p. 519. -/
theorem waveletTransform_comp_sub (ψ f : ℝ → ℂ) {a : ℝ} (ha : a ≠ 0) (b c : ℝ) :
    waveletTransform ψ (fun t ↦ f (t - c)) a b = waveletTransform ψ f a (b - c) := by
  sorry

/-- Dilation covariance: for `s > 0` and `a ≠ 0`,
`W_ψ [s^{-1/2} f (· / s)] (a, b) = W_ψ f (a / s, b / s)`. Synopsis 15.2; GAPS entry 15.2(iv);
Debnath–Bhatta, §10.3, p. 519. -/
theorem waveletTransform_dilate (ψ f : ℝ → ℂ) {s : ℝ} (hs : 0 < s) {a : ℝ} (ha : a ≠ 0)
    (b : ℝ) :
    waveletTransform ψ (fun t ↦ ((s ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * f (t / s)) a b =
      waveletTransform ψ f (a / s) (b / s) := by
  sorry

/-- The Parseval formula: for `ψ ∈ L²` with `C_ψ < ∞` and `f, g ∈ L²`,
`(a, b) ↦ W_ψ f (a, b) conj (W_ψ g (a, b)) a^{-2}` is integrable on `ℝ²` and its integral is
`C_ψ ⟨f, g⟩ = C_ψ ∫ f conj g`. Synopsis 15.4–15.5; GAPS entry 15.4(i); Debnath–Bhatta,
Theorem 10.3.1, p. 520. -/
theorem integral_waveletTransform_mul_conj {ψ f g : ℝ → ℂ} (hψ : MemLp ψ 2)
    (hC : waveletAdmissibility (hψ.toLp ψ) < ⊤) (hf : MemLp f 2) (hg : MemLp g 2) :
    Integrable (fun q : ℝ × ℝ ↦ waveletTransform ψ f q.1 q.2 *
        (starRingEnd ℂ) (waveletTransform ψ g q.1 q.2) / (q.1 : ℂ) ^ 2) ∧
      ∫ q : ℝ × ℝ, waveletTransform ψ f q.1 q.2 *
          (starRingEnd ℂ) (waveletTransform ψ g q.1 q.2) / (q.1 : ℂ) ^ 2 =
        (waveletAdmissibility (hψ.toLp ψ)).toReal * ∫ t, (starRingEnd ℂ) (g t) * f t := by
  sorry

/-- The Parseval formula over `a > 0`: if moreover
`∫_0^∞ |𝓕 ψ (ξ)|² ξ⁻¹ dξ = ∫_0^∞ |𝓕 ψ (-ξ)|² ξ⁻¹ dξ` (for example `ψ` real), then the integral
over `a > 0` is `(C_ψ / 2) ∫ f conj g`. Synopsis 15.4; GAPS entry 15.4(i); Debnath–Bhatta,
(10.3.13), p. 521. -/
theorem integral_waveletTransform_mul_conj_pos {ψ f g : ℝ → ℂ} (hψ : MemLp ψ 2)
    (hC : waveletAdmissibility (hψ.toLp ψ) < ⊤)
    (hsym : ∫⁻ ξ in Set.Ioi 0,
        ‖((𝓕 (hψ.toLp ψ) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) ξ‖ₑ ^ 2 / ‖ξ‖ₑ =
      ∫⁻ ξ in Set.Ioi 0,
        ‖((𝓕 (hψ.toLp ψ) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) (-ξ)‖ₑ ^ 2 / ‖ξ‖ₑ)
    (hf : MemLp f 2) (hg : MemLp g 2) :
    ∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.univ, waveletTransform ψ f q.1 q.2 *
        (starRingEnd ℂ) (waveletTransform ψ g q.1 q.2) / (q.1 : ℂ) ^ 2 =
      ((waveletAdmissibility (hψ.toLp ψ)).toReal / 2) * ∫ t, (starRingEnd ℂ) (g t) * f t := by
  sorry

/-- The reproducing-kernel identity of the range: for `ψ ∈ L²` with `0 < C_ψ < ∞`, `f ∈ L²` and
`a' ≠ 0`, `W_ψ f (a', b') = ∬ W_ψ f (a, b) K (a', b'; a, b) a^{-2} db da` with
`K = C_ψ⁻¹ ⟨ψ_{a,b}, ψ_{a',b'}⟩ = C_ψ⁻¹ W_ψ ψ_{a,b} (a', b')`. This is the necessity half of the
range characterization 15.4(iii); the closedness of the range and the converse are deferred.
Synopsis 15.6; GAPS entry 15.4(iii); Debnath–Bhatta, Theorem 10.3.3, p. 523. -/
theorem waveletTransform_reproducing {ψ f : ℝ → ℂ} (hψ : MemLp ψ 2)
    (hC0 : waveletAdmissibility (hψ.toLp ψ) ≠ 0) (hC : waveletAdmissibility (hψ.toLp ψ) < ⊤)
    (hf : MemLp f 2) {a' : ℝ} (ha' : a' ≠ 0) (b' : ℝ) :
    waveletTransform ψ f a' b' =
      ((waveletAdmissibility (hψ.toLp ψ)).toReal⁻¹ : ℂ) *
        ∫ q : ℝ × ℝ, waveletTransform ψ f q.1 q.2 *
          waveletTransform ψ (waveletDilate ψ q.1 q.2) a' b' / (q.1 : ℂ) ^ 2 := by
  sorry

/-- The Haar wavelet: `∫ ψ = 0`, `‖ψ‖₂ = 1` and `C_ψ = 2 log 2`. Synopsis 15.7; GAPS entry
15.7(i); Debnath–Bhatta, Example 10.3.1, p. 518. -/
theorem haarWavelet_properties (h : MemLp haarWavelet 2) :
    ∫ t, haarWavelet t = 0 ∧ eLpNorm haarWavelet 2 volume = 1 ∧
      waveletAdmissibility (h.toLp haarWavelet) = ENNReal.ofReal (2 * Real.log 2) := by
  sorry

/-- The Mexican hat wavelet: `ψ = -(d/dt)² e^{-t²/2}`, `∫ ψ = ∫ t ψ = 0`,
`∫ t² ψ = -2 √(2π)`, `𝓕 ψ (ξ) = √(2π) (2πξ)² e^{-2π² ξ²}` and `C_ψ = 2π`. Synopsis 15.8; GAPS
entry 15.7(ii); Debnath–Bhatta, Example 10.3.2, p. 519. -/
theorem mexicanHat_properties (h : MemLp mexicanHat 2) :
    (∀ t, mexicanHat t = -iteratedDeriv 2 (fun s : ℝ ↦ (Real.exp (-(s ^ 2) / 2) : ℂ)) t) ∧
      ∫ t, mexicanHat t = 0 ∧ ∫ t, t * mexicanHat t = 0 ∧
      ∫ t, t ^ 2 * mexicanHat t = -2 * Real.sqrt (2 * π) ∧
      (∀ ξ : ℝ, 𝓕 mexicanHat ξ =
        (Real.sqrt (2 * π) * (2 * π * ξ) ^ 2 * Real.exp (-2 * π ^ 2 * ξ ^ 2) : ℝ)) ∧
      waveletAdmissibility (h.toLp mexicanHat) = ENNReal.ofReal (2 * π) := by
  sorry

/-- The Morlet function is not admissible: `𝓕 ψ (0) = √(2π) e^{-ω₀²/2} ≠ 0`, so `C_ψ = ∞`.
Synopsis 15.9; GAPS entry 15.7(iii); Debnath–Bhatta, Example 10.3.3, p. 519. -/
theorem waveletAdmissibility_morlet (ω₀ : ℝ) (h : MemLp (morlet ω₀) 2) :
    waveletAdmissibility (h.toLp (morlet ω₀)) = ⊤ := by
  sorry

/-- The corrected Morlet wavelet has mean zero and is admissible; it is nonzero exactly when
`ω₀ ≠ 0`. Synopsis 15.9; GAPS entry 15.7(iii); Debnath–Bhatta, Example 10.3.3, p. 519. -/
theorem morletCorrected_properties (ω₀ : ℝ) (h : MemLp (morletCorrected ω₀) 2) :
    ∫ t, morletCorrected ω₀ t = 0 ∧
      waveletAdmissibility (h.toLp (morletCorrected ω₀)) < ⊤ ∧
      (morletCorrected ω₀ ≠ 0 ↔ ω₀ ≠ 0) := by
  sorry

end SFIT.Wavelet
