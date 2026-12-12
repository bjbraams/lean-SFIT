/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import DLMFMathlib.Analysis.Integral.Improper
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral

/-!
# Sine Mellin limits

The improper integral `∫₀^∞ x^{s-1} sin x dx` converges on the strip `-1 < Re s < 1`. For
`s ≠ 0` its value `Γ(s) sin(πs/2)` is lean-DLMF's `Complex.tendsto_integral_cpow_mul_sin`; the
reflection formula rewrites it as `π / (2 Γ(1-s) cos(πs/2))`, a form that also holds at `s = 0`,
where the Dirichlet integral (TauCeti's `TauCeti.Contour.tendsto_integral_sin_div_atTop`) gives
`π/2`. GAPS 6.12, Synopsis 6.12.

## Main results

* `SFIT.Mellin.Gamma_mul_sin_eq_pi_div`: `Γ(s) sin(πs/2) = π / (2 Γ(1-s) cos(πs/2))` on the
  punctured strip.
* `SFIT.Mellin.tendsto_integral_cpow_mul_sin`: for `-1 < Re s < 1`, the improper integral has
  the value `π / (2 Γ(1-s) cos(πs/2))`.
-/

public section

open Set MeasureTheory Complex Filter Topology intervalIntegral
open scoped Nat

namespace SFIT.Mellin

/-- `cos(π s / 2) ≠ 0` for `-1 < Re s < 1`. GAPS 6.12, Synopsis 6.12. -/
private lemma cos_pi_mul_div_two_ne_zero {s : ℂ} (hs₀ : -1 < s.re) (hs₁ : s.re < 1) :
    Complex.cos (Real.pi * s / 2) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp h
  have hs' : s = 2 * (k : ℂ) + 1 := by
    have hπ : (↑Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    apply mul_left_cancel₀ hπ
    have hmul : (↑Real.pi * s / 2) * 2 = ↑Real.pi * s := by ring
    rw [← hmul, hk]
    ring
  have hre : s.re = 2 * (k : ℝ) + 1 := by
    have hkC : (k : ℂ) = ↑(k : ℝ) := by norm_cast
    have h2c : (2 : ℂ) = ↑(2 : ℝ) := by norm_cast
    have h1c : (1 : ℂ) = ↑(1 : ℝ) := by norm_cast
    rw [hs', hkC, h2c, h1c, ← ofReal_mul, ← ofReal_add, ofReal_re]
  have habs : 1 ≤ |s.re| := by
    rw [hre]
    rcases le_or_gt (0 : ℤ) k with hk0 | hk0
    · have hkR : (0 : ℝ) ≤ k := by exact_mod_cast hk0
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hk1 : k ≤ -1 := by omega
      have hkR : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
      rw [abs_of_nonpos (by linarith)]
      linarith
  exact (not_lt_of_ge habs) (abs_lt.mpr ⟨hs₀, hs₁⟩)

/-- `sin(π s / 2) ≠ 0` for `-1 < Re s < 1` and `s ≠ 0`. GAPS 6.12, Synopsis 6.12. -/
private lemma sin_pi_mul_div_two_ne_zero {s : ℂ} (hs₀ : -1 < s.re) (hs₁ : s.re < 1) (hs : s ≠ 0) :
    Complex.sin (Real.pi * s / 2) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h
  have hs' : s = 2 * (k : ℂ) := by
    have hπ : (↑Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    apply mul_left_cancel₀ hπ
    have hmul : (↑Real.pi * s / 2) * 2 = ↑Real.pi * s := by ring
    rw [← hmul, hk]
    ring
  have hre : s.re = 2 * (k : ℝ) := by
    have hkC : (k : ℂ) = ↑(k : ℝ) := by norm_cast
    have h2c : (2 : ℂ) = ↑(2 : ℝ) := by norm_cast
    rw [hs', hkC, h2c, ← ofReal_mul, ofReal_re]
  have hlt : |s.re| < 1 := abs_lt.mpr ⟨hs₀, hs₁⟩
  rw [hre, abs_mul, abs_two] at hlt
  have hk0 : k = 0 := by
    by_contra hk1
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hk1
    have hmul : |(k : ℝ)| * 2 < 1 := by
      rw [mul_comm]
      exact hlt
    have : |(k : ℝ)| < 1 / 2 :=
      (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr hmul
    linarith
  exact hs (by simp [hs', hk0])

/-- Reflection form of `Γ(s) sin(π s / 2)` on the strip, for `s ≠ 0`. GAPS 6.12, Synopsis 6.12. -/
theorem Gamma_mul_sin_eq_pi_div {s : ℂ} (hs₀ : -1 < s.re) (hs₁ : s.re < 1) (hs : s ≠ 0) :
    Gamma s * Complex.sin (Real.pi * s / 2) =
      Real.pi / (2 * Gamma (1 - s) * Complex.cos (Real.pi * s / 2)) := by
  have hcos := cos_pi_mul_div_two_ne_zero hs₀ hs₁
  have hsin := sin_pi_mul_div_two_ne_zero hs₀ hs₁ hs
  have hΓ1 : Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero fun m hsm => by
    have hre : (1 - s).re = -↑m := by rw [hsm, neg_re, ← ofReal_natCast, ofReal_re]
    rw [sub_re, one_re] at hre
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith [hs₁, hm]
  have htwo : Complex.sin (↑Real.pi * s) =
      2 * Complex.sin (Real.pi * s / 2) * Complex.cos (Real.pi * s / 2) := by
    rw [← Complex.sin_two_mul]
    congr 1
    ring
  have hsinπ : Complex.sin (↑Real.pi * s) ≠ 0 := by
    rw [htwo]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hsin) hcos
  have href := Complex.Gamma_mul_Gamma_one_sub s
  have hcancel : ↑Real.pi * Complex.sin (Real.pi * s / 2) /
      (2 * Complex.sin (Real.pi * s / 2) * Complex.cos (Real.pi * s / 2)) =
      ↑Real.pi / (2 * Complex.cos (Real.pi * s / 2)) := by
    have hord : 2 * Complex.sin (Real.pi * s / 2) * Complex.cos (Real.pi * s / 2) =
        (2 * Complex.cos (Real.pi * s / 2)) * Complex.sin (Real.pi * s / 2) := by ring
    rw [hord, div_eq_mul_inv, mul_inv_rev]
    set z := Complex.sin (Real.pi * s / 2)
    set w := 2 * Complex.cos (Real.pi * s / 2)
    have hassoc : ↑Real.pi * z * (z⁻¹ * w⁻¹) = ↑Real.pi * (z * z⁻¹) * w⁻¹ := by
      rw [← mul_assoc, mul_assoc ↑Real.pi z z⁻¹]
    rw [hassoc, mul_inv_cancel₀ hsin, mul_one, ← div_eq_mul_inv]
  have hback : ↑Real.pi / (2 * Gamma (1 - s) * Complex.cos (Real.pi * s / 2)) *
      Gamma (1 - s) = ↑Real.pi / (2 * Complex.cos (Real.pi * s / 2)) := by
    have hden : 2 * Gamma (1 - s) * Complex.cos (Real.pi * s / 2) =
        (2 * Complex.cos (Real.pi * s / 2)) * Gamma (1 - s) := by ring
    rw [hden, div_mul_eq_mul_div, div_eq_mul_inv, mul_inv_rev]
    set g := Gamma (1 - s)
    set w := 2 * Complex.cos (Real.pi * s / 2)
    have hassoc : ↑Real.pi * g * (g⁻¹ * w⁻¹) = ↑Real.pi * (g * g⁻¹) * w⁻¹ := by
      rw [← mul_assoc, mul_assoc ↑Real.pi g g⁻¹]
    rw [hassoc, mul_inv_cancel₀ hΓ1, mul_one, ← div_eq_mul_inv]
  apply mul_right_cancel₀ hΓ1
  calc
    Gamma s * Complex.sin (Real.pi * s / 2) * Gamma (1 - s)
        = Gamma s * Gamma (1 - s) * Complex.sin (Real.pi * s / 2) := by ring
    _ = ↑Real.pi / Complex.sin (↑Real.pi * s) * Complex.sin (Real.pi * s / 2) := by rw [href]
    _ = ↑Real.pi * Complex.sin (Real.pi * s / 2) / Complex.sin (↑Real.pi * s) := by ring
    _ = ↑Real.pi * Complex.sin (Real.pi * s / 2) /
          (2 * Complex.sin (Real.pi * s / 2) * Complex.cos (Real.pi * s / 2)) := by rw [htwo]
    _ = ↑Real.pi / (2 * Complex.cos (Real.pi * s / 2)) := hcancel
    _ = Real.pi / (2 * Gamma (1 - s) * Complex.cos (Real.pi * s / 2)) * Gamma (1 - s) :=
          hback.symm

/-- The Dirichlet integral `∫ sin x / x`, as a complex power at `s = 0`. GAPS 6.12,
Synopsis 6.12. -/
private lemma tendsto_integral_cpow_mul_sin_at_zero :
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, (x : ℂ) ^ ((0 : ℂ) - 1) * Real.sin x) atTop
      (𝓝 (Real.pi / (2 * Gamma (1 - 0) * Complex.cos (Real.pi * (0 : ℂ) / 2)))) := by
  have hdir := (continuous_ofReal.tendsto (Real.pi / 2)).comp
    TauCeti.Contour.tendsto_integral_sin_div_atTop
  have hval : (↑(Real.pi / 2) : ℂ) =
      Real.pi / (2 * Gamma (1 - 0) * Complex.cos (Real.pi * (0 : ℂ) / 2)) := by
    rw [sub_zero, Gamma_one, mul_zero, zero_div, Complex.cos_zero, mul_one, mul_one,
      ofReal_div, ofReal_ofNat]
  rw [hval] at hdir
  refine hdir.congr fun R => ?_
  rw [Function.comp_apply, ← intervalIntegral.integral_ofReal]
  refine integral_congr fun x _ => ?_
  rw [zero_sub, cpow_neg_one, ← ofReal_inv, mul_comm, ← ofReal_mul, ← div_eq_mul_inv]

/-- The sine pair: for `-1 < Re s < 1`, `∫₀^R x^{s-1} sin x dx → π / (2 Γ(1-s) cos(πs/2))` as
`R → ∞`; this junk-free form takes the correct value `π/2` at `s = 0`, where `Γ(s) sin(πs/2)` would
give `0`. Sneddon, (4-1-13), p. 264. For real `s` this is lean-DLMF's `DLMF.Gamma.Gamma_sin`.
GAPS 6.12, Synopsis 6.12. -/
theorem tendsto_integral_cpow_mul_sin {s : ℂ} (hs₀ : -1 < s.re) (hs₁ : s.re < 1) :
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * Real.sin x) atTop
      (𝓝 (Real.pi / (2 * Gamma (1 - s) * Complex.cos (Real.pi * s / 2)))) := by
  by_cases hs0 : s = 0
  · subst hs0
    exact tendsto_integral_cpow_mul_sin_at_zero
  · rw [← Gamma_mul_sin_eq_pi_div hs₀ hs₁ hs0]
    exact Complex.tendsto_integral_cpow_mul_sin hs₀ hs₁ hs0

end SFIT.Mellin
