/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Hankel.Basic
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import DLMF.Legendre.Basic.Functions
import DLMF.Bessel.IntegralTransforms
import SFIT.Mellin.Pairs

/-!
# Exponential, Gaussian and power kernels of the Hankel transform

GAPS entry 10.8 (family 10.8, 10.9, 10.13); synopsis 10.8, 10.9, 10.13. Sources: Sneddon,
§5.10; Davies, §7.1; Watson, §13.2–13.3; DLMF 10.22.43, 10.22.51–52, 10.22.54.

The Weber integral (b) is lean-DLMF's `DLMF.Bessel.besselJ_gaussian_integral_complex`,
rewritten as a Hankel transform. The Mellin form `𝓗_ν[f](k) = 𝓜[f(r) J_ν(kr)](2)` is
`SFIT.Hankel.hankelTransform_eq_mellin`.

## Main results

* `SFIT.Hankel.hankelTransform_cpow_mul_exp_sq` (proved).
* `SFIT.Hankel.hankelTransform_inv_mul_exp`, `hankelTransform_cpow_mul_exp`,
  `hankelTransform_cpow_sub_one_mul_exp`, `integrableOn_cpow_mul_besselJ_iff` (admitted).
* `tendsto_integral_cpow_mul_besselJ` is the specialization at `s+1` of the admitted
  Mellin formula in `SFIT.Mellin.Pairs`.
-/

public section

open Complex MeasureTheory Set Filter
open scoped Real Topology

namespace SFIT.Hankel

/-- **Weber's integral** (GAPS 10.8(b); synopsis 10.9; DLMF 10.22.52; Watson §13.3): for
`Re a > 0`, `Re(μ + ν) > -1` and `k > 0`, `𝓗_ν[r^{μ-1} e^{-ar²}](k) =
Γ((μ+ν+1)/2) k^ν / (2^{ν+1} a^{(μ+ν+1)/2}) ₁F̃₁((μ+ν+1)/2; ν+1; -k²/(4a))`, with the
regularized Kummer function and principal powers. -/
theorem hankelTransform_cpow_mul_exp_sq {μ ν a : ℂ} (hμν : -1 < (μ + ν).re)
    (ha : 0 < a.re) {k : ℝ} (hk : 0 < k) :
    hankelTransform ν (fun r => (r : ℂ) ^ (μ - 1) * exp (-a * r ^ 2)) k =
      Gamma ((μ + ν + 1) / 2) * (k : ℂ) ^ ν / (2 ^ (ν + 1) * a ^ ((μ + ν + 1) / 2)) *
        regularizedHGFun {(μ + ν + 1) / 2} {ν + 1} (-(k : ℂ) ^ 2 / (4 * a)) := by
  have h1 : 0 < (μ + 1 + ν).re := by simp only [add_re, one_re] at hμν ⊢; linarith
  have hD := DLMF.Bessel.besselJ_gaussian_integral_complex (μ := μ + 1) (ν := ν) h1 ha hk
  rw [hankelTransform_complex]
  have hcongr : ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (μ - 1) * exp (-a * r ^ 2) *
      besselJ ν (k * r) * r = ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (μ + 1 - 1) *
        exp (-a * (r : ℂ) ^ 2) * besselJ ν (k * r) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hr)
    rw [add_sub_cancel_right, cpow_sub _ _ hr0, cpow_one]
    field_simp
  rw [hcongr, hD, show (k : ℂ) / 2 = ((k : ℝ) : ℂ) / ((2 : ℝ) : ℂ) by push_cast; rfl,
    div_cpow_ofReal_nonneg hk.le zero_le_two, cpow_neg, cpow_add _ _ two_ne_zero, cpow_one]
  push_cast
  rw [show (μ + 1 + ν) / 2 = (μ + ν + 1) / 2 by ring]
  field_simp

/-- **First Lipschitz–Hankel integral** (GAPS 10.8(a); synopsis 10.8; DLMF 10.22.54 at
`μ = 0`, continued to complex `a`): for `Re a > 0`, `Re ν > -1` and `k > 0`,
`𝓗_ν[r^{-1} e^{-ar}](k) = k^ν (a² + k²)^{-1/2} (a + (a² + k²)^{1/2})^{-ν}` (principal branches). -/
theorem hankelTransform_inv_mul_exp {ν a : ℂ} (hν : -1 < ν.re) (ha : 0 < a.re)
    {k : ℝ} (hk : 0 < k) :
    hankelTransform ν (fun r => (r : ℂ)⁻¹ * exp (-a * r)) k =
      (k : ℂ) ^ ν /
        ((a ^ 2 + k ^ 2) ^ (1 / 2 : ℂ) * (a + (a ^ 2 + k ^ 2) ^ (1 / 2 : ℂ)) ^ ν) := by
  sorry

/-- **Second Lipschitz–Hankel integral** (GAPS 10.8(a); synopsis 10.8; Sneddon (5-10-6)): for
`Re a > 0`, `Re ν > -1` and `k > 0`,
`𝓗_ν[r^ν e^{-ar}](k) = 2^{ν+1} Γ(ν + 3/2) a k^ν / (√π (a² + k²)^{ν+3/2})`. -/
theorem hankelTransform_cpow_mul_exp {ν a : ℂ} (hν : -1 < ν.re) (ha : 0 < a.re)
    {k : ℝ} (hk : 0 < k) :
    hankelTransform ν (fun r => (r : ℂ) ^ ν * exp (-a * r)) k =
      2 ^ (ν + 1) * Gamma (ν + 3 / 2) * a * (k : ℂ) ^ ν /
        (Real.sqrt π * (a ^ 2 + k ^ 2) ^ (ν + 3 / 2)) := by
  sorry

/-- **Laplace transform of `r^μ J_ν` in Ferrers form** (GAPS 10.8(a); synopsis 10.8; DLMF
10.22.54 with 14.3.1): for `a > 0`, `Re(μ + ν) > -1` and `k > 0`,
`𝓗_ν[r^{μ-1} e^{-ar}](k) = Γ(μ+ν+1) (a² + k²)^{-(μ+1)/2} 𝖯_μ^{-ν}(a (a² + k²)^{-1/2})`. -/
theorem hankelTransform_cpow_sub_one_mul_exp {μ ν : ℂ} (hμν : -1 < (μ + ν).re) {a : ℝ}
    (ha : 0 < a) {k : ℝ} (hk : 0 < k) :
    hankelTransform ν (fun r => (r : ℂ) ^ (μ - 1) * exp (-(a : ℂ) * r)) k =
      Gamma (μ + ν + 1) * ((a ^ 2 + k ^ 2 : ℝ) : ℂ) ^ (-(μ + 1) / 2) *
        DLMF.Legendre.ferrersP μ (-ν) (a / Real.sqrt (a ^ 2 + k ^ 2)) := by
  sorry

/-- **Mellin transform of `J_ν`, conditionally convergent** (GAPS 10.8(c); synopsis 10.13;
DLMF 10.22.43): for `-1 - Re ν < Re s < 1/2` and `k > 0`,
`lim_{R→∞} ∫₀^R r^s J_ν(kr) dr = 2^s Γ((s+ν+1)/2) / (k^{s+1} Γ((ν-s+1)/2))`. -/
theorem tendsto_integral_cpow_mul_besselJ {ν s : ℂ} (h₀ : -1 < (s + ν).re)
    (h₁ : s.re < 1 / 2) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun R => ∫ r in (0 : ℝ)..R, (r : ℂ) ^ s * besselJ ν (k * r)) atTop
      (𝓝 (2 ^ s * Gamma ((s + ν + 1) / 2) / ((k : ℂ) ^ (s + 1) *
        Gamma ((ν - s + 1) / 2)))) := by
  have h := SFIT.Mellin.tendsto_integral_cpow_mul_besselJ (ν := ν) (s := s + 1) hk
    (by rw [add_re] at h₀; rw [add_re, one_re]; linarith)
    (by rw [add_re, one_re]; linarith)
  rw [add_sub_cancel_right, cpow_neg, show ν + (s + 1) = s + ν + 1 by ring,
    show (ν - (s + 1)) / 2 + 1 = (ν - s + 1) / 2 by ring] at h
  convert h using 2
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- **Absolute convergence of the Mellin integral of `J_ν`** (GAPS 10.8(c); synopsis 10.13;
Watson §13.24): for `-1 - Re ν < Re s` and `k > 0`, `r ↦ r^s J_ν(kr)` is integrable on
`(0, ∞)` if and only if `Re s < -1/2`. -/
theorem integrableOn_cpow_mul_besselJ_iff {ν s : ℂ} (h₀ : -1 < (s + ν).re) {k : ℝ}
    (hk : 0 < k) :
    IntegrableOn (fun r : ℝ => (r : ℂ) ^ s * besselJ ν (k * r)) (Ioi 0) ↔ s.re < -1 / 2 := by
  sorry

end SFIT.Hankel
