/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Hankel.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Hankel translation and convolution

GAPS entry 10.14; synopsis 10.14. Sources: Hirschman, *Variation diminishing Hankel transforms*,
J. Analyse Math. 8 (1960/61), §2; Haimo, *Integral equations associated with Hankel
convolutions*, Trans. AMS 116 (1965), §2; Watson, §11.41 (Gegenbauer's product formula).

The definitions are in `SFIT.Hankel.Basic.Convolution`.

## Main results

* `SFIT.Hankel.hankelTriangleKernel_comm` (symmetry, proved in the foundational layer).
* `SFIT.Hankel.hankelTriangleKernel_nonneg` (proved).
* `SFIT.Hankel.hankelTransformNormalized_eq_hankelTransform`,
  `SFIT.Hankel.integral_hankelTriangleKernel`,
  `SFIT.Hankel.integral_besselJNormalized_mul_hankelTriangleKernel`,
  `SFIT.Hankel.eLpNorm_hankelConvolution_le_one`,
  `SFIT.Hankel.hankelTransformNormalized_hankelConvolution`,
  `SFIT.Hankel.eLpNorm_hankelConvolution_le` (admitted).
-/

public section

open Complex MeasureTheory Set
open scoped Real ENNReal

namespace SFIT.Hankel

/-- **Nonnegativity of the triangle kernel** (GAPS 10.14; synopsis 10.14): for `ν > -1/2` and
`x, y > 0`, `D_ν(x, y, z) ≥ 0`. -/
theorem hankelTriangleKernel_nonneg {ν : ℝ} (hν : -1 / 2 < ν) {x y : ℝ} (hx : 0 < x)
    (hy : 0 < y) (z : ℝ) : 0 ≤ hankelTriangleKernel ν x y z := by
  rw [hankelTriangleKernel_def]
  split_ifs with h
  · have hz : 0 < z := lt_of_le_of_lt (abs_nonneg _) h.1
    have hΓ₁ : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hΓ₂ : 0 < Real.Gamma (ν + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hA : 0 ≤ triangleArea x y z := by
      rw [triangleArea_def]; positivity
    have hxyz : 0 < x * y * z := by positivity
    positivity
  · exact le_rfl

/-- **The normalized transform as a Hankel transform** (GAPS 10.14; synopsis 10.14): for
`ν > -1/2` and `k > 0`, `f̃(k) = k^{-ν} 𝓗_ν[r^ν f](k)`. -/
theorem hankelTransformNormalized_eq_hankelTransform {ν : ℝ} (hν : -1 / 2 < ν) (f : ℝ → ℂ)
    {k : ℝ} (hk : 0 < k) :
    hankelTransformNormalized ν f k =
      (k : ℂ) ^ (-(ν : ℂ)) * hankelTransform ν (fun r => (r : ℂ) ^ (ν : ℂ) * f r) k := by
  sorry

/-- **Normalization of the triangle kernel** (GAPS 10.14; synopsis 10.14; Hirschman §2): for
`ν > -1/2` and `x, y > 0`, `∫ D_ν(x, y, z) dm_ν(z) = 1`. -/
theorem integral_hankelTriangleKernel {ν : ℝ} (hν : -1 / 2 < ν) {x y : ℝ} (hx : 0 < x)
    (hy : 0 < y) : ∫ z, hankelTriangleKernel ν x y z ∂hankelMeasure ν = 1 := by
  sorry

/-- **Product formula** (GAPS 10.14; synopsis 10.14; Watson §11.41; Hirschman §2): for
`ν > -1/2`, `x, y > 0` and real `t`, `∫ 𝔧_ν(zt) D_ν(x, y, z) dm_ν(z) = 𝔧_ν(xt) 𝔧_ν(yt)`. -/
theorem integral_besselJNormalized_mul_hankelTriangleKernel {ν : ℝ} (hν : -1 / 2 < ν)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : ℝ) :
    ∫ z, besselJNormalized ν (z * t) * hankelTriangleKernel ν x y z ∂hankelMeasure ν =
      besselJNormalized ν (x * t) * besselJNormalized ν (y * t) := by
  sorry

/-- **`L¹` bound for the Hankel convolution** (GAPS 10.14; synopsis 10.14; Hirschman §2): for
`ν > -1/2` and `f, g ∈ L¹(dm_ν)`, `‖f # g‖₁ ≤ ‖f‖₁ ‖g‖₁`. -/
theorem eLpNorm_hankelConvolution_le_one {ν : ℝ} (hν : -1 / 2 < ν) {f g : ℝ → ℂ}
    (hf : Integrable f (hankelMeasure ν)) (hg : Integrable g (hankelMeasure ν)) :
    eLpNorm (hankelConvolution ν f g) 1 (hankelMeasure ν) ≤
      eLpNorm f 1 (hankelMeasure ν) * eLpNorm g 1 (hankelMeasure ν) := by
  sorry

/-- **Convolution theorem** (GAPS 10.14; synopsis 10.14; Hirschman §2): for `ν > -1/2`,
`f, g ∈ L¹(dm_ν)` and real `k`, `(f # g)~(k) = f̃(k) g̃(k)`. -/
theorem hankelTransformNormalized_hankelConvolution {ν : ℝ} (hν : -1 / 2 < ν) {f g : ℝ → ℂ}
    (hf : Integrable f (hankelMeasure ν)) (hg : Integrable g (hankelMeasure ν)) (k : ℝ) :
    hankelTransformNormalized ν (hankelConvolution ν f g) k =
      hankelTransformNormalized ν f k * hankelTransformNormalized ν g k := by
  sorry

/-- **Young's inequality for the Hankel convolution** (GAPS 10.14; synopsis 10.14; Hirschman
§2): for `ν > -1/2`, `1 ≤ p, q ≤ ∞` with `1/p + 1/q = 1/r + 1`, `f ∈ L^p(dm_ν)` and
`g ∈ L^q(dm_ν)`, `‖f # g‖_r ≤ ‖f‖_p ‖g‖_q`. -/
theorem eLpNorm_hankelConvolution_le {ν : ℝ} (hν : -1 / 2 < ν) {p q r : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hpqr : p⁻¹ + q⁻¹ = r⁻¹ + 1) {f g : ℝ → ℂ}
    (hf : MemLp f p (hankelMeasure ν)) (hg : MemLp g q (hankelMeasure ν)) :
    eLpNorm (hankelConvolution ν f g) r (hankelMeasure ν) ≤
      eLpNorm f p (hankelMeasure ν) * eLpNorm g q (hankelMeasure ν) := by
  sorry

end SFIT.Hankel
