/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Hankel.Basic
public import DLMF.Hypergeometric.Basic.PrincipalBranch

/-!
# Finite and discontinuous integrals of the Hankel transform

GAPS entry 10.10 (family 10.10, 10.11, 10.12); synopsis 10.10, 10.11, 10.12. Sources: Sneddon,
§5.10; Watson, §12.11, §13.4 (Sonine), §13.4–13.42 (Weber–Schafheitlin); DLMF 10.22.35,
10.22.56.

## Main results (admitted)

* `SFIT.Hankel.hankelTransform_sonine` (Sonine's first finite integral).
* `SFIT.Hankel.tendsto_integral_sonine_discontinuous_of_lt` (`k < a`),
  `tendsto_integral_sonine_discontinuous_of_gt` (`k > a`) and
  `integrableOn_sonine_discontinuous_iff` (Sonine's discontinuous integral).
* `SFIT.Hankel.tendsto_integral_sin_mul_besselJ_zero`, `tendsto_integral_sin_mul_besselJ_one`.
* `SFIT.Hankel.tendsto_integral_besselJ_mul_besselJ_cpow` (Weber–Schafheitlin),
  `integral_besselJ_mul_besselJ_div` (equal orders).
-/

public section

open Complex MeasureTheory Set Filter
open scoped Real Topology

namespace SFIT.Hankel

/-- **Sonine's first finite integral**: for `a, k > 0`, `Re ν > -1` and `Re μ > -1`,
`𝓗_ν[r^ν (a² - r²)^μ 1_{(0,a)}](k) = 2^μ Γ(μ+1) a^{ν+μ+1} k^{-μ-1} J_{ν+μ+1}(ak)`. GAPS 10.10(a),
Synopsis 10.10; Watson §12.11; DLMF 10.22.19 after `r = a sin t`. -/
theorem hankelTransform_sonine {ν μ : ℂ} (hν : -1 < ν.re) (hμ : -1 < μ.re) {a k : ℝ}
    (ha : 0 < a) (hk : 0 < k) :
    hankelTransform ν (fun r => (Ioo 0 a).indicator
        (fun r => (r : ℂ) ^ ν * ((a : ℂ) ^ 2 - (r : ℂ) ^ 2) ^ μ) r) k =
      2 ^ μ * Gamma (μ + 1) * (a : ℂ) ^ (ν + μ + 1) * (k : ℂ) ^ (-μ - 1) *
        besselJ (ν + μ + 1) (a * k) := by
  sorry

/-- **Sonine's discontinuous integral, inner region**: for `0 < k < a` and `-1 < Re ν < Re μ`,
`lim_{R→∞} ∫₀^R r^{ν-μ+1} J_μ(ar) J_ν(kr) dr = k^ν (a² - k²)^{μ-ν-1} / (2^{μ-ν-1} Γ(μ-ν) a^μ)`.
GAPS 10.10(b), Synopsis 10.11; Watson §13.4; DLMF 10.22.56 specialized. -/
theorem tendsto_integral_sonine_discontinuous_of_lt {ν μ : ℂ} (hν : -1 < ν.re)
    (hνμ : ν.re < μ.re) {a k : ℝ} (hk : 0 < k) (hka : k < a) :
    Tendsto (fun R => ∫ r in (0 : ℝ)..R,
        (r : ℂ) ^ (ν - μ + 1) * besselJ μ (a * r) * besselJ ν (k * r)) atTop
      (𝓝 ((k : ℂ) ^ ν * ((a ^ 2 - k ^ 2 : ℝ) : ℂ) ^ (μ - ν - 1) /
        (2 ^ (μ - ν - 1) * Gamma (μ - ν) * (a : ℂ) ^ μ))) := by
  sorry

/-- **Sonine's discontinuous integral, outer region**: for `0 < a < k` and `-1 < Re ν < Re μ`,
`lim_{R→∞} ∫₀^R r^{ν-μ+1} J_μ(ar) J_ν(kr) dr = 0`. GAPS 10.10(b), Synopsis 10.11; Watson §13.4. -/
theorem tendsto_integral_sonine_discontinuous_of_gt {ν μ : ℂ} (hν : -1 < ν.re)
    (hνμ : ν.re < μ.re) {a k : ℝ} (ha : 0 < a) (hak : a < k) :
    Tendsto (fun R => ∫ r in (0 : ℝ)..R,
        (r : ℂ) ^ (ν - μ + 1) * besselJ μ (a * r) * besselJ ν (k * r)) atTop (𝓝 0) := by
  sorry

/-- **Absolute convergence of Sonine's discontinuous integral**: for `a, k > 0`, `k ≠ a` and
`-1 < Re ν < Re μ`, the integrand `r^{ν-μ+1} J_μ(ar) J_ν(kr)` is integrable on `(0, ∞)` if and only
if `Re(μ - ν) > 1`. GAPS 10.10(b), Synopsis 10.11; Watson §13.4. -/
theorem integrableOn_sonine_discontinuous_iff {ν μ : ℂ} (hν : -1 < ν.re)
    (hνμ : ν.re < μ.re) {a k : ℝ} (ha : 0 < a) (hk : 0 < k) (hak : k ≠ a) :
    IntegrableOn (fun r : ℝ =>
        (r : ℂ) ^ (ν - μ + 1) * besselJ μ (a * r) * besselJ ν (k * r)) (Ioi 0) ↔
      1 < (μ - ν).re := by
  sorry

/-- **Hankel transform of order `0` of `r⁻¹ sin(ar)`**: for `a, k > 0`, `k ≠ a`,
`lim_{R→∞} ∫₀^R sin(ar) J_0(kr) dr = (a² - k²)^{-1/2} 1_{(0,a)}(k)`. GAPS 10.10(b), Synopsis 10.11;
Sneddon (5-10-12). -/
theorem tendsto_integral_sin_mul_besselJ_zero {a k : ℝ} (ha : 0 < a) (hk : 0 < k)
    (hak : k ≠ a) :
    Tendsto (fun R => ∫ r in (0 : ℝ)..R, (Real.sin (a * r) : ℂ) * besselJ 0 (k * r)) atTop
      (𝓝 ((Ioo 0 a).indicator (fun k => ((Real.sqrt (a ^ 2 - k ^ 2))⁻¹ : ℂ)) k)) := by
  sorry

/-- **Hankel transform of order `1` of `r⁻¹ sin(ar)`**: for `a, k > 0`, `k ≠ a`,
`lim_{R→∞} ∫₀^R sin(ar) J_1(kr) dr = a k^{-1} (k² - a²)^{-1/2} 1_{(a,∞)}(k)`. GAPS 10.10(b),
Synopsis 10.11; Sneddon (5-10-13). -/
theorem tendsto_integral_sin_mul_besselJ_one {a k : ℝ} (ha : 0 < a) (hk : 0 < k)
    (hak : k ≠ a) :
    Tendsto (fun R => ∫ r in (0 : ℝ)..R, (Real.sin (a * r) : ℂ) * besselJ 1 (k * r)) atTop
      (𝓝 ((Ioi a).indicator (fun k => ((a / (k * Real.sqrt (k ^ 2 - a ^ 2)) : ℝ) : ℂ)) k)) := by
  sorry

/-- **Weber–Schafheitlin integral**: for `0 < b < a` and `-1 < Re λ < Re(μ + ν + 1)`,
`lim_{R→∞} ∫₀^R J_μ(at) J_ν(bt) t^{-λ} dt = b^ν Γ((μ+ν-λ+1)/2) / (2^λ a^{ν-λ+1} Γ((μ-ν+λ+1)/2))`
`· ₂F̃₁((μ+ν-λ+1)/2, (ν-μ-λ+1)/2; ν+1; b²/a²)`.
GAPS 10.10(c), Synopsis 10.12; Watson §13.4; DLMF 10.22.56. -/
theorem tendsto_integral_besselJ_mul_besselJ_cpow {μ ν lam : ℂ} {a b : ℝ}
    (hb : 0 < b) (hba : b < a) (hlam : -1 < lam.re) (hlam' : lam.re < (μ + ν + 1).re) :
    Tendsto (fun R => ∫ t in (0 : ℝ)..R,
        besselJ μ (a * t) * besselJ ν (b * t) * (t : ℂ) ^ (-lam))
      atTop (𝓝 ((b : ℂ) ^ ν * Gamma ((μ + ν - lam + 1) / 2) /
        (2 ^ lam * (a : ℂ) ^ (ν - lam + 1) * Gamma ((μ - ν + lam + 1) / 2)) *
        DLMF.Hypergeometric.regularizedGaussHypergeometric ((μ + ν - lam + 1) / 2)
          ((ν - μ - lam + 1) / 2) (ν + 1) ((b / a : ℝ) ^ 2))) := by
  sorry

/-- **Equal-order Weber–Schafheitlin integral**: for `Re ν > 0` and `a, k > 0`,
`∫₀^∞ J_ν(ar) J_ν(kr) dr/r = (2ν)^{-1} (min(a,k)/max(a,k))^ν`. GAPS 10.10(c), Synopsis 10.12;
Watson §13.42. -/
theorem integral_besselJ_mul_besselJ_div {ν : ℂ} (hν : 0 < ν.re) {a k : ℝ} (ha : 0 < a)
    (hk : 0 < k) :
    ∫ r in Ioi (0 : ℝ), besselJ ν (a * r) * besselJ ν (k * r) / r =
      ((min a k / max a k : ℝ) : ℂ) ^ ν / (2 * ν) := by
  sorry

end SFIT.Hankel
