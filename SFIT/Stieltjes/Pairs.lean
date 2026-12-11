/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Stieltjes.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Upper
import DLMF.AlgebraicAnalytic.Transforms.StieltjesPower

/-!
# Stieltjes and generalized Stieltjes transform pairs

Synopsis items 9.10 and 9.11: closed forms of `S f` and `S_ρ f` at points `z` of the slit
plane `ℂ ∖ (-∞, 0]`, with principal powers and logarithms.

The exponential-integral and incomplete-gamma pairs use TauCeti's
`Complex.upperIncompleteGamma`, defined on the slit plane for every parameter, so that
`E₁(w) = Γ(0, w)`.

## Main results

* Proved: `hasStieltjesTransform_cpow_sub_one` (`S[t^{β-1}](z) = π z^{β-1}/sin(πβ)`,
  `0 < Re β < 1`, from lean-DLMF's `DLMF.AlgebraicAnalytic.integral_cpow_sub_one_div_add`).
* Admitted: the remaining pairs of 9.10 and 9.11.

Sources: Zayed, *Handbook of Function and Generalized Function Transformations*, §8.7,
Table 8.1, pp. 195–196; Erdélyi et al., *Tables of Integral Transforms*, Vol. 2, Chapter XIV,
14.2 (1)–(30), pp. 216–222, and 14.3, pp. 233–243.
-/

public section

open MeasureTheory Filter Set Complex
open scoped Real Topology

namespace SFIT.Stieltjes

/-- Synopsis 9.10: `S[t^{β-1}](z) = π z^{β-1}/sin(πβ)` for `0 < Re β < 1` and `z` in the slit
plane; the integral converges absolutely. GAPS entry 9.10; Zayed, Table 8.1, p. 195. -/
theorem hasStieltjesTransform_cpow_sub_one {β : ℂ} (h0 : 0 < β.re) (h1 : β.re < 1) {z : ℂ}
    (hz : z ∈ slitPlane) :
    HasStieltjesTransform 1 (fun t : ℝ => (t : ℂ) ^ (β - 1)) z
      (π * z ^ (β - 1) / Complex.sin (β * π)) := by
  have hi := integrableOn_div_add_of_mem_slitPlane one_pos
    (DLMF.AlgebraicAnalytic.integrableOn_cpow_sub_one_div_one_add h0 h1) hz
  have he : (fun t : ℝ => (z + t) ^ (-1 : ℂ) • (t : ℂ) ^ (β - 1)) =
      fun t : ℝ => (t : ℂ) ^ (β - 1) / (z + t) :=
    funext fun t => cpow_neg_one_smul (fun t : ℝ => (t : ℂ) ^ (β - 1)) z t
  have h := hasStieltjesTransform_integral (he ▸ hi)
  rw [he] at h
  rwa [DLMF.AlgebraicAnalytic.integral_cpow_sub_one_div_add h0 h1 hz] at h

/-- Synopsis 9.10: `S_ρ[t^{β-1}](z) = Γ(β) Γ(ρ - β)/Γ(ρ) z^{β-ρ}` for `0 < Re β < ρ` and `z` in
the slit plane. GAPS entry 9.10; Zayed, Table 8.1, p. 196. -/
theorem hasStieltjesTransform_cpow {β : ℂ} {ρ : ℝ} (h0 : 0 < β.re) (h1 : β.re < ρ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    HasStieltjesTransform ρ (fun t : ℝ => (t : ℂ) ^ (β - 1)) z
      (Complex.Gamma β * Complex.Gamma (ρ - β) / Complex.Gamma ρ * z ^ (β - ρ)) := by
  sorry

/-- Synopsis 9.10: `S[1/(t + a)](z) = log(z/a)/(z - a)` for `a > 0`, `z` in the slit plane,
`z ≠ a`. GAPS entry 9.10; Zayed, Table 8.1, p. 195. -/
theorem hasStieltjesTransform_inv_add {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ slitPlane)
    (hza : z ≠ a) :
    HasStieltjesTransform 1 (fun t : ℝ => ((t + a : ℝ) : ℂ)⁻¹) z
      (Complex.log (z / a) / (z - a)) := by
  sorry

/-- Synopsis 9.10: `S[1/(t + a)](a) = 1/a` for `a > 0` (the removable value at `z = a`). GAPS
entry 9.10; Zayed, Table 8.1, p. 195. -/
theorem hasStieltjesTransform_inv_add_self {a : ℝ} (ha : 0 < a) :
    HasStieltjesTransform 1 (fun t : ℝ => ((t + a : ℝ) : ℂ)⁻¹) a (a : ℂ)⁻¹ := by
  sorry

/-- Synopsis 9.10: `S[e^{-at}](z) = e^{az} E₁(az) = e^{az} Γ(0, az)` for `a > 0`, `z` in the slit
plane. GAPS entry 9.10; Zayed, Table 8.1, p. 195. -/
theorem hasStieltjesTransform_exp_neg {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ slitPlane) :
    HasStieltjesTransform 1 (fun t : ℝ => cexp (-(a * t : ℂ))) z
      (cexp (a * z) * Complex.upperIncompleteGamma 0 (a * z)) := by
  sorry

/-- Synopsis 9.10: `S_ρ[e^{-at}](z) = a^{ρ-1} e^{az} Γ(1 - ρ, az)` for `a > 0`, `ρ > 0`, `z` in
the slit plane. GAPS entry 9.10; Zayed, Table 8.1, p. 196. -/
theorem hasStieltjesTransform_exp_neg_rpow {ρ : ℝ} (hρ : 0 < ρ) {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∈ slitPlane) :
    HasStieltjesTransform ρ (fun t : ℝ => cexp (-(a * t : ℂ))) z
      ((a : ℂ) ^ ((ρ : ℂ) - 1) * cexp (a * z) *
        Complex.upperIncompleteGamma (1 - ρ) (a * z)) := by
  sorry

/-- Synopsis 9.10: `S[1/(t² + a²)](z) = (π z/(2a) - log(z/a))/(z² + a²)` for `a > 0`, `z` in
the slit plane, `z ≠ ±ia` (removable singularities). GAPS entry 9.10; Zayed, Table 8.1,
p. 195. -/
theorem hasStieltjesTransform_inv_sq_add_sq {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ slitPlane)
    (hza : z ^ 2 + (a : ℂ) ^ 2 ≠ 0) :
    HasStieltjesTransform 1 (fun t : ℝ => ((t ^ 2 + a ^ 2 : ℝ) : ℂ)⁻¹) z
      ((π * z / (2 * a) - Complex.log (z / a)) / (z ^ 2 + (a : ℂ) ^ 2)) := by
  sorry

/-- Synopsis 9.10: `S[sin(k√t)](z) = π e^{-k√z}` for `k > 0`, `z` in the slit plane (improper
integral). GAPS entry 9.10; Zayed, Table 8.1, p. 195. -/
theorem hasStieltjesTransform_sin_sqrt {k : ℝ} (hk : 0 < k) {z : ℂ} (hz : z ∈ slitPlane) :
    HasStieltjesTransform 1 (fun t : ℝ => (Real.sin (k * √t) : ℂ)) z
      (π * cexp (-k * z ^ (1 / 2 : ℂ))) := by
  sorry

/-- Synopsis 9.10: `S[cos(k√t)/√t](z) = π z^{-1/2} e^{-k√z}` for `k > 0`, `z` in the slit plane.
GAPS entry 9.10; Zayed, Table 8.1, p. 195. -/
theorem hasStieltjesTransform_cos_sqrt_div_sqrt {k : ℝ} (hk : 0 < k) {z : ℂ}
    (hz : z ∈ slitPlane) :
    HasStieltjesTransform 1 (fun t : ℝ => (Real.cos (k * √t) / √t : ℂ)) z
      (π / z ^ (1 / 2 : ℂ) * cexp (-k * z ^ (1 / 2 : ℂ))) := by
  sorry

end SFIT.Stieltjes
