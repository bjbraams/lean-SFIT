/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Hankel.Basic
public import DLMF.Bessel.FourierBessel
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import DLMF.Bessel.Lommel

/-!
# The finite Hankel transform

GAPS entry 10.15; synopsis 10.15. Sources: Sneddon, §5.20 (finite Hankel transform);
Watson, §18.24 (Fourier–Bessel series); DLMF 10.22.37–38.

The orthogonality and the norm of `J_ν(k_i r)` on `(0, a)` are lean-DLMF's Lommel integrals
`DLMF.Bessel.integral_besselJ_orthogonal` and `DLMF.Bessel.integral_mul_besselJ_sq` on `(0, 1)`,
rescaled. The positive zeros enter through lean-DLMF's predicate
`DLMF.Bessel.IsPositiveBesselZeroSequence` (a definition; no admitted declaration is used).

## Main results

* `SFIT.Hankel.finiteHankelTransform_besselJ_orthogonal`,
  `SFIT.Hankel.finiteHankelTransform_besselJ_self` (proved).
* `SFIT.Hankel.tendsto_sum_finiteHankelTransform`,
  `SFIT.Hankel.finiteHankelTransform_besselOperator` (admitted).
-/

public section

open Complex MeasureTheory Set Filter
open scoped Real Topology

namespace SFIT.Hankel

/-- Rescaling `∫₀^a g(r) dr = a ∫₀^1 g(at) dt`. -/
private theorem integral_zero_a_eq {g : ℝ → ℂ} {a : ℝ} (ha : 0 < a) :
    ∫ r in (0 : ℝ)..a, g r = a * ∫ t in (0 : ℝ)..1, g (a * t) := by
  rw [intervalIntegral.integral_comp_mul_left _ ha.ne', mul_zero, mul_one, real_smul,
    ofReal_inv, ← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.mpr ha.ne'), one_mul]

/-- **Orthogonality of the finite Hankel kernels** (GAPS 10.15; synopsis 10.15; Sneddon (5-20-2);
DLMF 10.22.37): for `Re ν > -1`, `a > 0` and distinct positive zeros `α ≠ β` of `J_ν`,
`𝓗_{ν,a}[J_ν(β r / a)](α / a) = ∫₀^a r J_ν(α r/a) J_ν(β r/a) dr = 0`. -/
theorem finiteHankelTransform_besselJ_orthogonal {ν : ℂ} (hν : -1 < ν.re) {a α β : ℝ}
    (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β) (hzα : besselJ ν α = 0)
    (hzβ : besselJ ν β = 0) :
    finiteHankelTransform ν a (fun r => besselJ ν (β / a * r)) (α / a) = 0 := by
  have h := DLMF.Bessel.integral_besselJ_orthogonal hν hα hβ hαβ hzα hzβ
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  rw [finiteHankelTransform_def, integral_zero_a_eq ha, intervalIntegral.integral_congr
    (g := fun t : ℝ => (a : ℂ) * ((t : ℂ) * besselJ ν (α * t) * besselJ ν (β * t)))
    (fun t _ => by push_cast; field_simp; rw [smul_eq_mul]),
    intervalIntegral.integral_const_mul, h, mul_zero, mul_zero]

/-- **Norm of the finite Hankel kernels** (GAPS 10.15; synopsis 10.15; Sneddon (5-20-3); DLMF
10.22.38): for `Re ν > -1`, `a > 0` and a positive zero `α` of `J_ν`,
`∫₀^a r J_ν(α r/a)² dr = (a²/2) J_{ν+1}(α)²`. -/
theorem finiteHankelTransform_besselJ_self {ν : ℂ} (hν : -1 < ν.re) {a α : ℝ}
    (ha : 0 < a) (hα : 0 < α) (hzα : besselJ ν α = 0) :
    finiteHankelTransform ν a (fun r => besselJ ν (α / a * r)) (α / a) =
      (a : ℂ) ^ 2 / 2 * besselJ (ν + 1) α ^ 2 := by
  have h := DLMF.Bessel.integral_mul_besselJ_sq hν hα hzα
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  rw [finiteHankelTransform_def, integral_zero_a_eq ha, intervalIntegral.integral_congr
    (g := fun t : ℝ => (a : ℂ) * ((t : ℂ) * besselJ ν (α * t) ^ 2))
    (fun t _ => by push_cast; field_simp; rw [smul_eq_mul]; ring),
    intervalIntegral.integral_const_mul, h]
  ring

/-- **Inversion of the finite Hankel transform** (GAPS 10.15; synopsis 10.15; Sneddon
(5-20-4); Watson §18.24): let `ν > -1/2`, `a > 0`, let `j` enumerate the positive zeros of
`J_ν` increasingly, let `r^{1/2} f ∈ L¹(0, a)`, `0 < r < a`, and let `f` have bounded variation
near `r` with one-sided limits `f(r±)`. Then the partial sums of
`(2/a²) Σ_i 𝓗_{ν,a} f(j_i/a) J_ν(j_i r/a) / J_{ν+1}(j_i)²` converge to `½[f(r+) + f(r-)]`. -/
theorem tendsto_sum_finiteHankelTransform {ν : ℝ} (hν : -1 / 2 < ν) {a : ℝ}
    (ha : 0 < a) {j : ℕ → ℝ} (hj : DLMF.Bessel.IsPositiveBesselZeroSequence ν j)
    {f : ℝ → ℂ} (hf : IntegrableOn (fun r => Real.sqrt r * f r) (Ioo 0 a)) {r : ℝ}
    (hr : r ∈ Ioo 0 a) (hbv : ∃ δ > 0, BoundedVariationOn f (Icc (r - δ) (r + δ)))
    {fm fp : ℂ} (hm : Tendsto f (𝓝[<] r) (𝓝 fm)) (hp : Tendsto f (𝓝[>] r) (𝓝 fp)) :
    Tendsto (fun N => ∑ i ∈ Finset.range N, 2 / a ^ 2 *
        finiteHankelTransform ν a f (j i / a) * besselJ ν (j i / a * r) /
          besselJ (ν + 1) (j i) ^ 2) atTop (𝓝 ((fm + fp) / 2)) := by
  sorry

/-- **Finite Hankel transform of the Bessel operator** (GAPS 10.15; synopsis 10.15; Sneddon
(5-20-6)): let `ν ≥ 0`, `a > 0`, `α > 0` a zero of `J_ν` and `k = α/a`; let `f` be twice
differentiable on `(0, a]` with derivatives `f'`, `f''`, let `f` and `r f'` be bounded near `0`,
and let `Δ_ν f = f'' + r^{-1} f' - ν² r^{-2} f` have an absolutely convergent finite transform.
Then `𝓗_{ν,a}[Δ_ν f](k) = -k² 𝓗_{ν,a} f(k) + a k f(a) J_{ν+1}(ak)`. -/
theorem finiteHankelTransform_besselOperator {ν : ℝ} (hν : 0 ≤ ν) {a α : ℝ} (ha : 0 < a)
    (hα : 0 < α) (hzα : besselJ ν α = 0) {f f' f'' : ℝ → ℂ}
    (hf : ∀ r ∈ Ioc (0 : ℝ) a, HasDerivAt f (f' r) r)
    (hf' : ∀ r ∈ Ioc (0 : ℝ) a, HasDerivAt f' (f'' r) r)
    (hcont : ContinuousOn f'' (Ioc 0 a))
    (hb₀ : ∃ C δ, 0 < δ ∧ ∀ r ∈ Ioo (0 : ℝ) δ, ‖f r‖ ≤ C ∧ ‖r * f' r‖ ≤ C)
    (hint : IntegrableOn (fun r : ℝ => (r : ℂ) * besselJ ν (α / a * r) *
      (f'' r + f' r / (r : ℂ) - (ν : ℂ) ^ 2 / (r : ℂ) ^ 2 * f r)) (Ioc 0 a)) :
    finiteHankelTransform ν a
        (fun r => f'' r + f' r / (r : ℂ) - (ν : ℂ) ^ 2 / (r : ℂ) ^ 2 * f r) (α / a) =
      -((α / a : ℝ) : ℂ) ^ 2 * finiteHankelTransform ν a f (α / a) +
        a * (α / a : ℝ) * f a * besselJ (ν + 1) α := by
  sorry

end SFIT.Hankel
