/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Radon.Basic
public import SFIT.Radon.Basic.Multiplier
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import SFIT.Radon.Elementary

/-!
# Backprojection, inversion and the Plancherel formula for the Radon transform

* `integral_integral_radonTransform_eq_integral_backprojection`: the duality
  `∫_{S^{n-1}} ∫ g R f dp dθ = ∫ R^# g f` (GAPS entry 14.3(i)), proved from slicing.
* `backprojection_radonTransform`, `backprojection_radonTransform_eq_rieszMultiplier`,
  `convolution_backprojection`: `R^# R f = |S^{n-2}| |x|^{-1} * f = 2 I^{n-1} f` and
  `(R^# g) * f = R^# (g *_p R f)` (14.3(ii)–(iii)), admitted.
* `backprojection_radonFilter_radonTransform`, `eq_backprojection_iteratedDeriv_radonTransform`,
  `eq_backprojection_hilbert_iteratedDeriv_radonTransform`: inversion through Riesz potentials,
  for odd and for even dimension (family 14.4–14.6), admitted.
* `integral_mul_conj_eq_radonTransform`, `exists_radonIsometry`: the Plancherel formula and the
  isometry onto the even functions (14.7), admitted.

Synopsis 14.3–14.7; GAPS entries 14.3, 14.4 and 14.7. Natterer, (1.7), p. 13, Theorems 1.3 and
1.5, pp. 14–15, and §II.2, Theorem 2.1 and (2.4)–(2.5), pp. 18–22; Helgason, Theorems 3.1, p. 16,
3.8, p. 22, and 4.1, p. 25; Rubin, Lemma 4.13, p. 133, Proposition 4.37, p. 149, and §4.6,
pp. 165–166.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace FourierTransform SchwartzMap ENNReal Topology

namespace SFIT.Radon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Duality of the Radon transform and the backprojection: if
`(θ, x) ↦ g (θ, ⟪x, θ⟫) f (x)` is integrable on `S^{n-1} × E`, then
`∫_{S^{n-1}} ∫_ℝ g (θ, p) R f (θ, p) dp dθ = ∫_E R^# g (x) f (x) dx`. Synopsis 14.3; GAPS entry
14.3(i); Natterer, (1.7), p. 13. -/
theorem integral_integral_radonTransform_eq_integral_backprojection {f : E → ℂ}
    {g : E → ℝ → ℂ}
    (h : Integrable (fun q : Metric.sphere (0 : E) 1 × E ↦ g q.1 ⟪q.2, (q.1 : E)⟫ * f q.2)
      ((volume : Measure E).toSphere.prod volume)) :
    ∫ θ : Metric.sphere (0 : E) 1, (∫ p, g θ p * radonTransform f θ p)
        ∂(volume : Measure E).toSphere = ∫ x, backprojection g x * f x := by
  have hsec : ∀ᵐ θ : Metric.sphere (0 : E) 1 ∂(volume : Measure E).toSphere,
      ∫ p, g θ p * radonTransform f θ p = ∫ x, g θ ⟪x, (θ : E)⟫ * f x := by
    filter_upwards [h.prod_right_ae] with θ hθ
    exact integral_smul_radonTransform (by simp) hθ
  rw [integral_congr_ae hsec,
    integral_integral_swap (f := fun (θ : Metric.sphere (0 : E) 1) x ↦ g θ ⟪x, (θ : E)⟫ * f x) h]
  congr 1
  funext x
  rw [backprojection_def, integral_mul_const]

/-- `R^# R f` is a Riesz potential: for `n ≥ 2`, `1 ≤ p < n / (n - 1)` and `f ∈ Lᵖ(E)`,
`R^# R f (x) = |S^{n-2}| ∫ ‖x - y‖⁻¹ f(y) dy` for almost every `x`, with
`|S^{n-2}| = 2 π^{(n-1)/2} / Γ((n-1)/2)`. Synopsis 14.3; GAPS entry 14.3(ii); Rubin,
Proposition 4.37, p. 149; Natterer, Theorem 1.5, p. 15. -/
theorem backprojection_radonTransform (hn : 2 ≤ Module.finrank ℝ E) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p < Module.finrank ℝ E / (Module.finrank ℝ E - 1)) {f : E → ℂ} (hf : MemLp f p) :
    backprojection (fun θ ↦ radonTransform f θ) =ᵐ[volume] fun x ↦
      ((2 * Real.pi ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) /
          Real.Gamma (((Module.finrank ℝ E : ℝ) - 1) / 2) : ℝ) : ℂ) *
        ∫ y, (‖x - y‖⁻¹ : ℂ) * f y := by
  sorry

/-- The Fourier form of `R^# R`: for `n ≥ 2` and `f ∈ 𝓢(E, ℂ)`, `R^# R f = 2 I^{n-1} f`
everywhere, where `I^{n-1} f = 𝓕⁻ (‖ξ‖^{1-n} 𝓕 f)`. Synopsis 14.3; GAPS entry 14.3(ii);
Natterer, Theorem 1.5, p. 15. -/
theorem backprojection_radonTransform_eq_rieszMultiplier (hn : 2 ≤ Module.finrank ℝ E)
    (f : 𝓢(E, ℂ)) (x : E) :
    backprojection (fun θ ↦ radonTransform f θ) x =
      2 * rieszMultiplier ((Module.finrank ℝ E : ℝ) - 1) f x := by
  sorry

/-- Backprojection and convolution: for `n ≥ 2`, `f ∈ 𝓢(E, ℂ)` and Schwartz data `g` on
`S^{n-1} × ℝ`, `(R^# g * f)(x) = R^# (g *_p R f)(x)`, where `*_p` is the convolution in `p`.
Synopsis 14.3; GAPS entry 14.3(iii); Natterer, Theorem 1.3, p. 14. -/
theorem convolution_backprojection (hn : 2 ≤ Module.finrank ℝ E) (f : 𝓢(E, ℂ))
    {g : E → ℝ → ℂ} (hg : IsSphereSchwartz g) (x : E) :
    ∫ y, backprojection g (x - y) * f y =
      backprojection (fun θ p ↦ ∫ q, g θ (p - q) * radonTransform f θ q) x := by
  sorry

/-- Inversion through Riesz potentials: for `n ≥ 2`, `f ∈ 𝓢(E, ℂ)`, `γ < n` and every `x`,
`R^# Λ^{n-1-γ} R f (x) = 2 I^γ f (x)`; for `γ = 0` this is `f = ½ R^# Λ^{n-1} R f`.
Synopsis 14.4; GAPS entry 14.4(i); Natterer, Theorem 2.1, p. 18; Helgason, Theorem 3.1, p. 16. -/
theorem backprojection_radonFilter_radonTransform (hn : 2 ≤ Module.finrank ℝ E)
    (f : 𝓢(E, ℂ)) {γ : ℝ} (hγ : γ < Module.finrank ℝ E) (x : E) :
    backprojection (fun θ ↦ radonFilter (Module.finrank ℝ E - 1 - γ) (radonTransform f θ)) x =
      2 * rieszMultiplier γ f x := by
  sorry

/-- Inversion in odd dimension: for odd `n ≥ 3`, `f ∈ 𝓢(E, ℂ)` and every `x`,
`f (x) = ½ (2π)^{1-n} (-1)^{(n-1)/2} ∫_{S^{n-1}} ∂_p^{n-1} R f (θ, ⟪x, θ⟫) dθ`.
Synopsis 14.5; GAPS entry 14.4(ii); Natterer, (2.4), p. 20; Helgason, Theorem 3.1, p. 16. -/
theorem eq_backprojection_iteratedDeriv_radonTransform (hn : 2 ≤ Module.finrank ℝ E)
    (f : 𝓢(E, ℂ)) (hodd : Odd (Module.finrank ℝ E)) (x : E) :
    f x = ((1 / 2 : ℂ) * (2 * Real.pi) ^ (1 - (Module.finrank ℝ E : ℤ)) *
        (-1) ^ ((Module.finrank ℝ E - 1) / 2)) *
      ∫ θ : Metric.sphere (0 : E) 1,
        iteratedDeriv (Module.finrank ℝ E - 1) (radonTransform f θ) ⟪x, (θ : E)⟫
          ∂(volume : Measure E).toSphere := by
  sorry

/-- Inversion in even dimension: for even `n ≥ 2`, `f ∈ 𝓢(E, ℂ)` and every `x`, the principal
values `H (θ, s) = π⁻¹ p.v. ∫ ∂_p^{n-1} R f (θ, q) / (s - q) dq` exist at `s = ⟪x, θ⟫` for every
unit `θ`, and `f (x) = ½ (2π)^{1-n} (-1)^{(n-2)/2} ∫_{S^{n-1}} H (θ, ⟪x, θ⟫) dθ`. For `n = 2`
this is `f (x) = (4π²)⁻¹ ∫_{S¹} p.v. ∫ ∂_p R f (θ, q) / (⟪x, θ⟫ - q) dq dθ`. Synopsis 14.6;
GAPS entry 14.4(iii); Natterer, (2.5), p. 21; Helgason, Theorem 3.8, p. 22. -/
theorem eq_backprojection_hilbert_iteratedDeriv_radonTransform
    (hn : 2 ≤ Module.finrank ℝ E) (f : 𝓢(E, ℂ)) (heven : Even (Module.finrank ℝ E)) (x : E) :
    ∃ H : E → ℂ, (∀ θ : E, ‖θ‖ = 1 →
        Tendsto (fun ε : ℝ ↦ (Real.pi⁻¹ : ℂ) * ∫ q in {q : ℝ | ε < |⟪x, θ⟫ - q|},
          iteratedDeriv (Module.finrank ℝ E - 1) (radonTransform f θ) q / ((⟪x, θ⟫ - q : ℝ) : ℂ))
          (𝓝[>] 0) (𝓝 (H θ))) ∧
      f x = ((1 / 2 : ℂ) * (2 * Real.pi) ^ (1 - (Module.finrank ℝ E : ℤ)) *
          (-1) ^ ((Module.finrank ℝ E - 2) / 2)) *
        ∫ θ : Metric.sphere (0 : E) 1, H θ ∂(volume : Measure E).toSphere := by
  sorry

/-- The Plancherel identity: for `n ≥ 2` and `f, g ∈ 𝓢(E, ℂ)`,
`∫ f conj g = ½ ∫_{S^{n-1}} ∫_ℝ Λ^{n-1} R f (θ, p) conj (R g (θ, p)) dp dθ`. Synopsis 14.7;
GAPS entry 14.7; Helgason, Theorem 4.1, p. 25; Rubin, Theorem 4.59, p. 166. -/
theorem integral_mul_conj_eq_radonTransform (hn : 2 ≤ Module.finrank ℝ E) (f g : 𝓢(E, ℂ)) :
    ∫ x, f x * (starRingEnd ℂ) (g x) =
      (1 / 2 : ℂ) * ∫ θ : Metric.sphere (0 : E) 1,
        (∫ p, radonFilter (Module.finrank ℝ E - 1) (radonTransform f θ) p *
          (starRingEnd ℂ) (radonTransform g θ p)) ∂(volume : Measure E).toSphere := by
  sorry

/-- The Radon isometry: for `n ≥ 2`, `f ↦ Λ^{(n-1)/2} R f` extends from `𝓢(E, ℂ)` to a linear
isometry of `L²(E)` into `L²(S^{n-1} × ℝ, ½ dθ dp)` whose range is the closed subspace of even
classes, `h (-θ, -p) = h (θ, p)` almost everywhere. Synopsis 14.7; GAPS entry 14.7; Helgason,
Theorem 4.1, p. 25. -/
theorem exists_radonIsometry (hn : 2 ≤ Module.finrank ℝ E) :
    ∃ U : Lp ℂ 2 (volume : Measure E) →ₗᵢ[ℂ]
        Lp ℂ 2 ((2⁻¹ : ℝ≥0∞) • ((volume : Measure E).toSphere.prod (volume : Measure ℝ))),
      (∀ f : 𝓢(E, ℂ), (U (f.toLp 2) : Metric.sphere (0 : E) 1 × ℝ → ℂ) =ᵐ[(2⁻¹ : ℝ≥0∞) •
          ((volume : Measure E).toSphere.prod (volume : Measure ℝ))]
          fun q ↦ radonFilter (((Module.finrank ℝ E : ℝ) - 1) / 2) (radonTransform f q.1) q.2) ∧
        ∀ h, h ∈ LinearMap.range U.toLinearMap ↔
          (fun q : Metric.sphere (0 : E) 1 × ℝ ↦ (h : _ → ℂ) (-q.1, -q.2)) =ᵐ[(2⁻¹ : ℝ≥0∞) •
            ((volume : Measure E).toSphere.prod (volume : Measure ℝ))] h := by
  sorry

end SFIT.Radon
