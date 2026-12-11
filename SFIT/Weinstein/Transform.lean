/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Weinstein.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# The Weinstein transform: Bessel function, kernel, transform, inversion and convolution

* 16.1: `dense_weinsteinSchwartz`.
* 16.3: `hasSum_normalizedBesselJ`, `normalizedBesselJ_eq_integral_cos`,
  `norm_iteratedDeriv_normalizedBesselJ_le`, `forall_norm_normalizedBesselJ_le_one_iff`.
* 16.4: `normalizedBesselJ_bessel_operator`, `eq_normalizedBesselJ_of_bessel_ode`,
  `weinsteinOperator_weinsteinKernel`, `norm_weinsteinKernel_le_one`.
* 16.5: `continuous_weinsteinTransform`, `norm_weinsteinTransform_le`,
  `integral_weinsteinTransform_mul`, `tendsto_weinsteinTransform_cocompact`.
* 16.6 (with 16.8): `weinsteinTransform_inversion`, `exists_weinsteinTransformₗᵢ`,
  `integral_mul_conj_weinsteinTransform`.
* 16.7: `weinsteinTransform_gaussian`. 16.9: `weinsteinTransform_weinsteinOperator`.
* 16.10 (with 16.11): `normalizedBesselJ_mul_normalizedBesselJ`,
  `weinsteinTransform_weinsteinTranslation`, `weinsteinTranslation_one`,
  `eLpNorm_weinsteinTranslation_le`, `weinsteinTransform_weinsteinConvolution`,
  `eLpNorm_weinsteinConvolution_le`.

`normalizedBesselJ_eq_integral_cos` is lean-DLMF's `DLMF.Bessel.regularized0F1_eq_poisson_cos`
(proved, standard axioms) multiplied by `Γ(α+1)`; that module is not up to date in this build
(its closure needs `DLMF.Core.ImproperIntegrals` rebuilt), so it is not imported and the statement
is admitted here. All statements in this file are admitted.

Synopsis 16.1–16.11; GAPS entries 16.1, 16.3–16.7, 16.9 and 16.10. Upadhyay–Sartaj, §4,
pp. 29–42.
-/

public noncomputable section

open MeasureTheory Set Filter Complex
open scoped RealInnerProductSpace ENNReal Topology

namespace SFIT.Weinstein

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Density of `𝒮_*`: for `α > -1/2` and `1 ≤ p < ∞`, the classes of elements of `𝒮_*` are
dense in `L^p_α`. Synopsis 16.1; GAPS entry 16.1; Upadhyay–Sartaj, Theorem 4.1, p. 31. -/
theorem dense_weinsteinSchwartz {α : ℝ} (hα : -1 / 2 < α) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) :
    Dense {F : Lp ℂ p (weinsteinMeasure E α) |
      ∃ φ ∈ weinsteinSchwartz E, (F : E × ℝ → ℂ) =ᵐ[weinsteinMeasure E α] φ} := by
  sorry

/-- Membership `𝒮_* ⊆ L^p_α`: for `α > -1/2` and `1 ≤ p ≤ ∞`, every `φ ∈ 𝒮_*` is in `L^p_α`.
Synopsis 16.1; GAPS entry 16.1; Upadhyay–Sartaj, Lemma 4.1, p. 31. -/
theorem memLp_of_mem_weinsteinSchwartz {α : ℝ} (hα : -1 / 2 < α) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {φ : E × ℝ → ℂ} (hφ : φ ∈ weinsteinSchwartz E) : MemLp φ p (weinsteinMeasure E α) := by
  sorry

/-- The power series of `𝒥_α`: for `re α > -1/2` and every `z`,
`𝒥_α (z) = Γ(α+1) ∑ (-1)^k (z/2)^{2k} / (k! Γ(α+k+1))`. Synopsis 16.3; GAPS entry 16.3(i);
Upadhyay–Sartaj, (4.15), p. 33. -/
theorem hasSum_normalizedBesselJ {α : ℂ} (hα : -1 / 2 < α.re) (z : ℂ) :
    HasSum (fun k : ℕ ↦ Gamma (α + 1) * ((-1) ^ k * (z / 2) ^ (2 * k) /
      (k.factorial * Gamma (α + k + 1)))) (normalizedBesselJ α z) := by
  sorry

/-- The Poisson integral: for `re α > -1/2` and every `z`,
`𝒥_α (z) = 2 Γ(α+1) / (√π Γ(α+1/2)) ∫_0^1 (1 - t²)^{α-1/2} cos (z t) dt`. Synopsis 16.3; GAPS
entry 16.3(i); Upadhyay–Sartaj, (4.16), p. 33; lean-DLMF
`DLMF.Bessel.regularized0F1_eq_poisson_cos`. -/
theorem normalizedBesselJ_eq_integral_cos {α : ℂ} (hα : -1 / 2 < α.re) (z : ℂ) :
    normalizedBesselJ α z = 2 * Gamma (α + 1) / (Real.sqrt Real.pi * Gamma (α + 1 / 2)) *
      ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ (α - 1 / 2) * cos (z * t) := by
  sorry

/-- Derivative bounds: for real `α > -1/2`, `k ≥ 0`, real `x` and complex `ζ`,
`|d^k/dζ^k 𝒥_α (x ζ)| ≤ |x|^k e^{|im ζ| |x|}`. Synopsis 16.3; GAPS entry 16.3(iii);
Upadhyay–Sartaj, Proposition 4.1, p. 34. -/
theorem norm_iteratedDeriv_normalizedBesselJ_le {α : ℝ} (hα : -1 / 2 < α) (k : ℕ) (x : ℝ)
    (ζ : ℂ) :
    ‖iteratedDeriv k (fun w ↦ normalizedBesselJ α (x * w)) ζ‖ ≤
      |x| ^ k * Real.exp (|ζ.im| * |x|) := by
  sorry

/-- Boundedness characterizes real arguments: for real `α > -1/2`,
`|𝒥_α (x ζ)| ≤ 1` for every real `x` if and only if `ζ` is real. Synopsis 16.3; GAPS entry
16.3(iv); Upadhyay–Sartaj, Proposition 4.1, p. 34. -/
theorem forall_norm_normalizedBesselJ_le_one_iff {α : ℝ} (hα : -1 / 2 < α) (ζ : ℂ) :
    (∀ x : ℝ, ‖normalizedBesselJ α (x * ζ)‖ ≤ 1) ↔ ζ.im = 0 := by
  sorry

/-- The Bessel equation: for real `α > -1/2`, complex `λ` and `t > 0`, `u (t) = 𝒥_α (t λ)`
satisfies `u'' + (2α+1)/t u' = -λ² u`. Synopsis 16.4; GAPS entry 16.4; Upadhyay–Sartaj, (4.13),
p. 33. -/
theorem normalizedBesselJ_bessel_operator {α : ℝ} (hα : -1 / 2 < α) (lam : ℂ) {t : ℝ}
    (ht : 0 < t) :
    deriv (deriv fun s : ℝ ↦ normalizedBesselJ α (s * lam)) t +
        (2 * α + 1) / t * deriv (fun s : ℝ ↦ normalizedBesselJ α (s * lam)) t =
      -lam ^ 2 * normalizedBesselJ α (t * lam) := by
  sorry

/-- Uniqueness for the singular Bessel problem: for real `α > -1/2`, a `C²` function `u` on
`[0, ∞)` with `u'' + (2α+1)/t u' = -λ² u` on `t > 0`, `u (0) = 1` and `u' (0) = 0` is
`u (t) = 𝒥_α (t λ)`. Synopsis 16.4; GAPS entry 16.4; Upadhyay–Sartaj, Proposition 4.2, p. 34. -/
theorem eq_normalizedBesselJ_of_bessel_ode {α : ℝ} (hα : -1 / 2 < α) (lam : ℂ)
    {u : ℝ → ℂ} (hu : ContDiffOn ℝ 2 u (Ici 0))
    (hode : ∀ t > 0, deriv (deriv u) t + (2 * α + 1) / t * deriv u t = -lam ^ 2 * u t)
    (h0 : u 0 = 1) (h1 : derivWithin u (Ici 0) 0 = 0) :
    ∀ t ≥ 0, u t = normalizedBesselJ α (t * lam) := by
  sorry

/-- The kernel is an eigenfunction of the Weinstein operator: for real `α > -1/2`, real `ξ` and
`x` with `x_d > 0`, `Δ_α Λ_α (·, ξ) (x) = -‖ξ‖² Λ_α (x, ξ)`. Synopsis 16.4; GAPS entry 16.4;
Upadhyay–Sartaj, (4.12)–(4.14), p. 33. -/
theorem weinsteinOperator_weinsteinKernel {α : ℝ} (hα : -1 / 2 < α) (ξ : E × ℝ) {x : E × ℝ}
    (hx : 0 < x.2) :
    weinsteinOperator α (fun y ↦ weinsteinKernel α y (ξ.1, (ξ.2 : ℂ))) x =
      -((‖ξ.1‖ ^ 2 + ξ.2 ^ 2 : ℝ) : ℂ) * weinsteinKernel α x (ξ.1, (ξ.2 : ℂ)) := by
  sorry

/-- `|Λ_α (x, ξ)| ≤ 1` for real `α > -1/2` and real `x, ξ`. Synopsis 16.4; GAPS entry 16.4;
Upadhyay–Sartaj, Proposition 4.2, p. 34. -/
theorem norm_weinsteinKernel_le_one {α : ℝ} (hα : -1 / 2 < α) (x ξ : E × ℝ) :
    ‖weinsteinKernel α x (ξ.1, (ξ.2 : ℂ))‖ ≤ 1 := by
  sorry

/-- Continuity of the transform: for `α > -1/2` and `φ ∈ L¹_α`, `𝓕_α φ` is continuous on
`E × [0, ∞)`. Synopsis 16.5; GAPS entry 16.5; Upadhyay–Sartaj, Proposition 4.3, p. 35. -/
theorem continuousOn_weinsteinTransform {α : ℝ} (hα : -1 / 2 < α) {φ : E × ℝ → ℂ}
    (hφ : Integrable φ (weinsteinMeasure E α)) :
    ContinuousOn (weinsteinTransform α φ) {ξ | 0 ≤ ξ.2} := by
  sorry

/-- The sup bound: `|𝓕_α φ (ξ)| ≤ ‖φ‖_{L¹_α}` for `α > -1/2` and every real `ξ`. Synopsis 16.5;
GAPS entry 16.5; Upadhyay–Sartaj, Proposition 4.3, p. 35. -/
theorem norm_weinsteinTransform_le {α : ℝ} (hα : -1 / 2 < α) (φ : E × ℝ → ℂ) (ξ : E × ℝ) :
    ‖weinsteinTransform α φ ξ‖ ≤ ∫ x, ‖φ x‖ ∂weinsteinMeasure E α := by
  sorry

/-- The multiplication formula: `∫ 𝓕_α φ ψ dμ_α = ∫ φ 𝓕_α ψ dμ_α` for `φ, ψ ∈ L¹_α`.
Synopsis 16.5; GAPS entry 16.5; Upadhyay–Sartaj, Proposition 4.4, p. 36. -/
theorem integral_weinsteinTransform_mul {α : ℝ} (hα : -1 / 2 < α) {φ ψ : E × ℝ → ℂ}
    (hφ : Integrable φ (weinsteinMeasure E α)) (hψ : Integrable ψ (weinsteinMeasure E α)) :
    ∫ ξ, weinsteinTransform α φ ξ * ψ ξ ∂weinsteinMeasure E α =
      ∫ x, φ x * weinsteinTransform α ψ x ∂weinsteinMeasure E α := by
  sorry

/-- Riemann–Lebesgue: for `α > -1/2` and `φ ∈ L¹_α`, `𝓕_α φ (ξ) → 0` as `|ξ| → ∞` with
`ξ_d ≥ 0`. Synopsis 16.5; GAPS entry 16.5. -/
theorem tendsto_weinsteinTransform_cocompact {α : ℝ} (hα : -1 / 2 < α) {φ : E × ℝ → ℂ}
    (hφ : Integrable φ (weinsteinMeasure E α)) :
    Tendsto (weinsteinTransform α φ) (cocompact (E × ℝ) ⊓ 𝓟 {ξ | 0 ≤ ξ.2}) (𝓝 0) := by
  sorry

/-- Inversion: for `α > -1/2`, `φ ∈ L¹_α` with `𝓕_α φ ∈ L¹_α`,
`φ (x) = ∫ conj (Λ_α (x, ξ)) 𝓕_α φ (ξ) dμ_α (ξ)` for `μ_α`-almost every `x`. Synopsis 16.6;
GAPS entry 16.6(i); Upadhyay–Sartaj, (4.18), p. 34. -/
theorem weinsteinTransform_inversion {α : ℝ} (hα : -1 / 2 < α) {φ : E × ℝ → ℂ}
    (hφ : Integrable φ (weinsteinMeasure E α))
    (hFφ : Integrable (weinsteinTransform α φ) (weinsteinMeasure E α)) :
    ∀ᵐ x ∂weinsteinMeasure E α, φ x =
      ∫ ξ, (starRingEnd ℂ) (weinsteinKernel α x (ξ.1, (ξ.2 : ℂ))) * weinsteinTransform α φ ξ
        ∂weinsteinMeasure E α := by
  sorry

/-- `𝓕_α` maps `𝒮_*` onto itself, with inverse `𝓕_α⁻¹ φ (ξ) = 𝓕_α φ (-ξ', ξ_d)` on `ξ_d > 0`.
Synopsis 16.6; GAPS entry 16.6(ii); Upadhyay–Sartaj, Theorem 4.2, p. 37. -/
theorem weinsteinTransform_mem_weinsteinSchwartz {α : ℝ} (hα : -1 / 2 < α) {φ : E × ℝ → ℂ}
    (hφ : φ ∈ weinsteinSchwartz E) :
    weinsteinTransform α φ ∈ weinsteinSchwartz E ∧ ∀ x : E × ℝ, 0 < x.2 →
      weinsteinTransform α (fun ξ ↦ weinsteinTransform α φ (-ξ.1, ξ.2)) x = φ x := by
  sorry

/-- Plancherel on `𝒮_*`: `∫ φ conj ψ dμ_α = ∫ 𝓕_α φ conj (𝓕_α ψ) dμ_α`. Synopsis 16.8; GAPS
entry 16.6(iii); Upadhyay–Sartaj, Proposition 4.6, p. 37. -/
theorem integral_mul_conj_weinsteinTransform {α : ℝ} (hα : -1 / 2 < α) {φ ψ : E × ℝ → ℂ}
    (hφ : φ ∈ weinsteinSchwartz E) (hψ : ψ ∈ weinsteinSchwartz E) :
    ∫ x, φ x * (starRingEnd ℂ) (ψ x) ∂weinsteinMeasure E α =
      ∫ ξ, weinsteinTransform α φ ξ * (starRingEnd ℂ) (weinsteinTransform α ψ ξ)
        ∂weinsteinMeasure E α := by
  sorry

/-- The `L²` extension: `𝓕_α` extends from `𝒮_*` to a linear isometry equivalence of `L²_α`.
Synopsis 16.8; GAPS entry 16.6(iii); Upadhyay–Sartaj, Theorem 4.3, p. 38. -/
theorem exists_weinsteinTransformₗᵢ {α : ℝ} (hα : -1 / 2 < α) :
    ∃ U : Lp ℂ 2 (weinsteinMeasure E α) ≃ₗᵢ[ℂ] Lp ℂ 2 (weinsteinMeasure E α),
      ∀ φ ∈ weinsteinSchwartz E, ∀ hφ : MemLp φ 2 (weinsteinMeasure E α),
        (U (hφ.toLp φ) : E × ℝ → ℂ) =ᵐ[weinsteinMeasure E α] weinsteinTransform α φ := by
  sorry

/-- The Gaussian: for `α > -1/2`, `t > 0` and real `ξ`,
`𝓕_α [e^{-t ‖x‖²}] (ξ) = (2t)^{-(α + (d+1)/2)} e^{-‖ξ‖²/(4t)}` with `d + 1 = finrank ℝ E + 2`.
Synopsis 16.7; GAPS entry 16.7; Upadhyay–Sartaj, Example, pp. 34–35. -/
theorem weinsteinTransform_gaussian {α : ℝ} (hα : -1 / 2 < α) {t : ℝ} (ht : 0 < t)
    (ξ : E × ℝ) :
    weinsteinTransform α (fun x ↦ exp (-(t * (‖x.1‖ ^ 2 + x.2 ^ 2) : ℝ))) ξ =
      ((2 * t) ^ (-(α + ((Module.finrank ℝ E : ℝ) + 2) / 2)) : ℝ) *
        exp (-((‖ξ.1‖ ^ 2 + ξ.2 ^ 2) / (4 * t) : ℝ)) := by
  sorry

/-- The operational rule: for `α > -1/2`, `φ ∈ 𝒮_*` and real `ξ`,
`𝓕_α (Δ_α φ) (ξ) = -‖ξ‖² 𝓕_α φ (ξ)`. Synopsis 16.9; GAPS entry 16.9; Upadhyay–Sartaj,
Proposition 4.5, p. 36. -/
theorem weinsteinTransform_weinsteinOperator {α : ℝ} (hα : -1 / 2 < α) {φ : E × ℝ → ℂ}
    (hφ : φ ∈ weinsteinSchwartz E) (ξ : E × ℝ) :
    weinsteinTransform α (weinsteinOperator α φ) ξ =
      -((‖ξ.1‖ ^ 2 + ξ.2 ^ 2 : ℝ) : ℂ) * weinsteinTransform α φ ξ := by
  sorry

/-- The product formula: for real `α > -1/2`, complex `λ` and `s, t ≥ 0`,
`𝒥_α (s λ) 𝒥_α (t λ) = Γ(α+1) / (√π Γ(α+1/2)) ∫_0^π 𝒥_α (λ √(s² + t² + 2 s t cos ϑ))
sin^{2α} ϑ dϑ`. Synopsis 16.10; GAPS entry 16.10(ii); Upadhyay–Sartaj, Lemma 4.2, p. 39. -/
theorem normalizedBesselJ_mul_normalizedBesselJ {α : ℝ} (hα : -1 / 2 < α) (lam : ℂ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    normalizedBesselJ α (s * lam) * normalizedBesselJ α (t * lam) =
      ((Real.Gamma (α + 1) / (Real.sqrt Real.pi * Real.Gamma (α + 1 / 2)) : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..Real.pi, normalizedBesselJ α
          (Real.sqrt (s ^ 2 + t ^ 2 + 2 * s * t * Real.cos θ) * lam) *
            ((Real.sin θ ^ (2 * α) : ℝ) : ℂ) := by
  sorry

/-- Positivity and normalization of the translation: for `α > -1/2` and `x` with `x_d > 0`,
`τ_x 1 = 1` on `y_d > 0`, and `τ_x φ ≥ 0` when `φ ≥ 0`. Synopsis 16.10; GAPS entry 16.10(i);
Upadhyay–Sartaj, Theorem 4.5, p. 40. -/
theorem weinsteinTranslation_one {α : ℝ} (hα : -1 / 2 < α) {x y : E × ℝ} (hx : 0 < x.2)
    (hy : 0 < y.2) :
    weinsteinTranslation α x (fun _ ↦ 1) y = 1 ∧ ∀ φ : E × ℝ → ℂ, (∀ z, 0 ≤ (φ z).re ∧
      (φ z).im = 0) → 0 ≤ (weinsteinTranslation α x φ y).re := by
  sorry

/-- Contraction of the translation: for `α > -1/2`, `1 ≤ p ≤ ∞`, `x` with `x_d > 0` and
`φ ∈ L^p_α`, `‖τ_x φ‖_{L^p_α} ≤ ‖φ‖_{L^p_α}`. Synopsis 16.10; GAPS entry 16.10(i);
Upadhyay–Sartaj, Theorem 4.5, p. 40. -/
theorem eLpNorm_weinsteinTranslation_le {α : ℝ} (hα : -1 / 2 < α) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {x : E × ℝ} (hx : 0 < x.2) {φ : E × ℝ → ℂ} (hφ : MemLp φ p (weinsteinMeasure E α)) :
    eLpNorm (weinsteinTranslation α x φ) p (weinsteinMeasure E α) ≤
      eLpNorm φ p (weinsteinMeasure E α) := by
  sorry

/-- The transform of a translate: for `α > -1/2`, `x` with `x_d > 0`, `φ ∈ L¹_α` and real `ξ`,
`𝓕_α (τ_x φ) (ξ) = e^{i ⟪x', ξ'⟫} 𝒥_α (x_d ξ_d) 𝓕_α φ (ξ)`. Synopsis 16.10; GAPS entry
16.10(ii); Upadhyay–Sartaj, Theorem 4.5, p. 40. -/
theorem weinsteinTransform_weinsteinTranslation {α : ℝ} (hα : -1 / 2 < α) {x : E × ℝ}
    (hx : 0 < x.2) {φ : E × ℝ → ℂ} (hφ : Integrable φ (weinsteinMeasure E α)) (ξ : E × ℝ) :
    weinsteinTransform α (weinsteinTranslation α x φ) ξ =
      exp (I * ⟪x.1, ξ.1⟫) * normalizedBesselJ α (x.2 * ξ.2) * weinsteinTransform α φ ξ := by
  sorry

/-- The convolution theorem: for `α > -1/2` and `φ, ψ ∈ L¹_α`, `φ *_α ψ ∈ L¹_α` and
`𝓕_α (φ *_α ψ) = 𝓕_α φ · 𝓕_α ψ`. Synopsis 16.11; GAPS entry 16.10(iii); Upadhyay–Sartaj,
Theorem 4.6, p. 41. -/
theorem weinsteinTransform_weinsteinConvolution {α : ℝ} (hα : -1 / 2 < α) {φ ψ : E × ℝ → ℂ}
    (hφ : Integrable φ (weinsteinMeasure E α)) (hψ : Integrable ψ (weinsteinMeasure E α)) :
    Integrable (weinsteinConvolution α φ ψ) (weinsteinMeasure E α) ∧
      ∀ ξ : E × ℝ, weinsteinTransform α (weinsteinConvolution α φ ψ) ξ =
        weinsteinTransform α φ ξ * weinsteinTransform α ψ ξ := by
  sorry

/-- Young's inequality: for `α > -1/2` and `p, q, r ∈ [1, ∞]` with `1/p + 1/q = 1 + 1/r`,
`‖φ *_α ψ‖_{L^r_α} ≤ ‖φ‖_{L^p_α} ‖ψ‖_{L^q_α}`. Synopsis 16.11; GAPS entry 16.10(iii);
Upadhyay–Sartaj, Proposition 4.7, p. 42. -/
theorem eLpNorm_weinsteinConvolution_le {α : ℝ} (hα : -1 / 2 < α) {p q r : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hpqr : p⁻¹ + q⁻¹ = 1 + r⁻¹) {φ ψ : E × ℝ → ℂ}
    (hφ : MemLp φ p (weinsteinMeasure E α)) (hψ : MemLp ψ q (weinsteinMeasure E α)) :
    eLpNorm (weinsteinConvolution α φ ψ) r (weinsteinMeasure E α) ≤
      eLpNorm φ p (weinsteinMeasure E α) * eLpNorm ψ q (weinsteinMeasure E α) := by
  sorry

end SFIT.Weinstein
