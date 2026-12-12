/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import SFIT.Radon.Basic.RadonTransform

/-!
# The Radon transform of radial data

Polar integration on the orthogonal hyperplane reduces the Radon transform of a radial function
to a one-dimensional integral over `(|p|, ∞)`.

## Main results

* `radonTransform_radial`: for `dim E ≥ 2`,
  `R f (θ, p) = |S^{n-2}| ∫_{|p|}^∞ (r² - p²)^{(n-3)/2} r f₀ (r) dr`.

In the source this right side is the quadratic Weyl integral `π^{(n-1)/2} I^{(n-1)/2}_{-,2} f₀`,
and the Abel transform for `n = 2`; the identification with
`SFIT.FractionalIntegral.weylIntegralSq` and `SFIT.FractionalIntegral.abelTransform` is not
formalized here.

GAPS 13.11, Synopsis 13.11; Rubin, Lemma 4.17, p. 135.
-/

public noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace Real

namespace SFIT.Radon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The map `t ↦ √(p² + t²)` sends `(0, ∞)` onto `(|p|, ∞)`. GAPS and Synopsis 13.11. -/
private lemma sqrt_add_sq_image_Ioi (p : ℝ) :
    (fun t : ℝ => Real.sqrt (p ^ 2 + t ^ 2)) '' Ioi 0 = Ioi |p| := by
  ext r
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht0 : 0 < t := ht
    rw [mem_Ioi, ← Real.sqrt_sq_eq_abs p]
    exact Real.sqrt_lt_sqrt (sq_nonneg p) (by nlinarith [sq_pos_of_pos ht0])
  · intro hr
    have hr0 : |p| < r := hr
    have hrpos : 0 < r := lt_of_le_of_lt (abs_nonneg p) hr0
    have hlt : p ^ 2 < r ^ 2 := by
      rw [← sq_abs]
      exact (sq_lt_sq₀ (abs_nonneg p) hrpos.le).2 hr0
    refine ⟨Real.sqrt (r ^ 2 - p ^ 2), ?_, ?_⟩
    · rw [mem_Ioi, Real.sqrt_pos]
      linarith
    · have hnn : 0 ≤ r ^ 2 - p ^ 2 := by linarith
      dsimp
      rw [Real.sq_sqrt hnn]
      have : p ^ 2 + (r ^ 2 - p ^ 2) = r ^ 2 := by ring
      rw [this, Real.sqrt_sq hrpos.le]

/-- In positive dimension, `d` times the unit-ball volume is the sphere area
`2 π^{d/2} / Γ(d/2)`. GAPS and Synopsis 13.11. -/
private lemma finrank_mul_volume_unitBall_eq_sphereArea {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Nontrivial V] :
    (Module.finrank ℝ V : ℝ) * (volume : Measure V).real (Metric.ball (0 : V) 1) =
      2 * π ^ ((Module.finrank ℝ V : ℝ) / 2) /
        Real.Gamma ((Module.finrank ℝ V : ℝ) / 2) := by
  have hhalf : (0 : ℝ) < (Module.finrank ℝ V : ℝ) / 2 := by
    have hd : 0 < Module.finrank ℝ V := Module.finrank_pos
    positivity
  rw [volume_real_unitBall (V := V), Real.Gamma_add_one hhalf.ne', Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast Real.pi_nonneg]
  field_simp
  exact div_self (by exact_mod_cast (Module.finrank_pos (R := ℝ) (M := V)).ne')

/-- Derivative of `t ↦ √(p² + t²)` at `ρ > 0`. GAPS and Synopsis 13.11. -/
private lemma hasDerivAt_sqrt_sq_add {p ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun t : ℝ => Real.sqrt (p ^ 2 + t ^ 2))
      (ρ / Real.sqrt (p ^ 2 + ρ ^ 2)) ρ := by
  have hne : p ^ 2 + ρ ^ 2 ≠ 0 := by positivity
  have hs : Real.sqrt (p ^ 2 + ρ ^ 2) ≠ 0 := by positivity
  convert ((hasDerivAt_pow 2 ρ).const_add (p ^ 2)).sqrt hne using 1
  field_simp [pow_one, hs]
  ring

/-- The chain-rule factor of `ρ ↦ √(p² + ρ²)` times the slice weight equals `ρ ^ (n - 2)`.
GAPS and Synopsis 13.11. -/
private lemma sqrt_sq_add_deriv_mul_sliceWeight {p ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 2 ≤ n) :
    |ρ / Real.sqrt (p ^ 2 + ρ ^ 2)| *
        ((Real.sqrt (p ^ 2 + ρ ^ 2) ^ 2 - p ^ 2) ^ (((n : ℝ) - 3) / 2) *
          Real.sqrt (p ^ 2 + ρ ^ 2)) =
      ρ ^ (n - 2) := by
  set s : ℝ := Real.sqrt (p ^ 2 + ρ ^ 2)
  have hs : 0 < s := by
    have hsdef : s = Real.sqrt (p ^ 2 + ρ ^ 2) := rfl
    rw [hsdef]
    exact Real.sqrt_pos.mpr (by positivity)
  rw [abs_of_nonneg (div_nonneg hρ.le (Real.sqrt_nonneg _))]
  have hsq : s ^ 2 - p ^ 2 = ρ ^ 2 := by
    have hsdef : s = Real.sqrt (p ^ 2 + ρ ^ 2) := rfl
    rw [hsdef, Real.sq_sqrt (by positivity)]
    ring
  rw [hsq]
  set c : ℝ := (ρ ^ 2) ^ (((n : ℝ) - 3) / 2)
  have hcancel : ρ / s * (c * s) = ρ * c := by
    have hs0 : s ≠ 0 := hs.ne'
    calc
      ρ / s * (c * s) = (ρ * s⁻¹) * (c * s) := by rw [div_eq_mul_inv]
      _ = ρ * (s⁻¹ * (c * s)) := by rw [mul_assoc]
      _ = ρ * (c * (s⁻¹ * s)) := by rw [mul_left_comm s⁻¹ c s]
      _ = ρ * (c * 1) := by rw [inv_mul_cancel₀ hs0]
      _ = ρ * c := by rw [mul_one]
  rw [hcancel]
  have hpow : (ρ ^ 2) ^ (((n : ℝ) - 3) / 2) = ρ ^ ((n : ℝ) - 3) := by
    rw [← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ.le]
    congr 1
    ring
  dsimp only [c]
  rw [hpow]
  have hmul : ρ * ρ ^ ((n : ℝ) - 3) = ρ ^ (1 : ℝ) * ρ ^ ((n : ℝ) - 3) := by
    rw [Real.rpow_one]
  rw [hmul, ← Real.rpow_add hρ]
  have hexp : (1 : ℝ) + ((n : ℝ) - 3) = (n - 2 : ℕ) := by
    rw [Nat.cast_sub hn]
    ring
  rw [hexp, Real.rpow_natCast]

/-- The substitution `r = √(p² + ρ²)` turns the radial monomial on `(0, ∞)` into the slice
weight on `(|p|, ∞)`. GAPS and Synopsis 13.11. -/
private lemma integral_pow_smul_comp_sqrt_add_sq {p : ℝ} {n : ℕ} (hn : 2 ≤ n) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ → F) :
    ∫ ρ in Ioi (0 : ℝ), ρ ^ (n - 2) • g (Real.sqrt (p ^ 2 + ρ ^ 2)) =
      ∫ r in Ioi |p|,
        ((r ^ 2 - p ^ 2) ^ (((n : ℝ) - 3) / 2) * r) • g r := by
  let ψ : ℝ → ℝ := fun t => Real.sqrt (p ^ 2 + t ^ 2)
  let ψ' : ℝ → ℝ := fun t => t / Real.sqrt (p ^ 2 + t ^ 2)
  let w : ℝ → F := fun r =>
    ((r ^ 2 - p ^ 2) ^ (((n : ℝ) - 3) / 2) * r) • g r
  have hderiv : ∀ ρ ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ (ψ' ρ) (Ioi 0) ρ := by
    intro ρ hρ
    exact (hasDerivAt_sqrt_sq_add hρ).hasDerivWithinAt
  have hmono : StrictMonoOn ψ (Ioi 0) := by
    intro a ha b hb hab
    exact Real.sqrt_lt_sqrt (by positivity)
      (by linarith [(sq_lt_sq₀ ha.le hb.le).2 hab])
  have hint := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv
    hmono.injOn w
  rw [sqrt_add_sq_image_Ioi p] at hint
  rw [hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
  dsimp only [ψ, ψ', w]
  rw [smul_smul, ← sqrt_sq_add_deriv_mul_sliceWeight hρ hn]

/-- For `n ≥ 2`, any radial profile `f₀`, unit `θ` and every offset `p`, the totalized
integrals agree, including when both are zero through nonintegrability. Explicitly,
`R f (θ, p) = |S^{n-2}| ∫_{|p|}^∞ (r² - p²)^{(n-3)/2} r f₀ (r) dr`, with
`|S^{n-2}| = 2 π^{(n-1)/2} / Γ((n-1)/2)`. In the source the right side is written as the
quadratic Weyl integral `π^{(n-1)/2} I^{(n-1)/2}_{-,2} f₀ (|p|)`, and as the Abel transform for
`n = 2`; that identification is not formalized here. GAPS 13.11, Synopsis 13.11; Rubin,
Lemma 4.17, p. 135; Deans in Poularikas, §8.11, (8.126), p. 8-27. -/
theorem radonTransform_radial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hn : 2 ≤ Module.finrank ℝ E) {f₀ : ℝ → F}
    {θ : E} (hθ : ‖θ‖ = 1) (p : ℝ) :
    radonTransform (fun x ↦ f₀ ‖x‖) θ p =
      (2 * π ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) /
          Real.Gamma (((Module.finrank ℝ E : ℝ) - 1) / 2)) •
        ∫ r in Ioi |p|, ((r ^ 2 - p ^ 2) ^ (((Module.finrank ℝ E : ℝ) - 3) / 2) * r) • f₀ r := by
  rw [radonTransform_eq_integral_subtype]
  simp_rw [fun y : (ℝ ∙ θ)ᗮ ↦ norm_smul_add_eq_sqrt_of_mem_orthogonal hθ p y.2,
    Submodule.norm_coe]
  have hrank : 0 < Module.finrank ℝ (ℝ ∙ θ)ᗮ := by
    have hdim := finrank_orthogonal_span_singleton_of_norm_eq_one hθ
    omega
  have : Nontrivial (ℝ ∙ θ)ᗮ := Module.nontrivial_of_finrank_pos hrank
  have hexp : Module.finrank ℝ (ℝ ∙ θ)ᗮ - 1 = Module.finrank ℝ E - 2 := by
    have hdim := finrank_orthogonal_span_singleton_of_norm_eq_one hθ
    omega
  rw [integral_fun_norm_addHaar (volume : Measure (ℝ ∙ θ)ᗮ)
    (fun ρ ↦ f₀ (Real.sqrt (p ^ 2 + ρ ^ 2)))]
  simp_rw [hexp]
  rw [integral_pow_smul_comp_sqrt_add_sq hn f₀, ← smul_assoc, nsmul_eq_mul,
    finrank_mul_volume_unitBall_eq_sphereArea (V := (ℝ ∙ θ)ᗮ)]
  have hc : (Module.finrank ℝ (ℝ ∙ θ)ᗮ : ℝ) = (Module.finrank ℝ E : ℝ) - 1 := by
    have hdim := finrank_orthogonal_span_singleton_of_norm_eq_one hθ
    have hcast : (Module.finrank ℝ (ℝ ∙ θ)ᗮ : ℝ) + 1 = (Module.finrank ℝ E : ℝ) := by
      exact_mod_cast hdim
    linarith
  rw [hc]

end SFIT.Radon
