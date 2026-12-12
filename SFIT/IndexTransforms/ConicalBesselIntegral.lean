/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.IndexTransforms.Basic
import DLMF.Bessel.ClassicalIntegralTransforms
import DLMF.Bessel.KMellin
import DLMF.Bessel.RealAxisBounds
import DLMF.Gamma.SpecialValues
import DLMF.Legendre.Associated.ConjugationAndValues
import DLMF.Legendre.Basic.Properties
import DLMF.Legendre.IntegralRepresentations.Exterior
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Prod

/-!
# The conical function as a Hankel–Kontorovich–Lebedev integral

GAPS entry 12.5(a), synopsis 12.5: for real `x` and `τ`,
`∫₀^∞ J_0(xy) K_{iτ}(y) dy = π / (2 cosh(πτ/2)) P_{-1/2+iτ/2}(2x² + 1)` (Yakubovich (3.2), p. 76).

The proof inserts `K_{iτ}(y) = ∫₀^∞ e^{-y cosh u} cos(τu) du`, exchanges the integrals by Fubini's
theorem, evaluates the inner Laplace transform `∫₀^∞ e^{-sy} J_0(xy) dy = (s² + x²)^{-1/2}` with
lean-DLMF's `DLMF.Bessel.integrableOn_and_integral_exp_mul_besselJ_mul`, and identifies the
remaining cosine integral with lean-DLMF's `DLMF.Legendre.associatedP_cosh_integral`
(DLMF 14.12.4). At `x = 0` the identity is `∫₀^∞ K_{iτ}(y) dy = π / (2 cosh(πτ/2))`, from
lean-DLMF's `DLMF.Bessel.besselK_mellin` (DLMF 10.43.19).

## Main results

* `SFIT.IndexTransforms.integral_besselKIndex`: `∫₀^∞ K_{iτ}(y) dy = π / (2 cosh(πτ/2))`.
* `SFIT.IndexTransforms.integral_cos_div_sqrt_add_cosh`: the cosine integral of
  `(z + cosh v)^{-1/2}`.
* `SFIT.IndexTransforms.integral_besselJ_zero_mul_besselKIndex_eq_integral_cos`: the Fubini step.
* `SFIT.IndexTransforms.integral_besselJ_zero_mul_besselKIndex`: the integral evaluation.
-/

public section

open Complex MeasureTheory Set Filter
open scoped Real

noncomputable section

namespace SFIT.IndexTransforms

/-- **Integral of the Kontorovich–Lebedev kernel**: `∫₀^∞ K_{iτ}(y) dy = π / (2 cosh(πτ/2))`,
from lean-DLMF's `DLMF.Bessel.besselK_mellin` (DLMF 10.43.19) at `μ = 1`.
GAPS 12.5(a), Synopsis 12.5. -/
theorem integral_besselKIndex (τ : ℝ) :
    ∫ y in Ioi (0 : ℝ), (besselKIndex τ y : ℂ) = ((π / (2 * Real.cosh (π * τ / 2)) : ℝ) : ℂ) := by
  have h := (DLMF.Bessel.besselK_mellin (μ := 1) (ν := τ * I) (by simp)).2
  simp only [sub_self, cpow_zero, one_mul] at h
  rw [setIntegral_congr_fun measurableSet_Ioi fun y hy => ofReal_besselKIndex τ hy, h]
  have hG := DLMF.Gamma.Gamma_half_add_mul_I (τ / 2)
  have hG' : Gamma ((1 - τ * I) / 2) * Gamma ((1 + τ * I) / 2) =
      ((π / Real.cosh (π * (τ / 2)) : ℝ) : ℂ) := by
    rw [mul_comm, show (1 + τ * I) / 2 = 1 / 2 + I * ((τ / 2 : ℝ) : ℂ) by push_cast; ring,
      show (1 - τ * I) / 2 = 1 / 2 - I * ((τ / 2 : ℝ) : ℂ) by push_cast; ring, hG.1]
    exact_mod_cast hG.2
  rw [mul_assoc, hG', ← mul_div_assoc π τ 2]
  have hc : Real.cosh (π * τ / 2) ≠ 0 := (Real.cosh_pos _).ne'
  push_cast
  rw [show (1 : ℂ) - 2 = -1 by norm_num, cpow_neg_one]
  field_simp

/-- `cosh v ≥ e^v / 2`. GAPS 12.5(a), Synopsis 12.5. -/
private theorem exp_div_two_le_cosh (v : ℝ) : Real.exp v / 2 ≤ Real.cosh v := by
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-v)]

/-- For `z ≥ 0` the function `cos(σv) (z + cosh v)^{-1/2}` is integrable on `(0, ∞)`, with the
majorant `√2 e^{-v/2}`. GAPS 12.5(a), Synopsis 12.5. -/
theorem integrableOn_cos_div_sqrt_add_cosh {z : ℝ} (hz : 0 ≤ z) (σ : ℝ) :
    IntegrableOn (fun v : ℝ => (Real.cos (σ * v) : ℂ) / (Real.sqrt (z + Real.cosh v) : ℂ))
      (Ioi 0) := by
  have hm : IntegrableOn (fun v : ℝ => Real.sqrt 2 * Real.exp (-(1 / 2) * v)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  refine hm.mono' (by fun_prop : Measurable _).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall fun v hv => ?_))
  have hc : 0 < z + Real.cosh v := by linarith [Real.cosh_pos v]
  have hs : 0 < Real.sqrt (z + Real.cosh v) := Real.sqrt_pos.mpr hc
  rw [norm_div, norm_real, norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hs.le,
    div_le_iff₀ hs]
  have h1 : Real.exp v / 2 ≤ z + Real.cosh v := by linarith [exp_div_two_le_cosh v]
  have h2 : Real.sqrt (Real.exp v / 2) ≤ Real.sqrt (z + Real.cosh v) := Real.sqrt_le_sqrt h1
  have h3 : Real.sqrt 2 * Real.exp (-(1 / 2) * v) * Real.sqrt (Real.exp v / 2) = 1 := by
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2), ← Real.exp_half]
    have : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    rw [← Real.exp_add]
    norm_num
  calc |Real.cos (σ * v)| ≤ 1 := Real.abs_cos_le_one _
    _ = Real.sqrt 2 * Real.exp (-(1 / 2) * v) * Real.sqrt (Real.exp v / 2) := h3.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- `Γ(1/2 + iσ) Γ(1/2 - iσ) = π / cosh(πσ)`, from `DLMF.Gamma.Gamma_half_add_mul_I`.
GAPS 12.5(a), Synopsis 12.5. -/
private theorem Gamma_half_add_mul_I_mul_Gamma_half_sub (σ : ℝ) :
    Gamma (1 / 2 + σ * I) * Gamma (1 / 2 - σ * I) = ((π / Real.cosh (π * σ) : ℝ) : ℂ) := by
  have h := DLMF.Gamma.Gamma_half_add_mul_I σ
  rw [mul_comm (σ : ℂ) I, h.1]
  exact_mod_cast h.2

/-- The constant of DLMF 14.12.4 at order `μ = 0` and degree `-1/2 + iσ` is
`√2 cosh(πσ) / π`. GAPS 12.5(a), Synopsis 12.5. -/
private theorem coshIntegral_const (σ : ℝ) :
    (Real.sqrt 2 : ℂ) * Gamma (0 + 1 / 2) /
        ((Real.sqrt π : ℂ) * Gamma (-1 / 2 + σ * I + 0 + 1) * Gamma (0 - (-1 / 2 + σ * I))) =
      ((Real.sqrt 2 * Real.cosh (π * σ) / π : ℝ) : ℂ) := by
  have hG : Gamma (-1 / 2 + σ * I + 0 + 1) * Gamma (0 - (-1 / 2 + σ * I)) =
      ((π / Real.cosh (π * σ) : ℝ) : ℂ) := by
    rw [← Gamma_half_add_mul_I_mul_Gamma_half_sub σ]
    ring_nf
  have hhalf : Gamma (0 + 1 / 2) = (Real.sqrt π : ℂ) := by
    rw [zero_add, Gamma_one_half_eq, Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]
    push_cast
    ring_nf
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hc : (Real.cosh (π * σ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [hhalf, mul_assoc (Real.sqrt π : ℂ), hG]
  push_cast
  field_simp

/-- **Cosine integral of `(z + cosh v)^{-1/2}`**: for `z > 1` and real `σ`,
`∫₀^∞ cos(σv) (z + cosh v)^{-1/2} dv = π / (√2 cosh(πσ)) P_{-1/2+iσ}(z)`, from lean-DLMF's
`DLMF.Legendre.associatedP_cosh_integral` (DLMF 14.12.4) at order `0`.
GAPS 12.5(a), Synopsis 12.5. -/
theorem integral_cos_div_sqrt_add_cosh {z : ℝ} (hz : 1 < z) (σ : ℝ) :
    ∫ v in Ioi 0, (Real.cos (σ * v) : ℂ) / (Real.sqrt (z + Real.cosh v) : ℂ) =
      ((π / (Real.sqrt 2 * Real.cosh (π * σ)) : ℝ) : ℂ) *
        DLMF.Legendre.legendreP (-1 / 2 + σ * I) z := by
  set ν : ℂ := -1 / 2 + σ * I with hν
  set c : ℂ := ((Real.sqrt 2 * Real.cosh (π * σ) / π : ℝ) : ℂ) with hc
  have hA : 0 < ((0 : ℂ) - ν).re := by simp [hν]; norm_num
  have hB : -1 < ((0 : ℂ) + ν).re := by simp [hν]; norm_num
  have h := DLMF.Legendre.associatedP_cosh_integral hA hB hz
  have hint := (integrableOn_cos_div_sqrt_add_cosh (by linarith : (0 : ℝ) ≤ z) σ).const_mul c
  have h' := DLMF.Core.hasIntegralAtTop_of_integrableOn hint
  have heq : (fun t : ℝ => (Real.sqrt 2 : ℂ) * Gamma (0 + 1 / 2) *
      ((z : ℂ) ^ 2 - 1) ^ ((0 : ℂ) / 2) /
      ((Real.sqrt π : ℂ) * Gamma (ν + 0 + 1) * Gamma (0 - ν)) * cosh ((ν + 1 / 2) * t) /
      ((z : ℂ) + (Real.cosh t : ℂ)) ^ ((0 : ℂ) + 1 / 2)) =
      fun t => c * ((Real.cos (σ * t) : ℂ) / (Real.sqrt (z + Real.cosh t) : ℂ)) := by
    funext t
    have hzt : 0 ≤ z + Real.cosh t := by linarith [Real.cosh_pos t]
    have hcos : cosh ((ν + 1 / 2) * t) = (Real.cos (σ * t) : ℂ) := by
      rw [show (ν + 1 / 2) * t = ((σ * t : ℝ) : ℂ) * I by rw [hν]; push_cast; ring,
        cosh_mul_I, ofReal_cos]
    have hsq : ((z : ℂ) + (Real.cosh t : ℂ)) ^ ((0 : ℂ) + 1 / 2) =
        (Real.sqrt (z + Real.cosh t) : ℂ) := by
      rw [Real.sqrt_eq_rpow, ofReal_cpow hzt]
      push_cast
      ring_nf
    rw [zero_div, cpow_zero, mul_one, coshIntegral_const, hcos, hsq, hc]
    ring
  rw [heq] at h
  have he := tendsto_nhds_unique h.2 h'.2
  rw [integral_const_mul, neg_zero, DLMF.Legendre.associatedP_zero_order ν
    (by
      rw [show (z : ℂ) - 1 = ((z - 1 : ℝ) : ℂ) by push_cast; ring]
      exact ofReal_mem_slitPlane.mpr (by linarith))] at he
  have h1 : π / (Real.sqrt 2 * Real.cosh (π * σ)) * (Real.sqrt 2 * Real.cosh (π * σ) / π) = 1 := by
    have : Real.sqrt 2 ≠ 0 := by positivity
    have : Real.cosh (π * σ) ≠ 0 := (Real.cosh_pos _).ne'
    field_simp
  rw [he, ← mul_assoc, hc, ← ofReal_mul, h1, ofReal_one, one_mul]

/-- `√(2x² + 1 + cosh 2u) = √2 √(cosh² u + x²)`. GAPS 12.5(a), Synopsis 12.5. -/
private theorem sqrt_two_mul_sq_add_one_add_cosh_two_mul (x u : ℝ) :
    Real.sqrt (2 * x ^ 2 + 1 + Real.cosh (2 * u)) =
      Real.sqrt 2 * Real.sqrt (Real.cosh u ^ 2 + x ^ 2) := by
  rw [← Real.sqrt_mul (by norm_num), Real.cosh_two_mul, Real.sinh_sq]
  ring_nf

/-- **The cosine integral as a conical function**: for real `x ≠ 0` and `τ`,
`∫₀^∞ cos(τu) (cosh² u + x²)^{-1/2} du = π / (2 cosh(πτ/2)) P_{-1/2+iτ/2}(2x² + 1)`, by the
substitution `v = 2u` in `integral_cos_div_sqrt_add_cosh`. GAPS 12.5(a), Synopsis 12.5. -/
theorem integral_cos_div_sqrt_cosh_sq_add_sq {x : ℝ} (hx : x ≠ 0) (τ : ℝ) :
    ∫ u in Ioi 0, (Real.cos (τ * u) : ℂ) / (Real.sqrt (Real.cosh u ^ 2 + x ^ 2) : ℂ) =
      ((π / (2 * Real.cosh (π * τ / 2)) : ℝ) : ℂ) * conicalP (τ / 2) (2 * x ^ 2 + 1) := by
  set g : ℝ → ℂ := fun v => (Real.sqrt 2 : ℂ) * ((Real.cos (τ / 2 * v) : ℂ) /
    (Real.sqrt (2 * x ^ 2 + 1 + Real.cosh v) : ℂ)) with hg
  have hpt : ∀ u : ℝ, (Real.cos (τ * u) : ℂ) / (Real.sqrt (Real.cosh u ^ 2 + x ^ 2) : ℂ) =
      g (2 * u) := by
    intro u
    have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    simp only [hg]
    rw [sqrt_two_mul_sq_add_one_add_cosh_two_mul, ofReal_mul,
      show τ / 2 * (2 * u) = τ * u by ring]
    field_simp
  have hz : 1 < 2 * x ^ 2 + 1 := by
    have := pow_pos (abs_pos.mpr hx) 2
    rw [sq_abs] at this
    linarith
  simp only [hpt]
  rw [integral_comp_mul_left_Ioi g 0 two_pos, mul_zero, hg, integral_const_mul,
    integral_cos_div_sqrt_add_cosh hz, conicalP_def, real_smul]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hc : Real.cosh (π * (τ / 2)) ≠ 0 := (Real.cosh_pos _).ne'
  rw [← mul_div_assoc π τ 2]
  push_cast
  field_simp

/-- `J_0` is continuous on `ℂ`. GAPS 12.5(a), Synopsis 12.5. -/
private theorem continuous_besselJ_zero : Continuous (besselJ 0) := by
  have h := (analyticOnNhd_besselJ_int 0).continuousOn
  rw [continuousOn_univ, Int.cast_zero] at h
  exact h

/-- For `x > 0`, `J_0(xy)` is bounded for `y > 0`. GAPS 12.5(a), Synopsis 12.5. -/
private theorem exists_norm_besselJ_zero_mul_le {x : ℝ} (hx : 0 < x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 < y → ‖besselJ 0 (x * y)‖ ≤ C := by
  obtain ⟨T, M, K, hT, hM, hK, h0, h1⟩ := DLMF.Bessel.exists_norm_besselJ_mul_bounds 0 hx
  refine ⟨max M (K * T ^ (-(1 / 2) : ℝ)), le_max_of_le_left hM, fun y hy => ?_⟩
  rcases le_or_gt y T with hyT | hyT
  · have := h0 y ⟨hy, hyT⟩
    simp only [zero_re, Real.rpow_zero, mul_one] at this
    exact this.trans (le_max_left _ _)
  · refine (h1 y hyT).trans (le_trans ?_ (le_max_right _ _))
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hT hyT.le (by norm_num)) hK

/-- `1 / cosh u` is integrable on `(0, ∞)`. GAPS 12.5(a), Synopsis 12.5. -/
private theorem integrableOn_inv_cosh : IntegrableOn (fun u : ℝ => (Real.cosh u)⁻¹) (Ioi 0) := by
  refine ((exp_neg_integrableOn_Ioi 0 one_pos).const_mul 2).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun u _ => ?_))
  have hc := Real.cosh_pos u
  rw [Real.norm_of_nonneg (inv_pos.mpr hc).le, inv_le_iff_one_le_mul₀ hc, Real.cosh_eq]
  have : Real.exp (-1 * u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-u), Real.exp_pos (-1 * u)]

/-- The majorant `e^{-y cosh u}` is integrable on `(0, ∞)²`. GAPS 12.5(a), Synopsis 12.5. -/
private theorem integrable_exp_neg_mul_cosh_prod :
    Integrable (fun p : ℝ × ℝ => Real.exp (-(p.1 * Real.cosh p.2)))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hin : ∀ u : ℝ, IntegrableOn (fun y : ℝ => Real.exp (-(y * Real.cosh u))) (Ioi 0) :=
    fun u => (exp_neg_integrableOn_Ioi 0 (Real.cosh_pos u)).congr_fun
      (fun y _ => by ring_nf) measurableSet_Ioi
  refine (integrable_prod_iff' (by fun_prop : Measurable _).aestronglyMeasurable).mpr
    ⟨Eventually.of_forall hin, integrableOn_inv_cosh.congr_fun (fun u _ => ?_) measurableSet_Ioi⟩
  simp only [Real.norm_of_nonneg (Real.exp_pos _).le]
  have := integral_exp_mul_Ioi (neg_lt_zero.mpr (Real.cosh_pos u)) 0
  rw [mul_zero, Real.exp_zero] at this
  rw [show (fun y : ℝ => Real.exp (-(y * Real.cosh u))) =
    fun y => Real.exp (-Real.cosh u * y) by ext; ring_nf, this, neg_div_neg_eq, one_div]

/-- The integrand `J_0(xy) e^{-y cosh u} cos(τu)` of the double integral.
GAPS 12.5(a), Synopsis 12.5. -/
private def besselJKIndexIntegrand (x τ : ℝ) (p : ℝ × ℝ) : ℂ :=
  besselJ 0 (x * p.1) * ((Real.exp (-(p.1 * Real.cosh p.2)) * Real.cos (τ * p.2) : ℝ) : ℂ)

/-- The double integrand is integrable on `(0, ∞)²` for `x > 0`. GAPS 12.5(a), Synopsis 12.5. -/
private theorem integrable_besselJKIndexIntegrand {x : ℝ} (hx : 0 < x) (τ : ℝ) :
    Integrable (besselJKIndexIntegrand x τ)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  obtain ⟨C, hC, hb⟩ := exists_norm_besselJ_zero_mul_le hx
  have hcont : Continuous (besselJKIndexIntegrand x τ) := by
    unfold besselJKIndexIntegrand
    have := continuous_besselJ_zero
    fun_prop
  refine (integrable_exp_neg_mul_cosh_prod.const_mul C).mono' hcont.aestronglyMeasurable ?_
  rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)]
  refine Eventually.of_forall fun p hp => ?_
  rw [besselJKIndexIntegrand, norm_mul, norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have hcos := Real.abs_cos_le_one (τ * p.2)
  have hJ := hb p.1 hp.1
  calc ‖besselJ 0 (x * p.1)‖ * (Real.exp (-(p.1 * Real.cosh p.2)) * |Real.cos (τ * p.2)|)
      ≤ C * (Real.exp (-(p.1 * Real.cosh p.2)) * 1) := by gcongr
    _ = C * Real.exp (-(p.1 * Real.cosh p.2)) := by rw [mul_one]

/-- **Fubini step**: for `x > 0`,
`∫₀^∞ J_0(xy) K_{iτ}(y) dy = ∫₀^∞ cos(τu) (cosh² u + x²)^{-1/2} du`, from the integral
representation of `K_{iτ}` and lean-DLMF's Laplace transform
`DLMF.Bessel.integrableOn_and_integral_exp_mul_besselJ_mul`. GAPS 12.5(a), Synopsis 12.5. -/
theorem integral_besselJ_zero_mul_besselKIndex_eq_integral_cos {x : ℝ} (hx : 0 < x) (τ : ℝ) :
    ∫ y in Ioi (0 : ℝ), besselJ 0 (x * y) * besselKIndex τ y =
      ∫ u in Ioi 0, (Real.cos (τ * u) : ℂ) / (Real.sqrt (Real.cosh u ^ 2 + x ^ 2) : ℂ) := by
  have h1 : ∀ y ∈ Ioi (0 : ℝ), besselJ 0 (x * y) * (besselKIndex τ y : ℂ) =
      ∫ u in Ioi 0, besselJKIndexIntegrand x τ (y, u) := by
    intro y hy
    rw [besselKIndex_eq_integral τ hy, ← integral_complex_ofReal, ← integral_const_mul]
    rfl
  have h2 : ∀ u : ℝ, ∫ y in Ioi 0, besselJKIndexIntegrand x τ (y, u) =
      (Real.cos (τ * u) : ℂ) / (Real.sqrt (Real.cosh u ^ 2 + x ^ 2) : ℂ) := by
    intro u
    have hL := (DLMF.Bessel.integrableOn_and_integral_exp_mul_besselJ_mul (ν := 0)
      (by norm_num) (Real.cosh_pos u) hx).2
    simp only [cpow_zero, neg_zero, one_mul] at hL
    have he : ∀ y : ℝ, besselJKIndexIntegrand x τ (y, u) = (Real.cos (τ * u) : ℂ) *
        (exp (-(Real.cosh u : ℂ) * y) * besselJ 0 (x * y)) := by
      intro y
      rw [besselJKIndexIntegrand, ofReal_mul, ofReal_exp]
      push_cast
      ring_nf
    simp only [he]
    rw [integral_const_mul, hL, mul_one_div]
  rw [setIntegral_congr_fun measurableSet_Ioi h1,
    integral_integral_swap (f := fun y u => besselJKIndexIntegrand x τ (y, u))
      (integrable_besselJKIndexIntegrand hx τ)]
  exact integral_congr_ae (Eventually.of_forall h2)

/-- **The Hankel–Kontorovich–Lebedev integral of `J_0 K_{iτ}`**: for real `x` and `τ`,
`∫₀^∞ J_0(xy) K_{iτ}(y) dy = π / (2 cosh(πτ/2)) P_{-1/2+iτ/2}(2x² + 1)`. GAPS 12.5(a),
Synopsis 12.5; Yakubovich (3.2), p. 76. -/
theorem integral_besselJ_zero_mul_besselKIndex (x τ : ℝ) :
    ∫ y in Ioi (0 : ℝ), besselJ 0 (x * y) * besselKIndex τ y =
      ((π / (2 * Real.cosh (π * τ / 2)) : ℝ) : ℂ) * conicalP (τ / 2) (2 * x ^ 2 + 1) := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h1 : conicalP (τ / 2) (2 * 0 ^ 2 + 1) = 1 := by
      rw [conicalP_def]
      norm_num [DLMF.Legendre.legendreP_one]
    simp only [ofReal_zero, zero_mul, besselJ_zero, ite_true, one_mul, h1, mul_one]
    exact integral_besselKIndex τ
  have hJ : ∀ y : ℝ, besselJ 0 (x * y) = besselJ 0 (|x| * y) := by
    intro y
    rcases abs_choice x with h | h
    · rw [h]
    · have he := even_besselJ (a := 0) (by decide) (x * y)
      rw [Int.cast_zero] at he
      rw [h, ofReal_neg, neg_mul, he]
  simp only [hJ]
  rw [integral_besselJ_zero_mul_besselKIndex_eq_integral_cos (abs_pos.mpr hx),
    integral_cos_div_sqrt_cosh_sq_add_sq (abs_ne_zero.mpr hx), sq_abs]

end SFIT.IndexTransforms
