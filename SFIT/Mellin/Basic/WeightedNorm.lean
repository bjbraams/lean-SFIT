/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.MellinTransform
import TauCeti.Analysis.MellinTransform.Basic

/-!
# The weighted norm of the Mellin spaces `X_c`

The Mellin transform is Mathlib's `mellin f s = ∫₀^∞ x^{s-1} f(x) dx`, with the convergence
predicate `MellinConvergent f s` (absolute integrability of the integrand on `(0, ∞)`) and
`HasMellin`. The space `X_c` of Butzer–Bardaro–Mantellini–Schmeisser consists of the
functions with `∫₀^∞ x^{c-1} ‖f(x)‖ dx < ∞`; we record its norm as the extended-valued
`mellinWeightedENorm c f`, which is `⊤` exactly off `X_c` (for a.e.-strongly measurable `f`),
so it has no junk value. Membership in the strip space `X_{(a,b)}` is written as the hypothesis
`∀ σ ∈ Ioo a b, MellinConvergent f σ`, without a new predicate.

GAPS.md, foundations of section 6 (synopsis 6.1, 6.2, not selected as entries): BBMS,
Definition 6.1 and Remark 6.2, p. 125, Lemma 6.3, p. 126; PK, (3.1.2), p. 80.

## Main results

* `SFIT.Mellin.mellinWeightedENorm`: the norm `‖f‖_{X_c}` in `ℝ≥0∞`.
* `SFIT.Mellin.mellinConvergent_iff_mellinWeightedENorm_lt_top`: `f ∈ X_{Re s}` iff the norm
  is finite.
* `SFIT.Mellin.eNorm_mellin_le_mellinWeightedENorm`: `‖𝓜f(s)‖ ≤ ‖f‖_{X_{Re s}}`.
* `SFIT.Mellin.mellinConvergent_of_re_le_of_le_re`: convexity, `X_a ∩ X_b ⊆ X_σ` for
  `a ≤ σ ≤ b`.
* `SFIT.Mellin.mellinConvergent_of_re_eq`: convergence depends only on `Re s`.
* `SFIT.Mellin.integral_exp_mul_norm_comp_exp_neg`: the logarithmic-coordinate isometry
  `∫_ℝ e^{-cu} ‖f(e^{-u})‖ du = ∫₀^∞ x^{c-1} ‖f(x)‖ dx`, from TauCeti's
  `TauCeti.mellin_eq_integral_exp_smul`.
-/

public section

open Set MeasureTheory Complex
open scoped ENNReal

namespace SFIT.Mellin

variable {E : Type*} [NormedAddCommGroup E]

/-- The weighted norm `‖f‖_{X_c} = ∫₀^∞ x^{c-1} ‖f(x)‖ dx` of the Mellin space `X_c`, as an extended
nonnegative real. It is `⊤` exactly when `f` (if a.e.-strongly measurable) is not in `X_c`, so there
is no junk value. BBMS, Definition 6.1, p. 125. GAPS 6.1, Synopsis 6.1. -/
@[expose]
noncomputable def mellinWeightedENorm (c : ℝ) (f : ℝ → E) : ℝ≥0∞ :=
  ∫⁻ x in Ioi 0, ENNReal.ofReal (x ^ (c - 1)) * ‖f x‖ₑ

/-- The extended weighted norm integrates the norm of `f` against `x^{c-1} dx`.
GAPS section 6 foundations, Synopsis 6.1–6.2. -/
theorem mellinWeightedENorm_def (c : ℝ) (f : ℝ → E) :
    mellinWeightedENorm c f = ∫⁻ x in Ioi 0, ENNReal.ofReal (x ^ (c - 1)) * ‖f x‖ₑ :=
  rfl

variable [NormedSpace ℂ E]

/-- On `(0, ∞)` the extended norm of the Mellin integrand is the weighted norm density. GAPS 6.1,
Synopsis 6.1. -/
theorem eNorm_cpow_smul_eq {x : ℝ} (hx : 0 < x) (s : ℂ) (y : E) :
    ‖(x : ℂ) ^ (s - 1) • y‖ₑ = ENNReal.ofReal (x ^ (s.re - 1)) * ‖y‖ₑ := by
  rw [eNorm_smul, ← ofReal_norm, norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re]

/-- The weighted norm is the lower integral of the extended norm of the Mellin integrand. GAPS 6.1,
Synopsis 6.1. -/
theorem mellinWeightedENorm_eq_lintegral_eNorm (f : ℝ → E) (s : ℂ) :
    mellinWeightedENorm s.re f = ∫⁻ x : ℝ in Ioi 0, ‖(x : ℂ) ^ (s - 1) • f x‖ₑ := by
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [eNorm_cpow_smul_eq hx]

/-- The Mellin integrand of an a.e.-strongly measurable function is a.e.-strongly measurable on
`(0, ∞)`. GAPS 6.1, Synopsis 6.1. -/
theorem aestronglyMeasurable_cpow_smul {f : ℝ → E}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0))) (s : ℂ) :
    AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (s - 1) • f x) (volume.restrict (Ioi 0)) :=
  ((continuousOn_of_forall_continuousAt fun _ hx =>
    continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hx))).aestronglyMeasurable
      measurableSet_Ioi).smul hf

/-- For a.e.-strongly measurable `f`, the Mellin transform converges absolutely at `s` exactly when
the weighted norm `‖f‖_{X_{Re s}}` is finite (BBMS, Remark 6.2, p. 125). GAPS 6.1, Synopsis 6.1. -/
theorem mellinConvergent_iff_mellinWeightedENorm_lt_top {f : ℝ → E}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0))) (s : ℂ) :
    MellinConvergent f s ↔ mellinWeightedENorm s.re f < ⊤ := by
  rw [MellinConvergent, IntegrableOn, Integrable, mellinWeightedENorm_eq_lintegral_eNorm,
    HasFiniteIntegral]
  exact and_iff_right (aestronglyMeasurable_cpow_smul hf s)

/-- Elimination: a convergent Mellin transform has finite weighted norm. GAPS 6.1, Synopsis 6.1. -/
theorem mellinWeightedENorm_lt_top_of_mellinConvergent {f : ℝ → E} {s : ℂ}
    (hf : MellinConvergent f s) : mellinWeightedENorm s.re f < ⊤ := by
  rw [mellinWeightedENorm_eq_lintegral_eNorm]
  exact hf.2

/-- `f` is a.e.-strongly measurable on `(0, ∞)` when its Mellin transform converges. GAPS 6.1,
Synopsis 6.1. -/
theorem aestronglyMeasurable_of_mellinConvergent {f : ℝ → E} {s : ℂ}
    (hf : MellinConvergent f s) : AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
  have hm : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (1 - s)) (volume.restrict (Ioi 0)) :=
    (continuousOn_of_forall_continuousAt fun _ hx =>
      continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hx))).aestronglyMeasurable
        measurableSet_Ioi
  refine (hm.smul hf.1).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simp only [Pi.smul_apply', smul_smul, ← cpow_add _ _ (ofReal_ne_zero.mpr (ne_of_gt hx))]
  simp

/-- Introduction: an a.e.-strongly measurable function of finite weighted norm has a convergent
Mellin transform. GAPS 6.1, Synopsis 6.1. -/
theorem mellinConvergent_of_mellinWeightedENorm_lt_top {f : ℝ → E} {s : ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (h : mellinWeightedENorm s.re f < ⊤) : MellinConvergent f s :=
  (mellinConvergent_iff_mellinWeightedENorm_lt_top hf s).2 h

/-- The Mellin transform is bounded by the weighted norm on its line: `‖𝓜f(s)‖ ≤ ‖f‖_{X_{Re s}}`
(BBMS, Lemma 6.3, p. 126). No convergence hypothesis is needed, since the transform is `0` off
`X_{Re s}`. GAPS 6.1, Synopsis 6.1. -/
theorem eNorm_mellin_le_mellinWeightedENorm (f : ℝ → E) (s : ℂ) :
    ‖mellin f s‖ₑ ≤ mellinWeightedENorm s.re f := by
  rw [mellinWeightedENorm_eq_lintegral_eNorm, mellin]
  exact eNorm_integral_le_lintegral_eNorm _

/-- The real form of the bound: `‖𝓜f(s)‖ ≤ ∫₀^∞ x^{Re s-1} ‖f(x)‖ dx`; both sides are `0` off
`X_{Re s}`. GAPS 6.1, Synopsis 6.1. -/
theorem norm_mellin_le_integral (f : ℝ → E) (s : ℂ) :
    ‖mellin f s‖ ≤ ∫ x in Ioi 0, x ^ (s.re - 1) * ‖f x‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  simp only [norm_smul, norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re]

/-- On `(0, ∞)`, `x^{σ-1} ≤ x^{a-1} + x^{b-1}` for `a ≤ σ ≤ b`. GAPS 6.1, Synopsis 6.1. -/
theorem rpow_sub_one_le_add {a b σ x : ℝ} (hx : 0 < x) (ha : a ≤ σ) (hb : σ ≤ b) :
    x ^ (σ - 1) ≤ x ^ (a - 1) + x ^ (b - 1) := by
  rcases le_total 1 x with h1 | h1
  · exact le_add_of_nonneg_of_le (by positivity)
      (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge hx h1 (by linarith))
      (by positivity)

/-- Convexity of the set of convergence: if `f ∈ X_{Re a} ∩ X_{Re b}` and `Re a ≤ Re s ≤ Re b`, then
`f ∈ X_{Re s}` (BBMS, Remark 6.2, p. 125). GAPS 6.1, Synopsis 6.1. -/
theorem mellinConvergent_of_re_le_of_le_re {f : ℝ → E} {a b s : ℂ} (ha : MellinConvergent f a)
    (hb : MellinConvergent f b) (has : a.re ≤ s.re) (hsb : s.re ≤ b.re) :
    MellinConvergent f s := by
  refine Integrable.mono' (ha.norm.add hb.norm) (aestronglyMeasurable_cpow_smul
    (aestronglyMeasurable_of_mellinConvergent ha) s) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simp only [Pi.add_apply, norm_smul, norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re]
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (rpow_sub_one_le_add hx has hsb) (norm_nonneg _)

/-- Absolute convergence of the Mellin transform depends only on `Re s`. GAPS 6.3,
Synopsis 6.3. -/
theorem mellinConvergent_of_re_eq {f : ℝ → E} {s t : ℂ} (hf : MellinConvergent f s)
    (hst : t.re = s.re) : MellinConvergent f t :=
  mellinConvergent_of_re_le_of_le_re hf hf hst.ge hst.le

omit [NormedSpace ℂ E] in
/-- The strip `a < Re s < b` is open. GAPS 6.3, Synopsis 6.3. -/
theorem isOpen_re_mem_Ioo (a b : ℝ) : IsOpen {s : ℂ | s.re ∈ Ioo a b} :=
  isOpen_Ioo.preimage continuous_re

omit [NormedSpace ℂ E] in
/-- The logarithmic-coordinate isometry `X_c → L¹(ℝ)`, `f ↦ e^{-cu} f(e^{-u})`: `∫_ℝ e^{-cu}
‖f(e^{-u})‖ du = ∫₀^∞ x^{c-1} ‖f(x)‖ dx` (PK, (3.1.2), p. 80). Both sides are Bochner integrals and
the identity holds without hypotheses (both are `0` off `X_c`). GAPS 6.1, Synopsis 6.1. -/
theorem integral_exp_mul_norm_comp_exp_neg (c : ℝ) (f : ℝ → E) :
    ∫ u : ℝ, Real.exp (-c * u) * ‖f (Real.exp (-u))‖ = ∫ x in Ioi 0, x ^ (c - 1) * ‖f x‖ := by
  have h := TauCeti.mellin_eq_integral_exp_smul (fun x => (‖f x‖ : ℂ)) c
  have hl : mellin (fun x => (‖f x‖ : ℂ)) c = ((∫ x in Ioi 0, x ^ (c - 1) * ‖f x‖ : ℝ) : ℂ) := by
    rw [mellin, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [smul_eq_mul, ← ofReal_one, ← ofReal_sub, ← ofReal_cpow hx.le]
    push_cast
    rfl
  have hr : (∫ u : ℝ, cexp (-(c : ℂ) * u) • (‖f (Real.exp (-u))‖ : ℂ)) =
      ((∫ u : ℝ, Real.exp (-c * u) * ‖f (Real.exp (-u))‖ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1
    ext u
    push_cast
    rfl
  rw [hl, hr] at h
  exact_mod_cast h.symm

end SFIT.Mellin
