/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.FractionalIntegral.RiemannLiouville

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Linearity, uniqueness and injectivity of Riemann–Liouville integrals

## Main results

* `riemannLiouvilleIntegral_sub_ae`, `riemannLiouvilleIntegral_add_ae`: additivity of `I^α_{a+}`
  almost everywhere on `(a, b)` for integrable data (linearity in scalars is
  `riemannLiouvilleIntegral_smul` in the foundational layer).
* `integrableOn_sub_cpow`: `(x - a) ^ (β - 1)` is integrable on `(a, b)` for `0 < re β`.
* `ae_eq_zero_of_riemannLiouvilleIntegral_one`: if `∫_a^x u = 0` for almost every `x ∈ (a, b)`,
  then `u = 0` almost everywhere on `(a, b)`.
* `ae_eq_riemannLiouvilleDeriv_of_riemannLiouvilleIntegral_ae_eq`: uniqueness for the equation
  `I^α_{a+} f = φ`, a solution is `f = D^α_{a+} φ` almost everywhere (GAPS entry 13.6(i)).
* `ae_eq_zero_of_riemannLiouvilleIntegral`: `I^β_{a+}` is injective on `L¹(a, b)` for every
  `0 < re β`.

Uniqueness and injectivity follow from the left inverse
`riemannLiouvilleDeriv_riemannLiouvilleIntegral`. An earlier argument for orders in `(0, 1)`
followed lean-CKMA's `CKMA/Analysis/IntegralEquation/FractionalIntegral.lean`.

GAPS 13.6, Synopsis 13.6 and 13.7; Rubin, Theorem 2.5, p. 38.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace SFIT.FractionalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### Linearity -/

/-- `I^α_{a+} (f - g) = I^α_{a+} f - I^α_{a+} g` almost everywhere on `(a, b)`, for `0 < re α`
and `f`, `g` integrable on `(a, b)`. GAPS and Synopsis 13.6. -/
theorem riemannLiouvilleIntegral_sub_ae {α : ℂ} (hα : 0 < α.re) {a b : ℝ} {f g : ℝ → E}
    (hf : IntegrableOn f (Ioo a b)) (hg : IntegrableOn g (Ioo a b)) :
    riemannLiouvilleIntegral α a (f - g) =ᵐ[volume.restrict (Ioo a b)]
      riemannLiouvilleIntegral α a f - riemannLiouvilleIntegral α a g := by
  filter_upwards [ae_integrableOn_riemannLiouvilleIntegrand hα hf,
    ae_integrableOn_riemannLiouvilleIntegrand hα hg,
    ae_restrict_mem measurableSet_Ioo] with x h1 h2 hx
  simp only [riemannLiouvilleIntegral_def, Pi.sub_apply, smul_sub]
  rw [intervalIntegral.integral_sub
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).mpr h1)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).mpr h2), smul_sub]

/-- `I^α_{a+} (f + g) = I^α_{a+} f + I^α_{a+} g` almost everywhere on `(a, b)`, for `0 < re α`
and `f`, `g` integrable on `(a, b)`. GAPS and Synopsis 13.6. -/
theorem riemannLiouvilleIntegral_add_ae {α : ℂ} (hα : 0 < α.re) {a b : ℝ} {f g : ℝ → E}
    (hf : IntegrableOn f (Ioo a b)) (hg : IntegrableOn g (Ioo a b)) :
    riemannLiouvilleIntegral α a (f + g) =ᵐ[volume.restrict (Ioo a b)]
      riemannLiouvilleIntegral α a f + riemannLiouvilleIntegral α a g := by
  filter_upwards [ae_integrableOn_riemannLiouvilleIntegrand hα hf,
    ae_integrableOn_riemannLiouvilleIntegrand hα hg,
    ae_restrict_mem measurableSet_Ioo] with x h1 h2 hx
  simp only [riemannLiouvilleIntegral_def, Pi.add_apply, smul_add]
  rw [intervalIntegral.integral_add
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).mpr h1)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).mpr h2), smul_add]

/-- The power `(x - a) ^ (β - 1)` is integrable on `(a, b)` for `0 < re β`.
GAPS and Synopsis 13.6. -/
theorem integrableOn_sub_cpow {β : ℂ} (hβ : 0 < β.re) (a b : ℝ) :
    IntegrableOn (fun x : ℝ ↦ ((x - a : ℝ) : ℂ) ^ (β - 1)) (Ioo a b) := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty (not_lt.mpr hba)]
  have h := (intervalIntegral.intervalIntegrable_cpow' (r := β - 1) (a := 0) (b := b - a)
    (by rw [Complex.sub_re, Complex.one_re]; linarith)).comp_sub_right a
  simp only [zero_add, sub_add_cancel] at h
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp h

variable [CompleteSpace E]

/-! ### Uniqueness and injectivity -/

/-- Uniqueness for the equation `I^α_{a+} f = φ`: if `f` is integrable on `(a, b)`, `0 < re α`
and `I^α_{a+} f = φ` almost everywhere on `(a, b)`, then `f = D^α_{a+} φ` almost everywhere on
`(a, b)`; in particular the integrable solution is unique. GAPS 13.6(i), Synopsis 13.6; Rubin,
Theorem 2.5, p. 38. -/
theorem ae_eq_riemannLiouvilleDeriv_of_riemannLiouvilleIntegral_ae_eq {α : ℂ}
    (hα : 0 < α.re) {a b : ℝ} {f φ : ℝ → E} (hf : IntegrableOn f (Ioo a b))
    (heq : riemannLiouvilleIntegral α a f =ᵐ[volume.restrict (Ioo a b)] φ) :
    f =ᵐ[volume.restrict (Ioo a b)] riemannLiouvilleDeriv α a φ := by
  filter_upwards [(riemannLiouvilleDeriv_riemannLiouvilleIntegral hα hf).symm,
    ae_restrict_mem measurableSet_Ioo] with x hx hxI
  rw [hx, riemannLiouvilleDeriv_congr_ae heq hxI]

/-- If the primitive `x ↦ ∫ y in a..x, u y` of a function integrable on `(a, b)` vanishes almost
everywhere on `(a, b)`, then `u = 0` almost everywhere on `(a, b)`. GAPS 13.6, Synopsis 13.6. -/
theorem ae_eq_zero_of_riemannLiouvilleIntegral_one {a b : ℝ} {u : ℝ → E}
    (hu : IntegrableOn u (Ioo a b))
    (hz : riemannLiouvilleIntegral 1 a u =ᵐ[volume.restrict (Ioo a b)] 0) :
    u =ᵐ[volume.restrict (Ioo a b)] 0 := by
  have h := ae_eq_riemannLiouvilleDeriv_of_riemannLiouvilleIntegral_ae_eq (by simp) hu hz
  simpa using h

/-- Injectivity of `I^β_{a+}` on `L¹(a, b)` for `0 < re β`: if `I^β_{a+} u = 0` almost
everywhere on `(a, b)`, then `u = 0` almost everywhere on `(a, b)`. GAPS 13.6,
Synopsis 13.6; Rubin, Theorem 2.5, p. 38. -/
theorem ae_eq_zero_of_riemannLiouvilleIntegral {β : ℂ} (hβ : 0 < β.re) {a b : ℝ} {u : ℝ → E}
    (hu : IntegrableOn u (Ioo a b))
    (hz : riemannLiouvilleIntegral β a u =ᵐ[volume.restrict (Ioo a b)] 0) :
    u =ᵐ[volume.restrict (Ioo a b)] 0 := by
  simpa using ae_eq_riemannLiouvilleDeriv_of_riemannLiouvilleIntegral_ae_eq hβ hu hz

end SFIT.FractionalIntegral
