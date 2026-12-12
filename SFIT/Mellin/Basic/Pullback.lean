/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Mellin.Basic.L2
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Fourier.FourierTransform
import SFIT.Mellin.Basic.WeightedNorm
import Mathlib.Analysis.MellinInversion
import TauCeti.Analysis.MellinTransform.Basic

/-!
# The logarithmic pullback of a Mellin integrand

For real `u` set `x = e^{-u}`. The logarithmic pullback `u ↦ e^{-cu} f(e^{-u})` converts
Mellin convergence at the real abscissa `c` into ordinary integrability on `ℝ`, by TauCeti's
substitution theorem `TauCeti.mellinConvergent_iff_integrable_exp_smul`. The weighted square
integral on `(0, ∞)` becomes the unweighted one, and `mellin_eq_fourier_mellinPullback`
identifies the Mellin transform at `c + iτ` with the Fourier transform at `τ/(2π)`. Functions
take values in a complex normed space `E`.

GAPS 6.10, Synopsis 6.10.

## Main results

* `SFIT.Mellin.mellinPullback`: the pullback `u ↦ e^{-cu} f(e^{-u})`.
* `SFIT.Mellin.mellinConvergent_iff_integrable_mellinPullback`: `f ∈ X_c` iff the pullback is
  integrable.
* `SFIT.Mellin.integral_norm_sq_mellinPullback`: the weighted square integral as an unweighted
  one.
* `SFIT.Mellin.memLp_mellinPullback`: `f ∈ X_c ∩ X²_c` gives a pullback in `L²(ℝ)`.
* `SFIT.Mellin.mellin_eq_fourier_mellinPullback`: the Mellin transform on a vertical line as a
  Fourier transform.
-/

public section

open Set MeasureTheory Complex
open scoped FourierTransform

namespace SFIT.Mellin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The logarithmic pullback `u ↦ e^{-c u} f(e^{-u})` of a function on `(0, ∞)`. On the line
`Re s = c` the Mellin transform is the Fourier transform of this function. GAPS 6.10,
Synopsis 6.10. -/
@[expose]
noncomputable def mellinPullback (c : ℝ) (f : ℝ → E) (u : ℝ) : E :=
  Real.exp (-c * u) • f (Real.exp (-u))

/-- The logarithmic substitution samples `f` at positive arguments with weight `e^{-cu}`.
GAPS 6.10, Synopsis 6.10. -/
theorem mellinPullback_apply (c : ℝ) (f : ℝ → E) (u : ℝ) :
    mellinPullback c f u = Real.exp (-c * u) • f (Real.exp (-u)) :=
  rfl

/-- Absolute convergence of the Mellin transform at the real point `c` is integrability of the
logarithmic pullback. GAPS 6.10, Synopsis 6.10; from TauCeti's
`TauCeti.mellinConvergent_iff_integrable_exp_smul`. -/
theorem mellinConvergent_iff_integrable_mellinPullback {f : ℝ → E} {c : ℝ} :
    MellinConvergent f c ↔ Integrable (mellinPullback c f) := by
  rw [TauCeti.mellinConvergent_iff_integrable_exp_smul f c]
  refine integrable_congr (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [mellinPullback, ← Complex.coe_smul, Complex.ofReal_exp]
  congr 2
  push_cast
  ring

/-- Elimination form: the logarithmic pullback of `f ∈ X_c` is integrable. GAPS 6.10,
Synopsis 6.10. -/
theorem integrable_mellinPullback {f : ℝ → E} {c : ℝ} (hf : MellinConvergent f c) :
    Integrable (mellinPullback c f) :=
  mellinConvergent_iff_integrable_mellinPullback.1 hf

/-- Squared norm of the logarithmic pullback. GAPS 6.10, Synopsis 6.10. -/
theorem norm_sq_mellinPullback (c : ℝ) (f : ℝ → E) (u : ℝ) :
    ‖mellinPullback c f u‖ ^ 2 =
      Real.exp (-(2 * c) * u) * ‖f (Real.exp (-u))‖ ^ 2 := by
  rw [mellinPullback, RCLike.real_smul_eq_coe_smul (K := ℂ), norm_smul, RCLike.norm_ofReal,
    abs_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.rpow_natCast, ← Real.exp_mul]
  ring_nf

/-- The substitution `x = e^{-u}` identifies the weighted square integral on `(0, ∞)` with the
square integral of the logarithmic pullback. Both sides are `0` when the integrand is not
integrable. GAPS 6.10, Synopsis 6.10. -/
theorem integral_norm_sq_mellinPullback (c : ℝ) (f : ℝ → E) :
    ∫ u : ℝ, ‖mellinPullback c f u‖ ^ 2 =
      ∫ x in Ioi 0, ‖f x‖ ^ 2 * x ^ (2 * c - 1) := by
  calc
    ∫ u, ‖mellinPullback c f u‖ ^ 2
        = ∫ u, Real.exp (-(2 * c) * u) * |‖f (Real.exp (-u))‖ ^ 2| := by
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only []
      rw [norm_sq_mellinPullback, abs_of_nonneg (sq_nonneg _)]
    _ = ∫ x in Ioi 0, x ^ (2 * c - 1) * |‖f x‖ ^ 2| :=
      integral_exp_mul_norm_comp_exp_neg (2 * c) fun x ↦ ‖f x‖ ^ 2
    _ = ∫ x in Ioi 0, ‖f x‖ ^ 2 * x ^ (2 * c - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
      rw [abs_of_nonneg (sq_nonneg _), mul_comm]

omit [NormedSpace ℂ E] in
/-- Square integrability on `X²_c` is integrability of `x ↦ ‖f x‖² x^{2c-1}` on `(0, ∞)`.
GAPS 6.10, Synopsis 6.10. -/
theorem integrableOn_norm_sq_of_memLp {f : ℝ → E} {c : ℝ}
    (hf₂ : MemLp f 2 (mellinL2Measure c)) :
    IntegrableOn (fun x ↦ ‖f x‖ ^ 2 * x ^ (2 * c - 1)) (Ioi 0) := by
  have hpow := hf₂.integrable_norm_pow two_ne_zero
  rw [mellinL2Measure_def, integrable_withDensity_iff_integrable_smul'
    (measurable_mellinL2Weight c) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hpow
  rw [IntegrableOn]
  refine hpow.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [smul_eq_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hx.le _), mul_comm]

/-- If `‖f x‖² x^{2c-1}` is integrable on `(0, ∞)`, then the squared norm of the logarithmic
pullback is integrable on `ℝ`. GAPS 6.10, Synopsis 6.10. -/
theorem integrable_norm_sq_mellinPullback {f : ℝ → E} {c : ℝ}
    (h : IntegrableOn (fun x ↦ ‖f x‖ ^ 2 * x ^ (2 * c - 1)) (Ioi 0)) :
    Integrable (fun u ↦ ‖mellinPullback c f u‖ ^ 2) := by
  let φ : ℝ → ℂ := fun x ↦ Complex.ofReal (‖f x‖ ^ 2)
  have hcoe : IntegrableOn
      (fun x ↦ Complex.ofReal (‖f x‖ ^ 2 * x ^ (2 * c - 1))) (Ioi 0) := h.ofReal
  have hmel : MellinConvergent φ (2 * c) := by
    rw [MellinConvergent]
    refine hcoe.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    dsimp
    have hexp : (2 * (c : ℂ) - 1) = ((2 * c - 1 : ℝ) : ℂ) := by
      push_cast
      ring
    dsimp only [φ]
    rw [ofReal_mul, mul_comm, ofReal_cpow hx.le, hexp]
  have hint := (TauCeti.mellinConvergent_iff_integrable_exp_smul φ (2 * c)).1 hmel
  have hint' : Integrable (fun u ↦ Complex.ofReal (‖mellinPullback c f u‖ ^ 2)) := by
    refine hint.congr (ae_of_all _ fun u ↦ ?_)
    dsimp
    rw [norm_sq_mellinPullback, ofReal_mul, ofReal_exp]
    refine congrArg (fun z : ℂ ↦ z * Complex.ofReal (‖f (Real.exp (-u))‖ ^ 2)) ?_
    refine congrArg cexp ?_
    push_cast
    ring
  refine hint'.re.congr (ae_of_all _ fun u ↦ ?_)
  dsimp only []
  exact RCLike.ofReal_re _

/-- `e^{-c u} f(e^{-u})` lies in `L²(ℝ)` when `f ∈ X_c ∩ X²_c`. GAPS 6.10, Synopsis 6.10. -/
theorem memLp_mellinPullback {f : ℝ → E} {c : ℝ} (hf : MellinConvergent f c)
    (hf₂ : MemLp f 2 (mellinL2Measure c)) : MemLp (mellinPullback c f) 2 := by
  have hmeas := (integrable_mellinPullback hf).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hmeas two_ne_zero ENNReal.ofNat_ne_top]
  simpa [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
    integrable_norm_sq_mellinPullback (integrableOn_norm_sq_of_memLp hf₂)

/-- On the line `Re s = c`, `𝓜f(c + iτ)` is the Fourier integral of the logarithmic pullback
at frequency `τ / (2π)`. GAPS 6.10, Synopsis 6.10. -/
theorem mellin_eq_fourier_mellinPullback (f : ℝ → E) (c τ : ℝ) :
    mellin f (c + τ * I) = 𝓕 (mellinPullback c f) (τ / (2 * Real.pi)) := by
  rw [mellin_eq_fourier]
  have hre : ((c : ℂ) + τ * I).re = c := by simp [add_re, ofReal_re, ofReal_im]
  have him : ((c : ℂ) + τ * I).im = τ := by simp [add_im, ofReal_im, ofReal_re]
  rw [hre, him]
  rfl

end SFIT.Mellin
