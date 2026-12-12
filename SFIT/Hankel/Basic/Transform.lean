/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.MellinTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The Hankel transform: definitions

The Hankel transform of order `ν` with the weight `r dr` (synopsis 10.1; Sneddon §5-2, p. 299),
`𝓗_ν f(k) = ∫₀^∞ f(r) J_ν(kr) r dr`, its finite version on `(0, a)` (synopsis 10.15), and the
measure `r dr` on `(0, ∞)` (synopsis 10.3–10.4).

## Main definitions

* `SFIT.Hankel.hankelTransform ν f k`: the Bochner integral `∫_{(0,∞)} (r J_ν(kr)) • f r dr`.
* `SFIT.Hankel.finiteHankelTransform ν a f k`: the interval integral `∫₀^a (r J_ν(kr)) • f r dr`.
* `SFIT.Hankel.radialMeasure`: the measure `r dr` on `(0, ∞)`.

## Main results

* `SFIT.Hankel.hankelTransform_eq_mellin`: the Hankel transform is the Mellin transform at
  `s = 2` of `r ↦ J_ν(kr) • f r` (GAPS 10.8(c); synopsis 10.13).
* `SFIT.Hankel.hankelTransform_comp_mul_left`: the scaling rule
  `𝓗_ν[f(a·)](k) = a⁻² 𝓗_ν f(k/a)` (GAPS 10.5(i); synopsis 10.5; Sneddon (5-2-1), p. 299).
* `SFIT.Hankel.finiteHankelTransform_eq_hankelTransform_indicator`: the finite transform is the
  transform of the truncation.
* `SFIT.Hankel.integral_radialMeasure`: integrals for `r dr` as weighted Lebesgue integrals.

The kernel is Mathlib's `Complex.besselJ` with its principal branch, so the transform is defined
for every complex order `ν`; at `k ≤ 0` the argument `k r` leaves the slit plane and the value
there is not used by any theorem.
-/

public section

open Complex MeasureTheory Set Filter
open scoped Real ENNReal

noncomputable section

namespace SFIT.Hankel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The **Hankel transform** of order `ν` (synopsis 10.1; Sneddon §5-2, p. 299):
`𝓗_ν f(k) = ∫₀^∞ f(r) J_ν(kr) r dr`, for `f` with values in a complex normed space. It is a
Bochner integral, with the junk value `0` where the integrand `r ↦ (r J_ν(kr)) • f r` is not
integrable on `(0, ∞)`; every theorem assumes integrability (see
`integrableOn_hankelTransform_integrand` for the condition `r^{1/2} f ∈ L¹`) or treats the
conditionally convergent integral as a limit of truncations. GAPS 10.1. -/
@[expose]
def hankelTransform (ν : ℂ) (f : ℝ → E) (k : ℝ) : E :=
  ∫ r in Ioi (0 : ℝ), ((r : ℂ) * besselJ ν (k * r)) • f r

/-- The Hankel kernel acts by scalar multiplication with the weight `r dr`.
GAPS 10.1, Synopsis 10.1. -/
theorem hankelTransform_def (ν : ℂ) (f : ℝ → E) (k : ℝ) :
    hankelTransform ν f k = ∫ r in Ioi (0 : ℝ), ((r : ℂ) * besselJ ν (k * r)) • f r :=
  rfl

/-- For scalar functions the Hankel transform is `∫₀^∞ f(r) J_ν(kr) r dr`. GAPS 10.1, Synopsis 10.1.
-/
theorem hankelTransform_complex (ν : ℂ) (f : ℝ → ℂ) (k : ℝ) :
    hankelTransform ν f k = ∫ r in Ioi (0 : ℝ), f r * besselJ ν (k * r) * r := by
  rw [hankelTransform_def]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [smul_eq_mul]
  ring

/-- The zero function has zero Hankel transform.
GAPS 10.1, Synopsis 10.1. -/
@[simp]
theorem hankelTransform_zero (ν : ℂ) (k : ℝ) : hankelTransform ν (0 : ℝ → E) k = 0 := by
  simp [hankelTransform_def]

/-- Constant complex scalars factor out of the Hankel transform.
GAPS 10.1, Synopsis 10.1. -/
theorem hankelTransform_smul (ν c : ℂ) (f : ℝ → E) (k : ℝ) :
    hankelTransform ν (c • f) k = c • hankelTransform ν f k := by
  rw [hankelTransform_def, hankelTransform_def, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [Pi.smul_apply]
  rw [smul_comm]

/-- Negating a function negates its Hankel transform.
GAPS 10.1, Synopsis 10.1. -/
theorem hankelTransform_neg (ν : ℂ) (f : ℝ → E) (k : ℝ) :
    hankelTransform ν (-f) k = -hankelTransform ν f k := by
  simp only [hankelTransform_def, Pi.neg_apply, smul_neg, integral_neg]

/-- Additivity of the Hankel transform for integrands that are integrable on `(0, ∞)`. GAPS 10.1,
Synopsis 10.1. -/
theorem hankelTransform_add (ν : ℂ) {f g : ℝ → E} {k : ℝ}
    (hf : IntegrableOn (fun r : ℝ => ((r : ℂ) * besselJ ν (k * r)) • f r) (Ioi 0))
    (hg : IntegrableOn (fun r : ℝ => ((r : ℂ) * besselJ ν (k * r)) • g r) (Ioi 0)) :
    hankelTransform ν (f + g) k = hankelTransform ν f k + hankelTransform ν g k := by
  simp only [hankelTransform_def, Pi.add_apply, smul_add]
  exact integral_add hf hg

/-- Subtractivity of the Hankel transform for integrands that are integrable on `(0, ∞)`. GAPS 10.1,
Synopsis 10.1. -/
theorem hankelTransform_sub (ν : ℂ) {f g : ℝ → E} {k : ℝ}
    (hf : IntegrableOn (fun r : ℝ => ((r : ℂ) * besselJ ν (k * r)) • f r) (Ioi 0))
    (hg : IntegrableOn (fun r : ℝ => ((r : ℂ) * besselJ ν (k * r)) • g r) (Ioi 0)) :
    hankelTransform ν (f - g) k = hankelTransform ν f k - hankelTransform ν g k := by
  simp only [hankelTransform_def, Pi.sub_apply, smul_sub]
  exact integral_sub hf hg

/-- The Hankel transform only depends on the values of `f` on `(0, ∞)`. GAPS 10.1, Synopsis 10.1. -/
theorem hankelTransform_congr (ν : ℂ) {f g : ℝ → E} (h : EqOn f g (Ioi 0)) (k : ℝ) :
    hankelTransform ν f k = hankelTransform ν g k :=
  setIntegral_congr_fun measurableSet_Ioi fun r hr => by rw [h hr]

/-- **Mellin form of the Hankel transform**: `𝓗_ν f(k) = 𝓜[r ↦ J_ν(kr) • f r](2)`. GAPS 10.8(c),
Synopsis 10.13; Sneddon (5-5-13), p. 315. -/
theorem hankelTransform_eq_mellin (ν : ℂ) (f : ℝ → E) (k : ℝ) :
    hankelTransform ν f k = mellin (fun r => besselJ ν (k * r) • f r) 2 := by
  rw [hankelTransform_def, mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  rw [smul_smul, show (2 : ℂ) - 1 = 1 by norm_num, cpow_one]

/-- **Scaling rule**: for `a > 0`, `𝓗_ν[f(a·)](k) = a⁻² 𝓗_ν f(k/a)`. No integrability is needed:
both sides are junk together. GAPS 10.5(i), Synopsis 10.5; Sneddon (5-2-1), p. 299. -/
theorem hankelTransform_comp_mul_left (ν : ℂ) (f : ℝ → E) {a : ℝ} (ha : 0 < a) (k : ℝ) :
    hankelTransform ν (fun r => f (a * r)) k = (a ^ 2)⁻¹ • hankelTransform ν f (k / a) := by
  set g : ℝ → E := fun x => (((x / a : ℝ) : ℂ) * besselJ ν (k * (x / a : ℝ))) • f x
  have h1 : hankelTransform ν (fun r => f (a * r)) k = ∫ r in Ioi (0 : ℝ), g (a * r) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    simp only [g, mul_div_cancel_left₀ r ha.ne']
  have h2 : ∫ x in Ioi (0 : ℝ), g x = a⁻¹ • hankelTransform ν f (k / a) := by
    rw [hankelTransform_def, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [g]
    rw [← Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    ring_nf
  rw [h1, integral_comp_mul_left_Ioi g 0 ha, mul_zero, h2, smul_smul, sq, mul_inv]

/-- The **finite Hankel transform** of order `ν` on `(0, a)` (synopsis 10.15; Sneddon (8-4-7),
p. 446): `𝓗_{ν,a} f(k) = ∫₀^a f(r) J_ν(kr) r dr`, an interval integral, with the junk value `0`
where the integrand is not interval integrable. The zeros `k_i = j_{ν,i}/a` enter the theorems
through hypotheses, not through a chosen enumeration. GAPS 10.15. -/
@[expose]
def finiteHankelTransform (ν : ℂ) (a : ℝ) (f : ℝ → E) (k : ℝ) : E :=
  ∫ r in (0 : ℝ)..a, ((r : ℂ) * besselJ ν (k * r)) • f r

/-- The finite transform integrates the Hankel kernel up to radius `a`.
GAPS 10.15, Synopsis 10.15. -/
theorem finiteHankelTransform_def (ν : ℂ) (a : ℝ) (f : ℝ → E) (k : ℝ) :
    finiteHankelTransform ν a f k = ∫ r in (0 : ℝ)..a, ((r : ℂ) * besselJ ν (k * r)) • f r :=
  rfl

/-- For `a ≥ 0` the finite Hankel transform is the Hankel transform of the truncation of `f` to
`(0, a]`. GAPS 10.15, Synopsis 10.15. -/
theorem finiteHankelTransform_eq_hankelTransform_indicator (ν : ℂ) {a : ℝ} (ha : 0 ≤ a)
    (f : ℝ → E) (k : ℝ) :
    finiteHankelTransform ν a f k = hankelTransform ν ((Ioc 0 a).indicator f) k := by
  rw [finiteHankelTransform_def, hankelTransform_def, intervalIntegral.integral_of_le ha,
    ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
  congr 1
  funext r
  by_cases hr : r ∈ Ioc 0 a
  · simp [hr, mem_Ioi.mpr hr.1]
  · by_cases hr0 : r ∈ Ioi (0 : ℝ)
    · simp [hr, hr0]
    · simp [hr, hr0]

/-- The measure `r dr` on `(0, ∞)`, the measure of the `L²` theory of the Hankel transform
(synopsis 10.3–10.4) and of the Kontorovich–Lebedev transform (synopsis 11.5). GAPS 10.3. -/
@[expose]
def radialMeasure : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun r => ENNReal.ofReal r

/-- The radial measure has density `r` on the positive half-line.
GAPS 10.3, Synopsis 10.3–10.4. -/
theorem radialMeasure_def :
    radialMeasure = (volume.restrict (Ioi 0)).withDensity fun r => ENNReal.ofReal r :=
  rfl

/-- Integrals for the measure `r dr` are weighted Lebesgue integrals over `(0, ∞)`. GAPS 10.3,
Synopsis 10.3. -/
theorem integral_radialMeasure (g : ℝ → E) :
    ∫ r, g r ∂radialMeasure = ∫ r in Ioi (0 : ℝ), r • g r := by
  rw [radialMeasure_def, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [ENNReal.toReal_ofReal (le_of_lt hr)]

end SFIT.Hankel
