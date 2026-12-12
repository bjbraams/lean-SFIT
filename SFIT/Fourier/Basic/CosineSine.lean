/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import DLMF.AlgebraicAnalytic.Transforms.Basic
public import Mathlib.Basic.Real.Sign
import DLMFMathlib.MeasureTheory.Integral.HalfLine
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The Fourier cosine and sine transforms

For `f : (0, ∞) → E` this file defines the Fourier cosine and sine transforms in the
normalization of the synopsis,
`𝓕_c f(ξ) = 2 ∫₀^∞ cos(2πxξ) f(x) dx` and `𝓕_s f(ξ) = 2 ∫₀^∞ sin(2πxξ) f(x) dx`,
under which both transforms are their own inverses, together with the even and odd extensions
of a function on the half-line. The bridges `𝓕_c f = 𝓕 (evenExtension f)` and
`𝓕_s f = i • 𝓕 (oddExtension f)` to Mathlib's Fourier transform hold for `f` integrable on
`(0, ∞)`; the bridges to lean-DLMF's transforms
`DLMF.AlgebraicAnalytic.fourierCosTransform` and `fourierSinTransform` (normalization
`√(2/π) ∫₀^∞ f(t) cos(xt) dt`, DLMF 1.14.9–1.14.10) hold without hypotheses.

Synopsis items 2.12–2.15; `GAPS.md` section 2, "Definitions needed", and entries 2.12, 2.13.
Debnath–Bhatta, *Integral Transforms and Their Applications*, (2.13.1)–(2.13.4), p. 98, use
the normalization `√(2/π) ∫₀^∞ f(x) cos kx dx`, which equals `(2π)^{-1/2} 𝓕_c f(k/2π)`.

The lemmas `MeasureTheory.integral_eq_integral_Ioi_add_neg` and
`MeasureTheory.integral_comp_abs_eq_two_smul` are imported from lean-DLMF
(`DLMFMathlib.MeasureTheory.Integral.HalfLine`).

## Main definitions and results

* `SFIT.Fourier.evenExtension`, `SFIT.Fourier.oddExtension`: `f |x|` and `sign x • f |x|`.
* `SFIT.Fourier.fourierCos`, `SFIT.Fourier.fourierSin`: the cosine and sine transforms.
* `SFIT.Fourier.fourierCos_eq_fourier_evenExtension`,
  `SFIT.Fourier.fourierSin_eq_I_smul_fourier_oddExtension`: bridges to `𝓕`.
* `SFIT.Fourier.fourierCos_eq_fourierCosTransform`,
  `SFIT.Fourier.fourierSin_eq_fourierSinTransform`: bridges to lean-DLMF.
* `SFIT.Fourier.sqrt_two_mul_pi_mul_sqrt_two_div_pi`: the constant `√(2π) √(2/π) = 2` of the
  bridges.
* `SFIT.Fourier.fourierCos_comp_mul`, `SFIT.Fourier.fourierSin_comp_mul`: the dilation rules
  (Synopsis 2.13).
-/

public noncomputable section

open MeasureTheory Set Filter Topology
open scoped FourierTransform Real

namespace SFIT.Fourier

/-! ### Even and odd extensions -/

section Extension

variable {E : Type*}

/-- The even extension `x ↦ f |x|` of a function on the half-line `(0, ∞)` to `ℝ`. Only the
values of `f` on `[0, ∞)` matter, and only those on `(0, ∞)` up to a null set.
GAPS and Synopsis 2.12. -/
@[expose]
def evenExtension (f : ℝ → E) : ℝ → E := fun x => f |x|

/-- Evaluate the even extension by folding the line onto the nonnegative half-line.
Synopsis 2.12, GAPS.md entry 2.12. Debnath–Bhatta, (2.13.1)–(2.13.4), p. 98. -/
@[simp]
theorem evenExtension_apply (f : ℝ → E) (x : ℝ) : evenExtension f x = f |x| :=
  rfl

/-- The even extension preserves all values on the closed positive half-line.
Synopsis 2.12, GAPS.md entry 2.12. Debnath–Bhatta, (2.13.1)–(2.13.4), p. 98. -/
theorem evenExtension_of_nonneg (f : ℝ → E) {x : ℝ} (hx : 0 ≤ x) : evenExtension f x = f x := by
  rw [evenExtension_apply, abs_of_nonneg hx]

/-- Reflection fixes the even extension.
Synopsis 2.12, GAPS.md entry 2.12. Debnath–Bhatta, (2.13.1)–(2.13.4), p. 98. -/
theorem evenExtension_neg (f : ℝ → E) (x : ℝ) : evenExtension f (-x) = evenExtension f x := by
  simp only [evenExtension_apply, abs_neg]

/-- The even extension of a function integrable on `(0, ∞)` is integrable on `ℝ`.
GAPS and Synopsis 2.12. -/
theorem integrable_evenExtension [NormedAddCommGroup E] {f : ℝ → E}
    (hf : IntegrableOn f (Ioi 0)) : Integrable (evenExtension f) :=
  TauCeti.MeasureTheory.integrable_comp_abs hf

/-- The even extension is integrable on `ℝ` iff `f` is integrable on `(0, ∞)`.
GAPS and Synopsis 2.12. -/
theorem integrable_evenExtension_iff [NormedAddCommGroup E] {f : ℝ → E} :
    Integrable (evenExtension f) ↔ IntegrableOn f (Ioi 0) :=
  ⟨fun h => h.integrableOn.congr_fun (fun _ hx => evenExtension_of_nonneg f (le_of_lt hx))
    measurableSet_Ioi, integrable_evenExtension⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The odd extension `x ↦ sign x • f |x|` of a function on the half-line `(0, ∞)` to `ℝ`. Its
value at `0` is `0`; only the values of `f` on `(0, ∞)` matter. GAPS and Synopsis 2.12. -/
@[expose]
def oddExtension (f : ℝ → E) : ℝ → E := fun x => Real.sign x • f |x|

/-- Evaluate the odd extension using the sign of the argument.
Synopsis 2.12, GAPS.md entry 2.12. Debnath–Bhatta, (2.13.1)–(2.13.4), p. 98. -/
@[simp]
theorem oddExtension_apply (f : ℝ → E) (x : ℝ) : oddExtension f x = Real.sign x • f |x| :=
  rfl

/-- The odd extension preserves values at strictly positive arguments.
Synopsis 2.12, GAPS.md entry 2.12. Debnath–Bhatta, (2.13.1)–(2.13.4), p. 98. -/
theorem oddExtension_of_pos (f : ℝ → E) {x : ℝ} (hx : 0 < x) : oddExtension f x = f x := by
  rw [oddExtension_apply, Real.sign_of_pos hx, abs_of_pos hx, one_smul]

/-- At negative arguments the odd extension negates the reflected value.
Synopsis 2.12, GAPS.md entry 2.12. Debnath–Bhatta, (2.13.1)–(2.13.4), p. 98. -/
theorem oddExtension_of_neg (f : ℝ → E) {x : ℝ} (hx : x < 0) :
    oddExtension f x = -f (-x) := by
  rw [oddExtension_apply, Real.sign_of_neg hx, abs_of_neg hx, neg_one_smul]

/-- The odd extension vanishes at zero regardless of the initial value.
Synopsis 2.12, GAPS.md entry 2.12. Debnath–Bhatta, (2.13.1)–(2.13.4), p. 98. -/
theorem oddExtension_zero (f : ℝ → E) : oddExtension f 0 = 0 := by
  simp [oddExtension_apply, Real.sign_zero]

/-- Reflection negates the odd extension.
Synopsis 2.12, GAPS.md entry 2.12. Debnath–Bhatta, (2.13.1)–(2.13.4), p. 98. -/
theorem oddExtension_neg (f : ℝ → E) (x : ℝ) : oddExtension f (-x) = -oddExtension f x := by
  simp only [oddExtension_apply, Real.sign_neg, abs_neg, neg_smul]

/-- The odd extension as a difference of the half-line indicator and its reflection.
GAPS and Synopsis 2.12. -/
theorem oddExtension_eq_indicator_sub (f : ℝ → E) (x : ℝ) :
    oddExtension f x = (Ioi 0).indicator f x - (Ioi 0).indicator f (-x) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [oddExtension_of_neg f hx, indicator_of_notMem (by simpa using hx.le),
      indicator_of_mem (by simpa using hx), zero_sub]
  · simp
  · rw [oddExtension_of_pos f hx, indicator_of_mem (by simpa using hx),
      indicator_of_notMem (by simpa using hx.le), sub_zero]

/-- The odd extension of a function integrable on `(0, ∞)` is integrable on `ℝ`.
GAPS and Synopsis 2.12. -/
theorem integrable_oddExtension {f : ℝ → E} (hf : IntegrableOn f (Ioi 0)) :
    Integrable (oddExtension f) := by
  have hi : Integrable ((Ioi (0 : ℝ)).indicator f) := (integrable_indicator_iff
    measurableSet_Ioi).2 hf
  have hn : Integrable fun x : ℝ => (Ioi (0 : ℝ)).indicator f (-x) :=
    (volume.measurePreserving_neg).integrable_comp_of_integrable hi
  exact (hi.sub hn).congr (ae_of_all _ fun x => (oddExtension_eq_indicator_sub f x).symm)

/-- The odd extension is integrable on `ℝ` iff `f` is integrable on `(0, ∞)`.
GAPS and Synopsis 2.12. -/
theorem integrable_oddExtension_iff {f : ℝ → E} :
    Integrable (oddExtension f) ↔ IntegrableOn f (Ioi 0) :=
  ⟨fun h => h.integrableOn.congr_fun (fun _ hx => oddExtension_of_pos f hx) measurableSet_Ioi,
    integrable_oddExtension⟩

end Extension

/-! ### The cosine and sine transforms -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The Fourier cosine transform** `𝓕_c f(ξ) = 2 ∫₀^∞ cos(2πxξ) f(x) dx`, in the
normalization of the synopsis (under which `𝓕_c` is its own inverse). Totalized: the Bochner
integral is `0` when `x ↦ cos(2πxξ) f(x)` is not integrable on `(0, ∞)`; the theorems assume
`IntegrableOn f (Ioi 0)` or an `L²` hypothesis. Synopsis 2.12; Debnath–Bhatta, (2.13.1),
p. 98, rescaled. GAPS 2.12. -/
@[expose]
def fourierCos (f : ℝ → E) (ξ : ℝ) : E :=
  (2 : ℝ) • ∫ x in Ioi (0 : ℝ), Real.cos (2 * π * x * ξ) • f x

/-- **The Fourier sine transform** `𝓕_s f(ξ) = 2 ∫₀^∞ sin(2πxξ) f(x) dx`, in the
normalization of the synopsis (under which `𝓕_s` is its own inverse). Totalized: the Bochner
integral is `0` when `x ↦ sin(2πxξ) f(x)` is not integrable on `(0, ∞)`; the theorems assume
`IntegrableOn f (Ioi 0)` or an `L²` hypothesis. Synopsis 2.12; Debnath–Bhatta, (2.13.3),
p. 98, rescaled. GAPS 2.12. -/
@[expose]
def fourierSin (f : ℝ → E) (ξ : ℝ) : E :=
  (2 : ℝ) • ∫ x in Ioi (0 : ℝ), Real.sin (2 * π * x * ξ) • f x

/-- The cosine transform has frequency factor `2π` and prefactor two.
Synopsis 2.12, GAPS.md entry 2.12. Debnath–Bhatta, (2.13.1)–(2.13.4), p. 98. -/
theorem fourierCos_def (f : ℝ → E) (ξ : ℝ) :
    fourierCos f ξ = (2 : ℝ) • ∫ x in Ioi (0 : ℝ), Real.cos (2 * π * x * ξ) • f x :=
  rfl

/-- The sine transform has frequency factor `2π` and prefactor two.
Synopsis 2.12, GAPS.md entry 2.12. Debnath–Bhatta, (2.13.1)–(2.13.4), p. 98. -/
theorem fourierSin_def (f : ℝ → E) (ξ : ℝ) :
    fourierSin f ξ = (2 : ℝ) • ∫ x in Ioi (0 : ℝ), Real.sin (2 * π * x * ξ) • f x :=
  rfl

/-- The cosine transform is even in the frequency. GAPS and Synopsis 2.12. -/
@[simp]
theorem fourierCos_neg (f : ℝ → E) (ξ : ℝ) : fourierCos f (-ξ) = fourierCos f ξ := by
  simp only [fourierCos_def, mul_neg, Real.cos_neg]

/-- The sine transform is odd in the frequency. GAPS and Synopsis 2.12. -/
@[simp]
theorem fourierSin_neg (f : ℝ → E) (ξ : ℝ) : fourierSin f (-ξ) = -fourierSin f ξ := by
  simp only [fourierSin_def, mul_neg, Real.sin_neg, neg_smul, integral_neg, smul_neg]

/-- The sine transform vanishes at frequency `0`. GAPS and Synopsis 2.12. -/
@[simp]
theorem fourierSin_zero (f : ℝ → E) : fourierSin f 0 = 0 := by
  simp [fourierSin_def]

/-- The cosine transform at frequency `0` is twice the integral over `(0, ∞)`.
GAPS and Synopsis 2.12. -/
theorem fourierCos_zero (f : ℝ → E) : fourierCos f 0 = (2 : ℝ) • ∫ x in Ioi (0 : ℝ), f x := by
  simp [fourierCos_def]

/-- The cosine transform depends only on the values of `f` on `(0, ∞)`. GAPS and Synopsis 2.12. -/
theorem fourierCos_congr {f g : ℝ → E} (h : EqOn f g (Ioi 0)) : fourierCos f = fourierCos g := by
  ext ξ
  rw [fourierCos_def, fourierCos_def, setIntegral_congr_fun measurableSet_Ioi
    fun x hx => by rw [h hx]]

/-- The sine transform depends only on the values of `f` on `(0, ∞)`. GAPS and Synopsis 2.12. -/
theorem fourierSin_congr {f g : ℝ → E} (h : EqOn f g (Ioi 0)) : fourierSin f = fourierSin g := by
  ext ξ
  rw [fourierSin_def, fourierSin_def, setIntegral_congr_fun measurableSet_Ioi
    fun x hx => by rw [h hx]]

/-- **Bridge to `𝓕`**: for `f` integrable on `(0, ∞)`, the cosine transform is the Fourier
transform of the even extension, `𝓕_c f = 𝓕 (evenExtension f)`. GAPS and Synopsis 2.12. -/
theorem fourierCos_eq_fourier_evenExtension {f : ℝ → E} (hf : IntegrableOn f (Ioi 0))
    (ξ : ℝ) : fourierCos f ξ = 𝓕 (evenExtension f) ξ := by
  have hphase := (Real.fourierIntegral_convergent_iff (f := evenExtension f) ξ).mpr
    (integrable_evenExtension hf)
  rw [Real.fourier_eq, integral_eq_integral_Ioi_add_neg hphase, fourierCos_def,
    ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  simp only [Real.inner_apply, evenExtension_apply, abs_neg, abs_of_pos (mem_Ioi.1 hx),
    Circle.smul_def, Real.fourierChar_apply]
  rw [← add_smul, smul_smul, ← Complex.coe_smul]
  refine congrArg (fun c : ℂ => c • f x) ?_
  push_cast
  rw [Complex.two_cos, add_comm]
  congr 2 <;> ring

/-- **Bridge to `𝓕`**: for `f` integrable on `(0, ∞)`, the sine transform is `i` times the
Fourier transform of the odd extension, `𝓕_s f = i • 𝓕 (oddExtension f)`.
GAPS and Synopsis 2.12. -/
theorem fourierSin_eq_I_smul_fourier_oddExtension {f : ℝ → E} (hf : IntegrableOn f (Ioi 0))
    (ξ : ℝ) : fourierSin f ξ = Complex.I • 𝓕 (oddExtension f) ξ := by
  have hphase := (Real.fourierIntegral_convergent_iff (f := oddExtension f) ξ).mpr
    (integrable_oddExtension hf)
  rw [Real.fourier_eq, integral_eq_integral_Ioi_add_neg hphase, fourierSin_def,
    ← integral_smul, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : 0 < x := hx
  simp only [Real.inner_apply, oddExtension_of_pos f hx',
    oddExtension_of_neg f (neg_neg_of_pos hx'),
    neg_neg, Circle.smul_def, Real.fourierChar_apply, smul_neg, ← sub_eq_add_neg]
  rw [← sub_smul, smul_smul, smul_smul, ← Complex.coe_smul]
  refine congrArg (fun c : ℂ => c • f x) ?_
  push_cast
  rw [Complex.two_sin]
  ring_nf

/-- The sine transform is the Fourier transform of the odd extension up to the factor `-i`:
`𝓕 (oddExtension f) = -i • 𝓕_s f`, for `f` integrable on `(0, ∞)`. GAPS and Synopsis 2.12. -/
theorem fourier_oddExtension {f : ℝ → E} (hf : IntegrableOn f (Ioi 0)) (ξ : ℝ) :
    𝓕 (oddExtension f) ξ = -Complex.I • fourierSin f ξ := by
  rw [fourierSin_eq_I_smul_fourier_oddExtension hf, smul_smul, neg_mul, Complex.I_mul_I,
    neg_neg, one_smul]

/-- `√(2π) · √(2/π) = 2`, the constant relating the synopsis and DLMF normalizations of the
cosine and sine transforms. GAPS and Synopsis 2.12. -/
theorem sqrt_two_mul_pi_mul_sqrt_two_div_pi : Real.sqrt (2 * π) * Real.sqrt (2 / π) = 2 := by
  rw [← Real.sqrt_mul (by positivity), show 2 * π * (2 / π) = 2 ^ 2 by field_simp,
    Real.sqrt_sq zero_le_two]

/-- **Bridge to lean-DLMF**: `𝓕_c f(ξ) = √(2π) · F_c(2πξ)`, where `F_c` is DLMF's cosine
transform `√(2/π) ∫₀^∞ f(t) cos(xt) dt` (DLMF 1.14.9). No hypotheses are needed: both sides
are multiples of the same Bochner integral. GAPS and Synopsis 2.12. -/
theorem fourierCos_eq_fourierCosTransform (f : ℝ → ℂ) (ξ : ℝ) :
    fourierCos f ξ =
      (Real.sqrt (2 * π) : ℂ) * DLMF.AlgebraicAnalytic.fourierCosTransform f (2 * π * ξ) := by
  rw [fourierCos_def, DLMF.AlgebraicAnalytic.fourierCosTransform_def, ← mul_assoc,
    ← Complex.ofReal_mul, sqrt_two_mul_pi_mul_sqrt_two_div_pi, Complex.ofReal_ofNat,
    ← Complex.coe_smul, Complex.ofReal_ofNat, smul_eq_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  rw [← Complex.coe_smul, smul_eq_mul, mul_comm]
  congr 3
  ring

/-- **Bridge to lean-DLMF**: `𝓕_s f(ξ) = √(2π) · F_s(2πξ)`, where `F_s` is DLMF's sine
transform `√(2/π) ∫₀^∞ f(t) sin(xt) dt` (DLMF 1.14.10). No hypotheses are needed.
GAPS and Synopsis 2.12. -/
theorem fourierSin_eq_fourierSinTransform (f : ℝ → ℂ) (ξ : ℝ) :
    fourierSin f ξ =
      (Real.sqrt (2 * π) : ℂ) * DLMF.AlgebraicAnalytic.fourierSinTransform f (2 * π * ξ) := by
  rw [fourierSin_def, DLMF.AlgebraicAnalytic.fourierSinTransform_def, ← mul_assoc,
    ← Complex.ofReal_mul, sqrt_two_mul_pi_mul_sqrt_two_div_pi, Complex.ofReal_ofNat,
    ← Complex.coe_smul, Complex.ofReal_ofNat, smul_eq_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  rw [← Complex.coe_smul, smul_eq_mul, mul_comm]
  congr 3
  ring

/-- **Dilation rule for the cosine transform** (Synopsis 2.13): for `a > 0`,
`𝓕_c[f(a ·)](ξ) = a⁻¹ 𝓕_c f(ξ / a)`. No integrability is needed: the substitution `y = ax`
acts on the Bochner integral, including its junk value. Sneddon, *Fourier Transforms*, §2-10,
p. 61; Debnath–Bhatta, Theorem 2.14.1, pp. 101–102. GAPS 2.13. -/
theorem fourierCos_comp_mul {a : ℝ} (ha : 0 < a) (f : ℝ → E) (ξ : ℝ) :
    fourierCos (fun x => f (a * x)) ξ = a⁻¹ • fourierCos f (ξ / a) := by
  have h := integral_comp_mul_left_Ioi (fun y => Real.cos (2 * π * y * (ξ / a)) • f y) 0 ha
  rw [mul_zero] at h
  rw [fourierCos_def, fourierCos_def, smul_comm, ← h]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  congr 2
  field_simp

/-- **Dilation rule for the sine transform** (Synopsis 2.13): for `a > 0`,
`𝓕_s[f(a ·)](ξ) = a⁻¹ 𝓕_s f(ξ / a)`, with no integrability hypothesis. GAPS 2.13. -/
theorem fourierSin_comp_mul {a : ℝ} (ha : 0 < a) (f : ℝ → E) (ξ : ℝ) :
    fourierSin (fun x => f (a * x)) ξ = a⁻¹ • fourierSin f (ξ / a) := by
  have h := integral_comp_mul_left_Ioi (fun y => Real.sin (2 * π * y * (ξ / a)) • f y) 0 ha
  rw [mul_zero] at h
  rw [fourierSin_def, fourierSin_def, smul_comm, ← h]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  congr 2
  field_simp

end SFIT.Fourier
