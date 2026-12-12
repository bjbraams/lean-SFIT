/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.IndexTransforms.Basic.Kernel
public import SFIT.Hankel.Basic.Transform

/-!
# The Kontorovich–Lebedev and Lebedev–Skalskaya transforms: definitions

The Kontorovich–Lebedev transform `𝓚f(τ) = ∫₀^∞ K_{iτ}(x) f(x) dx` in Yakubovich's normalization
(synopsis 11.2; Yakubovich (2.1), p. 40), the weighted measures `x^c dx` on `(0, ∞)` that define
the spaces `L_{ν,p}`, the Plancherel weight `(2/π²) τ sinh(πτ) dτ` (synopsis 11.5), and the
Lebedev–Skalskaya transforms with the kernels `Re K_{1/2+iτ}`, `Im K_{1/2+iτ}` and the weight
`(4/π²) cosh(πτ) dτ` (synopsis 11.12; Yakubovich (6.4)–(6.6), pp. 171–172).

The regularized inverse damps the spectral density by replacing `π` in the hyperbolic sine
with `π - ε` for `0 < ε < π` (GAPS and Synopsis 11.4, Yakubovich (2.14), p. 42).

## Main definitions

* `SFIT.IndexTransforms.powerMeasure c`: the measure `x^c dx` on `(0, ∞)`; `f ∈ L_{ν,p}`
  (`1 ≤ p < ∞`) is `MemLp f (ENNReal.ofReal p) (powerMeasure (ν * p - 1))`.
* `SFIT.IndexTransforms.kontorovichLebedev f τ`.
* `SFIT.IndexTransforms.kontorovichLebedevWeight`.
* `SFIT.IndexTransforms.lebedevSkalskayaRe`, `lebedevSkalskayaIm`, `lebedevSkalskayaWeight`.
* `SFIT.IndexTransforms.kontorovichLebedevRegularizedInverse`.

## Main results

* `SFIT.IndexTransforms.kontorovichLebedev_neg`: `𝓚f` is even (synopsis 11.2).
* `SFIT.IndexTransforms.integral_powerMeasure`, `powerMeasure_one`.
-/

public section

open Complex MeasureTheory Set Filter
open scoped Real ENNReal

noncomputable section

namespace SFIT.IndexTransforms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The measure `x^c dx` on `(0, ∞)`. Membership of `f` in Yakubovich's space `L_{ν,p}`,
`1 ≤ p < ∞` (synopsis 11.2; Yakubovich, p. 40), is
`MemLp f (ENNReal.ofReal p) (powerMeasure (ν * p - 1))`, since
`‖f‖_{ν,p}^p = ∫₀^∞ |f(x)|^p x^{νp-1} dx`. GAPS 11.2. -/
@[expose]
def powerMeasure (c : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun x => ENNReal.ofReal (x ^ c)

/-- The power measure has density `x^c` on the positive ray. GAPS 11.2, Synopsis 11.2; Yakubovich,
p. 40. -/
theorem powerMeasure_def (c : ℝ) :
    powerMeasure c = (volume.restrict (Ioi 0)).withDensity fun x => ENNReal.ofReal (x ^ c) :=
  rfl

/-- Integrals for `x^c dx` are weighted Lebesgue integrals over `(0, ∞)`. GAPS 11.2, Synopsis 11.2.
-/
theorem integral_powerMeasure (c : ℝ) (g : ℝ → E) :
    ∫ x, g x ∂powerMeasure c = ∫ x in Ioi 0, x ^ c • g x := by
  rw [powerMeasure_def, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (le_of_lt hx) c)]

/-- The measure `x dx` is the radial measure of the Hankel transform. GAPS 11.2, Synopsis 11.2. -/
theorem powerMeasure_one : powerMeasure 1 = SFIT.Hankel.radialMeasure := by
  rw [powerMeasure_def, SFIT.Hankel.radialMeasure_def]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
  rw [Real.rpow_one]

/-- The **Kontorovich–Lebedev transform**: `𝓚f(τ) = ∫₀^∞ K_{iτ}(x) f(x) dx`, a Bochner integral with
the junk value `0` where `x ↦ K_{iτ}(x) • f x` is not integrable on `(0, ∞)`. Sneddon and Davies use
`dx/x` instead, and Lebedev uses `x^{-1/2}` on both sides. GAPS 11.2. Synopsis 11.2;
Yakubovich (2.1), p. 40. -/
@[expose]
def kontorovichLebedev (f : ℝ → E) (τ : ℝ) : E :=
  ∫ x in Ioi 0, besselKIndex τ x • f x

/-- The Kontorovich–Lebedev integral uses Lebesgue measure on `(0, ∞)`. GAPS 11.2, Synopsis 11.2;
Yakubovich (2.1), p. 40. -/
theorem kontorovichLebedev_def (f : ℝ → E) (τ : ℝ) :
    kontorovichLebedev f τ = ∫ x in Ioi 0, besselKIndex τ x • f x :=
  rfl

/-- **Evenness of the Kontorovich–Lebedev transform**: `𝓚f(-τ) = 𝓚f(τ)`, with no hypothesis on `f`.
GAPS 11.2, Synopsis 11.2; Yakubovich, Lemma 2.1, p. 40. -/
@[simp]
theorem kontorovichLebedev_neg (f : ℝ → E) (τ : ℝ) :
    kontorovichLebedev f (-τ) = kontorovichLebedev f τ := by
  simp [kontorovichLebedev_def]

/-- The zero input has zero transform at every real index. GAPS 11.2, Synopsis 11.2;
Yakubovich (2.1), p. 40. -/
@[simp]
theorem kontorovichLebedev_zero (τ : ℝ) : kontorovichLebedev (0 : ℝ → E) τ = 0 := by
  simp [kontorovichLebedev_def]

/-- Constant scalars commuting with the real kernel pass through the transform. GAPS 11.2,
Synopsis 11.2; Yakubovich (2.1), p. 40. -/
theorem kontorovichLebedev_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (f : ℝ → E) (τ : ℝ) :
    kontorovichLebedev (c • f) τ = c • kontorovichLebedev f τ := by
  rw [kontorovichLebedev_def, kontorovichLebedev_def, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Pi.smul_apply]
  rw [smul_comm]

/-- Additivity of the Kontorovich–Lebedev transform for integrable integrands. GAPS 11.2,
Synopsis 11.2. -/
theorem kontorovichLebedev_add {f g : ℝ → E} {τ : ℝ}
    (hf : IntegrableOn (fun x => besselKIndex τ x • f x) (Ioi 0))
    (hg : IntegrableOn (fun x => besselKIndex τ x • g x) (Ioi 0)) :
    kontorovichLebedev (f + g) τ = kontorovichLebedev f τ + kontorovichLebedev g τ := by
  simp only [kontorovichLebedev_def, Pi.add_apply, smul_add]
  exact integral_add hf hg

/-- The Kontorovich–Lebedev transform only depends on the values of `f` on `(0, ∞)`. GAPS 11.2,
Synopsis 11.2. -/
theorem kontorovichLebedev_congr {f g : ℝ → E} (h : EqOn f g (Ioi 0)) (τ : ℝ) :
    kontorovichLebedev f τ = kontorovichLebedev g τ :=
  setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [h hx]

/-- The Plancherel measure `(2/π²) τ sinh(πτ) dτ` on `(0, ∞)` of the Kontorovich–Lebedev
transform (synopsis 11.5; Yakubovich (2.48), p. 49). GAPS 11.5. -/
@[expose]
def kontorovichLebedevWeight : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun τ =>
    ENNReal.ofReal (2 / π ^ 2 * τ * Real.sinh (π * τ))

/-- The positive spectral density is `2τ sinh(πτ)/π²`. GAPS 11.5, Synopsis 11.5; Yakubovich (2.48),
p. 49. -/
theorem kontorovichLebedevWeight_def :
    kontorovichLebedevWeight = (volume.restrict (Ioi 0)).withDensity fun τ =>
      ENNReal.ofReal (2 / π ^ 2 * τ * Real.sinh (π * τ)) :=
  rfl

/-- The **Lebedev–Skalskaya transform** with the kernel `Re K_{1/2+iτ}` (synopsis 11.12;
Yakubovich (6.4), p. 171): `𝓚^{Re} f(τ) = ∫₀^∞ Re K_{1/2+iτ}(x) f(x) dx`, with the junk value `0`
off integrability. GAPS 11.12. -/
@[expose]
def lebedevSkalskayaRe (f : ℝ → E) (τ : ℝ) : E :=
  ∫ x in Ioi 0, besselKReal (1 / 2) τ x • f x

/-- The real-part transform integrates against `Re K_{1/2+iτ}` on the positive ray. GAPS 11.12,
Synopsis 11.12; Yakubovich (6.1), p. 171. -/
theorem lebedevSkalskayaRe_def (f : ℝ → E) (τ : ℝ) :
    lebedevSkalskayaRe f τ = ∫ x in Ioi 0, besselKReal (1 / 2) τ x • f x :=
  rfl

/-- The **Lebedev–Skalskaya transform** with the kernel `Im K_{1/2+iτ}` (synopsis 11.12;
Yakubovich (6.5), p. 171): `𝓚^{Im} f(τ) = ∫₀^∞ Im K_{1/2+iτ}(x) f(x) dx`, with the junk value `0`
off integrability. GAPS 11.12. -/
@[expose]
def lebedevSkalskayaIm (f : ℝ → E) (τ : ℝ) : E :=
  ∫ x in Ioi 0, besselKImag (1 / 2) τ x • f x

/-- The imaginary-part transform integrates against `Im K_{1/2+iτ}` on the positive ray. GAPS 11.12,
Synopsis 11.12; Yakubovich (6.2), p. 171. -/
theorem lebedevSkalskayaIm_def (f : ℝ → E) (τ : ℝ) :
    lebedevSkalskayaIm f τ = ∫ x in Ioi 0, besselKImag (1 / 2) τ x • f x :=
  rfl

/-- The Plancherel measure `(4/π²) cosh(πτ) dτ` on `(0, ∞)` of the Lebedev–Skalskaya transforms
(synopsis 11.12; Yakubovich, Theorem 6.5, p. 184). GAPS 11.12. -/
@[expose]
def lebedevSkalskayaWeight : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun τ => ENNReal.ofReal (4 / π ^ 2 * Real.cosh (π * τ))

/-- Both half-order transforms use the same hyperbolic cosine density. GAPS 11.12, Synopsis 11.12;
Yakubovich, Theorem 6.5, p. 184. -/
theorem lebedevSkalskayaWeight_def :
    lebedevSkalskayaWeight = (volume.restrict (Ioi 0)).withDensity fun τ =>
      ENNReal.ofReal (4 / π ^ 2 * Real.cosh (π * τ)) :=
  rfl

/-- The regularized inverse `(I_ε g)(x) = (2/(π² x^{1-ε})) ∫₀^∞ τ sinh((π-ε)τ) K_{iτ}(x) g(τ) dτ`
for `g` with values in a real normed space. The Bochner integral is zero when the integrand is
not integrable. GAPS 11.4, Synopsis 11.4; Yakubovich (2.14), p. 42. -/
@[expose]
def kontorovichLebedevRegularizedInverse (ε : ℝ) (g : ℝ → E) (x : ℝ) : E :=
  (2 / (π ^ 2 * x ^ (1 - ε)) : ℝ) • ∫ τ in Ioi 0,
    (τ * Real.sinh ((π - ε) * τ) * besselKIndex τ x) • g τ

/-- The regularized inverse integrates the damped kernel over positive indices.
GAPS 11.4, Synopsis 11.4; Yakubovich (2.14), p. 42. -/
theorem kontorovichLebedevRegularizedInverse_def (ε : ℝ) (g : ℝ → E) (x : ℝ) :
    kontorovichLebedevRegularizedInverse ε g x =
      (2 / (π ^ 2 * x ^ (1 - ε)) : ℝ) • ∫ τ in Ioi 0,
      (τ * Real.sinh ((π - ε) * τ) * besselKIndex τ x) • g τ :=
  rfl

end SFIT.IndexTransforms
