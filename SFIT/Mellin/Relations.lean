/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.MellinTransform.Convolution
import TauCeti.Analysis.SpecialFunctions.Gamma.MellinBarnes

/-!
# Relations of the Mellin transform with other transforms

The Mellin transform of an integral `∫₀^∞ h(xt) f(t) dt` with an improperly convergent kernel
(cosine, sine and Hankel kernels), and the absolutely convergent Laplace and Stieltjes
relations. The cosine, sine and Hankel transforms are written inline as integrals.

The one-sided Hilbert transform in `X²_σ`, GAPS 6.11 (ii), needs the unitary map `𝓜_σ` of the
Mellin–Plancherel theorem, which is not yet defined; it is deferred.

GAPS.md, entry 6.11 (synopsis 6.11): BMS, Appendix I, items 1–4, 8 and 9, pp. 557–558;
Oberhettinger, Introduction, pp. 3–4.

## Main results

* `SFIT.Mellin.hasMellin_exp_neg`: `𝓜[e^{-x}] = Γ` (proved).
* `SFIT.Mellin.tendsto_mellin_integral_kernel_mul`: improper product kernels (admitted).
* `SFIT.Mellin.tendsto_mellin_cosTransform`, `..._sinTransform`, `..._hankelTransform`: the
  instances (admitted).
* `SFIT.Mellin.hasMellin_integral_exp_neg_mul`: the Laplace relation (proved).
* `SFIT.Mellin.hasMellin_integral_add_cpow_neg`: the Stieltjes relation (proved).
-/

public section

open Set MeasureTheory Complex Filter Topology

namespace SFIT.Mellin

/-- Euler's integral as a Mellin pair: `𝓜[e^{-x}](s) = Γ(s)` for `Re s > 0`, with absolute
convergence (PK, (3.3.1), p. 89). -/
theorem hasMellin_exp_neg {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun t : ℝ => (Real.exp (-t) : ℂ)) s (Gamma s) := by
  refine ⟨(GammaIntegral_convergent hs).congr_fun (fun t _ => by simp [mul_comm])
    measurableSet_Ioi, ?_⟩
  rw [Gamma_eq_integral hs, GammaIntegral, mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp [mul_comm]

/-- Improper product kernels (GAPS entry 6.11 (i); synopsis 6.11): let `h` be locally integrable
on `(0, ∞)` with bounded partial Mellin integrals
`∫₀^R y^{s-1} h(y) dy → H` as `R → ∞`, let `f ∈ X_{1-Re s}`, and let
`x^{Re s - 1} |h(xt) f(t)|` be integrable on `(0, R] × (0, ∞)` for every `R`. Then
`∫₀^R x^{s-1} ∫₀^∞ h(xt) f(t) dt dx → H 𝓜f(1-s)` as `R → ∞`. BMS, Appendix I, item 1,
p. 557. -/
theorem tendsto_mellin_integral_kernel_mul {h f : ℝ → ℂ} {H s : ℂ}
    (hh : LocallyIntegrableOn h (Ioi 0))
    (hbdd : ∃ C, ∀ R > 0, ‖∫ y in (0 : ℝ)..R, (y : ℂ) ^ (s - 1) * h y‖ ≤ C)
    (hH : Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..R, (y : ℂ) ^ (s - 1) * h y) atTop (𝓝 H))
    (hf : MellinConvergent f (1 - s))
    (hdouble : ∀ R > 0, Integrable (Function.uncurry fun x t : ℝ =>
      x ^ (s.re - 1) * ‖h (x * t) * f t‖) ((volume.restrict (Ioc 0 R)).prod
        (volume.restrict (Ioi 0)))) :
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R,
        (x : ℂ) ^ (s - 1) * ∫ t in Ioi 0, h (x * t) * f t) atTop
      (𝓝 (H * mellin f (1 - s))) := by
  sorry

/-- The cosine relation (GAPS entry 6.11 (i); synopsis 6.11): for `0 < Re s < 1` and
`f ∈ X_{1-Re s} ∩ X_1`,
`∫₀^R x^{s-1} ∫₀^∞ cos(xt) f(t) dt dx → Γ(s) cos(πs/2) 𝓜f(1-s)` as `R → ∞`. BMS, Appendix I,
item 2, p. 557. -/
theorem tendsto_mellin_cosTransform {f : ℝ → ℂ} {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1)
    (hf : MellinConvergent f (1 - s)) (hf₁ : MellinConvergent f 1) :
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R,
        (x : ℂ) ^ (s - 1) * ∫ t in Ioi 0, (Real.cos (x * t) : ℂ) * f t) atTop
      (𝓝 (Gamma s * Complex.cos (Real.pi * s / 2) * mellin f (1 - s))) := by
  sorry

/-- The sine relation (GAPS entry 6.11 (i); synopsis 6.11): for `0 < Re s < 1` and
`f ∈ X_{1-Re s} ∩ X_1`,
`∫₀^R x^{s-1} ∫₀^∞ sin(xt) f(t) dt dx → π / (2 Γ(1-s) cos(πs/2)) 𝓜f(1-s)` as `R → ∞`. The
multiplier is `Γ(s) sin(πs/2)` written without the Gamma pole. BMS, Appendix I, item 3,
p. 557. -/
theorem tendsto_mellin_sinTransform {f : ℝ → ℂ} {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1)
    (hf : MellinConvergent f (1 - s)) (hf₁ : MellinConvergent f 1) :
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R,
        (x : ℂ) ^ (s - 1) * ∫ t in Ioi 0, (Real.sin (x * t) : ℂ) * f t) atTop
      (𝓝 (Real.pi / (2 * Gamma (1 - s) * Complex.cos (Real.pi * s / 2)) * mellin f (1 - s))) := by
  sorry

/-- The Hankel relation (GAPS entry 6.11 (i); synopsis 6.11): for `-Re ν - 1/2 < Re s < 1`,
`f ∈ X_{1-Re s}` and `x^{Re s - 1} |√(xt) J_ν(xt) f(t)|` integrable on `(0, R] × (0, ∞)` for
every `R`, `∫₀^R x^{s-1} ∫₀^∞ √(xt) J_ν(xt) f(t) dt dx →
2^{s-1/2} Γ((2ν+2s+1)/4) / Γ((2ν-2s+3)/4) 𝓜f(1-s)`. Here `J_ν` is Mathlib's `Complex.besselJ`.
BMS, Appendix I, item 4, p. 557. -/
theorem tendsto_mellin_hankelTransform {f : ℝ → ℂ} {ν s : ℂ} (hs₀ : -ν.re - 1 / 2 < s.re)
    (hs₁ : s.re < 1) (hf : MellinConvergent f (1 - s))
    (hdouble : ∀ R > 0, Integrable (Function.uncurry fun x t : ℝ =>
      x ^ (s.re - 1) * ‖(Real.sqrt (x * t) : ℂ) * besselJ ν (x * t) * f t‖)
        ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioi 0)))) :
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R,
        (x : ℂ) ^ (s - 1) * ∫ t in Ioi 0, (Real.sqrt (x * t) : ℂ) * besselJ ν (x * t) * f t)
      atTop (𝓝 ((2 : ℂ) ^ (s - 1 / 2) * Gamma ((2 * ν + 2 * s + 1) / 4) /
        Gamma ((2 * ν - 2 * s + 3) / 4) * mellin f (1 - s))) := by
  sorry

/-- The Laplace relation (GAPS entry 6.11 (iii); synopsis 6.11): for `Re s > 0` and
`f ∈ X_{1-Re s}`, the Mellin transform of `x ↦ ∫₀^∞ e^{-xt} f(t) dt` converges absolutely at `s`
and equals `Γ(s) 𝓜f(1-s)`. BMS, Appendix I, item 9, p. 558. From TauCeti's
`TauCeti.hasMellin_integral_mul_comp_mul`. -/
theorem hasMellin_integral_exp_neg_mul {f : ℝ → ℂ} {s : ℂ} (hs : 0 < s.re)
    (hf : MellinConvergent f (1 - s)) :
    HasMellin (fun x : ℝ => ∫ t in Ioi 0, (Real.exp (-(x * t)) : ℂ) * f t) s
      (Gamma s * mellin f (1 - s)) := by
  have h := TauCeti.hasMellin_integral_mul_comp_mul hf (hasMellin_exp_neg hs).1
  rw [(hasMellin_exp_neg hs).2, mul_comm] at h
  refine (TauCeti.hasMellin_congr fun x _ => ?_).mp h
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  ring

/-- The Stieltjes relation (GAPS entry 6.11 (iii); synopsis 6.11): for `0 < Re s < Re ρ` and
`f ∈ X_{Re s - Re ρ + 1}`, the Mellin transform of `x ↦ ∫₀^∞ (x+t)^{-ρ} f(t) dt` converges
absolutely at `s` and equals `Γ(s) Γ(ρ-s) / Γ(ρ) · 𝓜f(s-ρ+1)`. BMS, Appendix I, item 8,
p. 558. From TauCeti's `TauCeti.hasMellin_integral_mul_div` and
`Complex.hasMellin_one_add_cpow_neg`. -/
theorem hasMellin_integral_add_cpow_neg {f : ℝ → ℂ} {ρ s : ℂ} (hs₀ : 0 < s.re)
    (hs₁ : s.re < ρ.re) (hf : MellinConvergent f (s - ρ + 1)) :
    HasMellin (fun x : ℝ => ∫ t in Ioi 0, ((x + t : ℝ) : ℂ) ^ (-ρ) * f t) s
      (Gamma s * Gamma (ρ - s) / Gamma ρ * mellin f (s - ρ + 1)) := by
  have hF : MellinConvergent (fun t : ℝ => (t : ℂ) ^ (1 - ρ) • f t) s :=
    MellinConvergent.cpow_smul.mpr (by rwa [show s + (1 - ρ) = s - ρ + 1 by ring])
  have hmF : mellin (fun t : ℝ => (t : ℂ) ^ (1 - ρ) • f t) s = mellin f (s - ρ + 1) := by
    rw [mellin_cpow_smul]; congr 1; ring
  have hg := hasMellin_one_add_cpow_neg hs₀ hs₁
  have h := TauCeti.hasMellin_integral_mul_div (f := fun t : ℝ => (t : ℂ) ^ (1 - ρ) • f t) hF hg.1
  rw [hmF, hg.2, mul_comm] at h
  refine (TauCeti.hasMellin_congr fun x hx => ?_).mp h
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
  have ht0 : (0 : ℝ) < t := ht
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht0.ne'
  have hsplit : ((x + t : ℝ) : ℂ) ^ (-ρ) = (t : ℂ) ^ (-ρ) * (1 + ((x / t : ℝ) : ℂ)) ^ (-ρ) := by
    have e : ((x + t : ℝ) : ℂ) = (t : ℂ) * ((1 + x / t : ℝ) : ℂ) := by
      push_cast; field_simp; ring
    rw [e, mul_cpow_ofReal_nonneg ht0.le (by positivity)]
    push_cast
    ring
  rw [hsplit, smul_eq_mul, show (1 - ρ) = (-ρ) + 1 by ring, cpow_add _ _ ht', cpow_one]
  push_cast
  field_simp

end SFIT.Mellin
