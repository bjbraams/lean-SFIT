/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.MellinTransform
public import DLMF.AlgebraicAnalytic.Transforms.Basic
import TauCeti.Analysis.MellinTransform.Convolution

/-!
# The Mellin convolution

The Mellin (multiplicative) convolution of `f : ℝ → ℂ` and `g : ℝ → E` is
`(f ⋆ g)(x) = ∫₀^∞ f(y) g(x/y) dy/y`. Its Mellin transform is the product of the Mellin
transforms wherever both converge absolutely on the same line; this is TauCeti's
`TauCeti.hasMellin_integral_mul_div`, adapted from lean-DLMF. The definition agrees with
lean-DLMF's `DLMF.AlgebraicAnalytic.mellinConvolution` (DLMF 1.14.39) for complex-valued `g`.

Junk value: the Bochner integral is `0` at the points `x` where it diverges; for `f, g ∈ X_c`
these form a null set (Tonelli), so the junk value is invisible to every statement made almost
everywhere or under a Mellin integral.

GAPS.md, Definitions needed for section 6; entry 6.8 (synopsis 6.8): BBMS, Definition 4.1,
p. 91, and Theorem 6.12, p. 131.

## Main results

* `SFIT.Mellin.mellinConvolution`: the Mellin convolution.
* `SFIT.Mellin.mellinConvolution_eq_dlmf`: agreement with lean-DLMF's definition.
* `SFIT.Mellin.hasMellin_mellinConvolution`: `f, g ∈ X_{Re s}` implies `f ⋆ g ∈ X_{Re s}` and
  `𝓜(f ⋆ g)(s) = 𝓜f(s) 𝓜g(s)`.
-/

public section

open Set MeasureTheory Complex

namespace SFIT.Mellin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Mellin convolution `(f ⋆ g)(x) = ∫₀^∞ f(y) g(x/y) dy/y` (BBMS, Definition 4.1, p. 91). The
integral is a Bochner integral, `0` where it diverges. GAPS 6.8, Synopsis 6.8. -/
@[expose]
noncomputable def mellinConvolution (f : ℝ → ℂ) (g : ℝ → E) (x : ℝ) : E :=
  ∫ y in Ioi 0, (f y / y) • g (x / y)

/-- Multiplicative convolution integrates `f(y) • g(x/y)` against `dy/y` on `(0, ∞)`.
GAPS 6.8, Synopsis 6.8. -/
theorem mellinConvolution_def (f : ℝ → ℂ) (g : ℝ → E) (x : ℝ) :
    mellinConvolution f g x = ∫ y in Ioi 0, (f y / y) • g (x / y) :=
  rfl

/-- For complex-valued `g`, the Mellin convolution is the integral `∫₀^∞ f(y) g(x/y) / y dy` of
TauCeti's `TauCeti.hasMellin_integral_mul_div`. GAPS 6.8, Synopsis 6.8. -/
theorem mellinConvolution_apply_eq (f g : ℝ → ℂ) (x : ℝ) :
    mellinConvolution f g x = ∫ y in Ioi 0, f y * g (x / y) / y := by
  rw [mellinConvolution_def]
  congr 1
  ext y
  rw [smul_eq_mul]
  ring

/-- Bridge: for complex-valued `g`, the Mellin convolution is lean-DLMF's
`DLMF.AlgebraicAnalytic.mellinConvolution` (DLMF 1.14.39). GAPS 6.8, Synopsis 6.8. -/
theorem mellinConvolution_eq_dlmf (f g : ℝ → ℂ) :
    mellinConvolution f g = DLMF.AlgebraicAnalytic.mellinConvolution f g := by
  ext x
  rw [mellinConvolution_apply_eq, DLMF.AlgebraicAnalytic.mellinConvolution_def]

/-- The Mellin convolution theorem: if `f, g ∈ X_{Re s}`, then `f ⋆ g ∈ X_{Re s}` and
`𝓜(f ⋆ g)(s) = 𝓜f(s) 𝓜g(s)` (BBMS, Theorem 6.12, p. 131; GAPS entry 6.8 (i), first claim).
Synopsis 6.8. -/
theorem hasMellin_mellinConvolution {f g : ℝ → ℂ} {s : ℂ} (hf : MellinConvergent f s)
    (hg : MellinConvergent g s) :
    HasMellin (mellinConvolution f g) s (mellin f s * mellin g s) := by
  rw [show mellinConvolution f g = fun x => ∫ y in Ioi 0, f y * g (x / y) / y from
    funext (mellinConvolution_apply_eq f g)]
  exact TauCeti.hasMellin_integral_mul_div hf hg

/-- The Mellin convolution of two functions of `X_{Re s}` lies in `X_{Re s}`. GAPS 6.8,
Synopsis 6.8. -/
theorem mellinConvergent_mellinConvolution {f g : ℝ → ℂ} {s : ℂ} (hf : MellinConvergent f s)
    (hg : MellinConvergent g s) : MellinConvergent (mellinConvolution f g) s :=
  (hasMellin_mellinConvolution hf hg).1

/-- The Mellin transform of a Mellin convolution is the product of the transforms. GAPS 6.8,
Synopsis 6.8. -/
theorem mellin_mellinConvolution {f g : ℝ → ℂ} {s : ℂ} (hf : MellinConvergent f s)
    (hg : MellinConvergent g s) :
    mellin (mellinConvolution f g) s = mellin f s * mellin g s :=
  (hasMellin_mellinConvolution hf hg).2

end SFIT.Mellin
