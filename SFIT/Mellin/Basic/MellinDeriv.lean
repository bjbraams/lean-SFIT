/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# The Mellin differential operator and the Mellin–Sobolev classes

The Mellin differential operator of order `c` is `Θ_c f(x) = x f'(x) + c f(x)`; on the line
`Re s = c` it acts on Mellin transforms as multiplication by `c - s`. The class `W^{r,1}_c`
of BBMS consists of the functions `g` with `g, Θ_c^r g ∈ X_c` whose derivative of order
`r - 1` is locally absolutely continuous on `(0, ∞)`. We state it for the regular
representative `g`; the class of the synopsis is the set of functions a.e. equal to such a `g`
on `(0, ∞)`, and Mellin transforms do not see the difference.

Junk value: `deriv f x` is `0` where `f` is not differentiable. `mellinDeriv` is only used for
functions that are locally absolutely continuous on `(0, ∞)` (differentiable a.e.), inside
integrals, where this is harmless.

GAPS.md, Definitions needed for section 6; entry 6.4 (v) (synopsis 6.5): BBMS,
Definition 3.11, p. 57, Definition 3.19, p. 61, Definition 3.23, p. 64, and Theorem 6.10,
p. 130.

## Main definitions

* `SFIT.Mellin.mellinDeriv c f`: the operator `Θ_c`.
* `SFIT.Mellin.MemMellinSobolev r c g`: membership of `g` in `W^{r,1}_c`.

## Main results

* `SFIT.Mellin.mellinDeriv_add_apply`, `SFIT.Mellin.mellinDeriv_const_mul`: linearity of `Θ_c`.
* `SFIT.Mellin.memMellinSobolev_iff`: the defining characterization of `W^{r,1}_c`.
-/

public section

open Set MeasureTheory

namespace SFIT.Mellin

/-- The Mellin differential operator `Θ_c f(x) = x f'(x) + c f(x)` (BBMS, Definition 3.11,
p. 57). Uses `deriv`, which is `0` at points of non-differentiability. GAPS 6.4(v), Synopsis 6.5. -/
@[expose]
noncomputable def mellinDeriv (c : ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  fun x => x * deriv f x + c * f x

/-- At `x` the Mellin derivative is the sum of `x f′(x)` and `c f(x)`.
GAPS 6.4(v), Synopsis 6.5. -/
theorem mellinDeriv_apply (c : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    mellinDeriv c f x = x * deriv f x + c * f x :=
  rfl

/-- The Mellin derivative adds multiplication by `c` to the Euler differential operator.
GAPS 6.4(v), Synopsis 6.5. -/
theorem mellinDeriv_def (c : ℝ) (f : ℝ → ℂ) :
    mellinDeriv c f = fun x => x * deriv f x + c * f x :=
  rfl

/-- `Θ_c` maps the zero function to zero. GAPS 6.4(v), Synopsis 6.5. -/
@[simp]
theorem mellinDeriv_zero (c : ℝ) : mellinDeriv c (0 : ℝ → ℂ) = 0 := by
  ext x
  simp [mellinDeriv_apply]

/-- `Θ_0 f(x) = x f'(x)`. GAPS 6.4(v), Synopsis 6.5. -/
@[simp]
theorem mellinDeriv_zero_left (f : ℝ → ℂ) : mellinDeriv 0 f = fun x => x * deriv f x := by
  ext x
  simp [mellinDeriv_apply]

/-- `Θ_c` is additive on functions differentiable at the point. GAPS 6.4(v), Synopsis 6.5. -/
theorem mellinDeriv_add_apply {c x : ℝ} {f g : ℝ → ℂ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    mellinDeriv c (f + g) x = mellinDeriv c f x + mellinDeriv c g x := by
  simp only [mellinDeriv_apply, deriv_add hf hg, Pi.add_apply]
  ring

/-- `Θ_c` is homogeneous. GAPS 6.4(v), Synopsis 6.5. -/
theorem mellinDeriv_const_mul (c : ℝ) (a : ℂ) (f : ℝ → ℂ) :
    mellinDeriv c (fun x => a * f x) = fun x => a * mellinDeriv c f x := by
  ext x
  simp only [mellinDeriv_apply, deriv_const_mul_field']
  ring

/-- The Mellin–Sobolev class `W^{r,1}_c` (BBMS, Definitions 3.19 and 3.23, pp. 61, 64), for the
regular representative `g`: `g` is `C^{r-1}` on `(0, ∞)`, its derivative of order `r - 1` is
absolutely continuous on every compact interval of `(0, ∞)`, and `g` and `Θ_c^r g` lie in
`X_c`. At order zero the natural subtraction `r - 1` is zero, so the representative itself
must be locally absolutely continuous and both convergence fields express `g ∈ X_c`.
GAPS 6.4(v), Synopsis 6.5. -/
structure MemMellinSobolev (r : ℕ) (c : ℝ) (g : ℝ → ℂ) : Prop where
  /-- `g` is of class `C^{r-1}` on `(0, ∞)`. GAPS 6.4, Synopsis 6.5. -/
  contDiffOn : ContDiffOn ℝ (r - 1 : ℕ) g (Ioi 0)
  /-- The derivative of order `r - 1` is absolutely continuous on compact intervals of
  `(0, ∞)`. GAPS 6.4, Synopsis 6.5. -/
  absolutelyContinuousOnInterval :
    ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval (iteratedDeriv (r - 1) g) a b
  /-- `g ∈ X_c`. GAPS 6.4, Synopsis 6.5. -/
  mellinConvergent : MellinConvergent g c
  /-- `Θ_c^r g ∈ X_c`. GAPS 6.4, Synopsis 6.5. -/
  mellinConvergent_iterate : MellinConvergent ((mellinDeriv c)^[r] g) c

/-- The defining characterization of `MemMellinSobolev`. GAPS 6.4, Synopsis 6.5. -/
theorem memMellinSobolev_iff {r : ℕ} {c : ℝ} {g : ℝ → ℂ} :
    MemMellinSobolev r c g ↔ ContDiffOn ℝ (r - 1 : ℕ) g (Ioi 0) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval (iteratedDeriv (r - 1) g) a b) ∧
      MellinConvergent g c ∧ MellinConvergent ((mellinDeriv c)^[r] g) c :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

end SFIT.Mellin
