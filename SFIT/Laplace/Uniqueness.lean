/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Laplace.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

/-!
# Uniqueness of the Laplace transform and functions with bounded support

Lerch's theorem: two functions whose Laplace transforms agree on an arithmetic progression of
real points are equal a.e.; a nonzero Laplace transform is not periodic; and the Paley–Wiener
type characterization of functions vanishing beyond `h`. Doetsch, *Introduction to the Theory
and Application of the Laplace Transformation*, Theorem 5.1, p. 21, Theorems 5.4–5.6, p. 24, and
Theorem 27.3, p. 181; ABHN, Proposition 1.7.2 and Theorem 1.7.3, p. 40. Synopsis 4.7 and 4.14;
`GAPS.md` entries 4.7 and 4.14.

## Main results

All admitted: `SFIT.Laplace.ae_eq_of_laplace_eq_arithmetic`,
`SFIT.Laplace.LaplaceConvergent.eq_zero_of_periodic`,
`SFIT.Laplace.ae_eq_zero_Ioi_iff_exists_entire`.
-/

public noncomputable section

open MeasureTheory Filter Set Topology Complex

namespace SFIT.Laplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Lerch's theorem** (Doetsch, Theorem 5.1, p. 21; ABHN, Theorem 1.7.3, p. 40): if the Laplace
integrals of `f` and `g` converge at the real point `a`, `b > 0`, and
`𝓛 f (a + nb) = 𝓛 g (a + nb)` for `n = 1, 2, …`, then `f = g` a.e. on `(0, ∞)`. This weakens
Doetsch's "`a` above both abscissae" to convergence at `a`. Synopsis 4.7. GAPS 4.7. -/
theorem ae_eq_of_laplace_eq_arithmetic {f g : ℝ → E} {a b : ℝ} (hb : 0 < b)
    (hf : LaplaceConvergent f a) (hg : LaplaceConvergent g a)
    (h : ∀ n : ℕ, laplace f (a + (n + 1) * b) = laplace g (a + (n + 1) * b)) :
    f =ᵐ[volume.restrict (Ioi 0)] g := by
  -- BLOCKED: Lerch's theorem needs a Weierstrass or density argument for the arithmetic
  -- progression `a + (n + 1) b`, which is not in SFIT.
  sorry

/-- **A Laplace transform is not periodic** (Doetsch, Theorem 5.6, p. 24): if `p ≠ 0` and
`𝓛 f (s + p) = 𝓛 f (s)` whenever `s` and `s + p` lie in the half-plane of convergence, then
`𝓛 f = 0` there. Synopsis 4.7. GAPS 4.7. -/
theorem LaplaceConvergent.eq_zero_of_periodic {f : ℝ → ℂ} {s₀ p : ℂ} (hp : p ≠ 0)
    (hf : LaplaceConvergent f s₀)
    (hper : ∀ s : ℂ, laplaceAbscissaOfConv f < (s.re : EReal) →
      laplaceAbscissaOfConv f < ((s + p).re : EReal) → laplace f (s + p) = laplace f s) :
    ∀ s : ℂ, laplaceAbscissaOfConv f < (s.re : EReal) → laplace f s = 0 := by
  -- BLOCKED: periodicity in the half-plane needs the identity theorem for the analytic
  -- Laplace transform, and that continuation is not proved in SFIT.
  sorry

/-- **Functions vanishing beyond `h`** (Doetsch, Theorem 27.3, p. 181): if the Laplace integral
of `f` converges somewhere and `h ≥ 0`, then `f = 0` a.e. on `(h, ∞)` if and only if `𝓛 f`
extends from `re s > σ_c` to an entire function `G` with `‖G(x + iy)‖ ≤ C` and
`‖G(-x + iy)‖ ≤ C e^{hx}` for `x ≥ 0`. Synopsis 4.14. GAPS 4.14. -/
theorem ae_eq_zero_Ioi_iff_exists_entire {f : ℝ → E} {s₀ : ℂ} {h : ℝ} (hh : 0 ≤ h)
    (hf : LaplaceConvergent f s₀) :
    (∀ᵐ t ∂(volume.restrict (Ioi h)), f t = 0) ↔
      ∃ G : ℂ → E, Differentiable ℂ G ∧
        (∀ s : ℂ, laplaceAbscissaOfConv f < (s.re : EReal) → G s = laplace f s) ∧
        ∃ C, ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ,
          ‖G (x + y * I)‖ ≤ C ∧ ‖G (-x + y * I)‖ ≤ C * Real.exp (h * x) := by
  -- BLOCKED: the Paley–Wiener characterization needs Phragmén–Lindelöf and an inversion
  -- formula, neither of which is in SFIT.
  sorry

end SFIT.Laplace
