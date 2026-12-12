/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

/-!
# The Widder norm

For a smooth function `r` on `(0, ∞)`, the Widder norm
`‖r‖_W = sup_{x > 0, k ≥ 0} x^{k+1} ‖r^{(k)}(x)‖ / k!`, which characterizes the Laplace transforms
of bounded functions (Widder's theorem). Arendt–Batty–Hieber–Neubrander, *Vector-valued Laplace
Transforms and Cauchy Problems*, §2.2, p. 68. Synopsis 5.9; `GAPS.md` §5, "Definitions needed".

## Main definitions

* `SFIT.Laplace.widderNorm r : ℝ≥0∞`.
-/

public noncomputable section

open scoped Nat ENNReal

namespace SFIT.Laplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Widder norm `‖r‖_W = sup_{x > 0, k ≥ 0} x^{k+1} ‖r^{(k)}(x)‖ / k!`, valued in `ℝ≥0∞` so
that an unbounded family gives `⊤` rather than a junk value. Only the values of `r` on `(0, ∞)`
matter when `r` is smooth there, since `iteratedDeriv` at `x > 0` depends only on a neighbourhood
of `x`. GAPS 5.9, Synopsis 5.9; ABHN, §2.2, p. 68. -/
@[expose] def widderNorm (r : ℝ → E) : ℝ≥0∞ :=
  ⨆ (x : ℝ) (_ : 0 < x) (k : ℕ), ENNReal.ofReal (x ^ (k + 1) / k ! * ‖iteratedDeriv k r x‖)

/-- The defining formula of `widderNorm`. GAPS 5.9, Synopsis 5.9. -/
theorem widderNorm_def (r : ℝ → E) :
    widderNorm r =
      ⨆ (x : ℝ) (_ : 0 < x) (k : ℕ), ENNReal.ofReal (x ^ (k + 1) / k ! * ‖iteratedDeriv k r x‖) :=
  rfl

/-- Each term is bounded by the Widder norm. GAPS 5.9, Synopsis 5.9. -/
theorem ofReal_le_widderNorm (r : ℝ → E) {x : ℝ} (hx : 0 < x) (k : ℕ) :
    ENNReal.ofReal (x ^ (k + 1) / k ! * ‖iteratedDeriv k r x‖) ≤ widderNorm r :=
  le_iSup₂_of_le x hx (le_iSup_of_le k le_rfl)

/-- A uniform bound on the terms bounds the Widder norm. GAPS 5.9, Synopsis 5.9. -/
theorem widderNorm_le {r : ℝ → E} {M : ℝ}
    (h : ∀ x : ℝ, 0 < x → ∀ k : ℕ, x ^ (k + 1) / k ! * ‖iteratedDeriv k r x‖ ≤ M) :
    widderNorm r ≤ ENNReal.ofReal M :=
  iSup₂_le fun x hx ↦ iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (h x hx k)

end SFIT.Laplace
