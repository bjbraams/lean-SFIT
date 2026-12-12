/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic

/-!
# Laguerre polynomials

The Laguerre polynomials `L_n(t) = ∑_{k=0}^n binom(n, k) (-1)^k t^k / k!`, in the normalization
`L_n(0) = 1`, whose Laplace transforms are `(s - 1)^n / s^{n+1}`. Doetsch, *Introduction to the
Theory and Application of the Laplace Transformation*, table, p. 319, no. 25; Schiff, *The
Laplace Transform: Theory and Applications*, Example 2.13, p. 57. Synopsis 5.16; `GAPS.md` §5,
"Definitions needed". lean-DLMF's `DLMF.OrthogonalPolynomials.laguerrePolynomialL 0 n` is the same
function, defined through Kummer's function.

## Main definitions

* `SFIT.Laplace.laguerre n : ℝ[X]`.
-/

public noncomputable section

open Polynomial
open scoped Nat

namespace SFIT.Laplace

/-- The Laguerre polynomial `L_n(t) = ∑_{k=0}^n binom(n, k) (-1)^k t^k / k!` (Schiff, p. 57),
with `L_n(0) = 1`. Synopsis 5.16. GAPS 5.11. -/
@[expose] def laguerre (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), C ((n.choose k : ℝ) * (-1) ^ k / k !) * X ^ k

/-- The defining formula of `laguerre`. GAPS 5.11, Synopsis 5.16. -/
theorem laguerre_def (n : ℕ) :
    laguerre n = ∑ k ∈ Finset.range (n + 1), C ((n.choose k : ℝ) * (-1) ^ k / k !) * X ^ k :=
  rfl

/-- The values of the Laguerre polynomial:
`L_n(t) = ∑_{k=0}^n binom(n, k) (-1)^k / k! · t^k`. GAPS 5.11, Synopsis 5.16. -/
theorem eval_laguerre (n : ℕ) (t : ℝ) :
    (laguerre n).eval t =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-1) ^ k / k ! * t ^ k := by
  simp [laguerre, eval_finsetSum]

/-- `L_0 = 1`. GAPS 5.11, Synopsis 5.16. -/
@[simp] theorem laguerre_zero : laguerre 0 = 1 := by
  simp [laguerre]

/-- `L_n(0) = 1`. GAPS 5.11, Synopsis 5.16. -/
@[simp] theorem eval_zero_laguerre (n : ℕ) : (laguerre n).eval 0 = 1 := by
  rw [eval_laguerre, Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [zero_pow hk])
    (fun h ↦ (h (by simp)).elim)]
  simp

end SFIT.Laplace
