/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import DLMF.OrthogonalPolynomials.Basic.Classical
import Mathlib.Data.Nat.Choose.Cast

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

## Main results

* `SFIT.Laplace.eval_laguerre`: the explicit sum.
* `SFIT.Laplace.laguerrePolynomialL_zero_eq_eval_laguerre`: the bridge to lean-DLMF's
  `laguerrePolynomialL 0 n` (DLMF 18.5.12).
-/

public noncomputable section

open Polynomial
open scoped Nat

namespace SFIT.Laplace

/-- The Laguerre polynomial `L_n(t) = ∑_{k=0}^n binom(n, k) (-1)^k t^k / k!`, with `L_n(0) = 1`.
GAPS 5.11, Synopsis 5.16; Schiff, p. 57. -/
@[expose] def laguerre (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), C ((n.choose k : ℝ) * (-1) ^ k / k !) * X ^ k

/-- The defining formula of `laguerre`. GAPS 5.11, Synopsis 5.16. -/
theorem laguerre_def (n : ℕ) :
    laguerre n = ∑ k ∈ Finset.range (n + 1), C ((n.choose k : ℝ) * (-1) ^ k / k !) * X ^ k :=
  rfl

/-- The values of the Laguerre polynomial: `L_n(t) = ∑_{k=0}^n binom(n, k) (-1)^k / k! · t^k`.
GAPS 5.11, Synopsis 5.16. -/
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

/-- Bridge to lean-DLMF: `L_n^{(0)}(t)` of DLMF 18.5.12 (`laguerrePolynomialL 0 n`) is
`laguerre n` at real `t`. GAPS 5.11, Synopsis 5.16. -/
theorem laguerrePolynomialL_zero_eq_eval_laguerre (n : ℕ) (t : ℝ) :
    DLMF.OrthogonalPolynomials.laguerrePolynomialL 0 n t = (((laguerre n).eval t : ℝ) : ℂ) := by
  rw [DLMF.OrthogonalPolynomials.laguerrePolynomialL_eq_sum (fun k h ↦ by
    have := congrArg Complex.re h
    simp only [zero_add, Complex.one_re, Complex.neg_re, Complex.natCast_re] at this
    linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]), eval_laguerre]
  push_cast
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hadd := DLMF.Hypergeometric.pochhammer_add 1 k (n - k)
  rw [Nat.add_sub_of_le hk', DLMF.Hypergeometric.pochhammer_nat_one,
    DLMF.Hypergeometric.pochhammer_nat_one] at hadd
  have hk0 : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnk : ((n - k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hp : DLMF.Hypergeometric.pochhammer (1 + (k : ℂ)) (n - k) = n ! / k ! :=
    eq_div_of_mul_eq hk0 (by rw [mul_comm]; exact hadd.symm)
  rw [zero_add, hp, Nat.cast_choose ℂ hk', neg_pow]
  field_simp

end SFIT.Laplace
