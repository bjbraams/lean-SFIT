/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
import DLMF.Bessel.RealAxisBounds
import DLMF.Bessel.Basic.Equation
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Module

/-!
# Bessel functions on the positive real axis

The facts about `J_ν(kr)`, `r > 0`, used by the Hankel transform (GAPS, "Bessel and Legendre
foundations for sections 10–12", layers F1 and F2): the uniform bound `x^{1/2}|J_ν(x)| ≤ A_ν`
for `Re ν ≥ -1/2` (synopsis 10.1; Sneddon (5-2-8), p. 301), continuity, the derivative of
`r ↦ J_ν(kr)`, and Bessel's equation in the self-adjoint form `(r (J_ν(kr))')' =
(ν²/r - k² r) J_ν(kr)`, and the derivative of the Bessel Wronskian.

The proofs use the proved lean-DLMF results `DLMF.Bessel.exists_norm_besselJ_mul_bounds`
(small- and large-argument bounds, the latter from DLMF 10.7.8) and `DLMF.Bessel.besselJ_ode`
(Bessel's equation, DLMF 10.2.1), on top of Mathlib's `Complex.besselJ`.

## Main results

* `SFIT.Hankel.exists_sqrt_mul_norm_besselJ_le`: `∃ A, ∀ x > 0, √x ‖J_ν(x)‖ ≤ A`.
* `SFIT.Hankel.hasDerivAt_besselJ_mul`: `d/dr J_ν(kr) = k J_ν'(kr)`.
* `SFIT.Hankel.hasDerivAt_mul_deriv_besselJ_mul`: `d/dr (r k J_ν'(kr)) = (ν²/r - k² r) J_ν(kr)`.
* `SFIT.Hankel.hasDerivAt_besselJ_wronskian`: the derivative of `r (J_ν(kr) f' - k J_ν'(kr) f)`.

Continuity of `r ↦ J_ν(kr)` on `(0, ∞)` is lean-DLMF's `DLMF.Bessel.continuousAt_besselJ_mul`.
-/

public section

open Complex Set Filter
open scoped Real Topology

namespace SFIT.Hankel

/-- **Uniform bound for `x^{1/2} J_ν(x)`**: for `Re ν ≥ -1/2` there is `A ≥ 0` with
`√x ‖J_ν(x)‖ ≤ A` for every `x > 0`. The hypothesis is sharp at the origin, where
`J_ν(x) ~ (x/2)^ν/Γ(ν+1)`. GAPS 10.1, Synopsis 10.1; Sneddon (5-2-8), p. 301. -/
theorem exists_sqrt_mul_norm_besselJ_le {ν : ℂ} (hν : -1 / 2 ≤ ν.re) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, 0 < x → Real.sqrt x * ‖besselJ ν x‖ ≤ A := by
  obtain ⟨T, M, K, hT, hM, hK, h0, h1⟩ := DLMF.Bessel.exists_norm_besselJ_mul_bounds ν one_pos
  refine ⟨max (M * T ^ (ν.re + 1 / 2)) K, le_max_of_le_right hK, fun x hx => ?_⟩
  have hsq : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
  rcases le_or_gt x T with hxT | hxT
  · have hb := h0 x ⟨hx, hxT⟩
    rw [ofReal_one, one_mul] at hb
    refine le_max_of_le_left ?_
    calc Real.sqrt x * ‖besselJ ν x‖ ≤ x ^ (1 / 2 : ℝ) * (M * x ^ ν.re) := by
          rw [hsq]; exact mul_le_mul_of_nonneg_left hb (by positivity)
      _ = M * x ^ (ν.re + 1 / 2) := by rw [Real.rpow_add hx]; ring
      _ ≤ M * T ^ (ν.re + 1 / 2) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hx.le hxT (by linarith)) hM
  · have hb := h1 x hxT
    rw [ofReal_one, one_mul] at hb
    refine le_max_of_le_right ?_
    calc Real.sqrt x * ‖besselJ ν x‖ ≤ x ^ (1 / 2 : ℝ) * (K * x ^ (-(1 / 2) : ℝ)) := by
          rw [hsq]; exact mul_le_mul_of_nonneg_left hb (by positivity)
      _ = K * (x ^ (1 / 2 : ℝ) * x ^ (-(1 / 2) : ℝ)) := by ring
      _ = K := by rw [← Real.rpow_add hx]; norm_num

/-- The product `k r` of two positive reals lies in the slit plane. GAPS 10.1, Synopsis 10.1. -/
theorem ofReal_mul_mem_slitPlane {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    ((k : ℂ) * r) ∈ slitPlane := by
  rw [← ofReal_mul]
  exact ofReal_mem_slitPlane.mpr (mul_pos hk hr)

/-- For `k, r > 0`, `d/dr J_ν(kr) = k J_ν'(kr)`, with `J_ν'` the complex derivative. This is the
`deriv` form used by the Wronskians below; lean-DLMF's `DLMF.Bessel.hasDerivAt_besselJ_mul'`
gives the same derivative through the recurrence. GAPS 10.1, Synopsis 10.1. -/
theorem hasDerivAt_besselJ_mul (ν : ℂ) {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    HasDerivAt (fun r : ℝ => besselJ ν (k * r)) (k * deriv (besselJ ν) (k * r)) r := by
  have hJ := (analyticAt_besselJ ν (ofReal_mul_mem_slitPlane hk hr)).differentiableAt.hasDerivAt
  have hlin : HasDerivAt (fun r : ℝ => (k : ℂ) * r) k r := by
    simpa using ((hasDerivAt_id (r : ℂ)).const_mul (k : ℂ)).comp_ofReal
  exact (hJ.comp r hlin).congr_deriv (mul_comm _ _)

/-- **Bessel's equation in self-adjoint form**: for `k, r > 0`,
`d/dr (r k J_ν'(kr)) = (ν²/r - k² r) J_ν(kr)`, from `DLMF.Bessel.besselJ_ode`.
GAPS 10.1, Synopsis 10.1; DLMF 10.2.1. -/
theorem hasDerivAt_mul_deriv_besselJ_mul (ν : ℂ) {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    HasDerivAt (fun r : ℝ => (r : ℂ) * k * deriv (besselJ ν) (k * r))
      ((ν ^ 2 / r - k ^ 2 * r) * besselJ ν (k * r)) r := by
  have hz := ofReal_mul_mem_slitPlane hk hr
  have hD : HasDerivAt (deriv (besselJ ν)) (iteratedDeriv 2 (besselJ ν) (k * r)) (k * r) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (analyticAt_besselJ ν hz).deriv.differentiableAt.hasDerivAt
  have hlin : HasDerivAt (fun r : ℝ => (k : ℂ) * r) k r := by
    simpa using ((hasDerivAt_id (r : ℂ)).const_mul (k : ℂ)).comp_ofReal
  have hcomp := hD.comp r hlin
  have hr' : HasDerivAt (fun r : ℝ => (r : ℂ) * k) k r := by
    simpa using (hasDerivAt_id (r : ℂ)).comp_ofReal.mul_const (k : ℂ)
  have h := hr'.mul hcomp
  have hode := DLMF.Bessel.besselJ_ode (ν := ν) hz
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  refine h.congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp
  linear_combination hode

/-- **Derivative of the Bessel Wronskian**: for `k, r > 0` and `f` twice differentiable at `r`
with values in a complex normed space, the weighted Wronskian
`W(r) = r (J_ν(kr) f'(r) - k J_ν'(kr) f(r))` has derivative
`r J_ν(kr) (f'' + r⁻¹ f' - ν² r⁻² f)(r) + k² r J_ν(kr) f(r)`. This is the integration-by-parts
identity behind the operator rules for the Hankel and finite Hankel transforms.
GAPS 10.6 and 10.15, Synopsis 10.6 and 10.15. -/
theorem hasDerivAt_besselJ_wronskian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ν : ℂ) {k r : ℝ} (hk : 0 < k) (hr : 0 < r) {f f' f'' : ℝ → E}
    (hf : HasDerivAt f (f' r) r) (hf' : HasDerivAt f' (f'' r) r) :
    HasDerivAt (fun r : ℝ => (r : ℂ) • (besselJ ν (k * r) • f' r -
        ((k : ℂ) * deriv (besselJ ν) (k * r)) • f r))
      (((r : ℂ) * besselJ ν (k * r)) • (f'' r + (r : ℂ)⁻¹ • f' r -
          (ν ^ 2 / (r : ℂ) ^ 2) • f r) +
        ((k : ℂ) ^ 2) • (((r : ℂ) * besselJ ν (k * r)) • f r)) r := by
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hJ := hasDerivAt_besselJ_mul ν hk hr
  have hG := hasDerivAt_mul_deriv_besselJ_mul ν hk hr
  have hid : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 r := (hasDerivAt_id (r : ℂ)).comp_ofReal
  have h1 := ((hid.mul hJ).smul hf').sub (hG.smul hf)
  have hWeq : (fun r : ℝ => (r : ℂ) • (besselJ ν (k * r) • f' r -
      ((k : ℂ) * deriv (besselJ ν) (k * r)) • f r)) =
      fun r : ℝ => ((r : ℂ) * besselJ ν (k * r)) • f' r -
        ((r : ℂ) * k * deriv (besselJ ν) (k * r)) • f r := by
    funext r
    simp only [smul_sub, smul_smul]
    congr 2
    ring
  rw [hWeq]
  refine h1.congr_deriv ?_
  have e1 : (r : ℂ) * besselJ ν (k * r) * (r : ℂ)⁻¹ = besselJ ν (k * r) := by field_simp
  have e2 : (r : ℂ) * besselJ ν (k * r) * (ν ^ 2 / (r : ℂ) ^ 2) =
      (ν ^ 2 / r - k ^ 2 * r) * besselJ ν (k * r) + k ^ 2 * (r * besselJ ν (k * r)) := by
    field_simp
    ring
  simp only [Pi.mul_apply, smul_add, smul_sub, smul_smul, one_mul]
  rw [e1, e2]
  module

end SFIT.Hankel
