/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The constants of the asymptotics of gamma products

For `P(s) = ∏_{r ≤ p} Γ(α_r s + a_r) / ∏_{r ≤ q} Γ(β_r s + b_r)` with `α_r, β_r > 0`, Paris and
Kaminski put
`κ = ∑ β_r - ∑ α_r`, `h = ∏ α_r^{α_r} ∏ β_r^{-β_r}`, `ϑ = ∑ a_r - ∑ b_r + (q - p + 1)/2`,
and the constant `A₀ = (2π)^{(p-q)/2} ∏ α_r^{a_r - 1/2} ∏ β_r^{1/2 - b_r}`, so that
`log P(s) = -κ s log s + s (κ + log h) + (ϑ - 1/2) log s + log A₀ + O(1/s)` on closed
subsectors of `|arg s| < π`. These are small explicit definitions; the expansion itself is
GAPS entry 7.1. The value of `log A₀` is recorded as an explicit sum of logarithms.

GAPS.md, entry 7.1 (synopsis 7.1): PK, §2.2.1, pp. 35–36, with the parameters (2.2.2).

## Main definitions

* `SFIT.Mellin.gammaKappa`, `SFIT.Mellin.gammaH`, `SFIT.Mellin.gammaTheta`,
  `SFIT.Mellin.gammaLogA₀`.

## Main results

* `SFIT.Mellin.gammaH_pos`: `h > 0`.
* `SFIT.Mellin.gammaKappa_Gamma`, `SFIT.Mellin.gammaH_Gamma`, `SFIT.Mellin.gammaTheta_Gamma`,
  `SFIT.Mellin.gammaLogA₀_Gamma`: the constants of the single factor `Γ(s)`.
-/

public section

open Complex

namespace SFIT.Mellin

variable {p q : ℕ}

/-- The constant `κ = ∑_{r ≤ q} β_r - ∑_{r ≤ p} α_r` (PK, (2.2.2), p. 35). GAPS 7.1,
Synopsis 7.1. -/
@[expose]
noncomputable def gammaKappa (α : Fin p → ℝ) (β : Fin q → ℝ) : ℝ :=
  ∑ r, β r - ∑ r, α r

/-- The coefficient `κ` is the difference of the two weight sums.
GAPS 7.1, Synopsis 7.1. -/
theorem gammaKappa_def (α : Fin p → ℝ) (β : Fin q → ℝ) :
    gammaKappa α β = ∑ r, β r - ∑ r, α r :=
  rfl

/-- The constant `h = ∏_{r ≤ p} α_r^{α_r} ∏_{r ≤ q} β_r^{-β_r}` (PK, (2.2.2), p. 35). GAPS 7.1,
Synopsis 7.1. -/
@[expose]
noncomputable def gammaH (α : Fin p → ℝ) (β : Fin q → ℝ) : ℝ :=
  (∏ r, α r ^ α r) * ∏ r, β r ^ (-β r)

/-- The scale `h` multiplies the powers of the weights with opposite signs in the exponents.
GAPS 7.1, Synopsis 7.1. -/
theorem gammaH_def (α : Fin p → ℝ) (β : Fin q → ℝ) :
    gammaH α β = (∏ r, α r ^ α r) * ∏ r, β r ^ (-β r) :=
  rfl

/-- `h > 0` for positive weights. GAPS 7.1, Synopsis 7.1. -/
theorem gammaH_pos {α : Fin p → ℝ} {β : Fin q → ℝ} (hα : ∀ r, 0 < α r) (hβ : ∀ r, 0 < β r) :
    0 < gammaH α β :=
  mul_pos (Finset.prod_pos fun r _ => Real.rpow_pos_of_pos (hα r) _)
    (Finset.prod_pos fun r _ => Real.rpow_pos_of_pos (hβ r) _)

/-- The constant `ϑ = ∑_{r ≤ p} a_r - ∑_{r ≤ q} b_r + (q - p + 1)/2` (PK, (2.2.2), p. 35). GAPS 7.1,
Synopsis 7.1. -/
@[expose]
noncomputable def gammaTheta (a : Fin p → ℂ) (b : Fin q → ℂ) : ℂ :=
  ∑ r, a r - ∑ r, b r + ((q : ℂ) - p + 1) / 2

/-- The exponent `ϑ` combines the difference of shift sums with the half-integer correction.
GAPS 7.1, Synopsis 7.1. -/
theorem gammaTheta_def (a : Fin p → ℂ) (b : Fin q → ℂ) :
    gammaTheta a b = ∑ r, a r - ∑ r, b r + ((q : ℂ) - p + 1) / 2 :=
  rfl

/-- The constant `log A₀ = ((p - q)/2) log 2π + ∑ (a_r - 1/2) log α_r - ∑ (b_r - 1/2) log
β_r`, the logarithm of `A₀ = (2π)^{(p-q)/2} ∏ α_r^{a_r - 1/2} ∏ β_r^{1/2 - b_r}` (PK, §2.2.1,
pp. 35–36). GAPS 7.1, Synopsis 7.1. -/
@[expose]
noncomputable def gammaLogA₀ (α : Fin p → ℝ) (a : Fin p → ℂ) (β : Fin q → ℝ) (b : Fin q → ℂ) :
    ℂ :=
  ((p : ℂ) - q) / 2 * Real.log (2 * Real.pi) + ∑ r, (a r - 1 / 2) * Real.log (α r) -
    ∑ r, (b r - 1 / 2) * Real.log (β r)

/-- The leading logarithmic constant uses real logarithms of the weights.
GAPS 7.1, Synopsis 7.1. -/
theorem gammaLogA₀_def (α : Fin p → ℝ) (a : Fin p → ℂ) (β : Fin q → ℝ) (b : Fin q → ℂ) :
    gammaLogA₀ α a β b = ((p : ℂ) - q) / 2 * Real.log (2 * Real.pi) +
      ∑ r, (a r - 1 / 2) * Real.log (α r) - ∑ r, (b r - 1 / 2) * Real.log (β r) :=
  rfl

/-- For the single factor `Γ(s)` (`p = 1`, `q = 0`, `α = 1`) the constant `κ` is `-1`, as in
Stirling's formula. GAPS 7.1, Synopsis 7.1. -/
theorem gammaKappa_Gamma : gammaKappa ![(1 : ℝ)] ![] = -1 := by
  simp [gammaKappa_def]

/-- For the single factor `Γ(s)` the constant `h` is `1`. GAPS 7.1, Synopsis 7.1. -/
theorem gammaH_Gamma : gammaH ![(1 : ℝ)] ![] = 1 := by
  simp [gammaH_def]

/-- For the single factor `Γ(s)` (`a = 0`) the constant `ϑ` is `0`. GAPS 7.1, Synopsis 7.1. -/
theorem gammaTheta_Gamma : gammaTheta ![(0 : ℂ)] ![] = 0 := by
  simp [gammaTheta_def]

/-- For the single factor `Γ(s)` the constant `log A₀` is `½ log 2π`, as in Stirling's formula.
GAPS 7.1, Synopsis 7.1. -/
theorem gammaLogA₀_Gamma :
    gammaLogA₀ ![(1 : ℝ)] ![(0 : ℂ)] ![] ![] = 1 / 2 * Real.log (2 * Real.pi) := by
  simp [gammaLogA₀_def]

end SFIT.Mellin
