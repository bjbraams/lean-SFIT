/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Mellin.Basic.GammaConstants
public import SFIT.Mellin.Basic.FoxH
public import TauCeti.Analysis.SpecialFunctions.Gamma.Log
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Gamma-function estimates and convergence of Mellin–Barnes integrals

Sector Stirling estimates for Gamma ratios and for sums of `log Γ(α s + a)` (TauCeti's
holomorphic `TauCeti.logGamma`), the vertical-line Stirling estimate, and the exponential decay
of Fox's `H` kernel on vertical lines, which gives absolute convergence of the Mellin–Barnes
integral for `|Im w| < (π/2) Δ`. The constants `κ`, `h`, `ϑ`, `log A₀` are
`SFIT.Mellin.gammaKappa`, `gammaH`, `gammaTheta`, `gammaLogA₀`. The sector filter is
`cobounded ℂ ⊓ 𝓟 {z | |arg z| ≤ π - δ}`; eventually there every argument `α s + a` lies in the
slit plane, so no junk value of `logGamma` intervenes.

GAPS.md, entries 7.1 and 7.2 (synopsis 7.1, 7.2): PK, §2.1.2–2.1.3, (2.1.8)–(2.1.18),
pp. 31–36, and §2.4, (2.4.3)–(2.4.6), pp. 62–64.

## Main results

* `SFIT.Mellin.isBigO_Gamma_div_stirling_sub_one`, `..._vertical`: Stirling (admitted).
* `SFIT.Mellin.isBigO_Gamma_add_div_Gamma_add_sub_one`: Gamma ratios (admitted).
* `SFIT.Mellin.isBigO_sum_logGamma_sub`: the generalized Stirling formula (admitted).
* `SFIT.Mellin.exists_norm_foxHKernel_vertical_le`,
  `SFIT.Mellin.integrable_foxHKernel_mul_cexp`: convergence on vertical lines (admitted).
-/

public section

open Set Filter Complex Asymptotics MeasureTheory Bornology

namespace SFIT.Mellin

/-- Multiplicative Stirling on a sector (GAPS entry 7.1 (i); synopsis 7.1): for `0 < δ < π`,
`Γ(z) / (√(2π) z^{z-1/2} e^{-z}) - 1 = O(|z|⁻¹)` as `|z| → ∞` in `|arg z| ≤ π - δ`. PK,
(2.1.8), p. 31. -/
theorem isBigO_Gamma_div_stirling_sub_one {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    (fun z : ℂ => Gamma z / (Real.sqrt (2 * Real.pi) * z ^ (z - 1 / 2) * cexp (-z)) - 1)
      =O[cobounded ℂ ⊓ 𝓟 {z | |z.arg| ≤ Real.pi - δ}] fun z => ‖z‖⁻¹ := by
  sorry

/-- Vertical Stirling (GAPS entry 7.1 (i); synopsis 7.1): uniformly for `σ` in a compact
interval `[σ₁, σ₂]`,
`|Γ(σ + iτ)| / (√(2π) |τ|^{σ-1/2} e^{-π|τ|/2}) - 1 = O(|τ|⁻¹)` as `|τ| → ∞`. PK, (2.1.13),
p. 33. -/
theorem isBigO_norm_Gamma_div_vertical_sub_one (σ₁ σ₂ : ℝ) :
    (fun p : ℝ × ℝ => ‖Gamma (p.1 + p.2 * I)‖ /
        (Real.sqrt (2 * Real.pi) * |p.2| ^ (p.1 - 1 / 2) * Real.exp (-(Real.pi * |p.2| / 2))) - 1)
      =O[𝓟 (Icc σ₁ σ₂) ×ˢ cocompact ℝ] fun p => |p.2|⁻¹ := by
  sorry

/-- Gamma ratios on a sector (GAPS entry 7.1 (ii); synopsis 7.1): for `0 < δ < π` and
`a, b ∈ ℂ`, `Γ(z+a) / (Γ(z+b) z^{a-b}) - 1 = O(|z|⁻¹)` as `|z| → ∞` in `|arg z| ≤ π - δ`. PK,
(2.1.16), p. 34. -/
theorem isBigO_Gamma_add_div_Gamma_add_sub_one {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (a b : ℂ) :
    (fun z : ℂ => Gamma (z + a) / (Gamma (z + b) * z ^ (a - b)) - 1)
      =O[cobounded ℂ ⊓ 𝓟 {z | |z.arg| ≤ Real.pi - δ}] fun z => ‖z‖⁻¹ := by
  sorry

/-- The generalized Stirling formula (GAPS entry 7.1 (iii); synopsis 7.1): for `α_r, β_r > 0`
and `a_r, b_r ∈ ℂ`, with `L(s) = ∑_r log Γ(α_r s + a_r) - ∑_r log Γ(β_r s + b_r)`,
`L(s) = -κ s log s + s(κ + log h) + (ϑ - 1/2) log s + log A₀ + O(|s|⁻¹)` as `|s| → ∞` in
`|arg s| ≤ π - δ`. PK, (2.1.18), p. 36 (the constant `A₀` computed there by summing shifted
Stirling formulas). -/
theorem isBigO_sum_logGamma_sub {p q : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (α : Fin p → ℝ) (hα : ∀ r, 0 < α r) (a : Fin p → ℂ)
    (β : Fin q → ℝ) (hβ : ∀ r, 0 < β r) (b : Fin q → ℂ) :
    (fun s : ℂ => (∑ r, TauCeti.logGamma (α r * s + a r) -
        ∑ r, TauCeti.logGamma (β r * s + b r)) -
      (-(gammaKappa α β) * s * Complex.log s +
        s * (gammaKappa α β + Real.log (gammaH α β)) +
        (gammaTheta a b - 1 / 2) * Complex.log s + gammaLogA₀ α a β b))
      =O[cobounded ℂ ⊓ 𝓟 {s | |s.arg| ≤ Real.pi - δ}] fun s => ‖s‖⁻¹ := by
  sorry

/-- Decay of the Fox `H` kernel on vertical lines (GAPS entry 7.2 (i); synopsis 7.2): for valid
parameters and a line `Re s = c` carrying no pole of a numerator Gamma factor, there are `C, K`
with `|K(c + iτ)| ≤ C (1 + |τ|)^K e^{-(π/2) Δ |τ|}`. PK, (2.4.4), p. 63. -/
theorem exists_norm_foxHKernel_vertical_le {P : FoxHParameters} (hP : P.Valid) {c : ℝ}
    (hc : P.LineAvoidsPoles c) :
    ∃ C K : ℝ, ∀ τ : ℝ, ‖foxHKernel P (c + τ * I)‖ ≤
      C * (1 + |τ|) ^ K * Real.exp (-(Real.pi / 2 * P.delta * |τ|)) := by
  sorry

/-- Absolute convergence of the vertical Mellin–Barnes integral (GAPS entry 7.2 (i); synopsis
7.2): for valid parameters with `Δ > 0`, a line `Re s = c` avoiding the numerator poles and
`|Im w| < (π/2) Δ` (`z = e^w`), `τ ↦ K(c + iτ) e^{-(c+iτ) w}` is integrable. PK, (2.4.5),
p. 63. -/
theorem integrable_foxHKernel_mul_cexp {P : FoxHParameters} (hP : P.Valid) {c : ℝ}
    (hc : P.LineAvoidsPoles c) (hΔ : 0 < P.delta) {w : ℂ}
    (hw : |w.im| < Real.pi / 2 * P.delta) :
    Integrable fun τ : ℝ => foxHKernel P (c + τ * I) * cexp (-((c + τ * I) * w)) := by
  sorry

end SFIT.Mellin
