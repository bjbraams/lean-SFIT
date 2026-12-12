/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Fox's `H`-function on vertical lines

Fox's `H`-function is the Mellin–Barnes integral
`H(z) = (2πi)⁻¹ ∫_L K(s) z^{-s} ds` of the kernel
`K(s) = ∏_{j < m} Γ(b_j + β_j s) ∏_{j < n} Γ(1 - a_j - α_j s) /
  (∏_{j ≥ m} Γ(1 - b_j - β_j s) ∏_{j ≥ n} Γ(a_j + α_j s))`
with weights `α_j, β_j > 0`, in the convention of the synopsis (`z^{-s}` and `Γ(b_j + β_j s)`,
so that the kernel is the Mellin transform; Paris–Kaminski use `z^s` and `Γ(b_j - β_j s)`, which
agrees after `s ↦ -s`). The reciprocal Gamma factors of the denominator are written as
`(Gamma _)⁻¹`, which is entire (Lean's `Γ` vanishes at its poles), so the kernel is defined
everywhere and has poles only at poles of numerator factors.

Indices begin at zero in both parameter families.
The integral is taken on a vertical line `Re s = c` in the logarithmic variable `w = log z`
(`z^{-s} = e^{-sw}`), so that `|Im w|` may exceed `π`. It is a Bochner integral and hence `0`
where the integrand is not integrable; every theorem about it assumes the convergence region
`|Im w| < (π/2) Δ`, hence `Δ > 0`, and avoids numerator poles (GAPS entry 7.2).

GAPS.md, Definitions needed for section 7; entries 7.2 and 7.9 (iv) (synopsis 7.2, 7.11):
PK, §2.4, (2.4.1)–(2.4.6), pp. 63–66.

## Main definitions

* `SFIT.Mellin.FoxHParameters`: parameters `(a_j, α_j)`, `(b_j, β_j)` and the counts `m, n`.
* `SFIT.Mellin.FoxHParameters.Valid`: `m ≤ q`, `n ≤ p` and positive weights.
* `SFIT.Mellin.foxHKernel`: the gamma-ratio kernel `K(s)`.
* `SFIT.Mellin.FoxHParameters.delta`: `Δ = ∑_{j < n} α_j - ∑_{j ≥ n} α_j + ∑_{j < m} β_j -
  ∑_{j ≥ m} β_j`.
* `SFIT.Mellin.FoxHParameters.LineAvoidsPoles`: no numerator pole on the line `Re s = c`.
* `SFIT.Mellin.foxHLine`: the vertical-line integral in the logarithmic variable.
-/

public section

open Complex MeasureTheory

namespace SFIT.Mellin

/-- Parameters of Fox's `H`-function `H^{m,n}_{p,q}`: upper pairs `(a_j, α_j)`, `j < p`, lower
pairs `(b_j, β_j)`, `j < q`, and the numbers `m`, `n` of lower and upper parameters whose Gamma
factors stand in the numerator. GAPS 7.9, Synopsis 7.11. -/
structure FoxHParameters where
  /-- The number of upper parameters. GAPS 7.9, Synopsis 7.11. -/
  p : ℕ
  /-- The number of lower parameters. GAPS 7.9, Synopsis 7.11. -/
  q : ℕ
  /-- The number of lower parameters with a numerator factor `Γ(b_j + β_j s)`.
  GAPS 7.9, Synopsis 7.11. -/
  m : ℕ
  /-- The number of upper parameters with a numerator factor `Γ(1 - a_j - α_j s)`.
  GAPS 7.9, Synopsis 7.11. -/
  n : ℕ
  /-- The upper parameters `a_j`. GAPS 7.9, Synopsis 7.11. -/
  a : Fin p → ℂ
  /-- The upper weights `α_j`. GAPS 7.9, Synopsis 7.11. -/
  α : Fin p → ℝ
  /-- The lower parameters `b_j`. GAPS 7.9, Synopsis 7.11. -/
  b : Fin q → ℂ
  /-- The lower weights `β_j`. GAPS 7.9, Synopsis 7.11. -/
  β : Fin q → ℝ

namespace FoxHParameters

/-- Validity: `m ≤ q`, `n ≤ p`, and all weights positive. GAPS 7.9, Synopsis 7.11. -/
@[expose]
def Valid (P : FoxHParameters) : Prop :=
  P.m ≤ P.q ∧ P.n ≤ P.p ∧ (∀ j, 0 < P.α j) ∧ ∀ j, 0 < P.β j

/-- Validity bounds the numerator counts and requires all weights to be positive.
GAPS 7.2, Synopsis 7.2 and 7.11. -/
theorem valid_def (P : FoxHParameters) :
    P.Valid ↔ P.m ≤ P.q ∧ P.n ≤ P.p ∧ (∀ j, 0 < P.α j) ∧ ∀ j, 0 < P.β j :=
  Iff.rfl

/-- The aperture `Δ = ∑_{j < n} α_j - ∑_{j ≥ n} α_j + ∑_{j < m} β_j - ∑_{j ≥ m} β_j`: the
vertical-line integral for valid parameters on a line avoiding numerator poles converges
absolutely for `|Im w| < (π/2) Δ` (PK, (2.4.5), p. 63). GAPS 7.9, Synopsis 7.11. -/
@[expose]
noncomputable def delta (P : FoxHParameters) : ℝ :=
  (∑ j : Fin P.p, if (j : ℕ) < P.n then P.α j else -P.α j) +
    ∑ j : Fin P.q, if (j : ℕ) < P.m then P.β j else -P.β j

/-- Weights contribute positively below their zero-based cutoff and negatively thereafter.
GAPS 7.2, Synopsis 7.2 and 7.11. -/
theorem delta_def (P : FoxHParameters) :
    P.delta = (∑ j : Fin P.p, if (j : ℕ) < P.n then P.α j else -P.α j) +
      ∑ j : Fin P.q, if (j : ℕ) < P.m then P.β j else -P.β j :=
  rfl

/-- The line `Re s = c` carries no pole of a numerator Gamma factor `Γ(b_j + β_j s)`, `j < m`,
or `Γ(1 - a_j - α_j s)`, `j < n`. The reciprocal Gamma factors are entire and impose no
condition. GAPS 7.9, Synopsis 7.11. -/
@[expose]
def LineAvoidsPoles (P : FoxHParameters) (c : ℝ) : Prop :=
  (∀ j : Fin P.q, (j : ℕ) < P.m → ∀ k : ℕ, ∀ τ : ℝ, P.b j + P.β j * (c + τ * I) ≠ -k) ∧
    ∀ j : Fin P.p, (j : ℕ) < P.n → ∀ k : ℕ, ∀ τ : ℝ, 1 - P.a j - P.α j * (c + τ * I) ≠ -k

/-- A line avoids numerator poles when no numerator argument is a nonpositive integer there.
GAPS 7.2, Synopsis 7.2 and 7.11. -/
theorem lineAvoidsPoles_def (P : FoxHParameters) (c : ℝ) :
    P.LineAvoidsPoles c ↔
      (∀ j : Fin P.q, (j : ℕ) < P.m → ∀ k : ℕ, ∀ τ : ℝ, P.b j + P.β j * (c + τ * I) ≠ -k) ∧
        ∀ j : Fin P.p, (j : ℕ) < P.n → ∀ k : ℕ, ∀ τ : ℝ, 1 - P.a j - P.α j * (c + τ * I) ≠ -k :=
  Iff.rfl

end FoxHParameters

/-- The Fox `H` kernel
`K(s) = ∏_{j<m} Γ(b_j + β_j s) ∏_{j<n} Γ(1 - a_j - α_j s) ∏_{j≥m} Γ(1 - b_j - β_j s)⁻¹
  ∏_{j≥n} Γ(a_j + α_j s)⁻¹` (synopsis 7.11; PK, (2.4.1), p. 63, after `s ↦ -s`). GAPS 7.9. -/
@[expose]
noncomputable def foxHKernel (P : FoxHParameters) (s : ℂ) : ℂ :=
  (∏ j : Fin P.q, if (j : ℕ) < P.m then Gamma (P.b j + P.β j * s)
      else (Gamma (1 - P.b j - P.β j * s))⁻¹) *
    ∏ j : Fin P.p, if (j : ℕ) < P.n then Gamma (1 - P.a j - P.α j * s)
      else (Gamma (P.a j + P.α j * s))⁻¹

/-- The Fox kernel splits into lower and upper products with reciprocal denominator factors.
GAPS 7.2, Synopsis 7.2 and 7.11. -/
theorem foxHKernel_def (P : FoxHParameters) (s : ℂ) :
    foxHKernel P s =
      (∏ j : Fin P.q, if (j : ℕ) < P.m then Gamma (P.b j + P.β j * s)
          else (Gamma (1 - P.b j - P.β j * s))⁻¹) *
        ∏ j : Fin P.p, if (j : ℕ) < P.n then Gamma (1 - P.a j - P.α j * s)
          else (Gamma (P.a j + P.α j * s))⁻¹ :=
  rfl

/-- Fox's `H`-function on the vertical line `Re s = c`, in the logarithmic variable `w = log z`:
`(2π)⁻¹ ∫ K(c + iτ) e^{-(c + iτ) w} dτ`, which is `(2πi)⁻¹ ∫_{(c)} K(s) z^{-s} ds`. A Bochner
integral, `0` where the integrand is not integrable. GAPS 7.9, Synopsis 7.11. -/
@[expose]
noncomputable def foxHLine (P : FoxHParameters) (c : ℝ) (w : ℂ) : ℂ :=
  (2 * Real.pi)⁻¹ * ∫ τ : ℝ, foxHKernel P (c + τ * I) * cexp (-((c + τ * I) * w))

/-- The vertical-line integral uses `e^{-sw}` with the logarithmic argument `w`.
GAPS 7.2, Synopsis 7.2 and 7.11. -/
theorem foxHLine_def (P : FoxHParameters) (c : ℝ) (w : ℂ) :
    foxHLine P c w =
      (2 * Real.pi)⁻¹ * ∫ τ : ℝ, foxHKernel P (c + τ * I) * cexp (-((c + τ * I) * w)) :=
  rfl

/-- The kernel of `H^{1,0}_{0,1}(z | (0, 1))` is `Γ(s)`. GAPS 7.9, Synopsis 7.11. -/
theorem foxHKernel_gamma (s : ℂ) :
    foxHKernel ⟨0, 1, 1, 0, ![], ![], ![0], ![1]⟩ s = Gamma s := by
  simp [foxHKernel_def]

end SFIT.Mellin
