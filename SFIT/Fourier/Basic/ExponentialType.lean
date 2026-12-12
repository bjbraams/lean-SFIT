/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Entire functions of exponential type

A function `F : ℂ → E` has *exponential type at most `τ`* if for every `ε > 0` there is a
constant `C` with `‖F z‖ ≤ C e^{(τ + ε)|z|}` for all `z`. This is the growth condition of the
Paley–Wiener theorem (Synopsis 2.8) and of the Paley–Wiener–Schwartz theorem (Synopsis 3.9).
Zayed, *Handbook of Function and Generalized Function Transformations*, Theorems 12.19 and 12.28,
pp. 243 and 253. `GAPS.md` section 2, "Definitions needed".

## Main definitions and results

* `SFIT.Fourier.HasExponentialTypeLE F τ`: the growth predicate.
* `SFIT.Fourier.hasExponentialTypeLE_iff`: its defining property.
* `SFIT.Fourier.HasExponentialTypeLE.mono`, `.add`, `.const_smul`, `.neg`: closure properties.
* `SFIT.Fourier.hasExponentialTypeLE_exp_mul`: `z ↦ e^{cz}` has type at most `‖c‖`.
-/

public noncomputable section

namespace SFIT.Fourier

variable {E : Type*} [NormedAddCommGroup E]

/-- **Exponential type at most `τ`**: for every `ε > 0` there is `C` such that
`‖F z‖ ≤ C e^{(τ + ε)‖z‖}` for all `z : ℂ`. Holomorphy is not part of the predicate; the
Paley–Wiener theorems assume it separately. For `τ < 0` only `F = 0` qualifies when `F` is
entire (by Liouville), but the predicate itself makes sense for every real `τ`. Zayed,
*Handbook of Function and Generalized Function Transformations*, Theorem 12.19, p. 243.
GAPS and Synopsis 2.8. -/
@[expose]
def HasExponentialTypeLE (F : ℂ → E) (τ : ℝ) : Prop :=
  ∀ ε > 0, ∃ C : ℝ, ∀ z : ℂ, ‖F z‖ ≤ C * Real.exp ((τ + ε) * ‖z‖)

/-- Type at most `τ` means an exponential bound at each rate above `τ`.
Synopsis 2.8, GAPS.md entry 2.8. Zayed, Theorem 12.19, p. 243. -/
theorem hasExponentialTypeLE_iff {F : ℂ → E} {τ : ℝ} :
    HasExponentialTypeLE F τ ↔
      ∀ ε > 0, ∃ C : ℝ, ∀ z : ℂ, ‖F z‖ ≤ C * Real.exp ((τ + ε) * ‖z‖) :=
  Iff.rfl

/-- Every positive increase in the rate yields a uniform bound.
Synopsis 2.8, GAPS.md entry 2.8. Zayed, Theorem 12.19, p. 243. -/
theorem HasExponentialTypeLE.exists_bound {F : ℂ → E} {τ : ℝ} (h : HasExponentialTypeLE F τ)
    {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ z : ℂ, ‖F z‖ ≤ C * Real.exp ((τ + ε) * ‖z‖) :=
  h ε hε

/-- A single bound `‖F z‖ ≤ C e^{τ‖z‖}` gives exponential type at most `τ`.
GAPS and Synopsis 2.8. -/
theorem hasExponentialTypeLE_of_bound {F : ℂ → E} {τ C : ℝ}
    (h : ∀ z : ℂ, ‖F z‖ ≤ C * Real.exp (τ * ‖z‖)) : HasExponentialTypeLE F τ := by
  intro ε hε
  refine ⟨max C 0, fun z => (h z).trans ?_⟩
  gcongr
  · exact le_max_left _ _
  · nlinarith [norm_nonneg z]

/-- Exponential type is monotone in the bound `τ`. GAPS and Synopsis 2.8. -/
theorem HasExponentialTypeLE.mono {F : ℂ → E} {τ τ' : ℝ} (h : HasExponentialTypeLE F τ)
    (hτ : τ ≤ τ') : HasExponentialTypeLE F τ' := by
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  refine ⟨max C 0, fun z => (hC z).trans ?_⟩
  gcongr
  exact le_max_left _ _

/-- A bounded function has exponential type at most `0`. GAPS and Synopsis 2.8. -/
theorem hasExponentialTypeLE_of_norm_le {F : ℂ → E} {C : ℝ} (h : ∀ z, ‖F z‖ ≤ C) :
    HasExponentialTypeLE F 0 :=
  hasExponentialTypeLE_of_bound fun z => by simpa using h z

/-- A common bound on exponential type is preserved by addition.
Synopsis 2.8, GAPS.md entry 2.8. Zayed, Theorem 12.19, p. 243. -/
theorem HasExponentialTypeLE.add {F G : ℂ → E} {τ : ℝ} (hF : HasExponentialTypeLE F τ)
    (hG : HasExponentialTypeLE G τ) : HasExponentialTypeLE (F + G) τ := by
  intro ε hε
  obtain ⟨C, hC⟩ := hF ε hε
  obtain ⟨D, hD⟩ := hG ε hε
  exact ⟨C + D, fun z => (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add (hC z) (hD z))⟩

/-- Constant complex factors preserve an exponential type bound.
Synopsis 2.8, GAPS.md entry 2.8. Zayed, Theorem 12.19, p. 243. -/
theorem HasExponentialTypeLE.const_smul [NormedSpace ℂ E] {F : ℂ → E} {τ : ℝ}
    (hF : HasExponentialTypeLE F τ)
    (c : ℂ) : HasExponentialTypeLE (c • F) τ := by
  intro ε hε
  obtain ⟨C, hC⟩ := hF ε hε
  refine ⟨‖c‖ * C, fun z => ?_⟩
  rw [Pi.smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC z) (norm_nonneg c)

/-- Negation preserves an exponential type bound.
Synopsis 2.8, GAPS.md entry 2.8. Zayed, Theorem 12.19, p. 243. -/
theorem HasExponentialTypeLE.neg {F : ℂ → E} {τ : ℝ} (hF : HasExponentialTypeLE F τ) :
    HasExponentialTypeLE (-F) τ := fun ε hε => by
  simpa only [Pi.neg_apply, norm_neg] using hF ε hε

/-- The zero function has every exponential type. GAPS and Synopsis 2.8. -/
@[simp]
theorem hasExponentialTypeLE_zero (τ : ℝ) : HasExponentialTypeLE (0 : ℂ → E) τ :=
  fun _ _ => ⟨0, fun z => by simp⟩

/-- The exponential `z ↦ e^{cz}` has exponential type at most `‖c‖`. GAPS and Synopsis 2.8. -/
theorem hasExponentialTypeLE_exp_mul (c : ℂ) :
    HasExponentialTypeLE (fun z => Complex.exp (c * z)) ‖c‖ :=
  hasExponentialTypeLE_of_bound (C := 1) fun z => by
    rw [Complex.norm_exp, one_mul]
    gcongr
    exact (Complex.re_le_norm _).trans (norm_mul_le _ _)

end SFIT.Fourier
