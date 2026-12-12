/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.FractionalIntegral.Basic
public import SFIT.FractionalIntegral.Injectivity
public import SFIT.FractionalIntegral.AbsolutelyContinuous

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# The Abel integral equation

For `0 < re α < 1`, the Abel equation `I^α_{a+} f = φ` on `(a, b)`, with `f` and `φ` integrable
on `(a, b)` and complex valued. Uniqueness of solutions,
`ae_eq_riemannLiouvilleDeriv_of_riemannLiouvilleIntegral_ae_eq` (GAPS entry 13.6(i)), holds for
every `0 < re α` and vector-valued data and is in `SFIT.FractionalIntegral.Injectivity`.

## Main results

* `riemannLiouvilleDeriv_eq_deriv`: for `re α < 1`, `D^α_{a+} = (d/dx) I^{1-α}_{a+}`.
* `riemannLiouvilleIntegral_deriv_ae_eq`: the composition rule
  `I^α_{a+} g' = φ - g(a) (x - a)^{α-1} / Γ(α)` for an absolutely continuous `g` equal almost
  everywhere to `I^{1-α}_{a+} φ` (GAPS entry 13.6(ii); synopsis 13.7).
* `exists_riemannLiouvilleIntegral_eq_iff`: solvability, the equation has an integrable
  solution if and only if `I^{1-α}_{a+} φ` agrees almost everywhere with an absolutely continuous
  function vanishing at `a` (GAPS entry 13.6(iii); synopsis 13.7).
* `integrableOn_abelSolution`, `riemannLiouvilleIntegral_abelSolution`: the explicit solution
  `abelSolution` for absolutely continuous `φ` (GAPS entry 13.6(iv)).
* `integrableOn_marchaudIntegrand`, `riemannLiouvilleDeriv_eq_marchaud`: the Marchaud form of
  `D^α_{a+} φ` for `C¹` data (GAPS entry 13.6(v)), admitted.

The proofs of (ii) and (iii) port lean-CKMA's `CKMA.fractionalIntegral_deriv_inverse` and
`CKMA.mem_range_fractionalIntegral_iff` (`CKMA/Analysis/IntegralEquation/FractionalIntegral.lean`,
real orders in `(0, 1)`, real data, lower limit `0`) to complex orders, a general lower limit
and complex data. The restriction to complex data comes from the fundamental theorem of calculus
for absolutely continuous functions, which is available for real and complex values only.

GAPS 13.6 (family 13.6, 13.7), Synopsis 13.6 and 13.7; Rubin, §2.1.1, Theorem 2.5, p. 38,
Theorem 2.7 and Remark 2.8, p. 39, and Remark 2.9 and Proposition 2.10, p. 39.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace SFIT.FractionalIntegral

/-- For `0 < re α < 1` the Riemann–Liouville derivative is a single derivative of
`I^{1-α}_{a+}`. GAPS and Synopsis 13.6. -/
theorem riemannLiouvilleDeriv_eq_deriv {α : ℂ} (hα1 : α.re < 1) (a : ℝ) (φ : ℝ → ℂ) :
    riemannLiouvilleDeriv α a φ = deriv (riemannLiouvilleIntegral (1 - α) a φ) := by
  have h0 : ⌊α.re⌋₊ = 0 := Nat.floor_eq_zero.mpr hα1
  rw [riemannLiouvilleDeriv_def, h0, zero_add, iteratedDeriv_one, Nat.cast_one]

/-- The order-one integral of the derivative of an absolutely continuous function.
GAPS and Synopsis 13.6. -/
private theorem riemannLiouvilleIntegral_one_deriv {a b : ℝ} {g : ℝ → ℂ}
    (hg : AbsolutelyContinuousOnInterval g a b) {t : ℝ} (ht : t ∈ Icc a b) :
    riemannLiouvilleIntegral 1 a (deriv g) t = g t - g a := by
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
    exact Icc_subset_Icc le_rfl ht.2
  rw [riemannLiouvilleIntegral_one,
    integral_deriv_eq_sub_of_absolutelyContinuousOnInterval (hg.mono hsub)]

/-- The composition rule: let `0 < re α < 1`, `φ` integrable on `(a, b)`, and `g`
absolutely continuous on `[a, b]` with `g = I^{1-α}_{a+} φ` almost everywhere on `(a, b)`. Then
`I^α_{a+} g' = φ - g(a) (x - a)^{α-1} / Γ(α)` almost everywhere on `(a, b)`. With `g(a) = 0` this
is the inversion of the Abel equation. Synopsis 13.7; GAPS entry 13.6(ii); Rubin, Remark 2.9 and
Proposition 2.10, p. 39. -/
theorem riemannLiouvilleIntegral_deriv_ae_eq {α : ℂ} (hα0 : 0 < α.re) (hα1 : α.re < 1)
    {a b : ℝ} {φ g : ℝ → ℂ} (hφ : IntegrableOn φ (Ioo a b))
    (hg : AbsolutelyContinuousOnInterval g a b)
    (heq : g =ᵐ[volume.restrict (Ioo a b)] riemannLiouvilleIntegral (1 - α) a φ) :
    riemannLiouvilleIntegral α a (deriv g) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ φ x - g a / Complex.Gamma α * ((x - a : ℝ) : ℂ) ^ (α - 1) := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty (not_lt.mpr hba), Filter.EventuallyEq]
  have h1α : 0 < (1 - α).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  set p : ℝ → ℂ := fun x ↦ ((x - a : ℝ) : ℂ) ^ (α - 1)
  set c : ℂ := g a / Complex.Gamma α
  have hu : IntegrableOn (deriv g) (Ioo a b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).1
      (intervalIntegrable_deriv_of_absolutelyContinuousOnInterval hg)
  have hp : IntegrableOn p (Ioo a b) := integrableOn_sub_cpow hα0 a b
  have hψ : IntegrableOn (φ - c • p) (Ioo a b) := hφ.sub (hp.smul c)
  have hIu : IntegrableOn (riemannLiouvilleIntegral α a (deriv g)) (Ioo a b) :=
    integrableOn_riemannLiouvilleIntegral hα0 hu
  -- `I^{1-α}` of the power is the constant `g a`.
  have hIp : ∀ x ∈ Ioo a b, riemannLiouvilleIntegral (1 - α) a (c • p) x = g a := by
    intro x hx
    rw [riemannLiouvilleIntegral_smul, riemannLiouvilleIntegral_sub_cpow h1α hα0 hx.1,
      sub_add_cancel, Complex.Gamma_one, sub_self, Complex.cpow_zero, smul_eq_mul]
    rw [div_one, mul_one]
    exact div_mul_cancel₀ _ (Complex.Gamma_ne_zero_of_re_pos hα0)
  -- `I^{1-α} (I^α g' - ψ) = 0` almost everywhere.
  have hsemi := riemannLiouvilleIntegral_riemannLiouvilleIntegral_ae h1α hα0 hu
  rw [sub_add_cancel] at hsemi
  have hzero : riemannLiouvilleIntegral (1 - α) a
      (riemannLiouvilleIntegral α a (deriv g) - (φ - c • p)) =ᵐ[volume.restrict (Ioo a b)] 0 := by
    filter_upwards [riemannLiouvilleIntegral_sub_ae h1α hIu hψ,
      riemannLiouvilleIntegral_sub_ae h1α hφ (hp.smul c), hsemi, heq,
      ae_restrict_mem measurableSet_Ioo] with x h1 h2 h3 h4 hx
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, riemannLiouvilleIntegral_one_deriv hg
      ⟨hx.1.le, hx.2.le⟩, hIp x hx, ← h4, Pi.zero_apply]
    ring
  filter_upwards [ae_eq_zero_of_riemannLiouvilleIntegral h1α (hIu.sub hψ) hzero] with x hx
  simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero] using hx

/-- Solvability of the Abel equation: for `0 < re α < 1` and `φ` integrable on `(a, b)`, the
equation `I^α_{a+} f = φ` has a solution `f` integrable on `(a, b)` if and only if
`I^{1-α}_{a+} φ` agrees almost everywhere on `(a, b)` with a function `g` absolutely continuous
on `[a, b]` with `g a = 0`. GAPS 13.6(iii), Synopsis 13.7; Rubin, Theorem 2.7 and Remark 2.8,
p. 39. -/
theorem exists_riemannLiouvilleIntegral_eq_iff {α : ℂ} (hα0 : 0 < α.re) (hα1 : α.re < 1)
    {a b : ℝ} {φ : ℝ → ℂ} (hφ : IntegrableOn φ (Ioo a b)) :
    (∃ f, IntegrableOn f (Ioo a b) ∧
        riemannLiouvilleIntegral α a f =ᵐ[volume.restrict (Ioo a b)] φ) ↔
      ∃ g : ℝ → ℂ, AbsolutelyContinuousOnInterval g a b ∧ g a = 0 ∧
        g =ᵐ[volume.restrict (Ioo a b)] riemannLiouvilleIntegral (1 - α) a φ := by
  rcases le_or_gt b a with hba | hab
  · have hz : volume.restrict (Ioo a b) = 0 := by simp [Ioo_eq_empty (not_lt.mpr hba)]
    refine iff_of_true ⟨0, by simp [IntegrableOn, hz], by simp [hz, Filter.EventuallyEq]⟩
      ⟨fun x ↦ ∫ _ in a..x, (0 : ℂ),
        absolutelyContinuousOnInterval_intervalIntegral intervalIntegrable_const left_mem_uIcc,
        intervalIntegral.integral_same, by simp [hz, Filter.EventuallyEq]⟩
  have h1α : 0 < (1 - α).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  constructor
  · rintro ⟨f, hf, hfeq⟩
    have hfI : IntervalIntegrable f volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hf
    refine ⟨fun x ↦ ∫ y in a..x, f y,
      absolutelyContinuousOnInterval_intervalIntegral hfI left_mem_uIcc,
      intervalIntegral.integral_same, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [← riemannLiouvilleIntegral_congr_ae hfeq ⟨hx.1.le, hx.2.le⟩,
      riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_one_le h1α hα0 (by simp) hx.1.le
        (hf.mono_set (Ioo_subset_Ioo_right hx.2.le)), sub_add_cancel,
      riemannLiouvilleIntegral_one]
  · rintro ⟨g, hg, hg0, heq⟩
    refine ⟨deriv g, (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).1
      (intervalIntegrable_deriv_of_absolutelyContinuousOnInterval hg), ?_⟩
    filter_upwards [riemannLiouvilleIntegral_deriv_ae_eq hα0 hα1 hφ hg heq] with x hx
    rw [hx, hg0, zero_div, zero_mul, sub_zero]

/-- `abelSolution` as a multiple of the power `(x - a) ^ ((1 - α) - 1)` plus
`I^{1-α}_{a+} φ'`. GAPS 13.6(iv), Synopsis 13.6. -/
private theorem abelSolution_eq_add (α : ℂ) (a : ℝ) (φ : ℝ → ℂ) :
    abelSolution α a φ = ((Complex.Gamma (1 - α))⁻¹ * φ a) •
        (fun x : ℝ ↦ ((x - a : ℝ) : ℂ) ^ ((1 - α) - 1)) +
      riemannLiouvilleIntegral (1 - α) a (deriv φ) := by
  funext x
  simp only [abelSolution_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    riemannLiouvilleIntegral_def, sub_sub_cancel_left]
  ring

/-- The explicit solution of the Abel equation is integrable: for `re α < 1` and `φ` absolutely
continuous on `[a, b]`, `abelSolution α a φ` is integrable on `(a, b)`. GAPS 13.6(iv),
Synopsis 13.6; Rubin, Theorem 2.7, p. 39. -/
theorem integrableOn_abelSolution {α : ℂ} (hα1 : α.re < 1) {a b : ℝ}
    {φ : ℝ → ℂ} (hφ : AbsolutelyContinuousOnInterval φ a b) :
    IntegrableOn (abelSolution α a φ) (Ioo a b) := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty (not_lt.mpr hba)]
  have h1α : 0 < (1 - α).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  have hu : IntegrableOn (deriv φ) (Ioo a b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).1
      (intervalIntegrable_deriv_of_absolutelyContinuousOnInterval hφ)
  rw [abelSolution_eq_add]
  exact ((integrableOn_sub_cpow h1α a b).smul _).add
    (integrableOn_riemannLiouvilleIntegral h1α hu)

/-- The explicit solution of the Abel equation: for `0 < re α < 1` and `φ` absolutely
continuous on `[a, b]`, `I^α_{a+} (abelSolution α a φ) = φ` almost everywhere on `(a, b)`, where
`abelSolution α a φ x = Γ(1-α)⁻¹ ((x - a)^{-α} φ(a) + ∫_a^x (x - y)^{-α} φ'(y) dy)`.
GAPS 13.6(iv), Synopsis 13.6; Rubin, Theorem 2.7, p. 39. -/
theorem riemannLiouvilleIntegral_abelSolution {α : ℂ} (hα0 : 0 < α.re) (hα1 : α.re < 1)
    {a b : ℝ} {φ : ℝ → ℂ} (hφ : AbsolutelyContinuousOnInterval φ a b) :
    riemannLiouvilleIntegral α a (abelSolution α a φ) =ᵐ[volume.restrict (Ioo a b)] φ := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty (not_lt.mpr hba), Filter.EventuallyEq]
  have h1α : 0 < (1 - α).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  set c : ℂ := (Complex.Gamma (1 - α))⁻¹ * φ a
  set p : ℝ → ℂ := fun x ↦ ((x - a : ℝ) : ℂ) ^ ((1 - α) - 1)
  have hu : IntegrableOn (deriv φ) (Ioo a b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).1
      (intervalIntegrable_deriv_of_absolutelyContinuousOnInterval hφ)
  have hp : IntegrableOn p (Ioo a b) := integrableOn_sub_cpow h1α a b
  have hI : IntegrableOn (riemannLiouvilleIntegral (1 - α) a (deriv φ)) (Ioo a b) :=
    integrableOn_riemannLiouvilleIntegral h1α hu
  have hc : c * Complex.Gamma (1 - α) = φ a := by
    rw [mul_comm]; exact mul_inv_cancel_left₀ (Complex.Gamma_ne_zero_of_re_pos h1α) (φ a)
  rw [abelSolution_eq_add]
  filter_upwards [riemannLiouvilleIntegral_add_ae hα0 (hp.smul c) hI,
    riemannLiouvilleIntegral_riemannLiouvilleIntegral_ae hα0 h1α hu,
    ae_restrict_mem measurableSet_Ioo] with x h1 h2 hx
  rw [h1, Pi.add_apply, h2, add_sub_cancel, riemannLiouvilleIntegral_one_deriv hφ
    ⟨hx.1.le, hx.2.le⟩, riemannLiouvilleIntegral_smul, riemannLiouvilleIntegral_sub_cpow hα0 h1α
    hx.1, add_sub_cancel, Complex.Gamma_one, sub_self, Complex.cpow_zero, smul_eq_mul, div_one,
    mul_one, hc]
  ring

/-- The Marchaud integrand is integrable: for `0 < re α < 1`, `a < x < b` and `φ` continuously
differentiable on `[a, b]`, `y ↦ (φ(x) - φ(y)) / (x - y)^{1+α}` is integrable on `(a, x)`.
GAPS 13.6(v), Synopsis 13.6; Rubin, (2.1.10) and Theorem 2.7, pp. 37–39. -/
theorem integrableOn_marchaudIntegrand {α : ℂ} (hα0 : 0 < α.re) (hα1 : α.re < 1)
    {a b : ℝ} {φ : ℝ → ℂ} (hφ : ContDiffOn ℝ 1 φ (Icc a b)) {x : ℝ} (hx : x ∈ Ioo a b) :
    IntegrableOn (fun y ↦ (φ x - φ y) / ((x - y : ℝ) : ℂ) ^ (1 + α)) (Ioo a x) := by
  -- BLOCKED: needs the bound `‖φ x - φ y‖ ≤ C (x - y)` from the mean value inequality and
  -- integrability of `(x - y)^{-re α}`.
  sorry

/-- The Marchaud form of the Riemann–Liouville derivative: for `0 < re α < 1`, `a < x < b` and
`φ` continuously differentiable on `[a, b]`,
`D^α_{a+} φ (x) = φ(x) / (Γ(1-α) (x - a)^α) + α / Γ(1-α) ∫_a^x (φ(x) - φ(y)) / (x - y)^{1+α} dy`.
GAPS 13.6(v), Synopsis 13.6; Rubin, (2.1.10) and Theorem 2.7, pp. 37–39. -/
theorem riemannLiouvilleDeriv_eq_marchaud {α : ℂ} (hα0 : 0 < α.re) (hα1 : α.re < 1)
    {a b : ℝ} {φ : ℝ → ℂ} (hφ : ContDiffOn ℝ 1 φ (Icc a b)) {x : ℝ} (hx : x ∈ Ioo a b) :
    riemannLiouvilleDeriv α a φ x =
      φ x / (Complex.Gamma (1 - α) * ((x - a : ℝ) : ℂ) ^ α) +
        α / Complex.Gamma (1 - α) *
          ∫ y in a..x, (φ x - φ y) / ((x - y : ℝ) : ℂ) ^ (1 + α) := by
  -- BLOCKED: the Marchaud formula is a singular integral of `φ(x) - φ(y)`, not a short
  -- consequence of the already proved fundamental theorem.
  sorry

end SFIT.FractionalIntegral
