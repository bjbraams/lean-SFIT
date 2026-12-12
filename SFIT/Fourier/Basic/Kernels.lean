/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Probability.Distributions.Cauchy

/-!
# Kernels for the Fourier pairs of sections 1 and 2

This file defines three explicit functions whose Fourier transforms are computed in the
theorem layer:

* `SFIT.Fourier.bochnerRiesz a`, the Bochner–Riesz function `m_a(x) = (1 - ‖x‖²)^a` on the open
  unit ball and `0` outside (Synopsis 1.12; Grafakos, *Classical Fourier Analysis*,
  Appendix B.5, pp. 577–578). For `a = 0` it is the indicator of the unit ball.
* `SFIT.Fourier.poissonKernel t`, the Poisson kernel of the upper half-space
  `P_t(x) = Γ((n+1)/2) π^{-(n+1)/2} t (t² + ‖x‖²)^{-(n+1)/2}`, `n = dim V` (Synopsis 1.13;
  Grafakos, Exercise 2.2.11(b), p. 118). For `V = ℝ` it is the Cauchy density
  (`SFIT.Fourier.poissonKernel_real_eq_cauchyPDFReal`).
* `SFIT.Fourier.oversamplingKernel c y`, the kernel `(cos πy - cos πcy)/(π²(c - 1)y²)` of the
  oversampling formula (Synopsis 2.11; Stein–Shakarchi, *Fourier Analysis*, Exercise 20,
  p. 167), with its limit `(c + 1)/2` at `y = 0`.

`GAPS.md` section 1 and section 2, "Definitions needed".
-/

public noncomputable section

open Module
open scoped Real

namespace SFIT.Fourier

variable {V : Type*} [NormedAddCommGroup V]

/-! ### The Bochner–Riesz functions -/

/-- **The Bochner–Riesz function** `m_a(x) = (1 - ‖x‖²)^a` for `‖x‖ < 1` and `0` otherwise, with
complex exponent `a`. The base is a positive real on the open ball, so the complex power is
unambiguous (principal branch). In positive finite dimension, the profile is integrable
exactly for `-1 < a.re`. Synopsis 1.12; Grafakos, *Classical Fourier
Analysis*, Appendix B.5, p. 578. GAPS 1.12. -/
@[expose]
def bochnerRiesz (a : ℂ) : V → ℂ :=
  (Metric.ball (0 : V) 1).indicator fun x => ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) ^ a

/-- Restrict the radial power to the open unit ball by an indicator.
Synopsis 1.12, GAPS.md entry 1.12. Grafakos, Appendix B.5, p. 578. -/
theorem bochnerRiesz_def (a : ℂ) :
    bochnerRiesz (V := V) a =
      (Metric.ball (0 : V) 1).indicator fun x => ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) ^ a :=
  rfl

/-- Inside the ball the complex power has strictly positive base.
Synopsis 1.12, GAPS.md entry 1.12. Grafakos, Appendix B.5, p. 578. -/
theorem bochnerRiesz_of_norm_lt_one (a : ℂ) {x : V} (hx : ‖x‖ < 1) :
    bochnerRiesz a x = ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) ^ a :=
  Set.indicator_of_mem (by simpa using hx) _

/-- The profile vanishes on the unit sphere and beyond it.
Synopsis 1.12, GAPS.md entry 1.12. Grafakos, Appendix B.5, p. 578. -/
theorem bochnerRiesz_of_one_le_norm (a : ℂ) {x : V} (hx : 1 ≤ ‖x‖) : bochnerRiesz a x = 0 :=
  Set.indicator_of_notMem (by simpa using hx) _

/-- All orders give value one at the center of the ball.
Synopsis 1.12, GAPS.md entry 1.12. Grafakos, Appendix B.5, p. 578. -/
@[simp]
theorem bochnerRiesz_zero_apply (a : ℂ) : bochnerRiesz a (0 : V) = 1 := by
  rw [bochnerRiesz_of_norm_lt_one a (by simp)]
  simp

/-- For `a = 0` the Bochner–Riesz function is the indicator of the open unit ball.
GAPS and Synopsis 1.12. -/
theorem bochnerRiesz_zero :
    bochnerRiesz (V := V) 0 = (Metric.ball (0 : V) 1).indicator fun _ => (1 : ℂ) := by
  simp only [bochnerRiesz_def, Complex.cpow_zero]

/-- The Bochner–Riesz function is radial. GAPS and Synopsis 1.12. -/
theorem bochnerRiesz_eq_of_norm_eq (a : ℂ) {x y : V} (h : ‖x‖ = ‖y‖) :
    bochnerRiesz a x = bochnerRiesz a y := by
  rcases lt_or_ge ‖x‖ 1 with hx | hx
  · rw [bochnerRiesz_of_norm_lt_one a hx, bochnerRiesz_of_norm_lt_one a (h ▸ hx), h]
  · rw [bochnerRiesz_of_one_le_norm a hx, bochnerRiesz_of_one_le_norm a (h ▸ hx)]

/-- The norm of the Bochner–Riesz function is `(1 - ‖x‖²)^{Re a}` on the open unit ball.
GAPS and Synopsis 1.12. -/
theorem norm_bochnerRiesz_of_norm_lt_one (a : ℂ) {x : V} (hx : ‖x‖ < 1) :
    ‖bochnerRiesz a x‖ = (1 - ‖x‖ ^ 2) ^ a.re := by
  have hpos : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  rw [bochnerRiesz_of_norm_lt_one a hx, Complex.norm_cpow_eq_rpow_re_of_pos hpos]

/-- **The Bochner–Riesz radial profile** `(1 - r²)^a` for `r < 1` and `0` for `r ≥ 1`, so that
`bochnerRiesz a x = bochnerRieszProfile a ‖x‖` (`bochnerRiesz_eq_bochnerRieszProfile`). Values at
`r < 0` play no role in the theorems. GAPS 1.12, Synopsis 1.12; Grafakos, Appendix B.5,
p. 578. -/
@[expose]
def bochnerRieszProfile (a : ℂ) (r : ℝ) : ℂ :=
  if r < 1 then ((1 - r ^ 2 : ℝ) : ℂ) ^ a else 0

/-- The defining formula of `bochnerRieszProfile`. GAPS 1.12, Synopsis 1.12. -/
theorem bochnerRieszProfile_def (a : ℂ) (r : ℝ) :
    bochnerRieszProfile a r = if r < 1 then ((1 - r ^ 2 : ℝ) : ℂ) ^ a else 0 :=
  rfl

/-- The profile vanishes from `r = 1` on. GAPS 1.12, Synopsis 1.12. -/
theorem bochnerRieszProfile_of_one_le (a : ℂ) {r : ℝ} (hr : 1 ≤ r) :
    bochnerRieszProfile a r = 0 :=
  by simp [bochnerRieszProfile_def, not_lt.mpr hr]

/-- Below `r = 1` the profile is the complex power `(1 - r²)^a`. GAPS 1.12, Synopsis 1.12. -/
theorem bochnerRieszProfile_of_lt_one (a : ℂ) {r : ℝ} (hr : r < 1) :
    bochnerRieszProfile a r = ((1 - r ^ 2 : ℝ) : ℂ) ^ a :=
  by simp [bochnerRieszProfile_def, hr]

/-- The Bochner–Riesz function is its radial profile composed with the norm.
GAPS 1.12, Synopsis 1.12. -/
theorem bochnerRiesz_eq_bochnerRieszProfile (a : ℂ) (x : V) :
    bochnerRiesz a x = bochnerRieszProfile a ‖x‖ := by
  rcases lt_or_ge ‖x‖ 1 with hx | hx
  · rw [bochnerRiesz_of_norm_lt_one a hx, bochnerRieszProfile_of_lt_one a hx]
  · rw [bochnerRiesz_of_one_le_norm a hx, bochnerRieszProfile_of_one_le a hx]

/-! ### The Poisson kernel -/

variable [NormedSpace ℝ V]

/-- **The Poisson kernel of the upper half-space**
`P_t(x) = Γ((n+1)/2) π^{-(n+1)/2} t (t² + ‖x‖²)^{-(n+1)/2}` on `V`, `n = finrank ℝ V`. The
formula is defined for every real `t`, but it is the Poisson kernel only for `t > 0`, which the
theorems assume. Synopsis 1.13; Grafakos, *Classical Fourier Analysis*, Exercise 2.2.11(b),
p. 118; Stein–Shakarchi, *Fourier Analysis*, Lemma 2.4, p. 150, for `n = 1`. GAPS 1.13. -/
@[expose]
def poissonKernel (t : ℝ) (x : V) : ℝ :=
  Real.Gamma ((finrank ℝ V + 1) / 2) * π ^ (-((finrank ℝ V + 1 : ℝ) / 2)) * t *
    (t ^ 2 + ‖x‖ ^ 2) ^ (-((finrank ℝ V + 1 : ℝ) / 2))

/-- Evaluate the upper half-space Poisson kernel with its dimension factor.
Synopsis 1.13, GAPS.md entry 1.13. Grafakos, Exercise 2.2.11(b), p. 118. -/
theorem poissonKernel_def (t : ℝ) (x : V) :
    poissonKernel t x = Real.Gamma ((finrank ℝ V + 1) / 2) *
      π ^ (-((finrank ℝ V + 1 : ℝ) / 2)) * t *
        (t ^ 2 + ‖x‖ ^ 2) ^ (-((finrank ℝ V + 1 : ℝ) / 2)) :=
  rfl

/-- The Poisson kernel is positive for `t > 0`. GAPS and Synopsis 1.13. -/
theorem poissonKernel_pos {t : ℝ} (ht : 0 < t) (x : V) : 0 < poissonKernel t x := by
  rw [poissonKernel_def]
  have : 0 < t ^ 2 + ‖x‖ ^ 2 := by positivity
  have hΓ : 0 < Real.Gamma ((finrank ℝ V + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- The Poisson kernel is radial. GAPS and Synopsis 1.13. -/
theorem poissonKernel_eq_of_norm_eq (t : ℝ) {x y : V} (h : ‖x‖ = ‖y‖) :
    poissonKernel t x = poissonKernel t y := by
  rw [poissonKernel_def, poissonKernel_def, h]

/-- The Poisson kernel is even. GAPS and Synopsis 1.13. -/
@[simp]
theorem poissonKernel_neg (t : ℝ) (x : V) : poissonKernel t (-x) = poissonKernel t x :=
  poissonKernel_eq_of_norm_eq t (norm_neg x)

/-- The Poisson kernel is continuous for `t ≠ 0`. GAPS and Synopsis 1.13. -/
theorem continuous_poissonKernel {t : ℝ} (ht : t ≠ 0) : Continuous (poissonKernel (V := V) t) := by
  have hpos : ∀ x : V, 0 < t ^ 2 + ‖x‖ ^ 2 := fun x => by positivity
  unfold poissonKernel
  exact continuous_const.mul ((continuous_const.add (continuous_norm.pow 2)).rpow_const
    fun x => Or.inl (hpos x).ne')

/-- **Bridge to the Cauchy density**: on `ℝ`, the Poisson kernel is Mathlib's Cauchy density with
location `0` and scale `t`, `P_t(x) = π⁻¹ t (x² + t²)⁻¹`. GAPS and Synopsis 1.13. -/
theorem poissonKernel_real_eq_cauchyPDFReal {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    poissonKernel t x = ProbabilityTheory.cauchyPDFReal 0 t.toNNReal x := by
  rw [poissonKernel_def, ProbabilityTheory.cauchyPDFReal_def, finrank_self,
    Real.coe_toNNReal t ht]
  norm_num [Real.rpow_neg_one, add_comm]

/-! ### The oversampling kernel -/

/-- **The oversampling kernel** `K_c(y) = (cos πy - cos πcy)/(π²(c - 1)y²)` for `y ≠ 0`, with the
value `(c + 1)/2` (its limit) at `y = 0`. It is the inverse Fourier transform of the trapezoid
equal to `1` on `[-1/2, 1/2]` and to `0` outside `[-c/2, c/2]`; the theorems assume `1 < c`.
Synopsis 2.11; Stein–Shakarchi, *Fourier Analysis*, Exercise 20, p. 167. GAPS 2.11. -/
@[expose]
def oversamplingKernel (c y : ℝ) : ℝ :=
  if y = 0 then (c + 1) / 2 else
    (Real.cos (π * y) - Real.cos (π * c * y)) / (π ^ 2 * (c - 1) * y ^ 2)

/-- The oversampling kernel uses a separate value at the removable singularity.
Synopsis 2.11, GAPS.md entry 2.11. Stein–Shakarchi, Exercise 20, p. 167. -/
theorem oversamplingKernel_def (c y : ℝ) :
    oversamplingKernel c y = if y = 0 then (c + 1) / 2 else
      (Real.cos (π * y) - Real.cos (π * c * y)) / (π ^ 2 * (c - 1) * y ^ 2) :=
  rfl

/-- The central value of the oversampling kernel is `(c + 1)/2`.
Synopsis 2.11, GAPS.md entry 2.11. Stein–Shakarchi, Exercise 20, p. 167. -/
@[simp]
theorem oversamplingKernel_zero (c : ℝ) : oversamplingKernel c 0 = (c + 1) / 2 := by
  simp [oversamplingKernel_def]

/-- Away from zero the kernel is a quotient of cosine differences.
Synopsis 2.11, GAPS.md entry 2.11. Stein–Shakarchi, Exercise 20, p. 167. -/
theorem oversamplingKernel_of_ne_zero (c : ℝ) {y : ℝ} (hy : y ≠ 0) :
    oversamplingKernel c y =
      (Real.cos (π * y) - Real.cos (π * c * y)) / (π ^ 2 * (c - 1) * y ^ 2) := by
  simp [oversamplingKernel_def, hy]

/-- The oversampling kernel is even. GAPS and Synopsis 2.11. -/
@[simp]
theorem oversamplingKernel_neg (c y : ℝ) : oversamplingKernel c (-y) = oversamplingKernel c y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · rw [oversamplingKernel_of_ne_zero c hy, oversamplingKernel_of_ne_zero c (neg_ne_zero.2 hy)]
    simp only [mul_neg, Real.cos_neg, neg_sq]

end SFIT.Fourier
