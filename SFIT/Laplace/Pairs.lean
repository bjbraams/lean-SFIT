/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Laplace.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate

/-!
# Elementary Laplace transform pairs

Powers, exponentials, trigonometric and hyperbolic functions, logarithms and Laguerre
polynomials, with complex parameters and principal branches. For `re ν > -1`:
`𝓛 [t^ν e^{at}] (s) = Γ(ν + 1) (s - a)^{-ν-1}` for `re s > re a`; `sin at`, `cos at` for
`re s > |im a|`; `sinh at`, `cosh at` for `re s > |re a|`; `𝓛 [log t] (s) = -(γ + log s)/s` and
`𝓛 [t^ν log t] (s) = Γ(ν + 1) s^{-ν-1} (ψ(ν + 1) - log s)` for `re s > 0`; and
`𝓛 [L_n] (s) = (s - 1)^n / s^{n+1}` for `re s > 0`. Schiff, *The Laplace Transform: Theory and
Applications*, formula (2.2), p. 42, Example 2.2 and formula (2.6), pp. 43–44, Example 2.13,
p. 57; Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*, the
corollary of Theorem 7.7, p. 36, and the table, p. 318, nos. 5, 14, 15, p. 319, nos. 19, 20,
23–27, and p. 320, no. 37. Synopsis 5.11, 5.12 and 5.16; `GAPS.md` entry 5.11. All integrals
converge absolutely, and the regions are those of absolute convergence.

## Main results

* `SFIT.Laplace.hasLaplace_cpow_mul_cexp` and its special cases `hasLaplace_cexp_mul`,
  `hasLaplace_cpow`, `hasLaplace_pow`, `hasLaplace_one`.
* `SFIT.Laplace.hasLaplace_sin`, `hasLaplace_cos`, `hasLaplace_sinh`, `hasLaplace_cosh`.
* `SFIT.Laplace.hasLaplace_laguerre`.
* `SFIT.Laplace.hasLaplace_cpow_mul_log`, `SFIT.Laplace.hasLaplace_log`.

The complex-rate Gamma integral is TauCeti's `Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos`.
-/

public noncomputable section

open MeasureTheory Filter Set Topology Complex Asymptotics
open scoped Nat

namespace SFIT.Laplace

section Powers

/-- The Laplace integral of `t^ν e^{at}` converges absolutely for `re ν > -1`, `re s > re a`.
GAPS and Synopsis 5.11. -/
theorem laplaceIntegrable_cpow_mul_cexp {ν a s : ℂ} (hν : -1 < ν.re) (hs : a.re < s.re) :
    LaplaceIntegrable (fun t : ℝ ↦ (t : ℂ) ^ ν * cexp (a * t)) s := by
  have h₁ : 0 < (ν + 1).re := by simp only [add_re, one_re]; linarith
  have h₂ : 0 < (s - a).re := by simp only [sub_re]; linarith
  refine (Complex.integrableOn_cpow_mul_exp_neg_mul_Ioi h₁ h₂).congr_fun (fun t _ ↦ ?_)
    measurableSet_Ioi
  rw [add_sub_cancel_right, smul_eq_mul, mul_left_comm, ← Complex.exp_add]
  ring_nf

/-- **Powers times exponentials** (Doetsch, corollary of Theorem 7.7, p. 36; Schiff, formula
(2.2), p. 42): for `re ν > -1` and `re s > re a`,
`𝓛 [t^ν e^{at}] (s) = Γ(ν + 1) / (s - a)^{ν + 1}`, principal power. Synopsis 5.11. GAPS 5.11. -/
theorem hasLaplace_cpow_mul_cexp {ν a s : ℂ} (hν : -1 < ν.re) (hs : a.re < s.re) :
    HasLaplace (fun t : ℝ ↦ (t : ℂ) ^ ν * cexp (a * t)) s
      (Complex.Gamma (ν + 1) / (s - a) ^ (ν + 1)) := by
  have h₁ : 0 < (ν + 1).re := by simp only [add_re, one_re]; linarith
  have h₂ : 0 < (s - a).re := by simp only [sub_re]; linarith
  have hi := laplaceIntegrable_cpow_mul_cexp hν hs
  convert hi.hasLaplace using 1
  rw [← hi.laplace_eq_integral, hi.laplace_eq_integral]
  have := Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos h₁ h₂
  rw [add_sub_cancel_right, cpow_neg, ← div_eq_mul_inv] at this
  rw [← this]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [smul_eq_mul, mul_left_comm, ← Complex.exp_add]
  ring_nf

/-- **Exponentials**: `𝓛 [e^{at}] (s) = 1 / (s - a)` for `re s > re a`. Synopsis 5.11.
GAPS 5.11. -/
theorem hasLaplace_cexp_mul {a s : ℂ} (hs : a.re < s.re) :
    HasLaplace (fun t : ℝ ↦ cexp (a * t)) s (s - a)⁻¹ := by
  simpa using hasLaplace_cpow_mul_cexp (ν := 0) (by norm_num) hs

/-- **Powers**: `𝓛 [t^ν] (s) = Γ(ν + 1) / s^{ν + 1}` for `re ν > -1`, `re s > 0` (Schiff,
formula (2.2), p. 42). Synopsis 5.11. GAPS 5.11. -/
theorem hasLaplace_cpow {ν s : ℂ} (hν : -1 < ν.re) (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ (t : ℂ) ^ ν) s (Complex.Gamma (ν + 1) / s ^ (ν + 1)) := by
  simpa using hasLaplace_cpow_mul_cexp (a := 0) hν (by simpa using hs)

/-- **Natural powers**: `𝓛 [t^n] (s) = n! / s^{n + 1}` for `re s > 0`. Synopsis 5.11. GAPS 5.11. -/
theorem hasLaplace_pow (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ (t : ℂ) ^ n) s (n ! / s ^ (n + 1)) := by
  have h := hasLaplace_cpow (ν := n) (by simp only [natCast_re]; linarith [n.cast_nonneg (α := ℝ)])
    hs
  rw [Complex.Gamma_nat_eq_factorial, show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring,
    cpow_natCast] at h
  simpa only [cpow_natCast] using h

/-- **Constants**: `𝓛 [1] (s) = 1 / s` for `re s > 0`. Synopsis 5.11. GAPS 5.11. -/
theorem hasLaplace_one {s : ℂ} (hs : 0 < s.re) : HasLaplace (fun _ : ℝ ↦ (1 : ℂ)) s s⁻¹ := by
  simpa using hasLaplace_pow 0 hs

end Powers

section Trigonometric

variable {a s : ℂ}

/-- **Sine** (Doetsch, table, p. 319): `𝓛 [sin at] (s) = a / (s² + a²)` for `re s > |im a|`.
Synopsis 5.11. GAPS 5.11. -/
theorem hasLaplace_sin (hs : |a.im| < s.re) :
    HasLaplace (fun t : ℝ ↦ Complex.sin (a * t)) s (a / (s ^ 2 + a ^ 2)) := by
  have h₁ : (I * a).re < s.re := by simp; linarith [neg_abs_le a.im]
  have h₂ : (-(I * a)).re < s.re := by simp; linarith [le_abs_self a.im]
  have hn₁ : s - I * a ≠ 0 := fun h ↦ by simp [sub_eq_zero.1 h] at h₁
  have hn₂ : s - -(I * a) ≠ 0 := fun h ↦ by simp [sub_eq_zero.1 h] at h₂
  convert ((hasLaplace_cexp_mul h₁).sub (hasLaplace_cexp_mul h₂)).const_smul (2 * I)⁻¹ using 1
  · funext t
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [Complex.sin, show I * a * t = a * t * I by ring, show -(I * a) * t = -(a * t) * I by ring]
    field_simp
    ring_nf
    rw [I_sq]
    ring
  · rw [smul_eq_mul, inv_sub_inv hn₁ hn₂, show s - -(I * a) - (s - I * a) = 2 * I * a by ring,
      show (s - I * a) * (s - -(I * a)) = s ^ 2 + a ^ 2 by ring_nf; simp [I_sq]]
    field_simp

/-- **Cosine** (Doetsch, table, p. 319): `𝓛 [cos at] (s) = s / (s² + a²)` for `re s > |im a|`.
Synopsis 5.11. GAPS 5.11. -/
theorem hasLaplace_cos (hs : |a.im| < s.re) :
    HasLaplace (fun t : ℝ ↦ Complex.cos (a * t)) s (s / (s ^ 2 + a ^ 2)) := by
  have h₁ : (I * a).re < s.re := by simp; linarith [neg_abs_le a.im]
  have h₂ : (-(I * a)).re < s.re := by simp; linarith [le_abs_self a.im]
  have hn₁ : s - I * a ≠ 0 := fun h ↦ by simp [sub_eq_zero.1 h] at h₁
  have hn₂ : s - -(I * a) ≠ 0 := fun h ↦ by simp [sub_eq_zero.1 h] at h₂
  convert ((hasLaplace_cexp_mul h₁).add (hasLaplace_cexp_mul h₂)).const_smul (2 : ℂ)⁻¹ using 1
  · funext t
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [Complex.cos, show I * a * t = a * t * I by ring, show -(I * a) * t = -(a * t) * I by ring]
    ring
  · rw [smul_eq_mul, show s ^ 2 + a ^ 2 = (s - I * a) * (s - -(I * a)) by ring_nf; simp [I_sq]]
    field_simp
    ring

/-- **Hyperbolic sine** (Doetsch, table, p. 319): `𝓛 [sinh at] (s) = a / (s² - a²)` for
`re s > |re a|`. Synopsis 5.11. GAPS 5.11. -/
theorem hasLaplace_sinh (hs : |a.re| < s.re) :
    HasLaplace (fun t : ℝ ↦ Complex.sinh (a * t)) s (a / (s ^ 2 - a ^ 2)) := by
  have h₁ : a.re < s.re := (le_abs_self a.re).trans_lt hs
  have h₂ : (-a).re < s.re := by simp; linarith [neg_abs_le a.re]
  have hn₁ : s - a ≠ 0 := fun h ↦ by simp [sub_eq_zero.1 h] at h₁
  have hn₂ : s - -a ≠ 0 := fun h ↦ by simp [sub_eq_zero.1 h] at h₂
  convert ((hasLaplace_cexp_mul h₁).sub (hasLaplace_cexp_mul h₂)).const_smul (2 : ℂ)⁻¹ using 1
  · funext t
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [Complex.sinh, neg_mul]
    ring
  · rw [smul_eq_mul, show s ^ 2 - a ^ 2 = (s - a) * (s - -a) by ring]
    field_simp
    ring

/-- **Hyperbolic cosine** (Doetsch, table, p. 319): `𝓛 [cosh at] (s) = s / (s² - a²)` for
`re s > |re a|`. Synopsis 5.11. GAPS 5.11. -/
theorem hasLaplace_cosh (hs : |a.re| < s.re) :
    HasLaplace (fun t : ℝ ↦ Complex.cosh (a * t)) s (s / (s ^ 2 - a ^ 2)) := by
  have h₁ : a.re < s.re := (le_abs_self a.re).trans_lt hs
  have h₂ : (-a).re < s.re := by simp; linarith [neg_abs_le a.re]
  have hn₁ : s - a ≠ 0 := fun h ↦ by simp [sub_eq_zero.1 h] at h₁
  have hn₂ : s - -a ≠ 0 := fun h ↦ by simp [sub_eq_zero.1 h] at h₂
  convert ((hasLaplace_cexp_mul h₁).add (hasLaplace_cexp_mul h₂)).const_smul (2 : ℂ)⁻¹ using 1
  · funext t
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [Complex.cosh, neg_mul]
    ring
  · rw [smul_eq_mul, show s ^ 2 - a ^ 2 = (s - a) * (s - -a) by ring]
    field_simp
    ring

end Trigonometric

section Laguerre

/-- **Laguerre polynomials** (Doetsch, table, p. 319, no. 25; Schiff, Example 2.13, p. 57):
`𝓛 [L_n] (s) = (s - 1)^n / s^{n+1}` for `re s > 0`; Schiff's region `re s > 1` comes from his use
of the shift rule. Synopsis 5.16. GAPS 5.11. -/
theorem hasLaplace_laguerre (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ (((laguerre n).eval t : ℝ) : ℂ)) s ((s - 1) ^ n / s ^ (n + 1)) := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  have h := HasLaplace.sum (u := Finset.range (n + 1)) fun k _ ↦
    (hasLaplace_pow k hs).const_smul ((n.choose k : ℂ) * (-1) ^ k / k !)
  convert h using 1
  · funext t
    simp only [eval_laguerre, Pi.smul_apply, smul_eq_mul]
    push_cast
    rfl
  · rw [show (s - 1) ^ n / s ^ (n + 1) = s⁻¹ * (-s⁻¹ + 1) ^ n by
      rw [show -s⁻¹ + 1 = (s - 1) / s by field_simp; ring, div_pow, pow_succ]; field_simp,
      add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    rw [smul_eq_mul, neg_pow, inv_pow, one_pow]
    field_simp
    ring

end Laguerre

section Logarithm

/-- The derivative of `z ↦ Γ(z) s^{-z}` for `re z > 0` and `re s > 0` is
`Γ(z) s^{-z} (ψ(z) - log s)`, with `ψ` the digamma function. Synopsis 5.12; `GAPS.md` entry 5.11. -/
theorem hasDerivAt_Gamma_mul_cpow_neg {s z : ℂ} (hs : 0 < s.re) (hz : 0 < z.re) :
    HasDerivAt (fun w ↦ Gamma w * s ^ (-w))
      (Gamma z / s ^ z * (digamma z - log s)) z := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hne : Gamma z ≠ 0 := Gamma_ne_zero_of_re_pos hz
  have hG : HasDerivAt Gamma (digamma z * Gamma z) z := by
    have hdiff : DifferentiableAt ℂ Gamma z :=
      differentiableAt_Gamma z fun m hm ↦ by
        have hre : z.re = -↑m := by simpa [neg_re, natCast_re] using congrArg re hm
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith [hz, hre, hm0]
    rw [show digamma z * Gamma z = deriv Gamma z by
      rw [digamma_def, logDeriv_apply, div_mul_cancel₀ _ hne]]
    exact hdiff.hasDerivAt
  have hpow : HasDerivAt (fun w ↦ s ^ (-w)) (s ^ (-z) * log s * -1) z :=
    (hasDerivAt_neg z).const_cpow (Or.inl hs0)
  refine (hG.mul hpow).congr_deriv ?_
  rw [cpow_neg, div_eq_mul_inv]
  ring

/-- **Powers times logarithm** (Schiff, Exercises 2.1, Question 4, p. 47): for `re ν > -1` and
`re s > 0`, `𝓛 [t^ν log t] (s) = Γ(ν + 1) s^{-ν-1} (ψ(ν + 1) - log s)`, principal branches, with
`ψ` the digamma function. Synopsis 5.12. GAPS 5.11. -/
theorem hasLaplace_cpow_mul_log {ν s : ℂ} (hν : -1 < ν.re) (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ (t : ℂ) ^ ν * Real.log t) s
      (Complex.Gamma (ν + 1) / s ^ (ν + 1) * (Complex.digamma (ν + 1) - Complex.log s)) := by
  have hν1 : 0 < (ν + 1).re := by simp only [add_re, one_re]; linarith
  set f : ℝ → ℂ := fun t ↦ cexp (-(s * t))
  have hfc : LocallyIntegrableOn f (Ioi 0) :=
    (continuous_cexp_neg_mul s).continuousOn.locallyIntegrableOn measurableSet_Ioi
  have hf_top : f =O[atTop] (fun t : ℝ ↦ t ^ (-((ν + 1).re + 1))) := by
    refine IsBigO.of_norm_left ?_
    refine ((isLittleO_exp_neg_mul_rpow_atTop hs (-((ν + 1).re + 1))).isBigO).congr_left
      fun t ↦ ?_
    simp [f, norm_cexp_neg_mul, neg_mul]
  have hf_bot : f =O[𝓝[>] 0] (fun t : ℝ ↦ t ^ (-(0 : ℝ))) := by
    have htend : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa [f] using ((continuous_cexp_neg_mul s).continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (a := 0) (s := Ioi 0))
    refine (isBigO_const_of_tendsto htend one_ne_zero).congr_right fun t ↦ ?_
    simp [neg_zero, Real.rpow_zero]
  have hderiv := mellin_hasDerivAt_of_isBigO_rpow hfc hf_top (by linarith) hf_bot hν1
  have hmellin (z : ℂ) (hz : 0 < z.re) : mellin f z = Gamma z * s ^ (-z) := by
    simpa [mellin, f, smul_eq_mul] using
      Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hz hs
  have hagree : (fun z ↦ Gamma z * s ^ (-z)) =ᶠ[𝓝 (ν + 1)] mellin f := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hν1] with z hz
    exact (hmellin z hz).symm
  have hmint : mellin (fun t ↦ Real.log t • f t) (ν + 1) =
      Gamma (ν + 1) / s ^ (ν + 1) * (digamma (ν + 1) - log s) :=
    ((hderiv.2.congr_of_eventuallyEq hagree).deriv).symm.trans
      (hasDerivAt_Gamma_mul_cpow_neg hs hν1).deriv
  have hi : LaplaceIntegrable (fun t : ℝ ↦ (t : ℂ) ^ ν * Real.log t) s := by
    rw [LaplaceIntegrable]
    refine hderiv.1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [f, real_smul, smul_eq_mul, add_sub_cancel_right]
    ring
  convert hi.hasLaplace using 1
  rw [← hmint]
  simp only [mellin, f, real_smul, smul_eq_mul, add_sub_cancel_right]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  ring

/-- **Logarithm** (Schiff, Example 2.2 and formula (2.6), pp. 43–44; Doetsch, table, p. 320,
no. 37): `𝓛 [log t] (s) = -(γ + log s) / s` for `re s > 0`, with `γ` Euler's constant and the
principal logarithm. Synopsis 5.12. GAPS 5.11. -/
theorem hasLaplace_log {s : ℂ} (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ (Real.log t : ℂ)) s
      (-(Real.eulerMascheroniConstant + Complex.log s) / s) := by
  have h := hasLaplace_cpow_mul_log (ν := 0) (by norm_num) hs
  simp only [cpow_zero, one_mul, zero_add, Complex.Gamma_one, cpow_one,
    Complex.digamma_one] at h
  convert h using 1
  ring

end Logarithm

end SFIT.Laplace
