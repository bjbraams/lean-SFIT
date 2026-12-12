/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Laplace.Basic
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import SFIT.Laplace.Pairs

/-!
# Laplace transforms of Bessel functions

With `a > 0`, `re s > 0` and `R = (s² + a²)^{1/2}` principal:
`𝓛 [J_ν(at)] (s) = (R - s)^ν / (a^ν R)`
for `re ν > -1`; `𝓛 [J_ν(at)/t] (s) = (R - s)^ν / (ν a^ν)` for `re ν > 0`;
`𝓛 [t^ν J_ν(at)] (s) = 2^ν a^ν Γ(ν + 1/2) / (√π (s² + a²)^{ν + 1/2})` for `re ν > -1/2`;
`𝓛 [J₀](0) = 1`, not absolutely, and `J₀ * J₀ = sin`; `𝓛 [t^{ν/2} J_ν(a√t)] (s) =
(a/2)^ν e^{-a²/(4s)} s^{-ν-1}`. The last pair follows by integrating the defining series
in `hasLaplace_cpow_mul_besselJ_sqrt`. The function is Mathlib's `Complex.besselJ`.

Synopsis 5.13 and 5.14, GAPS entry 5.13. Doetsch, table, p. 319, nos. 32–34,
and pp. 56–57. Oberhettinger–Badii, *Tables of Laplace Transforms*, Part I,
formula 14.1, p. 134. Schiff, *The Laplace Transform: Theory and Applications*, p. 98.

## Main results

* `SFIT.Laplace.hasLaplace_cpow_mul_besselJ_sqrt`: the pair for `t^{ν/2} J_ν(a√t)`.

Admitted: `SFIT.Laplace.hasLaplace_besselJ_mul`, `SFIT.Laplace.hasLaplace_besselJ_mul_div`,
`SFIT.Laplace.hasLaplace_cpow_mul_besselJ_mul`, `SFIT.Laplace.hasLaplace_besselJ_zero_zero`,
`SFIT.Laplace.not_laplaceIntegrable_besselJ_zero_zero`,
`SFIT.Laplace.posConvolution_besselJ_zero`.
-/

public noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real

namespace SFIT.Laplace

section Bessel

/-- **Bessel functions of argument `at`**: for `re ν > -1`, `a > 0`, `re s > 0`,
`𝓛 [J_ν(at)] (s) = (R - s)^ν / (a^ν R)` with `R = (s² + a²)^{1/2}` principal. GAPS 5.13,
Synopsis 5.13; Doetsch, table, p. 319, no. 34; Oberhettinger–Badii, Part I, 14.1, p. 134. -/
theorem hasLaplace_besselJ_mul {ν s : ℂ} {a : ℝ} (hν : -1 < ν.re) (ha : 0 < a)
    (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ Complex.besselJ ν (a * t)) s
      (((s ^ 2 + a ^ 2) ^ (1 / 2 : ℂ) - s) ^ ν /
        ((a : ℂ) ^ ν * (s ^ 2 + a ^ 2) ^ (1 / 2 : ℂ))) := by
  -- BLOCKED: Mathlib's `besselJ` has no Laplace transform, and the Weber integral is not in
  -- Mathlib, TauCeti or lean-DLMF.
  sorry

/-- **`J_ν(at)/t`**: for `re ν > 0`, `a > 0`, `re s > 0`,
`𝓛 [J_ν(at)/t] (s) = (R - s)^ν / (ν a^ν)`, `R = (s² + a²)^{1/2}` principal. GAPS 5.13,
Synopsis 5.13; Doetsch, table, p. 320, no. 35. -/
theorem hasLaplace_besselJ_mul_div {ν s : ℂ} {a : ℝ} (hν : 0 < ν.re) (ha : 0 < a)
    (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ Complex.besselJ ν (a * t) / t) s
      (((s ^ 2 + a ^ 2) ^ (1 / 2 : ℂ) - s) ^ ν / (ν * (a : ℂ) ^ ν)) := by
  -- BLOCKED: follows from `hasLaplace_besselJ_mul` by integrating in the order, which is
  -- not available.
  sorry

/-- **`t^ν J_ν(at)`**: for `re ν > -1/2`, `a > 0`, `re s > 0`,
`𝓛 [t^ν J_ν(at)] (s) = 2^ν a^ν Γ(ν + 1/2) / (√π (s² + a²)^{ν + 1/2})`. GAPS 5.13, Synopsis 5.13;
Doetsch, table, p. 319, no. 33, solved for the transform. -/
theorem hasLaplace_cpow_mul_besselJ_mul {ν s : ℂ} {a : ℝ} (hν : -1 / 2 < ν.re) (ha : 0 < a)
    (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ (t : ℂ) ^ ν * Complex.besselJ ν (a * t)) s
      ((2 : ℂ) ^ ν * (a : ℂ) ^ ν * Complex.Gamma (ν + 1 / 2) /
        (Real.sqrt π * (s ^ 2 + a ^ 2) ^ (ν + 1 / 2))) := by
  -- BLOCKED: the discontinuous integral of `t^ν J_ν(at)` is not in Mathlib or TauCeti.
  sorry

/-- **`𝓛 [J₀](0) = 1`**: the Laplace integral of `J₀` converges at `s = 0`, to `1`. GAPS 5.13,
Synopsis 5.13; Schiff, p. 98; Doetsch, p. 56. -/
theorem hasLaplace_besselJ_zero_zero : HasLaplace (fun t : ℝ ↦ Complex.besselJ 0 t) 0 1 := by
  -- BLOCKED: `∫_0^∞ J_0` is not absolutely convergent, so the power series cannot be
  -- integrated termwise; Mathlib has no Dirichlet integral of `J_0`.
  sorry

/-- The Laplace integral of `J₀` does not converge absolutely at `s = 0`. GAPS 5.13,
Synopsis 5.13; Doetsch, p. 56. -/
theorem not_laplaceIntegrable_besselJ_zero_zero :
    ¬ LaplaceIntegrable (fun t : ℝ ↦ Complex.besselJ 0 t) 0 := by
  -- BLOCKED: absolute divergence needs a lower bound for `|J_0|` on intervals between
  -- zeros. Mathlib has no such bound; the large-argument asymptotic of `J_0` would come from
  -- lean-DLMF's Bessel files, which are not yet imported or axiom-checked here.
  sorry

/-- **`J₀ * J₀ = sin`**: the one-sided convolution of `J₀` with itself is `sin t` for `t > 0`.
GAPS 5.13, Synopsis 5.13; Doetsch, p. 56. -/
theorem posConvolution_besselJ_zero {t : ℝ} (ht : 0 < t) :
    posConvolution (fun t : ℝ ↦ Complex.besselJ 0 t) (fun t : ℝ ↦ Complex.besselJ 0 t)
      (ContinuousLinearMap.mul ℝ ℂ) volume t = Complex.sin t := by
  -- BLOCKED: `J_0 * J_0 = sin` is the product of the missing Laplace pair `1 / √(s² + 1)`.
  sorry

/-- One summand of `t^{ν/2} J_ν(a √t)`. GAPS 5.13, Synopsis 5.14. -/
def besselSqrtTerm (ν : ℂ) (a : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  ((a / 2 : ℂ) ^ ν * (-1 : ℂ) ^ n * (a / 2 : ℂ) ^ (2 * n) /
      ((Nat.factorial n : ℂ) * Complex.Gamma (ν + 1 + n))) * (t : ℂ) ^ (ν + n)

/-- Power series of `J_ν`. GAPS 5.13, Synopsis 5.14. -/
lemma besselJ_eq_series (ν z : ℂ) :
    Complex.besselJ ν z = (z / 2) ^ ν * ∑' n : ℕ,
      regularizedHGFunCoeff 0 {ν + 1} n * (-(z / 2) ^ 2) ^ n := by
  rw [Complex.besselJ, Complex.regularizedHGFun, Complex.regularizedHGFunSeries,
    FormalMultilinearSeries.sum]
  simp_rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- Coefficient of the regularized series for `J_ν`. GAPS 5.13, Synopsis 5.14. -/
lemma regularizedHGFunCoeff_bessel (ν : ℂ) (n : ℕ) :
    regularizedHGFunCoeff 0 {ν + 1} n =
      1 / ((Nat.factorial n : ℂ) * Complex.Gamma (ν + 1 + n)) := by
  simp [regularizedHGFunCoeff]

/-- `‖Γ(z + n)‖` grows at least like the real Pochhammer of `re z`. GAPS 5.13, Synopsis 5.14. -/
lemma norm_Gamma_mul_prod_le {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    ‖Complex.Gamma z‖ * ∏ j ∈ Finset.range n, (z.re + j) ≤ ‖Complex.Gamma (z + n)‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : z + ↑n ≠ 0 := by
      intro h
      have hre : (z + ↑n).re = 0 := by simpa using congrArg Complex.re h
      rw [Complex.add_re, Complex.natCast_re] at hre
      linarith [hz, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [Finset.prod_range_succ]
    have hG := Complex.Gamma_add_one (z + ↑n) hne
    have hshift : z + ↑(n + 1) = z + ↑n + 1 := by push_cast; ring
    have hnorm : ‖Complex.Gamma (z + ↑(n + 1))‖ =
        ‖z + ↑n‖ * ‖Complex.Gamma (z + ↑n)‖ := by
      rw [hshift, hG, norm_mul]
    have hre : z.re + ↑n ≤ ‖z + ↑n‖ := by
      rw [← Complex.natCast_re n, ← Complex.add_re]
      exact Complex.re_le_norm _
    calc
      ‖Complex.Gamma z‖ * ((∏ j ∈ Finset.range n, (z.re + j)) * (z.re + ↑n))
          = (‖Complex.Gamma z‖ * ∏ j ∈ Finset.range n, (z.re + j)) * (z.re + ↑n) := by
            ring
      _ ≤ ‖Complex.Gamma (z + ↑n)‖ * (z.re + ↑n) :=
          mul_le_mul_of_nonneg_right ih (add_nonneg hz.le (Nat.cast_nonneg n))
      _ ≤ ‖Complex.Gamma (z + ↑n)‖ * ‖z + ↑n‖ :=
          mul_le_mul_of_nonneg_left hre (norm_nonneg _)
      _ = ‖Complex.Gamma (z + ↑(n + 1))‖ := by rw [hnorm, mul_comm]

/-- Algebraic form of one Bessel summand on `t > 0`. GAPS 5.13, Synopsis 5.14. -/
lemma cpow_sqrt_bessel_term {ν : ℂ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (n : ℕ) :
    ((t : ℂ) ^ (ν / 2) * ((↑a * (Real.sqrt t : ℂ) / 2) ^ ν)) *
        (regularizedHGFunCoeff 0 {ν + 1} n *
          (-((↑a * (Real.sqrt t : ℂ) / 2) ^ 2)) ^ n) =
      besselSqrtTerm ν a n t := by
  set w : ℂ := (a / 2 : ℂ) * (Real.sqrt t : ℂ)
  have hw : ↑a * (Real.sqrt t : ℂ) / 2 = w := by
    simp only [w]
    ring
  have hsqrtν : (Real.sqrt t : ℂ) ^ ν = (t : ℂ) ^ (ν / 2) := by
    rw [Real.sqrt_eq_rpow, ← Complex.cpow_mul_ofReal_nonneg ht.le]
    congr 1
    rw [div_eq_mul_inv]
    push_cast
    ring
  have hsq : (Real.sqrt t : ℂ) ^ (2 : ℕ) = (t : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt ht.le]
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hC := regularizedHGFunCoeff_bessel ν n
  have hνpow : w ^ ν = (a / 2 : ℂ) ^ ν * (t : ℂ) ^ (ν / 2) := by
    have hwcast : (a / 2 : ℂ) = ↑(a / 2) := by push_cast; rfl
    simp only [w]
    rw [hwcast, Complex.mul_cpow_ofReal_nonneg (div_pos ha two_pos).le (Real.sqrt_nonneg t),
      hsqrtν]
  have hfront : (t : ℂ) ^ (ν / 2) * w ^ ν = (a / 2 : ℂ) ^ ν * (t : ℂ) ^ ν := by
    rw [hνpow, mul_left_comm, ← Complex.cpow_add _ _ ht0]
    congr 1
    ring_nf
  have hneg : (-(w ^ 2)) ^ n = (-1 : ℂ) ^ n * w ^ (2 * n) := by
    rw [neg_pow, ← pow_mul]
  have hw2n : w ^ (2 * n) = (a / 2 : ℂ) ^ (2 * n) * (t : ℂ) ^ n := by
    simp only [w]
    rw [mul_pow]
    nth_rw 2 [pow_mul]
    rw [hsq]
  rw [hw, hC, hfront, hneg, hw2n, besselSqrtTerm]
  conv_rhs => rw [Complex.cpow_add _ _ ht0, Complex.cpow_natCast]
  ring

/-- `t^{ν/2} J_ν(a √t)` as its power series. GAPS 5.13, Synopsis 5.14. -/
lemma cpow_mul_besselJ_sqrt_eq_tsum {ν : ℂ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (t : ℂ) ^ (ν / 2) * Complex.besselJ ν (↑a * (Real.sqrt t : ℂ)) =
      ∑' n : ℕ, besselSqrtTerm ν a n t := by
  rw [besselJ_eq_series, ← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun n ↦ cpow_sqrt_bessel_term ha ht n

/-- The real Pochhammer identity `Γ(x + n) = (x)_n Γ(x)` for `x > 0`. GAPS 5.13, Synopsis 5.14. -/
lemma Gamma_add_natCast_eq_prod_mul_Gamma {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.Gamma (x + n) = (∏ j ∈ Finset.range n, (x + j)) * Real.Gamma x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : x + ↑n ≠ 0 := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    rw [Finset.prod_range_succ,
      show x + ↑(n + 1) = x + ↑n + 1 by push_cast; ring, Real.Gamma_add_one hne, ih]
    ring

/-- `Γ(re z + n) / ‖Γ(z + n)‖` is decreasing in `n` for `re z > 0`. GAPS 5.13, Synopsis 5.14. -/
lemma Gamma_re_add_natCast_div_norm_Gamma_le {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    Real.Gamma (z.re + n) / ‖Complex.Gamma (z + n)‖ ≤
      Real.Gamma z.re / ‖Complex.Gamma z‖ := by
  have hGz : 0 < ‖Complex.Gamma z‖ := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos hz)
  have hGn : 0 < ‖Complex.Gamma (z + n)‖ :=
    norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (by rw [add_re, natCast_re]; linarith))
  have hpos : 0 < Real.Gamma z.re := Real.Gamma_pos_of_pos hz
  rw [div_le_div_iff₀ hGn hGz]
  calc
    Real.Gamma (z.re + n) * ‖Complex.Gamma z‖
        = (∏ j ∈ Finset.range n, (z.re + j)) * Real.Gamma z.re * ‖Complex.Gamma z‖ := by
          rw [← Gamma_add_natCast_eq_prod_mul_Gamma hz n]
    _ = Real.Gamma z.re * (‖Complex.Gamma z‖ * ∏ j ∈ Finset.range n, (z.re + j)) := by ring
    _ ≤ Real.Gamma z.re * ‖Complex.Gamma (z + n)‖ :=
          mul_le_mul_of_nonneg_left (norm_Gamma_mul_prod_le hz n) hpos.le

/-- Norm of one Bessel summand on `t > 0`. GAPS 5.13, Synopsis 5.14. -/
lemma norm_besselSqrtTerm {ν : ℂ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (n : ℕ) :
    ‖besselSqrtTerm ν a n t‖ =
      (a / 2) ^ ν.re * (a / 2) ^ (2 * n) /
        ((Nat.factorial n : ℝ) * ‖Complex.Gamma (ν + 1 + n)‖) * t ^ (ν.re + n) := by
  have h2 : 0 < a / 2 := div_pos ha two_pos
  have hcast : (a / 2 : ℂ) = ↑(a / 2) := by push_cast; rfl
  unfold besselSqrtTerm
  rw [hcast, norm_mul, norm_cpow_eq_rpow_re_of_pos ht, add_re, natCast_re, norm_div, norm_mul,
    norm_mul, norm_cpow_eq_rpow_re_of_pos h2, norm_pow, norm_pow, norm_neg, norm_one, one_pow,
    norm_mul, norm_natCast, Complex.norm_real, Real.norm_of_nonneg h2.le]
  ring

/-- Integral of the norm of one weighted Bessel summand. GAPS 5.13, Synopsis 5.14. -/
lemma integral_norm_cexp_besselSqrtTerm {ν s : ℂ} {a : ℝ} (ha : 0 < a) (hν : -1 < ν.re)
    (hs : 0 < s.re) (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), ‖cexp (-(s * t)) * besselSqrtTerm ν a n t‖ =
      (a / 2) ^ ν.re * (a / 2) ^ (2 * n) /
        ((Nat.factorial n : ℝ) * ‖Complex.Gamma (ν + 1 + n)‖) *
        ((1 / s.re) ^ (ν.re + 1 + n) * Real.Gamma (ν.re + 1 + n)) := by
  have hρ : 0 < ν.re + 1 + n := by
    linarith [hν, show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  set c : ℝ := (a / 2) ^ ν.re * (a / 2) ^ (2 * n) /
    ((Nat.factorial n : ℝ) * ‖Complex.Gamma (ν + 1 + n)‖)
  have hcongr : ∫ t in Ioi (0 : ℝ), ‖cexp (-(s * t)) * besselSqrtTerm ν a n t‖ =
      ∫ t in Ioi (0 : ℝ), c * (t ^ (ν.re + n) * Real.exp (-(s.re * t))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [norm_mul, norm_cexp_neg_mul, norm_besselSqrtTerm ha ht n]
    simp only [c]
    ring
  rw [hcongr]
  have hpull := integral_const_mul (μ := volume.restrict (Ioi (0 : ℝ))) c
    (fun t : ℝ ↦ t ^ (ν.re + n) * Real.exp (-(s.re * t)))
  rw [hpull, show ν.re + n = ν.re + 1 + n - 1 by ring,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hρ hs]

/-- The integrated norms are dominated by an exponential series. GAPS 5.13, Synopsis 5.14. -/
lemma integral_norm_cexp_besselSqrtTerm_le {ν s : ℂ} {a : ℝ} (ha : 0 < a) (hν : -1 < ν.re)
    (hs : 0 < s.re) (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), ‖cexp (-(s * t)) * besselSqrtTerm ν a n t‖ ≤
      (a / 2) ^ ν.re * Real.Gamma (ν.re + 1) / ‖Complex.Gamma (ν + 1)‖ *
        (1 / s.re) ^ (ν.re + 1) * ((a ^ 2 / (4 * s.re)) ^ n / (Nat.factorial n)) := by
  rw [integral_norm_cexp_besselSqrtTerm ha hν hs n]
  have hratio := Gamma_re_add_natCast_div_norm_Gamma_le (z := ν + 1)
    (by simp only [add_re, one_re]; linarith) n
  simp only [add_re, one_re] at hratio
  have hσ : 0 < (1 : ℝ) / s.re := one_div_pos.2 hs
  have hsplit : (1 / s.re) ^ (ν.re + 1 + n) =
      (1 / s.re) ^ (ν.re + 1) * (1 / s.re) ^ n := by
    rw [Real.rpow_add hσ, Real.rpow_natCast]
  have hpow : (a / 2) ^ (2 * n) * (1 / s.re) ^ n = (a ^ 2 / (4 * s.re)) ^ n := by
    rw [pow_mul, ← mul_pow]
    congr 1
    field_simp
    ring
  have hreΓ : 0 < (ν + 1 + n).re := by
    simp only [add_re, one_re, natCast_re]
    linarith [hν, show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hGn : ‖Complex.Gamma (ν + 1 + n)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Gamma_ne_zero_of_re_pos hreΓ)
  have hG1 : ‖Complex.Gamma (ν + 1)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (Gamma_ne_zero_of_re_pos (by simp only [add_re, one_re]; linarith))
  rw [hsplit]
  calc
    (a / 2) ^ ν.re * (a / 2) ^ (2 * n) / ((Nat.factorial n : ℝ) * ‖Complex.Gamma (ν + 1 + n)‖) *
          ((1 / s.re) ^ (ν.re + 1) * (1 / s.re) ^ n * Real.Gamma (ν.re + 1 + n))
        = (a / 2) ^ ν.re * (1 / s.re) ^ (ν.re + 1) / (Nat.factorial n : ℝ) *
            ((a / 2) ^ (2 * n) * (1 / s.re) ^ n) *
            (Real.Gamma (ν.re + 1 + n) / ‖Complex.Gamma (ν + 1 + n)‖) := by
          field_simp [hGn]
    _ ≤ (a / 2) ^ ν.re * (1 / s.re) ^ (ν.re + 1) / (Nat.factorial n : ℝ) *
          (a ^ 2 / (4 * s.re)) ^ n *
          (Real.Gamma (ν.re + 1) / ‖Complex.Gamma (ν + 1)‖) := by
        rw [hpow]
        refine mul_le_mul_of_nonneg_left hratio ?_
        positivity
    _ = (a / 2) ^ ν.re * Real.Gamma (ν.re + 1) / ‖Complex.Gamma (ν + 1)‖ *
          (1 / s.re) ^ (ν.re + 1) * ((a ^ 2 / (4 * s.re)) ^ n / (Nat.factorial n)) := by
        field_simp [hG1]

/-- The series of integrated norms converges. GAPS 5.13, Synopsis 5.14. -/
lemma summable_integral_norm_cexp_besselSqrtTerm {ν s : ℂ} {a : ℝ} (ha : 0 < a)
    (hν : -1 < ν.re) (hs : 0 < s.re) :
    Summable fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ),
      ‖cexp (-(s * t)) * besselSqrtTerm ν a n t‖ := by
  set C : ℝ := (a / 2) ^ ν.re * Real.Gamma (ν.re + 1) / ‖Complex.Gamma (ν + 1)‖ *
    (1 / s.re) ^ (ν.re + 1)
  set r : ℝ := a ^ 2 / (4 * s.re)
  have hseries : Summable fun n : ℕ ↦ C * (r ^ n / (Nat.factorial n)) := by
    have hsum := (NormedSpace.expSeries_summable' (𝕂 := ℝ) r).mul_left C
    refine hsum.congr fun n ↦ ?_
    simp only [div_eq_mul_inv, smul_eq_mul]
    ring
  exact Summable.of_nonneg_of_le
    (fun n ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _)
    (fun n ↦ by simpa [C, r] using integral_norm_cexp_besselSqrtTerm_le ha hν hs n) hseries

/-- Each weighted Bessel summand is integrable on `(0, ∞)`. GAPS 5.13, Synopsis 5.14. -/
lemma integrableOn_cexp_besselSqrtTerm {ν s : ℂ} {a : ℝ} (hν : -1 < ν.re) (hs : 0 < s.re)
    (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ cexp (-(s * t)) * besselSqrtTerm ν a n t) (Ioi 0) := by
  have hre : 0 < (ν + 1 + n).re := by
    simp only [add_re, one_re, natCast_re]
    linarith [hν, show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  set c : ℂ := (a / 2 : ℂ) ^ ν * (-1 : ℂ) ^ n * (a / 2 : ℂ) ^ (2 * n) /
    ((Nat.factorial n : ℂ) * Complex.Gamma (ν + 1 + n))
  have hbase :=
    (integrableOn_cpow_mul_exp_neg_mul_Ioi (s := ν + 1 + n) (w := s) hre hs).const_mul c
  apply IntegrableOn.congr_fun hbase _ measurableSet_Ioi
  intro _ _
  rw [show (ν + 1 + n) - 1 = ν + n by ring]
  unfold besselSqrtTerm
  ring

/-- Laplace transform of one Bessel summand. GAPS 5.13, Synopsis 5.14. -/
lemma integral_cexp_besselSqrtTerm {ν s : ℂ} {a : ℝ} (hν : -1 < ν.re) (hs : 0 < s.re) (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), cexp (-(s * t)) * besselSqrtTerm ν a n t =
      (a / 2 : ℂ) ^ ν * (-1 : ℂ) ^ n * (a / 2 : ℂ) ^ (2 * n) / (Nat.factorial n : ℂ) /
        s ^ (ν + 1 + n) := by
  have hre : 0 < (ν + 1 + n).re := by
    simp only [add_re, one_re, natCast_re]
    linarith [hν, show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hG : Complex.Gamma (ν + 1 + n) ≠ 0 := Gamma_ne_zero_of_re_pos hre
  set c : ℂ := (a / 2 : ℂ) ^ ν * (-1 : ℂ) ^ n * (a / 2 : ℂ) ^ (2 * n) /
    ((Nat.factorial n : ℂ) * Complex.Gamma (ν + 1 + n))
  have hint := integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos (s := ν + 1 + n) (z := s) hre hs
  rw [show (ν + 1 + n) - 1 = ν + n by ring] at hint
  have hpull := integral_const_mul (μ := volume.restrict (Ioi (0 : ℝ))) c
    (fun t : ℝ ↦ (t : ℂ) ^ (ν + n) * cexp (-(s * t)))
  have hcongr : ∫ t in Ioi (0 : ℝ), cexp (-(s * t)) * besselSqrtTerm ν a n t =
      ∫ t in Ioi (0 : ℝ), c * ((t : ℂ) ^ (ν + n) * cexp (-(s * t))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
    unfold besselSqrtTerm
    ring
  rw [hcongr, hpull, hint, cpow_neg]
  simp only [c]
  field_simp [hG]

/-- The series of termwise Laplace transforms sums to the closed form. GAPS 5.13, Synopsis 5.14. -/
lemma tsum_cexp_besselSqrtTerm {ν s : ℂ} {a : ℝ} (hs : 0 < s.re) :
    ∑' n : ℕ, (a / 2 : ℂ) ^ ν * (-1 : ℂ) ^ n * (a / 2 : ℂ) ^ (2 * n) / (Nat.factorial n : ℂ) /
        s ^ (ν + 1 + n) =
      (a / 2 : ℂ) ^ ν * cexp (-(a ^ 2 / (4 * s))) / s ^ (ν + 1) := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  set w : ℂ := -(a ^ 2 / (4 * s))
  have hterm (n : ℕ) :
      (a / 2 : ℂ) ^ ν * (-1 : ℂ) ^ n * (a / 2 : ℂ) ^ (2 * n) / (Nat.factorial n : ℂ) /
          s ^ (ν + 1 + n) =
        ((a / 2 : ℂ) ^ ν / s ^ (ν + 1)) * (w ^ n / (Nat.factorial n : ℂ)) := by
    have hsplit : s ^ (ν + 1 + n) = s ^ (ν + 1) * s ^ n := by
      rw [← cpow_natCast, ← cpow_add _ _ hs0]
    have hsign : (-1 : ℂ) ^ n * (a / 2 : ℂ) ^ (2 * n) / s ^ n = w ^ n := by
      simp only [w]
      rw [pow_mul, ← mul_pow, ← div_pow]
      congr 1
      ring
    rw [hsplit]
    calc
      (a / 2 : ℂ) ^ ν * (-1 : ℂ) ^ n * (a / 2 : ℂ) ^ (2 * n) / (Nat.factorial n : ℂ) /
          (s ^ (ν + 1) * s ^ n)
        = (a / 2 : ℂ) ^ ν / s ^ (ν + 1) *
            (((-1 : ℂ) ^ n * (a / 2 : ℂ) ^ (2 * n) / s ^ n) / (Nat.factorial n : ℂ)) := by
          ring
      _ = (a / 2 : ℂ) ^ ν / s ^ (ν + 1) * (w ^ n / (Nat.factorial n : ℂ)) := by rw [hsign]
  have hexp : ∑' n : ℕ, w ^ n / (Nat.factorial n : ℂ) = cexp w := by
    rw [← congr_fun NormedSpace.exp_eq_tsum_div w, ← congr_fun Complex.exp_eq_exp_ℂ w]
  rw [tsum_congr hterm, tsum_mul_left, hexp, ← mul_div_right_comm]

/-- `t ↦ t^{ν/2} J_ν(a √t)` is continuous on `(0, ∞)`. GAPS 5.13, Synopsis 5.14. -/
lemma continuousOn_cpow_mul_besselJ_sqrt {ν : ℂ} {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (ν / 2) * Complex.besselJ ν (a * Real.sqrt t))
      (Ioi 0) := by
  intro t ht
  refine ContinuousAt.continuousWithinAt ?_
  refine ContinuousAt.mul ?_ ?_
  · exact continuousAt_ofReal_cpow_const t (ν / 2) (Or.inr ht.ne')
  · have hpos : 0 < a * Real.sqrt t := mul_pos ha (Real.sqrt_pos.2 ht)
    have hmem : (a : ℂ) * (Real.sqrt t : ℂ) ∈ slitPlane := by
      rw [← Complex.ofReal_mul]
      exact ofReal_mem_slitPlane.2 hpos
    have harg : ContinuousAt (fun u : ℝ ↦ (a : ℂ) * (Real.sqrt u : ℂ)) t :=
      continuousAt_const.mul
        (continuous_ofReal.continuousAt.comp Real.continuous_sqrt.continuousAt)
    exact ContinuousAt.comp (f := fun u : ℝ ↦ (a : ℂ) * (Real.sqrt u : ℂ))
      (g := Complex.besselJ ν) (analyticAt_besselJ ν hmem).continuousAt harg

/-- Absolute convergence of `𝓛 [t^{ν/2} J_ν(a √t)]`. GAPS 5.13, Synopsis 5.14. -/
lemma laplaceIntegrable_cpow_mul_besselJ_sqrt {ν s : ℂ} {a : ℝ} (hν : -1 < ν.re) (ha : 0 < a)
    (hs : 0 < s.re) :
    LaplaceIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (ν / 2) *
      Complex.besselJ ν (a * Real.sqrt t)) s := by
  rw [LaplaceIntegrable]
  set f : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (ν / 2) * Complex.besselJ ν (a * Real.sqrt t)
  set F : ℕ → ℝ → ℂ := fun n t ↦ cexp (-(s * t)) * besselSqrtTerm ν a n t
  have hF (n : ℕ) : IntegrableOn (F n) (Ioi 0) := integrableOn_cexp_besselSqrtTerm hν hs n
  have hSn : Summable fun n ↦ ∫ t in Ioi 0, ‖F n t‖ :=
    summable_integral_norm_cexp_besselSqrtTerm ha hν hs
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hcont : ContinuousOn (fun t : ℝ ↦ cexp (-(s * t)) * f t) (Ioi (0 : ℝ)) := by
    intro t ht
    exact ((continuous_cexp_neg_mul s).continuousAt.mul
      ((continuousOn_cpow_mul_besselJ_sqrt ha).continuousAt
        (isOpen_Ioi.mem_nhds ht))).continuousWithinAt
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ cexp (-(s * t)) • f t) μ := by
    refine (hcont.aestronglyMeasurable measurableSet_Ioi).congr ?_
    filter_upwards with t
    exact (smul_eq_mul (cexp (-(s * t))) (f t)).symm
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hpt : ∀ᵐ t : ℝ ∂μ, ‖cexp (-(s * t)) • f t‖ₑ ≤ ∑' n, ‖F n t‖ₑ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    simp only [f, smul_eq_mul]
    rw [cpow_mul_besselJ_sqrt_eq_tsum ha ht0, ← tsum_mul_left]
    exact eNorm_tsum_le_tsum_eNorm
  refine lt_of_le_of_lt (lintegral_mono_ae hpt) ?_
  rw [lintegral_tsum (fun n ↦ (hF n).aestronglyMeasurable.eNorm)]
  have heq (n : ℕ) :
      ∫⁻ t, ‖F n t‖ₑ ∂volume.restrict (Ioi (0 : ℝ)) =
        ENNReal.ofReal (∫ t, ‖F n t‖ ∂volume.restrict (Ioi (0 : ℝ))) := by
    simp_rw [← ofReal_norm]
    exact (ofReal_integral_eq_lintegral_ofReal (hF n).norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _)).symm
  simp_rw [heq]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _) hSn]
  exact ENNReal.ofReal_lt_top

/-- Evaluation of the absolutely convergent integral. GAPS 5.13, Synopsis 5.14. -/
lemma integral_cexp_cpow_mul_besselJ_sqrt {ν s : ℂ} {a : ℝ} (hν : -1 < ν.re) (ha : 0 < a)
    (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), cexp (-(s * t)) •
        ((t : ℂ) ^ (ν / 2) * Complex.besselJ ν (a * Real.sqrt t)) =
      (a / 2 : ℂ) ^ ν * cexp (-(a ^ 2 / (4 * s))) / s ^ (ν + 1) := by
  set F : ℕ → ℝ → ℂ := fun n t ↦ cexp (-(s * t)) * besselSqrtTerm ν a n t
  have hF (n : ℕ) : Integrable (F n) (volume.restrict (Ioi 0)) :=
    integrableOn_cexp_besselSqrtTerm hν hs n
  have hSn : Summable fun n ↦ ∫ t, ‖F n t‖ ∂volume.restrict (Ioi 0) :=
    summable_integral_norm_cexp_besselSqrtTerm ha hν hs
  have hinter := integral_tsum_of_summable_integral_norm hF hSn
  have hpt : (fun t ↦ ∑' n, F n t) =ᵐ[volume.restrict (Ioi 0)]
      fun t ↦ cexp (-(s * t)) • ((t : ℂ) ^ (ν / 2) * Complex.besselJ ν (a * Real.sqrt t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    rw [tsum_mul_left, cpow_mul_besselJ_sqrt_eq_tsum ha ht0, smul_eq_mul]
  rw [integral_congr_ae hpt] at hinter
  rw [← hinter, tsum_congr (fun n ↦ integral_cexp_besselSqrtTerm hν hs n)]
  exact tsum_cexp_besselSqrtTerm (a := a) hs

/-- **`t^{ν/2} J_ν(a√t)`**: for `re ν > -1`, `a > 0`, `re s > 0`,
`𝓛 [t^{ν/2} J_ν(a√t)] (s) = (a/2)^ν e^{-a²/(4s)} / s^{ν+1}`. GAPS 5.13, Synopsis 5.14; Doetsch,
table, p. 320, nos. 47 and 48. -/
theorem hasLaplace_cpow_mul_besselJ_sqrt {ν s : ℂ} {a : ℝ} (hν : -1 < ν.re)
    (ha : 0 < a) (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ (t : ℂ) ^ (ν / 2) * Complex.besselJ ν (a * Real.sqrt t)) s
      ((a / 2 : ℂ) ^ ν * cexp (-(a ^ 2 / (4 * s))) / s ^ (ν + 1)) := by
  exact integral_cexp_cpow_mul_besselJ_sqrt hν ha hs ▸
    (laplaceIntegrable_cpow_mul_besselJ_sqrt hν ha hs).hasLaplace

end Bessel

end SFIT.Laplace
