/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Mellin.Analytic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import DLMF.Bessel.Basic.Definitions
import SFIT.Mellin.Relations
import DLMF.Gamma.IntegralRepresentations.PrymAndOscillatory
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.LeftRightNhds
import DLMF.Bessel.KMellin
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate

/-!
# Elementary Mellin transform pairs

Mellin pairs with their strips, in the absolute (`HasMellin`) or improper (limit of integrals
over `(0, R)`) sense. Pairs present upstream are not restated: `e^{-x} ↦ Γ` is
`SFIT.Mellin.hasMellin_exp_neg` (from Mathlib's Euler integral), `1_{(0,1]} ↦ 1/s` is Mathlib's
`hasMellin_one_Ioc`, `(1+x)^{-a} ↦ Γ(s)Γ(a-s)/Γ(a)` is TauCeti's
`Complex.hasMellin_one_add_cpow_neg`, the principal-value pair `(1-x)^{-1} ↦ π cot πs` is
lean-DLMF's `DLMF.AlgebraicAnalytic.tendsto_mellin_inv_one_sub_pv`, and the value of
`𝓜[log(1+ax)](s) = π/(s a^s sin πs)` is lean-DLMF's
`DLMF.AlgebraicAnalytic.mellin_log_one_add_mul`. The Macdonald function `K_ν` is lean-DLMF's
`DLMF.Bessel.besselK`, and `J_ν` is Mathlib's `Complex.besselJ`.

GAPS.md, entry 6.12 (synopsis 6.12, 6.13): PK, (3.2.6), p. 88, (3.3.8)–(3.3.9), p. 91,
p. 92, (3.3.27)–(3.3.28), pp. 94–95, (3.3.35), p. 97; BMS, 2.2.1.1–2.2.1.2, p. 20, 3.10.1.2,
p. 150, 3.14.1.3, p. 204, Appendix I, pp. 560–561; Sneddon, (4-1-7), (4-1-8), (4-1-12),
(4-1-13), pp. 263–264.

## Main results

* `SFIT.Mellin.hasMellin_exp_neg_pi_mul_sq`: `e^{-πx²} ↦ ½ π^{-s/2} Γ(s/2)` (proved).
* `SFIT.Mellin.hasMellin_indicator_log_pow`: `1_{(0,1]} (log x)^n ↦ (-1)^n n! s^{-n-1}` (proved).
* `SFIT.Mellin.hasMellin_besselK_mul`: `K_ν(ax) ↦ 2^{s-2} a^{-s} Γ((s-ν)/2) Γ((s+ν)/2)`
  (proved, from lean-DLMF).
* `SFIT.Mellin.hasMellin_two_mul_besselK_zero_sqrt`: `2 K_0(2√x) ↦ Γ(s)²` (proved).
* `SFIT.Mellin.hasMellin_exp_neg_sub_sum`: `e^{-x} - ∑_{k ≤ n} (-x)^k/k! ↦ Γ` (proved, from
  lean-DLMF).
* `SFIT.Mellin.hasMellin_log_abs_one_sub`: `log |1-x| ↦ π cot(πs)/s` (admitted).
* `SFIT.Mellin.tendsto_integral_cpow_mul_besselJ`, `SFIT.Mellin.hasMellin_besselJ_sqrt`: the
  Bessel pairs (admitted).
-/

public section

open Set MeasureTheory Complex Filter Topology intervalIntegral
open scoped Nat

namespace SFIT.Mellin

/-- The Gaussian pair: `𝓜[e^{-πx²}](s) = ½ π^{-s/2} Γ(s/2)` for `Re s > 0`, with absolute
convergence. GAPS 6.12, Synopsis 6.12; PK, (3.3.27), p. 94. -/
theorem hasMellin_exp_neg_pi_mul_sq {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun x : ℝ => (Real.exp (-(Real.pi * x ^ 2)) : ℂ)) s
      (1 / 2 * (Real.pi : ℂ) ^ (-(s / 2)) * Gamma (s / 2)) := by
  have hs2 : 0 < (s / 2).re := by simpa using hs
  set g : ℝ → ℂ := fun u => (Real.exp (-u) : ℂ)
  have hg := hasMellin_exp_neg hs2
  have hgπ : HasMellin (fun u : ℝ => g (Real.pi * u)) (s / 2)
      ((Real.pi : ℂ) ^ (-(s / 2)) * Gamma (s / 2)) :=
    ⟨(MellinConvergent.comp_mul_left Real.pi_pos).mpr hg.1, by
      rw [mellin_comp_mul_left _ _ Real.pi_pos, hg.2, smul_eq_mul]⟩
  have hcomp : HasMellin (fun t : ℝ => g (Real.pi * t ^ (2 : ℝ))) s
      (|(2 : ℝ)|⁻¹ • ((Real.pi : ℂ) ^ (-(s / 2)) * Gamma (s / 2))) := by
    refine ⟨(MellinConvergent.comp_rpow (f := fun u : ℝ => g (Real.pi * u)) two_ne_zero).mpr ?_,
      ?_⟩
    · simpa using hgπ.1
    · rw [mellin_comp_rpow (fun u : ℝ => g (Real.pi * u)), show s / ((2 : ℝ) : ℂ) = s / 2 by
        push_cast; rfl, hgπ.2]
  refine (TauCeti.hasMellin_congr (f := fun t => g (Real.pi * t ^ (2 : ℝ)))
    fun x _ => ?_).mp ?_
  · simp only [g, Real.rpow_two]
  · convert hcomp using 1
    rw [abs_two, Complex.real_smul]
    push_cast
    ring

/-- The logarithmic pair: for `n ∈ ℕ` and `Re s > 0`, `𝓜[1_{(0,1]} (log x)^n](s) = (-1)^n n! /
s^{n+1}`, with absolute convergence. PK, (3.3.8), p. 91. From the logarithm rule
`iteratedDeriv_mellin` and `hasMellin_one_Ioc`. GAPS 6.12, Synopsis 6.12. -/
theorem hasMellin_indicator_log_pow (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    HasMellin ((Ioc 0 1).indicator fun x : ℝ => (Real.log x : ℂ) ^ n) s
      ((-1) ^ n * n ! / s ^ (n + 1)) := by
  set g : ℝ → ℂ := (Ioc 0 1).indicator fun _ => 1
  have hg : ∀ σ ∈ Ioo 0 (s.re + 1), MellinConvergent g σ := fun σ hσ =>
    (hasMellin_one_Ioc (s := σ) (by simpa using hσ.1)).1
  have hs' : s.re ∈ Ioo 0 (s.re + 1) := ⟨hs, by linarith⟩
  have hfun : (fun x : ℝ => (Real.log x : ℂ) ^ n • g x) =
      (Ioc 0 1).indicator fun x : ℝ => (Real.log x : ℂ) ^ n := by
    ext x
    by_cases hx : x ∈ Ioc 0 1 <;> simp [g, hx]
  have hconv := mellinConvergent_log_pow_smul hg n hs'
  have hderiv := iteratedDeriv_mellin hg n hs'
  rw [hfun] at hconv hderiv
  refine ⟨hconv, ?_⟩
  rw [← hderiv]
  have hev : mellin g =ᶠ[𝓝 s] fun z => z⁻¹ := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with z hz
    rw [(hasMellin_one_Ioc hz).2, one_div]
  rw [hev.iteratedDeriv_eq, iteratedDeriv_eq_iterate, iter_deriv_inv]
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  rw [show (-1 - n : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
    div_eq_mul_inv]

/-- The Macdonald pair: for `a > 0` and `|Re ν| < Re s`, `𝓜[K_ν(ax)](s) = 2^{s-2} a^{-s} Γ((s-ν)/2)
Γ((s+ν)/2)`, with absolute convergence. BMS, 3.14.1.3, p. 204. From lean-DLMF's
`DLMF.Bessel.besselK_mellin` (DLMF 10.43.19). GAPS 6.12, Synopsis 6.13. -/
theorem hasMellin_besselK_mul {ν s : ℂ} {a : ℝ} (ha : 0 < a) (hs : |ν.re| < s.re) :
    HasMellin (fun x : ℝ => DLMF.Bessel.besselK ν ((a * x : ℝ) : ℂ)) s
      (2 ^ (s - 2) * (a : ℂ) ^ (-s) * Gamma ((s - ν) / 2) * Gamma ((s + ν) / 2)) := by
  have h := DLMF.Bessel.besselK_mellin hs
  refine ⟨(MellinConvergent.comp_mul_left (f := fun t : ℝ => DLMF.Bessel.besselK ν t) ha).mpr
    (by simpa [MellinConvergent] using h.1), ?_⟩
  rw [mellin_comp_mul_left (fun t : ℝ => DLMF.Bessel.besselK ν t) s ha, smul_eq_mul]
  have hm : mellin (fun t : ℝ => DLMF.Bessel.besselK ν t) s =
      2 ^ (s - 2) * Gamma ((s - ν) / 2) * Gamma ((s + ν) / 2) := by
    rw [← h.2]; rfl
  rw [hm]
  ring

/-- The pair `2 K_0(2√x) ↦ Γ(s)²` for `Re s > 0`, with absolute convergence. GAPS 6.12,
Synopsis 6.13; BMS, Appendix I, p. 560; PK, (3.3.35), p. 97. -/
theorem hasMellin_two_mul_besselK_zero_sqrt {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun x : ℝ => 2 * DLMF.Bessel.besselK 0 ((2 * Real.sqrt x : ℝ) : ℂ)) s
      (Gamma s ^ 2) := by
  have h2s : |(0 : ℂ).re| < (2 * s).re := by simp; linarith
  have hK := hasMellin_besselK_mul (ν := 0) two_pos h2s
  set k : ℝ → ℂ := fun u => DLMF.Bessel.besselK 0 ((2 * u : ℝ) : ℂ)
  have hcomp : HasMellin (fun t : ℝ => (2 : ℂ) * k (t ^ (1 / 2 : ℝ))) s
      (2 * (|(1 / 2 : ℝ)|⁻¹ • mellin k (2 * s))) := by
    have hc : MellinConvergent (fun t : ℝ => k (t ^ (1 / 2 : ℝ))) s :=
      (MellinConvergent.comp_rpow (f := k) (by norm_num)).mpr (by
        convert hK.1 using 2; push_cast; ring)
    refine ⟨by simpa [smul_eq_mul] using hc.const_smul (2 : ℂ), ?_⟩
    rw [show (fun t : ℝ => (2 : ℂ) * k (t ^ (1 / 2 : ℝ))) =
      fun t => (2 : ℂ) • k (t ^ (1 / 2 : ℝ)) from rfl, mellin_const_smul, mellin_comp_rpow,
      smul_eq_mul]
    congr 3
    push_cast
    ring
  refine (TauCeti.hasMellin_congr (f := fun t => (2 : ℂ) * k (t ^ (1 / 2 : ℝ)))
    fun x _ => ?_).mp ?_
  · simp only [k, Real.sqrt_eq_rpow]
  · convert hcomp using 1
    rw [hK.2]
    have hG : Gamma ((2 * s - 0) / 2) = Gamma s := by congr 1; ring
    have hG' : Gamma ((2 * s + 0) / 2) = Gamma s := by congr 1; ring
    rw [hG, hG', abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), Complex.real_smul]
    have h2 : (2 : ℂ) ^ (2 * s - 2) * (2 : ℂ) ^ (-(2 * s)) = 1 / 4 := by
      rw [← cpow_add _ _ two_ne_zero, show 2 * s - 2 + -(2 * s) = -2 by ring,
        show (-2 : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, cpow_intCast]
      norm_num
    push_cast
    linear_combination (-(2 : ℂ) * 2 * Gamma s ^ 2) * h2

/-- The truncated exponential pair: for `n ∈ ℕ` and `-(n+1) < Re s < -n`, the Mellin transform
of `e^{-x} - ∑_{k ≤ n} (-x)^k/k!` converges absolutely and equals `Γ(s)` (Cauchy–Saalschütz). The
value is lean-DLMF's `DLMF.Gamma.Gamma_truncated_exp`; convergence follows because `Γ(s) ≠ 0`.
GAPS 6.12, also 6.6 (vi); Synopsis 6.7, 6.12; BMS, 2.2.1.2, p. 20. -/
theorem hasMellin_exp_neg_sub_sum {n : ℕ} {s : ℂ} (hs₀ : -(n + 1 : ℝ) < s.re)
    (hs₁ : s.re < -n) :
    HasMellin (fun x : ℝ => cexp (-x) - ∑ k ∈ Finset.range (n + 1), (-x : ℂ) ^ k / k !)
      s (Gamma s) := by
  have hval : mellin (fun x : ℝ => cexp (-x) - ∑ k ∈ Finset.range (n + 1), (-x : ℂ) ^ k / k !)
      s = Gamma s := by
    rw [DLMF.Gamma.Gamma_truncated_exp (by exact_mod_cast hs₀) (by exact_mod_cast hs₁), mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [smul_eq_mul, neg_pow (t : ℂ), mul_comm ((-1 : ℂ) ^ _)]
  refine ⟨?_, hval⟩
  by_contra h
  have hne : Gamma s ≠ 0 := Complex.Gamma_ne_zero fun m hm => by
    have hre := congrArg Complex.re hm
    simp only [neg_re, natCast_re] at hre
    have h1 : (m : ℝ) < n + 1 := by linarith
    have h2 : (n : ℝ) < m := by linarith
    have h1' : m < n + 1 := by exact_mod_cast h1
    have h2' : n < m := by exact_mod_cast h2
    omega
  exact hne (hval ▸ (by simpa [mellin] using integral_undef h))

/-- The pair `log |1 - x| ↦ π cot(πs)/s`: for `-1 < Re s < 0` the Mellin transform converges
absolutely and equals `π cos(πs) / (s sin(πs))`. GAPS 6.12, Synopsis 6.12; PK, p. 92. -/
theorem hasMellin_log_abs_one_sub {s : ℂ} (hs₀ : -1 < s.re) (hs₁ : s.re < 0) :
    HasMellin (fun x : ℝ => (Real.log |1 - x| : ℂ)) s
      (Real.pi * Complex.cos (Real.pi * s) / (s * Complex.sin (Real.pi * s))) := by
  -- BLOCKED: no Mathlib Mellin transform of `log |1 - x|`.
  sorry

/-- Weber's pair: for `a > 0` and `-Re ν < Re s < 3/2`, `∫₀^R x^{s-1} J_ν(ax) dx → 2^{s-1} a^{-s}
Γ((ν+s)/2) / Γ((ν-s)/2 + 1)` as `R → ∞` (absolutely convergent for `Re s < 1/2`; the value is `0` at
the zeros of `1/Γ((ν-s)/2+1)`). GAPS 6.12, Synopsis 6.13; BMS, 3.10.1.2, p. 150; PK, p. 84. -/
theorem tendsto_integral_cpow_mul_besselJ {ν s : ℂ} {a : ℝ} (ha : 0 < a) (hs₀ : -ν.re < s.re)
    (hs₁ : s.re < 3 / 2) :
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * besselJ ν (a * x)) atTop
      (𝓝 (2 ^ (s - 1) * (a : ℂ) ^ (-s) * Gamma ((ν + s) / 2) / Gamma ((ν - s) / 2 + 1))) := by
  -- BLOCKED: Weber's discontinuous integral for `J_ν`. Not in Mathlib.
  sorry

/-- The pair `x^{-ν/2} J_ν(2√x) ↦ Γ(s) / Γ(1+ν-s)`: for `0 < Re s < Re ν / 2 + 1/4` the Mellin
transform converges absolutely. GAPS 6.12, Synopsis 6.13; PK, p. 84; BMS, Appendix I, p. 561. -/
theorem hasMellin_besselJ_sqrt {ν s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < ν.re / 2 + 1 / 4) :
    HasMellin (fun x : ℝ => (x : ℂ) ^ (-ν / 2) * besselJ ν (2 * Real.sqrt x)) s
      (Gamma s / Gamma (1 + ν - s)) := by
  -- BLOCKED: Mellin transform of `x^{-ν/2} J_ν(2√x)`. Not in Mathlib.
  sorry

end SFIT.Mellin
