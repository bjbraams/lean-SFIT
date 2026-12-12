/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Mellin.Basic.Sinc
public import SFIT.Mellin.Basic.MellinDeriv
public import SFIT.Mellin.Basic.L2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Mellin–Poisson summation and exponential sampling

In logarithmic coordinates `G(u) = e^{cu} f(e^u)` the Mellin transform on `Re s = c` is a
Fourier transform, and Poisson summation and Shannon sampling for `G` become the Mellin–Poisson
formula `∑_k f(e^{k/T}) e^{kc/T} = T ∑_k 𝓜f(c + 2πiTk)` and the exponential sampling formula
`f(x) = ∑_k f(e^{k/T}) lin_{c/T}(e^{-k} x^T)` for Mellin-bandlimited `f`, with the Mellin sinc
`lin_c(x) = x^{-c} sinc(π log x)` (`SFIT.Mellin.mellinSinc`). The interpolation property
`lin_c(e^k) = δ_{k0}` is `SFIT.Mellin.mellinSinc_exp_intCast` (proved, foundational layer).

GAPS.md, entry 6.16 (synopsis 6.16): BBMS, Theorem 6.98, p. 193, Corollary 6.100,
p. 195, Definition 8.1, p. 217, Lemma 12.2, p. 321, and Theorem 12.4 (exponential sampling),
pp. 322–323.

## Main results

* `SFIT.Mellin.summable_mellin_poisson`, `SFIT.Mellin.tsum_mellin_poisson`: Mellin–Poisson
  summation (admitted).
* `SFIT.Mellin.memLp_mellinSinc`: `lin_c` lies in `X²_c` (proved).
* `SFIT.Mellin.mellin_mellinSinc_eq`: the Mellin transform of `lin_c` (admitted).
* `SFIT.Mellin.summable_norm_exponential_sampling`, `SFIT.Mellin.hasSum_exponential_sampling`:
  exponential sampling (admitted).
* `SFIT.Mellin.tendstoUniformlyOn_exponential_sampling`: uniform convergence of the weighted
  symmetric partial sums (admitted).
-/

public section

open Set MeasureTheory Complex Filter Topology

namespace SFIT.Mellin

/-- `sinc(πu)² ≤ 2(1 + u²)⁻¹` on `ℝ`. GAPS 6.16, Synopsis 6.16. -/
private lemma sq_sinc_pi_le (u : ℝ) :
    (Real.sinc (Real.pi * u)) ^ 2 ≤ 2 * (1 + u ^ 2)⁻¹ := by
  have hsq : (Real.sinc (Real.pi * u)) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)
  by_cases hu : |u| ≤ 1
  · have hu2 : u ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) hu
    refine hsq.trans ?_
    rw [le_mul_inv_iff₀ (by positivity), one_mul]
    linarith
  · have hu1 : 1 < |u| := lt_of_not_ge hu
    have hu0 : u ≠ 0 := abs_pos.mp (zero_lt_one.trans hu1)
    have hπu : Real.pi * u ≠ 0 := mul_ne_zero Real.pi_ne_zero hu0
    have hsin : |Real.sinc (Real.pi * u)| ≤ |u|⁻¹ := by
      rw [Real.sinc_of_ne_zero hπu, abs_div, abs_mul, abs_of_pos Real.pi_pos]
      rw [div_le_iff₀ (by positivity)]
      calc
        |Real.sin (Real.pi * u)| ≤ 1 := Real.abs_sin_le_one _
        _ ≤ Real.pi := by linarith [Real.two_le_pi]
        _ = |u|⁻¹ * (Real.pi * |u|) := by
          rw [mul_comm, mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hu0), mul_one]
    have hsq' : (Real.sinc (Real.pi * u)) ^ 2 ≤ (u ^ 2)⁻¹ := by
      rw [← sq_abs]
      calc
        |Real.sinc (Real.pi * u)| ^ 2 ≤ (|u|⁻¹) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hsin 2
        _ = (u ^ 2)⁻¹ := by rw [inv_pow, sq_abs]
    refine hsq'.trans ?_
    rw [inv_eq_one_div, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hsqlt : 1 < u ^ 2 := by
      rw [← sq_abs]
      have hfac : |u| ^ 2 - 1 = (|u| - 1) * (|u| + 1) := by ring
      linarith [hfac, mul_pos (by linarith : (0 : ℝ) < |u| - 1)
        (by linarith : (0 : ℝ) < |u| + 1)]
    linarith

/-- `u ↦ sinc(πu)²` is integrable on `ℝ`. GAPS 6.16, Synopsis 6.16. -/
private lemma integrable_sq_sinc_pi :
    Integrable fun u : ℝ => (Real.sinc (Real.pi * u)) ^ 2 := by
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul 2)
    ((Real.continuous_sinc.comp (continuous_const_mul Real.pi)).pow
      2).aestronglyMeasurable ?_
  refine ae_of_all _ fun u => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_sinc_pi_le u

/-- On `(0, ∞)`, the weighted square norm of `lin_c` is `sinc(π log x)² / x`. GAPS 6.16,
Synopsis 6.16. -/
private lemma norm_sq_mellinSinc_mul_rpow {c x : ℝ} (hx : 0 < x) :
    ‖(mellinSinc c x : ℂ)‖ ^ 2 * x ^ (2 * c - 1) =
      x⁻¹ * (Real.sinc (Real.pi * Real.log x)) ^ 2 := by
  have hnn : 0 ≤ x ^ (-c) := Real.rpow_nonneg hx.le _
  rw [mellinSinc_def, norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, mul_pow, sq_abs]
  have hpow : (x ^ (-c)) ^ 2 = x ^ (-(2 * c)) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hx.le]
    congr 1
    ring
  have hadd : x ^ (-(2 * c)) * x ^ (2 * c - 1) = x ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  rw [hpow, mul_assoc, mul_left_comm, hadd, Real.rpow_neg_one, mul_comm]

/-- Mellin–Poisson summation, convergence: let `T > 0`, `f ∈ W¹_c` (`MemMellinSobolev 1 c f`)
and `∑_k |𝓜f(c + 2πiTk)| < ∞`. Then `∑_k f(e^{k/T}) e^{kc/T}` converges absolutely.
GAPS 6.16 (i), Synopsis 6.16; BBMS, Corollary 6.100, p. 195. -/
theorem summable_mellin_poisson {f : ℝ → ℂ} {c T : ℝ} (hT : 0 < T)
    (hf : MemMellinSobolev 1 c f)
    (hsum : Summable fun k : ℤ => ‖mellin f (c + 2 * Real.pi * T * k * I)‖) :
    Summable (fun k : ℤ => ‖f (Real.exp (k / T)) * Real.exp (k * c / T)‖) := by
  -- BLOCKED: `MemMellinSobolev` gives no `|G(u)| ≤ C(1+|u|)^{-1-δ}` for `G u = e^{cu} f(e^u)`.
  sorry

/-- Mellin–Poisson summation: let `T > 0`, `f ∈ W¹_c` (`MemMellinSobolev 1 c f`) and
`∑_k |𝓜f(c + 2πiTk)| < ∞`. Then `∑_k f(e^{k/T}) e^{kc/T} = T ∑_k 𝓜f(c + 2πiTk)`.
GAPS 6.16 (i), Synopsis 6.16; BBMS, Corollary 6.100, p. 195. -/
theorem tsum_mellin_poisson {f : ℝ → ℂ} {c T : ℝ} (hT : 0 < T)
    (hf : MemMellinSobolev 1 c f)
    (hsum : Summable fun k : ℤ => ‖mellin f (c + 2 * Real.pi * T * k * I)‖) :
    ∑' k : ℤ, f (Real.exp (k / T)) * Real.exp (k * c / T) =
      T * ∑' k : ℤ, mellin f (c + 2 * Real.pi * T * k * I) := by
  -- BLOCKED: `MemMellinSobolev` gives no `|G(u)| ≤ C(1+|u|)^{-1-δ}` for `G u = e^{cu} f(e^u)`.
  sorry

/-- The Mellin sinc lies in `X²_c`. GAPS 6.16 (ii), Synopsis 6.16; BBMS, Lemma 12.2, p. 321. -/
theorem memLp_mellinSinc (c : ℝ) :
    MemLp (fun x => (mellinSinc c x : ℂ)) 2 (mellinL2Measure c) := by
  set f : ℝ → ℂ := fun x => (mellinSinc c x : ℂ)
  have hcont : ContinuousOn f (Ioi 0) := by
    have hlog : ContinuousOn Real.log (Ioi 0) :=
      Real.continuousOn_log.mono fun x hx =>
        mem_compl_singleton_iff.mpr (ne_of_gt hx)
    have hpow : ContinuousOn (fun x : ℝ => x ^ (-c)) (Ioi 0) :=
      continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)
    have hsinc : ContinuousOn (fun x => Real.sinc (Real.pi * Real.log x)) (Ioi 0) :=
      Real.continuous_sinc.comp_continuousOn (hlog.const_mul Real.pi)
    exact continuous_ofReal.comp_continuousOn (hpow.mul hsinc)
  have hmeas : AEStronglyMeasurable f (mellinL2Measure c) :=
    (hcont.aestronglyMeasurable measurableSet_Ioi).mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [← integrable_norm_rpow_iff hmeas two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  rw [mellinL2Measure_def, integrable_withDensity_iff_integrable_smul'
    (measurable_mellinL2Weight c) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine ((integrableOn_comp_log_Ioi_zero fun u : ℝ =>
    (Real.sinc (Real.pi * u)) ^ 2).2 integrable_sq_sinc_pi).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [smul_eq_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hx.le _), smul_eq_mul,
    ← norm_sq_mellinSinc_mul_rpow hx]
  exact mul_comm _ _

/-- The Mellin transform of the Mellin sinc: the `L²` transform `𝓜_c[lin_c]`
(`SFIT.Mellin.existsUnique_mellinL2`) is `(2π)^{-1/2} 1_{[-π, π]}`. Stated as: every linear
isometric equivalence `U` with the characterizing property of `𝓜_c` maps `lin_c` to
`(2π)^{-1/2} 1_{[-π, π]}`. GAPS 6.16 (ii), Synopsis 6.16; BBMS, Lemma 12.2, p. 321. -/
theorem mellin_mellinSinc_eq (c : ℝ)
    (U : Lp ℂ 2 (mellinL2Measure c) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hU : ∀ (f : ℝ → ℂ), MellinConvergent f c → ∀ hf₂ : MemLp f 2 (mellinL2Measure c),
      (U (hf₂.toLp f) : ℝ → ℂ) =ᵐ[volume]
        fun τ => ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) * mellin f (c + τ * I)) :
    (U ((memLp_mellinSinc c).toLp _) : ℝ → ℂ) =ᵐ[volume]
      (Icc (-Real.pi) Real.pi).indicator fun _ => (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  -- BLOCKED: `sinc ∉ L¹`, so `lin_c` is not `MellinConvergent`; needs density of `X_c ∩ X²_c`.
  sorry

/-- Exponential sampling, absolute convergence: let `T > 0` and `f ∈ X_c` continuous on
`(0, ∞)` with `𝓜f(c + iτ) = 0` for `|τ| > πT`. Then for every `x > 0` the sampling series
`∑_k f(e^{k/T}) lin_{c/T}(e^{-k} x^T)` converges absolutely. GAPS 6.16 (iii), Synopsis 6.16;
BBMS, Theorem 12.4, pp. 322–323. -/
theorem summable_norm_exponential_sampling {f : ℝ → ℂ} {c T : ℝ} (hT : 0 < T)
    (hf : MellinConvergent f c) (hfc : ContinuousOn f (Ioi 0))
    (hband : ∀ τ : ℝ, Real.pi * T < |τ| → mellin f (c + τ * I) = 0) {x : ℝ} (hx : 0 < x) :
    Summable (fun k : ℤ =>
      ‖f (Real.exp (k / T)) * mellinSinc (c / T) (Real.exp (-k) * x ^ T)‖) := by
  -- BLOCKED: no Shannon theorem in Mathlib or TauCeti; needs bandlimited Poisson summation.
  sorry

/-- Exponential sampling: let `T > 0` and `f ∈ X_c` continuous on `(0, ∞)` with
`𝓜f(c + iτ) = 0` for `|τ| > πT`. Then for every `x > 0`,
`f(x) = ∑_k f(e^{k/T}) lin_{c/T}(e^{-k} x^T)`. GAPS 6.16 (iii), Synopsis 6.16; BBMS,
Theorem 12.4, pp. 322–323. -/
theorem hasSum_exponential_sampling {f : ℝ → ℂ} {c T : ℝ} (hT : 0 < T)
    (hf : MellinConvergent f c) (hfc : ContinuousOn f (Ioi 0))
    (hband : ∀ τ : ℝ, Real.pi * T < |τ| → mellin f (c + τ * I) = 0) {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℤ =>
      f (Real.exp (k / T)) * mellinSinc (c / T) (Real.exp (-k) * x ^ T)) (f x) := by
  -- BLOCKED: no Shannon theorem in Mathlib or TauCeti; needs bandlimited Poisson summation.
  sorry

/-- Uniform convergence in exponential sampling: under the hypotheses of
`hasSum_exponential_sampling`, `x^c ∑_{|k| ≤ N} f(e^{k/T}) lin_{c/T}(e^{-k} x^T) → x^c
f(x)` uniformly on `(0, ∞)` as `N → ∞`. GAPS 6.16 (iii), Synopsis 6.16; BBMS, Theorem 12.4,
pp. 322–323. -/
theorem tendstoUniformlyOn_exponential_sampling {f : ℝ → ℂ} {c T : ℝ} (hT : 0 < T)
    (hf : MellinConvergent f c) (hfc : ContinuousOn f (Ioi 0))
    (hband : ∀ τ : ℝ, Real.pi * T < |τ| → mellin f (c + τ * I) = 0) :
    TendstoUniformlyOn (fun (N : ℕ) (x : ℝ) => (x ^ c : ℝ) * ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        f (Real.exp (k / T)) * mellinSinc (c / T) (Real.exp (-k) * x ^ T))
      (fun x => (x ^ c : ℝ) * f x) atTop (Ioi 0) := by
  -- BLOCKED: uniform convergence needs the same missing bandlimited Poisson theorem.
  sorry

end SFIT.Mellin
