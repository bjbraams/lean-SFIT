/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Analysis.Asymptotics.Defs
import DLMF.Zeta.IntegralReps.ExponentialKernels

/-!
# Harmonic sums, the zeta function and the theta function

The Mellin transform of a harmonic sum `∑ λ_k f(μ_k x)` is `Λ(s) 𝓜f(s)` with the Dirichlet
series `Λ(s) = ∑ λ_k μ_k^{-s}`; Müntz's formula continues `ζ(s) 𝓜f(s)` into `0 < Re s < 1`;
and the classical pairs of `1/(e^x ∓ 1)` and of the theta function. The meromorphic
continuation, the functional equation of `ζ` and the theta transformation are in Mathlib
(`riemannZeta`, `riemannZeta_one_sub`, `jacobiTheta_S_smul`) and are not restated.

Junk values: `∑'` is `0` where the series diverges, which happens only on a null set of `x`
under the stated hypotheses and is invisible under the Mellin integral. Mathlib's
`riemannZeta 1` is a finite junk value, so pairs whose value has a removable singularity at
`s = 1`, such as `(1 - 2^{1-s}) Γ(s) ζ(s)`, exclude `s = 1`.

GAPS.md, entry 6.14 (synopsis 6.14): PK, §4.1.1, (4.1.1)–(4.1.6) and (4.1.11),
pp. 118–120, §4.1.2, (4.1.12)–(4.1.13), pp. 120–121; Sneddon, §4-7, (4-7-6) and (4-7-12),
pp. 284–285; Davies, §13.1, pp. 211–212; BMS, 2.2.4.1–2.2.4.2, p. 29.

## Main results

* `SFIT.Mellin.hasMellin_tsum_smul_comp_mul`: harmonic sums (admitted).
* `SFIT.Mellin.hasMellin_tsum_comp_nat_mul`: `𝓜[∑ f(nx)] = ζ 𝓜f` on `Re s > 1` (proved from
  the harmonic-sum theorem).
* `SFIT.Mellin.hasMellin_tsum_neg_one_pow_comp_nat_mul`: the alternating form (admitted).
* `SFIT.Mellin.riemannZeta_mul_mellin_eq_integral`: Müntz's formula (admitted).
* `SFIT.Mellin.hasMellin_one_div_exp_sub_one`: `1/(e^x - 1) ↦ Γ ζ` (proved, from lean-DLMF).
* The continued and alternating pairs and the theta pair (admitted).
-/

public section

open Set MeasureTheory Complex Filter Topology Asymptotics

namespace SFIT.Mellin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Harmonic sums (GAPS entry 6.14 (i); synopsis 6.14, and the first claim of 7.14): let
`λ_k ∈ ℂ`, `μ_k > 0` (countable index), `f ∈ X_{Re s}` and `∑ |λ_k| μ_k^{-Re s} < ∞`. Then
`g(x) = ∑ λ_k f(μ_k x)` converges absolutely for a.e. `x > 0`, `g ∈ X_{Re s}`, and
`𝓜g(s) = Λ(s) 𝓜f(s)` with `Λ(s) = ∑ λ_k μ_k^{-s}`. PK, (4.1.1), p. 118. -/
theorem hasMellin_tsum_smul_comp_mul {ι : Type*} [Countable ι] {lam : ι → ℂ} {μ : ι → ℝ}
    (hμ : ∀ k, 0 < μ k) {f : ℝ → E} {s : ℂ} (hf : MellinConvergent f s)
    (hΛ : Summable fun k => ‖lam k‖ * μ k ^ (-s.re)) :
    HasMellin (fun x => ∑' k, lam k • f (μ k * x)) s
      ((∑' k, lam k * (μ k : ℂ) ^ (-s)) • mellin f s) := by
  sorry

/-- The zeta harmonic sum (GAPS entry 6.14 (i); synopsis 6.14): for `Re s > 1` and
`f ∈ X_{Re s}`, `𝓜[∑_{n ≥ 1} f(nx)](s) = ζ(s) 𝓜f(s)`, with absolute convergence. PK, (4.1.2),
p. 118. -/
theorem hasMellin_tsum_comp_nat_mul {f : ℝ → E} {s : ℂ} (hs : 1 < s.re)
    (hf : MellinConvergent f s) :
    HasMellin (fun x => ∑' n : ℕ, f ((n + 1) * x)) s (riemannZeta s • mellin f s) := by
  have hμ : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  have hΛ : Summable fun n : ℕ => ‖(1 : ℂ)‖ * ((n : ℝ) + 1) ^ (-s.re) := by
    simp only [norm_one, one_mul]
    exact (Real.summable_nat_rpow.mpr (by linarith : -s.re < -1)).comp_injective
      (add_left_injective 1) |>.congr fun n => by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  have h := hasMellin_tsum_smul_comp_mul (lam := fun _ : ℕ => (1 : ℂ)) hμ hf hΛ
  simp only [one_smul, one_mul] at h
  convert h using 2
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  congr 1
  ext n
  rw [one_div, ← cpow_neg]
  push_cast
  rfl

/-- The alternating harmonic sum (GAPS entry 6.14 (i); synopsis 6.14): for `Re s > 1` and
`f ∈ X_{Re s}`, `𝓜[∑_{n ≥ 1} (-1)^{n-1} f(nx)](s) = (1 - 2^{1-s}) ζ(s) 𝓜f(s)`. PK, (4.1.6),
p. 119. -/
theorem hasMellin_tsum_neg_one_pow_comp_nat_mul {f : ℝ → E} {s : ℂ} (hs : 1 < s.re)
    (hf : MellinConvergent f s) :
    HasMellin (fun x => ∑' n : ℕ, (-1 : ℂ) ^ n • f ((n + 1) * x)) s
      (((1 - 2 ^ (1 - s)) * riemannZeta s) • mellin f s) := by
  sorry

/-- Müntz's formula (GAPS entry 6.14 (ii); synopsis 6.14): let `f` be of bounded variation on
`(0, ∞)` with `f(x) = f(0⁺) + O(x^α)` (`α > 0`) as `x → 0⁺` and `f(x) = O(x^{-b})` (`b > 1`) as
`x → ∞`. Then for `0 < Re s < 1`,
`ζ(s) 𝓜f(s) = ∫₀^∞ x^{s-1} (∑_{n ≥ 1} f(nx) - 𝓜f(1)/x) dx`. PK, (4.1.11), p. 120 (derived
formally there; the bounded-variation hypothesis is added). -/
theorem riemannZeta_mul_mellin_eq_integral {f : ℝ → ℂ} {α b : ℝ} {f₀ : ℂ}
    (hα : 0 < α) (hb : 1 < b) (hbv : BoundedVariationOn f (Ioi 0))
    (h0 : (fun x => f x - f₀) =O[𝓝[>] 0] fun x => x ^ α)
    (hinf : f =O[atTop] fun x => x ^ (-b)) {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    riemannZeta s * mellin f s =
      ∫ x : ℝ in Ioi 0, (x : ℂ) ^ (s - 1) * (∑' n : ℕ, f ((n + 1) * x) - mellin f 1 / x) := by
  sorry

/-- The Bose pair (GAPS entry 6.14 (iii); synopsis 6.14): for `Re s > 1`,
`𝓜[1/(e^x - 1)](s) = Γ(s) ζ(s)`, with absolute convergence. PK, (4.1.2), p. 118. From
lean-DLMF's `DLMF.Zeta.riemannZeta_eq_integral_exp_sub_one` (DLMF 25.5.1). -/
theorem hasMellin_one_div_exp_sub_one {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun x : ℝ => 1 / (cexp x - 1)) s (Gamma s * riemannZeta s) := by
  obtain ⟨hint, hval⟩ := DLMF.Zeta.riemannZeta_eq_integral_exp_sub_one hs
  have hfun : (fun x : ℝ => (x : ℂ) ^ (s - 1) • (1 / (cexp x - 1))) =
      fun x : ℝ => (x : ℂ) ^ (s - 1) / (cexp x - 1) := by
    ext x; rw [smul_eq_mul, mul_one_div]
  have hG : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
  refine ⟨by rw [MellinConvergent, hfun]; exact hint, ?_⟩
  rw [mellin, hfun, hval]
  field_simp

/-- The continued Bose pair on `0 < Re s < 1` (GAPS entry 6.14 (iii); synopsis 6.14):
`𝓜[1/(e^x - 1) - 1/x](s) = Γ(s) ζ(s)`, with absolute convergence. PK, (4.1.3), p. 118. -/
theorem hasMellin_one_div_exp_sub_one_sub_inv {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    HasMellin (fun x : ℝ => 1 / (cexp x - 1) - 1 / x) s (Gamma s * riemannZeta s) := by
  sorry

/-- The continued Bose pair on `-1 < Re s < 0` (GAPS entry 6.14 (iii); synopsis 6.14):
`𝓜[1/(e^x - 1) - 1/x + 1/2](s) = Γ(s) ζ(s)`, with absolute convergence. PK, (4.1.3),
p. 118. -/
theorem hasMellin_one_div_exp_sub_one_sub_inv_add_half {s : ℂ} (hs₀ : -1 < s.re)
    (hs₁ : s.re < 0) :
    HasMellin (fun x : ℝ => 1 / (cexp x - 1) - 1 / x + 1 / 2) s (Gamma s * riemannZeta s) := by
  sorry

/-- The Fermi pair (GAPS entry 6.14 (iii); synopsis 6.14): for `Re s > 0`, `s ≠ 1`,
`𝓜[1/(e^x + 1)](s) = (1 - 2^{1-s}) Γ(s) ζ(s)`, with absolute convergence. The point `s = 1`
(where the value is `log 2`) is excluded because Mathlib's `riemannZeta 1` is a junk value.
PK, (4.1.6), p. 119. -/
theorem hasMellin_one_div_exp_add_one {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    HasMellin (fun x : ℝ => 1 / (cexp x + 1)) s ((1 - 2 ^ (1 - s)) * Gamma s * riemannZeta s) := by
  sorry

/-- The theta pair (GAPS entry 6.14 (iii); synopsis 6.14): with `ψ(x) = ∑_{n ≥ 1} e^{-πn²x}`,
`𝓜ψ(w) = π^{-w} Γ(w) ζ(2w)` for `Re w > 1/2`, i.e. `𝓜ψ(s/2) = π^{-s/2} Γ(s/2) ζ(s)` on
`Re s > 1`, with absolute convergence. PK, (4.1.12), p. 120. -/
theorem hasMellin_tsum_exp_neg_pi_mul_sq {w : ℂ} (hw : 1 / 2 < w.re) :
    HasMellin (fun x : ℝ => ∑' n : ℕ, (Real.exp (-(Real.pi * (n + 1) ^ 2 * x)) : ℂ)) w
      ((Real.pi : ℂ) ^ (-w) * Gamma w * riemannZeta (2 * w)) := by
  sorry

end SFIT.Mellin
