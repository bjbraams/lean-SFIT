/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Laplace.Pairs
public import DLMFMathlib.Analysis.Asymptotics.WatsonSector
public import TauCeti.Analysis.Asymptotics.AsymptoticExpansion
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# Abelian theorems for the Laplace transform

The behaviour of `𝓛 f (s)` as `s → ∞` in a sector is governed by the behaviour of `f(t)` as
`t → 0+` (initial value theorem, logarithmic case, Watson's lemma), and the behaviour as `s → 0`
by that of `f(t)` as `t → ∞` (final value theorem). Doetsch, *Introduction to the Theory and
Application of the Laplace Transformation*, Theorems 33.3–33.7, pp. 226–228, and Theorems
34.1–34.3, pp. 231–233; ABHN, Proposition 4.1.4(b), p. 246, Definition 4.1.1, p. 244, and Theorem
4.1.2(c),(d), p. 245; Schiff, *The Laplace Transform: Theory and Applications*, Theorems 2.34 and
2.36, pp. 88–89. Synopsis 5.1–5.4; `GAPS.md` entries 5.1 and 5.4. The sector filters are
lean-DLMF's `Asymptotics.sectorAtTop` and `SFIT.Laplace.sectorNhdsZero`; asymptotic expansions
are TauCeti's `Asymptotics.HasAsymptoticExpansion`.

## Main results

* `SFIT.Laplace.tendsto_laplace_sin_nhdsGT_zero`: `𝓛 [sin] (x) → 1` as `x ↓ 0`, although
  (`SFIT.Laplace.not_laplaceConvergent_sin_zero`) `∫₀^∞ sin t dt` diverges.
* Admitted: `SFIT.Laplace.LaplaceConvergent.tendsto_cpow_smul_laplace`,
  `SFIT.Laplace.LaplaceConvergent.isEquivalent_laplace_log`,
  `SFIT.Laplace.LaplaceConvergent.hasAsymptoticExpansion_laplace`,
  `SFIT.Laplace.laplaceConvergent_of_tendsto_cpow_smul`,
  `SFIT.Laplace.tendsto_cpow_smul_laplace_sectorNhdsZero`,
  `SFIT.Laplace.laplaceAbscissaOfConv_nonpos_of_tendsto_average`,
  `SFIT.Laplace.tendsto_smul_laplace_of_tendsto_average`,
  `SFIT.Laplace.HasLaplace.tendsto_laplace_nhdsGT_zero`.
-/

public noncomputable section

open MeasureTheory Filter Set Topology Complex Asymptotics
open scoped Real

namespace SFIT.Laplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

section AtInfinity

/-- **Initial value theorem** (Doetsch, Theorems 33.3–33.5, p. 226; ABHN, Proposition 4.1.4(b),
p. 246): if the Laplace integral of `f` converges somewhere, `re ν > -1` and `t^{-ν} f(t) → A` as
`t → 0+`, then `s^{ν+1} 𝓛 f (s) → Γ(ν + 1) A` as `s → ∞` in the sector `δ |s| ≤ re s`,
`δ > 0`. In particular `s 𝓛 f (s) → f(0+)`. The converse fails (Doetsch, p. 226). Synopsis
5.1(i). -/
theorem LaplaceConvergent.tendsto_cpow_smul_laplace {f : ℝ → E} {s₀ ν : ℂ} {A : E}
    (hf : LaplaceConvergent f s₀) (hν : -1 < ν.re)
    (hA : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (-ν) • f t) (𝓝[>] 0) (𝓝 A))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun s ↦ s ^ (ν + 1) • laplace f s) (Asymptotics.sectorAtTop δ)
      (𝓝 (Complex.Gamma (ν + 1) • A)) := by
  sorry

/-- **Logarithmic Abelian theorem** (Doetsch, Theorem 33.6, p. 227): for real `f` with convergent
Laplace integral, `ν > -1`, `A ≠ 0` and `f(t) ~ -A t^ν log t` as `t → 0+`,
`𝓛 f (x) ~ A Γ(ν + 1) x^{-ν-1} (log x - ψ(ν + 1))` as real `x → ∞`. Synopsis 5.2. -/
theorem LaplaceConvergent.isEquivalent_laplace_log {f : ℝ → ℝ} {s₀ : ℂ} {ν A : ℝ}
    (hf : LaplaceConvergent (fun t ↦ (f t : ℂ)) s₀) (hν : -1 < ν) (hA : A ≠ 0)
    (hlog : f ~[𝓝[>] 0] fun t ↦ -A * t ^ ν * Real.log t) :
    (fun x : ℝ ↦ laplace (fun t ↦ (f t : ℂ)) x) ~[atTop] fun x : ℝ ↦
      A * Complex.Gamma (ν + 1) * (x : ℂ) ^ (-(ν + 1 : ℂ)) *
        (Real.log x - Complex.digamma (ν + 1)) := by
  sorry

/-- **Watson's lemma** (Doetsch, Theorem 33.7, p. 228): if the Laplace integral of `f` converges
somewhere and `f(t) ~ ∑ c_n t^{ν_n}` as `t → 0+`, with `-1 < re ν₀ < re ν₁ < ⋯`, then
`𝓛 f (s) ~ ∑ Γ(ν_n + 1) c_n s^{-ν_n-1}` as `s → ∞` in the sector `δ |s| ≤ re s`. For a strictly
increasing sequence of real parts the `O`-of-next-term convention of `HasAsymptoticExpansion`
is equivalent to `o`-remainders. Synopsis 5.3. -/
theorem LaplaceConvergent.hasAsymptoticExpansion_laplace {f : ℝ → E} {s₀ : ℂ}
    (hf : LaplaceConvergent f s₀) {ν : ℕ → ℂ} (hν₀ : -1 < (ν 0).re)
    (hν : StrictMono fun n ↦ (ν n).re) {c : ℕ → E}
    (hexp : HasAsymptoticExpansion (𝓝[>] 0) (fun n (t : ℝ) ↦ (t : ℂ) ^ ν n) c f)
    {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (Asymptotics.sectorAtTop δ) (fun n s ↦ s ^ (-(ν n + 1)))
      (fun n ↦ Complex.Gamma (ν n + 1) • c n) (laplace f) := by
  sorry

end AtInfinity

section AtZero

/-- If `f` is locally integrable on `[0, ∞)`, `re ν > -1` and `t^{-ν} f(t) → A` as `t → ∞`, the
Laplace integral of `f` converges on `re s > 0` (Doetsch, Theorem 34.1, p. 231). Synopsis
5.4(i). -/
theorem laplaceConvergent_of_tendsto_cpow_smul {f : ℝ → E} {ν : ℂ} {A : E}
    (hf : LocallyIntegrableOn f (Ici 0)) (hν : -1 < ν.re)
    (hA : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (-ν) • f t) atTop (𝓝 A)) {s : ℂ} (hs : 0 < s.re) :
    LaplaceConvergent f s := by
  sorry

/-- **Abelian theorem at the origin** (Doetsch, Theorem 34.1, p. 231): if `f` is locally
integrable on `[0, ∞)`, `re ν > -1` and `t^{-ν} f(t) → A` as `t → ∞`, then
`s^{ν+1} 𝓛 f (s) → Γ(ν + 1) A` as `s → 0` in the sector `δ |s| ≤ re s`, `δ > 0`. Synopsis
5.4(i). -/
theorem tendsto_cpow_smul_laplace_sectorNhdsZero {f : ℝ → E} {ν : ℂ} {A : E}
    (hf : LocallyIntegrableOn f (Ici 0)) (hν : -1 < ν.re)
    (hA : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (-ν) • f t) atTop (𝓝 A)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun s ↦ s ^ (ν + 1) • laplace f s) (sectorNhdsZero δ)
      (𝓝 (Complex.Gamma (ν + 1) • A)) := by
  sorry

/-- If the averages `t⁻¹ ∫₀^t f` converge, then `σ_c(f) ≤ 0` (Doetsch, Theorem 34.2, p. 232).
Synopsis 5.4(ii). -/
theorem laplaceAbscissaOfConv_nonpos_of_tendsto_average {f : ℝ → E} {A : E}
    (hf : LocallyIntegrableOn f (Ici 0))
    (hA : Tendsto (fun t : ℝ ↦ t⁻¹ • ∫ τ in (0 : ℝ)..t, f τ) atTop (𝓝 A)) :
    laplaceAbscissaOfConv f ≤ 0 := by
  sorry

/-- **Final value theorem for Cesàro means** (Doetsch, Theorem 34.2, p. 232; ABHN, Theorem
4.1.2(d), p. 245): if `t⁻¹ ∫₀^t f → A`, then `x 𝓛 f (x) → A` as real `x ↓ 0`. Synopsis 5.4(ii). -/
theorem tendsto_smul_laplace_of_tendsto_average {f : ℝ → E} {A : E}
    (hf : LocallyIntegrableOn f (Ici 0))
    (hA : Tendsto (fun t : ℝ ↦ t⁻¹ • ∫ τ in (0 : ℝ)..t, f τ) atTop (𝓝 A)) :
    Tendsto (fun x : ℝ ↦ (x : ℂ) • laplace f x) (𝓝[>] 0) (𝓝 A) := by
  sorry

/-- **Final value theorem** (Doetsch, Theorem 34.3, p. 233; ABHN, Theorem 4.1.2(c), p. 245): if
`∫₀^∞ f` converges as an improper integral to `A`, then `𝓛 f (x) → A` as real `x ↓ 0`.
Synopsis 5.4(iii). -/
theorem HasLaplace.tendsto_laplace_nhdsGT_zero {f : ℝ → E} {A : E} (hf : HasLaplace f 0 A) :
    Tendsto (fun x : ℝ ↦ laplace f x) (𝓝[>] 0) (𝓝 A) := by
  sorry

/-- The converse of the final value theorem fails: `∫₀^∞ sin t dt` diverges (Doetsch, p. 233).
Synopsis 5.4(iv). -/
theorem not_laplaceConvergent_sin_zero :
    ¬ LaplaceConvergent (fun t : ℝ ↦ Complex.sin t) 0 := by
  rintro ⟨F, -, hF⟩
  have hint : ∀ T : ℝ, ∫ t in (0 : ℝ)..T, cexp (-((0 : ℂ) * t)) • Complex.sin t =
      ((1 - Real.cos T : ℝ) : ℂ) := by
    intro T
    simp only [zero_mul, neg_zero, Complex.exp_zero, one_smul, ← Complex.ofReal_sin,
      intervalIntegral.integral_ofReal, integral_sin, Real.cos_zero]
  simp only [hint] at hF
  have hc : Tendsto (fun T : ℝ ↦ Real.cos T) atTop (𝓝 (1 - F.re)) := by
    have := (Complex.continuous_re.tendsto F).comp hF
    simp only [Function.comp_def, Complex.ofReal_re] at this
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 * π)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have h₁ := hc.comp hn
  have h₂ := hc.comp (tendsto_atTop_add_const_right _ π hn)
  simp only [Function.comp_def, Real.cos_add_pi, Real.cos_nat_mul_two_pi] at h₁ h₂
  have e₁ := tendsto_nhds_unique tendsto_const_nhds h₁
  have e₂ := tendsto_nhds_unique tendsto_const_nhds h₂
  linarith

/-- `𝓛 [sin] (x) = 1/(1 + x²) → 1` as `x ↓ 0` (Doetsch, p. 233), although `∫₀^∞ sin t dt`
diverges. Synopsis 5.4(iv). -/
theorem tendsto_laplace_sin_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ laplace (fun t : ℝ ↦ Complex.sin t) x) (𝓝[>] 0) (𝓝 1) := by
  have h : ∀ x : ℝ, 0 < x →
      laplace (fun t : ℝ ↦ Complex.sin t) x = 1 / ((x : ℂ) ^ 2 + 1) := by
    intro x hx
    simpa using (hasLaplace_sin (a := 1) (s := x) (by simpa using hx)).laplace_eq
  have hc : Tendsto (fun x : ℝ ↦ 1 / ((x : ℂ) ^ 2 + 1)) (𝓝[>] 0) (𝓝 1) := by
    have : ContinuousAt (fun x : ℝ ↦ 1 / ((x : ℂ) ^ 2 + 1)) 0 := by
      refine ContinuousAt.div continuousAt_const (by fun_prop) (by norm_num)
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (h x hx).symm

end AtZero

end SFIT.Laplace
