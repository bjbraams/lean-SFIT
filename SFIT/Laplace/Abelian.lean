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
* `SFIT.Laplace.HasLaplace.tendsto_laplace_nhdsGT_zero`: if `∫₀^∞ f = A`, then `𝓛 f (x) → A`
  as real `x ↓ 0`.
* `SFIT.Laplace.laplaceAbscissaOfConv_nonpos_of_tendsto_average`: if the averages
  `t⁻¹ ∫₀^t f` converge, then `σ_c(f) ≤ 0`.
* `SFIT.Laplace.tendsto_smul_laplace_of_tendsto_average`: if `t⁻¹ ∫₀^t f → A`, then
  `x 𝓛 f (x) → A` as real `x ↓ 0`.
* `SFIT.Laplace.laplaceConvergent_of_tendsto_cpow_smul`: convergence on the open right
  half-plane under an asymptotic power bound at infinity.
* Admitted: `SFIT.Laplace.LaplaceConvergent.tendsto_cpow_smul_laplace`,
  `SFIT.Laplace.LaplaceConvergent.isEquivalent_laplace_log`,
  `SFIT.Laplace.LaplaceConvergent.hasAsymptoticExpansion_laplace`,
  `SFIT.Laplace.tendsto_cpow_smul_laplace_sectorNhdsZero`.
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
5.1(i). GAPS 5.1. -/
theorem LaplaceConvergent.tendsto_cpow_smul_laplace {f : ℝ → E} {s₀ ν : ℂ} {A : E}
    (hf : LaplaceConvergent f s₀) (hν : -1 < ν.re)
    (hA : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (-ν) • f t) (𝓝[>] 0) (𝓝 A))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun s ↦ s ^ (ν + 1) • laplace f s) (Asymptotics.sectorAtTop δ)
      (𝓝 (Complex.Gamma (ν + 1) • A)) := by
  -- BLOCKED: the sector limit needs `∫ t^ν e^{-s t} dt = Γ(ν+1) s^{-ν-1}` uniformly for
  -- `s` in `sectorAtTop`, which is not available as a checked lemma.
  sorry

/-- **Logarithmic Abelian theorem** (Doetsch, Theorem 33.6, p. 227): for real `f` with convergent
Laplace integral, `ν > -1`, `A ≠ 0` and `f(t) ~ -A t^ν log t` as `t → 0+`,
`𝓛 f (x) ~ A Γ(ν + 1) x^{-ν-1} (log x - ψ(ν + 1))` as real `x → ∞`. Synopsis 5.2. GAPS 5.1. -/
theorem LaplaceConvergent.isEquivalent_laplace_log {f : ℝ → ℝ} {s₀ : ℂ} {ν A : ℝ}
    (hf : LaplaceConvergent (fun t ↦ (f t : ℂ)) s₀) (hν : -1 < ν) (hA : A ≠ 0)
    (hlog : f ~[𝓝[>] 0] fun t ↦ -A * t ^ ν * Real.log t) :
    (fun x : ℝ ↦ laplace (fun t ↦ (f t : ℂ)) x) ~[atTop] fun x : ℝ ↦
      A * Complex.Gamma (ν + 1) * (x : ℂ) ^ (-(ν + 1 : ℂ)) *
        (Real.log x - Complex.digamma (ν + 1)) := by
  -- BLOCKED: the logarithmic Watson expansion, with the digamma shift, is not in SFIT.
  sorry

/-- **Watson's lemma** (Doetsch, Theorem 33.7, p. 228): if the Laplace integral of `f` converges
somewhere and `f(t) ~ ∑ c_n t^{ν_n}` as `t → 0+`, with `-1 < re ν₀ < re ν₁ < ⋯`, then
`𝓛 f (s) ~ ∑ Γ(ν_n + 1) c_n s^{-ν_n-1}` as `s → ∞` in the sector `δ |s| ≤ re s`. For a strictly
increasing sequence of real parts the `O`-of-next-term convention of `HasAsymptoticExpansion`
is equivalent to `o`-remainders. Synopsis 5.3. GAPS 5.1. -/
theorem LaplaceConvergent.hasAsymptoticExpansion_laplace {f : ℝ → E} {s₀ : ℂ}
    (hf : LaplaceConvergent f s₀) {ν : ℕ → ℂ} (hν₀ : -1 < (ν 0).re)
    (hν : StrictMono fun n ↦ (ν n).re) {c : ℕ → E}
    (hexp : HasAsymptoticExpansion (𝓝[>] 0) (fun n (t : ℝ) ↦ (t : ℂ) ^ ν n) c f)
    {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (Asymptotics.sectorAtTop δ) (fun n s ↦ s ^ (-(ν n + 1)))
      (fun n ↦ Complex.Gamma (ν n + 1) • c n) (laplace f) := by
  -- BLOCKED: Watson's lemma for a general `HasAsymptoticExpansion` is not in SFIT.
  sorry

end AtInfinity

section AtZero

omit [CompleteSpace E] in
/-- If `f` is locally integrable on `[0, ∞)`, `re ν > -1` and `t^{-ν} f(t) → A` as `t → ∞`, the
Laplace integral of `f` converges on `re s > 0` (Doetsch, Theorem 34.1, p. 231). Synopsis
5.4(i). GAPS 5.4. -/
theorem laplaceConvergent_of_tendsto_cpow_smul {f : ℝ → E} {ν : ℂ} {A : E}
    (hf : LocallyIntegrableOn f (Ici 0)) (hν : -1 < ν.re)
    (hA : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (-ν) • f t) atTop (𝓝 A)) {s : ℂ} (hs : 0 < s.re) :
    LaplaceConvergent f s := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((eventually_ge_atTop (0 : ℝ)).and
    (hA.norm.eventually (gt_mem_nhds (lt_add_one ‖A‖))))
  have h0 := (hT T le_rfl).1
  have hloc := hf.continuousOn_smul isClosed_Ici.isLocallyClosed
    (continuous_cexp_neg_mul s).continuousOn
  have hi : LaplaceIntegrable (fun t : ℝ ↦ (t : ℂ) ^ ν) s := by
    simpa using laplaceIntegrable_cpow_mul_cexp (a := 0) hν hs
  apply LaplaceIntegrable.laplaceConvergent
  rw [laplaceIntegrable_iff, ← Ioc_union_Ioi_eq_Ioi h0]
  refine IntegrableOn.union ?_ ?_
  · exact (hloc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  · have htail := (laplaceIntegrable_iff.mp hi).mono_set (Ioi_subset_Ioi h0)
    refine Integrable.mono' (htail.norm.mul_const (‖A‖ + 1)) ?_ ?_
    · exact hloc.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr h0)) le_rfl)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (h0.trans_lt ht).ne'
      have hmul := mul_le_mul_of_nonneg_left (hT t ht.le).2.le
        (norm_nonneg (cexp (-(s * t)) • (t : ℂ) ^ ν))
      rw [← norm_smul, smul_eq_mul, mul_smul, smul_smul ((t : ℂ) ^ ν),
        ← cpow_add _ _ ht0, add_neg_cancel, cpow_zero, one_smul] at hmul
      exact hmul

/-- **Abelian theorem at the origin** (Doetsch, Theorem 34.1, p. 231): if `f` is locally
integrable on `[0, ∞)`, `re ν > -1` and `t^{-ν} f(t) → A` as `t → ∞`, then
`s^{ν+1} 𝓛 f (s) → Γ(ν + 1) A` as `s → 0` in the sector `δ |s| ≤ re s`, `δ > 0`. Synopsis
5.4(i). GAPS 5.4. -/
theorem tendsto_cpow_smul_laplace_sectorNhdsZero {f : ℝ → E} {ν : ℂ} {A : E}
    (hf : LocallyIntegrableOn f (Ici 0)) (hν : -1 < ν.re)
    (hA : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (-ν) • f t) atTop (𝓝 A)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun s ↦ s ^ (ν + 1) • laplace f s) (sectorNhdsZero δ)
      (𝓝 (Complex.Gamma (ν + 1) • A)) := by
  -- BLOCKED: the sector limit at `0` needs the same power-weighted Gamma integral as the
  -- initial-value theorem, uniformly for `s` in `sectorNhdsZero`.
  sorry

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] in
/-- For `a > 0`, `t ≤ C e^{a t}` on `[0, ∞)`. GAPS.md entry 5.4. Synopsis 5.4. -/
theorem exists_le_mul_exp {a : ℝ} (ha : 0 < a) :
    ∃ C, ∀ t, 0 ≤ t → t ≤ C * Real.exp (a * t) := by
  have h0 : Tendsto (fun t : ℝ ↦ t * Real.exp (-(a * t))) atTop (𝓝 0) := by
    have hcomp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      ((tendsto_id : Tendsto id atTop atTop).const_mul_atTop ha)
    have hdiv := hcomp.div_const a
    simp only [zero_div] at hdiv
    refine hdiv.congr fun t ↦ ?_
    rw [Function.comp_apply, pow_one, mul_assoc, mul_div_cancel_left₀ _ ha.ne', id_eq]
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp h0) 1 one_pos
  set S : ℝ := max T 0
  have hcont : ContinuousOn (fun t : ℝ ↦ t * Real.exp (-(a * t))) (Icc (0 : ℝ) S) :=
    (continuous_id.mul (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).neg))).continuousOn.mono (subset_univ _)
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont
  refine ⟨max M 1, fun t ht ↦ ?_⟩
  have hle : t * Real.exp (-(a * t)) ≤ max M 1 := by
    by_cases hS : t ≤ S
    · exact (hM (mem_image_of_mem _ ⟨ht, hS⟩)).trans (le_max_left _ _)
    · have hTS : T ≤ S := le_max_left T 0
      have hlt := hT t (hTS.trans (le_of_not_ge hS))
      rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg ht (Real.exp_nonneg _))] at hlt
      exact hlt.le.trans (le_max_right _ _)
  calc t = t * Real.exp (-(a * t)) * Real.exp (a * t) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ max M 1 * Real.exp (a * t) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)

omit [CompleteSpace E] in
/-- A primitive with a convergent average is `O(e^{a t})` for every `a > 0`. GAPS.md entry 5.4.
Synopsis 5.4. -/
theorem exists_norm_primitive_le_mul_exp {f : ℝ → E} {A : E}
    (hf : LocallyIntegrableOn f (Ici 0))
    (hA : Tendsto (fun t : ℝ ↦ t⁻¹ • ∫ τ in (0 : ℝ)..t, f τ) atTop (𝓝 A)) {a : ℝ}
    (ha : 0 < a) :
    ∃ C, ∀ t, 0 ≤ t → ‖∫ τ in (0 : ℝ)..t, f τ‖ ≤ C * Real.exp (a * t) := by
  set Φ : ℝ → E := fun t ↦ ∫ τ in (0 : ℝ)..t, f τ
  obtain ⟨C0, hC0⟩ := exists_le_mul_exp ha
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hA) 1 one_pos
  set S : ℝ := max T 1
  have hΦc : ContinuousOn Φ (Ici 0) := by
    refine (continuousOn_primitive_cexp_smul hf 0).congr fun _ _ ↦ ?_
    refine intervalIntegral.integral_congr fun _ _ ↦ ?_
    simp
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
    (continuous_norm.comp_continuousOn (hΦc.mono Icc_subset_Ici_self))
  refine ⟨max M (C0 * (‖A‖ + 1)), fun t ht ↦ ?_⟩
  by_cases hS : t ≤ S
  · have hexp : (1 : ℝ) ≤ Real.exp (a * t) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonneg ha.le ht)
    have hM0 : 0 ≤ M := (norm_nonneg (Φ 0)).trans
      (hM (mem_image_of_mem _ ⟨le_rfl, le_trans zero_le_one (le_max_right T 1)⟩))
    exact (hM (mem_image_of_mem _ ⟨ht, hS⟩)).trans ((le_max_left _ _).trans
      (le_mul_of_one_le_right (hM0.trans (le_max_left _ _)) hexp))
  · have hTS : T ≤ S := le_max_left T 1
    have htS : S ≤ t := le_of_not_ge hS
    have hdist := hT t (hTS.trans htS)
    rw [dist_eq_norm] at hdist
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ((le_max_right T 1).trans htS)
    have hΦ : ‖Φ t‖ ≤ t * (‖A‖ + 1) := by
      have hsmul : Φ t = t • (t⁻¹ • Φ t) := by
        rw [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
      rw [hsmul, norm_smul, Real.norm_of_nonneg ht0.le]
      refine mul_le_mul_of_nonneg_left ?_ ht0.le
      calc ‖t⁻¹ • Φ t‖ = ‖t⁻¹ • Φ t - A + A‖ := by rw [sub_add_cancel]
        _ ≤ ‖t⁻¹ • Φ t - A‖ + ‖A‖ := norm_add_le _ _
        _ ≤ 1 + ‖A‖ := add_le_add hdist.le le_rfl
        _ = ‖A‖ + 1 := by rw [add_comm]
    calc ‖Φ t‖ ≤ t * (‖A‖ + 1) := hΦ
      _ ≤ C0 * Real.exp (a * t) * (‖A‖ + 1) :=
          mul_le_mul_of_nonneg_right (hC0 t ht) (add_nonneg (norm_nonneg _) zero_le_one)
      _ = C0 * (‖A‖ + 1) * Real.exp (a * t) := by rw [mul_right_comm]
      _ ≤ max M (C0 * (‖A‖ + 1)) * Real.exp (a * t) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)

omit [CompleteSpace E] in
/-- The primitive of a function with a convergent average is Laplace integrable for `x > 0`.
GAPS.md entry 5.4. Synopsis 5.4. -/
theorem laplaceIntegrable_primitive_of_tendsto_average {f : ℝ → E} {A : E}
    (hf : LocallyIntegrableOn f (Ici 0))
    (hA : Tendsto (fun t : ℝ ↦ t⁻¹ • ∫ τ in (0 : ℝ)..t, f τ) atTop (𝓝 A)) {x : ℝ}
    (hx : 0 < x) : LaplaceIntegrable (fun t ↦ ∫ τ in (0 : ℝ)..t, f τ) x := by
  set Φ : ℝ → E := fun t ↦ ∫ τ in (0 : ℝ)..t, f τ
  obtain ⟨C, hC⟩ := exists_norm_primitive_le_mul_exp hf hA (half_pos hx)
  have hcont : ContinuousOn Φ (Ici 0) := by
    refine (continuousOn_primitive_cexp_smul hf 0).congr fun _ _ ↦ ?_
    refine intervalIntegral.integral_congr fun _ _ ↦ ?_
    simp
  rw [laplaceIntegrable_iff_integrableOn_norm, ofReal_re]
  refine ⟨(hcont.aestronglyMeasurable measurableSet_Ici).mono_measure
    (Measure.restrict_mono Ioi_subset_Ici_self le_rfl), ?_⟩
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 (half_pos hx)).const_mul C) ?_ ?_
  · refine ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id).neg).aestronglyMeasurable).mul ?_
    exact ((hcont.aestronglyMeasurable measurableSet_Ici).mono_measure
      (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)).norm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))]
    calc Real.exp (-(x * t)) * ‖Φ t‖
        ≤ Real.exp (-(x * t)) * (C * Real.exp ((x / 2) * t)) :=
          mul_le_mul_of_nonneg_left (hC t (mem_Ioi.mp ht).le) (Real.exp_nonneg _)
      _ = C * Real.exp ((-(x / 2)) * t) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 1
          rw [← neg_mul x t, ← add_mul]
          congr 1
          congr 1
          linarith

omit [CompleteSpace E] in
/-- `e^{-x T} ∫₀^T f → 0` when the averages of `f` converge and `x > 0`. GAPS.md entry 5.4.
Synopsis 5.4. -/
theorem tendsto_exp_smul_primitive_of_tendsto_average {f : ℝ → E} {A : E}
    (hA : Tendsto (fun t : ℝ ↦ t⁻¹ • ∫ τ in (0 : ℝ)..t, f τ) atTop (𝓝 A)) {x : ℝ}
    (hx : 0 < x) :
    Tendsto (fun T : ℝ ↦ cexp (-((x : ℂ) * T)) • ∫ τ in (0 : ℝ)..T, f τ) atTop (𝓝 0) := by
  set Φ : ℝ → E := fun T ↦ ∫ τ in (0 : ℝ)..T, f τ
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hpoly : Tendsto (fun T : ℝ ↦ T * Real.exp (-(x * T))) atTop (𝓝 0) := by
    have hcomp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      ((tendsto_id : Tendsto id atTop atTop).const_mul_atTop hx)
    have hdiv := hcomp.div_const x
    simp only [zero_div] at hdiv
    refine hdiv.congr fun T ↦ ?_
    rw [Function.comp_apply, pow_one, mul_assoc, mul_div_cancel_left₀ _ hx.ne', id_eq]
  have hψ : Tendsto (fun T : ℝ ↦ ‖T⁻¹ • Φ T‖) atTop (𝓝 ‖A‖) :=
    (continuous_norm.tendsto A).comp hA
  have hprod := hpoly.mul hψ
  simp only [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hΦ : Φ T = T • (T⁻¹ • Φ T) := by rw [smul_smul, mul_inv_cancel₀ hT.ne', one_smul]
  have hrhs : ‖cexp (-((x : ℂ) * T)) • Φ T‖ =
      T * Real.exp (-(x * T)) * ‖T⁻¹ • Φ T‖ := by
    nth_rw 1 [hΦ]
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hT.le, norm_cexp_neg_mul,
      Complex.ofReal_re, mul_left_comm (Real.exp (-(x * T))) T, ← mul_assoc]
  rw [show (∫ τ in (0 : ℝ)..T, f τ) = Φ T by rfl, hrhs]

/-- If `t⁻¹ ∫₀^t f → A`, the Laplace integral of `f` converges for real `x > 0`, to
`x` times the Laplace transform of the primitive. GAPS.md entry 5.4. Synopsis 5.4. -/
theorem hasLaplace_of_tendsto_average {f : ℝ → E} {A : E}
    (hf : LocallyIntegrableOn f (Ici 0))
    (hA : Tendsto (fun t : ℝ ↦ t⁻¹ • ∫ τ in (0 : ℝ)..t, f τ) atTop (𝓝 A)) {x : ℝ}
    (hx : 0 < x) :
    HasLaplace f x ((x : ℂ) • laplace (fun t ↦ ∫ τ in (0 : ℝ)..t, f τ) x) := by
  have hI := laplaceIntegrable_primitive_of_tendsto_average hf hA hx
  refine ⟨hf, ?_⟩
  have hb := tendsto_exp_smul_primitive_of_tendsto_average hA hx
  have hlim := hb.add (hI.hasLaplace.tendsto.const_smul (x : ℂ))
  rw [zero_add, ← hI.laplace_eq_integral] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact (intervalIntegral_cexp_smul_eq hT (intervalIntegrable_of_locallyIntegrableOn hf hT)
    (x : ℂ)).symm

/-- If the averages `t⁻¹ ∫₀^t f` converge, then `σ_c(f) ≤ 0` (Doetsch, Theorem 34.2, p. 232).
Synopsis 5.4(ii). GAPS 5.4. -/
theorem laplaceAbscissaOfConv_nonpos_of_tendsto_average {f : ℝ → E} {A : E}
    (hf : LocallyIntegrableOn f (Ici 0))
    (hA : Tendsto (fun t : ℝ ↦ t⁻¹ • ∫ τ in (0 : ℝ)..t, f τ) atTop (𝓝 A)) :
    laplaceAbscissaOfConv f ≤ 0 := by
  refine laplaceAbscissaOfConv_le_of_forall_lt (a := (0 : EReal)) fun x hx ↦ ?_
  exact (hasLaplace_of_tendsto_average hf hA (EReal.coe_lt_coe_iff.mp hx)).laplaceConvergent

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] in
/-- `∫₀^∞ t e^{-x t} dt = x⁻²` for `x > 0`. GAPS.md entry 5.4. Synopsis 5.4. -/
theorem integral_id_mul_exp_neg_Ioi {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi 0, t * Real.exp (-(x * t)) = (x ^ 2)⁻¹ := by
  have hΓ := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := x) two_pos hx
  rw [show (2 : ℝ) - 1 = 1 by norm_num] at hΓ
  have hpow : ∫ t in Ioi 0, t ^ (1 : ℝ) * Real.exp (-(x * t)) =
      ∫ t in Ioi 0, t * Real.exp (-(x * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [Real.rpow_one t]
  rw [hpow] at hΓ
  rw [hΓ]
  rw [show (Real.Gamma 2 : ℝ) = 1 by
    rw [Real.Gamma_ofNat_eq_factorial 1, Nat.factorial_one, Nat.cast_one]]
  rw [mul_one, one_div, Real.inv_rpow hx.le, Real.rpow_two]

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] in
/-- The integrand `t e^{-x t}` is integrable on `(0, ∞)` for `x > 0`. GAPS.md entry 5.4.
Synopsis 5.4. -/
theorem integrableOn_id_mul_exp_neg_Ioi {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-(x * t))) (Ioi 0) :=
  Integrable.of_integral_ne_zero <| by
    rw [integral_id_mul_exp_neg_Ioi hx]
    positivity

omit [CompleteSpace E] in
/-- `t ↦ t • A` is Laplace integrable at real `x > 0`. GAPS.md entry 5.4. Synopsis 5.4. -/
theorem laplaceIntegrable_smul_id (A : E) {x : ℝ} (hx : 0 < x) :
    LaplaceIntegrable (fun t : ℝ ↦ t • A) x := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t • A) (Ici 0) :=
    (continuous_id.smul continuous_const).continuousOn
  rw [laplaceIntegrable_iff_integrableOn_norm, Complex.ofReal_re]
  refine ⟨(hcont.aestronglyMeasurable measurableSet_Ici).mono_measure
      (Measure.restrict_mono Ioi_subset_Ici_self le_rfl), ?_⟩
  refine Integrable.mono' ((integrableOn_id_mul_exp_neg_Ioi hx).const_mul ‖A‖) ?_ ?_
  · exact ((Real.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).mul
      ((hcont.aestronglyMeasurable measurableSet_Ici).mono_measure
        (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)).norm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)), norm_smul,
      Real.norm_of_nonneg (mem_Ioi.mp ht).le]
    refine le_of_eq ?_
    ac_rfl

/-- `𝓛 (t ↦ t • A) (x) = x⁻² • A` for real `x > 0`. GAPS.md entry 5.4. Synopsis 5.4. -/
theorem hasLaplace_smul_id (A : E) {x : ℝ} (hx : 0 < x) :
    HasLaplace (fun t : ℝ ↦ t • A) x (((x : ℂ) ^ 2)⁻¹ • A) := by
  have hint := laplaceIntegrable_smul_id A hx
  have hker : ∀ t : ℝ, cexp (-((x : ℂ) * t)) • (t • A) =
      (↑(t * Real.exp (-(x * t))) : ℂ) • A := by
    intro t
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) t A, smul_smul]
    congr 1
    have harg : -((x : ℂ) * t) = (↑(-(x * t)) : ℂ) := by
      rw [← ofReal_mul, ofReal_neg]
    rw [harg, ← Complex.ofReal_exp]
    exact (Complex.ofReal_mul _ _).symm.trans
      (congr_arg Complex.ofReal (mul_comm _ _))
  have heq : ∫ (t : ℝ) in Ioi (0 : ℝ), cexp (-((x : ℂ) * t)) • (t • A) =
      ((x : ℂ) ^ 2)⁻¹ • A := by
    have hfun : (fun t : ℝ ↦ cexp (-((x : ℂ) * t)) • (t • A)) =
        fun t : ℝ ↦ (↑(t * Real.exp (-(x * t))) : ℂ) • A := by
      ext t
      exact hker t
    rw [hfun, integral_smul_const]
    have hintR : ∫ t in Ioi (0 : ℝ), (↑(t * Real.exp (-(x * t))) : ℂ) =
        (↑(∫ t in Ioi (0 : ℝ), t * Real.exp (-(x * t))) : ℂ) :=
      integral_ofReal
    rw [hintR, integral_id_mul_exp_neg_Ioi hx, ofReal_inv, ofReal_pow]
  have hloc : LocallyIntegrableOn (fun t : ℝ ↦ t • A) (Ici 0) :=
    (continuous_id.smul continuous_const).continuousOn.locallyIntegrableOn measurableSet_Ici
  refine ⟨hloc, ?_⟩
  have htend := hint.hasLaplace.tendsto
  rw [heq] at htend
  exact htend

omit [CompleteSpace E] in
/-- The error `∫₀^t f - t • A` is Laplace integrable for `x > 0` when the averages converge.
GAPS.md entry 5.4. Synopsis 5.4. -/
theorem laplaceIntegrable_sub_smul_id {f : ℝ → E} {A : E}
    (hf : LocallyIntegrableOn f (Ici 0))
    (hA : Tendsto (fun t : ℝ ↦ t⁻¹ • ∫ τ in (0 : ℝ)..t, f τ) atTop (𝓝 A)) {x : ℝ}
    (hx : 0 < x) :
    LaplaceIntegrable (fun t ↦ (∫ τ in (0 : ℝ)..t, f τ) - t • A) x := by
  have hΦI := laplaceIntegrable_primitive_of_tendsto_average hf hA hx
  refine (hΦI.sub (laplaceIntegrable_smul_id A hx)).congr ?_
  filter_upwards with t
  simp [smul_sub]

/-- If the averages of `f` converge to `A`, then `x 𝓛 f (x) = A + x² 𝓛 ρ (x)` for real `x > 0`,
where `ρ(t) = ∫₀^t f - t • A`. GAPS.md entry 5.4. Synopsis 5.4. -/
theorem sq_smul_laplace_eq_of_tendsto_average {f : ℝ → E} {A : E}
    (hf : LocallyIntegrableOn f (Ici 0))
    (hA : Tendsto (fun t : ℝ ↦ t⁻¹ • ∫ τ in (0 : ℝ)..t, f τ) atTop (𝓝 A)) {x : ℝ}
    (hx : 0 < x) :
    (x : ℂ) • laplace f x =
      A + (x : ℂ) ^ 2 • laplace (fun t ↦ (∫ τ in (0 : ℝ)..t, f τ) - t • A) x := by
  set Φ : ℝ → E := fun t ↦ ∫ τ in (0 : ℝ)..t, f τ
  set ρ : ℝ → E := fun t ↦ Φ t - t • A
  have hH := hasLaplace_of_tendsto_average hf hA hx
  have hline := hasLaplace_smul_id A hx
  have hlineI := laplaceIntegrable_smul_id A hx
  have hρI := laplaceIntegrable_sub_smul_id hf hA hx
  have hadd := hlineI.hasLaplace.add hρI.hasLaplace
  have hsum : (fun t ↦ t • A) + ρ = Φ := by
    ext t
    simp [ρ, add_sub_cancel]
  rw [hsum] at hadd
  have hval : laplace Φ x = ((x : ℂ) ^ 2)⁻¹ • A + laplace ρ x := by
    rw [hadd.laplace_eq, ← hlineI.laplace_eq_integral, ← hρI.laplace_eq_integral, hline.laplace_eq]
  rw [hH.laplace_eq, smul_smul, ← pow_two, hval, smul_add, smul_smul,
    mul_inv_cancel₀ (pow_ne_zero 2 (ofReal_ne_zero.mpr hx.ne')), one_smul]

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] in
/-- `∫_T^∞ t e^{-x t} dt ≤ ∫₀^∞ t e^{-x t} dt` for `T ≥ 0` and `x > 0`. GAPS.md entry 5.4.
Synopsis 5.4. -/
theorem integral_id_mul_exp_neg_Ioi_le {x T : ℝ} (hx : 0 < x) (hT : 0 ≤ T) :
    ∫ t in Ioi T, t * Real.exp (-(x * t)) ≤ ∫ t in Ioi 0, t * Real.exp (-(x * t)) := by
  have hid := integrableOn_id_mul_exp_neg_Ioi hx
  have hId : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-(x * t))) (Ioc (0 : ℝ) T) :=
    hid.mono_set Ioc_subset_Ioi_self
  have hIt : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-(x * t))) (Ioi T) :=
    hid.mono_set (Ioi_subset_Ioi hT)
  have hsplit : ∫ t in Ioi 0, t * Real.exp (-(x * t)) =
      (∫ t in Ioc (0 : ℝ) T, t * Real.exp (-(x * t))) +
        ∫ t in Ioi T, t * Real.exp (-(x * t)) := by
    rw [← Ioc_union_Ioi_eq_Ioi hT]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hId hIt
  have hnn : 0 ≤ ∫ t in Ioc (0 : ℝ) T, t * Real.exp (-(x * t)) :=
    setIntegral_nonneg measurableSet_Ioc fun t ht ↦
      mul_nonneg (mem_Ioc.mp ht).1.le (Real.exp_nonneg _)
  linarith

omit [NormedSpace ℂ E] [CompleteSpace E] in
/-- On a linear tail, `∫_T^∞ e^{-x t} ‖ρ t‖ dt ≤ (δ / 2) ∫₀^∞ t e^{-x t} dt`.
GAPS.md entry 5.4. Synopsis 5.4. -/
theorem integral_exp_norm_Ioi_le {ρ : ℝ → E} {δ T x : ℝ}
    (htail : ∀ t, T ≤ t → ‖ρ t‖ ≤ (δ / 2) * t) (hT : 0 ≤ T) (hδ : 0 < δ) (hx : 0 < x)
    (hIoi : IntegrableOn (fun t ↦ Real.exp (-(x * t)) * ‖ρ t‖) (Ioi T)) :
    ∫ t in Ioi T, Real.exp (-(x * t)) * ‖ρ t‖ ≤
      (δ / 2) * ∫ t in Ioi 0, t * Real.exp (-(x * t)) := by
  have hdom : IntegrableOn (fun t : ℝ ↦ (δ / 2) * (t * Real.exp (-(x * t)))) (Ioi T) :=
    ((integrableOn_id_mul_exp_neg_Ioi hx).mono_set (Ioi_subset_Ioi hT)).const_mul (δ / 2)
  refine (setIntegral_mono_on hIoi hdom measurableSet_Ioi fun t ht ↦ ?_).trans ?_
  · calc Real.exp (-(x * t)) * ‖ρ t‖
        ≤ Real.exp (-(x * t)) * ((δ / 2) * t) :=
          mul_le_mul_of_nonneg_left (htail t (mem_Ioi.mp ht).le) (Real.exp_nonneg _)
      _ = (δ / 2) * (t * Real.exp (-(x * t))) := by
          rw [mul_left_comm, mul_comm (Real.exp (-(x * t))) t]
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_id_mul_exp_neg_Ioi_le hx hT)
      (by positivity : 0 ≤ δ / 2)

omit [NormedSpace ℂ E] [CompleteSpace E] in
/-- The `x²`-weighted integral of a linearly growing tail is strictly less than `δ` for small
`x ∈ (0, 1]`. GAPS.md entry 5.4. Synopsis 5.4. -/
theorem sq_mul_integral_exp_norm_lt {ρ : ℝ → E} {M δ T x : ℝ}
    (hM : ∀ t, 0 ≤ t → t ≤ T → ‖ρ t‖ ≤ M) (htail : ∀ t, T ≤ t → ‖ρ t‖ ≤ (δ / 2) * t)
    (hT : 0 ≤ T) (hM0 : 0 ≤ M) (hδ : 0 < δ) (hx : 0 < x) (hx1 : x ≤ 1)
    (hxδ : x * (M * T + 1) < δ / 2)
    (hφ : IntegrableOn (fun t ↦ Real.exp (-(x * t)) * ‖ρ t‖) (Ioi 0)) :
    x ^ 2 * ∫ t in Ioi 0, Real.exp (-(x * t)) * ‖ρ t‖ < δ := by
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-(x * t)) * ‖ρ t‖
  have hIoc : IntegrableOn φ (Ioc (0 : ℝ) T) := hφ.mono_set Ioc_subset_Ioi_self
  have hIoi : IntegrableOn φ (Ioi T) := hφ.mono_set (Ioi_subset_Ioi hT)
  have hsplit : ∫ t in Ioi 0, φ t = (∫ t in Ioc (0 : ℝ) T, φ t) + ∫ t in Ioi T, φ t := by
    rw [← Ioc_union_Ioi_eq_Ioi hT]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hIoc hIoi
  have hx2 : x ^ 2 ≤ x := by
    rw [pow_two]
    exact mul_le_of_le_one_right hx.le hx1
  have hhead : ∫ t in Ioc (0 : ℝ) T, φ t ≤ M * T := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ M) (Ioc (0 : ℝ) T) :=
      integrableOn_const (s := Ioc (0 : ℝ) T) (C := M)
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    refine (setIntegral_mono_on hIoc hconst measurableSet_Ioc fun t ht ↦ ?_).trans ?_
    · dsimp [φ]
      have ht0 : 0 ≤ t := (mem_Ioc.mp ht).1.le
      have hexp : Real.exp (-(x * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hx.le ht0))
      exact (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans
        (le_of_eq_of_le (one_mul _) (hM t ht0 (mem_Ioc.mp ht).2))
    · rw [setIntegral_const, Real.volume_real_Ioc_of_le hT, sub_zero, smul_eq_mul, mul_comm]
  have htailI : ∫ t in Ioi T, φ t ≤
      (δ / 2) * ∫ t in Ioi 0, t * Real.exp (-(x * t)) :=
    integral_exp_norm_Ioi_le htail hT hδ hx hIoi
  have hxtail : x ^ 2 * ∫ t in Ioi T, φ t ≤ δ / 2 := by
    calc x ^ 2 * ∫ t in Ioi T, φ t
        ≤ x ^ 2 * ((δ / 2) * ∫ t in Ioi 0, t * Real.exp (-(x * t))) :=
          mul_le_mul_of_nonneg_left htailI (sq_nonneg _)
      _ = δ / 2 := by
          rw [integral_id_mul_exp_neg_Ioi hx, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero 2 hx.ne'),
            mul_one]
  have hxM : x ^ 2 * (M * T) < δ / 2 :=
    calc x ^ 2 * (M * T) ≤ x * (M * T) := mul_le_mul_of_nonneg_right hx2 (mul_nonneg hM0 hT)
      _ ≤ x * (M * T + 1) := mul_le_mul_of_nonneg_left (by linarith) hx.le
      _ < δ / 2 := hxδ
  calc x ^ 2 * ∫ t in Ioi 0, φ t
      = x ^ 2 * ((∫ t in Ioc (0 : ℝ) T, φ t) + ∫ t in Ioi T, φ t) := by rw [hsplit]
    _ ≤ x ^ 2 * (M * T) + x ^ 2 * ∫ t in Ioi T, φ t := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_left hhead (sq_nonneg _)) le_rfl
    _ < δ / 2 + δ / 2 := add_lt_add_of_lt_of_le hxM hxtail
    _ = δ := by rw [add_halves]

omit [CompleteSpace E] in
/-- A convergent average is bounded on a compact interval and has a linear tail.
GAPS.md entry 5.4. Synopsis 5.4. -/
theorem exists_norm_sub_linear_bound {f : ℝ → E} {A : E}
    (hf : LocallyIntegrableOn f (Ici 0))
    (hA : Tendsto (fun t : ℝ ↦ t⁻¹ • ∫ τ in (0 : ℝ)..t, f τ) atTop (𝓝 A)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ T M, 0 ≤ T ∧ 0 ≤ M ∧
      (∀ t, 0 ≤ t → t ≤ T → ‖(∫ τ in (0 : ℝ)..t, f τ) - t • A‖ ≤ M) ∧
      (∀ t, T ≤ t → ‖(∫ τ in (0 : ℝ)..t, f τ) - t • A‖ ≤ (δ / 2) * t) := by
  set Φ : ℝ → E := fun t ↦ ∫ τ in (0 : ℝ)..t, f τ
  set ρ : ℝ → E := fun t ↦ Φ t - t • A
  have hΦc : ContinuousOn Φ (Ici 0) := by
    refine (continuousOn_primitive_cexp_smul hf 0).congr fun _ _ ↦ ?_
    refine intervalIntegral.integral_congr fun _ _ ↦ ?_
    simp
  have hρc : ContinuousOn ρ (Ici 0) :=
    hΦc.sub (continuous_id.smul continuous_const).continuousOn
  have hψ : Tendsto (fun t : ℝ ↦ t⁻¹ • Φ t - A) atTop (𝓝 0) := by
    simpa only [sub_self] using hA.sub (tendsto_const_nhds (x := A))
  obtain ⟨T0, hT0⟩ := (Metric.tendsto_atTop.mp hψ) (δ / 2) (half_pos hδ)
  set T : ℝ := max T0 0
  have hT : 0 ≤ T := le_max_right _ _
  have htail : ∀ t, T ≤ t → ‖ρ t‖ ≤ (δ / 2) * t := by
    intro t ht
    rcases eq_or_lt_of_le (hT.trans ht) with ht0 | ht0
    · rw [← ht0]
      simp [ρ, Φ, intervalIntegral.integral_same, zero_smul, norm_zero, mul_zero]
    · have hlt := hT0 t ((le_max_left T0 0).trans ht)
      rw [dist_zero_right] at hlt
      have hrepr : ρ t = t • (t⁻¹ • Φ t - A) := by
        dsimp [ρ]
        rw [smul_sub, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
      rw [hrepr, norm_smul, Real.norm_of_nonneg ht0.le, mul_comm (δ / 2)]
      exact mul_le_mul_of_nonneg_left hlt.le ht0.le
  have hcompact : ContinuousOn (fun t ↦ ‖ρ t‖) (Icc (0 : ℝ) T) :=
    continuous_norm.comp_continuousOn (hρc.mono Icc_subset_Ici_self)
  obtain ⟨M0, hM0⟩ := isCompact_Icc.bddAbove_image hcompact
  refine ⟨T, max M0 0, hT, le_max_right _ _, ?_, ?_⟩
  · intro t ht htT
    exact (hM0 (mem_image_of_mem _ (mem_Icc.mpr ⟨ht, htT⟩))).trans (le_max_left _ _)
  · intro t ht
    simpa [ρ, Φ] using htail t ht

/-- **Final value theorem for Cesàro means** (Doetsch, Theorem 34.2, p. 232; ABHN, Theorem
4.1.2(d), p. 245): if `t⁻¹ ∫₀^t f → A`, then `x 𝓛 f (x) → A` as real `x ↓ 0`. Synopsis 5.4(ii).
GAPS 5.4. -/
theorem tendsto_smul_laplace_of_tendsto_average {f : ℝ → E} {A : E}
    (hf : LocallyIntegrableOn f (Ici 0))
    (hA : Tendsto (fun t : ℝ ↦ t⁻¹ • ∫ τ in (0 : ℝ)..t, f τ) atTop (𝓝 A)) :
    Tendsto (fun x : ℝ ↦ (x : ℂ) • laplace f x) (𝓝[>] 0) (𝓝 A) := by
  rw [Metric.tendsto_nhdsWithin_nhds (s := Ioi (0 : ℝ))]
  intro δ hδ
  obtain ⟨T, M, hT, hM0, hhead, htail⟩ := exists_norm_sub_linear_bound hf hA hδ
  set ρ : ℝ → E := fun t ↦ (∫ τ in (0 : ℝ)..t, f τ) - t • A
  set η : ℝ := min 1 (δ / (2 * (M * T + 1))) with hηeq
  have hη : 0 < η := by positivity
  refine ⟨η, hη, fun x hx hdist ↦ ?_⟩
  have hx0 : 0 < x := mem_Ioi.mp hx
  rw [dist_eq_norm, sub_zero, Real.norm_eq_abs, abs_of_pos hx0] at hdist
  have hx1 : x ≤ 1 := le_of_lt (hdist.trans_le (min_le_left _ _))
  have hxδ : x * (M * T + 1) < δ / 2 := by
    have hxη : x < δ / (2 * (M * T + 1)) := hdist.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity), mul_left_comm, mul_comm,
      ← lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)] at hxη
    exact hxη
  rw [dist_eq_norm, sq_smul_laplace_eq_of_tendsto_average hf hA hx0, add_sub_cancel_left]
  have hρt : ∀ t, 0 ≤ t → t ≤ T → ‖ρ t‖ ≤ M := by
    intro t ht htT
    simpa [ρ] using hhead t ht htT
  have hρtail : ∀ t, T ≤ t → ‖ρ t‖ ≤ (δ / 2) * t := by
    intro t ht
    simpa [ρ] using htail t ht
  have hρI := laplaceIntegrable_sub_smul_id hf hA hx0
  have hnorm : ‖(x : ℂ) ^ 2 • laplace ρ x‖ ≤
      x ^ 2 * ∫ t in Ioi 0, Real.exp (-(x * t)) * ‖ρ t‖ := by
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hx0.le 2)
    simpa [Complex.ofReal_re] using hρI.norm_laplace_le (le_refl _)
  exact hnorm.trans_lt (sq_mul_integral_exp_norm_lt hρt hρtail hT hM0 hδ hx0 hx1 hxδ
    (laplaceIntegrable_iff_integrableOn_norm.1 hρI).2)

/-- A constant has Laplace transform `s⁻¹ • A` for `re s > 0`. GAPS.md entry 5.4. Synopsis 5.4. -/
theorem hasLaplace_const (A : E) {s : ℂ} (hs : 0 < s.re) :
    HasLaplace (fun _ : ℝ ↦ A) s (s⁻¹ • A) := by
  have h1 := hasLaplace_one hs
  refine ⟨(continuousOn_const : ContinuousOn (fun _ : ℝ ↦ A) (Ici 0)).locallyIntegrableOn
    measurableSet_Ici, ?_⟩
  refine (h1.tendsto.smul tendsto_const_nhds).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  have hscalar : ∫ t in (0 : ℝ)..T, cexp (-(s * t)) • (1 : ℂ) =
      ∫ t in (0 : ℝ)..T, cexp (-(s * t)) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp
  rw [hscalar, ← intervalIntegral.integral_smul_const]

omit [NormedSpace ℂ E] [CompleteSpace E] in
/-- A continuous function on `[0, ∞)` with a limit at infinity is bounded. GAPS.md entry 5.4.
Synopsis 5.4. -/
theorem exists_norm_le_of_continuousOn_tendsto {Φ : ℝ → E}
    (hΦ : ContinuousOn Φ (Ici 0)) {A : E} (hA : Tendsto Φ atTop (𝓝 A)) :
    ∃ M, ∀ t, 0 ≤ t → ‖Φ t‖ ≤ M := by
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hA) 1 one_pos
  set S : ℝ := max T 0
  have hcompact : ContinuousOn (fun t ↦ ‖Φ t‖) (Icc (0 : ℝ) S) :=
    continuous_norm.comp_continuousOn (hΦ.mono Icc_subset_Ici_self)
  obtain ⟨M0, hM0⟩ := isCompact_Icc.bddAbove_image hcompact
  refine ⟨max M0 (‖A‖ + 1), fun t ht ↦ ?_⟩
  by_cases hle : t ≤ S
  · exact (hM0 (mem_image_of_mem _ (mem_Icc.mpr ⟨ht, hle⟩))).trans (le_max_left _ _)
  · have hdist := hT t ((le_max_left T 0).trans (le_of_not_ge hle))
    rw [dist_eq_norm] at hdist
    calc ‖Φ t‖ = ‖Φ t - A + A‖ := by rw [sub_add_cancel]
      _ ≤ ‖Φ t - A‖ + ‖A‖ := norm_add_le _ _
      _ ≤ 1 + ‖A‖ := by
          rw [add_comm (‖Φ t - A‖), add_comm (1 : ℝ)]
          exact add_le_add_right hdist.le ‖A‖
      _ ≤ max M0 (‖A‖ + 1) := by rw [add_comm]; exact le_max_right _ _

omit [CompleteSpace E] in
/-- A continuous function tending to `0` at infinity is Laplace integrable for `x > 0`.
GAPS.md entry 5.4. Synopsis 5.4. -/
theorem laplaceIntegrable_of_continuousOn_tendsto_zero {g : ℝ → E}
    (hg : ContinuousOn g (Ici 0)) (hgt : Tendsto g atTop (𝓝 0)) {x : ℝ} (hx : 0 < x) :
    LaplaceIntegrable g x := by
  obtain ⟨M, hM⟩ := exists_norm_le_of_continuousOn_tendsto hg hgt
  rw [laplaceIntegrable_iff_integrableOn_norm, ofReal_re]
  refine ⟨(hg.aestronglyMeasurable measurableSet_Ici).mono_measure
    (Measure.restrict_mono Ioi_subset_Ici_self le_rfl), ?_⟩
  refine Integrable.mono' ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) 0).const_mul M) ?_ ?_
  · exact ((Real.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).mul
      ((hg.aestronglyMeasurable measurableSet_Ici).mono_measure
        (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)).norm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)), neg_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM t (mem_Ioi.mp ht).le) (Real.exp_nonneg _)

omit [NormedSpace ℂ E] [CompleteSpace E] in
/-- The weighted integral of a bounded tail is strictly less than `δ` for small `x > 0`.
GAPS.md entry 5.4. Synopsis 5.4. -/
theorem mul_integral_exp_norm_lt {ε : ℝ → E} {M δ T x : ℝ}
    (hM : ∀ t, 0 ≤ t → ‖ε t‖ ≤ M) (htail : ∀ t, T ≤ t → ‖ε t‖ ≤ δ / 2)
    (hT : 0 ≤ T) (hδ : 0 < δ) (hx : 0 < x) (hxδ : x * (M * T + 1) < δ / 2)
    (hφ : IntegrableOn (fun t ↦ Real.exp (-(x * t)) * ‖ε t‖) (Ioi 0)) :
    x * ∫ t in Ioi 0, Real.exp (-(x * t)) * ‖ε t‖ < δ := by
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-(x * t)) * ‖ε t‖
  have hIoc : IntegrableOn φ (Ioc (0 : ℝ) T) := hφ.mono_set Ioc_subset_Ioi_self
  have hIoi : IntegrableOn φ (Ioi T) := hφ.mono_set (Ioi_subset_Ioi hT)
  have hsplit : ∫ t in Ioi 0, φ t =
      (∫ t in Ioc (0 : ℝ) T, φ t) + ∫ t in Ioi T, φ t := by
    rw [← Ioc_union_Ioi_eq_Ioi hT]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hIoc hIoi
  have hhead : ∫ t in Ioc (0 : ℝ) T, φ t ≤ M * T := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ M) (Ioc (0 : ℝ) T) :=
      integrableOn_const (s := Ioc (0 : ℝ) T) (C := M)
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    refine (setIntegral_mono_on hIoc hconst measurableSet_Ioc fun t ht ↦ ?_).trans ?_
    · dsimp [φ]
      have ht0 : 0 ≤ t := (mem_Ioc.mp ht).1.le
      have hexp : Real.exp (-(x * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hx.le ht0))
      exact (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans
        (le_of_eq_of_le (one_mul _) (hM t ht0))
    · rw [setIntegral_const, Real.volume_real_Ioc_of_le hT, sub_zero, smul_eq_mul, mul_comm]
  have htailI : ∫ t in Ioi T, φ t ≤ (δ / 2) * (Real.exp (-(x * T)) / x) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ (δ / 2) * Real.exp ((-x) * t)) (Ioi T) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) T).const_mul (δ / 2)
    refine (setIntegral_mono_on hIoi hdom measurableSet_Ioi fun t ht ↦ ?_).trans ?_
    · dsimp [φ]
      rw [neg_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (htail t (mem_Ioi.mp ht).le) (Real.exp_nonneg _)
    · rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hx) T, neg_div_neg_eq, neg_mul]
  have hxM : x * (M * T) < δ / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith : M * T ≤ M * T + 1) hx.le).trans_lt hxδ
  have hxtail : x * ∫ t in Ioi T, φ t ≤ δ / 2 := by
    calc x * ∫ t in Ioi T, φ t ≤ x * ((δ / 2) * (Real.exp (-(x * T)) / x)) :=
          mul_le_mul_of_nonneg_left htailI hx.le
      _ = (δ / 2) * Real.exp (-(x * T)) := by
          rw [mul_left_comm, mul_div_cancel₀ _ hx.ne']
      _ ≤ δ / 2 := mul_le_of_le_one_right (half_pos hδ).le
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hx.le hT)))
  calc x * ∫ t in Ioi 0, φ t = x * ((∫ t in Ioc (0 : ℝ) T, φ t) + ∫ t in Ioi T, φ t) := by
        rw [hsplit]
    _ ≤ x * (M * T) + x * ∫ t in Ioi T, φ t := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_left hhead hx.le) le_rfl
    _ < δ / 2 + δ / 2 := add_lt_add_of_lt_of_le hxM hxtail
    _ = δ := by rw [add_halves]

omit [CompleteSpace E] in
/-- If `ε(t) → 0`, then `x 𝓛 ε (x) → 0` as real `x ↓ 0`. GAPS.md entry 5.4. Synopsis 5.4. -/
theorem tendsto_smul_laplace_of_tendsto_zero {ε : ℝ → E}
    (hεc : ContinuousOn ε (Ici 0)) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun x : ℝ ↦ (x : ℂ) • laplace ε x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM⟩ := exists_norm_le_of_continuousOn_tendsto hεc hε
  rw [Metric.tendsto_nhdsWithin_nhds (s := Ioi (0 : ℝ))]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := half_pos hδ
  obtain ⟨T0, hT0⟩ := (Metric.tendsto_atTop.mp hε) (δ / 2) hδ2
  set T : ℝ := max T0 0
  have hT : 0 ≤ T := le_max_right _ _
  have htail : ∀ t, T ≤ t → ‖ε t‖ ≤ δ / 2 := by
    intro t ht
    have hT0le : T0 ≤ T := le_max_left T0 0
    have hlt := hT0 t (hT0le.trans ht)
    rw [dist_zero_right] at hlt
    exact hlt.le
  set η : ℝ := δ / (2 * (M * T + 1)) with hηeq
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 le_rfl)
  have hη : 0 < η := by positivity
  refine ⟨η, hη, fun x hx hdist ↦ ?_⟩
  have hx0 : 0 < x := mem_Ioi.mp hx
  rw [dist_eq_norm, sub_zero, Real.norm_eq_abs, abs_of_pos hx0] at hdist
  have hint := laplaceIntegrable_of_continuousOn_tendsto_zero hεc hε hx0
  rw [dist_eq_norm, sub_zero]
  have hxδ : x * (M * T + 1) < δ / 2 := by
    rw [hηeq, lt_div_iff₀ (by positivity), mul_left_comm, mul_comm,
      ← lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)] at hdist
    exact hdist
  have hnorm : ‖(x : ℂ) • laplace ε x‖ ≤
      x * ∫ t in Ioi 0, Real.exp (-(x * t)) * ‖ε t‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    refine mul_le_mul_of_nonneg_left ?_ hx0.le
    simpa [ofReal_re] using hint.norm_laplace_le (le_refl _)
  exact hnorm.trans_lt (mul_integral_exp_norm_lt hM htail hT hδ hx0 hxδ
    (laplaceIntegrable_iff_integrableOn_norm.1 hint).2)

/-- **Final value theorem** (Doetsch, Theorem 34.3, p. 233; ABHN, Theorem 4.1.2(c), p. 245): if
`∫₀^∞ f` converges as an improper integral to `A`, then `𝓛 f (x) → A` as real `x ↓ 0`.
Synopsis 5.4(iii). GAPS 5.4. -/
theorem HasLaplace.tendsto_laplace_nhdsGT_zero {f : ℝ → E} {A : E} (hf : HasLaplace f 0 A) :
    Tendsto (fun x : ℝ ↦ laplace f x) (𝓝[>] 0) (𝓝 A) := by
  set Φ : ℝ → E := fun t ↦ ∫ τ in (0 : ℝ)..t, f τ
  have hΦt : Tendsto Φ atTop (𝓝 A) := by
    refine hf.tendsto.congr fun T ↦ ?_
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [zero_mul, neg_zero, Complex.exp_zero, one_smul]
  have hΦc : ContinuousOn Φ (Ici 0) := by
    refine (continuousOn_primitive_cexp_smul hf.locallyIntegrableOn 0).congr fun t _ ↦ ?_
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simp
  set ε : ℝ → E := fun t ↦ Φ t - A
  have hεc : ContinuousOn ε (Ici 0) := hΦc.sub continuousOn_const
  have hεt : Tendsto ε atTop (𝓝 0) := by
    simpa only [sub_self] using hΦt.sub (tendsto_const_nhds (x := A))
  have herr := tendsto_smul_laplace_of_tendsto_zero hεc hεt
  have hval : (fun x : ℝ ↦ (x : ℂ) • laplace ε x + A) =ᶠ[𝓝[>] 0]
      fun x ↦ laplace f x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : 0 < x := mem_Ioi.mp hx
    have hH := hf.laplaceConvergent.hasLaplace_of_re_lt (s₀ := (0 : ℂ)) (s := (x : ℂ))
      (by simpa using hx0)
    have hker : (fun t ↦ ∫ τ in (0 : ℝ)..t, cexp (-((0 : ℂ) * τ)) • f τ) = Φ := by
      ext t
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      simp
    rw [hH.laplace_eq, hker, sub_zero]
    have hconst := hasLaplace_const (s := (x : ℂ)) A (by simpa using hx0)
    have hintε := laplaceIntegrable_of_continuousOn_tendsto_zero hεc hεt hx0
    have hadd := hintε.hasLaplace.add hconst
    rw [← hintε.laplace_eq_integral] at hadd
    have hsumf : (ε + fun _ : ℝ ↦ A) = Φ := by
      ext t
      simp [ε, sub_add_cancel]
    rw [hsumf] at hadd
    rw [hadd.laplace_eq, smul_add, smul_smul, mul_inv_cancel₀ (ofReal_ne_zero.mpr hx0.ne'),
      one_smul]
  have hsum := herr.add (tendsto_const_nhds (x := A))
  simp only [zero_add] at hsum
  exact hsum.congr' hval

/-- The converse of the final value theorem fails: `∫₀^∞ sin t dt` diverges (Doetsch, p. 233).
Synopsis 5.4(iv). GAPS 5.4. -/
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
diverges. Synopsis 5.4(iv). GAPS 5.4. -/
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
