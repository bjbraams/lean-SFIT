/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Laplace.Basic
public import DLMFMathlib.Analysis.Asymptotics.WatsonSector
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Topology.Algebra.Polynomial

/-!
# Behaviour of the Laplace transform as `|s| → ∞`

A convergent Laplace transform tends to `0` as `s → ∞` in every sector `|arg (s - z₀)| ≤
arccos δ`, an absolutely convergent one also in a closed right half-plane, and it is `o(|im s|)`
uniformly in `re s ≥ re s₀ + ε`; consequently no nonzero polynomial is a Laplace transform.
Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*,
Theorem 23.2 with its Supplement, p. 141, Theorems 23.6 and 23.7, pp. 145–146, and Theorem 23.8,
p. 147. Synopsis 4.6; `GAPS.md` entry 4.6. The sector filter is lean-DLMF's
`Asymptotics.sectorAtTop`.

## Main results

* `SFIT.Laplace.LaplaceConvergent.tendsto_laplace_sector`,
  `SFIT.Laplace.LaplaceConvergent.eq_zero_of_laplace_eq_eval`.
* `SFIT.Laplace.LaplaceIntegrable.tendsto_laplace_halfPlane`,
  `SFIT.Laplace.LaplaceConvergent.norm_laplace_le_mul_abs_im`.

The uniform estimate for large imaginary part uses Mathlib's `Real.zero_at_infty_fourier`
and compactness of the damping parameter in `[0,1]`.
-/

public noncomputable section

open MeasureTheory Filter Set Topology Complex Polynomial Asymptotics

namespace SFIT.Laplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- On a right sector of vertex `z₀`, `s - s₀` has positive real part comparable to its norm.
GAPS.md entry 4.6. Synopsis 4.6. -/
theorem exists_sector_re_ratio {z₀ s₀ : ℂ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ w : ℂ, R ≤ ‖w‖ → δ * ‖w‖ ≤ w.re →
      s₀.re < (w + z₀).re ∧
        (δ / 2) * ‖w‖ ≤ ((w + z₀) - s₀).re ∧
        ‖(w + z₀) - s₀‖ ≤ ((2 + δ) / δ) * ((w + z₀) - s₀).re := by
  refine ⟨max 1 (2 * ‖z₀ - s₀‖ / δ), le_max_left _ _, fun w hw hsec => ?_⟩
  have hR : 2 * ‖z₀ - s₀‖ / δ ≤ ‖w‖ := (le_max_right _ _).trans hw
  have hhalf : 0 < δ / 2 := div_pos hδ two_pos
  have hcoeC : δ / 2 * (2 * ‖z₀ - s₀‖ / δ) = ‖z₀ - s₀‖ := by
    rw [mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ two_ne_zero, div_eq_mul_inv,
      mul_left_comm, mul_inv_cancel₀ hδ.ne', mul_one]
  have hC : ‖z₀ - s₀‖ ≤ δ / 2 * ‖w‖ := by
    have hmul := mul_le_mul_of_nonneg_left hR hhalf.le
    rwa [hcoeC] at hmul
  set a : ℂ := (w + z₀) - s₀ with ha
  have ha' : a = w + (z₀ - s₀) := by rw [ha, add_sub]
  have hre : δ * ‖w‖ - ‖z₀ - s₀‖ ≤ a.re := by
    have hneg : -‖z₀ - s₀‖ ≤ (z₀ - s₀).re := neg_le_of_abs_le (abs_re_le_norm _)
    rw [ha', add_re]
    linarith [hsec, hneg]
  have hlow : δ / 2 * ‖w‖ ≤ a.re := by linarith [hC, hre]
  have hup : ‖a‖ ≤ (1 + δ / 2) * ‖w‖ := by
    have hnorm : ‖a‖ ≤ ‖w‖ + ‖z₀ - s₀‖ := by rw [ha']; exact norm_add_le _ _
    linarith [hC, hnorm]
  have hposw : 0 < ‖w‖ := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hw)
  have hre_pos : 0 < a.re := lt_of_lt_of_le (mul_pos hhalf hposw) hlow
  have hwle : ‖w‖ ≤ a.re * (2 / δ) := by
    have hdiv : ‖w‖ ≤ a.re / (δ / 2) := by rw [le_div_iff₀ hhalf, mul_comm]; exact hlow
    rwa [div_eq_mul_inv, inv_div] at hdiv
  have hmid : (δ / 2) * (2 / δ) = 1 := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, mul_assoc δ, inv_mul_cancel₀ two_ne_zero,
      mul_one, mul_inv_cancel₀ hδ.ne']
  have hcoe : (1 + δ / 2) * (2 / δ) = (2 + δ) / δ := by
    rw [add_mul, one_mul, hmid, div_eq_mul_inv, div_eq_mul_inv, ← mul_inv_cancel₀ hδ.ne',
      ← add_mul]
  refine ⟨?_, hlow, ?_⟩
  · rw [← sub_pos, ← sub_re, ← ha]
    exact hre_pos
  · calc ‖a‖ ≤ (1 + δ / 2) * ‖w‖ := hup
      _ ≤ (1 + δ / 2) * (a.re * (2 / δ)) :=
        mul_le_mul_of_nonneg_left hwle (by positivity)
      _ = (2 + δ) / δ * a.re := by rw [mul_comm a.re, ← mul_assoc, hcoe]

/-- `𝓛 f (s) = (s - s₀) ∫₀^∞ e^{-(s - s₀) t} Φ(t) dt` for `re s > re s₀`, with `Φ` the primitive
of `e^{-s₀ t} f(t)`. GAPS.md entry 4.6. Synopsis 4.6. -/
theorem laplace_eq_smul_integral_primitive {f : ℝ → E} {s₀ s : ℂ}
    (hf : LaplaceConvergent f s₀) (hs : s₀.re < s.re) :
    laplace f s = (s - s₀) • ∫ t : ℝ in Ioi 0, cexp (-((s - s₀) * t)) •
      (∫ τ in (0 : ℝ)..t, cexp (-(s₀ * τ)) • f τ) := by
  rw [(hf.hasLaplace_of_re_lt hs).laplace_eq,
    (hf.laplaceIntegrable_primitive hs).laplace_eq_integral]

omit [NormedSpace ℂ E] [CompleteSpace E] in
/-- Bound `∫₀^∞ e^{-σ t} ‖Φ(t)‖ dt` by the size of `Φ` on `[0, η]` and a global bound.
GAPS.md entry 4.6. Synopsis 4.6. -/
theorem integral_norm_exp_decay_le {Φ : ℝ → E} {σ η ε₀ M : ℝ} (hη : 0 < η) (hσ : 0 < σ)
    (hM : ∀ t, 0 ≤ t → ‖Φ t‖ ≤ M) (hε : ∀ t, 0 ≤ t → t ≤ η → ‖Φ t‖ ≤ ε₀)
    (hF : IntegrableOn (fun t : ℝ ↦ Real.exp (-(σ * t)) * ‖Φ t‖) (Ioi 0)) :
    ∫ t in Ioi 0, Real.exp (-(σ * t)) * ‖Φ t‖ ≤
      (ε₀ + M * Real.exp (-(σ * η))) / σ := by
  have hε0 : 0 ≤ ε₀ := le_trans (norm_nonneg _) (hε 0 le_rfl hη.le)
  have hexp (t : ℝ) : Real.exp (-(σ * t)) = Real.exp ((-σ) * t) := by rw [neg_mul]
  have hhead : IntegrableOn (fun t : ℝ ↦ Real.exp (-(σ * t)) * ‖Φ t‖) (Ioc (0 : ℝ) η) :=
    hF.mono_set fun t ht ↦ mem_Ioi.mpr (mem_Ioc.mp ht).1
  have htail : IntegrableOn (fun t : ℝ ↦ Real.exp (-(σ * t)) * ‖Φ t‖) (Ioi η) :=
    hF.mono_set fun t ht ↦ mem_Ioi.mpr (hη.trans (mem_Ioi.mp ht))
  have hExp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(σ * t))) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hσ) 0).congr_fun (fun t _ ↦ (hexp t).symm)
      measurableSet_Ioi
  have hExpH : IntegrableOn (fun t : ℝ ↦ Real.exp (-(σ * t))) (Ioc (0 : ℝ) η) :=
    hExp.mono_set fun t ht ↦ mem_Ioi.mpr (mem_Ioc.mp ht).1
  have hExpT : IntegrableOn (fun t : ℝ ↦ Real.exp (-(σ * t))) (Ioi η) :=
    hExp.mono_set fun t ht ↦ mem_Ioi.mpr (hη.trans (mem_Ioi.mp ht))
  have hint0 : ∫ t in Ioi 0, Real.exp (-(σ * t)) = 1 / σ := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hexp t,
      integral_exp_mul_Ioi (neg_lt_zero.mpr hσ) 0, neg_div_neg_eq, mul_zero, Real.exp_zero]
  have hintη : ∫ t in Ioi η, Real.exp (-(σ * t)) = Real.exp (-(σ * η)) / σ := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hexp t,
      integral_exp_mul_Ioi (neg_lt_zero.mpr hσ) η, neg_div_neg_eq, neg_mul]
  have hleH : ∫ t in Ioc 0 η, Real.exp (-(σ * t)) * ‖Φ t‖ ≤ ε₀ * (1 / σ) := by
    have hconst : IntegrableOn (fun t : ℝ ↦ ε₀ * Real.exp (-(σ * t))) (Ioc 0 η) :=
      Integrable.const_mul hExpH ε₀
    have hmono := setIntegral_mono_on hhead hconst measurableSet_Ioc fun t ht ↦ by
      rw [mul_comm ε₀]
      exact mul_le_mul_of_nonneg_left (hε t (mem_Ioc.mp ht).1.le (mem_Ioc.mp ht).2)
        (Real.exp_pos _).le
    rw [integral_const_mul] at hmono
    refine hmono.trans (mul_le_mul_of_nonneg_left ?_ hε0)
    rw [← hint0]
    exact setIntegral_mono_set hExp
      (ae_restrict_of_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le))
      (ae_of_all _ fun t ht ↦ mem_Ioi.mpr (mem_Ioc.mp ht).1)
  have hleT : ∫ t in Ioi η, Real.exp (-(σ * t)) * ‖Φ t‖ ≤
      M * (Real.exp (-(σ * η)) / σ) := by
    have hconst : IntegrableOn (fun t : ℝ ↦ M * Real.exp (-(σ * t))) (Ioi η) :=
      Integrable.const_mul hExpT M
    have hmono := setIntegral_mono_on htail hconst measurableSet_Ioi fun t ht ↦ by
      rw [mul_comm M]
      exact mul_le_mul_of_nonneg_left
        (hM t (le_of_lt (hη.trans (mem_Ioi.mp ht)))) (Real.exp_pos _).le
    rwa [integral_const_mul, hintη] at hmono
  rw [← Ioc_union_Ioi_eq_Ioi hη.le,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hhead htail]
  refine (add_le_add hleH hleT).trans ?_
  rw [mul_one_div, ← mul_div_assoc, ← add_div]

omit [CompleteSpace E] in
/-- Bound `‖a • ∫₀^∞ e^{-a t} Φ(t) dt‖` when `Φ` is bounded and small on `[0, η]`.
GAPS.md entry 4.6. Synopsis 4.6. -/
theorem norm_smul_integral_exp_decay_le {Φ : ℝ → E} {a : ℂ} {M ε₀ η : ℝ} (hη : 0 < η)
    (hσ : 0 < a.re) (hM : ∀ t, 0 ≤ t → ‖Φ t‖ ≤ M)
    (hε : ∀ t, 0 ≤ t → t ≤ η → ‖Φ t‖ ≤ ε₀)
    (hInt : IntegrableOn (fun t : ℝ ↦ cexp (-(a * t)) • Φ t) (Ioi 0)) :
    ‖a • ∫ t : ℝ in Ioi 0, cexp (-(a * t)) • Φ t‖ ≤
      (‖a‖ / a.re) * (ε₀ + M * Real.exp (-(a.re * η))) := by
  have hF : IntegrableOn (fun t : ℝ ↦ Real.exp (-(a.re * t)) * ‖Φ t‖) (Ioi 0) := by
    refine IntegrableOn.congr_fun_ae hInt.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [norm_smul, norm_cexp_neg_mul]
  have hint := integral_norm_exp_decay_le hη hσ hM hε hF
  have hintN : ‖∫ (t : ℝ) in Ioi 0, cexp (-(a * t)) • Φ t‖ ≤
      ∫ (t : ℝ) in Ioi 0, Real.exp (-(a.re * t)) * ‖Φ t‖ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    exact setIntegral_mono_on hInt.norm hF measurableSet_Ioi fun _ _ ↦ by
      rw [norm_smul, norm_cexp_neg_mul]
  rw [norm_smul]
  calc ‖a‖ * ‖∫ (t : ℝ) in Ioi 0, cexp (-(a * t)) • Φ t‖
      ≤ ‖a‖ * ∫ (t : ℝ) in Ioi 0, Real.exp (-(a.re * t)) * ‖Φ t‖ :=
        mul_le_mul_of_nonneg_left hintN (norm_nonneg _)
    _ ≤ ‖a‖ * ((ε₀ + M * Real.exp (-(a.re * η))) / a.re) :=
        mul_le_mul_of_nonneg_left hint (norm_nonneg _)
    _ = (‖a‖ / a.re) * (ε₀ + M * Real.exp (-(a.re * η))) := by
        rw [← mul_div_assoc, mul_comm ‖a‖, mul_div_assoc, mul_comm]

omit [CompleteSpace E] in
/-- Near `0`, the primitive of a locally integrable function is arbitrarily small.
GAPS.md entry 4.6. Synopsis 4.6. -/
theorem exists_primitive_norm_le {f : ℝ → E} {s₀ : ℂ} (hf : LocallyIntegrableOn f (Ici 0))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ η : ℝ, 0 < η ∧ ∀ t, 0 ≤ t → t ≤ η →
      ‖∫ τ in (0 : ℝ)..t, cexp (-(s₀ * τ)) • f τ‖ ≤ ε₀ := by
  have hcont := (continuousOn_primitive_cexp_smul hf s₀).continuousWithinAt
    (mem_Ici.mpr le_rfl)
  obtain ⟨η₀, hη₀, hclose⟩ := Metric.continuousWithinAt_iff.mp hcont ε₀ hε₀
  refine ⟨min (η₀ / 2) 1, by positivity, fun t ht htη ↦ ?_⟩
  have hdist : dist t 0 < η₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht]
    exact lt_of_le_of_lt htη (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη₀))
  have hnear := hclose (x := t) (mem_Ici.mpr ht) hdist
  rw [intervalIntegral.integral_same, dist_zero_right] at hnear
  exact hnear.le

/-- A sector comparison makes the exponential tail smaller than a fixed positive number.
GAPS.md entry 4.6. Synopsis 4.6. -/
theorem mul_exp_sector_tail_lt {a : ℂ} {δ η K M ε : ℝ} {w : ℂ} (hη : 0 < η) (hK : 0 < K)
    (hlow : (δ / 2) * ‖w‖ ≤ a.re) (hM : 0 ≤ M)
    (htail : K * M * Real.exp (-((δ / 2) * η * ‖w‖)) < ε) :
    K * M * Real.exp (-(a.re * η)) < ε := by
  have hprod : (δ / 2) * η * ‖w‖ ≤ a.re * η := by
    rw [mul_assoc, mul_comm η ‖w‖, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hlow hη.le
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hprod))
    (mul_nonneg hK.le hM)) htail

omit [CompleteSpace E] in
/-- Sector bound from a bounded primitive that is small on `[0, η]`. GAPS.md entry 4.6.
Synopsis 4.6. -/
theorem norm_smul_integral_sector_lt {Φ : ℝ → E} {a : ℂ} {M ε₀ η K ε : ℝ} (hη : 0 < η)
    (_hK : 0 < K) (hσ : 0 < a.re) (hM : ∀ t, 0 ≤ t → ‖Φ t‖ ≤ M)
    (hΦ : ∀ t, 0 ≤ t → t ≤ η → ‖Φ t‖ ≤ ε₀)
    (hInt : IntegrableOn (fun t : ℝ ↦ cexp (-(a * t)) • Φ t) (Ioi 0))
    (hdiv : ‖a‖ / a.re ≤ K) (hεK : K * ε₀ = ε / 2)
    (htail : K * M * Real.exp (-(a.re * η)) < ε / 2) :
    ‖a • ∫ t : ℝ in Ioi 0, cexp (-(a * t)) • Φ t‖ < ε := by
  have hsum : 0 ≤ ε₀ + M * Real.exp (-(a.re * η)) :=
    add_nonneg (le_trans (norm_nonneg _) (hΦ 0 le_rfl hη.le))
      (mul_nonneg (le_trans (norm_nonneg _) (hM 0 le_rfl)) (Real.exp_pos _).le)
  calc ‖a • ∫ (t : ℝ) in Ioi 0, cexp (-(a * t)) • Φ t‖
      ≤ (‖a‖ / a.re) * (ε₀ + M * Real.exp (-(a.re * η))) :=
        norm_smul_integral_exp_decay_le hη hσ hM hΦ hInt
    _ ≤ K * (ε₀ + M * Real.exp (-(a.re * η))) := mul_le_mul_of_nonneg_right hdiv hsum
    _ = ε / 2 + K * M * Real.exp (-(a.re * η)) := by rw [mul_add, mul_assoc, hεK]
    _ < ε / 2 + ε / 2 := add_lt_add_right htail _
    _ = ε := by rw [add_halves]

/-- **Decay in sectors** (Doetsch, Theorem 23.2 with its Supplement, p. 141): if the Laplace
integral of `f` converges somewhere, then `𝓛 f (s) → 0` as `s → ∞` with
`δ |s - z₀| ≤ re (s - z₀)`, for every vertex `z₀` and `δ > 0` (for `δ > 1` the filter is
trivial). Synopsis 4.6(i). GAPS 4.6. -/
theorem LaplaceConvergent.tendsto_laplace_sector {f : ℝ → E} {s₀ : ℂ}
    (hf : LaplaceConvergent f s₀) (z₀ : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (laplace f) (map (· + z₀) (Asymptotics.sectorAtTop δ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := hf.hasLaplace.exists_bound_primitive
  set Φ : ℝ → E := fun t ↦ ∫ τ in (0 : ℝ)..t, cexp (-(s₀ * τ)) • f τ
  set K : ℝ := (2 + δ) / δ
  have hK : 0 < K := by positivity
  set ε₀ : ℝ := ε / (2 * K) with hε₀eq
  have hε₀ : 0 < ε₀ := by positivity
  obtain ⟨η, hη, hΦη⟩ := exists_primitive_norm_le hf.locallyIntegrableOn hε₀
  obtain ⟨R₀, hR1, hR₀⟩ := exists_sector_re_ratio hδ (s₀ := s₀) (z₀ := z₀)
  have htail : Tendsto (fun r : ℝ ↦ K * M * Real.exp (-((δ / 2) * η * r))) atTop (𝓝 0) := by
    have harg : Tendsto (fun r : ℝ ↦ -((δ / 2) * η * r)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by positivity))
    have hexp := (Real.tendsto_exp_atBot.comp harg).const_mul (K * M)
    rw [mul_zero] at hexp
    exact hexp
  obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp htail) (ε / 2) (half_pos hε)
  refine eventually_sectorAtTop (R := max R₀ R₁) fun w hw hsec ↦ ?_
  obtain ⟨hsre, hlow, hratio⟩ := hR₀ w ((le_max_left _ _).trans hw) hsec
  set s : ℂ := w + z₀
  set a : ℂ := s - s₀
  have hs : s₀.re < s.re := hsre
  have hpos : 0 < a.re := lt_of_lt_of_le (mul_pos (div_pos hδ two_pos)
    (lt_of_lt_of_le one_pos (hR1.trans ((le_max_left _ _).trans hw)))) hlow
  have hdiv : ‖a‖ / a.re ≤ K := (div_le_iff₀ hpos).mpr hratio
  have hεK : K * ε₀ = ε / 2 := by
    rw [hε₀eq, ← mul_div_assoc, mul_comm (2 : ℝ) K, mul_div_mul_left _ _ hK.ne']
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 le_rfl)
  have hsmall := hR₁ ‖w‖ ((le_max_right _ _).trans hw)
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (mul_nonneg hK.le hM0) (Real.exp_pos _).le)] at hsmall
  have htailw := mul_exp_sector_tail_lt hη hK hlow hM0 hsmall
  rw [mem_ofPred, dist_eq_norm, sub_zero, laplace_eq_smul_integral_primitive hf hs]
  exact norm_smul_integral_sector_lt hη hK hpos hM hΦη (hf.laplaceIntegrable_primitive hs)
    hdiv hεK htailw

open scoped Real FourierTransform

omit [CompleteSpace E] in
/-- Riemann–Lebesgue decay on the half-line persists if the damping factors are
`uₙ^t` with `uₙ` converging in `[0,1]`, including a zero limit. GAPS.md entry 4.6,
Synopsis 4.6(ii). -/
theorem tendsto_integral_cexp_smul_rpow {g : ℝ → E} (hg : IntegrableOn g (Ioi 0))
    {u w : ℕ → ℝ} {a : ℝ} (hu : ∀ n, u n ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1)
    (ht : Tendsto u atTop (𝓝 a)) (hw : Tendsto w atTop (cocompact ℝ)) :
    Tendsto (fun n ↦ ∫ t : ℝ in Ioi 0, cexp (↑(-2 * π * t * w n) * I) •
      (u n ^ t • g t)) atTop (𝓝 0) := by
  let F (v b t : ℝ) := cexp (↑(-2 * π * t * b) * I) • (v ^ t • g t)
  have hnorm (v b t : ℝ) : ‖F v b t‖ = ‖v ^ t‖ * ‖g t‖ := by
    dsimp only [F]
    rw [norm_smul, norm_exp_ofReal_mul_I, one_mul, norm_smul]
  have hle {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (b t : ℝ) (ht : 0 ≤ t) :
      ‖F v b t‖ ≤ ‖g t‖ := by
    rw [hnorm, Real.norm_of_nonneg (Real.rpow_nonneg hv.1 _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one hv.1 hv.2 ht)
  have hi {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (b : ℝ) : IntegrableOn (F v b) (Ioi 0) := by
    refine hg.norm.mono' ?_ ?_
    · dsimp only [F]
      exact AEStronglyMeasurable.smul (by fun_prop)
        (AEStronglyMeasurable.smul (f := fun t : ℝ ↦ v ^ t) (by fun_prop)
          hg.aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hle hv b t ht.le
  have hlim : Tendsto (fun n ↦ ∫ t in Ioi 0, F a (w n) t) atTop (𝓝 0) := by
    have h := (Real.zero_at_infty_fourier ((Ioi (0 : ℝ)).indicator
      (fun t ↦ a ^ t • g t))).comp hw
    refine h.congr fun n ↦ ?_
    rw [Function.comp_apply, Real.fourier_real_eq_integral_exp_smul,
      ← integral_indicator measurableSet_Ioi]
    simp only [F, indicator_smul]
  have hd : Tendsto (fun n ↦ ∫ t in Ioi 0, F (u n) (w n) t - F a (w n) t) atTop (𝓝 0) := by
    rw [← integral_zero (μ := volume.restrict (Ioi (0 : ℝ))) (G := E)]
    refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖g t‖ + ‖g t‖)
      (fun n ↦ ((hi (hu n) (w n)).sub (hi ha (w n))).aestronglyMeasurable)
      (hg.norm.add hg.norm) (fun n ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (norm_sub_le _ _).trans (add_le_add (hle (hu n) _ t ht.le) (hle ha _ t ht.le))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t hpos
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [F, ← smul_sub, norm_smul, norm_exp_ofReal_mul_I, one_mul]
      exact tendsto_iff_norm_sub_tendsto_zero.mp
        (((Real.continuous_rpow_const hpos.le).tendsto a |>.comp ht).smul_const (g t))
  simpa only [integral_sub (hi (hu _) _) (hi ha _), sub_add_cancel, add_zero] using hd.add hlim

omit [CompleteSpace E] in
/-- Uniform vertical decay follows by compactness of the damping parameter
`exp(x₀ - re s)`. GAPS.md entry 4.6, Synopsis 4.6(ii). -/
theorem LaplaceIntegrable.exists_bound_abs_im {f : ℝ → E} {x₀ : ℝ}
    (hf : LaplaceIntegrable f x₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y, ∀ s : ℂ, x₀ ≤ s.re → Y ≤ |s.im| → ‖laplace f s‖ < ε := by
  by_contra! h
  choose s hs hy hn using fun n : ℕ ↦ h (n : ℝ)
  let u (n : ℕ) := Real.exp (x₀ - (s n).re)
  have hu (n : ℕ) : u n ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (sub_nonpos.mpr (hs n))⟩
  obtain ⟨a, ha, φ, hφ, hsub⟩ := isCompact_Icc.tendsto_subseq hu
  let w (n : ℕ) := (s (φ n)).im / (2 * π)
  have hw : Tendsto w atTop (cocompact ℝ) := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
    simp only [Function.comp_def, w, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < 2 * π)]
    exact ((tendsto_atTop_mono hy tendsto_natCast_atTop_atTop).comp
      hφ.tendsto_atTop).atTop_div_const (by positivity)
  have hlim := tendsto_integral_cexp_smul_rpow (laplaceIntegrable_iff.mp hf)
    (fun n ↦ hu (φ n)) ha hsub hw
  have ht : Tendsto (fun n ↦ laplace f (s (φ n))) atTop (𝓝 0) := by
    refine hlim.congr fun n ↦ ?_
    rw [(hf.of_re_le (s := s (φ n)) (hs _)).laplace_eq_integral]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [u, w, ← Real.exp_mul, ← Complex.coe_smul, smul_smul,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    push_cast
    rw [div_eq_mul_inv]
    field_simp [Real.pi_ne_zero]
    conv_rhs => rw [← re_add_im (s (φ n))]
    ring
  have hsmall₀ : ‖(0 : E)‖ < ε := by simpa using hε
  obtain ⟨n, hsmall⟩ := (ht.norm.eventually (gt_mem_nhds hsmall₀)).exists
  exact (hn (φ n)).not_gt hsmall

/-- Sector decay controls the part where the real part dominates the imaginary part.
GAPS.md entry 4.6, Synopsis 4.6(i). -/
theorem LaplaceConvergent.exists_bound_sector {f : ℝ → E} {s₀ : ℂ}
    (hf : LaplaceConvergent f s₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ s : ℂ, R ≤ ‖s‖ → ‖s‖ ≤ 2 * s.re → ‖laplace f s‖ < ε := by
  have ht := hf.tendsto_laplace_sector 0 (by norm_num : (0 : ℝ) < 1 / 2)
  have he := Metric.tendsto_nhds.mp ht ε hε
  rw [eventually_map, sectorAtTop, eventually_inf_principal, eventually_comap,
    eventually_atTop] at he
  obtain ⟨R, hR⟩ := he
  refine ⟨R, fun s hs hsec ↦ ?_⟩
  simpa only [add_zero, dist_zero_right] using hR ‖s‖ hs s rfl
    (by rw [mem_ofPred_eq]; linarith)

/-- **Decay in a half-plane** (Doetsch, Theorems 23.6 and 23.7, pp. 145–146): if the Laplace
integral of `f` converges absolutely at the real point `x₀`, then `𝓛 f (s) → 0` as `|s| → ∞` in
`re s ≥ x₀`. Synopsis 4.6(ii). GAPS 4.6. -/
theorem LaplaceIntegrable.tendsto_laplace_halfPlane {f : ℝ → E} {x₀ : ℝ}
    (hf : LaplaceIntegrable f x₀) :
    Tendsto (laplace f) (comap (‖·‖) atTop ⊓ 𝓟 {s : ℂ | x₀ ≤ s.re}) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨Y, hY⟩ := hf.exists_bound_abs_im hε
  obtain ⟨R, hR⟩ := hf.laplaceConvergent.exists_bound_sector hε
  rw [eventually_inf_principal, eventually_comap, eventually_atTop]
  refine ⟨max R (max (2 * Y) (Y - x₀)), ?_⟩
  rintro _ h s rfl (hx : x₀ ≤ s.re)
  rw [dist_zero_right]
  rcases max_le_iff.mp h with ⟨h₁, h₂⟩
  by_cases hsec : ‖s‖ ≤ 2 * s.re
  · exact hR s h₁ hsec
  apply hY s hx
  obtain ⟨h₃, h₄⟩ := max_le_iff.mp h₂
  have hn := norm_le_abs_re_add_abs_im s
  rcases le_total 0 s.re with hp | hp
  · rw [abs_of_nonneg hp] at hn
    linarith
  · rw [abs_of_nonpos hp] at hn
    linarith

/-- **Growth on vertical lines** (Doetsch, Theorem 23.8, p. 147): if the Laplace integral of `f`
converges at `s₀`, then `𝓛 f (x + iy) = o(|y|)` as `|y| → ∞`, uniformly in
`x ≥ re s₀ + ε`, for every `ε > 0`. Synopsis 4.6(iii). GAPS 4.6. -/
theorem LaplaceConvergent.norm_laplace_le_mul_abs_im {f : ℝ → E} {s₀ : ℂ}
    (hf : LaplaceConvergent f s₀) {ε : ℝ} (hε : 0 < ε) {η : ℝ} (hη : 0 < η) :
    ∃ Y, ∀ s : ℂ, s₀.re + ε ≤ s.re → Y ≤ |s.im| → ‖laplace f s‖ ≤ η * |s.im| := by
  obtain ⟨R, hR⟩ := hf.exists_bound_sector hη
  have hi := hf.laplaceIntegrable_primitive (s := (ε : ℂ) + s₀)
    (by rw [add_re, ofReal_re]; linarith)
  rw [add_sub_cancel_right] at hi
  obtain ⟨B, hB⟩ := hi.exists_bound_abs_im (by positivity : 0 < η / 3)
  refine ⟨max (max R 1) (max ‖s₀‖ (B + ‖s₀‖)), fun s hs hy ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hy
  obtain ⟨hR', h1⟩ := max_le_iff.mp h₁
  obtain ⟨h0, hb⟩ := max_le_iff.mp h₂
  by_cases hsec : ‖s‖ ≤ 2 * s.re
  · exact (hR s (hR'.trans (abs_im_le_norm s)) hsec).le.trans
      (le_mul_of_one_le_right hη.le h1)
  have hnorm : ‖s - s₀‖ ≤ 3 * |s.im| := by
    refine (norm_sub_le _ _).trans ?_
    have hn := norm_le_abs_re_add_abs_im s
    rcases le_total 0 s.re with hp | hp
    · rw [abs_of_nonneg hp] at hn
      linarith
    · rw [abs_of_nonpos hp] at hn
      linarith [neg_le_of_abs_le (abs_re_le_norm s₀)]
  have him : B ≤ |(s - s₀).im| := by
    rw [sub_im]
    linarith [abs_im_le_norm s₀, abs_sub_abs_le_abs_sub s.im s₀.im,
      le_abs_self (|s.im| - |s₀.im|)]
  rw [(hf.hasLaplace_of_re_lt (by linarith : s₀.re < s.re)).laplace_eq, norm_smul]
  refine (mul_le_mul hnorm (hB (s - s₀) (by rw [sub_re]; linarith) him).le
    (norm_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

/-- **No polynomial is a Laplace transform** (Doetsch, Theorem 23.2, p. 141): if the Laplace
transform of `f` agrees with a polynomial on a right half-plane, the polynomial is `0`.
Synopsis 4.6(iv). GAPS 4.6. -/
theorem LaplaceConvergent.eq_zero_of_laplace_eq_eval {f : ℝ → ℂ} {s₀ : ℂ}
    (hf : LaplaceConvergent f s₀) {p : Polynomial ℂ} {x₁ : ℝ}
    (hp : ∀ s : ℂ, x₁ < s.re → laplace f s = p.eval s) : p = 0 := by
  by_contra hp0
  set z₀ : ℂ := ((max x₁ 0 + 1 : ℝ) : ℂ)
  have hzre : z₀.re = max x₁ 0 + 1 := by rw [ofReal_re]
  have hz : x₁ < z₀.re := by rw [hzre]; exact (le_max_left x₁ 0).trans_lt (lt_add_one _)
  have hδ : (0 : ℝ) < 1 / 2 := div_pos one_pos two_pos
  have hreal : Tendsto (fun x : ℝ ↦ (x : ℂ) + z₀) atTop
      (map (· + z₀) (sectorAtTop ((1 : ℝ) / 2))) :=
    (tendsto_map (f := fun z : ℂ ↦ z + z₀) (x := sectorAtTop ((1 : ℝ) / 2))).comp
      (tendsto_ofReal_atTop_sectorAtTop (half_le_self (zero_le_one : (0 : ℝ) ≤ 1)))
  have heval : Tendsto (fun x : ℝ ↦ p.eval ((x : ℂ) + z₀)) atTop (𝓝 0) := by
    refine ((hf.tendsto_laplace_sector z₀ hδ).comp hreal).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact hp ((x : ℂ) + z₀) (by rw [add_re, ofReal_re]; linarith [hz, hx])
  rcases le_or_gt p.degree 0 with hd | hd
  · have hC := eq_C_of_degree_le_zero hd
    have hconst := heval.congr fun _ ↦ by rw [hC, eval_C]
    have hzero : p.coeff 0 = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
    exact hp0 (by rw [hC, hzero]; exact C_0)
  · have hnorm := tendsto_zero_iff_norm_tendsto_zero.mp heval
    have hle : ∀ x : ℝ, |x| - ‖z₀‖ ≤ ‖(x : ℂ) + z₀‖ := by
      intro x
      have hnorm' := norm_add_le ((x : ℂ) + z₀) (-z₀)
      rw [add_neg_cancel_right, norm_neg, norm_real, Real.norm_eq_abs] at hnorm'
      exact sub_le_iff_le_add.mpr hnorm'
    have habs : Tendsto (fun x : ℝ ↦ |x| - ‖z₀‖) atTop atTop := by
      have h := tendsto_atTop_add_const_right atTop (-‖z₀‖) tendsto_abs_atTop_atTop
      exact h.congr fun x ↦ (sub_eq_add_neg |x| ‖z₀‖).symm
    have hinf := p.tendsto_norm_atTop hd (tendsto_atTop_mono hle habs)
    obtain ⟨x, hx1, hx2⟩ := ((hinf.eventually (eventually_gt_atTop (1 : ℝ))).and
      (hnorm.eventually (Iio_mem_nhds one_pos))).exists
    exact lt_asymm hx1 (mem_Iio.mp hx2)

end SFIT.Laplace
