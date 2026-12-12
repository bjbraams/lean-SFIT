/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Laplace.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Integration and differentiation of the original

(a) If the Laplace integral of `f` converges at a real `x₀ > 0`, the primitive `Φ(t) = ∫₀^t f`
has Laplace transform `𝓛 f / s` at `x₀` and, absolutely, on `re s > x₀`, and `Φ = o(e^{x₀ t})`.
(b) For a chain `f = f₀, f₁, …, f_n` of locally absolutely continuous functions on `(0, ∞)` with
`f_k' = f_{k+1}` a.e. and `𝓛 f_n` convergent at a real `x₀ > 0`, the limits `c_k = f_k(0+)`
exist and `𝓛 f_n (s) = s^n 𝓛 f (s) - ∑_{k<n} s^{n-1-k} c_k`. Doetsch, *Introduction to the Theory
and Application of the Laplace Transformation*, Theorem 8.1, pp. 36–37, Theorems 9.1 and 9.2,
pp. 40–41, and Theorem 9.3 with its Addendum, pp. 42–43. Synopsis 4.9; `GAPS.md` entry 4.9.

## Main results

* `SFIT.Laplace.LaplaceConvergent.hasLaplace_primitive`,
  `SFIT.Laplace.LaplaceConvergent.isLittleO_primitive`,
  `SFIT.Laplace.LaplaceConvergent.laplaceIntegrable_primitive_of_lt`,
  `SFIT.Laplace.LaplaceConvergent.laplace_primitive_of_lt`.

Admitted: `SFIT.Laplace.exists_tendsto_nhdsGT_zero_of_hasDerivAt`,
`SFIT.Laplace.laplaceConvergent_zero_of_hasDerivAt`,
`SFIT.Laplace.laplace_eq_pow_smul_sub_sum_of_hasDerivAt`.

The restriction `x₀ > 0` in (a) cannot be dropped: for `f = 1_{[0, 1]}` and `x₀ = 0` the
primitive tends to `1` and its Laplace integral diverges at `0`.
-/

public noncomputable section

open MeasureTheory Filter Set Topology Complex Asymptotics

namespace SFIT.Laplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- `∫_u^v e^{a t} dt = (e^{a v} - e^{a u}) / a` for `a ≠ 0`. GAPS 4.9, Synopsis 4.9. -/
theorem intervalIntegral_exp_mul {a : ℝ} (ha : a ≠ 0) (u v : ℝ) :
    ∫ t in u..v, Real.exp (a * t) = a⁻¹ * (Real.exp (a * v) - Real.exp (a * u)) := by
  rw [intervalIntegral.integral_comp_mul_left (fun x : ℝ ↦ Real.exp x) ha, integral_exp,
    smul_eq_mul]

omit [CompleteSpace E] in
/-- On a compact subinterval of `[0, ∞)`, `t ↦ e^{a t} ε(t)` is interval integrable when `ε` is
continuous on `[0, ∞)`. GAPS 4.9, Synopsis 4.9. -/
theorem intervalIntegrable_cexp_pos_smul {a : ℝ} {ε : ℝ → E} (hε : ContinuousOn ε (Ici 0))
    {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    IntervalIntegrable (fun t : ℝ ↦ cexp ((a : ℂ) * t) • ε t) volume u v := by
  have hsub : Icc u v ⊆ Ici 0 := fun t ht => hu.trans ht.1
  have huI : ContinuousOn (fun t : ℝ ↦ cexp ((a : ℂ) * t) • ε t) (uIcc u v) := by
    rw [uIcc_of_le hv]
    exact ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mono hsub).smul
      (hε.mono hsub)
  exact huI.intervalIntegrable

/-- For `T ≥ 0`, `e^{-x₀ T} • ∫₀^T f = ψ(T) - x₀ e^{-x₀ T} • ∫₀^T e^{x₀ t} • ψ(t)`, where
`ψ(t) = ∫₀^t e^{-x₀ τ} • f(τ)`. GAPS 4.9, Synopsis 4.9. -/
theorem cexp_neg_smul_intervalIntegral_eq {f : ℝ → E} {x₀ T : ℝ}
    (hf : LocallyIntegrableOn f (Ici 0)) (hT : 0 ≤ T) :
    cexp (-((x₀ : ℂ) * T)) • (∫ τ in (0 : ℝ)..T, f τ) =
      (∫ t in (0 : ℝ)..T, cexp (-((x₀ : ℂ) * t)) • f t) -
        (x₀ : ℂ) • cexp (-((x₀ : ℂ) * T)) •
          ∫ t in (0 : ℝ)..T, cexp ((x₀ : ℂ) * t) •
            ∫ τ in (0 : ℝ)..t, cexp (-((x₀ : ℂ) * τ)) • f τ := by
  set g : ℝ → E := fun t ↦ cexp (-((x₀ : ℂ) * t)) • f t with hg
  set ψ : ℝ → E := fun t ↦ ∫ τ in (0 : ℝ)..t, g τ
  have hint : IntervalIntegrable g volume 0 T := intervalIntegrable_cexp_smul hf (x₀ : ℂ) hT
  have key := intervalIntegral_cexp_smul_eq hT hint (-(x₀ : ℂ))
  have hfg : ∀ t : ℝ, cexp (-((-(x₀ : ℂ)) * t)) • g t = f t := by
    intro t
    rw [hg, smul_smul, ← Complex.exp_add]
    have : -((-(x₀ : ℂ)) * t) + -((x₀ : ℂ) * t) = 0 := by
      rw [neg_mul, neg_neg, add_neg_cancel]
    rw [this, Complex.exp_zero, one_smul]
  have hcoe : ∀ t : ℝ, cexp (-((-(x₀ : ℂ)) * t)) = cexp ((x₀ : ℂ) * t) := by
    intro t
    have : -((-(x₀ : ℂ)) * t) = (x₀ : ℂ) * t := by rw [neg_mul, neg_neg]
    rw [this]
  rw [intervalIntegral.integral_congr (fun t _ => hfg t)] at key
  simp_rw [hcoe] at key
  have key' := congrArg (fun v : E => cexp (-((x₀ : ℂ) * T)) • v) key
  simp only [smul_add, smul_smul] at key'
  have hprod : cexp (-((x₀ : ℂ) * T)) * cexp ((x₀ : ℂ) * T) = 1 := by
    rw [← Complex.exp_add]
    have : -((x₀ : ℂ) * T) + (x₀ : ℂ) * T = 0 := by rw [neg_add_cancel]
    rw [this, Complex.exp_zero]
  have hcomm : cexp (-((x₀ : ℂ) * T)) * -(x₀ : ℂ) =
      -(x₀ : ℂ) * cexp (-((x₀ : ℂ) * T)) := mul_comm _ _
  rw [hprod, one_smul, hcomm, mul_smul] at key'
  simpa [ψ, g, sub_eq_add_neg, neg_smul] using key'

/-- `a e^{-a T} (e^{a T} - e^{a A}) / a = 1 - e^{-a (T - A)}`. GAPS 4.9, Synopsis 4.9. -/
theorem mul_exp_neg_mul_sub_exp {a : ℝ} (ha : a ≠ 0) (A T : ℝ) :
    a * Real.exp (-(a * T)) * (a⁻¹ * (Real.exp (a * T) - Real.exp (a * A))) =
      1 - Real.exp (-(a * (T - A))) := by
  have hcancel : a * (a⁻¹ * (Real.exp (a * T) - Real.exp (a * A))) =
      Real.exp (a * T) - Real.exp (a * A) := by
    rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  have hdiff : Real.exp (-(a * T)) * (Real.exp (a * T) - Real.exp (a * A)) =
      1 - Real.exp (-(a * (T - A))) := by
    rw [mul_sub, ← Real.exp_add, ← Real.exp_add]
    have h1 : -(a * T) + a * T = 0 := neg_add_cancel (a * T)
    have h2 : -(a * T) + a * A = -(a * (T - A)) := by
      rw [mul_sub, neg_sub, sub_eq_add_neg, add_comm]
    rw [h1, h2, Real.exp_zero]
  calc a * Real.exp (-(a * T)) * (a⁻¹ * (Real.exp (a * T) - Real.exp (a * A)))
      = Real.exp (-(a * T)) *
          (a * (a⁻¹ * (Real.exp (a * T) - Real.exp (a * A)))) := by
        rw [mul_assoc, mul_left_comm a]
    _ = Real.exp (-(a * T)) * (Real.exp (a * T) - Real.exp (a * A)) := by rw [hcancel]
    _ = 1 - Real.exp (-(a * (T - A))) := hdiff

omit [CompleteSpace E] in
/-- If `‖ε‖ ≤ η` on `[A, ∞)`, the tail of the Abel mean is at most `η`. GAPS 4.9, Synopsis 4.9. -/
theorem norm_exp_weighted_integral_tail {a : ℝ} (ha : 0 < a) {ε : ℝ → E}
    (hε : ContinuousOn ε (Ici 0)) {A T : ℝ} (hA : 0 ≤ A) (hT : A ≤ T) {η : ℝ} (hη : 0 ≤ η)
    (hbound : ∀ t, A ≤ t → ‖ε t‖ ≤ η) :
    a * Real.exp (-(a * T)) * ‖∫ t in A..T, cexp ((a : ℂ) * t) • ε t‖ ≤ η := by
  have hsub : Icc A T ⊆ Ici 0 := fun t ht => hA.trans ht.1
  have hintn : IntervalIntegrable (fun t ↦ Real.exp (a * t) * ‖ε t‖) volume A T := by
    have hu : ContinuousOn (fun t ↦ Real.exp (a * t) * ‖ε t‖) (uIcc A T) := by
      rw [uIcc_of_le hT]
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mono
        hsub).mul (continuous_norm.comp_continuousOn (hε.mono hsub))
    exact hu.intervalIntegrable
  have hconst : IntervalIntegrable (fun t ↦ Real.exp (a * t) * η) volume A T :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).continuousOn.intervalIntegrable
  have hintEq : ∫ t in A..T, ‖cexp ((a : ℂ) * t) • ε t‖ =
      ∫ t in A..T, Real.exp (a * t) * ‖ε t‖ := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [norm_smul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hmono : ∫ t in A..T, Real.exp (a * t) * ‖ε t‖ ≤
      ∫ t in A..T, Real.exp (a * t) * η :=
    intervalIntegral.integral_mono_on hT hintn hconst fun t ht =>
      mul_le_mul_of_nonneg_left (hbound t ht.1) (Real.exp_pos _).le
  have hInt : ∫ t in A..T, Real.exp (a * t) * η =
      η * (a⁻¹ * (Real.exp (a * T) - Real.exp (a * A))) := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral_exp_mul ha.ne', mul_comm]
  calc a * Real.exp (-(a * T)) * ‖∫ t in A..T, cexp ((a : ℂ) * t) • ε t‖
      ≤ a * Real.exp (-(a * T)) * ∫ t in A..T, ‖cexp ((a : ℂ) * t) • ε t‖ := by
        exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hT)
          (mul_nonneg ha.le (Real.exp_pos _).le)
    _ = a * Real.exp (-(a * T)) * ∫ t in A..T, Real.exp (a * t) * ‖ε t‖ := by rw [hintEq]
    _ ≤ a * Real.exp (-(a * T)) *
        (η * (a⁻¹ * (Real.exp (a * T) - Real.exp (a * A)))) := by
        rw [← hInt]
        exact mul_le_mul_of_nonneg_left hmono (mul_nonneg ha.le (Real.exp_pos _).le)
    _ = η * (1 - Real.exp (-(a * (T - A)))) := by
        calc a * Real.exp (-(a * T)) *
              (η * (a⁻¹ * (Real.exp (a * T) - Real.exp (a * A))))
            = η * (a * Real.exp (-(a * T)) *
                (a⁻¹ * (Real.exp (a * T) - Real.exp (a * A)))) := by
              rw [mul_left_comm]
          _ = η * (1 - Real.exp (-(a * (T - A)))) := by
              rw [mul_exp_neg_mul_sub_exp ha.ne']
    _ ≤ η := by
        apply mul_le_of_le_one_right hη
        exact sub_le_self _ (Real.exp_nonneg _)

omit [CompleteSpace E] in
/-- If `ε` is continuous on `[0, ∞)` and `ε(t) → 0`, then for `a > 0` the Abel means
`a e^{-a T} ∫₀^T e^{a t} ε(t) dt` tend to `0`. GAPS 4.9, Synopsis 4.9. -/
theorem tendsto_exp_weighted_integral_zero {a : ℝ} (ha : 0 < a) {ε : ℝ → E}
    (hε : ContinuousOn ε (Ici 0)) (h0 : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun T : ℝ ↦ (a : ℂ) • cexp (-((a : ℂ) * T)) •
      ∫ t in (0 : ℝ)..T, cexp ((a : ℂ) * t) • ε t) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp h0) (δ / 2) (half_pos hδ)
  set A : ℝ := max T₀ 0
  have hA0 : 0 ≤ A := le_max_right _ _
  set I0 : E := ∫ t in (0 : ℝ)..A, cexp ((a : ℂ) * t) • ε t
  have hint0 : IntervalIntegrable (fun t ↦ cexp ((a : ℂ) * t) • ε t) volume 0 A :=
    intervalIntegrable_cexp_pos_smul hε le_rfl hA0
  have hexp : Tendsto (fun T : ℝ ↦ Real.exp (-(a * T))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ha))
  have hhead : Tendsto (fun T : ℝ ↦ a * Real.exp (-(a * T)) * ‖I0‖) atTop (𝓝 0) := by
    have h := hexp.mul_const (a * ‖I0‖)
    simp only [zero_mul] at h
    exact h.congr fun _ => by rw [mul_left_comm, mul_assoc]
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hhead) (δ / 2) (half_pos hδ)
  refine ⟨max A T₁, fun T hT => ?_⟩
  have hTA : A ≤ T := (le_max_left A T₁).trans hT
  have hT1 : T₁ ≤ T := (le_max_right A T₁).trans hT
  have hintT : IntervalIntegrable (fun t : ℝ ↦ cexp ((a : ℂ) * t) • ε t) volume A T :=
    intervalIntegrable_cexp_pos_smul hε hA0 hTA
  have hsplit : ∫ t in (0 : ℝ)..T, cexp ((a : ℂ) * t) • ε t =
      I0 + ∫ t in A..T, cexp ((a : ℂ) * t) • ε t := by
    simpa [I0] using (intervalIntegral.integral_add_adjacent_intervals hint0 hintT).symm
  have htail : a * Real.exp (-(a * T)) *
      ‖∫ t in A..T, cexp ((a : ℂ) * t) • ε t‖ ≤ δ / 2 :=
    norm_exp_weighted_integral_tail ha hε hA0 hTA (half_pos hδ).le fun t ht => by
      simpa [dist_zero_right] using (hT₀ t ((le_max_left T₀ 0).trans ht)).le
  have hpos : 0 ≤ a * Real.exp (-(a * T)) := mul_nonneg ha.le (Real.exp_pos _).le
  have hheadlt : a * Real.exp (-(a * T)) * ‖I0‖ < δ / 2 := by
    simpa [Real.dist_eq, sub_zero, abs_of_pos ha,
      abs_of_nonneg (mul_nonneg hpos (norm_nonneg _))] using hT₁ T hT1
  have hnorm : ‖(a : ℂ) • cexp (-((a : ℂ) * T)) •
      ∫ t in (0 : ℝ)..T, cexp ((a : ℂ) * t) • ε t‖ =
      a * Real.exp (-(a * T)) * ‖∫ t in (0 : ℝ)..T, cexp ((a : ℂ) * t) • ε t‖ := by
    rw [norm_smul, norm_smul, norm_cexp_neg_mul, Complex.norm_real, Complex.ofReal_re,
      Real.norm_of_nonneg ha.le, mul_assoc]
  rw [hnorm, hsplit, Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hpos (norm_nonneg _))]
  linarith [mul_le_mul_of_nonneg_left
    (norm_add_le I0 (∫ t in A..T, cexp ((a : ℂ) * t) • ε t)) hpos]

/-- The constant Abel mean equals `(1 - e^{-a T}) • L`. GAPS 4.9, Synopsis 4.9. -/
theorem abel_mean_const {a : ℝ} (ha : a ≠ 0) (L : E) (T : ℝ) :
    (a : ℂ) • cexp (-((a : ℂ) * T)) • ∫ t in (0 : ℝ)..T, cexp ((a : ℂ) * t) • L =
      L - cexp (-((a : ℂ) * T)) • L := by
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  rw [intervalIntegral.integral_smul_const,
    integral_exp_mul_complex (a := (0 : ℝ)) (b := T) ha0, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, div_eq_mul_inv, smul_smul, smul_smul]
  have hsc : (a : ℂ) * cexp (-((a : ℂ) * T)) * ((cexp ((a : ℂ) * T) - 1) * (a : ℂ)⁻¹) =
      1 - cexp (-((a : ℂ) * T)) := by
    have hprod : cexp (-((a : ℂ) * T)) * cexp ((a : ℂ) * T) = 1 := by
      rw [← Complex.exp_add]
      have : -((a : ℂ) * T) + (a : ℂ) * T = 0 := by rw [neg_add_cancel]
      rw [this, Complex.exp_zero]
    calc (a : ℂ) * cexp (-((a : ℂ) * T)) * ((cexp ((a : ℂ) * T) - 1) * (a : ℂ)⁻¹)
        = cexp (-((a : ℂ) * T)) * (cexp ((a : ℂ) * T) - 1) *
            ((a : ℂ) * (a : ℂ)⁻¹) := by
          rw [mul_assoc, ← mul_assoc, mul_assoc, mul_left_comm, mul_left_comm (a : ℂ),
            ← mul_assoc]
      _ = cexp (-((a : ℂ) * T)) * (cexp ((a : ℂ) * T) - 1) * 1 := by
          rw [mul_inv_cancel₀ ha0]
      _ = cexp (-((a : ℂ) * T)) * cexp ((a : ℂ) * T) - cexp (-((a : ℂ) * T)) := by
          rw [mul_one, mul_sub, mul_one]
      _ = 1 - cexp (-((a : ℂ) * T)) := by rw [hprod]
  rw [hsc, sub_smul, one_smul]

/-- If `ψ` is continuous on `[0, ∞)` and tends to `L`, then for `a > 0` the Abel means
`a e^{-a T} ∫₀^T e^{a t} ψ(t) dt` tend to `L`. GAPS 4.9, Synopsis 4.9. -/
theorem tendsto_exp_weighted_integral {a : ℝ} (ha : 0 < a) {ψ : ℝ → E}
    (hψ : ContinuousOn ψ (Ici 0)) {L : E} (hL : Tendsto ψ atTop (𝓝 L)) :
    Tendsto (fun T : ℝ ↦ (a : ℂ) • cexp (-((a : ℂ) * T)) •
        ∫ t in (0 : ℝ)..T, cexp ((a : ℂ) * t) • ψ t) atTop (𝓝 L) := by
  have hε0 : Tendsto (fun t ↦ ψ t - L) atTop (𝓝 0) := by
    simpa using hL.sub (tendsto_const_nhds (x := L))
  have h0 := tendsto_exp_weighted_integral_zero ha (hψ.sub continuousOn_const) hε0
  have hconst : Tendsto (fun T : ℝ ↦ (a : ℂ) • cexp (-((a : ℂ) * T)) •
      ∫ t in (0 : ℝ)..T, cexp ((a : ℂ) * t) • L) atTop (𝓝 L) := by
    have hz : 0 < (a : ℂ).re := by simpa using ha
    have hlim : Tendsto (fun T : ℝ ↦ L - cexp (-((a : ℂ) * T)) • L) atTop
        (𝓝 (L - (0 : ℂ) • L)) :=
      tendsto_const_nhds.sub
        ((tendsto_cexp_neg_mul_atTop hz).smul (tendsto_const_nhds (x := L)))
    simp only [zero_smul, sub_zero] at hlim
    exact hlim.congr fun T => (abel_mean_const ha.ne' L T).symm
  have hsumT := h0.add hconst
  simp only [zero_add] at hsumT
  refine hsumT.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  have hci : IntervalIntegrable (fun t ↦ cexp ((a : ℂ) * t) • (ψ t - L)) volume 0 T :=
    intervalIntegrable_cexp_pos_smul (hψ.sub continuousOn_const) le_rfl hT
  have hcL : IntervalIntegrable (fun t : ℝ ↦ cexp ((a : ℂ) * t) • L) volume 0 T :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
      continuous_const).continuousOn.intervalIntegrable
  have hsum : ∫ t in (0 : ℝ)..T, cexp ((a : ℂ) * t) • ψ t =
      (∫ t in (0 : ℝ)..T, cexp ((a : ℂ) * t) • (ψ t - L)) +
        ∫ t in (0 : ℝ)..T, cexp ((a : ℂ) * t) • L := by
    rw [← intervalIntegral.integral_add hci hcL]
    refine intervalIntegral.integral_congr fun _ _ => ?_
    rw [← smul_add, sub_add_cancel]
  rw [hsum, smul_add, smul_add]
  simp only [Pi.sub_apply]

section Primitive

variable {f : ℝ → E} {x₀ : ℝ}

/-- If the Laplace integral of `f` converges at a real `x₀ > 0`, then `e^{-x₀ T} ∫₀^T f → 0`.
GAPS 4.9, Synopsis 4.9. -/
theorem LaplaceConvergent.tendsto_cexp_smul_primitive (hx₀ : 0 < x₀)
    (hf : LaplaceConvergent f x₀) :
    Tendsto (fun T : ℝ ↦ cexp (-((x₀ : ℂ) * T)) • ∫ τ in (0 : ℝ)..T, f τ) atTop (𝓝 0) := by
  set ψ : ℝ → E := fun t ↦ ∫ τ in (0 : ℝ)..t, cexp (-((x₀ : ℂ) * τ)) • f τ
  have hψ : ContinuousOn ψ (Ici 0) :=
    continuousOn_primitive_cexp_smul hf.locallyIntegrableOn (x₀ : ℂ)
  have hAv := tendsto_exp_weighted_integral hx₀ hψ hf.tendsto
  have hsub : Tendsto (fun T ↦ ψ T - (x₀ : ℂ) • cexp (-((x₀ : ℂ) * T)) •
      ∫ t in (0 : ℝ)..T, cexp ((x₀ : ℂ) * t) • ψ t) atTop (𝓝 0) := by
    simpa using hf.tendsto.sub hAv
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  simpa [ψ] using
    (cexp_neg_smul_intervalIntegral_eq (x₀ := x₀) hf.locallyIntegrableOn hT).symm

/-- **Laplace transform of the primitive at the point of convergence**: if the Laplace integral
of `f` converges at a real `x₀ > 0`, that of `Φ(t) = ∫₀^t f` converges at `x₀` to
`𝓛 f (x₀) / x₀`. GAPS 4.9, Synopsis 4.9(a); Doetsch, Theorem 8.1, p. 36. -/
theorem LaplaceConvergent.hasLaplace_primitive (hx₀ : 0 < x₀) (hf : LaplaceConvergent f x₀) :
    HasLaplace (fun t ↦ ∫ τ in (0 : ℝ)..t, f τ) x₀ ((x₀⁻¹ : ℂ) • laplace f x₀) := by
  set Φ : ℝ → E := fun t ↦ ∫ τ in (0 : ℝ)..t, f τ
  refine ⟨(continuousOn_primitive hf.locallyIntegrableOn).locallyIntegrableOn
    measurableSet_Ici, ?_⟩
  have hx0 : (x₀ : ℂ) ≠ 0 := by exact_mod_cast hx₀.ne'
  have hsub : Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, cexp (-((x₀ : ℂ) * t)) • f t) -
      cexp (-((x₀ : ℂ) * T)) • Φ T) atTop (𝓝 (laplace f x₀)) := by
    simpa [Φ] using hf.tendsto.sub (hf.tendsto_cexp_smul_primitive hx₀)
  refine (hsub.const_smul (x₀ : ℂ)⁻¹).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [inv_smul_eq_iff₀ hx0]
  have key := intervalIntegral_cexp_smul_eq hT
    (intervalIntegrable_of_locallyIntegrableOn hf.locallyIntegrableOn hT) (x₀ : ℂ)
  rw [key, add_sub_cancel_left]

/-- **Growth of the primitive**: if the Laplace integral of `f` converges at a real `x₀ > 0`,
then `∫₀^t f = o(e^{x₀ t})` as `t → ∞`. GAPS 4.9, Synopsis 4.9(a); Doetsch, Theorem 8.1, p. 37. -/
theorem LaplaceConvergent.isLittleO_primitive (hx₀ : 0 < x₀) (hf : LaplaceConvergent f x₀) :
    (fun t ↦ ∫ τ in (0 : ℝ)..t, f τ) =o[atTop] (fun t ↦ Real.exp (x₀ * t)) := by
  rw [isLittleO_iff]
  intro c hc
  have h0 := tendsto_zero_iff_norm_tendsto_zero.mp (hf.tendsto_cexp_smul_primitive hx₀)
  filter_upwards [h0.eventually (Iio_mem_nhds hc)] with T hT
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hnorm : ‖cexp (-((x₀ : ℂ) * T)) • ∫ τ in (0 : ℝ)..T, f τ‖ =
      Real.exp (-(x₀ * T)) * ‖∫ τ in (0 : ℝ)..T, f τ‖ := by
    rw [norm_smul, norm_cexp_neg_mul, Complex.ofReal_re]
  replace hT : Real.exp (-(x₀ * T)) * ‖∫ τ in (0 : ℝ)..T, f τ‖ < c := by rwa [hnorm] at hT
  have hmul := mul_lt_mul_of_pos_left hT (Real.exp_pos (x₀ * T))
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_comm] at hmul
  exact hmul.le

/-- A convergent Laplace integral at a real `x₀ > 0` has a primitive of exponential growth
`O(e^{x₀ t})`. GAPS 4.9, Synopsis 4.9. -/
theorem LaplaceConvergent.exists_norm_primitive_le (hx₀ : 0 < x₀) (hf : LaplaceConvergent f x₀) :
    ∃ C, ∀ t, 0 ≤ t → ‖∫ τ in (0 : ℝ)..t, f τ‖ ≤ C * Real.exp (x₀ * t) := by
  set Φ : ℝ → E := fun t ↦ ∫ τ in (0 : ℝ)..t, f τ
  have hcont := continuousOn_primitive hf.locallyIntegrableOn
  have hfe := (isLittleO_iff.mp (hf.isLittleO_primitive hx₀)) (c := 1) one_pos
  rw [eventually_atTop] at hfe
  obtain ⟨T₀, hT₀⟩ := hfe
  set T : ℝ := max T₀ 0
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.mono fun t (ht : t ∈ Icc (0 : ℝ) T) => ht.1)
  have hM0 : 0 ≤ M := by
    have hΦ0 : Φ 0 = 0 := by simp [Φ, intervalIntegral.integral_same]
    simpa [hΦ0] using hM 0 ⟨le_rfl, le_max_right _ _⟩
  refine ⟨max M 1, fun t ht => ?_⟩
  rcases le_total t T with htT | htT
  · have hexp : (1 : ℝ) ≤ Real.exp (x₀ * t) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonneg hx₀.le ht)
    exact (hM t ⟨ht, htT⟩).trans ((le_max_left _ _).trans
      (le_mul_of_one_le_right (le_trans hM0 (le_max_left _ _)) hexp))
  · have hle := hT₀ t ((le_max_left _ _).trans htT)
    rw [one_mul, Real.norm_of_nonneg (Real.exp_nonneg _)] at hle
    have hmul : Real.exp (x₀ * t) ≤ max M 1 * Real.exp (x₀ * t) :=
      le_mul_of_one_le_left (Real.exp_nonneg _) (le_max_right _ _)
    exact hle.trans hmul

/-- If the Laplace integral of `f` converges at a real `x₀ > 0`, that of its primitive converges
absolutely on `re s > x₀`. GAPS 4.9, Synopsis 4.9(a); Doetsch, Theorem 8.1, p. 37. -/
theorem LaplaceConvergent.laplaceIntegrable_primitive_of_lt (hx₀ : 0 < x₀)
    (hf : LaplaceConvergent f x₀) {s : ℂ} (hs : x₀ < s.re) :
    LaplaceIntegrable (fun t ↦ ∫ τ in (0 : ℝ)..t, f τ) s := by
  set Φ : ℝ → E := fun t ↦ ∫ τ in (0 : ℝ)..t, f τ
  obtain ⟨C, hC⟩ := hf.exists_norm_primitive_le hx₀
  have hz : 0 < s.re - x₀ := sub_pos.mpr hs
  have hcont := continuousOn_primitive hf.locallyIntegrableOn
  rw [laplaceIntegrable_iff_integrableOn_norm]
  refine ⟨hcont.aestronglyMeasurable measurableSet_Ici |>.mono_measure
    (Measure.restrict_mono Ioi_subset_Ici_self le_rfl), ?_⟩
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hz).const_mul C) ?_ ?_
  · refine ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id).neg).aestronglyMeasurable).mul ?_
    exact (hcont.aestronglyMeasurable measurableSet_Ici |>.mono_measure
      (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)).norm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_norm]
    calc Real.exp (-(s.re * t)) * ‖Φ t‖
        ≤ Real.exp (-(s.re * t)) * (C * Real.exp (x₀ * t)) :=
          mul_le_mul_of_nonneg_left (hC t (le_of_lt ht)) (Real.exp_pos _).le
      _ = C * Real.exp (-(s.re * t) + x₀ * t) := by rw [mul_left_comm, ← Real.exp_add]
      _ = C * Real.exp ((-(s.re - x₀)) * t) := by
          have hexp : -(s.re * t) + x₀ * t = (-(s.re - x₀)) * t := by
            rw [neg_sub, sub_mul, sub_eq_add_neg, add_comm]
          rw [hexp]

/-- **Integration rule**: if the Laplace integral of `f` converges at a real `x₀ > 0`, then
`𝓛 [∫₀^t f] (s) = 𝓛 f (s) / s` for `re s > x₀`. GAPS 4.9, Synopsis 4.9(a); Doetsch, Theorem 8.1,
p. 37. -/
theorem LaplaceConvergent.laplace_primitive_of_lt (hx₀ : 0 < x₀)
    (hf : LaplaceConvergent f x₀) {s : ℂ} (hs : x₀ < s.re) :
    laplace (fun t ↦ ∫ τ in (0 : ℝ)..t, f τ) s = s⁻¹ • laplace f s := by
  set Φ : ℝ → E := fun t ↦ ∫ τ in (0 : ℝ)..t, f τ
  have hI := hf.laplaceIntegrable_primitive_of_lt hx₀ hs
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    exact lt_asymm hx₀ hs
  have hre : (x₀ : ℂ).re < s.re := by simpa using hs
  have hb : Tendsto (fun T : ℝ ↦ cexp (-(s * T)) • Φ T) atTop (𝓝 0) := by
    have hpos : 0 < (s - (x₀ : ℂ)).re := by simpa [sub_re] using sub_pos.mpr hre
    have hsmul := ((tendsto_cexp_neg_mul_atTop hpos).smul
      (hf.tendsto_cexp_smul_primitive hx₀))
    simp only [zero_smul] at hsmul
    refine hsmul.congr fun T ↦ ?_
    rw [smul_smul, ← Complex.exp_add]
    have hexp : -((s - (x₀ : ℂ)) * T) + -((x₀ : ℂ) * T) = -(s * T) := by
      rw [sub_mul, neg_sub, sub_eq_add_neg, add_comm ((x₀ : ℂ) * T), add_assoc,
        add_neg_cancel, add_zero]
    rw [hexp]
  have hsub : Tendsto (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, cexp (-(s * t)) • f t) -
      cexp (-(s * T)) • Φ T) atTop (𝓝 (laplace f s)) := by
    simpa using (hf.of_re_lt hre).tendsto.sub hb
  have hlim : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, cexp (-(s * t)) • Φ t) atTop
      (𝓝 (s⁻¹ • laplace f s)) := by
    refine (hsub.const_smul s⁻¹).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with T hT
    rw [inv_smul_eq_iff₀ hs0]
    have key := intervalIntegral_cexp_smul_eq hT
      (intervalIntegrable_of_locallyIntegrableOn hf.locallyIntegrableOn hT) s
    rw [key, add_sub_cancel_left]
  exact HasLaplace.laplace_eq ⟨hI.locallyIntegrableOn, hlim⟩

end Primitive

/-- **Initial values in the differentiation rule**: let `g 0, …, g n` with `g k` absolutely
continuous on every `[δ, T]`, `0 < δ`, `g k' = g (k + 1)` a.e. on `(0, ∞)` for `k < n`, and the
Laplace integral of `g n` convergent at a real `x₀ > 0`. Then the limits `g k (0+)` exist for
`k < n`. Local absolute continuity is Doetsch's generalized derivative of Theorem 9.2.
GAPS 4.9, Synopsis 4.9(b); Doetsch, Theorems 9.1–9.3, pp. 40–43. -/
theorem exists_tendsto_nhdsGT_zero_of_hasDerivAt {n : ℕ} {g : ℕ → ℝ → E} {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hac : ∀ k < n, ∀ δ T : ℝ, 0 < δ → AbsolutelyContinuousOnInterval (g k) δ T)
    (hd : ∀ k < n, ∀ᵐ t ∂(volume.restrict (Ioi 0)), HasDerivAt (g k) (g (k + 1) t) t)
    (hn : LaplaceConvergent (g n) x₀) :
    ∀ k < n, ∃ c : E, Tendsto (g k) (𝓝[>] 0) (𝓝 c) := by
  -- BLOCKED: needs the fundamental theorem of calculus for `E`-valued absolutely continuous
  -- functions on each `[δ, T]`; Mathlib's `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`
  -- is real-valued and TauCeti's `integral_deriv_eq_sub_of_finiteDimensional` needs finite
  -- dimension.
  sorry

/-- **Convergence in the differentiation rule**: under the hypotheses of
`exists_tendsto_nhdsGT_zero_of_hasDerivAt`, the Laplace integral of `g 0` converges at `x₀`.
GAPS 4.9, Synopsis 4.9(b); Doetsch, Theorems 9.1–9.3, pp. 40–43. -/
theorem laplaceConvergent_zero_of_hasDerivAt {n : ℕ} {g : ℕ → ℝ → E} {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hac : ∀ k < n, ∀ δ T : ℝ, 0 < δ → AbsolutelyContinuousOnInterval (g k) δ T)
    (hd : ∀ k < n, ∀ᵐ t ∂(volume.restrict (Ioi 0)), HasDerivAt (g k) (g (k + 1) t) t)
    (hn : LaplaceConvergent (g n) x₀) :
    LaplaceConvergent (g 0) x₀ := by
  -- BLOCKED: as for `exists_tendsto_nhdsGT_zero_of_hasDerivAt`; then `g k = c k + ∫₀^t g (k+1)`
  -- and `LaplaceConvergent.hasLaplace_primitive` give convergence step by step.
  sorry

/-- **Differentiation rule**: under the hypotheses of
`exists_tendsto_nhdsGT_zero_of_hasDerivAt`, with `c k = g k (0+)` for `k < n`,
`𝓛 (g n) (s) = s^n 𝓛 (g 0) (s) - ∑_{k<n} s^{n-1-k} c k` at `s = x₀` and for `re s > x₀`.
GAPS 4.9, Synopsis 4.9(b); Doetsch, Theorems 9.1–9.3, pp. 40–43. -/
theorem laplace_eq_pow_smul_sub_sum_of_hasDerivAt {n : ℕ} {g : ℕ → ℝ → E} {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hac : ∀ k < n, ∀ δ T : ℝ, 0 < δ → AbsolutelyContinuousOnInterval (g k) δ T)
    (hd : ∀ k < n, ∀ᵐ t ∂(volume.restrict (Ioi 0)), HasDerivAt (g k) (g (k + 1) t) t)
    (hn : LaplaceConvergent (g n) x₀)
    {c : ℕ → E} (hc : ∀ k < n, Tendsto (g k) (𝓝[>] 0) (𝓝 (c k))) {s : ℂ}
    (hs : s = x₀ ∨ x₀ < s.re) :
    laplace (g n) s = s ^ n • laplace (g 0) s - ∑ k ∈ Finset.range n, s ^ (n - 1 - k) • c k := by
  -- BLOCKED: as for `laplaceConvergent_zero_of_hasDerivAt`, followed by the integration rule
  -- `LaplaceConvergent.laplace_primitive_of_lt` applied `n` times.
  sorry

end SFIT.Laplace
