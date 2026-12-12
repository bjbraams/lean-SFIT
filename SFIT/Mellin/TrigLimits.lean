/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Mellin.OscillatoryLimits
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.LeftRightNhds
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral
import TauCeti.Analysis.MellinTransform

/-!
# Sine Mellin limits

The improper integral `∫₀^∞ x^{s-1} sin x dx` extends to the larger strip `-1 < Re s < 1`.
Integration by parts reduces negative real parts to the cosine integral. On the imaginary
axis a limiting argument covers `s ≠ 0`, and the Dirichlet integral gives the value at zero.
GAPS 6.12, Synopsis 6.12.

* `tendsto_integral_cpow_mul_sin`: for `-1 < Re s < 1`, the value is
  `π / (2 Γ(1-s) cos(π s / 2))`.
-/

public section

open Set MeasureTheory Complex Filter Topology intervalIntegral
open scoped Nat

namespace SFIT.Mellin

/-- GAPS and Synopsis 6.12. `cos(π s / 2) ≠ 0` for `-1 < Re s < 1`. -/
lemma cos_pi_mul_div_two_ne_zero {s : ℂ} (hs₀ : -1 < s.re) (hs₁ : s.re < 1) :
    Complex.cos (Real.pi * s / 2) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp h
  have hs' : s = 2 * (k : ℂ) + 1 := by
    have hπ : (↑Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    apply mul_left_cancel₀ hπ
    have hmul : (↑Real.pi * s / 2) * 2 = ↑Real.pi * s := by ring
    rw [← hmul, hk]
    ring
  have hre : s.re = 2 * (k : ℝ) + 1 := by
    have hkC : (k : ℂ) = ↑(k : ℝ) := by norm_cast
    have h2c : (2 : ℂ) = ↑(2 : ℝ) := by norm_cast
    have h1c : (1 : ℂ) = ↑(1 : ℝ) := by norm_cast
    rw [hs', hkC, h2c, h1c, ← ofReal_mul, ← ofReal_add, ofReal_re]
  have habs : 1 ≤ |s.re| := by
    rw [hre]
    rcases le_or_gt (0 : ℤ) k with hk0 | hk0
    · have hkR : (0 : ℝ) ≤ k := by exact_mod_cast hk0
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hk1 : k ≤ -1 := by omega
      have hkR : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
      rw [abs_of_nonpos (by linarith)]
      linarith
  exact (not_lt_of_ge habs) (abs_lt.mpr ⟨hs₀, hs₁⟩)

/-- GAPS and Synopsis 6.12. `sin(π s / 2) ≠ 0` for `-1 < Re s < 1` and `s ≠ 0`. -/
lemma sin_pi_mul_div_two_ne_zero {s : ℂ} (hs₀ : -1 < s.re) (hs₁ : s.re < 1) (hs : s ≠ 0) :
    Complex.sin (Real.pi * s / 2) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h
  have hs' : s = 2 * (k : ℂ) := by
    have hπ : (↑Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    apply mul_left_cancel₀ hπ
    have hmul : (↑Real.pi * s / 2) * 2 = ↑Real.pi * s := by ring
    rw [← hmul, hk]
    ring
  have hre : s.re = 2 * (k : ℝ) := by
    have hkC : (k : ℂ) = ↑(k : ℝ) := by norm_cast
    have h2c : (2 : ℂ) = ↑(2 : ℝ) := by norm_cast
    rw [hs', hkC, h2c, ← ofReal_mul, ofReal_re]
  have hlt : |s.re| < 1 := abs_lt.mpr ⟨hs₀, hs₁⟩
  rw [hre, abs_mul, abs_two] at hlt
  have hk0 : k = 0 := by
    by_contra hk1
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hk1
    have hmul : |(k : ℝ)| * 2 < 1 := by
      rw [mul_comm]
      exact hlt
    have : |(k : ℝ)| < 1 / 2 :=
      (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr hmul
    linarith
  exact hs (by simp [hs', hk0])

/-- GAPS and Synopsis 6.12. Reflection form of `Γ(s) sin(π s / 2)` on the strip, for `s ≠ 0`. -/
lemma gamma_mul_sin_eq_pi_div {s : ℂ} (hs₀ : -1 < s.re) (hs₁ : s.re < 1) (hs : s ≠ 0) :
    Gamma s * Complex.sin (Real.pi * s / 2) =
      Real.pi / (2 * Gamma (1 - s) * Complex.cos (Real.pi * s / 2)) := by
  have hcos := cos_pi_mul_div_two_ne_zero hs₀ hs₁
  have hsin := sin_pi_mul_div_two_ne_zero hs₀ hs₁ hs
  have hΓ1 : Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero fun m hsm => by
    have hre : (1 - s).re = -↑m := by rw [hsm, neg_re, ← ofReal_natCast, ofReal_re]
    rw [sub_re, one_re] at hre
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith [hs₁, hm]
  have htwo : Complex.sin (↑Real.pi * s) =
      2 * Complex.sin (Real.pi * s / 2) * Complex.cos (Real.pi * s / 2) := by
    rw [← Complex.sin_two_mul]
    congr 1
    ring
  have hsinπ : Complex.sin (↑Real.pi * s) ≠ 0 := by
    rw [htwo]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hsin) hcos
  have href := Complex.Gamma_mul_Gamma_one_sub s
  have hcancel : ↑Real.pi * Complex.sin (Real.pi * s / 2) /
      (2 * Complex.sin (Real.pi * s / 2) * Complex.cos (Real.pi * s / 2)) =
      ↑Real.pi / (2 * Complex.cos (Real.pi * s / 2)) := by
    have hord : 2 * Complex.sin (Real.pi * s / 2) * Complex.cos (Real.pi * s / 2) =
        (2 * Complex.cos (Real.pi * s / 2)) * Complex.sin (Real.pi * s / 2) := by ring
    rw [hord, div_eq_mul_inv, mul_inv_rev]
    set z := Complex.sin (Real.pi * s / 2)
    set w := 2 * Complex.cos (Real.pi * s / 2)
    have hassoc : ↑Real.pi * z * (z⁻¹ * w⁻¹) = ↑Real.pi * (z * z⁻¹) * w⁻¹ := by
      rw [← mul_assoc, mul_assoc ↑Real.pi z z⁻¹]
    rw [hassoc, mul_inv_cancel₀ hsin, mul_one, ← div_eq_mul_inv]
  have hback : ↑Real.pi / (2 * Gamma (1 - s) * Complex.cos (Real.pi * s / 2)) *
      Gamma (1 - s) = ↑Real.pi / (2 * Complex.cos (Real.pi * s / 2)) := by
    have hden : 2 * Gamma (1 - s) * Complex.cos (Real.pi * s / 2) =
        (2 * Complex.cos (Real.pi * s / 2)) * Gamma (1 - s) := by ring
    rw [hden, div_mul_eq_mul_div, div_eq_mul_inv, mul_inv_rev]
    set g := Gamma (1 - s)
    set w := 2 * Complex.cos (Real.pi * s / 2)
    have hassoc : ↑Real.pi * g * (g⁻¹ * w⁻¹) = ↑Real.pi * (g * g⁻¹) * w⁻¹ := by
      rw [← mul_assoc, mul_assoc ↑Real.pi g g⁻¹]
    rw [hassoc, mul_inv_cancel₀ hΓ1, mul_one, ← div_eq_mul_inv]
  apply mul_right_cancel₀ hΓ1
  calc
    Gamma s * Complex.sin (Real.pi * s / 2) * Gamma (1 - s)
        = Gamma s * Gamma (1 - s) * Complex.sin (Real.pi * s / 2) := by ring
    _ = ↑Real.pi / Complex.sin (↑Real.pi * s) * Complex.sin (Real.pi * s / 2) := by rw [href]
    _ = ↑Real.pi * Complex.sin (Real.pi * s / 2) / Complex.sin (↑Real.pi * s) := by ring
    _ = ↑Real.pi * Complex.sin (Real.pi * s / 2) /
          (2 * Complex.sin (Real.pi * s / 2) * Complex.cos (Real.pi * s / 2)) := by rw [htwo]
    _ = ↑Real.pi / (2 * Complex.cos (Real.pi * s / 2)) := hcancel
    _ = Real.pi / (2 * Gamma (1 - s) * Complex.cos (Real.pi * s / 2)) * Gamma (1 - s) :=
          hback.symm

/-- GAPS and Synopsis 6.12. `x^p → 0` as `x → 0⁺` when `p > 0`. -/
lemma tendsto_rpow_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ => x ^ p) (𝓝[>] 0) (𝓝 0) := by
  refine (Real.tendsto_exp_atBot.comp
    (Real.tendsto_log_nhdsGT_zero.const_mul_atBot hp)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Function.comp_apply, Real.rpow_def_of_pos hx, mul_comm]

/-- GAPS and Synopsis 6.12. `x^s sin x → 0` as `x → 0⁺` when `-1 < Re s`. -/
lemma tendsto_cpow_mul_sin_zero {s : ℂ} (hs : -1 < s.re) :
    Tendsto (fun a : ℝ => (a : ℂ) ^ s * (Real.sin a : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_rpow_nhdsGT_zero (by linarith : 0 < s.re + 1))
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ha, norm_real, Real.norm_eq_abs]
  have hsin : |Real.sin a| ≤ a :=
    le_of_le_of_eq (Real.abs_sin_le_abs (x := a)) (abs_of_nonneg ha.le)
  have hmul := mul_le_mul_of_nonneg_left hsin (Real.rpow_nonneg ha.le s.re)
  rw [← Real.rpow_add_one ha.ne' s.re] at hmul
  exact hmul

/-- GAPS and Synopsis 6.12. `x^s sin x → 0` as `x → ∞` when `Re s < 0`. -/
lemma tendsto_cpow_mul_sin_atTop {s : ℂ} (hs : s.re < 0) :
    Tendsto (fun R : ℝ => (R : ℂ) ^ s * (Real.sin R : ℂ)) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_rpow_neg_atTop (neg_pos.mpr hs)).congr fun _ => by rw [neg_neg])
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hR, norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hR.le _) (Real.abs_sin_le_one R)

/-- GAPS and Synopsis 6.12. `x^{s-1} sin x` is interval integrable on `[0, R]` for `-1 < Re s`. -/
lemma intervalIntegrable_cpow_mul_sin {s : ℂ} (hs : -1 < s.re) {R : ℝ} (hR : 0 ≤ R) :
    IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (s - 1) * Real.sin x) volume 0 R := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
  have hmeas : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (s - 1) * Real.sin x)
      (volume.restrict (Ioc 0 R)) :=
    ContinuousOn.aestronglyMeasurable (fun x hx =>
      ((continuousAt_ofReal_cpow_const x (s - 1) (Or.inr hx.1.ne')).mul
        ((continuous_ofReal.comp Real.continuous_sin).continuousAt)).continuousWithinAt)
      measurableSet_Ioc
  rw [IntegrableOn, ← integrable_norm_iff hmeas]
  have hrpow := (intervalIntegrable_rpow' hs (a := 0) (b := R)).1
  unfold IntegrableOn at hrpow
  refine Integrable.mono' hrpow hmeas.norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx.1, norm_real, Real.norm_eq_abs]
  have hrexp : (s - 1).re = s.re - 1 := by rw [sub_re, one_re]
  rw [hrexp]
  have hsin : |Real.sin x| ≤ x :=
    le_of_le_of_eq (Real.abs_sin_le_abs (x := x)) (abs_of_nonneg hx.1.le)
  have hmul : x ^ (s.re - 1) * |Real.sin x| ≤ x ^ (s.re - 1) * x :=
    mul_le_mul_of_nonneg_left hsin (Real.rpow_nonneg hx.1.le (s.re - 1))
  rw [← Real.rpow_add_one hx.1.ne' (s.re - 1)] at hmul
  have hadd : s.re - 1 + 1 = s.re := by ring
  rwa [hadd] at hmul

/-- GAPS and Synopsis 6.12. `x^s cos x` is interval integrable on `[0, R]` for `-1 < Re s`. -/
lemma intervalIntegrable_cpow_mul_cos {s : ℂ} (hs : -1 < s.re) {R : ℝ} (hR : 0 ≤ R) :
    IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ s * Real.cos x) volume 0 R := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
  have hmeas : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ s * Real.cos x)
      (volume.restrict (Ioc 0 R)) :=
    ContinuousOn.aestronglyMeasurable (fun x hx =>
      ((continuousAt_ofReal_cpow_const x s (Or.inr hx.1.ne')).mul
        ((continuous_ofReal.comp Real.continuous_cos).continuousAt)).continuousWithinAt)
      measurableSet_Ioc
  rw [IntegrableOn, ← integrable_norm_iff hmeas]
  have hrpow := (intervalIntegrable_rpow' hs (a := 0) (b := R)).1
  unfold IntegrableOn at hrpow
  refine Integrable.mono' hrpow hmeas.norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx.1, norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hx.1.le _) (Real.abs_cos_le_one x)

/-- GAPS and Synopsis 6.12. The integral from `0` to `a` vanishes as `a → 0⁺`. -/
lemma tendsto_intervalIntegral_nhdsGT_zero {f : ℝ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : IntervalIntegrable f volume 0 R) :
    Tendsto (fun a : ℝ => ∫ x in (0 : ℝ)..a, f x) (𝓝[>] 0) (𝓝 0) := by
  have hint : IntegrableOn f (uIcc 0 R) := by
    rw [uIcc_of_le hR.le]
    exact hf.1.congr_set_ae Ioc_ae_eq_Icc.symm
  have htend := (continuousOn_primitive_interval hint (0 : ℝ) left_mem_uIcc).tendsto
  rw [integral_same, Set.uIcc_of_le hR.le, nhdsWithin_Icc_eq_nhdsGE hR] at htend
  exact htend.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)

/-- GAPS and Synopsis 6.12. Moving the lower endpoint to `0` does not change the integral. -/
lemma tendsto_intervalIntegral_left_nhdsGT {f : ℝ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : IntervalIntegrable f volume 0 R) :
    Tendsto (fun a : ℝ => ∫ x in a..R, f x) (𝓝[>] 0)
      (𝓝 (∫ x in (0 : ℝ)..R, f x)) := by
  have hlow := tendsto_intervalIntegral_nhdsGT_zero hR hf
  have heq : (fun a : ℝ => (∫ x in (0 : ℝ)..R, f x) - ∫ x in (0 : ℝ)..a, f x) =ᶠ[𝓝[>] (0 : ℝ)]
      fun a : ℝ => ∫ x in a..R, f x := by
    filter_upwards [Ioo_mem_nhdsGT hR] with a ha
    have hsub : uIcc a R ⊆ uIcc 0 R := by
      rw [Set.uIcc_of_le ha.2.le, Set.uIcc_of_le hR.le]
      exact Icc_subset_Icc_left ha.1.le
    have hsub0 : uIcc 0 a ⊆ uIcc 0 R := by
      rw [Set.uIcc_of_le ha.1.le, Set.uIcc_of_le hR.le]
      exact Icc_subset_Icc_right ha.2.le
    have hadd := integral_add_adjacent_intervals (hf.mono_set hsub0) (hf.mono_set hsub)
    refine Eq.symm ?_
    rw [eq_sub_iff_add_eq, add_comm]
    exact hadd
  have hconst : Tendsto (fun _ : ℝ => ∫ x in (0 : ℝ)..R, f x) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in (0 : ℝ)..R, f x)) := tendsto_const_nhds
  have hdiff := hconst.sub hlow
  rw [sub_zero] at hdiff
  exact hdiff.congr' heq

/-- GAPS and Synopsis 6.12. Integration by parts for `x^{s-1} sin x` on an interval in `(0, ∞)`. -/
lemma integral_cpow_mul_sin_parts {s : ℂ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hs : s ≠ 0) :
    ∫ x in a..b, (x : ℂ) ^ (s - 1) * Real.sin x =
      (b : ℂ) ^ s / s * Real.sin b - (a : ℂ) ^ s / s * Real.sin a -
        ∫ x in a..b, (x : ℂ) ^ s / s * Real.cos x := by
  have h0 (x : ℝ) (hx : x ∈ uIcc a b) : x ≠ 0 := by
    rw [uIcc_of_le hab] at hx
    exact (ha.trans_le (mem_Icc.mp hx).1).ne'
  have hu : ∀ x ∈ uIcc a b, HasDerivAt (fun y : ℝ => (Real.sin y : ℂ)) (Real.cos x : ℂ) x :=
    fun x _ => (Real.hasDerivAt_sin x).ofReal_comp
  have hv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun y : ℝ => (y : ℂ) ^ s / s) ((x : ℂ) ^ (s - 1)) x := by
    intro x hx
    have hd := (hasDerivAt_ofReal_cpow_const (h0 x hx) hs).div_const s
    rw [mul_div_cancel_left₀ _ hs] at hd
    exact hd
  have hu' : IntervalIntegrable (fun y : ℝ => (Real.cos y : ℂ)) volume a b :=
    (continuous_ofReal.comp Real.continuous_cos).intervalIntegrable a b
  have hv' : IntervalIntegrable (fun y : ℝ => (y : ℂ) ^ (s - 1)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    intro y hy
    exact (continuousAt_ofReal_cpow_const y (s - 1) (Or.inr (h0 y hy))).continuousWithinAt
  have hmul := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hcomm : (∫ x in a..b, (x : ℂ) ^ (s - 1) * Real.sin x) =
      ∫ x in a..b, (Real.sin x : ℂ) * (x : ℂ) ^ (s - 1) :=
    integral_congr fun x _ => mul_comm _ _
  have hb : (Real.sin b : ℂ) * ((b : ℂ) ^ s / s) = (b : ℂ) ^ s / s * Real.sin b := by ring
  have ha' : (Real.sin a : ℂ) * ((a : ℂ) ^ s / s) = (a : ℂ) ^ s / s * Real.sin a := by ring
  have hi : ∫ x in a..b, (Real.cos x : ℂ) * ((x : ℂ) ^ s / s) =
      ∫ x in a..b, (x : ℂ) ^ s / s * Real.cos x :=
    integral_congr fun x _ => mul_comm _ _
  rw [hcomm, hmul, hb, ha', hi]

/-- GAPS entry 6.12. The integrated form of `x^{s-1} sin x` on `[0, R]`, for `-1 < Re s < 0`.
Synopsis 6.12. -/
lemma integral_cpow_mul_sin_eq_parts {s : ℂ} (hs₀ : -1 < s.re) (hs₁ : s.re < 0) {R : ℝ}
    (hR : 0 < R) :
    ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * Real.sin x =
      ((R : ℂ) ^ s * Real.sin R) / s -
        (∫ x in (0 : ℝ)..R, (x : ℂ) ^ s * Real.cos x) / s := by
  have hs : s ≠ 0 := by
    intro h
    rw [h, zero_re] at hs₁
    exact lt_irrefl _ hs₁
  have hsinI := intervalIntegrable_cpow_mul_sin hs₀ hR.le
  have hcosI := intervalIntegrable_cpow_mul_cos hs₀ hR.le
  have hleft := tendsto_intervalIntegral_left_nhdsGT hR hsinI
  have hcosL := tendsto_intervalIntegral_left_nhdsGT hR hcosI
  have hbd := tendsto_cpow_mul_sin_zero hs₀
  have hright : Tendsto (fun a : ℝ =>
      (((R : ℂ) ^ s * Real.sin R) - ((a : ℂ) ^ s * Real.sin a)) / s -
        (∫ x in a..R, (x : ℂ) ^ s * Real.cos x) / s) (𝓝[>] 0)
      (𝓝 (((R : ℂ) ^ s * Real.sin R) / s -
        (∫ x in (0 : ℝ)..R, (x : ℂ) ^ s * Real.cos x) / s)) := by
    have hconst : Tendsto (fun _ : ℝ => (R : ℂ) ^ s * (Real.sin R : ℂ)) (𝓝[>] 0)
        (𝓝 ((R : ℂ) ^ s * (Real.sin R : ℂ))) := tendsto_const_nhds
    have hsub := (hconst.sub hbd).div_const s
    rw [sub_zero] at hsub
    exact hsub.sub (hcosL.div_const s)
  have heq : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      (∫ x in a..R, (x : ℂ) ^ (s - 1) * Real.sin x) =
        (((R : ℂ) ^ s * Real.sin R) - ((a : ℂ) ^ s * Real.sin a)) / s -
          (∫ x in a..R, (x : ℂ) ^ s * Real.cos x) / s := by
    filter_upwards [Ioo_mem_nhdsGT hR] with a ha
    have hparts := integral_cpow_mul_sin_parts ha.1 ha.2.le hs
    have hpull : ∫ x in a..R, (x : ℂ) ^ s / s * Real.cos x =
        (∫ x in a..R, (x : ℂ) ^ s * Real.cos x) / s := by
      rw [← intervalIntegral.integral_div]
      refine integral_congr fun x _ => ?_
      ring
    have hfac : (R : ℂ) ^ s / s * Real.sin R - (a : ℂ) ^ s / s * Real.sin a =
        (((R : ℂ) ^ s * Real.sin R) - ((a : ℂ) ^ s * Real.sin a)) / s := by ring
    rw [hparts, hpull, hfac]
  exact tendsto_nhds_unique (hleft.congr' heq) hright

/-- GAPS and Synopsis 6.12. The sine integral for `-1 < Re s < 0`, before reflection. -/
lemma tendsto_integral_cpow_mul_sin_of_re_neg {s : ℂ} (hs₀ : -1 < s.re) (hs₁ : s.re < 0) :
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * Real.sin x) atTop
      (𝓝 (Gamma s * Complex.sin (Real.pi * s / 2))) := by
  have hs : s ≠ 0 := by
    intro h
    rw [h, zero_re] at hs₁
    exact lt_irrefl _ hs₁
  have hre1₀ : 0 < (s + 1).re := by rw [add_re, one_re]; linarith
  have hre1₁ : (s + 1).re < 1 := by rw [add_re, one_re]; linarith
  have hcos := (tendsto_integral_cpow_mul_cos hre1₀ hre1₁).congr fun R =>
    integral_congr fun _ _ => by rw [add_sub_cancel_right]
  have hsub := (tendsto_cpow_mul_sin_atTop hs₁).div_const s |>.sub (hcos.div_const s)
  rw [zero_div] at hsub
  have hval : 0 - Gamma (s + 1) * Complex.cos (Real.pi * (s + 1) / 2) / s =
      Gamma s * Complex.sin (Real.pi * s / 2) := by
    rw [zero_sub]
    have harg : ↑Real.pi * (s + 1) / 2 = ↑Real.pi * s / 2 + ↑Real.pi / 2 := by ring
    have hsign : -(Gamma (s + 1) * -Complex.sin (Real.pi * s / 2) / s) =
        Gamma (s + 1) * Complex.sin (Real.pi * s / 2) / s := by ring
    rw [harg, cos_add_pi_div_two, hsign, Gamma_add_one s hs]
    have hassoc : s * Gamma s * Complex.sin (Real.pi * s / 2) =
        s * (Gamma s * Complex.sin (Real.pi * s / 2)) := by ring
    rw [hassoc, mul_div_cancel_left₀ _ hs]
  rw [hval] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (integral_cpow_mul_sin_eq_parts hs₀ hs₁ hR).symm

/-- GAPS and Synopsis 6.12. `x^{s-1} sin x` as a difference of exponentials on `[0, R]`. -/
lemma integral_cpow_mul_sin_eq_cexp {s : ℂ} (hs₀ : 0 < s.re) {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * Real.sin x =
      ((∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp ((-I) * x)) -
        (∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp (I * x))) * (I / 2) := by
  have hint := intervalIntegrable_cpow_mul_cexp_I hs₀ (Or.inl rfl) hR
  have hint' := intervalIntegrable_cpow_mul_cexp_I hs₀ (Or.inr rfl) hR
  rw [← intervalIntegral.integral_sub hint' hint, ← intervalIntegral.integral_mul_const]
  refine integral_congr fun x _ => ?_
  rw [ofReal_sin, Complex.sin]
  have h1 : -(x : ℂ) * I = (-I) * (x : ℂ) := by ring
  have h2 : (x : ℂ) * I = I * (x : ℂ) := by ring
  rw [h1, h2, div_eq_mul_inv,
    mul_assoc (cexp ((-I) * (x : ℂ)) - cexp (I * (x : ℂ))) I,
    ← div_eq_mul_inv, ← mul_assoc, mul_sub]

/-- GAPS and Synopsis 6.12. `Γ(s) sin(π s / 2)` as a difference of exponential values. -/
lemma gamma_mul_sin_eq_cexp (s : ℂ) :
    Gamma s * Complex.sin (Real.pi * s / 2) =
      (cexp (-I * Real.pi * s / 2) * Gamma s -
        cexp (I * Real.pi * s / 2) * Gamma s) * (I / 2) := by
  rw [Complex.sin]
  have hφ : -(Real.pi * s / 2) * I = -I * Real.pi * s / 2 := by ring
  have hψ : (Real.pi * s / 2) * I = I * Real.pi * s / 2 := by ring
  rw [hφ, hψ, div_eq_mul_inv,
    mul_assoc (cexp (-I * ↑Real.pi * s / 2) - cexp (I * ↑Real.pi * s / 2)) I,
    ← div_eq_mul_inv, ← mul_assoc, mul_sub, mul_comm (Gamma s), mul_comm (Gamma s)]

/-- GAPS and Synopsis 6.12. Distance from the partial sine integral to `Γ(s) sin(π s / 2)`. -/
lemma norm_integral_cpow_mul_sin_sub_le {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1)
    {R : ℝ} (hR : 0 < R) :
    ‖(∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * Real.sin x) -
        Gamma s * Complex.sin (Real.pi * s / 2)‖ ≤
      R ^ (s.re - 1) * (1 + ‖s - 1‖ / (1 - s.re)) := by
  have hI := norm_integral_cpow_mul_cexp_sub_le hs₀ hs₁ (Or.inl rfl) hR
  have hJ := norm_integral_cpow_mul_cexp_sub_le hs₀ hs₁ (Or.inr rfl) hR
  rw [cpow_neg_I_neg] at hI
  rw [neg_neg, cpow_I_neg] at hJ
  set J := ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp ((-I) * x)
  set Iint := ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * cexp (I * x)
  set LJ := cexp (-I * Real.pi * s / 2) * Gamma s
  set LI := cexp (I * Real.pi * s / 2) * Gamma s
  set K := R ^ (s.re - 1) * (1 + ‖s - 1‖ / (1 - s.re))
  rw [integral_cpow_mul_sin_eq_cexp hs₀ hR.le, gamma_mul_sin_eq_cexp]
  have hfac : (J - Iint) * (I / 2) - (LJ - LI) * (I / 2) =
      ((J - LJ) - (Iint - LI)) * (I / 2) := by
    rw [← sub_mul]
    congr 1
    ring
  rw [hfac, norm_mul]
  have hcast : (2 : ℂ) = ↑(2 : ℝ) := by norm_cast
  have hn : ‖I / 2‖ = 1 / 2 := by
    rw [norm_div, norm_I, hcast, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hn]
  refine le_trans (mul_le_mul_of_nonneg_right (norm_sub_le (J - LJ) (Iint - LI))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)) ?_
  have hsum := add_le_add hJ hI
  have hmul := mul_le_mul_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have htwo : (K + K) * (1 / 2) = K := by ring
  rwa [htwo] at hmul

/-- GAPS and Synopsis 6.12. The sine integral for `0 < Re s < 1`, before reflection. -/
lemma tendsto_integral_cpow_mul_sin_of_re_pos {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * Real.sin x) atTop
      (𝓝 (Gamma s * Complex.sin (Real.pi * s / 2))) := by
  refine tendsto_of_norm_sub_le_rpow_mul (sub_neg.mpr hs₁)
    (C := 1 + ‖s - 1‖ / (1 - s.re)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact norm_integral_cpow_mul_sin_sub_le hs₀ hs₁ hR

/-- GAPS entry 6.12. Partial sine integrals are continuous in the exponent down to `Re s = 0`.
Synopsis 6.12. -/
lemma tendsto_integral_cpow_mul_sin_param {s : ℂ} (hre : s.re = 0) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun σ : ℝ => ∫ x in (0 : ℝ)..R, (x : ℂ) ^ ((s + ↑σ) - 1) * Real.sin x)
      (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * Real.sin x)) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ => max R 1) (l := 𝓝[>] (0 : ℝ)) ?meas ?bound intervalIntegrable_const ?lim
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with σ _
    rw [uIoc_of_le hR.le]
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    intro x hx
    exact ((continuousAt_ofReal_cpow_const x (s + σ - 1) (Or.inr hx.1.ne')).mul
      ((continuous_ofReal.comp Real.continuous_sin).continuousAt)).continuousWithinAt
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with σ hσ
    refine ae_of_all _ fun x hx => ?_
    rw [uIoc_of_le hR.le] at hx
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx.1, norm_real, Real.norm_eq_abs]
    have hreσ : (s + ↑σ - 1).re = σ - 1 := by
      rw [sub_re, add_re, ofReal_re, hre, zero_add, one_re]
    rw [hreσ]
    have hsin : |Real.sin x| ≤ x :=
      le_of_le_of_eq (Real.abs_sin_le_abs (x := x)) (abs_of_nonneg hx.1.le)
    have hmul : x ^ (σ - 1) * |Real.sin x| ≤ x ^ (σ - 1) * x :=
      mul_le_mul_of_nonneg_left hsin (Real.rpow_nonneg hx.1.le (σ - 1))
    rw [← Real.rpow_add_one hx.1.ne' (σ - 1)] at hmul
    have hadd : σ - 1 + 1 = σ := by ring
    rw [hadd] at hmul
    refine le_trans hmul ?_
    by_cases hx1 : x ≤ 1
    · exact (Real.rpow_le_one hx.1.le hx1 hσ.1.le).trans (le_max_right _ _)
    · have hx1' : 1 ≤ x := le_of_not_ge hx1
      have hσ1 : σ ≤ 1 := le_of_lt (hσ.2.trans (by norm_num : (1 / 2 : ℝ) < 1))
      have hle := Real.rpow_le_rpow_of_exponent_le hx1' hσ1
      rw [Real.rpow_one] at hle
      exact hle.trans (hx.2.trans (le_max_left _ _))
  · refine ae_of_all _ fun x hx => ?_
    rw [uIoc_of_le hR.le] at hx
    have harg : Tendsto (fun σ : ℝ => s + ↑σ - 1) (𝓝[>] 0) (𝓝 (s + 0 - 1)) :=
      ((tendsto_nhdsWithin_of_tendsto_nhds (continuous_ofReal.tendsto (0 : ℝ))).const_add
        s).sub_const 1
    rw [add_zero] at harg
    have hpow := (tendsto_const_nhds (x := (x : ℂ))).cpow harg
      (mem_slitPlane_iff.mpr (Or.inl (by rw [ofReal_re]; exact hx.1)))
    exact hpow.mul_const _

/-- GAPS entry 6.12. `Γ(s) sin(π s / 2)` is continuous from the right on the line `Re s = 0`.
Synopsis 6.12. -/
lemma tendsto_gamma_mul_sin_param {s : ℂ} (hre : s.re = 0) (hs : s ≠ 0) :
    Tendsto (fun σ : ℝ => Gamma (s + ↑σ) * Complex.sin (Real.pi * (s + ↑σ) / 2)) (𝓝[>] 0)
      (𝓝 (Gamma s * Complex.sin (Real.pi * s / 2))) := by
  have hΓ : ContinuousAt Gamma s := (differentiableAt_Gamma s fun m hsm => by
    have hre' : s.re = -(m : ℝ) := by rw [hsm, neg_re, ← ofReal_natCast, ofReal_re]
    rw [hre] at hre'
    have hm : (m : ℝ) = 0 := by linarith
    have hm0 : m = 0 := Nat.cast_eq_zero.mp hm
    rw [hm0, Nat.cast_zero, neg_zero] at hsm
    exact hs hsm).continuousAt
  have hparam : Tendsto (fun σ : ℝ => s + ↑σ) (𝓝[>] 0) (𝓝 (s + 0)) :=
    tendsto_const_nhds.add
      (tendsto_nhdsWithin_of_tendsto_nhds (continuous_ofReal.tendsto (0 : ℝ)))
  rw [add_zero] at hparam
  have harg := (hparam.mul_const (↑Real.pi)).div_const 2
  have hcomm : s * ↑Real.pi / 2 = ↑Real.pi * s / 2 := by ring
  rw [hcomm] at harg
  have hsin := (continuous_sin.continuousAt (x := ↑Real.pi * s / 2)).tendsto.comp harg
  have hswap : ∀ σ : ℝ, Complex.sin (↑Real.pi * (s + ↑σ) / 2) =
      Complex.sin ((s + ↑σ) * ↑Real.pi / 2) := fun σ => by
    congr 1
    ring
  exact ((hΓ.tendsto.comp hparam).mul hsin).congr fun σ => by
    rw [Function.comp_apply, Function.comp_apply, hswap]

/-- GAPS entry 6.12. On `Re s = 0`, `s ≠ 0`, the partial sine integral is within `C R^{-1/2}`.
Synopsis 6.12. -/
lemma norm_integral_cpow_mul_sin_re_zero_le {s : ℂ} (hre : s.re = 0) (hs : s ≠ 0) {R : ℝ}
    (hR : 1 ≤ R) :
    ‖(∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * Real.sin x) -
        Gamma s * Complex.sin (Real.pi * s / 2)‖ ≤
      (1 + 2 * (‖s - 1‖ + 1 / 2)) * R ^ (-(1 / 2 : ℝ)) := by
  let C : ℝ := 1 + 2 * (‖s - 1‖ + 1 / 2)
  have hR0 : 0 < R := by linarith
  have hI := tendsto_integral_cpow_mul_sin_param hre hR0
  have hV := tendsto_gamma_mul_sin_param hre hs
  have hφ := ((hI.sub hV).norm)
  have hle :
      (fun σ : ℝ => ‖(∫ x in (0 : ℝ)..R, (x : ℂ) ^ ((s + ↑σ) - 1) * Real.sin x) -
          Gamma (s + ↑σ) * Complex.sin (Real.pi * (s + ↑σ) / 2)‖) ≤ᶠ[𝓝[>] (0 : ℝ)]
        fun _ : ℝ => C * R ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with σ hσ
    have hs₀ : 0 < (s + ↑σ).re := by rw [add_re, ofReal_re, hre, zero_add]; exact hσ.1
    have hs₁ : (s + ↑σ).re < 1 := by rw [add_re, ofReal_re, hre, zero_add]; linarith [hσ.2]
    have hbound := norm_integral_cpow_mul_sin_sub_le hs₀ hs₁ hR0
    have hreσ : (s + ↑σ).re = σ := by rw [add_re, ofReal_re, hre, zero_add]
    rw [hreσ] at hbound
    have hsplit : s + ↑σ - 1 = (s - 1) + ↑σ := by ring
    have hσn : ‖(σ : ℂ)‖ ≤ 1 / 2 := by
      rw [norm_real, Real.norm_eq_abs, abs_of_nonneg hσ.1.le]
      linarith [hσ.2]
    have hnum : ‖s + ↑σ - 1‖ ≤ ‖s - 1‖ + 1 / 2 := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add_right hσn _)
    have hhalf : (1 / 2 : ℝ) ≤ 1 - σ := by linarith [hσ.2]
    have hinv : (1 - σ)⁻¹ ≤ 2 := by
      have hpos : (0 : ℝ) < 1 - σ := by linarith
      have hinv' := (inv_le_inv₀ hpos (by norm_num : (0 : ℝ) < 1 / 2)).mpr hhalf
      have h2 : ((1 : ℝ) / 2)⁻¹ = 2 := by norm_num
      rwa [h2] at hinv'
    have hfr : ‖s + ↑σ - 1‖ / (1 - σ) ≤ (‖s - 1‖ + 1 / 2) * 2 := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hnum hinv (inv_nonneg.mpr (by linarith))
        (add_nonneg (norm_nonneg _) (by norm_num))
    have hK : 1 + ‖s + ↑σ - 1‖ / (1 - σ) ≤ C := by
      dsimp [C]
      linarith
    have hpow : R ^ (σ - 1) ≤ R ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hR (by linarith)
    have hC0 : (0 : ℝ) ≤ C := by
      dsimp [C]
      positivity
    refine le_trans hbound ?_
    rw [mul_comm]
    exact mul_le_mul hK hpow (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ R) (σ - 1)) hC0
  have hconst : Tendsto (fun _ : ℝ => C * R ^ (-(1 / 2 : ℝ))) (𝓝[>] 0)
      (𝓝 (C * R ^ (-(1 / 2 : ℝ)))) := tendsto_const_nhds
  simpa [C] using le_of_tendsto_of_tendsto hφ hconst hle

/-- GAPS entry 6.12. The sine integral on the line `Re s = 0`, `s ≠ 0`, before reflection.
Synopsis 6.12. -/
lemma tendsto_integral_cpow_mul_sin_of_re_zero {s : ℂ} (hre : s.re = 0) (hs : s ≠ 0) :
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * Real.sin x) atTop
      (𝓝 (Gamma s * Complex.sin (Real.pi * s / 2))) := by
  refine tendsto_of_norm_sub_le_rpow_mul (p := -(1 / 2)) (by norm_num)
    (C := 1 + 2 * (‖s - 1‖ + 1 / 2)) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  rw [mul_comm (R ^ _)]
  exact norm_integral_cpow_mul_sin_re_zero_le hre hs hR

/-- GAPS and Synopsis 6.12. The Dirichlet integral `∫ sin x / x`, as a complex power at `s = 0`. -/
lemma tendsto_integral_cpow_mul_sin_at_zero :
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, (x : ℂ) ^ ((0 : ℂ) - 1) * Real.sin x) atTop
      (𝓝 (Real.pi / (2 * Gamma (1 - 0) * Complex.cos (Real.pi * (0 : ℂ) / 2)))) := by
  have hdir := (continuous_ofReal.tendsto (Real.pi / 2)).comp
    TauCeti.Contour.tendsto_integral_sin_div_atTop
  have hval : (↑(Real.pi / 2) : ℂ) =
      Real.pi / (2 * Gamma (1 - 0) * Complex.cos (Real.pi * (0 : ℂ) / 2)) := by
    rw [sub_zero, Gamma_one, mul_zero, zero_div, Complex.cos_zero, mul_one, mul_one,
      ofReal_div, ofReal_ofNat]
  rw [hval] at hdir
  refine hdir.congr fun R => ?_
  rw [Function.comp_apply, ← intervalIntegral.integral_ofReal]
  refine integral_congr fun x _ => ?_
  rw [zero_sub, cpow_neg_one, ← ofReal_inv, mul_comm, ← ofReal_mul, ← div_eq_mul_inv]

/-- The sine pair (GAPS entry 6.12; synopsis 6.12): for `-1 < Re s < 1`,
`∫₀^R x^{s-1} sin x dx → π / (2 Γ(1-s) cos(πs/2))` as `R → ∞`; this junk-free form takes the
correct value `π/2` at `s = 0`, where `Γ(s) sin(πs/2)` would give `0`. Sneddon, (4-1-13),
p. 264. For real `s` this is lean-DLMF's `DLMF.Gamma.Gamma_sin`. -/
theorem tendsto_integral_cpow_mul_sin {s : ℂ} (hs₀ : -1 < s.re) (hs₁ : s.re < 1) :
    Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, (x : ℂ) ^ (s - 1) * Real.sin x) atTop
      (𝓝 (Real.pi / (2 * Gamma (1 - s) * Complex.cos (Real.pi * s / 2)))) := by
  by_cases hs0 : s = 0
  · subst hs0
    exact tendsto_integral_cpow_mul_sin_at_zero
  · rw [← gamma_mul_sin_eq_pi_div hs₀ hs₁ hs0]
    by_cases hpos : 0 < s.re
    · exact tendsto_integral_cpow_mul_sin_of_re_pos hpos hs₁
    · by_cases hneg : s.re < 0
      · exact tendsto_integral_cpow_mul_sin_of_re_neg hs₀ hneg
      · exact tendsto_integral_cpow_mul_sin_of_re_zero
          (le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)) hs0

end SFIT.Mellin
