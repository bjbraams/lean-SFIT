/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.FractionalIntegral.Basic

import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.Analysis.SpecialFunctions.Beta.Complex
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# The Weyl fractional integral

For `f` on `(0, ∞)` and `0 < re α`, `I^α_- f (x) = Γ(α)⁻¹ ∫_0^∞ t^{α-1} f (x + t) dt`.

## Main results

* `ae_integrableOn_weylIntegrand`: absolute convergence for a.e. `x > a` when the weighted
  integral converges (GAPS entry 13.4(i)).
* `lintegral_weylIntegrand_eq_top`: divergence on `(a, ∞)` when the weighted integral diverges
  (GAPS entry 13.4(i)).
* `weylIntegral_weylIntegral`: the semigroup law under absolute convergence (13.4(ii)).
* `weylIntegral_eq_riemannLiouvilleIntegral_inv`: the inversion `y ↦ 1/y` relating `I^α_-` and
  `I^α_{0+}` (13.4(iii)).
* `integral_mul_riemannLiouvilleIntegral_eq`: the duality `∫ f I^α_+ φ = ∫ φ I^α_- f`
  (13.4(iv)).
* `weylIntegral_exp`, `weylIntegral_cpow_neg`: the exponential and power examples (13.4(v)),
  proved from TauCeti's complex Gamma and Beta integrals
  `Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos` and `Complex.integral_cpow_mul_add_cpow`.

Synopsis 13.4; GAPS entry 13.4. Rubin, (2.2.2), (2.2.3), Example 2.11, p. 40, Lemma 2.12 and the
power formula, p. 41, and (2.2.8)–(2.2.10), p. 42; Debnath–Bhatta, (8.5.3)–(8.5.4) and (8.5.7),
p. 382.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace SFIT.FractionalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

open Complex

/-- The map `y ↦ y⁻¹ - x` sends `(0, x⁻¹)` onto `(0, ∞)`. GAPS entry 13.4(iii). -/
private theorem image_inv_sub_Ioo {x : ℝ} (hx : 0 < x) :
    (fun y : ℝ ↦ y⁻¹ - x) '' Ioo 0 x⁻¹ = Ioi 0 := by
  ext t
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hlt := inv_strictAnti₀ hy.1 hy.2
    rw [inv_inv] at hlt
    exact sub_pos.mpr hlt
  · intro ht
    rw [mem_Ioi] at ht
    have hxt : 0 < x + t := add_pos hx ht
    refine ⟨(x + t)⁻¹, ⟨inv_pos.mpr hxt, inv_strictAnti₀ hx (lt_add_of_pos_right x ht)⟩, ?_⟩
    dsimp
    rw [inv_inv, add_sub_cancel_left]

omit [CompleteSpace E] in
/-- Pulling the Weyl kernel back along `y ↦ y⁻¹ - x` produces the Riemann–Liouville kernel of
`y ↦ y ^ (-α - 1) • v`, up to the factor `x ^ (α - 1)`. GAPS entry 13.4(iii). -/
private theorem smul_weyl_pull {α : ℂ} {x y : ℝ} (hx : 0 < x) (hy : y ∈ Ioo 0 x⁻¹) (v : E) :
    (y ^ 2)⁻¹ • (((y⁻¹ - x : ℝ) : ℂ) ^ (α - 1) • v) =
      ((x : ℝ) : ℂ) ^ (α - 1) •
        ((((x⁻¹ - y : ℝ) : ℂ) ^ (α - 1)) • (((y : ℝ) : ℂ) ^ (-α - 1) • v)) := by
  have hy0 : 0 < y := hy.1
  have hxy : 0 < x⁻¹ - y := sub_pos.mpr hy.2
  have h1 : y⁻¹ - x = (1 - x * y) / y := by field_simp
  have h2 : 1 - x * y = x * (x⁻¹ - y) := by field_simp
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
  have hscal : (((y ^ 2)⁻¹ : ℝ) : ℂ) * (((y⁻¹ - x : ℝ) : ℂ) ^ (α - 1)) =
      ((x : ℝ) : ℂ) ^ (α - 1) *
        (((x⁻¹ - y : ℝ) : ℂ) ^ (α - 1) * ((y : ℝ) : ℂ) ^ (-α - 1)) := by
    have hy2 : (((y ^ 2)⁻¹ : ℝ) : ℂ) = (y : ℂ) ^ (-2 : ℂ) := by
      rw [show (y ^ 2)⁻¹ = y ^ (-2 : ℝ) by rw [← Real.rpow_two, ← Real.rpow_neg hy0.le],
        Complex.ofReal_cpow hy0.le]
      simp
    have hpow : (((y⁻¹ - x : ℝ) : ℂ) ^ (α - 1)) =
        ((x : ℝ) : ℂ) ^ (α - 1) * (((x⁻¹ - y : ℝ) : ℂ) ^ (α - 1)) *
          (y : ℂ) ^ (1 - α) := by
      rw [h1, h2, Complex.ofReal_div,
        div_cpow_ofReal_nonneg (mul_nonneg hx.le hxy.le) hy0.le, Complex.ofReal_mul,
        mul_cpow_ofReal_nonneg hx.le hxy.le, div_eq_mul_inv, ← cpow_neg]
      rw [show -(α - 1) = 1 - α by ring]
    rw [hy2, hpow, mul_left_comm ((y : ℂ) ^ (-2 : ℂ)), ← cpow_add (-2) (1 - α) hyC]
    have : (-2 : ℂ) + (1 - α) = -α - 1 := by ring
    rw [this]
    ring
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  exact (congrArg (· • v) hscal).trans (by rw [← smul_smul, ← smul_smul])

/-- Translation `t ↦ x + t` moves the Weyl kernel onto `(x, ∞)`. GAPS entry 13.4(i). -/
private theorem lintegral_weyl_shift (α x : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (α - 1)) * f (x + t) =
      ∫⁻ y in Ioi x, ENNReal.ofReal ((y - x) ^ (α - 1)) * f y := by
  have himg : (fun t : ℝ ↦ x + t) '' Ioi 0 = Ioi x := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [mem_Ioi] at ht ⊢
      linarith
    · intro hy
      rw [mem_Ioi] at hy
      exact ⟨y - x, by rw [mem_Ioi]; linarith, add_sub_cancel x y⟩
  have hinj : InjOn (fun t : ℝ ↦ x + t) (Ioi 0) := fun _ _ _ _ h => add_left_cancel h
  rw [← himg]
  simpa [abs_one, ENNReal.ofReal_one, one_mul, add_sub_cancel_left] using
    (lintegral_image_eq_lintegral_abs_deriv_mul (f := fun t : ℝ ↦ x + t)
      (f' := fun _ ↦ (1 : ℝ)) measurableSet_Ioi
      (fun t _ ↦ ((hasDerivAt_id t).const_add x).hasDerivWithinAt (s := Ioi 0)) hinj
      (fun y ↦ ENNReal.ofReal ((y - x) ^ (α - 1)) * f y)).symm

omit [CompleteSpace E] in
/-- The same translation for a Bochner integrand. GAPS entry 13.4(iv). -/
private theorem integral_weyl_shift (α : ℂ) (x : ℝ) (f : ℝ → E) :
    ∫ t in Ioi 0, ((t : ℝ) : ℂ) ^ (α - 1) • f (x + t) =
      ∫ y in Ioi x, ((y - x : ℝ) : ℂ) ^ (α - 1) • f y := by
  have himg : (fun t : ℝ ↦ x + t) '' Ioi 0 = Ioi x := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [mem_Ioi] at ht ⊢
      linarith
    · intro hy
      rw [mem_Ioi] at hy
      exact ⟨y - x, by rw [mem_Ioi]; linarith, add_sub_cancel x y⟩
  have hinj : InjOn (fun t : ℝ ↦ x + t) (Ioi 0) := fun _ _ _ _ h => add_left_cancel h
  rw [← himg]
  simpa [abs_one, one_smul, add_sub_cancel_left] using
    (integral_image_eq_integral_abs_deriv_smul (f := fun t : ℝ ↦ x + t)
      (f' := fun _ ↦ (1 : ℝ)) measurableSet_Ioi
      (fun t _ ↦ ((hasDerivAt_id t).const_add x).hasDerivWithinAt (s := Ioi 0)) hinj
      (fun y ↦ ((y - x : ℝ) : ℂ) ^ (α - 1) • f y)).symm

/-- A divergent weighted integral on `(a, ∞)` stays divergent on every tail `(c, ∞)`.
GAPS entry 13.4(i). -/
private theorem lintegral_rpow_tail_eq_top {α a : ℝ} (ha : 0 < a) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f) (hloc : ∀ X, ∫⁻ y in Ioc a X, f y < ⊤)
    (hdiv : ∫⁻ y in Ioi a, ENNReal.ofReal (y ^ (α - 1)) * f y = ⊤) {c : ℝ} (hc : a ≤ c) :
    ∫⁻ y in Ioi c, ENNReal.ofReal (y ^ (α - 1)) * f y = ⊤ := by
  have hfin : ∫⁻ y in Ioc a c, ENNReal.ofReal (y ^ (α - 1)) * f y < ⊤ := by
    rcases hc.eq_or_lt with rfl | hc'
    · simp
    set M := max (a ^ (α - 1)) (c ^ (α - 1))
    have hM : ∀ y ∈ Ioc a c, y ^ (α - 1) ≤ M := by
      intro y hy
      by_cases hα1 : α ≤ 1
      · refine le_max_of_le_left ?_
        have hy0 : 0 < y := ha.trans hy.1
        rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg hy0.le, Real.rpow_neg ha.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos ha _)
          (Real.rpow_le_rpow ha.le hy.1.le (sub_nonneg.mpr hα1))
      · exact le_max_of_le_right (Real.rpow_le_rpow (ha.trans hy.1).le hy.2
          (sub_nonneg.mpr (le_of_not_ge hα1)))
    have hmul : ∫⁻ y in Ioc a c, ENNReal.ofReal M * f y =
        ENNReal.ofReal M * ∫⁻ y in Ioc a c, f y := by
      rw [lintegral_const_mul'' _ (hf.mono_measure Measure.restrict_le_self)]
    have hle : ∫⁻ y in Ioc a c, ENNReal.ofReal (y ^ (α - 1)) * f y ≤
        ∫⁻ y in Ioc a c, ENNReal.ofReal M * f y :=
      setLIntegral_mono' measurableSet_Ioc fun y hy ↦
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (hM y hy)) _
    exact hle.trans_lt (by rw [hmul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hloc c))
  have hdisj : Disjoint (Ioc a c) (Ioi c) := by
    rw [Set.disjoint_left]
    intro y hy hy'
    exact lt_irrefl _ (hy.2.trans_lt hy')
  have hunion : Ioc a c ∪ Ioi c = Ioi a := by
    ext y
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (⟨hy, _⟩ | hy)
      · exact hy
      · exact hc.trans_lt hy
    · intro hy
      exact (le_or_gt y c).imp (fun hyc ↦ ⟨hy, hyc⟩) id
  have hadd := lintegral_union (μ := volume)
    (f := fun y ↦ ENNReal.ofReal (y ^ (α - 1)) * f y) measurableSet_Ioi hdisj
  rw [hunion] at hadd
  exact (ENNReal.add_eq_top.mp (hadd.symm.trans hdiv)).resolve_left hfin.ne

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] in
/-- A null disagreement on `(a, ∞)` stays null after translation `t ↦ x + t`.
GAPS entry 13.4. -/
private theorem ae_eq_add_left_of_ae_eq_Ioi {a : ℝ} {f g : ℝ → E}
    (h : f =ᵐ[volume.restrict (Ioi a)] g) {x : ℝ} (hx : a < x) :
    (fun t ↦ f (x + t)) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t ↦ g (x + t) := by
  have h0 : volume ({y | f y ≠ g y} ∩ Ioi a) = 0 := by
    rw [← Measure.restrict_apply' measurableSet_Ioi, ← ae_iff]
    exact h.eventually
  obtain ⟨T, hsub, hT, hT0⟩ := exists_measurable_superset_of_null h0
  have hmp := measurePreserving_add_left (μ := volume) x
  have hpre0 : volume ((fun t ↦ x + t) ⁻¹' T) = 0 := by
    rw [← Measure.map_apply hmp.measurable hT, hmp.map_eq]
    exact hT0
  unfold EventuallyEq
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioi]
  refine measure_mono_null ?_ hpre0
  intro t ht
  have ht0 : (0 : ℝ) < t := mem_Ioi.mp ht.2
  have hxt : a < x + t := by linarith
  exact hsub ⟨ht.1, mem_Ioi.mpr hxt⟩

omit [CompleteSpace E] in
/-- Integrability of `y ↦ y^{α-1} • f y` on `(a, ∞)` gives a.e. strong measurability of `f`.
GAPS entry 13.4. -/
private theorem aestronglyMeasurable_of_integrableOn_weyl {α a : ℝ} (ha : 0 < a) {f : ℝ → E}
    (hf : IntegrableOn (fun y ↦ y ^ (α - 1) • f y) (Ioi a)) :
    AEStronglyMeasurable f (volume.restrict (Ioi a)) := by
  have hφ : ContinuousOn (fun y : ℝ ↦ (y ^ (α - 1))⁻¹) (Ioi a) :=
    ((continuousOn_id.rpow_const fun y hy ↦ Or.inl (ha.trans (mem_Ioi.mp hy)).ne')).inv₀
      fun y hy ↦ (Real.rpow_pos_of_pos (ha.trans (mem_Ioi.mp hy)) _).ne'
  have hmul : AEStronglyMeasurable (fun y ↦ (y ^ (α - 1))⁻¹ • (y ^ (α - 1) • f y))
      (volume.restrict (Ioi a)) :=
    (hφ.aestronglyMeasurable measurableSet_Ioi).smul hf.aestronglyMeasurable
  refine hmul.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [smul_smul, inv_mul_cancel₀ (Real.rpow_pos_of_pos (ha.trans (mem_Ioi.mp hy)) _).ne',
    one_smul]

omit [CompleteSpace E] in
/-- The scalar weight of an a.e. representative is integrable on `(a, ∞)`. GAPS entry 13.4. -/
private theorem integrableOn_rpow_norm_of_ae_eq {α a : ℝ} (ha : 0 < a) {f F : ℝ → E}
    (hf : IntegrableOn (fun y ↦ y ^ (α - 1) • f y) (Ioi a))
    (h : f =ᵐ[volume.restrict (Ioi a)] F) :
    IntegrableOn (fun y ↦ y ^ (α - 1) * ‖F y‖) (Ioi a) := by
  have hF : IntegrableOn (fun y ↦ y ^ (α - 1) • F y) (Ioi a) := by
    refine hf.congr ?_
    filter_upwards [h] with y hy
    rw [hy]
  refine hF.norm.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact norm_smul_of_nonneg (Real.rpow_nonneg (ha.trans (mem_Ioi.mp hy)).le _) _

omit [CompleteSpace E] in
/-- On a compact piece of `(a, ∞)` the weight `y^{α-1}` is bounded below, so `ρ` itself is
integrable. GAPS entry 13.4. -/
private theorem integrableOn_Ioc_of_weylWeight {α a b : ℝ} (ha : 0 < a) (hb : a < b) {ρ : ℝ → ℝ}
    (hρ : AEStronglyMeasurable ρ (volume.restrict (Ioc a b))) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hf : IntegrableOn (fun y ↦ y ^ (α - 1) * ρ y) (Ioi a)) :
    IntegrableOn ρ (Ioc a b) := by
  have hwt : IntegrableOn (fun y ↦ y ^ (α - 1) * ρ y) (Ioc a b) :=
    hf.mono_set fun _ hy ↦ hy.1
  let c := min (a ^ (α - 1)) (b ^ (α - 1))
  have hc : 0 < c := lt_min (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos (ha.trans hb) _)
  have hle : ∀ y ∈ Ioc a b, ρ y ≤ c⁻¹ * (y ^ (α - 1) * ρ y) := by
    intro y hy
    have hy0 : 0 < y := ha.trans hy.1
    have hpow : c ≤ y ^ (α - 1) := by
      by_cases hα : α ≤ 1
      · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hy0 hy.2 (sub_nonpos.mpr hα))
      · exact (min_le_left _ _).trans (Real.rpow_le_rpow ha.le hy.1.le
          (sub_nonneg.mpr (le_of_lt (not_le.mp hα))))
    have hre : ρ y = (y ^ (α - 1))⁻¹ * (y ^ (α - 1) * ρ y) := by
      rw [← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hy0 _).ne', one_mul]
    calc ρ y = (y ^ (α - 1))⁻¹ * (y ^ (α - 1) * ρ y) := hre
      _ ≤ c⁻¹ * (y ^ (α - 1) * ρ y) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hc hpow)
          (mul_nonneg (Real.rpow_nonneg hy0.le (α - 1)) (hρ0 y))
  refine (hwt.const_mul c⁻¹).mono' hρ ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (hρ0 y)]
  exact hle y hy

omit [CompleteSpace E] in
/-- Translation preserves the integral of a measurable nonnegative density on a bounded interval.
GAPS entry 13.4. -/
private theorem lintegral_ofReal_comp_add_Ioc {a b t : ℝ} {ρ : ℝ → ℝ} (hρ : Measurable ρ) :
    ∫⁻ x in Ioc a b, ENNReal.ofReal (ρ (x + t)) =
      ∫⁻ y in Ioc (a + t) (b + t), ENNReal.ofReal (ρ y) := by
  have hpre : (fun x ↦ t + x) ⁻¹' Ioc (a + t) (b + t) = Ioc a b := by
    ext x
    simp only [mem_preimage, mem_Ioc]
    constructor <;> intro h <;> constructor <;> linarith
  rw [← hpre]
  have hcomm : ∀ x, ρ (x + t) = ρ (t + x) := fun x ↦ by rw [add_comm]
  simp_rw [hcomm]
  exact (measurePreserving_add_left (μ := volume) t).setLIntegral_comp_preimage
    (measurableSet_Ioc : MeasurableSet (Ioc (a + t) (b + t)))
    (ENNReal.measurable_ofReal.comp hρ)

omit [CompleteSpace E] in
/-- The same translation for a half-line. GAPS entry 13.4. -/
private theorem lintegral_comp_add_Ioi {b c : ℝ} {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ t in Ioi b, φ (c + t) = ∫⁻ y in Ioi (c + b), φ y := by
  have hpre : (fun t ↦ c + t) ⁻¹' Ioi (c + b) = Ioi b := by
    ext t
    simp only [mem_preimage, mem_Ioi]
    constructor <;> intro h <;> linarith
  rw [← hpre]
  exact (measurePreserving_add_left (μ := volume) c).setLIntegral_comp_preimage
    (measurableSet_Ioi : MeasurableSet (Ioi (c + b))) hφ

omit [CompleteSpace E] in
/-- One section of the head `0 < t ≤ 1`: the singular factor comes out, and the translate of `ρ`
stays inside `(a, N + 1]`. GAPS entry 13.4. -/
private theorem lintegral_weylHead_section {α a N t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    {ρ : ℝ → ℝ} (hρ : Measurable ρ) :
    ∫⁻ x in Ioc a N, ENNReal.ofReal (t ^ (α - 1) * ρ (x + t)) ≤
      ENNReal.ofReal (t ^ (α - 1)) *
        ∫⁻ y in Ioc a (N + 1), ENNReal.ofReal (ρ y) := by
  have hcongr : ∫⁻ x in Ioc a N, ENNReal.ofReal (t ^ (α - 1) * ρ (x + t)) =
      ∫⁻ x in Ioc a N, ENNReal.ofReal (t ^ (α - 1)) * ENNReal.ofReal (ρ (x + t)) := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ ?_
    exact ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _)
  rw [hcongr]
  have hmul : ∫⁻ x in Ioc a N,
        ENNReal.ofReal (t ^ (α - 1)) * ENNReal.ofReal (ρ (x + t)) =
      ENNReal.ofReal (t ^ (α - 1)) *
        ∫⁻ x in Ioc a N, ENNReal.ofReal (ρ (x + t)) :=
    lintegral_const_mul'' (μ := volume.restrict (Ioc a N)) _
      (f := fun x ↦ ENNReal.ofReal (ρ (x + t)))
      ((ENNReal.measurable_ofReal.comp (hρ.comp (measurable_id.add_const t))).aemeasurable)
  rw [hmul]
  refine mul_le_mul_right ?_ _
  rw [lintegral_ofReal_comp_add_Ioc hρ]
  refine lintegral_mono_set fun y hy ↦ ⟨?_, ?_⟩
  · linarith [hy.1, ht0]
  · linarith [hy.2, ht1]

omit [CompleteSpace E] in
/-- For `1 ≤ t` and `0 < x ≤ N`, `t^{α-1}` is at most a constant times `(x + t)^{α-1}`.
GAPS entry 13.4. -/
private theorem rpow_le_weylTailFactor {α N x t : ℝ} (hN : 0 < N) (hx : 0 < x) (hxN : x ≤ N)
    (ht : 1 ≤ t) :
    t ^ (α - 1) ≤ max ((N + 1) ^ (1 - α)) 1 * (x + t) ^ (α - 1) := by
  have hxt : 0 < x + t := add_pos hx (by linarith)
  by_cases hα : 1 ≤ α
  · have hle : t ^ (α - 1) ≤ (x + t) ^ (α - 1) :=
      Real.rpow_le_rpow (by linarith : (0 : ℝ) ≤ t) (by linarith : t ≤ x + t) (sub_nonneg.mpr hα)
    exact hle.trans (le_mul_of_one_le_left (Real.rpow_nonneg hxt.le _) (le_max_right _ _))
  · have hα1 : α < 1 := not_le.mp hα
    have hden : 0 < N + t := by linarith
    have hratio : (N + 1)⁻¹ ≤ t / (x + t) := by
      have h1 : t / (N + t) ≤ t / (x + t) :=
        div_le_div_of_nonneg_left (by linarith : (0 : ℝ) ≤ t) hxt (by linarith : x + t ≤ N + t)
      have h2 : (N + 1)⁻¹ ≤ t / (N + t) := by
        rw [inv_eq_one_div, div_le_div_iff₀ (by linarith : (0 : ℝ) < N + 1) hden]
        have hmul : N ≤ t * N := by simpa using mul_le_mul_of_nonneg_right ht hN.le
        linarith
      exact h2.trans h1
    have hpow := Real.rpow_le_rpow_of_nonpos (inv_pos.mpr (by linarith : 0 < N + 1)) hratio
      (sub_nonpos.mpr hα1.le)
    have hinv : ((N + 1)⁻¹) ^ (α - 1) = (N + 1) ^ (1 - α) := by
      rw [Real.inv_rpow (by linarith : 0 ≤ N + 1), ← Real.rpow_neg (by linarith), neg_sub]
    have hmul : t ^ (α - 1) = (t / (x + t)) ^ (α - 1) * (x + t) ^ (α - 1) := by
      rw [← Real.mul_rpow (div_nonneg (by linarith : (0 : ℝ) ≤ t) hxt.le) hxt.le,
        div_mul_cancel₀ _ hxt.ne']
    calc t ^ (α - 1) = (t / (x + t)) ^ (α - 1) * (x + t) ^ (α - 1) := hmul
      _ ≤ (N + 1) ^ (1 - α) * (x + t) ^ (α - 1) := by
        rw [← hinv]
        exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hxt.le _)
      _ ≤ max ((N + 1) ^ (1 - α)) 1 * (x + t) ^ (α - 1) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hxt.le _)

omit [CompleteSpace E] in
/-- The tail `t ≥ 1` is finite for every `x > a`, by comparison with `y^{α-1} ρ y`.
GAPS entry 13.4. -/
private theorem lintegral_weylTail_lt_top {α a : ℝ} (ha : 0 < a) {ρ : ℝ → ℝ}
    (hρ : Measurable ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hf : IntegrableOn (fun y ↦ y ^ (α - 1) * ρ y) (Ioi a)) {x : ℝ} (hx : a < x) :
    ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (α - 1) * ρ (x + t)) < ⊤ := by
  let C := max ((x + 1) ^ (1 - α)) (1 : ℝ)
  have hC : 0 ≤ C := le_trans zero_le_one (le_max_right _ _)
  have hφ : Measurable fun y ↦ ENNReal.ofReal (y ^ (α - 1) * ρ y) :=
    ENNReal.measurable_ofReal.comp ((measurable_id.pow_const (α - 1)).mul hρ)
  have hpoint : ∀ t ∈ Ioi (1 : ℝ), ENNReal.ofReal (t ^ (α - 1) * ρ (x + t)) ≤
      ENNReal.ofReal C * ENNReal.ofReal ((x + t) ^ (α - 1) * ρ (x + t)) := by
    intro t ht
    have hle := rpow_le_weylTailFactor (α := α) (N := x) (by linarith : (0 : ℝ) < x)
      (by linarith) le_rfl (mem_Ioi.mp ht).le
    have hmul : t ^ (α - 1) * ρ (x + t) ≤
        C * ((x + t) ^ (α - 1) * ρ (x + t)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hle (hρ0 (x + t))
    exact (ENNReal.ofReal_le_ofReal hmul).trans (le_of_eq (ENNReal.ofReal_mul hC))
  have hpull : ∫⁻ t in Ioi 1, ENNReal.ofReal C *
        ENNReal.ofReal ((x + t) ^ (α - 1) * ρ (x + t)) =
      ENNReal.ofReal C * ∫⁻ t in Ioi 1,
        ENNReal.ofReal ((x + t) ^ (α - 1) * ρ (x + t)) := by
    refine lintegral_const_mul'' (μ := volume.restrict (Ioi (1 : ℝ))) _ ?_
    exact (hφ.comp (measurable_const_add x)).aemeasurable
  have hshift := lintegral_comp_add_Ioi (b := 1) (c := x) hφ
  have htail : ∫⁻ y in Ioi (x + 1), ENNReal.ofReal (y ^ (α - 1) * ρ y) ≤
      ∫⁻ y in Ioi a, ENNReal.ofReal (y ^ (α - 1) * ρ y) :=
    lintegral_mono_set (Ioi_subset_Ioi (by linarith))
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi a)] fun y ↦ y ^ (α - 1) * ρ y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg (Real.rpow_nonneg (ha.trans (mem_Ioi.mp hy)).le _) (hρ0 y)
  have hfin := (hasFiniteIntegral_iff_ofReal hnn).mp hf.hasFiniteIntegral
  exact (setLIntegral_mono' measurableSet_Ioi hpoint).trans_lt <| by
    rw [hpull, hshift]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (htail.trans_lt hfin)

omit [CompleteSpace E] in
/-- The head `0 < t ≤ 1`, integrated in `x` over `(a, N]`, is finite. GAPS entry 13.4. -/
private theorem lintegral_weylHead_on_Ioc {α a N : ℝ} (hα : 0 < α) (ha : 0 < a) (hN : a < N)
    {ρ : ℝ → ℝ} (hρ : Measurable ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hf : IntegrableOn (fun y ↦ y ^ (α - 1) * ρ y) (Ioi a)) :
    ∫⁻ x in Ioc a N, ∫⁻ t in Ioc (0 : ℝ) 1,
      ENNReal.ofReal (t ^ (α - 1) * ρ (x + t)) < ⊤ := by
  have hρloc := integrableOn_Ioc_of_weylWeight ha (by linarith : a < N + 1)
    hρ.aestronglyMeasurable hρ0 hf
  have hnnρ : 0 ≤ᵐ[volume.restrict (Ioc a (N + 1))] ρ := ae_of_all _ hρ0
  have hM : ∫⁻ y in Ioc a (N + 1), ENNReal.ofReal (ρ y) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal hnnρ).mp hρloc.hasFiniteIntegral
  have hker : ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (α - 1)) < ⊤ := by
    have hint := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
      (by linarith : -1 < α - 1)
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun t ↦ t ^ (α - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact Real.rpow_nonneg ht.1.le _
    have hfin := (hasFiniteIntegral_iff_ofReal hnn).mp hint.hasFiniteIntegral
    rwa [Measure.restrict_congr_set (Ioo_ae_eq_Ioc : Ioo (0 : ℝ) 1 =ᵐ[volume] Ioc 0 1)] at hfin
  let f : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (p.2 ^ (α - 1) * ρ (p.1 + p.2))
  have hfmeas : Measurable f := ENNReal.measurable_ofReal.comp
    ((measurable_snd.pow_const (α - 1)).mul (hρ.comp (measurable_fst.add measurable_snd)))
  have hfAE : AEMeasurable f ((volume.prod volume).restrict (Ioc a N ×ˢ Ioc (0 : ℝ) 1)) :=
    hfmeas.aemeasurable
  have hswap :=
    (setLIntegral_prod (s := Ioc a N) (t := Ioc (0 : ℝ) 1) f hfAE).symm.trans
      (setLIntegral_prod_symm (s := Ioc a N) (t := Ioc (0 : ℝ) 1) f hfAE)
  refine lt_of_eq_of_lt hswap ?_
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hker hM)
  have hsec : ∀ t ∈ Ioc (0 : ℝ) 1, ∫⁻ x in Ioc a N, f (x, t) ≤
      ENNReal.ofReal (t ^ (α - 1)) * ∫⁻ y in Ioc a (N + 1), ENNReal.ofReal (ρ y) :=
    fun t ht ↦ lintegral_weylHead_section ht.1 ht.2 hρ
  refine (setLIntegral_mono' measurableSet_Ioc hsec).trans (le_of_eq ?_)
  exact lintegral_mul_const'' (μ := volume.restrict (Ioc (0 : ℝ) 1)) _
    ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const (α - 1))).aemeasurable)

omit [CompleteSpace E] in
/-- The head is finite for a.e. `x > a`. GAPS entry 13.4. -/
private theorem ae_lintegral_weylHead_lt_top {α a : ℝ} (hα : 0 < α) (ha : 0 < a) {ρ : ℝ → ℝ}
    (hρ : Measurable ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hf : IntegrableOn (fun y ↦ y ^ (α - 1) * ρ y) (Ioi a)) :
    ∀ᵐ x ∂volume.restrict (Ioi a),
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (α - 1) * ρ (x + t)) < ⊤ := by
  let H : ℝ → ℝ≥0∞ := fun x ↦ ∫⁻ t in Ioc (0 : ℝ) 1,
    ENNReal.ofReal (t ^ (α - 1) * ρ (x + t))
  have hHmeas : Measurable H := by
    have hbase : Measurable fun p : ℝ × ℝ ↦
        ENNReal.ofReal (p.2 ^ (α - 1) * ρ (p.1 + p.2)) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_snd.pow_const (α - 1)).mul (hρ.comp (measurable_fst.add measurable_snd)))
    simpa [H] using
      hbase.lintegral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 1))
  have hnull : ∀ n : ℕ, volume ({x | ¬ H x < ⊤} ∩ Ioc a (a + (n + 1 : ℝ))) = 0 := by
    intro n
    have hN : a < a + (n + 1 : ℝ) := by linarith
    have hfin := lintegral_weylHead_on_Ioc hα ha hN hρ hρ0 hf
    have hae := ae_lt_top (μ := volume.restrict (Ioc a (a + (n + 1 : ℝ)))) hHmeas
      (ne_of_lt (by simpa [H] using hfin))
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc] at hae
    exact hae
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioi]
  refine measure_mono_null ?_ (measure_iUnion_null hnull)
  intro x hx
  obtain ⟨n, hn⟩ := exists_nat_gt (x - a)
  refine mem_iUnion.mpr ⟨n, hx.1, hx.2, ?_⟩
  have : x < a + (n : ℝ) + 1 := by linarith
  linarith

omit [CompleteSpace E] in
/-- A scalar Weyl slice is integrable once its head and tail are finite. GAPS entry 13.4. -/
private theorem integrableOn_weylNorm_of_parts {α : ℝ} {ρ : ℝ → ℝ} (hρ : Measurable ρ)
    (hρ0 : ∀ y, 0 ≤ ρ y) {x : ℝ}
    (hhead : ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (α - 1) * ρ (x + t)) < ⊤)
    (htail : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (α - 1) * ρ (x + t)) < ⊤) :
    IntegrableOn (fun t ↦ t ^ (α - 1) * ρ (x + t)) (Ioi 0) := by
  have hpow : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (α - 1)) (volume.restrict (Ioi 0)) :=
    (continuousOn_id.rpow_const fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne').aestronglyMeasurable
      measurableSet_Ioi
  have hρs : AEStronglyMeasurable (fun t ↦ ρ (x + t)) (volume.restrict (Ioi 0)) :=
    (hρ.comp (measurable_const_add x)).aestronglyMeasurable
  have hAESM : AEStronglyMeasurable (fun t ↦ t ^ (α - 1) * ρ (x + t))
      (volume.restrict (Ioi 0)) := hpow.mul hρs
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := by
    rw [Set.disjoint_left]
    intro t ht ht1
    exact not_lt_of_ge ht.2 ht1
  have hunion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext t
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · exact lt_trans zero_lt_one ht
    · intro ht
      exact (le_or_gt t 1).imp (fun h ↦ ⟨ht, h⟩) id
  have hadd := lintegral_union (μ := volume)
    (f := fun t ↦ ENNReal.ofReal (t ^ (α - 1) * ρ (x + t))) measurableSet_Ioi hdisj
  rw [hunion] at hadd
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun t ↦ t ^ (α - 1) * ρ (x + t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (hρ0 _)
  refine ⟨hAESM, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnn, hadd]
  exact ENNReal.add_lt_top.mpr ⟨hhead, htail⟩

omit [CompleteSpace E] in
/-- Slices of a strongly measurable representative are a.e. strongly measurable, and they agree
with `f` when the representative does. GAPS entry 13.4. -/
private theorem aestronglyMeasurable_weylSlice {α a : ℝ} {f F : ℝ → E} (hF : StronglyMeasurable F)
    (h : f =ᵐ[volume.restrict (Ioi a)] F) {x : ℝ} (hx : a < x) :
    AEStronglyMeasurable (fun t : ℝ ↦ t ^ (α - 1) • f (x + t)) (volume.restrict (Ioi 0)) := by
  have hpow : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (α - 1)) (volume.restrict (Ioi 0)) :=
    (continuousOn_id.rpow_const fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne').aestronglyMeasurable
      measurableSet_Ioi
  have hvec : AEStronglyMeasurable (fun t ↦ t ^ (α - 1) • F (x + t))
      (volume.restrict (Ioi 0)) :=
    hpow.smul (hF.comp_measurable (measurable_const_add x)).aestronglyMeasurable
  refine hvec.congr ?_
  filter_upwards [ae_eq_add_left_of_ae_eq_Ioi h hx] with t ht
  rw [ht]

/-- Almost-everywhere finiteness of the Weyl integral: for real `α > 0`, `a > 0` and `f` with
`∫_a^∞ ‖f(y)‖ y^{α-1} dy < ∞`, the integral `∫_0^∞ t^{α-1} f(x + t) dt` converges absolutely
for almost every `x > a`. Synopsis 13.4; GAPS entry 13.4(i); Rubin, Lemma 2.12, p. 41. -/
theorem ae_integrableOn_weylIntegrand {α a : ℝ} (hα : 0 < α) (ha : 0 < a) {f : ℝ → E}
    (hf : IntegrableOn (fun y ↦ y ^ (α - 1) • f y) (Ioi a)) :
    ∀ᵐ x ∂volume.restrict (Ioi a),
      IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) • f (x + t)) (Ioi 0) := by
  have hfm := aestronglyMeasurable_of_integrableOn_weyl ha hf
  set F : ℝ → E := hfm.mk f
  have hF : StronglyMeasurable F := hfm.stronglyMeasurable_mk
  have hFf : f =ᵐ[volume.restrict (Ioi a)] F := hfm.ae_eq_mk
  set ρ : ℝ → ℝ := fun y ↦ ‖F y‖
  have hρm : Measurable ρ := hF.norm.measurable
  have hρ0 : ∀ y, 0 ≤ ρ y := fun _ ↦ norm_nonneg _
  have hρint := integrableOn_rpow_norm_of_ae_eq ha hf hFf
  have hhead := ae_lintegral_weylHead_lt_top hα ha hρm hρ0 hρint
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hhead] with x hx hHx
  have hx' : a < x := mem_Ioi.mp hx
  have htail := lintegral_weylTail_lt_top ha hρm hρ0 hρint hx'
  have hscalar := integrableOn_weylNorm_of_parts hρm hρ0 hHx htail
  refine hscalar.congr' (aestronglyMeasurable_weylSlice hF hFf hx') ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_eq_add_left_of_ae_eq_Ioi hFf hx']
    with t ht hteq
  rw [norm_smul_of_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _), Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (hρ0 _)), hteq]

/-- Divergence of the Weyl integral: for real `α > 0`, `a > 0` and a nonnegative `f` that is
locally integrable on `[a, ∞)` with `∫_a^∞ f(y) y^{α-1} dy = ∞`, the integral
`∫_0^∞ t^{α-1} f(x + t) dt` is infinite for every `x ≥ a`. Synopsis 13.4; GAPS entry 13.4(i);
Rubin, Lemma 2.12, p. 41. -/
theorem lintegral_weylIntegrand_eq_top {α a : ℝ} (hα : 0 < α) (ha : 0 < a) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f) (hloc : ∀ X, ∫⁻ y in Ioc a X, f y < ⊤)
    (hdiv : ∫⁻ y in Ioi a, ENNReal.ofReal (y ^ (α - 1)) * f y = ⊤) {x : ℝ} (hx : a ≤ x) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (α - 1)) * f (x + t) = ⊤ := by
  have _ : 0 < α := hα
  have hx0 : 0 < x := ha.trans_le hx
  rw [lintegral_weyl_shift α x f]
  by_cases hα1 : α ≤ 1
  · refine top_unique ((lintegral_rpow_tail_eq_top ha hf hloc hdiv hx).symm.trans_le ?_)
    refine setLIntegral_mono' measurableSet_Ioi fun y hy ↦ ?_
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have hyx : 0 < y - x := sub_pos.mpr hy
    rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg (hx0.trans hy).le, Real.rpow_neg hyx.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hyx _)
      (Real.rpow_le_rpow hyx.le (sub_le_self y hx0.le) (sub_nonneg.mpr hα1))
  · have hα' : 1 < α := lt_of_not_ge hα1
    have hx2 : a ≤ 2 * x := by linarith
    have hc : 0 < (2 : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos two_pos _
    have htail := lintegral_rpow_tail_eq_top ha hf hloc hdiv hx2
    have hhalf : ∀ y, 2 * x < y → (2 : ℝ) ^ (1 - α) * y ^ (α - 1) = (y / 2) ^ (α - 1) := by
      intro y hy
      have hy0 : 0 < y := by linarith
      rw [mul_comm, div_eq_mul_inv, Real.mul_rpow hy0.le (inv_nonneg.mpr zero_le_two)]
      congr 1
      rw [← Real.rpow_neg_one 2, ← Real.rpow_mul zero_le_two]
      ring
    refine top_unique ?_
    calc
      ⊤ = ENNReal.ofReal ((2 : ℝ) ^ (1 - α)) *
          ∫⁻ y in Ioi (2 * x), ENNReal.ofReal (y ^ (α - 1)) * f y := by
        rw [htail, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
      _ = ∫⁻ y in Ioi (2 * x), ENNReal.ofReal ((2 : ℝ) ^ (1 - α)) *
          (ENNReal.ofReal (y ^ (α - 1)) * f y) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∫⁻ y in Ioi (2 * x), ENNReal.ofReal ((y - x) ^ (α - 1)) * f y := by
        refine setLIntegral_mono' measurableSet_Ioi fun y hy ↦ ?_
        rw [mem_Ioi] at hy
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _), hhalf y hy]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow (div_nonneg (by linarith : 0 ≤ y) zero_le_two)
            (by linarith) (sub_nonneg.mpr hα'.le))) _
      _ ≤ ∫⁻ y in Ioi x, ENNReal.ofReal ((y - x) ^ (α - 1)) * f y :=
        lintegral_mono_set (Ioi_subset_Ioi (by linarith))

/-- The shear `(t, s) ↦ (s, t + s)` on the plane. It sends the open quadrant onto the triangle
`0 < s < u`. GAPS entry 13.4; synopsis 13.4. -/
private def weylShear : (ℝ × ℝ) ≃ᵐ ℝ × ℝ where
  toFun p := (p.2, p.1 + p.2)
  invFun p := (p.2 - p.1, p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := measurable_snd.prodMk (measurable_fst.add measurable_snd)
  measurable_invFun := (measurable_snd.sub measurable_fst).prodMk measurable_fst

@[simp] private theorem weylShear_apply (p : ℝ × ℝ) : weylShear p = (p.2, p.1 + p.2) := rfl

/-- The open triangle `{0 < y < x}`. GAPS entry 13.4(iv). -/
private theorem measurableSet_dualityTriangle :
    MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} := by
  have h1 : MeasurableSet {p : ℝ × ℝ | 0 < p.2} := by
    convert (measurableSet_Ioi (a := (0 : ℝ))).preimage measurable_snd using 1
    ext p
    simp [mem_preimage, mem_Ioi]
  have h2 : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    measurableSet_lt measurable_snd measurable_fst
  convert h1.inter h2 using 1
  ext p
  simp

/-- The open triangle `{0 < s < u}`, in coordinates `(s, u)`. GAPS entry 13.4; synopsis 13.4. -/
private theorem measurableSet_weylTriangle :
    MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} := by
  have h := measurableSet_dualityTriangle.preimage measurable_swap
  convert h using 1
  ext p
  simp

/-- The shear sends `(0, ∞)²` onto `{0 < s < u}`. GAPS entry 13.4; synopsis 13.4. -/
private theorem weylShear_image_Ioi :
    weylShear '' (Ioi 0 ×ˢ Ioi 0) = {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [mem_prod, mem_Ioi, mem_Ioi] at hq
    exact ⟨hq.2, lt_add_of_pos_left q.2 hq.1⟩
  · intro hp
    refine ⟨(p.2 - p.1, p.1), ?_, ?_⟩
    · rw [mem_prod, mem_Ioi, mem_Ioi]
      exact ⟨sub_pos.mpr hp.2, hp.1⟩
    · simp [sub_add_cancel]

/-- The kernel `(u - s)^{α - 1} s^{β - 1}` on `{0 < s < u}`, as a function of `(s, u)`, and `0`
elsewhere. GAPS entry 13.4; synopsis 13.4. -/
private def weylTriangleKernel (α β : ℂ) (p : ℝ × ℝ) : ℂ :=
  if 0 < p.1 ∧ p.1 < p.2 then
    ((p.2 - p.1 : ℝ) : ℂ) ^ (α - 1) * ((p.1 : ℝ) : ℂ) ^ (β - 1)
  else 0

private theorem measurable_weylTriangleKernel (α β : ℂ) :
    Measurable (weylTriangleKernel α β) := by
  unfold weylTriangleKernel
  refine Measurable.ite measurableSet_weylTriangle ?_ measurable_const
  fun_prop

/-- The section of the triangle kernel integrates to the real Beta weight. GAPS entry 13.4;
synopsis 13.4. -/
private theorem integral_norm_weylTriangleKernel {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re)
    {u : ℝ} (hu : 0 < u) :
    ∫ s in Ioi 0, ‖weylTriangleKernel α β (s, u)‖ =
      Real.Gamma α.re * Real.Gamma β.re / Real.Gamma (α.re + β.re) *
        u ^ (α.re + β.re - 1) := by
  have hinter : Ioi (0 : ℝ) ∩ Ioo 0 u = Ioo 0 u := by
    ext s
    simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, h⟩⟩
  have hind : (fun s ↦ ‖weylTriangleKernel α β (s, u)‖) =
      (Ioo 0 u).indicator (fun s ↦ (u - s) ^ (α.re - 1) * s ^ (β.re - 1)) := by
    funext s
    by_cases hs : 0 < s ∧ s < u
    · rw [indicator_of_mem (mem_Ioo.mpr hs), weylTriangleKernel, ite_eq_left hs, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hs.2),
        Complex.norm_cpow_eq_rpow_re_of_pos hs.1, Complex.sub_re, Complex.sub_re,
        Complex.one_re]
    · rw [indicator_of_notMem (by rwa [mem_Ioo] : s ∉ Ioo 0 u), weylTriangleKernel,
        ite_eq_right hs, norm_zero]
  have hr := integral_Ioo_sub_rpow_mul_sub_rpow hα hβ hu
  simp only [sub_zero] at hr
  rw [hind, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_comm, hinter, hr]

/-- The complex Beta slice of the triangle kernel. GAPS entry 13.4; synopsis 13.4. -/
private theorem integral_weylTriangleKernel {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re)
    {u : ℝ} (hu : 0 < u) :
    ∫ s in Ioi (0 : ℝ), weylTriangleKernel α β (s, u) =
      Complex.Gamma α * Complex.Gamma β / Complex.Gamma (α + β) *
        ((u : ℝ) : ℂ) ^ (α + β - 1) := by
  have hinter : Ioi (0 : ℝ) ∩ Ioo 0 u = Ioo 0 u := by
    ext s
    simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, h⟩⟩
  have hind : (fun s ↦ weylTriangleKernel α β (s, u)) = (Ioo 0 u).indicator
      (fun s ↦ ((u - s : ℝ) : ℂ) ^ (α - 1) * ((s : ℝ) : ℂ) ^ (β - 1)) := by
    funext s
    by_cases hs : 0 < s ∧ s < u
    · simp [weylTriangleKernel, hs]
    · rw [weylTriangleKernel, ite_eq_right hs, indicator_of_notMem (by rwa [mem_Ioo])]
  have hbeta := integral_sub_cpow_mul_sub_cpow hα hβ hu
  simp only [sub_zero] at hbeta
  rw [hind, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_comm, hinter, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hu.le, hbeta]

omit [CompleteSpace E] in
/-- Absolute integrability of `(u - s)^{α - 1} s^{β - 1} • f(x + u)` on the quadrant, from the
weight `u^{re(α+β) - 1} ‖f(x + u)‖`. GAPS entry 13.4; synopsis 13.4. -/
private theorem integrable_weylTriangleKernel_smul {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re)
    {x : ℝ} {f : ℝ → E} (hm : AEStronglyMeasurable f)
    (hf : IntegrableOn (fun t ↦ t ^ (α.re + β.re - 1) * ‖f (x + t)‖) (Ioi 0)) :
    Integrable (fun p : ℝ × ℝ ↦ weylTriangleKernel α β p • f (x + p.2))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  set μ := volume.restrict (Ioi (0 : ℝ))
  set C := Real.Gamma α.re * Real.Gamma β.re / Real.Gamma (α.re + β.re)
  have hC : 0 < C := div_pos (mul_pos (Real.Gamma_pos_of_pos hα) (Real.Gamma_pos_of_pos hβ))
    (Real.Gamma_pos_of_pos (add_pos hα hβ))
  have hm' : AEStronglyMeasurable (fun u ↦ f (x + u)) μ :=
    (hm.comp_measurePreserving (measurePreserving_add_left volume x)).mono_measure
      Measure.restrict_le_self
  refine integrable_prod_smul_of_integral_norm (measurable_weylTriangleKernel α β) hm'
    (w := fun u ↦ C * u ^ (α.re + β.re - 1)) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    refine ⟨Integrable.of_integral_ne_zero ?_, integral_norm_weylTriangleKernel hα hβ hu⟩
    rw [integral_norm_weylTriangleKernel hα hβ hu]
    exact (mul_pos hC (Real.rpow_pos_of_pos hu _)).ne'
  · exact (hf.const_mul C).congr (ae_of_all _ fun _ ↦ by simp [mul_assoc])

/-- The iterated triangle integral is the Beta weight times `u^{α+β-1} • f(x + u)`.
GAPS entry 13.4; synopsis 13.4. -/
private theorem integral_weylTriangleKernel_beta {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re)
    {x : ℝ} (f : ℝ → E)
    (hH : Integrable (fun p : ℝ × ℝ ↦ weylTriangleKernel α β p • f (x + p.2))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))) :
    ∫ p, weylTriangleKernel α β p • f (x + p.2)
        ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) =
      (Complex.Gamma α * Complex.Gamma β / Complex.Gamma (α + β)) •
        ∫ u in Ioi 0, ((u : ℝ) : ℂ) ^ (α + β - 1) • f (x + u) := by
  set μ := volume.restrict (Ioi (0 : ℝ))
  rw [integral_prod_symm _ hH]
  have hpt : ∀ u ∈ Ioi (0 : ℝ), ∫ s, weylTriangleKernel α β (s, u) • f (x + u) ∂μ =
      (Complex.Gamma α * Complex.Gamma β / Complex.Gamma (α + β)) •
        (((u : ℝ) : ℂ) ^ (α + β - 1) • f (x + u)) := by
    intro u hu
    rw [integral_smul_const, integral_weylTriangleKernel hα hβ hu, mul_smul]
  have hcongr : (fun u ↦ ∫ s, weylTriangleKernel α β (s, u) • f (x + u) ∂μ) =ᵐ[μ]
      fun u ↦ (Complex.Gamma α * Complex.Gamma β / Complex.Gamma (α + β)) •
        (((u : ℝ) : ℂ) ^ (α + β - 1) • f (x + u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using hpt u hu
  rw [integral_congr_ae hcongr, integral_smul]

omit [CompleteSpace E] in
/-- Shearing identifies the quadrant integrand `t^{α-1} s^{β-1} • f(x + t + s)` with the triangle
kernel, and preserves the integral. GAPS entry 13.4; synopsis 13.4. -/
private theorem integral_weylQuadrant_eq_triangle {α β : ℂ} {x : ℝ} {f : ℝ → E}
    (hH : Integrable (fun p : ℝ × ℝ ↦ weylTriangleKernel α β p • f (x + p.2))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))) :
    Integrable (fun p : ℝ × ℝ ↦
        (((p.1 : ℝ) : ℂ) ^ (α - 1) * ((p.2 : ℝ) : ℂ) ^ (β - 1)) • f (x + p.1 + p.2))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) ∧
    ∫ p, weylTriangleKernel α β p • f (x + p.2)
        ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) =
      ∫ p, (((p.1 : ℝ) : ℂ) ^ (α - 1) * ((p.2 : ℝ) : ℂ) ^ (β - 1)) • f (x + p.1 + p.2)
        ∂((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  set μ := volume.restrict (Ioi (0 : ℝ)) with hμdef
  set H : ℝ × ℝ → E := fun p ↦ weylTriangleKernel α β p • f (x + p.2)
  set G : ℝ × ℝ → E := fun p ↦
    (((p.1 : ℝ) : ℂ) ^ (α - 1) * ((p.2 : ℝ) : ℂ) ^ (β - 1)) • f (x + p.1 + p.2)
  set quad : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0 with hquad
  set tri : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2}
  have hμ : μ.prod μ = (volume.prod volume).restrict quad := by
    rw [hμdef, hquad, Measure.prod_restrict]
  have hHquad : IntegrableOn H quad (volume.prod volume) := by
    rw [IntegrableOn, ← hμ]; exact hH
  have hsub : tri ⊆ quad := fun p hp ↦ ⟨hp.1, hp.1.trans hp.2⟩
  have htri : IntegrableOn H tri (volume.prod volume) := hHquad.mono_set hsub
  have hmp : MeasurePreserving (⇑weylShear) (volume.prod volume) (volume.prod volume) :=
    (measurePreserving_prod_add_swap_right (volume : Measure ℝ) volume).congr
      weylShear.measurable (ae_of_all _ fun p ↦ by simp [weylShear_apply])
  have hOn : IntegrableOn (H ∘ ⇑weylShear) quad (volume.prod volume) :=
    (hmp.integrableOn_image weylShear.measurableEmbedding (s := quad)).mp
      (by rwa [weylShear_image_Ioi])
  have heq : EqOn (H ∘ ⇑weylShear) G quad := by
    intro p hp
    rw [mem_prod, mem_Ioi, mem_Ioi] at hp
    have hlt : p.2 < p.1 + p.2 := lt_add_of_pos_left _ hp.1
    have hc : 0 < (weylShear p).1 ∧ (weylShear p).1 < (weylShear p).2 := by
      rw [weylShear_apply]; exact ⟨hp.2, hlt⟩
    simp only [Function.comp_apply, H, G, weylTriangleKernel]
    rw [ite_eq_left hc]
    simp [weylShear_apply, add_sub_cancel_right, add_assoc]
  refine ⟨?_, ?_⟩
  · have hGquad : IntegrableOn G quad (volume.prod volume) :=
      hOn.congr_fun heq (measurableSet_Ioi.prod measurableSet_Ioi)
    rwa [IntegrableOn, ← hμ] at hGquad
  · have hzero : ∀ p ∈ quad \ tri, H p = 0 := by
      intro p hp
      have hnot : ¬ (0 < p.1 ∧ p.1 < p.2) := hp.2
      simp [H, weylTriangleKernel, ite_eq_right hnot, zero_smul]
    have hint := hmp.setIntegral_image_emb weylShear.measurableEmbedding H quad
    rw [weylShear_image_Ioi] at hint
    have hset : MeasurableSet quad := by rw [hquad]; exact measurableSet_Ioi.prod measurableSet_Ioi
    have hHtri :
        ∫ p in quad, H p ∂(volume.prod volume) = ∫ p in tri, H p ∂(volume.prod volume) :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hset hsub hzero
    have hHG : ∫ p in quad, (H ∘ ⇑weylShear) p ∂(volume.prod volume) =
        ∫ p in quad, G p ∂(volume.prod volume) := setIntegral_congr_fun hset heq
    calc ∫ p, H p ∂(μ.prod μ) = ∫ p in quad, H p ∂(volume.prod volume) := by rw [← hμ]
      _ = ∫ p in tri, H p ∂(volume.prod volume) := hHtri
      _ = ∫ p in quad, (H ∘ ⇑weylShear) p ∂(volume.prod volume) := hint
      _ = ∫ p in quad, G p ∂(volume.prod volume) := hHG
      _ = ∫ p, G p ∂(μ.prod μ) := by rw [← hμ]

omit [CompleteSpace E] in
/-- For each `t > 0`, the inner integral in `s` is `Γ(β)` times the order-`β` Weyl integrand.
GAPS entry 13.4; synopsis 13.4. -/
private theorem integral_weylProduct_inner {α β : ℂ} (hβ : 0 < β.re) {t x : ℝ} (_ht : 0 < t)
    (f : ℝ → E) :
    ∫ s in Ioi 0, (((t : ℝ) : ℂ) ^ (α - 1) * ((s : ℝ) : ℂ) ^ (β - 1)) • f (x + t + s) =
      (Complex.Gamma β) • (((t : ℝ) : ℂ) ^ (α - 1) • weylIntegral β f (x + t)) := by
  rw [weylIntegral_def]
  have hpull : ∫ s in Ioi 0,
      (((t : ℝ) : ℂ) ^ (α - 1) * ((s : ℝ) : ℂ) ^ (β - 1)) • f (x + t + s) =
      ((t : ℝ) : ℂ) ^ (α - 1) •
        ∫ s in Ioi 0, ((s : ℝ) : ℂ) ^ (β - 1) • f (x + t + s) := by
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
    rw [mul_smul]
  symm
  calc (Complex.Gamma β) • (((t : ℝ) : ℂ) ^ (α - 1) •
        ((Complex.Gamma β)⁻¹ • ∫ s in Ioi 0, ((s : ℝ) : ℂ) ^ (β - 1) • f (x + t + s)))
      = ((t : ℝ) : ℂ) ^ (α - 1) •
          ∫ s in Ioi 0, ((s : ℝ) : ℂ) ^ (β - 1) • f (x + t + s) := by
        rw [smul_smul, smul_smul, mul_assoc, mul_left_comm,
          mul_inv_cancel₀ (Complex.Gamma_ne_zero_of_re_pos hβ), mul_one]
    _ = _ := hpull.symm

/-- The semigroup law of the Weyl integral: for `0 < re α`, `0 < re β`, `x > 0` and an a.e.
strongly measurable `f` with `∫_0^∞ t^{re (α+β) - 1} ‖f(x + t)‖ dt < ∞`,
`I^α_- I^β_- f (x) = I^{α+β}_- f (x)`. Synopsis 13.4; GAPS entry 13.4(ii); Rubin, (2.2.8),
p. 42; Debnath–Bhatta, (8.5.7), p. 382. -/
theorem weylIntegral_weylIntegral {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) {x : ℝ}
    (hx : 0 < x) {f : ℝ → E} (hm : AEStronglyMeasurable f)
    (hf : IntegrableOn (fun t ↦ t ^ (α.re + β.re - 1) * ‖f (x + t)‖) (Ioi 0)) :
    weylIntegral α (weylIntegral β f) x = weylIntegral (α + β) f x := by
  -- The synopsis states the identity for `x > 0`; the integral comparison does not use the sign.
  have _ : 0 < x := hx
  set μ := volume.restrict (Ioi (0 : ℝ))
  set G : ℝ × ℝ → E := fun p ↦
    (((p.1 : ℝ) : ℂ) ^ (α - 1) * ((p.2 : ℝ) : ℂ) ^ (β - 1)) • f (x + p.1 + p.2)
  have hH := integrable_weylTriangleKernel_smul hα hβ hm hf
  obtain ⟨hG, hInt⟩ := integral_weylQuadrant_eq_triangle (f := f) hH
  have hBeta := integral_weylTriangleKernel_beta hα hβ f hH
  have hOuter : ∫ p, G p ∂(μ.prod μ) =
      (Complex.Gamma β) •
        ∫ t in Ioi 0, ((t : ℝ) : ℂ) ^ (α - 1) • weylIntegral β f (x + t) := by
    rw [integral_prod _ hG]
    have hpt : (fun t ↦ ∫ s, G (t, s) ∂μ) =ᵐ[μ] fun t ↦
        (Complex.Gamma β) • (((t : ℝ) : ℂ) ^ (α - 1) • weylIntegral β f (x + t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simpa [G] using integral_weylProduct_inner hβ ht f
    rw [integral_congr_ae hpt, integral_smul]
  have hαβ : 0 < (α + β).re := by simp; linarith
  rw [weylIntegral_def, weylIntegral_def]
  have hback : ∫ t in Ioi 0, ((t : ℝ) : ℂ) ^ (α - 1) • weylIntegral β f (x + t) =
      (Complex.Gamma β)⁻¹ • ∫ p, G p ∂(μ.prod μ) := by
    calc ∫ t in Ioi 0, ((t : ℝ) : ℂ) ^ (α - 1) • weylIntegral β f (x + t)
        = (Complex.Gamma β)⁻¹ • ((Complex.Gamma β) •
            ∫ t in Ioi 0, ((t : ℝ) : ℂ) ^ (α - 1) • weylIntegral β f (x + t)) := by
          rw [smul_smul, inv_mul_cancel₀ (Complex.Gamma_ne_zero_of_re_pos hβ), one_smul]
      _ = (Complex.Gamma β)⁻¹ • ∫ p, G p ∂(μ.prod μ) := by rw [hOuter]
  rw [hback, ← hInt, hBeta, smul_smul, smul_smul]
  congr 1
  field_simp [Complex.Gamma_ne_zero_of_re_pos hα, Complex.Gamma_ne_zero_of_re_pos hβ,
    Complex.Gamma_ne_zero_of_re_pos hαβ]

omit [CompleteSpace E] in
/-- The Weyl integral through the inversion `y ↦ 1/y`: for `x > 0` and every `α`,
`I^α_- f (x) = x^{α-1} I^α_{0+} f₁ (1/x)` with `f₁ (y) = y^{-α-1} f (1/y)`, both sides as Bochner
integrals (they converge together or are both the junk value). Synopsis 13.4; GAPS entry
13.4(iii); Rubin, (2.2.3), p. 40. -/
theorem weylIntegral_eq_riemannLiouvilleIntegral_inv (α : ℂ) (f : ℝ → E) {x : ℝ}
    (hx : 0 < x) :
    weylIntegral α f x = ((x : ℝ) : ℂ) ^ (α - 1) •
      riemannLiouvilleIntegral α 0 (fun y ↦ ((y : ℝ) : ℂ) ^ (-α - 1) • f y⁻¹) x⁻¹ := by
  set φ : ℝ → ℝ := fun y ↦ y⁻¹ - x
  set φ' : ℝ → ℝ := fun y ↦ -(y ^ 2)⁻¹
  have himg : φ '' Ioo 0 x⁻¹ = Ioi 0 := image_inv_sub_Ioo hx
  have hder : ∀ y ∈ Ioo 0 x⁻¹, HasDerivWithinAt φ (φ' y) (Ioo 0 x⁻¹) y := by
    intro y hy
    simpa [φ, φ'] using
      (hasDerivWithinAt_inv hy.1.ne' (Ioo 0 x⁻¹)).sub_const x
  have hinj : InjOn φ (Ioo 0 x⁻¹) := by
    intro y₁ hy₁ y₂ hy₂ h
    have : y₁⁻¹ = y₂⁻¹ := by simpa [φ] using h
    rw [← inv_inv y₁, ← inv_inv y₂, this]
  have hint := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder hinj
    (fun t : ℝ ↦ ((t : ℝ) : ℂ) ^ (α - 1) • f (x + t))
  rw [himg] at hint
  have hint' :
      ∫ t in Ioi (0 : ℝ), ((t : ℝ) : ℂ) ^ (α - 1) • f (x + t) =
        ((x : ℝ) : ℂ) ^ (α - 1) • ∫ y in Ioo 0 x⁻¹,
          (((x⁻¹ - y : ℝ) : ℂ) ^ (α - 1)) • (((y : ℝ) : ℂ) ^ (-α - 1) • f y⁻¹) := by
    rw [hint]
    refine Eq.trans (setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_) (integral_smul _ _)
    have habs : |φ' y| = (y ^ 2)⁻¹ := by
      simp [φ', abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg y))]
    rw [habs]
    have hφ : φ y = y⁻¹ - x := by simp [φ]
    have hxφ : x + φ y = y⁻¹ := by simp [φ]
    rw [hφ, hxφ]
    exact smul_weyl_pull hx hy (f y⁻¹)
  rw [weylIntegral_def, riemannLiouvilleIntegral_def, hint', ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (inv_pos.mpr hx).le, smul_smul, mul_comm, ← smul_smul]

/-- The integrand `f(x) (x - y)^{α - 1} φ(y)` on `{0 < y < x}`, and `0` elsewhere.
GAPS entry 13.4(iv). -/
private def dualityKernel (α : ℂ) (f φ : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  if 0 < p.2 ∧ p.2 < p.1 then f p.1 * ((p.1 - p.2 : ℝ) : ℂ) ^ (α - 1) * φ p.2 else 0

/-- The triangle integrand is integrable on the plane when its norm is integrable on the triangle.
GAPS entry 13.4(iv). -/
private theorem integrable_dualityKernel {α : ℂ} {f φ : ℝ → ℂ}
    (hfm : AEStronglyMeasurable f) (hφm : AEStronglyMeasurable φ)
    (h : IntegrableOn (fun p : ℝ × ℝ ↦ ‖f p.1‖ * (p.1 - p.2) ^ (α.re - 1) * ‖φ p.2‖)
      {p | 0 < p.2 ∧ p.2 < p.1}) :
    Integrable (dualityKernel α f φ) := by
  have hs := measurableSet_dualityTriangle
  have hK : Measurable fun p : ℝ × ℝ ↦
      if 0 < p.2 ∧ p.2 < p.1 then ((p.1 - p.2 : ℝ) : ℂ) ^ (α - 1) else 0 := by
    refine Measurable.ite hs ?_ measurable_const
    fun_prop
  have hAESM : AEStronglyMeasurable (dualityKernel α f φ) := by
    have heq : dualityKernel α f φ = fun p ↦
        (if 0 < p.2 ∧ p.2 < p.1 then ((p.1 - p.2 : ℝ) : ℂ) ^ (α - 1) else 0) *
          (f p.1 * φ p.2) := by
      ext p
      by_cases hp : 0 < p.2 ∧ p.2 < p.1
      · rw [dualityKernel, ite_eq_left hp]
        simp only [ite_eq_left hp]
        ring
      · simp only [dualityKernel, ite_eq_right hp, zero_mul]
    rw [heq]
    exact hK.aestronglyMeasurable.mul (hfm.comp_fst.mul hφm.comp_snd)
  refine (integrable_norm_iff hAESM).mp ?_
  have hnorm : (fun p ↦ ‖dualityKernel α f φ p‖) =
      {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}.indicator
        (fun p ↦ ‖f p.1‖ * (p.1 - p.2) ^ (α.re - 1) * ‖φ p.2‖) := by
    ext p
    by_cases hp : 0 < p.2 ∧ p.2 < p.1
    · rw [indicator_of_mem hp, dualityKernel, ite_eq_left hp, norm_mul, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hp.2),
        Complex.sub_re, Complex.one_re]
    · rw [indicator_of_notMem hp, dualityKernel, ite_eq_right hp, norm_zero]
  rw [hnorm, integrable_indicator_iff hs]
  exact h

/-- The `x`-section of the duality kernel is the Riemann–Liouville integrand.
GAPS entry 13.4(iv). -/
private theorem integral_fst_dualityKernel {α : ℂ} {f φ : ℝ → ℂ} {x : ℝ} (hx : 0 < x) :
    ∫ y, dualityKernel α f φ (x, y) =
      f x * ∫ y in (0 : ℝ)..x, ((x - y : ℝ) : ℂ) ^ (α - 1) * φ y := by
  have hW : (fun y ↦ dualityKernel α f φ (x, y)) =
      (Ioo 0 x).indicator (fun y ↦ f x * (((x - y : ℝ) : ℂ) ^ (α - 1) * φ y)) := by
    funext y
    by_cases hy : y ∈ Ioo 0 x
    · have hy' := hy
      rw [mem_Ioo] at hy'
      rw [indicator_of_mem hy, dualityKernel, ite_eq_left ⟨hy'.1, hy'.2⟩, mul_assoc]
    · rw [indicator_of_notMem hy, dualityKernel]
      split_ifs with h
      · exact absurd (mem_Ioo.mpr h) hy
      · rfl
  rw [hW, integral_indicator measurableSet_Ioo, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.le]

/-- The `y`-section of the duality kernel is the translated Weyl integrand.
GAPS entry 13.4(iv). -/
private theorem integral_snd_dualityKernel {α : ℂ} {f φ : ℝ → ℂ} {y : ℝ} (hy : 0 < y) :
    ∫ x, dualityKernel α f φ (x, y) =
      φ y * ∫ x in Ioi y, ((x - y : ℝ) : ℂ) ^ (α - 1) * f x := by
  have hW : (fun x ↦ dualityKernel α f φ (x, y)) =
      (Ioi y).indicator (fun x ↦ f x * ((x - y : ℝ) : ℂ) ^ (α - 1) * φ y) := by
    funext x
    by_cases hx : x ∈ Ioi y
    · rw [indicator_of_mem hx, dualityKernel]
      rw [mem_Ioi] at hx
      rw [ite_eq_left ⟨hy, hx⟩]
    · rw [indicator_of_notMem hx, dualityKernel]
      split_ifs with h
      · exact absurd (mem_Ioi.mpr h.2) hx
      · rfl
  rw [hW, integral_indicator measurableSet_Ioi, integral_mul_const,
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ mul_comm (f x) _, mul_comm]

/-- An `x`-section off the half-line vanishes. GAPS entry 13.4(iv). -/
private theorem integral_dualityKernel_fst_of_not_pos {α : ℂ} {f φ : ℝ → ℂ} {x : ℝ}
    (hx : x ∉ Ioi 0) : ∫ y, dualityKernel α f φ (x, y) = 0 := by
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
  have hx' : ¬ 0 < x := by simpa [mem_Ioi] using hx
  by_cases h : 0 < y ∧ y < x
  · exact absurd (h.1.trans h.2) hx'
  · simp [dualityKernel, h]

/-- A `y`-section off the half-line vanishes. GAPS entry 13.4(iv). -/
private theorem integral_dualityKernel_snd_of_not_pos {α : ℂ} {f φ : ℝ → ℂ} {y : ℝ}
    (hy : y ∉ Ioi 0) : ∫ x, dualityKernel α f φ (x, y) = 0 := by
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
  have hy' : ¬ 0 < y := by simpa [mem_Ioi] using hy
  by_cases h : 0 < y ∧ y < x
  · exact absurd h.1 hy'
  · simp [dualityKernel, h]

/-- Duality of the left and right integrals on the half-line: if the triangle integrand
`‖f(x)‖ (x - y)^{re α - 1} ‖φ(y)‖` is integrable on `{0 < y < x}`, then
`∫_0^∞ f(x) I^α_{0+} φ(x) dx = ∫_0^∞ φ(x) I^α_- f(x) dx`. Synopsis 13.4; GAPS entry 13.4(iv);
Rubin, (2.2.10), p. 42. -/
theorem integral_mul_riemannLiouvilleIntegral_eq {α : ℂ} (hα : 0 < α.re) {f φ : ℝ → ℂ}
    (hfm : AEStronglyMeasurable f) (hφm : AEStronglyMeasurable φ)
    (h : IntegrableOn (fun p : ℝ × ℝ ↦ ‖f p.1‖ * (p.1 - p.2) ^ (α.re - 1) * ‖φ p.2‖)
      {p | 0 < p.2 ∧ p.2 < p.1}) :
    ∫ x in Ioi 0, f x * riemannLiouvilleIntegral α 0 φ x =
      ∫ x in Ioi 0, φ x * weylIntegral α f x := by
  have _hα : 0 < α.re := hα
  have hG := integrable_dualityKernel hfm hφm h
  have hL : ∫ x in Ioi 0, f x * riemannLiouvilleIntegral α 0 φ x =
      (Complex.Gamma α)⁻¹ * ∫ x, ∫ y, dualityKernel α f φ (x, y) := by
    have hpt : ∀ x ∈ Ioi 0, f x * riemannLiouvilleIntegral α 0 φ x =
        (Complex.Gamma α)⁻¹ * ∫ y, dualityKernel α f φ (x, y) := by
      intro x hx
      rw [riemannLiouvilleIntegral_def, smul_eq_mul]
      have hI : ∫ y in (0 : ℝ)..x, ((x - y : ℝ) : ℂ) ^ (α - 1) • φ y =
          ∫ y in (0 : ℝ)..x, ((x - y : ℝ) : ℂ) ^ (α - 1) * φ y :=
        intervalIntegral.integral_congr fun _ _ ↦ smul_eq_mul _ _
      rw [hI, integral_fst_dualityKernel (mem_Ioi.mp hx), mul_left_comm]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
    exact congrArg (fun z ↦ (Complex.Gamma α)⁻¹ * z)
      (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx ↦ integral_dualityKernel_fst_of_not_pos hx))
  have hR : ∫ y in Ioi 0, φ y * weylIntegral α f y =
      (Complex.Gamma α)⁻¹ * ∫ y, ∫ x, dualityKernel α f φ (x, y) := by
    have hpt : ∀ y ∈ Ioi 0, φ y * weylIntegral α f y =
        (Complex.Gamma α)⁻¹ * ∫ x, dualityKernel α f φ (x, y) := by
      intro y hy
      rw [weylIntegral_def, smul_eq_mul, integral_weyl_shift α y f]
      have hI : ∫ x in Ioi y, ((x - y : ℝ) : ℂ) ^ (α - 1) • f x =
          ∫ x in Ioi y, ((x - y : ℝ) : ℂ) ^ (α - 1) * f x :=
        setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ smul_eq_mul _ _
      rw [hI, integral_snd_dualityKernel (mem_Ioi.mp hy), mul_left_comm]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
    exact congrArg (fun z ↦ (Complex.Gamma α)⁻¹ * z)
      (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy ↦ integral_dualityKernel_snd_of_not_pos hy))
  rw [hL, hR, integral_integral_swap (f := fun x y ↦ dualityKernel α f φ (x, y)) hG]

/-- The Weyl integral of an exponential: for `0 < re α`, `0 < re a` and every `x`,
`I^α_- [e^{-a y}] (x) = a^{-α} e^{-a x}` with the principal branch. Synopsis 13.4; GAPS entry
13.4(v); Rubin, Example 2.11, p. 40; Debnath–Bhatta, (8.5.3), p. 382. -/
theorem weylIntegral_exp {α a : ℂ} (hα : 0 < α.re) (ha : 0 < a.re) (x : ℝ) :
    weylIntegral α (fun y ↦ Complex.exp (-(a * y))) x = a ^ (-α) * Complex.exp (-(a * x)) := by
  rw [weylIntegral_def, smul_eq_mul]
  have h : ∫ t in Ioi (0 : ℝ), ((t : ℝ) : ℂ) ^ (α - 1) • Complex.exp (-(a * ((x + t : ℝ) : ℂ))) =
      Complex.exp (-(a * x)) * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (α - 1) * Complex.exp (-(a * t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [smul_eq_mul, Complex.ofReal_add, mul_add, neg_add, Complex.exp_add]
    ring
  rw [h, Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hα ha]
  field_simp [Complex.Gamma_ne_zero_of_re_pos hα]

/-- The Weyl integral of a power: for `0 < re α < re μ` and `x > 0`,
`I^α_- [y^{-μ}] (x) = Γ(μ - α) / Γ(μ) · x^{α-μ}`. Synopsis 13.4; GAPS entry 13.4(v); Rubin,
p. 41; Debnath–Bhatta, (8.5.4), p. 382. -/
theorem weylIntegral_cpow_neg {α μ : ℂ} (hα : 0 < α.re) (hαμ : α.re < μ.re) {x : ℝ}
    (hx : 0 < x) :
    weylIntegral α (fun y ↦ ((y : ℝ) : ℂ) ^ (-μ)) x =
      Complex.Gamma (μ - α) / Complex.Gamma μ * ((x : ℝ) : ℂ) ^ (α - μ) := by
  have hb : 0 < (μ - α).re := by simp; linarith
  have h := Complex.integral_cpow_mul_add_cpow hα hb hx
  rw [show α + (μ - α) = μ by ring, show -(μ - α) = α - μ by ring] at h
  rw [weylIntegral_def, smul_eq_mul]
  simp only [smul_eq_mul]
  rw [h]
  field_simp [Complex.Gamma_ne_zero_of_re_pos hα]

end SFIT.FractionalIntegral
