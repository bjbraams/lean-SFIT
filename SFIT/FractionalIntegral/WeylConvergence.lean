/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.FractionalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Weighted tail criteria for the Weyl integral

GAPS and Synopsis 13.4(i), Rubin, Lemma 2.12, p. 41. For positive real order, weighted
integrability implies almost-everywhere absolute convergence of the shifted integral.
For nonnegative data the converse divergence comparison works at every real order.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace SFIT.FractionalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

open Complex

/-- Translation `t ↦ x + t` moves the Weyl kernel onto `(x, ∞)`. GAPS and Synopsis 13.4(i). -/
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

/-- A divergent weighted integral on `(a, ∞)` stays divergent on every tail `(c, ∞)`.
GAPS and Synopsis 13.4(i). -/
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
GAPS and Synopsis 13.4. -/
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
GAPS and Synopsis 13.4. -/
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
/-- The scalar weight of an a.e. representative is integrable on `(a, ∞)`. GAPS entry 13.4.
Synopsis 13.4. -/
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
integrable. GAPS and Synopsis 13.4. -/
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
GAPS and Synopsis 13.4. -/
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
/-- The same translation for a half-line. GAPS and Synopsis 13.4. -/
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
stays inside `(a, N + 1]`. GAPS and Synopsis 13.4. -/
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
GAPS and Synopsis 13.4. -/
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
GAPS and Synopsis 13.4. -/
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
/-- The head `0 < t ≤ 1`, integrated in `x` over `(a, N]`, is finite. GAPS and Synopsis 13.4. -/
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
/-- The head is finite for a.e. `x > a`. GAPS and Synopsis 13.4. -/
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
/-- A scalar Weyl slice is integrable once its head and tail are finite. GAPS and Synopsis 13.4. -/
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
with `f` when the representative does. GAPS and Synopsis 13.4. -/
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

omit [CompleteSpace E] in
/-- Almost-everywhere finiteness of the Weyl integral: for real `α`, `a > 0` and `f` with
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

/-- Divergence of the Weyl integral: for real `α`, `a > 0` and a nonnegative `f` that is
locally integrable on `[a, ∞)` with `∫_a^∞ f(y) y^{α-1} dy = ∞`, the integral
`∫_0^∞ t^{α-1} f(x + t) dt` is infinite for every `x ≥ a`. Synopsis 13.4; GAPS entry 13.4(i);
Rubin, Lemma 2.12, p. 41. -/
theorem lintegral_weylIntegrand_eq_top {α a : ℝ} (ha : 0 < a) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f) (hloc : ∀ X, ∫⁻ y in Ioc a X, f y < ⊤)
    (hdiv : ∫⁻ y in Ioi a, ENNReal.ofReal (y ^ (α - 1)) * f y = ⊤) {x : ℝ} (hx : a ≤ x) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (α - 1)) * f (x + t) = ⊤ := by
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
      ring_nf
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

end SFIT.FractionalIntegral
