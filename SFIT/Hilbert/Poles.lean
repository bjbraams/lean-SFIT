/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Hilbert.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hilbert transforms of intervals and simple poles

GAPS and Synopsis 8.15. Integrating the truncated kernel on an interval gives the
logarithmic pair. For a pole off the real axis, the limits of the principal logarithm
at both ends give the multiplier `-i sgn(α)` on `(t + iα)⁻¹`.
King, *Hilbert Transforms*, Vol. 1, (5.88)–(5.90), p. 267.
-/

public section

open MeasureTheory Filter Set Complex
open scoped Real Topology ENNReal NNReal Interval

namespace SFIT.Hilbert

/-! ### Elementary pairs (synopsis 8.15) -/

/-- `∫_u^v (x - y)⁻¹ dy = log(|x - u|/|x - v|)` for `x ∉ [u, v]`. GAPS and Synopsis 8.15. -/
theorem integral_Ioc_inv_sub {u v x : ℝ} (huv : u ≤ v) (hx : x ∉ Icc u v) :
    ∫ y in Ioc u v, (x - y)⁻¹ = Real.log (|x - u| / |x - v|) := by
  have h0 : (0 : ℝ) ∉ [[x - v, x - u]] := by
    rw [uIcc_of_le (by linarith)]
    rintro ⟨h₁, h₂⟩
    exact hx ⟨by linarith, by linarith⟩
  rw [← intervalIntegral.integral_of_le huv,
    intervalIntegral.integral_comp_sub_left (fun t => t⁻¹) x, integral_inv h0, ← Real.log_abs,
    abs_div]

/-- `y ↦ (x - y)⁻¹` is integrable on `[u, v]` for `x ∉ [u, v]`. GAPS and Synopsis 8.15. -/
theorem integrableOn_inv_sub_Icc {u v x : ℝ} (hx : x ∉ Icc u v) :
    IntegrableOn (fun y => (x - y)⁻¹) (Icc u v) := by
  refine ContinuousOn.integrableOn_Icc
    ((continuousOn_const.sub continuousOn_id).inv₀ fun y hy h => hx ?_)
  have h' : x = y := sub_eq_zero.1 h
  rwa [h']

/-- The truncated integral of `y ↦ (x - y)⁻¹` over `[a, b]` for `x ∉ [a, b]` and `ε` below the
distance from `x` to `[a, b]`. GAPS and Synopsis 8.15. -/
theorem integral_inter_Icc_inv_sub_of_notMem {a b x ε : ℝ} (hab : a ≤ b) (hx : x ∉ Icc a b)
    (hεa : ε < |x - a|) (hεb : ε < |x - b|) :
    ∫ y in {y : ℝ | ε < |x - y|} ∩ Icc a b, (x - y)⁻¹ = Real.log (|x - a| / |x - b|) := by
  have hset : {y : ℝ | ε < |x - y|} ∩ Icc a b = Icc a b := by
    refine inter_eq_right.2 fun y hy => ?_
    simp only [mem_ofPred_eq]
    rcases lt_or_ge x a with hxa | hxa
    · rw [abs_of_neg (by linarith : x - a < 0)] at hεa
      rw [abs_sub_comm, abs_of_pos (by linarith [hy.1] : 0 < y - x)]
      linarith [hy.1]
    · have hxb : b < x := not_le.1 fun h => hx ⟨hxa, h⟩
      rw [abs_of_pos (by linarith : 0 < x - b)] at hεb
      rw [abs_of_pos (by linarith [hy.2] : 0 < x - y)]
      linarith [hy.2]
  rw [hset, integral_Icc_eq_integral_Ioc, integral_Ioc_inv_sub hab hx]

/-- The truncated integral of `y ↦ (x - y)⁻¹` over `[a, b]` for `a < x < b` and `ε` below the
distance from `x` to the endpoints: the singular parts cancel. GAPS and Synopsis 8.15. -/
theorem integral_inter_Icc_inv_sub_of_mem {a b x ε : ℝ} (hxa : a < x) (hxb : x < b)
    (hε : 0 < ε) (hεa : ε < |x - a|) (hεb : ε < |x - b|) :
    ∫ y in {y : ℝ | ε < |x - y|} ∩ Icc a b, (x - y)⁻¹ = Real.log (|x - a| / |x - b|) := by
  rw [abs_of_pos (by linarith : 0 < x - a)] at hεa ⊢
  rw [abs_of_neg (by linarith : x - b < 0)] at hεb ⊢
  have hset : {y : ℝ | ε < |x - y|} ∩ Icc a b = Ico a (x - ε) ∪ Ioc (x + ε) b := by
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_union, mem_Ico, mem_Ioc, lt_abs]
    constructor
    · rintro ⟨h | h, h₁, h₂⟩
      · exact Or.inl ⟨h₁, by linarith⟩
      · exact Or.inr ⟨by linarith, h₂⟩
    · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
      · exact ⟨Or.inl (by linarith), h₁, by linarith⟩
      · exact ⟨Or.inr (by linarith), by linarith, h₂⟩
  have hdisj : Disjoint (Ico a (x - ε)) (Ioc (x + ε) b) :=
    Set.disjoint_left.2 fun y h₁ h₂ => by linarith [h₁.2, h₂.1]
  have hi₁ : IntegrableOn (fun y => (x - y)⁻¹) (Ico a (x - ε)) :=
    (integrableOn_inv_sub_Icc fun h => by linarith [h.2]).mono_set Ico_subset_Icc_self
  have hi₂ : IntegrableOn (fun y => (x - y)⁻¹) (Ioc (x + ε) b) :=
    (integrableOn_inv_sub_Icc fun h => by linarith [h.1]).mono_set Ioc_subset_Icc_self
  rw [hset, setIntegral_union hdisj measurableSet_Ioc hi₁ hi₂, integral_Ico_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, integral_Ioc_inv_sub (by linarith) (fun h => by
      linarith [h.2]), integral_Ioc_inv_sub (by linarith) (fun h => by linarith [h.1]),
    sub_sub_cancel, show x - (x + ε) = -ε by ring, abs_neg, abs_of_pos hε,
    abs_of_pos (by linarith : 0 < x - a), abs_of_neg (by linarith : x - b < 0),
    Real.log_div (by linarith : (0 : ℝ) < x - a).ne' hε.ne',
    Real.log_div hε.ne' (by linarith : (0 : ℝ) < -(x - b)).ne',
    Real.log_div (by linarith : (0 : ℝ) < x - a).ne' (by linarith : (0 : ℝ) < -(x - b)).ne']
  ring

/-- Synopsis 8.15: for `a < b` and `x ≠ a, b`, the principal value of `𝟙_{[a, b]}` exists at `x`
and `H 𝟙_{[a, b]} (x) = π⁻¹ log(|x - a|/|x - b|)`, inside the interval as well as outside.
GAPS entry 8.15; Grafakos, *Classical Fourier Analysis*, Example 5.1.3, p. 315. -/
theorem hasHilbertTransformAt_indicator_Icc {a b x : ℝ} (hab : a < b) (ha : x ≠ a)
    (hb : x ≠ b) :
    HasHilbertTransformAt ((Icc a b).indicator (1 : ℝ → ℝ))
      (π⁻¹ * Real.log (|x - a| / |x - b|)) x := by
  have hδ : 0 < min |x - a| |x - b| :=
    lt_min (abs_pos.2 (sub_ne_zero.2 ha)) (abs_pos.2 (sub_ne_zero.2 hb))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε ⟨hε, hεδ⟩
  have hεa : ε < |x - a| := hεδ.trans_le (min_le_left _ _)
  have hεb : ε < |x - b| := hεδ.trans_le (min_le_right _ _)
  rw [hilbertTruncated, smul_eq_mul]
  congr 1
  have hint : ∀ y, (x - y)⁻¹ • (Icc a b).indicator (1 : ℝ → ℝ) y =
      (Icc a b).indicator (fun y => (x - y)⁻¹) y := by
    intro y; by_cases hy : y ∈ Icc a b <;> simp [hy]
  simp only [hint]
  rw [setIntegral_indicator measurableSet_Icc]
  by_cases hx : x ∈ Icc a b
  · exact (integral_inter_Icc_inv_sub_of_mem (lt_of_le_of_ne hx.1 (Ne.symm ha))
      (lt_of_le_of_ne hx.2 hb) hε hεa hεb).symm
  · exact (integral_inter_Icc_inv_sub_of_notMem hab.le hx hεa hεb).symm


/-- GAPS and Synopsis 8.15: `{u | ε < |u|}` is measurable. -/
theorem measurableSet_abs_gt (ε : ℝ) : MeasurableSet {u : ℝ | ε < |u|} := by
  simpa [zero_sub, abs_neg] using measurableSet_lt_abs_sub ε 0

/-- GAPS and Synopsis 8.15: the bounded symmetric truncation is measurable. -/
theorem measurableSet_abs_trunc (ε R : ℝ) :
    MeasurableSet {u : ℝ | ε < |u| ∧ |u| ≤ R} := by
  have hset : {u : ℝ | ε < |u| ∧ |u| ≤ R} =
      {u : ℝ | ε < |u|} ∩ Icc (-R) R := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, abs_le]
  rw [hset]
  exact (measurableSet_abs_gt ε).inter measurableSet_Icc

/-- GAPS and Synopsis 8.15: an odd scalar multiple of `u ↦ u⁻¹` integrates to `0` on a bounded set
symmetric about `0`. -/
theorem integral_abs_trunc_inv_smul_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : E) (ε R : ℝ) :
    ∫ u in {u : ℝ | ε < |u| ∧ |u| ≤ R}, u⁻¹ • c = 0 := by
  let S : Set ℝ := {u | ε < |u| ∧ |u| ≤ R}
  have hS : MeasurableSet S := measurableSet_abs_trunc ε R
  let g : ℝ → E := S.indicator fun u => u⁻¹ • c
  have hsym : ∀ u, u ∈ S ↔ -u ∈ S := by
    intro u
    simp only [S, mem_ofPred_eq, abs_neg]
  have hodd : ∀ u, g (-u) = -g u := by
    intro u
    by_cases hu : u ∈ S
    · have hnu : -u ∈ S := (hsym u).1 hu
      dsimp only [g]
      rw [indicator_of_mem hnu, indicator_of_mem hu, inv_neg, neg_smul]
    · have hnu : -u ∉ S := fun h => hu ((hsym u).2 h)
      dsimp only [g]
      rw [indicator_of_notMem hnu, indicator_of_notMem hu, neg_zero]
  have heq : ∫ u, g u = -∫ u, g u := by
    calc
      ∫ u, g u = ∫ u, g (-u) := (integral_neg_eq_self g volume).symm
      _ = ∫ u, -g u := integral_congr_ae (Eventually.of_forall hodd)
      _ = -∫ u, g u := integral_neg g
  have htwo : (2 : ℝ) • ∫ u, g u = 0 := by
    rw [two_smul]
    nth_rewrite 1 [heq]
    exact neg_add_cancel _
  rw [← integral_indicator hS,
    ← inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0) (∫ u, g u), htwo, smul_zero]

/-- GAPS and Synopsis 8.15: every doubly truncated Hilbert integral of a constant vanishes. -/
theorem hilbertTruncatedSymm_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) (ε R x : ℝ) : hilbertTruncatedSymm (fun _ : ℝ => c) ε R x = 0 := by
  rw [hilbertTruncatedSymm_def]
  let S : Set ℝ := {u | ε < |u| ∧ |u| ≤ R}
  have hS : MeasurableSet S := measurableSet_abs_trunc ε R
  have hset : {y : ℝ | ε < |x - y| ∧ |x - y| ≤ R} = {y | x - y ∈ S} := by
    ext y
    simp only [S, mem_ofPred_eq]
  have hs : MeasurableSet {y : ℝ | x - y ∈ S} :=
    hS.preimage (continuous_const.sub continuous_id).measurable
  have hpt : ∀ y, {y : ℝ | x - y ∈ S}.indicator (fun y => (x - y)⁻¹ • c) y =
      S.indicator (fun u => u⁻¹ • c) (x - y) := by
    intro y
    by_cases hy : x - y ∈ S
    · have hy' : y ∈ {y : ℝ | x - y ∈ S} := by simpa [mem_ofPred_eq] using hy
      rw [indicator_of_mem hy', indicator_of_mem hy]
    · have hy' : y ∉ {y : ℝ | x - y ∈ S} := by simpa [mem_ofPred_eq] using hy
      rw [indicator_of_notMem hy', indicator_of_notMem hy]
  rw [hset, ← integral_indicator hs]
  simp_rw [hpt]
  rw [integral_sub_left_eq_self (S.indicator fun u => u⁻¹ • c) volume x,
    integral_indicator hS, integral_abs_trunc_inv_smul_eq_zero, smul_zero]

/-- Synopsis 8.15: `H1 = 0` as a double limit of doubly truncated integrals (the doubly truncated
integrals of a constant vanish by symmetry). GAPS entry 8.15; King, *Hilbert Transforms*,
Vol. 1, (3.108), p. 102. -/
theorem hasHilbertTransformAtSymm_one (x : ℝ) :
    HasHilbertTransformAtSymm (fun _ : ℝ => (1 : ℝ)) 0 x := by
  have h0 : (fun p : ℝ × ℝ => hilbertTruncatedSymm (fun _ : ℝ => (1 : ℝ)) p.1 p.2 x) =
      fun _ => (0 : ℝ) := by
    funext p
    exact hilbertTruncatedSymm_const (1 : ℝ) p.1 p.2 x
  rw [HasHilbertTransformAtSymm, h0]
  exact tendsto_const_nhds

/-- GAPS and Synopsis 8.15: derivative of `log(z - t)` for `t` real and `z` off the real axis. -/
theorem hasDerivAt_log_sub {z : ℂ} (hz : z.im ≠ 0) (u : ℝ) :
    HasDerivAt (fun t : ℝ => log (z - ↑t)) (-(z - ↑u)⁻¹) u := by
  have him : (z - ↑u).im ≠ 0 := by simpa [sub_im, ofReal_im] using hz
  have hmem : z - ↑u ∈ slitPlane := mem_slitPlane_iff.2 (Or.inr him)
  have hconst : HasDerivAt (fun _ : ℝ => z) (0 : ℂ) u := hasDerivAt_const u z
  have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) u :=
    (hasDerivAt_id' u).ofReal_comp
  have hd : HasDerivAt (fun t : ℝ => z - ↑t) (-1) u := by
    have hsub := hconst.sub hid
    rw [zero_sub] at hsub
    exact hsub
  simpa [div_eq_mul_inv, neg_one_mul] using hd.clog_real hmem

/-- GAPS entry 8.15: `∫_a^b (z - u)⁻¹ du = log(z - a) - log(z - b)` for `z` off the real axis.
Synopsis 8.15. -/
theorem integral_inv_sub_eq_log_sub {z : ℂ} (hz : z.im ≠ 0) (a b : ℝ) :
    ∫ u in a..b, (z - ↑u)⁻¹ = log (z - ↑a) - log (z - ↑b) := by
  have hderiv : ∀ u ∈ uIcc a b,
      HasDerivAt (fun t : ℝ => log (z - ↑t)) (-(z - ↑u)⁻¹) u :=
    fun u _ => hasDerivAt_log_sub hz u
  have hint : IntervalIntegrable (fun u : ℝ => (z - ↑u)⁻¹) volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    refine Continuous.inv₀ (continuous_const.sub continuous_ofReal) ?_
    intro u h0
    have : (z - ↑u).im = 0 := by rw [h0, zero_im]
    exact hz (by simpa [sub_im, ofReal_im] using this)
  have hint' : IntervalIntegrable (fun u : ℝ => -(z - ↑u)⁻¹) volume a b := hint.neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint'
  have hsign : ∫ u in a..b, (z - ↑u)⁻¹ = -∫ u in a..b, -(z - ↑u)⁻¹ := by
    rw [intervalIntegral.integral_neg, neg_neg]
  rw [hsign, hftc, neg_sub]

/-- GAPS and Synopsis 8.15: `{ε < |u| ≤ R}` is the union of `(ε, R]` and `[-R, -ε)`. -/
theorem abs_trunc_eq_union {ε R : ℝ} (hε : 0 < ε) :
    {u : ℝ | ε < |u| ∧ |u| ≤ R} = Ioc ε R ∪ Ico (-R) (-ε) := by
  ext u
  simp only [mem_ofPred_eq, mem_union, mem_Ioc, mem_Ico]
  constructor
  · rintro ⟨hgt, hle⟩
    rcases le_or_gt 0 u with hu | hu
    · rw [abs_of_nonneg hu] at hgt hle
      exact Or.inl ⟨hgt, hle⟩
    · rw [abs_of_neg hu] at hgt hle
      exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨hgt, hle⟩ | ⟨hlow, hlt⟩)
    · rw [abs_of_pos (hε.trans hgt)]
      exact ⟨hgt, hle⟩
    · have hneg : u < 0 := by linarith
      rw [abs_of_neg hneg]
      exact ⟨by linarith, by linarith⟩

/-- GAPS and Synopsis 8.15: `(z - u)⁻¹` is integrable on a bounded symmetric truncation. -/
theorem integrableOn_inv_sub_abs_trunc {z : ℂ} (hz : z.im ≠ 0) (ε R : ℝ) :
    IntegrableOn (fun u : ℝ => (z - ↑u)⁻¹) {u | ε < |u| ∧ |u| ≤ R} := by
  have hcont : Continuous (fun u : ℝ => (z - ↑u)⁻¹) := by
    refine Continuous.inv₀ (continuous_const.sub continuous_ofReal) ?_
    intro u h0
    have : (z - ↑u).im = 0 := by rw [h0, zero_im]
    exact hz (by simpa [sub_im, ofReal_im] using this)
  refine (hcont.integrableOn_Icc (a := -|R|) (b := |R|)).mono_set ?_
  intro u hu
  have h : ε < |u| ∧ |u| ≤ R := by simpa [mem_ofPred_eq] using hu
  have hR0 : 0 ≤ R := (abs_nonneg u).trans h.2
  rw [mem_Icc, abs_of_nonneg hR0]
  exact abs_le.mp h.2

/-- GAPS and Synopsis 8.15: integral of `(z - u)⁻¹` over `{ε < |u| ≤ R}`. -/
theorem integral_abs_trunc_inv_sub {z : ℂ} (hz : z.im ≠ 0) {ε R : ℝ}
    (hε : 0 < ε) (hR : ε ≤ R) :
    ∫ u in {u : ℝ | ε < |u| ∧ |u| ≤ R}, (z - ↑u)⁻¹ =
      log (z - ↑ε) - log (z + ↑ε) + log (z + ↑R) - log (z - ↑R) := by
  have hset := abs_trunc_eq_union hε (R := R)
  have hdisj : Disjoint (Ioc ε R) (Ico (-R) (-ε)) := by
    refine disjoint_left.2 fun u hu1 hu2 => ?_
    linarith [hu1.1, hu2.2]
  have hcont : Continuous (fun u : ℝ => (z - ↑u)⁻¹) := by
    refine Continuous.inv₀ (continuous_const.sub continuous_ofReal) ?_
    intro u h0
    have : (z - ↑u).im = 0 := by rw [h0, zero_im]
    exact hz (by simpa [sub_im, ofReal_im] using this)
  have hi1 : IntegrableOn (fun u : ℝ => (z - ↑u)⁻¹) (Ioc ε R) := hcont.integrableOn_Ioc
  have hi2 : IntegrableOn (fun u : ℝ => (z - ↑u)⁻¹) (Ico (-R) (-ε)) :=
    hcont.integrableOn_Icc.mono_set Ico_subset_Icc_self
  rw [hset, setIntegral_union hdisj measurableSet_Ico hi1 hi2, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hR, ← intervalIntegral.integral_of_le (by linarith : -R ≤ -ε),
    integral_inv_sub_eq_log_sub hz, integral_inv_sub_eq_log_sub hz]
  simp only [ofReal_neg, sub_neg_eq_add]
  ring

/-- GAPS and Synopsis 8.15: partial fractions `u⁻¹ (z - u)⁻¹ = z⁻¹ (u⁻¹ + (z - u)⁻¹)`. -/
theorem inv_mul_inv_sub_eq {z u : ℂ} (hz : z ≠ 0) (hu : u ≠ 0) (hzu : z - u ≠ 0) :
    u⁻¹ * (z - u)⁻¹ = z⁻¹ * (u⁻¹ + (z - u)⁻¹) := by
  field_simp
  ring

/-- GAPS and Synopsis 8.15: `u ↦ u⁻¹` is integrable on `{ε < |u| ≤ R}` for `ε > 0`. -/
theorem integrableOn_coe_inv_abs_trunc {ε R : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun u : ℝ => (u : ℂ)⁻¹) {u | ε < |u| ∧ |u| ≤ R} := by
  have hK : IsCompact (Icc (-|R|) |R| ∩ {u : ℝ | ε ≤ |u|}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have hcont : ContinuousOn (fun u : ℝ => (u : ℂ)⁻¹)
      (Icc (-|R|) |R| ∩ {u | ε ≤ |u|}) := by
    refine ContinuousOn.inv₀ (continuous_ofReal.continuousOn.mono inter_subset_left) ?_
    intro u hu h0
    have hεu : ε ≤ |u| := by simpa [mem_ofPred_eq] using hu.2
    have hu0 : u = 0 := by exact_mod_cast h0
    rw [hu0, abs_zero] at hεu
    exact not_le_of_gt hε hεu
  refine (hcont.integrableOn_compact hK).mono_set ?_
  intro u hu
  have h : ε < |u| ∧ |u| ≤ R := by simpa [mem_ofPred_eq] using hu
  have hR0 : 0 ≤ R := (abs_nonneg u).trans h.2
  refine ⟨?_, by simpa [mem_ofPred_eq] using h.1.le⟩
  rw [mem_Icc, abs_of_nonneg hR0]
  exact abs_le.mp h.2

/-- GAPS and Synopsis 8.15: the partial-fraction integral over `{ε < |u| ≤ R}`. -/
theorem setIntegral_abs_trunc_inv_mul_inv_sub {z : ℂ} (hz : z.im ≠ 0) {ε R : ℝ}
    (hε : 0 < ε) (hR : ε ≤ R) :
    ∫ u in {u : ℝ | ε < |u| ∧ |u| ≤ R}, (↑u)⁻¹ * (z - ↑u)⁻¹ =
      z⁻¹ * (log (z - ↑ε) - log (z + ↑ε) + log (z + ↑R) - log (z - ↑R)) := by
  let S : Set ℝ := {u | ε < |u| ∧ |u| ≤ R}
  have hS : MeasurableSet S := measurableSet_abs_trunc ε R
  have hz0 : z ≠ 0 := by
    intro h
    exact hz (by simp [h])
  have hpf : EqOn (fun u : ℝ => (↑u)⁻¹ * (z - ↑u)⁻¹)
      (fun u => z⁻¹ * ((↑u)⁻¹ + (z - ↑u)⁻¹)) S := by
    intro u hu
    have hab : ε < |u| ∧ |u| ≤ R := by simpa [S, mem_ofPred_eq] using hu
    have hu0 : (u : ℂ) ≠ 0 := by
      intro h
      have : u = 0 := by exact_mod_cast h
      rw [this, abs_zero] at hab
      exact not_lt_of_ge hε.le hab.1
    have hzu : z - ↑u ≠ 0 := by
      intro h
      have : (z - ↑u).im = 0 := by rw [h, zero_im]
      exact hz (by simpa [sub_im, ofReal_im] using this)
    exact inv_mul_inv_sub_eq hz0 hu0 hzu
  have hintu : IntegrableOn (fun u : ℝ => (u : ℂ)⁻¹) S :=
    integrableOn_coe_inv_abs_trunc hε
  have hints : IntegrableOn (fun u : ℝ => (z - ↑u)⁻¹) S :=
    integrableOn_inv_sub_abs_trunc hz ε R
  rw [setIntegral_congr_fun hS hpf, integral_const_mul,
    integral_add hintu.integrable hints.integrable, integral_abs_trunc_inv_sub hz hε hR]
  have h0 : ∫ u in S, (u : ℂ)⁻¹ = 0 := by
    have hfun : ∫ u in S, (u : ℂ)⁻¹ = ∫ u in S, u⁻¹ • (1 : ℂ) := by
      refine setIntegral_congr_fun hS fun u _ => ?_
      rw [RCLike.real_smul_eq_coe_mul, mul_one]
      exact (RCLike.ofReal_inv u).symm
    rw [hfun, integral_abs_trunc_inv_smul_eq_zero]
  rw [h0, zero_add]

/-- Synopsis 8.15: `H(sin(πt)/(πt))(x) = (1 - cos(πx))/(πx)` for `x ≠ 0`, and `0` at `x = 0`.
GAPS entry 8.15; King, *Hilbert Transforms*, Vol. 1, (3.110), p. 102. -/
theorem hasHilbertTransformAt_sinc (x : ℝ) :
    HasHilbertTransformAt (fun t => Real.sinc (π * t))
      (if x = 0 then 0 else (1 - Real.cos (π * x)) / (π * x)) x := by
  sorry

/-- GAPS and Synopsis 8.15: `‖R - z‖` tends to infinity with real `R`. -/
theorem tendsto_norm_coe_sub_atTop (z : ℂ) :
    Tendsto (fun R : ℝ => ‖(↑R - z)‖) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (max (b + ‖z‖) 0)] with R hR
  have hR0 : 0 ≤ R := (le_max_right _ _).trans hR
  have hb : b + ‖z‖ ≤ R := (le_max_left _ _).trans hR
  have htri : ‖(R : ℂ)‖ ≤ ‖(R : ℂ) - z‖ + ‖z‖ := by
    have h := norm_add_le ((R : ℂ) - z) z
    rwa [sub_add_cancel] at h
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR0] at htri
  linarith

/-- GAPS and Synopsis 8.15: `‖z - R‖` tends to infinity with real `R`. -/
theorem tendsto_norm_sub_coe_atTop (z : ℂ) :
    Tendsto (fun R : ℝ => ‖z - ↑R‖) atTop atTop := by
  refine (tendsto_norm_coe_sub_atTop z).congr fun R => ?_
  rw [← norm_neg, neg_sub]

/-- GAPS and Synopsis 8.15: `‖z + R‖` tends to infinity with real `R`. -/
theorem tendsto_norm_add_coe_atTop (z : ℂ) :
    Tendsto (fun R : ℝ => ‖z + ↑R‖) atTop atTop := by
  refine (tendsto_norm_coe_sub_atTop (-z)).congr fun R => ?_
  rw [sub_neg_eq_add, add_comm]

/-- GAPS and Synopsis 8.15: `(z + R)/(z - R)` tends to `-1` as `R → ∞`. -/
theorem tendsto_add_div_sub_atTop (z : ℂ) :
    Tendsto (fun R : ℝ => (z + (R : ℂ)) / (z - (R : ℂ))) atTop (𝓝 (-1)) := by
  have h0 := tendsto_inv_atTop_zero.ofReal
  have hinv : Tendsto (fun R : ℝ => (R : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [ofReal_inv, ofReal_zero] using h0
  have hzR : Tendsto (fun R : ℝ => z * (R : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul hinv
  have hnum : Tendsto (fun R : ℝ => z * (R : ℂ)⁻¹ + 1) atTop (𝓝 1) := by
    simpa [zero_add] using hzR.add tendsto_const_nhds
  have hden : Tendsto (fun R : ℝ => z * (R : ℂ)⁻¹ - 1) atTop (𝓝 (-1)) := by
    simpa [zero_sub] using hzR.sub tendsto_const_nhds
  have hquot : Tendsto (fun R : ℝ => (z * (R : ℂ)⁻¹ + 1) / (z * (R : ℂ)⁻¹ - 1)) atTop
      (𝓝 ((1 : ℂ) / -1)) := hnum.div hden (by norm_num)
  have hone : (1 : ℂ) / -1 = -1 := by norm_num
  rw [hone] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with R hR
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR
  rw [← mul_div_mul_right (c := (R : ℂ)⁻¹) (z + (R : ℂ)) (z - (R : ℂ))
    (inv_ne_zero hRc), add_mul, sub_mul, mul_inv_cancel₀ hRc]

/-- GAPS and Synopsis 8.15: the ratio of norms `‖z + R‖ / ‖z - R‖` tends to `1`. -/
theorem tendsto_norm_add_div_norm_sub_atTop (z : ℂ) :
    Tendsto (fun R : ℝ => ‖z + ↑R‖ / ‖z - ↑R‖) atTop (𝓝 1) := by
  have hdiv := tendsto_add_div_sub_atTop z
  have hnorm : Tendsto (fun R : ℝ => ‖(z + ↑R) / (z - ↑R)‖) atTop (𝓝 ‖(-1 : ℂ)‖) :=
    (continuous_norm.tendsto (-1)).comp hdiv
  simp only [norm_neg, norm_one] at hnorm
  exact hnorm.congr fun R => by rw [norm_div]

/-- GAPS and Synopsis 8.15: `log ‖z + R‖ - log ‖z - R‖` tends to `0`. -/
theorem tendsto_log_norm_sub_atTop {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun R : ℝ => Real.log ‖z + ↑R‖ - Real.log ‖z - ↑R‖) atTop (𝓝 0) := by
  have hratio := tendsto_norm_add_div_norm_sub_atTop z
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
  simp only [Real.log_one] at hlog
  refine hlog.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with R _hR
  have hnz1 : z + ↑R ≠ 0 := by
    intro h
    have him : (z + ↑R).im = 0 := by rw [h, zero_im]
    exact hz (by simpa [add_im, ofReal_im] using him)
  have hnz2 : z - ↑R ≠ 0 := by
    intro h
    have him : (z - ↑R).im = 0 := by rw [h, zero_im]
    exact hz (by simpa [sub_im, ofReal_im] using him)
  rw [Function.comp_apply,
    Real.log_div (norm_ne_zero_iff.mpr hnz1) (norm_ne_zero_iff.mpr hnz2)]

/-- GAPS and Synopsis 8.15: `arg(z + R)` tends to `0` as `R → ∞`. -/
theorem tendsto_arg_add_atTop (z : ℂ) :
    Tendsto (fun R : ℝ => arg (z + (R : ℂ))) atTop (𝓝 0) := by
  have hre : ∀ᶠ (R : ℝ) in atTop, 0 ≤ (z + (R : ℂ)).re := by
    filter_upwards [eventually_ge_atTop (-z.re)] with R hR
    simp only [add_re, ofReal_re]
    linarith
  have hdiv : Tendsto (fun R : ℝ => (z + (R : ℂ)).im / ‖z + (R : ℂ)‖) atTop (𝓝 0) := by
    have him : Tendsto (fun _ : ℝ => z.im) atTop (𝓝 z.im) := tendsto_const_nhds
    exact (him.div_atTop (tendsto_norm_add_coe_atTop z)).congr fun R => by
      simp only [add_im, ofReal_im, add_zero]
  have harc : Tendsto (fun R : ℝ => Real.arcsin ((z + (R : ℂ)).im / ‖z + (R : ℂ)‖)) atTop
      (𝓝 0) := by
    have h0 := (Real.continuous_arcsin.tendsto (0 : ℝ)).comp hdiv
    simp only [Real.arcsin_zero] at h0
    exact h0.congr fun R => by simp only [Function.comp_apply]
  refine harc.congr' ?_
  filter_upwards [hre] with R hR
  exact (arg_of_re_nonneg hR).symm

/-- GAPS and Synopsis 8.15: if `z.im > 0`, then `arg(z - R)` tends to `π`. -/
theorem tendsto_arg_sub_atTop_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun R : ℝ => arg (z - (R : ℂ))) atTop (𝓝 π) := by
  have hre : ∀ᶠ (R : ℝ) in atTop, (z - (R : ℂ)).re < 0 := by
    filter_upwards [eventually_gt_atTop z.re] with R hR
    simp only [sub_re, ofReal_re]
    linarith
  have him : ∀ R : ℝ, 0 ≤ (z - (R : ℂ)).im := by
    intro R
    simp only [sub_im, ofReal_im, sub_zero]
    exact hz.le
  have hdiv : Tendsto (fun R : ℝ => (-(z - (R : ℂ))).im / ‖z - (R : ℂ)‖) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℝ => -z.im) atTop (𝓝 (-z.im)) := tendsto_const_nhds
    exact (hc.div_atTop (tendsto_norm_sub_coe_atTop z)).congr fun R => by
      simp only [neg_im, sub_im, ofReal_im, sub_zero]
  have harc : Tendsto (fun R : ℝ =>
      Real.arcsin ((-(z - (R : ℂ))).im / ‖z - (R : ℂ)‖) + π) atTop (𝓝 π) := by
    have h0 := (Real.continuous_arcsin.tendsto (0 : ℝ)).comp hdiv
    simp only [Real.arcsin_zero] at h0
    have h0' : Tendsto (fun R : ℝ =>
        Real.arcsin ((-(z - (R : ℂ))).im / ‖z - (R : ℂ)‖)) atTop (𝓝 0) :=
      h0.congr fun R => Function.comp_apply (x := R)
    simpa using h0'.add tendsto_const_nhds
  refine harc.congr' ?_
  filter_upwards [hre] with R hR
  exact (arg_of_re_neg_of_im_nonneg hR (him R)).symm

/-- GAPS and Synopsis 8.15: if `z.im < 0`, then `arg(z - R)` tends to `-π`. -/
theorem tendsto_arg_sub_atTop_of_im_neg {z : ℂ} (hz : z.im < 0) :
    Tendsto (fun R : ℝ => arg (z - (R : ℂ))) atTop (𝓝 (-π)) := by
  have hre : ∀ᶠ (R : ℝ) in atTop, (z - (R : ℂ)).re < 0 := by
    filter_upwards [eventually_gt_atTop z.re] with R hR
    simp only [sub_re, ofReal_re]
    linarith
  have him : ∀ R : ℝ, (z - (R : ℂ)).im < 0 := by
    intro R
    simp only [sub_im, ofReal_im, sub_zero]
    exact hz
  have hdiv : Tendsto (fun R : ℝ => (-(z - (R : ℂ))).im / ‖z - (R : ℂ)‖) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℝ => -z.im) atTop (𝓝 (-z.im)) := tendsto_const_nhds
    exact (hc.div_atTop (tendsto_norm_sub_coe_atTop z)).congr fun R => by
      simp only [neg_im, sub_im, ofReal_im, sub_zero]
  have harc : Tendsto (fun R : ℝ =>
      Real.arcsin ((-(z - (R : ℂ))).im / ‖z - (R : ℂ)‖) - π) atTop (𝓝 (-π)) := by
    have h0 := (Real.continuous_arcsin.tendsto (0 : ℝ)).comp hdiv
    simp only [Real.arcsin_zero] at h0
    have h0' : Tendsto (fun R : ℝ =>
        Real.arcsin ((-(z - (R : ℂ))).im / ‖z - (R : ℂ)‖)) atTop (𝓝 0) :=
      h0.congr fun R => Function.comp_apply (x := R)
    simpa using h0'.sub tendsto_const_nhds
  refine harc.congr' ?_
  filter_upwards [hre] with R hR
  exact (arg_of_re_neg_of_im_neg hR (him R)).symm

/-- GAPS and Synopsis 8.15: `arg(z - R)` tends to `π sgn(Im z)` when `z` is off the real axis. -/
theorem tendsto_arg_sub_atTop {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun R : ℝ => arg (z - ↑R)) atTop (𝓝 (π * Real.sign z.im)) := by
  rcases hz.lt_or_gt with hlt | hgt
  · simpa [Real.sign_of_neg hlt] using tendsto_arg_sub_atTop_of_im_neg hlt
  · simpa [Real.sign_of_pos hgt, mul_one] using tendsto_arg_sub_atTop_of_im_pos hgt

/-- GAPS and Synopsis 8.15: difference of complex logarithms, split into modulus and argument. -/
theorem log_sub_log_eq (a b : ℂ) :
    log a - log b = ((Real.log ‖a‖ - Real.log ‖b‖ : ℝ) : ℂ) +
      ((a.arg - b.arg : ℝ) : ℂ) * I := by
  apply Complex.ext
  · simp [log_re, sub_re, ofReal_re, mul_re, I_re, I_im]
  · simp [log_im, sub_im, ofReal_im, mul_im, I_re, I_im]

/-- GAPS and Synopsis 8.15: `log(z + R) - log(z - R)` tends to `-i π sgn(Im z)`. -/
theorem tendsto_log_add_sub_log_sub_atTop {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun R : ℝ => log (z + ↑R) - log (z - ↑R)) atTop
      (𝓝 (-I * π * Real.sign z.im)) := by
  have hre := tendsto_log_norm_sub_atTop hz
  have him := (tendsto_arg_add_atTop z).sub (tendsto_arg_sub_atTop hz)
  have hI : Tendsto (fun _ : ℝ => (I : ℂ)) atTop (𝓝 I) := tendsto_const_nhds
  have h := hre.ofReal.add (him.ofReal.mul hI)
  have htarget : ((0 : ℝ) : ℂ) + ((0 - π * Real.sign z.im : ℝ) : ℂ) * I =
      -I * π * Real.sign z.im := by
    push_cast
    ring
  rw [htarget] at h
  exact h.congr fun R => (log_sub_log_eq (z + ↑R) (z - ↑R)).symm

/-- GAPS and Synopsis 8.15: `‖u⁻¹ (z - u)⁻¹‖ ≤ 4/(1 + u²)` for large `|u|`. -/
theorem norm_inv_mul_inv_sub_le {z : ℂ} {u : ℝ} (hu : 2 * ‖z‖ ≤ |u|) (hu1 : 1 ≤ |u|) :
    ‖(↑u)⁻¹ * (z - ↑u)⁻¹‖ ≤ 4 * (1 + u ^ 2)⁻¹ := by
  have hu0 : 0 < |u| := lt_of_lt_of_le zero_lt_one hu1
  have hrev : ‖z - ↑u‖ = ‖↑u - z‖ := by rw [← norm_neg, neg_sub]
  have htri : |u| ≤ ‖↑u - z‖ + ‖z‖ := by
    have h := norm_add_le (↑u - z) z
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  have hsub : |u| / 2 ≤ ‖z - ↑u‖ := by
    rw [hrev]
    linarith
  rw [norm_mul, norm_inv, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  have hinv : ‖z - ↑u‖⁻¹ ≤ (|u| / 2)⁻¹ := inv_anti₀ (by linarith) hsub
  have hmul : |u|⁻¹ * ‖z - ↑u‖⁻¹ ≤ |u|⁻¹ * (|u| / 2)⁻¹ := by gcongr
  have hsq : |u|⁻¹ * (|u| / 2)⁻¹ = 2 / u ^ 2 := by
    rw [← mul_inv]
    have hden : |u| * (|u| / 2) ≠ 0 := by positivity
    calc
      (|u| * (|u| / 2))⁻¹ = (|u| ^ 2 / 2)⁻¹ := by
        congr 1
        ring
      _ = 2 / |u| ^ 2 := by rw [inv_div]
      _ = 2 / u ^ 2 := by rw [sq_abs]
  have hu2 : 0 < u ^ 2 := by rw [← sq_abs]; positivity
  have h2 : 2 / u ^ 2 ≤ 4 * (1 + u ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ hu2 (by positivity)]
    have hone : 1 ≤ u ^ 2 := by
      rw [← sq_abs, ← one_pow 2]
      exact pow_le_pow_left₀ zero_le_one hu1 2
    nlinarith [hone]
  calc
    |u|⁻¹ * ‖z - ↑u‖⁻¹ ≤ |u|⁻¹ * (|u| / 2)⁻¹ := hmul
    _ = 2 / u ^ 2 := hsq
    _ ≤ 4 * (1 + u ^ 2)⁻¹ := h2

/-- GAPS and Synopsis 8.15: `u ↦ (u : ℂ)⁻¹ (z - u)⁻¹` is continuous for `|u| ≥ ε > 0`. -/
theorem continuousOn_inv_mul_inv_sub {z : ℂ} (hz : z.im ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun u : ℝ => (u : ℂ)⁻¹ * (z - (u : ℂ))⁻¹) {u | ε ≤ |u|} := by
  refine ContinuousOn.mul ?_ ?_
  · refine ContinuousOn.inv₀ (continuous_ofReal.continuousOn.mono (subset_univ _)) ?_
    intro u hu h0
    have hεu : ε ≤ |u| := by simpa [mem_ofPred_eq] using hu
    have hu0 : u = 0 := by exact_mod_cast h0
    rw [hu0, abs_zero] at hεu
    exact not_le_of_gt hε hεu
  · refine ContinuousOn.inv₀ (continuous_const.sub continuous_ofReal).continuousOn ?_
    intro u _ h0
    have : (z - (u : ℂ)).im = 0 := by rw [h0, zero_im]
    exact hz (by simpa [sub_im, ofReal_im] using this)

/-- GAPS and Synopsis 8.15: the tail `{|u| ≥ max(2‖z‖, 1)}` of `u⁻¹ (z - u)⁻¹` is integrable. -/
theorem integrableOn_inv_mul_inv_sub_tail {z : ℂ} (hz : z.im ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun u : ℝ => (u : ℂ)⁻¹ * (z - (u : ℂ))⁻¹)
      ({u : ℝ | ε < |u|} ∩ {u | max (2 * ‖z‖) 1 ≤ |u|}) := by
  let M : ℝ := max (2 * ‖z‖) 1
  suffices IntegrableOn (fun u : ℝ => (u : ℂ)⁻¹ * (z - (u : ℂ))⁻¹)
      ({u : ℝ | ε < |u|} ∩ {u | M ≤ |u|}) by simpa [M] using this
  have hBmeas : MeasurableSet ({u : ℝ | ε < |u|} ∩ {u | M ≤ |u|}) :=
    (measurableSet_abs_gt ε).inter (isClosed_le continuous_const continuous_abs).measurableSet
  have hdom : IntegrableOn (fun u : ℝ => 4 * (1 + u ^ 2)⁻¹)
      ({u : ℝ | ε < |u|} ∩ {u | M ≤ |u|}) :=
    (integrable_inv_one_add_sq.const_mul 4).integrableOn.mono_set (subset_univ _)
  refine hdom.mono' (((continuousOn_inv_mul_inv_sub hz hε).mono ?_).aestronglyMeasurable
    hBmeas) ?_
  · intro u hu
    have hs : ε < |u| := by simpa [mem_ofPred_eq] using hu.1
    simpa [mem_ofPred_eq] using hs.le
  · filter_upwards [ae_restrict_mem hBmeas] with u hu
    have hMu : M ≤ |u| := by simpa [mem_ofPred_eq] using hu.2
    exact norm_inv_mul_inv_sub_le ((le_max_left _ _).trans hMu) ((le_max_right _ _).trans hMu)

/-- GAPS and Synopsis 8.15: `u ↦ u⁻¹ (z - u)⁻¹` is integrable on `{|u| > ε}` for `ε > 0`. -/
theorem integrableOn_inv_mul_inv_sub {z : ℂ} (hz : z.im ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun u : ℝ => (u : ℂ)⁻¹ * (z - (u : ℂ))⁻¹) {u : ℝ | ε < |u|} := by
  let M : ℝ := max (2 * ‖z‖) 1
  have hK : IsCompact (Icc (-M) M ∩ {u : ℝ | ε ≤ |u|}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have hA : IntegrableOn (fun u : ℝ => (u : ℂ)⁻¹ * (z - (u : ℂ))⁻¹)
      ({u | ε < |u|} ∩ Icc (-M) M) := by
    refine (((continuousOn_inv_mul_inv_sub hz hε).mono inter_subset_right).integrableOn_compact
      hK).mono_set ?_
    intro u hu
    have hs : ε < |u| := by simpa [mem_ofPred_eq] using hu.1
    exact ⟨hu.2, by simpa [mem_ofPred_eq] using hs.le⟩
  have hB := integrableOn_inv_mul_inv_sub_tail hz hε
  have hunion : {u : ℝ | ε < |u|} =
      ({u | ε < |u|} ∩ Icc (-M) M) ∪ ({u | ε < |u|} ∩ {u | M ≤ |u|}) := by
    ext u
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, mem_Icc]
    constructor
    · intro hu
      by_cases hle : |u| ≤ M
      · exact Or.inl ⟨hu, abs_le.mp hle⟩
      · exact Or.inr ⟨hu, le_of_lt (not_le.mp hle)⟩
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
  have htail : IntegrableOn (fun u : ℝ => (u : ℂ)⁻¹ * (z - (u : ℂ))⁻¹)
      ({u | ε < |u|} ∩ {u | M ≤ |u|}) := by
    simpa [M] using hB
  rw [hunion]
  exact hA.union htail

/-- GAPS and Synopsis 8.15: `log(z - ε) - log(z + ε)` tends to `0` as `ε → 0+`. -/
theorem tendsto_log_sub_log_add_nhdsGT {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun ε : ℝ => log (z - ↑ε) - log (z + ↑ε)) (𝓝[>] 0) (𝓝 0) := by
  have hzmem : z ∈ slitPlane := mem_slitPlane_iff.2 (Or.inr hz)
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hcoe : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (continuous_ofReal.tendsto 0).comp hid
  have hsub : Tendsto (fun ε : ℝ => z - ↑ε) (𝓝[>] 0) (𝓝 z) := by
    simpa using tendsto_const_nhds.sub hcoe
  have hadd : Tendsto (fun ε : ℝ => z + ↑ε) (𝓝[>] 0) (𝓝 z) := by
    simpa using tendsto_const_nhds.add hcoe
  simpa [sub_self] using (hsub.clog hzmem).sub (hadd.clog hzmem)

/-- GAPS and Synopsis 8.15: the integral of `u⁻¹ (z - u)⁻¹` over `{|u| > ε}`. -/
theorem setIntegral_inv_mul_inv_sub_abs {z : ℂ} (hz : z.im ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∫ u in {u : ℝ | ε < |u|}, (↑u)⁻¹ * (z - ↑u)⁻¹ =
      z⁻¹ * (log (z - ↑ε) - log (z + ↑ε) - I * π * Real.sign z.im) := by
  have hint := integrableOn_inv_mul_inv_sub hz hε
  let s : ℝ → Set ℝ := fun R => {u | ε < |u| ∧ |u| ≤ R}
  have hsm : ∀ R, MeasurableSet (s R) := fun R => measurableSet_abs_trunc ε R
  have hmono : Monotone s := by
    intro R₁ R₂ hR u hu
    have h : ε < |u| ∧ |u| ≤ R₁ := by simpa [s, mem_ofPred_eq] using hu
    simpa [s, mem_ofPred_eq] using And.intro h.1 (h.2.trans hR)
  have hunion : ⋃ R, s R = {u | ε < |u|} := by
    ext u
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨_R, hu, _hle⟩
      exact hu
    · intro hu
      exact ⟨|u|, hu, le_rfl⟩
  have htend := tendsto_setIntegral_of_monotone hsm hmono (by rwa [hunion])
  have hform : ∀ᶠ R in atTop, ∫ u in s R, (↑u)⁻¹ * (z - ↑u)⁻¹ =
      z⁻¹ * (log (z - ↑ε) - log (z + ↑ε) + log (z + ↑R) - log (z - ↑R)) := by
    filter_upwards [eventually_ge_atTop ε] with R hR
    exact setIntegral_abs_trunc_inv_mul_inv_sub hz hε hR
  have hlim : Tendsto (fun R : ℝ =>
      z⁻¹ * (log (z - ↑ε) - log (z + ↑ε) + log (z + ↑R) - log (z - ↑R))) atTop
      (𝓝 (z⁻¹ * (log (z - ↑ε) - log (z + ↑ε) - I * π * Real.sign z.im))) := by
    have hlog := tendsto_log_add_sub_log_sub_atTop hz
    have hc : Tendsto (fun _ : ℝ => log (z - ↑ε) - log (z + ↑ε)) atTop
        (𝓝 (log (z - ↑ε) - log (z + ↑ε))) := tendsto_const_nhds
    have hmul := (tendsto_const_nhds :
      Tendsto (fun _ : ℝ => z⁻¹) atTop (𝓝 z⁻¹)).mul (hc.add hlog)
    have hfun : ∀ R, log (z - ↑ε) - log (z + ↑ε) + log (z + ↑R) - log (z - ↑R) =
        (log (z - ↑ε) - log (z + ↑ε)) + (log (z + ↑R) - log (z - ↑R)) := by
      intro R
      ring
    have hlim0 : log (z - ↑ε) - log (z + ↑ε) - I * π * Real.sign z.im =
        (log (z - ↑ε) - log (z + ↑ε)) + (-I * π * Real.sign z.im) := by
      ring
    simpa [hfun, hlim0] using hmul
  have hunique := tendsto_nhds_unique (htend.congr' hform) hlim
  rw [← hunion]
  exact hunique

/-- GAPS and Synopsis 8.15: translate `y ↦ (x - y)⁻¹ • φ y` by `u = x - y`. -/
theorem setIntegral_inv_smul_comp_sub {x : ℝ} {S : Set ℝ} (hS : MeasurableSet S) (φ : ℝ → ℂ) :
    ∫ y in {y | x - y ∈ S}, (x - y)⁻¹ • φ y =
      ∫ u in S, (↑u)⁻¹ * φ (x - u) := by
  have hs : MeasurableSet {y : ℝ | x - y ∈ S} :=
    hS.preimage (continuous_const.sub continuous_id).measurable
  rw [← integral_indicator hs, ← integral_indicator hS]
  have hpt : ∀ y, {y : ℝ | x - y ∈ S}.indicator (fun y => (x - y)⁻¹ • φ y) y =
      S.indicator (fun u => (↑u)⁻¹ * φ (x - u)) (x - y) := by
    intro y
    by_cases hy : x - y ∈ S
    · have hy' : y ∈ {y : ℝ | x - y ∈ S} := by simpa [mem_ofPred_eq] using hy
      rw [indicator_of_mem hy', indicator_of_mem hy, RCLike.real_smul_eq_coe_mul]
      have hxy : x - (x - y) = y := by ring
      rw [hxy]
      exact congrArg (fun w => w * φ y) (RCLike.ofReal_inv (x - y))
    · have hy' : y ∉ {y : ℝ | x - y ∈ S} := by simpa [mem_ofPred_eq] using hy
      rw [indicator_of_notMem hy', indicator_of_notMem hy]
  simp_rw [hpt]
  exact integral_sub_left_eq_self (S.indicator fun u => (↑u)⁻¹ * φ (x - u)) volume x

/-- GAPS and Synopsis 8.15: the truncated Hilbert integrand of `(t + iα)⁻¹`. -/
theorem setIntegral_hilbertKernel_inv_add_mul_I {α x ε : ℝ} (hα : α ≠ 0) (hε : 0 < ε) :
    ∫ y in {y | ε < |x - y|}, (x - y)⁻¹ • ((y : ℂ) + α * I)⁻¹ =
      ((x : ℂ) + α * I)⁻¹ * (log (((x : ℂ) + α * I) - ↑ε) -
        log (((x : ℂ) + α * I) + ↑ε) - I * π * Real.sign α) := by
  let z : ℂ := ↑x + α * I
  have hz : z.im ≠ 0 := by simpa [z, add_im, ofReal_im, ofReal_re] using hα
  have him : z.im = α := by simp [z, add_im, ofReal_im, ofReal_re]
  have hS : MeasurableSet {u : ℝ | ε < |u|} := measurableSet_abs_gt ε
  have hdom : {y : ℝ | x - y ∈ {u : ℝ | ε < |u|}} = {y | ε < |x - y|} := by
    ext y
    simp [mem_ofPred_eq]
  rw [← hdom, setIntegral_inv_smul_comp_sub hS (fun y => ((y : ℂ) + α * I)⁻¹)]
  have hcong : ∫ u in {u | ε < |u|}, (↑u)⁻¹ * ((↑(x - u) + α * I)⁻¹) =
      ∫ u in {u | ε < |u|}, (↑u)⁻¹ * (z - ↑u)⁻¹ := by
    refine setIntegral_congr_fun hS fun u _ => ?_
    congr 1
    simp only [z, ofReal_sub]
    ring
  rw [hcong, setIntegral_inv_mul_inv_sub_abs hz hε, him]

/-- GAPS and Synopsis 8.15: dividing the finite logarithmic part by `π` gives the Hilbert value. -/
theorem smul_pi_inv_neg_I_sign (z : ℂ) (s : ℝ) :
    π⁻¹ • (z⁻¹ * (-I * π * s)) = -I * s * z⁻¹ := by
  rw [RCLike.real_smul_eq_coe_mul]
  ring_nf
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hcancel : ((π⁻¹ : ℝ) : ℂ) * (π : ℂ) = 1 :=
    (congrArg (fun w => w * (π : ℂ)) (RCLike.ofReal_inv π)).trans (inv_mul_cancel₀ hπ)
  congr 1
  calc
    ((π⁻¹ : ℝ) : ℂ) * z⁻¹ * I * (π : ℂ) * (s : ℂ)
        = ((π⁻¹ : ℝ) : ℂ) * (z⁻¹ * I) * (π : ℂ) * (s : ℂ) := by
      rw [mul_assoc ((π⁻¹ : ℝ) : ℂ) (z⁻¹) I]
    _ = ((π⁻¹ : ℝ) : ℂ) * (π : ℂ) * (z⁻¹ * I) * (s : ℂ) := by
      rw [mul_right_comm ((π⁻¹ : ℝ) : ℂ) (z⁻¹ * I) (π : ℂ)]
    _ = z⁻¹ * I * (s : ℂ) := by rw [hcancel, one_mul]

/-- Synopsis 8.15: for real `α ≠ 0`, `H((t + iα)⁻¹)(x) = -i sgn(α) (x + iα)⁻¹` at every `x`.
GAPS entry 8.15; King, *Hilbert Transforms*, Vol. 1, (5.88)–(5.90), p. 267. -/
theorem hasHilbertTransformAt_inv_add_mul_I {α : ℝ} (hα : α ≠ 0) (x : ℝ) :
    HasHilbertTransformAt (fun t : ℝ => ((t : ℂ) + α * I)⁻¹)
      (-I * Real.sign α * ((x : ℂ) + α * I)⁻¹) x := by
  let z : ℂ := ↑x + α * I
  have hz : z.im ≠ 0 := by simpa [z, add_im, ofReal_im, mul_I_im, ofReal_re] using hα
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simpa [mem_Ioi] using hε
  have heq : (fun ε => hilbertTruncated (fun t : ℝ => ((t : ℂ) + α * I)⁻¹) ε x) =ᶠ[𝓝[>] 0]
      fun ε => π⁻¹ • (z⁻¹ * (log (z - ↑ε) - log (z + ↑ε) - I * π * Real.sign α)) := by
    filter_upwards [hpos] with ε hε
    rw [hilbertTruncated_def]
    congr 1
    simpa [z] using setIntegral_hilbertKernel_inv_add_mul_I hα hε
  have hlog := tendsto_log_sub_log_add_nhdsGT hz
  have hsub := hlog.sub (tendsto_const_nhds :
    Tendsto (fun _ : ℝ => I * π * Real.sign α) (𝓝[>] (0 : ℝ)) (𝓝 (I * π * Real.sign α)))
  have hmul := (tendsto_const_nhds :
    Tendsto (fun _ : ℝ => z⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 z⁻¹)).mul hsub
  have hsmul := hmul.const_smul π⁻¹
  have hval : π⁻¹ • (z⁻¹ * (0 - I * π * Real.sign α)) =
      -I * Real.sign α * z⁻¹ := by
    rw [zero_sub]
    have hneg : -(I * π * Real.sign α) = -I * π * Real.sign α := by
      rw [neg_mul, neg_mul]
    rw [hneg]
    exact smul_pi_inv_neg_I_sign z (Real.sign α)
  have hgoal : -I * Real.sign α * z⁻¹ = -I * Real.sign α * ((x : ℂ) + α * I)⁻¹ := by
    simp [z]
  rw [HasHilbertTransformAt, ← hgoal, ← hval]
  exact hsmul.congr' heq.symm

end SFIT.Hilbert
