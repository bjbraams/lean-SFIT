/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Stieltjes.Basic.Transform
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Order.IsLocallyClosed
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Improper convergence of the generalized Stieltjes integral

For real `ρ > 0`, convergence at one slit-plane point implies convergence throughout the
slit plane and `∫₀ᵗ f = o(t^ρ)`. A bound `∫₀ᵗ f = O(t^{ρ-δ})` with `δ > 0` suffices for
convergence. The proofs use integration by parts with a primitive of a locally integrable
density, via TauCeti's absolute continuity and product integration theorems.

GAPS entry 9.1, Synopsis 9.1. Zayed, Theorem 8.1, p. 177.
-/

public section

open MeasureTheory Filter Set Complex Asymptotics
open scoped Real Topology ENNReal NNReal Nat

namespace SFIT.Stieltjes
/-! ### Integration by parts on a compact interval (synopsis 9.1) -/
/-- GAPS entry 9.1. The real derivative of `t ↦ (s + t)^c` at a point where `s + t` lies in the
slit plane. Synopsis 9.1. -/
theorem hasDerivAt_add_ofReal_cpow {c s : ℂ} {t : ℝ} (ht : s + (t : ℂ) ∈ slitPlane) :
    HasDerivAt (fun x : ℝ => (s + x) ^ c) (c * (s + t) ^ (c - 1)) t := by
  have hlin : HasDerivAt (fun z : ℂ => s + z) (1 : ℂ) (t : ℂ) :=
    (hasDerivAt_id' (t : ℂ)).const_add s
  have hpow : HasDerivAt (fun z : ℂ => (s + z) ^ c)
      (c * (s + (t : ℂ)) ^ (c - 1) * 1) (t : ℂ) :=
    hlin.cpow_const (c := c) ht
  exact (hpow.congr_deriv (mul_one _)).comp_ofReal
/-- GAPS entry 9.1. For `s` in the slit plane, `t ↦ (s + t)^c` is continuous on `[0, ∞)`.
Synopsis 9.1. -/
theorem continuousOn_add_ofReal_cpow {c s : ℂ} (hs : s ∈ slitPlane) :
    ContinuousOn (fun t : ℝ => (s + t) ^ c) (Ici 0) := by
  refine ContinuousOn.cpow_const (continuous_const.continuousOn.add
    continuous_ofReal.continuousOn) ?_
  intro t ht
  simpa [add_comm] using TauCeti.ofReal_add_mem_slitPlane hs ht
/-- GAPS entry 9.1. The indefinite integral of a function locally integrable on `[0, ∞)` is
continuous on `[0, ∞)`. Synopsis 9.1. -/
theorem continuousOn_integral_Ici {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ici 0)) :
    ContinuousOn (fun t : ℝ => ∫ u in (0 : ℝ)..t, f u) (Ici 0) := by
  intro t ht
  rw [mem_Ici] at ht
  have hle : (0 : ℝ) ≤ t + 1 := by linarith
  have hint : IntegrableOn f (Icc 0 (t + 1)) :=
    hf.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc
  have hintI : IntervalIntegrable f volume 0 (t + 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr hint
  have ha : (0 : ℝ) ∈ uIcc 0 (t + 1) := by
    rw [uIcc_of_le hle]; exact left_mem_Icc.mpr hle
  have hcont : ContinuousOn (fun x => ∫ u in (0 : ℝ)..x, f u) (Icc 0 (t + 1)) := by
    simpa [uIcc_of_le hle] using
      intervalIntegral.continuousOn_primitive_interval' hintI ha
  refine (hcont t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin ?_
  rw [mem_nhdsWithin]
  refine ⟨Iio (t + 1), isOpen_Iio, ?_, ?_⟩
  · rw [mem_Iio]
    linarith
  · intro x hx
    rw [mem_inter_iff, mem_Iio, mem_Ici] at hx
    exact ⟨hx.2, hx.1.le⟩
/-- Integration by parts against the primitive of an interval-integrable density in a
finite-dimensional real normed algebra. The interval may have either orientation.
GAPS entry 9.1, Synopsis 9.1. -/
theorem intervalIntegral_mul_primitive
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
    {a b : ℝ} {u u' f : ℝ → A} (hu : ∀ x ∈ uIcc a b, HasDerivAt u (u' x) x)
    (hu' : IntervalIntegrable u' volume a b) (hf : IntervalIntegrable f volume a b) :
    ∫ x in a..b, u x * f x =
      (u b * ∫ x in a..b, f x) - ∫ x in a..b, u' x * ∫ t in a..x, f t := by
  have hc : ContinuousOn u (uIcc a b) := fun x hx ↦ (hu x hx).continuousAt.continuousWithinAt
  have h := hc.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    countable_empty (fun t ht ↦ hu t (Ioo_subset_Icc_self ht.1)) hu'
  have hg := hf.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hd : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt (fun x ↦ ∫ v in a..x, f v) (f t) t := by
    filter_upwards [hf.ae_hasDerivAt_integral] with t ht ht'
    exact ht (uIoc_subset_uIcc ht') a left_mem_uIcc
  -- TauCeti integrates products of absolutely continuous algebra-valued functions.
  simpa using h.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hg
    (f' := u') (ae_of_all _ fun t ht ↦ hu t (uIoc_subset_uIcc ht)) hd

/-- GAPS entry 9.1. Complex integration by parts on `[a, b]`: a `C¹` factor against an
interval-integrable density, with the primitive vanishing at the left endpoint. Synopsis 9.1. -/
theorem intervalIntegral_mul_primitive_complex {a b : ℝ} (hab : a ≤ b) {u u' f : ℝ → ℂ}
    (hu : ∀ x ∈ Icc a b, HasDerivAt u (u' x) x) (hu' : ContinuousOn u' (Icc a b))
    (hf : IntervalIntegrable f volume a b) :
    ∫ x in a..b, u x * f x =
      (u b * ∫ x in a..b, f x) - ∫ x in a..b, u' x * ∫ t in a..x, f t := by
  have hu₀ : ∀ x ∈ uIcc a b, HasDerivAt u (u' x) x := by rwa [uIcc_of_le hab]
  have hu₁ : ContinuousOn u' (uIcc a b) := by rwa [uIcc_of_le hab]
  exact intervalIntegral_mul_primitive hu₀ hu₁.intervalIntegrable hf

/-- GAPS entry 9.1. For `s` in the slit plane and `γ < 0`, `(s + t)^γ = O(t^γ)` as `t → ∞`.
Synopsis 9.1. -/
theorem isBigO_add_cpow_of_neg {γ : ℝ} (hγ : γ < 0) {s : ℂ} (hs : s ∈ slitPlane) :
    (fun t : ℝ => (s + t) ^ (γ : ℂ)) =O[atTop] fun t : ℝ => t ^ γ := by
  obtain ⟨c, hc, hle⟩ := TauCeti.exists_pos_mul_one_add_le_norm_ofReal_add hs
  rw [isBigO_iff]
  refine ⟨c ^ γ, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hle' : c * (1 + t) ≤ ‖s + (t : ℂ)‖ := by
    simpa [add_comm] using hle t (zero_le_one.trans ht)
  have hpos : 0 < ‖s + (t : ℂ)‖ := lt_of_lt_of_le (mul_pos hc (by positivity)) hle'
  have hc1 : 0 < c * (1 + t) := mul_pos hc (by positivity)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), norm_cpow_real]
  calc
    ‖s + (t : ℂ)‖ ^ γ ≤ (c * (1 + t)) ^ γ := by
      rw [← neg_neg γ, Real.rpow_neg (norm_nonneg _), Real.rpow_neg hc1.le]
      exact (inv_le_inv₀ (Real.rpow_pos_of_pos hpos (-γ))
        (Real.rpow_pos_of_pos hc1 (-γ))).mpr
        (Real.rpow_le_rpow hc1.le hle' (by linarith : 0 ≤ -γ))
    _ = c ^ γ * (1 + t) ^ γ := Real.mul_rpow hc.le (by positivity)
    _ ≤ c ^ γ * t ^ γ := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hc.le _)
      rw [← neg_neg γ, Real.rpow_neg (by positivity : 0 ≤ 1 + t), Real.rpow_neg ht0.le]
      exact (inv_le_inv₀ (Real.rpow_pos_of_pos (by positivity) (-γ))
        (Real.rpow_pos_of_pos ht0 (-γ))).mpr
        (Real.rpow_le_rpow ht0.le (by linarith : t ≤ 1 + t) (by linarith))
/-- GAPS entry 9.1. The differentiated Stieltjes kernel is `O(t^{-ρ-1})` at infinity.
Synopsis 9.1. -/
theorem isBigO_stieltjes_kernel_deriv {ρ : ℝ} (hρ : 0 < ρ) {s : ℂ} (hs : s ∈ slitPlane) :
    (fun t : ℝ => (-ρ : ℂ) * (s + t) ^ ((-ρ : ℂ) - 1)) =O[atTop]
      fun t : ℝ => t ^ (-(ρ + 1)) := by
  have hexp : (-ρ : ℂ) - 1 = ((-(ρ + 1) : ℝ) : ℂ) := by
    rw [sub_eq_add_neg, ← ofReal_one, ← ofReal_neg, ← ofReal_neg, ← ofReal_add]; congr 1
    ring
  have hbase : (fun t : ℝ => (s + t) ^ ((-ρ : ℂ) - 1)) =O[atTop]
      fun t => t ^ (-(ρ + 1)) :=
    (isBigO_add_cpow_of_neg (by linarith : -(ρ + 1) < 0) hs).congr_left fun _ => by
      rw [← hexp]
  exact (isBigO_const_mul_self ((-ρ : ℂ))
    (fun t : ℝ => (s + t) ^ ((-ρ : ℂ) - 1)) atTop).trans hbase
/-- GAPS entry 9.1. If `F(t) = O(t^{ρ-δ})` and `s` lies in the slit plane, then
`(s + t)^{-ρ} F(t) → 0` as `t → ∞`. Synopsis 9.1. -/
theorem tendsto_neg_cpow_mul_isBigO {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) {F : ℝ → ℂ}
    (hO : F =O[atTop] fun t : ℝ => t ^ (ρ - δ)) {s : ℂ} (hs : s ∈ slitPlane) :
    Tendsto (fun t : ℝ => (s + t) ^ (-ρ : ℂ) * F t) atTop (𝓝 0) := by
  refine IsBigO.trans_tendsto ?_ (tendsto_rpow_neg_atTop hδ)
  refine ((isBigO_add_cpow_of_neg (neg_lt_zero.mpr hρ) hs).congr_left
    (fun _ => by rw [ofReal_neg])).mul hO |>.trans_eventuallyEq ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [← Real.rpow_add ht]; exact congrArg (fun e => t ^ e) (by ring)
/-- GAPS entry 9.1. Under the growth `F(t) = O(t^{ρ-δ})`, the integrated-by-parts density
`F(t) (s + t)^{-ρ-1}` is integrable on `(0, ∞)`. Synopsis 9.1. -/
theorem integrableOn_kernel_deriv_mul_isBigO {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0))
    (hO : (fun t => ∫ u in (0 : ℝ)..t, f u) =O[atTop] fun t => t ^ (ρ - δ)) {s : ℂ}
    (hs : s ∈ slitPlane) :
    IntegrableOn (fun t : ℝ => (-ρ : ℂ) * (s + t) ^ ((-ρ : ℂ) - 1) *
      ∫ u in (0 : ℝ)..t, f u) (Ioi 0) := by
  let g : ℝ → ℂ := fun t =>
    (-ρ : ℂ) * (s + t) ^ ((-ρ : ℂ) - 1) * ∫ u in (0 : ℝ)..t, f u
  have hcont : ContinuousOn g (Ici 0) :=
    ((continuousOn_const.mul (continuousOn_add_ofReal_cpow hs)).mul
      (continuousOn_integral_Ici hf))
  have hloc : LocallyIntegrableOn g (Ici 0) := hcont.locallyIntegrableOn measurableSet_Ici
  have hprod : g =O[atTop] fun t => t ^ (-(1 + δ)) := by
    refine ((isBigO_stieltjes_kernel_deriv hρ hs).mul hO).trans_eventuallyEq ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← Real.rpow_add ht]; exact congrArg (fun e => t ^ e) (by ring)
  exact (hloc.integrableOn_of_isBigO_atTop hprod
    (integrableAtFilter_rpow_atTop_iff.mpr (by linarith : -(1 + δ) < -1))).mono
    Ioi_subset_Ici_self le_rfl
/-- GAPS entry 9.1. Integration by parts for the Stieltjes kernel on a compact interval
`[0, R]`. Synopsis 9.1. -/
theorem intervalIntegral_stieltjes_eq_boundary {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ici 0))
    {s : ℂ} (hs : s ∈ slitPlane) {ρ : ℝ} {R : ℝ} (hR : 0 ≤ R) :
    ∫ t in (0 : ℝ)..R, (s + t) ^ (-ρ : ℂ) * f t =
      ((s + R) ^ (-ρ : ℂ) * ∫ t in (0 : ℝ)..R, f t) -
        ∫ t in (0 : ℝ)..R, ((-ρ : ℂ) * (s + t) ^ ((-ρ : ℂ) - 1)) *
          ∫ u in (0 : ℝ)..t, f u := by
  have hint : IntervalIntegrable f volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hR).mpr
      (hf.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc)
  have hu : ∀ x ∈ Icc (0 : ℝ) R, HasDerivAt (fun y : ℝ => (s + y) ^ (-ρ : ℂ))
      ((-ρ : ℂ) * (s + x) ^ ((-ρ : ℂ) - 1)) x := by
    intro x hx
    exact hasDerivAt_add_ofReal_cpow
      (by simpa [add_comm] using TauCeti.ofReal_add_mem_slitPlane hs hx.1)
  have hu' : ContinuousOn
      (fun x : ℝ => (-ρ : ℂ) * (s + x) ^ ((-ρ : ℂ) - 1)) (Icc (0 : ℝ) R) :=
    (continuousOn_const.mul (continuousOn_add_ofReal_cpow (c := (-ρ : ℂ) - 1) hs)).mono
      Icc_subset_Ici_self
  exact intervalIntegral_mul_primitive_complex hR hu hu' hint
/-- GAPS entry 9.1. For nonzero `z`, `z ^ c * z ^ (-c) = 1`. Synopsis 9.1. -/
theorem mul_cpow_neg_eq_one {z c : ℂ} (hz : z ≠ 0) : z ^ c * z ^ (-c) = 1 := by
  rw [cpow_neg, mul_inv_cancel₀ (cpow_ne_zero_iff.mpr (Or.inl hz))]
/-- GAPS entry 9.1. `‖(s + t) ^ γ‖ ≤ K (1 + t) ^ γ` for `t ≥ 0` and `s` in the slit plane.
Synopsis 9.1. -/
theorem exists_norm_add_cpow_le_rpow {s : ℂ} (hs : s ∈ slitPlane) (γ : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t → ‖(s + t) ^ (γ : ℂ)‖ ≤ K * (1 + t) ^ γ := by
  obtain ⟨c, hc, hlow⟩ := TauCeti.exists_pos_mul_one_add_le_norm_ofReal_add hs
  rcases le_or_gt (0 : ℝ) γ with hγ | hγ
  · refine ⟨(‖s‖ + 1) ^ γ, Real.rpow_nonneg (by positivity) _, fun t ht => ?_⟩
    have hle : ‖s + (t : ℂ)‖ ≤ (‖s‖ + 1) * (1 + t) := by
      calc
        ‖s + (t : ℂ)‖ ≤ ‖s‖ + t := by
          simpa [Complex.norm_real, Real.norm_of_nonneg ht] using norm_add_le s (t : ℂ)
        _ ≤ (‖s‖ + 1) * (1 + t) := by nlinarith [norm_nonneg s]
    rw [norm_cpow_real]
    calc
      ‖s + (t : ℂ)‖ ^ γ ≤ ((‖s‖ + 1) * (1 + t)) ^ γ :=
        Real.rpow_le_rpow (norm_nonneg _) hle hγ
      _ = (‖s‖ + 1) ^ γ * (1 + t) ^ γ :=
        Real.mul_rpow (by positivity) (by positivity)
  · refine ⟨c ^ γ, Real.rpow_nonneg hc.le _, fun t ht => ?_⟩
    have hle : c * (1 + t) ≤ ‖s + (t : ℂ)‖ := by simpa [add_comm] using hlow t ht
    have hc1 : 0 < c * (1 + t) := mul_pos hc (by positivity)
    rw [norm_cpow_real, (Real.mul_rpow hc.le (by positivity)).symm, ← neg_neg γ,
      Real.rpow_neg (norm_nonneg _), Real.rpow_neg hc1.le]
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos (lt_of_lt_of_le hc1 hle) (-γ))
      (Real.rpow_pos_of_pos hc1 (-γ))).mpr
      (Real.rpow_le_rpow hc1.le hle (neg_nonneg.mpr hγ.le))
/-- GAPS entry 9.1. `∫_0^R f` through the partial integrals of `(s + ·) ^ (-ρ) f`.
Synopsis 9.1. -/
theorem intervalIntegral_eq_cpow_partial {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ici 0))
    {s : ℂ} (hs : s ∈ slitPlane) {ρ : ℝ} {R : ℝ} (hR : 0 ≤ R) :
    ∫ t in (0 : ℝ)..R, f t =
      ((s + R) ^ (ρ : ℂ) * ∫ t in (0 : ℝ)..R, (s + t) ^ (-ρ : ℂ) * f t) -
        ∫ t in (0 : ℝ)..R, ((ρ : ℂ) * (s + t) ^ ((ρ : ℂ) - 1)) *
          ∫ u in (0 : ℝ)..t, (s + u) ^ (-ρ : ℂ) * f u := by
  have hintf : IntervalIntegrable f volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hR).mpr
      (hf.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc)
  have hker : ContinuousOn (fun t : ℝ => (s + t) ^ (-ρ : ℂ)) (uIcc 0 R) := by
    simpa [uIcc_of_le hR] using (continuousOn_add_ofReal_cpow (c := (-ρ : ℂ)) hs).mono
      (Icc_subset_Ici_self : Icc (0 : ℝ) R ⊆ Ici 0)
  have hintg := hintf.continuousOn_mul hker
  have hu : ∀ x ∈ Icc (0 : ℝ) R, HasDerivAt (fun y : ℝ => (s + y) ^ (ρ : ℂ))
      ((ρ : ℂ) * (s + x) ^ ((ρ : ℂ) - 1)) x := by
    intro x hx
    exact hasDerivAt_add_ofReal_cpow
      (by simpa [add_comm] using TauCeti.ofReal_add_mem_slitPlane hs hx.1)
  have hu' : ContinuousOn (fun x : ℝ => (ρ : ℂ) * (s + x) ^ ((ρ : ℂ) - 1))
      (Icc (0 : ℝ) R) :=
    (continuousOn_const.mul (continuousOn_add_ofReal_cpow (c := (ρ : ℂ) - 1) hs)).mono
      Icc_subset_Ici_self
  have hparts := intervalIntegral_mul_primitive_complex hR hu hu' hintg
  have hEq : EqOn (fun t => (s + t) ^ (ρ : ℂ) * ((s + t) ^ (-ρ : ℂ) * f t)) f
      (uIcc 0 R) := by
    intro t ht
    rw [uIcc_of_le hR] at ht
    dsimp only
    rw [← mul_assoc, mul_cpow_neg_eq_one (slitPlane_ne_zero
      (by simpa [add_comm] using TauCeti.ofReal_add_mem_slitPlane hs ht.1)), one_mul]
  rw [intervalIntegral.integral_congr hEq] at hparts; exact hparts
/-- GAPS entry 9.1. `∫_0^R ρ (s + t) ^ (ρ - 1) dt = (s + R) ^ ρ - s ^ ρ`. Synopsis 9.1. -/
theorem intervalIntegral_cpow_deriv {s : ℂ} (hs : s ∈ slitPlane) {ρ : ℝ} {R : ℝ}
    (hR : 0 ≤ R) :
    ∫ t in (0 : ℝ)..R, (ρ : ℂ) * (s + t) ^ ((ρ : ℂ) - 1) =
      (s + R) ^ (ρ : ℂ) - s ^ (ρ : ℂ) := by
  have hcont : ContinuousOn (fun t : ℝ => (s + t) ^ (ρ : ℂ)) (Icc (0 : ℝ) R) :=
    (continuousOn_add_ofReal_cpow (c := (ρ : ℂ)) hs).mono Icc_subset_Ici_self
  have hder : ∀ x ∈ Ioo (0 : ℝ) R, HasDerivAt (fun t : ℝ => (s + t) ^ (ρ : ℂ))
      ((ρ : ℂ) * (s + x) ^ ((ρ : ℂ) - 1)) x := by
    intro x hx
    exact hasDerivAt_add_ofReal_cpow
      (by simpa [add_comm] using TauCeti.ofReal_add_mem_slitPlane hs hx.1.le)
  have hint : IntervalIntegrable (fun t : ℝ => (ρ : ℂ) * (s + t) ^ ((ρ : ℂ) - 1))
      volume 0 R :=
    ((continuousOn_const.mul
      (continuousOn_add_ofReal_cpow (c := (ρ : ℂ) - 1) hs)).mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) hR
  simpa [ofReal_zero, add_zero] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hcont hder hint
/-- GAPS entry 9.1. The partial Stieltjes integrals, written with multiplication.
Synopsis 9.1. -/
theorem hasStieltjesTransform_tendsto_mul {ρ : ℝ} {f : ℝ → ℂ} {s L : ℂ}
    (h : HasStieltjesTransform ρ f s L) :
    Tendsto (fun R => ∫ t in (0 : ℝ)..R, (s + t) ^ (-ρ : ℂ) * f t) atTop (𝓝 L) :=
  Tendsto.congr (fun _ => intervalIntegral.integral_congr fun _ _ => smul_eq_mul _ _) h
/-- GAPS entry 9.1. Deviation form of the partial-integral identity. Synopsis 9.1. -/
theorem intervalIntegral_eq_cpow_deviation {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ici 0))
    {s : ℂ} (hs : s ∈ slitPlane) {ρ : ℝ} {L : ℂ} {R : ℝ} (hR : 0 ≤ R) :
    ∫ t in (0 : ℝ)..R, f t =
      ((L * s ^ (ρ : ℂ)) +
          ((s + R) ^ (ρ : ℂ) *
            ((∫ t in (0 : ℝ)..R, (s + t) ^ (-ρ : ℂ) * f t) - L))) -
        (∫ t in (0 : ℝ)..R, ((ρ : ℂ) * (s + t) ^ ((ρ : ℂ) - 1)) *
          ((∫ u in (0 : ℝ)..t, (s + u) ^ (-ρ : ℂ) * f u) - L)) := by
  let β : ℝ → ℂ := fun t => ∫ u in (0 : ℝ)..t, (s + u) ^ (-ρ : ℂ) * f u
  let u' : ℝ → ℂ := fun t => (ρ : ℂ) * (s + t) ^ ((ρ : ℂ) - 1)
  have hloc : LocallyIntegrableOn (fun t => (s + t) ^ (-ρ : ℂ) * f t) (Ici 0) :=
    hf.continuousOn_mul (continuousOn_add_ofReal_cpow (c := (-ρ : ℂ)) hs) isLocallyClosed_Ici
  have hβc : ContinuousOn β (Icc (0 : ℝ) R) :=
    (continuousOn_integral_Ici hloc).mono Icc_subset_Ici_self
  have hu'c : ContinuousOn u' (Icc (0 : ℝ) R) :=
    (continuousOn_const.mul (continuousOn_add_ofReal_cpow (c := (ρ : ℂ) - 1) hs)).mono
      Icc_subset_Ici_self
  have hintL : IntervalIntegrable (fun t => u' t * L) volume 0 R :=
    (hu'c.mul continuousOn_const).intervalIntegrable_of_Icc (μ := volume) hR
  have hintD : IntervalIntegrable (fun t => u' t * (β t - L)) volume 0 R :=
    (hu'c.mul (hβc.sub continuousOn_const)).intervalIntegrable_of_Icc (μ := volume) hR
  have hsplit : ∫ t in (0 : ℝ)..R, u' t * β t =
      (∫ t in (0 : ℝ)..R, u' t * L) + ∫ t in (0 : ℝ)..R, u' t * (β t - L) := by
    rw [← intervalIntegral.integral_add hintL hintD]
    refine intervalIntegral.integral_congr fun _ _ => ?_
    ring
  rw [intervalIntegral_eq_cpow_partial hf hs hR, hsplit, intervalIntegral.integral_mul_const]
  dsimp [u', β]
  rw [intervalIntegral_cpow_deriv hs hR]; ring
/-- GAPS entry 9.1. A constant is `o(t ^ ρ)` as `t → ∞` when `ρ > 0`. Synopsis 9.1. -/
theorem isLittleO_const_rpow {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) :
    (fun _ : ℝ => c) =o[atTop] fun t : ℝ => t ^ ρ := by
  refine (isLittleO_const_left (l := atTop)).2 (Or.inr ?_)
  refine (tendsto_rpow_atTop hρ).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Function.comp_apply, Real.norm_of_nonneg (Real.rpow_nonneg ht _)]
/-- GAPS entry 9.1. For `γ ≥ 0` and `s` in the slit plane, `(s + t) ^ γ = O(t ^ γ)`.
Synopsis 9.1. -/
theorem isBigO_add_cpow_rpow {s : ℂ} (hs : s ∈ slitPlane) {γ : ℝ} (hγ : 0 ≤ γ) :
    (fun t : ℝ => (s + t) ^ (γ : ℂ)) =O[atTop] fun t : ℝ => t ^ γ := by
  obtain ⟨K, hK, hle⟩ := exists_norm_add_cpow_le_rpow hs γ
  rw [isBigO_iff]
  refine ⟨K * 2 ^ γ, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 : 0 ≤ t := zero_le_one.trans ht; rw [Real.norm_of_nonneg (Real.rpow_nonneg ht0 _)]
  calc
    ‖(s + t) ^ (γ : ℂ)‖ ≤ K * (1 + t) ^ γ := hle t ht0
    _ ≤ K * (2 * t) ^ γ := by
      refine mul_le_mul_of_nonneg_left ?_ hK
      exact Real.rpow_le_rpow (by positivity) (by linarith) hγ
    _ = K * (2 ^ γ * t ^ γ) := by rw [Real.mul_rpow (by positivity) ht0]
    _ = (K * 2 ^ γ) * t ^ γ := by ring
/-- GAPS entry 9.1. If `β(t) → L`, then `(s + t) ^ ρ (β(t) - L) = o(t ^ ρ)`. Synopsis 9.1. -/
theorem isLittleO_cpow_mul_tendsto_sub {s : ℂ} (hs : s ∈ slitPlane) {ρ : ℝ} (hρ : 0 < ρ)
    {β : ℝ → ℂ} {L : ℂ} (hβ : Tendsto β atTop (𝓝 L)) :
    (fun t : ℝ => (s + t) ^ (ρ : ℂ) * (β t - L)) =o[atTop] fun t : ℝ => t ^ ρ := by
  have hpow : (fun t : ℝ => (s + t) ^ (ρ : ℂ)) =O[atTop] fun t : ℝ => t ^ ρ :=
    isBigO_add_cpow_rpow hs hρ.le
  have hε : (fun t : ℝ => β t - L) =o[atTop] (fun _ : ℝ => (1 : ℝ)) := by
    refine (isLittleO_one_iff _).2 ?_
    have hsub := hβ.sub (tendsto_const_nhds (x := L)); rwa [sub_self L] at hsub
  exact (hpow.mul_isLittleO hε).congr_right fun _ => mul_one _
/-- GAPS entry 9.1. `∫_0^R (1 + t) ^ (ρ - 1) dt = ((1 + R) ^ ρ - 1) / ρ`. Synopsis 9.1. -/
theorem intervalIntegral_rpow_one_add {ρ : ℝ} (hρ : 0 < ρ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ t in (0 : ℝ)..R, (1 + t) ^ (ρ - 1) = ((1 + R) ^ ρ - 1) / ρ := by
  have hder : ∀ x ∈ Ioo (0 : ℝ) R, HasDerivAt (fun t : ℝ => (1 + t) ^ ρ)
      (ρ * (1 + x) ^ (ρ - 1)) x := by
    intro x hx
    have hx1 : (0 : ℝ) < 1 + x := add_pos_of_pos_of_nonneg zero_lt_one hx.1.le
    simpa [one_mul] using ((hasDerivAt_id' x).const_add (1 : ℝ)).rpow_const
      (Or.inl (ne_of_gt hx1))
  have hbase : ContinuousOn (fun t : ℝ => (1 : ℝ) + t) (Icc (0 : ℝ) R) :=
    continuousOn_const.add continuousOn_id
  have hcont : ContinuousOn (fun t : ℝ => (1 + t) ^ ρ) (Icc (0 : ℝ) R) :=
    hbase.rpow_const fun _ ht =>
      Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (mem_Icc.mp ht).1))
  have hint : IntervalIntegrable (fun t : ℝ => ρ * (1 + t) ^ (ρ - 1)) volume 0 R :=
    (continuousOn_const.mul (hbase.rpow_const fun _ ht =>
      Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one
        (mem_Icc.mp ht).1)))).intervalIntegrable_of_Icc (μ := volume) hR
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hcont hder hint
  rw [add_zero, Real.one_rpow] at hftc
  rw [eq_div_iff hρ.ne', mul_comm, ← intervalIntegral.integral_const_mul]; exact hftc
/-- GAPS entry 9.1. Pointwise bound for `ρ (s + t) ^ (ρ - 1) z`. Synopsis 9.1. -/
theorem norm_cpow_deriv_mul_le {s : ℂ} (hs : s ∈ slitPlane) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ z : ℂ,
      ‖((ρ : ℂ) * (s + t) ^ ((ρ : ℂ) - 1)) * z‖ ≤ C * (1 + t) ^ (ρ - 1) * ‖z‖ := by
  obtain ⟨K, hK, hle⟩ := exists_norm_add_cpow_le_rpow hs (ρ - 1)
  refine ⟨ρ * K, mul_nonneg hρ.le hK, fun t ht z => ?_⟩
  have hexp : (ρ : ℂ) - 1 = ((ρ - 1 : ℝ) : ℂ) := by rw [← ofReal_one, ← ofReal_sub]
  rw [hexp, norm_mul, norm_mul, norm_cpow_real, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hnorm := hle t ht; rw [norm_cpow_real] at hnorm
  calc
    ρ * ‖s + (t : ℂ)‖ ^ (ρ - 1) * ‖z‖ ≤ ρ * (K * (1 + t) ^ (ρ - 1)) * ‖z‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg z)
      exact mul_le_mul_of_nonneg_left hnorm hρ.le
    _ = (ρ * K) * (1 + t) ^ (ρ - 1) * ‖z‖ := by ring
/-- GAPS entry 9.1. The tail coefficient coming from `ε` is at most half the target.
Synopsis 9.1. -/
theorem mul_rpow_div_le_half {c C ρ : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hρ : 0 < ρ) :
    (c * ρ / (2 * (C * 2 ^ ρ + 1))) * C * 2 ^ ρ / ρ ≤ c / 2 := by
  have hden : 0 < 2 * (C * 2 ^ ρ + 1) := by positivity
  calc
    (c * ρ / (2 * (C * 2 ^ ρ + 1))) * C * 2 ^ ρ / ρ =
        c * (C * 2 ^ ρ) / (2 * (C * 2 ^ ρ + 1)) := by field_simp [hρ.ne']
    _ ≤ c * (C * 2 ^ ρ + 1) / (2 * (C * 2 ^ ρ + 1)) := by
      refine div_le_div_of_nonneg_right ?_ hden.le
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hc.le
    _ = c / 2 := by field_simp [hρ.ne']
/-- GAPS entry 9.1. Bound the head `∫_0^A C (1 + t) ^ (ρ - 1) ‖g‖`. Synopsis 9.1. -/
theorem integral_head_mul_rpow_le {ρ C M A : ℝ} (hC : 0 ≤ C) (_hM : 0 ≤ M) (hA : 0 ≤ A)
    {g : ℝ → ℂ} (hg : ContinuousOn g (Ici 0)) (hhead : ∀ t ∈ Icc (0 : ℝ) A, ‖g t‖ ≤ M) :
    ∫ t in (0 : ℝ)..A, C * (1 + t) ^ (ρ - 1) * ‖g t‖ ≤
      C * M * ∫ t in (0 : ℝ)..A, (1 + t) ^ (ρ - 1) := by
  let w : ℝ → ℝ := fun t => (1 + t) ^ (ρ - 1)
  let dom : ℝ → ℝ := fun t => C * w t * ‖g t‖
  have hwc : ContinuousOn w (Ici 0) :=
    (continuousOn_const.add continuousOn_id).rpow_const fun t ht =>
      Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (mem_Ici.mp ht)))
  have hdomc : ContinuousOn dom (Ici 0) :=
    (continuousOn_const.mul hwc).mul (continuous_norm.comp_continuousOn hg)
  have hintA : IntervalIntegrable dom volume 0 A :=
    (hdomc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) hA
  have hwA : IntervalIntegrable w volume 0 A :=
    (hwc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) hA
  have hintM : IntervalIntegrable (fun t => C * w t * M) volume 0 A :=
    (hwA.const_mul C).mul_const M
  suffices ∫ t in (0 : ℝ)..A, dom t ≤ C * M * ∫ t in (0 : ℝ)..A, w t by
    simpa [dom, w] using this
  refine (intervalIntegral.integral_mono_on hA hintA hintM fun t ht => ?_).trans_eq ?_
  · exact mul_le_mul_of_nonneg_left (hhead t ht)
      (mul_nonneg hC (Real.rpow_nonneg (add_nonneg zero_le_one ht.1) _))
  · rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ => by ring
/-- GAPS entry 9.1. Bound the tail `∫_A^R C (1 + t) ^ (ρ - 1) ‖g‖`. Synopsis 9.1. -/
theorem integral_tail_mul_rpow_le {ρ C ε A R : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hR : A ≤ R) {g : ℝ → ℂ} (hg : ContinuousOn g (Ici 0))
    (htail : ∀ t ∈ Icc A R, ‖g t‖ ≤ ε) :
    ∫ t in A..R, C * (1 + t) ^ (ρ - 1) * ‖g t‖ ≤
      ε * C * ∫ t in (0 : ℝ)..R, (1 + t) ^ (ρ - 1) := by
  let w : ℝ → ℝ := fun t => (1 + t) ^ (ρ - 1)
  let dom : ℝ → ℝ := fun t => C * w t * ‖g t‖
  have hwpos : ∀ {t : ℝ}, 0 ≤ t → 0 ≤ w t := fun ht =>
    Real.rpow_nonneg (add_nonneg zero_le_one ht) _
  have hwc : ContinuousOn w (Ici 0) :=
    (continuousOn_const.add continuousOn_id).rpow_const fun t ht =>
      Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (mem_Ici.mp ht)))
  have hdomc : ContinuousOn dom (Ici 0) :=
    (continuousOn_const.mul hwc).mul (continuous_norm.comp_continuousOn hg)
  have hsub : Icc A R ⊆ Ici 0 := fun t ht => hA.trans ht.1
  have hintAR : IntervalIntegrable dom volume A R :=
    (hdomc.mono hsub).intervalIntegrable_of_Icc (μ := volume) hR
  have hwA : IntervalIntegrable w volume 0 A :=
    (hwc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) hA
  have hwAR : IntervalIntegrable w volume A R :=
    (hwc.mono hsub).intervalIntegrable_of_Icc (μ := volume) hR
  have hintε : IntervalIntegrable (fun t => ε * C * w t) volume A R := hwAR.const_mul (ε * C)
  have hpt : ∀ t ∈ Icc A R, dom t ≤ ε * C * w t := by
    intro t ht
    calc
      C * w t * ‖g t‖ ≤ C * w t * ε :=
        mul_le_mul_of_nonneg_left (htail t ht) (mul_nonneg hC (hwpos (hA.trans ht.1)))
      _ = ε * C * w t := by ring
  have hmono := intervalIntegral.integral_mono_on hR hintAR hintε hpt
  have hnn := intervalIntegral.integral_nonneg (μ := volume) hA fun t ht =>
    hwpos (mem_Icc.mp ht).1
  have haddw := intervalIntegral.integral_add_adjacent_intervals hwA hwAR
  suffices ∫ t in A..R, dom t ≤ ε * C * ∫ t in (0 : ℝ)..R, w t by simpa [dom, w] using this
  calc
    ∫ t in A..R, dom t ≤ ∫ t in A..R, ε * C * w t := hmono
    _ = (ε * C) * ∫ t in A..R, w t := intervalIntegral.integral_const_mul _ _
    _ ≤ (ε * C) * ∫ t in (0 : ℝ)..R, w t := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hε hC)
      linarith
    _ = ε * C * ∫ t in (0 : ℝ)..R, w t := by ring
/-- GAPS entry 9.1. Split `∫ C (1 + t) ^ (ρ - 1) ‖g‖` into a head and a tail. Synopsis 9.1. -/
theorem integral_mul_rpow_norm_le {ρ : ℝ} (hρ : 0 < ρ) {C M ε A R : ℝ} (hC : 0 ≤ C)
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hA : 0 ≤ A) (hR : A ≤ R) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Ici 0)) (hhead : ∀ t ∈ Icc (0 : ℝ) A, ‖g t‖ ≤ M)
    (htail : ∀ t ∈ Icc A R, ‖g t‖ ≤ ε) :
    ∫ t in (0 : ℝ)..R, C * (1 + t) ^ (ρ - 1) * ‖g t‖ ≤
      (C * M * ∫ t in (0 : ℝ)..A, (1 + t) ^ (ρ - 1)) + ε * C * (1 + R) ^ ρ / ρ := by
  let dom : ℝ → ℝ := fun t => C * (1 + t) ^ (ρ - 1) * ‖g t‖
  have hR0 : 0 ≤ R := hA.trans hR
  have hwc : ContinuousOn (fun t : ℝ => (1 + t) ^ (ρ - 1)) (Ici 0) :=
    (continuousOn_const.add continuousOn_id).rpow_const fun t ht =>
      Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (mem_Ici.mp ht)))
  have hdomc : ContinuousOn dom (Ici 0) :=
    (continuousOn_const.mul hwc).mul (continuous_norm.comp_continuousOn hg)
  have hintA : IntervalIntegrable dom volume 0 A :=
    (hdomc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) hA
  have hsubAR : Icc A R ⊆ Ici 0 := fun t ht => hA.trans (mem_Icc.mp ht).1
  have hintAR : IntervalIntegrable dom volume A R :=
    (hdomc.mono hsubAR).intervalIntegrable_of_Icc (μ := volume) hR
  have hadd := intervalIntegral.integral_add_adjacent_intervals hintA hintAR
  have hheadI := integral_head_mul_rpow_le (ρ := ρ) hC hM hA hg hhead
  have htailI := integral_tail_mul_rpow_le (ρ := ρ) hC hε hA hR hg htail
  have hpow := intervalIntegral_rpow_one_add hρ hR0
  suffices ∫ t in (0 : ℝ)..R, dom t ≤
      (C * M * ∫ t in (0 : ℝ)..A, (1 + t) ^ (ρ - 1)) + ε * C * (1 + R) ^ ρ / ρ by
    simpa [dom] using this
  calc
    ∫ t in (0 : ℝ)..R, dom t = (∫ t in (0 : ℝ)..A, dom t) + ∫ t in A..R, dom t := by
      rw [← hadd]
    _ ≤ (C * M * ∫ t in (0 : ℝ)..A, (1 + t) ^ (ρ - 1)) +
        ε * C * ∫ t in (0 : ℝ)..R, (1 + t) ^ (ρ - 1) := add_le_add hheadI htailI
    _ = (C * M * ∫ t in (0 : ℝ)..A, (1 + t) ^ (ρ - 1)) +
        ε * C * (((1 + R) ^ ρ - 1) / ρ) := by rw [hpow]
    _ ≤ (C * M * ∫ t in (0 : ℝ)..A, (1 + t) ^ (ρ - 1)) + ε * C * (1 + R) ^ ρ / ρ := by
      have hsub : ((1 + R) ^ ρ - 1) / ρ ≤ (1 + R) ^ ρ / ρ :=
        div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hρ.le
      refine add_le_add_right ?_ (C * M * ∫ t in (0 : ℝ)..A, (1 + t) ^ (ρ - 1))
      calc
        ε * C * (((1 + R) ^ ρ - 1) / ρ) ≤ ε * C * ((1 + R) ^ ρ / ρ) :=
          mul_le_mul_of_nonneg_left hsub (mul_nonneg hε hC)
        _ = ε * C * (1 + R) ^ ρ / ρ := by ring
/-- GAPS entry 9.1. A fixed head plus a small tail is at most `c R ^ ρ`. Synopsis 9.1. -/
theorem head_add_tail_le_mul_rpow {c C ρ ε H R : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hε0 : 0 ≤ ε) (hR0 : 0 ≤ R) (hR1 : 1 ≤ R)
    (hε : ε = c * ρ / (2 * (C * 2 ^ ρ + 1))) (hRp : (2 * H) / c ≤ R ^ ρ) :
    H + ε * C * (1 + R) ^ ρ / ρ ≤ c * R ^ ρ := by
  have hpow : (1 + R) ^ ρ ≤ 2 ^ ρ * R ^ ρ := by
    calc
      (1 + R) ^ ρ ≤ (2 * R) ^ ρ := Real.rpow_le_rpow (by positivity) (by linarith) hρ.le
      _ = 2 ^ ρ * R ^ ρ := Real.mul_rpow (by positivity) hR0
  have htail : ε * C * (1 + R) ^ ρ / ρ ≤ (c / 2) * R ^ ρ := by
    calc
      ε * C * (1 + R) ^ ρ / ρ ≤ ε * C * (2 ^ ρ * R ^ ρ) / ρ := by
        refine div_le_div_of_nonneg_right ?_ hρ.le
        exact mul_le_mul_of_nonneg_left hpow (mul_nonneg hε0 hC)
      _ = (ε * C * 2 ^ ρ / ρ) * R ^ ρ := by ring
      _ ≤ (c / 2) * R ^ ρ := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hR0 _)
        simpa [hε] using mul_rpow_div_le_half hc hC hρ
  have hhead : H ≤ (c / 2) * R ^ ρ := by
    have hc2 : (0 : ℝ) ≤ c / 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hRp hc2
    have heq : H = (c / 2) * ((2 * H) / c) := by field_simp [hc.ne']
    exact heq.trans_le hmul
  linarith
/-- GAPS entry 9.1. If `g(t) → 0`, then `∫_0^R ρ (s + t) ^ (ρ - 1) g(t) dt = o(R ^ ρ)`.
Synopsis 9.1. -/
theorem isLittleO_integral_cpow_mul_tendsto_zero {s : ℂ} (hs : s ∈ slitPlane) {ρ : ℝ}
    (hρ : 0 < ρ) {g : ℝ → ℂ} (hg : ContinuousOn g (Ici 0)) (h0 : Tendsto g atTop (𝓝 0)) :
    (fun R => ∫ t in (0 : ℝ)..R, ((ρ : ℂ) * (s + t) ^ ((ρ : ℂ) - 1)) * g t) =o[atTop]
      fun R : ℝ => R ^ ρ := by
  obtain ⟨C, hC, hle⟩ := norm_cpow_deriv_mul_le hs hρ
  rw [isLittleO_iff]
  intro c hc
  set ε : ℝ := c * ρ / (2 * (C * 2 ^ ρ + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨A0, hA0⟩ := eventually_atTop.mp (h0.eventually (Metric.ball_mem_nhds (0 : ℂ) hε))
  let A : ℝ := max A0 0
  have hA : 0 ≤ A := le_max_right _ _
  obtain ⟨M0, hM0⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) A)).exists_bound_of_continuousOn
    (hg.mono Icc_subset_Ici_self)
  let M : ℝ := max M0 0
  have hM : 0 ≤ M := le_max_right _ _
  have hMb : ∀ t ∈ Icc (0 : ℝ) A, ‖g t‖ ≤ M := fun t ht => (hM0 t ht).trans (le_max_left _ _)
  set H : ℝ := C * M * ∫ t in (0 : ℝ)..A, (1 + t) ^ (ρ - 1)
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop hρ).eventually (eventually_ge_atTop ((2 * H) / c))] with R hRA hR1 hRp
  have hR0 : 0 ≤ R := hA.trans hRA
  have hsm : ∀ t ∈ Icc A R, ‖g t‖ ≤ ε := by
    intro t ht
    have hmem := hA0 t ((le_max_left _ _).trans ht.1); rw [dist_eq_norm, sub_zero] at hmem
    exact hmem.le
  let dom : ℝ → ℝ := fun t => C * (1 + t) ^ (ρ - 1) * ‖g t‖
  have hdomc : ContinuousOn dom (Ici 0) :=
    (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const fun t ht =>
      Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (mem_Ici.mp ht))))).mul
      (continuous_norm.comp_continuousOn hg)
  have hintD : IntervalIntegrable dom volume 0 R :=
    (hdomc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) hR0
  have hI := integral_mul_rpow_norm_le hρ hC hM hε.le hA hRA hg hMb hsm
  have hsum := head_add_tail_le_mul_rpow hc hC hρ hε.le hR0 hR1 rfl hRp
  calc
    ‖∫ t in (0 : ℝ)..R, ((ρ : ℂ) * (s + t) ^ ((ρ : ℂ) - 1)) * g t‖ ≤ ∫ t in (0 : ℝ)..R, dom t :=
      intervalIntegral.norm_integral_le_of_norm_le hR0
        (ae_of_all _ fun t ht => by simpa [dom] using hle t (le_of_lt ht.1) (g t)) hintD
    _ ≤ H + ε * C * (1 + R) ^ ρ / ρ := by simpa [H, dom] using hI
    _ ≤ c * R ^ ρ := hsum
    _ = c * ‖R ^ ρ‖ := by rw [Real.norm_of_nonneg (Real.rpow_nonneg hR0 _)]
/-- Synopsis 9.1: if `S_ρ f(s₀)` converges (improperly) at some `s₀` in the slit plane, then
`∫_0^t f = o(t^ρ)` as `t → ∞`. GAPS entry 9.1; Zayed, Theorem 8.1, p. 177. -/
theorem isLittleO_integral_of_hasStieltjesTransform {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) {s₀ : ℂ} {L : ℂ}
    (h : HasStieltjesTransform ρ f s₀ L) (hs₀ : s₀ ∈ slitPlane) :
    (fun t => ∫ u in (0 : ℝ)..t, f u) =o[atTop] fun t : ℝ => t ^ ρ := by
  have hβ : Tendsto (fun R => ∫ t in (0 : ℝ)..R, (s₀ + t) ^ (-ρ : ℂ) * f t) atTop (𝓝 L) :=
    hasStieltjesTransform_tendsto_mul h
  have hloc : LocallyIntegrableOn (fun t => (s₀ + t) ^ (-ρ : ℂ) * f t) (Ici 0) :=
    hf.continuousOn_mul (continuousOn_add_ofReal_cpow (c := (-ρ : ℂ)) hs₀) isLocallyClosed_Ici
  have hβc : ContinuousOn (fun t => (∫ u in (0 : ℝ)..t, (s₀ + u) ^ (-ρ : ℂ) * f u) - L)
      (Ici 0) := (continuousOn_integral_Ici hloc).sub continuousOn_const
  have hEq : (fun R => ∫ u in (0 : ℝ)..R, f u) =ᶠ[atTop]
      (fun R => ((L * s₀ ^ (ρ : ℂ)) +
          ((s₀ + R) ^ (ρ : ℂ) *
            ((∫ t in (0 : ℝ)..R, (s₀ + t) ^ (-ρ : ℂ) * f t) - L))) -
        (∫ t in (0 : ℝ)..R, ((ρ : ℂ) * (s₀ + t) ^ ((ρ : ℂ) - 1)) *
          ((∫ u in (0 : ℝ)..t, (s₀ + u) ^ (-ρ : ℂ) * f u) - L))) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact intervalIntegral_eq_cpow_deviation hf hs₀ hR
  refine hEq.trans_isLittleO (((isLittleO_const_rpow (c := L * s₀ ^ (ρ : ℂ)) hρ).add
    (isLittleO_cpow_mul_tendsto_sub hs₀ hρ hβ)).sub
    (isLittleO_integral_cpow_mul_tendsto_zero hs₀ hρ hβc (by
      have hsub := hβ.sub (tendsto_const_nhds (x := L)); rwa [sub_self L] at hsub)))
/-- GAPS entry 9.1. `(s₀ + t)^ρ (s + t)^(-ρ) → 1` as `t → ∞`. Synopsis 9.1. -/
theorem tendsto_kernel_ratio {s s₀ : ℂ} (ρ : ℝ) :
    Tendsto (fun t : ℝ => (s₀ + t) ^ (ρ : ℂ) * (s + t) ^ (-ρ : ℂ)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun t : ℝ => (t : ℂ)⁻¹) atTop (𝓝 (0 : ℂ)) := by
    refine tendsto_inv₀_cobounded.comp ((tendsto_norm_atTop_iff_cobounded).1 ?_)
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Complex.norm_real, Real.norm_of_nonneg ht]; exact le_rfl
  have hfac : (fun t : ℝ => (s₀ + t) ^ (ρ : ℂ) * (s + t) ^ (-ρ : ℂ)) =ᶠ[atTop]
      (fun t => (1 + s₀ * (t : ℂ)⁻¹) ^ (ρ : ℂ) *
        (1 + s * (t : ℂ)⁻¹) ^ (-ρ : ℂ)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have hne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht0.ne'
    have harg (z : ℂ) : arg (t : ℂ) + arg z ∈ Ioc (-π) π := by
      rw [arg_ofReal_of_nonneg ht0.le, zero_add]; exact arg_mem_Ioc z
    have hmul (z : ℂ) : (t : ℂ) * (1 + z * (t : ℂ)⁻¹) = z + t := by
      rw [mul_add, mul_one, mul_left_comm (t : ℂ) z (t : ℂ)⁻¹, mul_inv_cancel₀ hne,
        mul_one, add_comm]
    rw [← hmul s₀, ← hmul s, mul_cpow (harg _) (ρ : ℂ), mul_cpow (harg _) (-ρ : ℂ),
      mul_mul_mul_comm, mul_cpow_neg_eq_one hne, one_mul]
  have hbase (z : ℂ) : Tendsto (fun t : ℝ => (1 : ℂ) + z * (t : ℂ)⁻¹) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℂ))).add ((tendsto_const_nhds (x := z)).mul hinv)
    rwa [mul_zero, add_zero] at h
  refine ((?_ : Tendsto (fun t : ℝ => (1 + s₀ * (t : ℂ)⁻¹) ^ (ρ : ℂ) *
      (1 + s * (t : ℂ)⁻¹) ^ (-ρ : ℂ)) atTop (𝓝 1))).congr' hfac.symm
  simpa [one_cpow, mul_one] using
    ((hbase s₀).cpow (tendsto_const_nhds (x := (ρ : ℂ))) one_mem_slitPlane).mul
      ((hbase s).cpow (tendsto_const_nhds (x := (-ρ : ℂ))) one_mem_slitPlane)
/-- GAPS entry 9.1. Derivative of `(s₀ + ·)^ρ (s + ·)^(-ρ)`. Synopsis 9.1. -/
theorem hasDerivAt_kernel_ratio {s s₀ : ℂ} (hs : s ∈ slitPlane) (hs₀ : s₀ ∈ slitPlane)
    {ρ : ℝ} {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun x : ℝ => (s₀ + x) ^ (ρ : ℂ) * (s + x) ^ (-ρ : ℂ))
      (((ρ : ℂ) * (s - s₀)) * ((s₀ + t) ^ ((ρ : ℂ) - 1) *
        (s + t) ^ ((-ρ : ℂ) - 1))) t := by
  have hu := hasDerivAt_add_ofReal_cpow (c := (ρ : ℂ))
    (by simpa [add_comm] using TauCeti.ofReal_add_mem_slitPlane hs₀ ht)
  have hv := hasDerivAt_add_ofReal_cpow (c := (-ρ : ℂ))
    (by simpa [add_comm] using TauCeti.ofReal_add_mem_slitPlane hs ht)
  refine (hu.mul hv).congr_deriv ?_
  have hsne : s + (t : ℂ) ≠ 0 := slitPlane_ne_zero
    (by simpa [add_comm] using TauCeti.ofReal_add_mem_slitPlane hs ht)
  have hs₀ne : s₀ + (t : ℂ) ≠ 0 := slitPlane_ne_zero
    (by simpa [add_comm] using TauCeti.ofReal_add_mem_slitPlane hs₀ ht)
  have hvpow : (s + t) ^ (-ρ : ℂ) =
      (s + t) ^ ((-ρ : ℂ) - 1) * (s + t) ^ (1 : ℂ) := by
    rw [← cpow_add ((-ρ : ℂ) - 1) (1 : ℂ) hsne]; congr 1
    ring
  have hupow : (s₀ + t) ^ (ρ : ℂ) =
      (s₀ + t) ^ ((ρ : ℂ) - 1) * (s₀ + t) ^ (1 : ℂ) := by
    rw [← cpow_add ((ρ : ℂ) - 1) (1 : ℂ) hs₀ne]; congr 1
    ring
  rw [hvpow, hupow, cpow_one, cpow_one]; ring
/-- GAPS entry 9.1. Kernel-ratio integration by parts on `[0, R]`. Synopsis 9.1. -/
theorem intervalIntegral_kernel_ratio {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ici 0))
    {s s₀ : ℂ} (hs : s ∈ slitPlane) (hs₀ : s₀ ∈ slitPlane) {ρ : ℝ} {R : ℝ} (hR : 0 ≤ R) :
    ∫ t in (0 : ℝ)..R, (s + t) ^ (-ρ : ℂ) * f t =
      (((s₀ + R) ^ (ρ : ℂ) * (s + R) ^ (-ρ : ℂ)) *
          ∫ t in (0 : ℝ)..R, (s₀ + t) ^ (-ρ : ℂ) * f t) -
        ∫ t in (0 : ℝ)..R,
          (((ρ : ℂ) * (s - s₀)) * ((s₀ + t) ^ ((ρ : ℂ) - 1) *
              (s + t) ^ ((-ρ : ℂ) - 1))) *
            ∫ u in (0 : ℝ)..t, (s₀ + u) ^ (-ρ : ℂ) * f u := by
  have hintφ : IntervalIntegrable (fun t => (s₀ + t) ^ (-ρ : ℂ) * f t) volume 0 R := by
    have hker : ContinuousOn (fun t : ℝ => (s₀ + t) ^ (-ρ : ℂ)) (uIcc 0 R) := by
      simpa [uIcc_of_le hR] using (continuousOn_add_ofReal_cpow (c := (-ρ : ℂ)) hs₀).mono
        (Icc_subset_Ici_self : Icc (0 : ℝ) R ⊆ Ici 0)
    have hintf : IntervalIntegrable f volume 0 R :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hR).mpr
        (hf.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc)
    exact hintf.continuousOn_mul hker
  have hu : ∀ x ∈ Icc (0 : ℝ) R, HasDerivAt
      (fun y : ℝ => (s₀ + y) ^ (ρ : ℂ) * (s + y) ^ (-ρ : ℂ))
      (((ρ : ℂ) * (s - s₀)) * ((s₀ + x) ^ ((ρ : ℂ) - 1) *
        (s + x) ^ ((-ρ : ℂ) - 1))) x :=
    fun x hx => hasDerivAt_kernel_ratio hs hs₀ hx.1
  have hu' : ContinuousOn (fun x : ℝ => ((ρ : ℂ) * (s - s₀)) *
      ((s₀ + x) ^ ((ρ : ℂ) - 1) * (s + x) ^ ((-ρ : ℂ) - 1)))
      (Icc (0 : ℝ) R) :=
    (continuousOn_const.mul ((continuousOn_add_ofReal_cpow (c := (ρ : ℂ) - 1) hs₀).mul
      (continuousOn_add_ofReal_cpow (c := (-ρ : ℂ) - 1) hs))).mono Icc_subset_Ici_self
  have hparts := intervalIntegral_mul_primitive_complex hR hu hu' hintφ
  have hEq : EqOn (fun t => ((s₀ + t) ^ (ρ : ℂ) * (s + t) ^ (-ρ : ℂ)) *
      ((s₀ + t) ^ (-ρ : ℂ) * f t)) (fun t => (s + t) ^ (-ρ : ℂ) * f t) (uIcc 0 R) := by
    intro t ht
    rw [uIcc_of_le hR] at ht
    dsimp only
    have hkey := mul_cpow_neg_eq_one (z := s₀ + t) (c := (ρ : ℂ))
      (slitPlane_ne_zero (by simpa [add_comm] using TauCeti.ofReal_add_mem_slitPlane hs₀ ht.1))
    calc
      ((s₀ + t) ^ (ρ : ℂ) * (s + t) ^ (-ρ : ℂ)) * ((s₀ + t) ^ (-ρ : ℂ) * f t) =
          (s₀ + t) ^ (ρ : ℂ) * (s₀ + t) ^ (-ρ : ℂ) * ((s + t) ^ (-ρ : ℂ) * f t) := by
        ring
      _ = (s + t) ^ (-ρ : ℂ) * f t := by rw [hkey, one_mul]
  rw [intervalIntegral.integral_congr hEq] at hparts; exact hparts
/-- GAPS entry 9.1. The kernel-ratio remainder is integrable on `(0, ∞)`. Synopsis 9.1. -/
theorem integrableOn_kernel_ratio_partial {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) {s₀ : ℂ} (hs₀ : s₀ ∈ slitPlane) {s : ℂ}
    (hs : s ∈ slitPlane) {L : ℂ} (hβ : Tendsto (fun R =>
      ∫ t in (0 : ℝ)..R, (s₀ + t) ^ (-ρ : ℂ) * f t) atTop (𝓝 L)) :
    IntegrableOn (fun t : ℝ => (((ρ : ℂ) * (s - s₀)) *
      ((s₀ + t) ^ ((ρ : ℂ) - 1) * (s + t) ^ ((-ρ : ℂ) - 1))) *
        ∫ u in (0 : ℝ)..t, (s₀ + u) ^ (-ρ : ℂ) * f u) (Ioi 0) := by
  let g : ℝ → ℂ := fun t => (((ρ : ℂ) * (s - s₀)) *
    ((s₀ + t) ^ ((ρ : ℂ) - 1) * (s + t) ^ ((-ρ : ℂ) - 1))) *
      ∫ u in (0 : ℝ)..t, (s₀ + u) ^ (-ρ : ℂ) * f u
  have hφ : LocallyIntegrableOn (fun t => (s₀ + t) ^ (-ρ : ℂ) * f t) (Ici 0) :=
    hf.continuousOn_mul (continuousOn_add_ofReal_cpow (c := (-ρ : ℂ)) hs₀)
      isLocallyClosed_Ici
  have hcont : ContinuousOn g (Ici 0) :=
    ((continuousOn_const.mul ((continuousOn_add_ofReal_cpow (c := (ρ : ℂ) - 1) hs₀).mul
      (continuousOn_add_ofReal_cpow (c := (-ρ : ℂ) - 1) hs))).mul
        (continuousOn_integral_Ici hφ))
  have hloc : LocallyIntegrableOn g (Ici 0) := hcont.locallyIntegrableOn measurableSet_Ici
  have hexp : (ρ : ℂ) - 1 = ((ρ - 1 : ℝ) : ℂ) := by rw [← ofReal_one, ← ofReal_sub]
  have hexp' : (-ρ : ℂ) - 1 = ((-(ρ + 1) : ℝ) : ℂ) := by
    rw [sub_eq_add_neg, ← ofReal_one, ← ofReal_neg, ← ofReal_neg, ← ofReal_add]; congr 1
    ring
  have h₀ : (fun t : ℝ => (s₀ + t) ^ ((ρ : ℂ) - 1)) =O[atTop] fun t => t ^ (ρ - 1) := by
    rcases le_or_gt (0 : ℝ) (ρ - 1) with hγ | hγ
    · exact (isBigO_add_cpow_rpow hs₀ hγ).congr_left fun _ => by rw [← hexp]
    · exact (isBigO_add_cpow_of_neg hγ hs₀).congr_left fun _ => by rw [← hexp]
  have h₁ : (fun t : ℝ => (s + t) ^ ((-ρ : ℂ) - 1)) =O[atTop]
      fun t => t ^ (-(ρ + 1)) :=
    (isBigO_add_cpow_of_neg (by linarith : -(ρ + 1) < 0) hs).congr_left fun _ => by
      rw [← hexp']
  have hder : (fun t : ℝ => ((ρ : ℂ) * (s - s₀)) *
      ((s₀ + t) ^ ((ρ : ℂ) - 1) * (s + t) ^ ((-ρ : ℂ) - 1))) =O[atTop]
      fun t => t ^ (-2 : ℝ) :=
    (((h₀.mul h₁).const_mul_left ((ρ : ℂ) * (s - s₀))).congr_left fun _ => by
      ring).trans_eventuallyEq (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [← Real.rpow_add ht]; exact congrArg (fun e => t ^ e) (by ring))
  have hmul := hder.mul (hβ.isBigO_one ℝ)
  have hfin : g =O[atTop] fun t => t ^ (-2 : ℝ) :=
    hmul.congr (fun _ => by ring) (fun _ => mul_one _)
  exact (hloc.integrableOn_of_isBigO_atTop hfin
    (integrableAtFilter_rpow_atTop_iff.mpr (by linarith : (-2 : ℝ) < -1))).mono
    Ioi_subset_Ici_self le_rfl
/-! ### General `ρ > 0`, improper convergence (synopsis 9.1, 9.2) -/
/-- Synopsis 9.1: for `ρ > 0` and `f` locally integrable on `[0, ∞)`, if the improper integral
`S_ρ f(s₀)` converges at one point `s₀` of the slit plane, it converges at every point of the
slit plane. GAPS entry 9.1; Zayed, Theorem 8.1, p. 177. -/
theorem HasStieltjesTransform.exists_of_mem_slitPlane {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) {s₀ : ℂ} {L : ℂ}
    (h : HasStieltjesTransform ρ f s₀ L) (hs₀ : s₀ ∈ slitPlane) {s : ℂ}
    (hs : s ∈ slitPlane) : ∃ L', HasStieltjesTransform ρ f s L' := by
  set β : ℝ → ℂ := fun R => ∫ t in (0 : ℝ)..R, (s₀ + t) ^ (-ρ : ℂ) * f t
  have hβ : Tendsto β atTop (𝓝 L) := hasStieltjesTransform_tendsto_mul h
  have hint := integrableOn_kernel_ratio_partial hρ hf hs₀ hs hβ
  have hrest := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hboundary : Tendsto (fun R =>
      ((s₀ + R) ^ (ρ : ℂ) * (s + R) ^ (-ρ : ℂ)) * β R) atTop (𝓝 (1 * L)) :=
    (tendsto_kernel_ratio (s := s) (s₀ := s₀) ρ).mul hβ
  refine ⟨L - ∫ t in Ioi (0 : ℝ), (((ρ : ℂ) * (s - s₀)) *
      ((s₀ + t) ^ ((ρ : ℂ) - 1) * (s + t) ^ ((-ρ : ℂ) - 1))) *
      ∫ u in (0 : ℝ)..t, (s₀ + u) ^ (-ρ : ℂ) * f u, ?_⟩
  rw [hasStieltjesTransform_iff]
  have hform : (fun R => ((s₀ + R) ^ (ρ : ℂ) * (s + R) ^ (-ρ : ℂ)) * β R -
      ∫ t in (0 : ℝ)..R, (((ρ : ℂ) * (s - s₀)) *
        ((s₀ + t) ^ ((ρ : ℂ) - 1) * (s + t) ^ ((-ρ : ℂ) - 1))) * β t) =ᶠ[atTop]
      (fun R => ∫ t in (0 : ℝ)..R, (s + t) ^ (-ρ : ℂ) • f t) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [intervalIntegral.integral_congr fun _ _ => smul_eq_mul _ _]
    simpa [β] using (intervalIntegral_kernel_ratio hf hs hs₀ hR).symm
  refine Tendsto.congr' hform ?_
  simpa [β, mul_one] using hboundary.sub hrest

/-- Synopsis 9.1 (converse): if `∫_0^t f = O(t^{ρ-δ})` as `t → ∞` for some `δ > 0`, then
`S_ρ f(s)` converges at every point of the slit plane. GAPS entry 9.1; Zayed, Theorem 8.1,
p. 177. -/
theorem exists_hasStieltjesTransform_of_isBigO {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) {δ : ℝ} (hδ : 0 < δ)
    (hO : (fun t => ∫ u in (0 : ℝ)..t, f u) =O[atTop] fun t : ℝ => t ^ (ρ - δ)) {s : ℂ}
    (hs : s ∈ slitPlane) : ∃ L, HasStieltjesTransform ρ f s L := by
  let F : ℝ → ℂ := fun t => ∫ u in (0 : ℝ)..t, f u
  let ker : ℝ → ℂ := fun t => (-ρ : ℂ) * (s + t) ^ ((-ρ : ℂ) - 1)
  have hint := integrableOn_kernel_deriv_mul_isBigO hρ hδ hf hO hs
  have hboundary : Tendsto (fun R => (s + R) ^ (-ρ : ℂ) * F R) atTop (𝓝 0) :=
    tendsto_neg_cpow_mul_isBigO hρ hδ hO hs
  have hrest : Tendsto (fun R => ∫ t in (0 : ℝ)..R, ker t * F t) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), ker t * F t)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  refine ⟨-(∫ t in Ioi (0 : ℝ), ker t * F t), ?_⟩
  rw [hasStieltjesTransform_iff]
  have hform :
      (fun R => ((s + R) ^ (-ρ : ℂ) * F R) - ∫ t in (0 : ℝ)..R, ker t * F t) =ᶠ[atTop]
        fun R => ∫ t in (0 : ℝ)..R, (s + t) ^ (-ρ : ℂ) • f t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [intervalIntegral.integral_congr fun _ _ => smul_eq_mul _ _]
    dsimp [F, ker]
    exact (intervalIntegral_stieltjes_eq_boundary hf hs hR).symm
  refine Tendsto.congr' hform ?_
  simpa [F, ker, zero_sub] using hboundary.sub hrest

end SFIT.Stieltjes
