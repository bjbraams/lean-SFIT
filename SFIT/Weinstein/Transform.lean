/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Weinstein.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import DLMF.Bessel.ClassicalIntegralTransforms
import SFIT.Weinstein.GaussianIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# The Weinstein transform: kernel, transform, translation and convolution

Notation as in `SFIT.Weinstein.Basic.Kernel`: `E` is a finite-dimensional real inner product
space, `x = (x', x_d) ∈ E × ℝ`, `μ_α = weinsteinMeasure E α`, `Λ_α = weinsteinKernel α`,
`𝓕_α = weinsteinTransform α` and `𝒥_α = SFIT.Hankel.besselJNormalized α`. All theorems assume
real `α > -1/2` unless stated otherwise.

## Main results

* 16.1: `weinsteinMeasure_hasTemperateGrowth`, `memLp_of_mem_weinsteinSchwartz`,
  `dense_weinsteinSchwartz`.
* 16.3: `besselJNormalized_eq_integral_cos` (the Poisson integral, lean-DLMF's
  `DLMF.Bessel.regularized0F1_eq_poisson_cos` times `Γ(α+1)`),
  `norm_iteratedDeriv_besselJNormalized_le` (by differentiating the Poisson integral),
  `forall_norm_besselJNormalized_le_one_iff` (admitted).
* 16.4: `eq_besselJNormalized_of_bessel_ode`, `norm_besselJNormalized_real_le_one`,
  `norm_weinsteinKernel_le_one`, `weinsteinOperator_weinsteinKernel` (admitted).
* 16.5: `continuous_weinsteinTransform`, `norm_weinsteinTransform_le`,
  `integral_weinsteinTransform_mul`, `tendsto_weinsteinTransform_cocompact` (admitted).
* 16.6 and 16.8 (inversion and Plancherel) are in `SFIT.Weinstein.Inversion`.
* 16.7: `weinsteinTransform_gaussian`, by Fubini from the two factors in
  `SFIT.Weinstein.GaussianIntegral`. The operational rule 16.9 is in
  `SFIT.Weinstein.Operational`.
* 16.10 and 16.11 (admitted): `besselJNormalized_mul_besselJNormalized`,
  `weinsteinTranslation_one`, `re_weinsteinTranslation_nonneg`,
  `eLpNorm_weinsteinTranslation_le`, `weinsteinTransform_weinsteinTranslation`,
  `integrable_weinsteinConvolution`, `weinsteinTransform_weinsteinConvolution`,
  `eLpNorm_weinsteinConvolution_le`.

For `α > -1/2` the measure is supported on `{x_d > 0}` and has temperate growth, so an even
Schwartz representative lies in every `L^p`. The weighted energy of the difference of two
solutions of the Bessel equation (`SFIT.Hankel.deriv_deriv_besselJNormalized_add`) gives
uniqueness at the singular endpoint. The decreasing energy `|𝒥_α|² + |𝒥_α′|²` on the positive
real axis controls the kernel. Dominated convergence and Fubini give continuity and the
multiplication formula for integrable inputs.

Synopsis 16.1–16.11; GAPS entries 16.1, 16.3–16.7 and 16.10. Upadhyay–Sartaj, §4,
pp. 29–42.
-/

public noncomputable section

open MeasureTheory Set Filter Complex
open scoped RealInnerProductSpace ENNReal Topology SchwartzMap ContDiff

namespace SFIT.Weinstein

open SFIT.Hankel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Weinstein measure is supported on `{x_d > 0}`: `{x_d ≤ 0}` is a null set. GAPS entry
16.1; Synopsis 16.1. -/
theorem weinsteinMeasure_snd_le_zero (α : ℝ) :
    weinsteinMeasure E α {x : E × ℝ | x.2 ≤ 0} = 0 := by
  rw [weinsteinMeasure_def]
  have hset : {x : E × ℝ | x.2 ≤ 0} = (univ : Set E) ×ˢ Iic (0 : ℝ) := by
    ext x
    simp [Set.mem_prod]
  have hν : ((volume.restrict (Ioi (0 : ℝ))).withDensity
      fun t ↦ ENNReal.ofReal (t ^ (2 * α + 1))) (Iic 0) = 0 := by
    rw [withDensity_apply _ measurableSet_Iic]
    refine setLIntegral_measure_zero _ _ ?_
    rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm, Set.Ioi_inter_Iic,
      Ioc_eq_empty (lt_irrefl _), measure_empty]
  rw [hset, smul_apply, smul_eq_mul, Measure.prod_prod, hν, mul_zero, mul_zero]

/-- `μ_α`-almost every point has `x_d > 0`. GAPS entry 16.1; Synopsis 16.1. -/
theorem ae_weinsteinMeasure_snd_pos (α : ℝ) : ∀ᵐ x ∂weinsteinMeasure E α, 0 < x.2 := by
  rw [ae_iff]
  simpa only [not_lt] using weinsteinMeasure_snd_le_zero (E := E) α

/-- For `α ≥ -1/2` the Weinstein measure is locally finite. GAPS entry 16.1; Synopsis 16.1. -/
theorem isLocallyFiniteMeasure_weinsteinMeasure {α : ℝ} (hα : -1 / 2 ≤ α) :
    IsLocallyFiniteMeasure (weinsteinMeasure E α) := by
  have : IsLocallyFiniteMeasure ((volume.restrict (Ioi (0 : ℝ))).withDensity
      fun t ↦ ENNReal.ofReal (t ^ (2 * α + 1))) :=
    IsLocallyFiniteMeasure.withDensity_ofReal
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))
  rw [weinsteinMeasure_def]
  exact Measure.isLocallyFiniteMeasure_smul _ ENNReal.ofReal_ne_top

/-- For `α > -1/2` and `m > 2α + 2`, `(1 + |t|)^{-m}` is integrable against `t^{2α+1} dt` on
`(0, ∞)`. The exponent `2α+1` is positive, so the weight is at most `(1 + t)^{2α+1}` and the
product is a negative power of `1 + |t|` of order greater than `1`. GAPS entry 16.1; Synopsis
16.1. -/
theorem integrable_one_add_abs_rpow_weinsteinWeight {α : ℝ} (hα : -1 / 2 < α) {m : ℕ}
    (hm : 2 * α + 2 < (m : ℝ)) :
    Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-(m : ℝ)))
      ((volume.restrict (Ioi (0 : ℝ))).withDensity
        fun t ↦ ENNReal.ofReal (t ^ (2 * α + 1))) := by
  have hβ : 0 < 2 * α + 1 := by linarith
  have hcont : Continuous fun t : ℝ ↦ t ^ (2 * α + 1) :=
    continuous_id.rpow_const fun _ ↦ Or.inr hβ.le
  have hmeas : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (2 * α + 1)) :=
    (ENNReal.continuous_ofReal.comp hcont).measurable
  rw [integrable_withDensity_iff hmeas (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun t : ℝ ↦ (1 + |t|) ^ (-(m : ℝ)) *
        (ENNReal.ofReal (t ^ (2 * α + 1))).toReal) =ᵐ[volume.restrict (Ioi 0)]
      fun t ↦ (1 + |t|) ^ (-(m : ℝ)) * t ^ (2 * α + 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le _)]
  rw [integrable_congr hcongr]
  have hr : (Module.finrank ℝ ℝ : ℝ) < m - (2 * α + 1) := by
    rw [Module.finrank_self, Nat.cast_one, lt_sub_iff_add_lt,
      show (1 : ℝ) + (2 * α + 1) = 2 * α + 2 by ring]
    exact hm
  have hbase : Integrable (fun t : ℝ ↦ (1 + ‖t‖) ^ (-(m - (2 * α + 1))))
      (volume : Measure ℝ) :=
    integrable_one_add_norm (μ := (volume : Measure ℝ)) hr
  have hdom : Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-(m - (2 * α + 1))))
      (volume.restrict (Ioi (0 : ℝ))) := by
    simpa [IntegrableOn, Real.norm_eq_abs] using hbase.integrableOn (s := Ioi (0 : ℝ))
  refine Integrable.mono' hdom
    ((Continuous.mul
        ((continuous_const.add continuous_abs).rpow_const
          (fun t ↦ Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (abs_nonneg t)))))
        (continuous_id.rpow_const (fun _ ↦ Or.inr hβ.le)))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  rw [abs_of_pos ht0, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg ht0.le _))]
  calc
    (1 + t) ^ (-(m : ℝ)) * t ^ (2 * α + 1) ≤
        (1 + t) ^ (-(m : ℝ)) * (1 + t) ^ (2 * α + 1) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ht0.le (le_add_of_nonneg_left zero_le_one) hβ.le) (by positivity)
    _ = (1 + t) ^ (-(m : ℝ) + (2 * α + 1)) := (Real.rpow_add (by positivity) _ _).symm
    _ = (1 + t) ^ (-(m - (2 * α + 1))) := by
      rw [show -(m : ℝ) + (2 * α + 1) = -(m - (2 * α + 1)) by ring]

/-- For `α > -1/2` the Weinstein measure has temperate growth: some negative power of `1 + ‖x‖`
is integrable. The weight `t^{2α+1}` grows at most polynomially on `{x_d > 0}`, and the measure
vanishes on `{x_d ≤ 0}`. GAPS entry 16.1; Synopsis 16.1. -/
theorem weinsteinMeasure_hasTemperateGrowth {α : ℝ} (hα : -1 / 2 < α) :
    (weinsteinMeasure E α).HasTemperateGrowth := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * α + 2)
  let k : ℕ := Module.finrank ℝ E + 1
  refine ⟨k + m, ?_⟩
  rw [weinsteinMeasure_def]
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  let ν : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity
    fun t ↦ ENNReal.ofReal (t ^ (2 * α + 1))
  have hg : Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-(m : ℝ))) ν :=
    integrable_one_add_abs_rpow_weinsteinWeight hα hm
  have hk : (Module.finrank ℝ E : ℝ) < k := by exact_mod_cast Nat.lt_succ_self (Module.finrank ℝ E)
  have hf : Integrable (fun x : E ↦ (1 + ‖x‖) ^ (-(k : ℝ))) (volume : Measure E) :=
    integrable_one_add_norm hk
  refine Integrable.mono' (hf.mul_prod hg)
    ((continuous_const.add continuous_norm).rpow_const (fun x ↦ Or.inl
      (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (norm_nonneg x))))).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hpos : 0 < 1 + ‖z‖ := by positivity
  rw [show (-((k + m : ℕ) : ℝ)) = (-(k : ℝ)) + (-(m : ℝ)) by push_cast; ring,
    Real.rpow_add hpos]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (add_le_add le_rfl (norm_fst_le z)) (by simp)
  · have hsnd : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
    rw [Real.norm_eq_abs] at hsnd
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (add_le_add le_rfl hsnd) (by simp)

/-- Membership `𝒮_* ⊆ L^p_α`: for `α > -1/2` and every `p : ℝ≥0∞`, any `φ ∈ 𝒮_*` is in `L^p_α`.
Synopsis 16.1; GAPS entry 16.1; Upadhyay–Sartaj, Lemma 4.1, p. 31. -/
theorem memLp_of_mem_weinsteinSchwartz {α : ℝ} (hα : -1 / 2 < α) {p : ℝ≥0∞}
    {φ : E × ℝ → ℂ} (hφ : φ ∈ weinsteinSchwartz E) : MemLp φ p (weinsteinMeasure E α) := by
  obtain ⟨g, -, hg⟩ := (mem_weinsteinSchwartz).1 hφ
  refine MemLp.ae_eq ?_ (g.memLp p (weinsteinMeasure E α)
    (hμ := weinsteinMeasure_hasTemperateGrowth hα))
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null ?_ (weinsteinMeasure_snd_le_zero α)
  intro x hx
  simp only [mem_ofPred_eq] at hx ⊢
  contrapose! hx
  exact (hg x hx).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A smooth compactly supported function `g` with support in `{x_d > 0}` agrees on `x_d > 0` with
the Schwartz function `g (x', x_d) + g (x', -x_d)`, which is even in `x_d`. GAPS entry 16.1;
Synopsis 16.1. -/
theorem exists_schwartz_eq_of_tsupport_subset {g : E × ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hgs : HasCompactSupport g) (hgU : tsupport g ⊆ {x | 0 < x.2}) :
    ∃ G : 𝓢(E × ℝ, ℂ), (∀ x, G (x.1, -x.2) = G x) ∧ ∀ x, 0 < x.2 → G x = g x := by
  let R : E × ℝ ≃ₜ E × ℝ := (Homeomorph.refl E).prodCongr (Homeomorph.neg ℝ)
  have hR : ∀ x, R x = (x.1, -x.2) := fun _ ↦ rfl
  have hcs : HasCompactSupport fun x : E × ℝ ↦ g x + g (x.1, -x.2) :=
    hgs.add (by simpa [Function.comp_def, hR] using hgs.comp_homeomorph R)
  have hsm : ContDiff ℝ ∞ fun x : E × ℝ ↦ g x + g (x.1, -x.2) := hg.add (hg.comp (by fun_prop))
  refine ⟨hcs.toSchwartzMap hsm, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [HasCompactSupport.toSchwartzMap_toFun, neg_neg, add_comm]
  · have h0 : g (x.1, -x.2) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by
      have := hgU h
      simp only [mem_ofPred_eq] at this
      linarith
    simp [h0]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `‖g‖ ≤ M` and `x_d > 0`, then with the cutoff `χ_n (s) = smoothTransition (2 (n+1) s - 1)`,
which vanishes for `s ≤ 1/(2(n+1))` and equals `1` for `s ≥ 1/(n+1)`,
`‖g (x) - χ_n (x_d) g (x)‖ ≤ M · 1_{tsupport g ∩ {0 < x_d ≤ 1/(n+1)}} (x)`. GAPS entry 16.1;
Synopsis 16.1. -/
theorem norm_sub_smoothTransition_smul_le {g : E × ℝ → ℂ} {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M)
    (n : ℕ) {x : E × ℝ} (hx : 0 < x.2) :
    ‖g x - Real.smoothTransition (2 * (n + 1) * x.2 - 1) • g x‖ ≤
      (tsupport g ∩ ({y | 0 < y.2} ∩ {y | y.2 ≤ 1 / (n + 1)})).indicator (fun _ ↦ M) x := by
  by_cases hs : x ∈ tsupport g ∩ ({y | 0 < y.2} ∩ {y | y.2 ≤ 1 / (n + 1)})
  · rw [indicator_of_mem hs, ← one_smul ℝ (g x), smul_smul, mul_one, ← sub_smul, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _))]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (by linarith [Real.smoothTransition.nonneg (2 * (n + 1) * x.2 - 1)])).trans (hM x)
  · rw [indicator_of_notMem hs, norm_le_zero_iff, sub_eq_zero]
    by_cases h : x ∈ tsupport g
    · have h' : 1 / ((n : ℝ) + 1) < x.2 := lt_of_not_ge fun h'' ↦ hs ⟨h, hx, h''⟩
      rw [div_lt_iff₀ (by positivity)] at h'
      rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]
    · rw [image_eq_zero_of_notMem_tsupport h, smul_zero]

/-- Cutting off near `x_d = 0`: for `α ≥ -1/2`, `0 < p < ∞` and a continuous compactly supported
`g`, the error `‖g - χ_n (x_d) g‖_{L^p_α}` is at most any given `η > 0` for some `n`, since
`μ_α (tsupport g ∩ {0 < x_d ≤ 1/(n+1)}) → 0`. GAPS entry 16.1;
Synopsis 16.1. -/
theorem exists_eLpNorm_sub_smoothTransition_smul_le {α : ℝ} (hα : -1 / 2 ≤ α) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp : p ≠ ⊤) {g : E × ℝ → ℂ} (hgc : Continuous g) (hgs : HasCompactSupport g)
    {η : ℝ} (hη : 0 < η) : ∃ n : ℕ, eLpNorm (g - fun x ↦
      Real.smoothTransition (2 * (n + 1) * x.2 - 1) • g x) p (weinsteinMeasure E α) ≤
        ENNReal.ofReal η := by
  have := isLocallyFiniteMeasure_weinsteinMeasure (E := E) hα
  obtain ⟨M, hM⟩ := hgc.bounded_above_of_compact_support hgs
  set S : ℕ → Set (E × ℝ) := fun n ↦ tsupport g ∩ ({y | 0 < y.2} ∩ {y | y.2 ≤ 1 / (n + 1)})
  have hSm (n : ℕ) : MeasurableSet (S n) := (isClosed_tsupport g).measurableSet.inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const))
  have hanti : Antitone S := fun m n hmn x hx ↦ ⟨hx.1, hx.2.1, hx.2.2.trans
    (by gcongr : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1))⟩
  have hfin : weinsteinMeasure E α (S 0) ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt hgs.isCompact.measure_lt_top).ne
  have hempty : ⋂ n, S n = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
    rw [mem_iInter] at hx
    have h0 : 0 < x.2 := (hx 0).2.1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt h0
    exact absurd (hx n).2.2 (not_le.2 hn)
  have ht := tendsto_measure_iInter_atTop (fun n ↦ (hSm n).nullMeasurableSet) hanti ⟨0, hfin⟩
  rw [hempty, measure_empty] at ht
  have hpos : 0 < 1 / p.toReal := by have := ENNReal.toReal_pos hp0 hp; positivity
  have h1 := ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0).comp ht
  rw [ENNReal.zero_rpow_of_pos hpos] at h1
  have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr (eNorm_ne_top (x := M)))
  rw [mul_zero] at h2
  obtain ⟨n, hn⟩ := (h2.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hη))).exists
  refine ⟨n, le_trans ?_ hn.le⟩
  rw [Function.comp_apply, Function.comp_apply,
    ← eLpNorm_indicator_const (c := M) (hSm n).nullMeasurableSet hp0 hp]
  refine eLpNorm_mono_ae_real (hgc.sub ((Real.smoothTransition.continuous.comp
    (by fun_prop)).smul hgc)).aestronglyMeasurable ?_
  filter_upwards [ae_weinsteinMeasure_snd_pos α] with x hx
  exact norm_sub_smoothTransition_smul_le hM n hx


omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The cut-off function `χ_n (x_d) g (x)` has topological support in `{x_d > 0}`. GAPS entry 16.1;
Synopsis 16.1. -/
theorem tsupport_smoothTransition_smul_subset (g : E × ℝ → ℂ) (n : ℕ) :
    tsupport (fun x : E × ℝ ↦ Real.smoothTransition (2 * (n + 1) * x.2 - 1) • g x) ⊆
      {x | 0 < x.2} := by
  refine (closure_minimal (fun x hx ↦ ?_) (isClosed_le continuous_const continuous_snd)).trans
    fun x (hx : 1 / (2 * ((n : ℝ) + 1)) ≤ x.2) ↦ lt_of_lt_of_le (by positivity) hx
  have h1 : Real.smoothTransition (2 * (n + 1) * x.2 - 1) ≠ 0 := fun h0 ↦ hx (by
    simp only [h0, zero_smul])
  rw [Ne, Real.smoothTransition.zero_iff_nonpos, not_le] at h1
  rw [mem_ofPred_eq, div_le_iff₀ (by positivity)]
  linarith

/-- Density of `𝒮_*`: for `α > -1/2` and `1 ≤ p < ∞`, the classes of elements of `𝒮_*` are
dense in `L^p_α`. A smooth compactly supported approximant (Mathlib's
`MeasureTheory.MemLp.exist_eLpNorm_sub_le`) is cut off near `x_d = 0` and reflected evenly across
`x_d = 0`. Synopsis 16.1; GAPS entry 16.1; Upadhyay–Sartaj, Theorem 4.1, p. 31. -/
theorem dense_weinsteinSchwartz {α : ℝ} (hα : -1 / 2 < α) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) :
    Dense {F : Lp ℂ p (weinsteinMeasure E α) |
      ∃ φ ∈ weinsteinSchwartz E, (F : E × ℝ → ℂ) =ᵐ[weinsteinMeasure E α] φ} := by
  have := isLocallyFiniteMeasure_weinsteinMeasure (E := E) hα.le
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  refine Metric.dense_iff.2 fun F ε hε ↦ ?_
  obtain ⟨g, hgs, hg, hFg⟩ := (Lp.memLp F).exist_eLpNorm_sub_le hp hp1 (ε := ε / 3)
    (by positivity)
  obtain ⟨n, hn⟩ := exists_eLpNorm_sub_smoothTransition_smul_le hα.le hp0 hp hg.continuous hgs
    (η := ε / 3) (by positivity)
  set h := fun x : E × ℝ ↦ Real.smoothTransition (2 * (n + 1) * x.2 - 1) • g x
  have hsm : ContDiff ℝ ∞ h := (Real.smoothTransition.contDiff.comp (by fun_prop)).smul hg
  have hhU : tsupport h ⊆ {x | 0 < x.2} := tsupport_smoothTransition_smul_subset g n
  have hhs : HasCompactSupport h :=
    hgs.smul_left (f := fun x : E × ℝ ↦ Real.smoothTransition (2 * (n + 1) * x.2 - 1))
  obtain ⟨G, hGe, hGh⟩ := exists_schwartz_eq_of_tsupport_subset hsm hhs hhU
  have hGm : MemLp G p (weinsteinMeasure E α) :=
    memLp_of_mem_weinsteinSchwartz hα ⟨G, hGe, fun _ _ ↦ rfl⟩
  refine ⟨hGm.toLp G, ?_, ⟨G, ⟨G, hGe, fun _ _ ↦ rfl⟩, hGm.coeFn_toLp⟩⟩
  rw [Metric.mem_ball, dist_comm, Lp.dist_def]
  have he : (⇑F - ⇑(hGm.toLp G)) =ᵐ[weinsteinMeasure E α] (⇑F - g) + (g - h) := by
    filter_upwards [hGm.coeFn_toLp, ae_weinsteinMeasure_snd_pos α] with x h1 h2
    simp only [Pi.sub_apply, Pi.add_apply, h1, hGh x h2]
    abel
  rw [eLpNorm_congr_ae he]
  have hle := (eLpNorm_add_le (μ := weinsteinMeasure E α) (f := ⇑F - g) (g := g - h) hp1).trans
    (add_le_add hFg hn)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hle
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hle).trans_lt (by linarith)

/-- The Poisson integral: for `re α > -1/2` and every `z`,
`𝒥_α (z) = 2 Γ(α+1) / (√π Γ(α+1/2)) ∫_0^1 (1 - t²)^{α-1/2} cos (z t) dt`. Synopsis 16.3; GAPS
entry 16.3(i); Upadhyay–Sartaj, (4.16), p. 33; lean-DLMF
`DLMF.Bessel.regularized0F1_eq_poisson_cos`. -/
theorem besselJNormalized_eq_integral_cos {α : ℂ} (hα : -1 / 2 < α.re) (z : ℂ) :
    besselJNormalized α z = 2 * Gamma (α + 1) / (Real.sqrt Real.pi * Gamma (α + 1 / 2)) *
      ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ (α - 1 / 2) * cos (z * t) := by
  rw [besselJNormalized_def']
  refine (congrArg (Gamma (α + 1) * ·)
    (DLMF.Bessel.regularized0F1_eq_poisson_cos hα z)).trans ?_
  ring

/-- The `j`-th derivative of `cos`, `(i^j e^{iw} + (-i)^j e^{-iw}) / 2`.
GAPS entry 16.3(iii); Synopsis 16.3. -/
private noncomputable def cosDeriv (j : ℕ) (w : ℂ) : ℂ :=
  (I ^ j * exp (I * w) + (-I) ^ j * exp (-(I * w))) / 2

/-- The zeroth derivative of `cos` is `cos`. GAPS entry 16.3(iii); Synopsis 16.3. -/
private theorem cosDeriv_zero : cosDeriv 0 = cos := by
  funext w
  simp only [cosDeriv, pow_zero, one_mul, Complex.cos]
  ring_nf

/-- The derivative of the `j`-th derivative of `cos` is the `(j+1)`-th.
GAPS entry 16.3(iii); Synopsis 16.3. -/
private theorem hasDerivAt_cosDeriv (j : ℕ) (w : ℂ) :
    HasDerivAt (cosDeriv j) (cosDeriv (j + 1) w) w := by
  have h1 : HasDerivAt (fun w ↦ exp (I * w)) (exp (I * w) * I) w := by
    simpa using ((hasDerivAt_id w).const_mul I).cexp
  have h2 : HasDerivAt (fun w ↦ exp (-(I * w))) (exp (-(I * w)) * -I) w := by
    simpa using ((hasDerivAt_id w).const_mul I).neg.cexp
  have h := ((h1.const_mul (I ^ j)).add (h2.const_mul ((-I) ^ j))).div_const 2
  refine h.congr_deriv ?_
  simp only [cosDeriv, pow_succ]
  ring

/-- Every derivative of `cos` is bounded by `e^{|im w|}`. GAPS entry 16.3(iii); Synopsis 16.3. -/
private theorem norm_cosDeriv_le (j : ℕ) (w : ℂ) : ‖cosDeriv j w‖ ≤ Real.exp |w.im| := by
  have h1 : ‖exp (I * w)‖ ≤ Real.exp |w.im| := by
    rw [norm_exp]; gcongr
    simp only [mul_re, I_re, I_im, zero_mul, one_mul, zero_sub]; exact neg_le_abs _
  have h2 : ‖exp (-(I * w))‖ ≤ Real.exp |w.im| := by
    rw [norm_exp]; gcongr
    simp only [neg_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, neg_neg]
    exact le_abs_self _
  rw [cosDeriv, norm_div, Complex.norm_two]
  calc ‖I ^ j * exp (I * w) + (-I) ^ j * exp (-(I * w))‖ / 2
      ≤ (‖exp (I * w)‖ + ‖exp (-(I * w))‖) / 2 := by
        gcongr
        refine (norm_add_le _ _).trans ?_
        simp only [norm_mul, norm_pow, norm_I, norm_neg, one_pow, one_mul, le_refl]
    _ ≤ _ := by linarith

/-- The derivatives of `cos` are continuous. GAPS entry 16.3(iii); Synopsis 16.3. -/
private theorem continuous_cosDeriv (j : ℕ) : Continuous (cosDeriv j) :=
  continuous_iff_continuousAt.2 fun w ↦ (hasDerivAt_cosDeriv j w).continuousAt

/-- For real `α > -1/2` the Poisson weight `(1 - t²)^{α-1/2}` is interval integrable on `[0, 1]`:
otherwise the Poisson integral at `z = 0` would give `𝒥_α (0) = 0`.
GAPS entry 16.3(iii); Synopsis 16.3. -/
theorem intervalIntegrable_poissonWeight {α : ℝ} (hα : -1 / 2 < α) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - (t : ℂ) ^ 2) ^ ((α : ℂ) - 1 / 2)) volume 0 1 := by
  by_contra h
  have h0 := besselJNormalized_eq_integral_cos (α := α) (by simpa using hα) 0
  rw [besselJNormalized_zero_of_re (by simp only [ofReal_re]; linarith)] at h0
  simp only [zero_mul, Complex.cos_zero, mul_one] at h0
  rw [intervalIntegral.integral_undef h, mul_zero] at h0
  exact one_ne_zero h0

/-- For `0 < t ≤ 1`, `|(x t)^j cos^{(j)} (x w t)| ≤ |x|^j e^{|x| |im w|}`.
GAPS entry 16.3(iii); Synopsis 16.3. -/
private theorem norm_mul_pow_mul_cosDeriv_le (x : ℝ) (j : ℕ) (w : ℂ) {t : ℝ}
    (ht : t ∈ Ioc 0 1) :
    ‖((x : ℂ) * t) ^ j * cosDeriv j (x * w * t)‖ ≤ |x| ^ j * Real.exp (|x| * |w.im|) := by
  rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos ht.1]
  refine mul_le_mul (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) ht.1.le)
    (mul_le_of_le_one_right (abs_nonneg _) ht.2) _) ((norm_cosDeriv_le _ _).trans ?_)
    (norm_nonneg _) (by positivity)
  gcongr
  simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, mul_zero, zero_add]
  rw [abs_mul, abs_mul, abs_of_pos ht.1]
  exact mul_le_of_le_one_right (by positivity) ht.2

/-- The differentiated Poisson integral `∫_0^1 (1 - t²)^{α-1/2} (x t)^j cos^{(j)} (x w t) dt`.
GAPS entry 16.3(iii); Synopsis 16.3. -/
private noncomputable def poissonDerivIntegral (α x : ℝ) (j : ℕ) (w : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ ((α : ℂ) - 1 / 2) *
    (((x : ℂ) * t) ^ j * cosDeriv j (x * w * t))

/-- Differentiation under the Poisson integral: the derivative in `w` of the `j`-th
differentiated Poisson integral is the `(j+1)`-th. GAPS entry 16.3(iii); Synopsis 16.3. -/
private theorem hasDerivAt_poissonDerivIntegral {α : ℝ} (hα : -1 / 2 < α) (x : ℝ) (j : ℕ)
    (ζ : ℂ) :
    HasDerivAt (poissonDerivIntegral α x j) (poissonDerivIntegral α x (j + 1) ζ) ζ := by
  have hρ := intervalIntegrable_poissonWeight hα
  have hc (i : ℕ) (w : ℂ) : Continuous fun t : ℝ ↦ ((x : ℂ) * t) ^ i * cosDeriv i (x * w * t) :=
    (by fun_prop : Continuous fun t : ℝ ↦ ((x : ℂ) * t) ^ i).mul
      ((continuous_cosDeriv i).comp (by fun_prop))
  have hint (i : ℕ) (w : ℂ) := hρ.mul_continuousOn (hc i w).continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w t ↦ (1 - (t : ℂ) ^ 2) ^ ((α : ℂ) - 1 / 2) *
      (((x : ℂ) * t) ^ j * cosDeriv j (x * w * t)))
    (F' := fun w t ↦ (1 - (t : ℂ) ^ 2) ^ ((α : ℂ) - 1 / 2) *
      (((x : ℂ) * t) ^ (j + 1) * cosDeriv (j + 1) (x * w * t)))
    (bound := fun t ↦ ‖(1 - (t : ℂ) ^ 2) ^ ((α : ℂ) - 1 / 2)‖ *
      (|x| ^ (j + 1) * Real.exp (|x| * (|ζ.im| + 1))))
    (Metric.ball_mem_nhds ζ one_pos)
    (Eventually.of_forall fun w ↦ (hint j w).def'.aestronglyMeasurable)
    (hint j ζ) (hint (j + 1) ζ).def'.aestronglyMeasurable ?_ (hρ.norm.mul_const _) ?_).2
  · refine ae_of_all _ fun t ht w hw ↦ ?_
    rw [uIoc_of_le zero_le_one] at ht
    rw [norm_mul]
    gcongr
    refine (norm_mul_pow_mul_cosDeriv_le x (j + 1) w ht).trans ?_
    have hw' : |w.im| ≤ |ζ.im| + 1 := by
      have := abs_im_le_norm (w - ζ)
      rw [Metric.mem_ball, dist_eq_norm] at hw
      rw [sub_im] at this
      linarith [abs_sub_abs_le_abs_sub w.im ζ.im]
    gcongr
  · refine ae_of_all _ fun t _ w _ ↦ ?_
    have h := ((hasDerivAt_cosDeriv j (x * w * t)).comp w
      (((hasDerivAt_id w).const_mul (x : ℂ)).mul_const (t : ℂ))).const_mul
        ((1 - (t : ℂ) ^ 2) ^ ((α : ℂ) - 1 / 2) * ((x : ℂ) * t) ^ j)
    convert h using 1
    · funext v; simp only [Function.comp, id]; ring
    · ring

/-- The Poisson constant times the integral of the weight is `1`:
`|2 Γ(α+1) / (√π Γ(α+1/2))| ∫_0^1 (1 - t²)^{α-1/2} dt = 1` for real `α > -1/2`, from `𝒥_α (0) = 1`.
GAPS entry 16.3(iii); Synopsis 16.3. -/
theorem norm_mul_integral_norm_poissonWeight {α : ℝ} (hα : -1 / 2 < α) :
    ‖2 * Gamma (α + 1) / (Real.sqrt Real.pi * Gamma (α + 1 / 2))‖ *
      ∫ t in (0 : ℝ)..1, ‖(1 - (t : ℂ) ^ 2) ^ ((α : ℂ) - 1 / 2)‖ = 1 := by
  have h0 := besselJNormalized_eq_integral_cos (α := α) (by simpa using hα) 0
  rw [besselJNormalized_zero_of_re (by simp only [ofReal_re]; linarith)] at h0
  simp only [zero_mul, Complex.cos_zero, mul_one] at h0
  have hr : ∀ t ∈ uIcc (0 : ℝ) 1, (1 - (t : ℂ) ^ 2) ^ ((α : ℂ) - 1 / 2) =
      (((1 - t ^ 2) ^ (α - 1 / 2) : ℝ) : ℂ) := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    rw [ofReal_cpow (by nlinarith [ht.1, ht.2])]
    push_cast; rfl
  have hn : 0 ≤ ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (α - 1 / 2) :=
    intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
      Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
  rw [intervalIntegral.integral_congr hr, intervalIntegral.integral_ofReal] at h0
  rw [intervalIntegral.integral_congr (g := fun t : ℝ ↦ (1 - t ^ 2) ^ (α - 1 / 2))
    fun t ht ↦ by
      rw [hr t ht, Complex.norm_real, Real.norm_of_nonneg]
      rw [uIcc_of_le zero_le_one] at ht
      exact Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _]
  rw [← Real.norm_of_nonneg hn, ← Complex.norm_real, ← norm_mul, ← h0, norm_one]

/-- The `k`-th derivative of `w ↦ 𝒥_α (x w)` is the Poisson constant times the `k`-th
differentiated Poisson integral. GAPS entry 16.3(iii); Synopsis 16.3. -/
private theorem iteratedDeriv_besselJNormalized_mul {α : ℝ} (hα : -1 / 2 < α) (x : ℝ)
    (k : ℕ) :
    iteratedDeriv k (fun w ↦ besselJNormalized α (x * w)) = fun w ↦
      2 * Gamma (α + 1) / (Real.sqrt Real.pi * Gamma (α + 1 / 2)) *
        poissonDerivIntegral α x k w := by
  induction k with
  | zero =>
    funext w
    rw [iteratedDeriv_zero, besselJNormalized_eq_integral_cos (by simpa using hα),
      poissonDerivIntegral]
    simp only [pow_zero, one_mul, cosDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext w
    exact ((hasDerivAt_poissonDerivIntegral hα x k w).const_mul _).deriv

/-- Derivative bounds: for real `α > -1/2`, `k ≥ 0`, real `x` and complex `ζ`,
`|d^k/dζ^k 𝒥_α (x ζ)| ≤ |x|^k e^{|im ζ| |x|}`. Synopsis 16.3; GAPS entry 16.3(iii);
Upadhyay–Sartaj, Proposition 4.1, p. 34. -/
theorem norm_iteratedDeriv_besselJNormalized_le {α : ℝ} (hα : -1 / 2 < α) (k : ℕ) (x : ℝ)
    (ζ : ℂ) :
    ‖iteratedDeriv k (fun w ↦ besselJNormalized α (x * w)) ζ‖ ≤
      |x| ^ k * Real.exp (|ζ.im| * |x|) := by
  rw [iteratedDeriv_besselJNormalized_mul hα, norm_mul, poissonDerivIntegral]
  have hb := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (f := fun t : ℝ ↦ (1 - (t : ℂ) ^ 2) ^ ((α : ℂ) - 1 / 2) *
      (((x : ℂ) * t) ^ k * cosDeriv k (x * ζ * t)))
    (g := fun t ↦ ‖(1 - (t : ℂ) ^ 2) ^ ((α : ℂ) - 1 / 2)‖ * (|x| ^ k * Real.exp (|ζ.im| * |x|)))
    (ae_of_all _ fun t ht ↦ by
      rw [norm_mul, mul_comm |ζ.im|]
      exact mul_le_mul_of_nonneg_left (norm_mul_pow_mul_cosDeriv_le x k ζ ht) (norm_nonneg _))
    ((intervalIntegrable_poissonWeight hα).norm.mul_const _)
  rw [intervalIntegral.integral_mul_const] at hb
  calc _ ≤ ‖2 * Gamma (α + 1) / (Real.sqrt Real.pi * Gamma (α + 1 / 2))‖ *
        ((∫ t in (0 : ℝ)..1, ‖(1 - (t : ℂ) ^ 2) ^ ((α : ℂ) - 1 / 2)‖) *
          (|x| ^ k * Real.exp (|ζ.im| * |x|))) := by gcongr
    _ = _ := by rw [← mul_assoc, norm_mul_integral_norm_poissonWeight hα, one_mul]

/-- Boundedness characterizes real arguments: for real `α > -1/2`,
`|𝒥_α (x ζ)| ≤ 1` for every real `x` if and only if `ζ` is real. Synopsis 16.3; GAPS entry
16.3(iv); Upadhyay–Sartaj, Proposition 4.1, p. 34. -/
theorem forall_norm_besselJNormalized_le_one_iff {α : ℝ} (hα : -1 / 2 < α) (ζ : ℂ) :
    (∀ x : ℝ, ‖besselJNormalized α (x * ζ)‖ ≤ 1) ↔ ζ.im = 0 := by
  -- The real direction follows from the energy estimate below. Necessity
  -- requires ruling out boundedness along every non-real line.
  sorry

/-- Zero initial data force a solution of the Bessel system to vanish. The damping is
nonnegative, so an exponential weight controls the energy even for complex frequency.
Synopsis 16.4, GAPS entry 16.4, Upadhyay–Sartaj, (4.12), p. 33. -/
private theorem besselSystem_eq_zero {u v : ℝ → ℂ} {α : ℝ} (hα : -1 / 2 < α) (c : ℂ)
    (hu : ContinuousOn u (Ici 0)) (hv : ContinuousOn v (Ici 0)) (hu0 : u 0 = 0)
    (hv0 : v 0 = 0) (du : ∀ t > 0, HasDerivAt u (v t) t)
    (dv : ∀ t > 0, HasDerivAt v (c * u t - ((2 * α + 1) / t) • v t) t) :
    ∀ t ≥ 0, u t = 0 := by
  let e := fun t ↦ ‖u t‖ ^ 2 + ‖v t‖ ^ 2
  let k := 1 + ‖c‖
  let w := fun t ↦ Real.exp (-k * t)
  have he (t : ℝ) (ht : 0 < t) : HasDerivAt e
      (2 * ⟪u t, v t⟫ + 2 * ⟪v t, c * u t - ((2 * α + 1) / t) • v t⟫) t :=
    (du t ht).norm_sq.add (dv t ht).norm_sq
  have hw (t : ℝ) : HasDerivAt w (w t * -k) t := by
    simpa [w] using ((hasDerivAt_id' t).const_mul (-k)).exp
  have ha : AntitoneOn (w * e) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      ((continuousOn_of_forall_continuousAt fun t _ ↦ (hw t).continuousAt).mul
        ((hu.norm.pow 2).add (hv.norm.pow 2))) ?_ ?_ <;> rw [interior_Ici]
    · exact fun t ht ↦ ((hw t).mul (he t ht)).differentiableAt.differentiableWithinAt
    intro t ht
    rw [((hw t).mul (he t ht)).deriv, mul_assoc, ← mul_add, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have h := real_inner_le_norm (v t) (c * u t)
    rw [norm_mul] at h
    have hp : 0 < 2 * α + 1 := by linarith
    have hsq := sq_nonneg (‖u t‖ - ‖v t‖)
    dsimp only [k, e]
    linarith [real_inner_le_norm (u t) (v t), mul_nonneg (norm_nonneg c) hsq,
      mul_nonneg (div_pos hp (mem_Ioi.mp ht)).le (sq_nonneg ‖v t‖)]
  intro t ht
  have h := ha (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simp only [Pi.mul_apply, e, hu0, hv0, norm_zero, zero_pow (by decide : 2 ≠ 0),
    add_zero, mul_zero] at h
  have hle := nonpos_of_mul_nonpos_right h (Real.exp_pos _)
  exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v t‖])

/-- Uniqueness for the singular Bessel problem: for real `α > -1/2`, a `C²` function `u` on
`[0, ∞)` with `u'' + (2α+1)/t u' = -λ² u` on `t > 0`, `u (0) = 1` and `u' (0) = 0` is
`u (t) = 𝒥_α (t λ)`. Synopsis 16.4; GAPS entry 16.4; Upadhyay–Sartaj, Proposition 4.2, p. 34. -/
theorem eq_besselJNormalized_of_bessel_ode {α : ℝ} (hα : -1 / 2 < α) (lam : ℂ)
    {u : ℝ → ℂ} (hu : ContDiffOn ℝ 2 u (Ici 0))
    (hode : ∀ t > 0, deriv (deriv u) t + (2 * α + 1) / t * deriv u t = -lam ^ 2 * u t)
    (h0 : u 0 = 1) (h1 : derivWithin u (Ici 0) 0 = 0) :
    ∀ t ≥ 0, u t = besselJNormalized α (t * lam) := by
  let j := fun t : ℝ ↦ besselJNormalized α (t * lam)
  let v := derivWithin u (Ici 0)
  have hv : ContDiffOn ℝ 1 v (Ici 0) := hu.derivWithin (uniqueDiffOn_Ici _) (by norm_num)
  have dj : Differentiable ℝ j := fun t ↦
    (hasDerivAt_besselJNormalized_mul_real α lam t).differentiableAt
  have hj : deriv j = fun t : ℝ ↦ lam * deriv (besselJNormalized α) (t * lam) :=
    funext fun t ↦ (hasDerivAt_besselJNormalized_mul_real α lam t).deriv
  have ddj : Differentiable ℝ (deriv j) := by
    rw [hj]
    exact fun t ↦ ((hasDerivAt_deriv_besselJNormalized_mul_real α lam t).const_mul
      lam).differentiableAt
  have ve (t : ℝ) (ht : 0 < t) : v t = deriv u t :=
    derivWithin_of_mem_nhds (Ici_mem_nhds ht)
  suffices ∀ t ≥ 0, (u - j) t = 0 from fun t ht ↦ sub_eq_zero.mp (this t ht)
  refine besselSystem_eq_zero hα (-lam ^ 2) (hu.continuousOn.sub dj.continuous.continuousOn)
    (hv.continuousOn.sub ddj.continuous.continuousOn) ?_ ?_ ?_ ?_
  · simp [j, h0, besselJNormalized_zero_of_re (α := α) (by simp; linarith)]
  · simp [v, h1, hj, (hasDerivAt_besselJNormalized α 0).deriv]
  · intro t ht
    rw [Pi.sub_apply, ve t ht]
    exact (((hu.differentiableOn (by norm_num)) t ht.le).differentiableAt
      (Ici_mem_nhds ht)).hasDerivAt.sub (dj t).hasDerivAt
  · intro t ht
    have hd := ((hv.differentiableOn (by norm_num)) t ht.le).differentiableAt
      (Ici_mem_nhds ht)
    refine (hd.hasDerivAt.sub (ddj t).hasDerivAt).congr_deriv ?_
    have he : v =ᶠ[𝓝 t] deriv u := (eventually_gt_nhds ht).mono fun s hs ↦ ve s hs
    rw [he.deriv_eq, Pi.sub_apply, Pi.sub_apply, ve t ht, Complex.real_smul]
    push_cast
    unfold j
    linear_combination hode t ht - deriv_deriv_besselJNormalized_add α lam ht

/-- The kernel is an eigenfunction of the Weinstein operator: for real `α > -1/2`, real `ξ` and
`x` with `x_d > 0`, `Δ_α Λ_α (·, ξ) (x) = -‖ξ‖² Λ_α (x, ξ)`. Synopsis 16.4; GAPS entry 16.4;
Upadhyay–Sartaj, (4.12)–(4.14), p. 33. -/
theorem weinsteinOperator_weinsteinKernel {α : ℝ} (hα : -1 / 2 < α) (ξ : E × ℝ) {x : E × ℝ}
    (hx : 0 < x.2) :
    weinsteinOperator α (fun y ↦ weinsteinKernel α y (ξ.1, (ξ.2 : ℂ))) x =
      -((‖ξ.1‖ ^ 2 + ξ.2 ^ 2 : ℝ) : ℂ) * weinsteinKernel α x (ξ.1, (ξ.2 : ℂ)) := by
  sorry

/-- For real arguments the Bessel energy decreases from one, bounding the normalized
function. Synopsis 16.4, GAPS entry 16.4, Upadhyay–Sartaj, Proposition 4.2, p. 34. -/
theorem norm_besselJNormalized_real_le_one {α : ℝ} (hα : -1 / 2 < α) (x : ℝ) :
    ‖besselJNormalized α x‖ ≤ 1 := by
  let u := fun s : ℝ ↦ besselJNormalized α (s * (1 : ℂ))
  have hu (s : ℝ) := hasDerivAt_besselJNormalized_mul_real α 1 s
  have hd : deriv u = fun s : ℝ ↦ 1 * deriv (besselJNormalized α) (s * (1 : ℂ)) :=
    funext fun s ↦ (hu s).deriv
  have hv : Differentiable ℝ (deriv u) := by
    rw [hd]
    exact fun s ↦ ((hasDerivAt_deriv_besselJNormalized_mul_real α 1 s).const_mul 1).differentiableAt
  let e := fun s ↦ ‖u s‖ ^ 2 + ‖deriv u s‖ ^ 2
  have he (s : ℝ) : HasDerivAt e
      (2 * ⟪u s, deriv u s⟫ + 2 * ⟪deriv u s, deriv (deriv u) s⟫) s :=
    (hu s).differentiableAt.hasDerivAt.norm_sq.add (hv s).hasDerivAt.norm_sq
  have hanti : AntitoneOn e (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) (fun s _ ↦
      (he s).continuousAt.continuousWithinAt) (fun s _ ↦
        (he s).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ici]
    intro s hs
    have hs' : 0 < s := hs
    have hode : deriv (deriv u) s = -u s - ((2 * α + 1) / s) • deriv u s := by
      apply eq_sub_of_add_eq
      simpa only [u, Complex.real_smul, ofReal_div, ofReal_add, ofReal_mul, ofReal_ofNat,
        ofReal_one, one_pow, neg_mul, one_mul] using deriv_deriv_besselJNormalized_add α 1 hs'
    rw [(he s).deriv, hode, inner_sub_right, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm (deriv u s) (u s)]
    have ha : 0 < 2 * α + 1 := by linarith
    linarith [mul_nonneg (div_pos ha hs').le (sq_nonneg ‖deriv u s‖)]
  have he0 : e 0 = 1 := by
    simp only [e, hd]
    simp [u, (hasDerivAt_besselJNormalized α 0).deriv,
      besselJNormalized_zero_of_re (α := α) (by simp; linarith)]
  have hx := (hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr (abs_nonneg x)) (abs_nonneg x)).trans_eq he0
  have hsq := (le_add_of_nonneg_right (sq_nonneg ‖deriv u |x|‖)).trans hx
  rcases le_total 0 x with hp | hn
  · simp only [u, abs_of_nonneg hp, mul_one] at hsq
    nlinarith
  · simp only [u, abs_of_nonpos hn, ofReal_neg, mul_one, besselJNormalized_neg] at hsq
    nlinarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `|Λ_α (x, ξ)| ≤ 1` for real `α > -1/2` and real `x, ξ`. Synopsis 16.4; GAPS entry 16.4;
Upadhyay–Sartaj, Proposition 4.2, p. 34. -/
theorem norm_weinsteinKernel_le_one {α : ℝ} (hα : -1 / 2 < α) (x ξ : E × ℝ) :
    ‖weinsteinKernel α x (ξ.1, (ξ.2 : ℂ))‖ ≤ 1 := by
  rw [weinsteinKernel_def, norm_mul, norm_exp]
  simp only [neg_re, I_mul_re, ofReal_im, neg_zero, Real.exp_zero, one_mul, ← ofReal_mul]
  exact norm_besselJNormalized_real_le_one hα _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Joint continuity of the real-frequency kernel. Synopsis 16.4, GAPS entry 16.4,
Upadhyay–Sartaj, Proposition 4.2, p. 34. -/
theorem continuous_weinsteinKernel (α : ℝ) :
    Continuous (fun p : (E × ℝ) × (E × ℝ) ↦
      weinsteinKernel α p.1 (p.2.1, (p.2.2 : ℂ))) := by
  simp only [weinsteinKernel_def]
  exact Continuous.mul (by fun_prop)
    ((differentiable_besselJNormalized _).continuous.comp (by fun_prop))

/-- Continuity of the transform: for `α > -1/2` and `φ ∈ L¹_α`, `𝓕_α φ` is continuous on all of
`E × ℝ` (the source states continuity on `E × [0, ∞)`). Synopsis 16.5; GAPS entry 16.5;
Upadhyay–Sartaj, Proposition 4.3, p. 35. -/
theorem continuous_weinsteinTransform {α : ℝ} (hα : -1 / 2 < α) {φ : E × ℝ → ℂ}
    (hφ : Integrable φ (weinsteinMeasure E α)) :
    Continuous (weinsteinTransform α φ) := by
  refine continuous_of_dominated
    (F := fun ξ x : E × ℝ ↦ weinsteinKernel α x (ξ.1, (ξ.2 : ℂ)) * φ x)
    (fun ξ ↦ ?_) (fun ξ ↦ ae_of_all _ fun x ↦ ?_) hφ.norm (ae_of_all _ fun x ↦ ?_)
  · exact ((continuous_weinsteinKernel α).comp
      (continuous_id.prodMk continuous_const)).aestronglyMeasurable.mul hφ.aestronglyMeasurable
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_weinsteinKernel_le_one hα x ξ)
  · exact ((continuous_weinsteinKernel α).comp
      (continuous_const.prodMk continuous_id)).mul continuous_const

/-- The sup bound: `|𝓕_α φ (ξ)| ≤ ‖φ‖_{L¹_α}` for `α > -1/2`,
`φ ∈ L¹_α` and every real `ξ`. Synopsis 16.5;
GAPS entry 16.5; Upadhyay–Sartaj, Proposition 4.3, p. 35. -/
theorem norm_weinsteinTransform_le {α : ℝ} (hα : -1 / 2 < α) {φ : E × ℝ → ℂ}
    (hφ : Integrable φ (weinsteinMeasure E α)) (ξ : E × ℝ) :
    ‖weinsteinTransform α φ ξ‖ ≤ ∫ x, ‖φ x‖ ∂weinsteinMeasure E α := by
  refine norm_integral_le_of_norm_le hφ.norm (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_weinsteinKernel_le_one hα x ξ)

/-- The multiplication formula: `∫ 𝓕_α φ ψ dμ_α = ∫ φ 𝓕_α ψ dμ_α` for `φ, ψ ∈ L¹_α`.
Synopsis 16.5; GAPS entry 16.5; Upadhyay–Sartaj, Proposition 4.4, p. 36. -/
theorem integral_weinsteinTransform_mul {α : ℝ} (hα : -1 / 2 < α) {φ ψ : E × ℝ → ℂ}
    (hφ : Integrable φ (weinsteinMeasure E α)) (hψ : Integrable ψ (weinsteinMeasure E α)) :
    ∫ ξ, weinsteinTransform α φ ξ * ψ ξ ∂weinsteinMeasure E α =
      ∫ x, φ x * weinsteinTransform α ψ x ∂weinsteinMeasure E α := by
  have : SFinite (weinsteinMeasure E α) := by rw [weinsteinMeasure_def]; infer_instance
  let F := fun x ξ : E × ℝ ↦ weinsteinKernel α x (ξ.1, (ξ.2 : ℂ)) * (φ x * ψ ξ)
  have hi : Integrable (Function.uncurry F)
      ((weinsteinMeasure E α).prod (weinsteinMeasure E α)) :=
    (hφ.mul_prod hψ).bdd_mul (continuous_weinsteinKernel α).aestronglyMeasurable
      (ae_of_all _ fun p ↦ norm_weinsteinKernel_le_one hα p.1 p.2)
  refine Eq.trans ?_ ((integral_integral_swap hi).symm.trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [weinsteinTransform_def, ← integral_mul_const, F, mul_assoc]
  · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [weinsteinTransform_def, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [F, weinsteinKernel_def, real_inner_comm x.1 ξ.1,
      mul_comm (ξ.2 : ℂ) (x.2 : ℂ)]
    ring

/-- Riemann–Lebesgue: for `α > -1/2` and `φ ∈ L¹_α`, `𝓕_α φ (ξ) → 0` as `|ξ| → ∞` with
`ξ_d ≥ 0`. Synopsis 16.5; GAPS entry 16.5. -/
theorem tendsto_weinsteinTransform_cocompact {α : ℝ} (hα : -1 / 2 < α) {φ : E × ℝ → ℂ}
    (hφ : Integrable φ (weinsteinMeasure E α)) :
    Tendsto (weinsteinTransform α φ) (cocompact (E × ℝ) ⊓ 𝓟 {ξ | 0 ≤ ξ.2}) (𝓝 0) := by
  sorry

/-- The Gaussian: for `α > -1/2`, `t > 0` and real `ξ`,
`𝓕_α [e^{-t ‖x‖²}] (ξ) = (2t)^{-(α + (d+1)/2)} e^{-‖ξ‖²/(4t)}` with `d + 1 = finrank ℝ E + 2`.
Synopsis 16.7; GAPS entry 16.7; Upadhyay–Sartaj, Example, pp. 34–35. -/
theorem weinsteinTransform_gaussian {α : ℝ} (hα : -1 / 2 < α) {t : ℝ} (ht : 0 < t)
    (ξ : E × ℝ) :
    weinsteinTransform α (fun x ↦ exp (-(t * (‖x.1‖ ^ 2 + x.2 ^ 2) : ℝ))) ξ =
      ((2 * t) ^ (-(α + ((Module.finrank ℝ E : ℝ) + 2) / 2)) : ℝ) *
        exp (-((‖ξ.1‖ ^ 2 + ξ.2 ^ 2) / (4 * t) : ℝ)) := by
  have hα1 : -1 < α := by linarith
  have hsplit : ∀ x : E × ℝ, weinsteinKernel α x (ξ.1, (ξ.2 : ℂ)) *
      exp (-(t * (‖x.1‖ ^ 2 + x.2 ^ 2) : ℝ)) =
      (exp (-(I * ⟪x.1, ξ.1⟫)) * exp (-(t * ‖x.1‖ ^ 2 : ℝ))) *
        (exp (-(t * x.2 ^ 2 : ℝ)) * besselJNormalized α (x.2 * ξ.2)) := fun x ↦ by
    rw [weinsteinKernel_def]
    push_cast
    rw [mul_add, neg_add, Complex.exp_add]
    ring
  rw [weinsteinTransform_def, integral_congr_ae (ae_of_all _ hsplit),
    integral_weinsteinMeasure_mul hα1
      (fun u ↦ exp (-(I * ⟪u, ξ.1⟫)) * exp (-(t * ‖u‖ ^ 2 : ℝ)))
      (fun y ↦ exp (-(t * y ^ 2 : ℝ)) * besselJNormalized α (y * ξ.2)),
    integral_cexp_inner_mul_gaussian ht, integral_rpow_mul_exp_mul_besselJNormalized hα1 ht]
  have hG : (Real.Gamma (α + 1) : ℂ) = Gamma (α + 1 : ℂ) := by
    rw [← Complex.Gamma_ofReal]; push_cast; rfl
  have hexp : exp (-(‖ξ.1‖ ^ 2 / (4 * t) : ℝ)) * exp (-(ξ.2 ^ 2 / (4 * t) : ℝ)) =
      exp (-((‖ξ.1‖ ^ 2 + ξ.2 ^ 2) / (4 * t) : ℝ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hc : ((2 * Real.pi) ^ (n / 2))⁻¹ / (2 ^ α * Real.Gamma (α + 1)) *
      ((Real.pi / t) ^ (n / 2) * (Real.Gamma (α + 1) / (2 * t ^ (α + 1)))) =
      (2 * t) ^ (-(α + (n + 2) / 2)) := by
    have := Real.Gamma_pos_of_pos (show 0 < α + 1 by linarith)
    rw [Real.rpow_neg (by positivity), Real.mul_rpow zero_le_two ht.le,
      show α + (n + 2) / 2 = α + 1 + n / 2 by ring, Real.rpow_add two_pos (α + 1),
      Real.rpow_add ht (α + 1), Real.rpow_add two_pos α, Real.rpow_one,
      Real.mul_rpow zero_le_two Real.pi_pos.le, Real.div_rpow Real.pi_pos.le ht.le]
    have : 0 < Real.pi ^ (n / 2) := by positivity
    field_simp
  rw [← hG, ← hexp, ← hc]
  push_cast
  ring

/-- The product formula: for real `α > -1/2`, complex `λ` and real `s, t`,
`𝒥_α (s λ) 𝒥_α (t λ) = Γ(α+1) / (√π Γ(α+1/2)) ∫_0^π 𝒥_α (λ √(s² + t² + 2 s t cos ϑ))
sin^{2α} ϑ dϑ`. The source assumes `s, t ≥ 0`; the general case follows from evenness of `𝒥_α`
and the substitution `ϑ ↦ π - ϑ`. Synopsis 16.10; GAPS entry 16.10(ii); Upadhyay–Sartaj,
Lemma 4.2, p. 39. -/
theorem besselJNormalized_mul_besselJNormalized {α : ℝ} (hα : -1 / 2 < α) (lam : ℂ)
    (s t : ℝ) :
    besselJNormalized α (s * lam) * besselJNormalized α (t * lam) =
      ((Real.Gamma (α + 1) / (Real.sqrt Real.pi * Real.Gamma (α + 1 / 2)) : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..Real.pi, besselJNormalized α
          (Real.sqrt (s ^ 2 + t ^ 2 + 2 * s * t * Real.cos θ) * lam) *
            ((Real.sin θ ^ (2 * α) : ℝ) : ℂ) := by
  sorry

/-- Normalization of the translation: `τ_x 1 = 1` for `α > -1/2`, since
`∫_0^π sin^{2α} ϑ dϑ = √π Γ(α+1/2)/Γ(α+1)`. The source restricts to `x_d, y_d > 0`, which is not
needed. Synopsis 16.10; GAPS entry 16.10(i); Upadhyay–Sartaj, Theorem 4.5, p. 40. -/
theorem weinsteinTranslation_one {α : ℝ} (hα : -1 / 2 < α) (x y : E × ℝ) :
    weinsteinTranslation α x (fun _ ↦ 1) y = 1 := by
  sorry

/-- Positivity of the translation: for `α > -1/2`, `τ_x φ ≥ 0` when `φ` is real and
nonnegative. The source restricts to `x_d, y_d > 0`, which is not needed. Synopsis 16.10; GAPS
entry 16.10(i); Upadhyay–Sartaj, Theorem 4.5, p. 40. -/
theorem re_weinsteinTranslation_nonneg {α : ℝ} (hα : -1 / 2 < α) {φ : E × ℝ → ℂ}
    (hφ : ∀ z, 0 ≤ (φ z).re ∧ (φ z).im = 0) (x y : E × ℝ) :
    0 ≤ (weinsteinTranslation α x φ y).re := by
  sorry

/-- Contraction of the translation: for `α > -1/2`, `1 ≤ p ≤ ∞`, `x` with `x_d > 0` and
`φ ∈ L^p_α`, `‖τ_x φ‖_{L^p_α} ≤ ‖φ‖_{L^p_α}`. Synopsis 16.10; GAPS entry 16.10(i);
Upadhyay–Sartaj, Theorem 4.5, p. 40. -/
theorem eLpNorm_weinsteinTranslation_le {α : ℝ} (hα : -1 / 2 < α) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {x : E × ℝ} (hx : 0 < x.2) {φ : E × ℝ → ℂ} (hφ : MemLp φ p (weinsteinMeasure E α)) :
    eLpNorm (weinsteinTranslation α x φ) p (weinsteinMeasure E α) ≤
      eLpNorm φ p (weinsteinMeasure E α) := by
  sorry

/-- The transform of a translate: for `α > -1/2`, `x` with `x_d > 0`, `φ ∈ L¹_α` and real `ξ`,
`𝓕_α (τ_x φ) (ξ) = e^{i ⟪x', ξ'⟫} 𝒥_α (x_d ξ_d) 𝓕_α φ (ξ)`. Synopsis 16.10; GAPS entry
16.10(ii); Upadhyay–Sartaj, Theorem 4.5, p. 40. -/
theorem weinsteinTransform_weinsteinTranslation {α : ℝ} (hα : -1 / 2 < α) {x : E × ℝ}
    (hx : 0 < x.2) {φ : E × ℝ → ℂ} (hφ : Integrable φ (weinsteinMeasure E α)) (ξ : E × ℝ) :
    weinsteinTransform α (weinsteinTranslation α x φ) ξ =
      exp (I * ⟪x.1, ξ.1⟫) * besselJNormalized α (x.2 * ξ.2) * weinsteinTransform α φ ξ := by
  sorry

/-- The convolution of two `L¹_α` functions is in `L¹_α`: for `α > -1/2` and
`φ, ψ ∈ L¹_α`, `φ *_α ψ ∈ L¹_α`. Synopsis 16.11; GAPS entry 16.10(iii); Upadhyay–Sartaj,
Theorem 4.6, p. 41. -/
theorem integrable_weinsteinConvolution {α : ℝ} (hα : -1 / 2 < α) {φ ψ : E × ℝ → ℂ}
    (hφ : Integrable φ (weinsteinMeasure E α)) (hψ : Integrable ψ (weinsteinMeasure E α)) :
    Integrable (weinsteinConvolution α φ ψ) (weinsteinMeasure E α) := by
  sorry

/-- The convolution theorem: for `α > -1/2`, `φ, ψ ∈ L¹_α` and real `ξ`,
`𝓕_α (φ *_α ψ) (ξ) = 𝓕_α φ (ξ) · 𝓕_α ψ (ξ)`. Synopsis 16.11; GAPS entry 16.10(iii);
Upadhyay–Sartaj, Theorem 4.6, p. 41. -/
theorem weinsteinTransform_weinsteinConvolution {α : ℝ} (hα : -1 / 2 < α) {φ ψ : E × ℝ → ℂ}
    (hφ : Integrable φ (weinsteinMeasure E α)) (hψ : Integrable ψ (weinsteinMeasure E α))
    (ξ : E × ℝ) :
    weinsteinTransform α (weinsteinConvolution α φ ψ) ξ =
      weinsteinTransform α φ ξ * weinsteinTransform α ψ ξ := by
  sorry

/-- Young's inequality: for `α > -1/2` and `p, q, r ∈ [1, ∞]` with `1/p + 1/q = 1 + 1/r`,
`‖φ *_α ψ‖_{L^r_α} ≤ ‖φ‖_{L^p_α} ‖ψ‖_{L^q_α}`. Synopsis 16.11; GAPS entry 16.10(iii);
Upadhyay–Sartaj, Proposition 4.7, p. 42. -/
theorem eLpNorm_weinsteinConvolution_le {α : ℝ} (hα : -1 / 2 < α) {p q r : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hpqr : p⁻¹ + q⁻¹ = 1 + r⁻¹) {φ ψ : E × ℝ → ℂ}
    (hφ : MemLp φ p (weinsteinMeasure E α)) (hψ : MemLp ψ q (weinsteinMeasure E α)) :
    eLpNorm (weinsteinConvolution α φ ψ) r (weinsteinMeasure E α) ≤
      eLpNorm φ p (weinsteinMeasure E α) * eLpNorm ψ q (weinsteinMeasure E α) := by
  sorry

end SFIT.Weinstein
