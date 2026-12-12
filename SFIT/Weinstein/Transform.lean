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

import DLMF.Bessel.ClassicalIntegralTransforms
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# The Weinstein transform: Bessel function, kernel, transform, inversion and convolution

* 16.1: `memLp_of_mem_weinsteinSchwartz`, `weinsteinMeasure_hasTemperateGrowth`,
  `dense_weinsteinSchwartz`.
* 16.3: `hasSum_normalizedBesselJ`, `normalizedBesselJ_eq_integral_cos`,
  `norm_iteratedDeriv_normalizedBesselJ_le`, `forall_norm_normalizedBesselJ_le_one_iff`.
* 16.4: `normalizedBesselJ_bessel_operator`, `eq_normalizedBesselJ_of_bessel_ode`,
  `weinsteinOperator_weinsteinKernel`, `norm_weinsteinKernel_le_one`.
* 16.5: `continuousOn_weinsteinTransform`, `norm_weinsteinTransform_le`,
  `integral_weinsteinTransform_mul`, `tendsto_weinsteinTransform_cocompact`.
* 16.6 (with 16.8): `weinsteinTransform_inversion`, `exists_weinsteinTransformₗᵢ`,
  `integral_mul_conj_weinsteinTransform`.
* 16.7: `weinsteinTransform_gaussian`. 16.9: `weinsteinTransform_weinsteinOperator`.
* 16.10 (with 16.11): `normalizedBesselJ_mul_normalizedBesselJ`,
  `weinsteinTransform_weinsteinTranslation`, `weinsteinTranslation_one`,
  `eLpNorm_weinsteinTranslation_le`, `weinsteinTransform_weinsteinConvolution`,
  `eLpNorm_weinsteinConvolution_le`.

`hasSum_normalizedBesselJ` is the series of `Γ(α+1) ₀F̃₁(; α+1; -z²/4)`, and
`normalizedBesselJ_bessel_operator` is the Bessel equation obtained by differentiating that
series. `normalizedBesselJ_eq_integral_cos` is lean-DLMF's
`DLMF.Bessel.regularized0F1_eq_poisson_cos` multiplied by `Γ(α+1)`.

For `α > -1/2` the measure is supported on `{x_d > 0}` and has temperate growth, so an even
Schwartz representative lies in every `L^p`. The weighted energy of the difference of two
solutions gives uniqueness at the singular endpoint. The decreasing energy
`|𝒥_α|² + |𝒥_α′|²` on the positive real axis controls the kernel. Dominated convergence
and Fubini give continuity and the multiplication formula for integrable inputs.

Synopsis 16.1–16.11; GAPS entries 16.1, 16.3–16.7, 16.9 and 16.10. Upadhyay–Sartaj, §4,
pp. 29–42.
-/

public noncomputable section

open MeasureTheory Set Filter Complex
open scoped RealInnerProductSpace ENNReal Topology

namespace SFIT.Weinstein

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

/-- Density of `𝒮_*`: for `α > -1/2` and `1 ≤ p < ∞`, the classes of elements of `𝒮_*` are
dense in `L^p_α`. Synopsis 16.1; GAPS entry 16.1; Upadhyay–Sartaj, Theorem 4.1, p. 31. -/
theorem dense_weinsteinSchwartz {α : ℝ} (hα : -1 / 2 < α) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) :
    Dense {F : Lp ℂ p (weinsteinMeasure E α) |
      ∃ φ ∈ weinsteinSchwartz E, (F : E × ℝ → ℂ) =ᵐ[weinsteinMeasure E α] φ} := by
  -- BLOCKED: even Schwartz functions are the natural core, but neither Mathlib nor TauCeti
  -- approximates `L^p` by smooth functions supported in `{x_d ≥ δ}` and reflected evenly across
  -- `x_d = 0`. `Lp.dense_hasCompactSupport_contDiff` and `SchwartzMap.denseRange_toLpCLM` do not
  -- produce a representative even in the last variable, so they do not land in `weinsteinSchwartz`.
  sorry

/-- Membership `𝒮_* ⊆ L^p_α`: for `α > -1/2` and `1 ≤ p ≤ ∞`, every `φ ∈ 𝒮_*` is in `L^p_α`.
Synopsis 16.1; GAPS entry 16.1; Upadhyay–Sartaj, Lemma 4.1, p. 31. -/
theorem memLp_of_mem_weinsteinSchwartz {α : ℝ} (hα : -1 / 2 < α) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {φ : E × ℝ → ℂ} (hφ : φ ∈ weinsteinSchwartz E) : MemLp φ p (weinsteinMeasure E α) := by
  -- `hp1` is the hypothesis of Upadhyay–Sartaj, Lemma 4.1, p. 31; every exponent works.
  have _ : 1 ≤ p := hp1
  obtain ⟨g, -, hg⟩ := (mem_weinsteinSchwartz).1 hφ
  refine MemLp.ae_eq ?_ (g.memLp p (weinsteinMeasure E α)
    (hμ := weinsteinMeasure_hasTemperateGrowth hα))
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null ?_ (weinsteinMeasure_snd_le_zero α)
  intro x hx
  simp only [mem_ofPred_eq] at hx ⊢
  contrapose! hx
  exact (hg x hx).symm

/-- The power series of `𝒥_α`: for `re α > -1/2` and every `z`,
`𝒥_α (z) = Γ(α+1) ∑ (-1)^k (z/2)^{2k} / (k! Γ(α+k+1))`. Synopsis 16.3; GAPS entry 16.3(i);
Upadhyay–Sartaj, (4.15), p. 33. -/
theorem hasSum_normalizedBesselJ {α : ℂ} (hα : -1 / 2 < α.re) (z : ℂ) :
    HasSum (fun k : ℕ ↦ Gamma (α + 1) * ((-1) ^ k * (z / 2) ^ (2 * k) /
      (k.factorial * Gamma (α + k + 1)))) (normalizedBesselJ α z) := by
  -- `hα` is the hypothesis of Upadhyay–Sartaj, (4.15), p. 33; the series is the definition.
  have _ : -1 / 2 < α.re := hα
  have hsum := hasSum_regularizedHGFun (a := 0) (b := {α + 1}) (by simp) (-(z ^ 2 / 4))
  rw [normalizedBesselJ_def]
  refine (hsum.mul_left (Gamma (α + 1))).congr_fun fun k ↦ ?_
  have hpow : (-(z ^ 2 / 4)) ^ k = (-1) ^ k * (z / 2) ^ (2 * k) := by
    rw [show -(z ^ 2 / 4) = -((z / 2) ^ 2) by ring, neg_pow, ← pow_mul]
  rw [regularizedHGFunCoeff_zero_singleton, hpow,
    show α + 1 + k = α + k + 1 by ring, div_eq_mul_inv]
  congr 1
  exact mul_comm _ _

/-- The Poisson integral: for `re α > -1/2` and every `z`,
`𝒥_α (z) = 2 Γ(α+1) / (√π Γ(α+1/2)) ∫_0^1 (1 - t²)^{α-1/2} cos (z t) dt`. Synopsis 16.3; GAPS
entry 16.3(i); Upadhyay–Sartaj, (4.16), p. 33; lean-DLMF
`DLMF.Bessel.regularized0F1_eq_poisson_cos`. -/
theorem normalizedBesselJ_eq_integral_cos {α : ℂ} (hα : -1 / 2 < α.re) (z : ℂ) :
    normalizedBesselJ α z = 2 * Gamma (α + 1) / (Real.sqrt Real.pi * Gamma (α + 1 / 2)) *
      ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ 2) ^ (α - 1 / 2) * cos (z * t) := by
  rw [normalizedBesselJ_def]
  refine (congrArg (Gamma (α + 1) * ·)
    (DLMF.Bessel.regularized0F1_eq_poisson_cos hα z)).trans ?_
  ring

/-- Derivative bounds: for real `α > -1/2`, `k ≥ 0`, real `x` and complex `ζ`,
`|d^k/dζ^k 𝒥_α (x ζ)| ≤ |x|^k e^{|im ζ| |x|}`. Synopsis 16.3; GAPS entry 16.3(iii);
Upadhyay–Sartaj, Proposition 4.1, p. 34. -/
theorem norm_iteratedDeriv_normalizedBesselJ_le {α : ℝ} (hα : -1 / 2 < α) (k : ℕ) (x : ℝ)
    (ζ : ℂ) :
    ‖iteratedDeriv k (fun w ↦ normalizedBesselJ α (x * w)) ζ‖ ≤
      |x| ^ k * Real.exp (|ζ.im| * |x|) := by
  -- Differentiating the cosine integral requires an integrable majorant uniform
  -- in a neighborhood of each complex frequency.
  sorry

/-- Boundedness characterizes real arguments: for real `α > -1/2`,
`|𝒥_α (x ζ)| ≤ 1` for every real `x` if and only if `ζ` is real. Synopsis 16.3; GAPS entry
16.3(iv); Upadhyay–Sartaj, Proposition 4.1, p. 34. -/
theorem forall_norm_normalizedBesselJ_le_one_iff {α : ℝ} (hα : -1 / 2 < α) (ζ : ℂ) :
    (∀ x : ℝ, ‖normalizedBesselJ α (x * ζ)‖ ≤ 1) ↔ ζ.im = 0 := by
  -- The real direction follows from the energy estimate below. Necessity
  -- requires ruling out boundedness along every non-real line.
  sorry

/-- The derivative of `₀F₁(; b; ·)` is `₀F₁(; b + 1; ·)`. Synopsis 16.4; GAPS entry 16.4. -/
theorem hasDerivAt_regularizedHGFun_zero_singleton (b z : ℂ) :
    HasDerivAt (regularizedHGFun 0 {b}) (regularizedHGFun 0 {b + 1} z) z := by
  have hdiff : DifferentiableAt ℂ (regularizedHGFun 0 {b}) z :=
    (analyticAt_regularizedHGFun_zero z).differentiableAt
  have hsum := hasSum_deriv_regularizedHGFun (a := 0) (b := {b}) (by simp) z
  have htarget := hasSum_regularizedHGFun (a := 0) (b := {b + 1}) (by simp) z
  have hcoeff (n : ℕ) : ((n : ℂ) + 1) * regularizedHGFunCoeff 0 {b} (n + 1) * z ^ n =
      regularizedHGFunCoeff 0 {b + 1} n * z ^ n := by
    rw [regularizedHGFunCoeff_zero_singleton, regularizedHGFunCoeff_zero_singleton]
    have hfac : ((n + 1).factorial : ℂ) = (n + 1 : ℂ) * n.factorial := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hfac, show b + ↑(n + 1) = b + 1 + ↑n by push_cast; ring]
    have ha : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp [ha]
  exact hdiff.hasDerivAt.congr_deriv (hsum.unique (htarget.congr_fun hcoeff))

/-- `d/dz (-z²/4) = -z/2`. Synopsis 16.4; GAPS entry 16.4. -/
theorem hasDerivAt_neg_sq_div_four (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ -(w ^ 2 / 4)) (-(z / 2)) z := by
  refine (((hasDerivAt_pow 2 z).div_const (4 : ℂ)).neg).congr_deriv ?_
  ring

/-- Complex derivative of `𝒥_α`. Synopsis 16.4; GAPS entry 16.4. -/
theorem hasDerivAt_normalizedBesselJ (α z : ℂ) :
    HasDerivAt (normalizedBesselJ α)
      (Gamma (α + 1) * regularizedHGFun 0 {α + 2} (-(z ^ 2 / 4)) * -(z / 2)) z := by
  have hw := hasDerivAt_neg_sq_div_four z
  have hF := (hasDerivAt_regularizedHGFun_zero_singleton (α + 1) (-(z ^ 2 / 4))).comp z hw
  have hb : α + 1 + 1 = α + 2 := by ring
  rw [hb] at hF
  have hfun : (fun y ↦ Gamma (α + 1) * regularizedHGFun 0 {α + 1} (-(y ^ 2 / 4))) =
      normalizedBesselJ α := by
    ext y
    rw [normalizedBesselJ_def]
  rw [← hfun]
  exact (hF.const_mul (Gamma (α + 1))).congr_deriv (by ring)

/-- Second complex derivative of `𝒥_α`. Synopsis 16.4; GAPS entry 16.4. -/
theorem hasDerivAt_deriv_normalizedBesselJ (α z : ℂ) :
    HasDerivAt (deriv (normalizedBesselJ α))
      (Gamma (α + 1) * (regularizedHGFun 0 {α + 3} (-(z ^ 2 / 4)) * (z ^ 2 / 4) -
        regularizedHGFun 0 {α + 2} (-(z ^ 2 / 4)) / 2)) z := by
  have hfun : deriv (normalizedBesselJ α) = fun w ↦
      Gamma (α + 1) * regularizedHGFun 0 {α + 2} (-(w ^ 2 / 4)) * -(w / 2) := by
    ext w
    exact (hasDerivAt_normalizedBesselJ α w).deriv
  rw [hfun]
  set c : ℂ := Gamma (α + 1)
  set F : ℂ → ℂ := fun w ↦ regularizedHGFun 0 {α + 2} (-(w ^ 2 / 4))
  have hF : HasDerivAt F (regularizedHGFun 0 {α + 3} (-(z ^ 2 / 4)) * -(z / 2)) z := by
    have hb : α + 2 + 1 = α + 3 := by ring
    have hcomp := (hasDerivAt_regularizedHGFun_zero_singleton (α + 2)
      (-(z ^ 2 / 4))).comp z (hasDerivAt_neg_sq_div_four z)
    rw [hb] at hcomp
    have hfun : (regularizedHGFun 0 {α + 2} ∘ fun w ↦ -(w ^ 2 / 4)) = F := by
      ext w
      rfl
    rw [hfun] at hcomp
    exact hcomp.congr_deriv (by ring)
  have hlin : HasDerivAt (fun w : ℂ ↦ -(w / 2)) (-(1 / 2 : ℂ)) z := by
    refine ((hasDerivAt_id z).div_const (2 : ℂ)).neg.congr_deriv ?_
    ring
  have hmul := (hF.const_mul c).mul hlin
  refine hmul.congr_deriv ?_
  ring

/-- `d/ds ((s : ℂ) λ) = λ`. Synopsis 16.4; GAPS entry 16.4. -/
theorem hasDerivAt_ofReal_mul_const (lam : ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (r : ℂ) * lam) lam s := by
  convert (HasDerivAt.ofReal_comp (hasDerivAt_id s)).mul_const lam using 1
  · ext r
    rfl
  · rw [Complex.ofReal_one, one_mul]

/-- Real derivative of `s ↦ 𝒥_α (s λ)`. Synopsis 16.4; GAPS entry 16.4. -/
theorem hasDerivAt_normalizedBesselJ_mul_real (α lam : ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ normalizedBesselJ α (r * lam))
      (lam * deriv (normalizedBesselJ α) ((s : ℂ) * lam)) s := by
  have hchain := ((differentiable_normalizedBesselJ α ((s : ℂ) * lam)).hasDerivAt.scomp s
    (hasDerivAt_ofReal_mul_const lam s))
  have hfun : (normalizedBesselJ α ∘ fun r : ℝ ↦ (r : ℂ) * lam) =
      fun r : ℝ ↦ normalizedBesselJ α (r * lam) := by
    ext r
    rfl
  rw [hfun] at hchain
  exact hchain.congr_deriv (by rw [smul_eq_mul])

/-- Real derivative of `s ↦ deriv 𝒥_α (s λ)`. Synopsis 16.4; GAPS entry 16.4. -/
theorem hasDerivAt_deriv_normalizedBesselJ_mul_real (α lam : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ deriv (normalizedBesselJ α) ((s : ℂ) * lam))
      (lam * deriv (deriv (normalizedBesselJ α)) ((t : ℂ) * lam)) t := by
  have hsec := hasDerivAt_deriv_normalizedBesselJ α ((t : ℂ) * lam)
  have hchain := hsec.scomp t (hasDerivAt_ofReal_mul_const lam t)
  have hfun : (deriv (normalizedBesselJ α) ∘ fun r : ℝ ↦ (r : ℂ) * lam) =
      fun r : ℝ ↦ deriv (normalizedBesselJ α) ((r : ℂ) * lam) := by
    ext r
    rfl
  rw [hfun] at hchain
  exact hchain.congr_deriv (by rw [smul_eq_mul, hsec.deriv])

/-- The Bessel equation: for real `α > -1/2`, complex `λ` and `t > 0`, `u (t) = 𝒥_α (t λ)`
satisfies `u'' + (2α+1)/t u' = -λ² u`. Synopsis 16.4; GAPS entry 16.4; Upadhyay–Sartaj, (4.13),
p. 33. -/
theorem normalizedBesselJ_bessel_operator {α : ℝ} (hα : -1 / 2 < α) (lam : ℂ) {t : ℝ}
    (ht : 0 < t) :
    deriv (deriv fun s : ℝ ↦ normalizedBesselJ α (s * lam)) t +
        (2 * α + 1) / t * deriv (fun s : ℝ ↦ normalizedBesselJ α (s * lam)) t =
      -lam ^ 2 * normalizedBesselJ α (t * lam) := by
  -- `hα` is the hypothesis of Upadhyay–Sartaj, (4.13), p. 33; the series proof does not use it.
  have _ : -1 / 2 < α := hα
  set z : ℂ := (t : ℂ) * lam with hz
  have hu'' : deriv (deriv fun s : ℝ ↦ normalizedBesselJ α (s * lam)) t =
      lam * (lam * deriv (deriv (normalizedBesselJ (α : ℂ))) z) := by
    have hfun : deriv (fun s : ℝ ↦ normalizedBesselJ α (s * lam)) =
        fun s : ℝ ↦ lam * deriv (normalizedBesselJ (α : ℂ)) ((s : ℂ) * lam) := by
      ext s
      exact (hasDerivAt_normalizedBesselJ_mul_real (α : ℂ) lam s).deriv
    rw [hfun, deriv_const_mul_field,
      (hasDerivAt_deriv_normalizedBesselJ_mul_real (α : ℂ) lam t).deriv, ← hz]
  rw [(hasDerivAt_normalizedBesselJ_mul_real (α : ℂ) lam t).deriv, ← hz, hu'', neg_mul,
    eq_neg_iff_add_eq_zero]
  have hf := (hasDerivAt_normalizedBesselJ (α : ℂ) z).deriv
  have hf' := (hasDerivAt_deriv_normalizedBesselJ (α : ℂ) z).deriv
  rw [hf, hf', normalizedBesselJ_def]
  set w : ℂ := -(z ^ 2 / 4) with hw
  set F0 : ℂ := regularizedHGFun 0 {(α : ℂ) + 1} w
  set F1 : ℂ := regularizedHGFun 0 {(α : ℂ) + 2} w
  set F2 : ℂ := regularizedHGFun 0 {(α : ℂ) + 3} w
  have hrel : F0 = ((α : ℂ) + 1) * F1 + w * F2 := by
    simpa [F0, F1, F2, w, show (α : ℂ) + 1 + 1 = (α : ℂ) + 2 by ring,
      show (α : ℂ) + 1 + 2 = (α : ℂ) + 3 by ring] using
      regularizedHGFun_zero_singleton_eq_mul_add_mul ((α : ℂ) + 1) w
  rw [hrel, hw, hz]
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp [ht0]
  ring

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
theorem eq_normalizedBesselJ_of_bessel_ode {α : ℝ} (hα : -1 / 2 < α) (lam : ℂ)
    {u : ℝ → ℂ} (hu : ContDiffOn ℝ 2 u (Ici 0))
    (hode : ∀ t > 0, deriv (deriv u) t + (2 * α + 1) / t * deriv u t = -lam ^ 2 * u t)
    (h0 : u 0 = 1) (h1 : derivWithin u (Ici 0) 0 = 0) :
    ∀ t ≥ 0, u t = normalizedBesselJ α (t * lam) := by
  let j := fun t : ℝ ↦ normalizedBesselJ α (t * lam)
  let v := derivWithin u (Ici 0)
  have hv : ContDiffOn ℝ 1 v (Ici 0) := hu.derivWithin (uniqueDiffOn_Ici _) (by norm_num)
  have dj : Differentiable ℝ j := fun t ↦
    (hasDerivAt_normalizedBesselJ_mul_real α lam t).differentiableAt
  have hj : deriv j = fun t : ℝ ↦ lam * deriv (normalizedBesselJ α) (t * lam) :=
    funext fun t ↦ (hasDerivAt_normalizedBesselJ_mul_real α lam t).deriv
  have ddj : Differentiable ℝ (deriv j) := by
    rw [hj]
    exact fun t ↦ ((hasDerivAt_deriv_normalizedBesselJ_mul_real α lam t).const_mul
      lam).differentiableAt
  have ve (t : ℝ) (ht : 0 < t) : v t = deriv u t :=
    derivWithin_of_mem_nhds (Ici_mem_nhds ht)
  suffices ∀ t ≥ 0, (u - j) t = 0 from fun t ht ↦ sub_eq_zero.mp (this t ht)
  refine besselSystem_eq_zero hα (-lam ^ 2) (hu.continuousOn.sub dj.continuous.continuousOn)
    (hv.continuousOn.sub ddj.continuous.continuousOn) ?_ ?_ ?_ ?_
  · simp [j, h0, normalizedBesselJ_zero_right_of_re (α := α) (by simp; linarith)]
  · simp [v, h1, hj, (hasDerivAt_normalizedBesselJ α 0).deriv]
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
    linear_combination hode t ht - normalizedBesselJ_bessel_operator hα lam ht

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
theorem norm_normalizedBesselJ_real_le_one {α : ℝ} (hα : -1 / 2 < α) (x : ℝ) :
    ‖normalizedBesselJ α x‖ ≤ 1 := by
  let u := fun s : ℝ ↦ normalizedBesselJ α (s * (1 : ℂ))
  have hu (s : ℝ) := hasDerivAt_normalizedBesselJ_mul_real α 1 s
  have hd : deriv u = fun s : ℝ ↦ 1 * deriv (normalizedBesselJ α) (s * (1 : ℂ)) :=
    funext fun s ↦ (hu s).deriv
  have hv : Differentiable ℝ (deriv u) := by
    rw [hd]
    exact fun s ↦ ((hasDerivAt_deriv_normalizedBesselJ_mul_real α 1 s).const_mul 1).differentiableAt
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
        ofReal_one, one_pow, neg_mul, one_mul] using normalizedBesselJ_bessel_operator hα 1 hs'
    rw [(he s).deriv, hode, inner_sub_right, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm (deriv u s) (u s)]
    have ha : 0 < 2 * α + 1 := by linarith
    linarith [mul_nonneg (div_pos ha hs').le (sq_nonneg ‖deriv u s‖)]
  have he0 : e 0 = 1 := by
    simp only [e, hd]
    simp [u, (hasDerivAt_normalizedBesselJ α 0).deriv,
      normalizedBesselJ_zero_right_of_re (α := α) (by simp; linarith)]
  have hx := (hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr (abs_nonneg x)) (abs_nonneg x)).trans_eq he0
  have hsq := (le_add_of_nonneg_right (sq_nonneg ‖deriv u |x|‖)).trans hx
  rcases le_total 0 x with hp | hn
  · simp only [u, abs_of_nonneg hp, mul_one] at hsq
    nlinarith
  · simp only [u, abs_of_nonpos hn, ofReal_neg, mul_one, normalizedBesselJ_neg] at hsq
    nlinarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `|Λ_α (x, ξ)| ≤ 1` for real `α > -1/2` and real `x, ξ`. Synopsis 16.4; GAPS entry 16.4;
Upadhyay–Sartaj, Proposition 4.2, p. 34. -/
theorem norm_weinsteinKernel_le_one {α : ℝ} (hα : -1 / 2 < α) (x ξ : E × ℝ) :
    ‖weinsteinKernel α x (ξ.1, (ξ.2 : ℂ))‖ ≤ 1 := by
  rw [weinsteinKernel_def, norm_mul, norm_exp]
  simp only [neg_re, I_mul_re, ofReal_im, neg_zero, Real.exp_zero, one_mul, ← ofReal_mul]
  exact norm_normalizedBesselJ_real_le_one hα _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Joint continuity of the real-frequency kernel. Synopsis 16.4, GAPS entry 16.4,
Upadhyay–Sartaj, Proposition 4.2, p. 34. -/
theorem continuous_weinsteinKernel (α : ℝ) :
    Continuous (fun p : (E × ℝ) × (E × ℝ) ↦
      weinsteinKernel α p.1 (p.2.1, (p.2.2 : ℂ))) := by
  simp only [weinsteinKernel_def]
  exact Continuous.mul (by fun_prop)
    ((differentiable_normalizedBesselJ _).continuous.comp (by fun_prop))

/-- Continuity of the transform: for `α > -1/2` and `φ ∈ L¹_α`, `𝓕_α φ` is continuous on
`E × [0, ∞)`. Synopsis 16.5; GAPS entry 16.5; Upadhyay–Sartaj, Proposition 4.3, p. 35. -/
theorem continuousOn_weinsteinTransform {α : ℝ} (hα : -1 / 2 < α) {φ : E × ℝ → ℂ}
    (hφ : Integrable φ (weinsteinMeasure E α)) :
    ContinuousOn (weinsteinTransform α φ) {ξ | 0 ≤ ξ.2} := by
  refine Continuous.continuousOn (continuous_of_dominated
    (F := fun ξ x : E × ℝ ↦ weinsteinKernel α x (ξ.1, (ξ.2 : ℂ)) * φ x)
    (fun ξ ↦ ?_) (fun ξ ↦ ae_of_all _ fun x ↦ ?_) hφ.norm (ae_of_all _ fun x ↦ ?_))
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

/-- Inversion: for `α > -1/2`, `φ ∈ L¹_α` with `𝓕_α φ ∈ L¹_α`,
`φ (x) = ∫ conj (Λ_α (x, ξ)) 𝓕_α φ (ξ) dμ_α (ξ)` for `μ_α`-almost every `x`. Synopsis 16.6;
GAPS entry 16.6(i); Upadhyay–Sartaj, (4.18), p. 34. -/
theorem weinsteinTransform_inversion {α : ℝ} (hα : -1 / 2 < α) {φ : E × ℝ → ℂ}
    (hφ : Integrable φ (weinsteinMeasure E α))
    (hFφ : Integrable (weinsteinTransform α φ) (weinsteinMeasure E α)) :
    ∀ᵐ x ∂weinsteinMeasure E α, φ x =
      ∫ ξ, (starRingEnd ℂ) (weinsteinKernel α x (ξ.1, (ξ.2 : ℂ))) * weinsteinTransform α φ ξ
        ∂weinsteinMeasure E α := by
  sorry

/-- `𝓕_α` maps `𝒮_*` onto itself, with inverse `𝓕_α⁻¹ φ (ξ) = 𝓕_α φ (-ξ', ξ_d)` on `ξ_d > 0`.
Synopsis 16.6; GAPS entry 16.6(ii); Upadhyay–Sartaj, Theorem 4.2, p. 37. -/
theorem weinsteinTransform_mem_weinsteinSchwartz {α : ℝ} (hα : -1 / 2 < α) {φ : E × ℝ → ℂ}
    (hφ : φ ∈ weinsteinSchwartz E) :
    weinsteinTransform α φ ∈ weinsteinSchwartz E ∧ ∀ x : E × ℝ, 0 < x.2 →
      weinsteinTransform α (fun ξ ↦ weinsteinTransform α φ (-ξ.1, ξ.2)) x = φ x := by
  sorry

/-- Plancherel on `𝒮_*`: `∫ φ conj ψ dμ_α = ∫ 𝓕_α φ conj (𝓕_α ψ) dμ_α`. Synopsis 16.8; GAPS
entry 16.6(iii); Upadhyay–Sartaj, Proposition 4.6, p. 37. -/
theorem integral_mul_conj_weinsteinTransform {α : ℝ} (hα : -1 / 2 < α) {φ ψ : E × ℝ → ℂ}
    (hφ : φ ∈ weinsteinSchwartz E) (hψ : ψ ∈ weinsteinSchwartz E) :
    ∫ x, φ x * (starRingEnd ℂ) (ψ x) ∂weinsteinMeasure E α =
      ∫ ξ, weinsteinTransform α φ ξ * (starRingEnd ℂ) (weinsteinTransform α ψ ξ)
        ∂weinsteinMeasure E α := by
  sorry

/-- The `L²` extension: `𝓕_α` extends from `𝒮_*` to a linear isometry equivalence of `L²_α`.
Synopsis 16.8; GAPS entry 16.6(iii); Upadhyay–Sartaj, Theorem 4.3, p. 38. -/
theorem exists_weinsteinTransformₗᵢ {α : ℝ} (hα : -1 / 2 < α) :
    ∃ U : Lp ℂ 2 (weinsteinMeasure E α) ≃ₗᵢ[ℂ] Lp ℂ 2 (weinsteinMeasure E α),
      ∀ φ ∈ weinsteinSchwartz E, ∀ hφ : MemLp φ 2 (weinsteinMeasure E α),
        (U (hφ.toLp φ) : E × ℝ → ℂ) =ᵐ[weinsteinMeasure E α] weinsteinTransform α φ := by
  sorry

/-- The Gaussian: for `α > -1/2`, `t > 0` and real `ξ`,
`𝓕_α [e^{-t ‖x‖²}] (ξ) = (2t)^{-(α + (d+1)/2)} e^{-‖ξ‖²/(4t)}` with `d + 1 = finrank ℝ E + 2`.
Synopsis 16.7; GAPS entry 16.7; Upadhyay–Sartaj, Example, pp. 34–35. -/
theorem weinsteinTransform_gaussian {α : ℝ} (hα : -1 / 2 < α) {t : ℝ} (ht : 0 < t)
    (ξ : E × ℝ) :
    weinsteinTransform α (fun x ↦ exp (-(t * (‖x.1‖ ^ 2 + x.2 ^ 2) : ℝ))) ξ =
      ((2 * t) ^ (-(α + ((Module.finrank ℝ E : ℝ) + 2) / 2)) : ℝ) *
        exp (-((‖ξ.1‖ ^ 2 + ξ.2 ^ 2) / (4 * t) : ℝ)) := by
  sorry

/-- The operational rule: for `α > -1/2`, `φ ∈ 𝒮_*` and real `ξ`,
`𝓕_α (Δ_α φ) (ξ) = -‖ξ‖² 𝓕_α φ (ξ)`. Synopsis 16.9; GAPS entry 16.9; Upadhyay–Sartaj,
Proposition 4.5, p. 36. -/
theorem weinsteinTransform_weinsteinOperator {α : ℝ} (hα : -1 / 2 < α) {φ : E × ℝ → ℂ}
    (hφ : φ ∈ weinsteinSchwartz E) (ξ : E × ℝ) :
    weinsteinTransform α (weinsteinOperator α φ) ξ =
      -((‖ξ.1‖ ^ 2 + ξ.2 ^ 2 : ℝ) : ℂ) * weinsteinTransform α φ ξ := by
  sorry

/-- The product formula: for real `α > -1/2`, complex `λ` and `s, t ≥ 0`,
`𝒥_α (s λ) 𝒥_α (t λ) = Γ(α+1) / (√π Γ(α+1/2)) ∫_0^π 𝒥_α (λ √(s² + t² + 2 s t cos ϑ))
sin^{2α} ϑ dϑ`. Synopsis 16.10; GAPS entry 16.10(ii); Upadhyay–Sartaj, Lemma 4.2, p. 39. -/
theorem normalizedBesselJ_mul_normalizedBesselJ {α : ℝ} (hα : -1 / 2 < α) (lam : ℂ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    normalizedBesselJ α (s * lam) * normalizedBesselJ α (t * lam) =
      ((Real.Gamma (α + 1) / (Real.sqrt Real.pi * Real.Gamma (α + 1 / 2)) : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..Real.pi, normalizedBesselJ α
          (Real.sqrt (s ^ 2 + t ^ 2 + 2 * s * t * Real.cos θ) * lam) *
            ((Real.sin θ ^ (2 * α) : ℝ) : ℂ) := by
  sorry

/-- Positivity and normalization of the translation: for `α > -1/2` and `x` with `x_d > 0`,
`τ_x 1 = 1` on `y_d > 0`, and `τ_x φ ≥ 0` when `φ ≥ 0`. Synopsis 16.10; GAPS entry 16.10(i);
Upadhyay–Sartaj, Theorem 4.5, p. 40. -/
theorem weinsteinTranslation_one {α : ℝ} (hα : -1 / 2 < α) {x y : E × ℝ} (hx : 0 < x.2)
    (hy : 0 < y.2) :
    weinsteinTranslation α x (fun _ ↦ 1) y = 1 ∧ ∀ φ : E × ℝ → ℂ, (∀ z, 0 ≤ (φ z).re ∧
      (φ z).im = 0) → 0 ≤ (weinsteinTranslation α x φ y).re := by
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
      exp (I * ⟪x.1, ξ.1⟫) * normalizedBesselJ α (x.2 * ξ.2) * weinsteinTransform α φ ξ := by
  sorry

/-- The convolution theorem: for `α > -1/2` and `φ, ψ ∈ L¹_α`, `φ *_α ψ ∈ L¹_α` and
`𝓕_α (φ *_α ψ) = 𝓕_α φ · 𝓕_α ψ`. Synopsis 16.11; GAPS entry 16.10(iii); Upadhyay–Sartaj,
Theorem 4.6, p. 41. -/
theorem weinsteinTransform_weinsteinConvolution {α : ℝ} (hα : -1 / 2 < α) {φ ψ : E × ℝ → ℂ}
    (hφ : Integrable φ (weinsteinMeasure E α)) (hψ : Integrable ψ (weinsteinMeasure E α)) :
    Integrable (weinsteinConvolution α φ ψ) (weinsteinMeasure E α) ∧
      ∀ ξ : E × ℝ, weinsteinTransform α (weinsteinConvolution α φ ψ) ξ =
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
