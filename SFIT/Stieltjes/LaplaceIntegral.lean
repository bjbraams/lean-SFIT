/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Stieltjes.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Iterated Laplace representation of the Stieltjes transform

Absolute-convergence estimates and the identity
`S_ρ f(s) = Γ(ρ)⁻¹ ∫₀^∞ x^{ρ-1} e^{-sx} (∫₀^∞ e^{-xt} f(t) dt) dx`
for `Re s > 0`. The proofs were moved unchanged from `SFIT.Stieltjes.Analytic`.

GAPS.md, entry 9.2 (synopsis 9.2): Zayed, (8.4), pp. 180–181.
-/

public section

open MeasureTheory Filter Set Complex Asymptotics
open scoped Real Topology ENNReal NNReal Nat

namespace SFIT.Stieltjes

/-! ### Absolute convergence and the iterated Laplace representation (synopsis 9.2) -/
/-- GAPS entry 9.2. For `b > 0` and `ρ > 0`, `(b + t)^{-ρ} = O(t^{-ρ})` as `t → ∞`.
Synopsis 9.2. -/
theorem isBigO_add_rpow_neg_atTop {ρ b : ℝ} (hρ : 0 < ρ) (hb : 0 < b) :
    (fun t : ℝ => (b + t) ^ (-ρ)) =O[atTop] fun t : ℝ => t ^ (-ρ) := by
  rw [isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hbt : 0 < b + t := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hbt.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _),
    Real.rpow_neg hbt.le, Real.rpow_neg ht0.le, one_mul]
  exact (inv_le_inv₀ (Real.rpow_pos_of_pos hbt ρ) (Real.rpow_pos_of_pos ht0 ρ)).mpr
    (Real.rpow_le_rpow ht0.le (by linarith : t ≤ b + t) hρ.le)
/-- GAPS entry 9.2. If `f` is locally integrable on `[0, ∞)` and `f(t) = O(t^a)` with
`a < ρ - 1`, then `t ↦ ‖f(t)‖ (b + t)^{-ρ}` is integrable on `(0, ∞)` for every `b > 0`.
Synopsis 9.2. -/
theorem integrableOn_norm_mul_add_rpow_of_isBigO {ρ a : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) (ha : a < ρ - 1)
    (hO : f =O[atTop] fun t : ℝ => t ^ a) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => ‖f t‖ * (b + t) ^ (-ρ)) (Ioi 0) := by
  have hcont : ContinuousOn (fun t : ℝ => (b + t) ^ (-ρ)) (Ici 0) :=
    ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun t ht =>
      Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg hb ht))
  have hloc : LocallyIntegrableOn (fun t : ℝ => ‖f t‖ * (b + t) ^ (-ρ)) (Ici 0) :=
    (hf.norm).mul_continuousOn hcont isClosed_Ici.isLocallyClosed
  have hmul : (fun t : ℝ => ‖f t‖ * (b + t) ^ (-ρ)) =O[atTop] fun t : ℝ => t ^ (a - ρ) := by
    refine ((isBigO_norm_left.mpr hO).mul (isBigO_add_rpow_neg_atTop hρ hb)).trans_eventuallyEq ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← Real.rpow_add ht]; exact congrArg (fun e => t ^ e) (by ring)
  have hAt : IntegrableAtFilter (fun t : ℝ => t ^ (a - ρ)) atTop :=
    integrableAtFilter_rpow_atTop_iff.mpr (by linarith)
  exact (hloc.integrableOn_of_isBigO_atTop hmul hAt).mono Ioi_subset_Ici_self le_rfl
/-- GAPS entry 9.2. The same growth makes `t ↦ (s + t)^{-ρ} f(t)` integrable on `(0, ∞)` whenever
`Re s > 0`. Synopsis 9.2. -/
theorem integrableOn_neg_cpow_smul_of_isBigO {ρ a : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) (ha : a < ρ - 1)
    (hO : f =O[atTop] fun t : ℝ => t ^ a) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => (s + t) ^ (-ρ : ℂ) • f t) (Ioi 0) := by
  have hdom := integrableOn_norm_mul_add_rpow_of_isBigO hρ hf ha hO hs
  have hcont : ContinuousOn (fun t : ℝ => (s + t) ^ (-ρ : ℂ)) (Ici 0) :=
    ContinuousOn.cpow (continuousOn_const.add continuous_ofReal.continuousOn) continuousOn_const
      fun t ht => mem_slitPlane_iff.mpr
        (Or.inl (add_pos_of_pos_of_nonneg hs (mem_Ici.mp ht)))
  have hloc : LocallyIntegrableOn (fun t : ℝ => (s + t) ^ (-ρ : ℂ) • f t) (Ici 0) :=
    hf.continuousOn_smul isClosed_Ici.isLocallyClosed hcont
  have hOker : (fun t : ℝ => (s + t) ^ (-ρ : ℂ) • f t) =O[atTop]
      fun t : ℝ => ‖f t‖ * (s.re + t) ^ (-ρ) := by
    rw [isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hge : s.re + t ≤ ‖s + (t : ℂ)‖ := by
      simpa [add_re, ofReal_re] using Complex.re_le_norm (s + (t : ℂ))
    have hpos : 0 < s.re + t := by linarith
    have hnpos : 0 < ‖s + (t : ℂ)‖ := lt_of_lt_of_le hpos hge
    have hcoe : (-ρ : ℂ) = ((-ρ : ℝ) : ℂ) := (ofReal_neg ρ).symm
    rw [norm_smul, hcoe, norm_cpow_real, one_mul,
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hpos.le _)),
      Real.rpow_neg (norm_nonneg _), Real.rpow_neg hpos.le, mul_comm]
    exact mul_le_mul_of_nonneg_left
      ((inv_le_inv₀ (Real.rpow_pos_of_pos hnpos ρ) (Real.rpow_pos_of_pos hpos ρ)).mpr
        (Real.rpow_le_rpow hpos.le hge hρ.le))
      (norm_nonneg _)
  exact (hloc.integrableOn_of_isBigO_atTop hOker
    ⟨Ioi 0, Ioi_mem_atTop 0, hdom⟩).mono Ioi_subset_Ici_self le_rfl
/-- GAPS entry 9.2. For `ρ > 0` and `r > 0`,
`(r : ℂ)^{-ρ} = Γ(ρ)⁻¹ ∫_0^∞ x^{ρ-1} exp(-(r x)) dx`. Synopsis 9.2. -/
theorem ofReal_cpow_neg_eq_gamma_inv_integral {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) :
    (r : ℂ) ^ (-ρ : ℂ) = (Complex.Gamma ρ)⁻¹ *
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((ρ : ℂ) - 1) * cexp (-(r * x : ℂ)) := by
  have hΓ : Complex.Gamma ρ ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using hρ)
  have hint := integral_cpow_mul_exp_neg_mul_Ioi (a := (ρ : ℂ)) (by simpa using hρ) hr
  have hpow : (1 / (r : ℂ)) ^ (ρ : ℂ) = (r : ℂ) ^ (-ρ : ℂ) := by
    rw [one_div, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hr.le]; exact Real.pi_ne_zero.symm),
      ← cpow_neg]
  rw [← hpow, hint, mul_comm ((1 / (r : ℂ)) ^ (ρ : ℂ)) (Complex.Gamma ρ), ← mul_assoc,
    inv_mul_cancel₀ hΓ, one_mul]
/-- GAPS entry 9.2. The map `x ↦ x^{ρ-1} exp(-z x)` is continuous on `(0, ∞)`. Synopsis 9.2. -/
theorem continuousOn_cpow_mul_cexp_neg {ρ : ℝ} (z : ℂ) :
    ContinuousOn (fun x : ℝ => (x : ℂ) ^ ((ρ : ℂ) - 1) * cexp (-z * x)) (Ioi 0) := by
  intro x hx
  exact ((continuous_ofReal.continuousAt.cpow continuousAt_const
      (mem_slitPlane_iff.mpr (Or.inl (by rw [ofReal_re]; exact hx)))).mul
    (Complex.continuous_exp.continuousAt.comp
      ((continuousAt_const (y := -z)).mul continuous_ofReal.continuousAt))).continuousWithinAt
/-- GAPS entry 9.2. For `ρ > 0` and `Re z > 0`, `x ↦ x^{ρ-1} exp(-z x)` is integrable on
`(0, ∞)`. Synopsis 9.2. -/
theorem integrableOn_cpow_mul_cexp_neg {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ ((ρ : ℂ) - 1) * cexp (-z * x)) (Ioi 0) := by
  have hreal : IntegrableOn (fun x : ℝ => x ^ (ρ - 1) * Real.exp (-(z.re * x))) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := ρ - 1) (p := 1) (b := z.re)
      (by linarith) one_pos hz
    refine h.congr_fun (fun x _hx => ?_) measurableSet_Ioi
    dsimp
    rw [Real.rpow_one, ← neg_mul]
  refine (integrable_norm_iff
    ((continuousOn_cpow_mul_cexp_neg z).aestronglyMeasurable measurableSet_Ioi)).1 ?_
  refine hreal.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hre : (-z * (x : ℂ)).re = -(z.re * x) := by
    rw [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, neg_re, neg_mul]
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp, hre, sub_re, ofReal_re, one_re]
/-- GAPS entry 9.2. On a ball inside the right half-plane, the differentiated kernel
`x^{ρ-1} exp(-w x) (-x)` is dominated by an integrable function of `x`. Synopsis 9.2. -/
theorem norm_cpow_cexp_deriv_le {ρ : ℝ} {z w : ℂ} {x : ℝ} (hx : 0 < x)
    (hw : ‖w - z‖ < z.re / 2) :
    ‖(x : ℂ) ^ ((ρ : ℂ) - 1) * (cexp (-w * x) * (-x))‖ ≤
      x ^ ρ * Real.exp (-((z.re / 2) * x)) := by
  have habs : |w.re - z.re| ≤ ‖w - z‖ := by
    simpa [sub_re] using abs_re_le_norm (w - z)
  have hlt : |w.re - z.re| < z.re / 2 := lt_of_le_of_lt habs hw
  have hre : z.re / 2 ≤ w.re := by linarith [(abs_lt.mp hlt).1]
  have hexp : (-w * (x : ℂ)).re = -(w.re * x) := by
    rw [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, neg_re, neg_mul]
  have hpow : x ^ (ρ - 1) * x = x ^ ρ := by
    conv_lhs => arg 2; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx]; exact congrArg (fun e => x ^ e) (by ring)
  rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp, norm_neg,
    Complex.norm_real, Real.norm_of_nonneg hx.le, sub_re, ofReal_re, one_re, hexp]
  calc
    x ^ (ρ - 1) * (Real.exp (-(w.re * x)) * x)
        = x ^ (ρ - 1) * x * Real.exp (-(w.re * x)) := by ring
    _ = x ^ ρ * Real.exp (-(w.re * x)) := by rw [hpow]
    _ ≤ x ^ ρ * Real.exp (-((z.re / 2) * x)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hx.le _)
        nlinarith [hre, hx.le]
/-- GAPS entry 9.2. Differentiation under the integral for `z ↦ ∫_0^∞ x^{ρ-1} exp(-z x) dx` on
the right half-plane. Synopsis 9.2. -/
theorem hasDerivAt_integral_cpow_mul_cexp_neg {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun w : ℂ => ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((ρ : ℂ) - 1) * cexp (-w * x))
      (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((ρ : ℂ) - 1) * (cexp (-z * x) * (-x))) z := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let δ : ℝ := z.re / 2
  have hδ : 0 < δ := by positivity
  let F : ℂ → ℝ → ℂ := fun w x => (x : ℂ) ^ ((ρ : ℂ) - 1) * cexp (-w * x)
  let F' : ℂ → ℝ → ℂ := fun w x => (x : ℂ) ^ ((ρ : ℂ) - 1) * (cexp (-w * x) * (-x))
  let bound : ℝ → ℝ := fun x => x ^ ρ * Real.exp (-(δ * x))
  have hball : Metric.ball z δ ⊆ {w : ℂ | 0 < w.re} := by
    intro w hw
    have hnorm : ‖w - z‖ < z.re / 2 := by
      rw [mem_ball_iff_norm] at hw; simpa [δ] using hw
    have hre : |w.re - z.re| ≤ ‖w - z‖ := by
      simpa [sub_re] using abs_re_le_norm (w - z)
    have hab : -(z.re / 2) < w.re - z.re :=
      (abs_lt.mp (lt_of_le_of_lt hre hnorm)).1
    rw [mem_ofPred_eq]; linarith
  have hmeas (w : ℂ) (_hw : 0 < w.re) : AEStronglyMeasurable (F w) μ :=
    (continuousOn_cpow_mul_cexp_neg w).aestronglyMeasurable measurableSet_Ioi
  have hbound : Integrable bound μ := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := ρ) (p := 1) (b := δ)
      (by linarith) one_pos hδ
    refine h.congr_fun (fun x _hx => ?_) measurableSet_Ioi
    dsimp [bound]
    rw [Real.rpow_one, ← neg_mul]
  have hderiv : AEStronglyMeasurable (F' z) μ := by
    have hmul : F' z = fun x => F z x * -(x : ℂ) := by
      funext x
      dsimp [F, F']
      ring
    rw [hmul]; exact (hmeas z hz).mul continuous_ofReal.neg.aestronglyMeasurable
  have hint : Integrable (F z) μ := integrableOn_cpow_mul_cexp_neg hρ hz
  have hbd : ∀ᵐ x ∂μ, ∀ w ∈ Metric.ball z δ, ‖F' w x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx w hw
    simpa [F', bound, δ] using norm_cpow_cexp_deriv_le hx (mem_ball_iff_norm.mp hw)
  have hdiff : ∀ᵐ x ∂μ, ∀ w ∈ Metric.ball z δ, HasDerivAt (F · x) (F' w x) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _hx w _hw
    have hlin : HasDerivAt (fun y : ℂ => -y * (x : ℂ)) (-(x : ℂ)) w := by
      refine HasDerivAt.congr_of_eventuallyEq
        (((hasDerivAt_id' w).mul_const (-(x : ℂ))).congr_deriv (by ring)) ?_
      filter_upwards with y
      ring
    exact hlin.cexp.const_mul ((x : ℂ) ^ ((ρ : ℂ) - 1))
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball z δ)
    (F := F) (F' := F') (bound := bound) (μ := μ) (Metric.ball_mem_nhds z hδ)
    (by filter_upwards [Metric.ball_mem_nhds z hδ] with w hw using hmeas w (hball hw))
    hint hderiv hbd hbound hdiff
  simpa [F, F', μ] using key.2
/-- GAPS entry 9.2. For `ρ > 0` and `Re z > 0`,
`z^{-ρ} = Γ(ρ)⁻¹ ∫_0^∞ x^{ρ-1} exp(-z x) dx`. Synopsis 9.2. -/
theorem cpow_neg_eq_gamma_inv_integral {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : 0 < z.re) :
    z ^ (-ρ : ℂ) = (Complex.Gamma ρ)⁻¹ *
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((ρ : ℂ) - 1) * cexp (-z * x) := by
  let U : Set ℂ := {w | 0 < w.re}
  have hUopen : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUconn : IsPreconnected U := (convex_halfSpace_re_gt (0 : ℝ)).isPreconnected
  let left : ℂ → ℂ := fun w => w ^ (-ρ : ℂ)
  let right : ℂ → ℂ := fun w => (Complex.Gamma ρ)⁻¹ *
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((ρ : ℂ) - 1) * cexp (-w * x)
  have hleft : DifferentiableOn ℂ left U :=
    differentiableOn_id.cpow_const fun w hw => mem_slitPlane_iff.mpr (Or.inl hw)
  have hint : DifferentiableOn ℂ
      (fun w => ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((ρ : ℂ) - 1) * cexp (-w * x)) U :=
    fun w hw =>
      (hasDerivAt_integral_cpow_mul_cexp_neg hρ hw).differentiableAt.differentiableWithinAt
  have hright : DifferentiableOn ℂ right U := hint.const_mul (Complex.Gamma ρ)⁻¹
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), left w = right w := by
    rw [frequently_iff]
    intro u hu
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hu
    refine ⟨((1 + ε / 2 : ℝ) : ℂ), hsub ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, ofReal_add, ofReal_one, add_sub_cancel_left,
        Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ ε / 2)]
      linarith
    · intro heq
      have hre := congrArg Complex.re heq; rw [ofReal_re, one_re] at hre
      linarith
    · unfold left right
      rw [ofReal_cpow_neg_eq_gamma_inv_integral hρ (by linarith : 0 < (1 : ℝ) + ε / 2)]
      refine congrArg (fun I => (Complex.Gamma ρ)⁻¹ * I) ?_
      refine setIntegral_congr_fun measurableSet_Ioi fun x _hx => ?_
      congr 1
      congr 1
      ring
  have h1U : (1 : ℂ) ∈ U := by
    rw [mem_ofPred_eq, one_re]; exact one_pos
  exact ((hleft.analyticOnNhd hUopen).eqOn_of_preconnected_of_frequently_eq
    (hright.analyticOnNhd hUopen) hUconn h1U hfreq) hz
/-- GAPS entry 9.2. If `f(t) = O(t^a)` at infinity, then `t ↦ exp(-x t) f(t)` is integrable on
`(0, ∞)` for every `x > 0`. Synopsis 9.2. -/
theorem integrableOn_cexp_neg_mul_of_isBigO {a : ℝ} {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) (hO : f =O[atTop] fun t => t ^ a) {x : ℝ}
    (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => cexp (-(x * t : ℂ)) * f t) (Ioi 0) := by
  have hOexp : f =O[atTop] fun t : ℝ => Real.exp ((x / 2) * t) :=
    hO.trans (isLittleO_rpow_exp_pos_mul_atTop a (by linarith : 0 < x / 2)).isBigO
  have hint := integrableOn_exp_neg_smul_of_isBigO_exp (c := (0 : ℝ)) hf hOexp
    (by linarith : x / 2 < x)
  refine (hint.mono_set Ioi_subset_Ici_self).congr_fun (fun t _ht => ?_) measurableSet_Ioi
  dsimp
  rw [ofReal_exp]; congr 1
  rw [ofReal_mul, ofReal_neg]; ring_nf
/-- GAPS entry 9.2. Under `f(t) = O(t^a)` with `a < ρ - 1`, the kernel
`x^{ρ-1} exp(-(s+t) x) f(t)` is integrable on `(0, ∞) × (0, ∞)`. Synopsis 9.2. -/
theorem integrable_stieltjes_laplace_kernel {ρ a : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) (ha : a < ρ - 1)
    (hO : f =O[atTop] fun t => t ^ a) {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun p : ℝ × ℝ => (p.2 : ℂ) ^ ((ρ : ℂ) - 1) *
        cexp (-(s + p.1) * p.2) * f p.1)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let Φ : ℝ × ℝ → ℂ := fun p =>
    (p.2 : ℂ) ^ ((ρ : ℂ) - 1) * cexp (-(s + p.1) * p.2) * f p.1
  have hfm : AEStronglyMeasurable f μ :=
    (hf.mono_set Ioi_subset_Ici_self).aestronglyMeasurable
  have hpow : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ ((ρ : ℂ) - 1)) μ := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro x hx
    exact (continuous_ofReal.continuousAt.cpow continuousAt_const
      (mem_slitPlane_iff.mpr (Or.inl (by rw [ofReal_re]; exact hx)))).continuousWithinAt
  have hcexp : AEStronglyMeasurable (fun p : ℝ × ℝ => cexp (-(s + p.1) * p.2)) (μ.prod μ) :=
    (Complex.continuous_exp.comp
      (((continuous_const.add (continuous_ofReal.comp continuous_fst)).neg).mul
        (continuous_ofReal.comp continuous_snd))).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable Φ (μ.prod μ) :=
    (hpow.comp_snd.mul hcexp).mul hfm.comp_fst
  have hinner (t : ℝ) (ht : 0 < t) : Integrable (fun x => Φ (t, x)) μ := by
    have hz : 0 < (s + t).re := by rw [add_re, ofReal_re]; linarith
    simpa [Φ, mul_assoc] using (integrableOn_cpow_mul_cexp_neg hρ hz).mul_const (f t)
  have hnorm (t : ℝ) (ht : 0 < t) :
      (∫ x, ‖Φ (t, x)‖ ∂μ) = ‖f t‖ * (s.re + t) ^ (-ρ) * Real.Gamma ρ := by
    have hb : 0 < s.re + t := by linarith
    have hfun : (fun x => ‖Φ (t, x)‖) =ᵐ[μ]
        fun x => x ^ (ρ - 1) * Real.exp (-((s.re + t) * x)) * ‖f t‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hre : ((-(s + (t : ℂ))) * (x : ℂ)).re = -((s.re + t) * x) := by
        rw [mul_re, neg_re, add_re, ofReal_re, ofReal_im, ofReal_re, mul_zero, sub_zero,
          neg_mul]
      dsimp [Φ]
      rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp, hre,
        sub_re, ofReal_re, one_re, mul_assoc]
    rw [integral_congr_ae hfun, integral_mul_const, Real.integral_rpow_mul_exp_neg_mul_Ioi hρ hb,
      one_div, Real.inv_rpow hb.le, ← Real.rpow_neg hb.le]
    ring
  have hint : Integrable (fun t => ‖f t‖ * (s.re + t) ^ (-ρ) * Real.Gamma ρ) μ :=
    (integrableOn_norm_mul_add_rpow_of_isBigO hρ hf ha hO hs).mul_const (Real.Gamma ρ)
  refine (integrable_prod_iff hmeas).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hinner t ht
  · refine hint.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hnorm t ht).symm
/-- GAPS entry 9.2. For `Re s > 0` and `f(t) = O(t^a)` with `a < ρ - 1`,
`∫_0^∞ (s+t)^{-ρ} f(t) dt` equals the iterated Laplace integral. Synopsis 9.2. -/
theorem integral_neg_cpow_smul_eq_iterated_laplace {ρ a : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) (ha : a < ρ - 1)
    (hO : f =O[atTop] fun t => t ^ a) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), (s + t) ^ (-ρ : ℂ) • f t =
      (Complex.Gamma ρ)⁻¹ *
        ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((ρ : ℂ) - 1) * cexp (-s * x) *
          ∫ t in Ioi (0 : ℝ), cexp (-(x * t : ℂ)) * f t := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let Φ : ℝ × ℝ → ℂ := fun p =>
    (p.2 : ℂ) ^ ((ρ : ℂ) - 1) * cexp (-(s + p.1) * p.2) * f p.1
  have hi := integrable_stieltjes_laplace_kernel hρ hf ha hO hs
  calc
    ∫ t in Ioi (0 : ℝ), (s + t) ^ (-ρ : ℂ) • f t
        = ∫ t, (Complex.Gamma ρ)⁻¹ *
            ((∫ x, (x : ℂ) ^ ((ρ : ℂ) - 1) * cexp (-(s + t) * x) ∂μ) * f t) ∂μ := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have hz : 0 < (s + t).re := by
            rw [mem_Ioi] at ht; rw [add_re, ofReal_re]
            linarith
          rw [smul_eq_mul, cpow_neg_eq_gamma_inv_integral hρ hz, mul_assoc]
    _ = (Complex.Gamma ρ)⁻¹ * ∫ t, ∫ x, Φ (t, x) ∂μ ∂μ := by
          rw [integral_const_mul]; congr 1
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ht
          rw [← integral_mul_const]
    _ = (Complex.Gamma ρ)⁻¹ * ∫ x, ∫ t, Φ (t, x) ∂μ ∂μ := by
          rw [integral_integral_swap hi]
    _ = (Complex.Gamma ρ)⁻¹ *
          ∫ x, (x : ℂ) ^ ((ρ : ℂ) - 1) * cexp (-s * x) *
            ∫ t, cexp (-(x * t : ℂ)) * f t ∂μ ∂μ := by
          congr 1
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _hx
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ht => ?_
          dsimp [Φ]
          have hexp : cexp (-(s + (t : ℂ)) * (x : ℂ)) =
              cexp (-s * (x : ℂ)) * cexp (-(x * t : ℂ)) := by
            rw [← Complex.exp_add]; exact congrArg cexp (by ring)
          rw [hexp]; ring

end SFIT.Stieltjes
