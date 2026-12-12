/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.MellinTransform

import DLMFMathlib.Analysis.MellinUniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.PSeries
import SFIT.Fourier.L1
import SFIT.Mellin.Analytic

/-!
# Mellin inversion and uniqueness

Inversion almost everywhere on a line where the transform is integrable, independence of the
line, uniqueness of the Mellin transform (on one line, or on a set with an accumulation point in
the strip), and the transform-side inversion theorem. The pointwise inversion at continuity
points is Mathlib's `mellinInv_mellin_eq`, and the bounded-variation (Dirichlet–Jordan) form,
GAPS 6.6 (iii), is lean-DLMF's proved `DLMF.AlgebraicAnalytic.tendsto_mellin_inversion_pv`;
neither is restated here.

The first half of uniqueness uses lean-DLMF's proved
`MeasureTheory.ae_eq_zero_of_mellin_vertical_eq_zero` (DLMFMathlib, after Andrews–Askey–Roy,
Lemma 10.12.4).

GAPS.md, entry 6.6 (synopsis 6.6, 6.7): BBMS, Theorem 6.75, p. 174, Theorem 6.77, p. 176,
Remark 6.78, p. 177, and Theorem 6.79, p. 177; PK, (3.1.6), p. 80; Sneddon, §4-3,
pp. 272–273; Bertrand–Bertrand–Ovarlez in Poularikas, Theorem 12.1, p. 12-3.

## Main results

* `SFIT.Mellin.ae_eq_of_mellin_eq_vertical`: uniqueness on one line (proved).
* `SFIT.Mellin.ae_eq_of_mellin_eqOn_of_accPt`: uniqueness from a set with an accumulation point
  in the strip (proved).
* `SFIT.Mellin.mellinInv_mellin_ae_eq`: inversion a.e. (proved).
* `SFIT.Mellin.mellinInv_mellin_eq_mellinInv_mellin`: independence of the line (proved).
* `SFIT.Mellin.hasMellin_mellinInv`, `SFIT.Mellin.hasMellin_mellinInv_of_norm_le`: the
  transform-side inversion theorem (admitted).
* `SFIT.Mellin.not_integrable_mellin_indicator_Icc_one_two`: the transform of `1_{[1,2]}` is
  integrable on no vertical line (proved).
-/

public section

open Set MeasureTheory Complex Filter Topology
open scoped FourierTransform Real

namespace SFIT.Mellin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Uniqueness on one line (GAPS entry 6.6 (iv), first half; synopsis 6.6): if `f, g ∈ X_c`
have equal Mellin transforms on `Re s = c`, then `f = g` a.e. on `(0, ∞)`. BBMS, Theorem 6.77,
p. 176. -/
theorem ae_eq_of_mellin_eq_vertical {f g : ℝ → ℂ} {c : ℝ} (hf : MellinConvergent f c)
    (hg : MellinConvergent g c) (h : ∀ τ : ℝ, mellin f (c + τ * I) = mellin g (c + τ * I)) :
    f =ᵐ[volume.restrict (Ioi 0)] g := by
  have hf' : ∀ τ : ℝ, MellinConvergent f (c + τ * I) := fun τ =>
    mellinConvergent_of_re_eq hf (by simp)
  have hg' : ∀ τ : ℝ, MellinConvergent g (c + τ * I) := fun τ =>
    mellinConvergent_of_re_eq hg (by simp)
  have hfg : MellinConvergent (f - g) c :=
    (hf.sub hg).congr_fun (fun t _ => by simp [mul_sub]) measurableSet_Ioi
  have hzero : ∀ τ : ℝ, mellin (f - g) (c + τ * I) = 0 := fun τ => by
    rw [show f - g = fun t => f t - g t from rfl, (hasMellin_sub (hf' τ) (hg' τ)).2, h τ,
      sub_self]
  filter_upwards [ae_eq_zero_of_mellin_vertical_eq_zero hfg hzero] with x hx
  exact sub_eq_zero.mp hx

/-- Uniqueness from an accumulation point (GAPS entry 6.6 (iv), second half; synopsis 6.6): if
`f, g ∈ X_{(a,b)}` and `𝓜f = 𝓜g` on a set `S` with an accumulation point `s₀` in the open
strip, then `f = g` a.e. on `(0, ∞)`. Identity theorem plus uniqueness on one line. -/
theorem ae_eq_of_mellin_eqOn_of_accPt {f g : ℝ → ℂ} {a b : ℝ} {S : Set ℂ} {s₀ : ℂ}
    (hf : ∀ σ ∈ Ioo a b, MellinConvergent f σ) (hg : ∀ σ ∈ Ioo a b, MellinConvergent g σ)
    (hs₀ : s₀.re ∈ Ioo a b) (hacc : AccPt s₀ (𝓟 S))
    (h : EqOn (mellin f) (mellin g) S) : f =ᵐ[volume.restrict (Ioi 0)] g := by
  have hU := isOpen_re_mem_Ioo a b
  have hconv : Convex ℝ {s : ℂ | s.re ∈ Ioo a b} :=
    (convex_Ioo a b).linear_preimage reLm
  have heq : EqOn (mellin f) (mellin g) {s | s.re ∈ Ioo a b} := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      ((differentiableOn_mellin hf).analyticOnNhd hU)
      ((differentiableOn_mellin hg).analyticOnNhd hU) hconv.isPreconnected hs₀ ?_
    exact (accPt_iff_frequently_nhdsNE.mp hacc).mono fun z hz => h hz
  refine ae_eq_of_mellin_eq_vertical (hf s₀.re hs₀) (hg s₀.re hs₀) fun τ => heq ?_
  simpa using hs₀

/-- GAPS entry 6.6 (synopsis 6.6). The weighted pullback along `u ↦ exp(-u)` reproduces the
Mellin integrand. -/
theorem exp_neg_smul_cpow_of_real (x c : ℝ) (v : E) :
    Real.exp (-x) • ((Real.exp (-x) : ℂ) ^ ((c : ℂ) - 1) • v) =
      Real.exp (-c * x) • v := by
  rw [← Complex.coe_smul (Real.exp (-c * x)) v, Complex.ofReal_exp (-c * x),
    Complex.ofReal_mul (-c) x, Complex.ofReal_neg c]
  rw [← Complex.coe_smul (Real.exp (-x)), ← smul_assoc, smul_eq_mul,
    Complex.ofReal_exp (-x), Complex.ofReal_neg x]
  conv in Complex.exp _ * _ => lhs; rw [← Complex.cpow_one (Complex.exp _)]
  rw [← Complex.cpow_add _ _ (Complex.exp_ne_zero _),
    Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    Complex.log_exp
      (by simpa only [Complex.neg_im, Complex.ofReal_im, neg_zero] using
        neg_lt_zero.mpr Real.pi_pos)
      (by simpa only [Complex.neg_im, Complex.ofReal_im, neg_zero] using
        Real.pi_nonneg)]
  ring_nf

/-- GAPS entry 6.6 (synopsis 6.6). Mellin convergence at a real abscissa is integrability of
`u ↦ exp(-c u) • f (exp(-u))`. -/
theorem mellinConvergent_iff_integrable_exp_neg_smul (f : ℝ → E) (c : ℝ) :
    MellinConvergent f c ↔
      Integrable (fun u : ℝ => Real.exp (-c * u) • f (Real.exp (-u))) := by
  have hderiv : ∀ x ∈ (univ : Set ℝ),
      HasDerivWithinAt (fun u => Real.exp (-u)) (-Real.exp (-x)) univ x :=
    fun x _ => mul_neg_one (Real.exp (-x)) ▸
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).hasDerivWithinAt
  have hfun : (fun u : ℝ => Real.exp (-u)) = Real.exp ∘ Neg.neg := funext fun _ => rfl
  have himage : (fun u : ℝ => Real.exp (-u)) '' univ = Ioi 0 := by
    rw [hfun, Set.image_comp, Set.image_univ_of_surjective neg_surjective, Set.image_univ,
      Real.range_exp]
  have hinj : InjOn (fun u : ℝ => Real.exp (-u)) univ :=
    Real.exp_injective.injOn.comp neg_injective.injOn (univ.mapsTo_univ _)
  rw [MellinConvergent, ← himage,
    integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hderiv hinj,
    integrableOn_univ]
  simp only [abs_neg, abs_of_pos (Real.exp_pos _)]
  exact integrable_congr (Eventually.of_forall fun x => exp_neg_smul_cpow_of_real x c _)

/-- GAPS entry 6.6 (synopsis 6.6). Vertical integrability of `𝓜f` at `c`, after `τ = 2π ξ`, is
integrability of the Fourier transform of `u ↦ exp(-c u) • f (exp(-u))`. -/
theorem integrable_fourier_of_mellin_verticalIntegrable {f : ℝ → E} {c : ℝ}
    (hF : VerticalIntegrable (mellin f) c) :
    Integrable (𝓕 (fun u : ℝ => Real.exp (-c * u) • f (Real.exp (-u)))) := by
  set g : ℝ → E := fun y => mellin f (c + y * I)
  have hg : Integrable g := hF
  have h2π : 2 * π ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hcomp : Integrable (fun y => g (y * (2 * π))) := hg.comp_mul_right' h2π
  refine hcomp.congr (Eventually.of_forall fun y => ?_)
  dsimp only [g]
  rw [mellin_eq_fourier]
  have hsre : (↑c + ↑(y * (2 * π)) * I).re = c := by
    rw [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
      add_zero]
  have hsim : (↑c + ↑(y * (2 * π)) * I).im = y * (2 * π) := by
    rw [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
  rw [hsre, hsim, mul_div_cancel_right₀ y h2π]

/-- GAPS entry 6.6 (synopsis 6.6). The prefactor `x^{-c}` cancels the exponential weight at
`u = -log x`. -/
theorem smul_neg_cpow_exp_log {c x : ℝ} (hx : 0 < x) (v : E) :
    (x : ℂ) ^ (-c : ℂ) • Real.exp (c * Real.log x) • v = v := by
  rw [mul_comm c (Real.log x), ← Real.rpow_def_of_pos hx, ← Complex.coe_smul (x ^ c),
    Complex.ofReal_cpow hx.le]
  rw [← smul_assoc, smul_eq_mul,
    ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne'), neg_add_cancel,
    Complex.cpow_zero (x : ℂ), one_smul]

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
/-- GAPS entry 6.6 (synopsis 6.6). An almost-everywhere equality on `ℝ` pushes forward to `(0, ∞)`
along `x = exp(-u)`. -/
theorem ae_eq_comp_neg_log {p q : ℝ → E} (h : p =ᵐ[volume] q) :
    (fun x => p (-Real.log x)) =ᵐ[volume.restrict (Ioi 0)] fun x => q (-Real.log x) := by
  simp only [Filter.EventuallyEq]
  rw [ae_restrict_iff' measurableSet_Ioi, ae_iff]
  refine measure_mono_null ?_ <|
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (μ := (volume : Measure ℝ))
      (f := fun u : ℝ => Real.exp (-u)) (s := {u | p u ≠ q u})
      ((Real.differentiable_exp.comp differentiable_neg).differentiableOn)
      (ae_iff.mp h)
  intro x hx
  rw [mem_ofPred_eq, not_imp, mem_Ioi] at hx
  refine ⟨-Real.log x, hx.2, ?_⟩
  dsimp
  rw [neg_neg, Real.exp_log hx.1]

/-- Mellin inversion almost everywhere (GAPS entry 6.6 (i); synopsis 6.6): if `f ∈ X_c` and
`τ ↦ 𝓜f(c + iτ)` is integrable, then `(2π)⁻¹ ∫ 𝓜f(c + iτ) x^{-c-iτ} dτ = f(x)` for a.e.
`x > 0`. At continuity points this is Mathlib's `mellinInv_mellin_eq`. BBMS, Theorem 6.75,
p. 174. -/
theorem mellinInv_mellin_ae_eq [CompleteSpace E] {f : ℝ → E} {c : ℝ}
    (hf : MellinConvergent f c) (hF : VerticalIntegrable (mellin f) c) :
    ∀ᵐ x ∂(volume.restrict (Ioi 0)), mellinInv c (mellin f) x = f x := by
  let g : ℝ → E := fun u => Real.exp (-c * u) • f (Real.exp (-u))
  have hg : Integrable g := (mellinConvergent_iff_integrable_exp_neg_smul f c).mp hf
  have hgF : Integrable (𝓕 g) := integrable_fourier_of_mellin_verticalIntegrable hF
  have hae : 𝓕⁻ (𝓕 g) =ᵐ[volume] g := SFIT.Fourier.ae_fourierInv_fourier_eq hg hgF
  have h2π : 2 * π ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hfg : ∀ y : ℝ, mellin f (↑c + 2 * π * ↑y * I) = 𝓕 g y := by
    intro y
    rw [mellin_eq_fourier]
    have hcoe : (2 : ℂ) * π * ↑y = ↑(2 * π * y) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have hsre : (↑c + 2 * π * ↑y * I).re = c := by
      rw [hcoe, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
        neg_zero, add_zero]
    have hsim : (↑c + 2 * π * ↑y * I).im = 2 * π * y := by
      rw [hcoe, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
        zero_add]
    rw [hsre, hsim, mul_div_cancel_left₀ y h2π]
  filter_upwards [ae_eq_comp_neg_log hae, ae_restrict_mem measurableSet_Ioi] with x hx hx0
  have hfun : (fun y : ℝ => mellin f (↑c + 2 * π * ↑y * I)) = 𝓕 g := funext hfg
  have hgval : g (-Real.log x) = Real.exp (c * Real.log x) • f x := by
    simp only [g]
    rw [neg_mul_neg, neg_neg, Real.exp_log hx0]
  rw [mellinInv_eq_fourierInv c (mellin f) hx0, hfun, hx, hgval,
    smul_neg_cpow_exp_log hx0 (f x)]

/-- GAPS entry 6.6 (synopsis 6.6). For fixed base `x ≠ 0`, `y ↦ x^{-(σ + iy)}` is continuous. -/
theorem continuous_neg_cpow_line {x σ : ℝ} (hx : x ≠ 0) :
    Continuous (fun y : ℝ => (x : ℂ) ^ (-(↑σ + ↑y * I))) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hlin : Continuous (fun y : ℝ => -(↑σ + ↑y * I)) :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg
  simp_rw [Complex.cpow_def_of_ne_zero hx0]
  exact Complex.continuous_exp.comp (continuous_const.mul hlin)

/-- GAPS entry 6.6 (synopsis 6.6). On a vertically integrable line, `x ↦ mellinInv σ F x` is
continuous on `(0, ∞)`. -/
theorem continuousOn_mellinInv_of_verticalIntegrable {F : ℂ → E} {σ : ℝ}
    (hF : VerticalIntegrable F σ) : ContinuousOn (mellinInv σ F) (Ioi 0) := by
  intro x₀ hx₀
  set a : ℝ := x₀ / 2
  set b : ℝ := 3 * x₀ / 2
  have ha : 0 < a := half_pos hx₀
  have hcompact : IsCompact (Icc a b) := isCompact_Icc
  have hpow : ContinuousOn (fun t : ℝ => t ^ (-σ)) (Icc a b) :=
    continuousOn_id.rpow_const fun t ht => Or.inl (lt_of_lt_of_le ha ht.1).ne'
  obtain ⟨M, hM⟩ := hcompact.bddAbove_image hpow
  have hax : a < x₀ := by simpa [a] using half_lt_self hx₀
  have hxb : x₀ < b := by
    rw [show b = 3 * x₀ / 2 from rfl, lt_div_iff₀ two_pos, mul_comm]
    exact mul_lt_mul_of_pos_right (by norm_num : (2 : ℝ) < 3) hx₀
  have hnhds : Ioo a b ∈ 𝓝[Ioi 0] x₀ :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hax hxb)
  have hcont : ContinuousWithinAt
      (fun x : ℝ => ∫ y : ℝ, (x : ℂ) ^ (-(↑σ + ↑y * I)) • F (↑σ + ↑y * I)) (Ioi 0) x₀ := by
    refine continuousWithinAt_of_dominated (μ := volume)
      (F := fun (x y : ℝ) => (x : ℂ) ^ (-(↑σ + ↑y * I)) • F (↑σ + ↑y * I))
      (bound := fun y : ℝ => M * ‖F (↑σ + ↑y * I)‖) ?_ ?_ (hF.norm.const_mul M) ?_
    · filter_upwards [hnhds] with x hx
      exact ((continuous_neg_cpow_line (σ := σ)
        (lt_trans ha hx.1).ne').aestronglyMeasurable).smul hF.aestronglyMeasurable
    · filter_upwards [hnhds] with x hx
      refine Eventually.of_forall fun y => ?_
      have hxpos : 0 < x := lt_trans ha hx.1
      have hre : (-(↑σ + ↑y * I)).re = -σ := by
        simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
          Complex.ofReal_im, neg_zero, add_zero]
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hxpos, hre]
      exact mul_le_mul_of_nonneg_right (hM (mem_image_of_mem _ (Ioo_subset_Icc_self hx)))
        (norm_nonneg _)
    · exact Eventually.of_forall fun y =>
        ((Complex.continuousAt_ofReal_cpow_const x₀ (-(↑σ + ↑y * I))
          (Or.inr hx₀.ne')).continuousWithinAt).smul continuousWithinAt_const
  unfold mellinInv
  exact hcont.const_smul (1 / (2 * π))

/-- Independence of the line (GAPS entry 6.6 (ii); synopsis 6.6): if `f ∈ X_{(a,b)}` and `𝓜f`
is integrable on every vertical line of the strip, then the inversion integral at each `x > 0`
does not depend on `c ∈ (a, b)`. BBMS, Remark 6.78, p. 177. -/
theorem mellinInv_mellin_eq_mellinInv_mellin [CompleteSpace E] {f : ℝ → E} {a b c c' : ℝ}
    (hf : ∀ σ ∈ Ioo a b, MellinConvergent f σ)
    (hF : ∀ σ ∈ Ioo a b, VerticalIntegrable (mellin f) σ) (hc : c ∈ Ioo a b)
    (hc' : c' ∈ Ioo a b) {x : ℝ} (hx : 0 < x) :
    mellinInv c (mellin f) x = mellinInv c' (mellin f) x := by
  have hae : (fun t => mellinInv c (mellin f) t) =ᵐ[volume.restrict (Ioi 0)]
      fun t => mellinInv c' (mellin f) t :=
    Filter.EventuallyEq.trans (mellinInv_mellin_ae_eq (hf c hc) (hF c hc))
      (Filter.EventuallyEq.symm (mellinInv_mellin_ae_eq (hf c' hc') (hF c' hc')))
  exact Measure.eqOn_open_of_ae_eq (μ := volume) hae isOpen_Ioi
    (continuousOn_mellinInv_of_verticalIntegrable (hF c hc))
    (continuousOn_mellinInv_of_verticalIntegrable (hF c' hc')) hx

/-- The transform-side inversion theorem (GAPS entry 6.6 (v); synopsis 6.7): let `F` be
holomorphic on `a < Re s < b`, with `F(σ + iτ) → 0` as `|τ| → ∞` uniformly on closed
substrips and `F(σ + i·)` integrable for every `σ ∈ (a, b)`. Then the inversion integral
`mellinInv c F` does not depend on `c ∈ (a, b)`, and its Mellin transform converges absolutely
to `F` on the strip. Sneddon, §4-3, pp. 272–273; Bertrand–Bertrand–Ovarlez in Poularikas,
Theorem 12.1, p. 12-3. -/
theorem hasMellin_mellinInv [CompleteSpace E] {F : ℂ → E} {a b c : ℝ}
    (hc : c ∈ Ioo a b) (hF : DifferentiableOn ℂ F {s | s.re ∈ Ioo a b})
    (hdecay : ∀ α β, Icc α β ⊆ Ioo a b →
      TendstoUniformlyOn (fun (τ σ : ℝ) => F (σ + τ * I)) 0 (cocompact ℝ) (Icc α β))
    (hint : ∀ σ ∈ Ioo a b, VerticalIntegrable F σ) :
    (∀ c' ∈ Ioo a b, ∀ x : ℝ, 0 < x → mellinInv c' F x = mellinInv c F x) ∧
      ∀ s : ℂ, s.re ∈ Ioo a b → HasMellin (mellinInv c F) s (F s) := by
  -- BLOCKED: needs a dominated contour shift on the strip, moving the inversion line
  -- from `c` to `s.re`. `mellinInv_mellin_ae_eq` does not identify `𝓜 (mellinInv c F)`.
  sorry

/-- The transform-side inversion theorem under a quadratic bound (GAPS entry 6.6 (v); synopsis
6.7): if `F` is holomorphic on `a < Re s < b` with `‖F(s)‖ ≤ K ‖s‖^{-2}` there, then for
`c ∈ (a, b)` the function `mellinInv c F` is continuous on `(0, ∞)` and has Mellin transform `F`
on the strip, with absolute convergence. Oberhettinger, Introduction, p. 2. -/
theorem hasMellin_mellinInv_of_norm_le [CompleteSpace E] {F : ℂ → E} {a b c K : ℝ}
    (hc : c ∈ Ioo a b) (hF : DifferentiableOn ℂ F {s | s.re ∈ Ioo a b})
    (hK : ∀ s : ℂ, s.re ∈ Ioo a b → ‖F s‖ ≤ K * ‖s‖ ^ (-2 : ℝ)) :
    ContinuousOn (mellinInv c F) (Ioi 0) ∧
      ∀ s : ℂ, s.re ∈ Ioo a b → HasMellin (mellinInv c F) s (F s) := by
  -- BLOCKED: needs a dominated contour shift on the strip, moving the inversion line
  -- from `c` to `s.re`. `mellinInv_mellin_ae_eq` does not identify `𝓜 (mellinInv c F)`.
  sorry

/-- The Mellin transform of the indicator of `[1, 2]` (GAPS entry 6.6 (vi); synopsis 6.7).
For `s ≠ 0` it equals `(2 ^ s - 1) / s`, and at `s = 0` it equals `log 2`. -/
theorem mellin_indicator_Icc_one_two (s : ℂ) :
    mellin ((Icc (1 : ℝ) 2).indicator fun _ => (1 : ℂ)) s =
      if s = 0 then (Real.log 2 : ℂ) else ((2 : ℂ) ^ s - 1) / s := by
  have hsub : Icc (1 : ℝ) 2 ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le one_pos ht.1
  have hint : mellin ((Icc (1 : ℝ) 2).indicator fun _ => (1 : ℂ)) s =
      ∫ t in (1 : ℝ)..2, (t : ℂ) ^ (s - 1) := by
    have hsmul : ∀ t : ℝ,
        (t : ℂ) ^ (s - 1) • ((Icc (1 : ℝ) 2).indicator (fun _ => (1 : ℂ)) t) =
          (Icc (1 : ℝ) 2).indicator (fun t => (t : ℂ) ^ (s - 1)) t := by
      intro t
      by_cases ht : t ∈ Icc (1 : ℝ) 2
      · simp only [indicator_of_mem ht, smul_eq_mul, mul_one]
      · simp only [indicator_of_notMem ht, smul_zero]
    rw [mellin, setIntegral_congr_fun measurableSet_Ioi (fun t _ => hsmul t),
      setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le one_le_two]
  rw [hint]
  split_ifs with hs
  · rw [hs, zero_sub]
    rw [intervalIntegral.integral_congr (fun _ _ => by
      rw [Complex.cpow_neg_one, ← Complex.ofReal_inv]),
      intervalIntegral.integral_ofReal, integral_inv_of_pos one_pos two_pos, div_one]
  · rw [integral_cpow (Or.inr ⟨fun h => hs (by simpa using sub_eq_iff_eq_add.mp h),
        notMem_uIcc_of_lt one_pos two_pos⟩), sub_add_cancel, Complex.ofReal_one,
      Complex.one_cpow, Complex.ofReal_ofNat]

/-- GAPS entry 6.6 (vi), synopsis 6.7. `τ ↦ ‖2^{c + iτ} - 1‖` is continuous. -/
theorem continuous_norm_two_cpow_sub_one (c : ℝ) :
    Continuous (fun τ : ℝ => ‖(2 : ℂ) ^ (↑c + ↑τ * I) - 1‖) := by
  refine Continuous.norm (Continuous.sub ?_ continuous_const)
  simp_rw [Complex.cpow_def_of_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0)]
  exact Complex.continuous_exp.comp (continuous_const.mul
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))

/-- GAPS entry 6.6 (vi), synopsis 6.7. `τ ↦ ‖2^{c + iτ} - 1‖` has period `2π / log 2`. -/
theorem periodic_norm_two_cpow_sub_one (c : ℝ) :
    Function.Periodic (fun τ : ℝ => ‖(2 : ℂ) ^ (↑c + ↑τ * I) - 1‖)
      (2 * π / Real.log 2) := by
  intro τ
  set ω : ℝ := Real.log 2
  have hω : 0 < ω := Real.log_pos one_lt_two
  set T : ℝ := 2 * π / ω
  have hpow : (2 : ℂ) ^ (↑T * I) = 1 := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
    have hlog : Complex.log 2 = (ω : ℂ) := by
      rw [show (2 : ℂ) = ↑(2 : ℝ) by norm_num, ← Complex.ofReal_log (by norm_num)]
    rw [hlog]
    have hmul : (ω : ℂ) * (↑T * I) = 2 * ↑π * I := by
      have hT : ω * T = 2 * π := mul_div_cancel₀ (2 * π) hω.ne'
      rw [← mul_assoc, ← Complex.ofReal_mul, hT]
      push_cast
      ring_nf
    rw [hmul, Complex.exp_two_pi_mul_I]
  have hadd : ↑c + ↑(τ + T) * I = (↑c + ↑τ * I) + ↑T * I := by
    rw [Complex.ofReal_add, add_mul, add_assoc]
  dsimp
  rw [hadd, Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), hpow, mul_one]

/-- GAPS entry 6.6 (vi), synopsis 6.7. The periodic modulus has positive mean over one period,
since at half a period it equals `‖2^c + 1‖ ≥ 1`. -/
theorem integral_norm_two_cpow_sub_one_pos (c : ℝ) :
    0 < ∫ τ in (0 : ℝ)..(2 * π / Real.log 2), ‖(2 : ℂ) ^ (↑c + ↑τ * I) - 1‖ := by
  set ω : ℝ := Real.log 2
  have hω : 0 < ω := Real.log_pos one_lt_two
  set T : ℝ := 2 * π / ω
  have hT : 0 < T := div_pos (mul_pos two_pos Real.pi_pos) hω
  set φ : ℝ → ℝ := fun τ => ‖(2 : ℂ) ^ (↑c + ↑τ * I) - 1‖
  have hhalf : (2 : ℂ) ^ (↑c + ↑(T / 2) * I) = -((2 : ℂ) ^ (c : ℂ)) := by
    have hI : (2 : ℂ) ^ (↑(T / 2) * I) = -1 := by
      rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
      have hlog : Complex.log 2 = (ω : ℂ) := by
        rw [show (2 : ℂ) = ↑(2 : ℝ) by norm_num, ← Complex.ofReal_log (by norm_num)]
      rw [hlog]
      have hT2 : T / 2 = π / ω := by
        calc T / 2 = (2 * π / ω) / 2 := rfl
          _ = (2 * π) / (ω * 2) := by rw [div_div]
          _ = (2 * π) / (2 * ω) := by rw [mul_comm ω]
          _ = π / ω := mul_div_mul_left π ω two_ne_zero
      have hreal : ω * (T / 2) = π := by
        rw [hT2]
        exact mul_div_cancel₀ π hω.ne'
      have hmul : (ω : ℂ) * (↑(T / 2) * I) = ↑π * I := by
        rw [← mul_assoc, ← Complex.ofReal_mul, hreal]
      rw [hmul, Complex.exp_pi_mul_I]
    rw [Complex.cpow_add _ _ (two_ne_zero : (2 : ℂ) ≠ 0), hI, mul_neg_one]
  have hφ : 0 < φ (T / 2) := by
    have hpos : 0 < (2 : ℝ) ^ c + 1 :=
      add_pos_of_nonneg_of_pos (Real.rpow_nonneg (by norm_num) c) one_pos
    have hneg : -((2 : ℂ) ^ (c : ℂ)) - 1 = -((2 : ℂ) ^ (c : ℂ) + 1) := by
      rw [sub_eq_add_neg, neg_add]
    dsimp [φ]
    rw [hhalf, hneg, norm_neg, show (2 : ℂ) = ↑(2 : ℝ) by norm_num,
      ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2), ← Complex.ofReal_one,
      ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    exact hpos
  simpa [φ, T, ω] using intervalIntegral.integral_pos hT
    (continuous_norm_two_cpow_sub_one c).continuousOn (fun _ _ => norm_nonneg _)
    ⟨T / 2, ⟨le_of_lt (half_pos hT), half_le_self hT.le⟩, hφ⟩

/-- GAPS entry 6.6 (vi), synopsis 6.7. On `(kT, (k + 1) T)` the Mellin modulus is at least the
periodic numerator divided by `(k + 1) (|c| + T)`. -/
theorem div_norm_two_cpow_le_norm_mellin {c τ T : ℝ} {k : ℕ} (hT : 0 < T)
    (hτ : (k : ℝ) * T < τ) (hτ' : τ < ((k : ℝ) + 1) * T) :
    ‖(2 : ℂ) ^ (↑c + ↑τ * I) - 1‖ / (((k : ℝ) + 1) * (|c| + T)) ≤
      ‖mellin ((Icc (1 : ℝ) 2).indicator fun _ => (1 : ℂ)) (c + τ * I)‖ := by
  have hτpos : 0 < τ := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) hT.le) hτ
  have hs0 : ↑c + ↑τ * I ≠ 0 := by
    intro hs
    exact hτpos.ne' <| by
      simpa [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re] using
        congrArg Complex.im hs
  have hnorm : ‖↑c + ↑τ * I‖ ≤ |c| + τ :=
    calc ‖↑c + ↑τ * I‖ ≤ ‖(c : ℂ)‖ + ‖↑τ * I‖ := norm_add_le _ _
      _ = |c| + |τ| := by
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_I, mul_one]
      _ = |c| + τ := by rw [abs_of_pos hτpos]
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
  have hDle : ‖↑c + ↑τ * I‖ ≤ ((k : ℝ) + 1) * (|c| + T) :=
    calc ‖↑c + ↑τ * I‖ ≤ |c| + τ := hnorm
      _ ≤ |c| + ((k : ℝ) + 1) * T := add_le_add_right (le_of_lt hτ') |c|
      _ ≤ ((k : ℝ) + 1) * |c| + ((k : ℝ) + 1) * T :=
        add_le_add_left (le_mul_of_one_le_left (abs_nonneg c) hk) _
      _ = ((k : ℝ) + 1) * (|c| + T) := by rw [← mul_add]
  rw [mellin_indicator_Icc_one_two, ite_eq_right hs0, norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (norm_pos_iff.mpr hs0) hDle

/-- GAPS entry 6.6 (vi), synopsis 6.7. On the `k`-th period the vertical modulus dominates a
positive multiple of `1 / (k + 1)`. -/
theorem harmonic_le_norm_mellin_indicator_integral (c : ℝ) (k : ℕ)
    (hint : Integrable fun τ : ℝ =>
      mellin ((Icc (1 : ℝ) 2).indicator fun _ => (1 : ℂ)) (c + τ * I)) :
    let T : ℝ := 2 * π / Real.log 2
    let K : ℝ := (∫ τ in (0 : ℝ)..T, ‖(2 : ℂ) ^ (↑c + ↑τ * I) - 1‖) / (|c| + T)
    K * (1 / (k + 1) : ℝ) ≤
      ∫ τ in ((k : ℝ) * T)..((k : ℝ) + 1) * T,
        ‖mellin ((Icc (1 : ℝ) 2).indicator fun _ => (1 : ℂ)) (c + τ * I)‖ := by
  intro T K
  set ω : ℝ := Real.log 2
  have hω : 0 < ω := Real.log_pos one_lt_two
  have hT : T = 2 * π / ω := rfl
  have hTpos : 0 < T := by rw [hT]; exact div_pos (mul_pos two_pos Real.pi_pos) hω
  set B : ℝ := |c| + T
  set φ : ℝ → ℝ := fun τ => ‖(2 : ℂ) ^ (↑c + ↑τ * I) - 1‖
  set ψ : ℝ → ℂ := fun τ =>
    mellin ((Icc (1 : ℝ) 2).indicator fun _ => (1 : ℂ)) (c + τ * I)
  have hper : Function.Periodic φ T := by
    simpa [φ, T, hT, ω] using periodic_norm_two_cpow_sub_one c
  have hab : (k : ℝ) * T ≤ ((k : ℝ) + 1) * T :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hTpos.le
  set D : ℝ := ((k : ℝ) + 1) * B
  have hD : D ≠ 0 := mul_ne_zero (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) one_pos).ne'
    (add_pos_of_nonneg_of_pos (abs_nonneg c) hTpos).ne'
  have hintψ : IntervalIntegrable (fun τ => ‖ψ τ‖) volume ((k : ℝ) * T) (((k : ℝ) + 1) * T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hint.norm.integrableOn
  have hintφ : IntervalIntegrable (fun τ => φ τ / D) volume ((k : ℝ) * T)
      (((k : ℝ) + 1) * T) :=
    ((continuous_norm_two_cpow_sub_one c).div continuous_const fun _ => hD).intervalIntegrable _ _
  have hshift : ∫ τ in ((k : ℝ) * T)..((k : ℝ) * T + T), φ τ = ∫ τ in (0 : ℝ)..T, φ τ := by
    simpa [zero_add] using hper.intervalIntegral_add_eq ((k : ℝ) * T) 0
  have hupper : (k : ℝ) * T + T = ((k : ℝ) + 1) * T := by ring
  have hle : ∀ τ ∈ Ioo ((k : ℝ) * T) (((k : ℝ) + 1) * T), φ τ / D ≤ ‖ψ τ‖ := by
    intro τ hτ
    simpa [φ, ψ, D, B] using div_norm_two_cpow_le_norm_mellin hTpos hτ.1 hτ.2
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hab hintφ hintψ hle
  have hinter : ∫ τ in ((k : ℝ) * T)..((k : ℝ) + 1) * T, φ τ / D =
      (∫ τ in (0 : ℝ)..T, φ τ) / D := by
    rw [intervalIntegral.integral_div]
    congr 1
    rw [← hupper, hshift]
  have hconst : K * (1 / (k + 1) : ℝ) = (∫ τ in (0 : ℝ)..T, φ τ) / D := by
    have hKeq : K = (∫ τ in (0 : ℝ)..T, φ τ) / B := by simp [K, B, φ, T, hT, ω]
    rw [hKeq, div_mul_div_comm, mul_one, mul_comm B ((k : ℝ) + 1)]
  exact (hconst.trans hinter.symm).trans_le hmono

/-- The Mellin transform `(2^s - 1)/s` of the indicator of `[1, 2]` is integrable on no vertical
line (GAPS entry 6.6 (vi); synopsis 6.7), so inversion by an absolutely convergent integral
fails for it. Bertrand–Bertrand–Ovarlez in Poularikas, Example 12.5, p. 12-4. -/
theorem not_integrable_mellin_indicator_Icc_one_two (c : ℝ) :
    ¬ Integrable fun τ : ℝ =>
      mellin ((Icc (1 : ℝ) 2).indicator fun _ => (1 : ℂ)) (c + τ * I) := by
  intro hint
  set T : ℝ := 2 * π / Real.log 2
  have hT : 0 < T := div_pos (mul_pos two_pos Real.pi_pos) (Real.log_pos one_lt_two)
  set ψ : ℝ → ℂ := fun τ =>
    mellin ((Icc (1 : ℝ) 2).indicator fun _ => (1 : ℂ)) (c + τ * I)
  set K : ℝ := (∫ τ in (0 : ℝ)..T, ‖(2 : ℂ) ^ (↑c + ↑τ * I) - 1‖) / (|c| + T)
  have hK : 0 < K := by
    refine div_pos ?_ (add_pos_of_nonneg_of_pos (abs_nonneg _) hT)
    simpa [T] using integral_norm_two_cpow_sub_one_pos c
  have hpiece : ∀ k : ℕ, K * (1 / (k + 1) : ℝ) ≤
      ∫ τ in ((k : ℝ) * T)..((k : ℝ) + 1) * T, ‖ψ τ‖ := by
    intro k
    simpa [T, K, ψ] using harmonic_le_norm_mellin_indicator_integral c k hint
  have hintk : ∀ k : ℕ, IntervalIntegrable (fun τ => ‖ψ τ‖) volume ((k : ℝ) * T)
      (((k + 1 : ℕ) : ℝ) * T) := by
    intro k
    have hab : (k : ℝ) * T ≤ ((k + 1 : ℕ) : ℝ) * T :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) hT.le
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hint.norm.integrableOn
  have hsum : ∀ N : ℕ, ∑ k ∈ Finset.range N, ∫ τ in ((k : ℝ) * T)..((k : ℝ) + 1) * T, ‖ψ τ‖ =
      ∫ τ in (0 : ℝ)..(↑N * T), ‖ψ τ‖ := by
    intro N
    have haux := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ => (k : ℝ) * T) (n := N) (μ := volume) (f := fun τ => ‖ψ τ‖)
      (fun k hk => by
        simpa [Nat.cast_succ] using hintk k)
    simpa [zero_mul, Nat.cast_succ] using haux
  have hge : ∀ N : ℕ, K * ∑ i ∈ Finset.range N, (1 / (i + 1) : ℝ) ≤
      ∫ τ in (0 : ℝ)..(↑N * T), ‖ψ τ‖ := by
    intro N
    rw [← hsum N, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hpiece k
  have htop : Tendsto (fun N : ℕ => ∫ τ in (0 : ℝ)..(↑N * T), ‖ψ τ‖) atTop atTop :=
    tendsto_atTop_mono hge
      ((Real.tendsto_sum_range_one_div_nat_succ_atTop).const_mul_atTop hK)
  have hfin : Tendsto (fun N : ℕ => ∫ τ in (0 : ℝ)..(↑N * T), ‖ψ τ‖) atTop
      (𝓝 (∫ τ in Ioi 0, ‖ψ τ‖)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint.norm.integrableOn
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hT)
  exact not_tendsto_atTop_of_tendsto_nhds hfin htop

end SFIT.Mellin
