/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Stieltjes.Basic
public import SFIT.Stieltjes.LaplaceIntegral
public import SFIT.Hilbert.Basic
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import DLMF.AlgebraicAnalytic.Transforms.MellinHilbertStieltjes
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IsLocallyClosed
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.SlitPlane

/-!
# Convergence, analyticity and representations of the Stieltjes transform

Synopsis items 9.1–9.4: convergence and holomorphy of `S_ρ` on the slit plane, the iterated
Laplace representation, the relations with the Hilbert and Mellin transforms, and uniqueness.

For `ρ = 1` and absolutely convergent integrals the holomorphy, the derivative formula and the
iterated Laplace representation are imported from lean-DLMF
(`DLMF.AlgebraicAnalytic.differentiableOn_stieltjesTransform`,
`DLMF.AlgebraicAnalytic.iteratedDeriv_stieltjesTransform`,
`DLMF.AlgebraicAnalytic.stieltjesTransform_eq_laplace_laplace`), through the bridge
`SFIT.Stieltjes.stieltjesTransform_one_eq_dlmf`.

## Main results

* Proved: holomorphy and the derivative formula for general `ρ`, the `ρ = 1` formulas,
  `stieltjesTransform_eq_integral_laplace`, `exists_hasStieltjesTransform_of_isBigO`,
  `isLittleO_integral_of_hasStieltjesTransform`,
  `HasStieltjesTransform.exists_of_mem_slitPlane`, and
  `hasHilbertTransformAt_neg_of_integrableOn`.
* Admitted: the measure form of 9.2, the Plemelj and Mellin relations of 9.3, and the
  uniqueness theorems of 9.4.

Sources: Zayed, *Handbook of Function and Generalized Function Transformations*, Theorem 8.1,
p. 177, §8.3 and Theorem 8.3, p. 178, (8.4), pp. 180–181, Theorem 8.4, p. 181, §8.2.2 and
Theorem 8.2, p. 177, (8.10), p. 184; Debnath–Bhatta, *Integral Transforms and Their
Applications*, (9.7.1)–(9.7.2), p. 419, Example 9.7.2, pp. 420–421; King, *Hilbert Transforms*,
Vol. 1, (5.79)–(5.82), pp. 265–266, (5.105)–(5.106), p. 270.
-/

public section

open MeasureTheory Filter Set Complex Asymptotics
open scoped Real Topology ENNReal NNReal Nat

namespace SFIT.Stieltjes
/-! ### `ρ = 1`, absolute convergence (synopsis 9.1, 9.2) -/
/-- Synopsis 9.1 for `ρ = 1` under absolute convergence: if `∫_0^∞ |f(t)|/(s₀ + t) dt < ∞` for one
`s₀ > 0`, then `S f` is holomorphic on the slit plane. GAPS entry 9.1; Zayed, Theorem 8.3,
p. 178. -/
theorem differentiableOn_stieltjesTransform_one {f : ℝ → ℂ} {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hf : IntegrableOn (fun t : ℝ => f t / (s₀ + t)) (Ioi 0)) :
    DifferentiableOn ℂ (stieltjesTransform 1 f) slitPlane :=
  (DLMF.AlgebraicAnalytic.differentiableOn_stieltjesTransform hs₀ hf).congr fun _ hz =>
    stieltjesTransform_one_eq_dlmf (integrableOn_div_add_of_mem_slitPlane hs₀ hf hz)
/-- Synopsis 9.1 for `ρ = 1` under absolute convergence: on the slit plane,
`(dᵐ/dsᵐ) S f(s) = (-1)ᵐ m! ∫_0^∞ f(t)/(s + t)^{m+1} dt`. GAPS entry 9.1; Zayed, (8.10),
p. 184. -/
theorem iteratedDeriv_stieltjesTransform_one {f : ℝ → ℂ} {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hf : IntegrableOn (fun t : ℝ => f t / (s₀ + t)) (Ioi 0)) (m : ℕ) {s : ℂ}
    (hs : s ∈ slitPlane) :
    iteratedDeriv m (stieltjesTransform 1 f) s =
      (-1) ^ m * (m ! : ℂ) * ∫ t in Ioi (0 : ℝ), f t / (s + t) ^ (m + 1) := by
  have he : stieltjesTransform 1 f =ᶠ[𝓝 s] DLMF.AlgebraicAnalytic.stieltjesTransform f :=
    Filter.eventually_of_mem (isOpen_slitPlane.mem_nhds hs) fun z hz =>
      stieltjesTransform_one_eq_dlmf (integrableOn_div_add_of_mem_slitPlane hs₀ hf hz)
  rw [he.iteratedDeriv_eq, DLMF.AlgebraicAnalytic.iteratedDeriv_stieltjesTransform hs₀ hf m hs]
/-- Synopsis 9.2 for `ρ = 1` under absolute convergence: if `f` is locally integrable on
`[0, ∞)` and `∫_0^∞ |f(t)|/(1 + t) dt < ∞`, then `S f = 𝓛(𝓛 f)` for `Re s > 0`:
`S f(s) = ∫_0^∞ e^{-sx} ∫_0^∞ e^{-xt} f(t) dt dx`. GAPS entry 9.2; Debnath–Bhatta,
(9.7.1)–(9.7.2), p. 419. -/
theorem stieltjesTransform_one_eq_laplace_laplace {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0))
    (hconv : IntegrableOn (fun t : ℝ => f t / (1 + t)) (Ioi 0)) {s : ℂ} (hs : 0 < s.re) :
    stieltjesTransform 1 f s =
      ∫ x in Ioi (0 : ℝ), cexp (-s * x) * ∫ t in Ioi (0 : ℝ), cexp (-(x : ℂ) * t) * f t := by
  have hconv' : IntegrableOn (fun t : ℝ => f t / ((1 : ℝ) + t)) (Ioi 0) := by
    simpa only [ofReal_one] using hconv
  rw [stieltjesTransform_one_eq_dlmf (integrableOn_div_add_of_mem_slitPlane one_pos hconv'
      (Or.inl hs)), DLMF.AlgebraicAnalytic.stieltjesTransform_eq_laplace_laplace hf hconv hs]
  rfl
/-- Synopsis 9.1: the Dirac mass at `0` (the function `α = 𝟙_{(0, ∞)}`) has
`S_ρ δ₀(s) = s^{-ρ}`, for every `ρ` and `s`. GAPS entry 9.1; Zayed, §8.3, p. 178. -/
theorem hasStieltjesTransformMeasure_dirac_zero (ρ s : ℂ) :
    HasStieltjesTransformMeasure ρ (Measure.dirac 0) s (s ^ (-ρ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  classical
  simp only [setIntegral_dirac, mem_Icc, le_refl, hR, and_self, ↓reduceIte, ofReal_zero,
    add_zero]
/-! ### Absolute convergence and the iterated Laplace representation (synopsis 9.2)

The estimates and `integral_neg_cpow_smul_eq_iterated_laplace` are in
`SFIT.Stieltjes.LaplaceIntegral`. -/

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
/-- GAPS entry 9.1. Integration by parts on `[a, b]` for a differentiable real factor against the
indefinite integral of an interval-integrable density. The primitive vanishes at `a`.
Synopsis 9.1. -/
theorem intervalIntegral_mul_primitive {a b : ℝ} (hab : a ≤ b) {u u' g : ℝ → ℝ}
    (hu : ∀ x ∈ Icc a b, HasDerivAt u (u' x) x) (hu' : ContinuousOn u' (Icc a b))
    (hg : IntervalIntegrable g volume a b) :
    ∫ x in a..b, u x * g x =
      (u b * ∫ x in a..b, g x) - ∫ x in a..b, u' x * ∫ t in a..x, g t := by
  let G : ℝ → ℝ := fun x => ∫ t in a..x, g t
  have hG0 : G a = 0 := by simp [G]
  have ha : a ∈ uIcc a b := by rw [uIcc_of_le hab]; exact left_mem_Icc.mpr hab
  have hGac : AbsolutelyContinuousOnInterval G a b :=
    hg.absolutelyContinuousOnInterval_intervalIntegral ha
  obtain ⟨x₀, _, hmax⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_isMaxOn
    (nonempty_Icc.mpr hab) (continuous_norm.comp_continuousOn hu')
  have hle : ∀ x ∈ Icc a b, ‖u' x‖₊ ≤ ‖u' x₀‖₊ := fun x hx =>
    NNReal.coe_le_coe.mp (by simpa using hmax hx)
  have huac : AbsolutelyContinuousOnInterval u a b := by
    have hlip : LipschitzOnWith ‖u' x₀‖₊ u (Icc a b) :=
      (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun x hx => (hu x hx).hasDerivWithinAt) hle
    have hlipU : LipschitzOnWith ‖u' x₀‖₊ u (uIcc a b) := by
      simpa [uIcc_of_le hab] using hlip
    exact hlipU.absolutelyContinuousOnInterval
  have hformula := huac.integral_mul_deriv_eq_deriv_mul hGac
  have hdg : ∀ᵐ x, x ∈ uIoc a b → deriv G x = g x := by
    filter_upwards [hg.ae_hasDerivAt_integral] with x hx
    intro hxI
    exact (hx (uIoc_subset_uIcc hxI) a ha).deriv
  have hmul : ∀ᵐ x, x ∈ uIoc a b → u x * deriv G x = u x * g x := by
    filter_upwards [hdg] with x hx
    intro hxI
    rw [hx hxI]
  rw [intervalIntegral.integral_congr_ae hmul] at hformula
  have hdu : ∫ x in a..b, deriv u x * G x = ∫ x in a..b, u' x * G x :=
    intervalIntegral.integral_congr_Ioo_of_le hab fun x hx => by
      rw [(hu x (Ioo_subset_Icc_self hx)).deriv]
  rw [hdu, hG0, mul_zero, sub_zero] at hformula; simpa [G] using hformula
/-- GAPS entry 9.1. The real part of an interval integral is the integral of the real part.
Synopsis 9.1. -/
theorem intervalIntegral_re_eq {a b : ℝ} {g : ℝ → ℂ} (hg : IntervalIntegrable g volume a b) :
    (∫ t in a..b, g t).re = ∫ t in a..b, (g t).re :=
  (intervalIntegral.intervalIntegral_re hg).symm
/-- GAPS entry 9.1. The imaginary part of an interval integral is the integral of the imaginary
part. Synopsis 9.1. -/
theorem intervalIntegral_im_eq {a b : ℝ} {g : ℝ → ℂ} (hg : IntervalIntegrable g volume a b) :
    (∫ t in a..b, g t).im = ∫ t in a..b, (g t).im :=
  (intervalIntegral.intervalIntegral_im hg).symm
/-- GAPS entry 9.1. Real part of the complex integration-by-parts formula, assuming the two real
identities for `re` and `im`. Synopsis 9.1. -/
theorem intervalIntegral_mul_primitive_re_eq {a b : ℝ} (hab : a ≤ b) {u u' f : ℝ → ℂ}
    (huC : ContinuousOn u (Icc a b)) (hu' : ContinuousOn u' (Icc a b))
    (hf : IntervalIntegrable f volume a b)
    (hrr : ∫ x in a..b, (u x).re * (f x).re =
      ((u b).re * ∫ x in a..b, (f x).re) -
        ∫ x in a..b, (u' x).re * ∫ t in a..x, (f t).re)
    (hii : ∫ x in a..b, (u x).im * (f x).im =
      ((u b).im * ∫ x in a..b, (f x).im) -
        ∫ x in a..b, (u' x).im * ∫ t in a..x, (f t).im) :
    (∫ x in a..b, u x * f x).re =
      ((u b * ∫ x in a..b, f x) - ∫ x in a..b, u' x * ∫ t in a..x, f t).re := by
  have huU : ContinuousOn u (uIcc a b) := by simpa [uIcc_of_le hab] using huC
  have huf := hf.continuousOn_mul huU
  have hF : ContinuousOn (fun x => ∫ t in a..x, f t) (Icc a b) := by
    simpa [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval' hf
      (by rw [uIcc_of_le hab]; exact left_mem_Icc.mpr hab)
  have hu'F := (hu'.mul hF).intervalIntegrable_of_Icc (μ := volume) hab
  have hfre : IntervalIntegrable (fun x => (f x).re) volume a b := by
    rw [intervalIntegrable_iff] at hf ⊢; exact reCLM.integrable_comp hf
  have hfim : IntervalIntegrable (fun x => (f x).im) volume a b := by
    rw [intervalIntegrable_iff] at hf ⊢; exact imCLM.integrable_comp hf
  have hrrI := hfre.continuousOn_mul (continuous_re.comp_continuousOn huU)
  have hiiI := hfim.continuousOn_mul (continuous_im.comp_continuousOn huU)
  have hGre : ContinuousOn (fun x => ∫ t in a..x, (f t).re) (Icc a b) := by
    simpa [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval' hfre
      (by rw [uIcc_of_le hab]; exact left_mem_Icc.mpr hab)
  have hGim : ContinuousOn (fun x => ∫ t in a..x, (f t).im) (Icc a b) := by
    simpa [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval' hfim
      (by rw [uIcc_of_le hab]; exact left_mem_Icc.mpr hab)
  have hrrD :=
    ((continuous_re.comp_continuousOn hu').mul hGre).intervalIntegrable_of_Icc (μ := volume) hab
  have hiiD :=
    ((continuous_im.comp_continuousOn hu').mul hGim).intervalIntegrable_of_Icc (μ := volume) hab
  have hL := intervalIntegral.integral_sub hrrI hiiI
  have hEq : EqOn (fun x => (u' x * ∫ t in a..x, f t).re)
      (fun x => ((u' x).re * ∫ t in a..x, (f t).re) -
        (u' x).im * ∫ t in a..x, (f t).im) (uIcc a b) := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hsub : uIcc a x ⊆ uIcc a b := by
      rw [uIcc_of_le hab, uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2
    have hint := hf.mono_set hsub
    dsimp only
    rw [mul_re, intervalIntegral_re_eq hint, intervalIntegral_im_eq hint]
  have hR := (intervalIntegral.integral_congr hEq).trans (intervalIntegral.integral_sub hrrD hiiD)
  have hsplit : ∫ x in a..b, (u x * f x).re =
      (∫ x in a..b, (u x).re * (f x).re) - ∫ x in a..b, (u x).im * (f x).im := by
    rw [intervalIntegral.integral_congr fun x _ => mul_re (u x) (f x)]; exact hL
  have huF : IntervalIntegrable (fun x => u' x * ∫ t in a..x, f t) volume a b := hu'F
  rw [intervalIntegral_re_eq huf, hsplit, hrr, hii, sub_re, mul_re, intervalIntegral_re_eq hf,
    intervalIntegral_im_eq hf, intervalIntegral_re_eq huF, hR]
  ring
/-- GAPS entry 9.1. Imaginary part of the complex integration-by-parts formula, assuming the two
real cross-term identities. Synopsis 9.1. -/
theorem intervalIntegral_mul_primitive_im_eq {a b : ℝ} (hab : a ≤ b) {u u' f : ℝ → ℂ}
    (huC : ContinuousOn u (Icc a b)) (hu' : ContinuousOn u' (Icc a b))
    (hf : IntervalIntegrable f volume a b)
    (hri : ∫ x in a..b, (u x).re * (f x).im =
      ((u b).re * ∫ x in a..b, (f x).im) -
        ∫ x in a..b, (u' x).re * ∫ t in a..x, (f t).im)
    (hir : ∫ x in a..b, (u x).im * (f x).re =
      ((u b).im * ∫ x in a..b, (f x).re) -
        ∫ x in a..b, (u' x).im * ∫ t in a..x, (f t).re) :
    (∫ x in a..b, u x * f x).im =
      ((u b * ∫ x in a..b, f x) - ∫ x in a..b, u' x * ∫ t in a..x, f t).im := by
  have huU : ContinuousOn u (uIcc a b) := by simpa [uIcc_of_le hab] using huC
  have huf := hf.continuousOn_mul huU
  have hF : ContinuousOn (fun x => ∫ t in a..x, f t) (Icc a b) := by
    simpa [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval' hf
      (by rw [uIcc_of_le hab]; exact left_mem_Icc.mpr hab)
  have hu'F := (hu'.mul hF).intervalIntegrable_of_Icc (μ := volume) hab
  have hfre : IntervalIntegrable (fun x => (f x).re) volume a b := by
    rw [intervalIntegrable_iff] at hf ⊢; exact reCLM.integrable_comp hf
  have hfim : IntervalIntegrable (fun x => (f x).im) volume a b := by
    rw [intervalIntegrable_iff] at hf ⊢; exact imCLM.integrable_comp hf
  have hriI := hfim.continuousOn_mul (continuous_re.comp_continuousOn huU)
  have hirI := hfre.continuousOn_mul (continuous_im.comp_continuousOn huU)
  have hGre : ContinuousOn (fun x => ∫ t in a..x, (f t).re) (Icc a b) := by
    simpa [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval' hfre
      (by rw [uIcc_of_le hab]; exact left_mem_Icc.mpr hab)
  have hGim : ContinuousOn (fun x => ∫ t in a..x, (f t).im) (Icc a b) := by
    simpa [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval' hfim
      (by rw [uIcc_of_le hab]; exact left_mem_Icc.mpr hab)
  have hriD :=
    ((continuous_re.comp_continuousOn hu').mul hGim).intervalIntegrable_of_Icc (μ := volume) hab
  have hirD :=
    ((continuous_im.comp_continuousOn hu').mul hGre).intervalIntegrable_of_Icc (μ := volume) hab
  have hL := intervalIntegral.integral_add hriI hirI
  have hEq : EqOn (fun x => (u' x * ∫ t in a..x, f t).im)
      (fun x => ((u' x).re * ∫ t in a..x, (f t).im) +
        (u' x).im * ∫ t in a..x, (f t).re) (uIcc a b) := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hsub : uIcc a x ⊆ uIcc a b := by
      rw [uIcc_of_le hab, uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2
    have hint := hf.mono_set hsub
    dsimp only
    rw [mul_im, intervalIntegral_im_eq hint, intervalIntegral_re_eq hint]
  have hR := (intervalIntegral.integral_congr hEq).trans (intervalIntegral.integral_add hriD hirD)
  have hsplit : ∫ x in a..b, (u x * f x).im =
      (∫ x in a..b, (u x).re * (f x).im) + ∫ x in a..b, (u x).im * (f x).re := by
    rw [intervalIntegral.integral_congr fun x _ => mul_im (u x) (f x)]; exact hL
  have huF : IntervalIntegrable (fun x => u' x * ∫ t in a..x, f t) volume a b := hu'F
  rw [intervalIntegral_im_eq huf, hsplit, hri, hir, sub_im, mul_im, intervalIntegral_im_eq hf,
    intervalIntegral_re_eq hf, intervalIntegral_im_eq huF, hR]
  ring
/-- GAPS entry 9.1. Complex integration by parts on `[a, b]`: a `C¹` factor against an
interval-integrable density, with the primitive vanishing at the left endpoint. Synopsis 9.1. -/
theorem intervalIntegral_mul_primitive_complex {a b : ℝ} (hab : a ≤ b) {u u' f : ℝ → ℂ}
    (hu : ∀ x ∈ Icc a b, HasDerivAt u (u' x) x) (hu' : ContinuousOn u' (Icc a b))
    (hf : IntervalIntegrable f volume a b) :
    ∫ x in a..b, u x * f x =
      (u b * ∫ x in a..b, f x) - ∫ x in a..b, u' x * ∫ t in a..x, f t := by
  have hfre : IntervalIntegrable (fun x => (f x).re) volume a b := by
    rw [intervalIntegrable_iff] at hf ⊢; exact reCLM.integrable_comp hf
  have hfim : IntervalIntegrable (fun x => (f x).im) volume a b := by
    rw [intervalIntegrable_iff] at hf ⊢; exact imCLM.integrable_comp hf
  have hure : ∀ x ∈ Icc a b, HasDerivAt (fun y => (u y).re) (u' x).re x := by
    intro x hx
    rw [hasDerivAt_iff_tendsto_slope]
    refine ((continuous_re.tendsto (u' x)).comp (hu x hx).tendsto_slope).congr fun y => ?_
    rw [Function.comp_apply, slope_def_module, slope_def_module, smul_re, sub_re]
  have huim : ∀ x ∈ Icc a b, HasDerivAt (fun y => (u y).im) (u' x).im x := by
    intro x hx
    rw [hasDerivAt_iff_tendsto_slope]
    refine ((continuous_im.tendsto (u' x)).comp (hu x hx).tendsto_slope).congr fun y => ?_
    rw [Function.comp_apply, slope_def_module, slope_def_module, smul_im, sub_im]
  have hurec : ContinuousOn (fun x => (u' x).re) (Icc a b) := continuous_re.comp_continuousOn hu'
  have huimc : ContinuousOn (fun x => (u' x).im) (Icc a b) := continuous_im.comp_continuousOn hu'
  have hrr := intervalIntegral_mul_primitive hab hure hurec hfre
  have hii := intervalIntegral_mul_primitive hab huim huimc hfim
  have hri := intervalIntegral_mul_primitive hab hure hurec hfim
  have hir := intervalIntegral_mul_primitive hab huim huimc hfre
  have huC : ContinuousOn u (Icc a b) := fun x hx =>
    (hu x hx).continuousAt.continuousWithinAt
  apply Complex.ext
  · exact intervalIntegral_mul_primitive_re_eq hab huC hu' hf hrr hii
  · exact intervalIntegral_mul_primitive_im_eq hab huC hu' hf hri hir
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
/-- GAPS entry 9.1. On the slit plane, `z ^ c * z ^ (-c) = 1`. Synopsis 9.1. -/
theorem mul_cpow_neg_eq_one {z c : ℂ} (hz : z ∈ slitPlane) : z ^ c * z ^ (-c) = 1 := by
  rw [cpow_neg, mul_inv_cancel₀ (cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero hz)))]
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
    rw [← mul_assoc, mul_cpow_neg_eq_one
      (by simpa [add_comm] using TauCeti.ofReal_add_mem_slitPlane hs ht.1), one_mul]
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
/-- GAPS entry 9.1. Convergence of `S_ρ f` at one slit-plane point yields `∫_0^t f = o(t ^ ρ)`.
Synopsis 9.1. -/
theorem isLittleO_integral_of_hasStieltjesTransform_aux {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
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
      mul_mul_mul_comm, mul_cpow_neg_eq_one (ofReal_mem_slitPlane.mpr ht0), one_mul]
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
    have hkey := mul_cpow_neg_eq_one (c := (ρ : ℂ))
      (by simpa [add_comm] using TauCeti.ofReal_add_mem_slitPlane hs₀ ht.1)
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
/-- GAPS entry 9.1, synopsis 9.1. Kernel ratio `ρ (s - s₀) (s₀ + t)^{ρ - 1} (s + t)^{-ρ - 1}`. -/
private noncomputable abbrev kernelRatio (ρ : ℝ) (s₀ s : ℂ) (t : ℝ) : ℂ :=
  ((ρ : ℂ) * (s - s₀)) * ((s₀ + t) ^ ((ρ : ℂ) - 1) * (s + t) ^ ((-ρ : ℂ) - 1))
/-- GAPS entry 9.1, synopsis 9.1. Partial integral `β(t) = ∫_0^t (s₀ + u)^{-ρ} f(u) du`. -/
private noncomputable abbrev partialWeighted (ρ : ℝ) (s₀ : ℂ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..t, (s₀ + u) ^ (-ρ : ℂ) * f u
/-- GAPS entry 9.1, synopsis 9.1. Derivative in `s` of `kernelRatio`. -/
private noncomputable abbrev kernelRatioDeriv (ρ : ℝ) (s₀ s : ℂ) (t : ℝ) : ℂ :=
  ((ρ : ℂ) * (s₀ + t) ^ ((ρ : ℂ) - 1)) * ((s + t) ^ ((-ρ : ℂ) - 1) +
    (s - s₀) * (((-ρ : ℂ) - 1) * (s + t) ^ (((-ρ : ℂ) - 1) - 1)))
/-- GAPS entry 9.1, synopsis 9.1. Weight `(s₀ + t)^ρ (s + t)^{-ρ - 1}` for order `ρ + 1`. -/
private noncomputable abbrev succWeight (ρ : ℝ) (s₀ s : ℂ) (t : ℝ) : ℂ :=
  (s₀ + t) ^ (ρ : ℂ) * (s + t) ^ ((-ρ : ℂ) - 1)
/-- GAPS entry 9.1, synopsis 9.1. Real derivative of `succWeight`. -/
private noncomputable abbrev succWeightDeriv (ρ : ℝ) (s₀ s : ℂ) (t : ℝ) : ℂ :=
  (ρ : ℂ) * (s₀ + t) ^ ((ρ : ℂ) - 1) * (s + t) ^ ((-ρ : ℂ) - 1) +
    (s₀ + t) ^ (ρ : ℂ) * (((-ρ : ℂ) - 1) * (s + t) ^ (((-ρ : ℂ) - 1) - 1))
/-- GAPS entry 9.1, synopsis 9.1. `(-ρ) - 1 = -(ρ + 1)` as complex numbers. -/
private theorem neg_rho_sub_one_eq (ρ : ℝ) : (-ρ : ℂ) - 1 = ((-(ρ + 1) : ℝ) : ℂ) := by
  simp only [sub_eq_add_neg, ← ofReal_one, ← ofReal_neg, ← ofReal_add]; congr 1; ring
/-- GAPS entry 9.1, synopsis 9.1. `((-ρ) - 1) - 1 = -(ρ + 2)` as complex numbers. -/
private theorem neg_rho_sub_two_eq (ρ : ℝ) : ((-ρ : ℂ) - 1) - 1 = ((-(ρ + 2) : ℝ) : ℂ) := by
  simp only [sub_eq_add_neg, ← ofReal_one, ← ofReal_neg, ← ofReal_add]; congr 1; ring
/-- GAPS entry 9.1, synopsis 9.1. `S_ρ f(s) = L - ∫ kernelRatio(s, t) β(t) dt` on the slit plane. -/
private theorem stieltjesTransform_eq_sub_integral_kernel {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) {s₀ L : ℂ} (h : HasStieltjesTransform ρ f s₀ L)
    (hs₀ : s₀ ∈ slitPlane) {s : ℂ} (hs : s ∈ slitPlane) : stieltjesTransform ρ f s =
      L - ∫ t in Ioi (0 : ℝ), kernelRatio ρ s₀ s t * partialWeighted ρ s₀ f t := by
  set β : ℝ → ℂ := partialWeighted ρ s₀ f
  have hβ : Tendsto β atTop (𝓝 L) := hasStieltjesTransform_tendsto_mul h
  have hint := integrableOn_kernel_ratio_partial hρ hf hs₀ hs hβ
  have hrest := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hboundary := (tendsto_kernel_ratio (s := s) (s₀ := s₀) ρ).mul hβ
  have hL : HasStieltjesTransform ρ f s (L -
      ∫ t in Ioi (0 : ℝ), kernelRatio ρ s₀ s t * β t) := by
    rw [hasStieltjesTransform_iff]
    refine Tendsto.congr' ?_ (by simpa [one_mul] using hboundary.sub hrest)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [intervalIntegral.integral_congr fun _ _ => smul_eq_mul _ _]
    exact (intervalIntegral_kernel_ratio hf hs hs₀ hR).symm
  exact hL.stieltjesTransform_eq
/-- GAPS entry 9.1, synopsis 9.1. Complex derivative of the kernel ratio in `s`. -/
private theorem hasDerivAt_kernelRatio {s s₀ : ℂ} (hs : s ∈ slitPlane) {ρ : ℝ} {t : ℝ}
    (ht : 0 ≤ t) : HasDerivAt (fun z => kernelRatio ρ s₀ z t) (kernelRatioDeriv ρ s₀ s t) s := by
  have hsub : HasDerivAt (fun z : ℂ => z - s₀) (1 : ℂ) s := (hasDerivAt_id' s).sub_const s₀
  have hpow : HasDerivAt (fun z : ℂ => (z + t) ^ ((-ρ : ℂ) - 1))
      (((-ρ : ℂ) - 1) * (s + t) ^ (((-ρ : ℂ) - 1) - 1)) s :=
    (((hasDerivAt_id' s).add_const (t : ℂ)).cpow_const
      (by simpa [add_comm] using TauCeti.ofReal_add_mem_slitPlane hs ht)).congr_deriv (mul_one _)
  refine (((hsub.mul hpow).const_mul ((ρ : ℂ) * (s₀ + t) ^ ((ρ : ℂ) - 1))).congr_deriv
      (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun z => by
    simp only [Pi.mul_apply]; ring)
/-- GAPS entry 9.1, synopsis 9.1. `kernelRatioDeriv = -ρ · succWeightDeriv`. -/
private theorem kernelRatioDeriv_eq_neg_mul_succWeightDeriv {ρ : ℝ} {s s₀ : ℂ}
    (hs : s ∈ slitPlane) (hs₀ : s₀ ∈ slitPlane) {t : ℝ} (ht : 0 ≤ t) :
    kernelRatioDeriv ρ s₀ s t = (-ρ : ℂ) * succWeightDeriv ρ s₀ s t := by
  set A : ℂ := s₀ + ↑t with hAe; set B : ℂ := s + ↑t with hBe
  have hA : A ≠ 0 := slitPlane_ne_zero
    (by simpa [hAe, add_comm] using TauCeti.ofReal_add_mem_slitPlane hs₀ ht)
  have hB : B ≠ 0 := slitPlane_ne_zero
    (by simpa [hBe, add_comm] using TauCeti.ofReal_add_mem_slitPlane hs ht)
  have hBA : s - s₀ = B - A := by simp only [hAe, hBe]; ring
  have hBα : B ^ (1 : ℂ) * B ^ (((-ρ : ℂ) - 1) - 1) = B ^ ((-ρ : ℂ) - 1) := by
    rw [← cpow_add (1 : ℂ) (((-ρ : ℂ) - 1) - 1) hB]; congr 1; ring
  have hAρ : A ^ ((ρ : ℂ) - 1) * A ^ (1 : ℂ) = A ^ (ρ : ℂ) := by
    rw [← cpow_add ((ρ : ℂ) - 1) (1 : ℂ) hA]; congr 1; ring
  rw [cpow_one] at hBα hAρ
  simp only [kernelRatioDeriv, succWeightDeriv, ← hAe, ← hBe, hBA, ← hBα, ← hAρ]; ring
/-- GAPS entry 9.1, synopsis 9.1. A convergent partial-integral path is bounded on `[0, ∞)`. -/
private theorem exists_norm_le_partialWeighted {ρ : ℝ} {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) {s₀ : ℂ} (hs₀ : s₀ ∈ slitPlane) {L : ℂ}
    (hL : Tendsto (partialWeighted ρ s₀ f) atTop (𝓝 L)) :
    ∃ M, 0 ≤ M ∧ ∀ t, 0 ≤ t → ‖partialWeighted ρ s₀ f t‖ ≤ M := by
  have hcont : ContinuousOn (partialWeighted ρ s₀ f) (Ici 0) := continuousOn_integral_Ici
    (hf.continuousOn_mul (continuousOn_add_ofReal_cpow (c := (-ρ : ℂ)) hs₀) isLocallyClosed_Ici)
  obtain ⟨A, hA⟩ := eventually_atTop.mp (hL.eventually
    (Metric.ball_mem_nhds L (zero_lt_one : (0 : ℝ) < 1)))
  obtain ⟨M0, hM0⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) (max A 0))).exists_bound_of_continuousOn
      (hcont.mono Icc_subset_Ici_self)
  refine ⟨max M0 (‖L‖ + 1), le_trans (by positivity) (le_max_right _ _), fun t ht => ?_⟩
  by_cases htT : t ≤ max A 0
  · exact (hM0 t ⟨ht, htT⟩).trans (le_max_left _ _)
  · have hdist : ‖partialWeighted ρ s₀ f t - L‖ < 1 := by
      rw [← dist_eq_norm]; exact hA t ((le_max_left A 0).trans (le_of_lt (not_le.mp htT)))
    have hnorm : ‖partialWeighted ρ s₀ f t‖ ≤ ‖partialWeighted ρ s₀ f t - L‖ + ‖L‖ := by
      simpa [sub_add_cancel] using norm_add_le (partialWeighted ρ s₀ f t - L) L
    exact (hnorm.trans (by linarith [hdist])).trans (le_max_right _ _)
/-- GAPS entry 9.1, synopsis 9.1. On a ball in the slit plane, `‖(z + t)^γ‖ ≤ c^γ (1 + t)^γ`. -/
private theorem norm_add_cpow_le_ball {s : ℂ} {γ : ℝ} (hγ : γ ≤ 0) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ w ∈ Metric.ball s c, ∀ x : ℝ≥0, c * (1 + (x : ℝ)) ≤ ‖w + (x : ℝ)‖) {ε : ℝ}
    (hε : ε ≤ c) {z : ℂ} (hz : z ∈ Metric.ball s ε) {t : ℝ} (ht : 0 ≤ t) :
    ‖(z + t) ^ (γ : ℂ)‖ ≤ c ^ γ * (1 + t) ^ γ := by
  have hzc : z ∈ Metric.ball s c := Metric.ball_subset_ball hε hz
  have hle : c * (1 + t) ≤ ‖z + (t : ℂ)‖ := by exact hlow z hzc ⟨t, ht⟩
  rw [norm_cpow_real]
  exact (Real.rpow_le_rpow_of_nonpos (mul_pos hc (by positivity)) hle hγ).trans_eq
    (Real.mul_rpow hc.le (by positivity))
/-- GAPS entry 9.1, synopsis 9.1. Pointwise `(1 + t)^{-2}` bound for `kernelRatioDeriv * β`. -/
private theorem norm_kernelRatioDeriv_mul_le {ρ : ℝ} (hρ : 0 < ρ) {s₀ z : ℂ} {t : ℝ}
    (ht : 0 ≤ t) {K0 K1 K2 M B : ℝ} (hK0 : 0 ≤ K0) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hB : 0 ≤ B)
    (h0 : ‖(s₀ + t) ^ ((ρ : ℂ) - 1)‖ ≤ K0 * (1 + t) ^ (ρ - 1))
    (h1 : ‖(z + t) ^ ((-ρ : ℂ) - 1)‖ ≤ K1 * (1 + t) ^ (-(ρ + 1)))
    (h2 : ‖(z + t) ^ (((-ρ : ℂ) - 1) - 1)‖ ≤ K2 * (1 + t) ^ (-(ρ + 2)))
    (hz : ‖z - s₀‖ ≤ B) {β : ℂ} (hβ : ‖β‖ ≤ M) : ‖kernelRatioDeriv ρ s₀ z t * β‖ ≤
      ρ * K0 * M * (K1 + B * (ρ + 1) * K2) * (1 + t) ^ (-2 : ℝ) := by
  have hαn : ‖(-ρ : ℂ) - 1‖ = ρ + 1 := by rw [neg_rho_sub_one_eq, Complex.norm_real,
    Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith : 0 < ρ + 1)]
  set a : ℝ := (1 + t) ^ (-(ρ + 1))
  have h2' : ‖(z + t) ^ (((-ρ : ℂ) - 1) - 1)‖ ≤ K2 * a := h2.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith [ht]) (by linarith))
      hK2)
  have hterm : ‖(z - s₀) * (((-ρ : ℂ) - 1) * (z + t) ^ (((-ρ : ℂ) - 1) - 1))‖ ≤
      B * (ρ + 1) * K2 * a := by
    rw [norm_mul, norm_mul, hαn]
    refine (mul_le_mul_of_nonneg_right hz (by positivity)).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2' (by positivity))
      (by positivity)).trans_eq (by ring)
  have hsum : ‖(z + t) ^ ((-ρ : ℂ) - 1) + (z - s₀) * (((-ρ : ℂ) - 1) *
      (z + t) ^ (((-ρ : ℂ) - 1) - 1))‖ ≤ (K1 + B * (ρ + 1) * K2) * a :=
    (norm_add_le _ _).trans ((add_le_add h1 hterm).trans_eq (by dsimp only [a]; ring))
  have hp : ‖(ρ : ℂ) * (s₀ + t) ^ ((ρ : ℂ) - 1)‖ ≤ ρ * K0 * (1 + t) ^ (ρ - 1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ.le]
    exact (mul_le_mul_of_nonneg_left h0 hρ.le).trans_eq (by ring)
  have hpow : (1 + t) ^ (ρ - 1) * a = (1 + t) ^ (-2 : ℝ) := by
    rw [← Real.rpow_add (by linarith [ht] : (0 : ℝ) < 1 + t)]; exact congrArg _ (by ring)
  rw [kernelRatioDeriv, norm_mul, norm_mul]
  calc ‖(ρ : ℂ) * (s₀ + t) ^ ((ρ : ℂ) - 1)‖ * ‖(z + t) ^ ((-ρ : ℂ) - 1) + (z - s₀) *
        (((-ρ : ℂ) - 1) * (z + t) ^ (((-ρ : ℂ) - 1) - 1))‖ * ‖β‖
      ≤ (ρ * K0 * (1 + t) ^ (ρ - 1)) * ((K1 + B * (ρ + 1) * K2) * a) * M :=
        mul_le_mul (mul_le_mul hp hsum (norm_nonneg _) (by positivity)) hβ (norm_nonneg _)
          (by positivity)
    _ = ρ * K0 * M * (K1 + B * (ρ + 1) * K2) * ((1 + t) ^ (ρ - 1) * a) := by ring
    _ = ρ * K0 * M * (K1 + B * (ρ + 1) * K2) * (1 + t) ^ (-2 : ℝ) := by rw [hpow]
/-- GAPS entry 9.1, synopsis 9.1. A local `(1 + t)^{-2}` dominant for `kernelRatioDeriv * β`. -/
private theorem exists_kernelRatioDeriv_bound {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) {s₀ L s : ℂ} (h : HasStieltjesTransform ρ f s₀ L)
    (hs₀ : s₀ ∈ slitPlane) (hs : s ∈ slitPlane) :
    ∃ ε > 0, ∃ C : ℝ, 0 ≤ C ∧ Metric.ball s ε ⊆ slitPlane ∧
      IntegrableOn (fun t : ℝ => C * (1 + t) ^ (-2 : ℝ)) (Ioi 0) ∧
      ∀ z ∈ Metric.ball s ε, ∀ t, 0 < t →
        ‖kernelRatioDeriv ρ s₀ z t * partialWeighted ρ s₀ f t‖ ≤ C * (1 + t) ^ (-2 : ℝ) := by
  obtain ⟨c, hc, hlow⟩ := TauCeti.exists_pos_forall_mem_ball_mul_one_add_le_norm_add hs
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (isOpen_slitPlane.mem_nhds hs)
  obtain ⟨K0, hK0, hle0⟩ := exists_norm_add_cpow_le_rpow hs₀ (ρ - 1)
  obtain ⟨M, hM, hβ⟩ := exists_norm_le_partialWeighted hf hs₀ (hasStieltjesTransform_tendsto_mul h)
  let ε : ℝ := min c r; let K1 : ℝ := c ^ (-(ρ + 1)); let K2 : ℝ := c ^ (-(ρ + 2))
  let B : ℝ := ε + ‖s - s₀‖; let C : ℝ := ρ * K0 * M * (K1 + B * (ρ + 1) * K2)
  have hε : 0 < ε := lt_min hc hr; have hC : 0 ≤ C := by simp only [C, K1, K2]; positivity
  have hbase : IntegrableOn (fun t : ℝ => (1 + t) ^ (-2 : ℝ)) (Ioi 0) := by
    simpa [add_comm] using integrableOn_add_rpow_Ioi_of_lt (a := -2) (m := 1) (c := 0)
      (by norm_num) (by norm_num)
  refine ⟨ε, hε, C, hC, (Metric.ball_subset_ball (min_le_right c r)).trans hsub, ?_,
      fun z hz t ht => ?_⟩
  · unfold IntegrableOn; exact hbase.integrable.const_mul C
  · have ht0 : 0 ≤ t := ht.le
    have h0 := hle0 t ht0; rw [ofReal_sub, ofReal_one] at h0
    have h1 := norm_add_cpow_le_ball (γ := -(ρ + 1)) (by linarith) hc hlow (min_le_left c r) hz ht0
    have h2 := norm_add_cpow_le_ball (γ := -(ρ + 2)) (by linarith) hc hlow (min_le_left c r) hz ht0
    rw [← neg_rho_sub_one_eq] at h1; rw [← neg_rho_sub_two_eq] at h2
    have hBz : ‖z - s₀‖ ≤ B := by
      have htri := norm_add_le (z - s) (s - s₀); rw [sub_add_sub_cancel] at htri
      exact htri.trans (add_le_add_left
        (le_of_lt (by simpa [dist_eq_norm] using Metric.mem_ball.mp hz)) _)
    exact norm_kernelRatioDeriv_mul_le hρ ht0 hK0 (Real.rpow_nonneg hc.le _)
      (Real.rpow_nonneg hc.le _) (add_nonneg hε.le (norm_nonneg _)) h0 h1 h2 hBz (hβ t ht0)
/-- GAPS entry 9.1, synopsis 9.1. Differentiate `∫ kernelRatio(z, t) β(t) dt` in the slit plane. -/
private theorem integral_kernelRatio_hasDerivAt {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) {s₀ L s : ℂ} (h : HasStieltjesTransform ρ f s₀ L)
    (hs₀ : s₀ ∈ slitPlane) (hs : s ∈ slitPlane) :
    IntegrableOn (fun t => kernelRatioDeriv ρ s₀ s t * partialWeighted ρ s₀ f t) (Ioi 0) ∧
      HasDerivAt (fun z => ∫ t in Ioi (0 : ℝ), kernelRatio ρ s₀ z t * partialWeighted ρ s₀ f t)
        (∫ t in Ioi (0 : ℝ), kernelRatioDeriv ρ s₀ s t * partialWeighted ρ s₀ f t) s := by
  obtain ⟨ε, hε, C, _, hball, hintC, hle⟩ := exists_kernelRatioDeriv_bound hρ hf h hs₀ hs
  have hβc : ContinuousOn (partialWeighted ρ s₀ f) (Ici 0) := continuousOn_integral_Ici
    (hf.continuousOn_mul (continuousOn_add_ofReal_cpow (c := (-ρ : ℂ)) hs₀) isLocallyClosed_Ici)
  have hK {z : ℂ} (hz : z ∈ slitPlane) : ContinuousOn (fun t =>
      kernelRatio ρ s₀ z t * partialWeighted ρ s₀ f t) (Ioi 0) :=
    (((continuousOn_const.mul ((continuousOn_add_ofReal_cpow (c := (ρ : ℂ) - 1) hs₀).mul
      (continuousOn_add_ofReal_cpow (c := (-ρ : ℂ) - 1) hz))).mul hβc).mono Ioi_subset_Ici_self)
  have hKd {z : ℂ} (hz : z ∈ slitPlane) : ContinuousOn (fun t =>
      kernelRatioDeriv ρ s₀ z t * partialWeighted ρ s₀ f t) (Ioi 0) :=
    ((((continuousOn_const.mul (continuousOn_add_ofReal_cpow (c := (ρ : ℂ) - 1) hs₀)).mul
      ((continuousOn_add_ofReal_cpow (c := (-ρ : ℂ) - 1) hz).add
        ((continuousOn_const.sub continuousOn_const).mul (continuousOn_const.mul
          (continuousOn_add_ofReal_cpow (c := ((-ρ : ℂ) - 1) - 1) hz))))).mul hβc).mono
      Ioi_subset_Ici_self)
  have hmeas : ∀ᶠ z in 𝓝 s, AEStronglyMeasurable (fun t => kernelRatio ρ s₀ z t *
      partialWeighted ρ s₀ f t) (volume.restrict (Ioi 0)) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hs] with z hz
    exact (hK hz).aestronglyMeasurable measurableSet_Ioi
  have hint0 : Integrable (fun t => kernelRatio ρ s₀ s t * partialWeighted ρ s₀ f t)
      (volume.restrict (Ioi 0)) := (integrableOn_kernel_ratio_partial hρ hf hs₀ hs
      (hasStieltjesTransform_tendsto_mul h)).integrable
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s hε)
    hmeas hint0 ((hKd hs).aestronglyMeasurable measurableSet_Ioi)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      intro z hz; exact hle z hz t ht)
    (by unfold IntegrableOn at hintC; exact hintC)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      intro z hz
      exact (hasDerivAt_kernelRatio (hball hz) ht.le).mul_const (partialWeighted ρ s₀ f t))
  refine ⟨?_, hmain.2⟩; unfold IntegrableOn; exact hmain.1
/-- GAPS entry 9.1, synopsis 9.1. Integration by parts for the order-`ρ + 1` kernel on `[0, R]`. -/
private theorem intervalIntegral_succWeight {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ici 0))
    {s s₀ : ℂ} (hs : s ∈ slitPlane) (hs₀ : s₀ ∈ slitPlane) {ρ : ℝ} {R : ℝ} (hR : 0 ≤ R) :
    ∫ t in (0 : ℝ)..R, (s + t) ^ ((-ρ : ℂ) - 1) * f t =
      succWeight ρ s₀ s R * partialWeighted ρ s₀ f R -
        ∫ t in (0 : ℝ)..R, succWeightDeriv ρ s₀ s t * partialWeighted ρ s₀ f t := by
  have hintφ : IntervalIntegrable (fun t => (s₀ + t) ^ (-ρ : ℂ) * f t) volume 0 R := by
    have hker : ContinuousOn (fun t : ℝ => (s₀ + t) ^ (-ρ : ℂ)) (uIcc 0 R) := by
      simpa [uIcc_of_le hR] using (continuousOn_add_ofReal_cpow (c := (-ρ : ℂ)) hs₀).mono
        (Icc_subset_Ici_self : Icc (0 : ℝ) R ⊆ Ici 0)
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hR).mpr
      (hf.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc)).continuousOn_mul hker
  have hu (x) (hx : x ∈ Icc (0 : ℝ) R) : HasDerivAt (succWeight ρ s₀ s)
      (succWeightDeriv ρ s₀ s x) x :=
    (hasDerivAt_add_ofReal_cpow (c := (ρ : ℂ))
      (by simpa [add_comm] using TauCeti.ofReal_add_mem_slitPlane hs₀ hx.1)).mul
      (hasDerivAt_add_ofReal_cpow (c := (-ρ : ℂ) - 1)
        (by simpa [add_comm] using TauCeti.ofReal_add_mem_slitPlane hs hx.1))
  have hu' : ContinuousOn (succWeightDeriv ρ s₀ s) (Icc (0 : ℝ) R) :=
    (((continuousOn_const.mul (continuousOn_add_ofReal_cpow (c := (ρ : ℂ) - 1) hs₀)).mul
      (continuousOn_add_ofReal_cpow (c := (-ρ : ℂ) - 1) hs)).add
      ((continuousOn_add_ofReal_cpow (c := (ρ : ℂ)) hs₀).mul (continuousOn_const.mul
        (continuousOn_add_ofReal_cpow (c := ((-ρ : ℂ) - 1) - 1) hs)))).mono Icc_subset_Ici_self
  have hparts := intervalIntegral_mul_primitive_complex hR hu hu' hintφ
  have hEq : EqOn (fun t => succWeight ρ s₀ s t * ((s₀ + t) ^ (-ρ : ℂ) * f t))
      (fun t => (s + t) ^ ((-ρ : ℂ) - 1) * f t) (uIcc 0 R) := by
    intro t ht; rw [uIcc_of_le hR] at ht
    have hkey := mul_cpow_neg_eq_one (c := (ρ : ℂ))
      (by simpa [add_comm] using TauCeti.ofReal_add_mem_slitPlane hs₀ ht.1)
    calc succWeight ρ s₀ s t * ((s₀ + t) ^ (-ρ : ℂ) * f t) =
        (s₀ + t) ^ (ρ : ℂ) * (s₀ + t) ^ (-ρ : ℂ) * ((s + t) ^ ((-ρ : ℂ) - 1) * f t) := by
          simp only [succWeight]; ring
      _ = (s + t) ^ ((-ρ : ℂ) - 1) * f t := by rw [hkey, one_mul]
  rw [intervalIntegral.integral_congr hEq] at hparts; exact hparts
/-- GAPS entry 9.1, synopsis 9.1. Convergence of `S_{ρ+1}` and the value `ρ⁻¹ ∫ ∂K β`. -/
private theorem hasStieltjesTransform_succ_eq_integral {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) {s₀ L s : ℂ} (h : HasStieltjesTransform ρ f s₀ L)
    (hs₀ : s₀ ∈ slitPlane) (hs : s ∈ slitPlane)
    (hint : IntegrableOn (fun t => kernelRatioDeriv ρ s₀ s t * partialWeighted ρ s₀ f t) (Ioi 0)) :
    HasStieltjesTransform (ρ + 1) f s ((ρ : ℂ)⁻¹ *
      ∫ t in Ioi (0 : ℝ), kernelRatioDeriv ρ s₀ s t * partialWeighted ρ s₀ f t) := by
  set β : ℝ → ℂ := partialWeighted ρ s₀ f
  have hβ : Tendsto β atTop (𝓝 L) := hasStieltjesTransform_tendsto_mul h
  have hbd : Tendsto (fun t => succWeight ρ s₀ s t * β t) atTop (𝓝 0) := by
    have hpow : (fun t => succWeight ρ s₀ s t) =O[atTop] fun t : ℝ => t ^ (-1 : ℝ) := by
      refine ((isBigO_add_cpow_rpow hs₀ hρ.le).mul ((isBigO_add_cpow_of_neg
        (by linarith : -(ρ + 1) < 0) hs).congr_left (fun t => congrArg (fun e => (s + t) ^ e)
          (neg_rho_sub_one_eq ρ).symm))).trans_eventuallyEq ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [← Real.rpow_add ht]; exact congrArg (fun e => t ^ e) (by ring)
    exact ((hpow.mul (hβ.isBigO_one ℝ)).congr_right fun _ => mul_one _).trans_tendsto
      (tendsto_rpow_neg_atTop zero_lt_one)
  have hρ0 : (-ρ : ℂ) ≠ 0 := neg_ne_zero.mpr (ofReal_ne_zero.mpr hρ.ne')
  have hEq : EqOn (fun t => succWeightDeriv ρ s₀ s t * β t)
      (fun t => (-ρ : ℂ)⁻¹ * (kernelRatioDeriv ρ s₀ s t * β t)) (Ioi 0) := by
    intro t ht; dsimp only; rw [kernelRatioDeriv_eq_neg_mul_succWeightDeriv hs hs₀ ht.le,
      ← mul_assoc, ← mul_assoc ((-ρ : ℂ)⁻¹) (-ρ : ℂ), inv_mul_cancel₀ hρ0, one_mul]
  have hintU : IntegrableOn (fun t => succWeightDeriv ρ s₀ s t * β t) (Ioi 0) :=
    IntegrableOn.congr_fun (Integrable.const_mul hint.integrable ((-ρ : ℂ)⁻¹)) hEq.symm
      measurableSet_Ioi
  have hrest := intervalIntegral_tendsto_integral_Ioi 0 hintU tendsto_id
  have hintI : ∫ t in Ioi (0 : ℝ), succWeightDeriv ρ s₀ s t * β t =
      (-ρ : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), kernelRatioDeriv ρ s₀ s t * β t := by
    rw [setIntegral_congr_fun measurableSet_Ioi hEq, integral_const_mul]
  have hval : (0 : ℂ) - ∫ t in Ioi (0 : ℝ), succWeightDeriv ρ s₀ s t * β t =
      (ρ : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), kernelRatioDeriv ρ s₀ s t * β t := by
    rw [hintI, zero_sub, inv_neg, neg_mul, neg_neg]
  have hexp : -(↑ρ + 1) = (-ρ : ℂ) - 1 := by
    rw [neg_rho_sub_one_eq, ofReal_neg, ofReal_add, ofReal_one]
  rw [hasStieltjesTransform_iff]; refine Tendsto.congr' ?_ (hval ▸ hbd.sub hrest)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  symm; rw [intervalIntegral.integral_congr fun _ _ => by rw [smul_eq_mul, hexp]]
  exact intervalIntegral_succWeight hf hs hs₀ hR
/-- GAPS entry 9.1, synopsis 9.1. On the slit plane, `deriv (S_ρ f) s = -ρ · S_{ρ+1} f(s)`. -/
theorem hasDerivAt_stieltjesTransform {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) {s₀ : ℂ} {L : ℂ}
    (h : HasStieltjesTransform ρ f s₀ L) (hs₀ : s₀ ∈ slitPlane) {s : ℂ} (hs : s ∈ slitPlane) :
    HasDerivAt (stieltjesTransform ρ f) (-(ρ : ℂ) * stieltjesTransform (ρ + 1) f s) s := by
  have hrepr : stieltjesTransform ρ f =ᶠ[𝓝 s] fun z => L -
      ∫ t in Ioi (0 : ℝ), kernelRatio ρ s₀ z t * partialWeighted ρ s₀ f t := by
    filter_upwards [isOpen_slitPlane.mem_nhds hs] with z hz
    exact stieltjesTransform_eq_sub_integral_kernel hρ hf h hs₀ hz
  obtain ⟨hint, hder⟩ := integral_kernelRatio_hasDerivAt hρ hf h hs₀ hs
  refine ((((hasDerivAt_const s L).sub hder).congr_deriv (zero_sub _)).congr_of_eventuallyEq
      hrepr).congr_deriv ?_
  rw [(hasStieltjesTransform_succ_eq_integral hρ hf h hs₀ hs hint).stieltjesTransform_eq,
    ← mul_assoc, neg_mul, mul_inv_cancel₀ (ofReal_ne_zero.mpr hρ.ne'), neg_one_mul]
/-- GAPS entry 9.1, synopsis 9.1. `S_ρ` convergent implies `HasStieltjesTransform` of `S_{ρ+1}`. -/
private theorem hasStieltjesTransform_succ {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) {s₀ L s : ℂ} (h : HasStieltjesTransform ρ f s₀ L)
    (hs₀ : s₀ ∈ slitPlane) (hs : s ∈ slitPlane) :
    HasStieltjesTransform (ρ + 1) f s (stieltjesTransform (ρ + 1) f s) :=
  hasStieltjesTransform_stieltjesTransform ⟨_, hasStieltjesTransform_succ_eq_integral hρ hf h hs₀ hs
    (integral_kernelRatio_hasDerivAt hρ hf h hs₀ hs).1⟩
set_option maxHeartbeats 1000000 in
/-- GAPS entry 9.1, synopsis 9.1. Convergence of `S_ρ` yields convergence of `S_{ρ + k}`. -/
private theorem exists_hasStieltjesTransform_add_nat {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) {s₀ L : ℂ} (h : HasStieltjesTransform ρ f s₀ L)
    (hs₀ : s₀ ∈ slitPlane) (k : ℕ) {s : ℂ} (hs : s ∈ slitPlane) :
    ∃ L', HasStieltjesTransform (↑(ρ + (k : ℝ))) f s L' := by
  induction k generalizing s with
  | zero => simpa [add_zero] using HasStieltjesTransform.exists_of_mem_slitPlane hρ hf h hs₀ hs
  | succ k ih =>
    obtain ⟨_, h0⟩ := ih (s := s₀) hs₀
    have hL := hasStieltjesTransform_succ (ρ := ρ + (k : ℝ))
      (add_pos_of_pos_of_nonneg hρ (Nat.cast_nonneg k)) hf h0 hs₀ hs
    rw [← ofReal_one, ← ofReal_add, add_assoc, ← Nat.cast_succ] at hL; exact ⟨_, hL⟩
/-- Synopsis 9.1: under the hypotheses of `HasStieltjesTransform.exists_of_mem_slitPlane`,
`S_ρ f` is holomorphic on the slit plane. GAPS entry 9.1; Zayed, Theorem 8.3, p. 178. -/
theorem differentiableOn_stieltjesTransform {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) {s₀ : ℂ} {L : ℂ}
    (h : HasStieltjesTransform ρ f s₀ L) (hs₀ : s₀ ∈ slitPlane) :
    DifferentiableOn ℂ (stieltjesTransform ρ f) slitPlane := fun s hs =>
    (hasDerivAt_stieltjesTransform (s := s) hρ hf h hs₀ hs).differentiableAt.differentiableWithinAt
set_option maxHeartbeats 1000000 in
/-- Synopsis 9.1: under the hypotheses of `HasStieltjesTransform.exists_of_mem_slitPlane`,
`(dᵏ/dsᵏ) S_ρ f = (-1)ᵏ (ρ)ₖ S_{ρ+k} f` on the slit plane. GAPS entry 9.1; Zayed, (8.10), p. 184. -/
theorem iteratedDeriv_stieltjesTransform {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) {s₀ : ℂ} {L : ℂ}
    (h : HasStieltjesTransform ρ f s₀ L) (hs₀ : s₀ ∈ slitPlane) (k : ℕ) {s : ℂ}
    (hs : s ∈ slitPlane) :
    iteratedDeriv k (stieltjesTransform ρ f) s =
      ((-1) ^ k * (ascPochhammer ℂ k).eval (ρ : ℂ)) * stieltjesTransform (ρ + k) f s := by
  induction k generalizing s with
  | zero =>
    simp [iteratedDeriv_zero, ascPochhammer_zero, Polynomial.eval_one, pow_zero, one_mul, add_zero]
  | succ k ih =>
    obtain ⟨_, hLk⟩ := exists_hasStieltjesTransform_add_nat hρ hf h hs₀ k hs₀
    have hd := hasDerivAt_stieltjesTransform (ρ := ρ + (k : ℝ)) (by positivity) hf hLk hs₀ hs
    have hcoe : ((ρ + (k : ℝ) : ℝ) : ℂ) = (ρ : ℂ) + (k : ℂ) := by rw [ofReal_add, ofReal_natCast]
    rw [hcoe] at hd
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv k (stieltjesTransform ρ f) =ᶠ[𝓝 s] fun z =>
        ((-1) ^ k * (ascPochhammer ℂ k).eval (ρ : ℂ)) * stieltjesTransform (ρ + k) f z :=
      eventually_of_mem (isOpen_slitPlane.mem_nhds hs) fun z hz => ih (s := z) hz
    rw [he.deriv_eq, (hd.const_mul ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (ρ : ℂ))).deriv]
    rw [add_assoc, ← Nat.cast_succ, ascPochhammer_succ_eval, pow_succ]; ring
/-- Synopsis 9.1: if `S_ρ f(s₀)` converges (improperly) at some `s₀` in the slit plane, then
`∫_0^t f = o(t^ρ)` as `t → ∞`. GAPS entry 9.1; Zayed, Theorem 8.1, p. 177. -/
theorem isLittleO_integral_of_hasStieltjesTransform {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) {s₀ : ℂ} {L : ℂ}
    (h : HasStieltjesTransform ρ f s₀ L) (hs₀ : s₀ ∈ slitPlane) :
    (fun t => ∫ u in (0 : ℝ)..t, f u) =o[atTop] fun t : ℝ => t ^ ρ :=
  isLittleO_integral_of_hasStieltjesTransform_aux hρ hf h hs₀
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
/-- Synopsis 9.1: for a positive measure `μ` on `[0, ∞)` with `0` a point of increase
(`μ [0, ε] > 0` for every `ε > 0`) and convergent transform, `s = 0` is a singular point of
`S_ρ μ`: there is no holomorphic function on a disc around `0` that agrees with `S_ρ μ` on the
right half of the disc. GAPS entry 9.1; Zayed, §8.3, p. 178. -/
theorem not_exists_differentiableOn_ball_eq_stieltjesTransformMeasure {ρ : ℝ} (hρ : 0 < ρ)
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] (hμ : μ (Iio 0) = 0)
    (hinc : ∀ ε > (0 : ℝ), 0 < μ (Icc 0 ε))
    (hconv : ∀ s : ℝ, 0 < s → ∃ L, HasStieltjesTransformMeasure ρ μ s L) :
    ¬ ∃ r > (0 : ℝ), ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 0 r) ∧
      ∀ s ∈ Metric.ball (0 : ℂ) r, 0 < s.re → g s = stieltjesTransformMeasure ρ μ s := by
  sorry
/-- Synopsis 9.2 (iterated Laplace representation, corrected hypothesis): if `ρ > 0`, `f` is
locally integrable on `[0, ∞)` and `f(t) = O(t^a)` as `t → ∞` with `a < ρ - 1`, then for
`Re s > 0`, `S_ρ f(s) = Γ(ρ)⁻¹ ∫_0^∞ x^{ρ-1} e^{-sx} 𝓛f(x) dx`. (With only `a < ρ` the
statement fails: `ρ = 1`, `f = 1`.) GAPS entry 9.2; Zayed, (8.4), pp. 180–181. -/
theorem stieltjesTransform_eq_integral_laplace {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) {a : ℝ} (ha : a < ρ - 1)
    (hO : f =O[atTop] fun t => t ^ a) {s : ℂ} (hs : 0 < s.re) :
    stieltjesTransform ρ f s = (Complex.Gamma ρ)⁻¹ *
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((ρ : ℂ) - 1) * cexp (-s * x) *
        ∫ t in Ioi (0 : ℝ), cexp (-(x * t : ℂ)) * f t := by
  rw [stieltjesTransform_eq_integral (integrableOn_neg_cpow_smul_of_isBigO hρ hf ha hO hs)]
  exact integral_neg_cpow_smul_eq_iterated_laplace hρ hf ha hO hs
/-- Synopsis 9.2 (measure form): if `S_ρ μ(s)` converges for `s > 0`, then for `Re s > 0`,
`S_ρ μ(s) = ∫_0^∞ x^{ρ-1} g(x) e^{-sx} dx` with `g(x) = Γ(ρ)⁻¹ ∫ e^{-xt} dμ(t)`. GAPS entry
9.2; Zayed, Theorem 8.4, p. 181. -/
theorem stieltjesTransformMeasure_eq_integral_laplace {ρ : ℝ} (hρ : 0 < ρ) {μ : Measure ℝ}
    [IsLocallyFiniteMeasure μ] (hμ : μ (Iio 0) = 0)
    (hconv : ∀ s : ℝ, 0 < s → ∃ L, HasStieltjesTransformMeasure ρ μ s L) {s : ℂ}
    (hs : 0 < s.re) :
    stieltjesTransformMeasure ρ μ s = (Complex.Gamma ρ)⁻¹ *
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((ρ : ℂ) - 1) * cexp (-s * x) *
        ∫ t, cexp (-(x * t : ℂ)) ∂μ := by
  sorry
/-! ### Relations with the Hilbert and Mellin transforms (synopsis 9.3) -/
/-- Synopsis 9.3(a): if `f` vanishes on `(-∞, 0)`, `x > 0` and `∫_0^∞ |f(t)|/(x + t) dt < ∞`,
then the principal value `Hf(-x)` exists (the truncation is eventually inactive) and
`Hf(-x) = -π⁻¹ S f(x)`. The source assumes only convergence of `S f(x)`; with the Bochner
truncations of `SFIT.Hilbert.hilbertTruncated` absolute convergence is needed. GAPS entry 9.3;
King, *Hilbert Transforms*, Vol. 1, (5.79)–(5.82), pp. 265–266. -/
theorem hasHilbertTransformAt_neg_of_integrableOn {f : ℝ → ℂ} (h0 : ∀ t < 0, f t = 0) {x : ℝ}
    (hx : 0 < x) (hf : IntegrableOn (fun t : ℝ => f t / (x + t)) (Ioi 0)) :
    SFIT.Hilbert.HasHilbertTransformAt f (-(π : ℂ)⁻¹ * stieltjesTransform 1 f x) (-x) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hx] with ε ⟨hε, hεx⟩
  rw [SFIT.Hilbert.hilbertTruncated, stieltjesTransform_one_eq_dlmf hf,
    DLMF.AlgebraicAnalytic.stieltjesTransform_def,
    ← integral_indicator (SFIT.Hilbert.measurableSet_lt_abs_sub ε (-x))]
  have he : ∫ y, {y : ℝ | ε < |-x - y|}.indicator (fun y => (-x - y)⁻¹ • f y) y =
      -∫ t in Ioi (0 : ℝ), f t / (x + t) := by
    rw [← integral_neg, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume 0] with y hy
    rcases lt_or_gt_of_ne hy with hy | hy
    · simp [Set.indicator, h0 y hy, hy.not_gt]
    · have hS : ε < |-x - y| := by
        rw [abs_of_neg (by linarith)]; linarith
      have hxy : (x : ℂ) + y ≠ 0 := by
        rw [← ofReal_add]; exact ofReal_ne_zero.2 (by linarith)
      have hxy' : -(x : ℂ) - y ≠ 0 := by
        rw [← neg_add']; exact neg_ne_zero.2 hxy
      rw [Set.indicator_of_mem (show y ∈ {y : ℝ | ε < |-x - y|} from hS),
        Set.indicator_of_mem (show y ∈ Ioi (0 : ℝ) from hy), Complex.real_smul]
      push_cast
      field_simp
      ring
  rw [he, Complex.real_smul]
  push_cast
  ring
/-- Synopsis 9.3(b) (Plemelj on the half-line): if `f` vanishes on `(-∞, 0)`,
`∫_0^∞ |f(t)|/(1 + t) dt < ∞`, `x > 0`, `f` is continuous at `x` and `Hf(x)` exists, then
`S f(-x + iε) + S f(-x - iε) → -2π Hf(x)` as `ε → 0+`; that is,
`Hf(x) = -(2π)⁻¹ (S f(x e^{iπ}) + S f(x e^{-iπ}))`. GAPS entry 9.3; King, *Hilbert Transforms*,
Vol. 1, (5.105)–(5.106), p. 270. -/
theorem tendsto_stieltjesTransform_add_conj {f : ℝ → ℂ} (h0 : ∀ t < 0, f t = 0)
    (hconv : IntegrableOn (fun t : ℝ => f t / (1 + t)) (Ioi 0)) {x : ℝ} (hx : 0 < x)
    (hc : ContinuousAt f x) {L : ℂ} (hL : SFIT.Hilbert.HasHilbertTransformAt f L x) :
    Tendsto (fun ε : ℝ => stieltjesTransform 1 f (-x + ε * I) +
      stieltjesTransform 1 f (-x - ε * I)) (𝓝[>] 0) (𝓝 (-(2 * π) * L)) := by
  sorry
/-- Synopsis 9.3(c): for `0 < Re s < 1` and absolutely convergent integrals,
`𝓜[S f](s) = (π/sin πs) 𝓜f(s)`. GAPS entry 9.3; Debnath–Bhatta, Example 9.7.2, pp. 420–421. -/
theorem mellin_stieltjesTransform {f : ℝ → ℂ} {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1)
    (habs : Integrable (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (s - 1) * (f p.2 / (p.1 + p.2)))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))) :
    mellin (fun x => stieltjesTransform 1 f x) s = π / Complex.sin (π * s) * mellin f s := by
  sorry
/-- Synopsis 9.3(c): for `f` continuously differentiable with compact support in `(0, ∞)` and
`0 < Re s < 1`, `𝓜[Hf|_{(0,∞)}](s) = -cot(πs) 𝓜f(s)`. GAPS entry 9.3; King, *Hilbert
Transforms*, Vol. 1, (5.105)–(5.106), p. 270. -/
theorem mellin_hilbertTransform {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ Ioi 0) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    mellin (fun x => SFIT.Hilbert.hilbertTransform f x) s =
      -Complex.cot (π * s) * mellin f s := by
  sorry
/-! ### Uniqueness (synopsis 9.4) -/
/-- Synopsis 9.4(a): if `ρ > 0` and `(1 + t)^{-ρ} f`, `(1 + t)^{-ρ} g` are integrable on
`(0, ∞)`, and `S_ρ f = S_ρ g` on `(0, ∞)`, then `f = g` almost everywhere on `(0, ∞)`. GAPS
entry 9.4; Zayed, §8.2.2, p. 177. -/
theorem ae_eq_of_stieltjesTransform_eq {ρ : ℝ} (hρ : 0 < ρ) {f g : ℝ → ℂ}
    (hf : IntegrableOn (fun t : ℝ => (((1 + t) ^ (-ρ) : ℝ) : ℂ) * f t) (Ioi 0))
    (hg : IntegrableOn (fun t : ℝ => (((1 + t) ^ (-ρ) : ℝ) : ℂ) * g t) (Ioi 0))
    (h : ∀ x : ℝ, 0 < x → stieltjesTransform ρ f x = stieltjesTransform ρ g x) :
    f =ᵐ[volume.restrict (Ioi 0)] g := by
  sorry
/-- Synopsis 9.4(b) (Lerch-type uniqueness): for locally finite measures `μ₁, μ₂` on `[0, ∞)`
whose Stieltjes transforms converge for `s > 0` and agree on an arithmetic progression
`s₀ + n l`, `s₀, l > 0`, the measures agree. (For the normalized functions `α` of the source,
`α = μ[0, ·]` is then determined pointwise.) GAPS entry 9.4; Zayed, Theorem 8.2, p. 177. -/
theorem measure_eq_of_stieltjesTransformMeasure_eq {μ₁ μ₂ : Measure ℝ}
    [IsLocallyFiniteMeasure μ₁] [IsLocallyFiniteMeasure μ₂] (h₁ : μ₁ (Iio 0) = 0)
    (h₂ : μ₂ (Iio 0) = 0)
    (hc₁ : ∀ s : ℝ, 0 < s → ∃ L, HasStieltjesTransformMeasure 1 μ₁ s L)
    (hc₂ : ∀ s : ℝ, 0 < s → ∃ L, HasStieltjesTransformMeasure 1 μ₂ s L) {s₀ l : ℝ}
    (hs₀ : 0 < s₀) (hl : 0 < l)
    (h : ∀ n : ℕ, stieltjesTransformMeasure 1 μ₁ (s₀ + n * l) =
      stieltjesTransformMeasure 1 μ₂ (s₀ + n * l)) :
    μ₁ = μ₂ := by
  sorry
end SFIT.Stieltjes
