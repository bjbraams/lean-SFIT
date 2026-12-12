/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Mellin.Basic.MellinDeriv
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Operational rules of the Mellin transform

The derivative rule `𝓜[x f'](s) = -s 𝓜f(s)` under vanishing boundary terms, its iterates for
`f^{(n)}` and for `(x d/dx)^n`, the integral rule `𝓜[∫₀ˣ f](s) = -𝓜f(s+1)/s` on `Re s < 0`,
the Mellin translation `𝓜[h^c f(h·)](c + iτ) = h^{-iτ} 𝓜f(c + iτ)`, and the action of the
Mellin differential operator `Θ_c` on the classes `W^{r,1}_c` as multiplication by `c - s`.
The logarithm rule is `SFIT.Mellin.iteratedDeriv_mellin` (entry 6.3).

GAPS.md, entry 6.4 (synopsis 6.4, 6.5): BBMS, Proposition 6.8 and Corollary 6.9, pp. 129–130,
Theorem 6.10, p. 130, Theorems 6.14 and 6.15, pp. 132–133; PK, (3.1.7)–(3.1.10), pp. 81–82;
Debnath–Bhatta, §8.3, (8.3.1)–(8.3.16), pp. 371–374.

## Main results

* `SFIT.Mellin.mellin_mul_deriv`: `𝓜[x f'](s) = -s 𝓜f(s)` (proved).
* `SFIT.Mellin.mellin_iterate_mul_deriv`: `𝓜[(x d/dx)^n f](s) = (-s)^n 𝓜f(s)` (proved from
  `mellin_mul_deriv`).
* `SFIT.Mellin.mellin_iteratedDeriv`: `𝓜[f^{(n)}](s) = (-1)^n (s-1)⋯(s-n) 𝓜f(s-n)` (proved).
* `SFIT.Mellin.hasMellin_integral_zero_left`: the integral rule (proved).
* `SFIT.Mellin.mellin_cpow_smul_comp_mul_left`: Mellin translation (proved).
* `SFIT.Mellin.mellin_iterate_mellinDeriv`, `SFIT.Mellin.mellin_iterate_mellinDeriv_of_mem_Ioo`:
  the Mellin derivative on `W^{r,1}_c` (admitted).
-/

public section

open Set MeasureTheory Complex Filter Topology
open scoped Interval

namespace SFIT.Mellin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- On a compact interval, the derivative of an absolutely continuous `ℂ`-valued map agrees almost
everywhere with the derivative assembled from its real and imaginary parts (GAPS entry 6.4). -/
lemma deriv_eq_re_im_ae_of_absolutelyContinuousOnInterval {f : ℝ → ℂ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    ∀ᵐ x ∂volume, x ∈ Ι a b → deriv f x =
      Complex.ofRealCLM (deriv (fun y => (f y).re) x) +
        Complex.ofRealCLM (deriv (fun y => (f y).im) x) * I := by
  have hre : AbsolutelyContinuousOnInterval (fun x => (f x).re) a b :=
    (RCLike.lipschitzWith_re (K := ℂ)).comp_absolutelyContinuousOnInterval hf
  have him : AbsolutelyContinuousOnInterval (fun x => (f x).im) a b :=
    (RCLike.lipschitzWith_im (K := ℂ)).comp_absolutelyContinuousOnInterval hf
  filter_upwards [hre.ae_differentiableAt, him.ae_differentiableAt] with x hxre hxim
  intro hx
  have hx' : x ∈ uIcc a b := uIoc_subset_uIcc hx
  have hr := (hxre hx').hasDerivAt
  have hi := (hxim hx').hasDerivAt
  set fr : ℝ → ℂ := fun y => (f y).re
  set fi : ℝ → ℂ := fun y => ((f y).im : ℂ) * I
  have hsum := hr.ofReal_comp.add (hi.ofReal_comp.mul_const I)
  have hpt : (fun y => fr y + fi y) =ᶠ[𝓝 x] fr + fi :=
    Eventually.of_forall fun y => (Pi.add_apply fr fi y).symm
  have hfun : f =ᶠ[𝓝 x] fun y => fr y + fi y :=
    Eventually.of_forall fun y => (Complex.re_add_im (f y)).symm
  simpa [Complex.ofRealCLM_apply] using
    (hsum.congr_of_eventuallyEq hpt).congr_of_eventuallyEq hfun |>.deriv

/-- The derivative of an absolutely continuous `ℂ`-valued map is interval integrable
(GAPS entry 6.4). -/
lemma intervalIntegrable_deriv_complex {f : ℝ → ℂ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    IntervalIntegrable (deriv f) volume a b := by
  have hre : AbsolutelyContinuousOnInterval (fun x => (f x).re) a b :=
    (RCLike.lipschitzWith_re (K := ℂ)).comp_absolutelyContinuousOnInterval hf
  have him : AbsolutelyContinuousOnInterval (fun x => (f x).im) a b :=
    (RCLike.lipschitzWith_im (K := ℂ)).comp_absolutelyContinuousOnInterval hf
  have hg_re : IntervalIntegrable
      (fun x => Complex.ofRealCLM (deriv (fun y => (f y).re) x)) volume a b :=
    ⟨Complex.ofRealCLM.integrable_comp hre.intervalIntegrable_deriv.1,
      Complex.ofRealCLM.integrable_comp hre.intervalIntegrable_deriv.2⟩
  have hg_im : IntervalIntegrable
      (fun x => Complex.ofRealCLM (deriv (fun y => (f y).im) x) * I) volume a b :=
    ⟨(Complex.ofRealCLM.integrable_comp him.intervalIntegrable_deriv.1).mul_const I,
      (Complex.ofRealCLM.integrable_comp him.intervalIntegrable_deriv.2).mul_const I⟩
  refine (hg_re.add hg_im).congr_ae ?_
  rw [EventuallyEq, ae_restrict_iff' (measurableSet_uIoc : MeasurableSet (Ι a b))]
  filter_upwards [deriv_eq_re_im_ae_of_absolutelyContinuousOnInterval hf] with x hx hxmem
  exact (hx hxmem).symm

/-- Fundamental theorem on a compact interval for an absolutely continuous `ℂ`-valued map
(GAPS entry 6.4). -/
lemma integral_deriv_eq_sub_complex {f : ℝ → ℂ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    ∫ x in a..b, deriv f x = f b - f a := by
  have hre : AbsolutelyContinuousOnInterval (fun x => (f x).re) a b :=
    (RCLike.lipschitzWith_re (K := ℂ)).comp_absolutelyContinuousOnInterval hf
  have him : AbsolutelyContinuousOnInterval (fun x => (f x).im) a b :=
    (RCLike.lipschitzWith_im (K := ℂ)).comp_absolutelyContinuousOnInterval hf
  have hg_re : IntervalIntegrable
      (fun x => Complex.ofRealCLM (deriv (fun y => (f y).re) x)) volume a b :=
    ⟨Complex.ofRealCLM.integrable_comp hre.intervalIntegrable_deriv.1,
      Complex.ofRealCLM.integrable_comp hre.intervalIntegrable_deriv.2⟩
  have hg_im : IntervalIntegrable
      (fun x => Complex.ofRealCLM (deriv (fun y => (f y).im) x) * I) volume a b :=
    ⟨(Complex.ofRealCLM.integrable_comp him.intervalIntegrable_deriv.1).mul_const I,
      (Complex.ofRealCLM.integrable_comp him.intervalIntegrable_deriv.2).mul_const I⟩
  rw [intervalIntegral.integral_congr_ae
      (deriv_eq_re_im_ae_of_absolutelyContinuousOnInterval hf),
    intervalIntegral.integral_add hg_re hg_im, intervalIntegral.integral_mul_const,
    Complex.ofRealCLM.intervalIntegral_comp_comm
      (f := deriv (fun y => (f y).re)) hre.intervalIntegrable_deriv,
    Complex.ofRealCLM.intervalIntegral_comp_comm
      (f := deriv (fun y => (f y).im)) him.intervalIntegrable_deriv,
    hre.integral_deriv_eq_sub, him.integral_deriv_eq_sub]
  refine Complex.ext ?_ ?_
  · simp only [Complex.ofRealCLM_apply, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      sub_zero, add_zero]
  · simp only [Complex.ofRealCLM_apply, Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
      zero_add, add_zero]

/-- `x^s f(x) → 0` when `x^{Re s} ‖f x‖ → 0` along positive reals (GAPS entry 6.4). -/
lemma tendsto_cpow_mul_of_tendsto_rpow_norm {f : ℝ → ℂ} {s : ℂ} {l : Filter ℝ}
    (hpos : ∀ᶠ x in l, 0 < x) (h : Tendsto (fun x : ℝ => x ^ s.re * ‖f x‖) l (𝓝 0)) :
    Tendsto (fun x : ℝ => (x : ℂ) ^ s * f x) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine h.congr' (hpos.mono fun x hx => ?_)
  dsimp
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx]

/-- `y ↦ y ^ s` is real-differentiable at every nonzero real (GAPS entry 6.4). -/
lemma hasDerivAt_ofReal_cpow {s : ℂ} {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ s) (s * (x : ℂ) ^ (s - 1)) x := by
  rcases eq_or_ne s 0 with rfl | hs
  · have h1 : (fun y : ℝ => (y : ℂ) ^ (0 : ℂ)) =ᶠ[𝓝 x] fun _ => (1 : ℂ) := by
      filter_upwards [eventually_ne_nhds hx] with y hy
      exact cpow_zero (y : ℂ)
    simpa [zero_mul] using (hasDerivAt_const x (1 : ℂ)).congr_of_eventuallyEq h1
  · exact hasDerivAt_ofReal_cpow_const hx hs

/-- `y ↦ y ^ s` is absolutely continuous on a compact subinterval of `(0, ∞)` (GAPS entry 6.4). -/
lemma absolutelyContinuousOnInterval_ofReal_cpow {s : ℂ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (fun x : ℝ => (x : ℂ) ^ s) a b := by
  have hdu : ContinuousOn (fun x : ℝ => s * (x : ℂ) ^ (s - 1)) (Icc a b) := by
    intro x hx
    exact (continuous_const.continuousAt.mul (continuousAt_ofReal_cpow_const x (s - 1)
      (Or.inr (ha.trans_le hx.1).ne'))).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hdu
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC a ⟨le_rfl, hab⟩)
  have hlip : LipschitzOnWith C.toNNReal (fun x : ℝ => (x : ℂ) ^ s) (Icc a b) :=
    (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x hx => (hasDerivAt_ofReal_cpow (s := s) (ha.trans_le hx.1).ne').hasDerivWithinAt)
      (fun x hx => (NNReal.coe_le_coe).mp <| by
        rw [coe_nnNorm, Real.coe_toNNReal C hC0]
        exact hC x hx)
  rw [← uIcc_of_le hab] at hlip
  exact hlip.absolutelyContinuousOnInterval

/-- Product rule for `x ^ s * f x` almost everywhere on a compact interval (GAPS entry 6.4). -/
lemma deriv_mul_ofReal_cpow_ae {f : ℝ → ℂ} {s : ℂ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) :
    ∀ᵐ x ∂volume, x ∈ Ι a b →
      deriv (fun y : ℝ => (y : ℂ) ^ s * f y) x =
        s * (x : ℂ) ^ (s - 1) * f x + (x : ℂ) ^ s * deriv f x := by
  set u : ℝ → ℂ := fun y => (y : ℂ) ^ s
  set du : ℝ → ℂ := fun y => s * (y : ℂ) ^ (s - 1)
  have hre : AbsolutelyContinuousOnInterval (fun x => (f x).re) a b :=
    (RCLike.lipschitzWith_re (K := ℂ)).comp_absolutelyContinuousOnInterval hf
  have him : AbsolutelyContinuousOnInterval (fun x => (f x).im) a b :=
    (RCLike.lipschitzWith_im (K := ℂ)).comp_absolutelyContinuousOnInterval hf
  filter_upwards [hre.ae_differentiableAt, him.ae_differentiableAt] with x hxre hxim
  intro hxmem
  have hxI : x ∈ Icc a b := by
    rw [← uIcc_of_le hab]
    exact uIoc_subset_uIcc hxmem
  have hu : HasDerivAt u (du x) x := by
    simpa [u, du] using hasDerivAt_ofReal_cpow (s := s) (ha.trans_le hxI.1).ne'
  set fr : ℝ → ℂ := fun y => (f y).re
  set fi : ℝ → ℂ := fun y => ((f y).im : ℂ) * I
  have hsum := (hxre (uIoc_subset_uIcc hxmem)).hasDerivAt.ofReal_comp.add
    ((hxim (uIoc_subset_uIcc hxmem)).hasDerivAt.ofReal_comp.mul_const I)
  have hpt : (fun y => fr y + fi y) =ᶠ[𝓝 x] fr + fi :=
    Eventually.of_forall fun y => (Pi.add_apply fr fi y).symm
  have hfun : f =ᶠ[𝓝 x] fun y => fr y + fi y :=
    Eventually.of_forall fun y => (Complex.re_add_im (f y)).symm
  have hf0 := (hsum.congr_of_eventuallyEq hpt).congr_of_eventuallyEq hfun
  have hmul := hu.mul (hf0.congr_deriv hf0.deriv.symm)
  have hlam : (fun y : ℝ => (y : ℂ) ^ s * f y) =ᶠ[𝓝 x] u * f :=
    Eventually.of_forall fun y => by simp only [u, Pi.mul_apply]
  simpa [u, du] using (hmul.congr_of_eventuallyEq hlam).deriv

/-- Integration by parts of `x^s` against an absolutely continuous map on a compact subinterval of
`(0, ∞)` (GAPS entry 6.4). -/
lemma integral_cpow_mul_deriv_eq {f : ℝ → ℂ} {s : ℂ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) :
    ∫ x in a..b, (x : ℂ) ^ s * deriv f x =
      (b : ℂ) ^ s * f b - (a : ℂ) ^ s * f a -
        ∫ x in a..b, s * (x : ℂ) ^ (s - 1) * f x := by
  set u : ℝ → ℂ := fun x => (x : ℂ) ^ s
  set du : ℝ → ℂ := fun x => s * (x : ℂ) ^ (s - 1)
  have hprod : AbsolutelyContinuousOnInterval (fun x => u x * f x) a b :=
    (absolutelyContinuousOnInterval_ofReal_cpow ha hab).smul hf
  have h_ae := deriv_mul_ofReal_cpow_ae (s := s) ha hab hf
  have hdu_cont : ContinuousOn du (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro x hx
    exact (continuous_const.continuousAt.mul (continuousAt_ofReal_cpow_const x (s - 1)
      (Or.inr (ha.trans_le hx.1).ne'))).continuousWithinAt
  have hp : (fun x => u x * f x) = fun y : ℝ => (y : ℂ) ^ s * f y := by
    ext y
    simp only [u]
  have h_ae' : ∀ᵐ x ∂volume, x ∈ Ι a b →
      deriv (fun x => u x * f x) x = du x * f x + u x * deriv f x := by
    filter_upwards [h_ae] with x hx hxmem
    rw [congr_fun (congr_arg deriv hp) x]
    simpa [u, du] using hx hxmem
  have hduf : IntervalIntegrable (fun x => du x * f x) volume a b :=
    (hdu_cont.mul hf.continuousOn).intervalIntegrable
  have hsum_int : IntervalIntegrable (fun x => du x * f x + u x * deriv f x) volume a b :=
    (intervalIntegrable_deriv_complex hprod).congr_ae <| by
      rw [EventuallyEq, ae_restrict_iff' (measurableSet_uIoc : MeasurableSet (Ι a b))]
      filter_upwards [h_ae'] with x hx hxmem
      exact hx hxmem
  have huf : IntervalIntegrable (fun x => u x * deriv f x) volume a b := by
    have hsub : (fun x => u x * deriv f x) = fun x =>
        (du x * f x + u x * deriv f x) - du x * f x := by
      ext x
      ring
    rw [hsub]
    exact hsum_int.sub hduf
  have hFTC := integral_deriv_eq_sub_complex hprod
  rw [intervalIntegral.integral_congr_ae h_ae', intervalIntegral.integral_add hduf huf] at hFTC
  exact eq_sub_of_add_eq' (by simpa only [u, du] using hFTC)

/-- As the lower endpoint tends to `0`, integrals over `(a, ∞)` tend to the integral over `(0, ∞)`
(GAPS entry 6.4). -/
lemma tendsto_integral_Ioi_nhdsWithin_zero {φ : ℝ → ℂ} (hφ : IntegrableOn φ (Ioi 0)) :
    Tendsto (fun a : ℝ => ∫ x in Ioi a, φ x) (𝓝[>] 0) (𝓝 (∫ x in Ioi 0, φ x)) := by
  have hint : Integrable ((Ioi (0 : ℝ)).indicator φ) :=
    hφ.integrable_indicator measurableSet_Ioi
  have h0 : Tendsto (fun a : ℝ => ∫ x in Ioc (0 : ℝ) a, φ x) (𝓝[>] 0) (𝓝 0) := by
    have hvol : Tendsto (fun a : ℝ => volume (Ioc (0 : ℝ) a)) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      simpa [Real.volume_Ioc, sub_zero] using
        ENNReal.tendsto_ofReal (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
    refine (hint.tendsto_setIntegral_nhds_zero (s := fun a : ℝ => Ioc (0 : ℝ) a) hvol).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    rw [indicator_of_mem (Ioc_subset_Ioi_self hx)]
  have hconst : Tendsto (fun _ : ℝ => ∫ x in Ioi (0 : ℝ), φ x) (𝓝[>] 0)
      (𝓝 (∫ x in Ioi 0, φ x)) := tendsto_const_nhds
  have hlim := hconst.sub h0
  simp only [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hun : Ioc (0 : ℝ) a ∪ Ioi a = Ioi 0 := Ioc_union_Ioi_eq_Ioi ha.le
  have h1 : IntegrableOn φ (Ioc 0 a) := hφ.mono_set Ioc_subset_Ioi_self
  have h2 : IntegrableOn φ (Ioi a) := hφ.mono_set (Ioi_subset_Ioi ha.le)
  have hsum := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2
  rw [hun] at hsum
  exact (eq_sub_of_add_eq' hsum.symm).symm

/-- Pass from a compact integration-by-parts identity to the half-line, using a vanishing boundary
term at infinity (GAPS entry 6.4). -/
lemma integral_Ioi_eq_sub_of_interval {φ ψ : ℝ → ℂ} {s : ℂ} {a : ℝ}
    (hφ : IntegrableOn φ (Ioi a)) (hψ : IntegrableOn ψ (Ioi a)) (boundary : ℝ → ℂ)
    (hpart : ∀ b, a ≤ b → ∫ x in a..b, φ x =
      boundary b - boundary a - s * ∫ x in a..b, ψ x)
    (hbnd : Tendsto boundary atTop (𝓝 0)) :
    ∫ x in Ioi a, φ x = -boundary a - s * ∫ x in Ioi a, ψ x := by
  have hlim : Tendsto (fun b : ℝ => boundary b - boundary a - s * ∫ x in a..b, ψ x) atTop
      (𝓝 (0 - boundary a - s * ∫ x in Ioi a, ψ x)) :=
    (hbnd.sub tendsto_const_nhds).sub
      ((intervalIntegral_tendsto_integral_Ioi a hψ tendsto_id).const_mul s)
  have hcongr : (fun b : ℝ => ∫ x in a..b, φ x) =ᶠ[atTop]
      fun b : ℝ => boundary b - boundary a - s * ∫ x in a..b, ψ x := by
    filter_upwards [eventually_ge_atTop a] with b hb
    exact hpart b hb
  have hEq := tendsto_nhds_unique
    ((intervalIntegral_tendsto_integral_Ioi a hφ tendsto_id).congr' hcongr) hlim
  rw [zero_sub] at hEq
  exact hEq

/-- The derivative rule (GAPS entry 6.4 (i); synopsis 6.4): let `f ∈ X_{Re s}` be locally
absolutely continuous on `(0, ∞)` with `x f'(x) ∈ X_{Re s}` and `x^{Re s} f(x) → 0` as
`x → 0⁺` and as `x → ∞`. Then `𝓜[x f'](s) = -s 𝓜f(s)`. PK, (3.1.7), p. 81; BBMS,
Proposition 6.8, p. 129. -/
theorem mellin_mul_deriv {f : ℝ → ℂ} {s : ℂ} (hf : MellinConvergent f s)
    (hf' : MellinConvergent (fun x => (x : ℂ) * deriv f x) s)
    (hac : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval f a b)
    (h0 : Tendsto (fun x : ℝ => x ^ s.re * ‖f x‖) (𝓝[>] 0) (𝓝 0))
    (hinf : Tendsto (fun x : ℝ => x ^ s.re * ‖f x‖) atTop (𝓝 0)) :
    mellin (fun x => (x : ℂ) * deriv f x) s = -s * mellin f s := by
  set φ : ℝ → ℂ := fun x => (x : ℂ) ^ (s - 1) * ((x : ℂ) * deriv f x)
  set ψ : ℝ → ℂ := fun x => (x : ℂ) ^ (s - 1) * f x
  have hφ : IntegrableOn φ (Ioi 0) := by
    simpa [φ, MellinConvergent, smul_eq_mul] using hf'
  have hψ : IntegrableOn ψ (Ioi 0) := by
    simpa [ψ, MellinConvergent, smul_eq_mul] using hf
  have hφeq : ∀ x : ℝ, 0 < x → (x : ℂ) ^ s * deriv f x = φ x := by
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    rw [← sub_add_cancel s 1, cpow_add (s - 1) (1 : ℂ) hx0]
    simp only [cpow_one, mul_assoc, φ]
  have hpart : ∀ {a b : ℝ}, 0 < a → a ≤ b → ∫ x in a..b, φ x =
      (b : ℂ) ^ s * f b - (a : ℂ) ^ s * f a - s * ∫ x in a..b, ψ x := by
    intro a b ha hab
    have hInt := integral_cpow_mul_deriv_eq (s := s) ha hab (hac a b ha hab)
    rw [intervalIntegral.integral_congr_Ioo_of_le hab
      (fun x hx => hφeq x (ha.trans hx.1))] at hInt
    have hψeq : EqOn (fun x : ℝ => s * (x : ℂ) ^ (s - 1) * f x)
        (fun x : ℝ => s * ψ x) (Ioo a b) := by
      intro x _
      simp only [ψ, mul_assoc]
    rw [intervalIntegral.integral_congr_Ioo_of_le hab hψeq,
      intervalIntegral.integral_const_mul] at hInt
    exact hInt
  have hbnd : Tendsto (fun b : ℝ => (b : ℂ) ^ s * f b) atTop (𝓝 0) :=
    tendsto_cpow_mul_of_tendsto_rpow_norm (eventually_gt_atTop 0) hinf
  have htail : ∀ a : ℝ, 0 < a → ∫ x in Ioi a, φ x =
      -((a : ℂ) ^ s * f a) - s * ∫ x in Ioi a, ψ x := by
    intro a ha
    exact integral_Ioi_eq_sub_of_interval (hφ.mono_set (Ioi_subset_Ioi ha.le))
      (hψ.mono_set (Ioi_subset_Ioi ha.le)) (fun b => (b : ℂ) ^ s * f b)
      (fun b hb => hpart ha hb) hbnd
  have hzero : Tendsto (fun a : ℝ => (a : ℂ) ^ s * f a) (𝓝[>] 0) (𝓝 0) :=
    tendsto_cpow_mul_of_tendsto_rpow_norm self_mem_nhdsWithin h0
  have hlimφ := tendsto_integral_Ioi_nhdsWithin_zero hφ
  have hlimψ := (tendsto_integral_Ioi_nhdsWithin_zero hψ).const_mul s
  have hlimR : Tendsto (fun a : ℝ => -((a : ℂ) ^ s * f a) - s * ∫ x in Ioi a, ψ x) (𝓝[>] 0)
      (𝓝 (0 - s * ∫ x in Ioi 0, ψ x)) := by
    simpa [neg_zero] using (hzero.neg).sub hlimψ
  have hfin := tendsto_nhds_unique (hlimφ.congr' <| by
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact htail a ha) hlimR
  rw [zero_sub, ← neg_mul] at hfin
  simpa [mellin, smul_eq_mul, φ, ψ] using hfin

/-- The iterated derivative rule for `x d/dx` (GAPS entry 6.4 (ii); synopsis 6.4): if every
iterate `g_k = (x d/dx)^k f = Θ_0^k f`, `k < n`, satisfies the hypotheses of `mellin_mul_deriv`
at `s`, and `g_n ∈ X_{Re s}`, then `𝓜[(x d/dx)^n f](s) = (-s)^n 𝓜f(s)`. PK, (3.1.9), p. 82. -/
theorem mellin_iterate_mul_deriv {f : ℝ → ℂ} {s : ℂ} (n : ℕ)
    (hconv : ∀ k ≤ n, MellinConvergent ((mellinDeriv 0)^[k] f) s)
    (hac : ∀ k < n, ∀ a b : ℝ, 0 < a → a ≤ b →
      AbsolutelyContinuousOnInterval ((mellinDeriv 0)^[k] f) a b)
    (h0 : ∀ k < n, Tendsto (fun x : ℝ => x ^ s.re *
      ‖(mellinDeriv 0)^[k] f x‖) (𝓝[>] 0) (𝓝 0))
    (hinf : ∀ k < n, Tendsto (fun x : ℝ => x ^ s.re *
      ‖(mellinDeriv 0)^[k] f x‖) atTop (𝓝 0)) :
    mellin ((mellinDeriv 0)^[n] f) s = (-s) ^ n * mellin f s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', mellinDeriv_zero_left, pow_succ, mul_comm ((-s) ^ n),
      mul_assoc,
      ← ih (fun k hk => hconv k (by omega)) (fun k hk => hac k (by omega))
        (fun k hk => h0 k (by omega)) (fun k hk => hinf k (by omega))]
    exact mellin_mul_deriv (hconv n (by omega)) (by
      simpa only [Function.iterate_succ_apply', mellinDeriv_zero_left] using hconv (n + 1) le_rfl)
      (hac n (by omega)) (h0 n (by omega)) (hinf n (by omega))

/-- One integration by parts for `deriv`, shifting the Mellin line by `1` (GAPS entry 6.4). -/
lemma mellin_deriv_eq_sub_mul {g : ℝ → ℂ} {s : ℂ} (hg : MellinConvergent g (s - 1))
    (hg' : MellinConvergent (deriv g) s)
    (hac : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval g a b)
    (h0 : Tendsto (fun x : ℝ => x ^ (s.re - 1) * ‖g x‖) (𝓝[>] 0) (𝓝 0))
    (hinf : Tendsto (fun x : ℝ => x ^ (s.re - 1) * ‖g x‖) atTop (𝓝 0)) :
    mellin (deriv g) s = -(s - 1) * mellin g (s - 1) := by
  have hre : (s - 1).re = s.re - 1 := by
    simp only [Complex.sub_re, Complex.one_re]
  have hgs : MellinConvergent (deriv g) ((s - 1) + 1) := by
    simpa [sub_add_cancel] using hg'
  have hmulc : MellinConvergent (fun x => (x : ℂ) * deriv g x) (s - 1) := by
    simpa [cpow_one, smul_eq_mul] using
      (MellinConvergent.cpow_smul (f := deriv g) (s := s - 1) (a := (1 : ℂ))).mpr hgs
  have hmul := mellin_mul_deriv (s := s - 1) hg hmulc hac (by simpa [hre] using h0)
    (by simpa [hre] using hinf)
  have hshift : mellin (deriv g) s =
      mellin (fun x => (x : ℂ) * deriv g x) (s - 1) := by
    simpa [cpow_one, smul_eq_mul, sub_add_cancel] using
      (mellin_cpow_smul (deriv g) (s - 1) (1 : ℂ)).symm
  rw [hshift, hmul]

/-- `C^{n+1}` on `(0, ∞)` makes `f^{(n)}` absolutely continuous on compact subintervals
(GAPS entry 6.4). -/
lemma absolutelyContinuousOnInterval_iteratedDeriv_of_contDiffOn {f : ℝ → ℂ} {n : ℕ}
    (hf : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) f (Ioi 0)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (iteratedDeriv n f) a b := by
  have hI : UniqueDiffOn ℝ (Ioi (0 : ℝ)) := uniqueDiffOn_Ioi 0
  have hsub : uIcc a b ⊆ Ioi 0 := by
    rw [uIcc_of_le hab]
    intro x hx
    exact ha.trans_le hx.1
  have hsplit := (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hI).mp hf
  have h1 : ContDiffOn ℝ 1 (iteratedDeriv n f) (uIcc a b) := by
    refine (hsplit.2.mono hsub).congr fun x hx => ?_
    have hcd : ContDiffAt ℝ n f x :=
      (hf.of_le (by exact_mod_cast Nat.le_succ n)).contDiffAt (isOpen_Ioi.mem_nhds (hsub hx))
    exact (iteratedDerivWithin_eq_iteratedDeriv hI hcd (hsub hx)).symm
  exact h1.absolutelyContinuousOnInterval

/-- The Pochhammer product in the derivative rule factors off `s - 1` (GAPS entry 6.4). -/
lemma prod_range_mellin_deriv {s : ℂ} (n : ℕ) :
    ∏ j ∈ Finset.range (n + 1), (s - (j + 1)) =
      (s - 1) * ∏ j ∈ Finset.range n, ((s - 1) - (j + 1)) := by
  rw [Finset.prod_range_succ' (fun j : ℕ => s - (j + 1)) n, mul_comm, Nat.cast_zero, zero_add]
  refine congrArg (fun t : ℂ => (s - 1) * t) ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  push_cast
  ring

/-- Boundary vanishing at order `n` passes to the shifted line `s - 1` (GAPS entry 6.4). -/
lemma tendsto_iteratedDeriv_boundary_shift {f : ℝ → ℂ} {n k : ℕ} {s : ℂ} {l : Filter ℝ}
    (h : Tendsto (fun x : ℝ => x ^ (s.re - ↑(k + 1) - 1) *
      ‖iteratedDeriv ((n + 1) - (k + 1) - 1) f x‖) l (𝓝 0)) :
    Tendsto (fun x : ℝ => x ^ ((s - 1).re - ↑k - 1) *
      ‖iteratedDeriv (n - k - 1) f x‖) l (𝓝 0) := by
  have hre : (s - 1).re - ↑k - 1 = s.re - ↑(k + 1) - 1 := by
    rw [Complex.sub_re, Complex.one_re, Nat.cast_add, Nat.cast_one]
    ring
  have hidx : (n + 1) - (k + 1) - 1 = n - k - 1 := by omega
  have hfun : (fun x : ℝ => x ^ ((s - 1).re - ↑k - 1) * ‖iteratedDeriv (n - k - 1) f x‖) =
      fun x : ℝ => x ^ (s.re - ↑(k + 1) - 1) *
        ‖iteratedDeriv ((n + 1) - (k + 1) - 1) f x‖ := by
    funext x
    rw [hre, hidx]
  rw [hfun]
  exact h

/-- The derivative rule of order `n` (GAPS entry 6.4 (ii); synopsis 6.4): let `n ≥ 1`, let `f` be
`C^{n-1}` on `(0, ∞)` with `f^{(n-1)}` locally absolutely continuous, `f^{(k)} ∈ X_{Re s - n + k}`
for `0 ≤ k ≤ n`, and `x^{Re s - k - 1} f^{(n-k-1)}(x) → 0` at `0⁺` and at `∞` for `k < n`. Then
`𝓜[f^{(n)}](s) = (-1)^n (s-1)(s-2)⋯(s-n) 𝓜f(s-n)`. PK, (3.1.8), p. 81; Debnath–Bhatta,
(8.3.5), p. 372. -/
theorem mellin_iteratedDeriv {f : ℝ → ℂ} {n : ℕ} (hn : 1 ≤ n) {s : ℂ}
    (hf : ContDiffOn ℝ (n - 1 : ℕ) f (Ioi 0))
    (hac : ∀ a b : ℝ, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval (iteratedDeriv (n - 1) f) a b)
    (hconv : ∀ k ≤ n, MellinConvergent (iteratedDeriv k f) (s - n + k))
    (h0 : ∀ k < n, Tendsto (fun x : ℝ => x ^ (s.re - k - 1) * ‖iteratedDeriv (n - k - 1) f x‖)
      (𝓝[>] 0) (𝓝 0))
    (hinf : ∀ k < n, Tendsto (fun x : ℝ => x ^ (s.re - k - 1) * ‖iteratedDeriv (n - k - 1) f x‖)
      atTop (𝓝 0)) :
    mellin (iteratedDeriv n f) s =
      (-1) ^ n * (∏ j ∈ Finset.range n, (s - (j + 1))) * mellin f (s - n) := by
  revert hinf h0 hconv hac hf s
  induction n, hn using Nat.le_induction with
  | base =>
    intro s _ hac hconv h0 hinf
    have hder := mellin_deriv_eq_sub_mul (g := f)
      (by simpa [iteratedDeriv_zero, add_zero] using hconv 0 (by omega))
      (by simpa [iteratedDeriv_one, sub_add_cancel] using hconv 1 le_rfl)
      (by simpa [iteratedDeriv_zero] using hac)
      (by simpa [iteratedDeriv_zero, sub_zero] using h0 0 (by omega))
      (by simpa [iteratedDeriv_zero, sub_zero] using hinf 0 (by omega))
    rw [iteratedDeriv_one, hder, Finset.prod_range_one, pow_one, Nat.cast_zero, zero_add,
      Nat.cast_one]
    ring
  | succ n hn ih =>
    intro s hf hac hconv h0 hinf
    have hfn : ContDiffOn ℝ n f (Ioi 0) := by simpa [Nat.add_sub_cancel] using hf
    have hgac : ∀ a b : ℝ, 0 < a → a ≤ b →
        AbsolutelyContinuousOnInterval (iteratedDeriv n f) a b := by
      simpa [Nat.add_sub_cancel] using hac
    have hexp : s - (n + 1) + n = s - 1 := by ring
    have hidx0 : (n + 1) - 0 - 1 = n := by omega
    have hstep := mellin_deriv_eq_sub_mul (g := iteratedDeriv n f)
      (by simpa [hexp] using hconv n (Nat.le_succ n))
      (by simpa [iteratedDeriv_succ, sub_add_cancel] using hconv (n + 1) le_rfl)
      hgac
      (by simpa [hidx0, sub_zero] using h0 0 (Nat.succ_pos n))
      (by simpa [hidx0, sub_zero] using hinf 0 (Nat.succ_pos n))
    have hlow : ContDiffOn ℝ (n - 1 : ℕ) f (Ioi 0) :=
      hfn.of_le (by exact_mod_cast Nat.sub_le n 1)
    have haclow : ∀ a b : ℝ, 0 < a → a ≤ b →
        AbsolutelyContinuousOnInterval (iteratedDeriv (n - 1) f) a b :=
      fun a b ha hab => absolutelyContinuousOnInterval_iteratedDeriv_of_contDiffOn (n := n - 1)
        (by simpa [Nat.sub_add_cancel hn] using hfn) ha hab
    have hconvI : ∀ k ≤ n, MellinConvergent (iteratedDeriv k f) ((s - 1) - n + k) := by
      intro k hk
      have hexp' : (s - 1) - n + k = s - (n + 1) + k := by ring
      simpa [hexp'] using hconv k (hk.trans (Nat.le_succ n))
    have h0I : ∀ k < n, Tendsto (fun x : ℝ => x ^ ((s - 1).re - k - 1) *
        ‖iteratedDeriv (n - k - 1) f x‖) (𝓝[>] 0) (𝓝 0) :=
      fun k hk => tendsto_iteratedDeriv_boundary_shift (h0 (k + 1) (Nat.succ_lt_succ hk))
    have hinfI : ∀ k < n, Tendsto (fun x : ℝ => x ^ ((s - 1).re - k - 1) *
        ‖iteratedDeriv (n - k - 1) f x‖) atTop (𝓝 0) :=
      fun k hk => tendsto_iteratedDeriv_boundary_shift (hinf (k + 1) (Nat.succ_lt_succ hk))
    have hih := ih (s := s - 1) hlow haclow hconvI h0I hinfI
    rw [iteratedDeriv_succ, hstep, hih]
    have hsub : s - 1 - n = s - ↑(n + 1) := by
      rw [sub_sub]; congr 1; rw [add_comm]; simp [Nat.cast_add, Nat.cast_one]
    rw [hsub, prod_range_mellin_deriv n, pow_succ]
    ring

/-- GAPS entry 6.4. The triangle kernel `1_{t < x} x^{s-1} f(t)`. -/
private noncomputable def integralKernel (f : ℝ → ℂ) (s : ℂ) (p : ℝ × ℝ) : ℂ :=
  if p.2 < p.1 then (p.1 : ℂ) ^ (s - 1) * f p.2 else 0

@[simp] private lemma integralKernel_apply (f : ℝ → ℂ) (s : ℂ) (x t : ℝ) :
    integralKernel f s (x, t) = if t < x then (x : ℂ) ^ (s - 1) * f t else 0 := rfl

/-- GAPS entry 6.4. The kernel in `x`, for fixed `t`, is an indicator on `(t, ∞)`. -/
private lemma integralKernel_eq_indicator_x (f : ℝ → ℂ) (s : ℂ) (t : ℝ) :
    (fun x : ℝ => integralKernel f s (x, t)) =
      (Ioi t).indicator (fun x => (x : ℂ) ^ (s - 1) * f t) := by
  funext x
  by_cases hx : x ∈ Ioi t
  · rw [Set.indicator_apply, ite_eq_left hx, integralKernel_apply, ite_eq_left (mem_Ioi.mp hx)]
  · rw [Set.indicator_apply, ite_eq_right hx, integralKernel_apply,
      ite_eq_right (fun h => hx (mem_Ioi.mpr h))]

/-- GAPS entry 6.4. The kernel in `t`, for fixed `x`, is an indicator on `(-∞, x)`. -/
private lemma integralKernel_eq_indicator_t (f : ℝ → ℂ) (s : ℂ) (x : ℝ) :
    (fun t : ℝ => integralKernel f s (x, t)) =
      (Iio x).indicator (fun t => (x : ℂ) ^ (s - 1) * f t) := by
  funext t
  by_cases ht : t ∈ Iio x
  · rw [Set.indicator_apply, ite_eq_left ht, integralKernel_apply, ite_eq_left (mem_Iio.mp ht)]
  · rw [Set.indicator_apply, ite_eq_right ht, integralKernel_apply,
      ite_eq_right (fun h => ht (mem_Iio.mpr h))]

/-- GAPS entry 6.4. Mellin convergence at `s + 1` makes `f` a.e. measurable on `(0, ∞)`. -/
private lemma aestronglyMeasurable_of_mellinConvergent {f : ℝ → ℂ} {s : ℂ} (hs : s.re < 0)
    (hf : MellinConvergent f (s + 1)) :
    AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, zero_re] at hs
    exact lt_irrefl _ hs
  have hw : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ s * f t)
      (volume.restrict (Ioi 0)) := by
    simpa [MellinConvergent, add_sub_cancel_right, smul_eq_mul] using hf.aestronglyMeasurable
  have hinv : AEStronglyMeasurable (fun t : ℝ => ((t : ℂ) ^ s)⁻¹)
      (volume.restrict (Ioi 0)) :=
    ContinuousOn.aestronglyMeasurable (fun t ht =>
      ((continuousAt_ofReal_cpow_const t s (Or.inr ht.ne')).inv₀
        ((cpow_ne_zero_iff_of_exponent_ne_zero hs0).mpr
          (ofReal_ne_zero.mpr ht.ne'))).continuousWithinAt) measurableSet_Ioi
  refine (hinv.mul hw).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Pi.mul_apply, ← mul_assoc, inv_mul_cancel₀
    ((cpow_ne_zero_iff_of_exponent_ne_zero hs0).mpr (ofReal_ne_zero.mpr ht.ne')), one_mul]

/-- GAPS entry 6.4. `∫_t^∞ x^{s-1} dx = -t^s / s` when `Re s < 0`. -/
private lemma integral_Ioi_cpow_sub_one {s : ℂ} (hs : s.re < 0) {t : ℝ} (ht : 0 < t) :
    ∫ x in Ioi t, (x : ℂ) ^ (s - 1) = -((t : ℂ) ^ s) / s := by
  have hre : (s - 1).re < -1 := by
    rw [sub_re, one_re]
    linarith
  rw [integral_Ioi_cpow_of_lt hre ht, sub_add_cancel]

/-- GAPS entry 6.4. Norm of a constant times `x^{s-1}` on `(t, ∞)`. -/
private lemma integral_norm_cpow_mul {s : ℂ} (hs : s.re < 0) {t : ℝ} (ht : 0 < t) (c : ℂ) :
    ∫ x in Ioi t, ‖(x : ℂ) ^ (s - 1) * c‖ = ‖(t : ℂ) ^ s * c‖ * (-s.re)⁻¹ := by
  have hre : s.re - 1 < -1 := by linarith
  have hpow : ∫ x in Ioi t, x ^ (s.re - 1) = -t ^ s.re / s.re := by
    rw [integral_Ioi_rpow_of_lt hre ht]
    have h : s.re - 1 + 1 = s.re := by ring
    rw [h]
  have hfun : EqOn (fun x : ℝ => ‖(x : ℂ) ^ (s - 1) * c‖)
      (fun x => x ^ (s.re - 1) * ‖c‖) (Ioi t) := by
    intro x hx
    dsimp
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (ht.trans hx), sub_re, one_re, mul_comm]
  rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_mul_const, hpow, norm_mul,
    norm_cpow_eq_rpow_re_of_pos ht]
  set u := t ^ s.re
  set n := ‖c‖
  have hsign : u * (-s.re)⁻¹ = -u / s.re := by
    rw [inv_neg, mul_neg, ← div_eq_mul_inv, ← neg_div]
  calc
    (-u / s.re) * n = (u * (-s.re)⁻¹) * n := by rw [← hsign]
    _ = u * n * (-s.re)⁻¹ := by rw [mul_assoc, mul_comm ((-s.re)⁻¹) n, ← mul_assoc]

/-- GAPS entry 6.4. Each vertical section of the triangle kernel is integrable. -/
private lemma integrable_integralKernel_section {f : ℝ → ℂ} {s : ℂ} (hs : s.re < 0) {t : ℝ}
    (ht : 0 < t) :
    Integrable (fun x : ℝ => integralKernel f s (x, t)) (volume.restrict (Ioi 0)) := by
  have hre : (s - 1).re < -1 := by
    rw [sub_re, one_re]
    linarith
  have hmul : Integrable (fun x : ℝ => (x : ℂ) ^ (s - 1) * f t)
      (volume.restrict (Ioi t)) :=
    (integrableOn_Ioi_cpow_of_lt hre ht).mul_const (f t)
  have hmulOn : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) * f t) (Ioi t) := by
    simpa [IntegrableOn] using hmul
  rw [integralKernel_eq_indicator_x]
  exact ((hmulOn.integrable_indicator measurableSet_Ioi).mono_measure
    Measure.restrict_le_self)

/-- GAPS entry 6.4. The norm of a vertical section integrates to `‖t^s f(t)‖ / |Re s|`. -/
private lemma integral_norm_integralKernel {f : ℝ → ℂ} {s : ℂ} (hs : s.re < 0) {t : ℝ}
    (ht : 0 < t) :
    ∫ x, ‖integralKernel f s (x, t)‖ ∂(volume.restrict (Ioi 0)) =
      ‖(t : ℂ) ^ s * f t‖ * (-s.re)⁻¹ := by
  have hfun : (fun x : ℝ => ‖integralKernel f s (x, t)‖) =
      (Ioi t).indicator (fun x : ℝ => ‖(x : ℂ) ^ (s - 1) * f t‖) := by
    funext x
    have hpoint := congrFun (integralKernel_eq_indicator_x f s t) x
    rw [hpoint, norm_indicator_eq_indicator_norm]
  have hcap : Ioi t ∩ Ioi (0 : ℝ) = Ioi t := by
    ext x
    exact ⟨fun h => h.1, fun h => ⟨h, ht.trans h⟩⟩
  rw [hfun, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    hcap, integral_norm_cpow_mul hs ht (f t)]

/-- GAPS entry 6.4. The triangle kernel is integrable on `(0, ∞)²`. -/
private lemma integrable_integralKernel {f : ℝ → ℂ} {s : ℂ} (hs : s.re < 0)
    (hf : MellinConvergent f (s + 1)) :
    Integrable (integralKernel f s)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  set μ := volume.restrict (Ioi (0 : ℝ))
  have hfμ : AEStronglyMeasurable f μ := aestronglyMeasurable_of_mellinConvergent hs hf
  have hcpow : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (s - 1)) μ :=
    ContinuousOn.aestronglyMeasurable (fun x hx =>
      (continuousAt_ofReal_cpow_const x (s - 1) (Or.inr hx.ne')).continuousWithinAt)
      measurableSet_Ioi
  have hset : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    measurableSet_lt measurable_snd measurable_fst
  have hAE : AEStronglyMeasurable (integralKernel f s) (μ.prod μ) := by
    refine ((hcpow.comp_fst.mul hfμ.comp_snd).indicator hset).congr ?_
    refine Eventually.of_forall fun p => ?_
    by_cases hp : p.2 < p.1
    · have hmem : p ∈ {q : ℝ × ℝ | q.2 < q.1} := mem_ofPred.mpr hp
      rw [Set.indicator_of_mem hmem, Pi.mul_apply, integralKernel, ite_eq_left hp]
    · have hnmem : p ∉ {q : ℝ × ℝ | q.2 < q.1} := fun h => hp (mem_ofPred.mp h)
      rw [Set.indicator_of_notMem hnmem, integralKernel, ite_eq_right hp]
  refine (integrable_prod_iff' (μ := μ) (ν := μ) hAE).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa [μ] using integrable_integralKernel_section hs ht
  · have hw : Integrable (fun t : ℝ => ‖(t : ℂ) ^ s * f t‖ * (-s.re)⁻¹) μ := by
      have hw0 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ s * f t) (Ioi 0) := by
        simpa [MellinConvergent, add_sub_cancel_right, smul_eq_mul] using hf
      simpa [μ, IntegrableOn] using hw0.norm.mul_const ((-s.re)⁻¹)
    refine hw.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa [μ] using (integral_norm_integralKernel hs ht).symm

/-- GAPS entry 6.4. Integrating the kernel in `t` recovers `x^{s-1} ∫₀ˣ f`. -/
private lemma integral_integralKernel_fst {f : ℝ → ℂ} {s : ℂ} {x : ℝ} (hx : 0 < x) :
    ∫ t, integralKernel f s (x, t) ∂(volume.restrict (Ioi 0)) =
      (x : ℂ) ^ (s - 1) * ∫ t in (0 : ℝ)..x, f t := by
  have hcap : Iio x ∩ Ioi (0 : ℝ) = Ioo 0 x := by
    ext t
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  rw [integralKernel_eq_indicator_t, integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, hcap, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.le]

/-- GAPS entry 6.4. Integrating the kernel in `x` recovers `-t^s f(t) / s`. -/
private lemma integral_integralKernel_snd {f : ℝ → ℂ} {s : ℂ} (hs : s.re < 0) {t : ℝ}
    (ht : 0 < t) :
    ∫ x, integralKernel f s (x, t) ∂(volume.restrict (Ioi 0)) =
      -((t : ℂ) ^ s * f t) / s := by
  have hcap : Ioi t ∩ Ioi (0 : ℝ) = Ioi t := by
    ext x
    exact ⟨fun h => h.1, fun h => ⟨h, ht.trans h⟩⟩
  rw [integralKernel_eq_indicator_x, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, hcap, integral_mul_const,
    integral_Ioi_cpow_sub_one hs ht, div_mul_eq_mul_div₀, ← neg_mul]

/-- The integral rule (GAPS entry 6.4 (iii); synopsis 6.4): if `Re s < 0` and `f ∈ X_{Re s + 1}`,
then `x ↦ ∫₀ˣ f` lies in `X_{Re s}` and `𝓜[∫₀ˣ f](s) = -𝓜f(s+1)/s`. PK, (3.1.9), p. 82;
Debnath–Bhatta, (8.3.10), p. 373. -/
theorem hasMellin_integral_zero_left {f : ℝ → ℂ} {s : ℂ} (hs : s.re < 0)
    (hf : MellinConvergent f (s + 1)) :
    HasMellin (fun x => ∫ t in (0 : ℝ)..x, f t) s (-mellin f (s + 1) / s) := by
  set μ := volume.restrict (Ioi (0 : ℝ))
  have hint := integrable_integralKernel hs hf
  have hleft : (fun x : ℝ => ∫ t, integralKernel f s (x, t) ∂μ) =ᵐ[μ]
      fun x : ℝ => (x : ℂ) ^ (s - 1) * ∫ t in (0 : ℝ)..x, f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact integral_integralKernel_fst hx
  have hright : (fun t : ℝ => ∫ x, integralKernel f s (x, t) ∂μ) =ᵐ[μ]
      fun t : ℝ => -((t : ℂ) ^ s * f t) / s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact integral_integralKernel_snd hs ht
  have hconv : MellinConvergent (fun x => ∫ t in (0 : ℝ)..x, f t) s := by
    rw [MellinConvergent]
    simpa [IntegrableOn, smul_eq_mul, μ] using hint.integral_prod_left.congr hleft
  refine ⟨hconv, ?_⟩
  have hswapL := integral_prod (μ := μ) (ν := μ) (integralKernel f s) hint
  have hswapR := integral_prod_symm (μ := μ) (ν := μ) (integralKernel f s) hint
  have hswap := hswapL.symm.trans hswapR
  have hL : ∫ x, ∫ t, integralKernel f s (x, t) ∂μ ∂μ =
      mellin (fun x => ∫ t in (0 : ℝ)..x, f t) s := by
    rw [integral_congr_ae hleft]
    simp [mellin, μ, smul_eq_mul]
  have hR : ∫ t, ∫ x, integralKernel f s (x, t) ∂μ ∂μ = -mellin f (s + 1) / s := by
    rw [integral_congr_ae hright]
    have hfun : (fun t : ℝ => -((t : ℂ) ^ s * f t) / s) =
        fun t : ℝ => -(((t : ℂ) ^ s * f t) / s) := by
      funext t
      rw [neg_div]
    rw [hfun, integral_neg, integral_div]
    simp [mellin, μ, smul_eq_mul, add_sub_cancel_right, neg_div]
  rw [← hL, hswap, hR]

/-- Mellin translation (GAPS entry 6.4 (iv); synopsis 6.4): for `h > 0`,
`𝓜[h^c f(h·)](c + iτ) = h^{-iτ} 𝓜f(c + iτ)`. No convergence hypothesis is needed (both sides are
`0` off `X_c`). BBMS, Proposition 6.8 (ii), p. 129. -/
theorem mellin_cpow_smul_comp_mul_left (f : ℝ → E) {h : ℝ} (hh : 0 < h) (c τ : ℝ) :
    mellin (fun x => (h : ℂ) ^ (c : ℂ) • f (h * x)) (c + τ * I) =
      (h : ℂ) ^ (-(τ * I)) • mellin f (c + τ * I) := by
  have h0 : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  rw [mellin_const_smul, mellin_comp_mul_left f _ hh, smul_smul, ← cpow_add _ _ h0]
  congr 2
  ring

/-- The Mellin derivative on `W^{r,1}_c` (GAPS entry 6.4 (v); synopsis 6.5): if
`g ∈ W^{r,1}_c`, then `Θ_c^k g ∈ X_c` for `k ≤ r` and
`𝓜[Θ_c^r g](c + iτ) = (-iτ)^r 𝓜g(c + iτ)` for every real `τ`. BBMS, Theorem 6.10, p. 130, and
Theorems 6.14–6.15, pp. 132–133. -/
theorem mellin_iterate_mellinDeriv {r : ℕ} {c : ℝ} {g : ℝ → ℂ} (hg : MemMellinSobolev r c g)
    (τ : ℝ) :
    (∀ k ≤ r, MellinConvergent ((mellinDeriv c)^[k] g) c) ∧
      mellin ((mellinDeriv c)^[r] g) (c + τ * I) = (-(τ * I)) ^ r * mellin g (c + τ * I) := by
  -- BLOCKED: `MemMellinSobolev` gives only `g` and `Θ_c^r g` in `X_c`. Intermediate
  -- `Θ_c^k g ∈ X_c` and the boundary `x^c ‖Θ_c^k g x‖ → 0` are not in the basic API.
  sorry

/-- The Mellin derivative off its own line (GAPS entry 6.4 (v); synopsis 6.5): if
`g ∈ W^{r,1}_{c'}` for every `c' ∈ [a, b]`, then for `a < c, ν < b`,
`𝓜[Θ_c^r g](ν + iτ) = (c - ν - iτ)^r 𝓜g(ν + iτ)`. BBMS, Theorem 6.15, p. 133. -/
theorem mellin_iterate_mellinDeriv_of_mem_Ioo {r : ℕ} {a b c ν : ℝ} {g : ℝ → ℂ}
    (hg : ∀ c' ∈ Icc a b, MemMellinSobolev r c' g) (hc : c ∈ Ioo a b) (hν : ν ∈ Ioo a b)
    (τ : ℝ) :
    mellin ((mellinDeriv c)^[r] g) (ν + τ * I) = (c - ν - τ * I) ^ r * mellin g (ν + τ * I) := by
  -- BLOCKED: same gap as `mellin_iterate_mellinDeriv`, uniformly for `c' ∈ [a, b]`.
  sorry

end SFIT.Mellin
