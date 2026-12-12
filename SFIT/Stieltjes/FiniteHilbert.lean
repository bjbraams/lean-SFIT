/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Stieltjes.Basic.FiniteHilbert
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import SFIT.Hilbert.Pairs
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# The finite Hilbert transform: values, Chebyshev and Legendre relations, airfoil equation

Synopsis items 9.12, 9.13 and 9.15 for the finite Hilbert transform
`𝒯f(x) = π⁻¹ p.v.∫_{-1}^1 f(y)/(x - y) dy = H(f 𝟙_{(-1,1)})(x)`. Value statements are made with
`SFIT.Hilbert.HasHilbertTransformAt` for the restricted function, which also asserts existence
of the principal value.

## Main results

* Proved: `hasHilbertTransformAt_indicator_one` (`𝒯[1](x) = π⁻¹ log((1 + x)/(1 - x))`),
  `HasHilbertTransformAt.indicator_mul_id` (the rule `𝒯[yf] = x 𝒯f - π⁻¹ ∫_{-1}^1 f`),
  `hasHilbertTransformAt_indicator_inv_sqrt_one_sub_sq` (`𝒯[(1 - y²)^{-1/2}](x) = 0`),
  `hasHilbertTransformAt_indicator_sqrt_one_sub_sq` (`𝒯[(1 - y²)^{1/2}](x) = x`),
  `hasHilbertTransformAt_chebyshevT_div_sqrt`
  (`𝒯[T_n(y) (1 - y²)^{-1/2}](x) = -U_{n-1}(x)`),
  `hasHilbertTransformAt_sqrt_mul_chebyshevU`
  (`𝒯[(1 - y²)^{1/2} U_{n-1}(y)](x) = T_n(x)`),
  and `not_injective_finiteHilbertTransform` for every `p < 2`.
* Admitted: a.e. existence and `L^p` boundedness, the Legendre relation, and the
  Tricomi inversion of the airfoil equation.

Sources: King, *Hilbert Transforms*, Vol. 1, Chapter 11, (11.2), p. 521, (11.9)–(11.18),
pp. 522–524, §11.4, (11.53)–(11.63), pp. 530–531; Tricomi, *Integral Equations*, §4.3.
The values `𝒯[1]` and `𝒯[yf]` reuse `SFIT.Hilbert.hasHilbertTransformAt_indicator_Icc` and
`SFIT.Hilbert.HasHilbertTransformAt.smul_id`.
-/

public section

open MeasureTheory Filter Set Polynomial
open intervalIntegral hiding integral_indicator
open scoped Real ENNReal Topology Interval
open Real

namespace SFIT.Stieltjes

open SFIT.Hilbert (HasHilbertTransformAt hilbertTruncated hasHilbertTransformAt_iff)

/-! ### Synopsis 9.12 -/

/-- Synopsis 9.12: `𝒯[1](x) = π⁻¹ log((1 + x)/(1 - x))` for `-1 < x < 1`, the principal value
existing. GAPS entry 9.12; King, *Hilbert Transforms*, Vol. 1, (11.9), p. 522. -/
theorem hasHilbertTransformAt_indicator_one {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ))
      (π⁻¹ * Real.log ((1 + x) / (1 - x))) x := by
  have h := SFIT.Hilbert.hasHilbertTransformAt_indicator_Icc (a := -1) (b := 1) (x := x)
    (by norm_num) (by linarith [hx.1]) (by linarith [hx.2])
  rw [abs_of_pos (by linarith [hx.1] : 0 < x - -1), abs_of_neg (by linarith [hx.2] : x - 1 < 0),
    sub_neg_eq_add, add_comm, neg_sub] at h
  exact (SFIT.Hilbert.hasHilbertTransformAt_congr_ae
    (indicator_ae_eq_of_ae_eq_set Ioo_ae_eq_Icc)).2 h

/-- Synopsis 9.12: if `f ∈ L¹(-1, 1)` and `𝒯f(x) = L`, then
`𝒯[y f](x) = x L - π⁻¹ ∫_{-1}^1 f`. GAPS entry 9.12; King, *Hilbert Transforms*, Vol. 1,
(11.18), p. 524. -/
theorem HasHilbertTransformAt.indicator_mul_id {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo (-1) 1))
    {L x : ℝ} (h : HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator f) L x) :
    HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun y => y * f y)
      (x * L - π⁻¹ * ∫ y in (-1 : ℝ)..1, f y) x := by
  have h' := h.smul_id ((integrable_indicator_iff measurableSet_Ioo).2 hf)
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num)] at h'
  convert h' using 1
  funext y
  by_cases hy : y ∈ Ioo (-1 : ℝ) 1 <;> simp [hy]

/-- Synopsis 9.12: for `f ∈ L^p(-1, 1)`, `1 ≤ p < ∞`, the principal value `𝒯f(x)` exists for
almost every `x`. GAPS entry 9.12; King, *Hilbert Transforms*, Vol. 1, §11.2, p. 521. -/
theorem ae_hasHilbertTransformAt_indicator {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {f : ℝ → ℝ}
    (hf : MemLp f p (volume.restrict (Ioo (-1) 1))) :
    ∀ᵐ x, ∃ L, HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator f) L x := by
  sorry

/-- Synopsis 9.12: for `1 < p < ∞`, `𝒯` is bounded on `L^p(-1, 1)`. GAPS entry 9.12; King,
*Hilbert Transforms*, Vol. 1, §11.2, p. 521. -/
theorem exists_eLpNorm_finiteHilbertTransform_le {p : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : ℝ → ℝ, MemLp f p (volume.restrict (Ioo (-1) 1)) →
      eLpNorm (finiteHilbertTransform f) p (volume.restrict (Ioo (-1) 1)) ≤
        C * eLpNorm f p (volume.restrict (Ioo (-1) 1)) := by
  sorry

/-- GAPS entry 9.12: `s(y) = √((1 - y) / (1 + y))` on the cut. -/
private noncomputable def sqrtDivOneAdd (y : ℝ) : ℝ := √((1 - y) / (1 + y))

/-- GAPS entry 9.12: defining formula of `sqrtDivOneAdd`. -/
private theorem sqrtDivOneAdd_apply (y : ℝ) :
    sqrtDivOneAdd y = √((1 - y) / (1 + y)) := rfl

/-- GAPS entry 9.12: `s(y) > 0` for `y ∈ (-1, 1)`. -/
private theorem sqrtDivOneAdd_pos {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    0 < sqrtDivOneAdd y := by
  rw [sqrtDivOneAdd_apply]
  exact sqrt_pos.2 (div_pos (by linarith [hy.2]) (by linarith [hy.1]))

/-- GAPS entry 9.12: `s(y)² = (1 - y) / (1 + y)`. -/
private theorem sq_sqrtDivOneAdd {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    sqrtDivOneAdd y ^ 2 = (1 - y) / (1 + y) := by
  rw [sqrtDivOneAdd_apply, sq_sqrt]
  exact div_nonneg (by linarith [hy.2]) (by linarith [hy.1])

/-- GAPS entry 9.12: `√(1 - y²) = (1 + y) s(y)` for `y ∈ (-1, 1)`. -/
private theorem sqrt_one_sub_sq_eq_mul_sqrtDivOneAdd {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    √(1 - y ^ 2) = (1 + y) * sqrtDivOneAdd y := by
  have hy1 : 0 < 1 + y := by linarith [hy.1]
  have hfac : 1 - y ^ 2 = (1 + y) ^ 2 * ((1 - y) / (1 + y)) := by
    field_simp
    ring
  rw [sqrtDivOneAdd_apply, hfac, sqrt_mul (sq_nonneg (1 + y)), sqrt_sq_eq_abs,
    abs_of_pos hy1]

/-- GAPS entry 9.12: `s` is injective on `(-1, 1)`. -/
private theorem sqrtDivOneAdd_eq_iff {y z : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1)
    (hz : z ∈ Ioo (-1 : ℝ) 1) : sqrtDivOneAdd y = sqrtDivOneAdd z ↔ y = z := by
  constructor
  · intro h
    have hsq := congrArg (fun t : ℝ => t ^ 2) h
    rw [sq_sqrtDivOneAdd hy, sq_sqrtDivOneAdd hz] at hsq
    have hy1 : 1 + y ≠ 0 := by linarith [hy.1]
    have hz1 : 1 + z ≠ 0 := by linarith [hz.1]
    rw [div_eq_div_iff hy1 hz1] at hsq
    linarith
  · rintro rfl
    rfl

/-- GAPS entry 9.12: derivative of `(1 - t) / (1 + t)`. -/
private theorem hasDerivAt_one_sub_div_one_add {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t => (1 - t) / (1 + t)) (-2 / (1 + y) ^ 2) y := by
  have hy1 : 1 + y ≠ 0 := by linarith [hy.1]
  have hnum : HasDerivAt (fun t : ℝ => 1 - t) (-1) y := by
    simpa [zero_sub] using (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id' y)
  have hden : HasDerivAt (fun t : ℝ => 1 + t) (1 : ℝ) y := by
    simpa [zero_add] using (hasDerivAt_const y (1 : ℝ)).fun_add (hasDerivAt_id' y)
  refine (hnum.div hden hy1).congr_deriv ?_
  field_simp
  ring

/-- GAPS entry 9.12: `s'(y) = -1 / ((1 + y)² s(y))`. -/
private theorem hasDerivAt_sqrtDivOneAdd {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt sqrtDivOneAdd (-1 / ((1 + y) ^ 2 * sqrtDivOneAdd y)) y := by
  have hy1 : 1 + y ≠ 0 := by linarith [hy.1]
  have hpos : (1 - y) / (1 + y) ≠ 0 :=
    (div_pos (by linarith [hy.2]) (by linarith [hy.1])).ne'
  have hs : sqrtDivOneAdd y ≠ 0 := (sqrtDivOneAdd_pos hy).ne'
  have h := (hasDerivAt_one_sub_div_one_add hy).sqrt hpos
  have h' : HasDerivAt sqrtDivOneAdd
      ((-2 / (1 + y) ^ 2) / (2 * √((1 - y) / (1 + y)))) y :=
    h.congr_of_eventuallyEq (Eventually.of_forall fun t => (sqrtDivOneAdd_apply t).symm)
  refine h'.congr_deriv ?_
  rw [sqrtDivOneAdd_apply]
  field_simp [hy1, hs]

/-- GAPS entry 9.12: `s(y)² - s(x)² = 2(x - y) / ((1 + y)(1 + x))`. -/
private theorem sq_sqrtDivOneAdd_sub {x y : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hy : y ∈ Ioo (-1 : ℝ) 1) :
    sqrtDivOneAdd y ^ 2 - sqrtDivOneAdd x ^ 2 =
      2 * (x - y) / ((1 + y) * (1 + x)) := by
  rw [sq_sqrtDivOneAdd hy, sq_sqrtDivOneAdd hx]
  have hy1 : 1 + y ≠ 0 := by linarith [hy.1]
  have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
  rw [div_sub_div _ _ hy1 hx1]
  congr 1
  ring

/-- GAPS entry 9.12: logarithm of the ratio `(s(y) - s(x)) / (s(y) + s(x))`. -/
private noncomputable def logSqrtDivRatio (x y : ℝ) : ℝ :=
  Real.log ((sqrtDivOneAdd y - sqrtDivOneAdd x) /
    (sqrtDivOneAdd y + sqrtDivOneAdd x))

/-- GAPS entry 9.12: the logarithmic derivative is the finite Hilbert kernel. -/
private theorem hasDerivAt_logSqrtDivRatio {x y : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hy : y ∈ Ioo (-1 : ℝ) 1) (hxy : y ≠ x) :
    HasDerivAt (fun t => logSqrtDivRatio x t)
      (-√(1 - x ^ 2) / (√(1 - y ^ 2) * (x - y))) y := by
  set s : ℝ → ℝ := sqrtDivOneAdd
  set a : ℝ := s x
  have hs := hasDerivAt_sqrtDivOneAdd hy
  have hsy : 0 < s y := sqrtDivOneAdd_pos hy
  have ha : 0 < a := sqrtDivOneAdd_pos hx
  have hden : s y + a ≠ 0 := by linarith
  have hnum : s y - a ≠ 0 := by
    intro h
    exact hxy ((sqrtDivOneAdd_eq_iff hy hx).1 (sub_eq_zero.1 h))
  have hsub : HasDerivAt (fun t => s t - a) (-1 / ((1 + y) ^ 2 * s y)) y := by
    simpa [sub_zero] using hs.fun_sub (hasDerivAt_const y a)
  have hadd : HasDerivAt (fun t => s t + a) (-1 / ((1 + y) ^ 2 * s y)) y := by
    simpa [add_zero] using hs.fun_add (hasDerivAt_const y a)
  have hdiv := (hsub.fun_div hadd hden).log (div_ne_zero hnum hden)
  have hlog : HasDerivAt (fun t => logSqrtDivRatio x t)
      (((-1 / ((1 + y) ^ 2 * s y)) * (s y + a) -
          (s y - a) * (-1 / ((1 + y) ^ 2 * s y))) / (s y + a) ^ 2 /
        ((s y - a) / (s y + a))) y := by
    simpa [logSqrtDivRatio, s, a, sub_zero, add_zero] using hdiv
  refine hlog.congr_deriv ?_
  have hsq : s y ^ 2 - a ^ 2 = 2 * (x - y) / ((1 + y) * (1 + x)) :=
    sq_sqrtDivOneAdd_sub hx hy
  have hy1 : 1 + y ≠ 0 := by linarith [hy.1]
  have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
  have hdiff : s y ^ 2 - a ^ 2 ≠ 0 := by
    rw [hsq]
    exact div_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.2 hxy.symm))
      (mul_ne_zero hy1 hx1)
  have halg : ((-1 / ((1 + y) ^ 2 * s y)) * (s y + a) -
      (s y - a) * (-1 / ((1 + y) ^ 2 * s y))) / (s y + a) ^ 2 /
      ((s y - a) / (s y + a)) =
      (-1 / ((1 + y) ^ 2 * s y)) * (2 * a) / (s y ^ 2 - a ^ 2) := by
    field_simp [hden, hnum]
    ring
  rw [halg, hsq, sqrt_one_sub_sq_eq_mul_sqrtDivOneAdd hx,
    sqrt_one_sub_sq_eq_mul_sqrtDivOneAdd hy]
  dsimp only [s, a]
  field_simp [hsy.ne', ha.ne', hy1, hx1, sub_ne_zero.2 hxy.symm, two_ne_zero]

/-- GAPS entry 9.12: a tendsto of a composition is the tendsto of the lambda. -/
private theorem tendsto_comp_eq {α β γ : Type*} {f : β → γ} {g : α → β}
    {l : Filter α} {l' : Filter γ} (h : Tendsto (f ∘ g) l l') :
    Tendsto (fun x => f (g x)) l l' := by
  have hfun : f ∘ g = fun x => f (g x) := by
    ext x
    rw [Function.comp_apply]
  rwa [hfun] at h

/-- GAPS entry 9.12: quotient of two real tendstos, as a lambda. -/
private theorem tendsto_div_of_tendsto {α : Type*} {f g : α → ℝ} {l : Filter α} {a b : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hb : b ≠ 0) :
    Tendsto (fun x => f x / g x) l (𝓝 (a / b)) := by
  have hinv := hg.inv₀ hb
  have h := hf.mul hinv
  have hlim : a * b⁻¹ = a / b := div_eq_mul_inv a b
  rw [hlim] at h
  have hfun : (fun x => f x * (g x)⁻¹) = fun x => f x / g x := by
    ext x
    rw [div_eq_mul_inv]
  rwa [hfun] at h

/-- GAPS entry 9.12: `ε ↦ c - ε` tends to `c` at `0`. -/
private theorem tendsto_sub_self (c : ℝ) :
    Tendsto (fun ε : ℝ => c - ε) (𝓝 (0 : ℝ)) (𝓝 c) := by
  have hsub : Tendsto (fun ε : ℝ => c - ε) (𝓝 0) (𝓝 (c - 0)) :=
    (tendsto_const_nhds (x := c)).sub (tendsto_id (x := 𝓝 (0 : ℝ)))
  rwa [sub_zero] at hsub

/-- GAPS entry 9.12: `ε ↦ c + ε` tends to `c` at `0`. -/
private theorem tendsto_add_self (c : ℝ) :
    Tendsto (fun ε : ℝ => c + ε) (𝓝 (0 : ℝ)) (𝓝 c) := by
  have hadd : Tendsto (fun ε : ℝ => c + ε) (𝓝 0) (𝓝 (c + 0)) :=
    (tendsto_const_nhds (x := c)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
  rwa [add_zero] at hadd

/-- GAPS entry 9.12: `s(y) → +∞` as `y → -1` from the right. -/
private theorem tendsto_sqrtDivOneAdd_atTop_left :
    Tendsto sqrtDivOneAdd (𝓝[>] (-1 : ℝ)) atTop := by
  have hshift : Tendsto (fun y : ℝ => 1 + y) (𝓝[>] (-1)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hlim : (1 : ℝ) + -1 = 0 := by norm_num
      rw [← hlim]
      exact ((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_id (x := 𝓝 (-1 : ℝ)))).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      rw [mem_Ioi] at hy ⊢
      linarith
  have hinv : Tendsto (fun y : ℝ => (1 + y)⁻¹) (𝓝[>] (-1)) atTop :=
    tendsto_comp_eq (tendsto_inv_nhdsGT_zero.comp hshift)
  have hnum : Tendsto (fun y : ℝ => 1 - y) (𝓝[>] (-1)) (𝓝 (2 : ℝ)) := by
    have hlim : (1 : ℝ) - -1 = 2 := by norm_num
    rw [← hlim]
    exact ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_id (x := 𝓝 (-1 : ℝ)))).mono_left nhdsWithin_le_nhds
  have hprod := hnum.pos_mul_atTop (by norm_num : (0 : ℝ) < 2) hinv
  have hfun : (fun y : ℝ => (1 - y) * (1 + y)⁻¹) = fun y => (1 - y) / (1 + y) := by
    ext y
    rw [div_eq_mul_inv]
  have hratio : Tendsto (fun y : ℝ => (1 - y) / (1 + y)) (𝓝[>] (-1)) atTop := by
    rwa [hfun] at hprod
  have hs := tendsto_comp_eq (Real.tendsto_sqrt_atTop.comp hratio)
  have hsqrt : (fun y : ℝ => √((1 - y) / (1 + y))) = sqrtDivOneAdd := by
    ext y
    rw [sqrtDivOneAdd_apply]
  rwa [hsqrt] at hs

/-- GAPS entry 9.12: the antiderivative tends to `0` at the left endpoint. -/
private theorem tendsto_logSqrtDivRatio_left {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (fun y => logSqrtDivRatio x y) (𝓝[>] (-1)) (𝓝 0) := by
  set a := sqrtDivOneAdd x
  have ha : 0 < a := sqrtDivOneAdd_pos hx
  have hs := tendsto_sqrtDivOneAdd_atTop_left
  have hinv : Tendsto (fun y => (sqrtDivOneAdd y)⁻¹) (𝓝[>] (-1)) (𝓝 0) :=
    tendsto_comp_eq (tendsto_inv_atTop_zero.comp hs)
  have hmul : Tendsto (fun y => a * (sqrtDivOneAdd y)⁻¹) (𝓝[>] (-1)) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := a)).mul hinv
    rwa [mul_zero] at h
  have hL : Tendsto (fun y => 1 - a * (sqrtDivOneAdd y)⁻¹) (𝓝[>] (-1)) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hmul
    rwa [sub_zero] at h
  have hR : Tendsto (fun y => 1 + a * (sqrtDivOneAdd y)⁻¹) (𝓝[>] (-1)) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add hmul
    rwa [add_zero] at h
  have hdiv : Tendsto (fun y => (1 - a * (sqrtDivOneAdd y)⁻¹) /
      (1 + a * (sqrtDivOneAdd y)⁻¹)) (𝓝[>] (-1)) (𝓝 1) := by
    have h := tendsto_div_of_tendsto hL hR one_ne_zero
    rwa [div_self one_ne_zero] at h
  have hrew : (fun y => (sqrtDivOneAdd y - a) / (sqrtDivOneAdd y + a)) =ᶠ[𝓝[>] (-1)]
      fun y => (1 - a * (sqrtDivOneAdd y)⁻¹) / (1 + a * (sqrtDivOneAdd y)⁻¹) := by
    filter_upwards [hs.eventually (eventually_ne_atTop (0 : ℝ))] with y hy
    field_simp [hy]
  have hratio := hdiv.congr' hrew.symm
  have hlog := tendsto_comp_eq ((Real.continuousAt_log one_ne_zero).tendsto.comp hratio)
  rw [Real.log_one] at hlog
  have hfun : (fun y => Real.log ((sqrtDivOneAdd y - a) / (sqrtDivOneAdd y + a))) =
      fun y => logSqrtDivRatio x y := by
    ext y
    rw [logSqrtDivRatio]
  rwa [hfun] at hlog

/-- GAPS entry 9.12: the antiderivative tends to `0` at the right endpoint. -/
private theorem tendsto_logSqrtDivRatio_right {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (fun y => logSqrtDivRatio x y) (𝓝[<] 1) (𝓝 0) := by
  set a := sqrtDivOneAdd x
  have ha : 0 < a := sqrtDivOneAdd_pos hx
  have hnum : Tendsto (fun y : ℝ => 1 - y) (𝓝[<] 1) (𝓝 0) := by
    have hlim : (1 : ℝ) - 1 = 0 := sub_self _
    rw [← hlim]
    exact ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_id (x := 𝓝 (1 : ℝ)))).mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun y : ℝ => 1 + y) (𝓝[<] 1) (𝓝 (2 : ℝ)) := by
    have hlim : (1 : ℝ) + 1 = 2 := by norm_num
    rw [← hlim]
    exact ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_id (x := 𝓝 (1 : ℝ)))).mono_left nhdsWithin_le_nhds
  have hratio : Tendsto (fun y : ℝ => (1 - y) / (1 + y)) (𝓝[<] 1) (𝓝 0) := by
    have h := tendsto_div_of_tendsto hnum hden two_ne_zero
    rwa [zero_div] at h
  have hs : Tendsto sqrtDivOneAdd (𝓝[<] 1) (𝓝 0) := by
    have h := tendsto_comp_eq ((Real.continuous_sqrt.tendsto 0).comp hratio)
    rw [Real.sqrt_zero] at h
    have hfun : (fun y => √((1 - y) / (1 + y))) = sqrtDivOneAdd := by
      ext y
      rw [sqrtDivOneAdd_apply]
    rwa [hfun] at h
  have hquot : Tendsto (fun y => (sqrtDivOneAdd y - a) / (sqrtDivOneAdd y + a))
      (𝓝[<] 1) (𝓝 (-1)) := by
    have h := tendsto_div_of_tendsto (hs.sub (tendsto_const_nhds (x := a)))
      (hs.add (tendsto_const_nhds (x := a))) (by rw [zero_add]; exact ha.ne')
    have hlim : (0 - a) / (0 + a) = -1 := by
      rw [zero_sub, zero_add, neg_div_self ha.ne']
    rwa [hlim] at h
  have hlog := tendsto_comp_eq
    ((Real.continuousAt_log (neg_ne_zero.2 one_ne_zero)).tendsto.comp hquot)
  rw [Real.log_neg_eq_log, Real.log_one] at hlog
  have hfun : (fun y => Real.log ((sqrtDivOneAdd y - a) / (sqrtDivOneAdd y + a))) =
      fun y => logSqrtDivRatio x y := by
    ext y
    rw [logSqrtDivRatio]
  rwa [hfun] at hlog

/-- GAPS entry 9.12: ratio of the squared shifts across `x`. -/
private theorem sq_sqrtDivOneAdd_shift_ratio {x ε : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hε : 0 < ε) (hεx : ε < 1 - x) (hεn : ε < 1 + x) :
    (sqrtDivOneAdd (x + ε) ^ 2 - sqrtDivOneAdd x ^ 2) /
        (sqrtDivOneAdd (x - ε) ^ 2 - sqrtDivOneAdd x ^ 2) =
      -((1 + x - ε) / (1 + x + ε)) := by
  have hxp : x + ε ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith⟩
  have hxm : x - ε ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith [hx.2]⟩
  rw [sq_sqrtDivOneAdd_sub hx hxp, sq_sqrtDivOneAdd_sub hx hxm]
  have hnump : 2 * (x - (x + ε)) = -(2 * ε) := by ring
  have hdenp : (1 + (x + ε)) * (1 + x) = (1 + x) * (1 + x + ε) := by ring
  have hnumm : 2 * (x - (x - ε)) = 2 * ε := by ring
  have hdenm : (1 + (x - ε)) * (1 + x) = (1 + x) * (1 + x - ε) := by ring
  rw [hnump, hdenp, hnumm, hdenm, div_div_div_eq]
  have hε0 : (2 : ℝ) * ε ≠ 0 := mul_ne_zero two_ne_zero hε.ne'
  calc
    -(2 * ε) * ((1 + x) * (1 + x - ε)) / (((1 + x) * (1 + x + ε)) * (2 * ε))
      = -(2 * ε) * ((1 + x) * (1 + x - ε)) / ((2 * ε) * ((1 + x) * (1 + x + ε))) := by
        rw [mul_comm ((1 + x) * (1 + x + ε)) (2 * ε)]
    _ = (-(2 * ε) / (2 * ε)) *
        (((1 + x) * (1 + x - ε)) / ((1 + x) * (1 + x + ε))) := by
        rw [← div_mul_div_comm]
    _ = -1 * ((1 + x - ε) / (1 + x + ε)) := by
        rw [neg_div_self hε0, mul_div_mul_left _ _ (by linarith [hx.1])]
    _ = -((1 + x - ε) / (1 + x + ε)) := by
        rw [neg_one_mul]

/-- GAPS entry 9.12: closed form of the antiderivative increment across `x`. -/
private theorem logSqrtDivRatio_sub_eq {x ε : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (hε : 0 < ε)
    (hεx : ε < 1 - x) (hεn : ε < 1 + x) :
    logSqrtDivRatio x (x + ε) - logSqrtDivRatio x (x - ε) =
      Real.log ((1 + x - ε) / (1 + x + ε)) +
        2 * Real.log ((sqrtDivOneAdd (x - ε) + sqrtDivOneAdd x) /
          (sqrtDivOneAdd (x + ε) + sqrtDivOneAdd x)) := by
  have hxp : x + ε ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith⟩
  have hxm : x - ε ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith [hx.2]⟩
  set a := sqrtDivOneAdd x
  set sp := sqrtDivOneAdd (x + ε)
  set sm := sqrtDivOneAdd (x - ε)
  have ha : 0 < a := sqrtDivOneAdd_pos hx
  have hsp : 0 < sp := sqrtDivOneAdd_pos hxp
  have hsm : 0 < sm := sqrtDivOneAdd_pos hxm
  have hsp_ne : sp ≠ a := by
    intro h
    have := (sqrtDivOneAdd_eq_iff hxp hx).1 h
    linarith
  have hsm_ne : sm ≠ a := by
    intro h
    have := (sqrtDivOneAdd_eq_iff hxm hx).1 h
    linarith
  have hdenp : sp + a ≠ 0 := by linarith
  have hdenm : sm + a ≠ 0 := by linarith
  have hfracp : (sp - a) / (sp + a) = (sp ^ 2 - a ^ 2) / (sp + a) ^ 2 := by
    rw [div_eq_div_iff hdenp (pow_ne_zero 2 hdenp), pow_two, sq_sub_sq]
    ring
  have hfracm : (sm - a) / (sm + a) = (sm ^ 2 - a ^ 2) / (sm + a) ^ 2 := by
    rw [div_eq_div_iff hdenm (pow_ne_zero 2 hdenm), pow_two, sq_sub_sq]
    ring
  have hArg : (sp - a) / (sp + a) ≠ 0 := div_ne_zero (sub_ne_zero.2 hsp_ne) hdenp
  have hBne : (sm - a) / (sm + a) ≠ 0 := div_ne_zero (sub_ne_zero.2 hsm_ne) hdenm
  have hquot : ((sp - a) / (sp + a)) / ((sm - a) / (sm + a)) =
      -(((1 + x - ε) / (1 + x + ε)) * ((sm + a) / (sp + a)) ^ 2) := by
    rw [hfracp, hfracm, div_div_div_eq, mul_comm ((sp + a) ^ 2) (sm ^ 2 - a ^ 2),
      ← div_mul_div_comm, ← div_pow, sq_sqrtDivOneAdd_shift_ratio hx hε hεx hεn, ← neg_mul]
  have hu : 0 < (1 + x - ε) / (1 + x + ε) := div_pos (by linarith) (by linarith)
  have hv : 0 < (sm + a) / (sp + a) := div_pos (by linarith) (by linarith)
  rw [logSqrtDivRatio, logSqrtDivRatio, ← Real.log_div hArg hBne, hquot, Real.log_neg_eq_log,
    Real.log_mul hu.ne' (pow_ne_zero 2 hv.ne'), pow_two, Real.log_mul hv.ne' hv.ne', two_mul]

/-- GAPS entry 9.12: the antiderivative increment tends to `0` with the truncation. -/
private theorem tendsto_logSqrtDivRatio_sub {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (fun ε => logSqrtDivRatio x (x + ε) - logSqrtDivRatio x (x - ε))
      (𝓝[>] 0) (𝓝 0) := by
  set a := sqrtDivOneAdd x
  have hδ : 0 < min (1 - x) (1 + x) := lt_min (by linarith [hx.2]) (by linarith [hx.1])
  have hcont : ContinuousAt sqrtDivOneAdd x := (hasDerivAt_sqrtDivOneAdd hx).continuousAt
  have hsm : Tendsto (fun ε : ℝ => sqrtDivOneAdd (x - ε)) (𝓝 0) (𝓝 a) :=
    tendsto_comp_eq (hcont.tendsto.comp (tendsto_sub_self x))
  have hsp : Tendsto (fun ε : ℝ => sqrtDivOneAdd (x + ε)) (𝓝 0) (𝓝 a) :=
    tendsto_comp_eq (hcont.tendsto.comp (tendsto_add_self x))
  have ha : 0 < a := sqrtDivOneAdd_pos hx
  have hratio : Tendsto (fun ε => (sqrtDivOneAdd (x - ε) + a) / (sqrtDivOneAdd (x + ε) + a))
      (𝓝 0) (𝓝 1) := by
    have h := tendsto_div_of_tendsto (hsm.add (tendsto_const_nhds (x := a)))
      (hsp.add (tendsto_const_nhds (x := a))) (by linarith : a + a ≠ 0)
    have hlim : (a + a) / (a + a) = 1 := div_self (by linarith : a + a ≠ 0)
    rwa [hlim] at h
  have hlogR : Tendsto (fun ε => Real.log ((sqrtDivOneAdd (x - ε) + a) /
      (sqrtDivOneAdd (x + ε) + a))) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto _ (𝓝[>] (0 : ℝ)) _ :=
      tendsto_comp_eq ((Real.continuousAt_log one_ne_zero).tendsto.comp
        (hratio.mono_left nhdsWithin_le_nhds))
    rwa [Real.log_one] at h
  have hlin : Tendsto (fun ε : ℝ => (1 + x - ε) / (1 + x + ε)) (𝓝 0) (𝓝 1) := by
    have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
    have h := tendsto_div_of_tendsto
      ((tendsto_const_nhds (x := 1 + x)).sub (tendsto_id (x := 𝓝 (0 : ℝ))))
      ((tendsto_const_nhds (x := 1 + x)).add (tendsto_id (x := 𝓝 (0 : ℝ))))
      (by rw [add_zero]; exact hx1)
    have hlim : (1 + x - 0) / (1 + x + 0) = 1 := by rw [sub_zero, add_zero, div_self hx1]
    rwa [hlim] at h
  have hlogL : Tendsto (fun ε => Real.log ((1 + x - ε) / (1 + x + ε))) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto _ (𝓝[>] (0 : ℝ)) _ :=
      tendsto_comp_eq ((Real.continuousAt_log one_ne_zero).tendsto.comp
        (hlin.mono_left nhdsWithin_le_nhds))
    rwa [Real.log_one] at h
  have hsum : Tendsto (fun ε => Real.log ((1 + x - ε) / (1 + x + ε)) +
      2 * Real.log ((sqrtDivOneAdd (x - ε) + a) / (sqrtDivOneAdd (x + ε) + a)))
      (𝓝[>] 0) (𝓝 0) := by
    have h := hlogL.add (hlogR.const_mul 2)
    have hlim : (0 : ℝ) + 2 * 0 = 0 := by ring
    rwa [hlim] at h
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε ⟨hε, hεm⟩
  exact (logSqrtDivRatio_sub_eq hx hε (lt_of_lt_of_le hεm (min_le_left _ _))
    (lt_of_lt_of_le hεm (min_le_right _ _))).symm

/-- GAPS entry 9.12: `(√(1 - y²))⁻¹` is interval integrable on `(-1, 1)`. -/
private theorem intervalIntegrable_inv_sqrt_one_sub_sq :
    IntervalIntegrable (fun y => (√(1 - y ^ 2))⁻¹) volume (-1) 1 := by
  refine intervalIntegrable_deriv_of_nonneg (g := Real.arcsin)
    (g' := fun y => (√(1 - y ^ 2))⁻¹)
    (Real.continuous_arcsin.continuousOn.mono (subset_univ _)) ?_ ?_
  · intro y hy
    rw [min_eq_left (by norm_num : (-1 : ℝ) ≤ 1),
      max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)] at hy
    refine (hasDerivAt_arcsin (by linarith [hy.1]) (by linarith [hy.2])).congr_deriv ?_
    rw [one_div]
  · intro _ _
    exact inv_nonneg.2 (sqrt_nonneg _)

/-- GAPS entry 9.12: `∫_{-1}^1 (√(1 - y²))⁻¹ dy = π`. -/
private theorem integral_inv_sqrt_one_sub_sq :
    ∫ y in (-1 : ℝ)..1, (√(1 - y ^ 2))⁻¹ = π := by
  rw [integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num : (-1 : ℝ) < 1)
    (fun y hy => (hasDerivAt_arcsin (by linarith [hy.1]) (by linarith [hy.2])).congr_deriv
      (by rw [one_div]))
    intervalIntegrable_inv_sqrt_one_sub_sq
    ((Real.continuous_arcsin.tendsto (-1)).mono_left nhdsWithin_le_nhds)
    ((Real.continuous_arcsin.tendsto 1).mono_left nhdsWithin_le_nhds),
    Real.arcsin_one, Real.arcsin_neg_one]
  ring

/-- GAPS entry 9.12: the singular weight is integrable on the left truncation. -/
private theorem intervalIntegrable_invSqrt_div_left {x ε : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hε : 0 < ε) (hεn : ε < 1 + x) :
    IntervalIntegrable (fun y => (√(1 - y ^ 2))⁻¹ / (x - y)) volume (-1) (x - ε) := by
  have hle : (-1 : ℝ) ≤ x - ε := by linarith
  have hsub : [[-1, x - ε]] ⊆ [[(-1 : ℝ), 1]] := by
    rw [uIcc_of_le hle, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Icc_subset_Icc_right (by linarith [hx.2])
  have hcont : ContinuousOn (fun y => (x - y)⁻¹) [[-1, x - ε]] := by
    refine ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id) ?_
    intro y hy
    rw [uIcc_of_le hle, mem_Icc] at hy
    exact ne_of_gt (by linarith [hy.2, hε] : 0 < x - y)
  simpa [div_eq_mul_inv] using
    (intervalIntegrable_inv_sqrt_one_sub_sq.mono_set hsub).mul_continuousOn hcont

/-- GAPS entry 9.12: the singular weight is integrable on the right truncation. -/
private theorem intervalIntegrable_invSqrt_div_right {x ε : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hε : 0 < ε) (hεx : ε < 1 - x) :
    IntervalIntegrable (fun y => (√(1 - y ^ 2))⁻¹ / (x - y)) volume (x + ε) 1 := by
  have hle : x + ε ≤ 1 := by linarith
  have hsub : [[x + ε, 1]] ⊆ [[(-1 : ℝ), 1]] := by
    rw [uIcc_of_le hle, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Icc_subset_Icc_left (by linarith [hx.1])
  have hcont : ContinuousOn (fun y => (x - y)⁻¹) [[x + ε, 1]] := by
    refine ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id) ?_
    intro y hy
    rw [uIcc_of_le hle, mem_Icc] at hy
    exact ne_of_lt (by linarith [hy.1, hε] : x - y < 0)
  simpa [div_eq_mul_inv] using
    (intervalIntegrable_inv_sqrt_one_sub_sq.mono_set hsub).mul_continuousOn hcont

/-- GAPS entry 9.12: `0 < √(1 - x²)` for `x ∈ (-1, 1)`. -/
private theorem sqrt_one_sub_sq_pos {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    0 < √(1 - x ^ 2) := by
  refine sqrt_pos.2 ?_
  have h : 0 < (1 - x) * (1 + x) := mul_pos (by linarith [hx.2]) (by linarith [hx.1])
  have hsq : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  linarith

/-- GAPS entry 9.12: left truncated integral of the inverse square root. -/
private theorem integral_invSqrt_div_left {x ε : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (hε : 0 < ε)
    (hεn : ε < 1 + x) :
    ∫ y in (-1 : ℝ)..(x - ε), (√(1 - y ^ 2))⁻¹ / (x - y) =
      -logSqrtDivRatio x (x - ε) / √(1 - x ^ 2) := by
  have hxε : x - ε ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith [hx.2, hε]⟩
  have hne : x - ε ≠ x := by linarith
  have hg := intervalIntegrable_invSqrt_div_left hx hε hεn
  have hsqrt : √(1 - x ^ 2) ≠ 0 := (sqrt_one_sub_sq_pos hx).ne'
  have heq : (fun y => -√(1 - x ^ 2) / (√(1 - y ^ 2) * (x - y))) =
      fun y => -√(1 - x ^ 2) * ((√(1 - y ^ 2))⁻¹ / (x - y)) := by
    ext y
    by_cases hs : √(1 - y ^ 2) = 0
    · simp [hs]
    · field_simp [hs]
  have hint : IntervalIntegrable
      (fun y => -√(1 - x ^ 2) / (√(1 - y ^ 2) * (x - y))) volume (-1) (x - ε) := by
    rw [heq]
    exact hg.const_mul _
  have hftc := integral_eq_sub_of_hasDerivAt_of_tendsto (by linarith : (-1 : ℝ) < x - ε)
    (fun y hy => hasDerivAt_logSqrtDivRatio hx ⟨hy.1, by linarith [hy.2, hx.2]⟩
      (by linarith [hy.2, hε]))
    hint (tendsto_logSqrtDivRatio_left hx)
    ((hasDerivAt_logSqrtDivRatio hx hxε hne).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have heq2 : (fun y => (√(1 - y ^ 2))⁻¹ / (x - y)) =
      fun y => (-√(1 - x ^ 2))⁻¹ *
        (-√(1 - x ^ 2) / (√(1 - y ^ 2) * (x - y))) := by
    ext y
    by_cases hs : √(1 - y ^ 2) = 0
    · simp [hs]
    · field_simp [hs, hsqrt]
  rw [heq2, intervalIntegral.integral_const_mul, hftc, sub_zero]
  field_simp [hsqrt]

/-- GAPS entry 9.12: right truncated integral of the inverse square root. -/
private theorem integral_invSqrt_div_right {x ε : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (hε : 0 < ε)
    (hεx : ε < 1 - x) :
    ∫ y in (x + ε)..1, (√(1 - y ^ 2))⁻¹ / (x - y) =
      logSqrtDivRatio x (x + ε) / √(1 - x ^ 2) := by
  have hxε : x + ε ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1, hε], by linarith⟩
  have hne : x + ε ≠ x := by linarith
  have hg := intervalIntegrable_invSqrt_div_right hx hε hεx
  have hsqrt : √(1 - x ^ 2) ≠ 0 := (sqrt_one_sub_sq_pos hx).ne'
  have heq : (fun y => -√(1 - x ^ 2) / (√(1 - y ^ 2) * (x - y))) =
      fun y => -√(1 - x ^ 2) * ((√(1 - y ^ 2))⁻¹ / (x - y)) := by
    ext y
    by_cases hs : √(1 - y ^ 2) = 0
    · simp [hs]
    · field_simp [hs]
  have hint : IntervalIntegrable
      (fun y => -√(1 - x ^ 2) / (√(1 - y ^ 2) * (x - y))) volume (x + ε) 1 := by
    rw [heq]
    exact hg.const_mul _
  have hftc := integral_eq_sub_of_hasDerivAt_of_tendsto (by linarith : x + ε < 1)
    (fun y hy => hasDerivAt_logSqrtDivRatio hx ⟨by linarith [hy.1, hx.1], hy.2⟩
      (by linarith [hy.1, hε]))
    hint
    ((hasDerivAt_logSqrtDivRatio hx hxε hne).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_logSqrtDivRatio_right hx)
  have heq2 : (fun y => (√(1 - y ^ 2))⁻¹ / (x - y)) =
      fun y => (-√(1 - x ^ 2))⁻¹ *
        (-√(1 - x ^ 2) / (√(1 - y ^ 2) * (x - y))) := by
    ext y
    by_cases hs : √(1 - y ^ 2) = 0
    · simp [hs]
    · field_simp [hs, hsqrt]
  rw [heq2, intervalIntegral.integral_const_mul, hftc]
  field_simp [hsqrt]
  ring

/-- GAPS entry 9.12: the two truncated pieces of `{|x - y| > ε} ∩ (-1, 1)`. -/
private theorem truncationSet_eq_two_Ioo {x ε : ℝ} (hε : 0 < ε) (hεx : ε < 1 - x)
    (hεn : ε < 1 + x) :
    {y : ℝ | ε < |x - y|} ∩ Ioo (-1) 1 = Ioo (-1) (x - ε) ∪ Ioo (x + ε) 1 := by
  ext y
  simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, mem_union, lt_abs]
  constructor
  · rintro ⟨hor, hy1, hy2⟩
    rcases hor with h | h
    · exact Or.inl ⟨hy1, by linarith⟩
    · exact Or.inr ⟨by linarith, hy2⟩
  · rintro (⟨hy1, hy2⟩ | ⟨hy1, hy2⟩)
    · exact ⟨Or.inl (by linarith), hy1, by linarith⟩
    · exact ⟨Or.inr (by linarith), by linarith, hy2⟩

/-- GAPS entry 9.12: truncated Hilbert integral of an indicator, split at `x ± ε`. -/
private theorem hilbertTruncated_indicator_two_Ioo {g : ℝ → ℝ} {x ε : ℝ} (hε : 0 < ε)
    (hεx : ε < 1 - x) (hεn : ε < 1 + x)
    (hgL : IntervalIntegrable (fun y => g y / (x - y)) volume (-1) (x - ε))
    (hgR : IntervalIntegrable (fun y => g y / (x - y)) volume (x + ε) 1) :
    hilbertTruncated ((Ioo (-1 : ℝ) 1).indicator g) ε x =
      π⁻¹ * ((∫ y in (-1 : ℝ)..(x - ε), g y / (x - y)) +
        ∫ y in (x + ε)..1, g y / (x - y)) := by
  rw [hilbertTruncated, smul_eq_mul]
  congr 1
  have hpt : ∀ y, (x - y)⁻¹ • (Ioo (-1 : ℝ) 1).indicator g y =
      (Ioo (-1 : ℝ) 1).indicator (fun y => (x - y)⁻¹ * g y) y := by
    intro y
    by_cases hy : y ∈ Ioo (-1 : ℝ) 1
    · rw [smul_eq_mul, indicator_of_mem hy, indicator_of_mem hy]
    · rw [smul_eq_mul, indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]
  simp only [hpt]
  rw [setIntegral_indicator measurableSet_Ioo, truncationSet_eq_two_Ioo hε hεx hεn]
  have hdisj : Disjoint (Ioo (-1 : ℝ) (x - ε)) (Ioo (x + ε) 1) :=
    disjoint_left.2 fun y hy1 hy2 => by linarith [hy1.2, hy2.1]
  have hL : IntegrableOn (fun y => (x - y)⁻¹ * g y) (Ioo (-1) (x - ε)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at hgL
    refine (hgL.mono_set Ioo_subset_Ioc_self).congr_fun ?_ measurableSet_Ioo
    intro y _
    dsimp only
    rw [div_eq_mul_inv, mul_comm]
  have hR : IntegrableOn (fun y => (x - y)⁻¹ * g y) (Ioo (x + ε) 1) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at hgR
    refine (hgR.mono_set Ioo_subset_Ioc_self).congr_fun ?_ measurableSet_Ioo
    intro y _
    dsimp only
    rw [div_eq_mul_inv, mul_comm]
  rw [setIntegral_union hdisj measurableSet_Ioo hL hR]
  have hIL : ∫ y in Ioo (-1) (x - ε), (x - y)⁻¹ * g y =
      ∫ y in (-1 : ℝ)..(x - ε), g y / (x - y) := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun y _ => ?_
    rw [div_eq_mul_inv, mul_comm]
  have hIR : ∫ y in Ioo (x + ε) 1, (x - y)⁻¹ * g y =
      ∫ y in (x + ε)..1, g y / (x - y) := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun y _ => ?_
    rw [div_eq_mul_inv, mul_comm]
  rw [hIL, hIR]

/-- Synopsis 9.12: `𝒯[(1 - y²)^{-1/2}](x) = 0` for `-1 < x < 1`. GAPS entry 9.12; King,
*Hilbert Transforms*, Vol. 1, (11.11), p. 523. -/
theorem hasHilbertTransformAt_indicator_inv_sqrt_one_sub_sq {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun y => (√(1 - y ^ 2))⁻¹) 0 x := by
  rw [hasHilbertTransformAt_iff]
  have hδ : 0 < min (1 - x) (1 + x) := lt_min (by linarith [hx.2]) (by linarith [hx.1])
  have hsqrt : √(1 - x ^ 2) ≠ 0 := (sqrt_one_sub_sq_pos hx).ne'
  have hlim := (tendsto_logSqrtDivRatio_sub hx).const_mul (π⁻¹ / √(1 - x ^ 2))
  rw [mul_zero] at hlim
  refine Tendsto.congr' ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε ⟨hε, hεm⟩
  have hεx : ε < 1 - x := lt_of_lt_of_le hεm (min_le_left _ _)
  have hεn : ε < 1 + x := lt_of_lt_of_le hεm (min_le_right _ _)
  rw [hilbertTruncated_indicator_two_Ioo hε hεx hεn
      (intervalIntegrable_invSqrt_div_left hx hε hεn)
      (intervalIntegrable_invSqrt_div_right hx hε hεx),
    integral_invSqrt_div_left hx hε hεn, integral_invSqrt_div_right hx hε hεx]
  field_simp [hsqrt]
  ring

/-- GAPS entry 9.12: algebraic reduction of the square-root kernel. -/
private theorem sqrt_one_sub_sq_div_sub_eq {x y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (hxy : y ≠ x) :
    √(1 - y ^ 2) / (x - y) =
      (x + y) / √(1 - y ^ 2) + (1 - x ^ 2) * ((√(1 - y ^ 2))⁻¹ / (x - y)) := by
  have hs : √(1 - y ^ 2) ≠ 0 := (sqrt_one_sub_sq_pos hy).ne'
  field_simp [hs, sub_ne_zero.2 hxy.symm]
  rw [sq_sqrt (le_of_lt (sqrt_pos.mp (sqrt_one_sub_sq_pos hy)))]
  ring

/-- GAPS entry 9.12: derivative of `x arcsin y - √(1 - y²)`. -/
private theorem hasDerivAt_mul_arcsin_sub_sqrt {x y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t => x * Real.arcsin t - √(1 - t ^ 2))
      ((x + y) / √(1 - y ^ 2)) y := by
  have hs : √(1 - y ^ 2) ≠ 0 := (sqrt_one_sub_sq_pos hy).ne'
  have hsq : 1 - y ^ 2 ≠ 0 := (sqrt_pos.mp (sqrt_one_sub_sq_pos hy)).ne'
  have hy2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by
    simpa [pow_one] using hasDerivAt_pow 2 y
  have hinner : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * y)) y := by
    simpa [zero_sub] using (hasDerivAt_const y (1 : ℝ)).fun_sub hy2
  have hsqDeriv : -(2 * y) / (2 * √(1 - y ^ 2)) = -y / √(1 - y ^ 2) := by
    field_simp [hs]
  have harcDeriv : x * (1 / √(1 - y ^ 2)) = x / √(1 - y ^ 2) := by
    field_simp [hs]
  have hsqrt := (hinner.sqrt hsq).congr_deriv hsqDeriv
  have harc :=
    ((hasDerivAt_arcsin (by linarith [hy.1]) (by linarith [hy.2])).const_mul x).congr_deriv
      harcDeriv
  refine (harc.sub hsqrt).congr_deriv ?_
  field_simp [hs]
  ring

/-- GAPS entry 9.12: `(x + y) / √(1 - y²)` is interval integrable on `(-1, 1)`. -/
private theorem intervalIntegrable_mul_id_div_sqrt (x : ℝ) :
    IntervalIntegrable (fun y => (x + y) / √(1 - y ^ 2)) volume (-1) 1 := by
  simpa [div_eq_mul_inv] using
    intervalIntegrable_inv_sqrt_one_sub_sq.continuousOn_mul
      ((continuous_id.const_add x).continuousOn.mono (subset_univ _))

/-- GAPS entry 9.12: `x arcsin y - √(1 - y²)` tends to `x (-π/2)` at `-1`. -/
private theorem tendsto_mul_arcsin_sub_sqrt_left (x : ℝ) :
    Tendsto (fun t => x * Real.arcsin t - √(1 - t ^ 2)) (𝓝[>] (-1)) (𝓝 (x * -(π / 2))) := by
  have harc : Tendsto Real.arcsin (𝓝[>] (-1)) (𝓝 (Real.arcsin (-1))) :=
    (Real.continuous_arcsin.tendsto (-1)).mono_left nhdsWithin_le_nhds
  rw [Real.arcsin_neg_one] at harc
  have hmul := (tendsto_const_nhds (x := x)).mul harc
  have hsq : Tendsto (fun t : ℝ => 1 - t ^ 2) (𝓝[>] (-1 : ℝ)) (𝓝 (0 : ℝ)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ((continuous_pow 2).tendsto (-1 : ℝ))
    have hlim : (1 : ℝ) - (-1 : ℝ) ^ 2 = 0 := by norm_num
    rw [hlim] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hsqrt := tendsto_comp_eq ((Real.continuous_sqrt.tendsto (0 : ℝ)).comp hsq)
  rw [Real.sqrt_zero] at hsqrt
  have hsub := hmul.sub hsqrt
  have hlim : x * -(π / 2) - 0 = x * -(π / 2) := sub_zero _
  rw [hlim] at hsub
  exact hsub

/-- GAPS entry 9.12: `x arcsin y - √(1 - y²)` tends to `x (π/2)` at `1`. -/
private theorem tendsto_mul_arcsin_sub_sqrt_right (x : ℝ) :
    Tendsto (fun t => x * Real.arcsin t - √(1 - t ^ 2)) (𝓝[<] 1) (𝓝 (x * (π / 2))) := by
  have harc : Tendsto Real.arcsin (𝓝[<] (1 : ℝ)) (𝓝 (Real.arcsin 1)) :=
    (Real.continuous_arcsin.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  rw [Real.arcsin_one] at harc
  have hmul := (tendsto_const_nhds (x := x)).mul harc
  have hsq : Tendsto (fun t : ℝ => 1 - t ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ((continuous_pow 2).tendsto (1 : ℝ))
    have hlim : (1 : ℝ) - (1 : ℝ) ^ 2 = 0 := by norm_num
    rw [hlim] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hsqrt := tendsto_comp_eq ((Real.continuous_sqrt.tendsto (0 : ℝ)).comp hsq)
  rw [Real.sqrt_zero] at hsqrt
  have hsub := hmul.sub hsqrt
  have hlim : x * (π / 2) - 0 = x * (π / 2) := sub_zero _
  rw [hlim] at hsub
  exact hsub

/-- GAPS entry 9.12: `∫_{-1}^1 (x + y) / √(1 - y²) dy = π x`. -/
private theorem integral_mul_id_div_sqrt (x : ℝ) :
    ∫ y in (-1 : ℝ)..1, (x + y) / √(1 - y ^ 2) = π * x := by
  rw [integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num : (-1 : ℝ) < 1)
    (fun y hy => hasDerivAt_mul_arcsin_sub_sqrt hy) (intervalIntegrable_mul_id_div_sqrt x)
    (tendsto_mul_arcsin_sub_sqrt_left x) (tendsto_mul_arcsin_sub_sqrt_right x)]
  ring

/-- GAPS entry 9.12: the gap of `(x + y) / √(1 - y²)` around `x` is `O(ε)`. -/
private theorem tendsto_integral_gap_div_sqrt {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (fun ε => ∫ y in (x - ε)..(x + ε), (x + y) / √(1 - y ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  set δ : ℝ := min (x + 1) (1 - x) / 2
  have hδ : 0 < δ := by
    have hmin : 0 < min (x + 1) (1 - x) := lt_min (by linarith [hx.1]) (by linarith [hx.2])
    positivity
  have hδL : -1 < x - δ := by
    have hle : δ ≤ (x + 1) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith
  have hδR : x + δ < 1 := by
    have hle : δ ≤ (1 - x) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith
  have hcont : ContinuousOn (fun y => (x + y) / √(1 - y ^ 2)) (Icc (x - δ) (x + δ)) := by
    refine ContinuousOn.div ((continuous_id.const_add x).continuousOn.mono (subset_univ _))
      (Real.continuous_sqrt.comp_continuousOn
        ((continuous_const.sub (continuous_id.pow 2)).continuousOn.mono (subset_univ _))) ?_
    intro y hy
    have hyI : y ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hy.1, hδL], by linarith [hy.2, hδR]⟩
    exact (sqrt_one_sub_sq_pos hyI).ne'
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := x - δ) (b := x + δ)).exists_bound_of_continuousOn hcont
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun ε => (2 * M) * ε)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hδ] with ε ⟨hε, hεδ⟩
    refine le_trans (norm_integral_le_of_norm_le_const (a := x - ε) (b := x + ε) (C := M)
      (fun y hy => ?_)) ?_
    · rw [uIoc_of_le (by linarith : x - ε ≤ x + ε), mem_Ioc] at hy
      exact hM y ⟨by linarith [hy.1, hεδ], by linarith [hy.2, hεδ]⟩
    · rw [show (x + ε) - (x - ε) = 2 * ε by ring, abs_of_pos (by linarith : 0 < 2 * ε)]
      exact le_of_eq (by ring)
  · have h : Tendsto (fun ε => (2 * M) * ε) (𝓝[>] (0 : ℝ)) (𝓝 ((2 * M) * 0)) :=
      ((tendsto_const_nhds (x := 2 * M)).mul
        (tendsto_id (x := 𝓝 (0 : ℝ)))).mono_left nhdsWithin_le_nhds
    rwa [mul_zero] at h

/-- GAPS entry 9.12: square-root kernel on an interval that does not contain `x`. -/
private theorem integral_sqrt_div_on {x a b : ℝ} (hab : a ≤ b)
    (ha : -1 ≤ a) (hb : b ≤ 1) (hsep : ∀ y ∈ Ioo a b, y ≠ x)
    (hg : IntervalIntegrable (fun y => (√(1 - y ^ 2))⁻¹ / (x - y)) volume a b) :
    ∫ y in a..b, √(1 - y ^ 2) / (x - y) =
      (∫ y in a..b, (x + y) / √(1 - y ^ 2)) +
        (1 - x ^ 2) * ∫ y in a..b, (√(1 - y ^ 2))⁻¹ / (x - y) := by
  have hsub : [[a, b]] ⊆ [[(-1 : ℝ), 1]] := by
    rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Icc_subset_Icc ha hb
  have hk := (intervalIntegrable_mul_id_div_sqrt x).mono_set hsub
  have hcongr := integral_congr_Ioo_of_le (μ := volume)
    (f := fun y => √(1 - y ^ 2) / (x - y))
    (g := fun y => (x + y) / √(1 - y ^ 2) +
      (1 - x ^ 2) * ((√(1 - y ^ 2))⁻¹ / (x - y))) hab
    (fun y hy => sqrt_one_sub_sq_div_sub_eq
      ⟨lt_of_le_of_lt ha (mem_Ioo.mp hy).1, lt_of_lt_of_le (mem_Ioo.mp hy).2 hb⟩ (hsep y hy))
  rw [hcongr, intervalIntegral.integral_add hk (hg.const_mul (1 - x ^ 2)),
    intervalIntegral.integral_const_mul]

/-- GAPS entry 9.12: excising a gap from `∫ (x + y) / √(1 - y²)`. -/
private theorem integral_mul_id_div_sqrt_sub_gap {x ε : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hε : 0 < ε) (hεx : ε < 1 - x) (hεn : ε < 1 + x) :
    (∫ y in (-1 : ℝ)..(x - ε), (x + y) / √(1 - y ^ 2)) +
        ∫ y in (x + ε)..1, (x + y) / √(1 - y ^ 2) =
      π * x - ∫ y in (x - ε)..(x + ε), (x + y) / √(1 - y ^ 2) := by
  have hk := intervalIntegrable_mul_id_div_sqrt x
  have hkL := hk.mono_set (by
    rw [uIcc_of_le (by linarith : (-1 : ℝ) ≤ x - ε), uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Icc_subset_Icc_right (le_of_lt (lt_trans (by linarith : x - ε < x) hx.2)))
  have hkG := hk.mono_set (by
    rw [uIcc_of_le (by linarith : x - ε ≤ x + ε), uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Icc_subset_Icc (by linarith) (by linarith))
  have hkR := hk.mono_set (by
    rw [uIcc_of_le (by linarith : x + ε ≤ 1), uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Icc_subset_Icc_left (le_of_lt (lt_trans hx.1 (by linarith : x < x + ε))))
  have h1 := integral_add_adjacent_intervals hkL hkG
  have h2 := integral_add_adjacent_intervals (hkL.trans hkG) hkR
  have hsum : (∫ y in (-1 : ℝ)..(x - ε), (x + y) / √(1 - y ^ 2)) +
      (∫ y in (x + ε)..1, (x + y) / √(1 - y ^ 2)) +
      ∫ y in (x - ε)..(x + ε), (x + y) / √(1 - y ^ 2) =
      ∫ y in (-1 : ℝ)..1, (x + y) / √(1 - y ^ 2) := by
    rw [add_assoc,
      add_comm (∫ y in (x + ε)..1, (x + y) / √(1 - y ^ 2))
        (∫ y in (x - ε)..(x + ε), (x + y) / √(1 - y ^ 2)),
      ← add_assoc, h1, h2]
  rw [eq_sub_of_add_eq hsum, integral_mul_id_div_sqrt x]

/-- GAPS entry 9.12: the square-root kernel is integrable on the left truncation. -/
private theorem intervalIntegrable_sqrt_div_left {x ε : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hε : 0 < ε) (hεn : ε < 1 + x) :
    IntervalIntegrable (fun y => √(1 - y ^ 2) / (x - y)) volume (-1) (x - ε) := by
  have hk := (intervalIntegrable_mul_id_div_sqrt x).mono_set (by
    rw [uIcc_of_le (by linarith : (-1 : ℝ) ≤ x - ε), uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Icc_subset_Icc_right (by linarith [hx.2]))
  have hsum := hk.add ((intervalIntegrable_invSqrt_div_left hx hε hεn).const_mul (1 - x ^ 2))
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : (-1 : ℝ) ≤ x - ε)
    (by finiteness) (by finiteness)]
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : (-1 : ℝ) ≤ x - ε)
    (by finiteness) (by finiteness)] at hsum
  refine hsum.congr_fun (fun y hy => ?_) measurableSet_Ioo
  rw [mem_Ioo] at hy
  exact (sqrt_one_sub_sq_div_sub_eq ⟨by linarith, by linarith [hy.2, hx.2]⟩
    (by linarith [hy.2, hε])).symm

/-- GAPS entry 9.12: the square-root kernel is integrable on the right truncation. -/
private theorem intervalIntegrable_sqrt_div_right {x ε : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hε : 0 < ε) (hεx : ε < 1 - x) :
    IntervalIntegrable (fun y => √(1 - y ^ 2) / (x - y)) volume (x + ε) 1 := by
  have hk := (intervalIntegrable_mul_id_div_sqrt x).mono_set (by
    rw [uIcc_of_le (by linarith : x + ε ≤ 1), uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Icc_subset_Icc_left (by linarith [hx.1]))
  have hsum := hk.add ((intervalIntegrable_invSqrt_div_right hx hε hεx).const_mul (1 - x ^ 2))
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : x + ε ≤ 1)
    (by finiteness) (by finiteness)]
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : x + ε ≤ 1)
    (by finiteness) (by finiteness)] at hsum
  refine hsum.congr_fun (fun y hy => ?_) measurableSet_Ioo
  rw [mem_Ioo] at hy
  exact (sqrt_one_sub_sq_div_sub_eq ⟨by linarith [hy.1, hx.1], hy.2⟩
    (by linarith [hy.1, hε])).symm

/-- Synopsis 9.12: `𝒯[(1 - y²)^{1/2}](x) = x` for `-1 < x < 1`. GAPS entry 9.12; King,
*Hilbert Transforms*, Vol. 1, (11.12), p. 523. -/
theorem hasHilbertTransformAt_indicator_sqrt_one_sub_sq {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun y => √(1 - y ^ 2)) x x := by
  rw [hasHilbertTransformAt_iff]
  have hδ : 0 < min (1 - x) (1 + x) := lt_min (by linarith [hx.2]) (by linarith [hx.1])
  have hsqrt : √(1 - x ^ 2) ≠ 0 := (sqrt_one_sub_sq_pos hx).ne'
  have hgap := tendsto_integral_gap_div_sqrt hx
  have hdiff := (tendsto_logSqrtDivRatio_sub hx).const_mul ((1 - x ^ 2) / √(1 - x ^ 2))
  rw [mul_zero] at hdiff
  have hinside := ((tendsto_const_nhds (x := π * x)).sub hgap).add hdiff
  have hlim : (π * x - 0) + 0 = π * x := by ring
  rw [hlim] at hinside
  have hscaled := hinside.const_mul π⁻¹
  have hπ : π⁻¹ * (π * x) = x := by
    rw [← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul]
  rw [hπ] at hscaled
  refine Tendsto.congr' ?_ hscaled
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε ⟨hε, hεm⟩
  have hεx : ε < 1 - x := lt_of_lt_of_le hεm (min_le_left _ _)
  have hεn : ε < 1 + x := lt_of_lt_of_le hεm (min_le_right _ _)
  have hL := integral_sqrt_div_on (by linarith : (-1 : ℝ) ≤ x - ε) (by norm_num) (by linarith)
    (fun y hy => by
      rw [mem_Ioo] at hy
      linarith [hy.2]) (intervalIntegrable_invSqrt_div_left hx hε hεn)
  have hR := integral_sqrt_div_on (by linarith : x + ε ≤ 1) (by linarith) (by norm_num)
    (fun y hy => by
      rw [mem_Ioo] at hy
      linarith [hy.1]) (intervalIntegrable_invSqrt_div_right hx hε hεx)
  symm
  rw [hilbertTruncated_indicator_two_Ioo hε hεx hεn
      (intervalIntegrable_sqrt_div_left hx hε hεn)
      (intervalIntegrable_sqrt_div_right hx hε hεx),
    hL, hR, integral_invSqrt_div_left hx hε hεn, integral_invSqrt_div_right hx hε hεx]
  rw [← integral_mul_id_div_sqrt_sub_gap hx hε hεx hεn]
  field_simp [hsqrt]
  ring

/-- GAPS entry 9.12: `y ↦ (1 + y) ^ r` is interval integrable on `(-1, 1)` for `r > -1`. -/
private theorem intervalIntegrable_one_add_rpow {r : ℝ} (hr : -1 < r) :
    IntervalIntegrable (fun y => (1 + y) ^ r) volume (-1) 1 := by
  have h := (intervalIntegrable_rpow' (a := (0 : ℝ)) (b := (2 : ℝ)) hr).comp_add_right (1 : ℝ)
  have h0 : (0 : ℝ) - 1 = -1 := by ring
  have h1 : (2 : ℝ) - 1 = 1 := by ring
  rw [h0, h1] at h
  have hfun : (fun y : ℝ => (y + 1) ^ r) = fun y => (1 + y) ^ r := by
    ext y
    rw [add_comm]
  rwa [hfun] at h

/-- GAPS entry 9.12: `y ↦ (1 - y) ^ r` is interval integrable on `(-1, 1)` for `r > -1`. -/
private theorem intervalIntegrable_one_sub_rpow {r : ℝ} (hr : -1 < r) :
    IntervalIntegrable (fun y => (1 - y) ^ r) volume (-1) 1 := by
  have h := (intervalIntegrable_rpow' (a := (0 : ℝ)) (b := (2 : ℝ)) hr).comp_sub_left (1 : ℝ)
  have h1 : (1 : ℝ) - 0 = 1 := by ring
  have h2 : (1 : ℝ) - 2 = -1 := by ring
  rw [h1, h2] at h
  exact h.symm

/-- GAPS entry 9.12: `y ↦ (1 - |y|) ^ r` is interval integrable on `(-1, 1)` for `r > -1`. -/
private theorem intervalIntegrable_one_sub_abs_rpow {r : ℝ} (hr : -1 < r) :
    IntervalIntegrable (fun y => (1 - |y|) ^ r) volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hL : IntegrableOn (fun y => (1 - |y|) ^ r) (Ioc (-1 : ℝ) 0) := by
    have h0 : IntegrableOn (fun y => (1 + y) ^ r) (Ioc (-1 : ℝ) (0 : ℝ)) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
      exact (intervalIntegrable_one_add_rpow hr).mono_set (by
        rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact Icc_subset_Icc_right (by norm_num))
    refine h0.congr_fun (fun y hy => ?_) measurableSet_Ioc
    rw [mem_Ioc] at hy
    rw [abs_of_nonpos hy.2, sub_neg_eq_add]
  have hR : IntegrableOn (fun y => (1 - |y|) ^ r) (Ioc (0 : ℝ) 1) := by
    have h0 : IntegrableOn (fun y => (1 - y) ^ r) (Ioc (0 : ℝ) (1 : ℝ)) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact (intervalIntegrable_one_sub_rpow hr).mono_set (by
        rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact Icc_subset_Icc_left (by norm_num))
    refine h0.congr_fun (fun y hy => ?_) measurableSet_Ioc
    rw [mem_Ioc] at hy
    rw [abs_of_nonneg hy.1.le]
  rw [← Set.Ioc_union_Ioc_eq_Ioc (a := (-1 : ℝ)) (b := (0 : ℝ)) (c := (1 : ℝ))
    (by norm_num) (by norm_num)]
  exact hL.union hR

/-- GAPS entry 9.12: the inverse-square-root power is bounded by `(1 - |y|)^{-q/2}`. -/
private theorem inv_sqrt_norm_rpow_le {q y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) (hq : 0 ≤ q) :
    ‖‖(√(1 - y ^ 2))⁻¹‖ ^ q‖ ≤ (1 - |y|) ^ (-q / 2) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q),
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (sqrt_nonneg _)), Real.sqrt_eq_rpow,
    ← Real.rpow_neg (le_of_lt (sqrt_pos.mp (sqrt_one_sub_sq_pos hy))) (1 / 2),
    ← Real.rpow_mul (le_of_lt (sqrt_pos.mp (sqrt_one_sub_sq_pos hy))) (-(1 / 2)) q]
  have hbase : 0 < 1 - |y| := by
    rw [sub_pos]
    exact abs_lt.2 ⟨hy.1, hy.2⟩
  have hle : 1 - |y| ≤ 1 - y ^ 2 := by
    have hfac : 1 - y ^ 2 = (1 - |y|) * (1 + |y|) := by
      rw [← sq_abs]
      ring
    rw [hfac]
    nlinarith [abs_nonneg y]
  have hexp : -(1 / 2) * q = -q / 2 := by ring
  rw [hexp]
  exact Real.rpow_le_rpow_of_nonpos hbase hle (by linarith : -q / 2 ≤ 0)

/-- GAPS entry 9.12: `(1 - y²)^{-1/2}` lies in `L^p(-1, 1)` for every `p < 2`, including `p = 0`. -/
private theorem memLp_inv_sqrt_one_sub_sq {p : ℝ≥0∞} (hp : p < 2) :
    MemLp (fun y => (√(1 - y ^ 2))⁻¹) p (volume.restrict (Ioo (-1 : ℝ) (1 : ℝ))) := by
  have hcont : ContinuousOn (fun y => (√(1 - y ^ 2))⁻¹) (Ioo (-1 : ℝ) (1 : ℝ)) := by
    refine ContinuousOn.inv₀ (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.sub (continuousOn_id.pow 2))) ?_
    intro y hy
    exact (sqrt_one_sub_sq_pos hy).ne'
  by_cases hp0 : p = 0
  · rw [hp0, memLp_zero_iff_aestronglyMeasurable]
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  · have hp_top : p ≠ ∞ := (lt_of_lt_of_le hp le_top).ne
    have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have h2 : (2 : ℝ) = (2 : ℝ≥0∞).toReal := by simp
    have hq2 : p.toReal < 2 := by
      rw [h2]
      exact (ENNReal.toReal_lt_toReal hp_top (by simp)).2 hp
    set q := p.toReal
    have hint := intervalIntegrable_one_sub_abs_rpow (r := -q / 2) (by linarith)
    rw [← integrable_norm_rpow_iff (hcont.aestronglyMeasurable measurableSet_Ioo) hp0 hp_top]
    have hdom : Integrable (fun y : ℝ => (1 - |y|) ^ (-q / 2))
        (volume.restrict (Ioo (-1 : ℝ) (1 : ℝ))) := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)
        (by finiteness) (by finiteness)] at hint
      exact hint.integrable
    have hφ : AEStronglyMeasurable (fun y : ℝ => ‖(√(1 - y ^ 2))⁻¹‖ ^ q)
        (volume.restrict (Ioo (-1 : ℝ) (1 : ℝ))) := by
      have hrpow := hcont.rpow_const (p := q)
        fun y hy => Or.inl (inv_ne_zero (sqrt_one_sub_sq_pos hy).ne')
      refine (hrpow.aestronglyMeasurable measurableSet_Ioo).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y _
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (sqrt_nonneg _))]
    refine hdom.mono' hφ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact inv_sqrt_norm_rpow_le hy hq0.le

/-- Synopsis 9.12: `𝒯` is not injective on `L^p(-1, 1)` for `1 ≤ p < 2`: there is a nonzero
`f ∈ L^p(-1, 1)` (namely `(1 - y²)^{-1/2}`) with `𝒯f = 0` on `(-1, 1)`. GAPS entry 9.12; King,
*Hilbert Transforms*, Vol. 1, §11.2, p. 523. -/
theorem not_injective_finiteHilbertTransform {p : ℝ≥0∞} (hp : p < 2) :
    ∃ f : ℝ → ℝ, MemLp f p (volume.restrict (Ioo (-1) 1)) ∧
      ¬ (f =ᵐ[volume.restrict (Ioo (-1) 1)] 0) ∧
      ∀ x ∈ Ioo (-1 : ℝ) 1, HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator f) 0 x := by
  refine ⟨fun y => (√(1 - y ^ 2))⁻¹, memLp_inv_sqrt_one_sub_sq hp, ?_, fun x hx =>
    hasHilbertTransformAt_indicator_inv_sqrt_one_sub_sq hx⟩
  intro h0
  have hint := integral_eq_zero_of_ae h0
  have heq : ∫ y in Ioo (-1 : ℝ) 1, (√(1 - y ^ 2))⁻¹ =
      ∫ y in (-1 : ℝ)..1, (√(1 - y ^ 2))⁻¹ := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
  exact Real.pi_ne_zero <| by
    rw [← integral_inv_sqrt_one_sub_sq, ← heq]
    exact hint

/-! ### Synopsis 9.13 -/

/-- GAPS entry 9.13, synopsis 9.13: a continuous numerator over `√(1 - y²)` is interval
integrable on `(-1, 1)`. -/
private theorem intervalIntegrable_div_sqrt_of_continuousOn {g : ℝ → ℝ}
    (hg : ContinuousOn g [[(-1 : ℝ), 1]]) :
    IntervalIntegrable (fun y => g y / √(1 - y ^ 2)) volume (-1) 1 := by
  simpa [div_eq_mul_inv] using intervalIntegrable_inv_sqrt_one_sub_sq.continuousOn_mul hg

/-- GAPS entry 9.13, synopsis 9.13: the indicator of that quotient is integrable on `ℝ`. -/
private theorem integrable_indicator_div_sqrt_of_continuousOn {g : ℝ → ℝ}
    (hg : ContinuousOn g [[(-1 : ℝ), 1]]) :
    Integrable ((Ioo (-1 : ℝ) 1).indicator fun y => g y / √(1 - y ^ 2)) := by
  rw [integrable_indicator_iff measurableSet_Ioo]
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).1
    (intervalIntegrable_div_sqrt_of_continuousOn hg)

/-- GAPS entry 9.13, synopsis 9.13: `∫_{-1}^1 T_n(y) (1 - y²)^{-1/2} dy = 0` for `n ≠ 0`. -/
private theorem integral_chebyshevT_div_sqrt_of_ne_zero {n : ℤ} (hn : n ≠ 0) :
    ∫ y in (-1 : ℝ)..1, (Chebyshev.T ℝ n).eval y / √(1 - y ^ 2) = 0 := by
  have hEq : (fun y => (Chebyshev.T ℝ n).eval y / √(1 - y ^ 2)) =
      fun y => (Chebyshev.T ℝ n).eval y * √(1 - y ^ 2)⁻¹ := by
    ext y
    rw [div_eq_mul_inv, ← Real.sqrt_inv]
  rw [hEq, ← Chebyshev.integral_measureT]
  exact Chebyshev.integral_eval_T_real_measureT_of_ne_zero hn

/-- GAPS entry 9.13, synopsis 9.13: `T_{n+2}(y) = 2 y T_{n+1}(y) - T_n(y)`. -/
private theorem chebyshevT_eval_add_two (n : ℤ) (y : ℝ) :
    (Chebyshev.T ℝ (n + 2)).eval y =
      2 * y * (Chebyshev.T ℝ (n + 1)).eval y - (Chebyshev.T ℝ n).eval y := by
  rw [Chebyshev.T_add_two]
  simp

/-- GAPS entry 9.13, synopsis 9.13: `U_{n+1}(y) = 2 y U_n(y) - U_{n-1}(y)`. -/
private theorem chebyshevU_eval_add_one (n : ℤ) (y : ℝ) :
    (Chebyshev.U ℝ (n + 1)).eval y =
      2 * y * (Chebyshev.U ℝ n).eval y - (Chebyshev.U ℝ (n - 1)).eval y := by
  rw [Chebyshev.U_add_one]
  simp

/-- GAPS entry 9.13, synopsis 9.13: `2 T_{n+1}(x) = U_{n+1}(x) - U_{n-1}(x)`. -/
private theorem two_mul_chebyshevT_eval_eq_U_sub (n : ℤ) (x : ℝ) :
    2 * (Chebyshev.T ℝ (n + 1)).eval x =
      (Chebyshev.U ℝ (n + 1)).eval x - (Chebyshev.U ℝ (n - 1)).eval x := by
  have h := congr_arg (fun p : ℝ[X] => p.eval x)
    (Chebyshev.two_mul_T_eq_U_sub_U ℝ (n - 1))
  simp only [eval_mul, eval_sub, eval_ofNat] at h
  have hidx : n - 1 + 2 = n + 1 := by ring
  rw [hidx] at h
  exact h

/-- GAPS entry 9.13, synopsis 9.13: `√(1 - y²) U_n(y) = (T_n(y) - T_{n+2}(y)) / (2 √(1 - y²))`
on `(-1, 1)`. -/
private theorem sqrt_mul_chebyshevU_eq {n : ℤ} {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    √(1 - y ^ 2) * (Chebyshev.U ℝ n).eval y =
      ((Chebyshev.T ℝ n).eval y - (Chebyshev.T ℝ (n + 2)).eval y) /
        (2 * √(1 - y ^ 2)) := by
  have hs : √(1 - y ^ 2) ≠ 0 := (sqrt_one_sub_sq_pos hy).ne'
  have hsq : √(1 - y ^ 2) * √(1 - y ^ 2) = 1 - y ^ 2 := by
    rw [← sq, sq_sqrt (le_of_lt (sqrt_pos.mp (sqrt_one_sub_sq_pos hy)))]
  have hT : 2 * (y * (Chebyshev.T ℝ (n + 1)).eval y) =
      (Chebyshev.T ℝ (n + 2)).eval y + (Chebyshev.T ℝ n).eval y := by
    have h := congr_arg (fun p : ℝ[X] => p.eval y) (Chebyshev.T_mul_T ℝ (n + 1) 1)
    simp only [Chebyshev.T_one, eval_add, eval_mul, eval_ofNat, eval_X, mul_assoc] at h
    have hsum : n + 1 + 1 = n + 2 := by ring
    have hdiff : n + 1 - 1 = n := by ring
    rw [hsum, hdiff, mul_comm ((Chebyshev.T ℝ (n + 1)).eval y) y] at h
    exact h
  have hlin : y * (Chebyshev.T ℝ (n + 1)).eval y =
      ((Chebyshev.T ℝ (n + 2)).eval y + (Chebyshev.T ℝ n).eval y) / 2 := by
    rw [← mul_div_cancel_left₀ (y * (Chebyshev.T ℝ (n + 1)).eval y) two_ne_zero, hT]
  have hU : (1 - y ^ 2) * (Chebyshev.U ℝ n).eval y =
      y * (Chebyshev.T ℝ (n + 1)).eval y - (Chebyshev.T ℝ (n + 2)).eval y := by
    simpa using congr_arg (fun p : ℝ[X] => p.eval y)
      (Chebyshev.one_sub_X_sq_mul_U_eq_pol_in_T ℝ n)
  have hpoly : √(1 - y ^ 2) * √(1 - y ^ 2) * (Chebyshev.U ℝ n).eval y =
      ((Chebyshev.T ℝ n).eval y - (Chebyshev.T ℝ (n + 2)).eval y) / 2 := by
    rw [hsq, hU, hlin]
    ring
  refine mul_left_cancel₀ hs ?_
  calc
    √(1 - y ^ 2) * (√(1 - y ^ 2) * (Chebyshev.U ℝ n).eval y) =
        ((Chebyshev.T ℝ n).eval y - (Chebyshev.T ℝ (n + 2)).eval y) / 2 := by
      rw [← mul_assoc, hpoly]
    _ = √(1 - y ^ 2) * (((Chebyshev.T ℝ n).eval y -
        (Chebyshev.T ℝ (n + 2)).eval y) / (2 * √(1 - y ^ 2))) := by
      field_simp [hs]

/-- GAPS entry 9.13, synopsis 9.13: `𝒯[y (1 - y²)^{-1/2}](x) = -1`, the `n = 1` Chebyshev case. -/
private theorem hasHilbertTransformAt_id_div_sqrt {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun y => y / √(1 - y ^ 2)) (-1) x := by
  have hint : IntegrableOn (fun y => (√(1 - y ^ 2))⁻¹) (Ioo (-1) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).1
      intervalIntegrable_inv_sqrt_one_sub_sq
  have h := HasHilbertTransformAt.indicator_mul_id hint
    (hasHilbertTransformAt_indicator_inv_sqrt_one_sub_sq hx)
  have hval : x * 0 - π⁻¹ * ∫ y in (-1 : ℝ)..1, (√(1 - y ^ 2))⁻¹ = -1 := by
    rw [integral_inv_sqrt_one_sub_sq, mul_zero, zero_sub, inv_mul_cancel₀ Real.pi_ne_zero]
  rw [hval] at h
  simpa [div_eq_mul_inv] using h

/-- GAPS entry 9.13, synopsis 9.13: the Chebyshev recurrence on the indicator of the cut. -/
private theorem indicator_chebyshevT_add_two (n : ℕ) :
    ((2 : ℝ) • (Ioo (-1 : ℝ) 1).indicator fun y =>
        y * (Chebyshev.T ℝ (n + 1)).eval y / √(1 - y ^ 2)) +
      -((Ioo (-1 : ℝ) 1).indicator fun y =>
        (Chebyshev.T ℝ n).eval y / √(1 - y ^ 2)) =
      (Ioo (-1 : ℝ) 1).indicator fun y =>
        (Chebyshev.T ℝ (n + 2)).eval y / √(1 - y ^ 2) := by
  ext y
  by_cases hy : y ∈ Ioo (-1 : ℝ) 1
  · simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, indicator_of_mem hy, smul_eq_mul]
    rw [chebyshevT_eval_add_two (n : ℤ) y]
    field_simp [(sqrt_one_sub_sq_pos hy).ne']
    ring
  · simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, indicator_of_notMem hy, smul_zero,
      neg_zero, add_zero]

/-- GAPS entry 9.13, synopsis 9.13: the Chebyshev recurrence lifts through `𝒯`. -/
private theorem hasHilbertTransformAt_chebyshevT_div_sqrt_succ {n : ℕ} {x : ℝ}
    (h0 : HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun y =>
        (Chebyshev.T ℝ n).eval y / √(1 - y ^ 2))
      (-(Chebyshev.U ℝ ((n : ℤ) - 1)).eval x) x)
    (h1 : HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun y =>
        (Chebyshev.T ℝ (n + 1)).eval y / √(1 - y ^ 2))
      (-(Chebyshev.U ℝ ((n + 1 : ℤ) - 1)).eval x) x) :
    HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun y =>
        (Chebyshev.T ℝ (n + 2)).eval y / √(1 - y ^ 2))
      (-(Chebyshev.U ℝ ((n + 2 : ℤ) - 1)).eval x) x := by
  have hidx1 : (n + 1 : ℤ) - 1 = n := by omega
  have hidx2 : (n + 2 : ℤ) - 1 = (n : ℤ) + 1 := by omega
  rw [hidx1] at h1
  rw [hidx2]
  set f1 : ℝ → ℝ := fun y => (Chebyshev.T ℝ (n + 1)).eval y / √(1 - y ^ 2)
  have hc1 : ContinuousOn (fun y => (Chebyshev.T ℝ (n + 1)).eval y) [[(-1 : ℝ), 1]] :=
    (Chebyshev.T ℝ (n + 1)).continuous.continuousOn.mono (subset_univ _)
  have hc0 : ContinuousOn (fun y => (Chebyshev.T ℝ n).eval y) [[(-1 : ℝ), 1]] :=
    (Chebyshev.T ℝ n).continuous.continuousOn.mono (subset_univ _)
  have hyc : ContinuousOn (fun y => y * (Chebyshev.T ℝ (n + 1)).eval y) [[(-1 : ℝ), 1]] :=
    (continuous_id.mul (Chebyshev.T ℝ (n + 1)).continuous).continuousOn.mono (subset_univ _)
  have hmul := HasHilbertTransformAt.indicator_mul_id
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).1
      (intervalIntegrable_div_sqrt_of_continuousOn hc1)) h1
  have hint1 : ∫ y in (-1 : ℝ)..1, f1 y = 0 := by
    simpa [f1] using integral_chebyshevT_div_sqrt_of_ne_zero (n := (n + 1 : ℤ)) (by omega)
  rw [hint1, mul_zero, sub_zero] at hmul
  have hyf : (fun y => y * f1 y) =
      fun y => y * (Chebyshev.T ℝ (n + 1)).eval y / √(1 - y ^ 2) := by
    ext y
    simp only [f1, mul_div_assoc]
  rw [hyf] at hmul
  have h2 := hmul.const_smul (2 : ℝ)
  have hadd := h2.add_of_memLp (le_rfl : (1 : ℝ≥0∞) ≤ 1) ENNReal.one_ne_top le_rfl
    ENNReal.one_ne_top
    (memLp_one_iff_integrable.2
      ((integrable_indicator_div_sqrt_of_continuousOn hyc).smul (2 : ℝ)))
    (memLp_one_iff_integrable.2
      ((integrable_indicator_div_sqrt_of_continuousOn hc0).neg)) h0.neg
  rw [indicator_chebyshevT_add_two n] at hadd
  simp only [smul_eq_mul, neg_neg] at hadd
  have hval : 2 * (x * -(Chebyshev.U ℝ (n : ℤ)).eval x) +
      (Chebyshev.U ℝ ((n : ℤ) - 1)).eval x =
      -(Chebyshev.U ℝ ((n : ℤ) + 1)).eval x := by
    rw [chebyshevU_eval_add_one (n : ℤ) x]
    ring
  rw [hval] at hadd
  exact hadd

/-- GAPS entry 9.13, synopsis 9.13: `𝒯[T_n (1 - y²)^{-1/2}](x) = -U_{n-1}(x)` for every `n`,
with the `n = 0` case the inverse-square-root weight. -/
private theorem hasHilbertTransformAt_chebyshevT_div_sqrt_nat (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun y =>
        (Chebyshev.T ℝ n).eval y / √(1 - y ^ 2))
      (-(Chebyshev.U ℝ ((n : ℤ) - 1)).eval x) x := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      simpa [Chebyshev.T_zero, Chebyshev.U_neg_one, eval_one, eval_zero, one_div] using
        hasHilbertTransformAt_indicator_inv_sqrt_one_sub_sq hx
    | 1 =>
      simpa [Chebyshev.T_one, Chebyshev.U_zero, eval_X, eval_one] using
        hasHilbertTransformAt_id_div_sqrt hx
    | n + 2 =>
      exact hasHilbertTransformAt_chebyshevT_div_sqrt_succ (ih n (by omega))
        (ih (n + 1) (by omega))

/-- Synopsis 9.13: `𝒯[T_n(y)(1 - y²)^{-1/2}](x) = -U_{n-1}(x)` for `n ≥ 1`, `-1 < x < 1`.
GAPS entry 9.13; King, *Hilbert Transforms*, Vol. 1, (11.14), p. 523. -/
theorem hasHilbertTransformAt_chebyshevT_div_sqrt {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun y =>
        (Chebyshev.T ℝ n).eval y / √(1 - y ^ 2))
      (-(Chebyshev.U ℝ (n - 1 : ℤ)).eval x) x := by
  cases n with
  | zero => cases hn
  | succ n =>
    exact hasHilbertTransformAt_chebyshevT_div_sqrt_nat (n + 1) hx

/-- GAPS entry 9.13, synopsis 9.13: `√(1 - y²) U_m` as a difference of weighted `T` on the cut. -/
private theorem indicator_sqrt_mul_chebyshevU (m : ℕ) :
    ((1 : ℝ) / 2) • ((Ioo (-1 : ℝ) 1).indicator (fun y =>
        (Chebyshev.T ℝ m).eval y / √(1 - y ^ 2)) +
      -((Ioo (-1 : ℝ) 1).indicator fun y =>
        (Chebyshev.T ℝ (m + 2)).eval y / √(1 - y ^ 2))) =
      (Ioo (-1 : ℝ) 1).indicator fun y =>
        √(1 - y ^ 2) * (Chebyshev.U ℝ (m : ℤ)).eval y := by
  ext y
  by_cases hy : y ∈ Ioo (-1 : ℝ) 1
  · simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, indicator_of_mem hy, smul_eq_mul]
    rw [sqrt_mul_chebyshevU_eq (n := (m : ℤ)) hy]
    field_simp [(sqrt_one_sub_sq_pos hy).ne']
    ring
  · simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, indicator_of_notMem hy, smul_zero,
      neg_zero, add_zero]

/-- Synopsis 9.13: `𝒯[(1 - y²)^{1/2} U_{n-1}(y)](x) = T_n(x)` for `n ≥ 1`, `-1 < x < 1`.
GAPS entry 9.13; King, *Hilbert Transforms*, Vol. 1, (11.15), p. 523. -/
theorem hasHilbertTransformAt_sqrt_mul_chebyshevU {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun y =>
        √(1 - y ^ 2) * (Chebyshev.U ℝ (n - 1 : ℤ)).eval y)
      ((Chebyshev.T ℝ n).eval x) x := by
  set m : ℕ := n - 1
  have hmZ : (m : ℤ) = (n : ℤ) - 1 := by rw [Nat.cast_sub hn]; simp
  have hca : ContinuousOn (fun y => (Chebyshev.T ℝ m).eval y) [[(-1 : ℝ), 1]] :=
    (Chebyshev.T ℝ m).continuous.continuousOn.mono (subset_univ _)
  have hcb : ContinuousOn (fun y => (Chebyshev.T ℝ (m + 2)).eval y) [[(-1 : ℝ), 1]] :=
    (Chebyshev.T ℝ (m + 2)).continuous.continuousOn.mono (subset_univ _)
  have ha := hasHilbertTransformAt_chebyshevT_div_sqrt_nat m hx
  have hb := hasHilbertTransformAt_chebyshevT_div_sqrt_nat (m + 2) hx
  have hsub := ha.add_of_memLp (le_rfl : (1 : ℝ≥0∞) ≤ 1) ENNReal.one_ne_top le_rfl
    ENNReal.one_ne_top
    (memLp_one_iff_integrable.2 (integrable_indicator_div_sqrt_of_continuousOn hca))
    (memLp_one_iff_integrable.2 (integrable_indicator_div_sqrt_of_continuousOn hcb).neg) hb.neg
  have hhalf := hsub.const_smul ((1 : ℝ) / 2)
  rw [indicator_sqrt_mul_chebyshevU m] at hhalf
  simp only [smul_eq_mul, neg_neg] at hhalf
  have hidx : ((m + 2 : ℕ) : ℤ) - 1 = (m : ℤ) + 1 := by omega
  rw [hidx] at hhalf
  have hval : ((1 : ℝ) / 2) * (-(Chebyshev.U ℝ ((m : ℤ) - 1)).eval x +
      (Chebyshev.U ℝ ((m : ℤ) + 1)).eval x) =
      (Chebyshev.T ℝ ((m : ℤ) + 1)).eval x := by
    have hcheb := two_mul_chebyshevT_eval_eq_U_sub (m : ℤ) x
    have hcomm : -(Chebyshev.U ℝ ((m : ℤ) - 1)).eval x +
        (Chebyshev.U ℝ ((m : ℤ) + 1)).eval x =
        (Chebyshev.U ℝ ((m : ℤ) + 1)).eval x -
          (Chebyshev.U ℝ ((m : ℤ) - 1)).eval x := by
      ring
    rw [hcomm, ← hcheb]
    ring
  rw [hval] at hhalf
  have hm1Z : (m : ℤ) + 1 = (n : ℤ) := by omega
  rw [hm1Z] at hhalf
  rw [← hmZ]
  exact hhalf

/-- Synopsis 9.13 (Neumann-type formula on the cut): for a polynomial `p` of degree `≤ n` and
`-1 < x < 1`, `𝒯[p P_n](x) = (2/π) p(x) 𝖰_n(x)` with
`𝖰_n(x) = ½ P_n(x) log((1 + x)/(1 - x)) - W_{n-1}(x)`,
`W_{n-1} = ∑_{j=1}^n P_{j-1} P_{n-j}/j`. The case `p = 1` is
`𝖰_n(x) = ½ p.v.∫_{-1}^1 P_n(t)/(x - t) dt`. GAPS entry 9.13; King, *Hilbert Transforms*,
Vol. 1, (11.16)–(11.17), pp. 523–524. -/
theorem hasHilbertTransformAt_mul_legendreP (n : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ n) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasHilbertTransformAt ((Ioo (-1 : ℝ) 1).indicator fun t => (p * legendreP n).eval t)
      (2 / π * p.eval x * (1 / 2 * (legendreP n).eval x * Real.log ((1 + x) / (1 - x)) -
        ∑ j ∈ Finset.Icc 1 n, (legendreP (j - 1)).eval x * (legendreP (n - j)).eval x / j)) x := by
  sorry

/-! ### Synopsis 9.15 -/

/-- Synopsis 9.15 (Tricomi, existence): for `g ∈ L^q(-1, 1)`, `q > 4/3`, and every `C`, the
function `f = C/√(1 - x²) - 𝒯[√(1 - s²) g]/√(1 - x²)` lies in `L^p(-1, 1)` for every
`1 < p < 4/3` and solves the airfoil equation `𝒯f = g` a.e. on `(-1, 1)`. GAPS entry 9.15;
King, *Hilbert Transforms*, Vol. 1, §11.4, (11.53)–(11.58), pp. 530–531. -/
theorem finiteHilbertTransform_airfoilSolution {q : ℝ≥0∞} (hq : 4 / 3 < q) {g : ℝ → ℝ}
    (hg : MemLp g q (volume.restrict (Ioo (-1) 1))) (C : ℝ) :
    (∀ p : ℝ≥0∞, 1 < p → p < 4 / 3 →
        MemLp (airfoilSolution C g) p (volume.restrict (Ioo (-1) 1))) ∧
      finiteHilbertTransform (airfoilSolution C g) =ᵐ[volume.restrict (Ioo (-1) 1)] g := by
  sorry

/-- Synopsis 9.15 (Tricomi, uniqueness up to the null solution): if `f ∈ L^p(-1, 1)`, `p > 1`,
and `𝒯f = g` a.e. on `(-1, 1)`, then `f` is the airfoil solution with
`C = π⁻¹ ∫_{-1}^1 f`. GAPS entry 9.15; King, *Hilbert Transforms*, Vol. 1, §11.4, (11.59),
p. 531. -/
theorem eq_airfoilSolution_of_finiteHilbertTransform_eq {p : ℝ≥0∞} (hp : 1 < p)
    {f g : ℝ → ℝ} (hf : MemLp f p (volume.restrict (Ioo (-1) 1)))
    (hfg : finiteHilbertTransform f =ᵐ[volume.restrict (Ioo (-1) 1)] g) :
    f =ᵐ[volume.restrict (Ioo (-1) 1)] airfoilSolution (π⁻¹ * ∫ x in (-1)..1, f x) g := by
  sorry

/-- Synopsis 9.15 (Kutta form bounded at `-1`): for `g ∈ L^q(-1, 1)`, `q > 4/3`, the function
`f = -√((1 + x)/(1 - x)) 𝒯[√((1 - y)/(1 + y)) g]` is an airfoil solution, with constant
`C = π⁻¹ ∫_{-1}^1 √((1 - y)/(1 + y)) g(y) dy`. GAPS entry 9.15; King, *Hilbert Transforms*,
Vol. 1, (11.60)–(11.62), p. 531. -/
theorem kutta_eq_airfoilSolution {q : ℝ≥0∞} (hq : 4 / 3 < q) {g : ℝ → ℝ}
    (hg : MemLp g q (volume.restrict (Ioo (-1) 1))) :
    (fun x => -√((1 + x) / (1 - x)) *
        finiteHilbertTransform (fun y => √((1 - y) / (1 + y)) * g y) x) =ᵐ[volume.restrict
      (Ioo (-1) 1)] airfoilSolution (π⁻¹ * ∫ y in (-1)..1, √((1 - y) / (1 + y)) * g y) g := by
  sorry

/-- Synopsis 9.15: if `f ∈ L^p(-1, 1)` with `p ≥ 2` and `𝒯f = g` a.e., then
`∫_{-1}^1 g (1 - y²)^{-1/2} = 0` and `f = -√(1 - x²) 𝒯[g (1 - y²)^{-1/2}]` a.e. on `(-1, 1)`.
GAPS entry 9.15; King, *Hilbert Transforms*, Vol. 1, (11.63), p. 531. -/
theorem integral_div_sqrt_eq_zero_and_eq_of_two_le {p : ℝ≥0∞} (hp : 2 ≤ p) {f g : ℝ → ℝ}
    (hf : MemLp f p (volume.restrict (Ioo (-1) 1)))
    (hfg : finiteHilbertTransform f =ᵐ[volume.restrict (Ioo (-1) 1)] g) :
    ∫ y in (-1 : ℝ)..1, g y / √(1 - y ^ 2) = 0 ∧
      f =ᵐ[volume.restrict (Ioo (-1) 1)] fun x =>
        -√(1 - x ^ 2) * finiteHilbertTransform (fun y => g y / √(1 - y ^ 2)) x := by
  sorry

/-- Synopsis 9.15: `𝒯` is injective on `L^p(-1, 1)` for `p ≥ 2`. GAPS entry 9.15; King,
*Hilbert Transforms*, Vol. 1, §11.4, p. 531. -/
theorem ae_eq_zero_of_finiteHilbertTransform_eq_zero {p : ℝ≥0∞} (hp : 2 ≤ p) {f : ℝ → ℝ}
    (hf : MemLp f p (volume.restrict (Ioo (-1) 1)))
    (h0 : finiteHilbertTransform f =ᵐ[volume.restrict (Ioo (-1) 1)] 0) :
    f =ᵐ[volume.restrict (Ioo (-1) 1)] 0 := by
  sorry

end SFIT.Stieltjes
