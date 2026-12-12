/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Hankel.Basic
public import DLMF.Bessel.FourierBessel
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import DLMF.Bessel.Lommel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Field
import Mathlib.Tactic.Module
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# The finite Hankel transform

GAPS entry 10.15; synopsis 10.15. Sources: Sneddon, §5.20 (finite Hankel transform);
Watson, §18.24 (Fourier–Bessel series); DLMF 10.22.37–38.

The orthogonality and the norm of `J_ν(k_i r)` on `(0, a)` are lean-DLMF's Lommel integrals
`DLMF.Bessel.integral_besselJ_orthogonal` and `DLMF.Bessel.integral_mul_besselJ_sq` on `(0, 1)`,
rescaled. The positive zeros enter through lean-DLMF's predicate
`DLMF.Bessel.IsPositiveBesselZeroSequence` (a definition; no admitted declaration is used).

The operator rule is integration by parts of `Δ_ν f` against `r J_ν(kr)`. Bessel's equation
makes the bulk terms `Δ_ν` and `-k²`, the zero `J_ν(α) = 0` leaves the boundary term
`a k f(a) J_{ν+1}(α)`, and the bound on `f` and `r f'` kills the endpoint at `0`.

## Main results

* `SFIT.Hankel.finiteHankelTransform_besselJ_orthogonal`,
  `SFIT.Hankel.finiteHankelTransform_besselJ_self`,
  `SFIT.Hankel.finiteHankelTransform_besselOperator` (proved).
* `SFIT.Hankel.tendsto_sum_finiteHankelTransform` (admitted).
-/

public section

open Complex MeasureTheory Set Filter
open scoped Nat Real Topology

namespace SFIT.Hankel

/-- Rescaling `∫₀^a g(r) dr = a ∫₀^1 g(at) dt`. GAPS and Synopsis 10.15. -/
private theorem integral_zero_a_eq {g : ℝ → ℂ} {a : ℝ} (ha : 0 < a) :
    ∫ r in (0 : ℝ)..a, g r = a * ∫ t in (0 : ℝ)..1, g (a * t) := by
  rw [intervalIntegral.integral_comp_mul_left _ ha.ne', mul_zero, mul_one, real_smul,
    ofReal_inv, ← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.mpr ha.ne'), one_mul]

/-- **Orthogonality of the finite Hankel kernels** (GAPS 10.15; synopsis 10.15; Sneddon (5-20-2);
DLMF 10.22.37): for `Re ν > -1`, `a > 0` and distinct positive zeros `α ≠ β` of `J_ν`,
`𝓗_{ν,a}[J_ν(β r / a)](α / a) = ∫₀^a r J_ν(α r/a) J_ν(β r/a) dr = 0`. -/
theorem finiteHankelTransform_besselJ_orthogonal {ν : ℂ} (hν : -1 < ν.re) {a α β : ℝ}
    (ha : 0 < a) (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β) (hzα : besselJ ν α = 0)
    (hzβ : besselJ ν β = 0) :
    finiteHankelTransform ν a (fun r => besselJ ν (β / a * r)) (α / a) = 0 := by
  have h := DLMF.Bessel.integral_besselJ_orthogonal hν hα hβ hαβ hzα hzβ
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  rw [finiteHankelTransform_def, integral_zero_a_eq ha, intervalIntegral.integral_congr
    (g := fun t : ℝ => (a : ℂ) * ((t : ℂ) * besselJ ν (α * t) * besselJ ν (β * t)))
    (fun t _ => by push_cast; field_simp; rw [smul_eq_mul]),
    intervalIntegral.integral_const_mul, h, mul_zero, mul_zero]

/-- **Norm of the finite Hankel kernels** (GAPS 10.15; synopsis 10.15; Sneddon (5-20-3); DLMF
10.22.38): for `Re ν > -1`, `a > 0` and a positive zero `α` of `J_ν`,
`∫₀^a r J_ν(α r/a)² dr = (a²/2) J_{ν+1}(α)²`. -/
theorem finiteHankelTransform_besselJ_self {ν : ℂ} (hν : -1 < ν.re) {a α : ℝ}
    (ha : 0 < a) (hα : 0 < α) (hzα : besselJ ν α = 0) :
    finiteHankelTransform ν a (fun r => besselJ ν (α / a * r)) (α / a) =
      (a : ℂ) ^ 2 / 2 * besselJ (ν + 1) α ^ 2 := by
  have h := DLMF.Bessel.integral_mul_besselJ_sq hν hα hzα
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  rw [finiteHankelTransform_def, integral_zero_a_eq ha, intervalIntegral.integral_congr
    (g := fun t : ℝ => (a : ℂ) * ((t : ℂ) * besselJ ν (α * t) ^ 2))
    (fun t _ => by push_cast; field_simp; rw [smul_eq_mul]; ring),
    intervalIntegral.integral_const_mul, h]
  ring

/-- **Inversion of the finite Hankel transform** (GAPS 10.15; synopsis 10.15; Sneddon
(5-20-4); Watson §18.24): let `ν > -1/2`, `a > 0`, let `j` enumerate the positive zeros of
`J_ν` increasingly, let `r^{1/2} f ∈ L¹(0, a)`, `0 < r < a`, and let `f` have bounded variation
near `r` with one-sided limits `f(r±)`. Then the partial sums of
`(2/a²) Σ_i 𝓗_{ν,a} f(j_i/a) J_ν(j_i r/a) / J_{ν+1}(j_i)²` converge to `½[f(r+) + f(r-)]`. -/
theorem tendsto_sum_finiteHankelTransform {ν : ℝ} (hν : -1 / 2 < ν) {a : ℝ}
    (ha : 0 < a) {j : ℕ → ℝ} (hj : DLMF.Bessel.IsPositiveBesselZeroSequence ν j)
    {f : ℝ → ℂ} (hf : IntegrableOn (fun r => Real.sqrt r * f r) (Ioo 0 a)) {r : ℝ}
    (hr : r ∈ Ioo 0 a) (hbv : ∃ δ > 0, BoundedVariationOn f (Icc (r - δ) (r + δ)))
    {fm fp : ℂ} (hm : Tendsto f (𝓝[<] r) (𝓝 fm)) (hp : Tendsto f (𝓝[>] r) (𝓝 fp)) :
    Tendsto (fun N => ∑ i ∈ Finset.range N, 2 / a ^ 2 *
        finiteHankelTransform ν a f (j i / a) * besselJ ν (j i / a * r) /
          besselJ (ν + 1) (j i) ^ 2) atTop (𝓝 ((fm + fp) / 2)) := by
  sorry

/-- GAPS entry 10.15. Shifting the lower parameter of `₀F₁` matches termwise differentiation.
Synopsis 10.15. -/
private theorem regularizedHGFunCoeff_zero_succ (c : ℂ) (n : ℕ) :
    ((n : ℂ) + 1) * regularizedHGFunCoeff 0 {c} (n + 1) =
      regularizedHGFunCoeff 0 {c + 1} n := by
  simp only [regularizedHGFunCoeff_zero_singleton]
  have hn : (↑n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hfact : ((n + 1)! : ℂ) = (↑n + 1) * ↑(n !) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have harg : c + ↑(n + 1) = c + 1 + ↑n := by
    rw [Nat.cast_add, Nat.cast_one]; ring
  rw [hfact, harg, mul_assoc]
  set a : ℂ := ↑n + 1
  set b : ℂ := ↑(n !) * Gamma (c + 1 + ↑n)
  change a * (a * b)⁻¹ = b⁻¹
  rw [mul_comm a b, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-- GAPS and Synopsis 10.15. `d/dw ₀F₁(; c; w) = ₀F₁(; c + 1; w)`. -/
private theorem deriv_regularized0F1_eq (c w : ℂ) :
    deriv (regularizedHGFun 0 {c}) w = regularizedHGFun 0 {c + 1} w := by
  have hd := hasSum_deriv_regularizedHGFun (a := (0 : Multiset ℂ)) (b := {c}) (by simp) w
  have hs := hasSum_regularizedHGFun (a := (0 : Multiset ℂ)) (b := {c + 1}) (by simp) w
  exact (hd.congr_fun fun n => by rw [← regularizedHGFunCoeff_zero_succ, mul_assoc]).unique hs

/-- GAPS entry 10.15. On the slit plane, `J_ν'(z) = (ν/z) J_ν(z) - J_{ν+1}(z)` (AAR (4.6.2)).
Synopsis 10.15. -/
private theorem hasDerivAt_besselJ_rec {ν z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselJ ν) (ν / z * besselJ ν z - besselJ (ν + 1) z) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have htwo : (2 : ℂ) ≠ 0 := two_ne_zero
  have hz2 : z / 2 ∈ slitPlane := by
    rw [mem_slitPlane_iff, div_eq_mul_inv, mul_re, mul_im]
    have hre2 : ((2 : ℂ)⁻¹).re = 1 / 2 := by rw [inv_re, normSq_ofNat]; norm_num
    have him2 : ((2 : ℂ)⁻¹).im = 0 := by rw [inv_im, normSq_ofNat]; norm_num
    rw [hre2, him2, mul_zero, sub_zero, mul_zero, zero_add]
    rcases mem_slitPlane_iff.mp hz with hre | him
    · exact Or.inl (mul_pos hre (by norm_num))
    · exact Or.inr (mul_ne_zero him (by norm_num))
  have hp := ((hasDerivAt_id' z).div_const 2).cpow_const (c := ν) hz2
  have hp' : HasDerivAt (fun w : ℂ => (w / 2) ^ ν) ((z / 2) ^ ν * (ν / z)) z := by
    convert hp using 1
    rw [cpow_sub ν 1 (div_ne_zero hz0 htwo), cpow_one]
    field
  have hu : HasDerivAt (fun w : ℂ => -(w ^ 2 / 4)) (-(z / 2)) z := by
    convert! (((hasDerivAt_id z).pow 2).div_const 4).neg using 1
    simp only [id_eq]
    ring
  have hF : HasDerivAt (regularizedHGFun 0 {ν + 1})
      (regularizedHGFun 0 {(ν + 1) + 1} (-(z ^ 2 / 4))) (-(z ^ 2 / 4)) := by
    rw [← deriv_regularized0F1_eq]
    exact (analyticAt_regularizedHGFun_zero _).differentiableAt.hasDerivAt
  have hd := hp'.mul ((hF.comp z hu))
  have hJ (μ : ℂ) : besselJ μ = fun w : ℂ => (w / 2) ^ μ *
      regularizedHGFun 0 {μ + 1} (-(w ^ 2 / 4)) := by
    funext w; rw [besselJ, div_pow]; norm_num
  rw [hJ ν, hJ (ν + 1)]
  convert! hd using 1
  simp only [Function.comp_apply]
  rw [cpow_add _ _ (div_ne_zero hz0 htwo), cpow_one]
  ring

/-- GAPS and Synopsis 10.15. For real order `μ ≥ 0`, `J_μ(x) → J_μ(0)` as `x → 0⁺`. -/
private theorem tendsto_besselJ_nhdsGT_zero {μ : ℝ} (hμ : 0 ≤ μ) :
    Tendsto (fun x : ℝ => besselJ μ x) (𝓝[>] (0 : ℝ)) (𝓝 (besselJ μ 0)) := by
  rcases hμ.eq_or_lt with rfl | hμ
  · have hC := ContinuousAt.comp' (f := ofReal) (x := (0 : ℝ)) (g := besselJ (0 : ℤ))
      (analyticAt_besselJ_int (0 : ℤ) (0 : ℂ)).continuousAt continuous_ofReal.continuousAt
    simpa using hC.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))
  · rw [besselJ_zero, ite_eq_right (by exact_mod_cast hμ.ne' : (μ : ℂ) ≠ 0)]
    have hbase : Tendsto (fun x : ℝ => (x : ℂ) / 2) (𝓝[>] 0) (𝓝 0) := by
      have h0 := (continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))
      simpa using h0.div_const (2 : ℂ)
    have hpow := ((continuousAt_cpow_zero_of_re_pos (z := (μ : ℂ))
      (by simpa using hμ)).tendsto.comp (hbase.prodMk_nhds tendsto_const_nhds))
    simp only [Function.comp_def, zero_cpow (ofReal_ne_zero.mpr hμ.ne')] at hpow
    have harg := (hbase.pow 2).neg
    rw [zero_pow two_ne_zero, neg_zero] at harg
    have hHG := ((analyticAt_regularizedHGFun_zero (b := {(μ : ℂ) + 1})
      (0 : ℂ)).continuousAt.tendsto.comp harg)
    simp only [Function.comp_def] at hHG
    have hmul := hpow.mul hHG
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards with x
    rw [besselJ, div_pow]

/-- GAPS and Synopsis 10.15. For `k > 0` and real order `μ ≥ 0`, `J_μ(kr) → J_μ(0)` as `r → 0⁺`. -/
private theorem tendsto_besselJ_mul_nhdsGT_zero {μ : ℝ} (hμ : 0 ≤ μ) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun r : ℝ => besselJ μ (k * r)) (𝓝[>] (0 : ℝ)) (𝓝 (besselJ μ 0)) := by
  have hmul : Tendsto (fun r : ℝ => k * r) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_of_mem self_mem_nhdsWithin fun r hr => mul_pos hk hr⟩
    have hconst : Tendsto (fun _ : ℝ => k) (𝓝 (0 : ℝ)) (𝓝 k) := tendsto_const_nhds
    simpa [mul_zero] using (hconst.mul tendsto_id).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))
  refine ((tendsto_besselJ_nhdsGT_zero hμ).comp hmul).congr' ?_
  filter_upwards with r
  simp [Function.comp_apply, ofReal_mul]

/-- GAPS and Synopsis 10.15. Increment of `f` against the logarithmic term `L log(t/r)`. -/
private theorem sub_eq_integral_sub_log {a : ℝ} {f f' : ℝ → ℂ}
    (hf : ∀ r ∈ Ioc (0 : ℝ) a, HasDerivAt f (f' r) r)
    (hf'c : ContinuousOn f' (Ioc (0 : ℝ) a)) (L : ℂ) {r t : ℝ}
    (hr0 : 0 < r) (hrt : r < t) (hta : t ≤ a) :
    f t - f r = (∫ x in r..t, f' x - L * (x : ℂ)⁻¹) + L * (Real.log (t / r) : ℂ) := by
  have hmem : ∀ x ∈ Icc r t, x ∈ Ioc (0 : ℝ) a := fun x hx =>
    ⟨lt_of_lt_of_le hr0 hx.1, hx.2.trans hta⟩
  have hder : ∀ x ∈ uIcc r t, HasDerivAt f (f' x) x := fun x hx =>
    hf x (hmem x ((uIcc_of_le hrt.le).symm ▸ hx))
  have hintf : IntervalIntegrable f' volume r t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hrt.le]
    exact fun x hx => (hf'c x (hmem x hx)).mono fun y hy => hmem y hy
  have hinvC : ContinuousOn (fun x : ℝ => (x : ℂ)⁻¹) (Icc r t) :=
    continuous_ofReal.continuousOn.inv₀ fun x hx =>
      ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le hr0 hx.1))
  have hinvI : IntervalIntegrable (fun x : ℝ => (x : ℂ)⁻¹) volume r t :=
    hinvC.intervalIntegrable_of_Icc hrt.le
  have hsubI : IntervalIntegrable (fun x => f' x - L * (x : ℂ)⁻¹) volume r t :=
    hintf.sub (hinvI.const_mul L)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hintf
  have hsplit : ∫ x in r..t, f' x =
      (∫ x in r..t, f' x - L * (x : ℂ)⁻¹) + L * ∫ x in r..t, (x : ℂ)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul L,
      ← intervalIntegral.integral_add hsubI (hinvI.const_mul L)]
    exact intervalIntegral.integral_congr fun _ _ => by ring
  have hinvint : ∫ x in r..t, (x : ℂ)⁻¹ = (Real.log (t / r) : ℂ) := by
    simp_rw [← ofReal_inv]
    rw [intervalIntegral.integral_ofReal, integral_inv_of_pos hr0 (hr0.trans hrt)]
  rw [← hftc, hsplit, hinvint]

/-- GAPS and Synopsis 10.15. Near `L`, `‖∫ (f' - L/x)‖` is at most half `log(t/r)`. -/
private theorem norm_integral_deviation_le {f' : ℝ → ℂ} {L : ℂ} {r t ε : ℝ}
    (hr0 : 0 < r) (hrt : r < t) (htε : t < ε)
    (hclose : ∀ x, 0 < x → x < ε → ‖(x : ℂ) * f' x - L‖ ≤ ‖L‖ / 2) :
    ‖∫ x in r..t, f' x - L * (x : ℂ)⁻¹‖ ≤ ‖L‖ / 2 * Real.log (t / r) := by
  have hinvR : ContinuousOn (fun x : ℝ => x⁻¹) (Icc r t) :=
    continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le hr0 hx.1)
  have hdom : IntervalIntegrable (fun x : ℝ => (‖L‖ / 2) * x⁻¹) volume r t :=
    (hinvR.intervalIntegrable_of_Icc hrt.le).const_mul (‖L‖ / 2)
  have hpt : ∀ x ∈ Ioc r t, ‖f' x - L * (x : ℂ)⁻¹‖ ≤ (‖L‖ / 2) * x⁻¹ := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hr0 (le_of_lt hx.1)
    have hcl := hclose x hx0 (hx.2.trans_lt htε)
    have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
    calc ‖f' x - L * (x : ℂ)⁻¹‖
        = ‖(x : ℂ)⁻¹ * ((x : ℂ) * f' x - L)‖ := by congr 1; field
      _ = x⁻¹ * ‖(x : ℂ) * f' x - L‖ := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx0.le]
      _ ≤ x⁻¹ * (‖L‖ / 2) := mul_le_mul_of_nonneg_left hcl (inv_nonneg.mpr hx0.le)
      _ = (‖L‖ / 2) * x⁻¹ := by ring
  have hnormI := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hrt.le
    (Eventually.of_forall fun x hx => hpt x hx) hdom
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hr0 (hr0.trans hrt)] at hnormI
  exact hnormI

/-- GAPS and Synopsis 10.15. `t / (t exp(-(N+1))) = exp(N+1)`. -/
private theorem div_mul_exp_neg_cancel {t N : ℝ} (ht : 0 < t) :
    t / (t * Real.exp (-(N + 1))) = Real.exp (N + 1) := by
  refine (div_eq_iff (by positivity)).mpr (Eq.symm ?_)
  calc Real.exp (N + 1) * (t * Real.exp (-(N + 1)))
      = t * (Real.exp (N + 1) * Real.exp (-(N + 1))) := by ring
    _ = t * Real.exp ((N + 1) + -(N + 1)) := by rw [← Real.exp_add]
    _ = t := by rw [add_neg_cancel, Real.exp_zero, mul_one]

/-- GAPS and Synopsis 10.15. The scale `N = 2(2C+1)/‖L‖` makes the log bound contradictory. -/
private theorem log_scale_bounds {L : ℂ} {C N : ℝ} (hL : L ≠ 0)
    (hN : N = 2 * (2 * C + 1) / ‖L‖) :
    ‖L‖ / 2 * (N + 1) = 2 * C + 1 + ‖L‖ / 2 ∧
      ‖L‖ * (N + 1) = 2 * (2 * C + 1) + ‖L‖ := by
  have hLn : ‖L‖ ≠ 0 := norm_ne_zero_iff.mpr hL
  refine ⟨?_, ?_⟩
  · simp only [hN]; field_simp [hLn]
  · simp only [hN]; field_simp [hLn]

/-- GAPS entry 10.15. A function bounded near `0` cannot satisfy `r f' → L` unless `L = 0`.
Synopsis 10.15. -/
private theorem eq_zero_of_tendsto_mul_deriv {a : ℝ} (ha : 0 < a) {f f' : ℝ → ℂ}
    (hf : ∀ r ∈ Ioc (0 : ℝ) a, HasDerivAt f (f' r) r)
    (hf'c : ContinuousOn f' (Ioc (0 : ℝ) a)) {C δ : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hbound : ∀ r ∈ Ioo (0 : ℝ) δ, ‖f r‖ ≤ C) {L : ℂ}
    (hL : Tendsto (fun r : ℝ => (r : ℂ) * f' r) (𝓝[>] 0) (𝓝 L)) : L = 0 := by
  by_contra hL0
  have hLn : 0 < ‖L‖ := norm_pos_iff.mpr hL0
  set N : ℝ := 2 * (2 * C + 1) / ‖L‖ with hNdef
  have hN : 0 < N := by positivity
  rw [Metric.tendsto_nhdsWithin_nhds] at hL
  obtain ⟨ε, hε, hclose⟩ := hL (‖L‖ / 2) (half_pos hLn)
  set t : ℝ := min δ (min a ε) / 2
  have ht : 0 < t := by positivity
  have htδ : t < δ := lt_of_le_of_lt ((div_le_div_iff_of_pos_right two_pos).2 (min_le_left _ _))
    (half_lt_self_iff.mpr hδ)
  have hta : t < a := lt_of_le_of_lt ((div_le_div_iff_of_pos_right two_pos).2
    ((min_le_right _ _).trans (min_le_left _ _))) (half_lt_self_iff.mpr ha)
  have htε : t < ε := lt_of_le_of_lt ((div_le_div_iff_of_pos_right two_pos).2
    ((min_le_right _ _).trans (min_le_right _ _))) (half_lt_self_iff.mpr hε)
  set r : ℝ := t * Real.exp (-(N + 1)) with hrdef
  have hr0 : 0 < r := by positivity
  have hrt : r < t := by
    rw [hrdef]
    have hexp : Real.exp (-(N + 1)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (add_pos hN one_pos))
    simpa [mul_one] using mul_lt_mul_of_pos_left hexp ht
  have hlog : Real.log (t / r) = N + 1 := by
    rw [hrdef, div_mul_exp_neg_cancel ht, Real.log_exp]
  have hclose' : ∀ x, 0 < x → x < ε → ‖(x : ℂ) * f' x - L‖ ≤ ‖L‖ / 2 := by
    intro x hx0 hxε
    have hdist : dist x (0 : ℝ) < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx0]; exact hxε
    have hlt : ‖(x : ℂ) * f' x - L‖ < ‖L‖ / 2 := by
      simpa [dist_eq_norm] using hclose (mem_Ioi.mpr hx0) hdist
    exact hlt.le
  have hsplit := sub_eq_integral_sub_log hf hf'c L hr0 hrt hta.le
  have hnorm := norm_integral_deviation_le hr0 hrt htε hclose'
  have hft : ‖f t - f r‖ ≤ 2 * C := by
    calc ‖f t - f r‖ ≤ ‖f t‖ + ‖f r‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add (hbound t ⟨ht, htδ⟩) (hbound r ⟨hr0, hrt.trans htδ⟩)
      _ = 2 * C := by ring
  have hkey : ‖L‖ * (N + 1) ≤ 2 * C + ‖L‖ / 2 * (N + 1) := by
    rw [hlog] at hnorm
    have hcast : ‖((N + 1 : ℝ) : ℂ)‖ = N + 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have heq : L * ((N + 1 : ℝ) : ℂ) = (f t - f r) -
        ∫ x in r..t, f' x - L * (x : ℂ)⁻¹ := by rw [hsplit, hlog]; abel
    calc ‖L‖ * (N + 1) = ‖L‖ * ‖((N + 1 : ℝ) : ℂ)‖ := congrArg (‖L‖ * ·) hcast.symm
      _ = ‖L * ((N + 1 : ℝ) : ℂ)‖ := by rw [← norm_mul]
      _ = ‖(f t - f r) - ∫ x in r..t, f' x - L * (x : ℂ)⁻¹‖ := by rw [heq]
      _ ≤ ‖f t - f r‖ + ‖∫ x in r..t, f' x - L * (x : ℂ)⁻¹‖ := norm_sub_le _ _
      _ ≤ 2 * C + ‖L‖ / 2 * (N + 1) := by linarith [hnorm, hft]
  obtain ⟨hNid, hLmul⟩ := log_scale_bounds hL0 hNdef
  linarith [hkey, hNid, hLmul]

/-- GAPS and Synopsis 10.15. Near `0`, `|J_0(kr)|` is at least `1/2`. -/
private theorem exists_besselJ_zero_norm_ge {k a δ : ℝ} (hk : 0 < k) (ha : 0 < a) (hδ : 0 < δ) :
    ∃ ε, 0 < ε ∧ ε < a ∧ ε < δ ∧ ∀ r ∈ Ioc (0 : ℝ) ε, (1 / 2 : ℝ) ≤ ‖besselJ 0 (k * r)‖ := by
  have hJ : Tendsto (fun r : ℝ => besselJ 0 (k * r)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa [besselJ_zero] using tendsto_besselJ_mul_nhdsGT_zero (μ := 0) le_rfl hk
  rw [Metric.tendsto_nhdsWithin_nhds] at hJ
  obtain ⟨ε₀, hε₀, hball⟩ := hJ (1 / 2) (by norm_num)
  refine ⟨min a (min δ ε₀) / 2, by positivity, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt ((div_le_div_iff_of_pos_right two_pos).2 (min_le_left _ _))
      (half_lt_self_iff.mpr ha)
  · exact lt_of_le_of_lt ((div_le_div_iff_of_pos_right two_pos).2
      ((min_le_right _ _).trans (min_le_left _ _))) (half_lt_self_iff.mpr hδ)
  · intro r hr
    have hε0 : min a (min δ ε₀) / 2 < ε₀ := lt_of_le_of_lt
      ((div_le_div_iff_of_pos_right two_pos).2 ((min_le_right _ _).trans (min_le_right _ _)))
      (half_lt_self_iff.mpr hε₀)
    have hdist : ‖besselJ 0 (k * r) - 1‖ < 1 / 2 := by
      have := hball (mem_Ioi.mpr hr.1) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]; exact hr.2.trans_lt hε0)
      simpa [dist_eq_norm] using this
    have htri : (1 : ℝ) ≤ ‖besselJ 0 (k * r)‖ + ‖besselJ 0 (k * r) - 1‖ := by
      simpa [norm_one, norm_sub_rev] using
        norm_add_le (besselJ 0 (k * r)) ((1 : ℂ) - besselJ 0 (k * r))
    linarith

/-- GAPS and Synopsis 10.15. Near `0`, `|J_0| ≥ 1/2` makes `(r f')'` integrable. -/
private theorem integrableOn_id_mul_deriv {a k ε : ℝ} (hεa : ε ≤ a) {f' f'' : ℝ → ℂ}
    (hf' : ∀ r ∈ Ioc (0 : ℝ) a, HasDerivAt f' (f'' r) r)
    (hcont : ContinuousOn f'' (Ioc 0 a))
    (hJle : ∀ r ∈ Ioc (0 : ℝ) ε, (1 / 2 : ℝ) ≤ ‖besselJ 0 (k * r)‖)
    (hI : IntegrableOn (fun r : ℝ => (r : ℂ) * besselJ 0 (k * r) *
      (f'' r + f' r / (r : ℂ))) (Ioc 0 a)) :
    IntegrableOn (fun r : ℝ => f' r + (r : ℂ) * f'' r) (Ioc 0 ε) := by
  set g' : ℝ → ℂ := fun r => f' r + (r : ℂ) * f'' r
  have hc : ContinuousOn g' (Ioc 0 ε) := fun r hr =>
    ((hf' r ⟨hr.1, hr.2.trans hεa⟩).continuousAt.continuousWithinAt).add
      (continuous_ofReal.continuousWithinAt.mul
        ((hcont r ⟨hr.1, hr.2.trans hεa⟩).mono (Ioc_subset_Ioc_right hεa)))
  refine Integrable.mono' ((hI.mono_set (Ioc_subset_Ioc_right hεa)).norm.const_mul 2)
    (hc.aestronglyMeasurable measurableSet_Ioc)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_)
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.1.ne'
  have hg'eq : g' r = (r : ℂ) * (f'' r + f' r / (r : ℂ)) := by field_simp [g', hr0]; ring
  have hmul : besselJ 0 (k * r) * g' r =
      (r : ℂ) * besselJ 0 (k * r) * (f'' r + f' r / (r : ℂ)) := by rw [hg'eq]; ring
  have hJne : ‖besselJ 0 (k * r)‖ ≠ 0 := by linarith [hJle r hr]
  calc ‖g' r‖ = ‖besselJ 0 (k * r) * g' r‖ / ‖besselJ 0 (k * r)‖ := by
        rw [norm_mul, mul_div_cancel_left₀ _ hJne]
    _ ≤ ‖besselJ 0 (k * r) * g' r‖ / (1 / 2) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) (hJle r hr)
    _ = 2 * ‖(r : ℂ) * besselJ 0 (k * r) * (f'' r + f' r / (r : ℂ))‖ := by
        rw [hmul, div_eq_mul_inv, inv_div, div_one, mul_comm]

/-- GAPS and Synopsis 10.15. For order `0`, integrability of `r J_0 Δ_0 f` forces `r f' → 0`. -/
private theorem tendsto_mul_deriv_nhdsGT_zero {a k : ℝ} (ha : 0 < a) (hk : 0 < k)
    {f f' f'' : ℝ → ℂ} (hf : ∀ r ∈ Ioc (0 : ℝ) a, HasDerivAt f (f' r) r)
    (hf' : ∀ r ∈ Ioc (0 : ℝ) a, HasDerivAt f' (f'' r) r)
    (hcont : ContinuousOn f'' (Ioc 0 a))
    (hb₀ : ∃ C δ, 0 < δ ∧ ∀ r ∈ Ioo (0 : ℝ) δ, ‖f r‖ ≤ C ∧ ‖r * f' r‖ ≤ C)
    (hI : IntegrableOn (fun r : ℝ => (r : ℂ) * besselJ 0 (k * r) *
      (f'' r + f' r / (r : ℂ))) (Ioc 0 a)) :
    Tendsto (fun r : ℝ => (r : ℂ) * f' r) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, δ, hδ, hbound⟩ := hb₀
  have hC : 0 ≤ C := (norm_nonneg _).trans
    (hbound (δ / 2) ⟨half_pos hδ, half_lt_self_iff.mpr hδ⟩).1
  obtain ⟨ε, hε, hεa, _, hJle⟩ := exists_besselJ_zero_norm_ge hk ha hδ
  set g : ℝ → ℂ := fun r => (r : ℂ) * f' r
  set g' : ℝ → ℂ := fun r => f' r + (r : ℂ) * f'' r
  have hg' : ∀ r ∈ Ioc (0 : ℝ) ε, HasDerivAt g (g' r) r := by
    intro r hr
    refine ((hasDerivAt_id (r : ℂ)).comp_ofReal.mul
      (hf' r ⟨hr.1, hr.2.trans hεa.le⟩)).congr_deriv ?_
    simp only [g', one_mul, id_eq]
  have hintg : IntegrableOn g' (Ioc 0 ε) :=
    integrableOn_id_mul_deriv hεa.le hf' hcont hJle hI
  have hintIcc : IntegrableOn g' (uIcc (0 : ℝ) ε) := by
    rw [uIcc_of_le hε.le]
    exact hintg.congr_set_ae Ioc_ae_eq_Icc.symm
  have hprim : ContinuousOn (fun s => ∫ t in s..ε, g' t) (Icc 0 ε) := by
    rw [← uIcc_of_le hε.le]
    exact intervalIntegral.continuousOn_primitive_interval_left hintIcc
  have hlimint : Tendsto (fun s => ∫ t in s..ε, g' t) (𝓝[>] 0)
      (𝓝 (∫ t in (0 : ℝ)..ε, g' t)) := by
    have hfilt : 𝓝[Ioo (0 : ℝ) ε] 0 = 𝓝[>] 0 := by
      rw [show Ioo (0 : ℝ) ε = Iio ε ∩ Ioi 0 by rw [inter_comm, Ioi_inter_Iio]]
      exact nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds hε))
    rw [← hfilt]
    exact ((hprim.continuousWithinAt (left_mem_Icc.mpr hε.le)).tendsto).mono_left
      (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have hgval : ∀ s ∈ Ioo (0 : ℝ) ε, g s = g ε - ∫ t in s..ε, g' t := by
    intro s hs
    have hsε : s ≤ ε := hs.2.le
    have hder : ∀ x ∈ uIcc s ε, HasDerivAt g (g' x) x := by
      intro x hx
      rw [uIcc_of_le hsε] at hx
      exact hg' x ⟨lt_of_lt_of_le hs.1 hx.1, hx.2⟩
    have hint : IntervalIntegrable g' volume s ε :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hsε).2
        (hintg.mono_set (Ioc_subset_Ioc_left hs.1.le))
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
    rw [heq]
    abel
  have hlimg : Tendsto g (𝓝[>] 0) (𝓝 (g ε - ∫ t in (0 : ℝ)..ε, g' t)) := by
    refine (hlimint.const_sub (g ε)).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hε)] with s hs hsε
    exact (hgval s ⟨hs, hsε⟩).symm
  have hzero := eq_zero_of_tendsto_mul_deriv ha hf
    (fun r hr => (hf' r hr).continuousAt.continuousWithinAt) hδ hC
    (fun r hr => (hbound r hr).1) hlimg
  simpa [hzero] using hlimg

/-- GAPS and Synopsis 10.15. `r J_ν(kr) f(r)` is integrable on a short interval `(0, η]`. -/
private theorem integrableOn_finiteHankel_kernel_near {ν : ℝ} {k η a δ : ℝ} (hk : 0 < k)
    (hη : 0 < η) (hηa : η ≤ a) (hηδ : η < δ) {f : ℝ → ℂ} (hf : ContinuousOn f (Ioc (0 : ℝ) a))
    {C : ℝ} (hbound : ∀ r ∈ Ioo (0 : ℝ) δ, ‖f r‖ ≤ C)
    (hball : ∀ r ∈ Ioc (0 : ℝ) η, ‖besselJ ν (k * r) - besselJ ν 0‖ < 1) :
    IntegrableOn (fun r : ℝ => ((r : ℂ) * besselJ ν (k * r)) • f r) (Ioc 0 η) := by
  set B : ℝ := (‖besselJ ν 0‖ + 1) * C
  have hle : ∀ r ∈ Ioc (0 : ℝ) η, ‖((r : ℂ) * besselJ ν (k * r)) • f r‖ ≤ B * r := by
    intro r hr
    have hnb : ‖besselJ ν (k * r)‖ ≤ ‖besselJ ν 0‖ + 1 := by
      have htri := norm_add_le (besselJ ν (k * r) - besselJ ν 0) (besselJ ν 0)
      rw [sub_add_cancel] at htri
      exact le_of_lt (lt_of_le_of_lt htri (by linarith [hball r hr]))
    have hfC := hbound r ⟨hr.1, hr.2.trans_lt hηδ⟩
    rw [smul_eq_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    have hprod : ‖besselJ ν (k * r)‖ * ‖f r‖ ≤ (‖besselJ ν 0‖ + 1) * C :=
      mul_le_mul hnb hfC (norm_nonneg _) (by positivity)
    calc r * ‖besselJ ν (k * r)‖ * ‖f r‖
        = r * (‖besselJ ν (k * r)‖ * ‖f r‖) := by rw [mul_assoc]
      _ ≤ r * ((‖besselJ ν 0‖ + 1) * C) := mul_le_mul_of_nonneg_left hprod hr.1.le
      _ = B * r := by ring
  have hc : ContinuousOn (fun r : ℝ => ((r : ℂ) * besselJ ν (k * r)) • f r)
      (Ioc 0 η) := by
    intro r hr
    exact (continuous_ofReal.continuousWithinAt.mul
      (((analyticAt_besselJ (ν : ℂ) (ofReal_mul_mem_slitPlane hk hr.1)).continuousAt.comp
        (f := fun s : ℝ => (k : ℂ) * s)
        ((continuous_ofReal.const_mul (k : ℂ)).continuousAt)).continuousWithinAt)).mul
      ((hf r ⟨hr.1, hr.2.trans hηa⟩).mono (Ioc_subset_Ioc_right hηa))
  have hdom : IntegrableOn (fun r : ℝ => B * r) (Ioc 0 η) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hη.le]
    exact (continuous_id.intervalIntegrable 0 η).const_mul B
  exact Integrable.mono' hdom (hc.aestronglyMeasurable measurableSet_Ioc)
    (ae_restrict_of_forall_mem measurableSet_Ioc hle)

/-- GAPS and Synopsis 10.15. `r J_ν(kr) f(r)` is integrable on `(0, a]` under the bound on `f`. -/
private theorem integrableOn_finiteHankel_kernel {ν : ℝ} (hν : 0 ≤ ν) {a k : ℝ} (ha : 0 < a)
    (hk : 0 < k) {f f' : ℝ → ℂ} (hf : ContinuousOn f (Ioc (0 : ℝ) a))
    (hb₀ : ∃ C δ, 0 < δ ∧ ∀ r ∈ Ioo (0 : ℝ) δ, ‖f r‖ ≤ C ∧ ‖r * f' r‖ ≤ C) :
    IntegrableOn (fun r : ℝ => ((r : ℂ) * besselJ ν (k * r)) • f r) (Ioc 0 a) := by
  obtain ⟨C, δ, hδ, hbound⟩ := hb₀
  have hJlim := tendsto_besselJ_mul_nhdsGT_zero hν hk
  rw [Metric.tendsto_nhdsWithin_nhds] at hJlim
  obtain ⟨ε, hε, hball⟩ := hJlim 1 one_pos
  set η : ℝ := min δ (min a ε) / 2
  have hη : 0 < η := by positivity
  have hηa : η < a := lt_of_le_of_lt ((div_le_div_iff_of_pos_right two_pos).2
    ((min_le_right _ _).trans (min_le_left _ _))) (half_lt_self_iff.mpr ha)
  have hηδ : η < δ := lt_of_le_of_lt ((div_le_div_iff_of_pos_right two_pos).2 (min_le_left _ _))
    (half_lt_self_iff.mpr hδ)
  have hηε : η < ε := lt_of_le_of_lt ((div_le_div_iff_of_pos_right two_pos).2
    ((min_le_right _ _).trans (min_le_right _ _))) (half_lt_self_iff.mpr hε)
  have hballη : ∀ r ∈ Ioc (0 : ℝ) η, ‖besselJ ν (k * r) - besselJ ν 0‖ < 1 := by
    intro r hr
    have := hball (mem_Ioi.mpr hr.1) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]; exact hr.2.trans_lt hηε)
    simpa [dist_eq_norm] using this
  have hnear := integrableOn_finiteHankel_kernel_near hk hη hηa.le hηδ hf
    (fun r hr => (hbound r hr).1) hballη
  have hfar : IntegrableOn (fun r : ℝ => ((r : ℂ) * besselJ ν (k * r)) • f r) (Ioc η a) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hηa.le]
    refine ContinuousOn.intervalIntegrable_of_Icc hηa.le ?_
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le hη hr.1
    exact (continuous_ofReal.continuousWithinAt.mul
      (((analyticAt_besselJ (ν : ℂ) (ofReal_mul_mem_slitPlane hk hr0)).continuousAt.comp
        (f := fun s : ℝ => (k : ℂ) * s)
        ((continuous_ofReal.const_mul (k : ℂ)).continuousAt)).continuousWithinAt)).mul
      ((hf r ⟨hr0, hr.2⟩).mono fun x hx => ⟨lt_of_lt_of_le hη hx.1, hx.2⟩)
  rw [← Ioc_union_Ioc_eq_Ioc hη.le hηa.le]
  exact hnear.union hfar

/-- GAPS and Synopsis 10.15. Derivative of the weighted Wronskian `r (J f' - k J' f)`. -/
private theorem hasDerivAt_finiteHankel_wronskian {ν : ℂ} {k r : ℝ} (hk : 0 < k) (hr : 0 < r)
    {f f' f'' : ℝ → ℂ} (hf : HasDerivAt f (f' r) r) (hf' : HasDerivAt f' (f'' r) r) :
    HasDerivAt (fun r : ℝ => (r : ℂ) • (besselJ ν (k * r) • f' r -
        ((k : ℂ) * deriv (besselJ ν) (k * r)) • f r))
      (((r : ℂ) * besselJ ν (k * r)) • (f'' r + (r : ℂ)⁻¹ • f' r -
          (ν ^ 2 / (r : ℂ) ^ 2) • f r) +
        ((k : ℂ) ^ 2) • (((r : ℂ) * besselJ ν (k * r)) • f r)) r := by
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hJ := hasDerivAt_besselJ_mul ν hk hr
  have hG := hasDerivAt_mul_deriv_besselJ_mul ν hk hr
  have hid : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 r := (hasDerivAt_id (r : ℂ)).comp_ofReal
  have h1 := ((hid.mul hJ).smul hf').sub (hG.smul hf)
  have hWeq : (fun r : ℝ => (r : ℂ) • (besselJ ν (k * r) • f' r -
      ((k : ℂ) * deriv (besselJ ν) (k * r)) • f r)) =
      fun r : ℝ => ((r : ℂ) * besselJ ν (k * r)) • f' r -
        ((r : ℂ) * k * deriv (besselJ ν) (k * r)) • f r := by
    funext r; simp only [smul_sub, smul_smul]; congr 2; ring
  rw [hWeq]
  refine h1.congr_deriv ?_
  have e1 : (r : ℂ) * besselJ ν (k * r) * (r : ℂ)⁻¹ = besselJ ν (k * r) := by field_simp
  have e2 : (r : ℂ) * besselJ ν (k * r) * (ν ^ 2 / (r : ℂ) ^ 2) =
      (ν ^ 2 / r - k ^ 2 * r) * besselJ ν (k * r) + k ^ 2 * (r * besselJ ν (k * r)) := by
    field_simp; ring
  simp only [Pi.mul_apply, smul_add, smul_sub, smul_smul, one_mul]
  rw [e1, e2]
  module

/-- GAPS and Synopsis 10.15. At a positive zero of `J_ν`, `W(a) = a k f(a) J_{ν+1}(α)`. -/
private theorem finiteHankel_wronskian_endpoint {ν : ℝ} {a α : ℝ} (ha : 0 < a) (hα : 0 < α)
    (hzα : besselJ ν α = 0) (f f' : ℝ → ℂ) :
    (a : ℂ) • (besselJ ν α • f' a - (((α / a : ℝ) : ℂ) * deriv (besselJ ν) α) • f a) =
      a * (α / a) * f a * besselJ (ν + 1) α := by
  have hder := (hasDerivAt_besselJ_rec (ν := (ν : ℂ))
    (ofReal_mem_slitPlane.mpr hα)).deriv
  have hord : besselJ ((ν : ℂ) + 1) α = besselJ (ν + 1) α := by rfl
  rw [hder, hzα, hord, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hα0 : (α : ℂ) ≠ 0 := ofReal_ne_zero.mpr hα.ne'
  rw [ofReal_div]
  field

/-- GAPS and Synopsis 10.15. On `(0, ∞)`, `W = J_ν (r f' - ν f) + k r J_{ν+1} f`. -/
private theorem finiteHankel_wronskian_eqOn {ν k : ℝ} (hk : 0 < k) (f f' : ℝ → ℂ) :
    EqOn (fun r : ℝ => (r : ℂ) • (besselJ ν (k * r) • f' r -
        ((k : ℂ) * deriv (besselJ ν) (k * r)) • f r))
      (fun r : ℝ => besselJ ν (k * r) * ((r : ℂ) * f' r - (ν : ℂ) * f r) +
        (k : ℂ) * (r : ℂ) * besselJ (ν + 1) (k * r) * f r) (Ioi 0) := by
  intro r hr
  have hder := (hasDerivAt_besselJ_rec (ν := (ν : ℂ))
    (ofReal_mul_mem_slitPlane hk hr)).deriv
  simp only [smul_eq_mul, hder]
  have hk0 : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  field

/-- GAPS and Synopsis 10.15. The term `k r J_{ν+1}(kr) f(r)` tends to `0` as `r → 0⁺`. -/
private theorem tendsto_besselJ_succ_mul_f_zero {ν : ℝ} (hν : 0 ≤ ν) {k : ℝ} (hk : 0 < k)
    {f : ℝ → ℂ} {C δ : ℝ} (hδ : 0 < δ) (hbound : ∀ r ∈ Ioo (0 : ℝ) δ, ‖f r‖ ≤ C) :
    Tendsto (fun r : ℝ => (k : ℂ) * (r : ℂ) * besselJ (ν + 1) (k * r) * f r) (𝓝[>] 0) (𝓝 0) := by
  have hJ := tendsto_besselJ_mul_nhdsGT_zero (μ := ν + 1) (by linarith) hk
  have hpos : (0 : ℝ) < ν + 1 := by linarith
  rw [besselJ_zero, ite_eq_right (by exact_mod_cast hpos.ne' : ((ν + 1 : ℝ) : ℂ) ≠ 0)] at hJ
  have hr0 : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hconst : Tendsto (fun _ : ℝ => (k : ℂ)) (𝓝[>] 0) (𝓝 (k : ℂ)) := tendsto_const_nhds
  have hprod := (hconst.mul hr0).mul hJ
  simp only [mul_zero] at hprod
  refine squeeze_zero_norm' ?_ (by simpa using hprod.norm.mul_const C)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with r hr hrδ
  calc ‖(k : ℂ) * (r : ℂ) * besselJ (ν + 1) (k * r) * f r‖
      = ‖(k : ℂ) * (r : ℂ) * besselJ (ν + 1) (k * r)‖ * ‖f r‖ := by rw [norm_mul]
    _ ≤ ‖(k : ℂ) * (r : ℂ) * besselJ (ν + 1) (k * r)‖ * C :=
        mul_le_mul_of_nonneg_left (hbound r ⟨hr, hrδ⟩) (norm_nonneg _)
    _ = |k| * |r| * ‖besselJ (ν + 1) (k * r)‖ * C := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]

/-- GAPS entry 10.15. The weighted Wronskian of `f` and `J_ν(kr)` tends to `0` as `r → 0⁺`.
Synopsis 10.15. -/
private theorem tendsto_finiteHankel_wronskian_zero {ν : ℝ} (hν : 0 ≤ ν) {a k : ℝ}
    (ha : 0 < a) (hk : 0 < k) {f f' f'' : ℝ → ℂ}
    (hf : ∀ r ∈ Ioc (0 : ℝ) a, HasDerivAt f (f' r) r)
    (hf' : ∀ r ∈ Ioc (0 : ℝ) a, HasDerivAt f' (f'' r) r)
    (hcont : ContinuousOn f'' (Ioc 0 a))
    (hb₀ : ∃ C δ, 0 < δ ∧ ∀ r ∈ Ioo (0 : ℝ) δ, ‖f r‖ ≤ C ∧ ‖r * f' r‖ ≤ C)
    (hint : IntegrableOn (fun r : ℝ => (r : ℂ) * besselJ ν (k * r) *
      (f'' r + f' r / (r : ℂ) - (ν : ℂ) ^ 2 / (r : ℂ) ^ 2 * f r)) (Ioc 0 a)) :
    Tendsto (fun r : ℝ => (r : ℂ) • (besselJ ν (k * r) • f' r -
      ((k : ℂ) * deriv (besselJ ν) (k * r)) • f r)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, δ, hδ, hbound⟩ := hb₀
  suffices Tendsto (fun r : ℝ => besselJ ν (k * r) * ((r : ℂ) * f' r - (ν : ℂ) * f r) +
      (k : ℂ) * (r : ℂ) * besselJ (ν + 1) (k * r) * f r) (𝓝[>] 0) (𝓝 0) by
    exact this.congr' (Eventually.mono self_mem_nhdsWithin fun r hr =>
      (finiteHankel_wronskian_eqOn hk f f' hr).symm)
  have hsecond := tendsto_besselJ_succ_mul_f_zero hν hk hδ fun r hr => (hbound r hr).1
  rcases hν.eq_or_lt with rfl | hν
  · have hI0 : IntegrableOn (fun r : ℝ => (r : ℂ) * besselJ 0 (k * r) *
        (f'' r + f' r / (r : ℂ))) (Ioc 0 a) := by
      refine hint.congr_fun (fun r _ => ?_) measurableSet_Ioc
      simp
    have hfirst := (tendsto_besselJ_mul_nhdsGT_zero (μ := 0) le_rfl hk).mul
      (tendsto_mul_deriv_nhdsGT_zero ha hk hf hf' hcont ⟨C, δ, hδ, hbound⟩ hI0)
    simpa [zero_mul, sub_zero, add_zero] using hfirst.add hsecond
  · have hJ := tendsto_besselJ_mul_nhdsGT_zero hν.le hk
    rw [besselJ_zero, ite_eq_right (by exact_mod_cast hν.ne' : (ν : ℂ) ≠ 0)] at hJ
    have hfirst : Tendsto (fun r : ℝ => besselJ ν (k * r) *
        ((r : ℂ) * f' r - (ν : ℂ) * f r)) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa [zero_mul] using
        (tendsto_zero_iff_norm_tendsto_zero.mp hJ).mul_const (C + ν * C))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with r hr hrδ
      have hb := hbound r ⟨hr, hrδ⟩
      rw [norm_mul]
      gcongr
      calc ‖(r : ℂ) * f' r - (ν : ℂ) * f r‖ ≤ ‖(r : ℂ) * f' r‖ + ‖(ν : ℂ) * f r‖ :=
            norm_sub_le _ _
        _ = ‖r * f' r‖ + ν * ‖f r‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg hν.le]
        _ ≤ C + ν * C := by gcongr; exact hb.2; exact hb.1
    simpa [zero_mul] using hfirst.add hsecond

/-- **Finite Hankel transform of the Bessel operator** (GAPS 10.15; synopsis 10.15; Sneddon
(5-20-6)): let `ν ≥ 0`, `a > 0`, `α > 0` a zero of `J_ν` and `k = α/a`; let `f` be twice
differentiable on `(0, a]` with derivatives `f'`, `f''`, let `f` and `r f'` be bounded near `0`,
and let `Δ_ν f = f'' + r^{-1} f' - ν² r^{-2} f` have an absolutely convergent finite transform.
Then `𝓗_{ν,a}[Δ_ν f](k) = -k² 𝓗_{ν,a} f(k) + a k f(a) J_{ν+1}(ak)`. -/
theorem finiteHankelTransform_besselOperator {ν : ℝ} (hν : 0 ≤ ν) {a α : ℝ} (ha : 0 < a)
    (hα : 0 < α) (hzα : besselJ ν α = 0) {f f' f'' : ℝ → ℂ}
    (hf : ∀ r ∈ Ioc (0 : ℝ) a, HasDerivAt f (f' r) r)
    (hf' : ∀ r ∈ Ioc (0 : ℝ) a, HasDerivAt f' (f'' r) r)
    (hcont : ContinuousOn f'' (Ioc 0 a))
    (hb₀ : ∃ C δ, 0 < δ ∧ ∀ r ∈ Ioo (0 : ℝ) δ, ‖f r‖ ≤ C ∧ ‖r * f' r‖ ≤ C)
    (hint : IntegrableOn (fun r : ℝ => (r : ℂ) * besselJ ν (α / a * r) *
      (f'' r + f' r / (r : ℂ) - (ν : ℂ) ^ 2 / (r : ℂ) ^ 2 * f r)) (Ioc 0 a)) :
    finiteHankelTransform ν a
        (fun r => f'' r + f' r / (r : ℂ) - (ν : ℂ) ^ 2 / (r : ℂ) ^ 2 * f r) (α / a) =
      -((α / a : ℝ) : ℂ) ^ 2 * finiteHankelTransform ν a f (α / a) +
        a * (α / a : ℝ) * f a * besselJ (ν + 1) α := by
  set k : ℝ := α / a
  have hk : 0 < k := div_pos hα ha
  have hka : k * a = α := div_mul_cancel₀ α ha.ne'
  set Δ : ℝ → ℂ := fun r =>
    f'' r + f' r / (r : ℂ) - (ν : ℂ) ^ 2 / (r : ℂ) ^ 2 * f r
  set W : ℝ → ℂ := fun r : ℝ => (r : ℂ) • (besselJ ν (k * r) • f' r -
    ((k : ℂ) * deriv (besselJ ν) (k * r)) • f r)
  set I₁ : ℝ → ℂ := fun r => ((r : ℂ) * besselJ ν (k * r)) • Δ r
  set I₂ : ℝ → ℂ := fun r => ((r : ℂ) * besselJ ν (k * r)) • f r
  have hW : ∀ r ∈ Ioc (0 : ℝ) a, HasDerivAt W (I₁ r + (k : ℂ) ^ 2 • I₂ r) r := by
    intro r hr
    have hlem := hasDerivAt_finiteHankel_wronskian (ν := (ν : ℂ)) hk hr.1
      (hf r hr) (hf' r hr)
    refine hlem.congr_deriv ?_
    simp only [I₁, I₂, Δ, smul_eq_mul, div_eq_mul_inv]
    ring
  have hI₁ : IntegrableOn I₁ (Ioc 0 a) := by simpa [I₁, Δ, k, smul_eq_mul] using hint
  have hI₂ : IntegrableOn I₂ (Ioc 0 a) := integrableOn_finiteHankel_kernel hν ha hk
    (fun r hr => (hf r hr).continuousAt.continuousWithinAt) hb₀
  have h0 := tendsto_finiteHankel_wronskian_zero hν ha hk hf hf' hcont hb₀
    (by simpa [k] using hint)
  have hleft : Tendsto W (𝓝[<] a) (𝓝 (W a)) :=
    (hW a ⟨ha, le_rfl⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hintW : IntervalIntegrable (fun r => I₁ r + (k : ℂ) ^ 2 • I₂ r) volume 0 a := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le]
    exact hI₁.add (hI₂.smul ((k : ℂ) ^ 2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ha
    (fun r hr => hW r ⟨hr.1, hr.2.le⟩) hintW h0 hleft
  rw [sub_zero, intervalIntegral.integral_add (f := I₁) (g := fun x => (k : ℂ) ^ 2 • I₂ x)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).2 hI₁)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).2 (hI₂.smul ((k : ℂ) ^ 2))),
    intervalIntegral.integral_smul] at hftc
  have hboundary : W a = a * k * f a * besselJ (ν + 1) α := by
    have harg : (k : ℂ) * a = α := by rw [← ofReal_mul, hka]
    have hWform : W a = (a : ℂ) • (besselJ ν α • f' a -
        (((α / a : ℝ) : ℂ) * deriv (besselJ ν) α) • f a) := by
      simp only [W, harg]; rfl
    have hkdiv : (k : ℂ) = (α : ℂ) / a := by
      rw [show (k : ℂ) = ((α / a : ℝ) : ℂ) by rfl, ofReal_div]
    rw [hWform, hkdiv]
    simpa [ofReal_div] using finiteHankel_wronskian_endpoint ha hα hzα f f'
  rw [finiteHankelTransform_def, finiteHankelTransform_def, eq_sub_of_add_eq hftc,
    sub_eq_neg_add, ← neg_smul, smul_eq_mul, hboundary]

end SFIT.Hankel
