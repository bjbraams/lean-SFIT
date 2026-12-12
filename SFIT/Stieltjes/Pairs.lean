/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Stieltjes.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Upper
import DLMF.AlgebraicAnalytic.Transforms.StieltjesPower
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Beta.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.ParametricIntegral

/-!
# Stieltjes and generalized Stieltjes transform pairs

Synopsis items 9.10 and 9.11: closed forms of `S f` and `S_ρ f` at points `z` of the slit
plane `ℂ ∖ (-∞, 0]`, with principal powers and logarithms.

The exponential-integral and incomplete-gamma pairs use TauCeti's
`Complex.upperIncompleteGamma`, defined on the slit plane for every parameter, so that
`E₁(w) = Γ(0, w)`.

## Main results

* Proved: `hasStieltjesTransform_cpow_sub_one` (`S[t^{β-1}](z) = π z^{β-1}/sin(πβ)`,
  `0 < Re β < 1`, from lean-DLMF's `DLMF.AlgebraicAnalytic.integral_cpow_sub_one_div_add`);
  `hasStieltjesTransform_inv_add` and `hasStieltjesTransform_inv_add_self`;
  `hasStieltjesTransform_exp_neg` and `hasStieltjesTransform_exp_neg_rpow`
  (TauCeti `Complex.upperIncompleteGamma`); `hasStieltjesTransform_cpow`
  (positive-real values from TauCeti `Complex.integral_cpow_mul_add_cpow`, extended by the
  identity theorem); `hasStieltjesTransform_inv_sq_add_sq`.
* Admitted: `hasStieltjesTransform_sin_sqrt` and `hasStieltjesTransform_cos_sqrt_div_sqrt`.

Sources: Zayed, *Handbook of Function and Generalized Function Transformations*, §8.7,
Table 8.1, pp. 195–196; Erdélyi et al., *Tables of Integral Transforms*, Vol. 2, Chapter XIV,
14.2 (1)–(30), pp. 216–222, and 14.3, pp. 233–243.

GAPS 9.10.
-/

public section

open MeasureTheory Filter Set Complex
open scoped Real Topology

namespace SFIT.Stieltjes

/-- Synopsis 9.10: `S[t^{β-1}](z) = π z^{β-1}/sin(πβ)` for `0 < Re β < 1` and `z` in the slit
plane; the integral converges absolutely. GAPS entry 9.10; Zayed, Table 8.1, p. 195. -/
theorem hasStieltjesTransform_cpow_sub_one {β : ℂ} (h0 : 0 < β.re) (h1 : β.re < 1) {z : ℂ}
    (hz : z ∈ slitPlane) :
    HasStieltjesTransform 1 (fun t : ℝ => (t : ℂ) ^ (β - 1)) z
      (π * z ^ (β - 1) / Complex.sin (β * π)) := by
  have hi := integrableOn_div_add_of_mem_slitPlane one_pos
    (DLMF.AlgebraicAnalytic.integrableOn_cpow_sub_one_div_one_add h0 h1) hz
  have he : (fun t : ℝ => (z + t) ^ (-1 : ℂ) • (t : ℂ) ^ (β - 1)) =
      fun t : ℝ => (t : ℂ) ^ (β - 1) / (z + t) :=
    funext fun t => cpow_neg_one_smul (fun t : ℝ => (t : ℂ) ^ (β - 1)) z t
  have h := hasStieltjesTransform_integral (he ▸ hi)
  rw [he] at h
  rwa [DLMF.AlgebraicAnalytic.integral_cpow_sub_one_div_add h0 h1 hz] at h

/-- GAPS entry 9.10. The slit plane is star-convex about `1` (Synopsis 9.10). -/
theorem starConvex_one_slitPlane : StarConvex ℝ (1 : ℂ) slitPlane := by
  intro z hz a b ha hb hab
  rw [mem_slitPlane_iff] at hz ⊢
  have hre : (a • (1 : ℂ) + b • z).re = a + b * z.re := by
    simp only [add_re, smul_re, one_re, smul_eq_mul, mul_one]
  have him : (a • (1 : ℂ) + b • z).im = b * z.im := by
    simp only [add_im, smul_im, one_im, smul_eq_mul, mul_zero, zero_add]
  rcases hz with hpos | him0
  · refine Or.inl ?_
    rw [hre]
    rcases eq_or_lt_of_le ha with rfl | ha0
    · have hb1 : b = 1 := by linarith
      rw [hb1, one_mul, zero_add]
      exact hpos
    · exact lt_add_of_pos_of_le ha0 (mul_nonneg hb hpos.le)
  · rcases eq_or_lt_of_le hb with rfl | hb0
    · refine Or.inl ?_
      rw [hre, zero_mul, add_zero]
      linarith
    · refine Or.inr ?_
      rw [him]
      exact mul_ne_zero hb0.ne' him0

/-- GAPS entry 9.10. The slit plane is connected (Synopsis 9.10). -/
theorem isPreconnected_slitPlane : IsPreconnected slitPlane :=
  (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected

/-- GAPS entry 9.10. For real `x > 0`, the generalized Stieltjes integral of `t^{β-1}` is the
Beta value `Γ(β) Γ(ρ-β)/Γ(ρ) x^{β-ρ}` (Synopsis 9.10). -/
theorem integral_cpow_stieltjes_ofReal {β : ℂ} {ρ : ℝ} (h0 : 0 < β.re) (h1 : β.re < ρ)
    {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (β - 1) * ((t : ℂ) + x) ^ (-(ρ : ℂ)) =
      Complex.Gamma β * Complex.Gamma (ρ - β) / Complex.Gamma ρ * (x : ℂ) ^ (β - ρ) := by
  have hb : 0 < (ρ - β).re := by rw [sub_re, ofReal_re]; linarith
  have h := Complex.integral_cpow_mul_add_cpow (a := β) (b := ρ - β) h0 hb hx
  have hsum : β + (ρ - β) = (ρ : ℂ) := by ring
  have hexp : -((ρ : ℂ) - β) = β - ρ := by ring
  rw [hsum, hexp] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun _ _ => ?_
  rw [ofReal_add, add_comm]

/-- GAPS entry 9.10. The positive-real case of `S_ρ[t^{β-1}]` (Synopsis 9.10). -/
theorem hasStieltjesTransform_cpow_ofReal {β : ℂ} {ρ : ℝ} (h0 : 0 < β.re) (h1 : β.re < ρ)
    {x : ℝ} (hx : 0 < x) :
    HasStieltjesTransform ρ (fun t : ℝ => (t : ℂ) ^ (β - 1)) x
      (Complex.Gamma β * Complex.Gamma (ρ - β) / Complex.Gamma ρ * (x : ℂ) ^ (β - ρ)) := by
  have hint0 := Complex.integrableOn_cpow_mul_add_cpow (a := β) (b := ρ - β) h0
    (by rw [sub_re, ofReal_re]; linarith) hx
  have hint : IntegrableOn (fun t : ℝ => ((x : ℂ) + t) ^ (-(ρ : ℂ)) • ((t : ℂ) ^ (β - 1)))
      (Ioi 0) := by
    refine hint0.congr_fun (fun _ _ => ?_) measurableSet_Ioi
    dsimp only
    have hsum : β + (ρ - β) = (ρ : ℂ) := by ring
    rw [smul_eq_mul, hsum, ofReal_add]
    exact mul_comm _ _
  have hst := hasStieltjesTransform_integral hint
  have hcongr : ∫ t in Ioi (0 : ℝ), ((x : ℂ) + t) ^ (-(ρ : ℂ)) • ((t : ℂ) ^ (β - 1)) =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (β - 1) * ((t : ℂ) + x) ^ (-(ρ : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun _ _ => ?_
    rw [smul_eq_mul, mul_comm, add_comm]
  rw [hcongr, integral_cpow_stieltjes_ofReal h0 h1 hx] at hst
  exact hst

/-- GAPS entry 9.10. Positive reals accumulate at `1`, where both sides of the power pair agree
(Synopsis 9.10). -/
theorem frequently_eq_stieltjes_cpow {β : ℂ} {ρ : ℝ} (h0 : 0 < β.re) (h1 : β.re < ρ) :
    ∃ᶠ w in 𝓝[≠] (1 : ℂ),
      (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (β - 1) * ((t : ℂ) + w) ^ (-(ρ : ℂ))) =
        Complex.Gamma β * Complex.Gamma (ρ - β) / Complex.Gamma ρ * w ^ (β - ρ) := by
  rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]
  intro ε εpos
  refine ⟨((1 + ε / 2 : ℝ) : ℂ), ?_, ?_⟩
  · rw [Metric.mem_ball, Complex.dist_eq, ofReal_add, ofReal_one, add_sub_cancel_left,
      Complex.norm_real, Real.norm_of_nonneg (half_pos εpos).le]
    linarith
  · refine ⟨integral_cpow_stieltjes_ofReal h0 h1 (by positivity), ?_⟩
    intro h
    have : (1 + ε / 2 : ℝ) = 1 := by
      apply ofReal_injective
      rwa [ofReal_one]
    linarith

/-- Synopsis 9.10: `S_ρ[t^{β-1}](z) = Γ(β) Γ(ρ - β)/Γ(ρ) z^{β-ρ}` for `0 < Re β < ρ` and `z` in
the slit plane. GAPS entry 9.10; Zayed, Table 8.1, p. 196. -/
theorem hasStieltjesTransform_cpow {β : ℂ} {ρ : ℝ} (h0 : 0 < β.re) (h1 : β.re < ρ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    HasStieltjesTransform ρ (fun t : ℝ => (t : ℂ) ^ (β - 1)) z
      (Complex.Gamma β * Complex.Gamma (ρ - β) / Complex.Gamma ρ * z ^ (β - ρ)) := by
  have hb : 0 < (ρ - β).re := by rw [sub_re, ofReal_re]; linarith
  have hint1_raw := Complex.integrableOn_cpow_mul_add_cpow (a := β) (b := ρ - β) h0 hb
    zero_lt_one
  have hint1 : IntegrableOn
      (fun t : ℝ => (t : ℂ) ^ (β - 1) * ((t : ℂ) + 1) ^ (-(ρ : ℂ))) (Ioi 0) := by
    refine hint1_raw.congr_fun (fun t _ => ?_) measurableSet_Ioi
    have hsum : β + (ρ - β) = (ρ : ℂ) := by ring
    dsimp only
    rw [hsum, ← ofReal_one, add_comm (t : ℂ), ← ofReal_add]
  have hintz := (TauCeti.integrableOn_mul_ofReal_add_cpow_iff one_mem_slitPlane hz
    (-(ρ : ℂ))).mp hint1
  let F : ℂ → ℂ := fun w =>
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (β - 1) * ((t : ℂ) + w) ^ (-(ρ : ℂ))
  let G : ℂ → ℂ := fun w =>
    Complex.Gamma β * Complex.Gamma (ρ - β) / Complex.Gamma ρ * w ^ (β - ρ)
  have hF : AnalyticOnNhd ℂ F slitPlane :=
    TauCeti.analyticOnNhd_integral_mul_ofReal_add_cpow one_mem_slitPlane hint1
  have hG : AnalyticOnNhd ℂ G slitPlane := by
    have hd : DifferentiableOn ℂ (fun w : ℂ => w ^ (β - (ρ : ℂ))) slitPlane :=
      differentiableOn_id.cpow_const fun _ hw => hw
    have hmul := hd.const_smul
      (Complex.Gamma β * Complex.Gamma (ρ - β) / Complex.Gamma ρ)
    refine AnalyticOnNhd.congr isOpen_slitPlane (hmul.analyticOnNhd isOpen_slitPlane) ?_
    intro w _
    rw [Pi.smul_apply, smul_eq_mul]
  have heq : EqOn F G slitPlane :=
    hF.eqOn_of_preconnected_of_frequently_eq hG isPreconnected_slitPlane one_mem_slitPlane
      (frequently_eq_stieltjes_cpow h0 h1)
  have hint_s : IntegrableOn
      (fun t : ℝ => (z + t) ^ (-(ρ : ℂ)) • ((t : ℂ) ^ (β - 1))) (Ioi 0) := by
    refine hintz.congr_fun (fun _ _ => ?_) measurableSet_Ioi
    rw [smul_eq_mul, mul_comm, add_comm]
  have hst := hasStieltjesTransform_integral hint_s
  have hval : ∫ t in Ioi (0 : ℝ), (z + t) ^ (-(ρ : ℂ)) • ((t : ℂ) ^ (β - 1)) = G z := by
    rw [setIntegral_congr_fun measurableSet_Ioi
      (fun _ _ => by rw [smul_eq_mul, mul_comm, add_comm])]
    exact heq hz
  rw [hval] at hst
  simpa [G] using hst

/-- GAPS entry 9.10. For `a > 0` and `z` off the cut, `log(z/a) = log z - log a`
(Synopsis 9.10). -/
theorem log_div_ofReal_eq_sub {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ slitPlane) :
    log (z / a) = log z - log (a : ℂ) := by
  rw [div_eq_mul_inv, ← ofReal_inv, mul_comm,
    log_ofReal_mul (inv_pos.mpr ha) (slitPlane_ne_zero hz), Real.log_inv a, ofReal_neg,
    ofReal_log ha.le]
  ring

/-- GAPS entry 9.10. `t ↦ 1/((t + w)(t + z))` is integrable on `(0, ∞)` for `w, z` in the slit
plane (Synopsis 9.10). -/
theorem integrableOn_inv_mul_inv_add {w z : ℂ} (hw : w ∈ slitPlane) (hz : z ∈ slitPlane) :
    IntegrableOn (fun t : ℝ => ((t : ℂ) + w)⁻¹ * ((t : ℂ) + z)⁻¹) (Ioi 0) := by
  obtain ⟨c, hc, hbw⟩ := TauCeti.exists_pos_mul_one_add_le_norm_ofReal_add hw
  obtain ⟨d, hd, hbz⟩ := TauCeti.exists_pos_mul_one_add_le_norm_ofReal_add hz
  have hdom_real : IntegrableOn (fun t : ℝ => (1 / (c * d)) * (t + 1) ^ (-2 : ℝ)) (Ioi 0) :=
    (integrableOn_add_rpow_Ioi_of_lt (a := -2) (c := 0) (m := 1) (by norm_num)
      (by norm_num)).const_mul (1 / (c * d))
  have hmeas : AEStronglyMeasurable (fun t : ℝ => ((t : ℂ) + w)⁻¹ * ((t : ℂ) + z)⁻¹)
      (volume.restrict (Ioi 0)) := by fun_prop
  refine hdom_real.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, norm_inv, norm_inv]
  have hpos : 0 < t := mem_Ioi.mp ht
  have ht0 : 0 < 1 + t := add_pos_of_pos_of_nonneg one_pos hpos.le
  have hc1 : 0 < c * (1 + t) := mul_pos hc ht0
  have hd1 : 0 < d * (1 + t) := mul_pos hd ht0
  have hle : ‖(t : ℂ) + w‖⁻¹ * ‖(t : ℂ) + z‖⁻¹ ≤ (c * (1 + t))⁻¹ * (d * (1 + t))⁻¹ :=
    mul_le_mul (inv_anti₀ hc1 (hbw t hpos.le)) (inv_anti₀ hd1 (hbz t hpos.le))
      (inv_nonneg.mpr (norm_nonneg _)) (inv_nonneg.mpr hc1.le)
  have ht1 : 0 ≤ t + 1 := add_nonneg hpos.le zero_le_one
  have hid : (c * (1 + t))⁻¹ * (d * (1 + t))⁻¹ = (1 / (c * d)) * (t + 1) ^ (-2 : ℝ) := by
    rw [add_comm (1 : ℝ) t, mul_inv, mul_inv, mul_mul_mul_comm, ← mul_inv, ← mul_inv,
      ← pow_two, ← Real.rpow_two, ← Real.rpow_neg ht1, ← one_div]
  exact hle.trans (le_of_eq hid)

/-- GAPS entry 9.10. `log(t + w) - log(t + z)` tends to `0` at infinity (Synopsis 9.10). -/
theorem tendsto_log_add_ofReal_sub {w z : ℂ} (hw : w ∈ slitPlane) (hz : z ∈ slitPlane) :
    Tendsto (fun t : ℝ => log ((t : ℂ) + w) - log ((t : ℂ) + z)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun t : ℝ => (t : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def, id_eq, ofReal_inv, ofReal_zero] using
      ((continuous_ofReal.tendsto (0 : ℝ)).comp (tendsto_inv_atTop_zero.comp tendsto_id))
  have hw1 : Tendsto (fun t : ℝ => 1 + w * (t : ℂ)⁻¹) atTop (𝓝 1) := by
    simpa [mul_zero, add_zero] using (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv))
  have hz1 : Tendsto (fun t : ℝ => 1 + z * (t : ℂ)⁻¹) atTop (𝓝 1) := by
    simpa [mul_zero, add_zero] using (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv))
  have hlog (v : ℂ) (hv : v ∈ slitPlane) {t : ℝ} (ht : 0 < t) :
      log ((t : ℂ) + v) = log (t : ℂ) + log (1 + v * (t : ℂ)⁻¹) := by
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    have hmem : (t : ℂ) + v ∈ slitPlane := by
      simpa [add_comm] using TauCeti.ofReal_add_mem_slitPlane hv ht.le
    have hfac : (t : ℂ) * (1 + v * (t : ℂ)⁻¹) = (t : ℂ) + v := by
      rw [mul_add, mul_one]
      congr 1
      rw [mul_comm v ((t : ℂ)⁻¹), ← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
    have hne : 1 + v * (t : ℂ)⁻¹ ≠ 0 := by
      intro h
      exact slitPlane_ne_zero hmem (by rw [← hfac, h, mul_zero])
    rw [← hfac, log_ofReal_mul ht hne, ← ofReal_log ht.le]
  have hbase : Tendsto (fun t : ℝ => log (1 + w * (t : ℂ)⁻¹) - log (1 + z * (t : ℂ)⁻¹))
      atTop (𝓝 0) := by
    simpa [log_one, sub_self] using
      ((continuousAt_clog one_mem_slitPlane).tendsto.comp hw1).sub
        ((continuousAt_clog one_mem_slitPlane).tendsto.comp hz1)
  refine hbase.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [hlog w hw ht, hlog z hz ht]
  ring

/-- GAPS entry 9.10. For `w, z` in the slit plane and `w ≠ z`,
`∫_0^∞ dt/((t + w)(t + z)) = (log z - log w)/(z - w)` (Synopsis 9.10). -/
theorem integral_inv_mul_inv_add_Ioi {w z : ℂ} (hw : w ∈ slitPlane) (hz : z ∈ slitPlane)
    (hwz : w ≠ z) :
    ∫ t in Ioi (0 : ℝ), ((t : ℂ) + w)⁻¹ * ((t : ℂ) + z)⁻¹ =
      (log z - log w) / (z - w) := by
  have hwz' : z - w ≠ 0 := sub_ne_zero.mpr hwz.symm
  set f : ℝ → ℂ := fun t => (log ((t : ℂ) + w) - log ((t : ℂ) + z)) / (z - w)
  have hder (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt f (((t : ℂ) + w)⁻¹ * ((t : ℂ) + z)⁻¹) t := by
    have hw' : (t : ℂ) + w ∈ slitPlane := by
      simpa [add_comm] using TauCeti.ofReal_add_mem_slitPlane hw ht
    have hz' : (t : ℂ) + z ∈ slitPlane := by
      simpa [add_comm] using TauCeti.ofReal_add_mem_slitPlane hz ht
    have h1 := ((hasDerivAt_log hw').comp (t : ℂ)
      ((hasDerivAt_id (t : ℂ)).add_const w)).comp_ofReal
    have h2 := ((hasDerivAt_log hz').comp (t : ℂ)
      ((hasDerivAt_id (t : ℂ)).add_const z)).comp_ofReal
    have hw0 := slitPlane_ne_zero hw'
    have hz0 := slitPlane_ne_zero hz'
    refine ((h1.sub h2).div_const (z - w)).congr_deriv ?_
    rw [mul_one, mul_one, inv_sub_inv hw0 hz0]
    have hsub : (t : ℂ) + z - ((t : ℂ) + w) = z - w := by ring
    rw [hsub, div_div, mul_comm (((t : ℂ) + w) * ((t : ℂ) + z)) (z - w),
      div_mul_cancel_left₀ hwz', mul_inv]
  have hint := integrableOn_inv_mul_inv_add hw hz
  have hlim : Tendsto f atTop (𝓝 0) := by
    simpa [f, zero_div] using (tendsto_log_add_ofReal_sub hw hz).div_const (z - w)
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t ht => hder t ht) hint hlim
  rw [hval]
  simp only [f, ofReal_zero, zero_add, zero_sub]
  ring

/-- Synopsis 9.10: `S[1/(t + a)](z) = log(z/a)/(z - a)` for `a > 0`, `z` in the slit plane,
`z ≠ a`. GAPS entry 9.10; Zayed, Table 8.1, p. 195. -/
theorem hasStieltjesTransform_inv_add {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ slitPlane)
    (hza : z ≠ a) :
    HasStieltjesTransform 1 (fun t : ℝ => ((t + a : ℝ) : ℂ)⁻¹) z
      (Complex.log (z / a) / (z - a)) := by
  have haw : (a : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr ha
  have heq : (fun t : ℝ => (z + t) ^ (-1 : ℂ) • ((t + a : ℝ) : ℂ)⁻¹) =
      fun t : ℝ => ((t : ℂ) + a)⁻¹ * ((t : ℂ) + z)⁻¹ := by
    ext t
    rw [cpow_neg_one, smul_eq_mul, ofReal_add, mul_comm, add_comm z]
  have hint := integrableOn_inv_mul_inv_add haw hz
  have hval := integral_inv_mul_inv_add_Ioi haw hz hza.symm
  rw [← log_div_ofReal_eq_sub ha hz] at hval
  have hst := hasStieltjesTransform_integral (heq ▸ hint)
  rwa [heq, hval] at hst

/-- Synopsis 9.10: `S[1/(t + a)](a) = 1/a` for `a > 0` (the removable value at `z = a`). GAPS
entry 9.10; Zayed, Table 8.1, p. 195. -/
theorem hasStieltjesTransform_inv_add_self {a : ℝ} (ha : 0 < a) :
    HasStieltjesTransform 1 (fun t : ℝ => ((t + a : ℝ) : ℂ)⁻¹) a (a : ℂ)⁻¹ := by
  have heq : (fun t : ℝ => ((a : ℂ) + t) ^ (-1 : ℂ) • ((t + a : ℝ) : ℂ)⁻¹) =
      fun t : ℝ => (((a : ℂ) + t) ^ 2)⁻¹ := by
    ext t
    rw [cpow_neg_one, smul_eq_mul, ofReal_add, add_comm (t : ℂ), ← mul_inv, ← sq]
  have hder (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
      HasDerivAt (fun u : ℝ => -((a : ℂ) + u)⁻¹) ((((a : ℂ) + t) ^ 2)⁻¹) t := by
    have ht0 : 0 ≤ t := mem_Ici.mp ht
    have hne : (a : ℂ) + t ≠ 0 := by
      rw [← ofReal_add, ofReal_ne_zero]
      linarith [ht0]
    have hinv := (((hasDerivAt_id (t : ℂ)).const_add (a : ℂ)).inv hne).comp_ofReal
    refine hinv.neg.congr_deriv ?_
    rw [neg_div, neg_neg, one_div, id_eq]
  have hreal := integrableOn_add_rpow_Ioi_of_lt (a := -2) (c := 0) (m := a) (by norm_num)
    (by linarith)
  have hint : IntegrableOn (fun t : ℝ => (((a : ℂ) + t) ^ 2)⁻¹) (Ioi 0) := by
    refine Integrable.congr (ofRealCLM.integrable_comp hreal) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [ofRealCLM_apply, Real.rpow_neg (add_nonneg ht.le ha.le), Real.rpow_two, ofReal_inv,
      ofReal_pow, ofReal_add, add_comm]
  have hlim : Tendsto (fun t : ℝ => -((a : ℂ) + t)⁻¹) atTop (𝓝 0) := by
    have h0 := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop a tendsto_id)
    simpa [Function.comp_def, id_eq, ofReal_inv, ofReal_add, add_comm, ofReal_zero, neg_zero] using
      ((continuous_ofReal.tendsto (0 : ℝ)).comp h0).neg
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hder hint hlim
  rw [sub_neg_eq_add, zero_add, ofReal_zero, add_zero] at hval
  have hst := hasStieltjesTransform_integral (heq ▸ hint)
  rwa [heq, hval] at hst

/-- GAPS entry 9.10. `e^{-at}/(z + t)` is integrable on `(0, ∞)` (Synopsis 9.10). -/
theorem integrableOn_exp_neg_div_add {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ slitPlane) :
    IntegrableOn (fun t : ℝ => cexp (-(a * t : ℂ)) / (z + t)) (Ioi 0) := by
  have hw : (a : ℂ) * z ∈ slitPlane := TauCeti.ofReal_mul_mem_slitPlane ha hz
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hexp0 : (0 : ℂ) - 1 = -1 := by ring
  have hintu : IntegrableOn (fun u : ℝ => cexp (-(u : ℂ)) / ((a : ℂ) * z + u)) (Ioi 0) := by
    refine (Complex.integrableOn_upperIncompleteGamma_integrand (0 : ℂ) hw).congr_fun
      (fun _ _ => ?_) measurableSet_Ioi
    dsimp only
    rw [hexp0, cpow_neg_one, mul_comm, ← div_eq_mul_inv]
  have hg : IntegrableOn (fun u : ℝ => cexp (-(u : ℂ)) * (a : ℂ) / ((a : ℂ) * z + u))
      (Ioi 0) := by
    refine Integrable.congr (Integrable.const_mul hintu (a : ℂ)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with _ _
    rw [mul_div_assoc', mul_comm (a : ℂ) (cexp _)]
  have hg0 : IntegrableOn (fun u : ℝ => cexp (-(u : ℂ)) * (a : ℂ) / ((a : ℂ) * z + u))
      (Ioi (a * 0)) := by simpa [mul_zero] using hg
  have hcomp := (integrableOn_Ioi_comp_mul_left_iff
    (fun u : ℝ => cexp (-(u : ℂ)) * (a : ℂ) / ((a : ℂ) * z + u)) 0 ha).mpr hg0
  refine hcomp.congr_fun (fun t _ => ?_) measurableSet_Ioi
  dsimp only
  repeat rw [ofReal_mul]
  have hfac : (a : ℂ) * z + (a : ℂ) * t = (a : ℂ) * (z + (t : ℂ)) := by ring
  rw [hfac, mul_comm (cexp (-((a : ℂ) * t))) (a : ℂ), mul_div_mul_left _ _ ha0]

/-- GAPS entry 9.10. `∫_0^∞ e^{-at}/(z + t) dt = e^{az} Γ(0, az)` (Synopsis 9.10). -/
theorem integral_exp_neg_div_add_Ioi {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ slitPlane) :
    ∫ t in Ioi (0 : ℝ), cexp (-(a * t : ℂ)) / (z + t) =
      cexp (a * z) * Complex.upperIncompleteGamma 0 (a * z) := by
  have hw : (a : ℂ) * z ∈ slitPlane := TauCeti.ofReal_mul_mem_slitPlane ha hz
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hexp0 : (0 : ℂ) - 1 = -1 := by ring
  have hintu : IntegrableOn (fun u : ℝ => cexp (-(u : ℂ)) / ((a : ℂ) * z + u)) (Ioi 0) := by
    refine (Complex.integrableOn_upperIncompleteGamma_integrand (0 : ℂ) hw).congr_fun
      (fun _ _ => ?_) measurableSet_Ioi
    dsimp only
    rw [hexp0, cpow_neg_one, mul_comm, ← div_eq_mul_inv]
  have hsub := integral_comp_mul_left_Ioi
    (fun u : ℝ => cexp (-(u : ℂ)) * (a : ℂ) / ((a : ℂ) * z + u)) 0 ha
  rw [mul_zero] at hsub
  have hpoint : ∫ t in Ioi (0 : ℝ), cexp (-(a * t : ℂ)) / (z + t) =
      a⁻¹ • ∫ u in Ioi (0 : ℝ), cexp (-(u : ℂ)) * (a : ℂ) / ((a : ℂ) * z + u) := by
    rw [← hsub]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    repeat rw [ofReal_mul]
    have hfac : (a : ℂ) * z + (a : ℂ) * t = (a : ℂ) * (z + (t : ℂ)) := by ring
    rw [hfac, mul_comm (cexp (-((a : ℂ) * t))) (a : ℂ), mul_div_mul_left _ _ ha0]
  rw [hpoint]
  have hpull : ∫ u in Ioi (0 : ℝ), cexp (-(u : ℂ)) * (a : ℂ) / ((a : ℂ) * z + u) =
      a • ∫ u in Ioi (0 : ℝ), cexp (-(u : ℂ)) / ((a : ℂ) * z + u) := by
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [RCLike.real_smul_eq_coe_mul, mul_div_assoc']
    exact congrArg (fun w => w / ((a : ℂ) * z + u)) (mul_comm _ (a : ℂ))
  rw [hpull, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  rw [Complex.upperIncompleteGamma_def, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero,
    one_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun _ _ => ?_
  rw [hexp0, cpow_neg_one, mul_comm _ (cexp _), ← div_eq_mul_inv]

/-- Synopsis 9.10: `S[e^{-at}](z) = e^{az} E₁(az) = e^{az} Γ(0, az)` for `a > 0`, `z` in the slit
plane. GAPS entry 9.10; Zayed, Table 8.1, p. 195. -/
theorem hasStieltjesTransform_exp_neg {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ slitPlane) :
    HasStieltjesTransform 1 (fun t : ℝ => cexp (-(a * t : ℂ))) z
      (cexp (a * z) * Complex.upperIncompleteGamma 0 (a * z)) := by
  have heq : (fun t : ℝ => (z + t) ^ (-1 : ℂ) • cexp (-(a * t : ℂ))) =
      fun t : ℝ => cexp (-(a * t : ℂ)) / (z + t) := by
    ext t
    exact cpow_neg_one_smul (fun s : ℝ => cexp (-(a * s : ℂ))) z t
  have hst := hasStieltjesTransform_integral (heq ▸ integrableOn_exp_neg_div_add ha hz)
  rwa [heq, integral_exp_neg_div_add_Ioi ha hz] at hst

/-- GAPS entry 9.10. `(z + u/a)^{-ρ} / a = a^{ρ-1} (az + u)^{-ρ}` (Synopsis 9.10). -/
theorem cpow_add_div_ofReal_eq {ρ a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ slitPlane) {u : ℝ}
    (hu : 0 ≤ u) :
    (z + (u / a : ℝ)) ^ (-(ρ : ℂ)) / (a : ℂ) =
      (a : ℂ) ^ ((ρ : ℂ) - 1) * ((a : ℂ) * z + u) ^ (-(ρ : ℂ)) := by
  have _hw := TauCeti.ofReal_add_mem_slitPlane (TauCeti.ofReal_mul_mem_slitPlane ha hz) hu
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hdiv : z + (u / a : ℝ) = ((a : ℂ) * z + u) * (a : ℂ)⁻¹ := by
    rw [ofReal_div, div_eq_mul_inv, add_mul]
    have hcancel : (a : ℂ) * z * (a : ℂ)⁻¹ = z := by
      calc (a : ℂ) * z * (a : ℂ)⁻¹ = (a : ℂ) * (a : ℂ)⁻¹ * z := by ring
        _ = z := by rw [mul_inv_cancel₀ ha0, one_mul]
    rw [hcancel]
  have harg : ((a : ℂ) * z + u).arg + ((a : ℂ)⁻¹).arg ∈ Ioc (-π) π := by
    rw [← ofReal_inv, arg_ofReal_of_nonneg (inv_nonneg.mpr ha.le), add_zero]
    exact arg_mem_Ioc _
  rw [hdiv, mul_cpow harg, cpow_neg ((a : ℂ)⁻¹) (ρ : ℂ),
    inv_cpow_ofReal_nonneg ha.le (ρ : ℂ), inv_inv, div_eq_mul_inv, mul_assoc, ← cpow_neg_one,
    ← cpow_add ρ (-1 : ℂ) ha0]
  have hexp : (ρ : ℂ) + -1 = (ρ : ℂ) - 1 := by ring
  rw [hexp, mul_comm]

/-- GAPS entry 9.10. `e^{-at} (z + t)^{-ρ}` is integrable on `(0, ∞)` (Synopsis 9.10). -/
theorem integrableOn_exp_neg_cpow {ρ : ℝ} (hρ : 0 < ρ) {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∈ slitPlane) :
    IntegrableOn (fun t : ℝ => cexp (-(a * t : ℂ)) * (z + t) ^ (-(ρ : ℂ))) (Ioi 0) := by
  have _hρ : 0 < ρ := hρ
  have hw : (a : ℂ) * z ∈ slitPlane := TauCeti.ofReal_mul_mem_slitPlane ha hz
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hexp : (1 - ρ) - 1 = -(ρ : ℂ) := by ring
  have hintJ : IntegrableOn (fun u : ℝ => cexp (-(u : ℂ)) * ((a : ℂ) * z + u) ^ (-(ρ : ℂ)))
      (Ioi 0) := by
    refine (Complex.integrableOn_upperIncompleteGamma_integrand (1 - ρ) hw).congr_fun
      (fun _ _ => ?_) measurableSet_Ioi
    dsimp only
    rw [hexp, mul_comm]
  have hintK : IntegrableOn
      (fun u : ℝ => cexp (-(u : ℂ)) * (z + (u / a : ℝ)) ^ (-(ρ : ℂ))) (Ioi 0) := by
    refine Integrable.congr (Integrable.const_mul hintJ ((a : ℂ) * (a : ℂ) ^ ((ρ : ℂ) - 1))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hid := cpow_add_div_ofReal_eq (ρ := ρ) ha hz hu.le
    rw [div_eq_iff ha0] at hid
    rw [hid]
    ring
  have hintK0 : IntegrableOn (fun u : ℝ => cexp (-(u : ℂ)) * (z + (u / a : ℝ)) ^ (-(ρ : ℂ)))
      (Ioi (a * 0)) := by simpa [mul_zero] using hintK
  have hcomp := (integrableOn_Ioi_comp_mul_left_iff
    (fun u : ℝ => cexp (-(u : ℂ)) * (z + (u / a : ℝ)) ^ (-(ρ : ℂ))) 0 ha).mpr hintK0
  refine hcomp.congr_fun (fun t _ => ?_) measurableSet_Ioi
  dsimp only
  rw [ofReal_mul, mul_div_cancel_left₀ t ha.ne']

/-- GAPS entry 9.10. `∫_0^∞ e^{-at} (z + t)^{-ρ} dt = a^{ρ-1} e^{az} Γ(1 - ρ, az)`
(Synopsis 9.10). -/
theorem integral_exp_neg_cpow_Ioi {ρ : ℝ} (hρ : 0 < ρ) {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∈ slitPlane) :
    ∫ t in Ioi (0 : ℝ), cexp (-(a * t : ℂ)) * (z + t) ^ (-(ρ : ℂ)) =
      (a : ℂ) ^ ((ρ : ℂ) - 1) * cexp (a * z) *
        Complex.upperIncompleteGamma (1 - ρ) (a * z) := by
  have _hρ : 0 < ρ := hρ
  have hw : (a : ℂ) * z ∈ slitPlane := TauCeti.ofReal_mul_mem_slitPlane ha hz
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hexp : (1 - ρ) - 1 = -(ρ : ℂ) := by ring
  have hK : ∫ u in Ioi (0 : ℝ), cexp (-(u : ℂ)) * (z + (u / a : ℝ)) ^ (-(ρ : ℂ)) =
      (a : ℂ) * ((a : ℂ) ^ ((ρ : ℂ) - 1) * ∫ u in Ioi (0 : ℝ),
        cexp (-(u : ℂ)) * ((a : ℂ) * z + u) ^ (-(ρ : ℂ))) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hid := cpow_add_div_ofReal_eq (ρ := ρ) ha hz hu.le
    rw [div_eq_iff ha0] at hid
    rw [hid]
    ring
  have hcoe : (a : ℂ) * ((a : ℂ) ^ ((ρ : ℂ) - 1) * ∫ u in Ioi (0 : ℝ),
      cexp (-(u : ℂ)) * ((a : ℂ) * z + u) ^ (-(ρ : ℂ))) =
      a • ((a : ℂ) ^ ((ρ : ℂ) - 1) * ∫ u in Ioi (0 : ℝ),
        cexp (-(u : ℂ)) * ((a : ℂ) * z + u) ^ (-(ρ : ℂ))) :=
    (RCLike.real_smul_eq_coe_mul _ _).symm
  have hsub := integral_comp_mul_left_Ioi
    (fun u : ℝ => cexp (-(u : ℂ)) * (z + (u / a : ℝ)) ^ (-(ρ : ℂ))) 0 ha
  rw [mul_zero] at hsub
  have hpoint : ∫ t in Ioi (0 : ℝ), cexp (-(a * t : ℂ)) * (z + t) ^ (-(ρ : ℂ)) =
      a⁻¹ • ∫ u in Ioi (0 : ℝ), cexp (-(u : ℂ)) * (z + (u / a : ℝ)) ^ (-(ρ : ℂ)) := by
    rw [← hsub]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [ofReal_mul, mul_div_cancel_left₀ t ha.ne']
  rw [hpoint, hK, hcoe, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  have hJ : ∫ u in Ioi (0 : ℝ), cexp (-(u : ℂ)) * ((a : ℂ) * z + u) ^ (-(ρ : ℂ)) =
      cexp ((a : ℂ) * z) * Complex.upperIncompleteGamma (1 - ρ) ((a : ℂ) * z) := by
    rw [Complex.upperIncompleteGamma_def, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero,
      one_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun _ _ => ?_
    rw [hexp, mul_comm]
  rw [hJ, mul_assoc]

/-- Synopsis 9.10: `S_ρ[e^{-at}](z) = a^{ρ-1} e^{az} Γ(1 - ρ, az)` for `a > 0`, `ρ > 0`, `z` in
the slit plane. GAPS entry 9.10; Zayed, Table 8.1, p. 196. -/
theorem hasStieltjesTransform_exp_neg_rpow {ρ : ℝ} (hρ : 0 < ρ) {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∈ slitPlane) :
    HasStieltjesTransform ρ (fun t : ℝ => cexp (-(a * t : ℂ))) z
      ((a : ℂ) ^ ((ρ : ℂ) - 1) * cexp (a * z) *
        Complex.upperIncompleteGamma (1 - ρ) (a * z)) := by
  have heq : (fun t : ℝ => (z + t) ^ (-(ρ : ℂ)) • cexp (-(a * t : ℂ))) =
      fun t : ℝ => cexp (-(a * t : ℂ)) * (z + t) ^ (-(ρ : ℂ)) := by
    ext t
    rw [smul_eq_mul, mul_comm]
  have hst := hasStieltjesTransform_integral (heq ▸ integrableOn_exp_neg_cpow hρ ha hz)
  rwa [heq, integral_exp_neg_cpow_Ioi hρ ha hz] at hst

/-- GAPS entry 9.10. `Ia` lies in the slit plane for `a > 0` (Synopsis 9.10). -/
theorem mul_I_ofReal_mem_slitPlane {a : ℝ} (ha : 0 < a) : I * (a : ℂ) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  refine Or.inr ?_
  have him : (I * (a : ℂ)).im = a := by
    rw [mul_im, I_re, I_im, ofReal_re, ofReal_im]
    ring
  rw [him]
  exact ha.ne'

/-- GAPS entry 9.10. `-Ia` lies in the slit plane for `a > 0` (Synopsis 9.10). -/
theorem mul_neg_I_ofReal_mem_slitPlane {a : ℝ} (ha : 0 < a) : -I * (a : ℂ) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  refine Or.inr ?_
  have him : (-I * (a : ℂ)).im = -a := by
    rw [mul_im, neg_re, neg_im, I_re, I_im, ofReal_re, ofReal_im]
    ring
  rw [him]
  exact neg_ne_zero.mpr ha.ne'

/-- GAPS entry 9.10. `log(Ia) = log a + I π/2` for `a > 0` (Synopsis 9.10). -/
theorem log_I_mul_ofReal {a : ℝ} (ha : 0 < a) :
    log (I * (a : ℂ)) = log (a : ℂ) + I * (π / 2) := by
  rw [mul_comm, log_ofReal_mul ha I_ne_zero, ofReal_log ha.le, log_I]
  ring

/-- GAPS entry 9.10. `log(-Ia) = log a - I π/2` for `a > 0` (Synopsis 9.10). -/
theorem log_neg_I_mul_ofReal {a : ℝ} (ha : 0 < a) :
    log (-I * (a : ℂ)) = log (a : ℂ) - I * (π / 2) := by
  rw [mul_comm, log_ofReal_mul ha (neg_ne_zero.mpr I_ne_zero), ofReal_log ha.le, log_neg_I]
  ring

/-- GAPS entry 9.10. `(u⁻¹ - v⁻¹) q⁻¹ / (v - u) = (u v q)⁻¹` (Synopsis 9.10). -/
theorem inv_sub_inv_div_two_mul {u v q c : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (hc : c ≠ 0)
    (hvu : v - u = c) : (u⁻¹ * q⁻¹ - v⁻¹ * q⁻¹) / c = (u * v * q)⁻¹ := by
  calc (u⁻¹ * q⁻¹ - v⁻¹ * q⁻¹) / c
      = ((u⁻¹ - v⁻¹) * q⁻¹) / c := by rw [← sub_mul]
    _ = ((v - u) / (u * v) * q⁻¹) / c := by rw [inv_sub_inv hu hv]
    _ = (c / (u * v) * q⁻¹) / c := by rw [hvu]
    _ = (u * v)⁻¹ * q⁻¹ := by
        calc (c / (u * v) * q⁻¹) / c
            = (c * (u * v)⁻¹ * q⁻¹) * c⁻¹ := by rw [div_eq_mul_inv, div_eq_mul_inv]
          _ = c * c⁻¹ * ((u * v)⁻¹ * q⁻¹) := by ring
          _ = (u * v)⁻¹ * q⁻¹ := by rw [mul_inv_cancel₀ hc, one_mul]
    _ = ((u * v) * q)⁻¹ := by rw [← mul_inv]

/-- GAPS entry 9.10. Logarithmic partial fractions for `1/(t^2 + a^2)` (Synopsis 9.10). -/
theorem inv_sq_add_sq_log_eq {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ slitPlane)
    (hza : z ^ 2 + (a : ℂ) ^ 2 ≠ 0) :
    ((log z - log (-I * a)) / (z - -I * a) - (log z - log (I * a)) / (z - I * a)) /
        (2 * I * a) =
      (π * z / (2 * a) - log (z / a)) / (z ^ 2 + (a : ℂ) ^ 2) := by
  set L := log (z / a)
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hden : (z - -I * a) * (z - I * a) = z ^ 2 + (a : ℂ) ^ 2 := by
    have hneg : z - -I * (a : ℂ) = z + I * (a : ℂ) := by ring
    rw [hneg, ← sq_sub_sq, mul_pow, I_sq]
    ring
  have hb : z - -I * a ≠ 0 := by
    intro h
    exact hza (by rw [← hden, h, zero_mul])
  have hd : z - I * a ≠ 0 := by
    intro h
    exact hza (by rw [← hden, h, mul_zero])
  have hL : L = log z - log (a : ℂ) := log_div_ofReal_eq_sub ha hz
  have hL1 : log z - log (-I * a) = L + I * (π / 2) := by
    rw [log_neg_I_mul_ofReal ha, hL]
    ring
  have hL2 : log z - log (I * a) = L - I * (π / 2) := by
    rw [log_I_mul_ofReal ha, hL]
    ring
  rw [hL1, hL2, div_sub_div _ _ hb hd, hden]
  have hnum : (L + I * (π / 2)) * (z - I * a) - (z - -I * a) * (L - I * (π / 2)) =
      I * (π * z - 2 * (a : ℂ) * L) := by
    ring
  rw [hnum, div_div]
  have hassoc : (z ^ 2 + (a : ℂ) ^ 2) * (2 * I * a) =
      I * ((z ^ 2 + (a : ℂ) ^ 2) * (2 * a)) := by
    ring
  rw [hassoc, mul_div_mul_left _ _ I_ne_zero]
  field_simp [ha0, hza]

/-- GAPS entry 9.10. On `t ≥ 0`, `1/((t^2 + a^2)(z + t))` splits over `t ± Ia`
(Synopsis 9.10). -/
theorem inv_sq_add_sq_integrand {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ slitPlane) {t : ℝ}
    (ht : 0 ≤ t) :
    ((t ^ 2 + a ^ 2 : ℝ) : ℂ)⁻¹ / (z + t) =
      (((t : ℂ) + -I * a)⁻¹ * ((t : ℂ) + z)⁻¹ -
        ((t : ℂ) + I * a)⁻¹ * ((t : ℂ) + z)⁻¹) / (2 * I * a) := by
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hu : (t : ℂ) + -I * a ≠ 0 :=
    slitPlane_ne_zero (TauCeti.ofReal_add_mem_slitPlane (mul_neg_I_ofReal_mem_slitPlane ha) ht)
  have hv : (t : ℂ) + I * a ≠ 0 :=
    slitPlane_ne_zero (TauCeti.ofReal_add_mem_slitPlane (mul_I_ofReal_mem_slitPlane ha) ht)
  have hc : (2 : ℂ) * I * a ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) ha0
  have hvu : (t : ℂ) + I * a - ((t : ℂ) + -I * a) = 2 * I * a := by ring
  have hsq : ((t : ℂ) + -I * a) * ((t : ℂ) + I * a) = ((t ^ 2 + a ^ 2 : ℝ) : ℂ) := by
    have hneg : (t : ℂ) + -I * a = (t : ℂ) - I * a := by ring
    rw [hneg, mul_comm, ← sq_sub_sq, mul_pow, I_sq, ofReal_add, ofReal_pow, ofReal_pow]
    ring
  have _hz := hz
  rw [div_eq_mul_inv, add_comm z (t : ℂ), mul_comm, ← hsq, mul_comm, ← mul_inv]
  exact (inv_sub_inv_div_two_mul hu hv hc hvu).symm

/-- Synopsis 9.10: `S[1/(t² + a²)](z) = (π z/(2a) - log(z/a))/(z² + a²)` for `a > 0`, `z` in
the slit plane, `z ≠ ±ia` (removable singularities). GAPS entry 9.10; Zayed, Table 8.1,
p. 195. -/
theorem hasStieltjesTransform_inv_sq_add_sq {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ slitPlane)
    (hza : z ^ 2 + (a : ℂ) ^ 2 ≠ 0) :
    HasStieltjesTransform 1 (fun t : ℝ => ((t ^ 2 + a ^ 2 : ℝ) : ℂ)⁻¹) z
      ((π * z / (2 * a) - Complex.log (z / a)) / (z ^ 2 + (a : ℂ) ^ 2)) := by
  have hpos := mul_I_ofReal_mem_slitPlane ha
  have hneg := mul_neg_I_ofReal_mem_slitPlane ha
  have hne_pos : I * (a : ℂ) ≠ z := by
    intro h
    exact hza (by rw [← h, mul_pow, I_sq]; ring)
  have hne_neg : -I * (a : ℂ) ≠ z := by
    intro h
    have hneg : -I * (a : ℂ) = -(I * (a : ℂ)) := neg_mul I (a : ℂ)
    exact hza (by rw [← h, hneg, neg_sq, mul_pow, I_sq]; ring)
  have hint1 := integrableOn_inv_mul_inv_add hneg hz
  have hint2 := integrableOn_inv_mul_inv_add hpos hz
  set f1 : ℝ → ℂ := fun t => ((t : ℂ) + -I * a)⁻¹ * ((t : ℂ) + z)⁻¹
  set f2 : ℝ → ℂ := fun t => ((t : ℂ) + I * a)⁻¹ * ((t : ℂ) + z)⁻¹
  have heq : (fun t : ℝ => (z + t) ^ (-1 : ℂ) • ((t ^ 2 + a ^ 2 : ℝ) : ℂ)⁻¹) =
      fun t : ℝ => ((t ^ 2 + a ^ 2 : ℝ) : ℂ)⁻¹ / (z + t) := by
    ext t
    exact cpow_neg_one_smul (fun s : ℝ => ((s ^ 2 + a ^ 2 : ℝ) : ℂ)⁻¹) z t
  have hint : IntegrableOn (fun t : ℝ => ((t ^ 2 + a ^ 2 : ℝ) : ℂ)⁻¹ / (z + t)) (Ioi 0) := by
    refine Integrable.congr (Integrable.const_mul (hint1.sub hint2) (2 * I * (a : ℂ))⁻¹) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [mul_comm, ← div_eq_mul_inv]
    exact (inv_sq_add_sq_integrand ha hz ht.le).symm
  have hval : ∫ t in Ioi (0 : ℝ), ((t ^ 2 + a ^ 2 : ℝ) : ℂ)⁻¹ / (z + t) =
      (π * z / (2 * a) - log (z / a)) / (z ^ 2 + (a : ℂ) ^ 2) := by
    calc ∫ t in Ioi (0 : ℝ), ((t ^ 2 + a ^ 2 : ℝ) : ℂ)⁻¹ / (z + t)
        = ∫ t in Ioi (0 : ℝ), (f1 t - f2 t) / (2 * I * a) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          exact inv_sq_add_sq_integrand ha hz ht.le
      _ = (∫ t in Ioi (0 : ℝ), f1 t - f2 t) / (2 * I * a) :=
          integral_div (2 * I * (a : ℂ)) fun t => f1 t - f2 t
      _ = ((∫ t in Ioi (0 : ℝ), f1 t) - ∫ t in Ioi (0 : ℝ), f2 t) / (2 * I * a) := by
          rw [integral_sub hint1 hint2]
      _ = ((log z - log (-I * a)) / (z - -I * a) -
            (log z - log (I * a)) / (z - I * a)) / (2 * I * a) := by
          rw [integral_inv_mul_inv_add_Ioi hneg hz hne_neg,
            integral_inv_mul_inv_add_Ioi hpos hz hne_pos]
      _ = (π * z / (2 * a) - log (z / a)) / (z ^ 2 + (a : ℂ) ^ 2) :=
          inv_sq_add_sq_log_eq ha hz hza
  have hst := hasStieltjesTransform_integral (heq ▸ hint)
  rwa [heq, hval] at hst

/-- Synopsis 9.10: `S[sin(k√t)](z) = π e^{-k√z}` for `k > 0`, `z` in the slit plane (improper
integral). GAPS entry 9.10; Zayed, Table 8.1, p. 195. -/
theorem hasStieltjesTransform_sin_sqrt {k : ℝ} (hk : 0 < k) {z : ℂ} (hz : z ∈ slitPlane) :
    HasStieltjesTransform 1 (fun t : ℝ => (Real.sin (k * √t) : ℂ)) z
      (π * cexp (-k * z ^ (1 / 2 : ℂ))) := by
  -- BLOCKED: substitution t = u^2 leads to a Fourier integral not yet proved in this file
  sorry

/-- Synopsis 9.10: `S[cos(k√t)/√t](z) = π z^{-1/2} e^{-k√z}` for `k > 0`, `z` in the slit plane.
GAPS entry 9.10; Zayed, Table 8.1, p. 195. -/
theorem hasStieltjesTransform_cos_sqrt_div_sqrt {k : ℝ} (hk : 0 < k) {z : ℂ}
    (hz : z ∈ slitPlane) :
    HasStieltjesTransform 1 (fun t : ℝ => (Real.cos (k * √t) / √t : ℂ)) z
      (π / z ^ (1 / 2 : ℂ) * cexp (-k * z ^ (1 / 2 : ℂ))) := by
  -- BLOCKED: substitution t = u^2 leads to a Fourier integral not yet proved in this file
  sorry

end SFIT.Stieltjes
