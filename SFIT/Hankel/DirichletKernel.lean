/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Hankel.Boundedness
public import DLMF.Bessel.Lommel
public import DLMF.Bessel.Asymptotics
public import DLMF.Bessel.RealAxisBounds
public import DLMFMathlib.Analysis.Fourier.ImproperRiemannLebesgue

/-!
# The Hankel–Dirichlet kernel and localization

GAPS entry 10.2; synopsis 10.2. Source: Watson, §14.4 (Hankel's inversion theorem).

The partial Hankel inversion integral `∫₀^K k J_ν(k r₀) 𝓗_ν f(k) dk` equals
`∫₀^∞ f(ρ) ρ D_K(r₀, ρ) dρ` with the Hankel–Dirichlet kernel
`D_K(r₀, ρ) = ∫₀^K k J_ν(k r₀) J_ν(k ρ) dk`. Lommel's integral (lean-DLMF
`DLMF.Bessel.integral_mul_besselJ_mul_besselJ`, DLMF 10.22.5) gives `D_K` in closed form, and the
large-argument asymptotics of lean-DLMF `DLMF.Bessel.besselJ_sub_cos_isBigO` (DLMF 10.7.8), with
the improper Riemann–Lebesgue lemma of lean-DLMF, show that the contribution of a function
vanishing near `r₀` tends to `0`.

## Main results

* `SFIT.Hankel.hankelDirichletKernel`: the kernel `D_K(r₀, ρ)`.
* `SFIT.Hankel.hankelDirichletKernel_eq_div`: its closed form from Lommel's integral.
* `SFIT.Hankel.integral_mul_besselJ_mul_hankelTransform_eq`: the Fubini step.
* `SFIT.Hankel.tendsto_integral_mul_hankelDirichletKernel_of_eqOn_zero`: localization.
-/

public section

open Complex MeasureTheory Set Filter
open scoped Real Topology

namespace SFIT.Hankel

/-- The Bessel function `J_ν` is measurable on `ℂ`. Helper for GAPS 10.2, Synopsis 10.2. -/
theorem measurable_besselJ (ν : ℂ) : Measurable (besselJ ν) := by
  have h : besselJ ν = fun x => (x / 2) ^ ν * regularizedHGFun 0 {ν + 1} (-(x / 2) ^ 2) := by
    funext x; rfl
  rw [h]
  have hc : Continuous (regularizedHGFun 0 {ν + 1}) :=
    continuousOn_univ.mp (analyticOnNhd_regularizedHGFun_zero (b := {ν + 1})).continuousOn
  exact ((measurable_id.div_const 2).pow_const ν).mul
    (hc.measurable.comp ((measurable_id.div_const 2).pow_const 2).neg)

/-- The **Hankel–Dirichlet kernel** `D_K(r₀, ρ) = ∫₀^K k J_ν(k r₀) J_ν(k ρ) dk`, an interval
integral with Mathlib's principal-branch `Complex.besselJ`; it is `0` when the integrand is not
interval integrable (Bochner junk value). Partial Hankel inversion integrals are integrals of `f(ρ)
ρ D_K(r₀, ρ)`. GAPS 10.2, Synopsis 10.2; Watson §14.4. -/
noncomputable def hankelDirichletKernel (ν : ℂ) (r₀ K ρ : ℝ) : ℂ :=
  ∫ k in (0 : ℝ)..K, (k : ℂ) * besselJ ν (k * r₀) * besselJ ν (k * ρ)

/-- Closed form of the Hankel–Dirichlet kernel from Lommel's integral: for `-1 < re ν`, `K, ρ, r₀ >
0` and `ρ ≠ r₀`, `D_K(r₀, ρ) = K (ρ J_ν(K r₀) J_{ν-1}(K ρ) - r₀ J_{ν-1}(K r₀) J_ν(K ρ)) / (r₀² -
ρ²)`. GAPS 10.2, Synopsis 10.2; DLMF 10.22.5. -/
theorem hankelDirichletKernel_eq_div {ν : ℂ} (hν : -1 < ν.re) {r₀ K ρ : ℝ} (hr₀ : 0 < r₀)
    (hK : 0 < K) (hρ : 0 < ρ) (hne : ρ ≠ r₀) :
    hankelDirichletKernel ν r₀ K ρ =
      K * (ρ * besselJ ν (K * r₀) * besselJ (ν - 1) (K * ρ) -
        r₀ * besselJ (ν - 1) (K * r₀) * besselJ ν (K * ρ)) / ((r₀ : ℂ) ^ 2 - (ρ : ℂ) ^ 2) := by
  have hL := DLMF.Bessel.integral_mul_besselJ_mul_besselJ hν (mul_pos hK hr₀) (mul_pos hK hρ)
    (fun h => hne (mul_left_cancel₀ hK.ne' h).symm)
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun k : ℝ => (k : ℂ) * besselJ ν (k * r₀) * besselJ ν (k * ρ)) hK.ne' (a := 0) (b := 1)
  rw [mul_zero, mul_one] at hsub
  have h1 : ∫ x in (0 : ℝ)..1, ((K * x : ℝ) : ℂ) * besselJ ν ((K * x : ℝ) * r₀) *
      besselJ ν ((K * x : ℝ) * ρ) = K * ∫ t in (0 : ℝ)..1, (t : ℂ) *
        besselJ ν ((K * r₀ : ℝ) * t) * besselJ ν ((K * ρ : ℝ) * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    push_cast
    ring_nf
  rw [h1, hL] at hsub
  rw [eq_comm, inv_smul_eq_iff₀ hK.ne'] at hsub
  rw [hankelDirichletKernel, hsub, Complex.real_smul]
  have hK0 : (K : ℂ) ≠ 0 := ofReal_ne_zero.mpr hK.ne'
  have hd : (r₀ : ℂ) ^ 2 - (ρ : ℂ) ^ 2 ≠ 0 := by
    rw [← ofReal_pow, ← ofReal_pow, ← ofReal_sub, ofReal_ne_zero, sub_ne_zero]
    intro h
    exact hne (by nlinarith [sq_nonneg (ρ - r₀), sq_nonneg (ρ + r₀)])
  push_cast
  field_simp

/-- The Hankel–Dirichlet kernel is strongly measurable in `ρ`. GAPS 10.2, Synopsis 10.2. -/
theorem stronglyMeasurable_hankelDirichletKernel (ν : ℂ) (r₀ K : ℝ) :
    StronglyMeasurable (hankelDirichletKernel ν r₀ K) := by
  have hF : StronglyMeasurable (Function.uncurry fun ρ k : ℝ =>
      (k : ℂ) * besselJ ν (k * r₀) * besselJ ν (k * ρ)) := by
    refine Measurable.stronglyMeasurable ?_
    have hJ := measurable_besselJ ν
    exact (Complex.measurable_ofReal.comp measurable_snd).mul
      (hJ.comp (by fun_prop)) |>.mul (hJ.comp (by fun_prop))
  have h1 := hF.integral_prod_right (ν := volume.restrict (Ioc 0 K))
  have h2 := hF.integral_prod_right (ν := volume.restrict (Ioc K 0))
  exact h1.sub h2

/-- If `√r f(r)` is integrable on `(0, ∞)` then `f` is a.e. strongly measurable there. Helper for
GAPS 10.2, Synopsis 10.2. -/
theorem aestronglyMeasurable_of_integrableOn_sqrt_mul {f : ℝ → ℂ}
    (hf : IntegrableOn (fun r => Real.sqrt r * f r) (Ioi 0)) :
    AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
  have h := ((Complex.measurable_ofReal.comp Real.continuous_sqrt.measurable).inv
    |>.aestronglyMeasurable).mul hf.aestronglyMeasurable
  refine h.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hs : (Real.sqrt r : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne'
  simp only [Pi.mul_apply, Function.comp_apply, Pi.inv_apply]
  field_simp

/-- Crude bound for the Hankel–Dirichlet kernel: for `re ν ≥ -1/2` there is `A ≥ 0` with `√r₀ √ρ
|D_K(r₀, ρ)| ≤ A K` for all `r₀, ρ > 0`, `K ≥ 0`. GAPS 10.2, Synopsis 10.2. -/
theorem norm_hankelDirichletKernel_le {ν : ℂ} (hν : -1 / 2 ≤ ν.re) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ r₀ K ρ : ℝ, 0 < r₀ → 0 ≤ K → 0 < ρ →
      Real.sqrt r₀ * Real.sqrt ρ * ‖hankelDirichletKernel ν r₀ K ρ‖ ≤ A * K := by
  obtain ⟨A, hA, hb⟩ := norm_mul_besselJ_mul_le hν
  refine ⟨A ^ 2, by positivity, fun r₀ K ρ hr₀ hK hρ => ?_⟩
  have hr : 0 < Real.sqrt r₀ * Real.sqrt ρ := by positivity
  rw [← le_div_iff₀' hr, mul_div_assoc]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := K)
    (C := A ^ 2 / (Real.sqrt r₀ * Real.sqrt ρ))
    (f := fun k : ℝ => (k : ℂ) * besselJ ν (k * r₀) * besselJ ν (k * ρ)) fun k hk => by
      rw [uIoc_of_le hK] at hk
      have hk0 : 0 < k := hk.1
      have h1 := hb r₀ k hr₀ hk0
      have h2 := hb k ρ hk0 hρ
      rw [mul_comm (r₀ : ℂ) (k : ℂ)] at h1
      have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ.ne'
      have e : (k : ℂ) * besselJ ν (k * r₀) * besselJ ν (k * ρ) =
          ((k : ℂ) * besselJ ν (k * r₀)) * ((ρ : ℂ) * besselJ ν (k * ρ)) / ρ := by
        field_simp
      rw [e, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
      have hsk := Real.sqrt_pos.mpr hk0
      have hsρ := Real.sqrt_pos.mpr hρ
      have hsr := Real.sqrt_pos.mpr hr₀
      calc ‖(k : ℂ) * besselJ ν (k * r₀)‖ * ‖(ρ : ℂ) * besselJ ν (k * ρ)‖ / ρ
          ≤ (A / Real.sqrt r₀ * Real.sqrt k) * (A / Real.sqrt k * Real.sqrt ρ) / ρ := by
            gcongr
        _ = A ^ 2 / (Real.sqrt r₀ * Real.sqrt ρ) := by
            field_simp
            rw [Real.sq_sqrt hρ.le]
  rw [hankelDirichletKernel]
  rw [sub_zero, abs_of_nonneg hK] at h
  exact h.trans_eq (by ring)

/-- For `re ν ≥ -1/2` and `√r f ∈ L¹(0, ∞)`, the function `ρ ↦ f(ρ) ρ D_K(r₀, ρ)` is integrable on
`(0, ∞)`. GAPS 10.2, Synopsis 10.2. -/
theorem integrableOn_mul_hankelDirichletKernel {ν : ℂ} (hν : -1 / 2 ≤ ν.re) {f : ℝ → ℂ}
    (hf : IntegrableOn (fun r => Real.sqrt r * f r) (Ioi 0)) {r₀ K : ℝ} (hr₀ : 0 < r₀)
    (hK : 0 ≤ K) :
    IntegrableOn (fun ρ => f ρ * ρ * hankelDirichletKernel ν r₀ K ρ) (Ioi 0) := by
  obtain ⟨A, hA, hb⟩ := norm_hankelDirichletKernel_le hν
  have hm : AEStronglyMeasurable (fun ρ : ℝ => (Real.sqrt ρ : ℂ) * hankelDirichletKernel ν r₀ K ρ)
      (volume.restrict (Ioi 0)) :=
    ((Complex.measurable_ofReal.comp Real.continuous_sqrt.measurable).aestronglyMeasurable).mul
      (stronglyMeasurable_hankelDirichletKernel ν r₀ K).aestronglyMeasurable
  have h : IntegrableOn (fun ρ : ℝ => (Real.sqrt ρ : ℂ) * f ρ *
      ((Real.sqrt ρ : ℂ) * hankelDirichletKernel ν r₀ K ρ)) (Ioi 0) :=
    hf.mul_bdd hm (c := A * K / Real.sqrt r₀) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    have hsr := Real.sqrt_pos.mpr hr₀
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), le_div_iff₀ hsr]
    linarith [hb r₀ K ρ hr₀ hK hρ])
  refine h.congr_fun (fun ρ hρ => ?_) measurableSet_Ioi
  have hs : (Real.sqrt ρ : ℂ) * Real.sqrt ρ = ρ := by
    rw [← ofReal_mul, Real.mul_self_sqrt (le_of_lt hρ)]
  rw [← hs]
  ring

/-- The integrand `k J_ν(k r₀) J_ν(k ρ) f(ρ) ρ` is integrable on `(0, K] × (0, ∞)` when `re ν ≥
-1/2` and `√r f ∈ L¹(0, ∞)`; this justifies Fubini in GAPS 10.2, Synopsis 10.2. -/
theorem integrable_uncurry_mul_besselJ_mul_besselJ {ν : ℂ} (hν : -1 / 2 ≤ ν.re) {f : ℝ → ℂ}
    (hf : IntegrableOn (fun r => Real.sqrt r * f r) (Ioi 0)) {r₀ : ℝ} (hr₀ : 0 < r₀) (K : ℝ) :
    Integrable (Function.uncurry fun k ρ : ℝ =>
        (k : ℂ) * besselJ ν (k * r₀) * besselJ ν (k * ρ) * (f ρ * ρ))
      ((volume.restrict (Ioc 0 K)).prod (volume.restrict (Ioi 0))) := by
  obtain ⟨A, hA, hb⟩ := norm_mul_besselJ_mul_le hν
  have hfm := aestronglyMeasurable_of_integrableOn_sqrt_mul hf
  have hJ := measurable_besselJ ν
  have hmeas : Measurable fun z : ℝ × ℝ =>
      (z.1 : ℂ) * besselJ ν (z.1 * r₀) * besselJ ν (z.1 * z.2) * z.2 :=
    ((Complex.measurable_ofReal.comp measurable_fst).mul (hJ.comp (by fun_prop))).mul
      (hJ.comp (by fun_prop)) |>.mul (Complex.measurable_ofReal.comp measurable_snd)
  have hg : Integrable (fun z : ℝ × ℝ => A ^ 2 / Real.sqrt r₀ * ‖Real.sqrt z.2 * f z.2‖)
      ((volume.restrict (Ioc 0 K)).prod (volume.restrict (Ioi 0))) :=
    (integrable_const (A ^ 2 / Real.sqrt r₀)).mul_prod hf.norm
  refine hg.mono' ((hmeas.aestronglyMeasurable.mul hfm.comp_snd).congr
    (Eventually.of_forall fun z => by simp only [Function.uncurry, Pi.mul_apply]; ring)) ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with z hz
  obtain ⟨hk, hρ⟩ := hz
  have hk0 : 0 < z.1 := hk.1
  have hρ0 : 0 < z.2 := hρ
  have h1 := hb r₀ z.1 hr₀ hk0
  have h2 := hb z.1 z.2 hk0 hρ0
  rw [mul_comm (r₀ : ℂ) (z.1 : ℂ)] at h1
  have e : Function.uncurry (fun k ρ : ℝ =>
      (k : ℂ) * besselJ ν (k * r₀) * besselJ ν (k * ρ) * (f ρ * ρ)) z =
      ((z.1 : ℂ) * besselJ ν (z.1 * r₀)) * ((z.2 : ℂ) * besselJ ν (z.1 * z.2)) * f z.2 := by
    simp only [Function.uncurry]
    ring
  set a := (z.1 : ℂ) * besselJ ν (z.1 * r₀)
  set b := (z.2 : ℂ) * besselJ ν (z.1 * z.2)
  rw [e, norm_mul (a * b), norm_mul a b, norm_mul (Real.sqrt z.2 : ℂ), Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsk := Real.sqrt_pos.mpr hk0
  calc ‖a‖ * ‖b‖ * ‖f z.2‖
      ≤ (A / Real.sqrt r₀ * Real.sqrt z.1) * (A / Real.sqrt z.1 * Real.sqrt z.2) * ‖f z.2‖ := by
        gcongr
    _ = A ^ 2 / Real.sqrt r₀ * (Real.sqrt z.2 * ‖f z.2‖) := by
        field_simp

/-- **Fubini step of Hankel inversion**: for `re ν ≥ -1/2`, `√r f ∈ L¹(0, ∞)`, `r₀ > 0` and `K ≥ 0`,
`∫₀^K k J_ν(k r₀) 𝓗_ν f(k) dk = ∫₀^∞ f(ρ) ρ D_K(r₀, ρ) dρ`. GAPS 10.2, Synopsis 10.2; Watson §14.4.
-/
theorem integral_mul_besselJ_mul_hankelTransform_eq {ν : ℂ} (hν : -1 / 2 ≤ ν.re) {f : ℝ → ℂ}
    (hf : IntegrableOn (fun r => Real.sqrt r * f r) (Ioi 0)) {r₀ K : ℝ} (hr₀ : 0 < r₀)
    (hK : 0 ≤ K) :
    ∫ k in (0 : ℝ)..K, (k * besselJ ν (k * r₀)) * hankelTransform ν f k =
      ∫ ρ in Ioi (0 : ℝ), f ρ * ρ * hankelDirichletKernel ν r₀ K ρ := by
  set F : ℝ → ℝ → ℂ := fun k ρ => (k : ℂ) * besselJ ν (k * r₀) * besselJ ν (k * ρ) * (f ρ * ρ)
    with hFdef
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc 0 K)).prod (volume.restrict (Ioi 0))) :=
    integrable_uncurry_mul_besselJ_mul_besselJ hν hf hr₀ K
  rw [intervalIntegral.integral_of_le hK]
  calc ∫ k in Ioc 0 K, (k * besselJ ν (k * r₀)) * hankelTransform ν f k
        = ∫ k in Ioc 0 K, ∫ ρ in Ioi 0, F k ρ := by
          refine setIntegral_congr_fun measurableSet_Ioc fun k _ => ?_
          rw [hankelTransform_complex, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
          simp only [hFdef]
          ring
    _ = ∫ ρ in Ioi 0, ∫ k in Ioc 0 K, F k ρ := integral_integral_swap hint
    _ = _ := by
          refine setIntegral_congr_fun measurableSet_Ioi fun ρ _ => ?_
          simp only [hFdef]
          rw [integral_mul_const, hankelDirichletKernel, intervalIntegral.integral_of_le hK]
          ring



/-- For `re ν ≥ -1/2` there is `B ≥ 0` with `√x |J_{ν-1}(x)| ≤ B (1 + 1/x)` for `x > 0`. Helper for
GAPS 10.2, Synopsis 10.2. -/
theorem exists_sqrt_mul_norm_besselJ_sub_one_le {ν : ℂ} (hν : -1 / 2 ≤ ν.re) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, 0 < x → Real.sqrt x * ‖besselJ (ν - 1) x‖ ≤ B * (1 + x⁻¹) := by
  obtain ⟨T, M, K, hT, hM, hK, h0, h1⟩ :=
    DLMF.Bessel.exists_norm_besselJ_mul_bounds (ν - 1) one_pos
  refine ⟨max (M * T ^ (ν.re + 1 / 2)) K, le_max_of_le_right hK, fun x hx => ?_⟩
  have hsq : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
  have hx1 : 0 < x⁻¹ := inv_pos.mpr hx
  rcases le_or_gt x T with hxT | hxT
  · have hb := h0 x ⟨hx, hxT⟩
    rw [ofReal_one, one_mul, sub_re, one_re] at hb
    have e : x ^ (1 / 2 : ℝ) * x ^ (ν.re - 1) = x ^ (ν.re + 1 / 2) * x⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hx, ← Real.rpow_add hx]
      ring_nf
    calc Real.sqrt x * ‖besselJ (ν - 1) x‖ ≤ x ^ (1 / 2 : ℝ) * (M * x ^ (ν.re - 1)) := by
          rw [hsq]; exact mul_le_mul_of_nonneg_left hb (by positivity)
      _ = M * x ^ (ν.re + 1 / 2) * x⁻¹ := by rw [mul_left_comm, e, mul_assoc]
      _ ≤ M * T ^ (ν.re + 1 / 2) * x⁻¹ := by
          gcongr
          linarith
      _ ≤ max (M * T ^ (ν.re + 1 / 2)) K * (1 + x⁻¹) := by
          gcongr
          · exact le_max_left _ _
          · linarith
  · have hb := h1 x hxT
    rw [ofReal_one, one_mul] at hb
    calc Real.sqrt x * ‖besselJ (ν - 1) x‖ ≤ x ^ (1 / 2 : ℝ) * (K * x ^ (-(1 / 2) : ℝ)) := by
          rw [hsq]; exact mul_le_mul_of_nonneg_left hb (by positivity)
      _ = K * (x ^ (1 / 2 : ℝ) * x ^ (-(1 / 2) : ℝ)) := by ring
      _ = K := by rw [← Real.rpow_add hx]; norm_num
      _ ≤ max (M * T ^ (ν.re + 1 / 2)) K * (1 + x⁻¹) := by
          calc K ≤ max (M * T ^ (ν.re + 1 / 2)) K := le_max_right _ _
            _ = max (M * T ^ (ν.re + 1 / 2)) K * 1 := (mul_one _).symm
            _ ≤ _ := by gcongr; linarith

/-- Large-argument bound: for real `μ` there are `C` and `X > 0` with `|√x J_μ(x) - √(2/π) cos(x -
μπ/2 - π/4)| ≤ C / x` for `x ≥ X`. GAPS 10.2, Synopsis 10.2; DLMF 10.7.8. -/
theorem exists_norm_sqrt_mul_besselJ_sub_cos_le (μ : ℝ) :
    ∃ C X : ℝ, 0 < X ∧ ∀ x : ℝ, X ≤ x →
      ‖(Real.sqrt x : ℂ) * besselJ μ x -
        (Real.sqrt (2 / π) : ℂ) * Real.cos (x - (μ * π / 2 + π / 4))‖ ≤ C / x := by
  obtain ⟨c, hc⟩ := (DLMF.Bessel.besselJ_sub_cos_isBigO (μ : ℂ)).bound
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hc.and (eventually_gt_atTop 0))
  refine ⟨c, max X 1, by positivity, fun x hx => ?_⟩
  obtain ⟨h, hx0⟩ := hX x (le_trans (le_max_left _ _) hx)
  have hs : Real.sqrt x * Real.sqrt (2 / (π * x)) = Real.sqrt (2 / π) := by
    rw [← Real.sqrt_mul hx0.le]
    congr 1
    field_simp
  have e : (Real.sqrt x : ℂ) * besselJ μ x -
      (Real.sqrt (2 / π) : ℂ) * Real.cos (x - (μ * π / 2 + π / 4)) =
      (Real.sqrt x : ℂ) * (besselJ μ x -
        (Real.sqrt (2 / (π * x)) : ℂ) * cos (x - μ * π / 2 - π / 4)) := by
    rw [← hs]
    push_cast
    ring_nf
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [Real.norm_of_nonneg (by positivity)] at h
  calc Real.sqrt x * ‖besselJ μ x - (Real.sqrt (2 / (π * x)) : ℂ) * cos (x - μ * π / 2 - π / 4)‖
      ≤ Real.sqrt x * (c * x ^ (-(3 / 2) : ℝ)) := by gcongr
    _ = c * (x ^ (1 / 2 : ℝ) * x ^ (-(3 / 2) : ℝ)) := by rw [Real.sqrt_eq_rpow]; ring
    _ = c / x := by
        rw [← Real.rpow_add hx0]
        norm_num [Real.rpow_neg_one, div_eq_mul_inv]

/-- Riemann–Lebesgue lemma with a phase: for `G ∈ L¹(0, ∞)`, `∫₀^∞ G(ρ) cos(Kρ - θ) dρ → 0` as `K →
∞`. Helper for GAPS 10.2, Synopsis 10.2. -/
theorem tendsto_integral_mul_cos_mul_sub {G : ℝ → ℂ} (hG : IntegrableOn G (Ioi 0)) (θ : ℝ) :
    Tendsto (fun K : ℝ => ∫ ρ in Ioi 0, G ρ * Real.cos (K * ρ - θ)) atTop (𝓝 0) := by
  have h₀ := Complex.tendsto_setIntegral_exp_mul_I_cocompact G (measurableSet_Ioi (a := (0 : ℝ)))
  have h₁ := h₀.mono_left atTop_le_cocompact
  have h₂ := h₀.comp (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)
  have hsum := (h₁.const_mul (exp (-(θ * I)) / 2)).add (h₂.const_mul (exp (θ * I) / 2))
  rw [mul_zero, mul_zero, add_zero] at hsum
  have hint : ∀ x : ℝ, IntegrableOn (fun t : ℝ => exp (I * x * t) * G t) (Ioi 0) := fun x =>
    hG.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun t => by
      rw [show I * x * t = ((x * t : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I])
  refine hsum.congr fun K => ?_
  simp only [Function.comp_apply]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hint K).const_mul _)
    ((hint (-K)).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
  have e1 : exp (-(θ * I)) * exp (I * K * ρ) = exp (((K * ρ - θ : ℝ) : ℂ) * I) := by
    rw [← exp_add]; congr 1; push_cast; ring
  have e2 : exp (θ * I) * exp (I * ((-K : ℝ) : ℂ) * ρ) = exp (-((K * ρ - θ : ℝ) : ℂ) * I) := by
    rw [← exp_add]; congr 1; push_cast; ring
  simp only
  rw [Complex.ofReal_cos, Complex.cos]
  linear_combination (G ρ / 2) * e1 + (G ρ / 2) * e2

/-- Riemann–Lebesgue lemma for asymptotically cosine kernels: if `G ∈ L¹(0, ∞)`, `h(x) - c cos(x -
θ) → 0` as `x → ∞` and `|G(ρ) h(Kρ)|` has an integrable majorant for `K ≥ 1`, then `∫₀^∞ G(ρ) h(Kρ)
dρ → 0`. Helper for GAPS 10.2, Synopsis 10.2. -/
theorem tendsto_integral_mul_comp_mul_atTop {G h : ℝ → ℂ} (hG : IntegrableOn G (Ioi 0))
    (hh : Measurable h) {c : ℂ} {θ : ℝ}
    (hlim : Tendsto (fun x => h x - c * Real.cos (x - θ)) atTop (𝓝 0))
    {F : ℝ → ℝ} (hF : IntegrableOn F (Ioi 0))
    (hdom : ∀ K : ℝ, 1 ≤ K → ∀ ρ : ℝ, 0 < ρ → ‖G ρ * h (K * ρ)‖ ≤ F ρ) :
    Tendsto (fun K : ℝ => ∫ ρ in Ioi 0, G ρ * h (K * ρ)) atTop (𝓝 0) := by
  set e : ℝ → ℂ := fun x => h x - c * Real.cos (x - θ) with he
  have hem : Measurable e := hh.sub (measurable_const.mul (by fun_prop))
  have hGm := hG.aestronglyMeasurable
  have hbd : ∀ K : ℝ, 1 ≤ K → ∀ ρ : ℝ, 0 < ρ → ‖G ρ * e (K * ρ)‖ ≤ F ρ + ‖c‖ * ‖G ρ‖ := by
    intro K hK ρ hρ
    have hcos : ‖((Real.cos (K * ρ - θ) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    calc ‖G ρ * e (K * ρ)‖ = ‖G ρ * h (K * ρ) - c * (G ρ * Real.cos (K * ρ - θ))‖ := by
          rw [he]; ring_nf
      _ ≤ ‖G ρ * h (K * ρ)‖ + ‖c‖ * (‖G ρ‖ * 1) := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul c, norm_mul (G ρ) ((Real.cos (K * ρ - θ) : ℝ) : ℂ)]
          gcongr
      _ ≤ F ρ + ‖c‖ * ‖G ρ‖ := by rw [mul_one]; gcongr; exact hdom K hK ρ hρ
  have hmeasK : ∀ K : ℝ, AEStronglyMeasurable (fun ρ => G ρ * e (K * ρ))
      (volume.restrict (Ioi 0)) := fun K =>
    hGm.mul (hem.comp (measurable_const_mul K)).aestronglyMeasurable
  have hbound_int : IntegrableOn (fun ρ => F ρ + ‖c‖ * ‖G ρ‖) (Ioi 0) :=
    hF.add (hG.norm.const_mul _)
  have hbdae : ∀ K : ℝ, 1 ≤ K →
      ∀ᵐ ρ ∂(volume.restrict (Ioi 0)), ‖G ρ * e (K * ρ)‖ ≤ F ρ + ‖c‖ * ‖G ρ‖ := fun K hK => by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    exact hbd K hK ρ hρ
  have herr : Tendsto (fun K : ℝ => ∫ ρ in Ioi 0, G ρ * e (K * ρ)) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (l := atTop)
      (F := fun K ρ => G ρ * e (K * ρ)) (f := fun _ => (0 : ℂ)) _
      (Eventually.of_forall hmeasK)
      ((eventually_ge_atTop 1).mono hbdae) hbound_int ?_
    · simpa using h
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
      have := (hlim.comp (tendsto_id.atTop_mul_const (mem_Ioi.mp hρ))).const_mul (G ρ)
      rw [mul_zero] at this
      exact this
  have hsum := ((tendsto_integral_mul_cos_mul_sub hG θ).const_mul c).add herr
  rw [mul_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hi1 : IntegrableOn (fun ρ => G ρ * ((Real.cos (K * ρ - θ) : ℝ) : ℂ)) (Ioi 0) :=
    hG.mul_bdd (c := 1) (by fun_prop) (Eventually.of_forall fun ρ => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hi2 : IntegrableOn (fun ρ => G ρ * e (K * ρ)) (Ioi 0) :=
    hbound_int.mono' (hmeasK K) (hbdae K hK)
  rw [← integral_const_mul, ← integral_add (hi1.const_mul c) hi2]
  refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
  simp only [he]
  ring


/-- If `ρ > 0` lies outside `(r₀ - δ, r₀ + δ)` then `δ (r₀ + ρ) ≤ |r₀² - ρ²|`. Helper for GAPS 10.2,
Synopsis 10.2. -/
theorem mul_le_abs_sq_sub_sq {r₀ δ ρ : ℝ} (hρ : 0 < ρ) (hr₀ : 0 < r₀) (hδ : 0 < δ)
    (hρδ : ρ ∉ Ioo (r₀ - δ) (r₀ + δ)) : δ * (r₀ + ρ) ≤ |r₀ ^ 2 - ρ ^ 2| := by
  rw [show r₀ ^ 2 - ρ ^ 2 = (r₀ - ρ) * (r₀ + ρ) by ring, abs_mul,
    abs_of_pos (by linarith : 0 < r₀ + ρ)]
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hρδ
  rcases hρδ with h | h
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith)]; linarith

/-- Factorized closed form of `ρ D_K(r₀, ρ)` for `ρ ≠ r₀`, separating the factors depending on `K
r₀` from those depending on `K ρ`. GAPS 10.2, Synopsis 10.2; DLMF 10.22.5. -/
theorem mul_hankelDirichletKernel_eq_sub {ν : ℂ} (hν : -1 < ν.re) {r₀ K ρ : ℝ} (hr₀ : 0 < r₀)
    (hK : 0 < K) (hρ : 0 < ρ) (hne : ρ ≠ r₀) :
    (ρ : ℂ) * hankelDirichletKernel ν r₀ K ρ =
      ((Real.sqrt K : ℂ) * besselJ ν (K * r₀)) *
          ((ρ : ℂ) * Real.sqrt ρ / ((r₀ : ℂ) ^ 2 - (ρ : ℂ) ^ 2) *
            ((Real.sqrt (K * ρ) : ℂ) * besselJ (ν - 1) ((K * ρ : ℝ) : ℂ))) -
        r₀ * ((Real.sqrt K : ℂ) * besselJ (ν - 1) (K * r₀)) *
          ((Real.sqrt ρ : ℂ) / ((r₀ : ℂ) ^ 2 - (ρ : ℂ) ^ 2) *
            ((Real.sqrt (K * ρ) : ℂ) * besselJ ν ((K * ρ : ℝ) : ℂ))) := by
  have hd : (r₀ : ℂ) ^ 2 - (ρ : ℂ) ^ 2 ≠ 0 := by
    rw [← ofReal_pow, ← ofReal_pow, ← ofReal_sub, ofReal_ne_zero, sub_ne_zero]
    intro h
    exact hne (by nlinarith [sq_nonneg (ρ - r₀), sq_nonneg (ρ + r₀)])
  rw [hankelDirichletKernel_eq_div hν hr₀ hK hρ hne, Real.sqrt_mul hK.le, ofReal_mul K ρ]
  generalize besselJ ν (↑K * ↑r₀) = a
  generalize besselJ ν (↑K * ↑ρ) = b
  generalize besselJ (ν - 1) (↑K * ↑r₀) = c
  generalize besselJ (ν - 1) (↑K * ↑ρ) = d
  have hK2 : ((Real.sqrt K : ℝ) : ℂ) ^ 2 = K := by
    rw [← ofReal_pow, Real.sq_sqrt hK.le]
  have hρ2 : ((Real.sqrt ρ : ℝ) : ℂ) ^ 2 = ρ := by
    rw [← ofReal_pow, Real.sq_sqrt hρ.le]
  push_cast
  rw [← hρ2] at hd
  rw [← hK2, ← hρ2]
  field_simp

/-- `√x J_μ(x) - √(2/π) cos(x - μπ/2 - π/4) → 0` as `x → ∞` for real `μ`. GAPS 10.2, Synopsis 10.2;
DLMF 10.7.8. -/
theorem tendsto_sqrt_mul_besselJ_sub_cos {μ : ℝ} {μ' : ℂ} (hμ : (μ : ℂ) = μ') :
    Tendsto (fun x : ℝ => (Real.sqrt x : ℂ) * besselJ μ' x -
      (Real.sqrt (2 / π) : ℂ) * Real.cos (x - (μ * π / 2 + π / 4))) atTop (𝓝 0) := by
  subst hμ
  obtain ⟨C, X, -, h⟩ := exists_norm_sqrt_mul_besselJ_sub_cos_le μ
  exact squeeze_zero_norm' (eventually_atTop.mpr ⟨X, h⟩)
    (tendsto_const_nhds.div_atTop tendsto_id)

/-- If `√r g ∈ L¹(0, ∞)`, `g` vanishes near `r₀` and `|w(ρ)| ≤ M (r₀ + ρ)`, then `g(ρ) w(ρ) √ρ /
(r₀² - ρ²)` is integrable on `(0, ∞)`. Helper for GAPS 10.2, Synopsis 10.2. -/
theorem integrableOn_mul_div_sq_sub_sq {g w : ℝ → ℂ}
    (hg : IntegrableOn (fun r => Real.sqrt r * g r) (Ioi 0)) (hw : Measurable w) {r₀ δ M : ℝ}
    (hr₀ : 0 < r₀) (hδ : 0 < δ) (hzero : EqOn g 0 (Ioo (r₀ - δ) (r₀ + δ))) (hM : 0 ≤ M)
    (hwM : ∀ ρ : ℝ, 0 < ρ → ‖w ρ‖ ≤ M * (r₀ + ρ)) :
    IntegrableOn (fun ρ => g ρ * (w ρ * Real.sqrt ρ / ((r₀ : ℂ) ^ 2 - (ρ : ℂ) ^ 2))) (Ioi 0) := by
  have hmeas : Measurable fun ρ : ℝ => w ρ * ((r₀ : ℂ) ^ 2 - (ρ : ℂ) ^ 2)⁻¹ :=
    hw.mul (by fun_prop)
  refine (hg.norm.const_mul (M / δ)).mono' ((hg.aestronglyMeasurable.mul
    hmeas.aestronglyMeasurable).congr (Eventually.of_forall fun ρ => ?_)) ?_
  · simp only [Pi.mul_apply]
    ring
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
  by_cases hm : ρ ∈ Ioo (r₀ - δ) (r₀ + δ)
  · rw [hzero hm, Pi.zero_apply, zero_mul, norm_zero]
    positivity
  have hd := mul_le_abs_sq_sub_sq hρ hr₀ hδ hm
  have hρ0 : 0 < ρ := hρ
  have hdpos : 0 < |r₀ ^ 2 - ρ ^ 2| := lt_of_lt_of_le (by positivity) hd
  have hn : ‖(r₀ : ℂ) ^ 2 - (ρ : ℂ) ^ 2‖ = |r₀ ^ 2 - ρ ^ 2| := by
    rw [← ofReal_pow, ← ofReal_pow, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hwle : ‖w ρ‖ ≤ M / δ * |r₀ ^ 2 - ρ ^ 2| := by
    calc ‖w ρ‖ ≤ M * (r₀ + ρ) := hwM ρ hρ
      _ = M / δ * (δ * (r₀ + ρ)) := by field_simp
      _ ≤ M / δ * |r₀ ^ 2 - ρ ^ 2| := by gcongr
  rw [norm_mul, norm_div, norm_mul, hn, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc ‖g ρ‖ * (‖w ρ‖ * Real.sqrt ρ / |r₀ ^ 2 - ρ ^ 2|)
      ≤ ‖g ρ‖ * (M / δ * |r₀ ^ 2 - ρ ^ 2| * Real.sqrt ρ / |r₀ ^ 2 - ρ ^ 2|) := by gcongr
    _ = M / δ * (Real.sqrt ρ * ‖g ρ‖) := by field_simp

/-- The function `x ↦ √x J_μ(x)` is measurable. Helper for GAPS 10.2, Synopsis 10.2. -/
theorem measurable_sqrt_mul_besselJ (μ : ℂ) :
    Measurable fun x : ℝ => (Real.sqrt x : ℂ) * besselJ μ (x : ℂ) :=
  (Complex.measurable_ofReal.comp Real.continuous_sqrt.measurable).mul
    ((measurable_besselJ μ).comp Complex.measurable_ofReal)

/-- For `ν ≥ -1/2` and `G ∈ L¹(0, ∞)`, `∫₀^∞ G(ρ) √(Kρ) J_ν(Kρ) dρ` exists for `K > 0` and tends to
`0` as `K → ∞`. GAPS 10.2, Synopsis 10.2. -/
theorem tendsto_integral_mul_sqrt_mul_besselJ {ν : ℝ} (hν : -1 / 2 ≤ ν) {G : ℝ → ℂ}
    (hG : IntegrableOn G (Ioi 0)) :
    (∀ K : ℝ, 0 < K → IntegrableOn (fun ρ => G ρ *
        ((Real.sqrt (K * ρ) : ℂ) * besselJ ν ((K * ρ : ℝ) : ℂ))) (Ioi 0)) ∧
    Tendsto (fun K : ℝ => ∫ ρ in Ioi 0, G ρ *
        ((Real.sqrt (K * ρ) : ℂ) * besselJ ν ((K * ρ : ℝ) : ℂ))) atTop (𝓝 0) := by
  obtain ⟨A, hA, hU⟩ := exists_sqrt_mul_norm_besselJ_le (ν := ν) (by rw [ofReal_re]; exact hν)
  have hm := measurable_sqrt_mul_besselJ ν
  have hdom : ∀ K : ℝ, 0 < K → ∀ ρ : ℝ, 0 < ρ →
      ‖G ρ * ((Real.sqrt (K * ρ) : ℂ) * besselJ ν ((K * ρ : ℝ) : ℂ))‖ ≤ A * ‖G ρ‖ := by
    intro K hK ρ hρ
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hU _ (mul_pos hK hρ)) (norm_nonneg _)
  have hmK : ∀ K : ℝ, AEStronglyMeasurable (fun ρ => G ρ *
      ((Real.sqrt (K * ρ) : ℂ) * besselJ ν ((K * ρ : ℝ) : ℂ))) (volume.restrict (Ioi 0)) :=
    fun K => hG.aestronglyMeasurable.mul (hm.comp (measurable_const_mul K)).aestronglyMeasurable
  have hT := tendsto_integral_mul_comp_mul_atTop
    (h := fun x : ℝ => (Real.sqrt x : ℂ) * besselJ ν (x : ℂ)) hG hm
    (tendsto_sqrt_mul_besselJ_sub_cos rfl) (hG.norm.const_mul A)
    (fun K hK ρ hρ => hdom K (by linarith) ρ hρ)
  refine ⟨fun K hK => (hG.norm.const_mul A).mono' (hmK K) ?_, hT⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
  exact hdom K hK ρ hρ

/-- For `ν ≥ -1/2`, `G₁, G₂ ∈ L¹(0, ∞)` with `|G₁(ρ)| ≤ ρ |G₂(ρ)|`, `∫₀^∞ G₁(ρ) √(Kρ) J_{ν-1}(Kρ)
dρ` exists for `K ≥ 1` and tends to `0` as `K → ∞`. GAPS 10.2, Synopsis 10.2. -/
theorem tendsto_integral_mul_sqrt_mul_besselJ_sub_one {ν : ℝ} (hν : -1 / 2 ≤ ν)
    {G₁ G₂ : ℝ → ℂ} (hG₁ : IntegrableOn G₁ (Ioi 0)) (hG₂ : IntegrableOn G₂ (Ioi 0))
    (hG : ∀ ρ : ℝ, 0 < ρ → ‖G₁ ρ‖ ≤ ρ * ‖G₂ ρ‖) :
    (∀ K : ℝ, 1 ≤ K → IntegrableOn (fun ρ => G₁ ρ *
        ((Real.sqrt (K * ρ) : ℂ) * besselJ ((ν : ℂ) - 1) ((K * ρ : ℝ) : ℂ))) (Ioi 0)) ∧
    Tendsto (fun K : ℝ => ∫ ρ in Ioi 0, G₁ ρ *
        ((Real.sqrt (K * ρ) : ℂ) * besselJ ((ν : ℂ) - 1) ((K * ρ : ℝ) : ℂ))) atTop (𝓝 0) := by
  obtain ⟨B, hB, hV⟩ := exists_sqrt_mul_norm_besselJ_sub_one_le (ν := ν)
    (by rw [ofReal_re]; exact hν)
  have hm := measurable_sqrt_mul_besselJ ((ν : ℂ) - 1)
  have hdom : ∀ K : ℝ, 1 ≤ K → ∀ ρ : ℝ, 0 < ρ →
      ‖G₁ ρ * ((Real.sqrt (K * ρ) : ℂ) * besselJ ((ν : ℂ) - 1) ((K * ρ : ℝ) : ℂ))‖ ≤
        B * (‖G₁ ρ‖ + ‖G₂ ρ‖) := by
    intro K hK ρ hρ
    have hKρ : 0 < K * ρ := mul_pos (by linarith) hρ
    have h1 := hV _ hKρ
    have h2 : (K * ρ)⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρ (by nlinarith)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc ‖G₁ ρ‖ * (Real.sqrt (K * ρ) * ‖besselJ ((ν : ℂ) - 1) ((K * ρ : ℝ) : ℂ)‖)
        ≤ ‖G₁ ρ‖ * (B * (1 + ρ⁻¹)) := by
          exact mul_le_mul_of_nonneg_left (h1.trans (by gcongr)) (norm_nonneg _)
      _ = B * (‖G₁ ρ‖ + ρ⁻¹ * ‖G₁ ρ‖) := by ring
      _ ≤ B * (‖G₁ ρ‖ + ‖G₂ ρ‖) := by
          gcongr
          rw [inv_mul_le_iff₀ hρ]
          exact hG ρ hρ
  have hF : IntegrableOn (fun ρ => B * (‖G₁ ρ‖ + ‖G₂ ρ‖)) (Ioi 0) :=
    (hG₁.norm.add hG₂.norm).const_mul B
  have hmK : ∀ K : ℝ, AEStronglyMeasurable (fun ρ => G₁ ρ *
      ((Real.sqrt (K * ρ) : ℂ) * besselJ ((ν : ℂ) - 1) ((K * ρ : ℝ) : ℂ)))
      (volume.restrict (Ioi 0)) :=
    fun K => hG₁.aestronglyMeasurable.mul (hm.comp (measurable_const_mul K)).aestronglyMeasurable
  have hT := tendsto_integral_mul_comp_mul_atTop
    (h := fun x : ℝ => (Real.sqrt x : ℂ) * besselJ ((ν : ℂ) - 1) (x : ℂ)) hG₁ hm
    (tendsto_sqrt_mul_besselJ_sub_cos (μ := ν - 1) (by push_cast; ring)) hF hdom
  refine ⟨fun K hK => hF.mono' (hmK K) ?_, hT⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
  exact hdom K hK ρ hρ

/-- Rescaling: a bound `√(K r₀) |J_μ(K r₀)| ≤ A` gives `|√K J_μ(K r₀)| ≤ A / √r₀`. Helper for GAPS
10.2, Synopsis 10.2. -/
theorem norm_sqrt_mul_besselJ_mul_le {μ : ℂ} {A r₀ K : ℝ} (hr₀ : 0 < r₀) (hK : 0 < K)
    (h : Real.sqrt (K * r₀) * ‖besselJ μ ((K * r₀ : ℝ) : ℂ)‖ ≤ A) :
    ‖(Real.sqrt K : ℂ) * besselJ μ (K * r₀)‖ ≤ A / Real.sqrt r₀ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    le_div_iff₀ (Real.sqrt_pos.mpr hr₀), ← ofReal_mul]
  calc Real.sqrt K * ‖besselJ μ ((K * r₀ : ℝ) : ℂ)‖ * Real.sqrt r₀
      = Real.sqrt (K * r₀) * ‖besselJ μ ((K * r₀ : ℝ) : ℂ)‖ := by
        rw [Real.sqrt_mul hK.le]; ring
    _ ≤ A := h

/-- For `g` vanishing near `r₀`, the integral `∫₀^∞ g(ρ) ρ D_K(r₀, ρ) dρ` splits into two products
of a `K r₀` factor and an integral of `g` against `√(Kρ) J_{ν-1}(Kρ)` or `√(Kρ) J_ν(Kρ)`. GAPS 10.2,
Synopsis 10.2. -/
theorem integral_mul_hankelDirichletKernel_eq_of_eqOn_zero {ν : ℝ} (hν : -1 / 2 ≤ ν)
    {g : ℝ → ℂ} {r₀ δ K : ℝ}
    (hr₀ : 0 < r₀) (hδ : 0 < δ) (hzero : EqOn g 0 (Ioo (r₀ - δ) (r₀ + δ))) (hK : 0 < K)
    (hi₁ : IntegrableOn (fun ρ => g ρ * ((ρ : ℂ) * Real.sqrt ρ / ((r₀ : ℂ) ^ 2 - (ρ : ℂ) ^ 2)) *
      ((Real.sqrt (K * ρ) : ℂ) * besselJ ((ν : ℂ) - 1) ((K * ρ : ℝ) : ℂ))) (Ioi 0))
    (hi₂ : IntegrableOn (fun ρ => g ρ * ((Real.sqrt ρ : ℂ) / ((r₀ : ℂ) ^ 2 - (ρ : ℂ) ^ 2)) *
      ((Real.sqrt (K * ρ) : ℂ) * besselJ ν ((K * ρ : ℝ) : ℂ))) (Ioi 0)) :
    ∫ ρ in Ioi 0, g ρ * ρ * hankelDirichletKernel ν r₀ K ρ =
      ((Real.sqrt K : ℂ) * besselJ ν (K * r₀)) * (∫ ρ in Ioi 0,
        g ρ * ((ρ : ℂ) * Real.sqrt ρ / ((r₀ : ℂ) ^ 2 - (ρ : ℂ) ^ 2)) *
          ((Real.sqrt (K * ρ) : ℂ) * besselJ ((ν : ℂ) - 1) ((K * ρ : ℝ) : ℂ))) -
      r₀ * ((Real.sqrt K : ℂ) * besselJ ((ν : ℂ) - 1) (K * r₀)) * (∫ ρ in Ioi 0,
        g ρ * ((Real.sqrt ρ : ℂ) / ((r₀ : ℂ) ^ 2 - (ρ : ℂ) ^ 2)) *
          ((Real.sqrt (K * ρ) : ℂ) * besselJ ν ((K * ρ : ℝ) : ℂ))) := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hi₁.const_mul _)
    (hi₂.const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
  by_cases hm : ρ ∈ Ioo (r₀ - δ) (r₀ + δ)
  · simp only [hzero hm, Pi.zero_apply, zero_mul, mul_zero, sub_zero]
  have hne : ρ ≠ r₀ := fun h => hm (by rw [h]; constructor <;> linarith)
  have hνre : -1 < (ν : ℂ).re := by rw [ofReal_re]; linarith
  rw [mul_assoc (g ρ), mul_hankelDirichletKernel_eq_sub hνre hr₀ hK hρ hne]
  ring

/-- **Localization in Hankel inversion**: for `ν ≥ -1/2`, `√r g ∈ L¹(0, ∞)` and `g = 0` on `(r₀ - δ,
r₀ + δ)`, `∫₀^∞ g(ρ) ρ D_K(r₀, ρ) dρ → 0` as `K → ∞`. GAPS 10.2, Synopsis 10.2; Watson §14.4. -/
theorem tendsto_integral_mul_hankelDirichletKernel_of_eqOn_zero {ν : ℝ} (hν : -1 / 2 ≤ ν)
    {g : ℝ → ℂ} (hg : IntegrableOn (fun r => Real.sqrt r * g r) (Ioi 0)) {r₀ δ : ℝ}
    (hr₀ : 0 < r₀) (hδ : 0 < δ) (hzero : EqOn g 0 (Ioo (r₀ - δ) (r₀ + δ))) :
    Tendsto (fun K => ∫ ρ in Ioi 0, g ρ * ρ * hankelDirichletKernel ν r₀ K ρ) atTop (𝓝 0) := by
  have hνre : -1 / 2 ≤ (ν : ℂ).re := by rw [ofReal_re]; exact hν
  obtain ⟨A, hA, hU⟩ := exists_sqrt_mul_norm_besselJ_le hνre
  obtain ⟨B, hB, hV⟩ := exists_sqrt_mul_norm_besselJ_sub_one_le hνre
  set d : ℝ → ℂ := fun ρ => (r₀ : ℂ) ^ 2 - (ρ : ℂ) ^ 2 with hd
  have hG₁ : IntegrableOn (fun ρ => g ρ * ((ρ : ℂ) * Real.sqrt ρ / d ρ)) (Ioi 0) :=
    integrableOn_mul_div_sq_sub_sq hg (by fun_prop) hr₀ hδ hzero zero_le_one fun ρ hρ => by
      rw [Complex.norm_real, Real.norm_of_nonneg hρ.le]; linarith
  have hG₂ : IntegrableOn (fun ρ => g ρ * ((Real.sqrt ρ : ℂ) / d ρ)) (Ioi 0) := by
    simpa only [one_mul] using integrableOn_mul_div_sq_sub_sq (w := fun _ => 1) hg
      measurable_const hr₀ hδ hzero (M := r₀⁻¹) (by positivity) fun ρ hρ => by
        rw [norm_one, inv_mul_eq_div, le_div_iff₀ hr₀]; linarith
  obtain ⟨hi₁, hT₁⟩ := tendsto_integral_mul_sqrt_mul_besselJ_sub_one hν hG₁ hG₂ fun ρ hρ => by
    rw [norm_mul, norm_mul, norm_div, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ.le]
    exact le_of_eq (by ring)
  obtain ⟨hi₂, hT₂⟩ := tendsto_integral_mul_sqrt_mul_besselJ hν hG₂
  have hb : ∀ K : ℝ, r₀⁻¹ ≤ K →
      ‖(Real.sqrt K : ℂ) * besselJ ((ν : ℂ) - 1) (K * r₀)‖ ≤ 2 * B / Real.sqrt r₀ := by
    intro K hK
    have hKr : 1 ≤ K * r₀ := by
      have := (inv_le_iff_one_le_mul₀ hr₀).mp hK
      linarith [mul_comm r₀ K]
    refine norm_sqrt_mul_besselJ_mul_le hr₀ (lt_of_lt_of_le (inv_pos.mpr hr₀) hK)
      ((hV _ (by linarith)).trans ?_)
    nlinarith [inv_le_one_of_one_le₀ hKr]
  refine squeeze_zero_norm' (a := fun K => A / Real.sqrt r₀ * ‖∫ ρ in Ioi 0, g ρ *
      ((ρ : ℂ) * Real.sqrt ρ / d ρ) * ((Real.sqrt (K * ρ) : ℂ) *
        besselJ ((ν : ℂ) - 1) ((K * ρ : ℝ) : ℂ))‖ +
      r₀ * (2 * B / Real.sqrt r₀) * ‖∫ ρ in Ioi 0, g ρ * ((Real.sqrt ρ : ℂ) / d ρ) *
        ((Real.sqrt (K * ρ) : ℂ) * besselJ ν ((K * ρ : ℝ) : ℂ))‖) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop r₀⁻¹] with K hK1 hKr
    have hK : 0 < K := by linarith
    rw [integral_mul_hankelDirichletKernel_eq_of_eqOn_zero hν hr₀ hδ hzero hK (hi₁ K hK1)
      (hi₂ K hK)]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_sqrt_mul_besselJ_mul_le hr₀ hK (hU _ (by positivity)))
        (norm_nonneg _)
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀.le]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb K hKr) hr₀.le)
        (norm_nonneg _)
  · have h := ((hT₁.norm.const_mul (A / Real.sqrt r₀)).add
      (hT₂.norm.const_mul (r₀ * (2 * B / Real.sqrt r₀))))
    simpa only [norm_zero, mul_zero, add_zero] using h



end SFIT.Hankel
