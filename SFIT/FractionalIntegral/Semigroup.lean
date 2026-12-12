/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.FractionalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import DLMF.AlgebraicAnalytic.Summability.FubiniFractional
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Power rule, integrability and the semigroup law of Riemann–Liouville integrals

For `0 < re α` and `f` integrable on `(a, b)` with values in a complex Banach space:

* `riemannLiouvilleIntegral_sub_cpow`: the power rule
  `I^α_{a+} [(y - a) ^ (β - 1)] (x) = Γ(β) / Γ(α + β) (x - a) ^ (α + β - 1)` for `0 < re β`,
  `a < x` (GAPS entry 13.1(v); Rubin, Example 2.1, p. 36). It is derived from lean-DLMF's
  `DLMF.AlgebraicAnalytic.fractionalIntegral_cpow` by a shift.
* `integral_sub_cpow_mul_sub_cpow`: the shifted Beta integral
  `∫ t in u..x, (x - t) ^ (α - 1) (t - u) ^ (β - 1) = Γ(α) Γ(β) / Γ(α + β) (x - u) ^ (α + β - 1)`.
* `integrable_riemannLiouvilleKernel_smul`: the kernel `1_{y < x} (x - y) ^ (α - 1) • f y` is
  integrable on `(a, b)²`.
* `ae_integrableOn_riemannLiouvilleIntegrand`: the integral defining `I^α_{a+} f (x)` converges
  absolutely for almost every `x ∈ (a, b)` (GAPS entry 13.1(i)).
* `integrableOn_riemannLiouvilleIntegral` and `integral_norm_riemannLiouvilleIntegral_le`:
  `I^α_{a+}` maps `L¹(a, b)` to itself with norm at most `(b - a) ^ re α / (re α |Γ(α)|)`
  (the case `p = 1` of GAPS entry 13.1(ii)).
* `riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn`: the semigroup law at a
  point `x` under absolute integrability of the triangle integrand, and its consequences
  `riemannLiouvilleIntegral_riemannLiouvilleIntegral_ae` (almost everywhere on `(a, b)`) and
  `riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_one_le` (everywhere on `(a, b)` when
  `1 ≤ re (α + β)`) (GAPS entry 13.2(i); Rubin, Lemma 2.2, p. 36).
* `riemannLiouvilleIntegral_natCast_add_one`: `I^{n+1}_{a+} f (x) = ∫ y in a..x, I^n_{a+} f y`
  (GAPS entry 13.1(iv)).

The Fubini argument on the triangle `a < u < t < x` follows lean-DLMF's
`DLMF/AlgebraicAnalytic/Summability/FubiniFractional.lean` (scalar-valued, written there with
multiplication), here for vector-valued data with `•`.

Synopsis 13.1 and 13.2; GAPS entries 13.1 and 13.2.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace SFIT.FractionalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### The power rule and the Beta integral -/

/-- Power rule for the Riemann–Liouville integral: for `0 < re α`, `0 < re β` and `a < x`,
`I^α_{a+} [(y - a) ^ (β - 1)] (x) = Γ(β) / Γ(α + β) · (x - a) ^ (α + β - 1)`.
Synopsis 13.1; GAPS entry 13.1(v); Rubin, Example 2.1, p. 36. -/
theorem riemannLiouvilleIntegral_sub_cpow {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re)
    {a x : ℝ} (hx : a < x) :
    riemannLiouvilleIntegral α a (fun y ↦ ((y - a : ℝ) : ℂ) ^ (β - 1)) x =
      Complex.Gamma β / Complex.Gamma (α + β) * ((x - a : ℝ) : ℂ) ^ (α + β - 1) := by
  have h := DLMF.AlgebraicAnalytic.fractionalIntegral_cpow (α := α) (μ := β - 1) hα
    (by rw [Complex.sub_re, Complex.one_re]; linarith) (sub_pos.mpr hx)
  rw [DLMF.AlgebraicAnalytic.fractionalIntegral_def] at h
  rw [riemannLiouvilleIntegral_def, smul_eq_mul]
  have hs := intervalIntegral.integral_comp_add_right
    (fun y : ℝ ↦ ((x - y : ℝ) : ℂ) ^ (α - 1) • ((y - a : ℝ) : ℂ) ^ (β - 1))
    (a := 0) (b := x - a) a
  simp only [zero_add, sub_add_cancel] at hs
  rw [← hs]
  have he : (∫ t in (0 : ℝ)..x - a, ((x - (t + a) : ℝ) : ℂ) ^ (α - 1) •
      ((t + a - a : ℝ) : ℂ) ^ (β - 1)) =
      ∫ t in (0 : ℝ)..x - a, ((x - a - t : ℝ) : ℂ) ^ (α - 1) * (t : ℂ) ^ (β - 1) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [smul_eq_mul, add_sub_cancel_right]
    congr 3
    ring
  rw [he, h]
  congr 1
  · rw [show β - 1 + 1 = β by ring, show β - 1 + α + 1 = α + β by ring]
  · rw [show β - 1 + α = α + β - 1 by ring]

/-- The shifted Beta integral: for `0 < re α`, `0 < re β` and `u < x`,
`∫ t in u..x, (x - t) ^ (α - 1) (t - u) ^ (β - 1) = Γ(α) Γ(β) / Γ(α + β) (x - u) ^ (α + β - 1)`.
GAPS and Synopsis 13.2. -/
theorem integral_sub_cpow_mul_sub_cpow {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) {u x : ℝ}
    (hux : u < x) :
    ∫ t in u..x, ((x - t : ℝ) : ℂ) ^ (α - 1) * ((t - u : ℝ) : ℂ) ^ (β - 1) =
      Complex.Gamma α * Complex.Gamma β / Complex.Gamma (α + β) *
        ((x - u : ℝ) : ℂ) ^ (α + β - 1) := by
  have h := riemannLiouvilleIntegral_sub_cpow hα hβ hux
  rw [riemannLiouvilleIntegral_def, smul_eq_mul,
    inv_mul_eq_iff_eq_mul₀ (Complex.Gamma_ne_zero_of_re_pos hα)] at h
  simp only [smul_eq_mul] at h
  rw [h]
  ring

/-- The real shifted Beta integral: for `0 < A`, `0 < B` and `u < x`,
`∫ t in Ioo u x, (x - t) ^ (A - 1) (t - u) ^ (B - 1) = Γ(A) Γ(B) / Γ(A + B) (x - u) ^ (A + B - 1)`.
GAPS and Synopsis 13.2. -/
theorem integral_Ioo_sub_rpow_mul_sub_rpow {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {u x : ℝ}
    (hux : u < x) :
    ∫ t in Ioo u x, (x - t) ^ (A - 1) * (t - u) ^ (B - 1) =
      Real.Gamma A * Real.Gamma B / Real.Gamma (A + B) * (x - u) ^ (A + B - 1) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hux.le]
  have hc := integral_sub_cpow_mul_sub_cpow (α := A) (β := B) (by simpa using hA)
    (by simpa using hB) hux
  calc
    _ = ∫ t in u..x, ((x - t : ℝ) : ℂ) ^ ((A : ℂ) - 1) * ((t - u : ℝ) : ℂ) ^ ((B : ℂ) - 1) := by
      refine intervalIntegral.integral_congr_Ioo_of_le hux.le fun t ht ↦ ?_
      rw [Complex.ofReal_mul, Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le),
        Complex.ofReal_cpow (sub_nonneg.mpr ht.1.le)]
      simp only [Complex.ofReal_sub, Complex.ofReal_one]
    _ = _ := by
      rw [hc, ← Complex.ofReal_add, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_cpow (sub_nonneg.mpr hux.le)]
      simp only [Complex.Gamma_ofReal, Complex.ofReal_mul, Complex.ofReal_div]

/-! ### Integrability of the kernel on a square -/

/-- For `u ∈ (a, b)`, `(u, ∞) ∩ (a, b) = (u, b)`. GAPS 13.1, Synopsis 13.1. -/
private theorem Ioi_inter_Ioo_of_mem {a b u : ℝ} (hu : u ∈ Ioo a b) :
    Ioi u ∩ Ioo a b = Ioo u b := by
  ext x
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ⟨hu.1.trans h.1, h.2⟩⟩⟩

/-- On `u ∈ (a, b)`, the kernel weight `(b - u) ^ re α / re α` is at most its value at `u = a`.
GAPS 13.1, Synopsis 13.1. -/
private theorem rpow_div_le_of_mem_Ioo {α : ℂ} (hα : 0 < α.re) {a b u : ℝ} (hu : u ∈ Ioo a b)
    (c : ℝ) (hc : 0 ≤ c) :
    (b - u) ^ α.re / α.re * c ≤ (b - a) ^ α.re / α.re * c :=
  mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (sub_nonneg.mpr hu.2.le) (sub_le_sub_left hu.1.le _) hα.le) hα.le) hc

/-- A Tonelli criterion: if the sections `t ↦ K (t, u)` have integrable norms with integral
`w u` for almost every `u`, and `w · ‖f‖` is integrable, then `K (t, u) • f u` is integrable on
the product. GAPS 13.1, Synopsis 13.1. -/
theorem integrable_prod_smul_of_integral_norm {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {K : X × Y → ℂ} (hK : Measurable K) {f : Y → E} (hf : AEStronglyMeasurable f ν)
    {w : Y → ℝ}
    (hsec : ∀ᵐ u ∂ν, Integrable (fun t ↦ ‖K (t, u)‖) μ ∧ ∫ t, ‖K (t, u)‖ ∂μ = w u)
    (hw : Integrable (fun u ↦ w u * ‖f u‖) ν) :
    Integrable (fun p : X × Y ↦ K p • f p.2) (μ.prod ν) := by
  refine (integrable_prod_iff' (hK.aestronglyMeasurable.smul hf.comp_snd)).mpr ⟨?_, ?_⟩
  · filter_upwards [hsec] with u hu
    have hm : AEStronglyMeasurable (fun t ↦ K (t, u)) μ :=
      (hK.comp (measurable_prodMk_right (y := u))).aestronglyMeasurable
    have hKu : Integrable (fun t ↦ K (t, u)) μ := (integrable_norm_iff hm).mp hu.1
    exact hKu.smul_const (f u)
  · refine hw.congr ?_
    filter_upwards [hsec] with u hu
    rw [← hu.2, ← integral_mul_const]
    simp only [Pi.smul_apply', norm_smul]

/-- The norm of the kernel section `x ↦ 1_{u < x} |x - u| ^ (re α - 1)` integrates over `(a, b)`
to `(b - u) ^ re α / re α`, for `u ∈ (a, b)`. GAPS and Synopsis 13.1. -/
theorem integral_norm_riemannLiouvilleKernel_left {α : ℂ} (hα : 0 < α.re) {a b u : ℝ}
    (hu : u ∈ Ioo a b) :
    ∫ x in Ioo a b, ‖riemannLiouvilleKernel α (x, u)‖ = (b - u) ^ α.re / α.re := by
  have hW : (fun x ↦ ‖riemannLiouvilleKernel α (x, u)‖) =
      (Ioi u).indicator (fun x ↦ (x - u) ^ (α.re - 1)) := by
    funext x
    by_cases hx : u < x
    · simp only [riemannLiouvilleKernel, hx, ↓reduceIte, indicator_of_mem (mem_Ioi.mpr hx)]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hx)]
      simp
    · simp [riemannLiouvilleKernel, hx]
  have hC : Ioi u ∩ Ioo a b = Ioo u b := Ioi_inter_Ioo_of_mem hu
  rw [hW, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, hC,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.2.le,
    intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ (α.re - 1)), sub_self,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]

/-- For `f` integrable on `(a, b)` and `0 < re α`, the function
`(x, y) ↦ 1_{y < x} (x - y) ^ (α - 1) • f y` is integrable on `(a, b)²`. GAPS and Synopsis 13.1. -/
theorem integrable_riemannLiouvilleKernel_smul {α : ℂ} (hα : 0 < α.re) {a b : ℝ}
    {f : ℝ → E} (hf : IntegrableOn f (Ioo a b)) :
    Integrable (fun p : ℝ × ℝ ↦ riemannLiouvilleKernel α p • f p.2)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))) := by
  refine integrable_prod_smul_of_integral_norm (measurable_riemannLiouvilleKernel α)
    hf.aestronglyMeasurable (w := fun u ↦ (b - u) ^ α.re / α.re) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    refine ⟨Integrable.of_integral_ne_zero ?_, integral_norm_riemannLiouvilleKernel_left hα hu⟩
    rw [integral_norm_riemannLiouvilleKernel_left hα hu]
    exact (div_pos (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _) hα).ne'
  · refine (hf.norm.const_mul ((b - a) ^ α.re / α.re)).mono'
      ((by fun_prop : Measurable fun u : ℝ ↦ (b - u) ^ α.re / α.re).aestronglyMeasurable.mul
        hf.norm.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg
      (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _) hα.le) (norm_nonneg _))]
    exact rpow_div_le_of_mem_Ioo hα hu _ (norm_nonneg _)

/-- The section of the Riemann–Liouville kernel at `x ∈ (a, b)` integrates to the integral
defining `I^α_{a+} f (x)`. GAPS and Synopsis 13.1. -/
theorem integral_riemannLiouvilleKernel_smul_eq {α : ℂ} {a b x : ℝ} (hx : x ∈ Ioo a b)
    (f : ℝ → E) :
    ∫ y in Ioo a b, riemannLiouvilleKernel α (x, y) • f y =
      ∫ y in a..x, ((x - y : ℝ) : ℂ) ^ (α - 1) • f y := by
  have hW : (fun y ↦ riemannLiouvilleKernel α (x, y) • f y) =
      (Iio x).indicator (fun y ↦ ((x - y : ℝ) : ℂ) ^ (α - 1) • f y) := by
    funext y
    by_cases hy : y < x <;> simp [riemannLiouvilleKernel, hy]
  have hC : Iio x ∩ Ioo a b = Ioo a x := by rw [Set.Iio_inter_Ioo, min_eq_left hx.2.le]
  rw [hW, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, hC,
    intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]

/-- For `f` integrable on `(a, b)` and `0 < re α`, the integral defining `I^α_{a+} f (x)`
converges absolutely for almost every `x ∈ (a, b)`. Synopsis 13.1; GAPS entry 13.1(i); Rubin,
p. 35. -/
theorem ae_integrableOn_riemannLiouvilleIntegrand {α : ℂ} (hα : 0 < α.re) {a b : ℝ}
    {f : ℝ → E} (hf : IntegrableOn f (Ioo a b)) :
    ∀ᵐ x ∂volume.restrict (Ioo a b),
      IntegrableOn (fun y ↦ ((x - y : ℝ) : ℂ) ^ (α - 1) • f y) (Ioo a x) := by
  filter_upwards [(integrable_riemannLiouvilleKernel_smul hα hf).prod_right_ae,
    ae_restrict_mem measurableSet_Ioo] with x hx hxab
  have h := IntegrableOn.mono_set (t := Ioo a b) (s := Ioo a x) hx
    (Ioo_subset_Ioo_right hxab.2.le)
  refine h.congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
  simp [riemannLiouvilleKernel, hy.2]

/-- `I^α_{a+}` maps `L¹(a, b)` to `L¹(a, b)` for `0 < re α`. Synopsis 13.1; GAPS entry
13.1(ii) with `p = 1`; Rubin, (2.1.4), p. 36. -/
theorem integrableOn_riemannLiouvilleIntegral {α : ℂ} (hα : 0 < α.re) {a b : ℝ}
    {f : ℝ → E} (hf : IntegrableOn f (Ioo a b)) :
    IntegrableOn (riemannLiouvilleIntegral α a f) (Ioo a b) := by
  have h := ((integrable_riemannLiouvilleKernel_smul hα hf).integral_prod_left).smul
    (Complex.Gamma α)⁻¹
  refine IntegrableOn.congr_fun h (fun x hx ↦ ?_) measurableSet_Ioo
  simp only [Pi.smul_apply, riemannLiouvilleIntegral_def]
  rw [integral_riemannLiouvilleKernel_smul_eq hx]

/-- The `L¹(a, b)` bound
`∫_a^b ‖I^α_{a+} f‖ ≤ (b - a) ^ re α / (re α ‖Γ(α)‖) ∫_a^b ‖f‖` for `0 < re α`.
Synopsis 13.1; GAPS entry 13.1(ii) with `p = 1`; Rubin, (2.1.4), p. 36. -/
theorem integral_norm_riemannLiouvilleIntegral_le {α : ℂ} (hα : 0 < α.re) {a b : ℝ}
    {f : ℝ → E} (hf : IntegrableOn f (Ioo a b)) :
    ∫ x in Ioo a b, ‖riemannLiouvilleIntegral α a f x‖ ≤
      (b - a) ^ α.re / (α.re * ‖Complex.Gamma α‖) * ∫ x in Ioo a b, ‖f x‖ := by
  set μ := volume.restrict (Ioo a b)
  have hG := integrable_riemannLiouvilleKernel_smul hα hf
  have hpt : ∀ x ∈ Ioo a b, ‖riemannLiouvilleIntegral α a f x‖ ≤
      ‖Complex.Gamma α‖⁻¹ * ∫ y, ‖riemannLiouvilleKernel α (x, y) • f y‖ ∂μ := by
    intro x hx
    rw [riemannLiouvilleIntegral_def, norm_smul, norm_inv,
      ← integral_riemannLiouvilleKernel_smul_eq hx]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
  have hsec : ∀ y ∈ Ioo a b, ∫ x, ‖riemannLiouvilleKernel α (x, y) • f y‖ ∂μ ≤
      (b - a) ^ α.re / α.re * ‖f y‖ := by
    intro y hy
    simp only [norm_smul, integral_mul_const]
    rw [integral_norm_riemannLiouvilleKernel_left hα hy]
    exact rpow_div_le_of_mem_Ioo hα hy _ (norm_nonneg _)
  calc ∫ x, ‖riemannLiouvilleIntegral α a f x‖ ∂μ
      ≤ ∫ x, ‖Complex.Gamma α‖⁻¹ * ∫ y, ‖riemannLiouvilleKernel α (x, y) • f y‖ ∂μ ∂μ :=
        setIntegral_mono_on (integrableOn_riemannLiouvilleIntegral hα hf).norm
          (hG.norm.integral_prod_left.const_mul _) measurableSet_Ioo hpt
    _ = ‖Complex.Gamma α‖⁻¹ * ∫ y, ∫ x, ‖riemannLiouvilleKernel α (x, y) • f y‖ ∂μ ∂μ := by
        rw [integral_const_mul, ← integral_prod _ hG.norm, integral_prod_symm _ hG.norm]
    _ ≤ ‖Complex.Gamma α‖⁻¹ * ∫ y, (b - a) ^ α.re / α.re * ‖f y‖ ∂μ := by
        exact mul_le_mul_of_nonneg_left (setIntegral_mono_on hG.norm.integral_prod_right
          (hf.norm.const_mul _) measurableSet_Ioo hsec) (by positivity)
    _ = _ := by
        rw [integral_const_mul]
        field_simp

/-! ### The semigroup law -/

/-- The integrand of `I^α_{a+} I^β_{a+}` on the triangle `u < t`, without the data.
GAPS and Synopsis 13.2. -/
private def triangleKernel (α β : ℂ) (x : ℝ) (p : ℝ × ℝ) : ℂ :=
  if p.2 < p.1 then ((x - p.1 : ℝ) : ℂ) ^ (α - 1) * ((p.1 - p.2 : ℝ) : ℂ) ^ (β - 1) else 0

/-- The triangular product kernel is jointly measurable at any two orders.
GAPS and Synopsis 13.2(i), Rubin, Lemma 2.2, p. 36. -/
private theorem measurable_triangleKernel (α β : ℂ) (x : ℝ) :
    Measurable (triangleKernel α β x) := by
  unfold triangleKernel
  apply Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ measurable_const
  fun_prop

/-- The norm of a section of the triangle kernel integrates to a Beta value times a power.
GAPS and Synopsis 13.2. -/
private theorem integral_norm_triangleKernel {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re)
    {a x u : ℝ} (hu : u ∈ Ioo a x) :
    ∫ t in Ioo a x, ‖triangleKernel α β x (t, u)‖ =
      Real.Gamma α.re * Real.Gamma β.re / Real.Gamma (α.re + β.re) *
        (x - u) ^ (α.re + β.re - 1) := by
  have hC : Ioi u ∩ Ioo a x = Ioo u x := Ioi_inter_Ioo_of_mem hu
  calc ∫ t in Ioo a x, ‖triangleKernel α β x (t, u)‖
      = ∫ t in Ioo a x, (Ioi u).indicator
          (fun t ↦ (x - t) ^ (α.re - 1) * (t - u) ^ (β.re - 1)) t := by
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        by_cases h : u < t
        · simp only [triangleKernel, h, ↓reduceIte, indicator_of_mem (mem_Ioi.mpr h), norm_mul]
          rw [Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr ht.2),
            Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr h)]
          simp
        · simp [triangleKernel, h]
    _ = _ := by
        rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, hC,
          integral_Ioo_sub_rpow_mul_sub_rpow hα hβ hu.2]

/-- Integrability of the triangle integrand under the weighted integrability hypothesis.
GAPS and Synopsis 13.2. -/
private theorem integrable_triangleKernel_smul {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re)
    {a x : ℝ} {f : ℝ → E} (hm : AEStronglyMeasurable f (volume.restrict (Ioo a x)))
    (hw : IntegrableOn (fun u ↦ (x - u) ^ (α.re + β.re - 1) * ‖f u‖) (Ioo a x)) :
    Integrable (fun p : ℝ × ℝ ↦ triangleKernel α β x p • f p.2)
      ((volume.restrict (Ioo a x)).prod (volume.restrict (Ioo a x))) := by
  set C := Real.Gamma α.re * Real.Gamma β.re / Real.Gamma (α.re + β.re)
  have hC : 0 < C := div_pos (mul_pos (Real.Gamma_pos_of_pos hα) (Real.Gamma_pos_of_pos hβ))
    (Real.Gamma_pos_of_pos (add_pos hα hβ))
  refine integrable_prod_smul_of_integral_norm (measurable_triangleKernel α β x) hm
    (w := fun u ↦ C * (x - u) ^ (α.re + β.re - 1)) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    refine ⟨Integrable.of_integral_ne_zero ?_, integral_norm_triangleKernel hα hβ hu⟩
    rw [integral_norm_triangleKernel hα hβ hu]
    exact (mul_pos hC (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _)).ne'
  · exact (hw.const_mul C).congr (ae_of_all _ fun u ↦ by simp only; ring)

variable [CompleteSpace E]

omit [CompleteSpace E] in
/-- The `t`-section of the triangle integrand is `(x - t)^{α-1} • ∫_a^t (t - u)^{β-1} • f u`.
GAPS 13.2, Synopsis 13.2. -/
private theorem integral_triangleKernel_smul_right (α β : ℂ) {a x t : ℝ} (f : ℝ → E)
    (ht : t ∈ Ioo a x) :
    ∫ u in Ioo a x, triangleKernel α β x (t, u) • f u =
      ((x - t : ℝ) : ℂ) ^ (α - 1) • ∫ u in a..t, ((t - u : ℝ) : ℂ) ^ (β - 1) • f u := by
  have he : (fun u ↦ triangleKernel α β x (t, u) • f u) = (Iio t).indicator
      (fun u ↦ ((x - t : ℝ) : ℂ) ^ (α - 1) • (((t - u : ℝ) : ℂ) ^ (β - 1) • f u)) := by
    funext u
    by_cases h : u < t <;> simp [triangleKernel, h, mul_smul]
  have hs : Iio t ∩ Ioo a x = Ioo a t := by rw [Set.Iio_inter_Ioo, min_eq_left ht.2.le]
  rw [he, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, hs,
    integral_smul, intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]

/-- The `u`-section of the triangle integrand is the Beta value
`Γ(α) Γ(β) / Γ(α + β) (x - u)^{α+β-1} • f u`. GAPS 13.2, Synopsis 13.2. -/
private theorem integral_triangleKernel_smul_left {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re)
    {a x u : ℝ} (f : ℝ → E) (hu : u ∈ Ioo a x) :
    ∫ t in Ioo a x, triangleKernel α β x (t, u) • f u =
      (Complex.Gamma α * Complex.Gamma β / Complex.Gamma (α + β) *
        ((x - u : ℝ) : ℂ) ^ (α + β - 1)) • f u := by
  have he : (fun t ↦ triangleKernel α β x (t, u) • f u) = (Ioi u).indicator
      (fun t ↦ (((x - t : ℝ) : ℂ) ^ (α - 1) * ((t - u : ℝ) : ℂ) ^ (β - 1)) • f u) := by
    funext t
    by_cases h : u < t <;> simp [triangleKernel, h]
  rw [he, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    Ioi_inter_Ioo_of_mem hu, integral_smul_const, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hu.2.le, integral_sub_cpow_mul_sub_cpow hα hβ hu.2]

/-- The semigroup law at a point: for `0 < re α`, `0 < re β`, `a ≤ x` and `f` such that
`u ↦ (x - u) ^ (re α + re β - 1) ‖f u‖` is integrable on `(a, x)` (absolute convergence of the
triangle integral), `I^α_{a+} I^β_{a+} f (x) = I^{α+β}_{a+} f (x)`. Synopsis 13.2; GAPS entry
13.2(i); Rubin, Lemma 2.2, p. 36. -/
theorem riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn {α β : ℂ}
    (hα : 0 < α.re) (hβ : 0 < β.re) {a x : ℝ} (hax : a ≤ x) {f : ℝ → E}
    (hm : AEStronglyMeasurable f (volume.restrict (Ioo a x)))
    (hw : IntegrableOn (fun u ↦ (x - u) ^ (α.re + β.re - 1) * ‖f u‖) (Ioo a x)) :
    riemannLiouvilleIntegral α a (riemannLiouvilleIntegral β a f) x =
      riemannLiouvilleIntegral (α + β) a f x := by
  rcases hax.eq_or_lt with rfl | hx
  · simp
  set μ := volume.restrict (Ioo a x)
  set G : ℝ × ℝ → E := fun p ↦ triangleKernel α β x p • f p.2
  have hGi : Integrable G (μ.prod μ) := integrable_triangleKernel_smul hα hβ hm hw
  have hA (t : ℝ) (ht : t ∈ Ioo a x) := integral_triangleKernel_smul_right α β f ht
  have hB (u : ℝ) (hu : u ∈ Ioo a x) := integral_triangleKernel_smul_left hα hβ f hu
  have hΓα := Complex.Gamma_ne_zero_of_re_pos hα
  have hΓβ := Complex.Gamma_ne_zero_of_re_pos hβ
  have hΓ := Complex.Gamma_ne_zero_of_re_pos (s := α + β)
    (by rw [Complex.add_re]; linarith)
  have hL : ∫ t in a..x, ((x - t : ℝ) : ℂ) ^ (α - 1) • riemannLiouvilleIntegral β a f t =
      (Complex.Gamma β)⁻¹ • ∫ t, ∫ u, G (t, u) ∂μ ∂μ := by
    rw [intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [hA t ht, riemannLiouvilleIntegral_def, smul_comm]
  have hR : ∫ u, ∫ t, G (t, u) ∂μ ∂μ =
      (Complex.Gamma α * Complex.Gamma β / Complex.Gamma (α + β)) •
        ∫ u in a..x, ((x - u : ℝ) : ℂ) ^ (α + β - 1) • f u := by
    rw [intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [hB u hu, mul_smul]
  rw [riemannLiouvilleIntegral_def α, hL, integral_integral_swap (f := fun t u ↦ G (t, u)) hGi,
    hR, smul_smul, smul_smul, riemannLiouvilleIntegral_def]
  congr 1
  field_simp

/-- The semigroup law almost everywhere: for `0 < re α`, `0 < re β` and `f` integrable on
`(a, b)`, `I^α_{a+} I^β_{a+} f = I^{α+β}_{a+} f` almost everywhere on `(a, b)`.
Synopsis 13.2; GAPS entry 13.2(i); Rubin, Lemma 2.2, p. 36. -/
theorem riemannLiouvilleIntegral_riemannLiouvilleIntegral_ae {α β : ℂ} (hα : 0 < α.re)
    (hβ : 0 < β.re) {a b : ℝ} {f : ℝ → E} (hf : IntegrableOn f (Ioo a b)) :
    riemannLiouvilleIntegral α a (riemannLiouvilleIntegral β a f)
      =ᵐ[volume.restrict (Ioo a b)] riemannLiouvilleIntegral (α + β) a f := by
  have hαβ : 0 < (α + β).re := by rw [Complex.add_re]; linarith
  filter_upwards [ae_integrableOn_riemannLiouvilleIntegrand hαβ hf,
    ae_restrict_mem measurableSet_Ioo] with x hx hxab
  refine riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn hα hβ hxab.1.le
    (hf.mono_set (Ioo_subset_Ioo_right hxab.2.le)).aestronglyMeasurable
    (IntegrableOn.congr_fun hx.norm (fun u hu ↦ ?_) measurableSet_Ioo)
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hu.2)]
  simp

/-- The semigroup law everywhere when `1 ≤ re (α + β)`: for `0 < re α`, `0 < re β`, `a ≤ x` and
`f` integrable on `(a, x)`, `I^α_{a+} I^β_{a+} f (x) = I^{α+β}_{a+} f (x)`. Synopsis 13.2; GAPS
entry 13.2(i); Rubin, p. 36. -/
theorem riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_one_le {α β : ℂ}
    (hα : 0 < α.re) (hβ : 0 < β.re) (h1 : 1 ≤ α.re + β.re) {a x : ℝ} (hax : a ≤ x)
    {f : ℝ → E} (hf : IntegrableOn f (Ioo a x)) :
    riemannLiouvilleIntegral α a (riemannLiouvilleIntegral β a f) x =
      riemannLiouvilleIntegral (α + β) a f x := by
  refine riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn hα hβ hax
    hf.aestronglyMeasurable ?_
  refine (hf.norm.const_mul ((x - a) ^ (α.re + β.re - 1))).mono'
    ((by fun_prop : Measurable fun u : ℝ ↦ (x - u) ^ (α.re + β.re - 1)).aestronglyMeasurable.mul
      hf.norm.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)
    (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (sub_nonneg.mpr hu.2.le)
    (sub_le_sub_left hu.1.le _) (by linarith)) (norm_nonneg _)

/-- Integer orders are iterated integrals: for `1 ≤ n`, `a ≤ x` and `f` integrable on `(a, x)`,
`I^{n+1}_{a+} f (x) = ∫ y in a..x, I^n_{a+} f y`. Synopsis 13.1; GAPS entry 13.1(iv); Rubin,
p. 36. -/
theorem riemannLiouvilleIntegral_natCast_add_one {n : ℕ} (hn : 1 ≤ n) {a x : ℝ} (hax : a ≤ x)
    {f : ℝ → E} (hf : IntegrableOn f (Ioo a x)) :
    riemannLiouvilleIntegral ((n : ℂ) + 1) a f x =
      ∫ y in a..x, riemannLiouvilleIntegral n a f y := by
  have h := riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_one_le (α := 1) (β := n)
    (by simp) (by rw [Complex.natCast_re]; exact Nat.cast_pos.mpr (by omega)) (by simp) hax hf
  rw [riemannLiouvilleIntegral_one, add_comm] at h
  exact h.symm

end SFIT.FractionalIntegral
