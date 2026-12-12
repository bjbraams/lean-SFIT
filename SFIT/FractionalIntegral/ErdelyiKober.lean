/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.FractionalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic

import SFIT.FractionalIntegral.Weyl
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Erdélyi–Kober operators

For `0 < re α`, `η ∈ ℂ` and `f` on `(0, ∞)`:

* `erdelyiKoberIntegral_cpow`: the power formula
  `I^α_η [r^λ] (t) = Γ(η + λ/2 + 1) / Γ(η + λ/2 + 1 + α) t^λ` for `re (η + λ/2) > -1` (GAPS entry
  13.9(ii));
* `erdelyiKoberIntegral_erdelyiKoberIntegral` and
  `erdelyiKoberIntegralRight_erdelyiKoberIntegralRight`: the semigroup laws
  `I^β_{η+α} I^α_η = I^{α+β}_η` and `K^α_η K^β_{η+α} = K^{α+β}_η` on smooth
  functions with compact support in `(0, ∞)` (13.9(ii)), proved by conjugating
  to the quadratic semigroups;
* `exists_differentiable_erdelyiKoberIntegral`: the entire continuation in `α` with value `f` at
  `α = 0` (13.9(i)), admitted;
* `riemannLiouvilleIntegralSq_eq`, `weylIntegralSq_eq`: `I^α_{±,2} f (t) = I^α_± (f ∘ √) (t²)`
  (13.9(iii));
* `riemannLiouvilleIntegralSq_riemannLiouvilleIntegralSq`, `weylIntegralSq_weylIntegralSq`: the
  semigroup laws of `I_{±,2}` under absolute convergence of the right-hand side (13.9(iii)).

Synopsis 13.9; GAPS entry 13.9. Rubin, §2.6.1, (2.6.1)–(2.6.7), pp. 64–65, and §2.6.2,
(2.6.8)–(2.6.10) and Lemma 2.42, p. 65.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff

namespace SFIT.FractionalIntegral

/-- Squaring sends `(0, t)` onto `(0, t ^ 2)`. GAPS entry 13.9(iii). -/
private theorem image_sq_Ioo {t : ℝ} (ht : 0 < t) :
    (fun r : ℝ ↦ r ^ 2) '' Ioo 0 t = Ioo 0 (t ^ 2) := by
  ext u
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [mem_Ioo] at hr ⊢
    exact ⟨sq_pos_of_pos hr.1, (sq_lt_sq₀ hr.1.le ht.le).mpr hr.2⟩
  · intro hu
    rw [mem_Ioo] at hu
    refine ⟨Real.sqrt u, ?_, Real.sq_sqrt hu.1.le⟩
    rw [mem_Ioo, ← Real.sqrt_sq ht.le]
    exact ⟨Real.sqrt_pos.mpr hu.1, Real.sqrt_lt_sqrt hu.1.le hu.2⟩

/-- Squaring sends `(t, ∞)` onto `(t ^ 2, ∞)`. GAPS entry 13.9(iii). -/
private theorem image_sq_Ioi {t : ℝ} (ht : 0 < t) :
    (fun r : ℝ ↦ r ^ 2) '' Ioi t = Ioi (t ^ 2) := by
  ext u
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [mem_Ioi] at hr ⊢
    exact (sq_lt_sq₀ ht.le (ht.trans hr).le).mpr hr
  · intro hu
    rw [mem_Ioi] at hu
    have hu0 : 0 < u := (sq_pos_of_pos ht).trans hu
    refine ⟨Real.sqrt u, ?_, Real.sq_sqrt hu0.le⟩
    rw [mem_Ioi, ← Real.sqrt_sq ht.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg t) hu

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- The factor `2r` supplies the extra `r` in the quadratic kernel. GAPS entry 13.9(iii). -/
private theorem smul_two_mul_r {c : ℂ} {r : ℝ} (hr : 0 < r) (v : E) :
    |(2 : ℝ) * r ^ (2 - 1)| • (c • v) = (2 : ℂ) • ((c * (r : ℂ)) • v) := by
  rw [pow_one, abs_of_pos (mul_pos zero_lt_two hr), RCLike.real_smul_eq_coe_smul (K := ℂ),
    smul_smul, smul_smul]
  refine congrArg (fun z : ℂ ↦ z • v) ?_
  calc
    ((2 * r : ℝ) : ℂ) * c = ((2 : ℝ) : ℂ) * (r : ℂ) * c :=
      congrArg (· * c) (Complex.ofReal_mul (2 : ℝ) r)
    _ = (2 : ℂ) * (c * (r : ℂ)) := by
      rw [Complex.ofReal_ofNat]
      ring

omit [CompleteSpace E] in
/-- Change of variables `u = r ^ 2` on `(0, t)`. GAPS entry 13.9(iii). -/
private theorem integral_cpow_sq_Ioo (α : ℂ) {t : ℝ} (ht : 0 < t) (f : ℝ → E) :
    ∫ u in Ioo 0 (t ^ 2), (((t ^ 2 - u : ℝ) : ℂ) ^ (α - 1)) • f (Real.sqrt u) =
      (2 : ℂ) • ∫ r in Ioo 0 t,
        (((t ^ 2 - r ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ)) • f r := by
  have hinj : InjOn (fun r : ℝ ↦ r ^ 2) (Ioo 0 t) :=
    fun r hr s hs h => (sq_eq_sq₀ hr.1.le hs.1.le).mp h
  rw [← image_sq_Ioo ht,
    integral_image_eq_integral_abs_deriv_smul (f := fun r : ℝ ↦ r ^ 2)
      (f' := fun r ↦ (2 : ℝ) * r ^ (2 - 1)) measurableSet_Ioo
      (fun r _ ↦ hasDerivWithinAt_pow 2 r (s := Ioo 0 t)) hinj]
  have hpt : ∀ r ∈ Ioo 0 t, |(2 : ℝ) * r ^ (2 - 1)| •
      (((t ^ 2 - r ^ 2 : ℝ) : ℂ) ^ (α - 1) • f (Real.sqrt (r ^ 2))) =
      (2 : ℂ) • ((((t ^ 2 - r ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ)) • f r) := by
    intro r hr
    rw [Real.sqrt_sq hr.1.le]
    exact smul_two_mul_r hr.1 (f r)
  rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_smul]

omit [CompleteSpace E] in
/-- Change of variables `u = r ^ 2` on `(t, ∞)`. GAPS entry 13.9(iii). -/
private theorem integral_cpow_sq_Ioi (α : ℂ) {t : ℝ} (ht : 0 < t) (f : ℝ → E) :
    ∫ u in Ioi (t ^ 2), (((u - t ^ 2 : ℝ) : ℂ) ^ (α - 1)) • f (Real.sqrt u) =
      (2 : ℂ) • ∫ r in Ioi t,
        (((r ^ 2 - t ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ)) • f r := by
  have hinj : InjOn (fun r : ℝ ↦ r ^ 2) (Ioi t) :=
    fun r hr s hs h => (sq_eq_sq₀ (ht.trans (mem_Ioi.mp hr)).le
      (ht.trans (mem_Ioi.mp hs)).le).mp h
  rw [← image_sq_Ioi ht,
    integral_image_eq_integral_abs_deriv_smul (f := fun r : ℝ ↦ r ^ 2)
      (f' := fun r ↦ (2 : ℝ) * r ^ (2 - 1)) measurableSet_Ioi
      (fun r _ ↦ hasDerivWithinAt_pow 2 r (s := Ioi t)) hinj]
  have hpt : ∀ r ∈ Ioi t, |(2 : ℝ) * r ^ (2 - 1)| •
      (((r ^ 2 - t ^ 2 : ℝ) : ℂ) ^ (α - 1) • f (Real.sqrt (r ^ 2))) =
      (2 : ℂ) • ((((r ^ 2 - t ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ)) • f r) := by
    intro r hr
    rw [Real.sqrt_sq (ht.trans (mem_Ioi.mp hr)).le]
    exact smul_two_mul_r (ht.trans (mem_Ioi.mp hr)) (f r)
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_smul]

omit [CompleteSpace E] in
/-- Translation `s ↦ t ^ 2 + s` moves the Weyl kernel onto `(t ^ 2, ∞)`. GAPS entry 13.9(iii). -/
private theorem integral_weyl_sq_shift (α : ℂ) (t : ℝ) (f : ℝ → E) :
    ∫ s in Ioi 0, ((s : ℝ) : ℂ) ^ (α - 1) • f (Real.sqrt ((t ^ 2) + s)) =
      ∫ u in Ioi (t ^ 2), ((u - t ^ 2 : ℝ) : ℂ) ^ (α - 1) • f (Real.sqrt u) := by
  have himg : (fun s : ℝ ↦ (t ^ 2) + s) '' Ioi 0 = Ioi (t ^ 2) := by
    ext u
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [mem_Ioi] at hs ⊢
      linarith
    · intro hu
      rw [mem_Ioi] at hu
      exact ⟨u - t ^ 2, by rw [mem_Ioi]; linarith, add_sub_cancel (t ^ 2) u⟩
  have hinj : InjOn (fun s : ℝ ↦ (t ^ 2) + s) (Ioi 0) := fun _ _ _ _ h => add_left_cancel h
  rw [← himg, integral_image_eq_integral_abs_deriv_smul (f := fun s : ℝ ↦ (t ^ 2) + s)
      (f' := fun _ ↦ (1 : ℝ)) measurableSet_Ioi
      (fun s _ ↦ ((hasDerivAt_id s).const_add (t ^ 2)).hasDerivWithinAt (s := Ioi 0)) hinj]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  have hsub : (t ^ 2) + s - t ^ 2 = s := add_sub_cancel_left (t ^ 2) s
  rw [abs_one, hsub, one_smul]

omit [CompleteSpace E] in
/-- `(√u) ^ μ = u ^ (μ / 2)` for `u > 0`, on the principal branch. GAPS entry 13.9(ii). -/
private theorem ofReal_sqrt_cpow {u : ℝ} (hu : 0 < u) (μ : ℂ) :
    ((Real.sqrt u : ℝ) : ℂ) ^ μ = (u : ℂ) ^ (μ / 2) := by
  have hhalf : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have him : (Complex.log (u : ℂ) * (1 / 2)).im = 0 := by
    rw [← Complex.ofReal_log hu.le, ← hhalf, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_im]
    simp
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hu.le, hhalf, ← Complex.cpow_mul]
  · congr 1
    ring
  · rw [him]
    exact neg_lt_zero.mpr Real.pi_pos
  · rw [him]
    exact Real.pi_nonneg

omit [CompleteSpace E] in
/-- `(t ^ 2) ^ γ = t ^ (2γ)` for `t > 0`. GAPS entry 13.9(ii). -/
private theorem ofReal_sq_cpow {t : ℝ} (ht : 0 < t) (γ : ℂ) :
    ((t ^ 2 : ℝ) : ℂ) ^ γ = ((t : ℝ) : ℂ) ^ (2 * γ) := by
  have him : (Complex.log (t : ℂ) * ((2 : ℕ) : ℂ)).im = 0 := by
    rw [← Complex.ofReal_log ht.le, ← Complex.ofReal_natCast, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.ofReal_im]
    simp
  rw [Complex.ofReal_pow, ← Complex.cpow_natCast, ← Complex.cpow_mul]
  · rfl
  · rw [him]
    exact neg_lt_zero.mpr Real.pi_pos
  · rw [him]
    exact Real.pi_nonneg

omit [CompleteSpace E] in
/-- Multiply a power of `t` by a power of `t ^ 2`. GAPS entry 13.9(ii). -/
private theorem ofReal_cpow_mul_sq_cpow {t : ℝ} (ht : 0 < t) (δ γ : ℂ) :
    ((t : ℝ) : ℂ) ^ δ * ((t ^ 2 : ℝ) : ℂ) ^ γ = ((t : ℝ) : ℂ) ^ (δ + 2 * γ) := by
  rw [ofReal_sq_cpow ht, ← Complex.cpow_add _ _ (by exact_mod_cast ht.ne')]

/-- The Erdélyi–Kober power weight is the quadratic integral of `r ^ (2η + λ)`.
GAPS entry 13.9(ii). -/
private theorem erdelyiKoberIntegral_eq_smul_sq {α η lam : ℂ} (t : ℝ) :
    erdelyiKoberIntegral α η (fun r ↦ ((r : ℝ) : ℂ) ^ lam) t =
      ((t : ℝ) : ℂ) ^ (-2 * α - 2 * η) •
        riemannLiouvilleIntegralSq α (fun r ↦ ((r : ℝ) : ℂ) ^ (2 * η + lam)) t := by
  rw [erdelyiKoberIntegral_def, riemannLiouvilleIntegralSq_def, smul_smul]
  congr 1
  · ring
  · refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
    rw [smul_eq_mul, smul_eq_mul]
    calc
      (((t ^ 2 - r ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ) ^ (2 * η + 1)) * (r : ℂ) ^ lam
        = ((t ^ 2 - r ^ 2 : ℝ) : ℂ) ^ (α - 1) *
            ((r : ℂ) ^ (2 * η + 1) * (r : ℂ) ^ lam) := by ring
      _ = ((t ^ 2 - r ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ) ^ (2 * η + 1 + lam) := by
          rw [← Complex.cpow_add _ _ hr0]
      _ = ((t ^ 2 - r ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ) ^ (1 + (2 * η + lam)) := by
          congr 1
          ring
      _ = ((t ^ 2 - r ^ 2 : ℝ) : ℂ) ^ (α - 1) *
            ((r : ℂ) ^ (1 : ℂ) * (r : ℂ) ^ (2 * η + lam)) := by
          rw [Complex.cpow_add _ _ hr0]
      _ = (((t ^ 2 - r ^ 2 : ℝ) : ℂ) ^ (α - 1) * (r : ℂ)) * (r : ℂ) ^ (2 * η + lam) := by
          rw [Complex.cpow_one]
          ring

/-- The quadratic Riemann–Liouville operator is conjugate to `I^α_{0+}` by `A f (t) = f (√t)`:
for `0 < re α` and `t > 0`, `I^α_{+,2} f (t) = I^α_{0+} (f ∘ √) (t²)`, both sides as Bochner
integrals. Synopsis 13.9; GAPS entry 13.9(iii); Rubin, (2.6.9), p. 65. -/
theorem riemannLiouvilleIntegralSq_eq {α : ℂ} (hα : 0 < α.re) (f : ℝ → E) {t : ℝ}
    (ht : 0 < t) :
    riemannLiouvilleIntegralSq α f t =
      riemannLiouvilleIntegral α 0 (fun u ↦ f (Real.sqrt u)) (t ^ 2) := by
  have _hα : 0 < α.re := hα
  rw [riemannLiouvilleIntegralSq_def, riemannLiouvilleIntegral_def,
    intervalIntegral.integral_of_le (sq_nonneg t), integral_Ioc_eq_integral_Ioo,
    integral_cpow_sq_Ioo α ht, smul_smul]
  congr 1
  rw [div_eq_mul_inv, mul_comm]

/-- The power formula for the Erdélyi–Kober operator: for `0 < re α`, `re (η + λ/2) > -1` and
`t > 0`, `I^α_η [r^λ] (t) = Γ(η + λ/2 + 1) / Γ(η + λ/2 + 1 + α) · t^λ`. Synopsis 13.9; GAPS entry
13.9(ii); Rubin, (2.6.5), p. 64. -/
theorem erdelyiKoberIntegral_cpow {α η lam : ℂ} (hα : 0 < α.re) (hηl : -1 < (η + lam / 2).re)
    {t : ℝ} (ht : 0 < t) :
    erdelyiKoberIntegral α η (fun r ↦ ((r : ℝ) : ℂ) ^ lam) t =
      Complex.Gamma (η + lam / 2 + 1) / Complex.Gamma (η + lam / 2 + 1 + α) *
        ((t : ℝ) : ℂ) ^ lam := by
  rw [erdelyiKoberIntegral_eq_smul_sq t,
    riemannLiouvilleIntegralSq_eq (f := fun r ↦ ((r : ℝ) : ℂ) ^ (2 * η + lam)) hα ht]
  set β : ℂ := η + lam / 2 + 1 with hβeq
  have hβ : 0 < β.re := by
    rw [hβeq, Complex.add_re, Complex.one_re]
    have hsum : (η + lam / 2).re = η.re + lam.re / 2 := by
      rw [Complex.add_re, div_eq_mul_inv, Complex.mul_re, ← Complex.ofReal_ofNat,
        ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_im]
      ring
    linarith [hsum, hηl]
  have hagree :
      (fun u ↦ ((Real.sqrt u : ℝ) : ℂ) ^ (2 * η + lam)) =ᵐ[volume.restrict (Ioo 0 (t ^ 2))]
        fun u ↦ ((u - 0 : ℝ) : ℂ) ^ (β - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [sub_zero, ofReal_sqrt_cpow hu.1]
    congr 1
    rw [hβeq]
    ring
  rw [riemannLiouvilleIntegral_congr_ae hagree ⟨sq_nonneg t, le_rfl⟩,
    riemannLiouvilleIntegral_sub_cpow hα hβ (sq_pos_of_pos ht), smul_eq_mul, sub_zero]
  have hexp : -2 * α - 2 * η + 2 * (α + β - 1) = lam := by
    rw [hβeq]
    ring
  calc
    ((t : ℝ) : ℂ) ^ (-2 * α - 2 * η) *
        (Complex.Gamma β / Complex.Gamma (α + β) * ((t ^ 2 : ℝ) : ℂ) ^ (α + β - 1))
      = Complex.Gamma β / Complex.Gamma (α + β) *
          (((t : ℝ) : ℂ) ^ (-2 * α - 2 * η) * ((t ^ 2 : ℝ) : ℂ) ^ (α + β - 1)) := by ring
    _ = Complex.Gamma β / Complex.Gamma (α + β) *
          ((t : ℝ) : ℂ) ^ (-2 * α - 2 * η + 2 * (α + β - 1)) := by
        rw [ofReal_cpow_mul_sq_cpow ht]
    _ = Complex.Gamma β / Complex.Gamma (β + α) * ((t : ℝ) : ℂ) ^ lam := by
        rw [hexp, add_comm α β]
    _ = _ := by rw [hβeq]

omit [CompleteSpace E] in
/-- Multiplication by `r^μ` preserves continuity and compact support in `(0, ∞)`.
GAPS entry 13.9. -/
private theorem continuous_cpow_smul {μ : ℂ} {f : ℝ → E} (hf : Continuous f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0) :
    Continuous (fun r ↦ ((r : ℝ) : ℂ) ^ μ • f r) ∧
      HasCompactSupport (fun r ↦ ((r : ℝ) : ℂ) ^ μ • f r) := by
  set g : ℝ → E := fun r ↦ ((r : ℝ) : ℂ) ^ μ • f r
  have hts : tsupport g ⊆ Ioi 0 :=
    (tsupport_smul_subset_right (fun r : ℝ ↦ ((r : ℝ) : ℂ) ^ μ) f).trans hs
  have hcontOn : ContinuousOn g (Ioi 0) := by
    refine ContinuousOn.smul ?_ hf.continuousOn
    refine continuousOn_of_forall_continuousAt fun r hr ↦
      Complex.continuousAt_ofReal_cpow_const r μ (Or.inr (ne_of_gt (mem_Ioi.mp hr)))
  exact ⟨continuous_of_tsupport fun r hr ↦
      hcontOn.continuousAt (isOpen_Ioi.mem_nhds (hts hr)),
    HasCompactSupport.smul_left (f := fun r : ℝ ↦ ((r : ℝ) : ℂ) ^ μ) (f' := f) hc⟩

omit [CompleteSpace E] in
/-- `(t - r)^σ` is integrable on `(0, t)` for `-1 < σ`. GAPS entry 13.9. -/
private theorem integrableOn_sub_left_rpow {σ : ℝ} (hσ : -1 < σ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r ↦ (t - r) ^ σ) (Ioo 0 t) := by
  have hInt := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) hσ).comp_sub_left t
  rw [sub_zero, sub_self] at hInt
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp hInt.symm

omit [CompleteSpace E] in
/-- `(r - t)^σ` is integrable on `(t, R)` for `-1 < σ`. GAPS entry 13.9. -/
private theorem integrableOn_sub_right_rpow {σ : ℝ} (hσ : -1 < σ) {t R : ℝ} (htR : t < R) :
    IntegrableOn (fun r ↦ (r - t) ^ σ) (Ioo t R) := by
  have hInt :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R - t) hσ).comp_sub_right t
  rw [zero_add, sub_add_cancel] at hInt
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le htR.le).mp hInt

omit [CompleteSpace E] in
/-- `(t² - r²)^σ` is integrable on `(0, t)` for `-1 < σ`: the factor `(t + r)^σ` is bounded and
`(t - r)^σ` is integrable. GAPS entry 13.9. -/
private theorem integrableOn_Ioo_sqDiff_rpow {σ : ℝ} (hσ : -1 < σ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r ↦ (t ^ 2 - r ^ 2) ^ σ) (Ioo 0 t) := by
  set B : ℝ := max (t ^ σ) ((2 * t) ^ σ)
  have hsub : IntegrableOn (fun r ↦ B * (t - r) ^ σ) (Ioo 0 t) :=
    (integrableOn_sub_left_rpow hσ ht).const_mul B
  refine Integrable.mono' hsub ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    have hbase : ContinuousOn (fun r : ℝ ↦ t ^ 2 - r ^ 2) (Ioo 0 t) :=
      continuousOn_const.sub (continuous_pow 2).continuousOn
    refine hbase.rpow_const fun r hr ↦ Or.inl ?_
    exact (sub_pos.mpr ((sq_lt_sq₀ hr.1.le ht.le).mpr hr.2)).ne'
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hdiff : 0 ≤ t - r := sub_nonneg.mpr hr.2.le
    have hsum : 0 ≤ t + r := by linarith [ht, hr.1]
    have hpos : 0 ≤ t ^ 2 - r ^ 2 := by
      rw [sq_sub_sq]
      exact mul_nonneg hsum hdiff
    have hfac : (t ^ 2 - r ^ 2) ^ σ = (t - r) ^ σ * (t + r) ^ σ := by
      rw [show t ^ 2 - r ^ 2 = (t - r) * (t + r) by ring, Real.mul_rpow hdiff hsum]
    have hle : (t + r) ^ σ ≤ B := by
      have h1 : t ≤ t + r := by linarith [hr.1]
      have h2 : t + r ≤ 2 * t := by linarith [hr.2]
      by_cases hσ0 : 0 ≤ σ
      · exact le_max_of_le_right (Real.rpow_le_rpow hsum h2 hσ0)
      · exact le_max_of_le_left (Real.rpow_le_rpow_of_nonpos ht h1 (le_of_not_ge hσ0))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos σ), hfac, mul_comm B]
    exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hdiff σ)

omit [CompleteSpace E] in
/-- The weight `(t² - r²)^σ r ‖r^μ • f r‖` is integrable on `(0, t)` for `-1 < σ`.
GAPS entry 13.9. -/
private theorem integrableOn_Ioo_sqDiff_pow_smul {σ : ℝ} (hσ : -1 < σ) {μ : ℂ} {t : ℝ}
    (ht : 0 < t) {f : ℝ → E} (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Ioi 0) :
    IntegrableOn (fun r ↦ (t ^ 2 - r ^ 2) ^ σ * r *
      ‖((r : ℝ) : ℂ) ^ μ • f r‖) (Ioo 0 t) := by
  set g : ℝ → E := fun r ↦ ((r : ℝ) : ℂ) ^ μ • f r
  obtain ⟨hg, hgc⟩ : Continuous g ∧ HasCompactSupport g := by
    simpa [g] using continuous_cpow_smul (μ := μ) hf hc hs
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
  have hmaj : IntegrableOn (fun r ↦ (t * C) * (t ^ 2 - r ^ 2) ^ σ) (Ioo 0 t) :=
    (integrableOn_Ioo_sqDiff_rpow hσ ht).const_mul (t * C)
  refine Integrable.mono' hmaj ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    have hbase : ContinuousOn (fun r : ℝ ↦ t ^ 2 - r ^ 2) (Ioo 0 t) :=
      continuousOn_const.sub (continuous_pow 2).continuousOn
    refine ((hbase.rpow_const fun r hr ↦ Or.inl ?_).mul continuousOn_id).mul hg.norm.continuousOn
    exact (sub_pos.mpr ((sq_lt_sq₀ hr.1.le ht.le).mpr hr.2)).ne'
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hk : 0 ≤ (t ^ 2 - r ^ 2) ^ σ :=
      Real.rpow_nonneg (sub_nonneg.mpr ((sq_le_sq₀ hr.1.le ht.le).mpr hr.2.le)) σ
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hk hr.1.le) (norm_nonneg _))]
    change (t ^ 2 - r ^ 2) ^ σ * r * ‖g r‖ ≤ (t * C) * (t ^ 2 - r ^ 2) ^ σ
    calc
      (t ^ 2 - r ^ 2) ^ σ * r * ‖g r‖ = (t ^ 2 - r ^ 2) ^ σ * (r * ‖g r‖) := by ring
      _ ≤ (t ^ 2 - r ^ 2) ^ σ * (t * C) := by
          refine mul_le_mul_of_nonneg_left ?_ hk
          exact mul_le_mul hr.2.le (hC r) (norm_nonneg _) ht.le
      _ = (t * C) * (t ^ 2 - r ^ 2) ^ σ := by ring

omit [CompleteSpace E] in
/-- On `t < r < R`, `(r² - t²)^σ r ‖r^μ • v‖` is at most a constant times `(r - t)^σ`.
GAPS entry 13.9. -/
private theorem sqDiff_rpow_mul_norm_le {σ : ℝ} {t R C : ℝ} {v : E} (ht : 0 < t)
    (hR : t < R) (hC : 0 ≤ C) {r : ℝ} (hr : t < r) (hrR : r < R) (hv : ‖v‖ ≤ C) :
    (r ^ 2 - t ^ 2) ^ σ * r * ‖v‖ ≤
      (R * C * max ((2 * t) ^ σ) ((R + t) ^ σ)) * (r - t) ^ σ := by
  set B : ℝ := max ((2 * t) ^ σ) ((R + t) ^ σ)
  have hdiff : 0 ≤ r - t := sub_nonneg.mpr hr.le
  have hsum : 0 ≤ r + t := by linarith
  have hfac : (r ^ 2 - t ^ 2) ^ σ = (r - t) ^ σ * (r + t) ^ σ := by
    rw [show r ^ 2 - t ^ 2 = (r - t) * (r + t) by ring, Real.mul_rpow hdiff hsum]
  have hBle : (r + t) ^ σ ≤ B := by
    have hlo : 2 * t ≤ r + t := by linarith
    have hhi : r + t ≤ R + t := by linarith
    by_cases hσ0 : 0 ≤ σ
    · exact le_max_of_le_right (Real.rpow_le_rpow (by linarith) hhi hσ0)
    · exact le_max_of_le_left
        (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < 2 * t) hlo (le_of_not_ge hσ0))
  have hB0 : 0 ≤ B := (Real.rpow_nonneg (by positivity) σ).trans (le_max_left _ _)
  have hrc : r * ‖v‖ ≤ R * C :=
    mul_le_mul hrR.le hv (norm_nonneg _) (ht.trans hR).le
  have hp : 0 ≤ (r - t) ^ σ := Real.rpow_nonneg hdiff σ
  calc
    (r ^ 2 - t ^ 2) ^ σ * r * ‖v‖ = (r - t) ^ σ * ((r + t) ^ σ * (r * ‖v‖)) := by
      rw [hfac]; ring
    _ ≤ (r - t) ^ σ * (B * (R * C)) := by
        refine mul_le_mul_of_nonneg_left ?_ hp
        exact mul_le_mul hBle hrc (mul_nonneg (ht.trans hr).le (norm_nonneg _)) hB0
    _ = (R * C * B) * (r - t) ^ σ := by ring

omit [CompleteSpace E] in
/-- The weight `(r² - t²)^σ r ‖r^μ • f r‖` is integrable on `(t, ∞)` for `-1 < σ`.
GAPS entry 13.9. -/
private theorem integrableOn_Ioi_sqDiff_pow_smul {σ : ℝ} (hσ : -1 < σ) {μ : ℂ} {t : ℝ}
    (ht : 0 < t) {f : ℝ → E} (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Ioi 0) :
    IntegrableOn (fun r ↦ (r ^ 2 - t ^ 2) ^ σ * r *
      ‖((r : ℝ) : ℂ) ^ μ • f r‖) (Ioi t) := by
  set g : ℝ → E := fun r ↦ ((r : ℝ) : ℂ) ^ μ • f r
  obtain ⟨hg, hgc⟩ : Continuous g ∧ HasCompactSupport g := by
    simpa [g] using continuous_cpow_smul (μ := μ) hf hc hs
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
  have hC0 : 0 ≤ C := (norm_nonneg (g 0)).trans (hC 0)
  obtain ⟨R, hR0, hR⟩ := hgc.exists_pos_le_norm
  by_cases hRt : R ≤ t
  · refine integrableOn_zero.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
    have hrg : g r = 0 := hR r <| by
      rw [Real.norm_eq_abs, abs_of_pos (ht.trans (mem_Ioi.mp hr))]
      exact hRt.trans (mem_Ioi.mp hr).le
    change (0 : ℝ) = (r ^ 2 - t ^ 2) ^ σ * r * ‖g r‖
    rw [hrg, norm_zero, mul_zero]
  · push Not at hRt
    set B : ℝ := max ((2 * t) ^ σ) ((R + t) ^ σ)
    set K : ℝ := R * C * B
    set major : ℝ → ℝ := (Ioo t R).indicator fun r ↦ K * (r - t) ^ σ
    have hmaj : IntegrableOn major (Ioi t) :=
      ((integrable_indicator_iff measurableSet_Ioo).2
        ((integrableOn_sub_right_rpow hσ hRt).const_mul K)).integrableOn
    refine Integrable.mono' hmaj ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      have hbase : ContinuousOn (fun r : ℝ ↦ r ^ 2 - t ^ 2) (Ioi t) :=
        (continuous_pow 2).continuousOn.sub continuousOn_const
      refine ((hbase.rpow_const fun r hr ↦ Or.inl ?_).mul continuousOn_id).mul
        hg.norm.continuousOn
      exact (sub_pos.mpr ((sq_lt_sq₀ ht.le (ht.trans (mem_Ioi.mp hr)).le).mpr
        (mem_Ioi.mp hr))).ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : t < r := mem_Ioi.mp hr
      have hbase0 : 0 ≤ r ^ 2 - t ^ 2 :=
        sub_nonneg.mpr ((sq_le_sq₀ ht.le (ht.trans hr0).le).mpr hr0.le)
      have hrpos : 0 ≤ r := (ht.trans hr0).le
      have hnn := mul_nonneg (mul_nonneg (Real.rpow_nonneg hbase0 σ) hrpos)
        (norm_nonneg (g r))
      rw [Real.norm_of_nonneg hnn]
      unfold major
      by_cases hlr : r < R
      · rw [indicator_of_mem (s := Ioo t R) ⟨hr0, hlr⟩]
        simpa [g, K, B] using sqDiff_rpow_mul_norm_le (v := g r) ht hRt hC0 hr0 hlr (hC r)
      · rw [indicator_of_notMem (s := Ioo t R) fun hrI ↦ hlr hrI.2]
        have hrg : g r = 0 := hR r <| by
          rw [Real.norm_eq_abs, abs_of_pos (ht.trans hr0)]
          exact le_of_not_gt hlr
        rw [hrg, norm_zero, mul_zero]

omit [CompleteSpace E] in
/-- `I^α_η f (t) = t^{-2α-2η} • I^α_{+,2} (r ↦ r^{2η} • f r) (t)`. GAPS entry 13.9. -/
private theorem erdelyiKoberIntegral_eq_smul_riemannLiouvilleIntegralSq (α η : ℂ) (f : ℝ → E)
    (t : ℝ) :
    erdelyiKoberIntegral α η f t =
      ((t : ℝ) : ℂ) ^ (-2 * α - 2 * η) •
        riemannLiouvilleIntegralSq α (fun r ↦ ((r : ℝ) : ℂ) ^ (2 * η) • f r) t := by
  rw [erdelyiKoberIntegral_def, riemannLiouvilleIntegralSq_def, smul_smul]
  congr 1
  · ring
  · refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
    have hpow : (r : ℂ) ^ (2 * η + 1) = (r : ℂ) * (r : ℂ) ^ (2 * η) := by
      rw [show (2 * η + 1 : ℂ) = (1 : ℂ) + 2 * η by ring, Complex.cpow_add _ _ hr0,
        Complex.cpow_one]
    rw [smul_smul]
    refine congrArg (fun z : ℂ ↦ z • f r) ?_
    rw [hpow]
    ring

omit [CompleteSpace E] in
/-- For `r > 0`, `r^{2(η+α)}` cancels the prefactor of `I^α_η`. GAPS entry 13.9. -/
private theorem smul_erdelyiKoberIntegral_eq_riemannLiouvilleIntegralSq (α η : ℂ) (f : ℝ → E)
    {r : ℝ} (hr : 0 < r) :
    ((r : ℝ) : ℂ) ^ (2 * (η + α)) • erdelyiKoberIntegral α η f r =
      riemannLiouvilleIntegralSq α (fun s ↦ ((s : ℝ) : ℂ) ^ (2 * η) • f s) r := by
  rw [erdelyiKoberIntegral_eq_smul_riemannLiouvilleIntegralSq, smul_smul,
    ← Complex.cpow_add _ _ (by exact_mod_cast hr.ne')]
  have hexp : 2 * (η + α) + (-2 * α - 2 * η) = 0 := by ring
  rw [hexp, Complex.cpow_zero, one_smul]

omit [CompleteSpace E] in
/-- `K^α_η f (t) = t^{2η} • I^α_{-,2} (r ↦ r^{-2α-2η} • f r) (t)`. GAPS entry 13.9. -/
private theorem erdelyiKoberIntegralRight_eq_smul_weylIntegralSq (α η : ℂ) (f : ℝ → E) {t : ℝ}
    (ht : 0 ≤ t) :
    erdelyiKoberIntegralRight α η f t =
      ((t : ℝ) : ℂ) ^ (2 * η) •
        weylIntegralSq α (fun r ↦ ((r : ℝ) : ℂ) ^ (-2 * α - 2 * η) • f r) t := by
  rw [erdelyiKoberIntegralRight_def, weylIntegralSq_def, smul_smul]
  congr 1
  · ring
  · refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : (r : ℂ) ≠ 0 := by
      exact_mod_cast (lt_of_le_of_lt ht (mem_Ioi.mp hr)).ne'
    have hpow : (r : ℂ) ^ (-2 * α - 2 * η + 1) =
        (r : ℂ) * (r : ℂ) ^ (-2 * α - 2 * η) := by
      rw [show (-2 * α - 2 * η + 1 : ℂ) = (1 : ℂ) + (-2 * α - 2 * η) by ring,
        Complex.cpow_add _ _ hr0, Complex.cpow_one]
    rw [smul_smul]
    refine congrArg (fun z : ℂ ↦ z • f r) ?_
    rw [hpow]
    ring

omit [CompleteSpace E] in
/-- For `r > 0`, `r^{-2α-2η}` cancels the prefactor of `K^β_{η+α}`. GAPS entry 13.9. -/
private theorem smul_erdelyiKoberIntegralRight_eq_weylIntegralSq {α β η : ℂ} (f : ℝ → E) {r : ℝ}
    (hr : 0 < r) :
    ((r : ℝ) : ℂ) ^ (-2 * α - 2 * η) • erdelyiKoberIntegralRight β (η + α) f r =
      weylIntegralSq β (fun s ↦ ((s : ℝ) : ℂ) ^ (-2 * (α + β) - 2 * η) • f s) r := by
  rw [erdelyiKoberIntegralRight_eq_smul_weylIntegralSq (ht := hr.le)]
  have hfun : (fun s ↦ ((s : ℝ) : ℂ) ^ (-2 * β - 2 * (η + α)) • f s) =
      fun s ↦ ((s : ℝ) : ℂ) ^ (-2 * (α + β) - 2 * η) • f s := by
    ext s
    refine congrArg (fun z : ℂ ↦ ((s : ℝ) : ℂ) ^ z • f s) ?_
    ring
  rw [hfun, smul_smul, ← Complex.cpow_add _ _ (by exact_mod_cast hr.ne')]
  have hexp : -2 * α - 2 * η + 2 * (η + α) = 0 := by ring
  rw [hexp, Complex.cpow_zero, one_smul]

/-- The analytic continuation in the order: for a smooth `f` with compact support in `(0, ∞)`,
any `η` and `t > 0`, the function `α ↦ I^α_η f (t)` on `re α > 0` extends to an entire function
whose value at `α = 0` is `f (t)`. Synopsis 13.9; GAPS entry 13.9(i); Rubin, (2.6.6)–(2.6.7),
p. 65. -/
theorem exists_differentiable_erdelyiKoberIntegral (η : ℂ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0) {t : ℝ}
    (ht : 0 < t) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ F 0 = f t ∧
      ∀ α, 0 < α.re → F α = erdelyiKoberIntegral α η f t := by
  -- BLOCKED: the entire continuation in the order is not a consequence of the power formula.
  sorry

/-- The quadratic Weyl operator is conjugate to `I^α_-` by `A f (t) = f (√t)`: for `0 < re α`
and `t > 0`, `I^α_{-,2} f (t) = I^α_- (f ∘ √) (t²)`, both sides as Bochner integrals.
Synopsis 13.9; GAPS entry 13.9(iii); Rubin, (2.6.9), p. 65. -/
theorem weylIntegralSq_eq {α : ℂ} (hα : 0 < α.re) (f : ℝ → E) {t : ℝ} (ht : 0 < t) :
    weylIntegralSq α f t = weylIntegral α (fun u ↦ f (Real.sqrt u)) (t ^ 2) := by
  have _hα : 0 < α.re := hα
  rw [weylIntegralSq_def, weylIntegral_def, integral_weyl_sq_shift α t f,
    integral_cpow_sq_Ioi α ht, smul_smul]
  congr 1
  rw [div_eq_mul_inv, mul_comm]

omit [CompleteSpace E] [NormedSpace ℂ E] in
/-- `f ∘ √` is a.e. strongly measurable when `f` is. `√` sends `(−∞, 0]` to the junk value `0`,
so the representative is the constant `f 0` on that ray. GAPS entry 13.9; synopsis 13.9. -/
private theorem aestronglyMeasurable_comp_sqrt {f : ℝ → E} (hm : AEStronglyMeasurable f) :
    AEStronglyMeasurable fun u ↦ f (Real.sqrt u) := by
  classical
  let g : ℝ → E :=
    (Iic (0 : ℝ)).piecewise (fun _ ↦ f 0) fun u ↦ hm.mk f (Real.sqrt u)
  have hg : StronglyMeasurable g :=
    StronglyMeasurable.piecewise (s := Iic (0 : ℝ)) measurableSet_Iic stronglyMeasurable_const
      (hm.stronglyMeasurable_mk.comp_measurable Real.continuous_sqrt.measurable)
  have hD : volume {x | f x ≠ hm.mk f x} = 0 := (ae_iff).mp hm.ae_eq_mk
  have hDimg : volume ((fun x : ℝ ↦ x ^ 2) '' {x | f x ≠ hm.mk f x}) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (μ := volume)
      (differentiableOn_pow 2) hD
  refine hg.aestronglyMeasurable.congr ?_
  unfold Filter.EventuallyEq
  rw [ae_iff]
  refine measure_mono_null (fun u hu ↦ ?_) hDimg
  have hne : g u ≠ f (Real.sqrt u) := hu
  by_cases hu0 : u ≤ 0
  · have hsqrt : Real.sqrt u = 0 := Real.sqrt_eq_zero_of_nonpos hu0
    have hgu : g u = f 0 := by
      unfold g
      exact Set.piecewise_eq_of_mem (Iic (0 : ℝ)) (fun _ ↦ f 0)
        (fun v ↦ hm.mk f (Real.sqrt v)) hu0
    rw [hgu, hsqrt] at hne
    exact (hne rfl).elim
  · have hpos : 0 < u := lt_of_not_ge hu0
    have hgu : g u = hm.mk f (Real.sqrt u) := by
      unfold g
      exact Set.piecewise_eq_of_notMem (Iic (0 : ℝ)) (fun _ ↦ f 0)
        (fun v ↦ hm.mk f (Real.sqrt v)) (not_le.mpr hpos)
    rw [hgu] at hne
    exact ⟨Real.sqrt u, hne.symm, Real.sq_sqrt hpos.le⟩

/-- For `u > 0`, `I^β_{+,2} f (√u) = I^β_{0+} (f ∘ √) (u)`. The identity is only used on `(0, t²)`,
where `√` is not the junk value `0`. GAPS entry 13.9; synopsis 13.9. -/
private theorem riemannLiouvilleIntegralSq_comp_sqrt {β : ℂ} (hβ : 0 < β.re) (f : ℝ → E)
    {u : ℝ} (hu : 0 < u) :
    riemannLiouvilleIntegralSq β f (Real.sqrt u) =
      riemannLiouvilleIntegral β 0 (fun v ↦ f (Real.sqrt v)) u := by
  rw [riemannLiouvilleIntegralSq_eq (f := f) hβ (t := Real.sqrt u) (Real.sqrt_pos.mpr hu),
    Real.sq_sqrt hu.le]

/-- For `t² < u`, `I^β_{-,2} f (√u) = I^β_- (f ∘ √) (u)`. GAPS entry 13.9; synopsis 13.9. -/
private theorem weylIntegralSq_comp_sqrt {β : ℂ} (hβ : 0 < β.re) (f : ℝ → E) {t u : ℝ}
    (ht : 0 < t) (hu : t ^ 2 < u) :
    weylIntegralSq β f (Real.sqrt u) = weylIntegral β (fun v ↦ f (Real.sqrt v)) u := by
  have hu0 : 0 < u := (sq_pos_of_pos ht).trans hu
  rw [weylIntegralSq_eq (f := f) hβ (t := Real.sqrt u) (Real.sqrt_pos.mpr hu0),
    Real.sq_sqrt hu0.le]

omit [CompleteSpace E] [NormedSpace ℂ E] in
/-- The weight `(t² − r²)^γ r ‖f r‖` on `(0, t)` pulls back, under `u = r²` and `du = 2 r dr`, to
`(t² − u)^γ ‖f(√u)‖` on `(0, t²)`. GAPS entry 13.9; synopsis 13.9. -/
private theorem integrableOn_sqWeight_Ioo {γ : ℝ} {t : ℝ} (ht : 0 < t) (f : ℝ → E)
    (hf : IntegrableOn (fun r ↦ (t ^ 2 - r ^ 2) ^ γ * r * ‖f r‖) (Ioo 0 t)) :
    IntegrableOn (fun u ↦ (t ^ 2 - u) ^ γ * ‖f (Real.sqrt u)‖) (Ioo 0 (t ^ 2)) := by
  have hinj : InjOn (fun r : ℝ ↦ r ^ 2) (Ioo 0 t) :=
    fun r hr s hs h ↦ (sq_eq_sq₀ hr.1.le hs.1.le).mp h
  have hpulled : IntegrableOn (fun r ↦ |(2 : ℝ) * r ^ (2 - 1)| •
      ((t ^ 2 - r ^ 2) ^ γ * ‖f (Real.sqrt (r ^ 2))‖)) (Ioo 0 t) := by
    refine IntegrableOn.congr_fun (hf.const_mul (2 : ℝ)) (fun r hr ↦ ?_) measurableSet_Ioo
    have hr0 : 0 < r := hr.1
    rw [Real.sqrt_sq hr0.le, pow_one, abs_of_pos (mul_pos zero_lt_two hr0), smul_eq_mul,
      mul_assoc, mul_left_comm ((t ^ 2 - r ^ 2) ^ γ) r, ← mul_assoc]
  rw [← image_sq_Ioo ht]
  exact (integrableOn_image_iff_integrableOn_abs_deriv_smul (f := fun r : ℝ ↦ r ^ 2)
    (f' := fun r ↦ (2 : ℝ) * r ^ (2 - 1)) measurableSet_Ioo
    (fun r _ ↦ hasDerivWithinAt_pow 2 r (s := Ioo 0 t)) hinj _).mpr hpulled

omit [CompleteSpace E] [NormedSpace ℂ E] in
/-- The weight `(r² − t²)^γ r ‖f r‖` on `(t, ∞)` pulls back, under `s = r² − t²` and
`ds = 2 r dr`, to `s^γ ‖f(√(t² + s))‖` on `(0, ∞)`. GAPS entry 13.9; synopsis 13.9. -/
private theorem integrableOn_sqWeight_Ioi {γ : ℝ} {t : ℝ} (ht : 0 < t) (f : ℝ → E)
    (hf : IntegrableOn (fun r ↦ (r ^ 2 - t ^ 2) ^ γ * r * ‖f r‖) (Ioi t)) :
    IntegrableOn (fun s ↦ s ^ γ * ‖f (Real.sqrt (t ^ 2 + s))‖) (Ioi 0) := by
  have hinj : InjOn (fun r : ℝ ↦ r ^ 2) (Ioi t) :=
    fun r hr s hs h ↦ (sq_eq_sq₀ (ht.trans (mem_Ioi.mp hr)).le
      (ht.trans (mem_Ioi.mp hs)).le).mp h
  have hmid : IntegrableOn (fun u ↦ (u - t ^ 2) ^ γ * ‖f (Real.sqrt u)‖) (Ioi (t ^ 2)) := by
    have hpulled : IntegrableOn (fun r ↦ |(2 : ℝ) * r ^ (2 - 1)| •
        ((r ^ 2 - t ^ 2) ^ γ * ‖f (Real.sqrt (r ^ 2))‖)) (Ioi t) := by
      refine IntegrableOn.congr_fun (hf.const_mul (2 : ℝ)) (fun r hr ↦ ?_) measurableSet_Ioi
      have hr0 : 0 < r := ht.trans (mem_Ioi.mp hr)
      rw [Real.sqrt_sq hr0.le, pow_one, abs_of_pos (mul_pos zero_lt_two hr0), smul_eq_mul,
        mul_assoc, mul_left_comm ((r ^ 2 - t ^ 2) ^ γ) r, ← mul_assoc]
    rw [← image_sq_Ioi ht]
    exact (integrableOn_image_iff_integrableOn_abs_deriv_smul (f := fun r : ℝ ↦ r ^ 2)
      (f' := fun r ↦ (2 : ℝ) * r ^ (2 - 1)) measurableSet_Ioi
      (fun r _ ↦ hasDerivWithinAt_pow 2 r (s := Ioi t)) hinj _).mpr hpulled
  have htrans : InjOn (fun s : ℝ ↦ t ^ 2 + s) (Ioi 0) := fun _ _ _ _ h ↦ add_left_cancel h
  have himg : (fun s : ℝ ↦ t ^ 2 + s) '' Ioi 0 = Ioi (t ^ 2) := by
    ext u
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact lt_add_of_pos_right (t ^ 2) hs
    · intro hu
      exact ⟨u - t ^ 2, sub_pos.mpr hu, add_sub_cancel (t ^ 2) u⟩
  rw [← himg] at hmid
  have hdom : IntegrableOn (fun s ↦ |(1 : ℝ)| •
      ((t ^ 2 + s - t ^ 2) ^ γ * ‖f (Real.sqrt (t ^ 2 + s))‖)) (Ioi 0) :=
    (integrableOn_image_iff_integrableOn_abs_deriv_smul (f := fun s : ℝ ↦ t ^ 2 + s)
      (f' := fun _ ↦ (1 : ℝ)) measurableSet_Ioi
      (fun s _ ↦ ((hasDerivAt_id s).const_add (t ^ 2)).hasDerivWithinAt (s := Ioi 0))
      htrans _).mp hmid
  refine IntegrableOn.congr_fun hdom (fun _ _ ↦ ?_) measurableSet_Ioi
  rw [abs_one, one_smul, add_sub_cancel_left]

/-- The semigroup law of `I_{+,2}`: for `0 < re α`, `0 < re β`, `t > 0` and an a.e. strongly
measurable `f` such that `r ↦ (t² - r²)^{re (α+β) - 1} r ‖f(r)‖` is integrable on `(0, t)`,
`I^α_{+,2} I^β_{+,2} f (t) = I^{α+β}_{+,2} f (t)`. Synopsis 13.9; GAPS entry 13.9(iii); Rubin,
(2.6.10), p. 65. -/
theorem riemannLiouvilleIntegralSq_riemannLiouvilleIntegralSq {α β : ℂ} (hα : 0 < α.re)
    (hβ : 0 < β.re) {t : ℝ} (ht : 0 < t) {f : ℝ → E} (hm : AEStronglyMeasurable f)
    (hf : IntegrableOn (fun r ↦ (t ^ 2 - r ^ 2) ^ (α.re + β.re - 1) * r * ‖f r‖) (Ioo 0 t)) :
    riemannLiouvilleIntegralSq α (riemannLiouvilleIntegralSq β f) t =
      riemannLiouvilleIntegralSq (α + β) f t := by
  set g : ℝ → E := fun u ↦ f (Real.sqrt u)
  have hαβ : 0 < (α + β).re := by
    rw [Complex.add_re]
    exact add_pos hα hβ
  have hweight : IntegrableOn (fun u ↦ (t ^ 2 - u) ^ (α.re + β.re - 1) * ‖g u‖)
      (Ioo 0 (t ^ 2)) := by
    simpa [g] using integrableOn_sqWeight_Ioo ht f hf
  have hm_g : AEStronglyMeasurable g (volume.restrict (Ioo 0 (t ^ 2))) := by
    simpa [g] using (aestronglyMeasurable_comp_sqrt hm).restrict (s := Ioo 0 (t ^ 2))
  have hagree : (fun u ↦ riemannLiouvilleIntegralSq β f (Real.sqrt u)) =ᵐ[
      volume.restrict (Ioo 0 (t ^ 2))] fun u ↦ riemannLiouvilleIntegral β 0 g u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    simpa [g] using riemannLiouvilleIntegralSq_comp_sqrt hβ f hu.1
  rw [riemannLiouvilleIntegralSq_eq (f := riemannLiouvilleIntegralSq β f) hα ht,
    riemannLiouvilleIntegral_congr_ae hagree ⟨sq_nonneg t, le_rfl⟩,
    riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn hα hβ (sq_nonneg t)
      hm_g hweight]
  simpa [g] using (riemannLiouvilleIntegralSq_eq (f := f) hαβ ht).symm

/-- The semigroup law of `I_{-,2}`: for `0 < re α`, `0 < re β`, `t > 0` and an a.e. strongly
measurable `f` such that `r ↦ (r² - t²)^{re (α+β) - 1} r ‖f(r)‖` is integrable on `(t, ∞)`,
`I^α_{-,2} I^β_{-,2} f (t) = I^{α+β}_{-,2} f (t)`. Synopsis 13.9; GAPS entry 13.9(iii); Rubin,
(2.6.10), p. 65. -/
theorem weylIntegralSq_weylIntegralSq {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) {t : ℝ}
    (ht : 0 < t) {f : ℝ → E} (hm : AEStronglyMeasurable f)
    (hf : IntegrableOn (fun r ↦ (r ^ 2 - t ^ 2) ^ (α.re + β.re - 1) * r * ‖f r‖) (Ioi t)) :
    weylIntegralSq α (weylIntegralSq β f) t = weylIntegralSq (α + β) f t := by
  set g : ℝ → E := fun u ↦ f (Real.sqrt u)
  have hαβ : 0 < (α + β).re := by
    rw [Complex.add_re]
    exact add_pos hα hβ
  have hweight : IntegrableOn (fun s ↦ s ^ (α.re + β.re - 1) * ‖g (t ^ 2 + s)‖) (Ioi 0) := by
    simpa [g] using integrableOn_sqWeight_Ioi ht f hf
  have hint : weylIntegral α (fun u ↦ weylIntegralSq β f (Real.sqrt u)) (t ^ 2) =
      weylIntegral α (weylIntegral β g) (t ^ 2) := by
    rw [weylIntegral_def, weylIntegral_def]
    refine congrArg (fun z : E ↦ (Complex.Gamma α)⁻¹ • z) ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [weylIntegralSq_comp_sqrt hβ f ht (lt_add_of_pos_right _ (mem_Ioi.mp hs))]
  rw [weylIntegralSq_eq (f := weylIntegralSq β f) hα ht, hint,
    weylIntegral_weylIntegral hα hβ (sq_pos_of_pos ht)
      (by simpa [g] using aestronglyMeasurable_comp_sqrt hm) hweight]
  simpa [g] using (weylIntegralSq_eq (f := f) hαβ ht).symm

/-- The semigroup law of the Erdélyi–Kober operators: for `0 < re α`, `0 < re β`, any `η`, a
smooth `f` with compact support in `(0, ∞)` and `t > 0`,
`I^β_{η+α} I^α_η f (t) = I^{α+β}_η f (t)`. Synopsis 13.9; GAPS entry 13.9(ii); Rubin, (2.6.4),
p. 64. -/
theorem erdelyiKoberIntegral_erdelyiKoberIntegral {α β η : ℂ} (hα : 0 < α.re)
    (hβ : 0 < β.re) {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Ioi 0) {t : ℝ} (ht : 0 < t) :
    erdelyiKoberIntegral β (η + α) (erdelyiKoberIntegral α η f) t =
      erdelyiKoberIntegral (α + β) η f t := by
  have hfC : Continuous f := hf.continuous
  set h : ℝ → E := fun s ↦ ((s : ℝ) : ℂ) ^ (2 * η) • f s
  have hsq : riemannLiouvilleIntegralSq β
      (fun r ↦ ((r : ℝ) : ℂ) ^ (2 * (η + α)) • erdelyiKoberIntegral α η f r) t =
      riemannLiouvilleIntegralSq β (riemannLiouvilleIntegralSq α h) t := by
    rw [riemannLiouvilleIntegralSq_def, riemannLiouvilleIntegralSq_def]
    refine congrArg (fun z : E ↦ (2 / Complex.Gamma β) • z) ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    rw [smul_erdelyiKoberIntegral_eq_riemannLiouvilleIntegralSq α η f hr.1]
  have hσ : -1 < β.re + α.re - 1 := by linarith
  have hm : AEStronglyMeasurable h := by
    simpa [h] using
      ((continuous_cpow_smul (μ := 2 * η) hfC hc hs).1).aestronglyMeasurable
  have hint : IntegrableOn (fun r ↦ (t ^ 2 - r ^ 2) ^ (β.re + α.re - 1) * r * ‖h r‖)
      (Ioo 0 t) := by
    simpa [h] using integrableOn_Ioo_sqDiff_pow_smul hσ (μ := 2 * η) ht hfC hc hs
  rw [erdelyiKoberIntegral_eq_smul_riemannLiouvilleIntegralSq (α := β) (η := η + α), hsq,
    riemannLiouvilleIntegralSq_riemannLiouvilleIntegralSq hβ hα ht hm hint,
    erdelyiKoberIntegral_eq_smul_riemannLiouvilleIntegralSq (α := α + β) (η := η), add_comm β α]
  refine congrArg (fun z : ℂ ↦ ((t : ℝ) : ℂ) ^ z •
      riemannLiouvilleIntegralSq (α + β) h t) ?_
  ring

/-- The semigroup law of the right-sided Erdélyi–Kober operators: for `0 < re α`, `0 < re β`,
any `η`, a smooth `f` with compact support in `(0, ∞)` and `t > 0`,
`K^α_η K^β_{η+α} f (t) = K^{α+β}_η f (t)`. Synopsis 13.9; GAPS entry 13.9(ii); Rubin, §2.6.1,
p. 64. -/
theorem erdelyiKoberIntegralRight_erdelyiKoberIntegralRight {α β η : ℂ} (hα : 0 < α.re)
    (hβ : 0 < β.re) {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Ioi 0) {t : ℝ} (ht : 0 < t) :
    erdelyiKoberIntegralRight α η (erdelyiKoberIntegralRight β (η + α) f) t =
      erdelyiKoberIntegralRight (α + β) η f t := by
  have hfC : Continuous f := hf.continuous
  set h : ℝ → E := fun s ↦ ((s : ℝ) : ℂ) ^ (-2 * (α + β) - 2 * η) • f s
  have hsq : weylIntegralSq α (fun r ↦ ((r : ℝ) : ℂ) ^ (-2 * α - 2 * η) •
      erdelyiKoberIntegralRight β (η + α) f r) t =
      weylIntegralSq α (weylIntegralSq β h) t := by
    rw [weylIntegralSq_def, weylIntegralSq_def]
    refine congrArg (fun z : E ↦ (2 / Complex.Gamma α) • z) ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [smul_erdelyiKoberIntegralRight_eq_weylIntegralSq (α := α) (β := β) (η := η) f
      (ht.trans (mem_Ioi.mp hr))]
  have hσ : -1 < α.re + β.re - 1 := by linarith
  have hm : AEStronglyMeasurable h := by
    simpa [h] using ((continuous_cpow_smul (μ := -2 * (α + β) - 2 * η) hfC hc hs).1
      ).aestronglyMeasurable
  have hint : IntegrableOn (fun r ↦ (r ^ 2 - t ^ 2) ^ (α.re + β.re - 1) * r * ‖h r‖)
      (Ioi t) := by
    simpa [h] using integrableOn_Ioi_sqDiff_pow_smul hσ (μ := -2 * (α + β) - 2 * η) ht hfC hc hs
  rw [erdelyiKoberIntegralRight_eq_smul_weylIntegralSq (ht := ht.le), hsq,
    weylIntegralSq_weylIntegralSq hα hβ ht hm hint,
    erdelyiKoberIntegralRight_eq_smul_weylIntegralSq (ht := ht.le)]

end SFIT.FractionalIntegral
