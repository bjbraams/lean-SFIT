/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import SFIT.Mellin.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Normed.Group.Bounded
import TauCeti.Analysis.MellinTransform.Basic

/-!
# Rotating the Mellin ray inside a sector

`mellin_eq_integral_argRay` rotates the Mellin ray for a holomorphic extension satisfying
power bounds on closed subsectors at zero and infinity. Cauchy’s theorem on rectangles in
the logarithmic coordinate and TauCeti’s Mellin substitution identify the integrals.
`isBigO_mellin_of_differentiableOn_sector_atTop` and its counterpart at the lower end
give exponential decay on closed vertical substrips.

GAPS 6.3, Synopsis 6.3; PK, Lemma 3.2, pp. 85–86.

## Main results

* `SFIT.Mellin.mellin_eq_integral_argRay`: the Mellin integral along a rotated ray.
* `SFIT.Mellin.norm_mellin_le_argRay`: the resulting bound `e^{-τη} ∫ e^{-σu} ‖F‖ du`.
* `SFIT.Mellin.isBigO_mellin_of_differentiableOn_sector_atTop`,
  `SFIT.Mellin.isBigO_mellin_of_differentiableOn_sector_atBot`: sectorial decay
  `𝓜f(σ + iτ) = O(e^{-(β-ε)τ})` as `τ → ∞` and `O(e^{(α-ε)τ})` as `τ → -∞`.
-/

public section

open Set MeasureTheory Complex Filter Topology Asymptotics
open scoped Interval

namespace SFIT.Mellin

/-- The punctured open sector `-α < arg z < β` is open when `α, β ≤ π`. GAPS 6.3, Synopsis 6.3. -/
theorem isOpen_argSector {α β : ℝ} (hα : α ≤ Real.pi) (hβ : β ≤ Real.pi) :
    IsOpen {z : ℂ | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β} := by
  refine isOpen_iff_eventually.2 fun z0 hz0 => ?_
  have hcut : z0.arg ≠ Real.pi ∧ -Real.pi < z0.arg :=
    ⟨(lt_of_lt_of_le hz0.2.2 hβ).ne, lt_of_le_of_lt (neg_le_neg hα) hz0.2.1⟩
  have hslit : z0 ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨hcut.1, hz0.1⟩
  filter_upwards [(continuousAt_arg hslit).eventually (eventually_gt_nhds hz0.2.1),
    (continuousAt_arg hslit).eventually (eventually_lt_nhds hz0.2.2),
    eventually_ne_nhds hz0.1] with z hlo hhi hne
  exact ⟨hne, hlo, hhi⟩

/-- `arg (exp (x + y I)) = y` for `y ∈ (-π, π]`. GAPS 6.3, Synopsis 6.3. -/
private theorem arg_exp_ofReal_add_mul_I {x y : ℝ} (hy : y ∈ Ioc (-Real.pi) Real.pi) :
    arg (exp (↑x + ↑y * I)) = y := by
  rw [arg_exp]
  have him : (↑x + ↑y * I).im = y := by simp
  rw [him, toIocMod_eq_self]
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
  exact hy

/-- Modulus of `exp(-s (u - η I))`. GAPS 6.3, Synopsis 6.3. -/
private theorem norm_exp_neg_mul_sub_I (s : ℂ) (u η : ℝ) :
    ‖exp (-s * (↑u - η * I))‖ = Real.exp (-s.re * u - s.im * η) := by
  rw [norm_exp]
  congr 1
  rw [← re_add_im s]
  simp only [sub_eq_add_neg, neg_mul, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, I_re, I_im, neg_re, neg_im,
    mul_zero, mul_one, add_zero, zero_add]
  ring

/-- On a closed subsector, an `O(|z| ^ p)` bound as `z → 0` holds on a punctured ball. GAPS 6.3,
Synopsis 6.3. -/
private theorem exists_forall_norm_le_of_isBigO_argSector_nhds {F : ℂ → ℂ} {p α' β' : ℝ}
    (hO : F =O[𝓝[≠] 0 ⊓ 𝓟 {z : ℂ | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ p) :
    ∃ C, 0 ≤ C ∧ ∃ ε > 0, ∀ z, z ≠ 0 → ‖z‖ < ε → -α' ≤ z.arg → z.arg ≤ β' →
      ‖F z‖ ≤ C * ‖z‖ ^ p := by
  obtain ⟨C₀, hC₀⟩ := hO.bound
  rw [eventually_inf_principal, eventually_nhdsWithin_iff] at hC₀
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff_ball.mp hC₀
  refine ⟨max C₀ 0, le_max_right _ _, ε, hε, fun z hz0 hzn harg₁ harg₂ => ?_⟩
  have hzball : z ∈ Metric.ball 0 ε := by rwa [Metric.mem_ball, dist_zero_right]
  have hle := hε' z hzball hz0 ⟨harg₁, harg₂⟩
  have hr : 0 ≤ ‖z‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
  rw [Real.norm_rpow_of_nonneg (norm_nonneg z), Real.norm_of_nonneg (norm_nonneg z)] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr)

/-- On a closed subsector, an `O(|z| ^ p)` bound as `z → ∞` holds outside a ball. GAPS 6.3,
Synopsis 6.3. -/
private theorem exists_forall_norm_le_of_isBigO_argSector_cobounded {F : ℂ → ℂ} {p α' β' : ℝ}
    (hO : F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z : ℂ | -α' ≤ z.arg ∧ z.arg ≤ β'}]
      fun z => ‖z‖ ^ p) :
    ∃ C, 0 ≤ C ∧ ∃ R : ℝ, ∀ z, R ≤ ‖z‖ → -α' ≤ z.arg → z.arg ≤ β' →
      ‖F z‖ ≤ C * ‖z‖ ^ p := by
  obtain ⟨C₀, hC₀⟩ := hO.bound
  rw [eventually_inf_principal] at hC₀
  obtain ⟨R, -, hR⟩ := (Filter.hasBasis_cobounded_norm (E := ℂ)).eventually_iff.mp hC₀
  refine ⟨max C₀ 0, le_max_right _ _, R, fun z hz harg₁ harg₂ => ?_⟩
  have hle := hR hz ⟨harg₁, harg₂⟩
  have hr : 0 ≤ ‖z‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
  rw [Real.norm_rpow_of_nonneg (norm_nonneg z), Real.norm_of_nonneg (norm_nonneg z)] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr)

/-- An angle strictly above `β - ε` and strictly inside `(0, β) ⊆ (0, π]`. GAPS entry 6.3.
Synopsis 6.3. -/
private theorem exists_angle_Ioo_of_pos {β ε : ℝ} (hβ : 0 < β) (hβπ : β ≤ Real.pi) (hε : 0 < ε) :
    ∃ θ : ℝ, β - ε < θ ∧ 0 < θ ∧ θ < β ∧ θ < Real.pi := by
  refine ⟨(β + max (β - ε) 0) / 2, ?_, ?_, ?_, ?_⟩
  · by_cases h : β - ε ≤ 0
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left (not_le.mp h).le]; linarith
  · have : 0 ≤ max (β - ε) 0 := le_max_right _ _; linarith
  · by_cases h : β - ε ≤ 0
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left (not_le.mp h).le]; linarith
  · have hθβ : (β + max (β - ε) 0) / 2 < β := by
      by_cases h : β - ε ≤ 0
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left (not_le.mp h).le]; linarith
    exact lt_of_lt_of_le hθβ hβπ

/-- Closed bounds on the arguments between `0` and `η`, strictly inside `(-α, β)`. GAPS 6.3,
Synopsis 6.3. -/
private theorem exists_argBounds_Icc_zero {α β η : ℝ} (hα : 0 < α) (hβ : 0 < β) (hηα : -α < η)
    (hηβ : η < β) :
    ∃ α' β', α' < α ∧ β' < β ∧
      ∀ y ∈ Icc (min 0 η) (max 0 η), -α' ≤ y ∧ y ≤ β' := by
  refine ⟨(-min 0 η + α) / 2, (max 0 η + β) / 2, ?_, ?_, ?_⟩
  · have hlo : -α < min 0 η := lt_min (neg_lt_zero.mpr hα) hηα
    linarith
  · have hhi : max 0 η < β := max_lt hβ hηβ
    linarith
  · intro y hy
    have hlo : -α < min 0 η := lt_min (neg_lt_zero.mpr hα) hηα
    have hhi : max 0 η < β := max_lt hβ hηβ
    exact ⟨by linarith [hy.1, hlo], by linarith [hy.2, hhi]⟩

/-- A real strictly between `0` and `-η` has absolute value at most `|η|`. GAPS entry 6.3.
Synopsis 6.3. -/
private theorem abs_le_abs_of_mem_Ι_zero {η y : ℝ} (hy : y ∈ Ι (0 : ℝ) (-η)) : |y| ≤ |η| := by
  simp only [uIoc, mem_Ioc] at hy
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · exact (le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_le_neg (le_abs_self η))).trans hy.1.le
  · exact hy.2.trans (max_le (abs_nonneg _) (neg_le_abs η))

/-- Negating the vertical side lands in the argument interval from `0` to `η`. GAPS entry 6.3.
Synopsis 6.3. -/
private theorem neg_mem_Icc_zero_of_mem_uIcc {η y : ℝ} (hy : y ∈ [[(0 : ℝ), -η]]) :
    -y ∈ Icc (min 0 η) (max 0 η) := by
  simp only [uIcc, mem_Icc] at hy ⊢
  refine ⟨?_, ?_⟩
  · have hle : -(max 0 (-η)) ≤ -y := neg_le_neg hy.2
    have heq : -(max 0 (-η)) = min 0 η := by
      simpa [neg_zero, neg_neg] using (min_neg_neg (0 : ℝ) (-η)).symm
    linarith
  · have hle : -y ≤ -(min 0 (-η)) := neg_le_neg hy.1
    have heq : -(min 0 (-η)) = max 0 η := by
      simpa [neg_zero, neg_neg] using (max_neg_neg (0 : ℝ) (-η)).symm
    linarith

/-- `u ↦ F(exp(-u + η I))` is continuous when the ray lies in the open sector. GAPS entry 6.3.
Synopsis 6.3. -/
private theorem continuous_comp_exp_neg_add_mul_I {F : ℂ → ℂ} {α β η : ℝ} (hαπ : α ≤ Real.pi)
    (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hηα : -α < η) (hηβ : η < β) :
    Continuous fun u : ℝ => F (exp (-↑u + η * I)) := by
  have hηπ₁ : -Real.pi < η := lt_of_le_of_lt (neg_le_neg hαπ) hηα
  have hηπ₂ : η < Real.pi := lt_of_lt_of_le hηβ hβπ
  refine hF.continuousOn.comp_continuous (by fun_prop) ?_
  intro u
  have harg : arg (exp (-↑u + η * I)) = η := by
    have hEq : exp (-↑u + η * I) = exp (↑(-u) + ↑η * I) := by simp [ofReal_neg]
    rw [hEq]
    exact arg_exp_ofReal_add_mul_I ⟨hηπ₁, hηπ₂.le⟩
  exact ⟨exp_ne_zero _, harg.symm ▸ hηα, harg.symm ▸ hηβ⟩

/-- `exp(-u) ^ p = exp(-u p)`. GAPS 6.3, Synopsis 6.3. -/
private theorem exp_neg_rpow (u p : ℝ) : Real.exp (-u) ^ p = Real.exp (-u * p) := by
  rw [← Real.exp_mul]

/-- Factor `exp(A) (C exp(B))` once the exponents add. GAPS 6.3, Synopsis 6.3. -/
private theorem mul_exp_linear {C A B X Y : ℝ} (h : A + B = X + Y) :
    Real.exp A * (C * Real.exp B) = C * Real.exp X * Real.exp Y := by
  calc Real.exp A * (C * Real.exp B)
      = C * Real.exp (A + B) := by rw [mul_left_comm, ← Real.exp_add]
    _ = C * Real.exp (X + Y) := by rw [h]
    _ = C * Real.exp X * Real.exp Y := by rw [Real.exp_add, ← mul_assoc]

/-- Modulus of a point on the ray of argument `η`. GAPS 6.3, Synopsis 6.3. -/
private theorem norm_exp_neg_add_mul_I (u η : ℝ) : ‖exp (-↑u + η * I)‖ = Real.exp (-u) := by
  rw [norm_exp]
  congr 1
  simp [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.neg_re, I_re, I_im]

/-- Modulus of `exp(-(u + y I))`. GAPS 6.3, Synopsis 6.3. -/
private theorem norm_exp_neg_ofReal_add_I (u y : ℝ) :
    ‖exp (-(↑u + y * I))‖ = Real.exp (-u) := by
  rw [norm_exp]
  congr 1
  simp

/-- `arg(exp(-(u + y I))) = -y` for `-y ∈ (-π, π]`. GAPS 6.3, Synopsis 6.3. -/
private theorem arg_exp_neg_ofReal_add_I {u y : ℝ} (hy : -y ∈ Ioc (-Real.pi) Real.pi) :
    arg (exp (-(↑u + y * I))) = -y := by
  have hEq : -(↑u + y * I) = ↑(-u) + ↑(-y) * I := by
    apply Complex.ext <;> simp
  rw [hEq]
  exact arg_exp_ofReal_add_mul_I hy

/-- Modulus of `exp(-s (u + y I))`. GAPS 6.3, Synopsis 6.3. -/
private theorem norm_exp_neg_mul_add_I (s : ℂ) (u y : ℝ) :
    ‖exp (-s * (↑u + y * I))‖ = Real.exp (-s.re * u + s.im * y) := by
  rw [norm_exp]
  congr 1
  rw [← re_add_im s]
  simp only [neg_mul, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, I_re, I_im, neg_re, mul_zero, mul_one, zero_add]
  ring

/-- A vertical parameter between `0` and `-η` has argument in `(-π, π]`. GAPS 6.3, Synopsis 6.3. -/
private theorem mem_Ioc_neg_of_mem_Ι_zero {η y : ℝ} (hη₁ : -Real.pi < η) (hη₂ : η < Real.pi)
    (hy : y ∈ Ι (0 : ℝ) (-η)) : -y ∈ Ioc (-Real.pi) Real.pi := by
  have habs : |y| < Real.pi :=
    lt_of_le_of_lt (abs_le_abs_of_mem_Ι_zero hy) (abs_lt.mpr ⟨hη₁, hη₂⟩)
  rw [abs_lt] at habs
  exact ⟨by linarith, by linarith⟩

/-- Norm of the shifted Mellin integrand. GAPS 6.3, Synopsis 6.3. -/
private theorem norm_integrand_argRay (s : ℂ) (u η : ℝ) (F : ℂ → ℂ) :
    ‖exp (-s * (↑u - η * I)) * F (exp (-(↑u - η * I)))‖ =
      Real.exp (-s.im * η) *
        (Real.exp (-s.re * u) * ‖F (exp (-↑u + η * I))‖) := by
  have hE : exp (-(↑u - η * I)) = exp (-↑u + η * I) := by
    congr 1
    apply Complex.ext <;> simp
  have hsplit : -s.re * u - s.im * η = -s.im * η + (-s.re * u) := by ring
  rw [norm_mul, norm_exp_neg_mul_sub_I, hE, hsplit, Real.exp_add, mul_assoc]

/-- The near-zero tail on a sectorial ray is integrable. GAPS 6.3, Synopsis 6.3. -/
private theorem integrableOn_exp_mul_norm_argRay_Ioi {F : ℂ → ℂ} {a α β σ η δ : ℝ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hηα : -α < η) (hηβ : η < β) (hδ : 0 < δ) (hσ : a + δ < σ)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ)) :
    ∃ t : ℝ, IntegrableOn (fun u : ℝ =>
      Real.exp (-σ * u) * ‖F (exp (-↑u + η * I))‖) (Ioi t) := by
  obtain ⟨α', β', hα', hβ', hbnd⟩ := exists_argBounds_Icc_zero hα hβ hηα hηβ
  obtain ⟨hlo, hhi⟩ := hbnd η ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨C, _, ε, hε, hball⟩ :=
    exists_forall_norm_le_of_isBigO_argSector_nhds (h0 α' hα' β' hβ' δ hδ)
  have hε1 : 0 < min ε 1 := lt_min hε one_pos
  set t := -Real.log (min ε 1)
  have hcont := continuous_comp_exp_neg_add_mul_I hαπ hβπ hF hηα hηβ
  set φ : ℝ → ℝ := fun u => Real.exp (-σ * u) * ‖F (exp (-↑u + η * I))‖
  have hφ : Continuous φ :=
    (by fun_prop : Continuous fun u : ℝ => Real.exp (-σ * u)).mul (continuous_norm.comp hcont)
  have hpt : ∀ u ∈ Ioi t, φ u ≤ C * Real.exp ((a + δ - σ) * u) := by
    intro u hu
    simp only [mem_Ioi] at hu
    set z := exp (-↑u + η * I)
    have hzn := norm_exp_neg_add_mul_I u η
    have harg : arg z = η := by
      have hηπ₁ : -Real.pi < η := lt_of_le_of_lt (neg_le_neg hαπ) hηα
      have hηπ₂ : η < Real.pi := lt_of_lt_of_le hηβ hβπ
      have hEq : z = exp (↑(-u) + ↑η * I) := by simp [z, ofReal_neg]
      rw [hEq]
      exact arg_exp_ofReal_add_mul_I ⟨hηπ₁, hηπ₂.le⟩
    have hzu : ‖z‖ < ε := by
      rw [hzn]
      refine lt_of_lt_of_le ?_ (min_le_left ε 1)
      rw [← Real.exp_log hε1, Real.exp_lt_exp]
      linarith [hu]
    have hFle := hball z (exp_ne_zero _) hzu (harg.symm ▸ hlo) (harg.symm ▸ hhi)
    rw [hzn, exp_neg_rpow, show -u * (-a - δ) = (a + δ) * u by ring] at hFle
    calc φ u = Real.exp (-σ * u) * ‖F z‖ := rfl
      _ ≤ Real.exp (-σ * u) * (C * Real.exp ((a + δ) * u)) :=
          mul_le_mul_of_nonneg_left hFle (Real.exp_nonneg _)
      _ = C * Real.exp ((a + δ - σ) * u) := by
          simpa [Real.exp_zero] using mul_exp_linear
            (by ring : -σ * u + (a + δ) * u = 0 + (a + δ - σ) * u)
  have hexp : Integrable (fun u => Real.exp ((a + δ - σ) * u))
      (volume.restrict (Ioi t)) := integrableOn_exp_mul_Ioi (by linarith) t
  refine ⟨t, (hexp.const_mul C).mono' hφ.aestronglyMeasurable.restrict ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := t))] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))]
  exact hpt u hu

/-- The large-`|z|` tail on a sectorial ray is integrable. GAPS 6.3, Synopsis 6.3. -/
private theorem integrableOn_exp_mul_norm_argRay_Iic {F : ℂ → ℂ} {b α β σ η δ : ℝ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hηα : -α < η) (hηβ : η < β) (hδ : 0 < δ) (hσ : σ < b - δ)
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}]
        fun z => ‖z‖ ^ (-b + δ)) :
    ∃ t : ℝ, IntegrableOn (fun u : ℝ =>
      Real.exp (-σ * u) * ‖F (exp (-↑u + η * I))‖) (Iic t) := by
  obtain ⟨α', β', hα', hβ', hbnd⟩ := exists_argBounds_Icc_zero hα hβ hηα hηβ
  obtain ⟨hlo, hhi⟩ := hbnd η ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨C, _, R, hball⟩ :=
    exists_forall_norm_le_of_isBigO_argSector_cobounded (hinf α' hα' β' hβ' δ hδ)
  have hR1 : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set t := -Real.log (max R 1)
  have hcont := continuous_comp_exp_neg_add_mul_I hαπ hβπ hF hηα hηβ
  set φ : ℝ → ℝ := fun u => Real.exp (-σ * u) * ‖F (exp (-↑u + η * I))‖
  have hφ : Continuous φ :=
    (by fun_prop : Continuous fun u : ℝ => Real.exp (-σ * u)).mul (continuous_norm.comp hcont)
  have hpt : ∀ u ∈ Iic t, φ u ≤ C * Real.exp ((b - δ - σ) * u) := by
    intro u hu
    simp only [mem_Iic] at hu
    set z := exp (-↑u + η * I)
    have hzn := norm_exp_neg_add_mul_I u η
    have harg : arg z = η := by
      have hηπ₁ : -Real.pi < η := lt_of_le_of_lt (neg_le_neg hαπ) hηα
      have hηπ₂ : η < Real.pi := lt_of_lt_of_le hηβ hβπ
      have hEq : z = exp (↑(-u) + ↑η * I) := by simp [z, ofReal_neg]
      rw [hEq]
      exact arg_exp_ofReal_add_mul_I ⟨hηπ₁, hηπ₂.le⟩
    have hge : max R 1 ≤ ‖z‖ := by
      rw [hzn, ← Real.exp_log hR1, Real.exp_le_exp]
      linarith [hu]
    have hFle := hball z (le_trans (le_max_left _ _) hge) (harg.symm ▸ hlo)
      (harg.symm ▸ hhi)
    rw [hzn, exp_neg_rpow, show -u * (-b + δ) = (b - δ) * u by ring] at hFle
    calc φ u = Real.exp (-σ * u) * ‖F z‖ := rfl
      _ ≤ Real.exp (-σ * u) * (C * Real.exp ((b - δ) * u)) :=
          mul_le_mul_of_nonneg_left hFle (Real.exp_nonneg _)
      _ = C * Real.exp ((b - δ - σ) * u) := by
          simpa [Real.exp_zero] using mul_exp_linear
            (by ring : -σ * u + (b - δ) * u = 0 + (b - δ - σ) * u)
  have hexp : Integrable (fun u => Real.exp ((b - δ - σ) * u))
      (volume.restrict (Iic t)) := integrableOn_exp_mul_Iic (by linarith) t
  refine ⟨t, (hexp.const_mul C).mono' hφ.aestronglyMeasurable.restrict ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_Iic (a := t))] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))]
  exact hpt u hu

/-- `u ↦ exp(-σ u) ‖F(exp(-u + η I))‖` is integrable on `ℝ`. GAPS 6.3, Synopsis 6.3. -/
private theorem integrable_exp_mul_norm_argRay {F : ℂ → ℂ} {a b α β σ η δ : ℝ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hηα : -α < η) (hηβ : η < β) (hδ : 0 < δ) (hσa : a + δ < σ) (hσb : σ < b - δ)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ))
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}]
        fun z => ‖z‖ ^ (-b + δ)) :
    Integrable fun u : ℝ => Real.exp (-σ * u) * ‖F (exp (-↑u + η * I))‖ := by
  obtain ⟨tR, hR⟩ := integrableOn_exp_mul_norm_argRay_Ioi hα hαπ hβ hβπ hF hηα hηβ hδ hσa h0
  obtain ⟨tL, hL⟩ := integrableOn_exp_mul_norm_argRay_Iic hα hαπ hβ hβπ hF hηα hηβ hδ hσb hinf
  set φ : ℝ → ℝ := fun u => Real.exp (-σ * u) * ‖F (exp (-↑u + η * I))‖
  have hcont : Continuous φ :=
    (by fun_prop : Continuous fun u : ℝ => Real.exp (-σ * u)).mul
      (continuous_norm.comp (continuous_comp_exp_neg_add_mul_I hαπ hβπ hF hηα hηβ))
  set uL := min tL tR
  set uR := max tL tR
  have hleft : IntegrableOn φ (Iic uL) :=
    hL.mono_set (Iic_subset_Iic.mpr (min_le_left _ _))
  have hright : IntegrableOn φ (Ioi uR) :=
    hR.mono_set ((Ioi_subset_Ioi_iff).mpr (le_max_right _ _))
  have hmid : IntegrableOn φ (Icc uL uR) := hcont.integrableOn_Icc
  have hIic : IntegrableOn φ (Iic uR) := by
    rw [← Iic_union_Icc_eq_Iic (min_le_max (a := tL) (b := tR))]
    exact hleft.union hmid
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := uR)]
  exact hIic.union hright

/-- The complex integrand on a sectorial ray is integrable. GAPS 6.3, Synopsis 6.3. -/
theorem integrable_mellin_argRay {F : ℂ → ℂ} {a b α β η δ : ℝ} {s : ℂ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hηα : -α < η) (hηβ : η < β) (hδ : 0 < δ) (hσa : a + δ < s.re) (hσb : s.re < b - δ)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ))
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}]
        fun z => ‖z‖ ^ (-b + δ)) :
    Integrable fun u : ℝ => exp (-s * (↑u - η * I)) * F (exp (-(↑u - η * I))) := by
  have hR := integrable_exp_mul_norm_argRay hα hαπ hβ hβπ hF hηα hηβ hδ hσa hσb h0 hinf
  have hcont : Continuous (fun u : ℝ =>
      exp (-s * (↑u - η * I)) * F (exp (-(↑u - η * I)))) := by
    have hFc : Continuous (fun u : ℝ => F (exp (-(↑u - η * I)))) := by
      refine (continuous_comp_exp_neg_add_mul_I hαπ hβπ hF hηα hηβ).congr fun u => ?_
      have hEq : -(↑u - η * I) = -↑u + η * I := by apply Complex.ext <;> simp
      simp [hEq]
    exact (by fun_prop : Continuous fun u : ℝ => exp (-s * (↑u - η * I))).mul hFc
  refine (hR.const_mul (Real.exp (-s.im * η))).congr' hcont.aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _)
    (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))), norm_integrand_argRay]

/-- Pointwise bound on the vertical side that approaches `0`. GAPS 6.3, Synopsis 6.3. -/
private theorem exists_norm_le_vertical_nearZero {F : ℂ → ℂ} {a α β η δ : ℝ} {s : ℂ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hηα : -α < η) (hηβ : η < β) (hδ : 0 < δ)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ)) :
    ∃ C, ∃ T0 : ℝ, ∀ T ≥ T0, ∀ y ∈ Ι (0 : ℝ) (-η),
      ‖exp (-s * (↑T + y * I)) * F (exp (-(↑T + y * I)))‖ ≤
        C * Real.exp (-(s.re - a - δ) * T) := by
  obtain ⟨α', β', hα', hβ', hbnd⟩ := exists_argBounds_Icc_zero hα hβ hηα hηβ
  obtain ⟨C0, _, ε, hε, hball⟩ :=
    exists_forall_norm_le_of_isBigO_argSector_nhds (h0 α' hα' β' hβ' δ hδ)
  have hε1 : 0 < min ε 1 := lt_min hε one_pos
  have hηπ₁ : -Real.pi < η := lt_of_le_of_lt (neg_le_neg hαπ) hηα
  have hηπ₂ : η < Real.pi := lt_of_lt_of_le hηβ hβπ
  refine ⟨C0 * Real.exp (|s.im| * |η|), -Real.log (min ε 1) + 1, fun T hT y hy => ?_⟩
  set z := exp (-(↑T + y * I))
  have hzn := norm_exp_neg_ofReal_add_I T y
  have harg := arg_exp_neg_ofReal_add_I (u := T)
    (mem_Ioc_neg_of_mem_Ι_zero hηπ₁ hηπ₂ hy)
  obtain ⟨hlo, hhi⟩ := hbnd (-y) (neg_mem_Icc_zero_of_mem_uIcc (uIoc_subset_uIcc hy))
  have hzu : ‖z‖ < ε := by
    rw [hzn]
    refine lt_of_lt_of_le ?_ (min_le_left ε 1)
    rw [← Real.exp_log hε1, Real.exp_lt_exp]
    linarith [hT]
  have hFle := hball z (exp_ne_zero _) hzu (harg.symm ▸ hlo) (harg.symm ▸ hhi)
  have hpow : ‖z‖ ^ (-a - δ) = Real.exp ((a + δ) * T) := by
    rw [hzn, exp_neg_rpow]; congr 1; ring
  have hExp : ‖exp (-s * (↑T + y * I))‖ ≤
      Real.exp (-s.re * T + |s.im| * |η|) := by
    rw [norm_exp_neg_mul_add_I, Real.exp_le_exp]
    have hyabs := abs_le_abs_of_mem_Ι_zero hy
    have hτ : s.im * y ≤ |s.im| * |η| :=
      calc s.im * y ≤ |s.im| * |y| := le_trans (le_abs_self _) (le_of_eq (abs_mul _ _))
        _ ≤ |s.im| * |η| := mul_le_mul_of_nonneg_left hyabs (abs_nonneg _)
    linarith
  calc ‖exp (-s * (↑T + y * I)) * F z‖
      = ‖exp (-s * (↑T + y * I))‖ * ‖F z‖ := norm_mul _ _
    _ ≤ Real.exp (-s.re * T + |s.im| * |η|) * (C0 * ‖z‖ ^ (-a - δ)) :=
        mul_le_mul hExp hFle (norm_nonneg _) (Real.exp_nonneg _)
    _ = C0 * Real.exp (|s.im| * |η|) * Real.exp (-(s.re - a - δ) * T) := by
        rw [hpow]; exact mul_exp_linear (by ring)

/-- Pointwise bound on the vertical side that approaches infinity. GAPS 6.3, Synopsis 6.3. -/
private theorem exists_norm_le_vertical_far {F : ℂ → ℂ} {b α β η δ : ℝ} {s : ℂ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hηα : -α < η) (hηβ : η < β) (hδ : 0 < δ)
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}]
        fun z => ‖z‖ ^ (-b + δ)) :
    ∃ C, ∃ T0 : ℝ, ∀ T ≥ T0, ∀ y ∈ Ι (0 : ℝ) (-η),
      ‖exp (-s * (↑(-T) + y * I)) * F (exp (-(↑(-T) + y * I)))‖ ≤
        C * Real.exp (-(b - δ - s.re) * T) := by
  obtain ⟨α', β', hα', hβ', hbnd⟩ := exists_argBounds_Icc_zero hα hβ hηα hηβ
  obtain ⟨C0, _, R, hball⟩ :=
    exists_forall_norm_le_of_isBigO_argSector_cobounded (hinf α' hα' β' hβ' δ hδ)
  have hR1 : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hηπ₁ : -Real.pi < η := lt_of_le_of_lt (neg_le_neg hαπ) hηα
  have hηπ₂ : η < Real.pi := lt_of_lt_of_le hηβ hβπ
  refine ⟨C0 * Real.exp (|s.im| * |η|), Real.log (max R 1), fun T hT y hy => ?_⟩
  set z := exp (-(↑(-T) + y * I))
  have hzn := norm_exp_neg_ofReal_add_I (-T) y
  have hznT : ‖z‖ = Real.exp T := by rw [hzn]; congr 1; ring
  have harg := arg_exp_neg_ofReal_add_I (u := -T)
    (mem_Ioc_neg_of_mem_Ι_zero hηπ₁ hηπ₂ hy)
  obtain ⟨hlo, hhi⟩ := hbnd (-y) (neg_mem_Icc_zero_of_mem_uIcc (uIoc_subset_uIcc hy))
  have hge : max R 1 ≤ ‖z‖ := by
    rw [hznT, ← Real.exp_log hR1, Real.exp_le_exp]
    linarith [hT]
  have hFle := hball z (le_trans (le_max_left _ _) hge) (harg.symm ▸ hlo)
    (harg.symm ▸ hhi)
  have hpow : ‖z‖ ^ (-b + δ) = Real.exp ((-b + δ) * T) := by
    rw [hznT, ← Real.exp_mul]; congr 1; ring
  have hExp : ‖exp (-s * (↑(-T) + y * I))‖ ≤
      Real.exp (s.re * T + |s.im| * |η|) := by
    rw [norm_exp_neg_mul_add_I, Real.exp_le_exp]
    have hyabs := abs_le_abs_of_mem_Ι_zero hy
    have hτ : s.im * y ≤ |s.im| * |η| :=
      calc s.im * y ≤ |s.im| * |y| := le_trans (le_abs_self _) (le_of_eq (abs_mul _ _))
        _ ≤ |s.im| * |η| := mul_le_mul_of_nonneg_left hyabs (abs_nonneg _)
    linarith
  calc ‖exp (-s * (↑(-T) + y * I)) * F z‖
      = ‖exp (-s * (↑(-T) + y * I))‖ * ‖F z‖ := norm_mul _ _
    _ ≤ Real.exp (s.re * T + |s.im| * |η|) * (C0 * ‖z‖ ^ (-b + δ)) :=
        mul_le_mul hExp hFle (norm_nonneg _) (Real.exp_nonneg _)
    _ = C0 * Real.exp (|s.im| * |η|) * Real.exp (-(b - δ - s.re) * T) := by
        rw [hpow]; exact mul_exp_linear (by ring)

/-- The vertical side at real part `T` tends to `0` as `T → +∞`. GAPS 6.3, Synopsis 6.3. -/
private theorem tendsto_vertical_nearZero {F : ℂ → ℂ} {a α β η δ : ℝ} {s : ℂ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hηα : -α < η) (hηβ : η < β) (hδ : 0 < δ) (hσ : a + δ < s.re)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ)) :
    Tendsto (fun T : ℝ => ∫ y in (0 : ℝ)..(-η),
      exp (-s * (↑T + y * I)) * F (exp (-(↑T + y * I)))) atTop (𝓝 0) := by
  obtain ⟨C, T0, hT⟩ :=
    exists_norm_le_vertical_nearZero (s := s) hα hαπ hβ hβπ hηα hηβ hδ h0
  have hc : 0 < s.re - a - δ := by linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hφ : Tendsto (fun T : ℝ => -((s.re - a - δ) * T)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp ((tendsto_const_mul_atTop_of_pos hc).mpr tendsto_id)
  have hupper : Tendsto (fun T : ℝ =>
      (|η| * C) * Real.exp (-((s.re - a - δ) * T))) atTop (𝓝 0) := by
    simpa [mul_zero, Function.comp_apply] using
      (Real.tendsto_exp_atBot.comp hφ).const_mul (|η| * C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop T0] with T hTge
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun y hy => hT T hTge y hy)
  calc ‖∫ y in (0 : ℝ)..(-η),
        exp (-s * (↑T + y * I)) * F (exp (-(↑T + y * I)))‖
      ≤ (C * Real.exp (-(s.re - a - δ) * T)) * |(-η) - 0| := hle
    _ = (|η| * C) * Real.exp (-((s.re - a - δ) * T)) := by
      rw [sub_zero, abs_neg, mul_comm, ← mul_assoc, ← neg_mul (s.re - a - δ) T]

/-- The vertical side at real part `-T` tends to `0` as `T → +∞`. GAPS 6.3, Synopsis 6.3. -/
private theorem tendsto_vertical_far {F : ℂ → ℂ} {b α β η δ : ℝ} {s : ℂ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hηα : -α < η) (hηβ : η < β) (hδ : 0 < δ) (hσ : s.re < b - δ)
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}]
        fun z => ‖z‖ ^ (-b + δ)) :
    Tendsto (fun T : ℝ => ∫ y in (0 : ℝ)..(-η),
      exp (-s * (↑(-T) + y * I)) * F (exp (-(↑(-T) + y * I)))) atTop (𝓝 0) := by
  obtain ⟨C, T0, hT⟩ :=
    exists_norm_le_vertical_far (s := s) hα hαπ hβ hβπ hηα hηβ hδ hinf
  have hc : 0 < b - δ - s.re := by linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hφ : Tendsto (fun T : ℝ => -((b - δ - s.re) * T)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp ((tendsto_const_mul_atTop_of_pos hc).mpr tendsto_id)
  have hupper : Tendsto (fun T : ℝ =>
      (|η| * C) * Real.exp (-((b - δ - s.re) * T))) atTop (𝓝 0) := by
    simpa [mul_zero, Function.comp_apply] using
      (Real.tendsto_exp_atBot.comp hφ).const_mul (|η| * C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop T0] with T hTge
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun y hy => hT T hTge y hy)
  calc ‖∫ y in (0 : ℝ)..(-η),
        exp (-s * (↑(-T) + y * I)) * F (exp (-(↑(-T) + y * I)))‖
      ≤ (C * Real.exp (-(b - δ - s.re) * T)) * |(-η) - 0| := hle
    _ = (|η| * C) * Real.exp (-((b - δ - s.re) * T)) := by
      rw [sub_zero, abs_neg, mul_comm, ← mul_assoc, ← neg_mul (b - δ - s.re) T]

/-- The logarithmic Mellin integrand is holomorphic on the rectangle from the real axis to the ray
of argument `η`. GAPS 6.3, Synopsis 6.3. -/
private theorem differentiableOn_mellinSector_integrand {F : ℂ → ℂ} {α β η T : ℝ} {s : ℂ}
    (hαπ : α ≤ Real.pi) (hβπ : β ≤ Real.pi) (hα : 0 < α) (hβ : 0 < β)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hηα : -α < η) (hηβ : η < β) :
    DifferentiableOn ℂ (fun w : ℂ => exp (-s * w) * F (exp (-w)))
      ([[-T, T]] ×ℂ [[0, -η]]) := by
  intro w hw
  rw [mem_reProdIm] at hw
  have hy : -w.im ∈ Icc (min 0 η) (max 0 η) := neg_mem_Icc_zero_of_mem_uIcc hw.2
  obtain ⟨α', β', hα', hβ', hbnd⟩ := exists_argBounds_Icc_zero hα hβ hηα hηβ
  obtain ⟨hlo, hhi⟩ := hbnd _ hy
  have hopen₁ : -α < -w.im := lt_of_lt_of_le (neg_lt_neg hα') hlo
  have hopen₂ : -w.im < β := lt_of_le_of_lt hhi hβ'
  have hIoc : -w.im ∈ Ioc (-Real.pi) Real.pi :=
    ⟨lt_of_le_of_lt (neg_le_neg hαπ) hopen₁, (lt_of_lt_of_le hopen₂ hβπ).le⟩
  have harg : arg (exp (-w)) = -w.im := by
    have hEq : -w = ↑(-w.re) + ↑(-w.im) * I := by apply Complex.ext <;> simp
    rw [hEq]
    exact arg_exp_ofReal_add_mul_I hIoc
  have hmem : exp (-w) ∈ {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β} :=
    ⟨exp_ne_zero _, harg.symm ▸ hopen₁, harg.symm ▸ hopen₂⟩
  have hFd := hF.differentiableAt ((isOpen_argSector hαπ hβπ).mem_nhds hmem)
  have hE : DifferentiableAt ℂ (fun w : ℂ => exp (-s * w)) w := by fun_prop
  have hN : DifferentiableAt ℂ (fun w : ℂ => exp (-w)) w := by fun_prop
  exact (hE.mul (hFd.comp w hN)).differentiableWithinAt

/-- Cauchy on the rectangle between the real axis and the ray of argument `η`. GAPS entry 6.3.
Synopsis 6.3. -/
private theorem integral_rect_mellinSector {F : ℂ → ℂ} {α β η T : ℝ} {s : ℂ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hηα : -α < η) (hηβ : η < β) :
    (∫ x in -T..T, exp (-s * ↑x) * F (exp (-↑x))) -
        (∫ x in -T..T, exp (-s * (↑x - η * I)) * F (exp (-(↑x - η * I)))) +
        I * (∫ y in (0 : ℝ)..(-η),
          exp (-s * (↑T + y * I)) * F (exp (-(↑T + y * I)))) -
        I * (∫ y in (0 : ℝ)..(-η),
          exp (-s * (↑(-T) + y * I)) * F (exp (-(↑(-T) + y * I)))) = 0 := by
  have hdiff := differentiableOn_mellinSector_integrand (T := T) (s := s) hαπ hβπ hα hβ hF
    hηα hηβ
  have H := integral_boundary_rect_eq_zero_of_differentiableOn
    (fun w => exp (-s * w) * F (exp (-w))) (-↑T) (↑T - η * I) (by simpa using hdiff)
  simpa [smul_eq_mul, sub_eq_add_neg] using H

/-- Rotating the Mellin ray, with a margin `δ` between `Re s` and the growth exponents.
GAPS 6.3, Synopsis 6.3. -/
private theorem mellin_eq_integral_argRay_of_margin {f : ℝ → ℂ} {F : ℂ → ℂ} {a b α β η δ : ℝ}
    {s : ℂ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hfF : ∀ x : ℝ, 0 < x → f x = F x)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ))
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}]
        fun z => ‖z‖ ^ (-b + δ))
    (hηα : -α < η) (hηβ : η < β) (hδ : 0 < δ) (hσa : a + δ < s.re) (hσb : s.re < b - δ) :
    mellin f s =
      ∫ (u : ℝ), exp (-s * (↑u - η * I)) * F (exp (-(↑u - η * I))) := by
  set Gre : ℝ → ℂ := fun u => exp (-s * ↑u) * F (exp (-↑u))
  set Gs : ℝ → ℂ := fun u => exp (-s * (↑u - η * I)) * F (exp (-(↑u - η * I)))
  set Gv : ℝ → ℝ → ℂ := fun T y => exp (-s * (↑T + y * I)) * F (exp (-(↑T + y * I)))
  have h0α : -α < (0 : ℝ) := neg_lt_zero.mpr hα
  have hGre : Integrable Gre := by
    simpa [Gre, sub_zero, zero_mul] using
      integrable_mellin_argRay (s := s) hα hαπ hβ hβπ hF h0α hβ hδ hσa hσb h0 hinf
  have hGs : Integrable Gs :=
    integrable_mellin_argRay hα hαπ hβ hβπ hF hηα hηβ hδ hσa hσb h0 hinf
  have hv0 := tendsto_vertical_nearZero (s := s) hα hαπ hβ hβπ hηα hηβ hδ hσa h0
  have hv1 := tendsto_vertical_far (s := s) hα hαπ hβ hβπ hηα hηβ hδ hσb hinf
  have hlimG := intervalIntegral_tendsto_integral hGre tendsto_neg_atTop_atBot tendsto_id
  have hlimS := intervalIntegral_tendsto_integral hGs tendsto_neg_atTop_atBot tendsto_id
  have hrect : ∀ T : ℝ, (∫ x in -T..T, Gre x) =
      (∫ x in -T..T, Gs x) - I * (∫ y in (0 : ℝ)..(-η), Gv T y) +
        I * (∫ y in (0 : ℝ)..(-η), Gv (-T) y) := by
    intro T
    have H := integral_rect_mellinSector (T := T) (s := s) hα hαπ hβ hβπ hF hηα hηβ
    set A : ℂ := ∫ x in -T..T, Gre x
    set B : ℂ := ∫ x in -T..T, Gs x
    set C : ℂ := ∫ y in (0 : ℝ)..(-η), Gv T y
    set D : ℂ := ∫ y in (0 : ℝ)..(-η), Gv (-T) y
    have hring : A - (B - I * C + I * D) = A - B + I * C - I * D := by ring
    rw [← sub_eq_zero, hring]
    simpa [A, B, C, D] using H
  have hnear : Tendsto (fun T : ℝ => ∫ y in (0 : ℝ)..(-η), Gv T y) atTop (𝓝 0) := by
    simpa [Gv] using hv0
  have hfar : Tendsto (fun T : ℝ => ∫ y in (0 : ℝ)..(-η), Gv (-T) y) atTop (𝓝 0) := by
    simpa [Gv] using hv1
  have hlim : Tendsto (fun T : ℝ => (∫ x in -T..T, Gs x) -
      I * (∫ y in (0 : ℝ)..(-η), Gv T y) + I * (∫ y in (0 : ℝ)..(-η), Gv (-T) y))
      atTop (𝓝 (∫ u, Gs u)) := by
    simpa [smul_eq_mul] using (hlimS.sub (hnear.const_smul I)).add (hfar.const_smul I)
  have hint : (∫ u, Gre u) = ∫ u, Gs u :=
    tendsto_nhds_unique hlimG ((tendsto_congr fun T => (hrect T).symm).mp hlim)
  rw [TauCeti.mellin_eq_integral_exp_smul]
  refine Eq.trans ?_ hint
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp [Gre, smul_eq_mul, hfF _ (Real.exp_pos _), ofReal_exp, ofReal_neg]

/-- Rotating the Mellin ray inside the sector does not change the integral: for
`a < Re s < b` and `-α < η < β`, `𝓜f(s) = ∫ e^{-s(u - iη)} F(e^{-(u - iη)}) du`. GAPS 6.3,
Synopsis 6.3. -/
theorem mellin_eq_integral_argRay {f : ℝ → ℂ} {F : ℂ → ℂ} {a b α β η : ℝ} {s : ℂ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hfF : ∀ x : ℝ, 0 < x → f x = F x)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ))
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}]
        fun z => ‖z‖ ^ (-b + δ))
    (hηα : -α < η) (hηβ : η < β) (hσa : a < s.re) (hσb : s.re < b) :
    mellin f s =
      ∫ (u : ℝ), exp (-s * (↑u - η * I)) * F (exp (-(↑u - η * I))) := by
  have hδa := min_le_left ((s.re - a) / 2) ((b - s.re) / 2)
  have hδb := min_le_right ((s.re - a) / 2) ((b - s.re) / 2)
  have hδ : 0 < min ((s.re - a) / 2) ((b - s.re) / 2) := lt_min (by linarith) (by linarith)
  exact mellin_eq_integral_argRay_of_margin hα hαπ hβ hβπ hF hfF h0 hinf hηα hηβ hδ
    (by linarith) (by linarith)

/-- Norm bound after rotating the Mellin ray. GAPS 6.3, Synopsis 6.3. -/
theorem norm_mellin_le_argRay {f : ℝ → ℂ} {F : ℂ → ℂ} {a b α β η : ℝ} {s : ℂ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hfF : ∀ x : ℝ, 0 < x → f x = F x)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ))
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}]
        fun z => ‖z‖ ^ (-b + δ))
    (hηα : -α < η) (hηβ : η < β) (hs : s.re ∈ Ioo a b) :
    ‖mellin f s‖ ≤ Real.exp (-s.im * η) *
      ∫ u, Real.exp (-s.re * u) * ‖F (exp (-↑u + η * I))‖ := by
  set δ := min (s.re - a) (b - s.re) / 2
  have hδ : 0 < δ := by
    have h1 := hs.1
    have h2 := hs.2
    positivity
  have hσa : a + δ < s.re := by
    have hle := min_le_left (s.re - a) (b - s.re)
    dsimp [δ]; nlinarith [hle, hs.1]
  have hσb : s.re < b - δ := by
    have hle := min_le_right (s.re - a) (b - s.re)
    dsimp [δ]; nlinarith [hle, hs.2]
  rw [mellin_eq_integral_argRay_of_margin hα hαπ hβ hβπ hF hfF h0 hinf hηα hηβ hδ hσa hσb]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hInt := integrable_exp_mul_norm_argRay hα hαπ hβ hβπ hF hηα hηβ hδ hσa hσb h0 hinf
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (hInt.const_mul (Real.exp (-s.im * η))) ?_
  filter_upwards with u
  rw [norm_integrand_argRay]

/-- A uniform integrable majorant for `exp(-σ u) ‖F‖` on a compact abscissa interval. GAPS 6.3,
Synopsis 6.3. -/
theorem exists_integral_bound_argRay {F : ℂ → ℂ} {a b α β σ₁ σ₂ η : ℝ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ))
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}]
        fun z => ‖z‖ ^ (-b + δ))
    (hηα : -α < η) (hηβ : η < β) (hσ : Icc σ₁ σ₂ ⊆ Ioo a b) (hle : σ₁ ≤ σ₂) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ σ ∈ Icc σ₁ σ₂,
      Integrable (fun u : ℝ => Real.exp (-σ * u) * ‖F (exp (-↑u + η * I))‖) ∧
        (∫ u, Real.exp (-σ * u) * ‖F (exp (-↑u + η * I))‖) ≤ M := by
  set δ := min (σ₁ - a) (b - σ₂) / 2
  have hδ : 0 < δ := by
    have h1 : a < σ₁ := (hσ (left_mem_Icc.mpr hle)).1
    have h2 : σ₂ < b := (hσ (right_mem_Icc.mpr hle)).2
    positivity
  have hσa1 : a + δ < σ₁ := by
    have hmin := min_le_left (σ₁ - a) (b - σ₂)
    have h1 : a < σ₁ := (hσ (left_mem_Icc.mpr hle)).1
    dsimp [δ]; nlinarith [hmin, h1]
  have hσb2 : σ₂ < b - δ := by
    have hmin := min_le_right (σ₁ - a) (b - σ₂)
    have h2 : σ₂ < b := (hσ (right_mem_Icc.mpr hle)).2
    dsimp [δ]; nlinarith [hmin, h2]
  have hI1 := integrable_exp_mul_norm_argRay hα hαπ hβ hβπ hF hηα hηβ hδ hσa1
    (lt_of_le_of_lt hle hσb2) h0 hinf
  have hI2 := integrable_exp_mul_norm_argRay hα hαπ hβ hβπ hF hηα hηβ hδ
    (lt_of_lt_of_le hσa1 hle) hσb2 h0 hinf
  set φ1 : ℝ → ℝ := fun u => Real.exp (-σ₁ * u) * ‖F (exp (-↑u + η * I))‖
  set φ2 : ℝ → ℝ := fun u => Real.exp (-σ₂ * u) * ‖F (exp (-↑u + η * I))‖
  have hSum : Integrable (φ1 + φ2) := by simpa [φ1, φ2] using hI1.add hI2
  refine ⟨∫ u, (φ1 + φ2) u,
    integral_nonneg fun u => add_nonneg
      (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
      (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)), fun σ hσ' => ?_⟩
  have hInt := integrable_exp_mul_norm_argRay hα hαπ hβ hβπ hF hηα hηβ hδ
    (lt_of_lt_of_le hσa1 hσ'.1) (lt_of_le_of_lt hσ'.2 hσb2) h0 hinf
  refine ⟨hInt, integral_mono hInt hSum fun u => ?_⟩
  calc Real.exp (-σ * u) * ‖F (exp (-↑u + η * I))‖
      ≤ (Real.exp (-σ₁ * u) + Real.exp (-σ₂ * u)) * ‖F (exp (-↑u + η * I))‖ :=
        mul_le_mul_of_nonneg_right (exp_neg_mul_le_add hσ'.1 hσ'.2) (norm_nonneg _)
    _ = (φ1 + φ2) u := by simp [φ1, φ2, add_mul, Pi.add_apply]

/-- On a closed substrip, rotating the Mellin ray to angle `η` gives
`‖𝓜f(σ + iτ)‖ ≤ M e^{-τη}` uniformly. GAPS 6.3, Synopsis 6.3. -/
private theorem exists_norm_mellin_le_exp_argRay {f : ℝ → ℂ} {F : ℂ → ℂ}
    {a b α β σ₁ σ₂ η : ℝ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hfF : ∀ x : ℝ, 0 < x → f x = F x)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ))
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-b + δ))
    (hηα : -α < η) (hηβ : η < β) (hσ : Icc σ₁ σ₂ ⊆ Ioo a b) (hle : σ₁ ≤ σ₂) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ σ ∈ Icc σ₁ σ₂, ∀ τ : ℝ,
      ‖mellin f (σ + τ * I)‖ ≤ M * Real.exp (-τ * η) := by
  obtain ⟨M, hM0, hM⟩ := exists_integral_bound_argRay hα hαπ hβ hβπ hF h0 hinf hηα hηβ hσ hle
  refine ⟨M, hM0, fun σ hσ' τ => ?_⟩
  have hs : ((σ : ℂ) + τ * I).re ∈ Ioo a b := by simpa using hσ hσ'
  have hN := norm_mellin_le_argRay hα hαπ hβ hβπ hF hfF h0 hinf hηα hηβ hs
  have hre : ((σ : ℂ) + τ * I).re = σ := by simp
  have him : ((σ : ℂ) + τ * I).im = τ := by simp
  calc ‖mellin f (↑σ + ↑τ * I)‖
      ≤ Real.exp (-τ * η) * ∫ u, Real.exp (-σ * u) * ‖F (exp (-↑u + η * I))‖ := by
        simpa [hre, him] using hN
    _ ≤ Real.exp (-τ * η) * M := mul_le_mul_of_nonneg_left (hM σ hσ').2 (Real.exp_nonneg _)
    _ = M * Real.exp (-τ * η) := mul_comm _ _

/-- A uniform bound `M e^{-τη}` with `-τη ≤ κτ` eventually along `l` gives `O(e^{κτ})`
uniformly on the substrip. GAPS 6.3, Synopsis 6.3. -/
private theorem isBigO_mellin_of_norm_le_exp {f : ℝ → ℂ} {σ₁ σ₂ η κ M : ℝ} {l : Filter ℝ}
    (hM0 : 0 ≤ M)
    (hM : ∀ σ ∈ Icc σ₁ σ₂, ∀ τ : ℝ, ‖mellin f (σ + τ * I)‖ ≤ M * Real.exp (-τ * η))
    (hl : ∀ᶠ τ in l, -τ * η ≤ κ * τ) :
    (fun p : ℝ × ℝ => mellin f (p.1 + p.2 * I))
      =O[𝓟 (Icc σ₁ σ₂) ×ˢ l] fun p => Real.exp (κ * p.2) := by
  refine IsBigO.of_bound M ?_
  rw [eventually_prod_iff]
  refine ⟨fun σ => σ ∈ Icc σ₁ σ₂, eventually_principal.2 fun _ h => h, _, hl, ?_⟩
  intro σ hσ τ hτ
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact (hM σ hσ τ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hτ) hM0)

/-- Sectorial decay, upper half: let `0 < α, β ≤ π`, let `F` be holomorphic on the sector
`-α < arg z < β` and equal to `f` on `(0, ∞)`, and suppose that on every closed subsector and for
every `δ > 0`, `F(z) = O(|z|^{-a-δ})` as `z → 0` and `F(z) = O(|z|^{-b+δ})` as `z → ∞`. Then for
`ε > 0` and `[σ₁, σ₂] ⊆ (a, b)`, `𝓜f(σ + iτ) = O(e^{-(β-ε)τ})` as `τ → +∞`, uniformly in
`σ ∈ [σ₁, σ₂]`. GAPS 6.3, Synopsis 6.3; PK, Lemma 3.2 and the examples following it, pp. 85–86. -/
theorem isBigO_mellin_of_differentiableOn_sector_atTop {f : ℝ → ℂ} {F : ℂ → ℂ}
    {a b α β σ₁ σ₂ ε : ℝ} (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hfF : ∀ x : ℝ, 0 < x → f x = F x)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ))
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-b + δ))
    (hσ : Icc σ₁ σ₂ ⊆ Ioo a b) (hε : 0 < ε) :
    (fun p : ℝ × ℝ => mellin f (p.1 + p.2 * I))
      =O[𝓟 (Icc σ₁ σ₂) ×ˢ atTop] fun p => Real.exp (-(β - ε) * p.2) := by
  by_cases hle : σ₁ ≤ σ₂
  · obtain ⟨θ, hθε, hθ0, hθβ, _⟩ := exists_angle_Ioo_of_pos hβ hβπ hε
    obtain ⟨M, hM0, hM⟩ := exists_norm_mellin_le_exp_argRay hα hαπ hβ hβπ hF hfF h0 hinf
      ((neg_lt_zero.mpr hα).trans hθ0) hθβ hσ hle
    refine isBigO_mellin_of_norm_le_exp hM0 hM ?_
    filter_upwards [eventually_ge_atTop 0] with τ hτ
    nlinarith
  · rw [Icc_eq_empty hle, principal_empty, bot_prod]
    exact isBigO_bot (fun p : ℝ × ℝ => mellin f (p.1 + p.2 * I))
      (fun p => Real.exp (-(β - ε) * p.2))

/-- Sectorial decay, lower half: under the hypotheses of
`isBigO_mellin_of_differentiableOn_sector_atTop`, `𝓜f(σ + iτ) = O(e^{(α-ε)τ})` as `τ → -∞`,
uniformly in `σ ∈ [σ₁, σ₂]`. GAPS 6.3, Synopsis 6.3; PK, Lemma 3.2, pp. 85–86. -/
theorem isBigO_mellin_of_differentiableOn_sector_atBot {f : ℝ → ℂ} {F : ℂ → ℂ}
    {a b α β σ₁ σ₂ ε : ℝ} (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hfF : ∀ x : ℝ, 0 < x → f x = F x)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ))
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-b + δ))
    (hσ : Icc σ₁ σ₂ ⊆ Ioo a b) (hε : 0 < ε) :
    (fun p : ℝ × ℝ => mellin f (p.1 + p.2 * I))
      =O[𝓟 (Icc σ₁ σ₂) ×ˢ atBot] fun p => Real.exp ((α - ε) * p.2) := by
  by_cases hle : σ₁ ≤ σ₂
  · obtain ⟨θ, hθε, hθ0, hθα, _⟩ := exists_angle_Ioo_of_pos hα hαπ hε
    obtain ⟨M, hM0, hM⟩ := exists_norm_mellin_le_exp_argRay (η := -θ) hα hαπ hβ hβπ hF hfF h0
      hinf (by linarith) (by linarith) hσ hle
    refine isBigO_mellin_of_norm_le_exp hM0 hM ?_
    filter_upwards [eventually_le_atBot 0] with τ hτ
    nlinarith
  · rw [Icc_eq_empty hle, principal_empty, bot_prod]
    exact isBigO_bot (fun p : ℝ × ℝ => mellin f (p.1 + p.2 * I))
      (fun p => Real.exp ((α - ε) * p.2))

end SFIT.Mellin
