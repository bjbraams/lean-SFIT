/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Hankel.DirichletKernel
public import DLMFMathlib.Analysis.Fourier.DirichletJordan
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The local part of Hankel inversion

GAPS entry 10.2; synopsis 10.2. Source: Watson, §14.4 (Hankel's inversion theorem).

For `ρ` near `r₀`, with `𝒥_μ(x) = √x J_μ(x)`, the kernel decomposes as
`ρ D_K(r₀, ρ) = √(ρ/r₀) (W / (2(r₀ - ρ)) - S / (2(r₀ + ρ)))`. By the uniform large-argument
asymptotics (DLMF 10.7.8), `W / (2(r₀ - ρ))` is the Dirichlet kernel
`sin(K(r₀ - ρ)) / (π(r₀ - ρ))` up to an error bounded by `C K^{-1/2} |ρ - r₀|^{-3/4}`; the `S`
term tends to `0` by the Riemann–Lebesgue lemma. The Dirichlet–Jordan theorem of lean-DLMF
(`Real.tendsto_integral_mul_sin_div_of_boundedVariationOn`) then gives the symmetric limit.

## Main results

* `SFIT.Hankel.tendsto_integral_indicator_mul_hankelDirichletKernel`: the local part of the
  Hankel inversion integral tends to `(f(r₀-) + f(r₀+))/2`.
-/

public section

open Complex MeasureTheory Set Filter
open scoped Real Topology

namespace SFIT.Hankel
/-- A function of bounded variation on a nonempty set is bounded there. Helper for GAPS 10.2,
Synopsis 10.2. -/
theorem exists_norm_le_of_boundedVariationOn {f : ℝ → ℂ} {s : Set ℝ} {x₀ : ℝ} (hx₀ : x₀ ∈ s)
    (hf : BoundedVariationOn f s) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ s, ‖f x‖ ≤ M := by
  refine ⟨‖f x₀‖ + (eVariationOn f s).toReal, by positivity, fun x hx => ?_⟩
  have h := hf.dist_le hx hx₀
  rw [dist_eq_norm] at h
  calc ‖f x‖ = ‖(f x - f x₀) + f x₀‖ := by rw [sub_add_cancel]
    _ ≤ ‖f x - f x₀‖ + ‖f x₀‖ := norm_add_le _ _
    _ ≤ ‖f x₀‖ + (eVariationOn f s).toReal := by linarith

/-- `|x|^r` is interval integrable on every interval for `r > -1`. Helper for GAPS 10.2, Synopsis
10.2. -/
theorem intervalIntegrable_abs_rpow {r : ℝ} (hr : -1 < r) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => |x| ^ r) volume a b := by
  have hpos : ∀ c : ℝ, 0 ≤ c → IntervalIntegrable (fun x : ℝ => |x| ^ r) volume 0 c := by
    intro c hc
    refine (intervalIntegral.intervalIntegrable_rpow' hr).congr fun x hx => ?_
    rw [uIoc_of_le hc] at hx
    simp only [abs_of_pos hx.1]
  have hall : ∀ c : ℝ, IntervalIntegrable (fun x : ℝ => |x| ^ r) volume 0 c := by
    intro c
    rcases le_total 0 c with hc | hc
    · exact hpos c hc
    · have h := (hpos (-c) (by linarith))
      rw [IntervalIntegrable.iff_comp_neg] at h
      simpa only [abs_neg, neg_zero, neg_neg] using h
  exact (hall a).symm.trans (hall b)

/-- `|x - r₀|^r` is integrable on every bounded open interval for `r > -1`. Helper for GAPS 10.2,
Synopsis 10.2. -/
theorem integrableOn_abs_sub_rpow {r : ℝ} (hr : -1 < r) (r₀ a b : ℝ) :
    IntegrableOn (fun x : ℝ => |x - r₀| ^ r) (Ioo a b) := by
  rcases le_total a b with hab | hab
  · rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    have h := (intervalIntegrable_abs_rpow hr (a - r₀) (b - r₀)).comp_sub_right r₀
    simpa only [sub_add_cancel] using h
  · rw [Ioo_eq_empty_of_le hab]
    exact integrableOn_empty

/-- Interpolation of two bounds: if `x ≤ C₁ K` and `x ≤ C₂ / (K t)` with `K ≥ 1` and `t > 0`, then
`x ≤ (C₁ + C₂) K^{-1/2} t^{-3/4}`. Helper for GAPS 10.2, Synopsis 10.2. -/
theorem le_mul_rpow_of_le_of_le {x C₁ C₂ K t : ℝ} (hK : 1 ≤ K) (ht : 0 < t) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (h1 : x ≤ C₁ * K) (h2 : x ≤ C₂ / (K * t)) :
    x ≤ (C₁ + C₂) * (K ^ (-(1 / 2) : ℝ) * t ^ (-(3 / 4) : ℝ)) := by
  have hK0 : 0 < K := by linarith
  have hs : 0 < K ^ (-2 : ℝ) := Real.rpow_pos_of_pos hK0 _
  have hP : 0 ≤ K ^ (-(1 / 2) : ℝ) * t ^ (-(3 / 4) : ℝ) := by positivity
  rcases le_or_gt t (K ^ (-2 : ℝ)) with hts | hts
  · have h3 : K ^ (3 / 2 : ℝ) ≤ t ^ (-(3 / 4) : ℝ) := by
      calc K ^ (3 / 2 : ℝ) = (K ^ (-2 : ℝ)) ^ (-(3 / 4) : ℝ) := by
            rw [← Real.rpow_mul hK0.le]; norm_num
        _ ≤ t ^ (-(3 / 4) : ℝ) := Real.rpow_le_rpow_of_nonpos ht hts (by norm_num)
    have h4 : K = K ^ (-(1 / 2) : ℝ) * K ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add hK0]; norm_num
    calc x ≤ C₁ * K := h1
      _ ≤ C₁ * (K ^ (-(1 / 2) : ℝ) * t ^ (-(3 / 4) : ℝ)) := by
          gcongr
          exact h4.trans_le (mul_le_mul_of_nonneg_left h3 (by positivity))
      _ ≤ (C₁ + C₂) * (K ^ (-(1 / 2) : ℝ) * t ^ (-(3 / 4) : ℝ)) := by gcongr; linarith
  · have h3 : t ^ (-(1 / 4) : ℝ) ≤ K ^ (1 / 2 : ℝ) := by
      calc t ^ (-(1 / 4) : ℝ) ≤ (K ^ (-2 : ℝ)) ^ (-(1 / 4) : ℝ) :=
            Real.rpow_le_rpow_of_nonpos hs hts.le (by norm_num)
        _ = K ^ (1 / 2 : ℝ) := by rw [← Real.rpow_mul hK0.le]; norm_num
    have h4 : C₂ / (K * t) = C₂ * (K ^ (-1 : ℝ) * (t ^ (-(1 / 4) : ℝ) * t ^ (-(3 / 4) : ℝ))) := by
      rw [← Real.rpow_add ht, Real.rpow_neg_one]
      norm_num [Real.rpow_neg_one]
      field_simp
    have h5 : K ^ (-1 : ℝ) * K ^ (1 / 2 : ℝ) = K ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_add hK0]; norm_num
    calc x ≤ C₂ / (K * t) := h2
      _ = C₂ * (K ^ (-1 : ℝ) * (t ^ (-(1 / 4) : ℝ) * t ^ (-(3 / 4) : ℝ))) := h4
      _ ≤ C₂ * (K ^ (-1 : ℝ) * (K ^ (1 / 2 : ℝ) * t ^ (-(3 / 4) : ℝ))) := by gcongr
      _ = C₂ * (K ^ (-(1 / 2) : ℝ) * t ^ (-(3 / 4) : ℝ)) := by rw [← h5]; ring
      _ ≤ (C₁ + C₂) * (K ^ (-(1 / 2) : ℝ) * t ^ (-(3 / 4) : ℝ)) := by gcongr; linarith

/-- The function `x ↦ √x J_μ(x)` on `ℝ`, with Mathlib's principal-branch `Complex.besselJ`; for `x ≤
0` it is `0` since `Real.sqrt x = 0`. Bounded on `(0, ∞)` for `re μ ≥ -1/2`. Helper for GAPS 10.2,
Synopsis 10.2. -/
noncomputable def sqrtMulBesselJ (μ : ℂ) (x : ℝ) : ℂ := (Real.sqrt x : ℂ) * besselJ μ (x : ℂ)

local notation "𝒥" => sqrtMulBesselJ

/-- Decomposition of the Hankel–Dirichlet kernel: with `𝒥_μ(x) = √x J_μ(x)` and `ρ ≠ r₀`, `ρ D_K(r₀,
ρ) = √(ρ/r₀) (W / (2(r₀ - ρ)) - S / (2(r₀ + ρ)))` where `W = 𝒥_ν(Kr₀) 𝒥_{ν-1}(Kρ) - 𝒥_{ν-1}(Kr₀)
𝒥_ν(Kρ)` and `S` is the corresponding sum. GAPS 10.2, Synopsis 10.2; DLMF 10.22.5. -/
theorem mul_hankelDirichletKernel_eq_sqrtMulBesselJ {ν : ℂ} (hν : -1 < ν.re) {r₀ K ρ : ℝ}
    (hr₀ : 0 < r₀)
    (hK : 0 < K) (hρ : 0 < ρ) (hne : ρ ≠ r₀) :
    (ρ : ℂ) * hankelDirichletKernel ν r₀ K ρ = (Real.sqrt (ρ / r₀) : ℂ) *
      ((𝒥 ν (K * r₀) * 𝒥 (ν - 1) (K * ρ) - 𝒥 (ν - 1) (K * r₀) * 𝒥 ν (K * ρ)) /
          (2 * ((r₀ : ℂ) - ρ)) -
        (𝒥 ν (K * r₀) * 𝒥 (ν - 1) (K * ρ) + 𝒥 (ν - 1) (K * r₀) * 𝒥 ν (K * ρ)) /
          (2 * ((r₀ : ℂ) + ρ))) := by
  rw [mul_hankelDirichletKernel_eq_sub hν hr₀ hK hρ hne]
  simp only [sqrtMulBesselJ]
  rw [Real.sqrt_mul hK.le r₀, Real.sqrt_div hρ.le r₀]
  push_cast
  generalize besselJ ν (↑K * ↑r₀) = a
  generalize besselJ ν (↑K * ↑ρ) = b
  generalize besselJ (ν - 1) (↑K * ↑r₀) = c
  generalize besselJ (ν - 1) (↑K * ↑ρ) = d
  generalize Real.sqrt (K * ρ) = e
  obtain ⟨p, hp, rfl⟩ : ∃ p : ℝ, 0 < p ∧ ρ = p ^ 2 :=
    ⟨Real.sqrt ρ, Real.sqrt_pos.mpr hρ, (Real.sq_sqrt hρ.le).symm⟩
  obtain ⟨q, hq, rfl⟩ : ∃ q : ℝ, 0 < q ∧ r₀ = q ^ 2 :=
    ⟨Real.sqrt r₀, Real.sqrt_pos.mpr hr₀, (Real.sq_sqrt hr₀.le).symm⟩
  rw [Real.sqrt_sq hp.le, Real.sqrt_sq hq.le]
  push_cast
  have hpq : (q : ℂ) ^ 2 - (p : ℂ) ^ 2 ≠ 0 := by
    rw [← ofReal_pow, ← ofReal_pow, ← ofReal_sub, ofReal_ne_zero, sub_ne_zero]
    intro h; exact hne h.symm
  have hpq' : (q : ℂ) ^ 2 + (p : ℂ) ^ 2 ≠ 0 := by
    rw [← ofReal_pow, ← ofReal_pow, ← ofReal_add, ofReal_ne_zero]; positivity
  have hq0 : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq.ne'
  have hd : ((q : ℂ) ^ 2) ^ 2 - ((p : ℂ) ^ 2) ^ 2 =
      ((q : ℂ) ^ 2 - (p : ℂ) ^ 2) * ((q : ℂ) ^ 2 + (p : ℂ) ^ 2) := by ring
  rw [hd]
  field_simp
  ring


/-- `|sin(K t) / (π t)| ≤ K` for `K ≥ 0`. Helper for GAPS 10.2, Synopsis 10.2. -/
theorem norm_sin_mul_div_le {K t : ℝ} (hK : 0 ≤ K) :
    ‖((Real.sin (K * t) / (π * t) : ℝ) : ℂ)‖ ≤ K := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using hK
  rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, div_le_iff₀ (by positivity)]
  calc |Real.sin (K * t)| ≤ |K * t| := Real.abs_sin_le_abs
    _ = K * |t| := by rw [abs_mul, abs_of_nonneg hK]
    _ ≤ K * (π * |t|) := by
        nlinarith [mul_nonneg (mul_nonneg hK (abs_nonneg t))
          (by linarith [Real.pi_gt_three] : (0 : ℝ) ≤ π - 1)]

/-- For `ν ≥ -1/2` there are constants `A, B, C ≥ 0` and `X ≥ 1` such that for `x ≥ X`, `𝒥_ν(x)` and
`𝒥_{ν-1}(x)` are bounded by `A` and `B` and differ from their cosine asymptotics by at most `C / x`.
GAPS 10.2, Synopsis 10.2; DLMF 10.7.8. -/
theorem exists_sqrtMulBesselJ_bounds {ν : ℝ} (hν : -1 / 2 ≤ ν) :
    ∃ A B C X : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ 1 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      ‖𝒥 ν x‖ ≤ A ∧ ‖𝒥 ((ν : ℂ) - 1) x‖ ≤ B ∧
      ‖𝒥 ν x - (Real.sqrt (2 / π) : ℂ) * Real.cos (x - (ν * π / 2 + π / 4))‖ ≤ C / x ∧
      ‖𝒥 ((ν : ℂ) - 1) x -
        (Real.sqrt (2 / π) : ℂ) * Real.cos (x - ((ν - 1) * π / 2 + π / 4))‖ ≤ C / x := by
  have hνre : -1 / 2 ≤ (ν : ℂ).re := by rw [ofReal_re]; exact hν
  obtain ⟨A, hA, hU⟩ := exists_sqrt_mul_norm_besselJ_le hνre
  obtain ⟨B, hB, hV⟩ := exists_sqrt_mul_norm_besselJ_sub_one_le hνre
  obtain ⟨C₁, X₁, hX₁, h₁⟩ := exists_norm_sqrt_mul_besselJ_sub_cos_le ν
  obtain ⟨C₂, X₂, hX₂, h₂⟩ := exists_norm_sqrt_mul_besselJ_sub_cos_le (ν - 1)
  have hC₁ : 0 ≤ C₁ := by
    have := (norm_nonneg _).trans (h₁ X₁ le_rfl)
    exact (div_nonneg_iff.mp this).elim (fun h => h.1) fun h => absurd h.2 (not_le.mpr hX₁)
  have hC₂ : 0 ≤ C₂ := by
    have := (norm_nonneg _).trans (h₂ X₂ le_rfl)
    exact (div_nonneg_iff.mp this).elim (fun h => h.1) fun h => absurd h.2 (not_le.mpr hX₂)
  refine ⟨A, 2 * B, max C₁ C₂, max (max X₁ X₂) 1, hA, by positivity, le_max_of_le_left hC₁,
    le_max_right _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hxX₁ : X₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxX₂ : X₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have e : ((ν - 1 : ℝ) : ℂ) = (ν : ℂ) - 1 := by push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sqrtMulBesselJ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact hU x hx0
  · rw [sqrtMulBesselJ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine (hV x hx0).trans ?_
    have : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1
    nlinarith
  · exact (h₁ x hxX₁).trans (div_le_div_of_nonneg_right (le_max_left _ _) hx0.le)
  · have h := h₂ x hxX₂
    rw [e] at h
    exact h.trans (div_le_div_of_nonneg_right (le_max_right _ _) hx0.le)

/-- Trigonometric identity for the leading asymptotic terms of the Bessel cross product:
`(2/π)(cos(a - φ) cos(b - φ + π/2) - cos(a - φ + π/2) cos(b - φ)) = (2/π) sin(a - b)` with `a = K
r₀`, `b = K ρ`, `φ = νπ/2 + π/4`. Helper for GAPS 10.2, Synopsis 10.2. -/
theorem cos_mul_cos_sub_cos_mul_cos (ν K r₀ ρ : ℝ) :
    Real.sqrt (2 / π) * Real.cos (K * r₀ - (ν * π / 2 + π / 4)) *
        (Real.sqrt (2 / π) * Real.cos (K * ρ - ((ν - 1) * π / 2 + π / 4))) -
      Real.sqrt (2 / π) * Real.cos (K * r₀ - ((ν - 1) * π / 2 + π / 4)) *
        (Real.sqrt (2 / π) * Real.cos (K * ρ - (ν * π / 2 + π / 4))) =
      2 / π * Real.sin (K * (r₀ - ρ)) := by
  have hc : Real.sqrt (2 / π) * Real.sqrt (2 / π) = 2 / π :=
    Real.mul_self_sqrt (by positivity)
  have e1 : K * ρ - ((ν - 1) * π / 2 + π / 4) = (K * ρ - (ν * π / 2 + π / 4)) + π / 2 := by
    ring
  have e2 : K * r₀ - ((ν - 1) * π / 2 + π / 4) = (K * r₀ - (ν * π / 2 + π / 4)) + π / 2 := by
    ring
  have e3 : K * (r₀ - ρ) = (K * r₀ - (ν * π / 2 + π / 4)) - (K * ρ - (ν * π / 2 + π / 4)) := by
    ring
  have key : ∀ c X Y : ℝ, c * Real.cos X * (c * Real.cos (Y + π / 2)) -
      c * Real.cos (X + π / 2) * (c * Real.cos Y) = c * c * Real.sin (X - Y) := by
    intro c X Y
    rw [Real.cos_add_pi_div_two, Real.cos_add_pi_div_two, Real.sin_sub]
    ring
  rw [e1, e2, e3, key, hc]


/-- `|√(2/π) cos x| ≤ 1`. Helper for GAPS 10.2, Synopsis 10.2. -/
theorem norm_sqrt_two_div_pi_mul_cos_le (x : ℝ) :
    ‖(Real.sqrt (2 / π) : ℂ) * Real.cos x‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_eq_abs]
  have h1 : Real.sqrt (2 / π) ≤ 1 :=
    Real.sqrt_le_one.mpr ((div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three]))
  calc Real.sqrt (2 / π) * |Real.cos x| ≤ 1 * 1 :=
        mul_le_mul h1 (Real.abs_cos_le_one x) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Perturbation bound for a cross product `U₀ V₁ - V₀ U₁` against `u₀ v₁ - v₀ u₁`. Helper for GAPS
10.2, Synopsis 10.2. -/
theorem norm_mul_sub_mul_sub_le {u₀ v₀ u₁ v₁ U₀ V₀ U₁ V₁ : ℂ} {A B ε₀ ε₁ : ℝ}
    (hu₀ : ‖u₀‖ ≤ 1) (hv₀ : ‖v₀‖ ≤ 1) (hU₁ : ‖U₁‖ ≤ A) (hV₁ : ‖V₁‖ ≤ B)
    (hα₀ : ‖U₀ - u₀‖ ≤ ε₀) (hβ₀ : ‖V₀ - v₀‖ ≤ ε₀) (hα₁ : ‖U₁ - u₁‖ ≤ ε₁)
    (hβ₁ : ‖V₁ - v₁‖ ≤ ε₁) :
    ‖U₀ * V₁ - V₀ * U₁ - (u₀ * v₁ - v₀ * u₁)‖ ≤ ε₀ * B + ε₁ + ε₀ * A + ε₁ := by
  have e : U₀ * V₁ - V₀ * U₁ - (u₀ * v₁ - v₀ * u₁) =
      (U₀ - u₀) * V₁ + u₀ * (V₁ - v₁) - (V₀ - v₀) * U₁ - v₀ * (U₁ - u₁) := by ring
  have hε₀ : 0 ≤ ε₀ := (norm_nonneg _).trans hα₀
  rw [e]
  have n1 := norm_sub_le ((U₀ - u₀) * V₁ + u₀ * (V₁ - v₁) - (V₀ - v₀) * U₁) (v₀ * (U₁ - u₁))
  have n2 := norm_sub_le ((U₀ - u₀) * V₁ + u₀ * (V₁ - v₁)) ((V₀ - v₀) * U₁)
  have n3 := norm_add_le ((U₀ - u₀) * V₁) (u₀ * (V₁ - v₁))
  have t1 : ‖(U₀ - u₀) * V₁‖ ≤ ε₀ * B := by
    rw [norm_mul]; exact mul_le_mul hα₀ hV₁ (norm_nonneg _) hε₀
  have t2 : ‖u₀ * (V₁ - v₁)‖ ≤ ε₁ := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hu₀).trans hβ₁
  have t3 : ‖(V₀ - v₀) * U₁‖ ≤ ε₀ * A := by
    rw [norm_mul]; exact mul_le_mul hβ₀ hU₁ (norm_nonneg _) hε₀
  have t4 : ‖v₀ * (U₁ - u₁)‖ ≤ ε₁ := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hv₀).trans hα₁
  linarith

/-- Uniform asymptotics of the Bessel cross product: for `ν ≥ -1/2` and `a > 0`, `|𝒥_ν(Kr₀)
𝒥_{ν-1}(Kρ) - 𝒥_{ν-1}(Kr₀) 𝒥_ν(Kρ) - (2/π) sin(K(r₀ - ρ))| ≤ C / K` for `r₀, ρ ≥ a` and `K ≥ K₀`.
GAPS 10.2, Synopsis 10.2; DLMF 10.7.8. -/
theorem exists_norm_wronskian_sub_sin_le {ν : ℝ} (hν : -1 / 2 ≤ ν) {a : ℝ} (ha : 0 < a) :
    ∃ C K₀ : ℝ, 0 ≤ C ∧ 0 < K₀ ∧ ∀ K : ℝ, K₀ ≤ K → ∀ r₀ ρ : ℝ, a ≤ r₀ → a ≤ ρ →
      ‖𝒥 ν (K * r₀) * 𝒥 ((ν : ℂ) - 1) (K * ρ) - 𝒥 ((ν : ℂ) - 1) (K * r₀) * 𝒥 ν (K * ρ) -
        ((2 / π * Real.sin (K * (r₀ - ρ)) : ℝ) : ℂ)‖ ≤ C / K := by
  obtain ⟨A, B, C, X, hA, hB, hC, hX, h⟩ := exists_sqrtMulBesselJ_bounds hν
  refine ⟨(C * B + C + C * A + C) / a, X / a, by positivity, by positivity,
    fun K hK r₀ ρ hr₀ hρ => ?_⟩
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hKa : X ≤ K * a := by rwa [div_le_iff₀ ha] at hK
  have hx₀ : X ≤ K * r₀ := hKa.trans (mul_le_mul_of_nonneg_left hr₀ hK0.le)
  have hx₁ : X ≤ K * ρ := hKa.trans (mul_le_mul_of_nonneg_left hρ hK0.le)
  obtain ⟨-, -, hα₀, hβ₀⟩ := h (K * r₀) hx₀
  obtain ⟨hU₁, hV₁, hα₁, hβ₁⟩ := h (K * ρ) hx₁
  have ht := cos_mul_cos_sub_cos_mul_cos ν K r₀ ρ
  have ht' : ((2 / π * Real.sin (K * (r₀ - ρ)) : ℝ) : ℂ) =
      (Real.sqrt (2 / π) : ℂ) * Real.cos (K * r₀ - (ν * π / 2 + π / 4)) *
        ((Real.sqrt (2 / π) : ℂ) * Real.cos (K * ρ - ((ν - 1) * π / 2 + π / 4))) -
      (Real.sqrt (2 / π) : ℂ) * Real.cos (K * r₀ - ((ν - 1) * π / 2 + π / 4)) *
        ((Real.sqrt (2 / π) : ℂ) * Real.cos (K * ρ - (ν * π / 2 + π / 4))) := by
    rw [← ht]; push_cast; ring
  have hε₀ : C / (K * r₀) ≤ C / (K * a) := div_le_div_of_nonneg_left hC (by positivity)
    (by gcongr)
  have hε₁ : C / (K * ρ) ≤ C / (K * a) := div_le_div_of_nonneg_left hC (by positivity)
    (by gcongr)
  rw [ht']
  refine (norm_mul_sub_mul_sub_le (norm_sqrt_two_div_pi_mul_cos_le _)
    (norm_sqrt_two_div_pi_mul_cos_le _) hU₁ hV₁ (hα₀.trans hε₀) (hβ₀.trans hε₀)
    (hα₁.trans hε₁) (hβ₁.trans hε₁)).trans (le_of_eq ?_)
  field_simp


/-- The crude kernel bound transferred to `ρ D_K(r₀, ρ) / √(ρ/r₀)`. Helper for GAPS 10.2, Synopsis
10.2. -/
theorem norm_mul_hankelDirichletKernel_div_le {ν : ℂ} {AD r₀ K ρ : ℝ} (hr₀ : 0 < r₀)
    (hρ : 0 < ρ)
    (hD : Real.sqrt r₀ * Real.sqrt ρ * ‖hankelDirichletKernel ν r₀ K ρ‖ ≤ AD * K) :
    ‖(ρ : ℂ) * hankelDirichletKernel ν r₀ K ρ / (Real.sqrt (ρ / r₀) : ℂ)‖ ≤ AD * K := by
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hρ.le,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_div hρ.le]
  generalize ‖hankelDirichletKernel ν r₀ K ρ‖ = n at hD ⊢
  have hsr := Real.sqrt_pos.mpr hr₀
  have hsρ := Real.sqrt_pos.mpr hρ
  have hρs : Real.sqrt ρ * Real.sqrt ρ = ρ := Real.mul_self_sqrt hρ.le
  calc ρ * n / (Real.sqrt ρ / Real.sqrt r₀) = Real.sqrt r₀ * Real.sqrt ρ * n := by
        rw [div_eq_iff (by positivity), mul_div_assoc', eq_div_iff hsr.ne']
        linear_combination (-(n * Real.sqrt r₀)) * hρs
    _ ≤ AD * K := hD

/-- Near `r₀`, the difference between `W / (2(r₀ - ρ))` and the Dirichlet kernel `sin(K(r₀ - ρ)) /
(π(r₀ - ρ))` is `O(K)` uniformly in `ρ`. GAPS 10.2, Synopsis 10.2. -/
theorem exists_norm_wronskian_div_sub_sin_div_le_mul {ν : ℝ} (hν : -1 / 2 ≤ ν) {r₀ δ : ℝ}
    (hr₀ : 0 < r₀)
    (hδ : 0 < δ) (hδr : δ < r₀) :
    ∃ C K₀ : ℝ, 0 ≤ C ∧ 0 < K₀ ∧ ∀ K : ℝ, K₀ ≤ K → ∀ ρ ∈ Ioo (r₀ - δ) (r₀ + δ), ρ ≠ r₀ →
      ‖(𝒥 ν (K * r₀) * 𝒥 ((ν : ℂ) - 1) (K * ρ) -
          𝒥 ((ν : ℂ) - 1) (K * r₀) * 𝒥 ν (K * ρ)) / (2 * ((r₀ : ℂ) - ρ)) -
        ((Real.sin (K * (r₀ - ρ)) / (π * (r₀ - ρ)) : ℝ) : ℂ)‖ ≤ C * K := by
  obtain ⟨AD, hAD, hD⟩ := norm_hankelDirichletKernel_le (ν := ν) (by rw [ofReal_re]; exact hν)
  obtain ⟨A, B, C, X, hA, hB, -, hX, h⟩ := exists_sqrtMulBesselJ_bounds hν
  have ha : 0 < r₀ - δ := by linarith
  refine ⟨AD + A * B / r₀ + 1, max 1 (X / (r₀ - δ)), by positivity, by positivity,
    fun K hK ρ hρ hne => ?_⟩
  have hK1 : 1 ≤ K := le_trans (le_max_left _ _) hK
  have hK0 : 0 < K := by linarith
  have hKa : X ≤ K * (r₀ - δ) := by
    have := le_trans (le_max_right _ _) hK; rwa [div_le_iff₀ ha] at this
  have hρ0 : 0 < ρ := by linarith [hρ.1]
  obtain ⟨hU₀, hV₀, -, -⟩ := h (K * r₀) (hKa.trans (by nlinarith))
  obtain ⟨hU₁, hV₁, -, -⟩ := h (K * ρ) (hKa.trans (by nlinarith [hρ.1]))
  have hid :=
    mul_hankelDirichletKernel_eq_sqrtMulBesselJ (ν := ν) (by rw [ofReal_re]; linarith) hr₀ hK0
    hρ0 hne
  have hs : (Real.sqrt (ρ / r₀) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos hρ0 hr₀)).ne'
  set W := 𝒥 ν (K * r₀) * 𝒥 ((ν : ℂ) - 1) (K * ρ) - 𝒥 ((ν : ℂ) - 1) (K * r₀) * 𝒥 ν (K * ρ)
  set S := (𝒥 ν (K * r₀) * 𝒥 ((ν : ℂ) - 1) (K * ρ) +
    𝒥 ((ν : ℂ) - 1) (K * r₀) * 𝒥 ν (K * ρ)) / (2 * ((r₀ : ℂ) + ρ)) with hSdef
  have hW : W / (2 * ((r₀ : ℂ) - ρ)) =
      (ρ : ℂ) * hankelDirichletKernel ν r₀ K ρ / (Real.sqrt (ρ / r₀) : ℂ) + S := by
    rw [hid, mul_div_cancel_left₀ _ hs]; ring
  have b1 := norm_mul_hankelDirichletKernel_div_le hr₀ hρ0 (hD r₀ K ρ hr₀ hK0.le hρ0)
  have b2 : ‖S‖ ≤ A * B / r₀ := by
    have hn : ‖(2 : ℂ) * ((r₀ : ℂ) + ρ)‖ = 2 * (r₀ + ρ) := by
      rw [← ofReal_add, ← ofReal_ofNat, ← ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [hSdef, norm_div, hn, div_le_div_iff₀ (by positivity) hr₀]
    have := norm_add_le (𝒥 ν (K * r₀) * 𝒥 ((ν : ℂ) - 1) (K * ρ))
      (𝒥 ((ν : ℂ) - 1) (K * r₀) * 𝒥 ν (K * ρ))
    rw [norm_mul, norm_mul] at this
    have h1 : ‖𝒥 ν (K * r₀)‖ * ‖𝒥 ((ν : ℂ) - 1) (K * ρ)‖ ≤ A * B :=
      mul_le_mul hU₀ hV₁ (norm_nonneg _) hA
    have h2 : ‖𝒥 ((ν : ℂ) - 1) (K * r₀)‖ * ‖𝒥 ν (K * ρ)‖ ≤ B * A :=
      mul_le_mul hV₀ hU₁ (norm_nonneg _) hB
    nlinarith [mul_nonneg hA hB]
  have b3 := norm_sin_mul_div_le (t := r₀ - ρ) hK0.le
  rw [hW]
  calc ‖(ρ : ℂ) * hankelDirichletKernel ν r₀ K ρ / (Real.sqrt (ρ / r₀) : ℂ) + S -
        ((Real.sin (K * (r₀ - ρ)) / (π * (r₀ - ρ)) : ℝ) : ℂ)‖
      ≤ AD * K + A * B / r₀ + K :=
        (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2)) b3)
    _ ≤ (AD + A * B / r₀ + 1) * K := by
        have : A * B / r₀ ≤ A * B / r₀ * K := le_mul_of_one_le_right (by positivity) hK1
        nlinarith


/-- Near `r₀`, the difference between `W / (2(r₀ - ρ))` and the Dirichlet kernel `sin(K(r₀ - ρ)) /
(π(r₀ - ρ))` is at most `C K^{-1/2} |ρ - r₀|^{-3/4}` for `K ≥ K₀`; the majorant is integrable in `ρ`
and tends to `0`. GAPS 10.2, Synopsis 10.2; DLMF 10.7.8. -/
theorem exists_norm_wronskian_div_sub_sin_div_le_rpow {ν : ℝ} (hν : -1 / 2 ≤ ν) {r₀ δ : ℝ}
    (hr₀ : 0 < r₀)
    (hδ : 0 < δ) (hδr : δ < r₀) :
    ∃ C K₀ : ℝ, 0 ≤ C ∧ 0 < K₀ ∧ ∀ K : ℝ, K₀ ≤ K → ∀ ρ ∈ Ioo (r₀ - δ) (r₀ + δ), ρ ≠ r₀ →
      ‖(𝒥 ν (K * r₀) * 𝒥 ((ν : ℂ) - 1) (K * ρ) -
          𝒥 ((ν : ℂ) - 1) (K * r₀) * 𝒥 ν (K * ρ)) / (2 * ((r₀ : ℂ) - ρ)) -
        ((Real.sin (K * (r₀ - ρ)) / (π * (r₀ - ρ)) : ℝ) : ℂ)‖ ≤
          C * (K ^ (-(1 / 2) : ℝ) * |ρ - r₀| ^ (-(3 / 4) : ℝ)) := by
  obtain ⟨C₁, K₁, hC₁, hK₁, h₁⟩ := exists_norm_wronskian_div_sub_sin_div_le_mul hν hr₀ hδ hδr
  obtain ⟨C₂, K₂, hC₂, hK₂, h₂⟩ := exists_norm_wronskian_sub_sin_le hν (a := r₀ - δ)
    (by linarith)
  refine ⟨C₁ + C₂, max (max K₁ K₂) 1, by positivity, by positivity, fun K hK ρ hρ hne => ?_⟩
  have hK1 : 1 ≤ K := le_trans (le_max_right _ _) hK
  have hKK₁ : K₁ ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
  have hKK₂ : K₂ ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
  have hK0 : 0 < K := by linarith
  have ht : 0 < |ρ - r₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
  refine le_mul_rpow_of_le_of_le hK1 ht hC₁ hC₂ (h₁ K hKK₁ ρ hρ hne) ?_
  have hE := h₂ K hKK₂ r₀ ρ (by linarith) hρ.1.le
  have hr : (r₀ : ℂ) - ρ ≠ 0 := sub_ne_zero.mpr (ofReal_injective.ne (Ne.symm hne))
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  set W := 𝒥 ν (K * r₀) * 𝒥 ((ν : ℂ) - 1) (K * ρ) - 𝒥 ((ν : ℂ) - 1) (K * r₀) * 𝒥 ν (K * ρ)
  have e : W / (2 * ((r₀ : ℂ) - ρ)) - ((Real.sin (K * (r₀ - ρ)) / (π * (r₀ - ρ)) : ℝ) : ℂ) =
      (W - ((2 / π * Real.sin (K * (r₀ - ρ)) : ℝ) : ℂ)) / (2 * ((r₀ : ℂ) - ρ)) := by
    push_cast
    field_simp
  have hn : ‖(2 : ℂ) * ((r₀ : ℂ) - ρ)‖ = 2 * |ρ - r₀| := by
    rw [← ofReal_sub, ← ofReal_ofNat, ← ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_two, abs_sub_comm]
  rw [e, norm_div, hn, div_le_div_iff₀ (by positivity) (by positivity)]
  calc ‖W - ((2 / π * Real.sin (K * (r₀ - ρ)) : ℝ) : ℂ)‖ * (K * |ρ - r₀|)
      ≤ C₂ / K * (K * |ρ - r₀|) := by gcongr
    _ ≤ C₂ * (2 * |ρ - r₀|) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hK0]
        nlinarith [mul_nonneg hC₂ ht.le, mul_nonneg (mul_nonneg hC₂ ht.le) hK0.le]


/-- The cut-off function `𝟙_{(r₀-δ, r₀+δ)} f(ρ) √(ρ/r₀)` is bounded when `f` has bounded variation
on `[r₀ - δ, r₀ + δ]`. Helper for GAPS 10.2, Synopsis 10.2. -/
theorem exists_norm_indicator_mul_sqrt_le {f : ℝ → ℂ} {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ)
    (hδr : δ < r₀) (hbv : BoundedVariationOn f (Icc (r₀ - δ) (r₀ + δ))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ρ : ℝ,
      ‖(Ioo (r₀ - δ) (r₀ + δ)).indicator f ρ * (Real.sqrt (ρ / r₀) : ℂ)‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_le_of_boundedVariationOn
    (⟨by linarith, by linarith⟩ : r₀ ∈ Icc (r₀ - δ) (r₀ + δ)) hbv
  refine ⟨M * 2, by positivity, fun ρ => ?_⟩
  by_cases hρ : ρ ∈ Ioo (r₀ - δ) (r₀ + δ)
  · rw [indicator_of_mem hρ, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul (hM ρ (Ioo_subset_Icc_self hρ)) ?_ (Real.sqrt_nonneg _) hM0
    rw [Real.sqrt_le_left zero_le_two, div_le_iff₀ hr₀]
    linarith [hρ.2]
  · rw [indicator_of_notMem hρ, zero_mul, norm_zero]
    positivity

/-- The cut-off function `𝟙_{(r₀-δ, r₀+δ)} f(ρ) √(ρ/r₀)` has bounded variation on `[r₀ - δ/2, r₀ +
δ/2]`. Helper for GAPS 10.2, Synopsis 10.2. -/
theorem boundedVariationOn_indicator_mul_sqrt {f : ℝ → ℂ} {r₀ δ : ℝ} (hr₀ : 0 < r₀)
    (hδ : 0 < δ) (hδr : δ < r₀) (hbv : BoundedVariationOn f (Icc (r₀ - δ) (r₀ + δ))) :
    BoundedVariationOn (fun ρ => (Ioo (r₀ - δ) (r₀ + δ)).indicator f ρ *
      (Real.sqrt (ρ / r₀) : ℂ)) (Icc (r₀ - δ / 2) (r₀ + δ / 2)) := by
  have hsub : Icc (r₀ - δ / 2) (r₀ + δ / 2) ⊆ Ioo (r₀ - δ) (r₀ + δ) := fun ρ hρ =>
    ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  have hwbv : BoundedVariationOn (fun ρ : ℝ => (Real.sqrt (ρ / r₀) : ℂ))
      (Icc (r₀ - δ / 2) (r₀ + δ / 2)) := by
    refine Complex.isometry_ofReal.lipschitzWith.comp_boundedVariationOn
      (MonotoneOn.boundedVariationOn (C := 2) (fun x _ y _ hxy => Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_right hxy hr₀.le)) fun ρ hρ => ?_)
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left zero_le_two, div_le_iff₀ hr₀]
    linarith [hρ.2]
  have hprod := hwbv.smul (hbv.mono (Icc_subset_Icc (by linarith) (by linarith)))
  have heq : eVariationOn (fun ρ => (Ioo (r₀ - δ) (r₀ + δ)).indicator f ρ *
      (Real.sqrt (ρ / r₀) : ℂ)) (Icc (r₀ - δ / 2) (r₀ + δ / 2)) = eVariationOn
      ((fun ρ : ℝ => (Real.sqrt (ρ / r₀) : ℂ)) • f) (Icc (r₀ - δ / 2) (r₀ + δ / 2)) :=
    eVariationOn.eq_of_eqOn fun ρ hρ => by
      simp only [indicator_of_mem (hsub hρ), smul_eq_mul, Pi.mul_apply, mul_comm]
  rw [BoundedVariationOn, heq]
  exact hprod

/-- Dirichlet–Jordan step: for `f` of bounded variation on `[r₀ - δ, r₀ + δ]` with one-sided limits
`f(r₀±)`, the cut-off `𝟙 f(ρ) √(ρ/r₀)` is integrable and its Dirichlet integral against `sin(K(r₀ -
ρ)) / (π(r₀ - ρ))` tends to `(f(r₀-) + f(r₀+))/2`. GAPS 10.2, Synopsis 10.2. -/
theorem tendsto_integral_indicator_mul_sin_div {f : ℝ → ℂ} {r₀ δ : ℝ} (hr₀ : 0 < r₀)
    (hδ : 0 < δ) (hδr : δ < r₀) (hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hbv : BoundedVariationOn f (Icc (r₀ - δ) (r₀ + δ))) {fm fp : ℂ}
    (hm : Tendsto f (𝓝[<] r₀) (𝓝 fm)) (hp : Tendsto f (𝓝[>] r₀) (𝓝 fp)) :
    Integrable (fun ρ => (Ioo (r₀ - δ) (r₀ + δ)).indicator f ρ * (Real.sqrt (ρ / r₀) : ℂ)) ∧
    Tendsto (fun K : ℝ => ∫ ρ in Ioi 0, (Ioo (r₀ - δ) (r₀ + δ)).indicator f ρ *
      (Real.sqrt (ρ / r₀) : ℂ) * ((Real.sin (K * (r₀ - ρ)) / (π * (r₀ - ρ)) : ℝ) : ℂ))
      atTop (𝓝 ((fm + fp) / 2)) := by
  set I := Ioo (r₀ - δ) (r₀ + δ) with hIdef
  set h : ℝ → ℂ := fun ρ => I.indicator f ρ * (Real.sqrt (ρ / r₀) : ℂ) with hhdef
  obtain ⟨M, hM0, hM⟩ := exists_norm_indicator_mul_sqrt_le hr₀ hδ hδr hbv
  have hI0 : I ⊆ Ioi 0 := fun ρ hρ => mem_Ioi.mpr (by linarith [hρ.1])
  have hzero : ∀ ρ, ρ ∉ I → h ρ = 0 := fun ρ hρ => by
    simp only [hhdef, indicator_of_notMem hρ, zero_mul]
  have hw : Measurable fun ρ : ℝ => (Real.sqrt (ρ / r₀) : ℂ) :=
    Complex.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp (by fun_prop))
  have hhm : AEStronglyMeasurable h volume :=
    ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr (hfm.mono_set hI0)).mul
      hw.aestronglyMeasurable
  have hint : Integrable h := by
    refine ((integrableOn_const (C := M) (by simp)).integrable_indicator
      (measurableSet_Ioo (a := r₀ - δ) (b := r₀ + δ))).mono' hhm
      (Eventually.of_forall fun ρ => ?_)
    by_cases hρ : ρ ∈ I
    · rw [indicator_of_mem hρ]; exact hM ρ
    · rw [indicator_of_notMem hρ, hzero ρ hρ, norm_zero]
  refine ⟨hint, ?_⟩
  have hbvh : BoundedVariationOn h (Icc (r₀ - δ / 2) (r₀ + δ / 2)) :=
    boundedVariationOn_indicator_mul_sqrt hr₀ hδ hδr hbv
  have hw1 : Tendsto (fun ρ : ℝ => (Real.sqrt (ρ / r₀) : ℂ)) (𝓝 r₀) (𝓝 1) := by
    have hc : Continuous fun ρ : ℝ => (Real.sqrt (ρ / r₀) : ℂ) := by fun_prop
    simpa [div_self hr₀.ne'] using hc.tendsto r₀
  have hIn : I ∈ 𝓝 r₀ := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  have hlim : ∀ {l : Filter ℝ} {L : ℂ}, l ≤ 𝓝 r₀ → Tendsto f l (𝓝 L) → Tendsto h l (𝓝 L) := by
    intro l L hl hL
    have := hL.mul (hw1.mono_left hl)
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [hl hIn] with ρ hρ
    simp only [hhdef, indicator_of_mem hρ]
  have hDJ := Real.tendsto_integral_mul_sin_div_of_boundedVariationOn hint (half_pos hδ) hbvh
    (hlim nhdsWithin_le_nhds hp) (hlim nhdsWithin_le_nhds hm)
  rw [add_comm fm fp]
  refine hDJ.congr fun K => ?_
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ρ hρ => ?_).symm
  rw [hzero ρ fun h' => hρ (hI0 h'), zero_mul]


/-- For `ν ≥ -1/2` and `G ∈ L¹(0, ∞)` vanishing on `(0, a)`, the integral of `G` against `𝒥_ν(Kr₀)
𝒥_{ν-1}(Kρ) + 𝒥_{ν-1}(Kr₀) 𝒥_ν(Kρ)` exists for `K ≥ 1` and tends to `0`. GAPS 10.2, Synopsis 10.2.
-/
theorem tendsto_integral_mul_sqrtMulBesselJ_add {ν : ℝ} (hν : -1 / 2 ≤ ν) {G : ℝ → ℂ} {a r₀ : ℝ}
    (ha : 0 < a) (hr₀ : 0 < r₀) (hG : IntegrableOn G (Ioi 0))
    (hsupp : ∀ ρ : ℝ, 0 < ρ → ρ < a → G ρ = 0) :
    (∀ K : ℝ, 1 ≤ K → IntegrableOn (fun ρ => G ρ * (𝒥 ν (K * r₀) * 𝒥 ((ν : ℂ) - 1) (K * ρ) +
      𝒥 ((ν : ℂ) - 1) (K * r₀) * 𝒥 ν (K * ρ))) (Ioi 0)) ∧
    Tendsto (fun K : ℝ => ∫ ρ in Ioi 0, G ρ * (𝒥 ν (K * r₀) * 𝒥 ((ν : ℂ) - 1) (K * ρ) +
      𝒥 ((ν : ℂ) - 1) (K * r₀) * 𝒥 ν (K * ρ))) atTop (𝓝 0) := by
  obtain ⟨hi₁, hT₁⟩ := tendsto_integral_mul_sqrt_mul_besselJ_sub_one hν hG (hG.mul_const a⁻¹)
    fun ρ hρ => by
      rcases lt_or_ge ρ a with hρa | hρa
      · rw [hsupp ρ hρ hρa, norm_zero]; positivity
      · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
        calc ‖G ρ‖ = 1 * ‖G ρ‖ := (one_mul _).symm
          _ ≤ ρ * a⁻¹ * ‖G ρ‖ := by
              gcongr
              rw [← div_eq_mul_inv, le_div_iff₀ ha, one_mul]; exact hρa
          _ = ρ * (‖G ρ‖ * a⁻¹) := by ring
  obtain ⟨hi₂, hT₂⟩ := tendsto_integral_mul_sqrt_mul_besselJ hν hG
  replace hi₁ : ∀ K : ℝ, 1 ≤ K →
      IntegrableOn (fun ρ => G ρ * 𝒥 ((ν : ℂ) - 1) (K * ρ)) (Ioi 0) := hi₁
  replace hi₂ : ∀ K : ℝ, 0 < K → IntegrableOn (fun ρ => G ρ * 𝒥 ν (K * ρ)) (Ioi 0) := hi₂
  replace hT₁ : Tendsto (fun K : ℝ => ∫ ρ in Ioi 0, G ρ * 𝒥 ((ν : ℂ) - 1) (K * ρ))
      atTop (𝓝 0) := hT₁
  replace hT₂ : Tendsto (fun K : ℝ => ∫ ρ in Ioi 0, G ρ * 𝒥 ν (K * ρ)) atTop (𝓝 0) := hT₂
  obtain ⟨A, B, C, X, hA, hB, -, -, h⟩ := exists_sqrtMulBesselJ_bounds hν
  have hi : ∀ K : ℝ, 1 ≤ K → IntegrableOn (fun ρ => G ρ * (𝒥 ν (K * r₀) *
      𝒥 ((ν : ℂ) - 1) (K * ρ) + 𝒥 ((ν : ℂ) - 1) (K * r₀) * 𝒥 ν (K * ρ))) (Ioi 0) :=
    fun K hK => (((hi₁ K hK).const_mul (𝒥 ν (K * r₀))).add
      ((hi₂ K (by linarith)).const_mul (𝒥 ((ν : ℂ) - 1) (K * r₀)))).congr
      (Eventually.of_forall fun ρ => by simp only [Pi.add_apply]; ring)
  refine ⟨hi, squeeze_zero_norm' (a := fun K =>
    A * ‖∫ ρ in Ioi 0, G ρ * 𝒥 ((ν : ℂ) - 1) (K * ρ)‖ +
      B * ‖∫ ρ in Ioi 0, G ρ * 𝒥 ν (K * ρ)‖) ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (X / r₀)] with K hK1 hKX
    obtain ⟨hU, hV, -, -⟩ := h (K * r₀) (by rwa [div_le_iff₀ hr₀] at hKX)
    have e : ∫ ρ in Ioi 0, G ρ * (𝒥 ν (K * r₀) * 𝒥 ((ν : ℂ) - 1) (K * ρ) +
        𝒥 ((ν : ℂ) - 1) (K * r₀) * 𝒥 ν (K * ρ)) =
        𝒥 ν (K * r₀) * (∫ ρ in Ioi 0, G ρ * 𝒥 ((ν : ℂ) - 1) (K * ρ)) +
        𝒥 ((ν : ℂ) - 1) (K * r₀) * ∫ ρ in Ioi 0, G ρ * 𝒥 ν (K * ρ) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add
        ((hi₁ K hK1).const_mul _) ((hi₂ K (by linarith)).const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
      ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right hU (norm_nonneg _)
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right hV (norm_nonneg _)
  · have := (hT₁.norm.const_mul A).add (hT₂.norm.const_mul B)
    simpa only [norm_zero, mul_zero, add_zero] using this


/-- Pointwise bound on the local remainder: the integrand `𝟙 f ρ D_K` minus its Dirichlet and sum
parts is at most `M C K^{-1/2} 𝟙 |ρ - r₀|^{-3/4}`. Helper for GAPS 10.2, Synopsis 10.2. -/
theorem norm_indicator_mul_hankelDirichletKernel_sub_le {ν : ℝ} (hν : -1 / 2 ≤ ν) {f : ℝ → ℂ}
    {r₀ δ C K M ρ : ℝ}
    (hr₀ : 0 < r₀) (hK : 0 < K)
    (hM : ∀ ρ : ℝ, ‖(Ioo (r₀ - δ) (r₀ + δ)).indicator f ρ * (Real.sqrt (ρ / r₀) : ℂ)‖ ≤ M)
    (hErr : ∀ ρ ∈ Ioo (r₀ - δ) (r₀ + δ), ρ ≠ r₀ →
      ‖(𝒥 ν (K * r₀) * 𝒥 ((ν : ℂ) - 1) (K * ρ) -
          𝒥 ((ν : ℂ) - 1) (K * r₀) * 𝒥 ν (K * ρ)) / (2 * ((r₀ : ℂ) - ρ)) -
        ((Real.sin (K * (r₀ - ρ)) / (π * (r₀ - ρ)) : ℝ) : ℂ)‖ ≤
          C * (K ^ (-(1 / 2) : ℝ) * |ρ - r₀| ^ (-(3 / 4) : ℝ)))
    (hρ : 0 < ρ) (hne : ρ ≠ r₀) :
    ‖(Ioo (r₀ - δ) (r₀ + δ)).indicator f ρ * ρ * hankelDirichletKernel ν r₀ K ρ -
        (Ioo (r₀ - δ) (r₀ + δ)).indicator f ρ * (Real.sqrt (ρ / r₀) : ℂ) *
          ((Real.sin (K * (r₀ - ρ)) / (π * (r₀ - ρ)) : ℝ) : ℂ) +
        (Ioo (r₀ - δ) (r₀ + δ)).indicator f ρ * (Real.sqrt (ρ / r₀) : ℂ) /
          (2 * ((r₀ : ℂ) + ρ)) * (𝒥 ν (K * r₀) * 𝒥 ((ν : ℂ) - 1) (K * ρ) +
            𝒥 ((ν : ℂ) - 1) (K * r₀) * 𝒥 ν (K * ρ))‖ ≤
      M * C * K ^ (-(1 / 2) : ℝ) *
        (Ioo (r₀ - δ) (r₀ + δ)).indicator (fun ρ => |ρ - r₀| ^ (-(3 / 4) : ℝ)) ρ := by
  by_cases hI : ρ ∈ Ioo (r₀ - δ) (r₀ + δ)
  · have hid :=
      mul_hankelDirichletKernel_eq_sqrtMulBesselJ (ν := ν) (by rw [ofReal_re]; linarith) hr₀ hK hρ
      hne
    have e : (Ioo (r₀ - δ) (r₀ + δ)).indicator f ρ * ρ * hankelDirichletKernel ν r₀ K ρ -
        (Ioo (r₀ - δ) (r₀ + δ)).indicator f ρ * (Real.sqrt (ρ / r₀) : ℂ) *
          ((Real.sin (K * (r₀ - ρ)) / (π * (r₀ - ρ)) : ℝ) : ℂ) +
        (Ioo (r₀ - δ) (r₀ + δ)).indicator f ρ * (Real.sqrt (ρ / r₀) : ℂ) /
          (2 * ((r₀ : ℂ) + ρ)) * (𝒥 ν (K * r₀) * 𝒥 ((ν : ℂ) - 1) (K * ρ) +
            𝒥 ((ν : ℂ) - 1) (K * r₀) * 𝒥 ν (K * ρ)) =
        ((Ioo (r₀ - δ) (r₀ + δ)).indicator f ρ * (Real.sqrt (ρ / r₀) : ℂ)) *
          ((𝒥 ν (K * r₀) * 𝒥 ((ν : ℂ) - 1) (K * ρ) -
            𝒥 ((ν : ℂ) - 1) (K * r₀) * 𝒥 ν (K * ρ)) / (2 * ((r₀ : ℂ) - ρ)) -
          ((Real.sin (K * (r₀ - ρ)) / (π * (r₀ - ρ)) : ℝ) : ℂ)) := by
      rw [mul_assoc ((Ioo (r₀ - δ) (r₀ + δ)).indicator f ρ), hid]
      ring
    rw [e, norm_mul, indicator_of_mem hI (fun ρ => |ρ - r₀| ^ (-(3 / 4) : ℝ)),
      mul_assoc (M * C)]
    rw [mul_assoc M C]
    exact mul_le_mul (by simpa only [indicator_of_mem hI] using hM ρ) (hErr ρ hI hne)
      (norm_nonneg _) ((norm_nonneg _).trans (hM ρ))
  · simp only [indicator_of_notMem hI, zero_mul, sub_zero, zero_div, add_zero, norm_zero,
      mul_zero, le_refl]


/-- Integrability of `𝟙 f(ρ) √(ρ/r₀) / (2(r₀ + ρ))` on `(0, ∞)`. Helper for GAPS 10.2, Synopsis
10.2. -/
theorem integrableOn_indicator_mul_sqrt_div {f : ℝ → ℂ} {r₀ δ : ℝ} (hr₀ : 0 < r₀)
    (hint : Integrable (fun ρ => (Ioo (r₀ - δ) (r₀ + δ)).indicator f ρ *
      (Real.sqrt (ρ / r₀) : ℂ))) :
    IntegrableOn (fun ρ => (Ioo (r₀ - δ) (r₀ + δ)).indicator f ρ * (Real.sqrt (ρ / r₀) : ℂ) /
      (2 * ((r₀ : ℂ) + ρ))) (Ioi 0) := by
  have h1 : IntegrableOn (fun ρ => (Ioo (r₀ - δ) (r₀ + δ)).indicator f ρ *
      (Real.sqrt (ρ / r₀) : ℂ) * (2 * ((r₀ : ℂ) + ρ))⁻¹) (Ioi 0) := by
    refine (hint.integrableOn (s := Ioi 0)).mul_bdd (c := (2 * r₀)⁻¹)
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    have hρ0 : (0 : ℝ) < ρ := hρ
    rw [norm_inv, ← ofReal_add, ← ofReal_ofNat, ← ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (by linarith)
  simpa only [div_eq_mul_inv] using h1

/-- The integral of the local remainder tends to `0` as `K → ∞`, given the bound `C K^{-1/2} |ρ -
r₀|^{-3/4}` on the kernel error. GAPS 10.2, Synopsis 10.2. -/
theorem tendsto_integral_indicator_mul_hankelDirichletKernel_sub {ν : ℝ} (hν : -1 / 2 ≤ ν)
    {f : ℝ → ℂ} {r₀ δ C K₀ M : ℝ}
    (hr₀ : 0 < r₀)
    (hM : ∀ ρ : ℝ, ‖(Ioo (r₀ - δ) (r₀ + δ)).indicator f ρ * (Real.sqrt (ρ / r₀) : ℂ)‖ ≤ M)
    (hK₀ : 0 < K₀)
    (hE : ∀ K : ℝ, K₀ ≤ K → ∀ ρ ∈ Ioo (r₀ - δ) (r₀ + δ), ρ ≠ r₀ →
      ‖(𝒥 ν (K * r₀) * 𝒥 ((ν : ℂ) - 1) (K * ρ) -
          𝒥 ((ν : ℂ) - 1) (K * r₀) * 𝒥 ν (K * ρ)) / (2 * ((r₀ : ℂ) - ρ)) -
        ((Real.sin (K * (r₀ - ρ)) / (π * (r₀ - ρ)) : ℝ) : ℂ)‖ ≤
          C * (K ^ (-(1 / 2) : ℝ) * |ρ - r₀| ^ (-(3 / 4) : ℝ)))
    (hB : IntegrableOn ((Ioo (r₀ - δ) (r₀ + δ)).indicator fun ρ => |ρ - r₀| ^ (-(3 / 4) : ℝ))
      (Ioi 0)) :
    Tendsto (fun K : ℝ => ∫ ρ in Ioi 0,
      ((Ioo (r₀ - δ) (r₀ + δ)).indicator f ρ * ρ * hankelDirichletKernel ν r₀ K ρ -
        (Ioo (r₀ - δ) (r₀ + δ)).indicator f ρ * (Real.sqrt (ρ / r₀) : ℂ) *
          ((Real.sin (K * (r₀ - ρ)) / (π * (r₀ - ρ)) : ℝ) : ℂ) +
        (Ioo (r₀ - δ) (r₀ + δ)).indicator f ρ * (Real.sqrt (ρ / r₀) : ℂ) /
          (2 * ((r₀ : ℂ) + ρ)) * (𝒥 ν (K * r₀) * 𝒥 ((ν : ℂ) - 1) (K * ρ) +
            𝒥 ((ν : ℂ) - 1) (K * r₀) * 𝒥 ν (K * ρ)))) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun K : ℝ => M * C * K ^ (-(1 / 2) : ℝ) *
    ∫ ρ in Ioi 0, (Ioo (r₀ - δ) (r₀ + δ)).indicator (fun ρ => |ρ - r₀| ^ (-(3 / 4) : ℝ)) ρ)
    ?_ ?_
  · filter_upwards [eventually_ge_atTop K₀] with K hK
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hB.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae (volume.ae_ne r₀)] with ρ hρ hne
    exact norm_indicator_mul_hankelDirichletKernel_sub_le hν hr₀ (by linarith) hM (hE K hK) hρ hne
  · have := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
      (M * C)).mul_const
      (∫ ρ in Ioi 0, (Ioo (r₀ - δ) (r₀ + δ)).indicator (fun ρ => |ρ - r₀| ^ (-(3 / 4) : ℝ)) ρ)
    simpa only [mul_zero, zero_mul] using this

/-- **Local part of Hankel inversion**: for `ν ≥ -1/2`, `√r f ∈ L¹(0, ∞)`, `0 < δ < r₀` and `f` of
bounded variation on `[r₀ - δ, r₀ + δ]` with one-sided limits `f(r₀±)`, `∫₀^∞ 𝟙_{(r₀-δ, r₀+δ)} f(ρ)
ρ D_K(r₀, ρ) dρ → (f(r₀-) + f(r₀+))/2`. GAPS 10.2, Synopsis 10.2; Watson §14.4. -/
theorem tendsto_integral_indicator_mul_hankelDirichletKernel {ν : ℝ} (hν : -1 / 2 ≤ ν)
    {f : ℝ → ℂ} (hf : IntegrableOn (fun r => Real.sqrt r * f r) (Ioi 0)) {r₀ δ : ℝ}
    (hr₀ : 0 < r₀) (hδ : 0 < δ) (hδr : δ < r₀)
    (hbv : BoundedVariationOn f (Icc (r₀ - δ) (r₀ + δ))) {fm fp : ℂ}
    (hm : Tendsto f (𝓝[<] r₀) (𝓝 fm)) (hp : Tendsto f (𝓝[>] r₀) (𝓝 fp)) :
    Tendsto (fun K => ∫ ρ in Ioi 0, (Ioo (r₀ - δ) (r₀ + δ)).indicator f ρ * ρ *
      hankelDirichletKernel ν r₀ K ρ) atTop (𝓝 ((fm + fp) / 2)) := by
  obtain ⟨hint, hDJ⟩ := tendsto_integral_indicator_mul_sin_div hr₀ hδ hδr
    (aestronglyMeasurable_of_integrableOn_sqrt_mul hf) hbv hm hp
  obtain ⟨M, hM0, hM⟩ := exists_norm_indicator_mul_sqrt_le hr₀ hδ hδr hbv
  obtain ⟨hSi, hST⟩ := tendsto_integral_mul_sqrtMulBesselJ_add hν (by linarith : 0 < r₀ - δ) hr₀
    (integrableOn_indicator_mul_sqrt_div hr₀ hint) fun ρ _ hρ => by
      rw [indicator_of_notMem (fun h : ρ ∈ Ioo (r₀ - δ) (r₀ + δ) =>
        absurd h.1 (not_lt.mpr hρ.le)), zero_mul, zero_div]
  obtain ⟨C, K₀, -, hK₀, hE⟩ := exists_norm_wronskian_div_sub_sin_div_le_rpow hν hr₀ hδ hδr
  have hB : IntegrableOn ((Ioo (r₀ - δ) (r₀ + δ)).indicator fun ρ => |ρ - r₀| ^ (-(3 / 4) : ℝ))
      (Ioi 0) :=
    ((integrableOn_abs_sub_rpow (by norm_num) r₀ _ _).integrable_indicator
      measurableSet_Ioo).integrableOn
  have hR := tendsto_integral_indicator_mul_hankelDirichletKernel_sub hν hr₀ hM hK₀ hE hB
  have hsum := (hDJ.sub hST).add hR
  rw [sub_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hfl : IntegrableOn (fun r => (Real.sqrt r : ℂ) * (Ioo (r₀ - δ) (r₀ + δ)).indicator f r)
      (Ioi 0) := by
    refine (hf.indicator (measurableSet_Ioo (a := r₀ - δ) (b := r₀ + δ))).congr_fun
      (fun r _ => ?_) measurableSet_Ioi
    simp only [indicator_mul_right]
  have hA := integrableOn_mul_hankelDirichletKernel (ν := ν) (by rw [ofReal_re]; exact hν) hfl
    hr₀ (by linarith : (0 : ℝ) ≤ K)
  have hP : IntegrableOn (fun ρ => (Ioo (r₀ - δ) (r₀ + δ)).indicator f ρ *
      (Real.sqrt (ρ / r₀) : ℂ) * ((Real.sin (K * (r₀ - ρ)) / (π * (r₀ - ρ)) : ℝ) : ℂ)) (Ioi 0) :=
    hint.integrableOn.mul_bdd (c := K) (Measurable.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun ρ => norm_sin_mul_div_le (by linarith))
  have hQ := hSi K hK
  have hPQ : IntegrableOn (fun ρ => (Ioo (r₀ - δ) (r₀ + δ)).indicator f ρ *
      (Real.sqrt (ρ / r₀) : ℂ) * ((Real.sin (K * (r₀ - ρ)) / (π * (r₀ - ρ)) : ℝ) : ℂ) -
      (Ioo (r₀ - δ) (r₀ + δ)).indicator f ρ * (Real.sqrt (ρ / r₀) : ℂ) /
        (2 * ((r₀ : ℂ) + ρ)) * (𝒥 ν (K * r₀) * 𝒥 ((ν : ℂ) - 1) (K * ρ) +
          𝒥 ((ν : ℂ) - 1) (K * r₀) * 𝒥 ν (K * ρ))) (Ioi 0) := hP.sub hQ
  have hRi : IntegrableOn (fun ρ =>
      (Ioo (r₀ - δ) (r₀ + δ)).indicator f ρ * ρ * hankelDirichletKernel ν r₀ K ρ -
        (Ioo (r₀ - δ) (r₀ + δ)).indicator f ρ * (Real.sqrt (ρ / r₀) : ℂ) *
          ((Real.sin (K * (r₀ - ρ)) / (π * (r₀ - ρ)) : ℝ) : ℂ) +
        (Ioo (r₀ - δ) (r₀ + δ)).indicator f ρ * (Real.sqrt (ρ / r₀) : ℂ) /
          (2 * ((r₀ : ℂ) + ρ)) * (𝒥 ν (K * r₀) * 𝒥 ((ν : ℂ) - 1) (K * ρ) +
            𝒥 ((ν : ℂ) - 1) (K * r₀) * 𝒥 ν (K * ρ))) (Ioi 0) := (hA.sub hP).add hQ
  rw [← integral_sub hP hQ, ← integral_add hPQ hRi]
  refine integral_congr_ae (Eventually.of_forall fun ρ => ?_)
  ring


end SFIT.Hankel
