/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Weinstein.Operational
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# Stability of `𝒮_*` under the Weinstein operator and decay of the transform

Notation as in `SFIT.Weinstein.Basic.Kernel`: `x = (x', x_d) ∈ E × ℝ`, `μ_α = weinsteinMeasure E α`,
`Δ_α = weinsteinOperator α`, `𝓕_α = weinsteinTransform α` and `∂_d` the derivative in `x_d`.

## Main results

* `SFIT.Weinstein.exists_schwartz_mul_snd_eq_lineDerivOp`: for a Schwartz function `F` even in
  `x_d`, `∂_d F / x_d` agrees with a Schwartz function that is again even in `x_d`.
* `SFIT.Weinstein.weinsteinOperator_mem_weinsteinSchwartz`: `Δ_α` maps `𝒮_*` into itself.
* `SFIT.Weinstein.weinsteinTransform_iterate_weinsteinOperator`:
  `𝓕_α (Δ_α^k φ) = (-‖ξ‖²)^k 𝓕_α φ` for `φ ∈ 𝒮_*`.
* `SFIT.Weinstein.exists_norm_weinsteinTransform_le_decay`: for `φ ∈ 𝒮_*`, `𝓕_α φ` decays faster
  than any power of `1 + ‖ξ'‖` times any power of `1 + |ξ_d|`.
* `SFIT.Weinstein.iteratedFDeriv_intervalIntegral`: iterated derivatives commute with a parametric
  interval integral of a smooth function.

The quotient is `∂_d F (x) / x_d = ∫_0^1 ∂_d² F (x', t x_d) dt`. Differentiation under the
integral bounds its derivatives by those of `∂_d² F`, which gives decay in `x'`; on `|x_d| > 1/2`
the Leibniz rule for `x_d⁻¹ ∂_d F` gives decay in `x_d`. Iterating the operational rule
(`SFIT.Weinstein.weinsteinTransform_weinsteinOperator`) then bounds `(1 + ‖ξ‖²)^k |𝓕_α φ (ξ)|`.

GAPS entries 16.6 and 16.9; Synopsis 16.6 and 16.9.
-/

public section

open MeasureTheory Set Filter Complex
open scoped RealInnerProductSpace Topology SchwartzMap ContDiff

noncomputable section

namespace SFIT.Weinstein

open LineDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For `|y| > 1/2`, the `i`-th derivative of `y ↦ y⁻¹` has norm at most `i! 2^{i+1}`. GAPS entry
16.6; Synopsis 16.6. -/
theorem norm_iteratedFDeriv_inv_le {i : ℕ} {y : ℝ} (hy : 1 / 2 < |y|) :
    ‖iteratedFDeriv ℝ i (fun y : ℝ ↦ y⁻¹) y‖ ≤ i.factorial * 2 ^ (i + 1) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, iter_deriv_inv,
    norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_natCast,
    norm_zpow, Real.norm_eq_abs]
  gcongr
  have h0 : 0 < |y| := by linarith
  rw [show (-1 - (i : ℤ)) = -((i + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
    ← inv_pow]
  exact pow_le_pow_left₀ (by positivity) (by rw [inv_le_comm₀ h0 two_pos]; linarith) _

/-- On the open set `{1/2 < |x_d|}` the `i`-th derivative of `x ↦ x_d⁻¹` has norm at most
`i! 2^{i+1}`. GAPS entry 16.6; Synopsis 16.6. -/
theorem norm_iteratedFDerivWithin_inv_snd_le {i : ℕ} {x : E × ℝ} (hx : 1 / 2 < |x.2|) :
    ‖iteratedFDerivWithin ℝ i (fun x : E × ℝ ↦ (x.2)⁻¹) {x | 1 / 2 < |x.2|} x‖ ≤
      i.factorial * 2 ^ (i + 1) := by
  have hV : IsOpen {y : ℝ | 1 / 2 < |y|} := isOpen_lt continuous_const continuous_abs
  have hsm : ContDiffOn ℝ ∞ (fun y : ℝ ↦ y⁻¹) {y : ℝ | 1 / 2 < |y|} :=
    (contDiffOn_inv (𝕜 := ℝ)).mono fun y (hy : 1 / 2 < |y|) ↦ by
      simp only [mem_compl_iff, mem_singleton_iff]
      intro h; rw [h, abs_zero] at hy; linarith
  have h := ContinuousLinearMap.iteratedFDerivWithin_comp_right (ContinuousLinearMap.snd ℝ E ℝ)
    hsm hV.uniqueDiffOn (hV.preimage continuous_snd).uniqueDiffOn (x := x) hx
    (i := i) (by exact_mod_cast le_top)
  have hfun : ((fun y : ℝ ↦ y⁻¹) ∘ ContinuousLinearMap.snd ℝ E ℝ) = fun x ↦ (x.2)⁻¹ := rfl
  rw [hfun] at h
  rw [show {x : E × ℝ | 1 / 2 < |x.2|} = (ContinuousLinearMap.snd ℝ E ℝ) ⁻¹'
    {y : ℝ | 1 / 2 < |y|} from rfl, h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [ContinuousLinearMap.coe_snd']
  rw [iteratedFDerivWithin_of_isOpen i hV hx]
  calc _ ≤ ‖iteratedFDeriv ℝ i (fun y : ℝ ↦ y⁻¹) x.2‖ * 1 := by
        gcongr
        rw [Finset.prod_const]
        exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ E ℝ)
    _ ≤ _ := by rw [mul_one]; exact norm_iteratedFDeriv_inv_le hx

section Generic
variable {H F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace F]
omit [CompleteSpace F] in
/-- For a smooth `f : H × ℝ → F`, the iterated derivative of the slice `y ↦ f (y, t)` at `x` is
jointly smooth in `(x, t)`. GAPS entry 16.6; Synopsis 16.6. -/
theorem contDiff_iteratedFDeriv_slice {f : H × ℝ → F} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : H × ℝ ↦ iteratedFDeriv ℝ n (fun y ↦ f (y, p.2)) p.1) := by
  have key (p : H × ℝ) : iteratedFDeriv ℝ n (fun y ↦ f (y, p.2)) p.1 =
      (iteratedFDeriv ℝ n f p).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inl ℝ H ℝ) := by
    have h1 : (fun y ↦ f (y, p.2)) =
        (fun z ↦ f (z + ((0 : H), p.2))) ∘ ContinuousLinearMap.inl ℝ H ℝ := by
      funext y; simp
    have hs : ContDiff ℝ ∞ (fun z : H × ℝ ↦ f (z + ((0 : H), p.2))) :=
      hf.comp (contDiff_id.add contDiff_const)
    rw [h1, ContinuousLinearMap.iteratedFDeriv_comp_right _ hs _ (by exact_mod_cast le_top),
      iteratedFDeriv_comp_add_right]
    simp
  rw [funext key]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL (F := F)
    (fun _ : Fin n ↦ ContinuousLinearMap.inl ℝ H ℝ)).contDiff.comp
    (hf.iteratedFDeriv_right (m := ∞) (by simp))

/-- Differentiation under a parametric interval integral: for a smooth `f : H × ℝ → F`, the `n`-th
derivative of `x ↦ ∫_a^b f (x, t) dt` is `∫_a^b` of the `n`-th derivatives of the slices. GAPS entry
16.6; Synopsis 16.6. -/
theorem iteratedFDeriv_intervalIntegral {f : H × ℝ → F} (hf : ContDiff ℝ ∞ f) (a b : ℝ)
    (n : ℕ) : iteratedFDeriv ℝ n (fun x ↦ ∫ t in a..b, f (x, t)) =
      fun x ↦ ∫ t in a..b, iteratedFDeriv ℝ n (fun y ↦ f (y, t)) x := by
  induction n with
  | zero =>
    funext x
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ H F).symm.toLinearIsometry.intervalIntegral_comp_comm
      _).symm
  | succ n ih =>
    funext x
    have hd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (a := a) (b := b)
      (f := fun x t ↦ iteratedFDeriv ℝ n (fun y ↦ f (y, t)) x) (x₀ := x) Filter.univ_mem
      ((contDiff_iteratedFDeriv_slice hf n).of_le (by simp)).contDiffOn
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih, hd.fderiv]
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    exact (LinearIsometry.intervalIntegral_comp_comm (𝕜 := ℝ)
      (E := H →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ H) F)
      (F := ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) ↦ H) F)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ H)
      F).symm.toLinearIsometry _).symm
end Generic

omit [InnerProductSpace ℝ E] in
/-- A Schwartz function `G` satisfies `(1 + ‖z‖)^k ‖D^n G (z)‖ ≤ B` for some `B`. GAPS entry 16.6;
Synopsis 16.6. -/
theorem exists_one_add_norm_pow_mul_norm_iteratedFDeriv_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (G : 𝓢(V, ℂ)) (k n : ℕ) :
    ∃ B, ∀ z, (1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ n G z‖ ≤ B :=
  ⟨_, SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, n)) le_rfl le_rfl G⟩

/-- The linear map `(x', x_d) ↦ (x', t x_d)`. GAPS entry 16.6; Synopsis 16.6. -/
@[expose]
def scaleSnd (t : ℝ) : E × ℝ →L[ℝ] E × ℝ :=
  (ContinuousLinearMap.fst ℝ E ℝ).prod (t • ContinuousLinearMap.snd ℝ E ℝ)

/-- The defining formula of `scaleSnd`. GAPS entry 16.6; Synopsis 16.6. -/
theorem scaleSnd_apply (t : ℝ) (x : E × ℝ) : scaleSnd t x = (x.1, t * x.2) := rfl

/-- For `|t| ≤ 1` the map `(x', x_d) ↦ (x', t x_d)` has norm at most `1`. GAPS entry 16.6;
Synopsis 16.6. -/
theorem norm_scaleSnd_le {t : ℝ} (ht : |t| ≤ 1) : ‖(scaleSnd t : E × ℝ →L[ℝ] E × ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [scaleSnd_apply, one_mul, Prod.norm_def, Prod.norm_def, norm_mul, Real.norm_eq_abs t]
  exact max_le_max le_rfl (mul_le_of_le_one_left (norm_nonneg _) ht)

/-- `‖x'‖ ≤ ‖(x', t x_d)‖`. GAPS entry 16.6; Synopsis 16.6. -/
theorem norm_fst_le_norm_scaleSnd (t : ℝ) (x : E × ℝ) : ‖x.1‖ ≤ ‖scaleSnd t x‖ :=
  norm_fst_le (scaleSnd t x)

/-- Decay in `x'`: for a Schwartz function `G`, `x ↦ ∫_0^1 G (x', t x_d) dt` satisfies
`(1 + ‖x'‖)^k ‖D^n (·) (x)‖ ≤ B`. GAPS entry 16.6; Synopsis 16.6. -/
theorem exists_one_add_norm_fst_pow_mul_iteratedFDeriv_le (G : 𝓢(E × ℝ, ℂ)) (k n : ℕ) :
    ∃ B, ∀ x : E × ℝ, (1 + ‖x.1‖) ^ k *
      ‖iteratedFDeriv ℝ n (fun x : E × ℝ ↦ ∫ t in (0 : ℝ)..1, G (x.1, t * x.2)) x‖ ≤ B := by
  obtain ⟨B, hB⟩ := exists_one_add_norm_pow_mul_norm_iteratedFDeriv_le G k n
  refine ⟨B, fun x ↦ ?_⟩
  have hsm : ContDiff ℝ ∞ (fun p : (E × ℝ) × ℝ ↦ G (p.1.1, p.2 * p.1.2)) :=
    (G.smooth ⊤).comp (by fun_prop)
  rw [iteratedFDeriv_intervalIntegral hsm]
  have hpos : 0 < (1 + ‖x.1‖) ^ k := by positivity
  rw [← le_div_iff₀' hpos]
  dsimp only
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B / (1 + ‖x.1‖) ^ k)
    fun t ht ↦ ?_).trans_eq (by simp)
  obtain ⟨ht0, ht1⟩ : 0 < t ∧ t ≤ 1 := by simpa using ht
  have hcomp : (fun y : E × ℝ ↦ G (y.1, t * y.2)) = G ∘ scaleSnd t := rfl
  rw [hcomp, ContinuousLinearMap.iteratedFDeriv_comp_right _ (G.smooth ⊤) _
    (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, le_div_iff₀' hpos]
  have hM : ‖(scaleSnd t : E × ℝ →L[ℝ] E × ℝ)‖ ^ Fintype.card (Fin n) ≤ 1 :=
    pow_le_one₀ (ContinuousLinearMap.opNorm_nonneg _)
      (norm_scaleSnd_le (by rw [abs_of_pos ht0]; exact ht1))
  calc (1 + ‖x.1‖) ^ k * (‖iteratedFDeriv ℝ n G (scaleSnd t x)‖ *
        ‖(scaleSnd t : E × ℝ →L[ℝ] E × ℝ)‖ ^ Fintype.card (Fin n))
      ≤ (1 + ‖scaleSnd t x‖) ^ k * (‖iteratedFDeriv ℝ n G (scaleSnd t x)‖ * 1) := by
        gcongr
        exact norm_fst_le_norm_scaleSnd t x
    _ ≤ B := by rw [mul_one]; exact hB _

/-- If `F (x', -x_d) = c F (x)` then `∂_d F (x', -x_d) = -c ∂_d F (x)`: the derivative in `x_d`
exchanges even and odd functions. GAPS entry 16.6; Synopsis 16.6. -/
theorem lineDerivOp_snd_neg_snd {F : 𝓢(E × ℝ, ℂ)} {c : ℂ} (hF : ∀ x, F (x.1, -x.2) = c * F x)
    (x : E × ℝ) : (∂_{((0 : E), (1 : ℝ))} F) (x.1, -x.2) = -c * (∂_{((0 : E), (1 : ℝ))} F) x := by
  have h1 := (hasDerivAt_schwartz_snd F x.1 (-x.2)).scomp x.2 (hasDerivAt_neg x.2)
  have hfun : ((fun s ↦ F (x.1, s)) ∘ fun s : ℝ ↦ -s) = fun s ↦ c * F (x.1, s) :=
    funext fun s ↦ hF (x.1, s)
  rw [hfun] at h1
  have h2 := (hasDerivAt_schwartz_snd F x.1 x.2).const_mul c
  have := h1.unique h2
  rw [neg_one_smul] at this
  linear_combination -this

/-- For a Schwartz function `F` even in `x_d`, `x_d ∫_0^1 ∂_d² F (x', t x_d) dt = ∂_d F (x)`, by
the fundamental theorem of calculus and `∂_d F (x', 0) = 0`. GAPS entry 16.6; Synopsis 16.6. -/
theorem mul_integral_lineDerivOp_snd {F : 𝓢(E × ℝ, ℂ)} (hF : ∀ x, F (x.1, -x.2) = F x)
    (x : E × ℝ) : (x.2 : ℂ) * ∫ t in (0 : ℝ)..1,
      (∂_{((0 : E), (1 : ℝ))} (∂_{((0 : E), (1 : ℝ))} F)) (x.1, t * x.2) =
      (∂_{((0 : E), (1 : ℝ))} F) x := by
  have h0 : (∂_{((0 : E), (1 : ℝ))} F) (x.1, 0) = 0 := lineDerivOp_snd_eq_zero_of_even hF x.1
  rcases eq_or_ne x.2 0 with hx | hx
  · rw [hx, ofReal_zero, zero_mul, ← h0, ← hx]
  have hcont : Continuous fun s ↦ (∂_{((0 : E), (1 : ℝ))} (∂_{((0 : E), (1 : ℝ))} F)) (x.1, s) :=
    (SchwartzMap.continuous _).comp (by fun_prop)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_schwartz_snd (∂_{((0 : E), (1 : ℝ))} F) x.1 s)
    (hcont.intervalIntegrable 0 x.2)
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun s ↦ (∂_{((0 : E), (1 : ℝ))} (∂_{((0 : E), (1 : ℝ))} F)) (x.1, s)) hx (a := 0) (b := 1)
  simp only [mul_zero, mul_one] at hsub
  simp only [mul_comm _ x.2]
  rw [hsub, hftc, h0, sub_zero, Complex.real_smul, ← mul_assoc, ← ofReal_mul,
    mul_inv_cancel₀ hx, ofReal_one, one_mul]

/-- Decay away from `x_d = 0`: on `|x_d| > 1/2` the averaged second derivative equals
`x_d⁻¹ ∂_d F`, and the Leibniz rule bounds `(1 + ‖x‖)^k` times its `n`-th derivative. GAPS entry
16.6; Synopsis 16.6. -/
theorem exists_one_add_norm_pow_mul_iteratedFDeriv_le_of_half_lt {F : 𝓢(E × ℝ, ℂ)}
    (hF : ∀ x, F (x.1, -x.2) = F x) (k n : ℕ) :
    ∃ C, ∀ x : E × ℝ, 1 / 2 < |x.2| → (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ n
      (fun x : E × ℝ ↦ ∫ t in (0 : ℝ)..1,
        (∂_{((0 : E), (1 : ℝ))} (∂_{((0 : E), (1 : ℝ))} F)) (x.1, t * x.2)) x‖ ≤ C := by
  set f := ∂_{((0 : E), (1 : ℝ))} F
  choose B hB using fun j ↦ exists_one_add_norm_pow_mul_norm_iteratedFDeriv_le f k j
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (i.factorial * 2 ^ (i + 1)) *
    B (n - i), fun x hx ↦ ?_⟩
  set U := {x : E × ℝ | 1 / 2 < |x.2|}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_abs.comp continuous_snd)
  have hne : ∀ y ∈ U, y.2 ≠ 0 := fun y (hy : 1 / 2 < |y.2|) h ↦ by
    rw [h, abs_zero] at hy; linarith
  have heq : EqOn (fun y : E × ℝ ↦ ∫ t in (0 : ℝ)..1,
      (∂_{((0 : E), (1 : ℝ))} (∂_{((0 : E), (1 : ℝ))} F)) (y.1, t * y.2))
      (fun y ↦ (y.2)⁻¹ • f y) U := fun y hy ↦ by
    simp only [f, ← mul_integral_lineDerivOp_snd hF y, Complex.real_smul, ← mul_assoc,
      ← ofReal_mul, inv_mul_cancel₀ (hne y hy), ofReal_one, one_mul]
  rw [← iteratedFDerivWithin_of_isOpen n hU hx, iteratedFDerivWithin_congr heq hx]
  have hinv : ContDiffOn ℝ ∞ (fun y : E × ℝ ↦ (y.2)⁻¹) U := contDiffOn_snd.inv hne
  have hle := norm_iteratedFDerivWithin_smul_le hinv (f.smooth ⊤).contDiffOn hU.uniqueDiffOn
    hx (n := n) (by exact_mod_cast le_top)
  refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [iteratedFDerivWithin_of_isOpen (n - i) hU hx]
  have h1 := norm_iteratedFDerivWithin_inv_snd_le (i := i) hx
  have h2 := hB (n - i) x
  calc (1 + ‖x‖) ^ k * ((n.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (fun y : E × ℝ ↦ (y.2)⁻¹)
        U x‖ * ‖iteratedFDeriv ℝ (n - i) f x‖)
      = (n.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (fun y : E × ℝ ↦ (y.2)⁻¹) U x‖ *
        ((1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ (n - i) f x‖) := by ring
    _ ≤ _ := by gcongr

/-- For a Schwartz function `F` on `E × ℝ` even in `x_d` there is a Schwartz function `Q`, again
even in `x_d`, with `x_d Q (x) = ∂_d F (x)`; namely `Q (x) = ∫_0^1 ∂_d² F (x', t x_d) dt`. GAPS
entry 16.6; Synopsis 16.6. -/
theorem exists_schwartz_mul_snd_eq_lineDerivOp {F : 𝓢(E × ℝ, ℂ)}
    (hF : ∀ x, F (x.1, -x.2) = F x) :
    ∃ Q : 𝓢(E × ℝ, ℂ), (∀ x, Q (x.1, -x.2) = Q x) ∧
      ∀ x, (x.2 : ℂ) * Q x = (∂_{((0 : E), (1 : ℝ))} F) x := by
  set G := ∂_{((0 : E), (1 : ℝ))} (∂_{((0 : E), (1 : ℝ))} F)
  set q : E × ℝ → ℂ := fun x ↦ ∫ t in (0 : ℝ)..1, G (x.1, t * x.2)
  have hsm : ContDiff ℝ ∞ q :=
    ContDiff.parametric_intervalIntegral (f := fun p : (E × ℝ) × ℝ ↦ G (p.1.1, p.2 * p.1.2))
      ((G.smooth ⊤).comp (by fun_prop))
  have hdecay : ∀ k n : ℕ, ∃ C, ∀ x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n q x‖ ≤ C := by
    intro k n
    obtain ⟨C₁, hC₁⟩ := exists_one_add_norm_fst_pow_mul_iteratedFDeriv_le G k n
    obtain ⟨C₂, hC₂⟩ := exists_one_add_norm_pow_mul_iteratedFDeriv_le_of_half_lt hF k n
    refine ⟨max C₁ C₂, fun x ↦ ?_⟩
    rcases le_or_gt |x.2| 1 with hx | hx
    · refine le_trans ?_ ((hC₁ x).trans (le_max_left _ _))
      gcongr
      rw [Prod.norm_def, Real.norm_eq_abs]
      exact max_le (by linarith [norm_nonneg x.1]) (by linarith [norm_nonneg x.1])
    · refine le_trans ?_ ((hC₂ x (by linarith)).trans (le_max_right _ _))
      gcongr
      linarith
  have hG : ∀ x, G (x.1, -x.2) = G x := by
    intro x
    have h1 := lineDerivOp_snd_neg_snd (F := F) (c := 1) (by simpa using hF)
    have h2 := lineDerivOp_snd_neg_snd (F := ∂_{((0 : E), (1 : ℝ))} F) (c := -1)
      (fun y ↦ by rw [h1 y]) x
    rw [h2]; ring
  refine ⟨⟨q, hsm, hdecay⟩, fun x ↦ ?_, mul_integral_lineDerivOp_snd hF⟩
  exact intervalIntegral.integral_congr fun t _ ↦ by
    simpa only [mul_neg] using hG (x.1, t * x.2)

/-- Derivatives in a direction `(v, 0)` preserve evenness in `x_d`. GAPS entry 16.6; Synopsis
16.6. -/
theorem lineDerivOp_fst_even {F : 𝓢(E × ℝ, ℂ)} (hF : ∀ x, F (x.1, -x.2) = F x) (v : E)
    (x : E × ℝ) : (∂_{(v, (0 : ℝ))} F) (x.1, -x.2) = (∂_{(v, (0 : ℝ))} F) x := by
  rw [SchwartzMap.lineDerivOp_apply, SchwartzMap.lineDerivOp_apply, lineDeriv, lineDeriv]
  congr 1
  funext t
  have h := hF (x.1 + t • v, x.2)
  simp only at h
  convert h using 2 <;> ext <;> simp

/-- The second derivative in `x_d` preserves evenness in `x_d`. GAPS entry 16.6; Synopsis 16.6.
-/
theorem lineDerivOp_snd_snd_even {F : 𝓢(E × ℝ, ℂ)} (hF : ∀ x, F (x.1, -x.2) = F x)
    (x : E × ℝ) : (∂_{((0 : E), (1 : ℝ))} (∂_{((0 : E), (1 : ℝ))} F)) (x.1, -x.2) =
      (∂_{((0 : E), (1 : ℝ))} (∂_{((0 : E), (1 : ℝ))} F)) x := by
  have h1 := lineDerivOp_snd_neg_snd (F := F) (c := 1) (by simpa using hF)
  have h2 := lineDerivOp_snd_neg_snd (F := ∂_{((0 : E), (1 : ℝ))} F) (c := -1)
    (fun y ↦ by rw [h1 y]) x
  rw [h2]; ring

variable [FiniteDimensional ℝ E] in
/-- `Δ_α` maps `𝒮_*` into itself, for every real `α`: on `x_d > 0`, `Δ_α φ` agrees with the
partial Laplacian of the even representative plus `∂_d²` of it plus `(2α+1)` times the Schwartz
quotient of `exists_schwartz_mul_snd_eq_lineDerivOp`. GAPS entry 16.6; Synopsis 16.6 and 16.9. -/
theorem weinsteinOperator_mem_weinsteinSchwartz (α : ℝ) {φ : E × ℝ → ℂ}
    (hφ : φ ∈ weinsteinSchwartz E) : weinsteinOperator α φ ∈ weinsteinSchwartz E := by
  obtain ⟨g, hg, hφg⟩ := hφ
  obtain ⟨Q, hQ, hgQ⟩ := exists_schwartz_mul_snd_eq_lineDerivOp hg
  refine ⟨(∑ i, ∂_{((stdOrthonormalBasis ℝ E i, 0) : E × ℝ)}
      (∂_{((stdOrthonormalBasis ℝ E i, 0) : E × ℝ)} g)) +
    ∂_{((0 : E), (1 : ℝ))} (∂_{((0 : E), (1 : ℝ))} g) + ((2 * α + 1 : ℝ) : ℂ) • Q,
    fun x ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [add_apply, sum_apply, smul_apply, lineDerivOp_snd_snd_even hg, hQ]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ lineDerivOp_fst_even (lineDerivOp_fst_even hg _) _ x
  · rw [weinsteinOperator_eq_of_eqOn hφg hx]
    simp only [add_apply, sum_apply, smul_apply, ← hgQ x, smul_eq_mul]
    have hx0 : (x.2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    push_cast
    field_simp
    ring

section Decay
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- `Δ_α^k φ ∈ 𝒮_*` for `φ ∈ 𝒮_*`. GAPS entry 16.6; Synopsis 16.6. -/
theorem iterate_weinsteinOperator_mem_weinsteinSchwartz (α : ℝ) {φ : E × ℝ → ℂ}
    (hφ : φ ∈ weinsteinSchwartz E) (k : ℕ) :
    (weinsteinOperator α)^[k] φ ∈ weinsteinSchwartz E := by
  induction k with
  | zero => exact hφ
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact weinsteinOperator_mem_weinsteinSchwartz α ih

/-- The iterated operational rule: for `α > -1/2`, `φ ∈ 𝒮_*` and `k ≥ 0`,
`𝓕_α (Δ_α^k φ) (ξ) = (-‖ξ‖²)^k 𝓕_α φ (ξ)`. GAPS entries 16.6 and 16.9; Synopsis 16.9. -/
theorem weinsteinTransform_iterate_weinsteinOperator {α : ℝ} (hα : -1 / 2 < α)
    {φ : E × ℝ → ℂ} (hφ : φ ∈ weinsteinSchwartz E) (k : ℕ) (ξ : E × ℝ) :
    weinsteinTransform α ((weinsteinOperator α)^[k] φ) ξ =
      (-((‖ξ.1‖ ^ 2 + ξ.2 ^ 2 : ℝ) : ℂ)) ^ k * weinsteinTransform α φ ξ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', weinsteinTransform_weinsteinOperator hα
      (iterate_weinsteinOperator_mem_weinsteinSchwartz α hφ k), ih]
    ring

/-- `(1 + r)^k ≤ 2^k (1 + r^k)` for `r ≥ 0`. GAPS entry 16.6; Synopsis 16.6. -/
theorem one_add_pow_le_two_pow_mul {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    (1 + r) ^ k ≤ 2 ^ k * (1 + r ^ k) := by
  rcases le_total r 1 with h | h
  · calc (1 + r) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      _ ≤ 2 ^ k * (1 + r ^ k) := le_mul_of_one_le_right (by positivity)
        (le_add_of_nonneg_right (by positivity))
  · calc (1 + r) ^ k ≤ (2 * r) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
      _ = 2 ^ k * r ^ k := mul_pow _ _ _
      _ ≤ 2 ^ k * (1 + r ^ k) := by gcongr; linarith

/-- For `α > -1/2`, `φ ∈ 𝒮_*` and `k ≥ 0`, `|𝓕_α φ (ξ)| (1 + ‖ξ‖²)^k` is bounded, by the iterated
operational rule and the sup bound `|𝓕_α ψ| ≤ ‖ψ‖_{L¹_α}`. GAPS entry 16.6; Synopsis 16.6. -/
theorem exists_norm_weinsteinTransform_mul_le {α : ℝ} (hα : -1 / 2 < α) {φ : E × ℝ → ℂ}
    (hφ : φ ∈ weinsteinSchwartz E) (k : ℕ) :
    ∃ C, ∀ ξ : E × ℝ, ‖weinsteinTransform α φ ξ‖ * (1 + (‖ξ.1‖ ^ 2 + ξ.2 ^ 2)) ^ k ≤ C := by
  set ψ := (weinsteinOperator α)^[k] φ
  have hφi := (memLp_one_iff_integrable.mp (memLp_of_mem_weinsteinSchwartz hα (p := 1) hφ))
  have hψi := (memLp_one_iff_integrable.mp (memLp_of_mem_weinsteinSchwartz hα (p := 1)
    (iterate_weinsteinOperator_mem_weinsteinSchwartz α hφ k)))
  refine ⟨2 ^ k * ((∫ x, ‖φ x‖ ∂weinsteinMeasure E α) + ∫ x, ‖ψ x‖ ∂weinsteinMeasure E α),
    fun ξ ↦ ?_⟩
  set r := ‖ξ.1‖ ^ 2 + ξ.2 ^ 2
  have hr : 0 ≤ r := by positivity
  have h1 := norm_weinsteinTransform_le hα hφi ξ
  have h2 := norm_weinsteinTransform_le hα hψi ξ
  rw [weinsteinTransform_iterate_weinsteinOperator hα hφ k ξ, norm_mul, norm_pow, norm_neg,
    Complex.norm_real, Real.norm_of_nonneg hr] at h2
  calc ‖weinsteinTransform α φ ξ‖ * (1 + r) ^ k
      ≤ ‖weinsteinTransform α φ ξ‖ * (2 ^ k * (1 + r ^ k)) :=
        mul_le_mul_of_nonneg_left (one_add_pow_le_two_pow_mul hr k) (norm_nonneg _)
    _ = 2 ^ k * (‖weinsteinTransform α φ ξ‖ + r ^ k * ‖weinsteinTransform α φ ξ‖) := by ring
    _ ≤ _ := by gcongr

/-- `(1 + a)^p (1 + b)^q ≤ 3^{p+q} (1 + a² + b²)^{p+q}` for `a, b ≥ 0`. GAPS entry 16.6;
Synopsis 16.6. -/
theorem one_add_pow_mul_one_add_pow_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p q : ℕ) :
    (1 + a) ^ p * (1 + b) ^ q ≤ 3 ^ (p + q) * (1 + (a ^ 2 + b ^ 2)) ^ (p + q) := by
  have h1 : (1 + a) ^ p * (1 + b) ^ q ≤ (1 + a + b) ^ (p + q) := by
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) p)
      (pow_le_pow_left₀ (by linarith) (by linarith) q) (by positivity) (by positivity)
  have h2 : 1 + a + b ≤ 3 * (1 + (a ^ 2 + b ^ 2)) := by
    nlinarith [sq_nonneg (a - 1), sq_nonneg (b - 1)]
  have h3 : (1 + a + b) ^ (p + q) ≤ (3 * (1 + (a ^ 2 + b ^ 2))) ^ (p + q) :=
    pow_le_pow_left₀ (by linarith) h2 _
  rw [mul_pow] at h3
  exact h1.trans h3

/-- Product decay of the transform: for `α > -1/2`, `φ ∈ 𝒮_*` and `p, q ≥ 0`,
`|𝓕_α φ (ξ)| ≤ C (1 + ‖ξ'‖)^{-p} (1 + |ξ_d|)^{-q}`. GAPS entry 16.6; Synopsis 16.6. -/
theorem exists_norm_weinsteinTransform_le_decay {α : ℝ} (hα : -1 / 2 < α) {φ : E × ℝ → ℂ}
    (hφ : φ ∈ weinsteinSchwartz E) (p q : ℕ) :
    ∃ C, ∀ ξ : E × ℝ, ‖weinsteinTransform α φ ξ‖ ≤
      C * ((1 + ‖ξ.1‖) ^ (-(p : ℝ)) * (1 + |ξ.2|) ^ (-(q : ℝ))) := by
  obtain ⟨C, hC⟩ := exists_norm_weinsteinTransform_mul_le hα hφ (p + q)
  refine ⟨3 ^ (p + q) * C, fun ξ ↦ ?_⟩
  have hb := one_add_pow_mul_one_add_pow_le (norm_nonneg ξ.1) (abs_nonneg ξ.2) p q
  rw [sq_abs] at hb
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast,
    Real.rpow_natCast, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc ‖weinsteinTransform α φ ξ‖ * ((1 + ‖ξ.1‖) ^ p * (1 + |ξ.2|) ^ q)
      ≤ ‖weinsteinTransform α φ ξ‖ * (3 ^ (p + q) * (1 + (‖ξ.1‖ ^ 2 + ξ.2 ^ 2)) ^ (p + q)) :=
        mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = 3 ^ (p + q) * (‖weinsteinTransform α φ ξ‖ * (1 + (‖ξ.1‖ ^ 2 + ξ.2 ^ 2)) ^ (p + q)) := by
        ring
    _ ≤ 3 ^ (p + q) * C := by gcongr; exact hC ξ

end Decay

end SFIT.Weinstein
