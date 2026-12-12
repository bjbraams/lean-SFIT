/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Hilbert.Basic.PrincipalValue
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
import SFIT.Hilbert.Pairs

/-!
# Cayley eigenfunctions of the Hilbert transform

GAPS and Synopsis 8.13. Expanding the Cayley functions in powers of a shifted pole
gives `hasHilbertTransformAt_cayley` for every integer index. The normalized functions
form the orthonormal system in `exists_orthonormal_cayley`.
King, *Hilbert Transforms*, Vol. 1, (4.450)–(4.455), pp. 215–216.
-/

public section

open MeasureTheory Filter Set Complex
open scoped Real Topology ENNReal NNReal FourierTransform

namespace SFIT.Hilbert

/-! ### Cayley eigenfunctions (synopsis 8.13) -/

/-- GAPS and Synopsis 8.13: integer powers multiply on `ℂ`, including at zero. -/
theorem mul_zpow (a b : ℂ) (n : ℤ) : (a * b) ^ n = a ^ n * b ^ n := by
  cases n with
  | ofNat n => simp [zpow_natCast, mul_pow]
  | negSucc n => rw [zpow_negSucc, zpow_negSucc, zpow_negSucc, mul_pow, mul_inv_rev, mul_comm]

/-- GAPS and Synopsis 8.13: `1 - it = -i (t + i)`. -/
theorem one_sub_I_mul (t : ℝ) : (1 : ℂ) - I * t = -I * ((t : ℂ) + I) := by
  apply Complex.ext <;> simp [mul_add]

/-- GAPS entry 8.13: `RCLike.ofReal` of `(x - y)⁻¹` is the inverse of the coerced difference.
Synopsis 8.13. -/
theorem ofReal_inv_sub (x y : ℝ) :
    RCLike.ofReal (K := ℂ) ((x - y)⁻¹) =
      (RCLike.ofReal (K := ℂ) x - RCLike.ofReal (K := ℂ) y)⁻¹ := by
  rw [RCLike.ofReal_inv, RCLike.ofReal_sub]

/-- GAPS and Synopsis 8.13: `1 + it = i (t - i)`. -/
theorem one_add_I_mul (t : ℝ) : (1 : ℂ) + I * t = I * ((t : ℂ) - I) := by
  rw [mul_sub, ← pow_two, I_sq, sub_neg_eq_add, add_comm]

/-- GAPS and Synopsis 8.13: `|α| ≤ |t + iα|` for real `t`. -/
theorem abs_le_norm_add_mul_I (α t : ℝ) : |α| ≤ ‖(t : ℂ) + α * I‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← normSq_eq_norm_sq, normSq_add_mul_I]
  nlinarith

/-- GAPS and Synopsis 8.13: `|t| ≤ |t + iα|`. -/
theorem abs_le_norm_coe_add_mul_I (α t : ℝ) : |t| ≤ ‖(t : ℂ) + α * I‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← normSq_eq_norm_sq, normSq_add_mul_I]
  nlinarith

/-- GAPS and Synopsis 8.13: `t ↦ 1/(t² + β²)` is integrable on `ℝ` for `β ≠ 0`. -/
theorem integrable_inv_sq_add_sq {β : ℝ} (hβ : β ≠ 0) :
    Integrable fun y : ℝ => (y ^ 2 + β ^ 2)⁻¹ := by
  have hcomp : Integrable fun y : ℝ => (1 + (y / β) ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.comp_div hβ
  refine Integrable.congr (hcomp.smul (β ^ 2)⁻¹) (Eventually.of_forall fun y => ?_)
  dsimp
  have hβ2 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ
  field_simp [hβ, hβ2]
  ring

/-- GAPS and Synopsis 8.13: decay of `(t + iα)^{-n}` for `n ≥ 2`. -/
theorem norm_zpow_add_mul_I_le {α : ℝ} (hα : α ≠ 0) {n : ℕ} (hn : 2 ≤ n) (y : ℝ) :
    ‖((y : ℂ) + α * I) ^ (-n : ℤ)‖ ≤ (|α| ^ (n - 2))⁻¹ * (y ^ 2 + α ^ 2)⁻¹ := by
  set z : ℂ := (y : ℂ) + α * I
  have hge : |α| ≤ ‖z‖ := abs_le_norm_add_mul_I α y
  have hpos : 0 < ‖z‖ := lt_of_lt_of_le (abs_pos.mpr hα) hge
  have hsq : ‖z‖ ^ 2 = y ^ 2 + α ^ 2 := by rw [← normSq_eq_norm_sq, normSq_add_mul_I]
  have hpow : |α| ^ (n - 2) * ‖z‖ ^ 2 ≤ ‖z‖ ^ n := by
    rw [show ‖z‖ ^ n = ‖z‖ ^ (n - 2) * ‖z‖ ^ 2 by rw [← pow_add, Nat.sub_add_cancel hn]]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg α) hge (n - 2)) (sq_nonneg _)
  have hpos' : 0 < |α| ^ (n - 2) * ‖z‖ ^ 2 :=
    mul_pos (pow_pos (abs_pos.mpr hα) _) (pow_pos hpos _)
  rw [norm_zpow, zpow_neg, zpow_natCast]
  refine (inv_anti₀ hpos' hpow).trans_eq ?_
  rw [mul_inv_rev, mul_comm, hsq]

/-- GAPS and Synopsis 8.13: `(t + iα)^{-n}` is integrable on `ℝ` for `n ≥ 2` and `α ≠ 0`. -/
theorem integrable_zpow_add_mul_I {α : ℝ} (hα : α ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    Integrable fun y : ℝ => ((y : ℂ) + α * I) ^ (-n : ℤ) := by
  refine ((integrable_inv_sq_add_sq hα).smul ((|α| ^ (n - 2))⁻¹)).mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    refine continuous_iff_continuousAt.2 fun y => ?_
    exact ((continuous_ofReal.continuousAt.add continuousAt_const).zpow₀ _
      (Or.inl (coe_add_mul_I_ne_zero hα (t := y))))
  · exact Eventually.of_forall (norm_zpow_add_mul_I_le hα hn)

/-- GAPS and Synopsis 8.13: `(t + iα)^m → 0` as `t → +∞` when `m < 0`. -/
theorem tendsto_zpow_add_mul_I_atTop (α : ℝ) {m : ℤ} (hm : m < 0) :
    Tendsto (fun y : ℝ => ((y : ℂ) + α * I) ^ m) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_zpow]
  exact (tendsto_zpow_atTop_zero hm).comp
    (tendsto_atTop_mono (fun y => abs_le_norm_coe_add_mul_I α y) tendsto_abs_atTop_atTop)

/-- GAPS and Synopsis 8.13: `(t + iα)^m → 0` as `t → -∞` when `m < 0`. -/
theorem tendsto_zpow_add_mul_I_atBot (α : ℝ) {m : ℤ} (hm : m < 0) :
    Tendsto (fun y : ℝ => ((y : ℂ) + α * I) ^ m) atBot (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_zpow]
  exact (tendsto_zpow_atTop_zero hm).comp
    (tendsto_atTop_mono (fun y => abs_le_norm_coe_add_mul_I α y) tendsto_abs_atBot_atTop)

/-- GAPS and Synopsis 8.13: derivative of `t ↦ (t + iα)^m` on the real line. -/
theorem hasDerivAt_zpow_add_mul_I {α : ℝ} (hα : α ≠ 0) (m : ℤ) (y : ℝ) :
    HasDerivAt (fun t : ℝ => ((t : ℂ) + α * I) ^ m)
      ((m : ℂ) * ((y : ℂ) + α * I) ^ (m - 1)) y := by
  have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) + α * I) 1 y := by
    simpa using ((hasDerivAt_id y).ofReal_comp.add_const (α * I))
  have hpow := hasDerivAt_zpow m ((y : ℂ) + α * I)
    (Or.inl (coe_add_mul_I_ne_zero hα (t := y)))
  simpa [Function.comp_def, one_smul] using hpow.scomp y hlin

/-- GAPS and Synopsis 8.13: `∫ (t + iα)^{-n} dt = 0` for `n ≥ 2` and `α ≠ 0`. -/
theorem integral_zpow_add_mul_I_eq_zero {α : ℝ} (hα : α ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    ∫ y : ℝ, ((y : ℂ) + α * I) ^ (-n : ℤ) = 0 := by
  set m : ℤ := 1 - (n : ℤ)
  set g : ℝ → ℂ := fun y => ((y : ℂ) + α * I) ^ (-n : ℤ)
  have hm : m - 1 = (-n : ℤ) := by omega
  have hm0 : m ≠ 0 := by omega
  have hmneg : m < 0 := by omega
  have hint : Integrable g := integrable_zpow_add_mul_I hα hn
  have hf' : Integrable fun y : ℝ => (m : ℂ) * ((y : ℂ) + α * I) ^ (m - 1) := by
    refine Integrable.congr (hint.smul (m : ℂ)) (Eventually.of_forall fun y => ?_)
    dsimp [g]
    rw [← hm]
  have hftc := integral_of_hasDerivAt_of_tendsto (fun y => hasDerivAt_zpow_add_mul_I hα m y)
    hf' (tendsto_zpow_add_mul_I_atBot α hmneg) (tendsto_zpow_add_mul_I_atTop α hmneg)
  have hcast : (m : ℂ) ≠ 0 := by exact_mod_cast hm0
  rw [sub_self] at hftc
  have hmul : ∫ y, (m : ℂ) * g y = 0 := by
    rw [← hftc]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp [g]
    rw [hm]
  rw [integral_const_mul] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left hcast

/-- GAPS and Synopsis 8.13: the complement of `[x - ε, x + ε]` is `{y | ε < |x - y|}`. -/
theorem compl_Icc_eq_lt_abs (x ε : ℝ) :
    (Icc (x - ε) (x + ε))ᶜ = {y : ℝ | ε < |x - y|} := by
  ext y
  simp only [mem_compl_iff, mem_Icc, mem_ofPred_eq, not_and_or, not_le, lt_abs]
  constructor
  · rintro (h | h)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (h | h)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

/-- GAPS and Synopsis 8.13: the integral of `(t + iα)^{-n}`, `n ≥ 2`, outside `[x - ε, x + ε]`
tends to `0` as `ε → 0+`. -/
theorem tendsto_setIntegral_zpow_add_mul_I {α : ℝ} (hα : α ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    (x : ℝ) :
    Tendsto (fun ε : ℝ => ∫ y in {y | ε < |x - y|}, ((y : ℂ) + α * I) ^ (-n : ℤ))
      (𝓝[>] 0) (𝓝 0) := by
  set g : ℝ → ℂ := fun y => ((y : ℂ) + α * I) ^ (-n : ℤ)
  have hint : Integrable g := integrable_zpow_add_mul_I hα hn
  have h0 : ∫ y, g y = 0 := integral_zpow_add_mul_I_eq_zero hα hn
  have hC : ∀ y, ‖g y‖ ≤ (|α| ^ n)⁻¹ := by
    intro y
    have hge : |α| ≤ ‖(y : ℂ) + α * I‖ := abs_le_norm_add_mul_I α y
    simp only [g]
    rw [norm_zpow, zpow_neg, zpow_natCast]
    exact inv_anti₀ (pow_pos (abs_pos.mpr hα) n)
      (pow_le_pow_left₀ (abs_nonneg α) hge n)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (f := fun ε : ℝ => ‖∫ y in {y | ε < |x - y|}, g y‖)
    (g := fun ε : ℝ => (|α| ^ n)⁻¹ * (2 * ε)) ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (_ : 0 < ε)
    exact norm_nonneg _
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hab : x - ε ≤ x + ε := by linarith
    have hfin : volume (Icc (x - ε) (x + ε)) < ∞ := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
    have hlen : volume.real (Icc (x - ε) (x + ε)) = 2 * ε := by
      rw [Real.volume_real_Icc_of_le hab]
      ring
    have hbound : ‖∫ y in Icc (x - ε) (x + ε), g y‖ ≤ (|α| ^ n)⁻¹ * (2 * ε) := by
      have hle := norm_setIntegral_le_of_norm_le_const (μ := volume)
        (s := Icc (x - ε) (x + ε)) hfin (fun y _ => hC y)
      simpa [hlen] using hle
    have hcompl : ∫ y in {y | ε < |x - y|}, g y =
        -∫ y in Icc (x - ε) (x + ε), g y := by
      rw [← compl_Icc_eq_lt_abs, setIntegral_compl measurableSet_Icc hint, h0, zero_sub]
    rw [hcompl, norm_neg]
    exact hbound
  · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    simpa [mul_assoc] using
      ((continuous_id.const_mul ((|α| ^ n)⁻¹ * 2)).tendsto (0 : ℝ))

/-- GAPS and Synopsis 8.13: kernel reduction `(x - y)⁻¹ (y + iα)^{-(k+1)} =
z⁻¹ ((x - y)⁻¹ (y + iα)^{-k} + (y + iα)^{-(k+1)})` for `y ≠ x` and `k ≥ 1`. -/
theorem inv_sub_mul_zpow_succ {α x y : ℝ} (hα : α ≠ 0) (hy : y ≠ x) (k : ℕ) :
    ((x : ℂ) - (y : ℂ))⁻¹ * ((y : ℂ) + α * I) ^ (-(k + 1 : ℕ) : ℤ) =
      ((x : ℂ) + α * I)⁻¹ *
        (((x : ℂ) - (y : ℂ))⁻¹ * ((y : ℂ) + α * I) ^ (-k : ℤ) +
          ((y : ℂ) + α * I) ^ (-(k + 1 : ℕ) : ℤ)) := by
  set w : ℂ := (y : ℂ) + α * I
  set z : ℂ := (x : ℂ) + α * I
  set a : ℂ := (x : ℂ) - (y : ℂ)
  have ha0 : a ≠ 0 := sub_ne_zero.mpr (ofReal_inj.not.mpr hy.symm)
  have hw0 : w ≠ 0 := coe_add_mul_I_ne_zero hα (t := y)
  have hz0 : z ≠ 0 := coe_add_mul_I_ne_zero hα (t := x)
  have hzw : z = w + a := by
    simp only [w, z, a]
    abel
  have hexp : (1 : ℤ) + (-(k + 1 : ℕ) : ℤ) = (-k : ℤ) := by
    rw [Nat.cast_add, Nat.cast_one]
    omega
  have hpow : w ^ (-k : ℤ) = w * w ^ (-(k + 1 : ℕ) : ℤ) := by
    rw [← hexp, zpow_add₀ hw0, zpow_one]
  set p : ℂ := w ^ (-(k + 1 : ℕ) : ℤ)
  suffices a⁻¹ * p = z⁻¹ * (a⁻¹ * (w * p) + p) by simpa [p, hpow] using this
  have hfac : z * a⁻¹ = a⁻¹ * w + 1 := by
    rw [hzw, add_mul, mul_inv_cancel₀ ha0, mul_comm w]
  calc
    a⁻¹ * p = z⁻¹ * (z * (a⁻¹ * p)) := by rw [← mul_assoc, inv_mul_cancel₀ hz0, one_mul]
    _ = z⁻¹ * ((z * a⁻¹) * p) := by rw [mul_assoc]
    _ = z⁻¹ * ((a⁻¹ * w + 1) * p) := by rw [hfac]
    _ = z⁻¹ * (a⁻¹ * w * p + p) := by rw [add_mul, one_mul]
    _ = z⁻¹ * (a⁻¹ * (w * p) + p) := by rw [mul_assoc]

/-- GAPS and Synopsis 8.13: the truncated kernel of `(t + iα)^{-k}`, `k ≥ 1`, is integrable. -/
theorem integrableOn_hilbertKernel_zpow {α x ε : ℝ} (hα : α ≠ 0) (hε : 0 < ε) {k : ℕ}
    (hk : 0 < k) :
    IntegrableOn (fun y => (x - y)⁻¹ • ((y : ℂ) + α * I) ^ (-k : ℤ))
      {y | ε < |x - y|} := by
  induction k with
  | zero => exact (Nat.not_lt_zero 0 hk).elim
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simpa [zpow_neg_one] using integrableOn_hilbertKernel_inv_add_mul_I hα hε (x := x)
    · set S : Set ℝ := {y | ε < |x - y|}
      set z : ℂ := (x : ℂ) + α * I
      have hS : MeasurableSet S := measurableSet_lt_abs_sub ε x
      have hintf := ih hk0
      have hintg : IntegrableOn
          (fun y : ℝ => ((y : ℂ) + α * I) ^ (-(k + 1 : ℕ) : ℤ)) S :=
        (integrable_zpow_add_mul_I hα (by omega : 2 ≤ k + 1)).integrableOn
      have hcomb : IntegrableOn (fun y : ℝ => z⁻¹ •
          ((x - y)⁻¹ • ((y : ℂ) + α * I) ^ (-k : ℤ) +
            ((y : ℂ) + α * I) ^ (-(k + 1 : ℕ) : ℤ))) S :=
        (hintf.add hintg).smul z⁻¹
      refine hcomb.congr_fun (fun y hy => ?_) hS
      have hy' : ε < |x - y| := by simpa [S, mem_ofPred_eq] using hy
      have hyx : y ≠ x := by
        intro h
        have : ε < 0 := by simpa [h, abs_zero] using hy'
        linarith [hε, this]
      have hbeta :
          (fun y => z⁻¹ • ((x - y)⁻¹ • ((y : ℂ) + α * I) ^ (-k : ℤ) +
              ((y : ℂ) + α * I) ^ (-(k + 1 : ℕ) : ℤ))) y =
            z⁻¹ • ((x - y)⁻¹ • ((y : ℂ) + α * I) ^ (-k : ℤ) +
              ((y : ℂ) + α * I) ^ (-(k + 1 : ℕ) : ℤ)) := rfl
      rw [hbeta]
      simp only [smul_eq_mul, RCLike.real_smul_eq_coe_mul, ofReal_inv_sub]
      exact (inv_sub_mul_zpow_succ hα hyx k).symm

/-- GAPS and Synopsis 8.13: truncation of `(t + iα)^{-(k+1)}` in terms of the previous power. -/
theorem hilbertTruncated_zpow_succ {α x : ℝ} (hα : α ≠ 0) {k : ℕ} (hk : 0 < k) {ε : ℝ}
    (hε : 0 < ε) :
    hilbertTruncated (fun t => ((t : ℂ) + α * I) ^ (-(k + 1 : ℕ) : ℤ)) ε x =
      ((x : ℂ) + α * I)⁻¹ *
          hilbertTruncated (fun t => ((t : ℂ) + α * I) ^ (-k : ℤ)) ε x +
        (π⁻¹ : ℂ) * ((x : ℂ) + α * I)⁻¹ *
          ∫ y in {y | ε < |x - y|}, ((y : ℂ) + α * I) ^ (-(k + 1 : ℕ) : ℤ) := by
  set S : Set ℝ := {y | ε < |x - y|}
  set z : ℂ := (x : ℂ) + α * I
  set f : ℝ → ℂ := fun t => ((t : ℂ) + α * I) ^ (-k : ℤ)
  set g : ℝ → ℂ := fun t => ((t : ℂ) + α * I) ^ (-(k + 1 : ℕ) : ℤ)
  have hS : MeasurableSet S := measurableSet_lt_abs_sub ε x
  have hintf : IntegrableOn (fun y => (x - y)⁻¹ • f y) S :=
    integrableOn_hilbertKernel_zpow hα hε hk (x := x)
  have hintg : IntegrableOn g S :=
    (integrable_zpow_add_mul_I hα (by omega : 2 ≤ k + 1)).integrableOn
  have hcongr : ∫ y in S, (x - y)⁻¹ • g y =
      ∫ y in S, z⁻¹ • ((x - y)⁻¹ • f y + g y) := by
    refine setIntegral_congr_fun hS fun y hy => ?_
    have hy' : ε < |x - y| := by simpa [S, mem_ofPred_eq] using hy
    have hyx : y ≠ x := by
      intro h
      have : ε < 0 := by simpa [h, abs_zero] using hy'
      linarith [hε, this]
    calc
      (x - y)⁻¹ • g y =
          (RCLike.ofReal (K := ℂ) x - RCLike.ofReal (K := ℂ) y)⁻¹ * g y := by
        rw [RCLike.real_smul_eq_coe_mul, ofReal_inv_sub]
      _ = z⁻¹ * ((RCLike.ofReal (K := ℂ) x - RCLike.ofReal (K := ℂ) y)⁻¹ * f y + g y) :=
        inv_sub_mul_zpow_succ hα hyx k
      _ = z⁻¹ • ((x - y)⁻¹ • f y + g y) := by
        rw [← ofReal_inv_sub, ← RCLike.real_smul_eq_coe_mul, ← smul_eq_mul]
  rw [hilbertTruncated_def, hilbertTruncated_def, hcongr, integral_smul,
    integral_add hintf hintg, smul_add, smul_add]
  congr 1
  · rw [smul_comm (π⁻¹) z⁻¹, smul_eq_mul]
  · rw [smul_comm (π⁻¹) z⁻¹, smul_eq_mul, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_inv]
    ac_rfl

/-- GAPS entry 8.13: `H((t + iα)^{-k}) = -i sgn(α) (x + iα)^{-k}` for every integer `k ≥ 1`.
Synopsis 8.13. -/
theorem hasHilbertTransformAt_zpow_add_mul_I {α : ℝ} (hα : α ≠ 0) {k : ℕ} (hk : 0 < k)
    (x : ℝ) :
    HasHilbertTransformAt (fun t : ℝ => ((t : ℂ) + α * I) ^ (-k : ℤ))
      (-I * Real.sign α * ((x : ℂ) + α * I) ^ (-k : ℤ)) x := by
  induction k with
  | zero => exact (Nat.not_lt_zero 0 hk).elim
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simpa [zpow_neg_one] using hasHilbertTransformAt_inv_add_mul_I hα x
    · rw [HasHilbertTransformAt]
      set z : ℂ := (x : ℂ) + α * I
      have hz : z ≠ 0 := coe_add_mul_I_ne_zero hα (t := x)
      have hIH := ih hk0
      rw [HasHilbertTransformAt] at hIH
      have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        simpa [mem_Ioi] using hε
      have hbare := tendsto_setIntegral_zpow_add_mul_I hα (by omega : 2 ≤ k + 1) x
      have hlim := (Tendsto.const_mul z⁻¹ hIH).add
        (Tendsto.const_mul ((π⁻¹ : ℂ) * z⁻¹) hbare)
      have hlim0 : Tendsto (fun ε =>
          z⁻¹ * hilbertTruncated (fun t => ((t : ℂ) + α * I) ^ (-k : ℤ)) ε x +
            ((π⁻¹ : ℂ) * z⁻¹) *
              ∫ y in {y | ε < |x - y|}, ((y : ℂ) + α * I) ^ (-(k + 1 : ℕ) : ℤ))
          (𝓝[>] 0) (𝓝 (z⁻¹ * (-I * Real.sign α * z ^ (-k : ℤ)))) := by
        simpa only [mul_zero, add_zero] using hlim
      have hexp : (-1 : ℤ) + (-k : ℤ) = (-(k + 1 : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_one]
        omega
      have hval : z⁻¹ * (-I * Real.sign α * z ^ (-k : ℤ)) =
          -I * Real.sign α * z ^ (-(k + 1 : ℕ) : ℤ) := by
        calc
          z⁻¹ * (-I * (Real.sign α : ℂ) * z ^ (-k : ℤ)) =
              -I * (Real.sign α : ℂ) * (z⁻¹ * z ^ (-k : ℤ)) :=
            mul_left_comm _ _ _
          _ = -I * (Real.sign α : ℂ) * (z ^ (-1 : ℤ) * z ^ (-k : ℤ)) := by
            rw [zpow_neg_one]
          _ = -I * (Real.sign α : ℂ) * z ^ ((-1 : ℤ) + (-k : ℤ)) := by
            rw [← zpow_add₀ hz]
          _ = -I * (Real.sign α : ℂ) * z ^ (-(k + 1 : ℕ) : ℤ) := by rw [hexp]
      rw [← hval]
      refine hlim0.congr' ?_
      filter_upwards [hpos] with ε hε
      exact (hilbertTruncated_zpow_succ hα hk0 hε).symm

/-- GAPS entry 8.13: a finite sum of principal values, when each truncated kernel is integrable.
Synopsis 8.13. -/
theorem hasHilbertTransformAt_finset_sum {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f : ι → ℝ → ℂ} {L : ι → ℂ} {x : ℝ}
    (hH : ∀ i ∈ s, HasHilbertTransformAt (f i) (L i) x)
    (hI : ∀ i ∈ s, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun y => (x - y)⁻¹ • f i y) {y | ε < |x - y|}) :
    HasHilbertTransformAt (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, L i) x := by
  suffices ∀ s : Finset ι,
      (∀ i ∈ s, HasHilbertTransformAt (f i) (L i) x) →
      (∀ i ∈ s, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        IntegrableOn (fun y => (x - y)⁻¹ • f i y) {y | ε < |x - y|}) →
      HasHilbertTransformAt (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, L i) x by
    exact this s hH hI
  intro s
  induction s using Finset.induction with
  | empty =>
    intro _ _
    have hfun : (fun t : ℝ => ∑ i ∈ (∅ : Finset ι), f i t) = 0 := by
      ext t
      simp
    rw [hfun, Finset.sum_empty]
    exact hasHilbertTransformAt_zero (E := ℂ) x
  | insert a s ha ih =>
    intro hH hI
    have hsum := ih (fun i hi => hH i (Finset.mem_insert_of_mem hi))
      (fun i hi => hI i (Finset.mem_insert_of_mem hi))
    have hIa := hI a (Finset.mem_insert_self a s)
    have hpieces : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i ∈ s,
        IntegrableOn (fun y => (x - y)⁻¹ • f i y) {y | ε < |x - y|} :=
      (Finset.eventually_all s).2 fun i hi => hI i (Finset.mem_insert_of_mem hi)
    have hIs : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        IntegrableOn (fun y => (x - y)⁻¹ • ∑ i ∈ s, f i y) {y | ε < |x - y|} := by
      filter_upwards [hpieces] with ε hε
      have hsumI : IntegrableOn (fun y => ∑ i ∈ s, (x - y)⁻¹ • f i y)
          {y | ε < |x - y|} := integrable_finsetSum s hε
      refine hsumI.congr_fun ?_ (measurableSet_lt_abs_sub ε x)
      intro y _
      dsimp
      rw [← Finset.mul_sum]
    have hHa := hH a (Finset.mem_insert_self a s)
    have hfun : (fun t => ∑ i ∈ insert a s, f i t) =
        f a + fun t => ∑ i ∈ s, f i t := by
      ext t
      simp [Finset.sum_insert ha]
    have hL : (∑ i ∈ insert a s, L i) = L a + ∑ i ∈ s, L i := by
      simp [Finset.sum_insert ha]
    rw [hfun, hL]
    exact hHa.add hsum hIa hIs

/-- GAPS and Synopsis 8.13: every finite linear combination of `(t + iα)^{-e}`, `e ≥ 1`, is an
eigenfunction with eigenvalue `-i sgn(α)`. -/
theorem hasHilbertTransformAt_sum_zpow {α : ℝ} (hα : α ≠ 0) (x : ℝ) {s : Finset ℕ}
    {c : ℕ → ℂ} {e : ℕ → ℕ} (he : ∀ k ∈ s, 0 < e k) :
    HasHilbertTransformAt
      (fun t : ℝ => ∑ k ∈ s, c k * ((t : ℂ) + α * I) ^ (-e k : ℤ))
      ((-I * Real.sign α) * ∑ k ∈ s, c k * ((x : ℂ) + α * I) ^ (-e k : ℤ)) x := by
  have hH : ∀ k ∈ s, HasHilbertTransformAt
      (fun t => c k * ((t : ℂ) + α * I) ^ (-e k : ℤ))
      (c k * (-I * Real.sign α * ((x : ℂ) + α * I) ^ (-e k : ℤ))) x := by
    intro k hk
    have hpow := (hasHilbertTransformAt_zpow_add_mul_I hα (he k hk) x).const_smul (c k)
    have hfun : (c k • fun t : ℝ => ((t : ℂ) + α * I) ^ (-e k : ℤ)) =
        fun t : ℝ => c k * ((t : ℂ) + α * I) ^ (-e k : ℤ) := by
      ext t
      rw [Pi.smul_apply, smul_eq_mul]
    rw [hfun, smul_eq_mul] at hpow
    exact hpow
  have hI : ∀ k ∈ s, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun y => (x - y)⁻¹ • (c k * ((y : ℂ) + α * I) ^ (-e k : ℤ)))
        {y | ε < |x - y|} := by
    intro k hk
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hker := integrableOn_hilbertKernel_zpow hα (by simpa [mem_Ioi] using hε)
      (he k hk) (x := x)
    have hker' : IntegrableOn (fun y =>
        c k • ((x - y)⁻¹ • ((y : ℂ) + α * I) ^ (-e k : ℤ)))
        {y | ε < |x - y|} := hker.smul (c k)
    refine hker'.congr_fun (fun y _ => ?_) (measurableSet_lt_abs_sub ε x)
    dsimp
    exact mul_left_comm (c k) _ _
  have hsum := hasHilbertTransformAt_finset_sum hH hI
  have hpull : (∑ k ∈ s, c k * (-I * (Real.sign α : ℂ) *
        ((x : ℂ) + α * I) ^ (-e k : ℤ))) =
      (-I * (Real.sign α : ℂ)) * ∑ k ∈ s, c k * ((x : ℂ) + α * I) ^ (-e k : ℤ) := by
    rw [Finset.sum_congr rfl (fun k _ =>
      mul_left_comm (c k) (-I * (Real.sign α : ℂ)) _)]
    rw [← Finset.mul_sum]
  rw [← hpull]
  exact hsum

/-- GAPS entry 8.13: binomial expansion of `(t + u)^m (t + v)^{-(m+1)}` in powers of `t + v`.
Synopsis 8.13. -/
theorem shift_zpow_mul_zpow_neg_succ {u v : ℂ} (m : ℕ) (t : ℝ) (hv : (t : ℂ) + v ≠ 0) :
    ((t : ℂ) + u) ^ m * ((t : ℂ) + v) ^ (-(m + 1 : ℕ) : ℤ) =
      ∑ k ∈ Finset.range (m + 1),
        (Nat.choose m k : ℂ) * (u - v) ^ (m - k) *
          ((t : ℂ) + v) ^ (-((m - k) + 1 : ℕ) : ℤ) := by
  have hbin := add_pow ((t : ℂ) + v) (u - v) m
  have hsum : (t : ℂ) + v + (u - v) = (t : ℂ) + u := by abel
  rw [hsum] at hbin
  rw [hbin, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
  have hexp : (k : ℤ) + (-(m + 1 : ℕ) : ℤ) = (-((m - k) + 1 : ℕ) : ℤ) := by
    omega
  calc
    ((t : ℂ) + v) ^ k * (u - v) ^ (m - k) * (Nat.choose m k : ℂ) *
        ((t : ℂ) + v) ^ (-(m + 1 : ℕ) : ℤ) =
        (Nat.choose m k : ℂ) * (u - v) ^ (m - k) *
          (((t : ℂ) + v) ^ (k : ℤ) * ((t : ℂ) + v) ^ (-(m + 1 : ℕ) : ℤ)) := by
      rw [← zpow_natCast]
      ac_rfl
    _ = (Nat.choose m k : ℂ) * (u - v) ^ (m - k) *
          ((t : ℂ) + v) ^ ((k : ℤ) + (-(m + 1 : ℕ) : ℤ)) := by
      rw [zpow_add₀ hv]
    _ = (Nat.choose m k : ℂ) * (u - v) ^ (m - k) *
          ((t : ℂ) + v) ^ (-((m - k) + 1 : ℕ) : ℤ) := by rw [hexp]

/-- GAPS entry 8.13: nonnegative Cayley function as a multiple of `(t - i)^n (t + i)^{-(n+1)}`.
Synopsis 8.13. -/
theorem cayley_nonneg_eq (n : ℕ) (t : ℝ) :
    (1 + I * t) ^ (n : ℤ) / (1 - I * t) ^ ((n : ℤ) + 1) =
      (I ^ (n : ℤ) * (-I) ^ (-((n : ℤ) + 1))) *
        ((t : ℂ) - I) ^ n * ((t : ℂ) + I) ^ (-((n : ℤ) + 1)) := by
  rw [one_add_I_mul, one_sub_I_mul, mul_zpow, mul_zpow, div_eq_mul_inv, mul_inv_rev,
    ← zpow_neg, ← zpow_neg]
  simp only [zpow_natCast]
  ac_rfl

/-- GAPS and Synopsis 8.13: for `n ≥ 0`, `φₙ` is the eigenfunction with eigenvalue `-i`. -/
theorem hasHilbertTransformAt_cayley_nonneg (n : ℕ) (x : ℝ) :
    HasHilbertTransformAt (fun t : ℝ => (1 + I * t) ^ (n : ℤ) / (1 - I * t) ^ ((n : ℤ) + 1))
      (-I * ((1 + I * x) ^ (n : ℤ) / (1 - I * x) ^ ((n : ℤ) + 1))) x := by
  let c : ℕ → ℂ := fun k =>
    I ^ (n : ℤ) * (-I) ^ (-((n : ℤ) + 1)) * (Nat.choose n k : ℂ) * (-(2 * I)) ^ (n - k)
  let e : ℕ → ℕ := fun k => (n - k) + 1
  have he : ∀ k ∈ Finset.range (n + 1), 0 < e k := fun _ _ => Nat.succ_pos _
  have hH := hasHilbertTransformAt_sum_zpow one_ne_zero x (s := Finset.range (n + 1))
    (c := c) (e := e) he
  have hsign : (-I * Real.sign (1 : ℝ)) = -I := by simp [Real.sign_one]
  have hfun : (fun t : ℝ => ∑ k ∈ Finset.range (n + 1),
      c k * ((t : ℂ) + I) ^ (-e k : ℤ)) =
      fun t : ℝ => (1 + I * t) ^ (n : ℤ) / (1 - I * t) ^ ((n : ℤ) + 1) := by
    ext t
    have hv : (t : ℂ) + I ≠ 0 := by
      simpa using coe_add_mul_I_ne_zero one_ne_zero (t := t)
    have hexp : (-((n : ℤ) + 1)) = (-(n + 1 : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [cayley_nonneg_eq, hexp, sub_eq_add_neg, mul_assoc,
      shift_zpow_mul_zpow_neg_succ (u := -I) (v := I) n t hv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdiff : (-I) - I = -(2 * I) := by
      rw [sub_eq_add_neg, ← neg_add, ← two_mul]
    simp only [c, e, hdiff]
    ac_rfl
  have hval : (-I * Real.sign (1 : ℝ)) * ∑ k ∈ Finset.range (n + 1),
      c k * ((x : ℂ) + I) ^ (-e k : ℤ) =
      -I * ((1 + I * x) ^ (n : ℤ) / (1 - I * x) ^ ((n : ℤ) + 1)) := by
    rw [hsign, ← congrFun hfun x]
  rw [← hfun, ← hval]
  simpa [c, e] using hH

/-- GAPS entry 8.13: negative Cayley function, `n = -p` with `p ≥ 1`, as powers of `t - i`.
Synopsis 8.13. -/
theorem cayley_neg_eq (p : ℕ) (hp : 0 < p) (t : ℝ) :
    (1 + I * t) ^ (-p : ℤ) / (1 - I * t) ^ (1 - p : ℤ) =
      ((-I) ^ (p - 1) * I ^ (-p : ℤ)) *
        ((t : ℂ) + I) ^ (p - 1) * ((t : ℂ) + (-1 : ℝ) * I) ^ (-p : ℤ) := by
  have hexp : (1 - p : ℤ) = -((p - 1 : ℕ) : ℤ) := by omega
  rw [one_add_I_mul, one_sub_I_mul, hexp, mul_zpow, mul_zpow, div_eq_mul_inv, mul_inv_rev,
    ← zpow_neg, ← zpow_neg]
  have hsub : (t : ℂ) - I = (t : ℂ) + (-1 : ℝ) * I := by
    rw [sub_eq_add_neg, ← neg_one_mul]
    push_cast
    rfl
  rw [hsub]
  simp only [neg_neg, zpow_natCast]
  ac_rfl

/-- GAPS and Synopsis 8.13: `i - (-1) · i = 2i`. -/
theorem I_sub_neg_one_mul : (I : ℂ) - (-1 : ℝ) * I = 2 * I := by
  apply Complex.ext <;> simp [two_mul]

/-- GAPS and Synopsis 8.13: for `n < 0`, `φₙ` is the eigenfunction with eigenvalue `i`. -/
theorem hasHilbertTransformAt_cayley_neg {n : ℤ} (hn : n < 0) (x : ℝ) :
    HasHilbertTransformAt (fun t : ℝ => (1 + I * t) ^ n / (1 - I * t) ^ (n + 1))
      (I * ((1 + I * x) ^ n / (1 - I * x) ^ (n + 1))) x := by
  set p : ℕ := (-n).toNat
  have hpint : (p : ℤ) = -n := Int.toNat_of_nonneg (neg_nonneg.mpr hn.le)
  have hp : 0 < p := by
    have : (0 : ℤ) < (p : ℤ) := by rw [hpint]; omega
    exact_mod_cast this
  set m : ℕ := p - 1
  have hm : m + 1 = p := Nat.sub_add_cancel hp
  let c : ℕ → ℂ := fun k =>
    (-I) ^ m * I ^ (-p : ℤ) * (Nat.choose m k : ℂ) * (2 * I) ^ (m - k)
  let e : ℕ → ℕ := fun k => (m - k) + 1
  have he : ∀ k ∈ Finset.range (m + 1), 0 < e k := fun _ _ => Nat.succ_pos _
  have hH := hasHilbertTransformAt_sum_zpow (α := -1) (by norm_num : (-1 : ℝ) ≠ 0) x
    (s := Finset.range (m + 1)) (c := c) (e := e) he
  have hsign : -I * Real.sign (-1 : ℝ) = I := by
    rw [Real.sign_neg, Real.sign_one]
    push_cast
    rw [mul_neg_one, neg_neg]
  have hn0 : n = (-p : ℤ) := by omega
  have hfun : (fun t : ℝ => ∑ k ∈ Finset.range (m + 1),
      c k * ((t : ℂ) + (-1 : ℝ) * I) ^ (-e k : ℤ)) =
      fun t : ℝ => (1 + I * t) ^ n / (1 - I * t) ^ (n + 1) := by
    ext t
    rw [hn0]
    have hn1 : (-p : ℤ) + 1 = (1 - p : ℤ) := by omega
    rw [hn1, cayley_neg_eq p hp t]
    have hexp : (-p : ℤ) = (-(m + 1 : ℕ) : ℤ) := by rw [hm]
    have hv : (t : ℂ) + (-1 : ℝ) * I ≠ 0 :=
      coe_add_mul_I_ne_zero (by norm_num : (-1 : ℝ) ≠ 0) (t := t)
    have hpm : p - 1 = m := by omega
    rw [hexp, hpm, mul_assoc,
      shift_zpow_mul_zpow_neg_succ (u := I) (v := (-1 : ℝ) * I) m t hv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [c, e, I_sub_neg_one_mul, hexp]
    ac_rfl
  have hval : (-I * Real.sign (-1 : ℝ)) *
      ∑ k ∈ Finset.range (m + 1),
        c k * ((x : ℂ) + (-1 : ℝ) * I) ^ (-e k : ℤ) =
      I * ((1 + I * x) ^ n / (1 - I * x) ^ (n + 1)) := by
    rw [hsign, ← congrFun hfun x]
  rw [← hfun, ← hval]
  exact hH

/-- Synopsis 8.13: the principal value of `φₙ(t) = (1 + it)ⁿ/(1 - it)^{n+1}`, `n ∈ ℤ`, exists at
every `x` and `Hφₙ = -iφₙ` for `n ≥ 0`, `Hφₙ = iφₙ` for `n < 0`. GAPS entry 8.13; King,
*Hilbert Transforms*, Vol. 1, (4.337), p. 196 (extended to all `n`, see the reference guide). -/
theorem hasHilbertTransformAt_cayley (n : ℤ) (x : ℝ) :
    HasHilbertTransformAt (fun t : ℝ => (1 + I * t) ^ n / (1 - I * t) ^ (n + 1))
      ((if 0 ≤ n then -I else I) * ((1 + I * x) ^ n / (1 - I * x) ^ (n + 1))) x := by
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    have hif : (if 0 ≤ (n : ℤ) then (-I : ℂ) else I) = -I := by
      simp [Nat.cast_nonneg n]
    simpa [hif] using hasHilbertTransformAt_cayley_nonneg n x
  · have hn' : n < 0 := lt_of_not_ge hn
    have hif : (if 0 ≤ n then (-I : ℂ) else I) = I := by
      simp [hn]
    simpa [hif] using hasHilbertTransformAt_cayley_neg hn' x

/-- Synopsis 8.13: the functions `π^{-1/2} φₙ`, `n ∈ ℤ`, form an orthonormal basis of `L²(ℝ)`.
GAPS entry 8.13; King, *Hilbert Transforms*, Vol. 1, §4.17, (4.338)–(4.344), pp. 196–197. -/
theorem exists_orthonormal_cayley :
    ∃ v : ℤ → Lp ℂ 2 (volume : Measure ℝ),
      (∀ n, ⇑(v n) =ᵐ[volume]
        fun t : ℝ => ((√π)⁻¹ : ℂ) * ((1 + I * t) ^ n / (1 - I * t) ^ (n + 1))) ∧
      Orthonormal ℂ v ∧ (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤ := by
  sorry

end SFIT.Hilbert
