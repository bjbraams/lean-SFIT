/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Radon.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import DLMF.OrthogonalPolynomials.Basic.Definitions

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.RealCharts

/-!
# Radon transforms of explicit and of radial functions

* `radonTransform_gaussian`: `R [e^{-a ‖x‖²}] (θ, p) = (π / a)^{(n-1)/2} e^{-a p²}` for
  `re a > 0` (GAPS entry 14.11), proved by slicing and Mathlib's Gaussian integral
  `integral_cexp_neg_mul_sq_norm` on the hyperplane `θ^⊥`.
* `radonTransform_indicator_ball`: the ball (14.11). The hypothesis
  `1 < finrank ℝ E ∨ |p| < a` excludes dimension one at `|p| ≥ a`, where the slice is
  empty but `Real.rpow` sends `0 ^ 0` to `1`.
* `radonTransform_rpow_sub_sq`, `radonTransform_add_sq_rpow`: the two Beta-type examples (14.11),
  proved by polar coordinates and `Complex.betaIntegral`.
* `radonTransform_hermite`: the Hermite example (14.11), admitted. It uses lean-DLMF's
  physicists' Hermite polynomials `DLMF.Confluent.hermitePolynomialHEval` (a definition).
* `radonTransform_radial`: the Radon transform of a radial function is proved to be the
  quadratic Weyl integral `|S^{n-2}| ∫_{r>|p|} (r²-p²)^{(n-3)/2} r f₀(r) dr`
  (GAPS entry 13.11).

Synopsis 14.11 and 13.11; GAPS entries 14.11 and 13.11. Natterer, §II.1, p. 12, and (1.4);
Rubin, §4.1, (4.1.12)–(4.1.15), pp. 124–125, and Lemma 4.17, p. 135; Deans in Poularikas,
§8.11, pp. 8-27–8-28.
-/

public noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace Real

namespace SFIT.Radon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The finite dimension of the hyperplane orthogonal to a unit vector. -/
theorem finrank_orthogonal_span_singleton_of_norm_eq_one {θ : E} (hθ : ‖θ‖ = 1) :
    Module.finrank ℝ (ℝ ∙ θ)ᗮ + 1 = Module.finrank ℝ E := by
  have hθ0 : θ ≠ 0 := by rintro rfl; simp at hθ
  rw [← Submodule.finrank_add_finrank_orthogonal (ℝ ∙ θ), finrank_span_singleton hθ0,
    add_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pythagoras for a point `p θ + y` with `y ⊥ θ` and `‖θ‖ = 1`. -/
theorem norm_smul_add_sq_of_mem_orthogonal {θ : E} (hθ : ‖θ‖ = 1) (p : ℝ) {y : E}
    (hy : y ∈ (ℝ ∙ θ)ᗮ) : ‖p • θ + y‖ ^ 2 = p ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left,
    (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hy, norm_smul, hθ,
    Real.norm_eq_abs, mul_one, sq_abs]
  ring

/-- The Radon transform of a complex Gaussian: for `re a > 0`, unit `θ` and every `p`,
`R [e^{-a ‖x‖²}] (θ, p) = (π / a)^{(n-1)/2} e^{-a p²}` with the principal branch.
Synopsis 14.11; GAPS entry 14.11; Natterer, §II.1, p. 12 (the synopsis has `a > 0`). -/
theorem radonTransform_gaussian {a : ℂ} (ha : 0 < a.re) {θ : E} (hθ : ‖θ‖ = 1) (p : ℝ) :
    radonTransform (fun x : E ↦ Complex.exp (-a * ‖x‖ ^ 2)) θ p =
      (π / a) ^ (((Module.finrank ℝ E : ℂ) - 1) / 2) * Complex.exp (-a * p ^ 2) := by
  rw [radonTransform_eq_integral_subtype]
  have h : ∀ y : (ℝ ∙ θ)ᗮ, Complex.exp (-a * (‖p • θ + (y : E)‖ : ℂ) ^ 2) =
      Complex.exp (-a * p ^ 2) * Complex.exp (-a * (‖y‖ : ℂ) ^ 2) := by
    intro y
    have := norm_smul_add_sq_of_mem_orthogonal hθ p y.2
    rw [← Complex.exp_add, ← Complex.ofReal_pow, this, Submodule.norm_coe]
    push_cast
    ring_nf
  simp_rw [h]
  rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sq_norm ha, mul_comm]
  congr 2
  rw [← finrank_orthogonal_span_singleton_of_norm_eq_one hθ]
  push_cast
  ring

/-- A zero-dimensional inner-product space has unit Haar measure. GAPS entry 14.11. -/
lemma real_volume_univ_of_finrank_eq_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (hV : Module.finrank ℝ V = 0) : (volume : Measure V).real Set.univ = 1 := by
  have hzero : ∀ v : V, v = 0 := (finrank_zero_iff_forall_zero (K := ℝ)).1 hV
  have hg := GaussianFourier.integral_cexp_neg_mul_sq_norm (V := V) (b := (1 : ℂ))
    (by simp : (0 : ℝ) < (1 : ℂ).re)
  have hfun : (fun v : V ↦ Complex.exp (-(1 : ℂ) * ‖v‖ ^ 2)) = fun _ ↦ (1 : ℂ) := by
    funext v
    rw [hzero v]
    simp [Complex.exp_zero]
  rw [hfun, integral_const] at hg
  have hdiv : ((0 : ℕ) : ℂ) / 2 = 0 := by
    push_cast
    ring
  rw [hV, hdiv, Complex.cpow_zero, Algebra.smul_def, mul_one] at hg
  exact Complex.ofReal_injective hg

/-- Real volume of the Euclidean unit ball. GAPS entry 14.11. -/
lemma real_volume_unitBall {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] :
    (volume : Measure V).real (Metric.ball (0 : V) 1) =
      √π ^ Module.finrank ℝ V /
        Real.Gamma ((Module.finrank ℝ V : ℝ) / 2 + 1) := by
  have hvol := InnerProductSpace.volume_ball (0 : V) (1 : ℝ)
  have hnn : 0 ≤ √π ^ Module.finrank ℝ V /
      Real.Gamma ((Module.finrank ℝ V : ℝ) / 2 + 1) := by
    refine div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) ?_
    exact (Real.Gamma_pos_of_pos (by positivity)).le
  rw [Measure.real, hvol, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal hnn]

/-- `d · vol(B) · Β(d/2, b) / 2` is the complex sphere factor `π^{d/2} Γ(b) / Γ(d/2 + b)`.
GAPS entry 14.11. -/
lemma sphereFactor_mul_betaIntegral {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {b : ℂ}
    (hb : 0 < b.re) :
    (Module.finrank ℝ V : ℂ) * ((volume : Measure V).real (Metric.ball 0 1) : ℂ) *
        Complex.betaIntegral ((Module.finrank ℝ V : ℂ) / 2) b / 2 =
      (π : ℂ) ^ ((Module.finrank ℝ V : ℂ) / 2) * Complex.Gamma b /
        Complex.Gamma ((Module.finrank ℝ V : ℂ) / 2 + b) := by
  set d : ℕ := Module.finrank ℝ V
  have hd : 0 < d := Module.finrank_pos
  have hhalf : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have hcast : (d : ℂ) / 2 = (((d : ℝ) / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  have hre : 0 < ((d : ℂ) / 2).re := by
    rw [hcast, Complex.ofReal_re]
    exact hhalf
  have hΓden : Complex.Gamma ((d : ℂ) / 2 + b) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos <| by
      rw [Complex.add_re]
      linarith
  have hbeta : Complex.betaIntegral ((d : ℂ) / 2) b =
      Complex.Gamma ((d : ℂ) / 2) * Complex.Gamma b /
        Complex.Gamma ((d : ℂ) / 2 + b) := by
    refine (eq_div_iff hΓden).mpr ?_
    rw [mul_comm, ← Complex.Gamma_mul_Gamma_eq_betaIntegral hre hb]
  have hΓδ : (Real.Gamma ((d : ℝ) / 2) : ℂ) = Complex.Gamma ((d : ℂ) / 2) := by
    rw [hcast, Complex.Gamma_ofReal]
  have hpi : ((√π ^ d : ℝ) : ℂ) = (π : ℂ) ^ ((d : ℂ) / 2) := by
    rw [← Real.rpow_natCast (√π) d, Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_nonneg]
    have hmul : (1 / 2 : ℝ) * (d : ℝ) = (d : ℝ) / 2 := by ring
    rw [hmul, Complex.ofReal_cpow Real.pi_nonneg, ← hcast]
  rw [real_volume_unitBall (V := V), Real.Gamma_add_one (s := (d : ℝ) / 2) hhalf.ne',
    Complex.ofReal_div, Complex.ofReal_mul, hΓδ, ← hcast, hpi, hbeta]
  set Γ1 : ℂ := Complex.Gamma ((d : ℂ) / 2)
  set Γb : ℂ := Complex.Gamma b
  set Γ2 : ℂ := Complex.Gamma ((d : ℂ) / 2 + b)
  set πd : ℂ := (π : ℂ) ^ ((d : ℂ) / 2)
  have hΓ1 : Γ1 ≠ 0 := by
    unfold Γ1
    exact Complex.Gamma_ne_zero_of_re_pos hre
  have hΓ2 : Γ2 ≠ 0 := by
    unfold Γ2
    exact hΓden
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hδ : (d : ℂ) / 2 ≠ 0 := div_ne_zero hd0 (by norm_num)
  field_simp [hΓ1, hΓ2, hd0, hδ]

/-- Real part of division by two. GAPS entry 14.11. -/
lemma div_two_re (z : ℂ) : (z / 2).re = z.re / 2 := by
  rw [div_eq_mul_one_div, ← Complex.ofReal_one, ← Complex.ofReal_ofNat (n := 2),
    ← Complex.ofReal_div, mul_comm, Complex.re_ofReal_mul, mul_comm, mul_one_div]

/-- The monomial weight `x ^ (m - 1)` produced by the substitution `u = x ^ 2`. GAPS entry 14.11. -/
lemma smul_rpow_monomial {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 0 < x) {z : ℂ} :
    (2 * x) • ((1 / 2 : ℝ) • ((x ^ 2) ^ (((m : ℝ) - 2) / 2) • z)) =
      (x ^ (m - 1) : ℝ) • z := by
  set e : ℝ := ((m : ℝ) - 2) / 2
  rw [smul_smul, smul_smul]
  have hmul : (2 * x) * (1 / 2) = x := by ring
  rw [hmul]
  refine congrArg (· • z) ?_
  have hexp : ((2 : ℕ) : ℝ) * e = (m : ℝ) - 2 := by
    unfold e
    push_cast
    ring
  have hsum : (1 : ℝ) + ((m : ℝ) - 2) = (m - 1 : ℕ) := by
    rw [Nat.cast_sub (Nat.succ_le_of_lt hm), Nat.cast_one]
    ring
  calc
    x * (x ^ 2) ^ e = x * (x ^ ((2 : ℕ) : ℝ)) ^ e := by rw [← Real.rpow_natCast]
    _ = x * x ^ (((2 : ℕ) : ℝ) * e) := by rw [← Real.rpow_mul hx.le]
    _ = x * x ^ ((m : ℝ) - 2) := by rw [hexp]
    _ = x ^ ((1 : ℝ) + ((m : ℝ) - 2)) := by
      nth_rw 1 [← Real.rpow_one x]
      rw [← Real.rpow_add hx]
    _ = x ^ (m - 1) := by rw [hsum, Real.rpow_natCast]

/-- The weight `2x` times the half-power cutoff is the monomial weight. GAPS entry 14.11. -/
lemma two_smul_rpow_cutoff {m : ℕ} (hm : 0 < m) {R x : ℝ} (hx : 0 < x) (hR : 0 < R) {s : ℂ} :
    (2 * x) • ((1 / 2 : ℝ) •
        (if x ^ 2 < R ^ 2 then (x ^ 2) ^ (((m : ℝ) - 2) / 2) •
          ((R ^ 2 - x ^ 2 : ℝ) : ℂ) ^ s else 0)) =
      (x ^ (m - 1) : ℝ) •
        (if x < R then ((R ^ 2 - x ^ 2 : ℝ) : ℂ) ^ s else 0) := by
  have hiff : x ^ 2 < R ^ 2 ↔ x < R := by
    rw [sq_lt_sq, abs_of_pos hx, abs_of_pos hR]
  by_cases hxR : x < R
  · rw [ite_eq_left (hiff.mpr hxR), ite_eq_left hxR]
    exact smul_rpow_monomial hm hx
  · rw [ite_eq_right (hiff.not.mpr hxR), ite_eq_right hxR]
    simp

/-- Scaling `u = R² t` in the cutoff radial integral. GAPS entry 14.11. -/
lemma half_smul_scaled_cutoff {m : ℕ} (_hm : 0 < m) {R2 t : ℝ} (hR2 : 0 < R2) (ht : 0 < t)
    {s : ℂ} :
    (R2 : ℝ) • ((1 / 2 : ℝ) •
        (if R2 * t < R2 then (R2 * t) ^ (((m : ℝ) - 2) / 2) •
          ((R2 - R2 * t : ℝ) : ℂ) ^ s else 0)) =
      if t < 1 then ((R2 : ℂ) ^ (s + (m : ℂ) / 2) / 2) *
          ((t : ℂ) ^ ((m : ℂ) / 2 - 1) * ((1 - t : ℝ) : ℂ) ^ s) else 0 := by
  have hiff : R2 * t < R2 ↔ t < 1 := by
    simpa [mul_one] using (mul_lt_mul_iff_of_pos_left hR2 : R2 * t < R2 * 1 ↔ t < 1)
  by_cases ht1 : t < 1
  · set e : ℝ := ((m : ℝ) - 2) / 2
    have he : (e : ℂ) = (m : ℂ) / 2 - 1 := by
      unfold e
      push_cast
      ring
    have he1 : (1 : ℝ) + e = (m : ℝ) / 2 := by
      unfold e
      ring
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
    have hR2c : (R2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR2.ne'
    rw [ite_eq_left (hiff.mpr ht1), ite_eq_left ht1]
    have hbase : R2 - R2 * t = R2 * (1 - t) := by ring
    have hpow : (R2 * t) ^ e = R2 ^ e * t ^ e := Real.mul_rpow hR2.le ht.le
    rw [hbase, hpow, smul_smul, smul_smul]
    have hRe : R2 * R2 ^ e = R2 ^ ((1 : ℝ) + e) := by
      nth_rw 1 [← Real.rpow_one R2]
      rw [← Real.rpow_add hR2]
    have hcoef : (R2 * (1 / 2)) * (R2 ^ e * t ^ e) =
        R2 ^ ((1 : ℝ) + e) * t ^ e / 2 := by
      calc
        (R2 * (1 / 2)) * (R2 ^ e * t ^ e) = (R2 * R2 ^ e) * t ^ e / 2 := by ring
        _ = R2 ^ ((1 : ℝ) + e) * t ^ e / 2 := by rw [hRe]
    have hm2 : (↑((m : ℝ) / 2) : ℂ) = (m : ℂ) / 2 := by
      rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat]
    have hscalar : (((R2 ^ ((m : ℝ) / 2) * t ^ e) / 2 : ℝ) : ℂ) =
        (R2 : ℂ) ^ ((m : ℂ) / 2) * (t : ℂ) ^ ((m : ℂ) / 2 - 1) / 2 := by
      rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_cpow hR2.le,
        Complex.ofReal_cpow ht.le, he, hm2, Complex.ofReal_ofNat]
    have hassoc : R2 ^ ((m : ℝ) / 2) * t ^ e / 2 =
        (R2 ^ ((m : ℝ) / 2) * t ^ e) / 2 := by ring
    rw [hcoef, he1, hassoc, Algebra.smul_def, Complex.coe_algebraMap, hscalar,
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hR2.le h1t]
    have hjoin : (R2 : ℂ) ^ ((m : ℂ) / 2) * (R2 : ℂ) ^ s =
        (R2 : ℂ) ^ (s + (m : ℂ) / 2) := by
      rw [mul_comm, ← Complex.cpow_add s ((m : ℂ) / 2) hR2c]
    calc
      ((R2 : ℂ) ^ ((m : ℂ) / 2) * (t : ℂ) ^ ((m : ℂ) / 2 - 1) / 2) *
          ((R2 : ℂ) ^ s * ((1 - t : ℝ) : ℂ) ^ s) =
          ((R2 : ℂ) ^ ((m : ℂ) / 2) * (R2 : ℂ) ^ s / 2) *
            ((t : ℂ) ^ ((m : ℂ) / 2 - 1) * ((1 - t : ℝ) : ℂ) ^ s) := by ring
      _ = ((R2 : ℂ) ^ (s + (m : ℂ) / 2) / 2) *
            ((t : ℂ) ^ ((m : ℂ) / 2 - 1) * ((1 - t : ℝ) : ℂ) ^ s) := by rw [hjoin]
  · rw [ite_eq_right ht1, ite_eq_right (hiff.not.mpr ht1)]
    simp

/-- The positive-half indicator of the cutoff Beta kernel is the unit-interval indicator.
GAPS entry 14.11. -/
lemma indicator_Ioi_ite_eq_Ioo (c : ℂ) (k : ℝ → ℂ) :
    (Ioi (0 : ℝ)).indicator (fun t ↦ if t < 1 then c * k t else 0) =
      (Ioo (0 : ℝ) 1).indicator (fun t ↦ c * k t) := by
  ext t
  by_cases ht0 : 0 < t
  · by_cases ht1 : t < 1
    · simp [indicator, ht0, ht1]
    · simp [indicator, ht0, ht1]
  · simp [indicator, ht0]

/-- The radial one-dimensional integral of `y ^ (m - 1) (R² - y²) ^ s` on `(0, R)`.
GAPS entry 14.11. -/
lemma integral_pow_smul_cpow_sub_sq {m : ℕ} (hm : 0 < m) {R : ℝ} (hR : 0 < R) {s : ℂ} :
    ∫ y in Ioi (0 : ℝ), (y ^ (m - 1) : ℝ) •
        (if y < R then ((R ^ 2 - y ^ 2 : ℝ) : ℂ) ^ s else 0) =
      ((R ^ 2 : ℝ) : ℂ) ^ (s + (m : ℂ) / 2) *
        Complex.betaIntegral ((m : ℂ) / 2) (s + 1) / 2 := by
  set R2 : ℝ := R ^ 2
  have hR2 : 0 < R2 := by
    unfold R2
    positivity
  let g : ℝ → ℂ := fun u ↦ (1 / 2 : ℝ) •
    (if u < R2 then u ^ (((m : ℝ) - 2) / 2) • ((R2 - u : ℝ) : ℂ) ^ s else 0)
  have hsub : ∫ y in Ioi 0, (y ^ (m - 1) : ℝ) •
      (if y < R then ((R2 - y ^ 2 : ℝ) : ℂ) ^ s else 0) = ∫ u in Ioi 0, g u := by
    rw [← integral_comp_rpow_Ioi_of_pos (g := g) (p := (2 : ℝ)) (by norm_num)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    have hone : (2 : ℝ) - 1 = 1 := by norm_num
    rw [hone, Real.rpow_one, Real.rpow_two]
    simpa [g, R2] using (two_smul_rpow_cutoff hm hx0 hR (s := s)).symm
  rw [hsub]
  have hscale : ∫ u in Ioi 0, g u = R2 • ∫ t in Ioi 0, g (R2 * t) := by
    symm
    simpa using integral_comp_mul_left_Ioi' g 0 hR2
  rw [hscale, ← integral_smul]
  set c : ℂ := (R2 : ℂ) ^ (s + (m : ℂ) / 2) / 2
  have hpt : ∫ t : ℝ in Ioi 0, R2 • g (R2 * t) =
      ∫ t : ℝ in Ioi 0, (if t < 1 then c *
        ((t : ℂ) ^ ((m : ℂ) / 2 - 1) * ((1 - t : ℝ) : ℂ) ^ s) else 0) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simpa [g, c] using half_smul_scaled_cutoff hm hR2 ht (s := s)
  rw [hpt, ← integral_indicator measurableSet_Ioi, indicator_Ioi_ite_eq_Ioo,
    integral_indicator measurableSet_Ioo, integral_const_mul]
  have hbeta : ∫ t in Ioo (0 : ℝ) 1,
      (t : ℂ) ^ ((m : ℂ) / 2 - 1) * ((1 - t : ℝ) : ℂ) ^ s =
      Complex.betaIntegral ((m : ℂ) / 2) (s + 1) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      setIntegral_congr_set (Ioo_ae_eq_Ioc : Ioo (0 : ℝ) 1 =ᵐ[volume] Ioc (0 : ℝ) 1)]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    have hs1 : (s + 1) - 1 = s := by ring
    rw [hs1, Complex.ofReal_sub, Complex.ofReal_one]
  rw [hbeta, div_mul_eq_mul_div]

/-- Integral of `(R² - ‖x‖²) ^ s` over the Euclidean ball, in positive dimension.
GAPS entry 14.11. -/
lemma integral_cpow_sub_normSq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {R : ℝ}
    (hR : 0 < R) {s : ℂ} (hs : -1 < s.re) :
    ∫ x : V, (if ‖x‖ < R then ((R ^ 2 - ‖x‖ ^ 2 : ℝ) : ℂ) ^ s else 0) =
      (π : ℂ) ^ ((Module.finrank ℝ V : ℂ) / 2) * Complex.Gamma (s + 1) /
        Complex.Gamma ((Module.finrank ℝ V : ℂ) / 2 + s + 1) *
        ((R ^ 2 : ℝ) : ℂ) ^ (s + (Module.finrank ℝ V : ℂ) / 2) := by
  set d : ℕ := Module.finrank ℝ V
  have hs1 : 0 < (s + 1).re := by
    rw [Complex.add_re, Complex.one_re]
    linarith
  let φ : ℝ → ℂ := fun r ↦ if r < R then ((R ^ 2 - r ^ 2 : ℝ) : ℂ) ^ s else 0
  have hφ : (fun x : V ↦ if ‖x‖ < R then ((R ^ 2 - ‖x‖ ^ 2 : ℝ) : ℂ) ^ s else 0) =
      fun x ↦ φ ‖x‖ := rfl
  rw [hφ, integral_fun_norm_addHaar (volume : Measure V) φ]
  rw [integral_pow_smul_cpow_sub_sq (Module.finrank_pos (R := ℝ)) hR (s := s)]
  rw [nsmul_eq_mul, Algebra.smul_def]
  have hd : Module.finrank ℝ V = d := rfl
  rw [hd, Complex.coe_algebraMap]
  have hsf := sphereFactor_mul_betaIntegral (V := V) (b := s + 1) hs1
  rw [hd] at hsf
  have hmul : (d : ℂ) * (((volume : Measure V).real (Metric.ball (0 : V) 1) : ℂ) *
        (((R ^ 2 : ℝ) : ℂ) ^ (s + (d : ℂ) / 2) *
          Complex.betaIntegral ((d : ℂ) / 2) (s + 1) / 2)) =
      ((d : ℂ) * ((volume : Measure V).real (Metric.ball (0 : V) 1) : ℂ) *
          Complex.betaIntegral ((d : ℂ) / 2) (s + 1) / 2) *
        ((R ^ 2 : ℝ) : ℂ) ^ (s + (d : ℂ) / 2) := by ring
  have harg : (d : ℂ) / 2 + (s + 1) = (d : ℂ) / 2 + s + 1 := by ring
  rw [hmul, hsf, harg]

/-- Integral of `(R² - ‖x‖²) ^ s` over the ball in every finite dimension. GAPS entry 14.11. -/
lemma integral_cpow_sub_normSq_all {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {R : ℝ} (hR : 0 < R) {s : ℂ}
    (hs : -1 < s.re) :
    ∫ x : V, (if ‖x‖ < R then ((R ^ 2 - ‖x‖ ^ 2 : ℝ) : ℂ) ^ s else 0) =
      (π : ℂ) ^ ((Module.finrank ℝ V : ℂ) / 2) * Complex.Gamma (s + 1) /
        Complex.Gamma ((Module.finrank ℝ V : ℂ) / 2 + s + 1) *
        ((R ^ 2 : ℝ) : ℂ) ^ (s + (Module.finrank ℝ V : ℂ) / 2) := by
  by_cases hnt : Nontrivial V
  · have : Nontrivial V := hnt
    exact integral_cpow_sub_normSq hR hs
  · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    have hfin : Module.finrank ℝ V = 0 := (Module.finrank_zero_iff (R := ℝ)).mpr ‹_›
    let : Unique V := uniqueOfSubsingleton (0 : V)
    have hdef : (default : V) = 0 := Subsingleton.elim _ _
    rw [integral_unique, real_volume_univ_of_finrank_eq_zero hfin, one_smul, hdef, hfin]
    rw [norm_zero, ite_eq_left hR, zero_pow (by norm_num : 2 ≠ 0), sub_zero, Nat.cast_zero,
      zero_div, Complex.cpow_zero, one_mul, zero_add, add_zero]
    have hΓ : Complex.Gamma (s + 1) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos <| by
        rw [Complex.add_re, Complex.one_re]
        linarith
    field_simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On the slice `p θ + y`, the cutoff power is the ball power of radius `R`. GAPS entry 14.11. -/
lemma rpow_slice_eq {a p R : ℝ} {θ y : E} (ha : 0 < a) (hθ : ‖θ‖ = 1) (hy : y ∈ (ℝ ∙ θ)ᗮ)
    (hR0 : 0 ≤ R) (hRsq : R ^ 2 = a ^ 2 - p ^ 2) {s : ℂ} :
    (if ‖p • θ + y‖ < a then ((a ^ 2 - ‖p • θ + y‖ ^ 2 : ℝ) : ℂ) ^ s else 0) =
      (if ‖y‖ < R then ((R ^ 2 - ‖y‖ ^ 2 : ℝ) : ℂ) ^ s else 0) := by
  have hnorm := norm_smul_add_sq_of_mem_orthogonal hθ p hy
  have hleft : ‖p • θ + y‖ < a ↔ ‖p • θ + y‖ ^ 2 < a ^ 2 := by
    rw [sq_lt_sq, abs_of_nonneg (norm_nonneg _), abs_of_pos ha]
  have hright : ‖y‖ < R ↔ ‖y‖ ^ 2 < R ^ 2 := by
    rw [sq_lt_sq, abs_of_nonneg (norm_nonneg _), abs_of_nonneg hR0]
  have hmid : ‖p • θ + y‖ ^ 2 < a ^ 2 ↔ ‖y‖ ^ 2 < R ^ 2 := by
    rw [hnorm, hRsq]
    constructor <;> intro h <;> linarith
  have hiff : ‖p • θ + y‖ < a ↔ ‖y‖ < R := hleft.trans (hmid.trans hright.symm)
  by_cases hyR : ‖y‖ < R
  · have hbase : a ^ 2 - ‖p • θ + y‖ ^ 2 = R ^ 2 - ‖y‖ ^ 2 := by
      rw [hnorm, hRsq]
      ring
    rw [ite_eq_left (hiff.mpr hyR), ite_eq_left hyR, hbase]
  · rw [ite_eq_right (hiff.not.mpr hyR), ite_eq_right hyR]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Outside `|p| < a` the slice of the cutoff power is empty. GAPS entry 14.11. -/
lemma rpow_slice_zero {a p : ℝ} (ha : 0 < a) {θ y : E} (hθ : ‖θ‖ = 1) (hy : y ∈ (ℝ ∙ θ)ᗮ)
    (hp : ¬ |p| < a) {s : ℂ} :
    (if ‖p • θ + y‖ < a then ((a ^ 2 - ‖p • θ + y‖ ^ 2 : ℝ) : ℂ) ^ s else 0) = 0 := by
  rw [ite_eq_right]
  intro hlt
  have hsq : ‖p • θ + y‖ ^ 2 < a ^ 2 := by
    rw [sq_lt_sq, abs_of_nonneg (norm_nonneg _), abs_of_pos ha]
    exact hlt
  rw [norm_smul_add_sq_of_mem_orthogonal hθ p hy] at hsq
  have hp2 : a ^ 2 ≤ p ^ 2 := by
    have hle : a ≤ |p| := not_lt.mp hp
    simpa [sq_abs] using pow_le_pow_left₀ ha.le hle 2
  have hy0 : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
  linarith [hy0]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The cutoff power depends on a subspace vector only through its norm. GAPS entry 14.11. -/
lemma cutoff_norm_coe {K : Submodule ℝ E} {R : ℝ} {s : ℂ} (y : K) :
    (if ‖(y : E)‖ < R then ((R ^ 2 - ‖(y : E)‖ ^ 2 : ℝ) : ℂ) ^ s else 0) =
      (if ‖y‖ < R then ((R ^ 2 - ‖y‖ ^ 2 : ℝ) : ℂ) ^ s else 0) := by
  by_cases hy : ‖y‖ < R
  · have hyE : ‖(y : E)‖ < R := by
      rw [Submodule.norm_coe]
      exact hy
    rw [ite_eq_left hyE, ite_eq_left hy, Submodule.norm_coe]
  · have hyE : ¬ ‖(y : E)‖ < R := by
      rw [Submodule.norm_coe]
      exact hy
    rw [ite_eq_right hyE, ite_eq_right hy]

/-- Real volume of a Euclidean ball of nonnegative radius, in positive dimension:
`vol(B_R) = R ^ m · (√π) ^ m / Γ(m / 2 + 1)`, with `m` the dimension. GAPS entry 14.11. -/
lemma real_volume_ball {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {R : ℝ}
    (hR : 0 ≤ R) :
    (volume : Measure V).real (Metric.ball (0 : V) R) =
      R ^ Module.finrank ℝ V *
        (√π ^ Module.finrank ℝ V /
          Real.Gamma ((Module.finrank ℝ V : ℝ) / 2 + 1)) := by
  have hvol := InnerProductSpace.volume_ball (0 : V) R
  have hnn : 0 ≤ √π ^ Module.finrank ℝ V /
      Real.Gamma ((Module.finrank ℝ V : ℝ) / 2 + 1) := by
    refine div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) ?_
    exact (Real.Gamma_pos_of_pos (by positivity)).le
  rw [Measure.real, hvol, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR,
    ENNReal.toReal_ofReal hnn]

/-- For `m + 1 = n` and `M ≥ 0`, `√M ^ m · (√π) ^ m / Γ(m / 2 + 1)` equals
`π ^ ((n - 1) / 2) / Γ((n + 1) / 2) · M ^ ((n - 1) / 2)`. GAPS entry 14.11. -/
lemma real_volume_ball_sqrt_factor {m n : ℕ} (hn : m + 1 = n) {M : ℝ} (hM : 0 ≤ M) :
    Real.sqrt M ^ m * (√π ^ m / Real.Gamma ((m : ℝ) / 2 + 1)) =
      π ^ (((n : ℝ) - 1) / 2) / Real.Gamma ((n + 1) / 2) *
        M ^ (((n : ℝ) - 1) / 2) := by
  have hcast : (m : ℝ) = (n : ℝ) - 1 := by
    rw [← hn]
    push_cast
    ring
  have hπ : √π ^ m = π ^ (((n : ℝ) - 1) / 2) := by
    rw [← Real.rpow_natCast (√π) m, Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_nonneg]
    have hmul : (1 / 2 : ℝ) * (m : ℝ) = ((n : ℝ) - 1) / 2 := by
      rw [hcast]
      ring
    rw [hmul]
  have hMpow : Real.sqrt M ^ m = M ^ (((n : ℝ) - 1) / 2) := by
    rw [← Real.rpow_natCast (Real.sqrt M) m, Real.sqrt_eq_rpow, ← Real.rpow_mul hM]
    have hmul : (1 / 2 : ℝ) * (m : ℝ) = ((n : ℝ) - 1) / 2 := by
      rw [hcast]
      ring
    rw [hmul]
  have hΓ : (m : ℝ) / 2 + 1 = (n + 1) / 2 := by
    rw [hcast]
    ring
  rw [hπ, hMpow, hΓ]
  exact mul_comm _ _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The slice of the indicator of the Euclidean ball of radius `a` at height `p` is the
indicator of the ball of radius `√(a² - p²)₊` in the hyperplane. GAPS entry 14.11. -/
lemma indicator_ball_slice {a p : ℝ} (ha : 0 < a) {θ : E} (hθ : ‖θ‖ = 1)
    (y : (ℝ ∙ θ)ᗮ) :
    ((Metric.ball (0 : E) a).indicator (1 : E → ℝ)) (p • θ + y) =
      ((Metric.ball (0 : (ℝ ∙ θ)ᗮ)
            (Real.sqrt (max (a ^ 2 - p ^ 2) 0))).indicator
        (1 : (ℝ ∙ θ)ᗮ → ℝ)) y := by
  set M : ℝ := max (a ^ 2 - p ^ 2) 0
  set R : ℝ := Real.sqrt M
  have hRsq : R ^ 2 = M := Real.sq_sqrt (le_max_right _ _)
  have hiff : ‖p • θ + (y : E)‖ < a ↔ ‖y‖ < R := by
    rw [← sq_lt_sq₀ (norm_nonneg _) ha.le,
      ← sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
      norm_smul_add_sq_of_mem_orthogonal hθ p y.2, Submodule.norm_coe, hRsq, add_comm,
      ← lt_sub_iff_add_lt, lt_max_iff]
    exact (or_iff_left (not_lt.mpr (sq_nonneg _))).symm
  have hmem : p • θ + (y : E) ∈ Metric.ball (0 : E) a ↔
      y ∈ Metric.ball (0 : (ℝ ∙ θ)ᗮ) R := by
    rw [mem_ball_zero_iff, mem_ball_zero_iff]
    exact hiff
  exact indicator_eq_indicator hmem rfl

/-- The Radon transform of the indicator of the ball of radius `a > 0`: for unit `θ`,
`R 1_{B_a} (θ, p) = π^{(n-1)/2} / Γ((n+1)/2) · (a² - p²)_+^{(n-1)/2}`, provided `n > 1` or
`|p| < a`. In dimension one at `|p| ≥ a` the slice is empty, while `Real.rpow` sends `0 ^ 0`
to `1`. Synopsis 14.11; GAPS entry 14.11; Rubin, (4.1.12), p. 124. -/
theorem radonTransform_indicator_ball {a : ℝ} (ha : 0 < a) {θ : E} (hθ : ‖θ‖ = 1) (p : ℝ)
    (hslice : 1 < Module.finrank ℝ E ∨ |p| < a) :
    radonTransform ((Metric.ball (0 : E) a).indicator (1 : E → ℝ)) θ p =
      π ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) / Real.Gamma ((Module.finrank ℝ E + 1) / 2) *
        (max (a ^ 2 - p ^ 2) 0) ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) := by
  rw [radonTransform_eq_integral_subtype]
  by_cases hm : Module.finrank ℝ (ℝ ∙ θ)ᗮ = 0
  · have : Subsingleton (ℝ ∙ θ)ᗮ := (Module.finrank_zero_iff (R := ℝ)).mp hm
    let : Unique (ℝ ∙ θ)ᗮ := uniqueOfSubsingleton 0
    have hn := finrank_orthogonal_span_singleton_of_norm_eq_one hθ
    have hn1 : Module.finrank ℝ E = 1 := by
      rw [← hn, hm]
    have hp : |p| < a := hslice.resolve_left (by
      rw [hn1]
      exact lt_irrefl _)
    rw [integral_unique, real_volume_univ_of_finrank_eq_zero hm, one_smul]
    have h0 : (default : (ℝ ∙ θ)ᗮ) = 0 := Subsingleton.elim _ _
    have hmem : p • θ ∈ Metric.ball (0 : E) a := by
      rw [mem_ball_zero_iff, norm_smul, hθ, mul_one, Real.norm_eq_abs]
      exact hp
    rw [h0, Submodule.coe_zero, add_zero, indicator_of_mem hmem, Pi.one_apply]
    have hexp : ((Module.finrank ℝ E : ℝ) - 1) / 2 = 0 := by
      rw [hn1]
      ring
    have hΓ : (Module.finrank ℝ E + 1) / 2 = (1 : ℝ) := by
      rw [hn1]
      ring
    rw [hexp, hΓ, Real.rpow_zero, Real.rpow_zero, Real.Gamma_one, div_one, mul_one]
  · have : Nontrivial (ℝ ∙ θ)ᗮ :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (Nat.pos_of_ne_zero hm)
    simp_rw [indicator_ball_slice ha hθ]
    rw [integral_indicator_one measurableSet_ball, real_volume_ball (Real.sqrt_nonneg _)]
    exact real_volume_ball_sqrt_factor
      (finrank_orthogonal_span_singleton_of_norm_eq_one hθ) (le_max_right _ _)

/-- The Radon transform of `(a² - ‖x‖²)_+^{λ/2 - 1}`: for `a > 0`, `re λ > 0`, unit `θ` and
`|p| < a`, it equals `c_λ (a² - p²)^{(λ + n - 3)/2}` with
`c_λ = π^{(n-1)/2} Γ(λ/2) / Γ((λ + n - 1)/2)`; for `|p| ≥ a` it vanishes. Synopsis 14.11; GAPS
entry 14.11; Rubin, (4.1.14), p. 125. -/
theorem radonTransform_rpow_sub_sq {a : ℝ} (ha : 0 < a) {lam : ℂ} (hl : 0 < lam.re) {θ : E}
    (hθ : ‖θ‖ = 1) (p : ℝ) :
    radonTransform (fun x : E ↦ if ‖x‖ < a then ((a ^ 2 - ‖x‖ ^ 2 : ℝ) : ℂ) ^ (lam / 2 - 1)
        else 0) θ p =
      if |p| < a then (π : ℂ) ^ (((Module.finrank ℝ E : ℂ) - 1) / 2) * Complex.Gamma (lam / 2) /
          Complex.Gamma ((lam + Module.finrank ℝ E - 1) / 2) *
          ((a ^ 2 - p ^ 2 : ℝ) : ℂ) ^ ((lam + Module.finrank ℝ E - 3) / 2)
        else 0 := by
  rw [radonTransform_eq_integral_subtype]
  by_cases hp : |p| < a
  · rw [ite_eq_left hp]
    have hsq : p ^ 2 < a ^ 2 := by
      rw [sq_lt_sq, abs_of_pos ha]
      exact hp
    set R : ℝ := Real.sqrt (a ^ 2 - p ^ 2)
    have hR : 0 < R := Real.sqrt_pos.mpr (sub_pos.mpr hsq)
    have hRsq : R ^ 2 = a ^ 2 - p ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hsq.le)
    set s : ℂ := lam / 2 - 1
    have hs : -1 < s.re := by
      unfold s
      rw [Complex.sub_re, div_two_re, Complex.one_re]
      linarith
    have hslice (y : (ℝ ∙ θ)ᗮ) :
        (if ‖p • θ + (y : E)‖ < a then
            ((a ^ 2 - ‖p • θ + (y : E)‖ ^ 2 : ℝ) : ℂ) ^ s else 0) =
          (if ‖(y : E)‖ < R then ((R ^ 2 - ‖(y : E)‖ ^ 2 : ℝ) : ℂ) ^ s else 0) :=
      rpow_slice_eq ha hθ y.2 hR.le hRsq
    simp_rw [hslice, cutoff_norm_coe]
    rw [integral_cpow_sub_normSq_all (V := (ℝ ∙ θ)ᗮ) hR hs]
    have hn := finrank_orthogonal_span_singleton_of_norm_eq_one hθ
    set d : ℕ := Module.finrank ℝ (ℝ ∙ θ)ᗮ
    set n : ℕ := Module.finrank ℝ E
    have hd : (d : ℂ) = (n : ℂ) - 1 := by
      rw [← hn]
      push_cast
      ring
    have hs1 : s + 1 = lam / 2 := by
      unfold s
      ring
    have hden : (d : ℂ) / 2 + s + 1 = (lam + n - 1) / 2 := by
      rw [hd]
      unfold s
      ring
    have hexp : s + (d : ℂ) / 2 = (lam + n - 3) / 2 := by
      rw [hd]
      unfold s
      ring
    rw [hs1, hden, hexp, hd, hRsq]
  · rw [ite_eq_right hp]
    have hzero (y : (ℝ ∙ θ)ᗮ) :
        (if ‖p • θ + (y : E)‖ < a then
            ((a ^ 2 - ‖p • θ + (y : E)‖ ^ 2 : ℝ) : ℂ) ^ (lam / 2 - 1) else 0) = 0 :=
      rpow_slice_zero ha hθ y.2 hp
    simp_rw [hzero, integral_zero]

/-- The chart `u ↦ u / (1 - u)` turns the second Beta kernel into the first.
GAPS entry 14.11. -/
lemma abs_deriv_smul_cpow_one_add {a b : ℂ} {u : ℝ} (hu0 : 0 ≤ u) (hu : u < 1) :
    |((1 - u) ^ 2)⁻¹| • (((u / (1 - u) : ℝ) : ℂ) ^ (a - 1) *
        (((1 + u / (1 - u) : ℝ) : ℂ) ^ (-(a + b)))) =
      (u : ℂ) ^ (a - 1) * ((1 - u : ℝ) : ℂ) ^ (b - 1) := by
  set δ : ℝ := 1 - u
  have hδ : 0 < δ := by
    unfold δ
    linarith
  have hbase : (1 : ℝ) + u / δ = δ⁻¹ := by
    unfold δ
    field_simp
    ring
  have habs : |((δ ^ 2)⁻¹)| = (δ ^ 2)⁻¹ := abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))
  rw [habs, Algebra.smul_def, Complex.coe_algebraMap, hbase]
  have hdiv : ((u / δ : ℝ) : ℂ) ^ (a - 1) =
      (u : ℂ) ^ (a - 1) / (δ : ℂ) ^ (a - 1) := by
    rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hu0 hδ.le]
  have hinv : ((δ⁻¹ : ℝ) : ℂ) ^ (-(a + b)) = (δ : ℂ) ^ (a + b) := by
    rw [Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hδ.le, Complex.cpow_neg, inv_inv]
  have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have hexp : -(2 : ℂ) + -(a - 1) + (a + b) = b - 1 := by ring
  rw [hdiv, hinv, Complex.ofReal_inv, Complex.ofReal_pow, ← Complex.cpow_natCast,
    ← Complex.cpow_neg, div_eq_mul_inv, ← Complex.cpow_neg]
  calc
    (δ : ℂ) ^ (-(2 : ℂ)) * ((u : ℂ) ^ (a - 1) * (δ : ℂ) ^ (-(a - 1)) * (δ : ℂ) ^ (a + b)) =
        (u : ℂ) ^ (a - 1) *
          ((δ : ℂ) ^ (-(2 : ℂ)) * (δ : ℂ) ^ (-(a - 1)) * (δ : ℂ) ^ (a + b)) := by ring
    _ = (u : ℂ) ^ (a - 1) * (δ : ℂ) ^ (b - 1) := by
      rw [← Complex.cpow_add (-(2 : ℂ)) (-(a - 1)) hδc, ← Complex.cpow_add _ (a + b) hδc, hexp]
    _ = (u : ℂ) ^ (a - 1) * ((1 - u : ℝ) : ℂ) ^ (b - 1) := by
      unfold δ
      rfl

/-- Euler's second Beta integral for a complex integrand. GAPS entry 14.11. -/
lemma integral_cpow_mul_one_add_cpow (a b : ℂ) :
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (a - 1) * ((1 + x : ℝ) : ℂ) ^ (-(a + b)) =
      Complex.betaIntegral a b := by
  have hchart : (fun u : ℝ => u / (1 - u)) '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
    rw [TauCeti.image_div_one_sub_Ioo (u0 := 0) zero_lt_one]
    norm_num
  rw [← hchart, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun u hu => (TauCeti.hasDerivAt_div_one_sub (ne_of_lt hu.2)).hasDerivWithinAt)
      (TauCeti.strictMonoOn_div_one_sub.injOn.mono Ioo_subset_Iio_self),
    setIntegral_congr_fun measurableSet_Ioo (fun u hu => abs_deriv_smul_cpow_one_add hu.1.le hu.2)]
  rw [Complex.betaIntegral, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    setIntegral_congr_set (Ioo_ae_eq_Ioc : Ioo (0 : ℝ) 1 =ᵐ[volume] Ioc (0 : ℝ) 1)]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  rw [Complex.ofReal_sub, Complex.ofReal_one]

/-- The weight `2x` times the half-power of `v + x²` is the monomial weight. GAPS entry 14.11. -/
lemma two_smul_rpow_add {m : ℕ} (hm : 0 < m) {v x : ℝ} (hx : 0 < x) {w : ℂ} :
    (2 * x) • ((1 / 2 : ℝ) •
        ((x ^ 2) ^ (((m : ℝ) - 2) / 2) • ((v + x ^ 2 : ℝ) : ℂ) ^ w)) =
      (x ^ (m - 1) : ℝ) • ((v + x ^ 2 : ℝ) : ℂ) ^ w :=
  smul_rpow_monomial hm hx

/-- Scaling `u = v t` in the radial integral of `(v + u) ^ w`. GAPS entry 14.11. -/
lemma half_smul_scaled_add {m : ℕ} (_hm : 0 < m) {v t : ℝ} (hv : 0 < v) (ht : 0 < t) {w : ℂ} :
    (v : ℝ) • ((1 / 2 : ℝ) •
        ((v * t) ^ (((m : ℝ) - 2) / 2) • ((v + v * t : ℝ) : ℂ) ^ w)) =
      ((v : ℂ) ^ (w + (m : ℂ) / 2) / 2) *
        ((t : ℂ) ^ ((m : ℂ) / 2 - 1) * ((1 + t : ℝ) : ℂ) ^ w) := by
  set e : ℝ := ((m : ℝ) - 2) / 2
  have he : (e : ℂ) = (m : ℂ) / 2 - 1 := by
    unfold e
    push_cast
    ring
  have he1 : (1 : ℝ) + e = (m : ℝ) / 2 := by
    unfold e
    ring
  have h1t : 0 ≤ 1 + t := by positivity
  have hvc : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  have hbase : v + v * t = v * (1 + t) := by ring
  have hpow : (v * t) ^ e = v ^ e * t ^ e := Real.mul_rpow hv.le ht.le
  rw [hbase, hpow, smul_smul, smul_smul]
  have hRe : v * v ^ e = v ^ ((1 : ℝ) + e) := by
    nth_rw 1 [← Real.rpow_one v]
    rw [← Real.rpow_add hv]
  have hcoef : (v * (1 / 2)) * (v ^ e * t ^ e) = v ^ ((1 : ℝ) + e) * t ^ e / 2 := by
    calc
      (v * (1 / 2)) * (v ^ e * t ^ e) = (v * v ^ e) * t ^ e / 2 := by ring
      _ = v ^ ((1 : ℝ) + e) * t ^ e / 2 := by rw [hRe]
  have hm2 : (↑((m : ℝ) / 2) : ℂ) = (m : ℂ) / 2 := by
    rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  have hscalar : (((v ^ ((m : ℝ) / 2) * t ^ e) / 2 : ℝ) : ℂ) =
      (v : ℂ) ^ ((m : ℂ) / 2) * (t : ℂ) ^ ((m : ℂ) / 2 - 1) / 2 := by
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_cpow hv.le,
      Complex.ofReal_cpow ht.le, he, hm2, Complex.ofReal_ofNat]
  have hassoc : v ^ ((m : ℝ) / 2) * t ^ e / 2 = (v ^ ((m : ℝ) / 2) * t ^ e) / 2 := by
    ring
  rw [hcoef, he1, hassoc, Algebra.smul_def, Complex.coe_algebraMap, hscalar,
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hv.le h1t]
  have hjoin : (v : ℂ) ^ ((m : ℂ) / 2) * (v : ℂ) ^ w = (v : ℂ) ^ (w + (m : ℂ) / 2) := by
    rw [mul_comm, ← Complex.cpow_add w ((m : ℂ) / 2) hvc]
  calc
    ((v : ℂ) ^ ((m : ℂ) / 2) * (t : ℂ) ^ ((m : ℂ) / 2 - 1) / 2) *
        ((v : ℂ) ^ w * ((1 + t : ℝ) : ℂ) ^ w) =
        ((v : ℂ) ^ ((m : ℂ) / 2) * (v : ℂ) ^ w / 2) *
          ((t : ℂ) ^ ((m : ℂ) / 2 - 1) * ((1 + t : ℝ) : ℂ) ^ w) := by ring
    _ = ((v : ℂ) ^ (w + (m : ℂ) / 2) / 2) *
          ((t : ℂ) ^ ((m : ℂ) / 2 - 1) * ((1 + t : ℝ) : ℂ) ^ w) := by rw [hjoin]

/-- The radial one-dimensional integral of `y ^ (m - 1) (v + y²) ^ w`. GAPS entry 14.11. -/
lemma integral_pow_smul_cpow_add_sq {m : ℕ} (hm : 0 < m) {v : ℝ} (hv : 0 < v) {w : ℂ} :
    ∫ y in Ioi (0 : ℝ), (y ^ (m - 1) : ℝ) • ((v + y ^ 2 : ℝ) : ℂ) ^ w =
      (v : ℂ) ^ (w + (m : ℂ) / 2) *
        Complex.betaIntegral ((m : ℂ) / 2) (-w - (m : ℂ) / 2) / 2 := by
  let g : ℝ → ℂ := fun u ↦
    (1 / 2 : ℝ) • (u ^ (((m : ℝ) - 2) / 2) • ((v + u : ℝ) : ℂ) ^ w)
  have hsub : ∫ y in Ioi 0, (y ^ (m - 1) : ℝ) • ((v + y ^ 2 : ℝ) : ℂ) ^ w =
      ∫ u in Ioi 0, g u := by
    rw [← integral_comp_rpow_Ioi_of_pos (g := g) (p := (2 : ℝ)) (by norm_num)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    have hone : (2 : ℝ) - 1 = 1 := by norm_num
    rw [hone, Real.rpow_one, Real.rpow_two]
    simpa [g] using (two_smul_rpow_add hm hx0 (v := v) (w := w)).symm
  rw [hsub]
  have hscale : ∫ u in Ioi 0, g u = v • ∫ t in Ioi 0, g (v * t) := by
    symm
    simpa using integral_comp_mul_left_Ioi' g 0 hv
  rw [hscale, ← integral_smul]
  set c : ℂ := (v : ℂ) ^ (w + (m : ℂ) / 2) / 2
  have hpt : ∫ t : ℝ in Ioi 0, v • g (v * t) =
      ∫ t : ℝ in Ioi 0, c * ((t : ℂ) ^ ((m : ℂ) / 2 - 1) * ((1 + t : ℝ) : ℂ) ^ w) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simpa [g, c] using half_smul_scaled_add hm hv ht (w := w)
  have hwexp : w = -((m : ℂ) / 2 + (-w - (m : ℂ) / 2)) := by ring
  rw [hpt, integral_const_mul]
  conv_lhs =>
    arg 2
    arg 2
    ext t
    rw [hwexp]
  rw [integral_cpow_mul_one_add_cpow, div_mul_eq_mul_div]

/-- Integral of `(v + ‖x‖²) ^ w` over a positive-dimensional Euclidean space. GAPS entry 14.11. -/
lemma integral_cpow_add_normSq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {v : ℝ}
    (hv : 0 < v) {w : ℂ} (hw : 0 < (-w - (Module.finrank ℝ V : ℂ) / 2).re) :
    ∫ x : V, ((v + ‖x‖ ^ 2 : ℝ) : ℂ) ^ w =
      (π : ℂ) ^ ((Module.finrank ℝ V : ℂ) / 2) *
        Complex.Gamma (-w - (Module.finrank ℝ V : ℂ) / 2) / Complex.Gamma (-w) *
        (v : ℂ) ^ (w + (Module.finrank ℝ V : ℂ) / 2) := by
  set d : ℕ := Module.finrank ℝ V
  let φ : ℝ → ℂ := fun r ↦ ((v + r ^ 2 : ℝ) : ℂ) ^ w
  have hφ : (fun x : V ↦ ((v + ‖x‖ ^ 2 : ℝ) : ℂ) ^ w) = fun x ↦ φ ‖x‖ := rfl
  rw [hφ, integral_fun_norm_addHaar (volume : Measure V) φ]
  rw [integral_pow_smul_cpow_add_sq (Module.finrank_pos (R := ℝ)) hv]
  rw [nsmul_eq_mul, Algebra.smul_def]
  have hd : Module.finrank ℝ V = d := rfl
  rw [hd, Complex.coe_algebraMap]
  have hsf := sphereFactor_mul_betaIntegral (V := V)
    (b := -w - (d : ℂ) / 2) hw
  rw [hd] at hsf
  have harg : (d : ℂ) / 2 + (-w - (d : ℂ) / 2) = -w := by ring
  have hmul : (d : ℂ) * (((volume : Measure V).real (Metric.ball (0 : V) 1) : ℂ) *
        ((v : ℂ) ^ (w + (d : ℂ) / 2) *
          Complex.betaIntegral ((d : ℂ) / 2) (-w - (d : ℂ) / 2) / 2)) =
      ((d : ℂ) * ((volume : Measure V).real (Metric.ball (0 : V) 1) : ℂ) *
          Complex.betaIntegral ((d : ℂ) / 2) (-w - (d : ℂ) / 2) / 2) *
        (v : ℂ) ^ (w + (d : ℂ) / 2) := by ring
  rw [hmul, hsf, harg]

/-- Integral of `(v + ‖x‖²) ^ w` in every finite dimension. GAPS entry 14.11. -/
lemma integral_cpow_add_normSq_all {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {v : ℝ} (hv : 0 < v) {w : ℂ}
    (hw : 0 < (-w - (Module.finrank ℝ V : ℂ) / 2).re) :
    ∫ x : V, ((v + ‖x‖ ^ 2 : ℝ) : ℂ) ^ w =
      (π : ℂ) ^ ((Module.finrank ℝ V : ℂ) / 2) *
        Complex.Gamma (-w - (Module.finrank ℝ V : ℂ) / 2) / Complex.Gamma (-w) *
        (v : ℂ) ^ (w + (Module.finrank ℝ V : ℂ) / 2) := by
  by_cases hnt : Nontrivial V
  · have : Nontrivial V := hnt
    exact integral_cpow_add_normSq hv hw
  · have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    have hfin : Module.finrank ℝ V = 0 := (Module.finrank_zero_iff (R := ℝ)).mpr ‹_›
    let : Unique V := uniqueOfSubsingleton (0 : V)
    have hdef : (default : V) = 0 := Subsingleton.elim _ _
    rw [integral_unique, real_volume_univ_of_finrank_eq_zero hfin, one_smul, hdef, hfin]
    rw [norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Nat.cast_zero, zero_div, sub_zero,
      Complex.cpow_zero, one_mul, add_zero]
    have heq : -w = -w - (Module.finrank ℝ V : ℂ) / 2 := by
      rw [hfin, Nat.cast_zero, zero_div, sub_zero]
    have hΓ : Complex.Gamma (-w) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos <| by
      rw [heq]
      exact hw
    field_simp

/-- The Radon transform of `(u + ‖x‖²)^{-(λ + n - 1)/2}`: for `u > 0`, `re λ > 0`, unit `θ` and
every `p`, it equals `c_λ (u + p²)^{-λ/2}` with
`c_λ = π^{(n-1)/2} Γ(λ/2) / Γ((λ + n - 1)/2)`. Synopsis 14.11; GAPS entry 14.11; Rubin,
(4.1.15), p. 125. -/
theorem radonTransform_add_sq_rpow {u : ℝ} (hu : 0 < u) {lam : ℂ} (hl : 0 < lam.re) {θ : E}
    (hθ : ‖θ‖ = 1) (p : ℝ) :
    radonTransform (fun x : E ↦ ((u + ‖x‖ ^ 2 : ℝ) : ℂ) ^ (-(lam + Module.finrank ℝ E - 1) / 2))
        θ p =
      (π : ℂ) ^ (((Module.finrank ℝ E : ℂ) - 1) / 2) * Complex.Gamma (lam / 2) /
          Complex.Gamma ((lam + Module.finrank ℝ E - 1) / 2) *
        ((u + p ^ 2 : ℝ) : ℂ) ^ (-lam / 2) := by
  rw [radonTransform_eq_integral_subtype]
  have hnorm (y : (ℝ ∙ θ)ᗮ) :
      u + ‖p • θ + (y : E)‖ ^ 2 = u + p ^ 2 + ‖(y : E)‖ ^ 2 := by
    rw [norm_smul_add_sq_of_mem_orthogonal hθ p y.2]
    ring
  simp_rw [hnorm, Submodule.norm_coe]
  have hn := finrank_orthogonal_span_singleton_of_norm_eq_one hθ
  set d : ℕ := Module.finrank ℝ (ℝ ∙ θ)ᗮ
  set n : ℕ := Module.finrank ℝ E
  have hd : (d : ℂ) = (n : ℂ) - 1 := by
    rw [← hn]
    push_cast
    ring
  set v : ℝ := u + p ^ 2
  have hv : 0 < v := by
    unfold v
    positivity
  set w : ℂ := -(lam + (n : ℂ) - 1) / 2
  have hw : 0 < (-w - (d : ℂ) / 2).re := by
    have hw' : -w - (d : ℂ) / 2 = lam / 2 := by
      rw [hd]
      unfold w
      ring
    rw [hw', div_two_re]
    linarith
  have hb : -w - (d : ℂ) / 2 = lam / 2 := by
    rw [hd]
    unfold w
    ring
  have hden : -w = (lam + (n : ℂ) - 1) / 2 := by
    unfold w
    ring
  have hexp : w + (d : ℂ) / 2 = -lam / 2 := by
    rw [hd]
    unfold w
    ring
  rw [integral_cpow_add_normSq_all (V := (ℝ ∙ θ)ᗮ) hv hw, hb, hden, hexp, hd]

/-- The Radon transform of a Hermite function in the plane: on `E = EuclideanSpace ℝ (Fin 2)`,
for `θ = (cos φ, sin φ)`, `l, k ≥ 0`, `c > 0` and every `p`,
`R [H_l(c x₁) H_k(c x₂) e^{-c² ‖x‖²}] (θ, p) = √π / c · cos^l φ sin^k φ H_{l+k}(c p) e^{-c² p²}`
with physicists' Hermite polynomials. Synopsis 14.11; GAPS entry 14.11; Deans in Poularikas,
§8.11, p. 8-28. -/
theorem radonTransform_hermite (l k : ℕ) {c : ℝ} (hc : 0 < c) (φ p : ℝ) :
    radonTransform (fun x : EuclideanSpace ℝ (Fin 2) ↦
        DLMF.Confluent.hermitePolynomialHEval l (c * x 0) *
          DLMF.Confluent.hermitePolynomialHEval k (c * x 1) *
          Complex.exp (-((c : ℂ) ^ 2 * ‖x‖ ^ 2)))
        (EuclideanSpace.equiv (Fin 2) ℝ |>.symm ![Real.cos φ, Real.sin φ]) p =
      ((Real.sqrt π / c : ℝ) : ℂ) * Real.cos φ ^ l * Real.sin φ ^ k *
        DLMF.Confluent.hermitePolynomialHEval (l + k) (c * p) *
        Complex.exp (-((c : ℂ) ^ 2 * p ^ 2)) := by
  sorry

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For unit `θ` and `y` orthogonal to `θ`, `‖p θ + y‖ = √(p² + ‖y‖²)`. GAPS entry 13.11. -/
theorem norm_smul_add_eq_sqrt_of_mem_orthogonal {θ : E} (hθ : ‖θ‖ = 1) (p : ℝ) {y : E}
    (hy : y ∈ (ℝ ∙ θ)ᗮ) :
    ‖p • θ + y‖ = Real.sqrt (p ^ 2 + ‖y‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (p • θ + y)),
    norm_smul_add_sq_of_mem_orthogonal hθ p hy]

/-- The map `t ↦ √(p² + t²)` sends `(0, ∞)` onto `(|p|, ∞)`. GAPS entry 13.11. -/
lemma sqrt_add_sq_image_Ioi (p : ℝ) :
    (fun t : ℝ => Real.sqrt (p ^ 2 + t ^ 2)) '' Ioi 0 = Ioi |p| := by
  ext r
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht0 : 0 < t := ht
    rw [mem_Ioi, ← Real.sqrt_sq_eq_abs p]
    exact Real.sqrt_lt_sqrt (sq_nonneg p) (by nlinarith [sq_pos_of_pos ht0])
  · intro hr
    have hr0 : |p| < r := hr
    have hrpos : 0 < r := lt_of_le_of_lt (abs_nonneg p) hr0
    have hlt : p ^ 2 < r ^ 2 := by
      rw [← sq_abs]
      exact (sq_lt_sq₀ (abs_nonneg p) hrpos.le).2 hr0
    refine ⟨Real.sqrt (r ^ 2 - p ^ 2), ?_, ?_⟩
    · rw [mem_Ioi, Real.sqrt_pos]
      linarith
    · have hnn : 0 ≤ r ^ 2 - p ^ 2 := by linarith
      dsimp
      rw [Real.sq_sqrt hnn]
      have : p ^ 2 + (r ^ 2 - p ^ 2) = r ^ 2 := by ring
      rw [this, Real.sqrt_sq hrpos.le]

/-- In positive dimension, `d` times the unit-ball volume is the sphere area
`2 π^{d/2} / Γ(d/2)`. GAPS entry 13.11. -/
lemma finrank_mul_volume_unitBall_eq_sphereArea {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [Nontrivial V] :
    (Module.finrank ℝ V : ℝ) * (volume : Measure V).real (Metric.ball (0 : V) 1) =
      2 * π ^ ((Module.finrank ℝ V : ℝ) / 2) /
        Real.Gamma ((Module.finrank ℝ V : ℝ) / 2) := by
  have hhalf : (0 : ℝ) < (Module.finrank ℝ V : ℝ) / 2 := by
    have hd : 0 < Module.finrank ℝ V := Module.finrank_pos
    positivity
  rw [real_volume_unitBall (V := V), Real.Gamma_add_one hhalf.ne', Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast Real.pi_nonneg]
  field_simp
  exact div_self (by exact_mod_cast (Module.finrank_pos (R := ℝ) (M := V)).ne')

/-- Derivative of `t ↦ √(p² + t²)` at `ρ > 0`. GAPS entry 13.11. -/
lemma hasDerivAt_sqrt_sq_add {p ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun t : ℝ => Real.sqrt (p ^ 2 + t ^ 2))
      (ρ / Real.sqrt (p ^ 2 + ρ ^ 2)) ρ := by
  have hne : p ^ 2 + ρ ^ 2 ≠ 0 := by positivity
  have hs : Real.sqrt (p ^ 2 + ρ ^ 2) ≠ 0 := by positivity
  convert ((hasDerivAt_pow 2 ρ).const_add (p ^ 2)).sqrt hne using 1
  field_simp [pow_one, hs]
  ring

/-- The chain-rule factor of `ρ ↦ √(p² + ρ²)` times the slice weight equals `ρ ^ (n - 2)`.
GAPS entry 13.11. -/
lemma sqrt_sq_add_deriv_mul_sliceWeight {p ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 2 ≤ n) :
    |ρ / Real.sqrt (p ^ 2 + ρ ^ 2)| *
        ((Real.sqrt (p ^ 2 + ρ ^ 2) ^ 2 - p ^ 2) ^ (((n : ℝ) - 3) / 2) *
          Real.sqrt (p ^ 2 + ρ ^ 2)) =
      ρ ^ (n - 2) := by
  set s : ℝ := Real.sqrt (p ^ 2 + ρ ^ 2)
  have hs : 0 < s := by
    have hsdef : s = Real.sqrt (p ^ 2 + ρ ^ 2) := rfl
    rw [hsdef]
    exact Real.sqrt_pos.mpr (by positivity)
  rw [abs_of_nonneg (div_nonneg hρ.le (Real.sqrt_nonneg _))]
  have hsq : s ^ 2 - p ^ 2 = ρ ^ 2 := by
    have hsdef : s = Real.sqrt (p ^ 2 + ρ ^ 2) := rfl
    rw [hsdef, Real.sq_sqrt (by positivity)]
    ring
  rw [hsq]
  set c : ℝ := (ρ ^ 2) ^ (((n : ℝ) - 3) / 2)
  have hcancel : ρ / s * (c * s) = ρ * c := by
    have hs0 : s ≠ 0 := hs.ne'
    calc
      ρ / s * (c * s) = (ρ * s⁻¹) * (c * s) := by rw [div_eq_mul_inv]
      _ = ρ * (s⁻¹ * (c * s)) := by rw [mul_assoc]
      _ = ρ * (c * (s⁻¹ * s)) := by rw [mul_left_comm s⁻¹ c s]
      _ = ρ * (c * 1) := by rw [inv_mul_cancel₀ hs0]
      _ = ρ * c := by rw [mul_one]
  rw [hcancel]
  have hpow : (ρ ^ 2) ^ (((n : ℝ) - 3) / 2) = ρ ^ ((n : ℝ) - 3) := by
    rw [← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ.le]
    congr 1
    ring
  dsimp only [c]
  rw [hpow]
  have hmul : ρ * ρ ^ ((n : ℝ) - 3) = ρ ^ (1 : ℝ) * ρ ^ ((n : ℝ) - 3) := by
    rw [Real.rpow_one]
  rw [hmul, ← Real.rpow_add hρ]
  have hexp : (1 : ℝ) + ((n : ℝ) - 3) = (n - 2 : ℕ) := by
    rw [Nat.cast_sub hn]
    ring
  rw [hexp, Real.rpow_natCast]

/-- The substitution `r = √(p² + ρ²)` turns the radial monomial on `(0, ∞)` into the slice
weight on `(|p|, ∞)`. GAPS entry 13.11. -/
lemma integral_pow_smul_comp_sqrt_add_sq {p : ℝ} {n : ℕ} (hn : 2 ≤ n) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ → F) :
    ∫ ρ in Ioi (0 : ℝ), ρ ^ (n - 2) • g (Real.sqrt (p ^ 2 + ρ ^ 2)) =
      ∫ r in Ioi |p|,
        ((r ^ 2 - p ^ 2) ^ (((n : ℝ) - 3) / 2) * r) • g r := by
  let ψ : ℝ → ℝ := fun t => Real.sqrt (p ^ 2 + t ^ 2)
  let ψ' : ℝ → ℝ := fun t => t / Real.sqrt (p ^ 2 + t ^ 2)
  let w : ℝ → F := fun r =>
    ((r ^ 2 - p ^ 2) ^ (((n : ℝ) - 3) / 2) * r) • g r
  have hderiv : ∀ ρ ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ (ψ' ρ) (Ioi 0) ρ := by
    intro ρ hρ
    exact (hasDerivAt_sqrt_sq_add hρ).hasDerivWithinAt
  have hmono : StrictMonoOn ψ (Ioi 0) := by
    intro a ha b hb hab
    exact Real.sqrt_lt_sqrt (by positivity)
      (by linarith [(sq_lt_sq₀ ha.le hb.le).2 hab])
  have hint := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv
    hmono.injOn w
  rw [sqrt_add_sq_image_Ioi p] at hint
  rw [hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
  dsimp only [ψ, ψ', w]
  rw [smul_smul, ← sqrt_sq_add_deriv_mul_sliceWeight hρ hn]

/-- The Radon transform of a radial function: for `n ≥ 2`, `f (x) = f₀ (‖x‖)` with
`∫_{‖x‖ > a} ‖f (x)‖ ‖x‖⁻¹ dx < ∞` for every `a > 0`, and unit `θ`, for almost every `p`
`R f (θ, p) = |S^{n-2}| ∫_{|p|}^∞ (r² - p²)^{(n-3)/2} r f₀ (r) dr`, with
`|S^{n-2}| = 2 π^{(n-1)/2} / Γ((n-1)/2)`; this is `π^{(n-1)/2} I^{(n-1)/2}_{-,2} f₀ (|p|)`, and the
Abel transform for `n = 2`. Synopsis 13.11; GAPS entry 13.11; Rubin, Lemma 4.17, p. 135; Deans
in Poularikas, §8.11, (8.126), p. 8-27. -/
theorem radonTransform_radial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hn : 2 ≤ Module.finrank ℝ E) {f₀ : ℝ → F}
    (hf : ∀ a > 0, IntegrableOn (fun x : E ↦ ‖x‖⁻¹ • f₀ ‖x‖) {x | a < ‖x‖})
    {θ : E} (hθ : ‖θ‖ = 1) :
    ∀ᵐ p : ℝ, radonTransform (fun x ↦ f₀ ‖x‖) θ p =
      (2 * π ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) /
          Real.Gamma (((Module.finrank ℝ E : ℝ) - 1) / 2)) •
        ∫ r in Ioi |p|, ((r ^ 2 - p ^ 2) ^ (((Module.finrank ℝ E : ℝ) - 3) / 2) * r) • f₀ r := by
  -- `hf` is Rubin's tail condition (GAPS 13.11). Both sides are Bochner integrals, so the
  -- identity holds for every `p`: the two sides vanish together when the slice is not integrable.
  have _hf := hf
  refine Filter.Eventually.of_forall fun p ↦ ?_
  rw [radonTransform_eq_integral_subtype]
  simp_rw [fun y : (ℝ ∙ θ)ᗮ ↦ norm_smul_add_eq_sqrt_of_mem_orthogonal hθ p y.2,
    Submodule.norm_coe]
  have hrank : 0 < Module.finrank ℝ (ℝ ∙ θ)ᗮ := by
    have hdim := finrank_orthogonal_span_singleton_of_norm_eq_one hθ
    omega
  have : Nontrivial (ℝ ∙ θ)ᗮ := Module.nontrivial_of_finrank_pos hrank
  have hexp : Module.finrank ℝ (ℝ ∙ θ)ᗮ - 1 = Module.finrank ℝ E - 2 := by
    have hdim := finrank_orthogonal_span_singleton_of_norm_eq_one hθ
    omega
  rw [integral_fun_norm_addHaar (volume : Measure (ℝ ∙ θ)ᗮ)
    (fun ρ ↦ f₀ (Real.sqrt (p ^ 2 + ρ ^ 2)))]
  simp_rw [hexp]
  rw [integral_pow_smul_comp_sqrt_add_sq hn f₀, ← smul_assoc, nsmul_eq_mul,
    finrank_mul_volume_unitBall_eq_sphereArea (V := (ℝ ∙ θ)ᗮ)]
  have hc : (Module.finrank ℝ (ℝ ∙ θ)ᗮ : ℝ) = (Module.finrank ℝ E : ℝ) - 1 := by
    have hdim := finrank_orthogonal_span_singleton_of_norm_eq_one hθ
    have hcast : (Module.finrank ℝ (ℝ ∙ θ)ᗮ : ℝ) + 1 = (Module.finrank ℝ E : ℝ) := by
      exact_mod_cast hdim
    linarith
  rw [hc]

end SFIT.Radon
