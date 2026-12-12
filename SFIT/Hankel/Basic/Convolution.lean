/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Hankel translation and convolution: definitions

The objects of synopsis 10.14 (Hankel convolution in Hirschman's normalization; Hirschman,
*Variation diminishing Hankel transforms*, J. Analyse Math. 8 (1960/61); Haimo, *Integral
equations associated with Hankel convolutions*, Trans. AMS 116 (1965)):

* the normalized Bessel function `𝔧_ν(z) = Γ(ν+1) ₀F̃₁(ν+1; -z²/4) = Γ(ν+1) (z/2)^{-ν} J_ν(z)`
  for `z ≠ 0`, entire in `z` with `𝔧_ν(0) = 1` when `Γ(ν+1) ≠ 0`;
* the measure `dm_ν = r^{2ν+1} dr / (2^ν Γ(ν+1))` on `(0, ∞)`;
* the normalized Hankel transform `f̃(k) = ∫ f(r) 𝔧_ν(kr) dm_ν(r)`;
* the triangle kernel `D_ν(x, y, z)`;
* the convolution `(f # g)(x) = ∫∫ f(y) g(z) D_ν(x, y, z) dm_ν(y) dm_ν(z)`.

## Main results

* `SFIT.Hankel.cpow_mul_besselJNormalized`: `(z/2)^ν 𝔧_ν(z) = Γ(ν+1) J_ν(z)`.
* `SFIT.Hankel.besselJNormalized_zero`: `𝔧_ν(0) = 1` when `Γ(ν+1) ≠ 0`.
* `SFIT.Hankel.besselJNormalized_neg`, `SFIT.Hankel.differentiable_besselJNormalized`,
  `SFIT.Hankel.besselJNormalized_eq_besselJ`, `SFIT.Hankel.hasSum_besselJNormalized`: evenness,
  entireness, the bridge `𝔧_ν(z) = Γ(ν+1) (z/2)^{-ν} J_ν(z)` and the power series.
* `SFIT.Hankel.hasDerivAt_besselJNormalized`, `SFIT.Hankel.hasDerivAt_deriv_besselJNormalized`:
  the first two complex derivatives.
* `SFIT.Hankel.deriv_deriv_besselJNormalized_add`: the Bessel equation
  `u'' + (2ν+1)/t u' = -λ² u` for `u(t) = 𝔧_ν(tλ)`.
* `SFIT.Hankel.hankelTriangleKernel_comm`: symmetry in the first two arguments.

GAPS 10.14 and 16.3–16.4 (the Bessel API is shared with the Weinstein transform).
-/

public section

open Complex MeasureTheory Set
open scoped Real

noncomputable section

namespace SFIT.Hankel

/-- The **normalized Bessel function** `𝔧_ν(z) = Γ(ν+1) ₀F̃₁(ν+1; -z²/4)` (synopsis 10.14), equal
to `Γ(ν+1) (z/2)^{-ν} J_ν(z)` for `z ≠ 0`. It is entire in `z`; at `ν ∈ {-1, -2, …}` it is `0`
because Mathlib's `Gamma` vanishes there. GAPS 10.14. -/
@[expose]
def besselJNormalized (ν z : ℂ) : ℂ :=
  Gamma (ν + 1) * regularizedHGFun 0 {ν + 1} (-(z / 2) ^ 2)

/-- The regularized hypergeometric formula for the normalized Bessel function, including zero.
GAPS 10.14, Synopsis 10.14. -/
theorem besselJNormalized_def (ν z : ℂ) :
    besselJNormalized ν z = Gamma (ν + 1) * regularizedHGFun 0 {ν + 1} (-(z / 2) ^ 2) :=
  rfl

/-- The bridge to Mathlib's Bessel function: `(z/2)^ν 𝔧_ν(z) = Γ(ν+1) J_ν(z)`.
GAPS and Synopsis 10.14. -/
theorem cpow_mul_besselJNormalized (ν z : ℂ) :
    (z / 2) ^ ν * besselJNormalized ν z = Gamma (ν + 1) * besselJ ν z := by
  rw [besselJNormalized_def, besselJ]
  ring

/-- `𝔧_ν(0) = 1` whenever `Γ(ν+1) ≠ 0`. GAPS and Synopsis 10.14. -/
theorem besselJNormalized_zero {ν : ℂ} (hν : Gamma (ν + 1) ≠ 0) : besselJNormalized ν 0 = 1 := by
  simp [besselJNormalized_def, regularizedHGFunCoeff, hν]

/-- The Hankel argument `-(z/2)²` equals `-z²/4`. GAPS 16.3, Synopsis 16.3. -/
theorem besselJNormalized_def' (α z : ℂ) :
    besselJNormalized α z = Gamma (α + 1) * regularizedHGFun 0 {α + 1} (-(z ^ 2 / 4)) := by
  rw [besselJNormalized_def, show -(z / 2) ^ 2 = -(z ^ 2 / 4) by ring]

/-- `𝔧_α` is even. Synopsis 16.3. GAPS 16.3. -/
@[simp]
theorem besselJNormalized_neg (α z : ℂ) : besselJNormalized α (-z) = besselJNormalized α z := by
  simp [besselJNormalized_def']

/-- `𝔧_α (0) = 1` for `re α > -1`. GAPS and Synopsis 16.3. -/
theorem besselJNormalized_zero_of_re {α : ℂ} (hα : -1 < α.re) :
    besselJNormalized α 0 = 1 :=
  besselJNormalized_zero (Gamma_ne_zero_of_re_pos (by simp; linarith))

/-- `𝔧_α` is entire. Synopsis 16.3. GAPS 16.3. -/
theorem differentiable_besselJNormalized (α : ℂ) : Differentiable ℂ (besselJNormalized α) := by
  intro z
  have h := (analyticAt_regularizedHGFun_zero (b := {α + 1}) (-(z ^ 2 / 4))).differentiableAt
  rw [funext (besselJNormalized_def' α)]
  exact (h.comp z (by fun_prop)).const_mul _

/-- Bridge to Mathlib's Bessel function: for `z ≠ 0`, `𝔧_α (z) = Γ(α+1) (z/2)^{-α} J_α (z)` with
the principal branch. Synopsis 16.3. GAPS 16.3. -/
theorem besselJNormalized_eq_besselJ (α : ℂ) {z : ℂ} (hz : z ≠ 0) :
    besselJNormalized α z = Gamma (α + 1) * (z / 2) ^ (-α) * besselJ α z := by
  have h2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have hne : (z / 2) ^ α ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    tauto
  rw [besselJNormalized_def', besselJ_def, mul_assoc, ← mul_assoc ((z / 2) ^ (-α)),
    cpow_neg, inv_mul_cancel₀ hne, one_mul]
  congr 2
  ring

/-- The power series of `𝔧_α` for every complex order and argument,
`𝔧_α (z) = Γ(α+1) ∑ (-1)^k (z/2)^{2k} / (k! Γ(α+k+1))`. Synopsis 16.3; GAPS entry 16.3(i);
Upadhyay–Sartaj, (4.15), p. 33. -/
theorem hasSum_besselJNormalized (α : ℂ) (z : ℂ) :
    HasSum (fun k : ℕ ↦ Gamma (α + 1) * ((-1) ^ k * (z / 2) ^ (2 * k) /
      (k.factorial * Gamma (α + k + 1)))) (besselJNormalized α z) := by
  have hsum := hasSum_regularizedHGFun (a := 0) (b := {α + 1}) (by simp) (-(z ^ 2 / 4))
  rw [besselJNormalized_def']
  refine (hsum.mul_left (Gamma (α + 1))).congr_fun fun k ↦ ?_
  have hpow : (-(z ^ 2 / 4)) ^ k = (-1) ^ k * (z / 2) ^ (2 * k) := by
    rw [show -(z ^ 2 / 4) = -((z / 2) ^ 2) by ring, neg_pow, ← pow_mul]
  rw [regularizedHGFunCoeff_zero_singleton, hpow,
    show α + 1 + k = α + k + 1 by ring, div_eq_mul_inv]
  congr 1
  exact mul_comm _ _

/-- The derivative of `₀F₁(; b; ·)` is `₀F₁(; b + 1; ·)`. Synopsis 16.4; GAPS entry 16.4. -/
theorem hasDerivAt_regularizedHGFun_zero_singleton (b z : ℂ) :
    HasDerivAt (regularizedHGFun 0 {b}) (regularizedHGFun 0 {b + 1} z) z := by
  have hdiff : DifferentiableAt ℂ (regularizedHGFun 0 {b}) z :=
    (analyticAt_regularizedHGFun_zero z).differentiableAt
  have hsum := hasSum_deriv_regularizedHGFun (a := 0) (b := {b}) (by simp) z
  have htarget := hasSum_regularizedHGFun (a := 0) (b := {b + 1}) (by simp) z
  have hcoeff (n : ℕ) : ((n : ℂ) + 1) * regularizedHGFunCoeff 0 {b} (n + 1) * z ^ n =
      regularizedHGFunCoeff 0 {b + 1} n * z ^ n := by
    rw [regularizedHGFunCoeff_zero_singleton, regularizedHGFunCoeff_zero_singleton]
    have hfac : ((n + 1).factorial : ℂ) = (n + 1 : ℂ) * n.factorial := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hfac, show b + ↑(n + 1) = b + 1 + ↑n by push_cast; ring]
    have ha : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp [ha]
  exact hdiff.hasDerivAt.congr_deriv (hsum.unique (htarget.congr_fun hcoeff))

/-- `d/dz (-z²/4) = -z/2`. Synopsis 16.4; GAPS entry 16.4. -/
private theorem hasDerivAt_neg_sq_div_four (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ -(w ^ 2 / 4)) (-(z / 2)) z := by
  refine (((hasDerivAt_pow 2 z).div_const (4 : ℂ)).neg).congr_deriv ?_
  ring

/-- Complex derivative of `𝔧_α`. Synopsis 16.4; GAPS entry 16.4. -/
theorem hasDerivAt_besselJNormalized (α z : ℂ) :
    HasDerivAt (besselJNormalized α)
      (Gamma (α + 1) * regularizedHGFun 0 {α + 2} (-(z ^ 2 / 4)) * -(z / 2)) z := by
  have hw := hasDerivAt_neg_sq_div_four z
  have hF := (hasDerivAt_regularizedHGFun_zero_singleton (α + 1) (-(z ^ 2 / 4))).comp z hw
  have hb : α + 1 + 1 = α + 2 := by ring
  rw [hb] at hF
  have hfun : (fun y ↦ Gamma (α + 1) * regularizedHGFun 0 {α + 1} (-(y ^ 2 / 4))) =
      besselJNormalized α := by
    ext y
    rw [besselJNormalized_def']
  rw [← hfun]
  exact (hF.const_mul (Gamma (α + 1))).congr_deriv (by ring)

/-- Second complex derivative of `𝔧_α`. Synopsis 16.4; GAPS entry 16.4. -/
theorem hasDerivAt_deriv_besselJNormalized (α z : ℂ) :
    HasDerivAt (deriv (besselJNormalized α))
      (Gamma (α + 1) * (regularizedHGFun 0 {α + 3} (-(z ^ 2 / 4)) * (z ^ 2 / 4) -
        regularizedHGFun 0 {α + 2} (-(z ^ 2 / 4)) / 2)) z := by
  have hfun : deriv (besselJNormalized α) = fun w ↦
      Gamma (α + 1) * regularizedHGFun 0 {α + 2} (-(w ^ 2 / 4)) * -(w / 2) := by
    ext w
    exact (hasDerivAt_besselJNormalized α w).deriv
  rw [hfun]
  set c : ℂ := Gamma (α + 1)
  set F : ℂ → ℂ := fun w ↦ regularizedHGFun 0 {α + 2} (-(w ^ 2 / 4))
  have hF : HasDerivAt F (regularizedHGFun 0 {α + 3} (-(z ^ 2 / 4)) * -(z / 2)) z := by
    have hb : α + 2 + 1 = α + 3 := by ring
    have hcomp := (hasDerivAt_regularizedHGFun_zero_singleton (α + 2)
      (-(z ^ 2 / 4))).comp z (hasDerivAt_neg_sq_div_four z)
    rw [hb] at hcomp
    have hfun : (regularizedHGFun 0 {α + 2} ∘ fun w ↦ -(w ^ 2 / 4)) = F := by
      ext w
      rfl
    rw [hfun] at hcomp
    exact hcomp.congr_deriv (by ring)
  have hlin : HasDerivAt (fun w : ℂ ↦ -(w / 2)) (-(1 / 2 : ℂ)) z := by
    refine ((hasDerivAt_id z).div_const (2 : ℂ)).neg.congr_deriv ?_
    ring
  have hmul := (hF.const_mul c).mul hlin
  refine hmul.congr_deriv ?_
  ring

/-- `d/ds ((s : ℂ) λ) = λ`. Synopsis 16.4; GAPS entry 16.4. -/
private theorem hasDerivAt_ofReal_mul_const (lam : ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (r : ℂ) * lam) lam s := by
  convert (HasDerivAt.ofReal_comp (hasDerivAt_id s)).mul_const lam using 1
  · ext r
    rfl
  · rw [Complex.ofReal_one, one_mul]

/-- Real derivative of `s ↦ 𝔧_α (s λ)`. Synopsis 16.4; GAPS entry 16.4. -/
theorem hasDerivAt_besselJNormalized_mul_real (α lam : ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ besselJNormalized α (r * lam))
      (lam * deriv (besselJNormalized α) ((s : ℂ) * lam)) s := by
  have hchain := ((differentiable_besselJNormalized α ((s : ℂ) * lam)).hasDerivAt.scomp s
    (hasDerivAt_ofReal_mul_const lam s))
  have hfun : (besselJNormalized α ∘ fun r : ℝ ↦ (r : ℂ) * lam) =
      fun r : ℝ ↦ besselJNormalized α (r * lam) := by
    ext r
    rfl
  rw [hfun] at hchain
  exact hchain.congr_deriv (by rw [smul_eq_mul])

/-- Real derivative of `s ↦ deriv 𝔧_α (s λ)`. Synopsis 16.4; GAPS entry 16.4. -/
theorem hasDerivAt_deriv_besselJNormalized_mul_real (α lam : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ deriv (besselJNormalized α) ((s : ℂ) * lam))
      (lam * deriv (deriv (besselJNormalized α)) ((t : ℂ) * lam)) t := by
  have hsec := hasDerivAt_deriv_besselJNormalized α ((t : ℂ) * lam)
  have hchain := hsec.scomp t (hasDerivAt_ofReal_mul_const lam t)
  have hfun : (deriv (besselJNormalized α) ∘ fun r : ℝ ↦ (r : ℂ) * lam) =
      fun r : ℝ ↦ deriv (besselJNormalized α) ((r : ℂ) * lam) := by
    ext r
    rfl
  rw [hfun] at hchain
  exact hchain.congr_deriv (by rw [smul_eq_mul, hsec.deriv])

/-- The Bessel equation for any real `α`, complex `λ` and `t > 0`, `u (t) = 𝔧_α (t λ)`
satisfies `u'' + (2α+1)/t u' = -λ² u`. Synopsis 16.4; GAPS entry 16.4; Upadhyay–Sartaj, (4.13),
p. 33. -/
theorem deriv_deriv_besselJNormalized_add (α : ℝ) (lam : ℂ) {t : ℝ}
    (ht : 0 < t) :
    deriv (deriv fun s : ℝ ↦ besselJNormalized α (s * lam)) t +
        (2 * α + 1) / t * deriv (fun s : ℝ ↦ besselJNormalized α (s * lam)) t =
      -lam ^ 2 * besselJNormalized α (t * lam) := by
  set z : ℂ := (t : ℂ) * lam with hz
  have hu'' : deriv (deriv fun s : ℝ ↦ besselJNormalized α (s * lam)) t =
      lam * (lam * deriv (deriv (besselJNormalized (α : ℂ))) z) := by
    have hfun : deriv (fun s : ℝ ↦ besselJNormalized α (s * lam)) =
        fun s : ℝ ↦ lam * deriv (besselJNormalized (α : ℂ)) ((s : ℂ) * lam) := by
      ext s
      exact (hasDerivAt_besselJNormalized_mul_real (α : ℂ) lam s).deriv
    rw [hfun, deriv_const_mul_field,
      (hasDerivAt_deriv_besselJNormalized_mul_real (α : ℂ) lam t).deriv, ← hz]
  rw [(hasDerivAt_besselJNormalized_mul_real (α : ℂ) lam t).deriv, ← hz, hu'', neg_mul,
    eq_neg_iff_add_eq_zero]
  have hf := (hasDerivAt_besselJNormalized (α : ℂ) z).deriv
  have hf' := (hasDerivAt_deriv_besselJNormalized (α : ℂ) z).deriv
  rw [hf, hf', besselJNormalized_def']
  set w : ℂ := -(z ^ 2 / 4) with hw
  set F0 : ℂ := regularizedHGFun 0 {(α : ℂ) + 1} w
  set F1 : ℂ := regularizedHGFun 0 {(α : ℂ) + 2} w
  set F2 : ℂ := regularizedHGFun 0 {(α : ℂ) + 3} w
  have hrel : F0 = ((α : ℂ) + 1) * F1 + w * F2 := by
    simpa [F0, F1, F2, w, show (α : ℂ) + 1 + 1 = (α : ℂ) + 2 by ring,
      show (α : ℂ) + 1 + 2 = (α : ℂ) + 3 by ring] using
      regularizedHGFun_zero_singleton_eq_mul_add_mul ((α : ℂ) + 1) w
  rw [hrel, hw, hz]
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp [ht0]
  ring

/-- The measure `dm_ν = r^{2ν+1} dr / (2^ν Γ(ν+1))` on `(0, ∞)` (synopsis 10.14). GAPS 10.14. -/
@[expose]
def hankelMeasure (ν : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun r =>
    ENNReal.ofReal (r ^ (2 * ν + 1) / (2 ^ ν * Real.Gamma (ν + 1)))

/-- The Hankel measure has density `r^{2ν+1}/(2^ν Γ(ν+1))` on the positive half-line.
GAPS 10.14, Synopsis 10.14. -/
theorem hankelMeasure_def (ν : ℝ) :
    hankelMeasure ν = (volume.restrict (Ioi 0)).withDensity fun r =>
      ENNReal.ofReal (r ^ (2 * ν + 1) / (2 ^ ν * Real.Gamma (ν + 1))) :=
  rfl

/-- The **normalized Hankel transform** `f̃(k) = ∫ f(r) 𝔧_ν(kr) dm_ν(r)` (synopsis 10.14), a
Bochner integral with the junk value `0` off integrability. GAPS 10.14. -/
@[expose]
def hankelTransformNormalized (ν : ℝ) (f : ℝ → ℂ) (k : ℝ) : ℂ :=
  ∫ r, besselJNormalized ν (k * r) * f r ∂hankelMeasure ν

/-- The normalized transform integrates `f(r) 𝔧_ν(kr)` against the Hankel measure.
GAPS 10.14, Synopsis 10.14. -/
theorem hankelTransformNormalized_def (ν : ℝ) (f : ℝ → ℂ) (k : ℝ) :
    hankelTransformNormalized ν f k = ∫ r, besselJNormalized ν (k * r) * f r ∂hankelMeasure ν :=
  rfl

/-- Heron's formula for the area of a triangle with sides `x, y, z`,
`Δ = ¼ ((x+y+z)(-x+y+z)(x-y+z)(x+y-z))^{1/2}`; it is `0` for degenerate or impossible sides.
GAPS and Synopsis 10.14. -/
@[expose]
def triangleArea (x y z : ℝ) : ℝ :=
  Real.sqrt ((x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z)) / 4

/-- Heron’s product gives the area of the triangle with sides `x, y, z`.
GAPS 10.14, Synopsis 10.14. -/
theorem triangleArea_def (x y z : ℝ) :
    triangleArea x y z =
      Real.sqrt ((x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z)) / 4 :=
  rfl

/-- The **Hankel triangle kernel** (synopsis 10.14):
`D_ν(x,y,z) = 2^{3ν-1} Γ(ν+1)² / (Γ(ν+½) √π) (xyz)^{-2ν} Δ(x,y,z)^{2ν-1}` for
`|x - y| < z < x + y`, and `0` otherwise. GAPS 10.14. -/
@[expose]
def hankelTriangleKernel (ν x y z : ℝ) : ℝ :=
  if |x - y| < z ∧ z < x + y then
    2 ^ (3 * ν - 1) * Real.Gamma (ν + 1) ^ 2 / (Real.Gamma (ν + 1 / 2) * Real.sqrt π) *
      (x * y * z) ^ (-2 * ν) * triangleArea x y z ^ (2 * ν - 1)
  else 0

/-- The kernel is a weighted power of the area inside the strict triangle inequalities.
GAPS 10.14, Synopsis 10.14. -/
theorem hankelTriangleKernel_def (ν x y z : ℝ) :
    hankelTriangleKernel ν x y z =
      if |x - y| < z ∧ z < x + y then
        2 ^ (3 * ν - 1) * Real.Gamma (ν + 1) ^ 2 / (Real.Gamma (ν + 1 / 2) * Real.sqrt π) *
          (x * y * z) ^ (-2 * ν) * triangleArea x y z ^ (2 * ν - 1)
      else 0 :=
  rfl

/-- Interchanging the first two sides preserves the triangle area.
GAPS 10.14, Synopsis 10.14. -/
theorem triangleArea_comm (x y z : ℝ) : triangleArea y x z = triangleArea x y z := by
  rw [triangleArea_def, triangleArea_def]
  congr 2
  ring

/-- The triangle kernel is symmetric in its first two arguments. GAPS and Synopsis 10.14. -/
theorem hankelTriangleKernel_comm (ν x y z : ℝ) :
    hankelTriangleKernel ν y x z = hankelTriangleKernel ν x y z := by
  rw [hankelTriangleKernel_def, hankelTriangleKernel_def, triangleArea_comm, abs_sub_comm,
    add_comm y x, mul_comm y x]

/-- The **Hankel convolution** (synopsis 10.14):
`(f # g)(x) = ∫∫ f(y) g(z) D_ν(x, y, z) dm_ν(z) dm_ν(y)`, an iterated Bochner integral with the
junk value `0` off integrability. GAPS 10.14. -/
@[expose]
def hankelConvolution (ν : ℝ) (f g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y, ∫ z, f y * g z * hankelTriangleKernel ν x y z ∂hankelMeasure ν ∂hankelMeasure ν

/-- Hankel convolution integrates `f(y) g(z)` against the triangle kernel and two radial measures.
GAPS 10.14, Synopsis 10.14. -/
theorem hankelConvolution_def (ν : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    hankelConvolution ν f g x =
      ∫ y, ∫ z, f y * g z * hankelTriangleKernel ν x y z ∂hankelMeasure ν ∂hankelMeasure ν :=
  rfl

end SFIT.Hankel
