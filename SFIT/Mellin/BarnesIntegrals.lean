/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import DLMFMathlib.Analysis.Complex.BarnesContour
public import DLMF.Bessel.Basic.Definitions
import DLMF.Gamma.Integrals.ExponentialMellin
import DLMF.Gamma.Integrals.BarnesIntegrals
import DLMF.Gamma.BarnesContours.FirstLemmaTools
import DLMF.Gamma.Integrals.BarnesSecondContour

/-!
# Basic Mellin–Barnes integrals and Barnes' lemmas

The Mellin–Barnes integrals of `e^{-z}`, `Γ(a)(1+z)^{-a}`, `Γ(a+b) z^a (1+z)^{-a-b}` and
`2 z^{(a+b)/2} K_{a-b}(2√z)` on vertical lines, and Barnes' first and second lemmas on
separating contours. Separating contours are lean-DLMF's `Complex.BarnesContour`
(DLMFMathlib), whose `integral` is the sum of the Bochner integrals over the lower tail, the
central deformation and the upper tail; every evaluation also asserts `IsIntegrable`. Existence
of a separating contour when the pole families are disjoint is lean-DLMF's
`Complex.nonempty_barnesContour`. The vertical-line integrals are written
`(2π)⁻¹ ∫ g(c + iτ) dτ`, which is `(2πi)⁻¹ ∫_{(c)} g(s) ds`. Principal powers throughout.

GAPS.md, entries 7.3 and 7.5 (synopsis 7.3, 7.5, 7.6): PK, (3.3.1)–(3.3.6), pp. 89–90,
§3.4.1, (3.4.8)–(3.4.9), pp. 104–105; Andrews–Askey–Roy, Theorems 2.4.2–2.4.3.

## Main results

* `SFIT.Mellin.integral_Gamma_mul_cpow_neg`: `e^{-z}` for `Re z > 0` (proved, from lean-DLMF).
* `SFIT.Mellin.integral_Gamma_add_mul_Gamma_sub_mul_rpow`: the beta integral for real
  `x > 0` (proved, from lean-DLMF); `..._cpow` for `z` in the slit plane (admitted).
* `SFIT.Mellin.integral_Gamma_mul_Gamma_sub_mul_rpow`: `Γ(a)(1+x)^{-a}` for real `x > 0`
  (proved); `..._cpow` in the slit plane depends on the admitted complex beta integral.
* `SFIT.Mellin.integral_Gamma_add_mul_Gamma_add_mul_cpow`: the Macdonald integral (admitted).
* `SFIT.Mellin.barnes_first_lemma`: Barnes' first lemma on separating contours (proved, from
  lean-DLMF); `SFIT.Mellin.barnes_first_lemma_vertical` on a straight line (proved).
* `SFIT.Mellin.barnes_second_lemma`: Barnes' second lemma (proved, from lean-DLMF).
-/

public section

open Set MeasureTheory Complex

namespace SFIT.Mellin

/-- The Mellin–Barnes integral of the exponential (GAPS entry 7.3 (i); synopsis 7.3): for
`c > 0` and `Re z > 0`, `e^{-z} = (2π)⁻¹ ∫ Γ(c + iτ) z^{-(c+iτ)} dτ`. PK, (3.3.1), p. 89.
From lean-DLMF's `DLMF.Gamma.integral_Gamma_mul_cpow_neg`. -/
theorem integral_Gamma_mul_cpow_neg {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 < z.re) :
    (2 * Real.pi)⁻¹ * ∫ τ : ℝ, Gamma (c + τ * I) * z ^ (-(c + τ * I)) = cexp (-z) := by
  rw [DLMF.Gamma.integral_Gamma_mul_cpow_neg hc hz]
  have hπ : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)
  push_cast
  field_simp

/-- The Mellin–Barnes beta integral for real argument (GAPS entry 7.3 (iii); synopsis 7.3):
for `-Re a < c < Re b` and `x > 0`,
`(2π)⁻¹ ∫ Γ(c + iτ + a) Γ(b - c - iτ) x^{-(c+iτ)} dτ = Γ(a+b) x^a (1+x)^{-a-b}`. PK, (3.3.6),
p. 90. From lean-DLMF's `DLMF.Gamma.mellin_barnes_beta`. -/
theorem integral_Gamma_add_mul_Gamma_sub_mul_rpow {a b : ℂ} {c : ℝ} (ha : -a.re < c)
    (hb : c < b.re) {x : ℝ} (hx : 0 < x) :
    (2 * Real.pi)⁻¹ * ∫ τ : ℝ, Gamma (c + τ * I + a) * Gamma (b - (c + τ * I)) *
        (x : ℂ) ^ (-(c + τ * I)) =
      Gamma (a + b) * (x : ℂ) ^ a * (1 + (x : ℂ)) ^ (-(a + b)) := by
  have h := DLMF.Gamma.mellin_barnes_beta (a := a) (b := b) hx ha hb
  simp only [mul_comm I] at h
  push_cast
  rw [cpow_neg, ← div_eq_mul_inv, ← h, one_div]

/-- The Mellin–Barnes beta integral (GAPS entry 7.3 (iii); synopsis 7.3): for
`-Re a < c < Re b` and `z` in the slit plane,
`(2π)⁻¹ ∫ Γ(c + iτ + a) Γ(b - c - iτ) z^{-(c+iτ)} dτ = Γ(a+b) z^a (1+z)^{-a-b}`. PK, (3.3.6),
p. 90. Extends `integral_Gamma_add_mul_Gamma_sub_mul_rpow` by analytic continuation in `z`. -/
theorem integral_Gamma_add_mul_Gamma_sub_mul_cpow {a b : ℂ} {c : ℝ}
    (ha : -a.re < c) (hb : c < b.re) {z : ℂ} (hz : z ∈ slitPlane) :
    (2 * Real.pi)⁻¹ * ∫ τ : ℝ, Gamma (c + τ * I + a) * Gamma (b - (c + τ * I)) *
        z ^ (-(c + τ * I)) = Gamma (a + b) * z ^ a * (1 + z) ^ (-(a + b)) := by
  sorry

/-- The Mellin–Barnes integral of `(1+z)^{-a}` (GAPS entry 7.3 (ii); synopsis 7.3): for
`0 < c < Re a` and `z` in the slit plane,
`Γ(a)(1+z)^{-a} = (2π)⁻¹ ∫ Γ(c + iτ) Γ(a - c - iτ) z^{-(c+iτ)} dτ`. PK, (3.3.5), p. 90. The
case `0` of `integral_Gamma_add_mul_Gamma_sub_mul_cpow`. -/
theorem integral_Gamma_mul_Gamma_sub_mul_cpow {a : ℂ} {c : ℝ} (hc : 0 < c) (ha : c < a.re)
    {z : ℂ} (hz : z ∈ slitPlane) :
    (2 * Real.pi)⁻¹ * ∫ τ : ℝ, Gamma (c + τ * I) * Gamma (a - (c + τ * I)) *
        z ^ (-(c + τ * I)) = Gamma a * (1 + z) ^ (-a) := by
  have h := integral_Gamma_add_mul_Gamma_sub_mul_cpow (a := 0) (b := a) (by simpa using hc) ha hz
  simpa using h

/-- The Mellin–Barnes integral of `(1+x)^{-a}` for real `x > 0` (GAPS entry 7.3 (ii); synopsis
7.3), proved from the real beta integral. -/
theorem integral_Gamma_mul_Gamma_sub_mul_rpow {a : ℂ} {c : ℝ} (hc : 0 < c) (ha : c < a.re)
    {x : ℝ} (hx : 0 < x) :
    (2 * Real.pi)⁻¹ * ∫ τ : ℝ, Gamma (c + τ * I) * Gamma (a - (c + τ * I)) *
        (x : ℂ) ^ (-(c + τ * I)) = Gamma a * (1 + (x : ℂ)) ^ (-a) := by
  have h := integral_Gamma_add_mul_Gamma_sub_mul_rpow (a := 0) (b := a) (by simpa using hc) ha hx
  simpa using h

/-- The Mellin–Barnes integral of the Macdonald function (GAPS entry 7.3 (iv); synopsis 7.3): for
`c > max(-Re a, -Re b)` and `z` in the slit plane,
`(2π)⁻¹ ∫ Γ(c + iτ + a) Γ(c + iτ + b) z^{-(c+iτ)} dτ = 2 z^{(a+b)/2} K_{a-b}(2 z^{1/2})`, with
lean-DLMF's `DLMF.Bessel.besselK`. PK, (3.3.35), p. 97. -/
theorem integral_Gamma_add_mul_Gamma_add_mul_cpow {a b : ℂ} {c : ℝ}
    (ha : -a.re < c) (hb : -b.re < c) {z : ℂ} (hz : z ∈ slitPlane) :
    (2 * Real.pi)⁻¹ * ∫ τ : ℝ, Gamma (c + τ * I + a) * Gamma (c + τ * I + b) *
        z ^ (-(c + τ * I)) =
      2 * z ^ ((a + b) / 2) * DLMF.Bessel.besselK (a - b) (2 * z ^ (1 / 2 : ℂ)) := by
  sorry

/-- **Barnes' first lemma** (GAPS entry 7.5 (i); synopsis 7.5): on every separating contour `C`
for the left families `a, b` and the right families `c, d`, the integrand
`Γ(a+s) Γ(b+s) Γ(c-s) Γ(d-s)` is integrable and
`(2πi)⁻¹ ∫_C = Γ(a+c) Γ(a+d) Γ(b+c) Γ(b+d) / Γ(a+b+c+d)` (both sides `0` when `a+b+c+d` is a
non-positive integer, by `x / 0 = 0`). The existence of `C` encodes that none of
`a+c, a+d, b+c, b+d` is a non-positive integer. PK, (3.4.8), p. 104. From lean-DLMF's
`DLMF.Gamma.BarnesFirst.isIntegrable_kernel` and `integral_kernel_div_eq`. -/
theorem barnes_first_lemma {a b c d : ℂ} (C : BarnesContour ![a, b] ![c, d]) :
    C.IsIntegrable (fun s => Gamma (a + s) * Gamma (b + s) * Gamma (c - s) * Gamma (d - s)) ∧
      C.integral (fun s => Gamma (a + s) * Gamma (b + s) * Gamma (c - s) * Gamma (d - s)) /
          (2 * Real.pi * I) =
        Gamma (a + c) * Gamma (a + d) * Gamma (b + c) * Gamma (b + d) /
          Gamma (a + b + c + d) :=
  ⟨DLMF.Gamma.BarnesFirst.isIntegrable_kernel C, DLMF.Gamma.BarnesFirst.integral_kernel_div_eq C⟩

/-- Barnes' first lemma on the imaginary axis (GAPS entry 7.5 (i); synopsis 7.5): for
`a, b, c, d` with positive real parts,
`(2π)⁻¹ ∫ Γ(a+iτ) Γ(b+iτ) Γ(c-iτ) Γ(d-iτ) dτ = Γ(a+c) Γ(a+d) Γ(b+c) Γ(b+d) / Γ(a+b+c+d)`.
From lean-DLMF's `DLMF.Gamma.mellin_barnes_four`. -/
theorem barnes_first_lemma_vertical {a b c d : ℂ} (ha : 0 < a.re) (hb : 0 < b.re)
    (hc : 0 < c.re) (hd : 0 < d.re) :
    (2 * Real.pi)⁻¹ * ∫ τ : ℝ, Gamma (a + τ * I) * Gamma (b + τ * I) * Gamma (c - τ * I) *
        Gamma (d - τ * I) =
      Gamma (a + c) * Gamma (a + d) * Gamma (b + c) * Gamma (b + d) / Gamma (a + b + c + d) := by
  have h := DLMF.Gamma.mellin_barnes_four ha hb hc hd
  simp only [mul_comm I, one_div] at h
  push_cast
  exact h

/-- **Barnes' second lemma** (GAPS entry 7.5 (ii); synopsis 7.6): with
`H(s) = Γ(a+s) Γ(b+s) Γ(c+s) Γ(d-s) Γ(-s) / Γ(a+b+c+d+s)`, on every contour `C` separating the
poles of `Γ(a+s) Γ(b+s) Γ(c+s)` from those of `Γ(d-s) Γ(-s)`, `H` is integrable and
`(2πi)⁻¹ ∫_C H = Γ(a) Γ(b) Γ(c) Γ(a+d) Γ(b+d) Γ(c+d) / (Γ(b+c+d) Γ(a+c+d) Γ(a+b+d))`.
Andrews–Askey–Roy, Theorem 2.4.3. From lean-DLMF's `DLMF.Gamma.BarnesSecond.evaluation` at
`e = 0`. -/
theorem barnes_second_lemma {a b c d : ℂ} (C : BarnesContour ![a, b, c] ![d, 0]) :
    C.IsIntegrable (fun s => Gamma (a + s) * Gamma (b + s) * Gamma (c + s) * Gamma (d - s) *
        Gamma (-s) / Gamma (a + b + c + d + s)) ∧
      C.integral (fun s => Gamma (a + s) * Gamma (b + s) * Gamma (c + s) * Gamma (d - s) *
          Gamma (-s) / Gamma (a + b + c + d + s)) / (2 * Real.pi * I) =
        Gamma a * Gamma b * Gamma c * Gamma (a + d) * Gamma (b + d) * Gamma (c + d) /
          (Gamma (b + c + d) * Gamma (a + c + d) * Gamma (a + b + d)) := by
  have h := DLMF.Gamma.BarnesSecond.evaluation a b c d 0 C
  simp only [add_zero, zero_sub] at h
  refine ⟨h.1, ?_⟩
  rw [h.2]
  ring
