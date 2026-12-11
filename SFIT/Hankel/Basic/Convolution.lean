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

/-!
# Hankel translation and convolution: definitions

The objects of synopsis 10.14 (Hankel convolution in Hirschman's normalization; Hirschman,
*Variation diminishing Hankel transforms*, J. Analyse Math. 8 (1960/61); Haimo, *Integral
equations associated with Hankel convolutions*, Trans. AMS 116 (1965)):

* the normalized Bessel function `𝔧_ν(z) = Γ(ν+1) ₀F̃₁(ν+1; -z²/4) = Γ(ν+1) (2/z)^ν J_ν(z)`,
  an entire function of `z` with `𝔧_ν(0) = 1` when `Γ(ν+1) ≠ 0`;
* the measure `dm_ν = r^{2ν+1} dr / (2^ν Γ(ν+1))` on `(0, ∞)`;
* the normalized Hankel transform `f̃(k) = ∫ f(r) 𝔧_ν(kr) dm_ν(r)`;
* the triangle kernel `D_ν(x, y, z)`;
* the convolution `(f # g)(x) = ∫∫ f(y) g(z) D_ν(x, y, z) dm_ν(y) dm_ν(z)`.

## Main results

* `SFIT.Hankel.cpow_mul_besselJNormalized`: `(z/2)^ν 𝔧_ν(z) = Γ(ν+1) J_ν(z)`.
* `SFIT.Hankel.besselJNormalized_zero`: `𝔧_ν(0) = 1` when `Γ(ν+1) ≠ 0`.
* `SFIT.Hankel.hankelTriangleKernel_comm`: symmetry in the first two arguments.
-/

public section

open Complex MeasureTheory Set
open scoped Real

noncomputable section

namespace SFIT.Hankel

/-- The **normalized Bessel function** `𝔧_ν(z) = Γ(ν+1) ₀F̃₁(ν+1; -z²/4)` (synopsis 10.14), equal
to `Γ(ν+1) (2/z)^ν J_ν(z)` for `z ≠ 0`. It is entire in `z`; at `ν ∈ {-1, -2, …}` it is `0`
because Mathlib's `Gamma` vanishes there. -/
@[expose]
def besselJNormalized (ν z : ℂ) : ℂ :=
  Gamma (ν + 1) * regularizedHGFun 0 {ν + 1} (-(z / 2) ^ 2)

theorem besselJNormalized_def (ν z : ℂ) :
    besselJNormalized ν z = Gamma (ν + 1) * regularizedHGFun 0 {ν + 1} (-(z / 2) ^ 2) :=
  rfl

/-- The bridge to Mathlib's Bessel function: `(z/2)^ν 𝔧_ν(z) = Γ(ν+1) J_ν(z)`. -/
theorem cpow_mul_besselJNormalized (ν z : ℂ) :
    (z / 2) ^ ν * besselJNormalized ν z = Gamma (ν + 1) * besselJ ν z := by
  rw [besselJNormalized_def, besselJ]
  ring

/-- `𝔧_ν(0) = 1` whenever `Γ(ν+1) ≠ 0`. -/
theorem besselJNormalized_zero {ν : ℂ} (hν : Gamma (ν + 1) ≠ 0) : besselJNormalized ν 0 = 1 := by
  simp [besselJNormalized_def, regularizedHGFunCoeff, hν]

/-- The measure `dm_ν = r^{2ν+1} dr / (2^ν Γ(ν+1))` on `(0, ∞)` (synopsis 10.14). -/
@[expose]
def hankelMeasure (ν : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun r =>
    ENNReal.ofReal (r ^ (2 * ν + 1) / (2 ^ ν * Real.Gamma (ν + 1)))

theorem hankelMeasure_def (ν : ℝ) :
    hankelMeasure ν = (volume.restrict (Ioi 0)).withDensity fun r =>
      ENNReal.ofReal (r ^ (2 * ν + 1) / (2 ^ ν * Real.Gamma (ν + 1))) :=
  rfl

/-- The **normalized Hankel transform** `f̃(k) = ∫ f(r) 𝔧_ν(kr) dm_ν(r)` (synopsis 10.14), a
Bochner integral with the junk value `0` off integrability. -/
@[expose]
def hankelTransformNormalized (ν : ℝ) (f : ℝ → ℂ) (k : ℝ) : ℂ :=
  ∫ r, besselJNormalized ν (k * r) * f r ∂hankelMeasure ν

theorem hankelTransformNormalized_def (ν : ℝ) (f : ℝ → ℂ) (k : ℝ) :
    hankelTransformNormalized ν f k = ∫ r, besselJNormalized ν (k * r) * f r ∂hankelMeasure ν :=
  rfl

/-- Heron's formula for the area of a triangle with sides `x, y, z`,
`Δ = ¼ ((x+y+z)(-x+y+z)(x-y+z)(x+y-z))^{1/2}`; it is `0` for degenerate or impossible sides. -/
@[expose]
def triangleArea (x y z : ℝ) : ℝ :=
  Real.sqrt ((x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z)) / 4

theorem triangleArea_def (x y z : ℝ) :
    triangleArea x y z =
      Real.sqrt ((x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z)) / 4 :=
  rfl

/-- The **Hankel triangle kernel** (synopsis 10.14):
`D_ν(x,y,z) = 2^{3ν-1} Γ(ν+1)² / (Γ(ν+½) √π) (xyz)^{-2ν} Δ(x,y,z)^{2ν-1}` for
`|x - y| < z < x + y`, and `0` otherwise. -/
@[expose]
def hankelTriangleKernel (ν x y z : ℝ) : ℝ :=
  if |x - y| < z ∧ z < x + y then
    2 ^ (3 * ν - 1) * Real.Gamma (ν + 1) ^ 2 / (Real.Gamma (ν + 1 / 2) * Real.sqrt π) *
      (x * y * z) ^ (-2 * ν) * triangleArea x y z ^ (2 * ν - 1)
  else 0

theorem hankelTriangleKernel_def (ν x y z : ℝ) :
    hankelTriangleKernel ν x y z =
      if |x - y| < z ∧ z < x + y then
        2 ^ (3 * ν - 1) * Real.Gamma (ν + 1) ^ 2 / (Real.Gamma (ν + 1 / 2) * Real.sqrt π) *
          (x * y * z) ^ (-2 * ν) * triangleArea x y z ^ (2 * ν - 1)
      else 0 :=
  rfl

theorem triangleArea_comm (x y z : ℝ) : triangleArea y x z = triangleArea x y z := by
  rw [triangleArea_def, triangleArea_def]
  congr 2
  ring

/-- The triangle kernel is symmetric in its first two arguments. -/
theorem hankelTriangleKernel_comm (ν x y z : ℝ) :
    hankelTriangleKernel ν y x z = hankelTriangleKernel ν x y z := by
  rw [hankelTriangleKernel_def, hankelTriangleKernel_def, triangleArea_comm, abs_sub_comm,
    add_comm y x, mul_comm y x]

/-- The **Hankel convolution** (synopsis 10.14):
`(f # g)(x) = ∫∫ f(y) g(z) D_ν(x, y, z) dm_ν(z) dm_ν(y)`, an iterated Bochner integral with the
junk value `0` off integrability. -/
@[expose]
def hankelConvolution (ν : ℝ) (f g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y, ∫ z, f y * g z * hankelTriangleKernel ν x y z ∂hankelMeasure ν ∂hankelMeasure ν

theorem hankelConvolution_def (ν : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    hankelConvolution ν f g x =
      ∫ y, ∫ z, f y * g z * hankelTriangleKernel ν x y z ∂hankelMeasure ν ∂hankelMeasure ν :=
  rfl

end SFIT.Hankel
