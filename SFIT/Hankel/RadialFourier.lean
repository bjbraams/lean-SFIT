/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Hankel.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.RingTheory.MvPolynomial.Harmonic
import DLMF.SphericalHarmonics.FourierBessel
import DLMF.Bessel.Basic.RegularizedSeries

/-!
# Fourier transforms of radial functions as Hankel transforms

GAPS entry 10.7 (shared with gap 1.11); synopsis 10.7. Sources: Grafakos, Appendices B.4–B.5,
p. 577, and the ball example, p. 578; for the planar case Debnath–Bhatta §7.2, pp. 344–345,
Davies, pp. 229–230, and Piessens §9.3, all with other Fourier normalizations.

With Mathlib's Fourier transform `𝓕f(ξ) = ∫ e^{-2πi⟨x,ξ⟩} f(x) dx` on `ℝⁿ`, `n ≥ 2`, a radial
function `f(x) = f₀(|x|)` in `L¹` has, for `ξ ≠ 0` and `ρ = |ξ|`,
`𝓕f(ξ) = 2π ρ^{1-n/2} 𝓗_{n/2-1}[r^{n/2-1} f₀](2πρ)`, and the surface measure of the unit
sphere has `σ̂(ξ) = 2π ρ^{1-n/2} J_{n/2-1}(2πρ)`.

The proofs specialize lean-DLMF's proved Fourier–Bessel reduction for radial functions times
surface harmonics, `DLMF.SphericalHarmonics.fourierInv_radial_mul_surface_harmonic`, and its
spherical exponential integral `DLMF.SphericalHarmonics.integral_sphere_exp_mul_harmonic`
(Andrews–Askey–Roy, Theorem 9.10.3 and Lemma 9.10.2), to the harmonic polynomial `1`. The same
radial formula is proved in lean-SFVK as `SFVK.MotionGroups.fourier_radial` (by Tau Ceti's polar
integration and the von Mises–Fisher normalizer); the statement here follows its form, and the
planar angular-mode statement follows lean-SFVK's `SFVK.MotionGroups.fourier_angularMode`.

## Main results

* `SFIT.Hankel.fourier_radial_eq_hankelTransform`: the radial Fourier formula.
* `SFIT.Hankel.fourier_sphere`: the Fourier transform of the surface measure of the sphere.
* `SFIT.Hankel.hankelTransform_neg_int`: `𝓗_{-m} = (-1)^m 𝓗_m` for integers `m`.
* `SFIT.Hankel.fourier_angularMode`: the planar angular modes (admitted).
-/

public section

open Complex MeasureTheory Set Filter
open scoped Real FourierTransform RealInnerProductSpace

namespace SFIT.Hankel

/-- The constant polynomial `1` is a harmonic polynomial of degree `0`. GAPS and Synopsis 10.7. -/
private theorem one_mem_harmonicSubmodule (n : ℕ) :
    (1 : MvPolynomial (Fin n) ℂ) ∈ MvPolynomial.harmonicSubmodule (Fin n) ℂ 0 :=
  MvPolynomial.mem_harmonicSubmodule_iff.mpr ⟨MvPolynomial.isHomogeneous_one _ _,
    (MvPolynomial.isHomogeneous_one _ _).laplacian_eq_zero_of_le_one zero_le_one⟩

/-- **Fourier transform of a radial function** (GAPS 10.7 and 1.11; synopsis 10.7; Grafakos,
Appendix B.5, p. 577): for `n ≥ 2`, `f(x) = f₀(|x|)` integrable on `ℝⁿ` and `ξ ≠ 0`,
`𝓕f(ξ) = 2π |ξ|^{1-n/2} 𝓗_{n/2-1}[r^{n/2-1} f₀](2π|ξ|)`, with Mathlib's normalization of `𝓕`. -/
theorem fourier_radial_eq_hankelTransform {n : ℕ} (hn : 2 ≤ n) {f₀ : ℝ → ℂ}
    (hf : Integrable (fun x : EuclideanSpace ℝ (Fin n) => f₀ ‖x‖))
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin n) => f₀ ‖x‖) ξ =
      (2 * π * ‖ξ‖ ^ (1 - (n : ℝ) / 2) : ℝ) •
        hankelTransform ((n : ℂ) / 2 - 1) (fun r => ((r ^ ((n : ℝ) / 2 - 1) : ℝ) : ℂ) * f₀ r)
          (2 * π * ‖ξ‖) := by
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      f₀ ‖x‖ * MvPolynomial.eval (fun i => (x i / ‖x‖ : ℂ)) 1) := by
    simpa only [map_one, mul_one] using hf
  have h := DLMF.SphericalHarmonics.fourierInv_radial_mul_surface_harmonic hn
    (one_mem_harmonicSubmodule n) f₀ hint (neg_ne_zero.mpr hξ)
  simp only [map_one, mul_one, norm_neg, pow_zero, CharP.cast_eq_zero, zero_add] at h
  rw [← neg_neg ξ, ← Real.fourierInv_eq_fourier_neg, h, neg_neg, hankelTransform_complex,
    real_smul, ← integral_const_mul, ← integral_const_mul]
  have hcoef : (2 * π * ‖ξ‖ ^ (1 - (n : ℝ) / 2) : ℝ) =
      (2 * π : ℂ) * (‖ξ‖ : ℂ) ^ (1 - (n : ℂ) / 2) := by
    rw [ofReal_mul, ofReal_cpow (norm_nonneg _)]
    push_cast
    ring
  rw [hcoef]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr' : (0 : ℝ) ≤ r := le_of_lt hr
  have hpow : (r : ℂ) ^ ((n : ℂ) / 2) = ((r ^ ((n : ℝ) / 2 - 1) : ℝ) : ℂ) * r := by
    rw [show ((n : ℂ) / 2) = (((n : ℝ) / 2 - 1 : ℝ) : ℂ) + 1 by push_cast; ring,
      cpow_add _ _ (ofReal_ne_zero.mpr (ne_of_gt hr)), cpow_one, ofReal_cpow hr']
  rw [hpow, show (2 * π * (r : ℂ) * (‖ξ‖ : ℂ)) = ((2 * π * ‖ξ‖ : ℝ) : ℂ) * r by push_cast; ring]
  ring

/-- **Fourier transform of the surface measure of the sphere** (GAPS 10.7; synopsis 10.7;
Grafakos, Appendix B.4, p. 577): for `n ≥ 2` and `ξ ≠ 0`, with the unnormalized surface measure
`σ` of `S^{n-1}` (Mathlib's `Measure.toSphere`),
`∫_{S^{n-1}} e^{-2πi⟨u,ξ⟩} dσ(u) = 2π |ξ|^{1-n/2} J_{n/2-1}(2π|ξ|)`. -/
theorem fourier_sphere {n : ℕ} (hn : 2 ≤ n) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Complex.exp (-(2 * π * ⟪(u : EuclideanSpace ℝ (Fin n)), ξ⟫ : ℝ) * I)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ((2 * π * ‖ξ‖ ^ (1 - (n : ℝ) / 2) : ℝ) : ℂ) *
        besselJ ((n : ℂ) / 2 - 1) (2 * π * ‖ξ‖) := by
  have hρ : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  set η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨‖ξ‖⁻¹ • ξ, by simp [norm_smul, hρ.ne']⟩
  have h := DLMF.SphericalHarmonics.integral_sphere_exp_mul_harmonic hn
    (one_mem_harmonicSubmodule n) η (-(‖ξ‖ : ℂ))
  simp only [map_one, mul_one, pow_zero, CharP.cast_eq_zero, zero_add] at h
  have hexp : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Complex.exp (-(2 * π * ⟪(u : EuclideanSpace ℝ (Fin n)), ξ⟫ : ℝ) * I) =
        Complex.exp (2 * π * I * -(‖ξ‖ : ℂ) * ((∑ i, u.val i * η.val i : ℝ) : ℂ)) := by
    intro u
    congr 1
    have hsum : (∑ i, u.val i * η.val i) = ‖ξ‖⁻¹ * ⟪(u : EuclideanSpace ℝ (Fin n)), ξ⟫ := by
      simp only [η, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    have hρ' : (‖ξ‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ.ne'
    push_cast
    field_simp
  simp_rw [hexp]
  rw [h, DLMF.Bessel.besselJ_eq_regularized]
  have hz : (2 * π * (‖ξ‖ : ℂ)) / 2 = ((π * ‖ξ‖ : ℝ) : ℂ) := by push_cast; ring
  have harg : -((2 * π * (‖ξ‖ : ℂ)) ^ 2 / 4) = -((π : ℂ) * -(‖ξ‖ : ℂ)) ^ 2 := by ring
  have hpar : (n : ℂ) / 2 - 1 + 1 = (n : ℂ) / 2 := by ring
  rw [harg, hpar, hz]
  have e1 : ((π * ‖ξ‖ : ℝ) : ℂ) ^ ((n : ℂ) / 2 - 1) =
      (((π * ‖ξ‖) ^ ((n : ℝ) / 2 - 1) : ℝ) : ℂ) := by
    rw [ofReal_cpow (by positivity)]
    norm_num
  have e2 : (π : ℂ) ^ ((n : ℂ) / 2) = ((π ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
    rw [ofReal_cpow Real.pi_pos.le]
    norm_num
  have hcalc : (2 * π * ‖ξ‖ ^ (1 - (n : ℝ) / 2)) * (π * ‖ξ‖) ^ ((n : ℝ) / 2 - 1) =
      2 * π ^ ((n : ℝ) / 2) := by
    rw [Real.mul_rpow Real.pi_pos.le hρ.le]
    have h1 : ‖ξ‖ ^ (1 - (n : ℝ) / 2) * ‖ξ‖ ^ ((n : ℝ) / 2 - 1) = 1 := by
      rw [← Real.rpow_add hρ]; norm_num
    have h2 : π * π ^ ((n : ℝ) / 2 - 1) = π ^ ((n : ℝ) / 2) := by
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      rw [← Real.rpow_one_add' Real.pi_pos.le (by linarith)]; ring_nf
    calc _ = 2 * (π * π ^ ((n : ℝ) / 2 - 1)) *
          (‖ξ‖ ^ (1 - (n : ℝ) / 2) * ‖ξ‖ ^ ((n : ℝ) / 2 - 1)) := by ring
      _ = _ := by rw [h1, h2, mul_one]
  rw [e1, e2, ← mul_assoc, ← ofReal_mul, hcalc]
  push_cast
  ring

/-- **Negative integer orders** (GAPS 10.7; synopsis 10.7): `𝓗_{-m} f = (-1)^m 𝓗_m f` for
`m ∈ ℤ`, from Mathlib's `Complex.besselJ_neg_int`. -/
theorem hankelTransform_neg_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (m : ℤ)
    (f : ℝ → E) (k : ℝ) :
    hankelTransform (-(m : ℂ)) f k = ((-1 : ℂ) ^ m) • hankelTransform m f k := by
  rw [hankelTransform_def, hankelTransform_def, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [smul_smul, Complex.besselJ_neg_int]
  congr 1
  ring

/-- **Fourier transform of a planar angular mode** (GAPS 10.7; synopsis 10.7; Debnath–Bhatta
§7.2, pp. 344–345; Davies, pp. 229–230; in Mathlib's normalization): for `m ∈ ℤ`,
`∫₀^∞ |f(r)| r dr < ∞`, `ρ > 0` and every angle `φ`, the function
`F(x) = f(|x|) ((x₀ + i x₁)/|x|)^m` on `ℝ²` has
`𝓕F(ρ cos φ, ρ sin φ) = 2π (-i)^m e^{imφ} 𝓗_m f(2πρ)`. Proved in lean-SFVK as
`SFVK.MotionGroups.fourier_angularMode`; admitted here. -/
theorem fourier_angularMode (m : ℤ) {f : ℝ → ℂ}
    (hf : IntegrableOn (fun r => f r * r) (Ioi 0)) {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin 2) =>
        f ‖x‖ * ((x 0 + x 1 * I) / ‖x‖) ^ m)
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![ρ * Real.cos φ, ρ * Real.sin φ]) =
      2 * π * (-I) ^ m * Complex.exp (m * φ * I) * hankelTransform m f (2 * π * ρ) := by
  sorry

end SFIT.Hankel
