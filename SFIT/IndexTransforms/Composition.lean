/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.IndexTransforms.Basic
public import SFIT.Hankel.Basic
public import DLMF.Hypergeometric.Basic.PrincipalBranch
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.Jacobian
import SFIT.IndexTransforms.ConicalBesselIntegral

/-!
# Composition of the Mehler–Fock, Kontorovich–Lebedev and Hankel transforms

GAPS entry 12.5 (family 12.5, 12.10); synopsis 12.5, 12.10. Sources: Yakubovich–Luchko, §7.2;
Yakubovich (3.2), p. 76, (1.101), p. 15, and Theorem 3.4 with (3.87), p. 91;
Gradshteyn–Ryzhik 6.576.3.

## Main results

* `SFIT.IndexTransforms.conicalP_eq_integral_besselJ_mul_besselKIndex` (12.5(a)), from
  `SFIT.IndexTransforms.integral_besselJ_zero_mul_besselKIndex`.
* `SFIT.IndexTransforms.integral_cpow_mul_besselJ_mul_besselKIndex` (12.5(b), admitted).
* `SFIT.IndexTransforms.mehlerFock_eq_kontorovichLebedev_hankelTransform` (12.5(c)), by the
  substitution `x = 2u² + 1`, 12.5(a) and Fubini's theorem.
* `SFIT.IndexTransforms.integral_mul_kernel_eq_kontorovichLebedev_hankelTransform`
  (12.5(d) = 12.10), by Fubini's theorem.
-/

public section

open Complex MeasureTheory Set Filter
open scoped Real

namespace SFIT.IndexTransforms

/-- **Conical function as a Hankel–Kontorovich–Lebedev integral**: for real `x` and `τ` (both sides
are even in `x`), `P_{-1/2+iτ/2}(2x² + 1) = (2 cosh(πτ/2)/π) ∫₀^∞ J_0(xy) K_{iτ}(y) dy`.
GAPS 12.5(a), Synopsis 12.5; Yakubovich (3.2), p. 76. -/
theorem conicalP_eq_integral_besselJ_mul_besselKIndex (x τ : ℝ) :
    conicalP (τ / 2) (2 * x ^ 2 + 1) = 2 * Real.cosh (π * τ / 2) / π *
      ∫ y in Ioi (0 : ℝ), besselJ 0 (x * y) * besselKIndex τ y := by
  rw [integral_besselJ_zero_mul_besselKIndex, ofReal_div, ofReal_mul, ofReal_ofNat]
  have hc : (Real.cosh (π * τ / 2) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  generalize (Real.cosh (π * τ / 2) : ℂ) = c at hc ⊢
  field_simp

/-- **Index kernel of the Hankel–Kontorovich–Lebedev composition**: for `x > 0`, real `τ` and
`Re(α + μ) > 0`, `∫₀^∞ y^{α-1} J_μ(xy) K_{iτ}(y) dy = 2^{α-2} x^μ Γ((α+μ+iτ)/2) Γ((α+μ-iτ)/2)`
`· ₂F̃₁((α+μ+iτ)/2, (α+μ-iτ)/2; μ+1; -x²)`
(regularized Gauss function). GAPS 12.5(b), Synopsis 12.5; Yakubovich (1.101), p. 15;
Gradshteyn–Ryzhik 6.576.3. -/
theorem integral_cpow_mul_besselJ_mul_besselKIndex {α μ : ℂ} (hαμ : 0 < (α + μ).re)
    {x : ℝ} (hx : 0 < x) (τ : ℝ) :
    ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (α - 1) * besselJ μ (x * y) * besselKIndex τ y =
      2 ^ (α - 2) * (x : ℂ) ^ μ * Gamma ((α + μ + τ * I) / 2) * Gamma ((α + μ - τ * I) / 2) *
        DLMF.Hypergeometric.regularizedGaussHypergeometric ((α + μ + τ * I) / 2)
          ((α + μ - τ * I) / 2) (μ + 1) (-(x : ℂ) ^ 2) := by
  -- BLOCKED: no proved Mellin transform of `J_μ(xy) K_{iτ}(y)` in Mathlib, TauCeti or lean-DLMF.
  -- Route: expand `J_μ` in its power series, integrate termwise with
  -- `DLMF.Bessel.besselK_mellin` (valid by dominated convergence for `0 < x < 1`), sum to the
  -- Gauss series, then continue analytically in `x` to `x > 0`; this needs analyticity of the
  -- left side in `x` and an identity-theorem argument on a domain containing `(0, ∞)`.
  sorry

/-- The map `u ↦ 2u² + 1` sends `(0, ∞)` onto `(1, ∞)`. GAPS 12.5(c), Synopsis 12.5. -/
private theorem image_two_mul_sq_add_one_Ioi :
    (fun u : ℝ => 2 * u ^ 2 + 1) '' Ioi 0 = Ioi 1 := by
  ext x
  simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨u, hu, rfl⟩
    nlinarith
  · intro hx
    refine ⟨Real.sqrt ((x - 1) / 2), Real.sqrt_pos.mpr (by linarith), ?_⟩
    rw [Real.sq_sqrt (by linarith)]
    ring

/-- The substitution `x = 2u² + 1`: `∫₁^∞ g(x) dx = ∫₀^∞ 4u g(2u² + 1) du`, with no integrability
hypothesis (both sides are junk `0` together). GAPS 12.5(c), Synopsis 12.5. -/
private theorem setIntegral_Ioi_one_eq_two_mul_sq_add_one {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : ℝ → F) :
    ∫ x in Ioi 1, g x = ∫ u in Ioi 0, (4 * u) • g (2 * u ^ 2 + 1) := by
  rw [← image_two_mul_sq_add_one_Ioi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (f' := fun u => 4 * u)]
  · refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [abs_of_pos (by linarith [mem_Ioi.mp hu])]
  · intro u _
    refine HasDerivAt.hasDerivWithinAt ?_
    convert ((hasDerivAt_pow 2 u).const_mul 2).add_const 1 using 1
    ring
  · intro u hu v hv huv
    have h : u ^ 2 = v ^ 2 := by
      simp only at huv
      linarith
    exact (pow_left_inj₀ (mem_Ioi.mp hu).le (mem_Ioi.mp hv).le two_ne_zero).mp h

/-- **Mehler–Fock transform as a composition**: with `ψ(u) = f(2u² + 1)`, if the double integral
`∫₀^∞ ∫₀^∞ f(2u² + 1) u J_0(yu) K_{iτ}(y) du dy` converges absolutely, then
`𝓟f(τ/2) = (8 cosh(πτ/2)/π) 𝓚[𝓗_0 ψ](τ)`. GAPS 12.5(c), Synopsis 12.5; Yakubovich–Luchko, §7.2. -/
theorem mehlerFock_eq_kontorovichLebedev_hankelTransform (τ : ℝ) {f : ℝ → ℂ}
    (hf : Integrable (Function.uncurry fun y u : ℝ =>
      f (2 * u ^ 2 + 1) * u * besselJ 0 (y * u) * besselKIndex τ y)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))) :
    mehlerFock f (τ / 2) = 8 * Real.cosh (π * τ / 2) / π *
      kontorovichLebedev (SFIT.Hankel.hankelTransform 0 (fun u => f (2 * u ^ 2 + 1))) τ := by
  set F : ℝ → ℝ → ℂ := fun y u =>
    f (2 * u ^ 2 + 1) * u * besselJ 0 (y * u) * besselKIndex τ y with hF
  have hR : ∀ y : ℝ, besselKIndex τ y •
      SFIT.Hankel.hankelTransform 0 (fun u => f (2 * u ^ 2 + 1)) y = ∫ u in Ioi 0, F y u := by
    intro y
    rw [SFIT.Hankel.hankelTransform_def, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [hF, smul_eq_mul, Complex.real_smul]
    ring
  have hL : ∀ u ∈ Ioi (0 : ℝ), (4 * u) • (conicalP (τ / 2) (2 * u ^ 2 + 1) • f (2 * u ^ 2 + 1)) =
      8 * Real.cosh (π * τ / 2) / π * ∫ y in Ioi 0, F y u := by
    intro u _
    rw [conicalP_eq_integral_besselJ_mul_besselKIndex, ← integral_const_mul,
      ← integral_const_mul, smul_eq_mul, ← integral_mul_const, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hF, Complex.real_smul]
    push_cast
    rw [mul_comm (u : ℂ) (y : ℂ)]
    ring
  rw [mehlerFock_def, setIntegral_Ioi_one_eq_two_mul_sq_add_one,
    setIntegral_congr_fun measurableSet_Ioi hL, integral_const_mul, ← integral_integral_swap hf,
    kontorovichLebedev_def]
  simp only [hR]

/-- **Kernel factorization of the composed index transform**: let
`k_τ(x) = ∫₀^∞ y^{α-1} J_μ(xy) K_{iτ}(y) dy`. If the double integral
`∫₀^∞ ∫₀^∞ f(x) y^{α-1} J_μ(xy) K_{iτ}(y) dx dy` converges absolutely, then
`∫₀^∞ f(x) k_τ(x) dx = 𝓚[y^{α-1} 𝓗_μ[x^{-1} f](y)](τ)`. This is Fubini's theorem; the condition
`Re(α + μ) > 0` of the source enters only through the hypothesis. GAPS 12.5(d) = 12.10,
Synopsis 12.10; Yakubovich, Theorem 3.4 with (3.87), p. 91. -/
theorem integral_mul_kernel_eq_kontorovichLebedev_hankelTransform {α μ : ℂ}
    (τ : ℝ) {f : ℝ → ℂ}
    (hf : Integrable (Function.uncurry fun x y : ℝ =>
      f x * (y : ℂ) ^ (α - 1) * besselJ μ (x * y) * besselKIndex τ y)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))) :
    ∫ x in Ioi (0 : ℝ), f x * ∫ y in Ioi (0 : ℝ),
        (y : ℂ) ^ (α - 1) * besselJ μ (x * y) * besselKIndex τ y =
      kontorovichLebedev (fun y : ℝ => (y : ℂ) ^ (α - 1) *
        SFIT.Hankel.hankelTransform μ (fun x : ℝ => (x : ℂ)⁻¹ * f x) y) τ := by
  rw [kontorovichLebedev_def]
  have hL : ∀ x : ℝ, (f x * ∫ y in Ioi (0 : ℝ),
      (y : ℂ) ^ (α - 1) * besselJ μ (x * y) * besselKIndex τ y) =
      ∫ y in Ioi (0 : ℝ), f x * (y : ℂ) ^ (α - 1) * besselJ μ (x * y) * besselKIndex τ y := by
    intro x
    rw [← integral_const_mul]
    simp only [mul_assoc]
  simp only [hL]
  rw [integral_integral_swap hf]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  rw [SFIT.Hankel.hankelTransform_def, ← integral_const_mul, ← integral_smul]
  refine (setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_).symm
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hx)
  simp only [smul_eq_mul, Complex.real_smul]
  field_simp

end SFIT.IndexTransforms
