/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Fourier.Basic
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Analysis.Distribution.DerivNotation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
import TauCeti.Topology.Algebra.Module.Determinant
import SFIT.Fourier.PaleyWiener

/-!
# Fourier analysis of tempered distributions

For `u ∈ 𝓢'(V, F)` on a finite-dimensional real inner product space `V`, with Mathlib's
distributional Fourier transform `𝓕 u (φ) = u (𝓕 φ)`:

* (Synopsis 3.2–3.3) the translation, modulation, reflection and dilation rules, and the
  transforms of `δ_{x₀}`, of `1`, of the exponentials `e^{2πi⟪x, x₀⟫}`, of `∂_m δ₀` and of
  the linear functions `⟪x, m⟫`;
* (Synopsis 3.4) the structure of distributions supported at a point and of distributions whose
  transform is supported at the origin;
* (Synopsis 3.5) homogeneity: `u` is homogeneous of degree `γ` iff `𝓕 u` is homogeneous of
  degree `-n - γ`, and `δ₀` is homogeneous of degree `-n`;
* (Synopsis 3.8–3.9) the entire extension of the transform of a compactly supported
  distribution, and the Paley–Wiener–Schwartz theorem;
* (Synopsis 3.10) the smoothness half of Bernstein's inequality.

Not yet stated: the convolution and product rules of 3.2 (which need the Schwartz–distribution
convolution), the Riesz family of 3.5(b), the principal value and the Sokhotski–Plemelj
formulas of 3.7, and the Dirac comb of 3.11(c); their distributions are not yet defined.

The translation, modulation, reflection and dilation rules (Synopsis 3.2) and the transforms of
`δ_{x₀}`, of Lebesgue measure, of `e^{2πi⟪x, x₀⟫}`, of `∂_m δ₀` and of `⟪x, m⟫` (Synopsis 3.3)
and homogeneity (Synopsis 3.5(a)) are proved. The point-support, Paley–Wiener–Schwartz and
Bernstein statements remain admitted.

`GAPS.md` entries 3.2, 3.3, 3.4, 3.5, 3.8, 3.9 and 3.10. Grafakos, *Classical Fourier Analysis*,
Proposition 2.3.22, pp. 130–131, Examples 2.3.8–2.3.9, pp. 123–124, Proposition 2.4.1 and
Corollaries 2.4.2–2.4.3, pp. 134–135, Exercises 2.3.9 and 2.3.11, pp. 132–133,
Theorem 2.3.21, p. 129; Zayed, *Handbook of Function and Generalized Function
Transformations*, Theorem 12.28, p. 253.
-/

public noncomputable section

open MeasureTheory Module Set TemperedDistribution
open scoped FourierTransform Real SchwartzMap LineDeriv

namespace SFIT.Fourier

section Character

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The character `ξ ↦ e^{-2πi⟪y, ξ⟫}` has temperate growth. GAPS and Synopsis 3.2. -/
theorem hasTemperateGrowth_exp_neg_inner (y : V) :
    (fun ξ : V => Complex.exp (-(2 * π * Complex.I * inner ℝ y ξ))).HasTemperateGrowth := by
  have h : (fun ξ : V => Complex.exp (-(2 * π * Complex.I * inner ℝ y ξ))) =
      (fun t : ℝ => Complex.exp (t * Complex.I)) ∘ fun ξ : V => -(2 * π * inner ℝ y ξ) := by
    funext ξ
    simp only [Function.comp_apply, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    ring_nf
  rw [h]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)

/-- The character `ξ ↦ e^{2πi⟪y, ξ⟫}` has temperate growth. GAPS and Synopsis 3.2. -/
theorem hasTemperateGrowth_exp_inner (y : V) :
    (fun ξ : V => Complex.exp (2 * π * Complex.I * inner ℝ y ξ)).HasTemperateGrowth := by
  simpa [inner_neg_left] using hasTemperateGrowth_exp_neg_inner (-y)

/-- `e^{-2πi⟪y, v⟫}` is the Fourier character `𝐞(-⟪v, y⟫)`. `GAPS.md` entry 3.2. Synopsis 3.2. -/
theorem exp_neg_two_pi_I_inner_eq_fourierChar (y v : V) :
    Complex.exp (-(2 * π * Complex.I * inner ℝ y v)) = (𝐞 (-inner ℝ v y) : ℂ) := by
  rw [Real.fourierChar_apply, real_inner_comm y v]
  congr 1
  simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- `e^{2πi⟪y, v⟫}` is the Fourier character `𝐞(⟪v, y⟫)`. `GAPS.md` entry 3.2. Synopsis 3.2. -/
theorem exp_two_pi_I_inner_eq_fourierChar (y v : V) :
    Complex.exp (2 * π * Complex.I * inner ℝ y v) = (𝐞 (inner ℝ v y) : ℂ) := by
  rw [Real.fourierChar_apply, real_inner_comm y v]
  congr 1
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

end Character

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Translation has Jacobian determinant of absolute value one. `GAPS.md` entry 3.2.
Synopsis 3.2. -/
theorem abs_det_fderiv_subRight (y x : V) :
    |(fderiv ℝ (⇑(Equiv.subRight y)) x).det| = 1 := by
  have hfun : (⇑(Equiv.subRight y) : V → V) = fun z => id z - y := by
    ext z
    exact Equiv.subRight_apply y z
  rw [hfun, fderiv_sub_const, fderiv_id, ContinuousLinearMap.det_id, abs_one]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The inverse translation has Jacobian determinant of absolute value one.
`GAPS.md` entry 3.2. Synopsis 3.2. -/
theorem abs_det_fderiv_subRight_symm (y x : V) :
    |(fderiv ℝ (⇑(Equiv.subRight y).symm) x).det| = 1 := by
  have hfun : (⇑(Equiv.subRight y).symm : V → V) = fun z => id z + y := by
    ext z
    exact Equiv.subRight_symm_apply y z
  rw [hfun, fderiv_add_const, fderiv_id, ContinuousLinearMap.det_id, abs_one]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Negation has Jacobian determinant of absolute value one. `GAPS.md` entry 3.2. Synopsis 3.2. -/
theorem abs_det_fderiv_neg (x : V) : |(fderiv ℝ (fun z : V => -z) x).det| = 1 := by
  rw [show (fun z : V => -z) = fun z => -id z from rfl, fderiv_fun_neg, fderiv_id]
  have hsmul : (-ContinuousLinearMap.id ℝ V : V →L[ℝ] V) =
      (-1 : ℝ) • ContinuousLinearMap.id ℝ V := by
    ext v
    simp
  rw [hsmul, ContinuousLinearMap.det_smul, ContinuousLinearMap.det_id, mul_one, abs_pow,
    abs_neg, abs_one, one_pow]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `Equiv.neg` has Jacobian determinant of absolute value one. `GAPS.md` entry 3.2.
Synopsis 3.2. -/
theorem abs_det_fderiv_equiv_neg (x : V) : |(fderiv ℝ (⇑(Equiv.neg V)) x).det| = 1 := by
  have hfun : (⇑(Equiv.neg V) : V → V) = fun z => -z := by
    rw [Equiv.neg_apply]
  rw [hfun, abs_det_fderiv_neg]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- Dilation by `a` has Jacobian determinant of absolute value `|a| ^ dim`. `GAPS.md` entry 3.2.
Synopsis 3.2. -/
theorem abs_det_fderiv_const_smul (a : ℝ) (x : V) :
    |(fderiv ℝ (fun y : V => a • y) x).det| = |a| ^ finrank ℝ V := by
  rw [show (fun y : V => a • y) = fun y => a • id y from rfl,
    fderiv_fun_const_smul differentiableAt_id, fderiv_id, ContinuousLinearMap.det_smul,
    ContinuousLinearMap.det_id, mul_one, abs_pow]

/-- `|a|⁻¹ ^ n = |a| ^ (-n)`. `GAPS.md` entry 3.2. Synopsis 3.2. -/
theorem abs_inv_pow_eq_rpow_neg (a : ℝ) (n : ℕ) : |a|⁻¹ ^ n = |a| ^ (-(n : ℝ)) := by
  rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (abs_nonneg a)]

omit [MeasurableSpace V] [BorelSpace V] in
/-- Pushforward along `x ↦ x - y` is translation of the argument by `y`. `GAPS.md` entry 3.2.
Synopsis 3.2. -/
theorem pushforwardCLM_subRight_apply (y : V) (φ : 𝓢(V, ℂ)) (x : V) :
    SchwartzMap.pushforwardCLM ℂ (Equiv.subRight y) (hasTemperateGrowth_sub_const y)
      (hasTemperateGrowth_add_const y) φ x = φ (x + y) := by
  refine Eq.trans (SchwartzMap.pushforwardCLM_apply ℂ (hasTemperateGrowth_sub_const y)
    (hasTemperateGrowth_add_const y) φ x) ?_
  refine Eq.trans (congrArg (fun r : ℝ => ((r : ℝ) : ℂ) • φ ((Equiv.subRight y).symm x))
    (abs_det_fderiv_subRight_symm y x)) ?_
  refine Eq.trans (congrArg (fun z : ℂ => z • φ ((Equiv.subRight y).symm x))
    Complex.ofReal_one) ?_
  exact (one_smul ℂ _).trans (congrArg φ (Equiv.subRight_symm_apply y x))

omit [MeasurableSpace V] [BorelSpace V] in
/-- Pushforward along `x ↦ -x` is precomposition with negation. `GAPS.md` entry 3.2.
Synopsis 3.2. -/
theorem pushforwardCLM_neg_apply (φ : 𝓢(V, ℂ)) (x : V) :
    SchwartzMap.pushforwardCLM ℂ (Equiv.neg V) hasTemperateGrowth_neg hasTemperateGrowth_neg φ x =
      φ (-x) := by
  refine Eq.trans (SchwartzMap.pushforwardCLM_apply ℂ hasTemperateGrowth_neg
    hasTemperateGrowth_neg φ x) ?_
  refine Eq.trans (congrArg
    (fun e : V ≃ V => ((|(fderiv ℝ (⇑e) x).det| : ℝ) : ℂ) • φ (e x)) Equiv.neg_symm) ?_
  refine Eq.trans (congrArg (fun r : ℝ => ((r : ℝ) : ℂ) • φ ((Equiv.neg V) x))
    (abs_det_fderiv_equiv_neg x)) ?_
  refine Eq.trans (congrArg (fun z : ℂ => z • φ ((Equiv.neg V) x)) Complex.ofReal_one) ?_
  exact (one_smul ℂ _).trans (congrArg φ (congrFun (Equiv.neg_apply V) x))

omit [MeasurableSpace V] [BorelSpace V] in
/-- Pushforward along `x ↦ a x` multiplies by `|a|⁻¹ ^ dim` and dilates the argument.
`GAPS.md` entry 3.2. Synopsis 3.2. -/
theorem pushforwardCLM_dilation_apply {a : ℝ} (ha : a ≠ 0) (φ : 𝓢(V, ℂ)) (x : V) :
    SchwartzMap.pushforwardCLM ℂ (dilationEquiv ha) (hasTemperateGrowth_const_smul a)
      (hasTemperateGrowth_const_smul a⁻¹) φ x =
      ((|a|⁻¹ ^ finrank ℝ V : ℝ) : ℂ) • φ (a⁻¹ • x) := by
  have hsymm : (⇑(dilationEquiv ha).symm : V → V) = fun y => a⁻¹ • y := by
    ext y
    exact dilationEquiv_symm_apply ha y
  refine Eq.trans (SchwartzMap.pushforwardCLM_apply ℂ (hasTemperateGrowth_const_smul a)
    (hasTemperateGrowth_const_smul a⁻¹) φ x) ?_
  rw [hsymm, abs_det_fderiv_const_smul, abs_inv]
  rfl

omit [MeasurableSpace V] [BorelSpace V] in
/-- Pushforward along `x ↦ a⁻¹ x` multiplies by `|a| ^ dim` and dilates by `a`.
`GAPS.md` entry 3.2. Synopsis 3.2. -/
theorem pushforwardCLM_dilation_inv_apply {a : ℝ} (ha : a ≠ 0) (φ : 𝓢(V, ℂ)) (x : V) :
    SchwartzMap.pushforwardCLM ℂ (dilationEquiv (inv_ne_zero ha))
      (hasTemperateGrowth_const_smul a⁻¹) (hasTemperateGrowth_const_smul (a⁻¹)⁻¹) φ x =
      ((|a| ^ finrank ℝ V : ℝ) : ℂ) • φ (a • x) := by
  have hsymm : (⇑(dilationEquiv (inv_ne_zero ha)).symm : V → V) =
      fun y => (a⁻¹)⁻¹ • y := by
    ext y
    exact dilationEquiv_symm_apply (inv_ne_zero ha) y
  refine Eq.trans (SchwartzMap.pushforwardCLM_apply ℂ (hasTemperateGrowth_const_smul a⁻¹)
    (hasTemperateGrowth_const_smul (a⁻¹)⁻¹) φ x) ?_
  rw [hsymm, abs_det_fderiv_const_smul, inv_inv]
  rfl

/-- Multiplication by `e^{-2πi⟪y, ·⟫}` shifts a Schwartz Fourier transform. `GAPS.md` entry 3.2.
Synopsis 3.2. -/
theorem fourier_smulLeftCLM_exp_neg_inner_apply (y : V) (φ : 𝓢(V, ℂ)) (ξ : V) :
    𝓕 (SchwartzMap.smulLeftCLM ℂ
      (fun v => Complex.exp (-(2 * π * Complex.I * inner ℝ y v))) φ) ξ = (𝓕 φ) (ξ + y) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  refine integral_congr_ae (ae_of_all volume fun v => ?_)
  change 𝐞 (-inner ℝ v ξ) •
      ((SchwartzMap.smulLeftCLM ℂ
        (fun w => Complex.exp (-(2 * π * Complex.I * inner ℝ y w))) φ) v) =
    𝐞 (-inner ℝ v (ξ + y)) • φ v
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_exp_neg_inner y),
    exp_neg_two_pi_I_inner_eq_fourierChar, Circle.smul_def, ← mul_smul, ← Circle.coe_mul,
    ← AddChar.map_add_eq_mul, ← Circle.smul_def]
  apply congrArg (fun t : ℝ => (𝐞 t) • φ v)
  rw [← neg_add, inner_add_right]

/-- The pushforward of a Fourier transform along a translation is modulation of the original.
`GAPS.md` entry 3.2. Synopsis 3.2. -/
theorem pushforwardCLM_fourier_subRight (y : V) (φ : 𝓢(V, ℂ)) :
    SchwartzMap.pushforwardCLM ℂ (Equiv.subRight y) (hasTemperateGrowth_sub_const y)
      (hasTemperateGrowth_add_const y) (𝓕 φ) =
      𝓕 (SchwartzMap.smulLeftCLM ℂ
        (fun v => Complex.exp (-(2 * π * Complex.I * inner ℝ y v))) φ) := by
  ext ξ
  exact (pushforwardCLM_subRight_apply y (𝓕 φ) ξ).trans
    (fourier_smulLeftCLM_exp_neg_inner_apply y φ ξ).symm

/-- Translating a Schwartz function multiplies its Fourier transform by `e^{2πi⟪ξ, y⟫}`.
`GAPS.md` entry 3.2. Synopsis 3.2. -/
theorem fourier_pushforwardCLM_subRight_apply (y : V) (φ : 𝓢(V, ℂ)) (ξ : V) :
    𝓕 (SchwartzMap.pushforwardCLM ℂ (Equiv.subRight y) (hasTemperateGrowth_sub_const y)
      (hasTemperateGrowth_add_const y) φ) ξ =
      Complex.exp (2 * π * Complex.I * inner ℝ ξ y) • (𝓕 φ) ξ := by
  have hfun : (SchwartzMap.pushforwardCLM ℂ (Equiv.subRight y) (hasTemperateGrowth_sub_const y)
      (hasTemperateGrowth_add_const y) φ : V → ℂ) = (φ : V → ℂ) ∘ fun v => v + y := by
    ext x
    exact pushforwardCLM_subRight_apply y φ x
  refine Eq.trans (congrFun (SchwartzMap.fourier_coe _) ξ) ?_
  refine Eq.trans (congrFun (congrArg (fun f : V → ℂ => 𝓕 f) hfun) ξ) ?_
  refine Eq.trans (congrFun (VectorFourier.fourierIntegral_comp_add_right (e := 𝐞)
    (μ := (volume : Measure V)) (L := innerₗ V) (φ : V → ℂ) y) ξ) ?_
  rw [innerₗ_apply_apply, Circle.smul_def, ← exp_two_pi_I_inner_eq_fourierChar ξ y]
  rfl

/-- Modulation of a Fourier transform is the Fourier transform of a translation.
`GAPS.md` entry 3.2. Synopsis 3.2. -/
theorem smulLeftCLM_fourier_eq_fourier_pushforward_subRight (y : V) (φ : 𝓢(V, ℂ)) :
    SchwartzMap.smulLeftCLM ℂ (fun x => Complex.exp (2 * π * Complex.I * inner ℝ x y)) (𝓕 φ) =
      𝓕 (SchwartzMap.pushforwardCLM ℂ (Equiv.subRight y) (hasTemperateGrowth_sub_const y)
        (hasTemperateGrowth_add_const y) φ) := by
  ext ξ
  rw [SchwartzMap.smulLeftCLM_apply_apply (by
    simpa [real_inner_comm] using hasTemperateGrowth_exp_inner y),
    fourier_pushforwardCLM_subRight_apply]

/-- The Fourier transform commutes with pushforward along negation. `GAPS.md` entry 3.2.
Synopsis 3.2. -/
theorem fourier_pushforwardCLM_neg (φ : 𝓢(V, ℂ)) :
    𝓕 (SchwartzMap.pushforwardCLM ℂ (Equiv.neg V) hasTemperateGrowth_neg
      hasTemperateGrowth_neg φ) =
      SchwartzMap.pushforwardCLM ℂ (Equiv.neg V) hasTemperateGrowth_neg
        hasTemperateGrowth_neg (𝓕 φ) := by
  ext ξ
  have hfun : (SchwartzMap.pushforwardCLM ℂ (Equiv.neg V) hasTemperateGrowth_neg
      hasTemperateGrowth_neg φ : V → ℂ) = (φ : V → ℂ) ∘ LinearIsometryEquiv.neg ℝ := by
    ext x
    exact (pushforwardCLM_neg_apply φ x).trans
      (congrArg (⇑φ) (congrFun LinearIsometryEquiv.coe_neg.symm x))
  refine Eq.trans (congrFun (SchwartzMap.fourier_coe _) ξ) ?_
  refine Eq.trans (congrFun (congrArg (fun f : V → ℂ => 𝓕 f) hfun) ξ) ?_
  refine Eq.trans (Real.fourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ)
    (φ : V → ℂ) ξ) ?_
  refine Eq.trans (congrFun (SchwartzMap.fourier_coe φ).symm
    (LinearIsometryEquiv.neg ℝ ξ)) ?_
  exact (congrArg (fun z : V => (𝓕 φ) z)
    (congrFun (LinearIsometryEquiv.coe_neg (R := ℝ)) ξ)).trans
    (pushforwardCLM_neg_apply (𝓕 φ) ξ).symm

/-- The constant Jacobian `|a| ^ dim` cancels the Haar factor of dilation. `GAPS.md` entry 3.2.
Synopsis 3.2. -/
theorem fourier_abs_pow_smul_comp_smul {a : ℝ} (ha : a ≠ 0) (φ : V → ℂ) (ξ : V) :
    𝓕 (fun x => ((|a| ^ finrank ℝ V : ℝ) : ℂ) • φ (a • x)) ξ = (𝓕 φ) (a⁻¹ • ξ) := by
  set s : ℂ := ((|a| ^ finrank ℝ V : ℝ) : ℂ)
  rw [Real.fourier_eq, Real.fourier_eq]
  have hinner : ∀ v, inner ℝ (a • v) (a⁻¹ • ξ) = inner ℝ v ξ := by
    intro v
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  simp_rw [← hinner]
  have hcomm : ∀ v, 𝐞 (-inner ℝ (a • v) (a⁻¹ • ξ)) • (s • φ (a • v)) =
      s • (𝐞 (-inner ℝ (a • v) (a⁻¹ • ξ)) • φ (a • v)) := by
    intro v
    rw [Circle.smul_def, ← mul_smul, mul_comm, mul_smul, ← Circle.smul_def]
  simp_rw [hcomm, integral_smul]
  have hcv : ∫ v, 𝐞 (-inner ℝ (a • v) (a⁻¹ • ξ)) • φ (a • v) =
      |(a ^ finrank ℝ V)⁻¹| • ∫ w, 𝐞 (-inner ℝ w (a⁻¹ • ξ)) • φ w := by
    simpa using Measure.integral_comp_smul (volume : Measure V)
      (fun w => 𝐞 (-inner ℝ w (a⁻¹ • ξ)) • φ w) a
  have hr : s * ((|(a ^ finrank ℝ V)⁻¹| : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one]
    congr 1
    rw [abs_inv, abs_pow, mul_inv_cancel₀ (pow_ne_zero _ (abs_ne_zero.mpr ha))]
  have hsm : s • (|(a ^ finrank ℝ V)⁻¹| • ∫ w, 𝐞 (-inner ℝ w (a⁻¹ • ξ)) • φ w) =
      (s * ((|(a ^ finrank ℝ V)⁻¹| : ℝ) : ℂ)) •
        ∫ w, 𝐞 (-inner ℝ w (a⁻¹ • ξ)) • φ w := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), ← mul_smul]
    rfl
  refine Eq.trans (congrArg (fun z => s • z) hcv) ?_
  refine Eq.trans hsm ?_
  refine Eq.trans (congrArg (fun z : ℂ => z • ∫ w, 𝐞 (-inner ℝ w (a⁻¹ • ξ)) • φ w) hr) ?_
  rw [one_smul]

/-- Pushforward along dilation `a`, on the Fourier side, is the scalar times dilation by `a⁻¹`.
`GAPS.md` entry 3.2. Synopsis 3.2. -/
theorem pushforwardCLM_fourier_dilation {a : ℝ} (ha : a ≠ 0) (φ : 𝓢(V, ℂ)) :
    SchwartzMap.pushforwardCLM ℂ (dilationEquiv ha) (hasTemperateGrowth_const_smul a)
        (hasTemperateGrowth_const_smul a⁻¹) (𝓕 φ) =
      ((|a| ^ (-(finrank ℝ V : ℝ)) : ℝ) : ℂ) •
        𝓕 (SchwartzMap.pushforwardCLM ℂ (dilationEquiv (inv_ne_zero ha))
          (hasTemperateGrowth_const_smul a⁻¹) (hasTemperateGrowth_const_smul (a⁻¹)⁻¹) φ) := by
  ext ξ
  set ψ := SchwartzMap.pushforwardCLM ℂ (dilationEquiv (inv_ne_zero ha))
    (hasTemperateGrowth_const_smul a⁻¹) (hasTemperateGrowth_const_smul (a⁻¹)⁻¹) φ
  have hfun : (ψ : V → ℂ) =
      fun x => ((|a| ^ finrank ℝ V : ℝ) : ℂ) • (φ : V → ℂ) (a • x) := by
    ext x
    exact pushforwardCLM_dilation_inv_apply ha φ x
  have hft : 𝓕 (ψ : V → ℂ) ξ = 𝓕 (φ : V → ℂ) (a⁻¹ • ξ) :=
    (congrFun (congrArg (fun f : V → ℂ => 𝓕 f) hfun) ξ).trans
      (fourier_abs_pow_smul_comp_smul ha (φ : V → ℂ) ξ)
  refine (pushforwardCLM_dilation_apply ha (𝓕 φ) ξ).trans ?_
  refine (congrArg (fun z : ℂ => ((|a|⁻¹ ^ finrank ℝ V : ℝ) : ℂ) • z)
    (congrFun (SchwartzMap.fourier_coe φ) (a⁻¹ • ξ))).trans ?_
  refine (congrArg (fun r : ℝ => ((r : ℝ) : ℂ) • 𝓕 (φ : V → ℂ) (a⁻¹ • ξ))
    (abs_inv_pow_eq_rpow_neg a (finrank ℝ V))).trans ?_
  refine (congrArg (fun z : ℂ => ((|a| ^ (-(finrank ℝ V : ℝ)) : ℝ) : ℂ) • z)
    hft.symm).trans ?_
  exact (congrArg (fun z : ℂ => ((|a| ^ (-(finrank ℝ V : ℝ)) : ℝ) : ℂ) • z)
    (congrFun (SchwartzMap.fourier_coe ψ).symm ξ)).trans (smul_apply _ _ _).symm

section Rules

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- **Translation rule** (Synopsis 3.2; `GAPS.md` entry 3.2): `𝓕(τ_y u) = e^{-2πi⟪y, ξ⟫} 𝓕 u`.
Grafakos, *Classical Fourier Analysis*, Proposition 2.3.22 (8), p. 130. -/
theorem fourier_translate (y : V) (u : 𝓢'(V, F)) :
    𝓕 (translate F y u) = smulLeftCLM F
      (fun ξ => Complex.exp (-(2 * π * Complex.I * inner ℝ y ξ))) (𝓕 u) := by
  ext φ
  refine Eq.trans (TemperedDistribution.fourier_apply _ φ) ?_
  refine Eq.trans (congrArg (fun T : 𝓢'(V, F) => T (𝓕 φ))
    (congrArg (fun T : 𝓢'(V, F) →L[ℂ] 𝓢'(V, F) => T u)
      (translate_def (F := F) y))) ?_
  refine Eq.trans (TemperedDistribution.compCLM_apply_apply
    (hasTemperateGrowth_sub_const y) (hasTemperateGrowth_add_const y) u (𝓕 φ)) ?_
  refine Eq.trans (congrArg (⇑u) (pushforwardCLM_fourier_subRight y φ)) ?_
  refine Eq.trans (TemperedDistribution.fourier_apply u _).symm ?_
  exact (TemperedDistribution.smulLeftCLM_apply_apply
    (fun v => Complex.exp (-(2 * π * Complex.I * inner ℝ y v))) (𝓕 u) φ).symm

omit [CompleteSpace F] in
/-- **Modulation rule** (Synopsis 3.2; `GAPS.md` entry 3.2):
`𝓕(e^{2πi⟪x, y⟫} u) = τ_y 𝓕 u`. Grafakos, *Classical Fourier Analysis*, Proposition 2.3.22 (9),
p. 130. -/
theorem fourier_smulLeftCLM_exp_inner (y : V) (u : 𝓢'(V, F)) :
    𝓕 (smulLeftCLM F (fun x => Complex.exp (2 * π * Complex.I * inner ℝ x y)) u) =
      translate F y (𝓕 u) := by
  ext φ
  refine Eq.trans (TemperedDistribution.fourier_apply _ φ) ?_
  refine Eq.trans (TemperedDistribution.smulLeftCLM_apply_apply _ u (𝓕 φ)) ?_
  refine Eq.trans (congrArg (⇑u)
    (smulLeftCLM_fourier_eq_fourier_pushforward_subRight y φ)) ?_
  refine Eq.trans (TemperedDistribution.fourier_apply u _).symm ?_
  refine Eq.trans (TemperedDistribution.compCLM_apply_apply
    (hasTemperateGrowth_sub_const y) (hasTemperateGrowth_add_const y) (𝓕 u) φ).symm ?_
  exact (congrArg (fun T : 𝓢'(V, F) => T φ)
    (congrArg (fun T : 𝓢'(V, F) →L[ℂ] 𝓢'(V, F) => T (𝓕 u))
      (translate_def (F := F) y))).symm

omit [CompleteSpace F] in
/-- **Reflection rule** (Synopsis 3.2; `GAPS.md` entry 3.2): `𝓕 ũ = (𝓕 u)~`. Grafakos,
*Classical Fourier Analysis*, Proposition 2.3.22 (5), p. 130. -/
theorem fourier_reflect (u : 𝓢'(V, F)) : 𝓕 (reflect F u) = reflect F (𝓕 u) := by
  ext φ
  refine Eq.trans (TemperedDistribution.fourier_apply _ φ) ?_
  refine Eq.trans (congrArg (fun T : 𝓢'(V, F) => T (𝓕 φ))
    (congrArg (fun T : 𝓢'(V, F) →L[ℂ] 𝓢'(V, F) => T u)
      (reflect_def (F := F)))) ?_
  refine Eq.trans (TemperedDistribution.compCLM_apply_apply hasTemperateGrowth_neg
    hasTemperateGrowth_neg u (𝓕 φ)) ?_
  refine Eq.trans (congrArg (⇑u) (fourier_pushforwardCLM_neg φ).symm) ?_
  refine Eq.trans (TemperedDistribution.fourier_apply u _).symm ?_
  refine Eq.trans (TemperedDistribution.compCLM_apply_apply hasTemperateGrowth_neg
    hasTemperateGrowth_neg (𝓕 u) φ).symm ?_
  exact (congrArg (fun T : 𝓢'(V, F) => T φ)
    (congrArg (fun T : 𝓢'(V, F) →L[ℂ] 𝓢'(V, F) => T (𝓕 u))
      (reflect_def (F := F)))).symm

omit [CompleteSpace F] in
/-- **Dilation rule** (Synopsis 3.2; `GAPS.md` entry 3.2): for `a ≠ 0`,
`𝓕(u(a ·)) = |a|^{-n} (𝓕 u)(a⁻¹ ·)`, `n = dim V`. Grafakos, *Classical Fourier Analysis*,
Proposition 2.3.22 (7), p. 130. -/
theorem fourier_dilate {a : ℝ} (ha : a ≠ 0) (u : 𝓢'(V, F)) :
    𝓕 (dilate F ha u) =
      ((|a| ^ (-(finrank ℝ V : ℝ)) : ℝ) : ℂ) • dilate F (inv_ne_zero ha) (𝓕 u) := by
  ext φ
  set c : ℂ := ((|a| ^ (-(finrank ℝ V : ℝ)) : ℝ) : ℂ)
  refine Eq.trans (TemperedDistribution.fourier_apply _ φ) ?_
  refine Eq.trans (congrArg (fun T : 𝓢'(V, F) => T (𝓕 φ))
    (congrArg (fun T : 𝓢'(V, F) →L[ℂ] 𝓢'(V, F) => T u)
      (dilate_def (F := F) ha))) ?_
  refine Eq.trans (TemperedDistribution.compCLM_apply_apply (hasTemperateGrowth_const_smul a)
    (hasTemperateGrowth_const_smul a⁻¹) u (𝓕 φ)) ?_
  refine Eq.trans (congrArg (⇑u) (pushforwardCLM_fourier_dilation ha φ)) ?_
  refine Eq.trans (u.map_smul c _) ?_
  refine Eq.trans (congrArg (fun z => c • z)
    (TemperedDistribution.fourier_apply u _).symm) ?_
  refine Eq.trans (congrArg (fun z => c • z) (TemperedDistribution.compCLM_apply_apply
    (hasTemperateGrowth_const_smul a⁻¹) (hasTemperateGrowth_const_smul (a⁻¹)⁻¹)
    (𝓕 u) φ).symm) ?_
  refine Eq.trans (congrArg (fun z => c • z) (congrArg (fun T : 𝓢'(V, F) => T φ)
    (congrArg (fun T : 𝓢'(V, F) →L[ℂ] 𝓢'(V, F) => T (𝓕 u))
      (dilate_def (F := F) (inv_ne_zero ha)))).symm) ?_
  exact (smul_apply (dilate F (inv_ne_zero ha) (𝓕 u)) c φ).symm

end Rules

omit [MeasurableSpace V] [BorelSpace V] in
/-- Translation sends the point mass at `x - y` to the point mass at `x`. `GAPS.md` entry 3.3.
Synopsis 3.3. -/
theorem translate_delta (y x : V) : translate ℂ y (delta (x - y)) = delta x := by
  refine Eq.trans (TemperedDistribution.compCLM_delta (hasTemperateGrowth_sub_const y)
    (hasTemperateGrowth_add_const y) x) ?_
  rw [abs_det_fderiv_subRight, inv_one, Complex.ofReal_one, one_smul]

/-- Multiplication of Lebesgue measure by a temperate function is that function's distribution.
`GAPS.md` entry 3.3. Synopsis 3.3. -/
theorem smulLeftCLM_volume_toTemperedDistribution {g : V → ℂ} (hg : g.HasTemperateGrowth) :
    smulLeftCLM ℂ g (volume : Measure V).toTemperedDistribution = hg.toTemperedDistribution := by
  ext φ
  change ∫ x, (SchwartzMap.smulLeftCLM ℂ g φ) x = ∫ x, φ x • g x
  refine integral_congr_ae (ae_of_all volume fun x => ?_)
  rw [SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul, mul_comm, ← smul_eq_mul]

/-- **Transform of a point mass** (Synopsis 3.3; `GAPS.md` entry 3.3): `𝓕 δ_{x₀}` is the
function `ξ ↦ e^{-2πi⟪x₀, ξ⟫}`. Grafakos, *Classical Fourier Analysis*, Example 2.3.8, p. 123. -/
theorem fourier_delta (x₀ : V) :
    𝓕 (delta x₀) = (hasTemperateGrowth_exp_neg_inner x₀).toTemperedDistribution := by
  have htr : delta x₀ = translate ℂ x₀ (delta (0 : V)) :=
    ((congrArg (⇑(translate ℂ x₀)) (congrArg delta (sub_self x₀))).symm.trans
      (translate_delta x₀ x₀)).symm
  rw [htr, fourier_translate, TemperedDistribution.fourier_delta_zero,
    smulLeftCLM_volume_toTemperedDistribution]

/-- **Transform of the constant `1`** (Synopsis 3.3; `GAPS.md` entry 3.3): `𝓕 1 = δ₀`, the
constant being the distribution of Lebesgue measure. Grafakos, *Classical Fourier Analysis*,
Example 2.3.9, p. 124. -/
theorem fourier_volume_toTemperedDistribution :
    𝓕 ((volume : Measure V).toTemperedDistribution) = delta 0 := by
  ext φ
  change ∫ x, (𝓕 φ) x = φ 0
  have h0 : (𝓕⁻ (𝓕 φ)) 0 = ∫ x : V, (𝓕 φ) x := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul]
  rw [← h0, FourierTransform.fourierInv_fourier_eq]

/-- **Transform of an exponential** (Synopsis 3.3; `GAPS.md` entry 3.3):
`𝓕 e^{2πi⟪x, x₀⟫} = δ_{x₀}`. Grafakos, *Classical Fourier Analysis*, Proposition 2.3.22 (9),
p. 130, applied to `1`. -/
theorem fourier_exp_inner (x₀ : V) :
    𝓕 (hasTemperateGrowth_exp_inner x₀).toTemperedDistribution = delta x₀ := by
  rw [← smulLeftCLM_volume_toTemperedDistribution (hasTemperateGrowth_exp_inner x₀)]
  have hfun : (fun ξ : V => Complex.exp (2 * π * Complex.I * inner ℝ x₀ ξ)) =
      fun x => Complex.exp (2 * π * Complex.I * inner ℝ x x₀) := by
    ext x
    rw [real_inner_comm]
  rw [hfun, fourier_smulLeftCLM_exp_inner, fourier_volume_toTemperedDistribution]
  exact (congrArg (⇑(translate ℂ x₀)) (congrArg delta (sub_self x₀))).symm.trans
    (translate_delta x₀ x₀)

/-- **Transform of a derivative of `δ₀`** (Synopsis 3.3; `GAPS.md` entry 3.3):
`𝓕(∂_m δ₀) = 2πi⟪ξ, m⟫`. Grafakos, *Classical Fourier Analysis*, Proposition 2.3.22 (10),
p. 130. -/
theorem fourier_lineDerivOp_delta (m : V) :
    𝓕 (∂_{m} (delta (0 : V))) = (2 * π * Complex.I) •
      ((by fun_prop : (fun ξ : V => ((inner ℝ ξ m : ℝ) : ℂ)).HasTemperateGrowth)
        |>.toTemperedDistribution) := by
  rw [TemperedDistribution.fourier_lineDerivOp_eq, TemperedDistribution.fourier_delta_zero]
  exact congrArg (fun T : 𝓢'(V, ℂ) => (2 * π * Complex.I) • T)
    (smulLeftCLM_volume_toTemperedDistribution (by fun_prop))

/-- **Transform of a linear function** (Synopsis 3.3; `GAPS.md` entry 3.3):
`𝓕 ⟪x, m⟫ = (i/2π) ∂_m δ₀`, the coordinate-free form of `x^α` with `|α| = 1`. Grafakos,
*Classical Fourier Analysis*, Proposition 2.3.22 (9), p. 130. -/
theorem fourier_inner (m : V) :
    𝓕 ((by fun_prop : (fun x : V => ((inner ℝ x m : ℝ) : ℂ)).HasTemperateGrowth)
        |>.toTemperedDistribution) = (Complex.I / (2 * π)) • ∂_{m} (delta (0 : V)) := by
  rw [← smulLeftCLM_volume_toTemperedDistribution (by fun_prop)]
  have h := TemperedDistribution.lineDerivOp_fourier_eq
    ((volume : Measure V).toTemperedDistribution) m
  rw [fourier_volume_toTemperedDistribution, FourierTransform.fourier_smul] at h
  have hcoef : Complex.I / (2 * π) * -(2 * π * Complex.I) = 1 := by
    have hcast : (↑(2 * π) : ℂ) = 2 * (π : ℂ) := by
      rw [Complex.ofReal_mul (2 : ℝ) π, Complex.ofReal_ofNat 2]
    rw [div_eq_mul_inv, ← hcast]
    have ha : (↑(2 * π) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    calc
      Complex.I * (↑(2 * π))⁻¹ * -(↑(2 * π) * Complex.I)
        = Complex.I * ((↑(2 * π))⁻¹ * -(↑(2 * π) * Complex.I)) := by rw [mul_assoc]
      _ = Complex.I * -((↑(2 * π))⁻¹ * (↑(2 * π) * Complex.I)) := by rw [mul_neg]
      _ = Complex.I * -(((↑(2 * π))⁻¹ * ↑(2 * π)) * Complex.I) := by rw [← mul_assoc]
      _ = Complex.I * -(1 * Complex.I) := by rw [inv_mul_cancel₀ ha]
      _ = -(Complex.I * Complex.I) := by rw [one_mul, mul_neg]
      _ = 1 := by rw [Complex.I_mul_I, neg_neg]
  calc
    𝓕 (smulLeftCLM ℂ (fun x : V => ((inner ℝ x m : ℝ) : ℂ))
        (volume : Measure V).toTemperedDistribution)
      = (1 : ℂ) • 𝓕 (smulLeftCLM ℂ (fun x : V => ((inner ℝ x m : ℝ) : ℂ))
          (volume : Measure V).toTemperedDistribution) := (one_smul _ _).symm
    _ = (Complex.I / (2 * π) * -(2 * π * Complex.I)) • 𝓕 (smulLeftCLM ℂ
          (fun x : V => ((inner ℝ x m : ℝ) : ℂ))
          (volume : Measure V).toTemperedDistribution) := by rw [← hcoef]
    _ = (Complex.I / (2 * π)) • (-(2 * π * Complex.I) • 𝓕 (smulLeftCLM ℂ
          (fun x : V => ((inner ℝ x m : ℝ) : ℂ))
          (volume : Measure V).toTemperedDistribution)) := by rw [mul_smul]
    _ = (Complex.I / (2 * π)) • ∂_{m} (delta (0 : V)) := by rw [← h]

/-! ### Point support -/

/-- **Distributions supported at a point** (Synopsis 3.4; `GAPS.md` entry 3.4): if
`supp u ⊆ {x₀}`, then `u` is a finite linear combination of iterated derivatives of `δ_{x₀}`
along the vectors of a basis `b`. Grafakos, *Classical Fourier Analysis*, Proposition 2.4.1,
p. 134. -/
theorem exists_eq_sum_iteratedLineDerivOp_delta {ι : Type*} [Fintype ι]
    (b : Basis ι ℝ V) {u : 𝓢'(V, ℂ)} {x₀ : V} (hu : Distribution.dsupport u ⊆ {x₀}) :
    ∃ (k : ℕ) (c : (j : Fin (k + 1)) → (Fin j → ι) → ℂ),
      u = ∑ j, ∑ m, c j m • ∂^{fun i => b (m i)} (delta x₀) := by
  sorry

/-- **Distributions with transform supported at the origin are polynomials** (Synopsis 3.4;
`GAPS.md` entry 3.4): if `supp 𝓕 u ⊆ {0}`, then `u` is (the distribution of) a polynomial in
the coordinates of a basis. Grafakos, *Classical Fourier Analysis*, Corollary 2.4.2, p. 135. -/
theorem exists_mvPolynomial_of_dsupport_fourier_subset {ι : Type*} [Fintype ι]
    (b : Basis ι ℝ V) {u : 𝓢'(V, ℂ)} (hu : Distribution.dsupport ⇑(𝓕 u : 𝓢'(V, ℂ)) ⊆ {0}) :
    ∃ P : MvPolynomial ι ℂ, ∃ h : (fun x => MvPolynomial.eval (fun i => (b.repr x i : ℂ)) P)
      |>.HasTemperateGrowth, u = h.toTemperedDistribution := by
  sorry

/-! ### Homogeneity -/

/-- **Homogeneity under the Fourier transform** (Synopsis 3.5(a); `GAPS.md` entry 3.5): `𝓕 u` is
homogeneous of degree `-n - γ` iff `u` is homogeneous of degree `γ`, `n = dim V`. Grafakos,
*Classical Fourier Analysis*, Exercise 2.3.9, pp. 132–133. -/
theorem isHomogeneous_fourier_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {u : 𝓢'(V, F)} {γ : ℂ} :
    IsHomogeneous (𝓕 u) (-(finrank ℝ V : ℂ) - γ) ↔ IsHomogeneous u γ := by
  have he (a : ℝ) (ha : 0 < a) :
      dilate F ha.ne' u = ((a : ℂ) ^ γ) • u ↔
      dilate F (inv_ne_zero ha.ne') (𝓕 u) =
        ((↑(a⁻¹) : ℂ) ^ (-(finrank ℝ V : ℂ) - γ)) • 𝓕 u := by
    have hc : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    rw [← (FourierTransform.fourierCLE ℂ 𝓢'(V, F)).injective.eq_iff,
      FourierTransform.fourierCLE_apply, FourierTransform.fourierCLE_apply,
      fourier_dilate, FourierTransform.fourier_smul, abs_of_pos ha,
      Real.rpow_neg ha.le, Real.rpow_natCast, Complex.ofReal_inv, Complex.ofReal_pow,
      inv_smul_eq_iff₀ (pow_ne_zero _ hc), smul_smul, Complex.ofReal_inv,
      Complex.inv_cpow_ofReal_nonneg ha.le, ← Complex.cpow_neg, neg_sub,
      sub_neg_eq_add, add_comm, Complex.cpow_add _ _ hc, Complex.cpow_natCast]
  constructor
  · intro h a ha
    exact (he a ha).mpr (h _ (inv_pos.mpr ha))
  · intro h a ha
    simpa only [inv_inv] using (he a⁻¹ (inv_pos.mpr ha)).mp (h _ (inv_pos.mpr ha))

omit [MeasurableSpace V] [BorelSpace V] in
/-- **`δ₀` is homogeneous of degree `-n`** (Synopsis 3.5(a); `GAPS.md` entry 3.5). Grafakos,
*Classical Fourier Analysis*, Exercise 2.3.9, pp. 132–133. -/
theorem isHomogeneous_delta_zero : IsHomogeneous (delta (0 : V)) (-(finrank ℝ V : ℂ)) := by
  intro a ha
  ext φ
  rw [dilate_def, TemperedDistribution.compCLM_apply_apply (hasTemperateGrowth_const_smul a)
    (hasTemperateGrowth_const_smul a⁻¹), delta_apply, pushforwardCLM_dilation_apply,
    smul_zero, abs_of_pos ha, inv_pow, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.cpow_neg, Complex.cpow_natCast]
  rfl

/-! ### Compact support and Paley–Wiener–Schwartz -/

/-- **The transform of a compactly supported distribution is entire** (Synopsis 3.8; `GAPS.md`
entry 3.8): if `supp u` is compact, then `𝓕 u` is the distribution of the restriction to `ℝⁿ` of
an entire function `U` on `ℂⁿ`, of temperate growth on `ℝⁿ`. Grafakos, *Classical Fourier
Analysis*, Theorem 2.3.21, p. 129. -/
theorem exists_differentiable_fourier_of_isCompact_dsupport {ι : Type*} [Fintype ι]
    {u : 𝓢'(EuclideanSpace ℝ ι, ℂ)} (hu : IsCompact (Distribution.dsupport u)) :
    ∃ U : (ι → ℂ) → ℂ, Differentiable ℂ U ∧
      ∃ h : (fun ξ : EuclideanSpace ℝ ι => U fun i => (ξ i : ℂ)).HasTemperateGrowth,
        𝓕 u = h.toTemperedDistribution := by
  sorry

/-- **In positive dimension no nonzero Schwartz function and its transform both have compact
support** (Synopsis 3.8, GAPS.md entry 3.8).
Grafakos, *Classical Fourier Analysis*, Exercise 2.3.6, p. 132. -/
theorem schwartzMap_eq_zero_of_hasCompactSupport_fourier [Nontrivial V] (φ : 𝓢(V, ℂ))
    (hφ : HasCompactSupport φ) (hφ' : HasCompactSupport (𝓕 (φ : V → ℂ))) : φ = 0 := by
  have h := Measure.eq_of_ae_eq (ae_eq_zero_of_hasCompactSupport_fourier φ.integrable hφ hφ')
    φ.continuous continuous_zero
  ext x
  exact congrFun h x

/-- **The Paley–Wiener–Schwartz theorem** (Synopsis 3.9; `GAPS.md` entry 3.9): for `R > 0` and
`F` entire, `F|ℝ` is the Fourier transform of a tempered distribution supported in `[-R, R]`
iff `|F(ζ)| ≤ C (1 + |ζ|)^N e^{2πR|Im ζ|}` for some `C`, `N`. Zayed, *Handbook of Function and
Generalized Function Transformations*, Theorem 12.28, p. 253. -/
theorem paleyWienerSchwartz {R : ℝ} (hR : 0 < R) {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    (∃ u : 𝓢'(ℝ, ℂ), Distribution.dsupport u ⊆ Icc (-R) R ∧
        ∀ φ : 𝓢(ℝ, ℂ), 𝓕 u φ = ∫ x : ℝ, F x * φ x) ↔
      ∃ C N : ℝ, ∀ ζ, ‖F ζ‖ ≤ C * (1 + ‖ζ‖) ^ N * Real.exp (2 * π * R * |ζ.im|) := by
  sorry

/-- **Exponential type and polynomial growth on the real line** (Synopsis 3.9; `GAPS.md`
entry 3.9): an entire function of exponential type at most `2πR` that grows at most
polynomially on `ℝ` satisfies `|F(ζ)| ≤ C' (1 + |ζ|)^{N'} e^{2πR|Im ζ|}` on `ℂ`
(Phragmén–Lindelöf). Zayed, *Handbook of Function and Generalized Function Transformations*,
Theorem 12.28, p. 253. -/
theorem norm_le_of_hasExponentialTypeLE_of_polynomial {R : ℝ} {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hτ : HasExponentialTypeLE F (2 * π * R)) {C N : ℝ}
    (hN : ∀ x : ℝ, ‖F x‖ ≤ C * (1 + |x|) ^ N) :
    ∃ C' N' : ℝ, ∀ ζ, ‖F ζ‖ ≤ C' * (1 + ‖ζ‖) ^ N' * Real.exp (2 * π * R * |ζ.im|) := by
  sorry

/-! ### Bernstein's inequality -/

open scoped ContDiff

/-- **Smoothness of band-limited bounded functions** (Synopsis 3.10; `GAPS.md` entry 3.10): if
`f ∈ L^∞(V)` and the support of `𝓕 f` lies in the closed ball of radius `R`, then `f` agrees
almost everywhere with a smooth function. Grafakos, *Classical Fourier Analysis*,
Exercise 2.3.11, p. 133. -/
theorem exists_contDiff_ae_eq_of_dsupport_fourier_subset {f : V → ℂ} (hf : MemLp f ⊤) {R : ℝ}
    (hs : Distribution.dsupport
      ⇑(𝓕 ((hf.toLp f : Lp ℂ ⊤ (volume : Measure V)) : 𝓢'(V, ℂ)) : 𝓢'(V, ℂ)) ⊆
      Metric.closedBall 0 R) :
    ∃ g : V → ℂ, ContDiff ℝ ∞ g ∧ f =ᵐ[volume] g := by
  sorry

/-- **Bernstein's inequality** (Synopsis 3.10; `GAPS.md` entry 3.10): for every `k` there is a
constant `C`, depending only on `k` and `V`, such that if `f ∈ L^∞(V)`, `R > 0`, the support of
`𝓕 f` lies in the closed ball of radius `R`, and `g` is a smooth function equal to `f` almost
everywhere, then `‖Dᵏ g(x)‖ ≤ C Rᵏ ‖f‖_∞` for all `x`. Grafakos, *Classical Fourier Analysis*,
Exercise 2.3.11, p. 133. -/
theorem exists_norm_iteratedFDeriv_le_of_dsupport_fourier_subset (k : ℕ) :
    ∃ C : ℝ, ∀ {f : V → ℂ} (hf : MemLp f ⊤) {R : ℝ}, 0 < R →
      Distribution.dsupport
      ⇑(𝓕 ((hf.toLp f : Lp ℂ ⊤ (volume : Measure V)) : 𝓢'(V, ℂ)) : 𝓢'(V, ℂ)) ⊆
        Metric.closedBall 0 R →
      ∀ g : V → ℂ, ContDiff ℝ ∞ g → f =ᵐ[volume] g →
        ∀ x, ‖iteratedFDeriv ℝ k g x‖ ≤ C * R ^ k * (eLpNorm f ⊤ volume).toReal := by
  sorry

end SFIT.Fourier
