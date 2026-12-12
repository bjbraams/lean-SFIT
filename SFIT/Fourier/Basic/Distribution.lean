/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.ChangeOfVariables
public import TauCeti.Topology.Algebra.Module.Determinant

/-!
# Translation, reflection, dilation and homogeneity of tempered distributions

For a finite-dimensional real normed space `V`, this file defines the translation
`τ_y u = u(· - y)`, the reflection `ũ = u(-·)` and the dilation `u(a ·)` (`a ≠ 0`) of tempered
distributions `u ∈ 𝓢'(V, F)`, as Tau Ceti's pullbacks `TemperedDistribution.compCLM` along the
affine bijections `x ↦ x - y`, `x ↦ -x` and `x ↦ a x`, and the predicate of homogeneity of
degree `γ ∈ ℂ`: `u(a ·) = a^γ u` for every `a > 0`. On a function of temperate growth each
operation is composition with the corresponding map (`translate_toTemperedDistribution`,
`reflect_toTemperedDistribution`, `dilate_toTemperedDistribution`).

Synopsis 3.2 and 3.5; `GAPS.md` section 3, "Definitions needed". Grafakos, *Classical Fourier
Analysis*, Definition 2.3.11 and Proposition 2.3.22, pp. 124 and 130–131, and Exercise 2.3.9,
pp. 132–133.

## Main definitions

* `SFIT.Fourier.translate y`, `SFIT.Fourier.reflect`, `SFIT.Fourier.dilate a ha`.
* `SFIT.Fourier.IsHomogeneous u γ`.
-/

public noncomputable section

open MeasureTheory Module
open scoped SchwartzMap

namespace SFIT.Fourier

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### The affine bijections and their temperate growth -/

/-- Subtraction of a fixed vector has temperate growth.
Synopsis 3.2, GAPS.md entry 3.2. Grafakos, Definition 2.3.11, p. 124. -/
theorem hasTemperateGrowth_sub_const (y : V) : (fun x : V => x - y).HasTemperateGrowth :=
  (ContinuousLinearMap.id ℝ V).hasTemperateGrowth.sub (.const y)

/-- Translation by a fixed vector has temperate growth.
Synopsis 3.2, GAPS.md entry 3.2. Grafakos, Definition 2.3.11, p. 124. -/
theorem hasTemperateGrowth_add_const (y : V) : (fun x : V => x + y).HasTemperateGrowth :=
  (ContinuousLinearMap.id ℝ V).hasTemperateGrowth.add (.const y)

/-- Reflection through the origin has temperate growth.
Synopsis 3.2, GAPS.md entry 3.2. Grafakos, Definition 2.3.11, p. 124. -/
theorem hasTemperateGrowth_neg : (fun x : V => -x).HasTemperateGrowth :=
  (-ContinuousLinearMap.id ℝ V).hasTemperateGrowth

/-- Scalar dilation has temperate growth, including at scale zero.
Synopsis 3.2, GAPS.md entry 3.2. Grafakos, Definition 2.3.11, p. 124. -/
theorem hasTemperateGrowth_const_smul (a : ℝ) : (fun x : V => a • x).HasTemperateGrowth :=
  (a • ContinuousLinearMap.id ℝ V).hasTemperateGrowth

/-- The dilation `x ↦ a x` of `V` as a bijection, for `a ≠ 0`. GAPS and Synopsis 3.2. -/
@[expose]
def dilationEquiv {a : ℝ} (ha : a ≠ 0) : V ≃ V :=
  (LinearEquiv.smulOfNeZero ℝ V a ha).toEquiv

/-- The dilation bijection acts by real scalar multiplication.
Synopsis 3.2, GAPS.md entry 3.2. Grafakos, Definition 2.3.11, p. 124. -/
@[simp]
theorem dilationEquiv_apply {a : ℝ} (ha : a ≠ 0) (x : V) : dilationEquiv ha x = a • x :=
  rfl

/-- Inverse dilation acts by multiplication by the reciprocal scale.
Synopsis 3.2, GAPS.md entry 3.2. Grafakos, Definition 2.3.11, p. 124. -/
@[simp]
theorem dilationEquiv_symm_apply {a : ℝ} (ha : a ≠ 0) (x : V) :
    (dilationEquiv ha).symm x = a⁻¹ • x :=
  rfl

section TVS

variable [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousConstSMul ℂ F]

variable (F) in
/-- **Translation of tempered distributions** `τ_y u = u(· - y)`, the pullback along
`x ↦ x - y`: `(τ_y u)(φ) = u(φ(· + y))`. Total (no junk value). Grafakos, *Classical Fourier
Analysis*, Definition 2.3.11, p. 124. GAPS and Synopsis 3.2. -/
@[expose]
def translate (y : V) : 𝓢'(V, F) →L[ℂ] 𝓢'(V, F) :=
  TemperedDistribution.compCLM F (Equiv.subRight y) (hasTemperateGrowth_sub_const y)
    (hasTemperateGrowth_add_const y)

variable (F) in
/-- **Reflection of tempered distributions** `ũ = u(-·)`, the pullback along `x ↦ -x`:
`ũ(φ) = u(φ(-·))`. Total (no junk value). Grafakos, *Classical Fourier Analysis*,
Definition 2.3.11, p. 124. GAPS and Synopsis 3.2. -/
@[expose]
def reflect : 𝓢'(V, F) →L[ℂ] 𝓢'(V, F) :=
  TemperedDistribution.compCLM F (Equiv.neg V) hasTemperateGrowth_neg hasTemperateGrowth_neg

variable (F) in
/-- **Dilation of tempered distributions** `u ↦ u(a ·)` for real `a ≠ 0`, the pullback along
`x ↦ a x`: `u(a ·)(φ) = |a|^{-n} u(φ(a⁻¹ ·))`, `n = dim V`. It is the synopsis's `δ^a u`. Total
for `a ≠ 0`. Grafakos, *Classical Fourier Analysis*, Definition 2.3.11, p. 124. GAPS 3.2. -/
@[expose]
def dilate {a : ℝ} (ha : a ≠ 0) : 𝓢'(V, F) →L[ℂ] 𝓢'(V, F) :=
  TemperedDistribution.compCLM F (dilationEquiv ha) (hasTemperateGrowth_const_smul a)
    (hasTemperateGrowth_const_smul a⁻¹)

/-- Translation of a distribution is pullback along subtraction of the shift.
Synopsis 3.2, GAPS.md entry 3.2. Grafakos, Definition 2.3.11, p. 124. -/
theorem translate_def (y : V) :
    translate F y = TemperedDistribution.compCLM F (Equiv.subRight y)
      (hasTemperateGrowth_sub_const y) (hasTemperateGrowth_add_const y) :=
  rfl

/-- Reflection of a distribution is pullback along negation.
Synopsis 3.2, GAPS.md entry 3.2. Grafakos, Definition 2.3.11, p. 124. -/
theorem reflect_def :
    reflect F = TemperedDistribution.compCLM F (Equiv.neg V) hasTemperateGrowth_neg
      hasTemperateGrowth_neg :=
  rfl

/-- Distributional dilation is pullback along a nonzero real scaling.
Synopsis 3.2, GAPS.md entry 3.2. Grafakos, Definition 2.3.11, p. 124. -/
theorem dilate_def {a : ℝ} (ha : a ≠ 0) :
    dilate F ha = TemperedDistribution.compCLM F (dilationEquiv (V := V) ha)
      (hasTemperateGrowth_const_smul a) (hasTemperateGrowth_const_smul a⁻¹) :=
  rfl

/-- Evaluation of a translate: `(τ_y u)(φ) = u(P φ)`, with `P` the pushforward along `x ↦ x - y`,
which is `φ(· + y)` by `pushforwardCLM_subRight_apply`. GAPS 3.2, Synopsis 3.2; Grafakos,
Definition 2.3.11, p. 124. -/
theorem translate_apply (y : V) (u : 𝓢'(V, F)) (φ : 𝓢(V, ℂ)) :
    translate F y u φ = u (SchwartzMap.pushforwardCLM ℂ (Equiv.subRight y)
      (hasTemperateGrowth_sub_const y) (hasTemperateGrowth_add_const y) φ) :=
  TemperedDistribution.compCLM_apply_apply _ _ u φ

/-- Evaluation of a reflection: `ũ(φ) = u(P φ)`, with `P` the pushforward along `x ↦ -x`,
which is `φ(-·)` by `pushforwardCLM_neg_apply`. GAPS 3.2, Synopsis 3.2; Grafakos,
Definition 2.3.11, p. 124. -/
theorem reflect_apply (u : 𝓢'(V, F)) (φ : 𝓢(V, ℂ)) :
    reflect F u φ = u (SchwartzMap.pushforwardCLM ℂ (Equiv.neg V) hasTemperateGrowth_neg
      hasTemperateGrowth_neg φ) :=
  TemperedDistribution.compCLM_apply_apply _ _ u φ

/-- Evaluation of a dilation: `u(a ·)(φ) = u(P φ)`, with `P` the pushforward along `x ↦ a x`,
which is `|a|^{-n} φ(a⁻¹ ·)` by `pushforwardCLM_dilation_apply`. GAPS 3.2, Synopsis 3.2;
Grafakos, Definition 2.3.11, p. 124. -/
theorem dilate_apply {a : ℝ} (ha : a ≠ 0) (u : 𝓢'(V, F)) (φ : 𝓢(V, ℂ)) :
    dilate F ha u φ = u (SchwartzMap.pushforwardCLM ℂ (dilationEquiv ha)
      (hasTemperateGrowth_const_smul a) (hasTemperateGrowth_const_smul a⁻¹) φ) :=
  TemperedDistribution.compCLM_apply_apply _ _ u φ

/-- **Homogeneity of degree `γ`**: `u(a ·) = a^γ u` for every `a > 0`. For a locally integrable
function of temperate growth this is the pointwise homogeneity `u(ax) = a^γ u(x)`; `δ₀` is
homogeneous of degree `-n`. Grafakos, *Classical Fourier Analysis*, Exercise 2.3.9, p. 132;
Serov, Definition 21.5, p. 195. GAPS and Synopsis 3.5. -/
@[expose]
def IsHomogeneous (u : 𝓢'(V, F)) (γ : ℂ) : Prop :=
  ∀ (a : ℝ) (ha : 0 < a), dilate F ha.ne' u = ((a : ℂ) ^ γ) • u

/-- Homogeneity of degree `γ` requires the factor `a^γ` for every positive scale.
Synopsis 3.5, GAPS.md entry 3.5. Grafakos, Exercise 2.3.9, p. 132. -/
theorem isHomogeneous_iff {u : 𝓢'(V, F)} {γ : ℂ} :
    IsHomogeneous u γ ↔ ∀ (a : ℝ) (ha : 0 < a), dilate F ha.ne' u = ((a : ℂ) ^ γ) • u :=
  Iff.rfl

/-- Dilation of a homogeneous distribution multiplies it by a complex power.
Synopsis 3.5, GAPS.md entry 3.5. Grafakos, Exercise 2.3.9, p. 132. -/
theorem IsHomogeneous.dilate_eq {u : 𝓢'(V, F)} {γ : ℂ} (h : IsHomogeneous u γ) {a : ℝ}
    (ha : 0 < a) : dilate F ha.ne' u = ((a : ℂ) ^ γ) • u :=
  h a ha

/-- The zero distribution is homogeneous of every degree. GAPS and Synopsis 3.5. -/
@[simp]
theorem isHomogeneous_zero (γ : ℂ) : IsHomogeneous (0 : 𝓢'(V, F)) γ := fun a ha => by
  simp

/-- Complex scalar multiples preserve homogeneity of a given degree.
Synopsis 3.5, GAPS.md entry 3.5. Grafakos, Exercise 2.3.9, p. 132. -/
theorem IsHomogeneous.smul {u : 𝓢'(V, F)} {γ : ℂ} (h : IsHomogeneous u γ) (c : ℂ) :
    IsHomogeneous (c • u) γ := fun a ha => by
  rw [map_smul, h a ha, smul_comm]

/-- Homogeneous distributions of the same degree are closed under addition.
Synopsis 3.5, GAPS.md entry 3.5. Grafakos, Exercise 2.3.9, p. 132. -/
theorem IsHomogeneous.add {u v : 𝓢'(V, F)} {γ : ℂ} (hu : IsHomogeneous u γ)
    (hv : IsHomogeneous v γ) : IsHomogeneous (u + v) γ := fun a ha => by
  rw [map_add, hu a ha, hv a ha, smul_add]

end TVS

section Pushforward

/-! ### Jacobians and the Schwartz pushforwards behind the pullbacks -/

/-- Translation has Jacobian determinant of absolute value one. `GAPS.md` entry 3.2.
Synopsis 3.2. -/
theorem abs_det_fderiv_subRight (y x : V) :
    |(fderiv ℝ (⇑(Equiv.subRight y)) x).det| = 1 := by
  have hfun : (⇑(Equiv.subRight y) : V → V) = fun z => id z - y := by
    ext z
    exact Equiv.subRight_apply y z
  rw [hfun, fderiv_sub_const, fderiv_id, ContinuousLinearMap.det_id, abs_one]

/-- The inverse translation has Jacobian determinant of absolute value one.
`GAPS.md` entry 3.2. Synopsis 3.2. -/
theorem abs_det_fderiv_subRight_symm (y x : V) :
    |(fderiv ℝ (⇑(Equiv.subRight y).symm) x).det| = 1 := by
  have hfun : (⇑(Equiv.subRight y).symm : V → V) = fun z => id z + y := by
    ext z
    exact Equiv.subRight_symm_apply y z
  rw [hfun, fderiv_add_const, fderiv_id, ContinuousLinearMap.det_id, abs_one]

/-- Negation has Jacobian determinant of absolute value one. `GAPS.md` entry 3.2. Synopsis 3.2. -/
theorem abs_det_fderiv_neg (x : V) : |(fderiv ℝ (fun z : V => -z) x).det| = 1 := by
  rw [show (fun z : V => -z) = fun z => -id z from rfl, fderiv_fun_neg, fderiv_id]
  have hsmul : (-ContinuousLinearMap.id ℝ V : V →L[ℝ] V) =
      (-1 : ℝ) • ContinuousLinearMap.id ℝ V := by
    ext v
    simp
  rw [hsmul, ContinuousLinearMap.det_smul, ContinuousLinearMap.det_id, mul_one, abs_pow,
    abs_neg, abs_one, one_pow]

/-- `Equiv.neg` has Jacobian determinant of absolute value one. `GAPS.md` entry 3.2.
Synopsis 3.2. -/
theorem abs_det_fderiv_equiv_neg (x : V) : |(fderiv ℝ (⇑(Equiv.neg V)) x).det| = 1 := by
  have hfun : (⇑(Equiv.neg V) : V → V) = fun z => -z := by
    rw [Equiv.neg_apply]
  rw [hfun, abs_det_fderiv_neg]

/-- Dilation by `a` has Jacobian determinant of absolute value `|a| ^ dim`. `GAPS.md` entry 3.2.
Synopsis 3.2. -/
theorem abs_det_fderiv_const_smul (a : ℝ) (x : V) :
    |(fderiv ℝ (fun y : V => a • y) x).det| = |a| ^ finrank ℝ V := by
  rw [show (fun y : V => a • y) = fun y => a • id y from rfl,
    fderiv_fun_const_smul differentiableAt_id, fderiv_id, ContinuousLinearMap.det_smul,
    ContinuousLinearMap.det_id, mul_one, abs_pow]

variable [FiniteDimensional ℝ V]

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

end Pushforward

section Function

variable [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℂ F] [MeasurableSpace V]
  [BorelSpace V]
  {μ : Measure V} [μ.IsAddHaarMeasure]

/-- On a function `g` of temperate growth, translation is `g(· - y)`. GAPS and Synopsis 3.2. -/
theorem translate_toTemperedDistribution (y : V) {g : V → F} (hg : g.HasTemperateGrowth) :
    translate F y (hg.toTemperedDistribution μ) =
      (hg.comp (hasTemperateGrowth_sub_const y)).toTemperedDistribution μ :=
  TemperedDistribution.compCLM_toTemperedDistribution μ _ _ hg

/-- On a function `g` of temperate growth, reflection is `g(-·)`. GAPS and Synopsis 3.2. -/
theorem reflect_toTemperedDistribution {g : V → F} (hg : g.HasTemperateGrowth) :
    reflect F (hg.toTemperedDistribution μ) =
      (hg.comp hasTemperateGrowth_neg).toTemperedDistribution μ :=
  TemperedDistribution.compCLM_toTemperedDistribution μ _ _ hg

/-- On a function `g` of temperate growth, dilation is `g(a ·)`. GAPS and Synopsis 3.2. -/
theorem dilate_toTemperedDistribution {a : ℝ} (ha : a ≠ 0) {g : V → F}
    (hg : g.HasTemperateGrowth) :
    dilate F ha (hg.toTemperedDistribution μ) =
      (hg.comp (hasTemperateGrowth_const_smul a)).toTemperedDistribution μ :=
  TemperedDistribution.compCLM_toTemperedDistribution μ _ _ hg

end Function

end SFIT.Fourier
