/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.ChangeOfVariables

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
Analysis*, Definition 2.3.10 and Proposition 2.3.22, pp. 125 and 130–131, and Exercise 2.3.9,
pp. 132–133.

## Main definitions

* `SFIT.Fourier.translate y`, `SFIT.Fourier.reflect`, `SFIT.Fourier.dilate a ha`.
* `SFIT.Fourier.IsHomogeneous u γ`.
-/

public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace SFIT.Fourier

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### The affine bijections and their temperate growth -/

theorem hasTemperateGrowth_sub_const (y : V) : (fun x : V => x - y).HasTemperateGrowth :=
  (ContinuousLinearMap.id ℝ V).hasTemperateGrowth.sub (.const y)

theorem hasTemperateGrowth_add_const (y : V) : (fun x : V => x + y).HasTemperateGrowth :=
  (ContinuousLinearMap.id ℝ V).hasTemperateGrowth.add (.const y)

theorem hasTemperateGrowth_neg : (fun x : V => -x).HasTemperateGrowth :=
  (-ContinuousLinearMap.id ℝ V).hasTemperateGrowth

theorem hasTemperateGrowth_const_smul (a : ℝ) : (fun x : V => a • x).HasTemperateGrowth :=
  (a • ContinuousLinearMap.id ℝ V).hasTemperateGrowth

/-- The dilation `x ↦ a x` of `V` as a bijection, for `a ≠ 0`. -/
@[expose]
def dilationEquiv {a : ℝ} (ha : a ≠ 0) : V ≃ V :=
  (LinearEquiv.smulOfNeZero ℝ V a ha).toEquiv

@[simp]
theorem dilationEquiv_apply {a : ℝ} (ha : a ≠ 0) (x : V) : dilationEquiv ha x = a • x :=
  rfl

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
Analysis*, Definition 2.3.10, p. 125. -/
@[expose]
def translate (y : V) : 𝓢'(V, F) →L[ℂ] 𝓢'(V, F) :=
  TemperedDistribution.compCLM F (Equiv.subRight y) (hasTemperateGrowth_sub_const y)
    (hasTemperateGrowth_add_const y)

variable (F) in
/-- **Reflection of tempered distributions** `ũ = u(-·)`, the pullback along `x ↦ -x`:
`ũ(φ) = u(φ(-·))`. Total (no junk value). Grafakos, *Classical Fourier Analysis*,
Definition 2.3.10, p. 125. -/
@[expose]
def reflect : 𝓢'(V, F) →L[ℂ] 𝓢'(V, F) :=
  TemperedDistribution.compCLM F (Equiv.neg V) hasTemperateGrowth_neg hasTemperateGrowth_neg

variable (F) in
/-- **Dilation of tempered distributions** `u ↦ u(a ·)` for real `a ≠ 0`, the pullback along
`x ↦ a x`: `u(a ·)(φ) = |a|^{-n} u(φ(a⁻¹ ·))`, `n = dim V`. It is the synopsis's `δ^a u`. Total
for `a ≠ 0`. Grafakos, *Classical Fourier Analysis*, Definition 2.3.10, p. 125. -/
@[expose]
def dilate {a : ℝ} (ha : a ≠ 0) : 𝓢'(V, F) →L[ℂ] 𝓢'(V, F) :=
  TemperedDistribution.compCLM F (dilationEquiv ha) (hasTemperateGrowth_const_smul a)
    (hasTemperateGrowth_const_smul a⁻¹)

theorem translate_def (y : V) :
    translate F y = TemperedDistribution.compCLM F (Equiv.subRight y)
      (hasTemperateGrowth_sub_const y) (hasTemperateGrowth_add_const y) :=
  rfl

theorem reflect_def :
    reflect F = TemperedDistribution.compCLM F (Equiv.neg V) hasTemperateGrowth_neg
      hasTemperateGrowth_neg :=
  rfl

theorem dilate_def {a : ℝ} (ha : a ≠ 0) :
    dilate F ha = TemperedDistribution.compCLM F (dilationEquiv (V := V) ha)
      (hasTemperateGrowth_const_smul a) (hasTemperateGrowth_const_smul a⁻¹) :=
  rfl

/-- **Homogeneity of degree `γ`**: `u(a ·) = a^γ u` for every `a > 0`. For a locally integrable
function of temperate growth this is the pointwise homogeneity `u(ax) = a^γ u(x)`; `δ₀` is
homogeneous of degree `-n`. Grafakos, *Classical Fourier Analysis*, Exercise 2.3.9, p. 132;
Serov, Definition 21.5, p. 195. -/
@[expose]
def IsHomogeneous (u : 𝓢'(V, F)) (γ : ℂ) : Prop :=
  ∀ (a : ℝ) (ha : 0 < a), dilate F ha.ne' u = ((a : ℂ) ^ γ) • u

theorem isHomogeneous_iff {u : 𝓢'(V, F)} {γ : ℂ} :
    IsHomogeneous u γ ↔ ∀ (a : ℝ) (ha : 0 < a), dilate F ha.ne' u = ((a : ℂ) ^ γ) • u :=
  Iff.rfl

theorem IsHomogeneous.dilate_eq {u : 𝓢'(V, F)} {γ : ℂ} (h : IsHomogeneous u γ) {a : ℝ}
    (ha : 0 < a) : dilate F ha.ne' u = ((a : ℂ) ^ γ) • u :=
  h a ha

/-- The zero distribution is homogeneous of every degree. -/
@[simp]
theorem isHomogeneous_zero (γ : ℂ) : IsHomogeneous (0 : 𝓢'(V, F)) γ := fun a ha => by
  simp

theorem IsHomogeneous.smul {u : 𝓢'(V, F)} {γ : ℂ} (h : IsHomogeneous u γ) (c : ℂ) :
    IsHomogeneous (c • u) γ := fun a ha => by
  rw [map_smul, h a ha, smul_comm]

theorem IsHomogeneous.add {u v : 𝓢'(V, F)} {γ : ℂ} (hu : IsHomogeneous u γ)
    (hv : IsHomogeneous v γ) : IsHomogeneous (u + v) γ := fun a ha => by
  rw [map_add, hu a ha, hv a ha, smul_add]

end TVS

section Function

variable [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℂ F] [MeasurableSpace V]
  [BorelSpace V]
  {μ : Measure V} [μ.IsAddHaarMeasure]

/-- On a function `g` of temperate growth, translation is `g(· - y)`. -/
theorem translate_toTemperedDistribution (y : V) {g : V → F} (hg : g.HasTemperateGrowth) :
    translate F y (hg.toTemperedDistribution μ) =
      (hg.comp (hasTemperateGrowth_sub_const y)).toTemperedDistribution μ :=
  TemperedDistribution.compCLM_toTemperedDistribution μ _ _ hg

/-- On a function `g` of temperate growth, reflection is `g(-·)`. -/
theorem reflect_toTemperedDistribution {g : V → F} (hg : g.HasTemperateGrowth) :
    reflect F (hg.toTemperedDistribution μ) =
      (hg.comp hasTemperateGrowth_neg).toTemperedDistribution μ :=
  TemperedDistribution.compCLM_toTemperedDistribution μ _ _ hg

/-- On a function `g` of temperate growth, dilation is `g(a ·)`. -/
theorem dilate_toTemperedDistribution {a : ℝ} (ha : a ≠ 0) {g : V → F}
    (hg : g.HasTemperateGrowth) :
    dilate F ha (hg.toTemperedDistribution μ) =
      (hg.comp (hasTemperateGrowth_const_smul a)).toTemperedDistribution μ :=
  TemperedDistribution.compCLM_toTemperedDistribution μ _ _ hg

end Function

end SFIT.Fourier
