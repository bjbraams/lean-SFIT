/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Fourier.LpSpace

/-!
# The Hardy space `H²` of the upper half-plane, on the Fourier side

`SFIT.Hilbert.upperHardyTwo` is the closed subspace of `L²(ℝ)` of the functions whose
(`L²`, Mathlib-normalized) Fourier transform vanishes almost everywhere on `(-∞, 0)`. By
Titchmarsh's theorem (synopsis 8.8) these are the boundary values of the holomorphic functions
`G` on the upper half-plane with `sup_{y > 0} ∫ |G(x + iy)|² dx < ∞`; the definition itself uses
only the Fourier side.

GAPS entries 8.8 and 8.13; synopsis 8.8; King, *Hilbert Transforms*, Vol. 1, §4.22,
(4.450)–(4.455), pp. 215–216.
-/

public section

open MeasureTheory Set
open scoped FourierTransform

namespace SFIT.Hilbert

/-- The Hardy space `H²` of the upper half-plane as a subspace of `L²(ℝ)`: the functions `F` with
`𝓕 F = 0` almost everywhere on `(-∞, 0)`, where `𝓕` is Mathlib's `L²` Fourier transform
`MeasureTheory.Lp.fourierTransformₗᵢ` (kernel `e^{-2πixξ}`). Synopsis 8.8 (condition (iii)).
GAPS 8.8. -/
@[expose]
noncomputable def upperHardyTwo : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) where
  carrier := {F | ∀ᵐ ξ, ξ < 0 → Lp.fourierTransformₗᵢ ℝ ℂ F ξ = 0}
  add_mem' {F G} hF hG := by
    simp only [mem_ofPred_eq, map_add] at hF hG ⊢
    filter_upwards [hF, hG, Lp.coeFn_add (Lp.fourierTransformₗᵢ ℝ ℂ F)
      (Lp.fourierTransformₗᵢ ℝ ℂ G)] with ξ h₁ h₂ h₃ hξ
    rw [h₃, Pi.add_apply, h₁ hξ, h₂ hξ, add_zero]
  zero_mem' := by
    simp only [mem_ofPred_eq, map_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ h _
    rw [h, Pi.zero_apply]
  smul_mem' c F hF := by
    simp only [mem_ofPred_eq, map_smul] at hF ⊢
    filter_upwards [hF, Lp.coeFn_smul c (Lp.fourierTransformₗᵢ ℝ ℂ F)] with ξ h₁ h₂ hξ
    rw [h₂, Pi.smul_apply, h₁ hξ, smul_zero]

/-- Membership in `upperHardyTwo`: the `L²` Fourier transform vanishes a.e. on `(-∞, 0)`.
GAPS and Synopsis 8.8. -/
theorem mem_upperHardyTwo {F : Lp ℂ 2 (volume : Measure ℝ)} :
    F ∈ upperHardyTwo ↔ ∀ᵐ ξ, ξ < 0 → Lp.fourierTransformₗᵢ ℝ ℂ F ξ = 0 :=
  Iff.rfl

end SFIT.Hilbert
