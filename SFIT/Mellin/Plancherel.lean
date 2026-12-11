/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Mellin.Basic.L2
public import Mathlib.Analysis.MellinTransform
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The Mellin–Plancherel theorem

For `f ∈ X_c ∩ X²_c` the Mellin transform on the line `Re s = c` is square integrable and
`∫₀^∞ |f|² x^{2c-1} dx = (2π)⁻¹ ∫ |𝓜f(c+iτ)|² dτ`; the polarized form; and the unitary
extension `X²_c → L²(ℝ)` normalized by `(2π)^{-1/2}`. Here `X²_c = Lp ℂ 2 (mellinL2Measure c)`
(`SFIT.Mellin.mellinL2Measure`). The unitary is stated by existence and uniqueness; no named
operator `mellinL2` is defined yet, and the truncation limits and the convolution
statement (iv) are deferred until it is (GAPS build plan, item `mellinL2` from
`Lp.fourierTransformₗᵢ`). lean-DLMF's `DLMF.AlgebraicAnalytic.integral_sq_eq_mellin` (real `f`,
`c = 1/2`, transform assumed integrable) is a special case of (i).

GAPS.md, entry 6.10 (synopsis 6.10): BBMS, Theorems 7.3 and 7.4, pp. 204–206; PK, (3.1.12),
p. 83; Sneddon, (4-2-1)–(4-2-4), pp. 266–267.

## Main results

* `SFIT.Mellin.integral_norm_sq_mul_rpow_eq`: the Plancherel identity (admitted).
* `SFIT.Mellin.integral_mul_conj_mul_rpow_eq`: the polarized identity (admitted).
* `SFIT.Mellin.existsUnique_mellinL2`: the unitary `X²_c → L²(ℝ)` (admitted).
-/

public section

open Set MeasureTheory Complex ComplexConjugate

namespace SFIT.Mellin

/-- The Mellin–Plancherel identity (GAPS entry 6.10 (i); synopsis 6.10): if `f ∈ X_c ∩ X²_c`
then `τ ↦ 𝓜f(c+iτ)` is square integrable and
`∫₀^∞ |f(x)|² x^{2c-1} dx = (2π)⁻¹ ∫ |𝓜f(c+iτ)|² dτ`. BBMS, Theorem 7.3, p. 204. -/
theorem integral_norm_sq_mul_rpow_eq {f : ℝ → ℂ} {c : ℝ} (hf : MellinConvergent f c)
    (hf₂ : MemLp f 2 (mellinL2Measure c)) :
    MemLp (fun τ : ℝ => mellin f (c + τ * I)) 2 ∧
      ∫ x in Ioi 0, ‖f x‖ ^ 2 * x ^ (2 * c - 1) =
        (2 * Real.pi)⁻¹ * ∫ τ : ℝ, ‖mellin f (c + τ * I)‖ ^ 2 := by
  sorry

/-- The polarized Mellin–Plancherel identity (GAPS entry 6.10 (iii); synopsis 6.10): for
`f, g ∈ X_c ∩ X²_c`,
`∫₀^∞ f(x) conj(g(x)) x^{2c-1} dx = (2π)⁻¹ ∫ 𝓜f(c+iτ) conj(𝓜g(c+iτ)) dτ`. BBMS, Theorem 7.4,
p. 206. Compare lean-DLMF's Parseval formula `integral_mul_eq_mellin_parseval`
(DLMFMathlib), which pairs `𝓜f(s)` with `𝓜g(1-s)`. -/
theorem integral_mul_conj_mul_rpow_eq {f g : ℝ → ℂ} {c : ℝ} (hf : MellinConvergent f c)
    (hf₂ : MemLp f 2 (mellinL2Measure c)) (hg : MellinConvergent g c)
    (hg₂ : MemLp g 2 (mellinL2Measure c)) :
    ∫ x in Ioi 0, f x * conj (g x) * (x ^ (2 * c - 1) : ℝ) =
      (2 * Real.pi)⁻¹ * ∫ τ : ℝ, mellin f (c + τ * I) * conj (mellin g (c + τ * I)) := by
  sorry

/-- The unitary Mellin transform on `X²_c` (GAPS entry 6.10 (ii); synopsis 6.10): there is a
unique linear isometric equivalence `𝓜_c : X²_c ≃ L²(ℝ)` such that for every
`f ∈ X_c ∩ X²_c`, `𝓜_c f = (2π)^{-1/2} 𝓜f(c + i·)` almost everywhere. BBMS, Theorem 7.4,
p. 206. -/
theorem existsUnique_mellinL2 (c : ℝ) :
    ∃! U : Lp ℂ 2 (mellinL2Measure c) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ),
      ∀ (f : ℝ → ℂ), MellinConvergent f c → ∀ hf₂ : MemLp f 2 (mellinL2Measure c),
        (U (hf₂.toLp f) : ℝ → ℂ) =ᵐ[volume]
          fun τ => ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) * mellin f (c + τ * I) := by
  sorry

end SFIT.Mellin
