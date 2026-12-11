/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.IndexTransforms.Basic
public import Mathlib.Analysis.MellinTransform
import DLMF.Bessel.KMellin

/-!
# Mellin transform structure of the Kontorovich–Lebedev transform

GAPS entry 11.8; synopsis 11.8. Sources: Yakubovich, (2.8)–(2.10), pp. 41–42 (Mellin transform
of `K_{iτ}`, the Mellin–Parseval form of `𝓚`); DLMF 10.43.19.

The Mellin transform `∫₀^∞ K_{iτ}(x) x^{s-1} dx = 2^{s-2} Γ((s+iτ)/2) Γ((s-iτ)/2)`, `Re s > 0`, is
lean-DLMF's `DLMF.Bessel.mellin_besselK` at the order `iτ`, transported through the realness of
the kernel. The Mellin–Parseval representation of `𝓚f` for `f ∈ L_{ν,1}` is stated.

## Main results

* `SFIT.IndexTransforms.mellin_besselKIndex`.
* `SFIT.IndexTransforms.kontorovichLebedev_eq_mellinInv` (admitted).
-/

public section

open Complex MeasureTheory Set Filter
open scoped Real

namespace SFIT.IndexTransforms

/-- **Mellin transform of the index kernel** (GAPS 11.8; synopsis 11.8; Yakubovich (2.8),
p. 41; DLMF 10.43.19): for real `τ` and `Re s > 0`, the Mellin integral of `K_{iτ}` converges
absolutely and `∫₀^∞ K_{iτ}(x) x^{s-1} dx = 2^{s-2} Γ((s+iτ)/2) Γ((s-iτ)/2)`. -/
theorem mellin_besselKIndex (τ : ℝ) {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun x => (besselKIndex τ x : ℂ)) s ∧
      mellin (fun x => (besselKIndex τ x : ℂ)) s =
        2 ^ (s - 2) * Gamma ((s + τ * I) / 2) * Gamma ((s - τ * I) / 2) := by
  have hre : |((τ : ℂ) * I).re| < s.re := by simpa using hs
  have heq : EqOn (fun x : ℝ => (besselKIndex τ x : ℂ))
      (fun x : ℝ => DLMF.Bessel.besselK (τ * I) x) (Ioi 0) :=
    fun x hx => ofReal_besselKIndex τ hx
  have hconv := DLMF.Bessel.besselK_mellinConvergent hre
  refine ⟨?_, ?_⟩
  · refine IntegrableOn.congr_fun hconv (fun x hx => ?_) measurableSet_Ioi
    simp only [heq hx]
  · rw [show mellin (fun x => (besselKIndex τ x : ℂ)) s =
        mellin (fun x : ℝ => DLMF.Bessel.besselK (τ * I) x) s from
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by simp only [heq hx],
      DLMF.Bessel.mellin_besselK hre]
    rw [mul_assoc, mul_assoc, mul_comm (Gamma ((s - _) / 2))]

/-- **Mellin–Parseval form of the Kontorovich–Lebedev transform** (GAPS 11.8; synopsis 11.8;
Yakubovich (2.10), p. 42): for `ν < 1` and `f ∈ L_{ν,1}` (`MellinConvergent f ν`),
`𝓚f(τ) = (2πi)⁻¹ ∫_{ν-i∞}^{ν+i∞} 2^{-1-s} Γ((1-s+iτ)/2) Γ((1-s-iτ)/2) 𝓜f(s) ds`, written as an
integral over `s = ν + it`, `t ∈ ℝ`. The integral converges absolutely because the Gamma product
decays exponentially and `𝓜f` is bounded on the line; `hMf` is the convenience hypothesis of the
GAPS shape. -/
theorem kontorovichLebedev_eq_mellinInv {ν : ℝ} (hν : ν < 1) {f : ℝ → ℂ}
    (hf : MellinConvergent f ν) (hMf : VerticalIntegrable (mellin f) ν) (τ : ℝ) :
    kontorovichLebedev f τ = 1 / (2 * π) * ∫ t : ℝ,
      2 ^ (-1 - (ν + t * I)) * Gamma ((1 - (ν + t * I) + τ * I) / 2) *
        Gamma ((1 - (ν + t * I) - τ * I) / 2) * mellin f (ν + t * I) := by
  sorry

end SFIT.IndexTransforms
