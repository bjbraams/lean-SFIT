/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Mellin.Analytic
public import Mathlib.Topology.ClusterPt
import SFIT.Mellin.Basic.WeightedNorm
import DLMFMathlib.Analysis.MellinUniqueness
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Basic

/-!
# Mellin inversion and uniqueness

Inversion almost everywhere on a line where the transform is integrable, independence of the
line, uniqueness of the Mellin transform (on one line, or on a set with an accumulation point in
the strip), and the transform-side inversion theorem. The pointwise inversion at continuity
points is Mathlib's `mellinInv_mellin_eq`, and the bounded-variation (Dirichlet–Jordan) form,
GAPS 6.6 (iii), is lean-DLMF's proved `DLMF.AlgebraicAnalytic.tendsto_mellin_inversion_pv`;
neither is restated here.

The first half of uniqueness uses lean-DLMF's proved
`MeasureTheory.ae_eq_zero_of_mellin_vertical_eq_zero` (DLMFMathlib, after Andrews–Askey–Roy,
Lemma 10.12.4).

GAPS.md, entry 6.6 (synopsis 6.6, 6.7): BBMS, Theorem 6.75, p. 174, Theorem 6.77, p. 176,
Remark 6.78, p. 177, and Theorem 6.79, p. 177; PK, (3.1.6), p. 80; Sneddon, §4-3,
pp. 272–273; Bertrand–Bertrand–Ovarlez in Poularikas, Theorem 12.1, p. 12-3.

## Main results

* `SFIT.Mellin.ae_eq_of_mellin_eq_vertical`: uniqueness on one line (proved).
* `SFIT.Mellin.ae_eq_of_mellin_eqOn_of_accPt`: uniqueness from a set with an accumulation point
  in the strip (proved).
* `SFIT.Mellin.mellinInv_mellin_ae_eq`: inversion a.e. (admitted).
* `SFIT.Mellin.mellinInv_mellin_eq_mellinInv_mellin`: independence of the line (admitted).
* `SFIT.Mellin.hasMellin_mellinInv`, `SFIT.Mellin.hasMellin_mellinInv_of_norm_le`: the
  transform-side inversion theorem (admitted).
* `SFIT.Mellin.not_integrable_mellin_indicator_Icc_one_two`: the transform of `1_{[1,2]}` is
  integrable on no vertical line (admitted).
-/

public section

open Set MeasureTheory Complex Filter Topology

namespace SFIT.Mellin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Uniqueness on one line (GAPS entry 6.6 (iv), first half; synopsis 6.6): if `f, g ∈ X_c`
have equal Mellin transforms on `Re s = c`, then `f = g` a.e. on `(0, ∞)`. BBMS, Theorem 6.77,
p. 176. -/
theorem ae_eq_of_mellin_eq_vertical {f g : ℝ → ℂ} {c : ℝ} (hf : MellinConvergent f c)
    (hg : MellinConvergent g c) (h : ∀ τ : ℝ, mellin f (c + τ * I) = mellin g (c + τ * I)) :
    f =ᵐ[volume.restrict (Ioi 0)] g := by
  have hf' : ∀ τ : ℝ, MellinConvergent f (c + τ * I) := fun τ =>
    mellinConvergent_of_re_eq hf (by simp)
  have hg' : ∀ τ : ℝ, MellinConvergent g (c + τ * I) := fun τ =>
    mellinConvergent_of_re_eq hg (by simp)
  have hfg : MellinConvergent (f - g) c :=
    (hf.sub hg).congr_fun (fun t _ => by simp [mul_sub]) measurableSet_Ioi
  have hzero : ∀ τ : ℝ, mellin (f - g) (c + τ * I) = 0 := fun τ => by
    rw [show f - g = fun t => f t - g t from rfl, (hasMellin_sub (hf' τ) (hg' τ)).2, h τ,
      sub_self]
  filter_upwards [ae_eq_zero_of_mellin_vertical_eq_zero hfg hzero] with x hx
  exact sub_eq_zero.mp hx

/-- Uniqueness from an accumulation point (GAPS entry 6.6 (iv), second half; synopsis 6.6): if
`f, g ∈ X_{(a,b)}` and `𝓜f = 𝓜g` on a set `S` with an accumulation point `s₀` in the open
strip, then `f = g` a.e. on `(0, ∞)`. Identity theorem plus uniqueness on one line. -/
theorem ae_eq_of_mellin_eqOn_of_accPt {f g : ℝ → ℂ} {a b : ℝ} {S : Set ℂ} {s₀ : ℂ}
    (hf : ∀ σ ∈ Ioo a b, MellinConvergent f σ) (hg : ∀ σ ∈ Ioo a b, MellinConvergent g σ)
    (hs₀ : s₀.re ∈ Ioo a b) (hacc : AccPt s₀ (𝓟 S))
    (h : EqOn (mellin f) (mellin g) S) : f =ᵐ[volume.restrict (Ioi 0)] g := by
  have hU := isOpen_re_mem_Ioo a b
  have hconv : Convex ℝ {s : ℂ | s.re ∈ Ioo a b} :=
    (convex_Ioo a b).linear_preimage reLm
  have heq : EqOn (mellin f) (mellin g) {s | s.re ∈ Ioo a b} := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      ((differentiableOn_mellin hf).analyticOnNhd hU)
      ((differentiableOn_mellin hg).analyticOnNhd hU) hconv.isPreconnected hs₀ ?_
    exact (accPt_iff_frequently_nhdsNE.mp hacc).mono fun z hz => h hz
  refine ae_eq_of_mellin_eq_vertical (hf s₀.re hs₀) (hg s₀.re hs₀) fun τ => heq ?_
  simpa using hs₀

/-- Mellin inversion almost everywhere (GAPS entry 6.6 (i); synopsis 6.6): if `f ∈ X_c` and
`τ ↦ 𝓜f(c + iτ)` is integrable, then `(2π)⁻¹ ∫ 𝓜f(c + iτ) x^{-c-iτ} dτ = f(x)` for a.e.
`x > 0`. At continuity points this is Mathlib's `mellinInv_mellin_eq`. BBMS, Theorem 6.75,
p. 174. -/
theorem mellinInv_mellin_ae_eq [CompleteSpace E] {f : ℝ → E} {c : ℝ}
    (hf : MellinConvergent f c) (hF : VerticalIntegrable (mellin f) c) :
    ∀ᵐ x ∂(volume.restrict (Ioi 0)), mellinInv c (mellin f) x = f x := by
  sorry

/-- Independence of the line (GAPS entry 6.6 (ii); synopsis 6.6): if `f ∈ X_{(a,b)}` and `𝓜f`
is integrable on every vertical line of the strip, then the inversion integral at each `x > 0`
does not depend on `c ∈ (a, b)`. BBMS, Remark 6.78, p. 177. -/
theorem mellinInv_mellin_eq_mellinInv_mellin [CompleteSpace E] {f : ℝ → E} {a b c c' : ℝ}
    (hf : ∀ σ ∈ Ioo a b, MellinConvergent f σ)
    (hF : ∀ σ ∈ Ioo a b, VerticalIntegrable (mellin f) σ) (hc : c ∈ Ioo a b)
    (hc' : c' ∈ Ioo a b) {x : ℝ} (hx : 0 < x) :
    mellinInv c (mellin f) x = mellinInv c' (mellin f) x := by
  sorry

/-- The transform-side inversion theorem (GAPS entry 6.6 (v); synopsis 6.7): let `F` be
holomorphic on `a < Re s < b`, with `F(σ + iτ) → 0` as `|τ| → ∞` uniformly on closed
substrips and `F(σ + i·)` integrable for every `σ ∈ (a, b)`. Then the inversion integral
`mellinInv c F` does not depend on `c ∈ (a, b)`, and its Mellin transform converges absolutely
to `F` on the strip. Sneddon, §4-3, pp. 272–273; Bertrand–Bertrand–Ovarlez in Poularikas,
Theorem 12.1, p. 12-3. -/
theorem hasMellin_mellinInv [CompleteSpace E] {F : ℂ → E} {a b c : ℝ}
    (hc : c ∈ Ioo a b) (hF : DifferentiableOn ℂ F {s | s.re ∈ Ioo a b})
    (hdecay : ∀ α β, Icc α β ⊆ Ioo a b →
      TendstoUniformlyOn (fun (τ σ : ℝ) => F (σ + τ * I)) 0 (cocompact ℝ) (Icc α β))
    (hint : ∀ σ ∈ Ioo a b, VerticalIntegrable F σ) :
    (∀ c' ∈ Ioo a b, ∀ x : ℝ, 0 < x → mellinInv c' F x = mellinInv c F x) ∧
      ∀ s : ℂ, s.re ∈ Ioo a b → HasMellin (mellinInv c F) s (F s) := by
  sorry

/-- The transform-side inversion theorem under a quadratic bound (GAPS entry 6.6 (v); synopsis
6.7): if `F` is holomorphic on `a < Re s < b` with `‖F(s)‖ ≤ K ‖s‖^{-2}` there, then for
`c ∈ (a, b)` the function `mellinInv c F` is continuous on `(0, ∞)` and has Mellin transform `F`
on the strip, with absolute convergence. Oberhettinger, Introduction, p. 2. -/
theorem hasMellin_mellinInv_of_norm_le [CompleteSpace E] {F : ℂ → E} {a b c K : ℝ}
    (hc : c ∈ Ioo a b) (hF : DifferentiableOn ℂ F {s | s.re ∈ Ioo a b})
    (hK : ∀ s : ℂ, s.re ∈ Ioo a b → ‖F s‖ ≤ K * ‖s‖ ^ (-2 : ℝ)) :
    ContinuousOn (mellinInv c F) (Ioi 0) ∧
      ∀ s : ℂ, s.re ∈ Ioo a b → HasMellin (mellinInv c F) s (F s) := by
  sorry

/-- The Mellin transform `(2^s - 1)/s` of the indicator of `[1, 2]` is integrable on no vertical
line (GAPS entry 6.6 (vi); synopsis 6.7), so inversion by an absolutely convergent integral
fails for it. Bertrand–Bertrand–Ovarlez in Poularikas, Example 12.5, p. 12-4. -/
theorem not_integrable_mellin_indicator_Icc_one_two (c : ℝ) :
    ¬ Integrable fun τ : ℝ =>
      mellin ((Icc (1 : ℝ) 2).indicator fun _ => (1 : ℂ)) (c + τ * I) := by
  sorry

end SFIT.Mellin
