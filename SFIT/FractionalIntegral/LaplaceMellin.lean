/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.FractionalIntegral.Basic
public import Mathlib.Analysis.MellinTransform

/-!
# Laplace and Mellin transforms of fractional integrals

* `integral_exp_mul_riemannLiouvilleIntegral`: `𝓛 [I^α_+ f] (s) = s^{-α} 𝓛 f (s)` for
  `re s > σ` when `∫_0^∞ ‖f(t)‖ e^{-σ t} dt < ∞` (GAPS entry 13.3), admitted. It is stated with
  explicit integrals; section 4's Laplace transform is not imported here.
* `hasMellin_riemannLiouvilleIntegral`, `hasMellin_weylIntegral`: the Mellin transforms of
  `I^α_{0+} f` and `I^α_- f` (GAPS entry 13.5), admitted.

Synopsis 13.3 and 13.5; GAPS entries 13.3 and 13.5. Debnath–Bhatta, §6.2, (6.2.1)–(6.2.8),
p. 312, (8.5.13), p. 383, and (8.5.27)–(8.5.28), p. 386.
-/

public noncomputable section

open MeasureTheory Set

namespace SFIT.FractionalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The Laplace transform of a fractional integral: let `0 < re α`, `0 ≤ σ < re s`, and let `f`
satisfy `∫_0^∞ ‖f(t)‖ e^{-σ t} dt < ∞`. Then `t ↦ e^{-s t} I^α_{0+} f (t)` is integrable on
`(0, ∞)` and `∫_0^∞ e^{-s t} I^α_{0+} f (t) dt = s^{-α} ∫_0^∞ e^{-s t} f(t) dt`, with the
principal branch of `s^{-α}`. Synopsis 13.3; GAPS entry 13.3; Debnath–Bhatta, (6.2.1)–(6.2.8),
p. 312. -/
theorem integral_exp_mul_riemannLiouvilleIntegral {α s : ℂ} (hα : 0 < α.re) {σ : ℝ}
    (hσ : 0 ≤ σ) (hs : σ < s.re) {f : ℝ → E}
    (hf : IntegrableOn (fun t ↦ Real.exp (-(σ * t)) • f t) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s * t)) • riemannLiouvilleIntegral α 0 f t)
        (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), Complex.exp (-(s * t)) • riemannLiouvilleIntegral α 0 f t =
        s ^ (-α) • ∫ t in Ioi (0 : ℝ), Complex.exp (-(s * t)) • f t := by
  sorry

/-- The Mellin transform of `I^α_{0+} f`: for `0 < re α`, `re s + re α < 1` and `f` with
`∫_0^∞ |f(t)| t^{re (s+α) - 1} dt < ∞`, the Mellin transform of `I^α_{0+} f` converges absolutely
at `s` and equals `Γ(1 - α - s) / Γ(1 - s) · 𝓜 f (s + α)`. Synopsis 13.5; GAPS entry 13.5;
Debnath–Bhatta, (8.5.27), p. 386. -/
theorem hasMellin_riemannLiouvilleIntegral {α s : ℂ} (hα : 0 < α.re)
    (hs : s.re + α.re < 1) {f : ℝ → ℂ} (hf : MellinConvergent f (s + α)) :
    HasMellin (riemannLiouvilleIntegral α 0 f) s
      (Complex.Gamma (1 - α - s) / Complex.Gamma (1 - s) * mellin f (s + α)) := by
  sorry

/-- The Mellin transform of the Weyl integral `I^α_- f`: for `0 < re α`, `0 < re s` and `f` with
`∫_0^∞ |f(t)| t^{re (s+α) - 1} dt < ∞`, the Mellin transform of `I^α_- f` converges absolutely at
`s` and equals `Γ(s) / Γ(s + α) · 𝓜 f (s + α)`. Synopsis 13.5; GAPS entry 13.5; Debnath–Bhatta,
(8.5.13), p. 383, and (8.5.28), p. 386. -/
theorem hasMellin_weylIntegral {α s : ℂ} (hα : 0 < α.re) (hs : 0 < s.re) {f : ℝ → ℂ}
    (hf : MellinConvergent f (s + α)) :
    HasMellin (weylIntegral α f) s
      (Complex.Gamma s / Complex.Gamma (s + α) * mellin f (s + α)) := by
  sorry

end SFIT.FractionalIntegral
