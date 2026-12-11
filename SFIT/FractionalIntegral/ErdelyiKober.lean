/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.FractionalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic

/-!
# Erdélyi–Kober operators

For `0 < re α`, `η ∈ ℂ` and `f` on `(0, ∞)`:

* `erdelyiKoberIntegral_cpow`: the power formula
  `I^α_η [r^λ] (t) = Γ(η + λ/2 + 1) / Γ(η + λ/2 + 1 + α) t^λ` for `re (η + λ/2) > -1` (GAPS entry
  13.9(ii)), admitted;
* `erdelyiKoberIntegral_erdelyiKoberIntegral` and
  `erdelyiKoberIntegralRight_erdelyiKoberIntegralRight`: the semigroup laws
  `I^β_{η+α} I^α_η = I^{α+β}_η` and `K^α_η K^β_{η+α} = K^{α+β}_η` on smooth
  functions with compact support in `(0, ∞)` (13.9(ii)), admitted;
* `exists_differentiable_erdelyiKoberIntegral`: the entire continuation in `α` with value `f` at
  `α = 0` (13.9(i)), admitted;
* `riemannLiouvilleIntegralSq_eq`, `weylIntegralSq_eq`: `I^α_{±,2} f (t) = I^α_± (f ∘ √) (t²)`
  (13.9(iii)), admitted;
* `riemannLiouvilleIntegralSq_riemannLiouvilleIntegralSq`, `weylIntegralSq_weylIntegralSq`: the
  semigroup laws of `I_{±,2}` under absolute convergence of the right-hand side (13.9(iii)),
  admitted.

Synopsis 13.9; GAPS entry 13.9. Rubin, §2.6.1, (2.6.1)–(2.6.7), pp. 64–65, and §2.6.2,
(2.6.8)–(2.6.10) and Lemma 2.42, p. 65.
-/

public noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace SFIT.FractionalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The power formula for the Erdélyi–Kober operator: for `0 < re α`, `re (η + λ/2) > -1` and
`t > 0`, `I^α_η [r^λ] (t) = Γ(η + λ/2 + 1) / Γ(η + λ/2 + 1 + α) · t^λ`. Synopsis 13.9; GAPS entry
13.9(ii); Rubin, (2.6.5), p. 64. -/
theorem erdelyiKoberIntegral_cpow {α η lam : ℂ} (hα : 0 < α.re) (hηl : -1 < (η + lam / 2).re)
    {t : ℝ} (ht : 0 < t) :
    erdelyiKoberIntegral α η (fun r ↦ ((r : ℝ) : ℂ) ^ lam) t =
      Complex.Gamma (η + lam / 2 + 1) / Complex.Gamma (η + lam / 2 + 1 + α) *
        ((t : ℝ) : ℂ) ^ lam := by
  sorry

/-- The semigroup law of the Erdélyi–Kober operators: for `0 < re α`, `0 < re β`, any `η`, a
smooth `f` with compact support in `(0, ∞)` and `t > 0`,
`I^β_{η+α} I^α_η f (t) = I^{α+β}_η f (t)`. Synopsis 13.9; GAPS entry 13.9(ii); Rubin, (2.6.4),
p. 64. -/
theorem erdelyiKoberIntegral_erdelyiKoberIntegral {α β η : ℂ} (hα : 0 < α.re)
    (hβ : 0 < β.re) {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Ioi 0) {t : ℝ} (ht : 0 < t) :
    erdelyiKoberIntegral β (η + α) (erdelyiKoberIntegral α η f) t =
      erdelyiKoberIntegral (α + β) η f t := by
  sorry

/-- The semigroup law of the right-sided Erdélyi–Kober operators: for `0 < re α`, `0 < re β`,
any `η`, a smooth `f` with compact support in `(0, ∞)` and `t > 0`,
`K^α_η K^β_{η+α} f (t) = K^{α+β}_η f (t)`. Synopsis 13.9; GAPS entry 13.9(ii); Rubin, §2.6.1,
p. 64. -/
theorem erdelyiKoberIntegralRight_erdelyiKoberIntegralRight {α β η : ℂ} (hα : 0 < α.re)
    (hβ : 0 < β.re) {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Ioi 0) {t : ℝ} (ht : 0 < t) :
    erdelyiKoberIntegralRight α η (erdelyiKoberIntegralRight β (η + α) f) t =
      erdelyiKoberIntegralRight (α + β) η f t := by
  sorry

/-- The analytic continuation in the order: for a smooth `f` with compact support in `(0, ∞)`,
any `η` and `t > 0`, the function `α ↦ I^α_η f (t)` on `re α > 0` extends to an entire function
whose value at `α = 0` is `f (t)`. Synopsis 13.9; GAPS entry 13.9(i); Rubin, (2.6.6)–(2.6.7),
p. 65. -/
theorem exists_differentiable_erdelyiKoberIntegral (η : ℂ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0) {t : ℝ}
    (ht : 0 < t) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ F 0 = f t ∧
      ∀ α, 0 < α.re → F α = erdelyiKoberIntegral α η f t := by
  sorry

/-- The quadratic Riemann–Liouville operator is conjugate to `I^α_{0+}` by `A f (t) = f (√t)`:
for `0 < re α` and `t > 0`, `I^α_{+,2} f (t) = I^α_{0+} (f ∘ √) (t²)`, both sides as Bochner
integrals. Synopsis 13.9; GAPS entry 13.9(iii); Rubin, (2.6.9), p. 65. -/
theorem riemannLiouvilleIntegralSq_eq {α : ℂ} (hα : 0 < α.re) (f : ℝ → E) {t : ℝ}
    (ht : 0 < t) :
    riemannLiouvilleIntegralSq α f t =
      riemannLiouvilleIntegral α 0 (fun u ↦ f (Real.sqrt u)) (t ^ 2) := by
  sorry

/-- The quadratic Weyl operator is conjugate to `I^α_-` by `A f (t) = f (√t)`: for `0 < re α`
and `t > 0`, `I^α_{-,2} f (t) = I^α_- (f ∘ √) (t²)`, both sides as Bochner integrals.
Synopsis 13.9; GAPS entry 13.9(iii); Rubin, (2.6.9), p. 65. -/
theorem weylIntegralSq_eq {α : ℂ} (hα : 0 < α.re) (f : ℝ → E) {t : ℝ} (ht : 0 < t) :
    weylIntegralSq α f t = weylIntegral α (fun u ↦ f (Real.sqrt u)) (t ^ 2) := by
  sorry

/-- The semigroup law of `I_{+,2}`: for `0 < re α`, `0 < re β`, `t > 0` and an a.e. strongly
measurable `f` such that `r ↦ (t² - r²)^{re (α+β) - 1} r ‖f(r)‖` is integrable on `(0, t)`,
`I^α_{+,2} I^β_{+,2} f (t) = I^{α+β}_{+,2} f (t)`. Synopsis 13.9; GAPS entry 13.9(iii); Rubin,
(2.6.10), p. 65. -/
theorem riemannLiouvilleIntegralSq_riemannLiouvilleIntegralSq {α β : ℂ} (hα : 0 < α.re)
    (hβ : 0 < β.re) {t : ℝ} (ht : 0 < t) {f : ℝ → E} (hm : AEStronglyMeasurable f)
    (hf : IntegrableOn (fun r ↦ (t ^ 2 - r ^ 2) ^ (α.re + β.re - 1) * r * ‖f r‖) (Ioo 0 t)) :
    riemannLiouvilleIntegralSq α (riemannLiouvilleIntegralSq β f) t =
      riemannLiouvilleIntegralSq (α + β) f t := by
  sorry

/-- The semigroup law of `I_{-,2}`: for `0 < re α`, `0 < re β`, `t > 0` and an a.e. strongly
measurable `f` such that `r ↦ (r² - t²)^{re (α+β) - 1} r ‖f(r)‖` is integrable on `(t, ∞)`,
`I^α_{-,2} I^β_{-,2} f (t) = I^{α+β}_{-,2} f (t)`. Synopsis 13.9; GAPS entry 13.9(iii); Rubin,
(2.6.10), p. 65. -/
theorem weylIntegralSq_weylIntegralSq {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) {t : ℝ}
    (ht : 0 < t) {f : ℝ → E} (hm : AEStronglyMeasurable f)
    (hf : IntegrableOn (fun r ↦ (r ^ 2 - t ^ 2) ^ (α.re + β.re - 1) * r * ‖f r‖) (Ioi t)) :
    weylIntegralSq α (weylIntegralSq β f) t = weylIntegralSq (α + β) f t := by
  sorry

end SFIT.FractionalIntegral
