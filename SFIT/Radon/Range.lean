/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Radon.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.Complex.Basic

/-!
# Range, support theorem and injectivity of the Radon transform

* `radonTransform_bijOn_schwartz`: the Helgason–Ludwig range theorem on `𝓢(E)` (GAPS entry
  14.8), admitted.
* `eq_zero_of_radonTransform_eq_zero`, `exists_counterexample_support`: Helgason's support
  theorem and the necessity of the decay hypothesis (14.9), admitted.
* `eq_zero_of_radonTransform_eq_zero_on_open`: injectivity from an open set of directions for
  compactly supported continuous functions (14.10(i)), admitted.

Synopsis 14.8–14.10; GAPS entries 14.8, 14.9 and 14.10(i). Helgason, Theorem 2.4, p. 5,
Theorem 2.6, p. 10, and Corollary 2.8 and Remark 2.9, pp. 12–13; Natterer, Theorem 4.2, p. 30.
-/

public noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace SchwartzMap ContDiff

namespace SFIT.Radon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Helgason–Ludwig range theorem: for `n ≥ 2` and an orthonormal basis `b`, the Radon
transform is a bijection of `𝓢(E, ℂ)` onto the even Schwartz data `g` on `S^{n-1} × ℝ` whose
`k`-th moments `θ ↦ ∫ g (θ, p) p^k dp` are, for every `k`, the restriction to the sphere of a
homogeneous polynomial of degree `k` in the coordinates of `b`. Values of `g` off
`S^{n-1} × ℝ` are irrelevant to the meaning but enter the equality of functions, so the image
is described by the restriction to unit `θ`. Synopsis 14.8; GAPS entry 14.8; Helgason,
Theorem 2.4, p. 5. -/
theorem radonTransform_bijOn_schwartz (hn : 2 ≤ Module.finrank ℝ E)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) :
    Set.BijOn (fun (f : 𝓢(E, ℂ)) (q : Metric.sphere (0 : E) 1 × ℝ) ↦
        radonTransform f q.1 q.2) Set.univ
      {h | ∃ g : E → ℝ → ℂ, IsSphereSchwartz g ∧ (∀ q : Metric.sphere (0 : E) 1 × ℝ,
          h q = g q.1 q.2) ∧ (∀ θ : E, ‖θ‖ = 1 → ∀ p, g (-θ) (-p) = g θ p) ∧
        ∀ k : ℕ, ∃ P : MvPolynomial (Fin (Module.finrank ℝ E)) ℂ, P.IsHomogeneous k ∧
          ∀ θ : E, ‖θ‖ = 1 → ∫ p : ℝ, g θ p * (p : ℂ) ^ k =
            MvPolynomial.eval (fun i ↦ (b.repr θ i : ℂ)) P} := by
  sorry

/-- Helgason's support theorem: let `f` be continuous with `‖x‖^k f (x)` bounded for every `k`,
and `A > 0`. If `R f (θ, p) = 0` for every unit `θ` and `|p| > A`, then `f (x) = 0` for
`‖x‖ > A`. Synopsis 14.9; GAPS entry 14.9; Helgason, Theorem 2.6, p. 10. -/
theorem eq_zero_of_radonTransform_eq_zero {f : E → ℂ} (hf : Continuous f)
    (hdec : ∀ k : ℕ, ∃ C, ∀ x, ‖x‖ ^ k * ‖f x‖ ≤ C) {A : ℝ} (hA : 0 < A)
    (h : ∀ θ : E, ‖θ‖ = 1 → ∀ p, A < |p| → radonTransform f θ p = 0) {x : E}
    (hx : A < ‖x‖) : f x = 0 := by
  sorry

/-- The decay hypothesis of the support theorem cannot be dropped: there is a smooth `f` on
`ℂ = ℝ²`, equal to `z^{-5}` for `|z| ≥ 1/2`, whose integral over every line not meeting the closed
unit disc vanishes. Synopsis 14.9; GAPS entry 14.9; Helgason, Remark 2.9, p. 13. -/
theorem exists_counterexample_support :
    ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧ (∀ z, 1 / 2 ≤ ‖z‖ → f z = z ^ (-5 : ℤ)) ∧
      ∀ θ : ℂ, ‖θ‖ = 1 → ∀ p : ℝ, 1 < |p| →
        ∫ t : ℝ, f (p * θ + t * Complex.I * θ) = 0 := by
  sorry

/-- Injectivity from an open set of directions: if `f` is continuous with compact support and
`R f (θ, p) = 0` for every `p` and every unit `θ` in an open set `U` meeting the sphere, then
`f = 0`. Synopsis 14.10; GAPS entry 14.10(i); Natterer, Theorem 4.2, p. 30. -/
theorem eq_zero_of_radonTransform_eq_zero_on_open {f : E → ℂ} (hf : Continuous f)
    (hc : HasCompactSupport f) {U : Set E} (hU : IsOpen U)
    (hne : (U ∩ Metric.sphere 0 1).Nonempty)
    (h : ∀ θ ∈ U ∩ Metric.sphere 0 1, ∀ p, radonTransform f θ p = 0) : f = 0 := by
  sorry

end SFIT.Radon
