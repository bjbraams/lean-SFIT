/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Fourier.Basic
public import TauCeti.Algebra.Module.ZLattice.Dual
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# Poisson summation over a lattice

Let `L ⊆ V` be a full lattice with dual lattice `L^∨` (Tau Ceti's `ZLattice.dual`) and
covolume `covol(L)` (Mathlib's `ZLattice.covolume`).

* (Synopsis 3.11(a)) If `f` is continuous, `|f(x)| ≤ C (1 + ‖x‖)^{-n-δ}` with `δ > 0`, and
  `∑_{m ∈ L^∨} |𝓕 f(m)| < ∞`, then for every `v`,
  `∑_{ℓ ∈ L} f(v + ℓ) = covol(L)⁻¹ ∑_{m ∈ L^∨} 𝓕 f(m) e^{2πi⟪v, m⟫}`.
* (Synopsis 3.11(b)) For `f ∈ L¹(V)`, the periodization `∑_ℓ f(x + ℓ)` has Fourier coefficients
  `𝓕 f(m)` over a fundamental domain.

For Schwartz functions, (a) is Tau Ceti's `SchwartzMap.tsum_eq_tsum_dual_fourier`; on `ℝ` with
`L = ℤ` it is Mathlib's `Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable`. The Dirac comb of
Synopsis 3.12 is not yet defined. All statements of this file are admitted.

`GAPS.md` entry 3.11. Grafakos, *Classical Fourier Analysis*, Theorem 3.2.8, pp. 187–188;
Stein–Shakarchi, *Fourier Analysis*, Theorem 3.1, p. 154; Debnath–Bhatta, *Integral Transforms
and Their Applications*, Theorem 2.6.1, pp. 46–47.
-/

public noncomputable section

open MeasureTheory Module
open scoped FourierTransform Real

namespace SFIT.Fourier

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]

/-- **Poisson summation under decay hypotheses** (Synopsis 3.11(a); `GAPS.md` entry 3.11): if
`f` is continuous with `|f(x)| ≤ C (1 + ‖x‖)^{-n-δ}`, `δ > 0`, `n = dim V`, and the transform is
absolutely summable over the dual lattice, then for every `v`
`∑_{ℓ ∈ L} f(v + ℓ) = covol(L)⁻¹ ∑_{m ∈ L^∨} 𝓕 f(m) e^{2πi⟪v, m⟫}`, the left side converging
absolutely. Grafakos, *Classical Fourier Analysis*, Theorem 3.2.8, pp. 187–188. -/
theorem hasSum_poisson_of_decay {f : V → ℂ} (hc : Continuous f) {C δ : ℝ}
    (hδ : 0 < δ) (hf : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-(finrank ℝ V : ℝ) - δ))
    (hsum : Summable fun m : ZLattice.dual L => 𝓕 f m) (v : V) :
    HasSum (fun ℓ : L => f (v + ℓ)) ((ZLattice.covolume L : ℂ)⁻¹ *
      ∑' m : ZLattice.dual L, 𝓕 f m * Complex.exp (2 * π * Complex.I * inner ℝ v (m : V))) := by
  sorry

/-- **Fourier coefficients of the periodization** (Synopsis 3.11(b); `GAPS.md` entry 3.11): for
`f ∈ L¹(V)`, a fundamental domain `D` of `L` and `m ∈ L^∨`,
`∫_D (∑_{ℓ ∈ L} f(x + ℓ)) e^{-2πi⟪x, m⟫} dx = 𝓕 f(m)`. The periodization converges absolutely
for almost every `x` (on the remaining null set the totalized sum is irrelevant). Grafakos,
*Classical Fourier Analysis*, proof of Theorem 3.2.8, pp. 187–188; Debnath–Bhatta,
Theorem 2.6.1, pp. 46–47. -/
theorem integral_periodization_mul_exp {f : V → ℂ} (hf : Integrable f) {D : Set V}
    (hD : IsAddFundamentalDomain L D volume) (m : ZLattice.dual L) :
    ∫ x in D, (∑' ℓ : L, f (x + ℓ)) * Complex.exp (-(2 * π * Complex.I * inner ℝ x (m : V)))
      = 𝓕 f m := by
  sorry

/-- **Absolute convergence of the periodization** (Synopsis 3.11(b); `GAPS.md` entry 3.11): for
`f ∈ L¹(V)` the series `∑_{ℓ ∈ L} f(x + ℓ)` converges absolutely for almost every `x`, and
`∫_D |∑_ℓ f(x + ℓ)| dx ≤ ‖f‖₁` over a fundamental domain `D`. Grafakos, *Classical Fourier
Analysis*, proof of Theorem 3.2.8, pp. 187–188. -/
theorem ae_summable_periodization {f : V → ℂ} (hf : Integrable f) :
    ∀ᵐ x ∂volume, Summable fun ℓ : L => ‖f (x + ℓ)‖ := by
  sorry

/-- **`L¹` bound for the periodization** (Synopsis 3.11(b); `GAPS.md` entry 3.11). -/
theorem integral_norm_periodization_le {f : V → ℂ} (hf : Integrable f) {D : Set V}
    (hD : IsAddFundamentalDomain L D volume) :
    ∫ x in D, ‖∑' ℓ : L, f (x + ℓ)‖ ≤ ∫ x, ‖f x‖ := by
  sorry

end SFIT.Fourier
