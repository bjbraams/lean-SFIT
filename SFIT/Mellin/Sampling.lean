/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Mellin.Basic.Sinc
public import SFIT.Mellin.Basic.MellinDeriv
public import SFIT.Mellin.Basic.L2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Mellin–Poisson summation and exponential sampling

In logarithmic coordinates `G(u) = e^{cu} f(e^u)` the Mellin transform on `Re s = c` is a
Fourier transform, and Poisson summation and Shannon sampling for `G` become the Mellin–Poisson
formula `∑_k f(e^{k/T}) e^{kc/T} = T ∑_k 𝓜f(c + 2πiTk)` and the exponential sampling formula
`f(x) = ∑_k f(e^{k/T}) lin_{c/T}(e^{-k} x^T)` for Mellin-bandlimited `f`, with the Mellin sinc
`lin_c(x) = x^{-c} sinc(π log x)` (`SFIT.Mellin.mellinSinc`). The interpolation property
`lin_c(e^k) = δ_{k0}` is `SFIT.Mellin.mellinSinc_exp_intCast` (proved, foundational layer).

GAPS.md, entry 6.16 (synopsis 6.16): BBMS, Theorem 6.1, p. 199, Definition 8.1, p. 207, and
Theorem 8.3 (exponential sampling), pp. 208–210.

## Main results

* `SFIT.Mellin.tsum_mellin_poisson`: Mellin–Poisson summation (admitted).
* `SFIT.Mellin.mellinSinc_memLp`, `SFIT.Mellin.mellin_mellinSinc_eq`: the Mellin transform
  of `lin_c` (admitted).
* `SFIT.Mellin.hasSum_exponential_sampling`: exponential sampling (admitted).
* `SFIT.Mellin.tendstoUniformlyOn_exponential_sampling`: uniform convergence of the weighted
  symmetric partial sums (admitted).
-/

public section

open Set MeasureTheory Complex Filter Topology

namespace SFIT.Mellin

/-- Mellin–Poisson summation (GAPS entry 6.16 (i); synopsis 6.16): let `T > 0`, `f` continuous
on `(0, ∞)` with `f ∈ W¹_c` (`MemMellinSobolev 1 c f`) and `∑_k |𝓜f(c + 2πiTk)| < ∞`. Then
`∑_k f(e^{k/T}) e^{kc/T}` converges absolutely and equals `T ∑_k 𝓜f(c + 2πiTk)`. BBMS,
Theorem 6.1, p. 199. -/
theorem tsum_mellin_poisson {f : ℝ → ℂ} {c T : ℝ} (hT : 0 < T)
    (hf : MemMellinSobolev 1 c f) (hfc : ContinuousOn f (Ioi 0))
    (hsum : Summable fun k : ℤ => ‖mellin f (c + 2 * Real.pi * T * k * I)‖) :
    Summable (fun k : ℤ => ‖f (Real.exp (k / T)) * Real.exp (k * c / T)‖) ∧
      ∑' k : ℤ, f (Real.exp (k / T)) * Real.exp (k * c / T) =
        T * ∑' k : ℤ, mellin f (c + 2 * Real.pi * T * k * I) := by
  sorry

/-- The Mellin sinc lies in `X²_c` (GAPS entry 6.16 (ii); synopsis 6.16). BBMS, Lemma 8.2,
p. 208. -/
theorem mellinSinc_memLp (c : ℝ) :
    MemLp (fun x => (mellinSinc c x : ℂ)) 2 (mellinL2Measure c) := by
  sorry

/-- The Mellin transform of the Mellin sinc (GAPS entry 6.16 (ii); synopsis 6.16): the
`L²` transform `𝓜_c[lin_c]` (`SFIT.Mellin.existsUnique_mellinL2`) is
`(2π)^{-1/2} 1_{[-π, π]}`. Stated as: every linear isometric equivalence `U` with the
characterizing property of `𝓜_c` maps `lin_c` to `(2π)^{-1/2} 1_{[-π, π]}`. BBMS, Lemma 8.2,
p. 208. -/
theorem mellin_mellinSinc_eq (c : ℝ)
    (U : Lp ℂ 2 (mellinL2Measure c) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ))
    (hU : ∀ (f : ℝ → ℂ), MellinConvergent f c → ∀ hf₂ : MemLp f 2 (mellinL2Measure c),
      (U (hf₂.toLp f) : ℝ → ℂ) =ᵐ[volume]
        fun τ => ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) * mellin f (c + τ * I)) :
    (U ((mellinSinc_memLp c).toLp _) : ℝ → ℂ) =ᵐ[volume]
      (Icc (-Real.pi) Real.pi).indicator fun _ => (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  sorry

/-- Exponential sampling (GAPS entry 6.16 (iii); synopsis 6.16): let `T > 0` and
`f ∈ X_c` continuous on `(0, ∞)` with `𝓜f(c + iτ) = 0` for `|τ| > πT`. Then for every `x > 0`,
`f(x) = ∑_k f(e^{k/T}) lin_{c/T}(e^{-k} x^T)`, with absolute convergence. BBMS, Theorem 8.3,
p. 208. -/
theorem hasSum_exponential_sampling {f : ℝ → ℂ} {c T : ℝ} (hT : 0 < T)
    (hf : MellinConvergent f c) (hfc : ContinuousOn f (Ioi 0))
    (hband : ∀ τ : ℝ, Real.pi * T < |τ| → mellin f (c + τ * I) = 0) {x : ℝ} (hx : 0 < x) :
    Summable (fun k : ℤ =>
        ‖f (Real.exp (k / T)) * mellinSinc (c / T) (Real.exp (-k) * x ^ T)‖) ∧
      HasSum (fun k : ℤ =>
        f (Real.exp (k / T)) * mellinSinc (c / T) (Real.exp (-k) * x ^ T)) (f x) := by
  sorry

/-- Uniform convergence in exponential sampling (GAPS entry 6.16 (iii); synopsis 6.16): under
the hypotheses of `hasSum_exponential_sampling`, `x^c ∑_{|k| ≤ N} f(e^{k/T})
lin_{c/T}(e^{-k} x^T) → x^c f(x)` uniformly on `(0, ∞)` as `N → ∞`. BBMS, Theorem 8.3,
p. 208. -/
theorem tendstoUniformlyOn_exponential_sampling {f : ℝ → ℂ} {c T : ℝ} (hT : 0 < T)
    (hf : MellinConvergent f c) (hfc : ContinuousOn f (Ioi 0))
    (hband : ∀ τ : ℝ, Real.pi * T < |τ| → mellin f (c + τ * I) = 0) :
    TendstoUniformlyOn (fun (N : ℕ) (x : ℝ) => (x ^ c : ℝ) * ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        f (Real.exp (k / T)) * mellinSinc (c / T) (Real.exp (-k) * x ^ T))
      (fun x => (x ^ c : ℝ) * f x) atTop (Ioi 0) := by
  sorry

end SFIT.Mellin
