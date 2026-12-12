/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import SFIT.Mellin.Basic
public import SFIT.Mellin.RayRotation
public import SFIT.Mellin.Analytic
public import SFIT.Mellin.Inversion
public import SFIT.Mellin.Operational
public import SFIT.Mellin.ConvolutionTheorem
public import SFIT.Mellin.OscillatoryLimits
public import SFIT.Mellin.TrigLimits
public import SFIT.Mellin.Relations
public import SFIT.Mellin.Plancherel
public import SFIT.Mellin.Pairs
public import SFIT.Mellin.Dirichlet
public import SFIT.Mellin.MellinBarnes
public import SFIT.Mellin.RamanujanMaster
public import SFIT.Mellin.Ramanujan
public import SFIT.Mellin.Sampling
public import SFIT.Mellin.GammaEstimates
public import SFIT.Mellin.BarnesIntegrals
public import SFIT.Mellin.Hypergeometric
public import SFIT.Mellin.MeijerG
public import SFIT.Mellin.Continuation
public import SFIT.Mellin.ExponentialIntegral
public import SFIT.Mellin.Asymptotics

/-!
# The Mellin transform and Mellin–Barnes integrals

The Mellin transform `𝓜f(s) = ∫₀^∞ x^{s-1} f(x) dx` (Mathlib's `mellin`), whose absolute
convergence depends only on `Re s`, its inversion
`mellinInv c F x = (2π)⁻¹ ∫ x^{-c-iτ} F(c + iτ) dτ`, and Mellin–Barnes integrals. GAPS
sections 6–7, Synopsis sections 6–7.

## Files

* `SFIT.Mellin.Basic`: definitions and basic API (weighted norms, convolution, `Θ_c`, `X²_c`,
  the logarithmic pullback, continuation records, the sampling kernel, Fox `H` and Meijer `G`
  kernels).
* `SFIT.Mellin.Analytic`: holomorphy in the strip, the logarithm rule, Riemann–Lebesgue.
* `SFIT.Mellin.RayRotation`: rotating the Mellin ray and sectorial decay.
* `SFIT.Mellin.Inversion`: inversion and uniqueness.
* `SFIT.Mellin.Operational`: derivative, integral and translation rules.
* `SFIT.Mellin.ConvolutionTheorem`: convolution theorem and Parseval formulas.
* `SFIT.Mellin.OscillatoryLimits`, `SFIT.Mellin.TrigLimits`: the exponential, cosine and sine
  pairs as improper integrals.
* `SFIT.Mellin.Relations`: relations with the cosine, sine, Hankel, Laplace and Stieltjes
  transforms.
* `SFIT.Mellin.Plancherel`: the Mellin–Plancherel theorem.
* `SFIT.Mellin.Pairs`: elementary pairs.
* `SFIT.Mellin.Dirichlet`: harmonic sums, the zeta function and the theta pair.
* `SFIT.Mellin.MellinBarnes`, `SFIT.Mellin.RamanujanMaster`, `SFIT.Mellin.Ramanujan`: line shifts
  and Ramanujan's master theorem.
* `SFIT.Mellin.Sampling`: Mellin–Poisson summation and exponential sampling.
* `SFIT.Mellin.GammaEstimates`, `SFIT.Mellin.BarnesIntegrals`, `SFIT.Mellin.Hypergeometric`,
  `SFIT.Mellin.MeijerG`: Gamma estimates, Barnes integrals, hypergeometric functions, Meijer `G`
  and Fox `H`.
* `SFIT.Mellin.Continuation`, `SFIT.Mellin.ExponentialIntegral`, `SFIT.Mellin.Asymptotics`:
  continuation from singular expansions, `e^z E₁(z)`, and asymptotics by the Mellin method.

## Main results

* `SFIT.Mellin.differentiableOn_mellin`, `SFIT.Mellin.iteratedDeriv_mellin`: holomorphy and the
  logarithm rule on open strips.
* `SFIT.Mellin.mellinInv_mellin_ae_eq`: inversion for a vertically integrable transform.
* `SFIT.Mellin.integral_norm_sq_mul_rpow_eq`: the Mellin–Plancherel identity.
* `SFIT.Mellin.hasMellin_mul_eq_integral`: the transform of a product.
* `SFIT.Mellin.ramanujan_master_theorem`: Ramanujan's master theorem.
* `SFIT.Mellin.barnes_first_lemma`: the four-Gamma integral on separating contours.
-/
