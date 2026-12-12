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
# The Mellin transform and Mellin–Barnes integrals (synopsis sections 6–7)

We integrate `x^{s-1} f(x)` on the positive half-line. Absolute convergence depends on
`Re s`. On the line `Re s = c`, inversion uses `x^{-c-iτ} dτ / (2π)`.

* `differentiableOn_mellin` and `iteratedDeriv_mellin` give the logarithm rule on open strips.
* `mellinInv_mellin_ae_eq` gives inversion for a vertically integrable transform.
* `hasMellin_mul_eq_integral` and `integral_norm_sq_mul_rpow_eq` give product and norm identities.
* `barnes_first_lemma` evaluates the four-Gamma integral on separating contours.

GAPS entries 6.3, 6.6, 6.8, 6.10 and 7.5. Synopsis 6.3, 6.6, 6.8, 6.10 and 7.5.
-/
