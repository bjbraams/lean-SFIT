/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import SFIT.Mellin.Basic.WeightedNorm
public import SFIT.Mellin.Basic.Convolution
public import SFIT.Mellin.Basic.MellinDeriv
public import SFIT.Mellin.Basic.L2
public import SFIT.Mellin.Basic.Pullback
public import SFIT.Mellin.Basic.Continuation
public import SFIT.Mellin.Basic.Sinc
public import SFIT.Mellin.Basic.GammaConstants
public import SFIT.Mellin.Basic.FoxH
public import SFIT.Mellin.Basic.MeijerG

/-!
# The Mellin transform and Mellin–Barnes integrals (GAPS and Synopsis sections 6–7)

Definitions and their basic API for this area, built on Mathlib's `mellin`, `MellinConvergent`
and `HasMellin`; the files of this layer are imported below.

* `SFIT.Mellin.Basic.WeightedNorm`: the weighted norm `‖f‖_{X_c}` and convexity.
* `SFIT.Mellin.Basic.Convolution`: the Mellin convolution and the convolution theorem.
* `SFIT.Mellin.Basic.MellinDeriv`: the operator `Θ_c` and the classes `W^{r,1}_c`.
* `SFIT.Mellin.Basic.L2`: the measure of `X²_c`.
* `SFIT.Mellin.Basic.Pullback`: the logarithmic change of variables and Fourier identity.
* `SFIT.Mellin.Basic.Continuation`: meromorphic continuation from a strip.
* `SFIT.Mellin.Basic.Sinc`: the exponential-sampling kernel.
* `SFIT.Mellin.Basic.GammaConstants`: the constants `κ`, `h`, `ϑ`, `log A₀` of gamma products.
* `SFIT.Mellin.Basic.FoxH`: the Fox `H` kernel and vertical-line integral.
* `SFIT.Mellin.Basic.MeijerG`: the Meijer `G` kernel in the Mellin convention.
-/
