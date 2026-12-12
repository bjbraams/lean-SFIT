/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import SFIT.Weinstein.Basic.Kernel

/-!
# The Weinstein transform (GAPS and Synopsis section 16)

Definitions and their basic API for this area: the Weinstein measure, kernel, transform,
operator, the space `𝒮_*`, the Weinstein translation and convolution
(`SFIT.Weinstein.Basic.Kernel`). The normalized Bessel function is
`SFIT.Hankel.besselJNormalized`, imported from `SFIT.Hankel.Basic.Convolution`.
-/
