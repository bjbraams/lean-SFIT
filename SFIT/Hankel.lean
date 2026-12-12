/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import SFIT.Hankel.Basic
public import SFIT.Hankel.Boundedness
public import SFIT.Hankel.Convolution
public import SFIT.Hankel.FiniteHankel
public import SFIT.Hankel.Integrals
public import SFIT.Hankel.Inversion
public import SFIT.Hankel.Operational
public import SFIT.Hankel.RadialFourier
public import SFIT.Hankel.Sonine

/-!
# The Hankel transform (synopsis section 10)

The Hankel transform integrates against `J_ν(kr) r dr` on `(0, ∞)`. The finite transform
restricts the radius to `(0, a)`. Hankel convolution uses the entire normalized Bessel
function and the power measure `r^{2ν+1} dr / (2^ν Γ(ν+1))`.

* `hankelTransform_eq_mellin` gives the Mellin representation at exponent two.
* `hankelTransform_cpow_mul_exp_sq` evaluates the transform of a Gaussian times a power.
* `cpow_mul_besselJNormalized` relates the normalized kernel to the principal branch of `J_ν`.

GAPS entries 10.1, 10.8, 10.14 and 10.15. Synopsis 10.1, 10.9 and 10.13–10.15.
-/
