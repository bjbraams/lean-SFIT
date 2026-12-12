/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import SFIT.Stieltjes.Basic
public import SFIT.Stieltjes.LaplaceIntegral
public import SFIT.Stieltjes.Convergence
public import SFIT.Stieltjes.Analytic
public import SFIT.Stieltjes.Relations
public import SFIT.Stieltjes.Inversion
public import SFIT.Stieltjes.Pairs
public import SFIT.Stieltjes.FiniteHilbert
public import SFIT.Stieltjes.WeightedHilbert

/-!
# The Stieltjes transform and the finite Hilbert transform (synopsis section 9)

The generalized transform `S_ρ f(s)` uses the principal power `(s + t)^(-ρ)` and the improper
integral from zero to infinity. For positive real order, the natural domain is the slit
plane. `HasStieltjesTransform.exists_of_mem_slitPlane` propagates convergence there,
`iteratedDeriv_stieltjesTransform` gives the derivatives, and
`stieltjesTransform_eq_integral_laplace` relates the transform to two Laplace integrals.

The finite Hilbert transform uses the kernel `1/(π(x-y))` on `(-1,1)`. The null vector
`(1-y²)^(-1/2)` gives `not_injective_finiteHilbertTransform` for `p < 2`.
GAPS entries 9.1–9.4 and 9.12–9.15, Synopsis 9.1–9.4 and 9.12–9.15.
-/
