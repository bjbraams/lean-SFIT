/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import SFIT.Hankel.Basic
public import SFIT.Hankel.Boundedness
public import SFIT.Hankel.Convolution
public import SFIT.Hankel.DirichletKernel
public import SFIT.Hankel.DirichletKernelLocal
public import SFIT.Hankel.FiniteHankel
public import SFIT.Hankel.Integrals
public import SFIT.Hankel.Inversion
public import SFIT.Hankel.Operational
public import SFIT.Hankel.RadialFourier
public import SFIT.Hankel.Sonine

/-!
# The Hankel transform (synopsis section 10)

The Hankel transform `𝓗_ν f(k) = ∫₀^∞ f(r) J_ν(kr) r dr` uses Mathlib's principal-branch
`Complex.besselJ`. The finite transform restricts the radius to `(0, a)`. Hankel convolution
uses the entire normalized Bessel function and the power measure
`r^{2ν+1} dr / (2^ν Γ(ν+1))`.

* `SFIT.Hankel.Basic`: definitions and basic API (foundational layer).
* `SFIT.Hankel.Boundedness`: existence, the `k^{-1/2}` bound and continuity (10.1).
* `SFIT.Hankel.DirichletKernel`: the Hankel–Dirichlet kernel, the Fubini step and
  localization for the inversion theorem (10.2).
* `SFIT.Hankel.DirichletKernelLocal`: the local Dirichlet–Jordan part of the inversion
  theorem (10.2).
* `SFIT.Hankel.Inversion`: the inversion theorem (10.2) and Parseval relation (10.3(i)), proved,
  and the Plancherel theorem (10.3(ii), 10.4), admitted.
* `SFIT.Hankel.Operational`: scaling, recurrence, derivative and Bessel-operator rules
  (10.5–10.6).
* `SFIT.Hankel.RadialFourier`: Fourier transforms of radial functions (10.7).
* `SFIT.Hankel.Integrals`: exponential, Gaussian and power kernels (10.8, 10.9, 10.13).
* `SFIT.Hankel.Sonine`: Sonine's finite and discontinuous integrals and the
  Weber–Schafheitlin family (10.10–10.12).
* `SFIT.Hankel.Convolution`: Hankel translation and convolution (10.14).
* `SFIT.Hankel.FiniteHankel`: the finite Hankel transform (10.15).

GAPS entries 10.1–10.15; Synopsis 10.1–10.15.
-/
