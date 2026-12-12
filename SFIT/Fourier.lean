/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import SFIT.Fourier.Basic
public import SFIT.Fourier.L1
public import SFIT.Fourier.Radial
public import SFIT.Fourier.Pairs
public import SFIT.Fourier.CosineSine
public import SFIT.Fourier.BochnerRiesz
public import SFIT.Fourier.L2
public import SFIT.Fourier.Uncertainty
public import SFIT.Fourier.PaleyWiener
public import SFIT.Fourier.Sampling
public import SFIT.Fourier.BandLimited
public import SFIT.Fourier.Distribution
public import SFIT.Fourier.Poisson

/-!
# The Fourier transform (synopsis sections 1–3)

We use the kernel `exp(-2πi⟪x, ξ⟫)` and Lebesgue measure on real finite-dimensional inner
product spaces. The half-line cosine and sine transforms have factor two. Complex frequencies
enter through `fourierLaplace`.

* GAPS.md section 1 includes `ae_fourierInv_fourier_eq` for integrable inputs with integrable
  transforms and explicit Fourier pairs such as `fourier_indicator_Icc_symm`.
* Section 2 includes the unitary L² transform, Heisenberg's inequality for Schwartz functions,
  the entire extension for compactly supported L¹ functions and `hasSum_sinc_sampling`.
* Section 3 includes `fourier_dilate` and `isHomogeneous_fourier_iff` for tempered distributions
  and Poisson summation on the integer lattice.
-/
