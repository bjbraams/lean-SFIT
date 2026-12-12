/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import SFIT.Fourier.Basic.L1
public import SFIT.Fourier.Basic.L2
public import SFIT.Fourier.Basic.FourierLaplace
public import SFIT.Fourier.Basic.CosineSine
public import SFIT.Fourier.Basic.Kernels
public import SFIT.Fourier.Basic.Volume
public import SFIT.Fourier.Basic.ExponentialType
public import SFIT.Fourier.Basic.Distribution

/-!
# The Fourier transform (synopsis sections 1–3): foundational layer

GAPS.md sections 1–3. The continuous L¹ transform (`Basic.L1`), reflection on `Lᵖ`
(`Basic.L2`), complex Fourier–Laplace frequencies (`Basic.FourierLaplace`), even and odd
extensions with the cosine and sine transforms (`Basic.CosineSine`), the Poisson and
Bochner–Riesz kernels (`Basic.Kernels`), the volume of the unit ball and integrals in
dimension zero (`Basic.Volume`), exponential type (`Basic.ExponentialType`), and the affine
action on tempered distributions with its Schwartz pushforwards (`Basic.Distribution`).
-/
