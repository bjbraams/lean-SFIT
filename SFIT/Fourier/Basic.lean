/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import SFIT.Fourier.Basic.L1
public import SFIT.Fourier.Basic.FourierLaplace
public import SFIT.Fourier.Basic.CosineSine
public import SFIT.Fourier.Basic.Kernels
public import SFIT.Fourier.Basic.ExponentialType
public import SFIT.Fourier.Basic.Distribution

/-!
# The Fourier transform (synopsis sections 1–3): foundational layer

GAPS.md sections 1–3. The continuous L¹ transform, even and odd extensions, cosine and
sine transforms, complex Fourier–Laplace frequencies, Poisson and Bochner–Riesz kernels,
exponential type and the affine action on tempered distributions.
-/
