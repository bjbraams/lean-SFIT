/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import SFIT.Hilbert.Basic.PrincipalValue
public import SFIT.Hilbert.Basic.Bridge
public import SFIT.Hilbert.Basic.Kernels
public import SFIT.Hilbert.Basic.Hardy

/-!
# The Hilbert transform (synopsis section 8): foundational layer

Definitions and their basic API for this area, all fully proved:

* `SFIT.Hilbert.Basic.PrincipalValue`: the truncated integrals `hilbertTruncated`, the
  principal-value predicate `HasHilbertTransformAt`, the totalized `hilbertTransform`, the
  maximal Hilbert transform, absolute convergence on `Lᵖ`, linearity, symmetries and moment
  rules.
* `SFIT.Hilbert.Basic.Bridge`: the sign bridge to lean-DLMF's Hilbert transform.
* `SFIT.Hilbert.Basic.Kernels`: the conjugate Poisson kernel.
* `SFIT.Hilbert.Basic.Hardy`: the Hardy space `H²` of the upper half-plane on the Fourier side.
-/
