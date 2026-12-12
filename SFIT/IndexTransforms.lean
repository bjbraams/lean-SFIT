/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import SFIT.IndexTransforms.Basic
public import SFIT.IndexTransforms.Composition
public import SFIT.IndexTransforms.ConicalBesselIntegral
public import SFIT.IndexTransforms.ConicalFunctions
public import SFIT.IndexTransforms.Existence
public import SFIT.IndexTransforms.IndexIntegrals
public import SFIT.IndexTransforms.Inversion
public import SFIT.IndexTransforms.KernelTheory
public import SFIT.IndexTransforms.MehlerFock
public import SFIT.IndexTransforms.Mellin
public import SFIT.IndexTransforms.Olevskii
public import SFIT.IndexTransforms.Operator
public import SFIT.IndexTransforms.Plancherel

/-!
# Index transforms: Kontorovich–Lebedev, Mehler–Fock and Olevskii (synopsis sections 11–12)

The Kontorovich–Lebedev transform integrates against `K_{iτ}(x) dx` on the positive ray.
The Lebedev–Skalskaya kernels use the real and imaginary parts at order `1/2 + iτ`.
The Mehler–Fock transform uses `P_{-1/2+iτ}(x)` on `x > 1`. At parameter `1/2` the
Olevskii kernel reduces to this conical function at `1 + 2y` (`olevskiiKernel_half`).

GAPS and Synopsis 11–12 cover the kernel bounds, pointwise and regularized inversion,
and isometric extensions with respect to the spectral measures. See Yakubovich (2.1),
p. 40, and Sneddon (7-6-16), p. 392.
-/
