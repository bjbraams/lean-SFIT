/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import SFIT.Hankel.Basic.Transform
public import SFIT.Hankel.Basic.Bessel
public import SFIT.Hankel.Basic.Calculus
public import SFIT.Hankel.Basic.Convolution

/-!
# The Hankel transform (synopsis section 10): foundational layer

Definitions and their basic API for this area. The files of this layer are imported below.

* `SFIT.Hankel.Basic.Transform`: the Hankel transform, the finite Hankel transform and the
  measure `r dr`.
* `SFIT.Hankel.Basic.Bessel`: bounds, continuity and the differential equation of `J_ν(kr)`.
* `SFIT.Hankel.Basic.Calculus`: the fundamental theorem of calculus on `(a, ∞)`.
* `SFIT.Hankel.Basic.Convolution`: the normalized Bessel function, the measure `dm_ν`, the
  triangle kernel and the Hankel convolution.
-/
