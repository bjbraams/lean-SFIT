/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import SFIT.Hilbert.Basic
public import SFIT.Hilbert.Pointwise
public import SFIT.Hilbert.L2
public import SFIT.Hilbert.Lp
public import SFIT.Hilbert.Poisson
public import SFIT.Hilbert.Algebra
public import SFIT.Hilbert.Cayley
public import SFIT.Hilbert.Pairs
public import SFIT.Hilbert.Poles

/-!
# The Hilbert transform (GAPS and Synopsis section 8)

Area umbrella: imports the foundational layer `SFIT.Hilbert.Basic` and the theorem-layer files
`SFIT.Hilbert.Pointwise` (pointwise existence of the principal value), `SFIT.Hilbert.L2`
(a.e. existence, the `L²` bridge), `SFIT.Hilbert.Lp` (the M. Riesz–Pichorides bound, weak
type, endpoints), `SFIT.Hilbert.Poisson` (Poisson integrals), `SFIT.Hilbert.Algebra`
(Titchmarsh, product identities, spectral theory), `SFIT.Hilbert.Cayley` (Cayley eigenfunctions),
`SFIT.Hilbert.Poles` and `SFIT.Hilbert.Pairs` (principal values and symmetric truncations).
-/
