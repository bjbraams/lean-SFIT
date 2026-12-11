/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import SFIT.Laplace.Basic.Defs
public import SFIT.Laplace.Basic.Primitive
public import SFIT.Laplace.Basic.Abscissa
public import SFIT.Laplace.Basic.Bridges
public import SFIT.Laplace.Basic.Laguerre
public import SFIT.Laplace.Basic.Sector
public import SFIT.Laplace.Basic.TwoSided
public import SFIT.Laplace.Basic.Widder

/-!
# The Laplace transform (synopsis sections 4–5): foundational layer

Definitions and their basic API for this area, all fully proved:

* `SFIT.Laplace.Basic.Defs`: `HasLaplace`, `LaplaceConvergent`, `laplace` (the improper
  Laplace integral) and `LaplaceIntegrable` (absolute convergence), with linearity, a.e.
  congruence and the Bochner form under absolute convergence.
* `SFIT.Laplace.Basic.Primitive`: the primitive representation and the half-plane of
  convergence (synopsis 4.1(i)).
* `SFIT.Laplace.Basic.Abscissa`: the abscissae of convergence and of absolute convergence and
  the exponential growth bound, with their order API (synopsis 4.1–4.3).
* `SFIT.Laplace.Basic.Bridges`: comparison with lean-DLMF's Bochner Laplace transform.
* `SFIT.Laplace.Basic.TwoSided`: the two-sided transform (synopsis 4.11).
* `SFIT.Laplace.Basic.Sector`: the sector filter at `0` (synopsis 5.4).
* `SFIT.Laplace.Basic.Laguerre`, `SFIT.Laplace.Basic.Widder`: Laguerre polynomials and the
  Widder norm (synopsis 5.16 and 5.9).
-/
