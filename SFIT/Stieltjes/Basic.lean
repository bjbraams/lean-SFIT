/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import SFIT.Stieltjes.Basic.Transform
public import SFIT.Stieltjes.Basic.FiniteHilbert

/-!
# The Stieltjes transform and the finite Hilbert transform (synopsis section 9): foundational layer

Definitions and their basic API for this area, all fully proved:

* `SFIT.Stieltjes.Basic.Transform`: the generalized Stieltjes transform `S_ρ` as an improper
  integral (`HasStieltjesTransform`, `stieltjesTransform`), its measure version, and the bridge
  to lean-DLMF's Stieltjes transform.
* `SFIT.Stieltjes.Basic.FiniteHilbert`: the finite Hilbert transform, the Legendre polynomials
  `legendreP` and the airfoil solution formula.
-/
