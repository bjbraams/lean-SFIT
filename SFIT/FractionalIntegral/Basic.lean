/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import SFIT.FractionalIntegral.Basic.RiemannLiouville
public import SFIT.FractionalIntegral.Basic.ErdelyiKober
public import SFIT.FractionalIntegral.Basic.AbelTransform

/-!
# Abel integral equations and fractional integrals: foundational layer

Definitions and their basic API for GAPS and Synopsis section 13:

* `SFIT.FractionalIntegral.Basic.RiemannLiouville`: the Riemann–Liouville integrals `I^α_{a+}`
  and `I^α_{b-}`, the Weyl integral `I^α_-`, the Riemann–Liouville derivative `D^α_{a+}`, the
  kernel `riemannLiouvilleKernel`, reflection, linearity in scalars, almost-everywhere
  congruence, and the bridges to lean-DLMF.
* `SFIT.FractionalIntegral.Basic.ErdelyiKober`: the Erdélyi–Kober operators `I^α_η`, `K^α_η` and
  the quadratic operators `I^α_{±,2}`.
* `SFIT.FractionalIntegral.Basic.AbelTransform`: the Abel transform `𝒜`.
-/
