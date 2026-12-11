/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import SFIT.FractionalIntegral.Basic.RiemannLiouville
public import SFIT.FractionalIntegral.Basic.Semigroup
public import SFIT.FractionalIntegral.Basic.Injectivity
public import SFIT.FractionalIntegral.Basic.HalfLine

/-!
# Abel integral equations and fractional integrals (synopsis section 13): foundational layer

Definitions and their basic API for this area: the Riemann–Liouville, Weyl and Erdélyi–Kober
operators, the Riemann–Liouville derivative and the Abel transform
(`SFIT.FractionalIntegral.Basic.RiemannLiouville`, `SFIT.FractionalIntegral.Basic.HalfLine`);
the power rule, the `L¹` bound and the semigroup law (`SFIT.FractionalIntegral.Basic.Semigroup`);
linearity, injectivity and the complex fundamental theorem of calculus for absolutely continuous
functions (`SFIT.FractionalIntegral.Basic.Injectivity`).
-/
