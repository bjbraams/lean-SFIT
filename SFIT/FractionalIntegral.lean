/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import SFIT.FractionalIntegral.Basic
public import SFIT.FractionalIntegral.RiemannLiouville
public import SFIT.FractionalIntegral.Abel
public import SFIT.FractionalIntegral.Weyl
public import SFIT.FractionalIntegral.WeylConvergence
public import SFIT.FractionalIntegral.LaplaceMellin
public import SFIT.FractionalIntegral.ErdelyiKober
public import SFIT.FractionalIntegral.AbelTransform

/-!
# Abel integral equations and fractional integrals (GAPS and Synopsis section 13)

Area umbrella: imports the foundational layer `SFIT.FractionalIntegral.Basic` and the
theorem-layer files: Riemann–Liouville integrals and derivatives (13.1, 13.2), the Abel equation
(13.6), the Weyl integral (13.4), Laplace and Mellin transforms (13.3, 13.5), the Erdélyi–Kober
operators (13.9) and the Abel transform (13.10). Entry 13.11 is in `SFIT.Radon.Radial`.
-/
