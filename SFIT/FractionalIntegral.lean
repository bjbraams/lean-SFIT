/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import SFIT.FractionalIntegral.Basic
public import SFIT.FractionalIntegral.Semigroup
public import SFIT.FractionalIntegral.RiemannLiouville
public import SFIT.FractionalIntegral.AbsolutelyContinuous
public import SFIT.FractionalIntegral.Injectivity
public import SFIT.FractionalIntegral.Abel
public import SFIT.FractionalIntegral.Weyl
public import SFIT.FractionalIntegral.WeylConvergence
public import SFIT.FractionalIntegral.LaplaceMellin
public import SFIT.FractionalIntegral.ErdelyiKober
public import SFIT.FractionalIntegral.AbelTransform

/-!
# Abel integral equations and fractional integrals (GAPS and Synopsis section 13)

Area umbrella: imports the foundational layer `SFIT.FractionalIntegral.Basic` and the
theorem-layer files:

* `Semigroup`: power rule, `L¹` boundedness and the semigroup law (13.1, 13.2);
* `RiemannLiouville`: further Riemann–Liouville results and derivatives (13.1, 13.2);
* `AbsolutelyContinuous`: the fundamental theorem of calculus for complex absolutely continuous
  functions;
* `Injectivity`: uniqueness of solutions of `I^α_{a+} φ = f` (13.6);
* `Abel`: the Abel integral equation and its explicit solution (13.6);
* `Weyl`, `WeylConvergence`: the Weyl integral (13.4);
* `LaplaceMellin`: Laplace and Mellin transforms of fractional integrals (13.3, 13.5);
* `ErdelyiKober`: the Erdélyi–Kober operators (13.9);
* `AbelTransform`: the Abel transform (13.10).

Entry 13.11 is in `SFIT.Radon.Radial`.
-/
