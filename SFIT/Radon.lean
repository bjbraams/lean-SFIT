/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import SFIT.Radon.Basic
public import SFIT.Radon.Elementary
public import SFIT.Radon.Backprojection
public import SFIT.Radon.Range
public import SFIT.Radon.Explicit
public import SFIT.Radon.Radial
public import SFIT.Radon.XRayFunk

/-!
# The Radon transform (GAPS and Synopsis section 14)

Area umbrella: imports the foundational layer `SFIT.Radon.Basic` and the theorem-layer files:
elementary properties and the projection-slice theorem (14.1, 14.2), backprojection, inversion
and Plancherel (14.3–14.7), range, support and injectivity (14.8–14.10), explicit and radial
transforms (14.11, 13.11), and the X-ray and Funk transforms (14.12, 14.13).
-/
