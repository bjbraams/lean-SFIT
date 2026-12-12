/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import SFIT.Weinstein.Basic
public import SFIT.Weinstein.GaussianIntegral
public import SFIT.Weinstein.Transform
public import SFIT.Weinstein.Operational

/-!
# The Weinstein transform (GAPS and Synopsis section 16)

Area umbrella: imports the foundational layer `SFIT.Weinstein.Basic` and the theorem-layer files
`SFIT.Weinstein.GaussianIntegral` (the two factors of the Gaussian transform) and
`SFIT.Weinstein.Transform` (properties of the normalized Bessel function, the kernel, the
transform, inversion, Plancherel, translation and convolution; Synopsis 16.1–16.11), and
`SFIT.Weinstein.Operational` (the operational rule, Synopsis 16.9).
-/
