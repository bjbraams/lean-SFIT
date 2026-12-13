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
public import SFIT.Weinstein.Decay
public import SFIT.Weinstein.Inversion

/-!
# The Weinstein transform (GAPS and Synopsis section 16)

Area umbrella: imports the foundational layer `SFIT.Weinstein.Basic` and the theorem-layer files
`SFIT.Weinstein.GaussianIntegral` (the two factors of the Gaussian transform),
`SFIT.Weinstein.Transform` (properties of the normalized Bessel function, the kernel, the
transform, translation and convolution; Synopsis 16.1–16.7, 16.10 and 16.11),
`SFIT.Weinstein.Operational` (the operational rule, Synopsis 16.9), `SFIT.Weinstein.Decay`
(stability of `𝒮_*` under the Weinstein operator and decay of the transform on `𝒮_*`) and
`SFIT.Weinstein.Inversion` (inversion and Plancherel, Synopsis 16.6 and 16.8).
-/
