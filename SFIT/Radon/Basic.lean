/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module -- shake: keep-all

public import SFIT.Radon.Basic.RadonTransform
public import SFIT.Radon.Basic.Multiplier

/-!
# The Radon transform (synopsis section 14): foundational layer

Definitions and their basic API for this area: the hyperplane measure, the Radon transform and
its extended-valued version, the backprojection, the X-ray transform, and the slicing identities
(`SFIT.Radon.Basic.RadonTransform`); the Fourier multipliers `Λ^β` and `I^γ`, the dual X-ray
transform, the Funk transform and Schwartz data on `S^{n-1} × ℝ`
(`SFIT.Radon.Basic.Multiplier`).
-/
