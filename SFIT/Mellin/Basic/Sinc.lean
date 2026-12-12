/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The exponential-sampling kernel

The Mellin sinc kernel of BBMS is `lin_c(x) = x^{-c} sinc(π log x)` on `(0, ∞)`, where
`sinc y = sin y / y` is Mathlib's unnormalized `Real.sinc`. It interpolates at the
exponential nodes: `lin_c(e^k) = δ_{k0}` for integers `k`. The value at `x ≤ 0` (where
`Real.log` returns `log |x|` and the power is a junk value) is never used.

GAPS.md, Definitions needed for section 6; entry 6.16 (ii) (synopsis 6.16): BBMS,
Definition 8.1, p. 217, and Lemma 12.2, p. 321.

## Main results

* `SFIT.Mellin.mellinSinc`: the kernel `lin_c`.
* `SFIT.Mellin.mellinSinc_exp_intCast`: `lin_c(e^k) = δ_{k0}`.
-/

public section

open Real

namespace SFIT.Mellin

/-- The exponential-sampling kernel `lin_c(x) = x^{-c} sinc(π log x)` (BBMS, Definition 8.1,
p. 217). Only its values on `(0, ∞)` are meaningful. GAPS and Synopsis 6.16. -/
@[expose]
noncomputable def mellinSinc (c x : ℝ) : ℝ :=
  x ^ (-c) * Real.sinc (π * Real.log x)

/-- The sampling kernel weights the sinc of `π log x` by `x^{-c}`.
GAPS 6.16(ii), Synopsis 6.16. -/
theorem mellinSinc_def (c x : ℝ) : mellinSinc c x = x ^ (-c) * Real.sinc (π * Real.log x) :=
  rfl

/-- `lin_c(1) = 1`. GAPS and Synopsis 6.16. -/
@[simp]
theorem mellinSinc_one (c : ℝ) : mellinSinc c 1 = 1 := by
  simp [mellinSinc_def]

/-- Interpolation at the exponential nodes: `lin_c(e^k) = δ_{k0}` for `k ∈ ℤ` (BBMS, Lemma 12.2,
p. 321; GAPS and Synopsis 6.16 (ii), first claim). -/
theorem mellinSinc_exp_intCast (c : ℝ) (k : ℤ) :
    mellinSinc c (Real.exp k) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · simp [hk]
  · have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    rw [mellinSinc_def, Real.log_exp, Real.sinc_of_ne_zero (mul_ne_zero pi_ne_zero hk'),
      mul_comm π, Real.sin_int_mul_pi]
    simp

/-- On `(0, ∞)` the kernel is `x^{-c} sin(π log x) / (π log x)` away from `x = 1`.
GAPS and Synopsis 6.16. -/
theorem mellinSinc_of_ne_one {c x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    mellinSinc c x = x ^ (-c) * (Real.sin (π * Real.log x) / (π * Real.log x)) := by
  rw [mellinSinc_def, Real.sinc_of_ne_zero (mul_ne_zero pi_ne_zero
    (Real.log_ne_zero_of_pos_of_ne_one hx hx1))]

end SFIT.Mellin
