/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Probability.Distributions.Cauchy
public import DLMFMathlib.Analysis.Fourier.HilbertRiesz

/-!
# The Poisson and conjugate Poisson kernels of the upper half-plane

The Poisson kernel `P_y(x) = y/(π(x² + y²))` is Mathlib's Cauchy density
`ProbabilityTheory.cauchyPDFReal 0 y x` (no new definition). The conjugate Poisson kernel is
`Q_y(x) = x/(π(x² + y²))`, `SFIT.Hilbert.conjugatePoissonKernel y x`; formally `Q_y` is the
Hilbert transform of `P_y` (synopsis 8.7), and `Q_0(x) = 1/(πx)` is the Hilbert kernel.

The Pichorides constant `A_p` of synopsis 8.4 is lean-DLMF's
`DLMF.AlgebraicAnalytic.pichoridesConstant`, which has the synopsis normalization; it is used
directly, without a local copy.

## Main results

* `conjugatePoissonKernel`, with its parity and the relation `y Q_y(x) = x P_y(x)`.
* `conjugatePoissonKernel_sub_eq_conjugatePoissonKernelLine`: the bridge to lean-DLMF's
  `Real.conjugatePoissonKernelLine x y t = Q_y(t - x)`, which carries the DLMF sign.

GAPS entry 8.7; synopsis 8.7; Grafakos, *Classical Fourier Analysis*, (5.1.16)–(5.1.19),
pp. 317–318.
-/

public section

open scoped Real NNReal

namespace SFIT.Hilbert

/-- The conjugate Poisson kernel `Q_y(x) = x/(π(x² + y²))` of the upper half-plane. It is defined
for all real `y`; for `y = 0` it is the Hilbert kernel `1/(πx)` (with value `0` at `x = 0`).
Synopsis 8.7; Grafakos, (5.1.17), p. 317. GAPS 8.7. -/
@[expose]
noncomputable def conjugatePoissonKernel (y x : ℝ) : ℝ :=
  π⁻¹ * (x / (x ^ 2 + y ^ 2))

/-- The defining formula of `conjugatePoissonKernel`. GAPS 8.7, Synopsis 8.7. -/
theorem conjugatePoissonKernel_def (y x : ℝ) :
    conjugatePoissonKernel y x = π⁻¹ * (x / (x ^ 2 + y ^ 2)) :=
  rfl

/-- The conjugate Poisson kernel is odd in `x`. GAPS 8.7, Synopsis 8.7. -/
@[simp]
theorem conjugatePoissonKernel_neg_right (y x : ℝ) :
    conjugatePoissonKernel y (-x) = -conjugatePoissonKernel y x := by
  simp only [conjugatePoissonKernel, neg_sq, neg_div, mul_neg]

/-- The conjugate Poisson kernel is even in `y`. GAPS 8.7, Synopsis 8.7. -/
@[simp]
theorem conjugatePoissonKernel_neg_left (y x : ℝ) :
    conjugatePoissonKernel (-y) x = conjugatePoissonKernel y x := by
  simp only [conjugatePoissonKernel, neg_sq]

/-- At `y = 0` the conjugate Poisson kernel is the Hilbert kernel `1/(πx)`.
GAPS 8.7, Synopsis 8.7. -/
@[simp]
theorem conjugatePoissonKernel_zero_left (x : ℝ) :
    conjugatePoissonKernel 0 x = π⁻¹ * x⁻¹ := by
  rw [conjugatePoissonKernel]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · congr 1
    rw [sq, zero_pow two_ne_zero, add_zero, div_mul_cancel_right₀ hx]

/-- The conjugate Poisson kernel vanishes at `x = 0`. GAPS 8.7, Synopsis 8.7. -/
@[simp]
theorem conjugatePoissonKernel_zero_right (y : ℝ) : conjugatePoissonKernel y 0 = 0 := by
  simp [conjugatePoissonKernel]

/-- The relation `y Q_y(x) = x P_y(x)` between the conjugate Poisson kernel and the Poisson
kernel `P_y = cauchyPDFReal 0 y`. GAPS 8.7, Synopsis 8.7. -/
theorem mul_conjugatePoissonKernel (y : ℝ≥0) (x : ℝ) :
    (y : ℝ) * conjugatePoissonKernel y x = x * ProbabilityTheory.cauchyPDFReal 0 y x := by
  rw [conjugatePoissonKernel, ProbabilityTheory.cauchyPDFReal_def, sub_zero, div_eq_mul_inv]
  ring

/-- Bridge to lean-DLMF: `Real.conjugatePoissonKernelLine x y t = Q_y(t - x)`.
GAPS 8.7, Synopsis 8.7. -/
theorem conjugatePoissonKernel_sub_eq_conjugatePoissonKernelLine (x y t : ℝ) :
    conjugatePoissonKernel y (t - x) = Real.conjugatePoissonKernelLine x y t :=
  rfl

end SFIT.Hilbert
