/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Hilbert.Basic.PrincipalValue
public import DLMF.AlgebraicAnalytic.Transforms.Basic

/-!
# Bridge to the lean-DLMF Hilbert transform

lean-DLMF defines `DLMF.AlgebraicAnalytic.hilbertTruncated f x ε` and
`DLMF.AlgebraicAnalytic.hilbertTransform f x` for `f : ℝ → ℂ` with the DLMF kernel
`1/(π(t - x))` (DLMF 1.14.41), the negative of the synopsis kernel `1/(π(x - t))`. Here the two
are related by a sign: `H^{(ε)} f (x) = -ℋ^{(ε)}_{DLMF} f (x)` for every `ε` and `x`, and
`Hf(x) = -ℋ_{DLMF} f(x)` at every point where the principal value exists. (At other points the
two junk values differ: `0` here, an unspecified `limUnder` value in lean-DLMF.)

## Main results

* `hilbertTruncated_eq_neg_dlmf`, `hasHilbertTransformAt_iff_tendsto_dlmf`,
  `HasHilbertTransformAt.dlmf_hilbertTransform_eq`, `hilbertTransform_eq_neg_dlmf`.

GAPS entry 8.1 (definitions); synopsis 8.1; King, *Hilbert Transforms*, Vol. 1, the sign
discussion on p. 3.
-/

public section

open MeasureTheory Filter Set
open scoped Real Topology

namespace SFIT.Hilbert

/-- The SFIT truncations are the negatives of the lean-DLMF truncations. GAPS 8.1, Synopsis 8.1. -/
theorem hilbertTruncated_eq_neg_dlmf (f : ℝ → ℂ) (ε x : ℝ) :
    hilbertTruncated f ε x = -DLMF.AlgebraicAnalytic.hilbertTruncated f x ε := by
  rw [hilbertTruncated, DLMF.AlgebraicAnalytic.hilbertTruncated_def, Complex.real_smul,
    ← mul_neg, ← integral_neg]
  push_cast
  congr 1
  have hset : {t : ℝ | ε < |t - x|} = {y : ℝ | ε < |x - y|} := by
    ext y; simp only [mem_ofPred_eq, abs_sub_comm]
  rw [hset]
  refine setIntegral_congr_fun (measurableSet_lt measurable_const (by fun_prop)) fun y _ => ?_
  rw [Complex.real_smul, div_eq_inv_mul, ← neg_mul, ← inv_neg, neg_sub]
  push_cast
  ring

/-- The SFIT principal value exists at `x` with value `L` iff the lean-DLMF truncations tend to
`-L`. GAPS 8.1, Synopsis 8.1. -/
theorem hasHilbertTransformAt_iff_tendsto_dlmf {f : ℝ → ℂ} {L : ℂ} {x : ℝ} :
    HasHilbertTransformAt f L x ↔
      Tendsto (DLMF.AlgebraicAnalytic.hilbertTruncated f x) (𝓝[>] 0) (𝓝 (-L)) := by
  simp only [HasHilbertTransformAt, hilbertTruncated_eq_neg_dlmf]
  constructor
  · intro h; simpa using Tendsto.neg h
  · intro h; simpa using Tendsto.neg h

/-- At a point where the SFIT principal value exists with value `L`, the lean-DLMF Hilbert
transform equals `-L`. GAPS 8.1, Synopsis 8.1. -/
theorem HasHilbertTransformAt.dlmf_hilbertTransform_eq {f : ℝ → ℂ} {L : ℂ} {x : ℝ}
    (h : HasHilbertTransformAt f L x) : DLMF.AlgebraicAnalytic.hilbertTransform f x = -L := by
  rw [DLMF.AlgebraicAnalytic.hilbertTransform_def]
  exact (hasHilbertTransformAt_iff_tendsto_dlmf.1 h).limUnder_eq

/-- Where the principal value exists, `Hf(x) = -ℋ_{DLMF} f(x)`. GAPS 8.1, Synopsis 8.1. -/
theorem hilbertTransform_eq_neg_dlmf {f : ℝ → ℂ} {x : ℝ} (h : ∃ L, HasHilbertTransformAt f L x) :
    hilbertTransform f x = -DLMF.AlgebraicAnalytic.hilbertTransform f x := by
  rw [(hasHilbertTransformAt_hilbertTransform h).dlmf_hilbertTransform_eq, neg_neg]

/-- If the lean-DLMF truncations converge at `x`, then the SFIT principal value exists there and
equals `-ℋ_{DLMF} f(x)`. GAPS 8.1, Synopsis 8.1. -/
theorem hasHilbertTransformAt_neg_dlmf {f : ℝ → ℂ} {x : ℝ}
    (h : Tendsto (DLMF.AlgebraicAnalytic.hilbertTruncated f x) (𝓝[>] 0)
      (𝓝 (DLMF.AlgebraicAnalytic.hilbertTransform f x))) :
    HasHilbertTransformAt f (-DLMF.AlgebraicAnalytic.hilbertTransform f x) x :=
  hasHilbertTransformAt_iff_tendsto_dlmf.2 (by rwa [neg_neg])

end SFIT.Hilbert
