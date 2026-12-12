/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Hilbert.Basic
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert
import DLMF.AlgebraicAnalytic.Transforms.Hilbert

/-!
# Almost-everywhere existence and the `L²` theory of the Hilbert transform

For complex-valued `f ∈ Lᵖ(ℝ)`, `1 ≤ p < ∞`, the principal value `Hf(x)` exists for almost
every `x` (synopsis 8.2), and for `f ∈ L²` it agrees almost everywhere with TauCeti's Fourier
multiplier `TauCeti.rieszTransform ℂ 1`, whose symbol is `-i sgn ξ` (synopsis 8.3(a)). Hence
the principal value is an isometry of `L²` and `H(Hf) = -f` almost everywhere.

The proofs import the proved lean-DLMF results `DLMF.AlgebraicAnalytic.ae_tendsto_hilbertTruncated`,
`DLMF.AlgebraicAnalytic.hilbertTransform_ae_eq_neg_rieszTransform` and
`DLMF.AlgebraicAnalytic.integral_norm_hilbertTransform_sq` (module
`DLMF.AlgebraicAnalytic.Transforms.Hilbert`, kernel `1/(π(t - x))`) and pass through the sign
bridge of `SFIT.Hilbert.Basic.Bridge`.

## Main results

* `ae_hasHilbertTransformAt`, `ae_exists_hasHilbertTransformAt_of_real`: a.e. existence on
  `Lᵖ`, `1 ≤ p < ∞` (GAPS entry 8.2).
* `hilbertTransform_ae_eq_rieszTransform`: the bridge to the `L²` multiplier (GAPS entry 8.3(a)).
* `integral_norm_hilbertTransform_sq`, `hilbertTransform_hilbertTransform_ae_of_memLp_two`.
* Admitted: `hilbertTransform_ae_eq_rieszTransform_of_innerProductSpace`, the bridge for
  `L²(ℝ, F)` with `F` a complex Hilbert space.

Sources: Grafakos, *Classical Fourier Analysis*, Theorem 5.1.12, p. 323, and (5.1.12)–(5.1.15),
p. 317; King, *Hilbert Transforms*, Vol. 1, (4.172)–(4.176), p. 170.
-/

public section

open MeasureTheory Filter Set
open scoped Real Topology ENNReal

namespace SFIT.Hilbert

/-- Synopsis 8.2 (first claim): for complex-valued `f ∈ Lᵖ(ℝ)`, `1 ≤ p < ∞`, the principal value
`Hf(x)` exists for almost every `x`. GAPS entry 8.2; Grafakos, Theorem 5.1.12, p. 323, and
Corollary 5.3.6, p. 371. -/
theorem ae_hasHilbertTransformAt {f : ℝ → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hf : MemLp f p) : ∀ᵐ x, HasHilbertTransformAt f (hilbertTransform f x) x := by
  filter_upwards [DLMF.AlgebraicAnalytic.ae_tendsto_hilbertTruncated hp hp' hf] with x hx
  exact hasHilbertTransformAt_hilbertTransform ⟨_, hasHilbertTransformAt_neg_dlmf hx⟩

/-- Synopsis 8.2 (first claim, real-valued form): for real-valued `f ∈ Lᵖ(ℝ)`, `1 ≤ p < ∞`, the
principal value `Hf(x)` exists for almost every `x`. GAPS 8.2, Synopsis 8.2; Grafakos,
Theorem 5.1.12, p. 323. -/
theorem ae_exists_hasHilbertTransformAt_of_real {f : ℝ → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) (hf : MemLp f p) : ∀ᵐ x, ∃ L, HasHilbertTransformAt f L x := by
  filter_upwards [ae_hasHilbertTransformAt hp hp' hf.ofReal] with x hx
  exact ⟨_, hx.re_of_ofReal⟩

/-- For complex-valued `f ∈ Lᵖ`, `1 ≤ p < ∞`, the SFIT and lean-DLMF Hilbert transforms differ
by a sign almost everywhere. GAPS 8.2, Synopsis 8.2. -/
theorem hilbertTransform_ae_eq_neg_dlmf {f : ℝ → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hf : MemLp f p) :
    hilbertTransform f =ᵐ[volume] fun x => -DLMF.AlgebraicAnalytic.hilbertTransform f x := by
  filter_upwards [ae_hasHilbertTransformAt hp hp' hf] with x hx
  exact hilbertTransform_eq_neg_dlmf ⟨_, hx⟩

/-- Synopsis 8.3(a): for complex-valued `f ∈ L²(ℝ)` the principal value `Hf` agrees almost
everywhere with the Fourier multiplier `TauCeti.rieszTransform ℂ 1` (symbol `-i sgn ξ`) applied
to `f`. GAPS entry 8.3; Grafakos, (5.1.12)–(5.1.15), p. 317. -/
theorem hilbertTransform_ae_eq_rieszTransform {f : ℝ → ℂ} (hf : MemLp f 2) :
    hilbertTransform f =ᵐ[volume] ⇑(TauCeti.rieszTransform ℂ (1 : ℝ) (hf.toLp f)) := by
  filter_upwards [hilbertTransform_ae_eq_neg_dlmf one_le_two ENNReal.ofNat_ne_top hf,
    DLMF.AlgebraicAnalytic.hilbertTransform_ae_eq_neg_rieszTransform hf,
    Lp.coeFn_neg (TauCeti.rieszTransform ℂ (1 : ℝ) (hf.toLp f))] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, Pi.neg_apply, neg_neg]

/-- For complex-valued `f ∈ L²`, the principal value `Hf` lies in `L²`. GAPS 8.3, Synopsis 8.3. -/
theorem memLp_hilbertTransform_two {f : ℝ → ℂ} (hf : MemLp f 2) :
    MemLp (hilbertTransform f) 2 :=
  (Lp.memLp _).ae_eq (hilbertTransform_ae_eq_rieszTransform hf).symm

/-- Synopsis 8.3(a): the principal-value Hilbert transform is an isometry of `L²(ℝ)`,
`∫ |Hf|² = ∫ |f|²`. Grafakos, (5.1.13), p. 317. GAPS 8.3. -/
theorem integral_norm_hilbertTransform_sq {f : ℝ → ℂ} (hf : MemLp f 2) :
    ∫ x, ‖hilbertTransform f x‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 := by
  rw [← DLMF.AlgebraicAnalytic.integral_norm_hilbertTransform_sq hf]
  refine integral_congr_ae ?_
  filter_upwards [hilbertTransform_ae_eq_neg_dlmf one_le_two ENNReal.ofNat_ne_top hf] with x hx
  rw [hx, norm_neg]

/-- On the real line the Hilbert transform `R₁` squares to `-I` on `L²`. GAPS 8.3, Synopsis 8.3. -/
theorem rieszTransform_rieszTransform (F : Lp ℂ 2 (volume : Measure ℝ)) :
    TauCeti.rieszTransform ℂ (1 : ℝ) (TauCeti.rieszTransform ℂ (1 : ℝ) F) = -F := by
  have h := TauCeti.sum_rieszTransform_compL_rieszTransform (F := ℂ)
    (OrthonormalBasis.singleton (Fin 1) ℝ)
  simp only [OrthonormalBasis.singleton_apply, Finset.univ_unique, Finset.sum_singleton] at h
  simpa using congrArg (fun T => T F) h

/-- Synopsis 8.3(a): for complex-valued `f ∈ L²`, `H(Hf) = -f` almost everywhere.
Grafakos, (5.1.15), p. 317; King, *Hilbert Transforms*, Vol. 1, (4.18), p. 148. GAPS 8.3. -/
theorem hilbertTransform_hilbertTransform_ae_of_memLp_two {f : ℝ → ℂ} (hf : MemLp f 2) :
    hilbertTransform (hilbertTransform f) =ᵐ[volume] -f := by
  have hH := memLp_hilbertTransform_two hf
  have he : hH.toLp (hilbertTransform f) = TauCeti.rieszTransform ℂ (1 : ℝ) (hf.toLp f) := by
    rw [← Lp.toLp_coeFn (TauCeti.rieszTransform ℂ (1 : ℝ) (hf.toLp f)) (Lp.memLp _)]
    exact MemLp.toLp_congr _ _ (hilbertTransform_ae_eq_rieszTransform hf)
  filter_upwards [hilbertTransform_ae_eq_rieszTransform hH, hf.coeFn_toLp,
    Lp.coeFn_neg (hf.toLp f)] with x h₁ h₂ h₃
  rw [h₁, he, rieszTransform_rieszTransform, h₃, Pi.neg_apply, h₂, Pi.neg_apply]

/-- Synopsis 8.3(a) for Hilbert-space-valued data: for `f ∈ L²(ℝ, F)`, `F` a complex Hilbert
space, the principal value `Hf` agrees almost everywhere with `TauCeti.rieszTransform F 1`
applied to `f`. GAPS entry 8.3; Grafakos, (5.1.12)–(5.1.15), p. 317. -/
theorem hilbertTransform_ae_eq_rieszTransform_of_innerProductSpace {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {f : ℝ → F}
    (hf : MemLp f 2) :
    hilbertTransform f =ᵐ[volume] ⇑(TauCeti.rieszTransform F (1 : ℝ) (hf.toLp f)) := by
  -- BLOCKED: countable orthonormal coefficients of `hilbertTruncated f ε` are the scalar
  -- truncations, and each converges a.e. to the matching coefficient of `rieszTransform`.
  -- Passing the sum through `ε → 0+` needs a summable dominant for those scalar maximal
  -- functions. That bound is the admitted `exists_eLpNorm_maximalHilbertTransform_le`.
  -- TauCeti has no principal-value formula for `rieszTransform` on a general Hilbert space
  -- (`ae_rieszTransform_eq_integral` applies only off a compact support).
  sorry

end SFIT.Hilbert
