/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# The Fourier transform as a map `L¹ → C₀`

For `f ∈ L¹(V; E)` on a finite-dimensional real inner product space `V`, Mathlib's Fourier
transform `𝓕 f (w) = ∫ e^{-2πi⟪v, w⟫} f(v) dv` (the normalization of the synopsis) is a bounded
continuous function (`Real.Lp.fourierTransformCLM`) which tends to `0` at infinity by the
Riemann–Lebesgue lemma (`tendsto_integral_exp_inner_smul_cocompact`). This file packages the
transform as a continuous `ℂ`-linear map `L¹(V; E) → C₀(V; E)` of norm at most one and proves
that `𝓕 f` is uniformly continuous.

Synopsis items 1.1 and 1.2; `GAPS.md` entry 1.2. Grafakos, *Classical Fourier Analysis*,
Proposition 2.2.11 (1)–(5), pp. 109–110, and Proposition 2.2.17, p. 114; Serov,
Theorem 17.4, p. 144.

## Main definitions and results

* `SFIT.Fourier.fourierL1ToC0`: the Fourier transform `L¹(V; E) →L[ℂ] C₀(V; E)`.
* `SFIT.Fourier.fourierL1ToC0_apply`: it is the Fourier integral of a representative.
* `SFIT.Fourier.toBCF_fourierL1ToC0`: the bridge to `Real.Lp.fourierTransformCLM`.
* `SFIT.Fourier.norm_fourierL1ToC0_le`: its operator norm is at most one.
* `SFIT.Fourier.uniformContinuous_fourier`: `𝓕 f` is uniformly continuous for integrable `f`.

The bound `‖𝓕 f‖_∞ ≤ ‖f‖₁` is Mathlib's `Real.norm_fourier_le_integral_norm`, continuity is
`MeasureTheory.Integrable.continuous_fourier`, and the Riemann–Lebesgue lemma is
`tendsto_integral_exp_inner_smul_cocompact`.
-/

public noncomputable section

open MeasureTheory Filter Topology
open scoped FourierTransform ZeroAtInfty BoundedContinuousFunction

namespace SFIT.Fourier

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Fourier transform of an `L¹` class as a function vanishing at infinity: the bounded
continuous function `Real.Lp.fourierTransform f` together with the Riemann–Lebesgue lemma.
GAPS and Synopsis 1.2. -/
@[expose]
def fourierL1ToC0Fun (f : Lp E 1 (volume : Measure V)) : C₀(V, E) where
  toFun := 𝓕 (f : V → E)
  continuous_toFun := (Real.Lp.fourierTransform f).continuous
  zero_at_infty' := tendsto_integral_exp_inner_smul_cocompact (f : V → E)

variable (V E) in
/-- **The Fourier transform `L¹(V; E) → C₀(V; E)`** (Synopsis 1.2; `GAPS.md` entry 1.2).
For an `L¹` class `f`, `fourierL1ToC0 V E f` is the continuous function vanishing at infinity
`w ↦ ∫ e^{-2πi⟪v, w⟫} f(v) dv`, computed from any representative. It is the codomain
restriction of Mathlib's `Real.Lp.fourierTransformCLM` along `ZeroAtInftyContinuousMap.toBCF`
and is total (no junk value). Grafakos, *Classical Fourier Analysis*, Proposition 2.2.17,
p. 114. -/
@[expose]
def fourierL1ToC0 : Lp E 1 (volume : Measure V) →L[ℂ] C₀(V, E) :=
  LinearMap.mkContinuous
    { toFun := fourierL1ToC0Fun
      map_add' f g := ZeroAtInftyContinuousMap.toBCF_injective _ _ <| by
        ext w
        exact congrArg (fun F : V →ᵇ E => F w) ((Real.Lp.fourierTransformCLM V E).map_add f g)
      map_smul' c f := ZeroAtInftyContinuousMap.toBCF_injective _ _ <| by
        ext w
        exact congrArg (fun F : V →ᵇ E => F w)
          ((Real.Lp.fourierTransformCLM V E).map_smul c f) }
    1 fun f => by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact (Real.Lp.fourierTransformCLM V E).le_of_opNorm_le
        ((Real.Lp.fourierTransformCLM V E).opNorm_le_bound zero_le_one fun g => by
          rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg _)]
          intro w
          rw [Real.Lp.fourierTransformCLM_apply, Real.Lp.fourierTransform_apply]
          refine (Real.norm_fourier_le_integral_norm _ _).trans ?_
          exact (L1.norm_eq_integral_norm g).symm.le) f

/-- The value of `fourierL1ToC0` at `w` is the Fourier integral of a representative.
GAPS and Synopsis 1.2. -/
@[simp]
theorem fourierL1ToC0_apply (f : Lp E 1 (volume : Measure V)) (w : V) :
    fourierL1ToC0 V E f w = 𝓕 (f : V → E) w :=
  rfl

/-- The coercion of `fourierL1ToC0 V E f` to a function is the Fourier integral of `f`.
GAPS and Synopsis 1.2. -/
theorem coe_fourierL1ToC0 (f : Lp E 1 (volume : Measure V)) :
    (fourierL1ToC0 V E f : V → E) = 𝓕 (f : V → E) :=
  rfl

/-- On the `L¹` class of an integrable function `f`, `fourierL1ToC0` is `𝓕 f`.
GAPS and Synopsis 1.2. -/
theorem coe_fourierL1ToC0_toLp {f : V → E} (hf : MemLp f 1) :
    (fourierL1ToC0 V E (hf.toLp f) : V → E) = 𝓕 f := by
  ext w
  exact Real.fourier_congr_ae hf.coeFn_toLp w

/-- Bridge to Mathlib: as a bounded continuous function, `fourierL1ToC0 V E f` is
`Real.Lp.fourierTransformCLM V E f`. GAPS and Synopsis 1.2. -/
theorem toBCF_fourierL1ToC0 (f : Lp E 1 (volume : Measure V)) :
    (fourierL1ToC0 V E f).toBCF = Real.Lp.fourierTransformCLM V E f :=
  rfl

/-- The pointwise bound `‖𝓕 f (w)‖ ≤ ‖f‖₁` for an `L¹` class. GAPS and Synopsis 1.2. -/
theorem norm_fourierL1ToC0_apply_apply_le (f : Lp E 1 (volume : Measure V)) (w : V) :
    ‖fourierL1ToC0 V E f w‖ ≤ ‖f‖ := by
  rw [fourierL1ToC0_apply, L1.norm_eq_integral_norm]
  exact Real.norm_fourier_le_integral_norm _ _

/-- `‖𝓕 f‖_{C₀} ≤ ‖f‖₁` (Synopsis 1.2). GAPS 1.2. -/
theorem norm_fourierL1ToC0_apply_le (f : Lp E 1 (volume : Measure V)) :
    ‖fourierL1ToC0 V E f‖ ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
    BoundedContinuousFunction.norm_le (norm_nonneg _)]
  exact norm_fourierL1ToC0_apply_apply_le f

/-- **The Fourier transform `L¹ → C₀` has norm at most one** (Synopsis 1.2; `GAPS.md`
entry 1.2). Grafakos, *Classical Fourier Analysis*, Proposition 2.2.17, p. 114. -/
theorem norm_fourierL1ToC0_le : ‖fourierL1ToC0 V E‖ ≤ 1 :=
  (fourierL1ToC0 V E).opNorm_le_bound zero_le_one fun f => by
    rw [one_mul]
    exact norm_fourierL1ToC0_apply_le f

/-- **Uniform continuity of the Fourier transform** (Synopsis 1.1; `GAPS.md` entry 1.2). For
integrable `f : V → E`, the Fourier transform `𝓕 f` is uniformly continuous: it is a continuous
function vanishing at infinity. Grafakos, *Classical Fourier Analysis*, Proposition 2.2.11 (4),
p. 109, extended to `L¹` on p. 113. -/
theorem uniformContinuous_fourier {f : V → E} (hf : Integrable f) :
    UniformContinuous (𝓕 f) := by
  rw [← coe_fourierL1ToC0_toLp (memLp_one_iff_integrable.2 hf)]
  exact ZeroAtInftyContinuousMap.uniformContinuous _

end SFIT.Fourier
