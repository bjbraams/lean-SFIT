/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Radon transform: definitions and hyperplane slicing

Let `E` be a finite-dimensional real inner product space with its Lebesgue measure, and `F` a
real normed space. For a unit vector `θ` the hyperplane `θ^⊥ = (ℝ ∙ θ)ᗮ` carries its own
Lebesgue measure; pushed into `E` it is `SFIT.Radon.hyperplaneMeasure θ`. The Radon transform is
`R f (θ, p) = ∫_{θ^⊥} f (p θ + y) dy`, the integral of `f` over the hyperplane
`{x | ⟪x, θ⟫ = p}`.

## Main definitions

* `SFIT.Radon.hyperplaneMeasure θ`: Lebesgue measure on `(ℝ ∙ θ)ᗮ`, pushed into `E`.
* `SFIT.Radon.radonTransform f θ p`, and the extended-valued `radonTransformENNReal`.
* `SFIT.Radon.backprojection g x = ∫_{S^{n-1}} g (θ, ⟪x, θ⟫) dθ` with the surface measure
  `(volume : Measure E).toSphere`.
* `SFIT.Radon.xrayTransform f θ y = ∫ f (y + t θ) dt`.

## Main results

* `integral_hyperplaneMeasure`: integrals against `hyperplaneMeasure θ` are integrals over the
  subtype `(ℝ ∙ θ)ᗮ`.
* `hyperplaneMeasure_neg`: `θ` and `-θ` give the same measure.
* `ae_integrable_slice`, `integrable_radonTransform`, `integral_radonTransform`,
  `integral_norm_radonTransform_le`, `lintegral_eq_lintegral_radonTransformENNReal`: the slicing
  identities `∫ R f (θ, p) dp = ∫ f` for integrable and for nonnegative `f`, from TauCeti's
  `TauCeti.measurePreserving_orthogonalLineEquiv`.
* `norm_smul_add_sq_of_mem_orthogonal`, `norm_smul_add_eq_sqrt_of_mem_orthogonal`,
  `finrank_orthogonal_span_singleton_of_norm_eq_one`: geometry of the slice `p θ + θ^⊥`.

## Junk values

`radonTransform f θ p` is the Bochner integral, hence `0` when the slice is not integrable; for
integrable `f` this happens only for a null set of `p`. For a non-unit `θ` the value is a
rescaled object, and statements assume `‖θ‖ = 1`.

Synopsis 14.1; GAPS entry 14.1. Rubin, (4.1.2)–(4.1.11), pp. 121–124; Helgason, (1)–(2) and
Lemma 2.1, p. 3; Natterer, §II.1, p. 9.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace Real

namespace SFIT.Radon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Lebesgue measure of the hyperplane `(ℝ ∙ θ)ᗮ`, pushed forward into `E` by the inclusion.
Defining it as a measure on `E` avoids dependent subtypes; for `θ = 0` it is Lebesgue measure of
`E` itself. Synopsis 14.1. GAPS 14.1. -/
@[expose]
def hyperplaneMeasure (θ : E) : Measure E :=
  (volume : Measure (ℝ ∙ θ)ᗮ).map Subtype.val

/-- The defining formula of `hyperplaneMeasure`. GAPS and Synopsis 14.1. -/
theorem hyperplaneMeasure_def (θ : E) :
    hyperplaneMeasure θ = (volume : Measure (ℝ ∙ θ)ᗮ).map Subtype.val := rfl

/-- The Radon transform `R f (θ, p) = ∫_{θ^⊥} f (p θ + y) dy`, the integral of `f` over the
hyperplane `{x | ⟪x, θ⟫ = p}` for unit `θ`. It is the junk `0` where the slice is not
integrable. Synopsis 14.1; Rubin, (4.1.2), p. 121. GAPS 14.1. -/
@[expose]
def radonTransform (f : E → F) (θ : E) (p : ℝ) : F :=
  ∫ y, f (p • θ + y) ∂hyperplaneMeasure θ

/-- The defining formula of `radonTransform`. GAPS and Synopsis 14.1. -/
theorem radonTransform_def (f : E → F) (θ : E) (p : ℝ) :
    radonTransform f θ p = ∫ y, f (p • θ + y) ∂hyperplaneMeasure θ := rfl

/-- The extended-valued Radon transform `∫⁻_{θ^⊥} f (p θ + y) dy` of a nonnegative function,
which carries the divergence statements. Synopsis 14.1. GAPS 14.1. -/
@[expose]
def radonTransformENNReal (f : E → ℝ≥0∞) (θ : E) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, f (p • θ + y) ∂hyperplaneMeasure θ

/-- The defining formula of `radonTransformENNReal`. GAPS and Synopsis 14.1. -/
theorem radonTransformENNReal_def (f : E → ℝ≥0∞) (θ : E) (p : ℝ) :
    radonTransformENNReal f θ p = ∫⁻ y, f (p • θ + y) ∂hyperplaneMeasure θ := rfl

/-- The dual Radon transform (backprojection) `R^# g (x) = ∫_{S^{n-1}} g (θ, ⟪x, θ⟫) dθ`, with
the surface measure `(volume : Measure E).toSphere` of total mass `|S^{n-1}|`. Synopsis 14.3;
Natterer, (1.7), p. 13. GAPS 14.3. -/
@[expose]
def backprojection (g : E → ℝ → F) (x : E) : F :=
  ∫ θ : Metric.sphere (0 : E) 1, g θ ⟪x, (θ : E)⟫ ∂(volume : Measure E).toSphere

/-- The defining formula of `backprojection`. GAPS and Synopsis 14.3. -/
theorem backprojection_def (g : E → ℝ → F) (x : E) :
    backprojection g x =
      ∫ θ : Metric.sphere (0 : E) 1, g θ ⟪x, (θ : E)⟫ ∂(volume : Measure E).toSphere := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The X-ray transform `P f (θ, y) = ∫ f (y + t θ) dt`, used for `y ⊥ θ` and unit `θ`.
Synopsis 14.12; Natterer, §II.1, p. 9. GAPS 14.12. -/
@[expose]
def xrayTransform (f : E → F) (θ : E) (y : E) : F :=
  ∫ t : ℝ, f (y + t • θ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The defining formula of `xrayTransform`. GAPS and Synopsis 14.12. -/
theorem xrayTransform_def (f : E → F) (θ : E) (y : E) :
    xrayTransform f θ y = ∫ t : ℝ, f (y + t • θ) := rfl

/-- The inclusion of a subspace of `E` is a measurable embedding. GAPS and Synopsis 14.1. -/
theorem measurableEmbedding_subtypeVal (K : Submodule ℝ E) :
    MeasurableEmbedding (Subtype.val : K → E) :=
  MeasurableEmbedding.subtype_coe K.isClosed_of_finiteDimensional.measurableSet

/-- Integrals against `hyperplaneMeasure θ` are integrals over the subspace `(ℝ ∙ θ)ᗮ`.
GAPS and Synopsis 14.1. -/
theorem integral_hyperplaneMeasure (θ : E) (g : E → F) :
    ∫ y, g y ∂hyperplaneMeasure θ = ∫ y : (ℝ ∙ θ)ᗮ, g y :=
  (measurableEmbedding_subtypeVal _).integral_map _

/-- Lower integrals against `hyperplaneMeasure θ` are lower integrals over `(ℝ ∙ θ)ᗮ`.
GAPS and Synopsis 14.1. -/
theorem lintegral_hyperplaneMeasure (θ : E) (g : E → ℝ≥0∞) :
    ∫⁻ y, g y ∂hyperplaneMeasure θ = ∫⁻ y : (ℝ ∙ θ)ᗮ, g y :=
  (measurableEmbedding_subtypeVal _).lintegral_map _

omit [NormedSpace ℝ F] in
/-- Integrability against `hyperplaneMeasure θ` is integrability on the subspace.
GAPS and Synopsis 14.1. -/
theorem integrable_hyperplaneMeasure_iff (θ : E) {g : E → F} :
    Integrable g (hyperplaneMeasure θ) ↔ Integrable (fun y : (ℝ ∙ θ)ᗮ ↦ g y) :=
  (measurableEmbedding_subtypeVal _).integrable_map_iff

/-- The Radon transform as an integral over the subspace `(ℝ ∙ θ)ᗮ`. GAPS and Synopsis 14.1. -/
theorem radonTransform_eq_integral_subtype (f : E → F) (θ : E) (p : ℝ) :
    radonTransform f θ p = ∫ y : (ℝ ∙ θ)ᗮ, f (p • θ + y) :=
  integral_hyperplaneMeasure θ (fun y ↦ f (p • θ + y))

/-- Equal subspaces give equal pushed-forward Lebesgue measures. GAPS and Synopsis 14.1. -/
theorem map_subtypeVal_volume_congr {K K' : Submodule ℝ E} (h : K = K') :
    (volume : Measure K).map Subtype.val = (volume : Measure K').map Subtype.val := by
  subst h
  rfl

/-- The hyperplanes of `θ` and `-θ` carry the same measure. GAPS and Synopsis 14.1. -/
@[simp]
theorem hyperplaneMeasure_neg (θ : E) : hyperplaneMeasure (-θ) = hyperplaneMeasure θ := by
  rw [hyperplaneMeasure_def, hyperplaneMeasure_def]
  exact map_subtypeVal_volume_congr (by rw [← Set.neg_singleton, Submodule.span_neg])

/-- Symmetry: `R f (-θ, -p) = R f (θ, p)`. Synopsis 14.1; GAPS entry 14.1(ii); Rubin, (4.1.5),
p. 122. -/
theorem radonTransform_neg (f : E → F) (θ : E) (p : ℝ) :
    radonTransform f (-θ) (-p) = radonTransform f θ p := by
  simp only [radonTransform_def, hyperplaneMeasure_neg, neg_smul_neg]

/-- The Radon transform of the zero function. GAPS and Synopsis 14.1. -/
@[simp]
theorem radonTransform_zero (θ : E) (p : ℝ) : radonTransform (0 : E → F) θ p = 0 := by
  simp [radonTransform_def]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For unit `θ` and `y ⊥ θ`, the point `p θ + y` has height `p`. GAPS and Synopsis 14.1. -/
theorem inner_smul_add_of_mem_orthogonal {θ : E} (hθ : ‖θ‖ = 1) (p : ℝ) {y : E}
    (hy : y ∈ (ℝ ∙ θ)ᗮ) : ⟪p • θ + y, θ⟫ = p := by
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hθ,
    (Submodule.mem_orthogonal_singleton_iff_inner_left).mp hy]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- The finite dimension of the hyperplane orthogonal to a unit vector. GAPS and Synopsis 14.11. -/
theorem finrank_orthogonal_span_singleton_of_norm_eq_one {θ : E} (hθ : ‖θ‖ = 1) :
    Module.finrank ℝ (ℝ ∙ θ)ᗮ + 1 = Module.finrank ℝ E := by
  have hθ0 : θ ≠ 0 := by rintro rfl; simp at hθ
  rw [← Submodule.finrank_add_finrank_orthogonal (ℝ ∙ θ), finrank_span_singleton hθ0,
    add_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pythagoras for a point `p θ + y` with `y ⊥ θ` and `‖θ‖ = 1`. GAPS and Synopsis 14.11. -/
theorem norm_smul_add_sq_of_mem_orthogonal {θ : E} (hθ : ‖θ‖ = 1) (p : ℝ) {y : E}
    (hy : y ∈ (ℝ ∙ θ)ᗮ) : ‖p • θ + y‖ ^ 2 = p ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left,
    (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hy, norm_smul, hθ,
    Real.norm_eq_abs, mul_one, sq_abs]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For unit `θ` and `y` orthogonal to `θ`, `‖p θ + y‖ = √(p² + ‖y‖²)`. GAPS and Synopsis 13.11. -/
theorem norm_smul_add_eq_sqrt_of_mem_orthogonal {θ : E} (hθ : ‖θ‖ = 1) (p : ℝ) {y : E}
    (hy : y ∈ (ℝ ∙ θ)ᗮ) :
    ‖p • θ + y‖ = Real.sqrt (p ^ 2 + ‖y‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (p • θ + y)),
    norm_smul_add_sq_of_mem_orthogonal hθ p hy]

/-- Real volume of a Euclidean ball of nonnegative radius, in positive dimension:
`vol(B_R) = R ^ m · (√π) ^ m / Γ(m / 2 + 1)`, with `m` the dimension. GAPS 14.11, Synopsis 14.11. -/
theorem volume_real_ball_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {R : ℝ}
    (hR : 0 ≤ R) :
    (volume : Measure V).real (Metric.ball (0 : V) R) =
      R ^ Module.finrank ℝ V *
        (√π ^ Module.finrank ℝ V /
          Real.Gamma ((Module.finrank ℝ V : ℝ) / 2 + 1)) := by
  have hvol := InnerProductSpace.volume_ball (0 : V) R
  have hnn : 0 ≤ √π ^ Module.finrank ℝ V /
      Real.Gamma ((Module.finrank ℝ V : ℝ) / 2 + 1) := by
    refine div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) ?_
    exact (Real.Gamma_pos_of_pos (by positivity)).le
  rw [Measure.real, hvol, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR,
    ENNReal.toReal_ofReal hnn]

/-- Real volume of the Euclidean unit ball in positive dimension. GAPS 14.11, Synopsis 14.11. -/
theorem volume_real_unitBall {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] :
    (volume : Measure V).real (Metric.ball (0 : V) 1) =
      √π ^ Module.finrank ℝ V / Real.Gamma ((Module.finrank ℝ V : ℝ) / 2 + 1) := by
  rw [volume_real_ball_zero zero_le_one, one_pow, one_mul]

/-- Orthogonal line coordinates, with the longitudinal coordinate first:
`(t, y) ↦ t θ + y` preserves the product of Lebesgue measures. GAPS and Synopsis 14.1. -/
theorem measurePreserving_smul_add {θ : E} (hθ : ‖θ‖ = 1) :
    MeasurePreserving (fun q : ℝ × (ℝ ∙ θ)ᗮ ↦ q.1 • θ + (q.2 : E))
      ((volume : Measure ℝ).prod (volume : Measure (ℝ ∙ θ)ᗮ)) volume := by
  have h := (TauCeti.measurePreserving_orthogonalLineEquiv θ hθ).comp
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (ℝ ∙ θ)ᗮ)))
  convert h using 1
  funext q
  rcases q with ⟨t, y⟩
  simp [add_comm]

omit [FiniteDimensional ℝ E] in
/-- The orthogonal line coordinates `(t, y) ↦ t θ + y` form a measurable embedding.
GAPS and Synopsis 14.1. -/
theorem measurableEmbedding_smul_add {θ : E} (hθ : ‖θ‖ = 1) :
    MeasurableEmbedding (fun q : ℝ × (ℝ ∙ θ)ᗮ ↦ q.1 • θ + (q.2 : E)) := by
  have h := (TauCeti.orthogonalLineEquiv θ hθ).toHomeomorph.measurableEmbedding.comp
    (MeasurableEquiv.prodComm (α := ℝ) (β := (ℝ ∙ θ)ᗮ)).measurableEmbedding
  convert h using 1
  funext q
  rcases q with ⟨t, y⟩
  simp only [Function.comp_apply, ContinuousLinearEquiv.coe_toHomeomorph]
  rw [show MeasurableEquiv.prodComm (t, y) = (y, t) from rfl, TauCeti.orthogonalLineEquiv_apply,
    add_comm]

omit [NormedSpace ℝ F] in
/-- The slice integrand `(t, y) ↦ f (t θ + y)` of an integrable `f` is integrable on
`ℝ × (ℝ ∙ θ)ᗮ`, for unit `θ`. GAPS 14.1(i), Synopsis 14.1. -/
private theorem integrable_comp_smul_add {f : E → F} (hf : Integrable f) {θ : E}
    (hθ : ‖θ‖ = 1) :
    Integrable (fun q : ℝ × (ℝ ∙ θ)ᗮ ↦ f (q.1 • θ + q.2)) ((volume : Measure ℝ).prod volume) :=
  (measurePreserving_smul_add hθ).integrable_comp_of_integrable hf

omit [NormedSpace ℝ F] in
/-- Slicing, integrability of the slices: for `f ∈ L¹(E)` and unit `θ`, the slice
`y ↦ f (p θ + y)` is integrable against `hyperplaneMeasure θ` for almost every `p`. GAPS 14.1(i),
Synopsis 14.1; Rubin, (4.1.3), p. 121; Natterer, p. 16. -/
theorem ae_integrable_slice {f : E → F} (hf : Integrable f) {θ : E} (hθ : ‖θ‖ = 1) :
    ∀ᵐ p : ℝ, Integrable (fun y ↦ f (p • θ + y)) (hyperplaneMeasure θ) := by
  filter_upwards [(integrable_comp_smul_add hf hθ).prod_right_ae] with p hp
  exact (integrable_hyperplaneMeasure_iff θ).mpr hp

/-- Slicing, integrability of the Radon transform: for `f ∈ L¹(E)` and unit `θ`,
`p ↦ R f (θ, p)` is integrable on `ℝ`. GAPS 14.1(i), Synopsis 14.1; Rubin, (4.1.3), p. 121;
Natterer, p. 16. -/
theorem integrable_radonTransform {f : E → F} (hf : Integrable f) {θ : E} (hθ : ‖θ‖ = 1) :
    Integrable (radonTransform f θ) := by
  have h := (integrable_comp_smul_add hf hθ).integral_prod_left
  convert h using 1
  funext p
  exact radonTransform_eq_integral_subtype f θ p

/-- Slicing of integrable functions: `∫_ℝ R f (θ, p) dp = ∫_E f` for `f ∈ L¹(E)` and unit `θ`.
GAPS 14.1(i), Synopsis 14.1; Rubin, (4.1.3), p. 121; Natterer, p. 16. -/
theorem integral_radonTransform {f : E → F} (hf : Integrable f) {θ : E} (hθ : ‖θ‖ = 1) :
    ∫ p, radonTransform f θ p = ∫ x, f x := by
  simp only [radonTransform_eq_integral_subtype]
  rw [← integral_prod _ (integrable_comp_smul_add hf hθ),
    (measurePreserving_smul_add hθ).integral_comp (measurableEmbedding_smul_add hθ)]

/-- Slicing in `L¹` norm: `∫_ℝ ‖R f (θ, p)‖ dp ≤ ∫_E ‖f‖` for unit `θ`. Synopsis 14.1; GAPS
entry 14.1(i); Natterer, p. 16. -/
theorem integral_norm_radonTransform_le {f : E → F} (hf : Integrable f) {θ : E}
    (hθ : ‖θ‖ = 1) :
    ∫ p, ‖radonTransform f θ p‖ ≤ ∫ x, ‖f x‖ := by
  rw [← integral_radonTransform hf.norm hθ]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (integrable_radonTransform hf.norm hθ)
    (Filter.Eventually.of_forall fun p ↦ ?_)
  simp only [radonTransform_def]
  exact norm_integral_le_integral_norm _

/-- Slicing of nonnegative functions: `∫⁻_E f = ∫⁻_ℝ R f (θ, p) dp` for unit `θ` and a.e.
measurable `f`. Synopsis 14.1. GAPS 14.1. -/
theorem lintegral_eq_lintegral_radonTransformENNReal {f : E → ℝ≥0∞} (hf : AEMeasurable f)
    {θ : E} (hθ : ‖θ‖ = 1) :
    ∫⁻ x, f x = ∫⁻ p, radonTransformENNReal f θ p := by
  have hL := measurePreserving_smul_add hθ
  simp only [radonTransformENNReal_def, lintegral_hyperplaneMeasure]
  rw [← hL.lintegral_comp_emb (measurableEmbedding_smul_add hθ)]
  exact lintegral_prod _ (hf.comp_quasiMeasurePreserving hL.quasiMeasurePreserving)

end SFIT.Radon
