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

/-!
# The Radon transform: definitions and hyperplane slicing

Let `E` be a finite-dimensional real inner product space with its Lebesgue measure, and `F` a
complex normed space. For a unit vector `θ` the hyperplane `θ^⊥ = (ℝ ∙ θ)ᗮ` carries its own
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
* `integral_eq_integral_radonTransform`, `lintegral_eq_lintegral_radonTransformENNReal`: the
  slicing identities `∫ f = ∫ R f (θ, p) dp` for integrable and for nonnegative `f`, from
  TauCeti's `TauCeti.measurePreserving_orthogonalLineEquiv`.

## Junk values

`radonTransform f θ p` is the Bochner integral, hence `0` when the slice is not integrable; for
integrable `f` this happens only for a null set of `p`. For a non-unit `θ` the value is a
rescaled object, and statements assume `‖θ‖ = 1`.

Synopsis 14.1; GAPS entry 14.1. Rubin, (4.1.2)–(4.1.11), pp. 121–124; Helgason, (1)–(2) and
Lemma 2.1, p. 3; Natterer, §II.1, p. 9.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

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

/-- Slicing of integrable functions, `∫_E f = ∫_ℝ R f (θ, p) dp` for unit `θ`, together with
almost-everywhere integrability of the slices and integrability of `p ↦ R f (θ, p)`.
Synopsis 14.1; GAPS entry 14.1(i); Rubin, (4.1.3), p. 121; Natterer, p. 16. -/
theorem integrable_radonTransform_and_integral_eq {f : E → F} (hf : Integrable f) {θ : E}
    (hθ : ‖θ‖ = 1) :
    (∀ᵐ p : ℝ, Integrable (fun y ↦ f (p • θ + y)) (hyperplaneMeasure θ)) ∧
      Integrable (radonTransform f θ) ∧ ∫ p, radonTransform f θ p = ∫ x, f x := by
  have hL := measurePreserving_smul_add hθ
  have hg : Integrable (fun q : ℝ × (ℝ ∙ θ)ᗮ ↦ f (q.1 • θ + q.2))
      ((volume : Measure ℝ).prod volume) := hL.integrable_comp_of_integrable hf
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hg.prod_right_ae] with p hp
    exact (integrable_hyperplaneMeasure_iff θ).mpr hp
  · have h := hg.integral_prod_left
    simp only at h
    convert h using 1
    funext p
    exact radonTransform_eq_integral_subtype f θ p
  · simp only [radonTransform_eq_integral_subtype]
    rw [← integral_prod _ hg, hL.integral_comp (measurableEmbedding_smul_add hθ)]

/-- Slicing in `L¹` norm: `∫_ℝ ‖R f (θ, p)‖ dp ≤ ∫_E ‖f‖` for unit `θ`. Synopsis 14.1; GAPS
entry 14.1(i); Natterer, p. 16. -/
theorem integral_norm_radonTransform_le {f : E → F} (hf : Integrable f) {θ : E}
    (hθ : ‖θ‖ = 1) :
    ∫ p, ‖radonTransform f θ p‖ ≤ ∫ x, ‖f x‖ := by
  have h := (integrable_radonTransform_and_integral_eq hf.norm hθ).2.2
  rw [← h]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (integrable_radonTransform_and_integral_eq hf.norm hθ).2.1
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
