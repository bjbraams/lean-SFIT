/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Radon.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.RingTheory.MvPolynomial.Harmonic
public import Mathlib.Analysis.InnerProductSpace.TwoDim

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The X-ray transform and the Funk transform

* `integrable_xrayTransform`, `integral_norm_xrayTransform_le`: `P f (θ, ·)` is integrable on
  `θ^⊥` with `∫_{θ^⊥} ‖P f (θ, y)‖ dy ≤ ‖f‖₁` (GAPS entry 14.12).
* `fourier_xrayTransform`: the projection-slice theorem for the X-ray transform (14.12).
* `xrayBackprojection_xrayTransform`: `P^# P f = 2 ‖x‖^{1-n} * f` on `𝓢(E)` (14.12), admitted.
* `xrayTransform_eq_radonTransform_of_orthonormal`, `xrayTransform_eq_radonTransform`: in a
  (oriented) plane, lines are hyperplanes (14.12).
* `funkTransform_harmonic`: the Funk transform on spherical harmonics (GAPS entry 14.13),
  admitted; it uses TauCeti's `MvPolynomial.harmonicSubmodule`.

Entry 14.14 (the singular value decomposition on the ball) is deferred: it needs the families
`η_ν`, `ζ_ν` of the synopsis, built from Jacobi, Gegenbauer and spherical-harmonic bases, which
have no definitions here.

Synopsis 14.12–14.14; GAPS entries 14.12 and 14.13. Natterer, §II.1, (1.2), Theorem 1.1 and
Theorem 1.5, pp. 9–15; Rubin, §6.1, Theorem 6.6, p. 282, and (6.1.6), p. 280.
-/

public noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace FourierTransform SchwartzMap

namespace SFIT.Radon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The X-ray transform on `θ^⊥` as a line integral `y ↦ ∫ f (t θ + y) dt`. GAPS 14.12,
Synopsis 14.12. -/
private theorem xrayTransform_eq_integral_smul_add (f : E → F) (θ : E) :
    (fun y : (ℝ ∙ θ)ᗮ ↦ xrayTransform f θ y) = fun y : (ℝ ∙ θ)ᗮ ↦ ∫ t : ℝ, f (t • θ + y) := by
  funext y
  rw [xrayTransform_def]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  exact congr_arg f (add_comm (y : E) (t • θ))

/-- Integrability of the X-ray transform: for `f ∈ L¹(E)` and unit `θ`, `P f (θ, ·)` is
integrable on `θ^⊥`. GAPS 14.12, Synopsis 14.12; Natterer, §II.1, p. 10. -/
theorem integrable_xrayTransform {f : E → F} (hf : Integrable f) {θ : E} (hθ : ‖θ‖ = 1) :
    Integrable (fun y : (ℝ ∙ θ)ᗮ ↦ xrayTransform f θ y) := by
  rw [xrayTransform_eq_integral_smul_add]
  exact ((measurePreserving_smul_add hθ).integrable_comp_of_integrable hf).integral_prod_right

/-- The `L¹` bound of the X-ray transform: for `f ∈ L¹(E)` and unit `θ`,
`∫_{θ^⊥} ‖P f (θ, y)‖ dy ≤ ‖f‖₁`. GAPS 14.12, Synopsis 14.12; Natterer, §II.1, p. 10. -/
theorem integral_norm_xrayTransform_le {f : E → F} (hf : Integrable f) {θ : E}
    (hθ : ‖θ‖ = 1) :
    ∫ y : (ℝ ∙ θ)ᗮ, ‖xrayTransform f θ y‖ ≤ ∫ x, ‖f x‖ := by
  have hL := measurePreserving_smul_add hθ
  have hN : Integrable (fun q : ℝ × (ℝ ∙ θ)ᗮ ↦ ‖f (q.1 • θ + q.2)‖)
      ((volume : Measure ℝ).prod volume) :=
    hL.integrable_comp_of_integrable hf.norm
  have hint : ∫ y : (ℝ ∙ θ)ᗮ, ∫ t : ℝ, ‖f (t • θ + y)‖ = ∫ x, ‖f x‖ := by
    rw [← integral_prod_symm _ hN]
    exact hL.integral_comp (measurableEmbedding_smul_add hθ) (fun x ↦ ‖f x‖)
  rw [← hint]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hN.integral_prod_right
    (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [congr_fun (xrayTransform_eq_integral_smul_add f θ) y]
  exact norm_integral_le_integral_norm _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Along a line in the direction `θ`, the Fourier character of a frequency in `θ^⊥` is constant.
Synopsis 14.12; GAPS entry 14.12. -/
private lemma fourierChar_inner_add_smul_mem_orthogonal {θ : E} (η : (ℝ ∙ θ)ᗮ)
    (y : (ℝ ∙ θ)ᗮ) (t : ℝ) :
    𝐞 (-⟪t • θ + (y : E), (η : E)⟫) = 𝐞 (-⟪y, η⟫) := by
  have horth : ⟪θ, (η : E)⟫ = 0 :=
    (Submodule.mem_orthogonal_singleton_iff_inner_right).mp η.property
  congr 1
  rw [inner_add_left, real_inner_smul_left, horth, mul_zero, zero_add, ← Submodule.coe_inner]

/-- The projection-slice theorem for the X-ray transform: for `f ∈ L¹(E)`, unit `θ` and
`η ∈ θ^⊥`, the Fourier transform of `y ↦ P f (θ, y)` on `θ^⊥` at `η` is `𝓕 f (η)`.
Synopsis 14.12; GAPS entry 14.12; Natterer, Theorem 1.1, p. 11. -/
theorem fourier_xrayTransform {f : E → F} (hf : Integrable f) {θ : E}
    (hθ : ‖θ‖ = 1) (η : (ℝ ∙ θ)ᗮ) :
    𝓕 (fun y : (ℝ ∙ θ)ᗮ ↦ xrayTransform f θ y) η = 𝓕 f (η : E) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  set g : E → F := fun x ↦ 𝐞 (-⟪x, (η : E)⟫) • f x
  have hg : Integrable g := (Real.fourierIntegral_convergent_iff (η : E)).mpr hf
  have hL := measurePreserving_smul_add hθ
  have hpull : Integrable (fun q : ℝ × (ℝ ∙ θ)ᗮ ↦ g (q.1 • θ + q.2))
      ((volume : Measure ℝ).prod volume) :=
    hL.integrable_comp_of_integrable hg
  have hFub : ∫ y : (ℝ ∙ θ)ᗮ, ∫ t : ℝ, g (t • θ + y) = ∫ x, g x := by
    rw [← integral_prod_symm _ hpull]
    exact hL.integral_comp (measurableEmbedding_smul_add hθ) g
  have hpoint (y : (ℝ ∙ θ)ᗮ) :
      𝐞 (-⟪y, η⟫) • xrayTransform f θ y = ∫ t : ℝ, g (t • θ + (y : E)) := by
    rw [xrayTransform_def, Circle.smul_def, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    have hpt : (𝐞 (-⟪y, η⟫) : ℂ) • f ((y : E) + t • θ) = g (t • θ + (y : E)) := by
      have htg : g (t • θ + (y : E)) =
          𝐞 (-⟪t • θ + (y : E), (η : E)⟫) • f (t • θ + (y : E)) := rfl
      rw [htg, fourierChar_inner_add_smul_mem_orthogonal η y t, add_comm (t • θ) (y : E),
        ← Circle.smul_def]
    exact hpt
  have hfun : (fun y : (ℝ ∙ θ)ᗮ ↦ 𝐞 (-⟪y, η⟫) • xrayTransform f θ y) =
      fun y : (ℝ ∙ θ)ᗮ ↦ ∫ t : ℝ, g (t • θ + y) := by
    funext y
    exact hpoint y
  rw [hfun]
  exact hFub

/-- The X-ray backprojection of the X-ray transform: for `n ≥ 2`, `f ∈ 𝓢(E, ℂ)` and every `x`,
`P^# P f (x) = 2 ∫ ‖x - y‖^{1-n} f (y) dy`. Synopsis 14.12; GAPS entry 14.12; Natterer,
Theorem 1.5, p. 15. -/
theorem xrayBackprojection_xrayTransform (hn : 2 ≤ Module.finrank ℝ E) (f : 𝓢(E, ℂ)) (x : E) :
    xrayBackprojection (fun θ y ↦ xrayTransform f θ y) x =
      2 * ∫ y, ((‖x - y‖ ^ (1 - (Module.finrank ℝ E : ℝ)) : ℝ) : ℂ) * f y := by
  sorry

omit [MeasurableSpace E] [BorelSpace E] in
/-- In a plane, a vector orthogonal to one member of an orthonormal pair is the corresponding
multiple of the other. GAPS 14.12, Synopsis 14.12. -/
private lemma eq_inner_smul_of_orthonormal_plane (hE : Module.finrank ℝ E = 2) {θ n y : E}
    (hθ : ‖θ‖ = 1) (hn : ‖n‖ = 1) (horth : ⟪θ, n⟫ = 0) (hy : ⟪y, θ⟫ = 0) :
    y = ⟪y, n⟫ • n := by
  have hon : Orthonormal ℝ ![θ, n] := by
    rw [orthonormal_iff_ite]
    intro i j
    match i, j with
    | 0, 0 => simp [hθ]
    | 0, 1 => simpa using horth
    | 1, 0 => simpa [real_inner_comm] using horth
    | 1, 1 => simp [hn]
  have hsp : Submodule.span ℝ (Set.range ![θ, n]) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin, hE]
  have hb := (OrthonormalBasis.mk hon (le_of_eq hsp.symm)).sum_repr' y
  have h0 : ![θ, n] 0 = θ := by rw [Matrix.cons_val_zero]
  have h1 : ![θ, n] 1 = n := by rw [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [Fin.sum_univ_two, OrthonormalBasis.coe_mk, h0, h1, real_inner_comm y θ, hy, zero_smul,
    zero_add, real_inner_comm y n] at hb
  exact hb.symm

/-- Arc-length parametrization of a line in the plane: if `θ` and `n` are orthonormal, integrating
along `t ↦ p n + t θ` agrees with Lebesgue measure on the hyperplane orthogonal to `n`.
GAPS 14.12, Synopsis 14.12. -/
private lemma integral_line_eq_integral_orthogonal (hE : Module.finrank ℝ E = 2) {f : E → F}
    {θ n : E} (hθ : ‖θ‖ = 1) (hn : ‖n‖ = 1) (horth : ⟪θ, n⟫ = 0) (p : ℝ) :
    ∫ t : ℝ, f (p • n + t • θ) = ∫ z : (ℝ ∙ n)ᗮ, f (p • n + z) := by
  have hmem : θ ∈ (ℝ ∙ n)ᗮ :=
    (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr
      ((real_inner_comm θ n).symm ▸ horth)
  have hn0 : n ≠ 0 := by
    rw [← norm_ne_zero_iff, hn]
    exact one_ne_zero
  have hrank : Module.finrank ℝ (ℝ ∙ n)ᗮ = 1 :=
    Submodule.finrank_add_finrank_orthogonal' <| by
      rw [finrank_span_singleton hn0, hE]
  let u : (ℝ ∙ n)ᗮ := ⟨θ, hmem⟩
  have hu : ‖u‖ = 1 := hθ
  have hu0 : u ≠ 0 := by
    rw [← norm_ne_zero_iff, hu]
    exact one_ne_zero
  have hnorm : ‖u‖ₑ = 1 := by rw [← ofReal_norm, hu, ENNReal.ofReal_one]
  have hvol : (volume : Measure (ℝ ∙ n)ᗮ) =
      (volume : Measure ℝ).map (fun t : ℝ ↦ t • u) := by
    rw [volume_eq_of_finrank_eq_one hrank hu0, hnorm, one_smul]
  rw [hvol, (isClosedEmbedding_smul_left hu0).integral_map
    (fun z : (ℝ ∙ n)ᗮ ↦ f (p • n + (z : E)))]
  rfl

/-- In the plane the X-ray and Radon transforms agree: if `finrank ℝ E = 2`, `θ` and `n` are
orthonormal and `y ⊥ θ`, then `P f (θ, y) = R f (n, ⟪y, n⟫)`. GAPS 14.12, Synopsis 14.12;
Natterer, §II.1, p. 10. -/
theorem xrayTransform_eq_radonTransform_of_orthonormal (hE : Module.finrank ℝ E = 2)
    (f : E → F) {θ n : E} (hθ : ‖θ‖ = 1) (hn : ‖n‖ = 1) (horth : ⟪θ, n⟫ = 0) {y : E}
    (hy : ⟪y, θ⟫ = 0) :
    xrayTransform f θ y = radonTransform f n ⟪y, n⟫ := by
  have hyeq : y = ⟪y, n⟫ • n := eq_inner_smul_of_orthonormal_plane hE hθ hn horth hy
  rw [xrayTransform_def, radonTransform_eq_integral_subtype]
  nth_rw 1 [hyeq]
  exact integral_line_eq_integral_orthogonal hE hθ hn horth ⟪y, n⟫

/-- In an oriented plane the X-ray and Radon transforms agree: for unit `θ`, its rotation
`J θ` by a right angle, and `y ⊥ θ`, `P f (θ, y) = R f (J θ, ⟪y, J θ⟫)`. GAPS 14.12,
Synopsis 14.12; Natterer, §II.1, p. 10. -/
theorem xrayTransform_eq_radonTransform [Fact (Module.finrank ℝ E = 2)]
    (o : Orientation ℝ E (Fin 2)) (f : E → F) {θ : E} (hθ : ‖θ‖ = 1) {y : E}
    (hy : ⟪y, θ⟫ = 0) :
    xrayTransform f θ y =
      radonTransform f (o.rightAngleRotation θ) ⟪y, o.rightAngleRotation θ⟫ := by
  refine xrayTransform_eq_radonTransform_of_orthonormal Fact.out f hθ ?_ ?_ hy
  · rw [LinearIsometryEquiv.norm_map, hθ]
  · rw [real_inner_comm]
    exact o.inner_rightAngleRotation_self θ

/-- The Funk transform on spherical harmonics: for `n ≥ 3`, a harmonic homogeneous polynomial
`P` of degree `m` in the coordinates of an orthonormal basis `b`, and unit `θ`,
`𝓕 (P|_{S^{n-1}}) (θ) = f_m P (θ)` with `f_m = 0` for odd `m` and
`f_m = (-1)^{m/2} Γ((n-1)/2) Γ((m+1)/2) / (√π Γ((m+n-1)/2))` for even `m`. Synopsis 14.13; GAPS
entry 14.13; Rubin, Theorem 6.6, p. 282. -/
theorem funkTransform_harmonic (hn : 3 ≤ Module.finrank ℝ E) {m : ℕ}
    {P : MvPolynomial (Fin (Module.finrank ℝ E)) ℝ}
    (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin (Module.finrank ℝ E)) ℝ m)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) {θ : E} (hθ : ‖θ‖ = 1) :
    funkTransform (fun x ↦ (MvPolynomial.eval (b.repr x) P : ℂ)) θ =
      (if Even m then (-1) ^ (m / 2) * Complex.Gamma (((Module.finrank ℝ E : ℂ) - 1) / 2) *
          Complex.Gamma (((m : ℂ) + 1) / 2) /
          ((Real.sqrt Real.pi : ℂ) * Complex.Gamma (((m : ℂ) + Module.finrank ℝ E - 1) / 2))
        else 0) * (MvPolynomial.eval (b.repr θ) P : ℂ) := by
  sorry

end SFIT.Radon
