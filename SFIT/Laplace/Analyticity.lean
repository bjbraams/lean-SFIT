/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Laplace.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex

/-!
# Analyticity of the Laplace transform and Landau's theorem

The Laplace transform is holomorphic on its half-plane of convergence, with derivatives
`(𝓛 f)^{(n)} = 𝓛 [(-t)^n f]`; it is entire when `f` vanishes near `∞`. For nonnegative `f` the
abscissa of convergence is a singularity (Landau). The example `e^t sin e^t`, which shows that
positivity is needed, is in `SFIT.Laplace.ExpSinExp`. GAPS 4.4 and 4.5, Synopsis 4.4 and 4.5;
Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*, Theorem
6.1, p. 26, and Theorem 6.2, p. 28; ABHN, Theorem 1.5.1, p. 32, Theorem 1.5.3, p. 34, and
Corollary 2.7.2, p. 90.

## Main results

* `SFIT.Laplace.differentiableOn_laplace`: holomorphy on the half-plane of convergence.
* `SFIT.Laplace.differentiableOn_integral_cexp_smul_of_laplaceIntegrable`: holomorphy of the
  Bochner Laplace integral on `re s > 0` under absolute convergence there.
* `SFIT.Laplace.eqOn_rightHalfPlane_of_ofReal_pos_eq`: functions holomorphic on `re s > 0` that
  agree on the positive real axis agree on `re s > 0`; the accumulation argument follows
  TauCeti's `AnalyticOnNhd.eqOn_slitPlane_of_ofReal_pos_eq`.
* `SFIT.Laplace.laplaceConvergent_of_ae_eq_zero`,
  `SFIT.Laplace.differentiable_laplace_of_ae_eq_zero`: for `f` vanishing near `∞` the Laplace
  integral converges everywhere and the transform is entire.
* Admitted: `SFIT.Laplace.LaplaceConvergent.hasLaplace_pow_smul` (derivatives) and
  `SFIT.Laplace.not_exists_differentiableOn_ball_abscissaOfConv` (Landau).
-/

public noncomputable section

open MeasureTheory Filter Set Topology Complex

namespace SFIT.Laplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- The Laplace integral `z ↦ ∫₀^∞ e^{-zt} φ(t) dt` of a bounded a.e. strongly measurable `φ` is
holomorphic on `re z > 0` (differentiation under the integral sign). GAPS 4.4, Synopsis 4.4. -/
theorem differentiableOn_integral_cexp_smul_of_bound {φ : ℝ → E} {C : ℝ}
    (hφm : AEStronglyMeasurable φ (volume.restrict (Ioi 0))) (hφ : ∀ t, 0 < t → ‖φ t‖ ≤ C) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∫ t : ℝ in Ioi 0, cexp (-(z * t)) • φ t) {z | 0 < z.re} := by
  intro z₀ hz₀
  have hz₀' : 0 < z₀.re := hz₀
  set ε := z₀.re / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hball : ∀ z ∈ Metric.ball z₀ ε, ε < z.re := by
    intro z hz
    have h1 := (abs_re_le_norm (z - z₀)).trans_lt (mem_ball_iff_norm.1 hz)
    rw [sub_re] at h1
    linarith [neg_abs_le (z.re - z₀.re)]
  have hbd : IntegrableOn (fun t : ℝ ↦ C * (t * Real.exp (-(ε * t)))) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (by norm_num) one_pos hε0
    refine IntegrableOn.congr_fun (h.const_mul C) (fun t _ ↦ ?_) measurableSet_Ioi
    simp [Real.rpow_one, neg_mul]
  have hmeas : ∀ z : ℂ, AEStronglyMeasurable (fun t : ℝ ↦ cexp (-(z * t)) • φ t)
      (volume.restrict (Ioi 0)) := fun z ↦ (aestronglyMeasurable_cexp_smul_iff z).2 hφm
  have hint : IntegrableOn (fun t : ℝ ↦ cexp (-(z₀ * t)) • φ t) (Ioi 0) := by
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hz₀').const_mul C) (hmeas z₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [norm_smul, norm_cexp_neg_mul, mul_comm C, neg_mul]
    exact mul_le_mul_of_nonneg_left (hφ t ht) (Real.exp_pos _).le
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z : ℂ ↦ fun t : ℝ ↦ cexp (-(z * t)) • φ t)
    (F' := fun z : ℂ ↦ fun t : ℝ ↦ (-(t : ℂ) * cexp (-(z * t))) • φ t)
    (bound := fun t : ℝ ↦ C * (t * Real.exp (-(ε * t))))
    (Metric.ball_mem_nhds z₀ hε0) (Eventually.of_forall hmeas) hint
    ((Continuous.aestronglyMeasurable (by fun_prop)).smul hφm) ?_ hbd ?_
  · exact hd.2.differentiableAt.differentiableWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) z hz
    rw [norm_smul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.le,
      norm_cexp_neg_mul]
    have h1 : Real.exp (-(z.re * t)) ≤ Real.exp (-(ε * t)) := by
      gcongr; exact (hball z hz).le
    calc t * Real.exp (-(z.re * t)) * ‖φ t‖ ≤ t * Real.exp (-(ε * t)) * C :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 ht.le) (hφ t ht) (norm_nonneg _)
            (by positivity)
      _ = C * (t * Real.exp (-(ε * t))) := by ring
  · refine Eventually.of_forall fun t z _ ↦ ?_
    have := ((hasDerivAt_id z).mul_const (t : ℂ)).neg.cexp
    simp only [id, one_mul, Pi.neg_apply] at this
    convert this.smul_const (φ t) using 2
    ring

/-- **Holomorphy**: the Laplace transform is holomorphic on the half-plane of convergence
`re s > σ_c(f)` (an empty set when `σ_c = ⊤`). The proof uses the primitive representation
`𝓛 f (s) = (s - x) 𝓛 φ (s - x)` with `φ` bounded. GAPS 4.4, Synopsis 4.4; Doetsch, Theorem 6.1,
p. 26; ABHN, Theorem 1.5.1, p. 32. -/
theorem differentiableOn_laplace (f : ℝ → E) :
    DifferentiableOn ℂ (laplace f) {s : ℂ | abscissaOfConv f < (s.re : EReal)} := by
  intro s hs
  obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := sInf_lt_iff.1 (show abscissaOfConv f < s.re from hs)
  have hxs : x < s.re := EReal.coe_lt_coe_iff.1 hlt
  set φ : ℝ → E := fun t ↦ ∫ τ in (0 : ℝ)..t, cexp (-((x : ℂ) * τ)) • f τ
  obtain ⟨C, hC⟩ := hx.hasLaplace.exists_bound_primitive
  have hφm : AEStronglyMeasurable φ (volume.restrict (Ioi 0)) :=
    (continuousOn_primitive_cexp_smul hx.locallyIntegrableOn x).aestronglyMeasurable
      measurableSet_Ici |>.mono_measure (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)
  have hG := differentiableOn_integral_cexp_smul_of_bound hφm (fun t ht ↦ hC t ht.le)
  have hev : laplace f =ᶠ[𝓝 s] fun w ↦ (w - x) • ∫ t : ℝ in Ioi 0, cexp (-((w - x) * t)) • φ t := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hxs] with w hw
    exact hx.laplace_eq_smul_integral_primitive (by simpa using hw)
  refine (DifferentiableAt.congr_of_eventuallyEq ?_ hev).differentiableWithinAt
  have hsx : s - x ∈ {z : ℂ | 0 < z.re} := by
    simp only [mem_ofPred_eq, sub_re, ofReal_re]; linarith
  have hGa := (hG _ hsx).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hsx)
  have := (differentiableAt_id.sub_const (x : ℂ)).smul
    (hGa.comp s (differentiableAt_id.sub_const (x : ℂ)))
  exact this

/-- **Derivatives**: if the Laplace integral of `f` converges at `s₀` and `re s > re s₀`, then
the Laplace integral of `(-t)^n f(t)` converges at `s` to `(𝓛 f)^{(n)}(s)`. GAPS 4.4,
Synopsis 4.4; Doetsch, Theorem 6.2, p. 28; ABHN, Theorem 1.5.1, p. 32. -/
theorem LaplaceConvergent.hasLaplace_pow_smul {f : ℝ → E} {s₀ s : ℂ}
    (hf : LaplaceConvergent f s₀) (hs : s₀.re < s.re) (n : ℕ) :
    HasLaplace (fun t : ℝ ↦ (-(t : ℂ)) ^ n • f t) s (iteratedDeriv n (laplace f) s) := by
  -- BLOCKED: differentiation under a conditionally convergent Laplace integral is not in
  -- Mathlib. The absolutely convergent case is `differentiableOn_integral_cexp_smul_of_bound`.
  sorry

/-- **Identity principle on the right half-plane**: functions holomorphic on `re s > 0` that
agree on the positive real axis agree on `re s > 0`. The accumulation argument at `1` follows
TauCeti's `AnalyticOnNhd.eqOn_slitPlane_of_ofReal_pos_eq`. GAPS 4.4, Synopsis 4.4. -/
theorem eqOn_rightHalfPlane_of_ofReal_pos_eq {F G : ℂ → E}
    (hF : DifferentiableOn ℂ F {z | 0 < z.re}) (hG : DifferentiableOn ℂ G {z | 0 < z.re})
    (heq : ∀ x : ℝ, 0 < x → F x = G x) : EqOn F G {z | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  refine (hF.analyticOnNhd hopen).eqOn_of_preconnected_of_frequently_eq (hG.analyticOnNhd hopen)
    (convex_halfSpace_re_gt 0).isPreconnected (by simp : (1 : ℂ) ∈ {z : ℂ | 0 < z.re}) ?_
  have hreal : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 1) (𝓝[≠] 1) := by
    simpa using Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (x := 1)
      fun _ _ ↦ by simp_all
  exact hreal.frequently (eventually_nhdsWithin_of_eventually_nhds
    ((lt_mem_nhds one_pos).mono heq)).frequently

omit [CompleteSpace E] in
/-- If `f` is locally integrable on `[0, ∞)` and vanishes a.e. on `(T, ∞)`, its Laplace integral
at every `s` equals the integral up to `max T 0`. GAPS 4.4, Synopsis 4.4. -/
theorem hasLaplace_of_ae_eq_zero {f : ℝ → E} {T : ℝ} (hf : LocallyIntegrableOn f (Ici 0))
    (hT : ∀ᵐ t ∂(volume.restrict (Ioi T)), f t = 0) (s : ℂ) :
    HasLaplace f s (∫ t in (0 : ℝ)..(max T 0), cexp (-(s * t)) • f t) := by
  set T₀ := max T 0
  have hT₀ : 0 ≤ T₀ := le_max_right _ _
  refine ⟨hf, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop T₀] with T' hT'
  have hi := intervalIntegrable_cexp_smul hf s (hT₀.trans hT')
  have hz : ∫ t in T₀..T', cexp (-(s * t)) • f t = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : E)) ?_,
      intervalIntegral.integral_zero]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).1 hT] with t ht htT
    rw [uIoc_of_le hT'] at htT
    rw [ht ((le_max_left _ _).trans_lt htT.1), smul_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_cexp_smul hf s hT₀) (hi.mono_set (uIcc_subset_uIcc_right
      (by rw [uIcc_of_le (hT₀.trans hT')]; exact ⟨hT₀, hT'⟩))), hz, add_zero]

omit [CompleteSpace E] in
/-- If `f` is locally integrable on `[0, ∞)` and vanishes a.e. on `(T, ∞)`, its Laplace integral
converges everywhere. GAPS 4.4, Synopsis 4.4; Doetsch, §3, p. 18. -/
theorem laplaceConvergent_of_ae_eq_zero {f : ℝ → E} {T : ℝ} (hf : LocallyIntegrableOn f (Ici 0))
    (hT : ∀ᵐ t ∂(volume.restrict (Ioi T)), f t = 0) (s : ℂ) : LaplaceConvergent f s :=
  (hasLaplace_of_ae_eq_zero hf hT s).laplaceConvergent

/-- If `f` is locally integrable on `[0, ∞)` and vanishes a.e. on `(T, ∞)`, its Laplace
transform is entire. GAPS 4.4, Synopsis 4.4; Doetsch, Theorem 6.1, p. 26. -/
theorem differentiable_laplace_of_ae_eq_zero {f : ℝ → E} {T : ℝ}
    (hf : LocallyIntegrableOn f (Ici 0)) (hT : ∀ᵐ t ∂(volume.restrict (Ioi T)), f t = 0) :
    Differentiable ℂ (laplace f) := by
  have hσ : abscissaOfConv f = ⊥ := eq_bot_iff.2 <|
    abscissaOfConv_le_of_forall_lt fun x _ ↦ laplaceConvergent_of_ae_eq_zero hf hT x
  have hU : {s : ℂ | abscissaOfConv f < (s.re : EReal)} = univ := by
    ext s
    simp [hσ, EReal.bot_lt_coe]
  have h := differentiableOn_laplace f
  rwa [hU, differentiableOn_univ] at h

/-- **Holomorphy of an absolutely convergent Laplace integral**: if `φ` has an absolutely
convergent Laplace integral at every real `x > 0`, then `s ↦ ∫₀^∞ e^{-st} φ(t) dt` is holomorphic
on `re s > 0`. GAPS 4.4, Synopsis 4.4. -/
theorem differentiableOn_integral_cexp_smul_of_laplaceIntegrable {φ : ℝ → E}
    (hφ : ∀ x : ℝ, 0 < x → LaplaceIntegrable φ x) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∫ t : ℝ in Ioi 0, cexp (-(z * t)) • φ t) {z | 0 < z.re} := by
  have hσ : abscissaOfConv φ ≤ 0 := abscissaOfConv_le_of_forall_lt fun x hx ↦
    (hφ x (by exact_mod_cast hx)).laplaceConvergent
  refine ((differentiableOn_laplace φ).mono (s := {z : ℂ | 0 < z.re}) fun z hz ↦
    hσ.trans_lt (by exact_mod_cast (hz : 0 < z.re))).congr fun z (hz : 0 < z.re) ↦ ?_
  exact ((laplaceIntegrable_iff_re.2 (hφ z.re hz)).laplace_eq_integral).symm

/-- **Landau's theorem**: for a real function `f ≥ 0` a.e. on `(0, ∞)` whose abscissa of
convergence `σ` is finite, no function holomorphic on a disc around `σ` agrees with the Laplace
transform on the part of the disc in `re s > σ`. GAPS 4.5, Synopsis 4.5; ABHN, Theorem 1.5.3,
p. 34, and Corollary 2.7.2, p. 90. -/
theorem not_exists_differentiableOn_ball_abscissaOfConv {f : ℝ → ℝ}
    (hf : 0 ≤ᵐ[volume.restrict (Ioi 0)] f) {σ : ℝ}
    (hσ : abscissaOfConv (fun t ↦ (f t : ℂ)) = σ) :
    ¬ ∃ r > 0, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (Metric.ball (σ : ℂ) r) ∧
      ∀ s ∈ Metric.ball (σ : ℂ) r, σ < s.re →
        G s = laplace (fun t ↦ (f t : ℂ)) s := by
  -- BLOCKED: Pringsheim's theorem for Laplace transforms is not in Mathlib or TauCeti.
  sorry

end SFIT.Laplace
