/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Laplace.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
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

/-!
# Analyticity of the Laplace transform and Landau's theorem

The Laplace transform is holomorphic on its half-plane of convergence, with derivatives
`(𝓛 f)^{(n)} = 𝓛 [(-t)^n f]`; it is entire when `f` vanishes near `∞`. For nonnegative `f` the
abscissa of convergence is a singularity (Landau). Doetsch, *Introduction to the Theory and
Application of the Laplace Transformation*, Theorem 6.1, p. 26, and Theorem 6.2, p. 28; ABHN,
Theorem 1.5.1, p. 32, Theorem 1.5.3, p. 34, Example 1.5.2, p. 32, and Corollary 2.7.2, p. 90.
Synopsis 4.4 and 4.5; `GAPS.md` entries 4.4 and 4.5.

## Main results

* `SFIT.Laplace.laplaceConvergent_of_ae_eq_zero`: convergence everywhere for `f` vanishing
  near `∞`.
* `SFIT.Laplace.differentiableOn_laplace`: holomorphy on the half-plane of convergence.
* Admitted: `SFIT.Laplace.LaplaceConvergent.hasLaplace_pow_smul`.
* `SFIT.Laplace.differentiable_laplace_of_ae_eq_zero`.
* `SFIT.Laplace.laplaceAbscissaOfConv_exp_mul_sin_exp`.
* `SFIT.Laplace.exists_differentiable_eq_laplace_exp_mul_sin_exp`.
* Admitted: `SFIT.Laplace.not_exists_differentiableOn_ball_laplaceAbscissaOfConv` (Landau).
-/

public noncomputable section

open MeasureTheory Filter Set Topology Complex

namespace SFIT.Laplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- The Laplace integral `z ↦ ∫₀^∞ e^{-zt} φ(t) dt` of a bounded a.e. strongly measurable `φ` is
holomorphic on `re z > 0` (differentiation under the integral sign). -/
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

/-- **Holomorphy** (Doetsch, Theorem 6.1, p. 26; ABHN, Theorem 1.5.1, p. 32): the Laplace
transform is holomorphic on the half-plane of convergence `re s > σ_c(f)` (an empty set when
`σ_c = ⊤`). The proof uses the primitive representation `𝓛 f (s) = (s - x) 𝓛 φ (s - x)` with
`φ` bounded. Synopsis 4.4. -/
theorem differentiableOn_laplace (f : ℝ → E) :
    DifferentiableOn ℂ (laplace f) {s : ℂ | laplaceAbscissaOfConv f < (s.re : EReal)} := by
  intro s hs
  obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := sInf_lt_iff.1 (show laplaceAbscissaOfConv f < s.re from hs)
  have hxs : x < s.re := EReal.coe_lt_coe_iff.1 hlt
  set φ : ℝ → E := fun t ↦ ∫ τ in (0 : ℝ)..t, cexp (-((x : ℂ) * τ)) • f τ
  obtain ⟨C, hC⟩ := hx.hasLaplace.exists_bound_primitive
  have hφm : AEStronglyMeasurable φ (volume.restrict (Ioi 0)) :=
    (continuousOn_primitive_cexp_smul hx.locallyIntegrableOn x).aestronglyMeasurable
      measurableSet_Ici |>.mono_measure (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)
  have hG := differentiableOn_integral_cexp_smul_of_bound hφm (fun t ht ↦ hC t ht.le)
  have hev : laplace f =ᶠ[𝓝 s] fun w ↦ (w - x) • ∫ t : ℝ in Ioi 0, cexp (-((w - x) * t)) • φ t := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hxs] with w hw
    have hw' : (x : ℂ).re < w.re := by simpa using hw
    rw [(hx.hasLaplace_of_re_lt hw').laplace_eq,
      (hx.laplaceIntegrable_primitive hw').laplace_eq_integral]
  refine (DifferentiableAt.congr_of_eventuallyEq ?_ hev).differentiableWithinAt
  have hsx : s - x ∈ {z : ℂ | 0 < z.re} := by
    simp only [mem_ofPred_eq, sub_re, ofReal_re]; linarith
  have hGa := (hG _ hsx).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hsx)
  have := (differentiableAt_id.sub_const (x : ℂ)).smul
    (hGa.comp s (differentiableAt_id.sub_const (x : ℂ)))
  exact this

/-- **Derivatives** (Doetsch, Theorem 6.2, p. 28; ABHN, Theorem 1.5.1, p. 32): if the Laplace
integral of `f` converges at `s₀` and `re s > re s₀`, then the Laplace integral of `(-t)^n f(t)`
converges at `s` to `(𝓛 f)^{(n)}(s)`. Synopsis 4.4. -/
theorem LaplaceConvergent.hasLaplace_pow_smul {f : ℝ → E} {s₀ s : ℂ}
    (hf : LaplaceConvergent f s₀) (hs : s₀.re < s.re) (n : ℕ) :
    HasLaplace (fun t : ℝ ↦ (-(t : ℂ)) ^ n • f t) s (iteratedDeriv n (laplace f) s) := by
  -- BLOCKED: differentiation under a conditionally convergent Laplace integral is not in
  -- Mathlib. The absolutely convergent case is `differentiableOn_integral_cexp_smul_of_bound`.
  sorry

omit [CompleteSpace E] in
/-- If `f` is locally integrable on `[0, ∞)` and vanishes a.e. on `(T, ∞)`, its Laplace integral
at every `s` equals the integral up to `max T 0`. Synopsis 4.4; `GAPS.md` entry 4.4. -/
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
/-- If `f` is locally integrable on `[0, ∞)` and vanishes a.e. on `(T, ∞)`, its Laplace
integral converges everywhere (Doetsch, §3, p. 18). Synopsis 4.4. -/
theorem laplaceConvergent_of_ae_eq_zero {f : ℝ → E} {T : ℝ} (hf : LocallyIntegrableOn f (Ici 0))
    (hT : ∀ᵐ t ∂(volume.restrict (Ioi T)), f t = 0) (s : ℂ) : LaplaceConvergent f s :=
  (hasLaplace_of_ae_eq_zero hf hT s).laplaceConvergent

/-- If `f` is locally integrable on `[0, ∞)` and vanishes a.e. on `(T, ∞)`, its Laplace
transform is entire (Doetsch, Theorem 6.1, p. 26). Synopsis 4.4. -/
theorem differentiable_laplace_of_ae_eq_zero {f : ℝ → E} {T : ℝ}
    (hf : LocallyIntegrableOn f (Ici 0)) (hT : ∀ᵐ t ∂(volume.restrict (Ioi T)), f t = 0) :
    Differentiable ℂ (laplace f) := by
  set T₀ := max T 0
  have hT₀ : 0 ≤ T₀ := le_max_right _ _
  have heq (s : ℂ) : laplace f s = ∫ t in (0 : ℝ)..T₀, cexp (-(s * t)) • f t :=
    (hasLaplace_of_ae_eq_zero hf hT s).laplace_eq
  intro s₀
  set C : ℝ := T₀ * Real.exp ((‖s₀‖ + 1) * T₀)
  have hintf := intervalIntegrable_of_locallyIntegrableOn hf hT₀
  have hball : Metric.closedBall s₀ 1 ∈ 𝓝 s₀ := Metric.closedBall_mem_nhds _ one_pos
  have hfm : AEStronglyMeasurable f (volume.restrict (uIoc 0 T₀)) :=
    hintf.def'.aestronglyMeasurable
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z : ℂ ↦ fun t : ℝ ↦ cexp (-(z * t)) • f t)
    (F' := fun z : ℂ ↦ fun t : ℝ ↦ (-(t : ℂ) * cexp (-(z * t))) • f t)
    (bound := fun t : ℝ ↦ C * ‖f t‖) (a := 0) (b := T₀) hball
    (Eventually.of_forall fun z ↦ (continuous_cexp_neg_mul z).aestronglyMeasurable.smul hfm)
    (intervalIntegrable_cexp_smul hf s₀ hT₀)
    (((by fun_prop : Continuous fun t : ℝ ↦ (-(t : ℂ) * cexp (-(s₀ * t)))).aestronglyMeasurable.smul
      hfm)) ?_ ?_ ?_).2.differentiableAt.congr_of_eventuallyEq
    (Eventually.of_forall heq)
  · refine Eventually.of_forall fun t ht z hz ↦ ?_
    have htI : 0 < t ∧ t ≤ T₀ := by rw [uIoc_of_le hT₀] at ht; exact ⟨ht.1, ht.2⟩
    have hzn : ‖z‖ ≤ ‖s₀‖ + 1 := by
      calc ‖z‖ = ‖s₀ + (z - s₀)‖ := by simp
        _ ≤ ‖s₀‖ + ‖z - s₀‖ := norm_add_le _ _
        _ ≤ ‖s₀‖ + 1 := by gcongr; exact mem_closedBall_iff_norm.1 hz
    rw [norm_smul, norm_mul, norm_neg, norm_real, Real.norm_of_nonneg htI.1.le,
      norm_cexp_neg_mul]
    have hexp : Real.exp (-(z.re * t)) ≤ Real.exp ((‖s₀‖ + 1) * T₀) := by
      refine Real.exp_le_exp.2 ?_
      have hneg : -(z.re * t) ≤ |z.re| * t := by
        rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs _) htI.1.le
      have htT : |z.re| * t ≤ |z.re| * T₀ := mul_le_mul_of_nonneg_left htI.2 (abs_nonneg _)
      have hre : |z.re| * T₀ ≤ ‖z‖ * T₀ := mul_le_mul_of_nonneg_right (abs_re_le_norm z) hT₀
      have hznT : ‖z‖ * T₀ ≤ (‖s₀‖ + 1) * T₀ := mul_le_mul_of_nonneg_right hzn hT₀
      exact hneg.trans (htT.trans (hre.trans hznT))
    have hprod : t * Real.exp (-(z.re * t)) ≤ T₀ * Real.exp ((‖s₀‖ + 1) * T₀) :=
      mul_le_mul htI.2 hexp (Real.exp_nonneg _) hT₀
    calc t * Real.exp (-(z.re * t)) * ‖f t‖ ≤ T₀ * Real.exp ((‖s₀‖ + 1) * T₀) * ‖f t‖ :=
        mul_le_mul hprod le_rfl (norm_nonneg _) (mul_nonneg hT₀ (Real.exp_nonneg _))
      _ = C * ‖f t‖ := by simp [C, mul_assoc]
  · rw [intervalIntegrable_iff] at hintf ⊢
    exact hintf.norm.const_mul C
  · refine Eventually.of_forall fun t _ z _ ↦ ?_
    have := ((hasDerivAt_id z).mul_const (t : ℂ)).neg.cexp
    simp only [id, one_mul, Pi.neg_apply] at this
    convert this.smul_const (f t) using 2
    ring

/-- **Landau's theorem** (ABHN, Theorem 1.5.3, p. 34, and Corollary 2.7.2, p. 90): for a real
function `f ≥ 0` a.e. on `(0, ∞)` whose abscissa of convergence `σ` is finite, no function
holomorphic on a disc around `σ` agrees with the Laplace transform on the part of the disc in
`re s > σ`. Synopsis 4.5. -/
theorem not_exists_differentiableOn_ball_laplaceAbscissaOfConv {f : ℝ → ℝ}
    (hf : 0 ≤ᵐ[volume.restrict (Ioi 0)] f) {σ : ℝ}
    (hσ : laplaceAbscissaOfConv (fun t ↦ (f t : ℂ)) = σ) :
    ¬ ∃ r > 0, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (Metric.ball (σ : ℂ) r) ∧
      ∀ s ∈ Metric.ball (σ : ℂ) r, σ < s.re →
        G s = laplace (fun t ↦ (f t : ℂ)) s := by
  -- BLOCKED: Pringsheim's theorem for Laplace transforms is not in Mathlib or TauCeti.
  sorry

/-- `f(t) = e^t sin(e^t)` (ABHN, Example 1.5.2, p. 32). Synopsis 4.5; `GAPS.md` entry 4.5. -/
@[expose] def expSinExp (t : ℝ) : ℂ := ((Real.exp t * Real.sin (Real.exp t) : ℝ) : ℂ)

/-- The defining formula of `expSinExp`. -/
theorem expSinExp_def (t : ℝ) :
    expSinExp t = ((Real.exp t * Real.sin (Real.exp t) : ℝ) : ℂ) := rfl

/-- `φ(u) · u^c` is continuous on a set of positive reals. Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem continuousOn_ofReal_mul_cpow {φ : ℝ → ℝ} {t : Set ℝ} (ht : ∀ u ∈ t, 0 < u)
    (hφ : Continuous φ) (c : ℂ) :
    ContinuousOn (fun u : ℝ ↦ (φ u : ℂ) * (u : ℂ) ^ c) t := by
  intro u hu
  exact ((continuous_ofReal.continuousAt.comp hφ.continuousAt).mul
    (continuousAt_ofReal_cpow_const u c (Or.inr (ht u hu).ne'))).continuousWithinAt

/-- `e^t sin(e^t)` is locally integrable on `[0, ∞)`. Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem locallyIntegrableOn_expSinExp : LocallyIntegrableOn expSinExp (Ici 0) := by
  refine Continuous.continuousOn ?_ |>.locallyIntegrableOn measurableSet_Ici
  exact continuous_ofReal.comp
    (Real.continuous_exp.mul (Real.continuous_sin.comp Real.continuous_exp))

/-- Integration by parts: `∫_a^b u^{-s} sin u du` on `0 < a ≤ b`.
Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem intervalIntegral_cpow_mul_sin {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) (s : ℂ) :
    ∫ u in a..b, (u : ℂ) ^ (-s) * (Real.sin u : ℂ) =
      (Real.cos a : ℂ) * (a : ℂ) ^ (-s) - (Real.cos b : ℂ) * (b : ℂ) ^ (-s) -
        s * ∫ u in a..b, (Real.cos u : ℂ) * (u : ℂ) ^ (-s - 1) := by
  set F : ℝ → ℂ := fun u ↦ -(Real.cos u : ℂ) * (u : ℂ) ^ (-s)
  set g : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (-s) * (Real.sin u : ℂ)
  set h : ℝ → ℂ := fun u ↦ (Real.cos u : ℂ) * (u : ℂ) ^ (-s - 1)
  have hpos : ∀ u ∈ Icc a b, 0 < u := fun u hu ↦ ha.trans_le hu.1
  have hcg : ContinuousOn g (Icc a b) :=
    (continuousOn_ofReal_mul_cpow hpos Real.continuous_sin (-s)).congr fun u _ ↦ by
      simp only [g]; ring
  have hch : ContinuousOn h (Icc a b) :=
    continuousOn_ofReal_mul_cpow hpos Real.continuous_cos (-s - 1)
  have hgI : IntervalIntegrable g volume a b := hcg.intervalIntegrable_of_Icc hb
  have hhI : IntervalIntegrable h volume a b := hch.intervalIntegrable_of_Icc hb
  have hder : ∀ u ∈ Icc a b, HasDerivAt F (g u + s * h u) u := by
    intro u hu
    have hcos := (Real.hasDerivAt_cos u).ofReal_comp.neg
    have hpow := ((hasDerivAt_id (u : ℂ)).cpow_const (c := -s)
      (ofReal_mem_slitPlane.2 (hpos u hu))).comp_ofReal
    refine (hcos.mul hpow).congr_deriv ?_
    simp only [ofReal_neg, neg_neg, mul_one, g, h, id_eq, Pi.neg_apply]
    ring_nf
  have hint : IntervalIntegrable (fun u ↦ g u + s * h u) volume a b := hgI.add (hhI.const_mul s)
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu ↦ by rw [uIcc_of_le hb] at hu; exact hder u hu) hint
  rw [intervalIntegral.integral_add hgI (hhI.const_mul s), intervalIntegral.integral_const_mul]
    at hsub
  refine (eq_sub_of_add_eq hsub).trans ?_
  simp only [F, sub_eq_add_neg, neg_mul, neg_neg]
  ring

/-- Integration by parts: `∫_a^b u^{-s} cos u du` on `0 < a ≤ b`.
Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem intervalIntegral_cpow_mul_cos {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) (s : ℂ) :
    ∫ u in a..b, (Real.cos u : ℂ) * (u : ℂ) ^ (-s) =
      (Real.sin b : ℂ) * (b : ℂ) ^ (-s) - (Real.sin a : ℂ) * (a : ℂ) ^ (-s) +
        s * ∫ u in a..b, (Real.sin u : ℂ) * (u : ℂ) ^ (-s - 1) := by
  set F : ℝ → ℂ := fun u ↦ (Real.sin u : ℂ) * (u : ℂ) ^ (-s)
  set k : ℝ → ℂ := fun u ↦ (Real.cos u : ℂ) * (u : ℂ) ^ (-s)
  set h : ℝ → ℂ := fun u ↦ (Real.sin u : ℂ) * (u : ℂ) ^ (-s - 1)
  have hpos : ∀ u ∈ Icc a b, 0 < u := fun u hu ↦ ha.trans_le hu.1
  have hck : ContinuousOn k (Icc a b) :=
    continuousOn_ofReal_mul_cpow hpos Real.continuous_cos (-s)
  have hch : ContinuousOn h (Icc a b) :=
    (continuousOn_ofReal_mul_cpow hpos Real.continuous_sin (-s - 1)).congr fun u _ ↦ by
      simp only [h]
  have hkI : IntervalIntegrable k volume a b := hck.intervalIntegrable_of_Icc hb
  have hhI : IntervalIntegrable h volume a b := hch.intervalIntegrable_of_Icc hb
  have hder : ∀ u ∈ Icc a b, HasDerivAt F (k u + (-s) * h u) u := by
    intro u hu
    have hsin := (Real.hasDerivAt_sin u).ofReal_comp
    have hpow := ((hasDerivAt_id (u : ℂ)).cpow_const (c := -s)
      (ofReal_mem_slitPlane.2 (hpos u hu))).comp_ofReal
    refine (hsin.mul hpow).congr_deriv ?_
    simp only [mul_one, k, h, id_eq]
    ring_nf
  have hint : IntervalIntegrable (fun u ↦ k u + (-s) * h u) volume a b :=
    hkI.add (hhI.const_mul (-s))
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu ↦ by rw [uIcc_of_le hb] at hu; exact hder u hu) hint
  rw [intervalIntegral.integral_add hkI (hhI.const_mul (-s)), intervalIntegral.integral_const_mul]
    at hsub
  refine (eq_sub_of_add_eq hsub).trans ?_
  simp only [F, sub_eq_add_neg, neg_mul, neg_neg]

/-- The boundary term `cos(R) R^{-s}` tends to `0` for `re s > 0`.
Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem tendsto_cos_mul_cpow_zero {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun R : ℝ ↦ (Real.cos R : ℂ) * (R : ℂ) ^ (-s)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' ?_ ?_ (tendsto_rpow_neg_atTop hs)
  · filter_upwards [eventually_gt_atTop 0] with R _
    exact norm_nonneg _
  · filter_upwards [eventually_gt_atTop 0] with R hR
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos hR, neg_re]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hR.le _) (Real.abs_cos_le_one R)

/-- The boundary term `sin(R) R^{-s}` tends to `0` for `re s > 0`.
Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem tendsto_sin_mul_cpow_zero {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun R : ℝ ↦ (Real.sin R : ℂ) * (R : ℂ) ^ (-s)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' ?_ ?_ (tendsto_rpow_neg_atTop hs)
  · filter_upwards [eventually_gt_atTop 0] with R _
    exact norm_nonneg _
  · filter_upwards [eventually_gt_atTop 0] with R hR
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos hR, neg_re]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hR.le _) (Real.abs_sin_le_one R)

/-- A bounded continuous factor times `u^s` is integrable on `(1, ∞)` when `re s < -1`.
Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem integrableOn_ofReal_mul_cpow {φ : ℝ → ℝ} {s : ℂ} (hs : s.re < -1) (hφ : Continuous φ)
    (hφb : ∀ u, |φ u| ≤ 1) :
    IntegrableOn (fun u : ℝ ↦ (φ u : ℂ) * (u : ℂ) ^ s) (Ioi 1) := by
  refine Integrable.mono' (integrableOn_Ioi_norm_cpow_of_lt hs one_pos)
    ((continuousOn_ofReal_mul_cpow (fun u hu ↦ zero_lt_one.trans hu) hφ s).aestronglyMeasurable
      measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos
    (zero_lt_one.trans hu)]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (zero_lt_one.trans hu).le _) (hφb u)

/-- `∫_1^∞ u^{-s} |du|` of the cosine remainder converges for `re s > 0`.
Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem integrableOn_cos_mul_cpow_sub {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ ↦ (Real.cos u : ℂ) * (u : ℂ) ^ (-s - 1)) (Ioi 1) := by
  refine integrableOn_ofReal_mul_cpow ?_ Real.continuous_cos fun u ↦ Real.abs_cos_le_one u
  simp only [sub_re, neg_re, one_re]
  linarith

/-- `∫_1^∞ |u^{-s-1} sin u| du` converges for `re s > 0`. Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem integrableOn_sin_mul_cpow_sub {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ ↦ (Real.sin u : ℂ) * (u : ℂ) ^ (-s - 1)) (Ioi 1) := by
  have hre : (-s - 1).re < -1 := by simp only [sub_re, neg_re, one_re]; linarith
  refine (integrableOn_ofReal_mul_cpow hre Real.continuous_sin
    fun u ↦ Real.abs_sin_le_one u).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  ring

/-- The improper integrals of `u^{-s} cos u` converge for `re s > 0`.
Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem tendsto_intervalIntegral_cos_cpow {s : ℂ} (hs : 0 < s.re) :
    ∃ L : ℂ, Tendsto (fun R : ℝ ↦ ∫ u in (1 : ℝ)..R, (Real.cos u : ℂ) * (u : ℂ) ^ (-s))
      atTop (𝓝 L) := by
  have hint := integrableOn_sin_mul_cpow_sub hs
  refine ⟨0 - (Real.sin 1 : ℂ) + s * ∫ u in Ioi (1 : ℝ),
      (Real.sin u : ℂ) * (u : ℂ) ^ (-s - 1), ?_⟩
  refine Tendsto.congr' ?_
    (((tendsto_sin_mul_cpow_zero hs).sub_const ((Real.sin 1 : ℂ))).add
      ((intervalIntegral_tendsto_integral_Ioi (1 : ℝ) hint tendsto_id).const_mul s))
  filter_upwards [eventually_ge_atTop 1] with R hR
  simp only [id_eq]
  have hI := intervalIntegral_cpow_mul_cos one_pos hR s
  rw [ofReal_one, one_cpow] at hI
  rw [hI]
  ring_nf

/-- Pointwise, `e^{-s t} f(t) dt` is the integrand of the substitution `u = e^t`.
Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem expSinExp_integrand_eq (s : ℂ) (t : ℝ) :
    cexp (-(s * t)) • expSinExp t =
      Real.exp t • ((Real.exp t : ℂ) ^ (-s) * (Real.sin (Real.exp t) : ℂ)) := by
  have hpow : (Real.exp t : ℂ) ^ (-s) = cexp (-(s * t)) := by
    rw [ofReal_exp, cpow_def_of_ne_zero (Complex.exp_ne_zero ↑t) (-s)]
    rw [Complex.log_exp (x := ↑t) (by simpa using neg_lt_zero.2 Real.pi_pos)
      (by simpa using Real.pi_nonneg)]
    congr 1
    ring
  rw [expSinExp, smul_eq_mul, RCLike.real_smul_eq_coe_mul, ofReal_mul, hpow]
  exact mul_left_comm (cexp (-(s * ↑t))) (↑(Real.exp t)) (↑(Real.sin (Real.exp t)))

/-- The truncated Laplace integral equals `∫_1^{e^T} u^{-s} sin u du`.
Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem intervalIntegral_expSinExp (s : ℂ) {T : ℝ} (_hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, cexp (-(s * t)) • expSinExp t =
      ∫ u in (1 : ℝ)..Real.exp T, (u : ℂ) ^ (-s) * (Real.sin u : ℂ) := by
  rw [intervalIntegral.integral_congr fun t _ ↦ expSinExp_integrand_eq s t]
  simpa [Real.exp_zero] using
    intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
      (f := Real.exp) (f' := Real.exp)
      (g := fun u : ℝ ↦ (u : ℂ) ^ (-s) * (Real.sin u : ℂ))
      (a := (0 : ℝ)) (b := T) Real.continuous_exp.continuousOn
      (fun t _ ↦ Real.hasDerivAt_exp t) (fun t _ ↦ (Real.exp_pos t).le)

/-- `‖e^{c u}‖ = 1` when `c` is purely imaginary. Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem norm_cexp_of_re_eq_zero {c : ℂ} (hc : c.re = 0) (u : ℝ) : ‖cexp (c * u)‖ = 1 := by
  rw [norm_exp, mul_re, hc, ofReal_re, ofReal_im, zero_mul, mul_zero, sub_self, Real.exp_zero]

/-- `∫_1^∞ e^{c u} u^{-s} du`, with junk value `0` outside absolute convergence.
Synopsis 4.5; `GAPS.md` entry 4.5. -/
@[expose] def oscTail (c s : ℂ) : ℂ :=
  ∫ u in Ioi (1 : ℝ), cexp (c * u) * (u : ℂ) ^ (-s)

/-- The defining formula of `oscTail`. -/
theorem oscTail_def (c s : ℂ) :
    oscTail c s = ∫ u in Ioi (1 : ℝ), cexp (c * u) * (u : ℂ) ^ (-s) := rfl

/-- Absolute convergence of `∫_1^∞ e^{c u} u^{-s} du` for `re c = 0` and `re s > 1`.
Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem integrableOn_oscTail {c s : ℂ} (hc : c.re = 0) (hs : 1 < s.re) :
    IntegrableOn (fun u : ℝ ↦ cexp (c * u) * (u : ℂ) ^ (-s)) (Ioi 1) := by
  have hre : (-s).re < -1 := by simp only [neg_re]; linarith
  refine Integrable.mono' (integrableOn_Ioi_norm_cpow_of_lt hre one_pos) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u hu
    exact ((Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
      continuous_ofReal.continuousAt)).mul (continuousAt_ofReal_cpow_const u (-s)
      (Or.inr (zero_lt_one.trans hu).ne'))).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [norm_mul, norm_cexp_of_re_eq_zero hc, one_mul, norm_cpow_eq_rpow_re_of_pos
      (zero_lt_one.trans hu)]

/-- Integration by parts for `e^{c u} u^{-s}` on a positive compact interval.
Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem intervalIntegral_cexp_mul_cpow {c s : ℂ} {a b : ℝ} (ha : 0 < a) (hb : a ≤ b)
    (hc0 : c ≠ 0) :
    ∫ u in a..b, cexp (c * u) * (u : ℂ) ^ (-s) =
      cexp (c * b) * (b : ℂ) ^ (-s) / c - cexp (c * a) * (a : ℂ) ^ (-s) / c +
        (s / c) * ∫ u in a..b, cexp (c * u) * (u : ℂ) ^ (-s - 1) := by
  set F : ℝ → ℂ := fun u ↦ cexp (c * u) * (u : ℂ) ^ (-s) / c
  set g : ℝ → ℂ := fun u ↦ cexp (c * u) * (u : ℂ) ^ (-s)
  set h : ℝ → ℂ := fun u ↦ cexp (c * u) * (u : ℂ) ^ (-s - 1)
  have hpos : ∀ u ∈ Icc a b, 0 < u := fun u hu ↦ ha.trans_le hu.1
  have hcont (p : ℂ) : ContinuousOn (fun u : ℝ ↦ cexp (c * u) * (u : ℂ) ^ p) (Icc a b) := by
    intro u hu
    exact ((Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
      continuous_ofReal.continuousAt)).mul (continuousAt_ofReal_cpow_const u p
      (Or.inr (hpos u hu).ne'))).continuousWithinAt
  have hgI : IntervalIntegrable g volume a b := (hcont (-s)).intervalIntegrable_of_Icc hb
  have hhI : IntervalIntegrable h volume a b := (hcont (-s - 1)).intervalIntegrable_of_Icc hb
  have hder : ∀ u ∈ Icc a b, HasDerivAt F (g u + (-s / c) * h u) u := by
    intro u hu
    have hid : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) (1 : ℂ) u := (hasDerivAt_id u).ofReal_comp
    have hlin : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) (c * 1) u := hid.const_mul c
    have hce := hlin.cexp
    have hpow := ((hasDerivAt_id (u : ℂ)).cpow_const (c := -s)
      (ofReal_mem_slitPlane.2 (hpos u hu))).comp_ofReal
    refine ((hce.mul hpow).div_const c).congr_deriv ?_
    simp only [mul_one, g, h, id_eq]
    field_simp [hc0]
  have hint : IntervalIntegrable (fun u ↦ g u + (-s / c) * h u) volume a b :=
    hgI.add (hhI.const_mul (-s / c))
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu ↦ by rw [uIcc_of_le hb] at hu; exact hder u hu) hint
  rw [intervalIntegral.integral_add hgI (hhI.const_mul (-s / c)),
    intervalIntegral.integral_const_mul] at hsub
  refine (eq_sub_of_add_eq hsub).trans ?_
  simp only [F, sub_eq_add_neg, neg_mul, neg_div, neg_neg]

/-- One integration by parts of the absolutely convergent tail.
Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem oscTail_succ {c s : ℂ} (hc0 : c ≠ 0) (hc : c.re = 0) (hs : 1 < s.re) :
    oscTail c s = -cexp c / c + (s / c) * oscTail c (s + 1) := by
  have hg := integrableOn_oscTail hc hs
  have hh := integrableOn_oscTail (c := c) (s := s + 1) hc (by simp only [add_re, one_re]; linarith)
  have hF (b : ℝ) (hb : 0 < b) : ‖cexp (c * b) * (b : ℂ) ^ (-s) / c‖ = b ^ (-s.re) / ‖c‖ := by
    rw [norm_div, norm_mul, norm_cexp_of_re_eq_zero hc, one_mul, norm_cpow_eq_rpow_re_of_pos hb,
      neg_re]
  have hs0 : 0 < s.re := by linarith
  have hlim : Tendsto (fun b : ℝ ↦ cexp (c * b) * (b : ℂ) ^ (-s) / c) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine Tendsto.congr' ?_ (by simpa [zero_div] using
      ((tendsto_rpow_neg_atTop hs0).div_const ‖c‖))
    filter_upwards [eventually_gt_atTop 0] with b hb
    exact (hF b hb).symm
  have hFTC : ∀ b, 1 ≤ b → ∫ u in (1 : ℝ)..b, cexp (c * u) * (u : ℂ) ^ (-s) =
      cexp (c * b) * (b : ℂ) ^ (-s) / c - cexp c / c +
        (s / c) * ∫ u in (1 : ℝ)..b, cexp (c * u) * (u : ℂ) ^ (-(s + 1)) := by
    intro b hb
    have hI := intervalIntegral_cexp_mul_cpow (a := 1) (b := b) one_pos hb hc0 (s := s)
    rw [ofReal_one, mul_one, one_cpow, mul_one] at hI
    have hexp : -s - 1 = -(s + 1) := by ring
    rw [hexp] at hI
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hI
  have htend := (hlim.sub_const (cexp c / c)).add
    ((intervalIntegral_tendsto_integral_Ioi (1 : ℝ) hh tendsto_id).const_mul (s / c))
  have hleft := (intervalIntegral_tendsto_integral_Ioi (1 : ℝ) hg tendsto_id).congr'
    (eventually_ge_atTop 1 |>.mono fun b hb ↦ by simp only [id_eq]; exact hFTC b hb)
  have huniq := tendsto_nhds_unique hleft htend
  rw [oscTail, oscTail]
  convert huniq using 1; ring_nf

/-- The rising product `s (s + 1) ⋯ (s + n - 1)`, with value `1` at `n = 0`.
Synopsis 4.5; `GAPS.md` entry 4.5. -/
@[expose] def ascFactor (s : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => ascFactor s n * (s + n)

/-- `ascFactor s 0 = 1`. -/
theorem ascFactor_zero (s : ℂ) : ascFactor s 0 = 1 := rfl

/-- The successor formula for `ascFactor`. -/
theorem ascFactor_succ (s : ℂ) (n : ℕ) : ascFactor s (n + 1) = ascFactor s n * (s + n) := rfl

/-- Each rising product is an entire function of `s`. Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem differentiable_ascFactor (n : ℕ) : Differentiable ℂ (fun s : ℂ ↦ ascFactor s n) := by
  induction n with
  | zero =>
    simp only [ascFactor_zero]
    exact differentiable_const 1
  | succ n ih =>
    intro s
    refine ((ih.differentiableAt.mul
      (differentiableAt_id.add_const (n : ℂ)))).congr_of_eventuallyEq ?_
    filter_upwards with z
    simp only [ascFactor_succ, Pi.mul_apply, id_eq]

/-- The order-`n` integrated tail. At `n = 0` this is `oscTail`.
Synopsis 4.5; `GAPS.md` entry 4.5. -/
@[expose] def oscExt (c : ℂ) (n : ℕ) (s : ℂ) : ℂ :=
  (-cexp c / c) * ∑ k ∈ Finset.range n, ascFactor s k / c ^ k +
    ascFactor s n / c ^ n * oscTail c (s + n)

/-- The defining formula of `oscExt`. -/
theorem oscExt_def (c : ℂ) (n : ℕ) (s : ℂ) : oscExt c n s =
    (-cexp c / c) * ∑ k ∈ Finset.range n, ascFactor s k / c ^ k +
      ascFactor s n / c ^ n * oscTail c (s + n) := rfl

/-- `oscExt` at order `0` is the tail integral. Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem oscExt_zero (c s : ℂ) : oscExt c 0 s = oscTail c s := by
  simp [oscExt, ascFactor_zero]

/-- Raising the order of `oscExt` does not change the value once the tail converges.
Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem oscExt_succ {c : ℂ} {n : ℕ} {s : ℂ} (hc0 : c ≠ 0) (hc : c.re = 0)
    (hs : 1 < (s + n).re) : oscExt c (n + 1) s = oscExt c n s := by
  have htail := oscTail_succ (c := c) (s := s + n) hc0 hc hs
  have harg : (s + ↑n) + 1 = s + ↑(n + 1) := by
    push_cast
    exact add_assoc s (↑n) 1
  rw [harg] at htail
  unfold oscExt
  rw [Finset.sum_range_succ, ascFactor_succ, htail]
  ring_nf

/-- Orders at least `n` agree when `re (s + n) > 1`. Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem oscExt_add {c : ℂ} {n k : ℕ} {s : ℂ} (hc0 : c ≠ 0) (hc : c.re = 0)
    (hs : 1 < (s + n).re) : oscExt c (n + k) s = oscExt c n s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hre : 1 < (s + ↑(n + k)).re := by
      rw [Nat.cast_add, add_re, add_re, natCast_re, natCast_re]
      have hs' : 1 < s.re + (n : ℝ) := by
        rw [add_re, natCast_re] at hs
        exact hs
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    rw [← Nat.add_assoc, oscExt_succ hc0 hc hre, ih]

/-- The sine tail continued by subtracting the two imaginary exponential tails.
Synopsis 4.5; `GAPS.md` entry 4.5. -/
@[expose] def sinTailExt (n : ℕ) (s : ℂ) : ℂ :=
  (oscExt I n s - oscExt (-I) n s) / (2 * I)

/-- The defining formula of `sinTailExt`. -/
theorem sinTailExt_def (n : ℕ) (s : ℂ) :
    sinTailExt n s = (oscExt I n s - oscExt (-I) n s) / (2 * I) := rfl

/-- Any two orders of `sinTailExt` agree once both tails converge.
Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem sinTailExt_eq_of_re {n m : ℕ} {s : ℂ} (hs : 1 < (s + min n m).re) :
    sinTailExt n s = sinTailExt m s := by
  wlog hnm : n ≤ m generalizing n m
  · exact (this (by simpa [min_comm] using hs) (le_of_not_ge hnm)).symm
  obtain ⟨k, hk⟩ := Nat.le.dest hnm
  have hs' : 1 < (s + n).re := by simpa [min_eq_left hnm] using hs
  have hI : oscExt I (n + k) s = oscExt I n s :=
    oscExt_add I_ne_zero (by simp [I_re]) hs'
  have hN : oscExt (-I) (n + k) s = oscExt (-I) n s :=
    oscExt_add (neg_ne_zero.mpr I_ne_zero) (by simp [I_re]) hs'
  have hsub : oscExt I (n + k) s - oscExt (-I) (n + k) s =
      oscExt I n s - oscExt (-I) n s := by rw [hI, hN]
  simpa [sinTailExt, hk] using (congrArg (fun z : ℂ ↦ z / (2 * I)) hsub).symm

/-- The order-one continuation is the first integration by parts.
Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem sinTailExt_one (s : ℂ) : sinTailExt 1 s =
    (Real.cos 1 : ℂ) - s * (oscTail I (s + 1) + oscTail (-I) (s + 1)) / 2 := by
  unfold sinTailExt oscExt
  simp only [ascFactor_zero, ascFactor_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
    pow_one, div_one, Nat.cast_zero, add_zero, mul_one, one_mul]
  rw [ofReal_cos, Complex.cos, ofReal_one]
  have hI (z : ℂ) : z / I = -(z * I) := div_I z
  have hNI (z : ℂ) : z / -I = z * I := by rw [div_neg, hI, neg_neg]
  rw [hI (-cexp I), hI s, hNI (-cexp (-I)), hNI s]
  have h2 (w : ℂ) : w / ((2 : ℂ) * I) = w * -I / 2 := by
    rw [div_eq_mul_inv, mul_inv_rev, inv_I, div_eq_mul_inv]; ring_nf
  rw [h2]
  have hpass (z : ℂ) : z * I * -I = z := by rw [mul_assoc, mul_neg, I_mul_I, neg_neg, mul_one]
  have hcancel (z : ℂ) : z * I * I = -z := by rw [mul_assoc, I_mul_I, mul_neg, mul_one]
  push_cast
  set tI : ℂ := oscTail I (s + 1)
  set tN : ℂ := oscTail (-I) (s + 1)
  have hp0 : -((-cexp I) * I) = cexp I * I := by ring_nf
  have hp : -((-cexp I) * I) * -I = cexp I := by rw [hp0]; exact hpass (cexp I)
  have hti0 : (-(s * I)) * tI * -I = (s * tI) * I * I := by ring_nf
  have hti : (-(s * I)) * tI * -I = -(s * tI) := by rw [hti0, hcancel (s * tI)]
  have hq : -(((-cexp (-I)) * I) * -I) = cexp (-I) := by rw [hpass (-cexp (-I)), neg_neg]
  have htn0 : (s * I) * tN * -I = (s * tN) * I * -I := by ring_nf
  have htn : (s * I) * tN * -I = s * tN := by rw [htn0, hpass (s * tN)]
  have hsum :
      (-((-cexp I) * I) + (-(s * I)) * tI - ((-cexp (-I)) * I + (s * I) * tN)) * -I =
        -((-cexp I) * I) * -I + (-(s * I)) * tI * -I +
          (-(((-cexp (-I)) * I) * -I)) + (-((s * I) * tN * -I)) := by ring_nf
  rw [hsum, hp, hti, hq, htn, one_mul, neg_one_mul]
  ring_nf

/-- `|log u| u^{-σ}` is integrable on `(1, ∞)` for `σ > 1`. Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem integrableOn_abs_log_mul_rpow {σ : ℝ} (hσ : 1 < σ) :
    IntegrableOn (fun u : ℝ ↦ |Real.log u| * u ^ (-σ)) (Ioi 1) := by
  have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
  have hbase := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (by norm_num) one_pos hσ1
  have hcomp : IntegrableOn (fun x : ℝ ↦ Real.exp x •
      (|Real.log (Real.exp x)| * (Real.exp x) ^ (-σ))) (Ioi 0) := by
    refine hbase.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    have hx0 : 0 < x := mem_Ioi.mp hx
    dsimp only
    rw [smul_eq_mul, Real.log_exp, abs_of_pos hx0, ← Real.exp_mul, Real.rpow_one]
    rw [mul_left_comm, ← Real.exp_add]
    congr 1
    ring_nf
  have hiff := integrableOn_comp_exp_Ioi (fun y : ℝ ↦ |Real.log y| * y ^ (-σ)) 0
  rw [Real.exp_zero] at hiff
  exact hiff.mp hcomp

/-- Derivative of `w ↦ e^{c u} u^{-w}`. Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem hasDerivAt_oscIntegrand {c : ℂ} {u : ℝ} (hu : 0 < u) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ cexp (c * u) * (u : ℂ) ^ (-w))
      (cexp (c * u) * ((u : ℂ) ^ (-z) * Complex.log ↑u * (-1))) z := by
  have hpow := (hasDerivAt_id z).neg.const_cpow
    (Or.inl (ofReal_ne_zero.mpr hu.ne'))
  refine (hpow.const_mul (cexp (c * u))).congr_deriv ?_
  simp only [id_eq, Pi.neg_apply]

/-- The derivative of the oscillatory integrand is dominated by `|log u| u^{-σ}`.
Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem norm_oscTail_deriv_le {c : ℂ} {σ : ℝ} (hc : c.re = 0) {u : ℝ} (hu : 1 < u) {z : ℂ}
    (hz : σ ≤ z.re) :
    ‖cexp (c * u) * ((u : ℂ) ^ (-z) * Complex.log ↑u * (-1))‖ ≤ |Real.log u| * u ^ (-σ) := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hEq : ‖cexp (c * u) * ((u : ℂ) ^ (-z) * Complex.log ↑u * (-1))‖ =
      |Real.log u| * u ^ (-z.re) := by
    rw [norm_mul, norm_cexp_of_re_eq_zero hc, one_mul, norm_mul, norm_mul, norm_neg, norm_one,
      mul_one, norm_cpow_eq_rpow_re_of_pos hu0, neg_re, ← ofReal_log hu0.le, Complex.norm_real,
      Real.norm_eq_abs, mul_comm]
  exact hEq.trans_le (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hu.le (neg_le_neg hz)) (abs_nonneg _))

/-- `oscTail c` is holomorphic on `re s > 1`. Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem differentiableOn_oscTail {c : ℂ} (hc : c.re = 0) :
    DifferentiableOn ℂ (oscTail c) {s | 1 < s.re} := by
  intro s₀ hs₀
  simp only [mem_ofPred] at hs₀
  set σ : ℝ := (s₀.re + 1) / 2
  have hσ1 : 1 < σ := by unfold σ; linarith
  have hσs : σ < s₀.re := by unfold σ; linarith
  set ε : ℝ := s₀.re - σ
  have hε0 : 0 < ε := sub_pos.mpr hσs
  have hball : ∀ z ∈ Metric.ball s₀ ε, σ < z.re := by
    intro z hz
    have h1 := (abs_re_le_norm (z - s₀)).trans_lt (mem_ball_iff_norm.1 hz)
    rw [sub_re] at h1
    linarith [neg_abs_le (z.re - s₀.re)]
  set bound : ℝ → ℝ := fun u ↦ |Real.log u| * u ^ (-σ)
  have hbd : IntegrableOn bound (Ioi 1) := integrableOn_abs_log_mul_rpow hσ1
  have hmeas : ∀ z : ℂ, AEStronglyMeasurable
      (fun u : ℝ ↦ cexp (c * u) * (u : ℂ) ^ (-z)) (volume.restrict (Ioi 1)) := by
    intro z
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u hu
    exact ((Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
      continuous_ofReal.continuousAt)).mul (continuousAt_ofReal_cpow_const u (-z)
      (Or.inr (zero_lt_one.trans hu).ne'))).continuousWithinAt
  have hmeas' : AEStronglyMeasurable (fun u : ℝ ↦ cexp (c * u) *
      ((u : ℂ) ^ (-s₀) * Complex.log ↑u * (-1))) (volume.restrict (Ioi 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    exact ((Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
      continuous_ofReal.continuousAt)).mul (((continuousAt_ofReal_cpow_const u (-s₀)
      (Or.inr hu0.ne')).mul ((continuousAt_clog
      (ofReal_mem_slitPlane.2 hu0)).comp continuous_ofReal.continuousAt)).mul
      continuousAt_const)).continuousWithinAt
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z : ℂ ↦ fun u : ℝ ↦ cexp (c * u) * (u : ℂ) ^ (-z))
    (F' := fun z : ℂ ↦ fun u : ℝ ↦
      cexp (c * u) * ((u : ℂ) ^ (-z) * Complex.log ↑u * (-1)))
    (bound := bound) (Metric.ball_mem_nhds s₀ hε0) (Eventually.of_forall hmeas)
    (integrableOn_oscTail hc hs₀) hmeas' ?_ hbd ?_
  · exact hd.2.differentiableAt.differentiableWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu z hz
    exact norm_oscTail_deriv_le hc hu (hball z hz).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu z _
    exact hasDerivAt_oscIntegrand (zero_lt_one.trans hu) z

/-- `oscExt c n` is holomorphic on `re (s + n) > 1`. Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem differentiableAt_oscExt {c : ℂ} {n : ℕ} {s : ℂ} (_hc0 : c ≠ 0) (hc : c.re = 0)
    (hs : 1 < (s + n).re) : DifferentiableAt ℂ (fun z ↦ oscExt c n z) s := by
  have hterm (k : ℕ) : DifferentiableAt ℂ (fun z : ℂ ↦ ascFactor z k / c ^ k) s := by
    have hmul : DifferentiableAt ℂ (fun z : ℂ ↦ ascFactor z k * (c ^ k)⁻¹) s :=
      (differentiable_ascFactor k).differentiableAt.mul_const ((c ^ k)⁻¹ : ℂ)
    refine hmul.congr_of_eventuallyEq ?_
    filter_upwards with z
    rw [div_eq_mul_inv]
  have hsum : DifferentiableAt ℂ
      (fun z ↦ ∑ k ∈ Finset.range n, ascFactor z k / c ^ k) s := by
    refine (DifferentiableAt.sum (𝕜 := ℂ) (E := ℂ) (F := ℂ) (x := s) (u := Finset.range n)
      (A := fun k (z : ℂ) ↦ ascFactor z k / c ^ k) fun k _ ↦ hterm k).congr_of_eventuallyEq ?_
    filter_upwards with z
    simp only [Finset.sum_apply]
  have hmem : s + (n : ℂ) ∈ {w : ℂ | 1 < w.re} := hs
  have htail : DifferentiableAt ℂ (fun z ↦ oscTail c (z + n)) s := by
    have hAt := (differentiableOn_oscTail hc (s + n) hmem).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hmem)
    have hf : DifferentiableAt ℂ (fun z : ℂ ↦ z + (n : ℂ)) s :=
      (differentiableAt_id.add_const (n : ℂ)).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by simp only [id_eq])
    refine (DifferentiableAt.comp (x := s) (f := fun z : ℂ ↦ z + (n : ℂ)) (g := oscTail c)
      hAt hf).congr_of_eventuallyEq ?_
    filter_upwards with z
    simp only [Function.comp_apply]
  have hcoeff : DifferentiableAt ℂ (fun z ↦ ascFactor z n / c ^ n) s := by
    have hmul : DifferentiableAt ℂ (fun z : ℂ ↦ ascFactor z n * (c ^ n)⁻¹) s :=
      (differentiable_ascFactor n).differentiableAt.mul_const ((c ^ n)⁻¹ : ℂ)
    refine hmul.congr_of_eventuallyEq ?_
    filter_upwards with z
    rw [div_eq_mul_inv]
  refine ((((differentiableAt_const (-cexp c / c)).mul hsum).add
    (hcoeff.mul htail))).congr_of_eventuallyEq ?_
  filter_upwards with z
  simp only [oscExt, Pi.add_apply, Pi.mul_apply]

/-- Each fixed-order sine continuation is holomorphic where its tail converges.
Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem differentiableAt_sinTailExt {n : ℕ} {s : ℂ} (hs : 1 < (s + n).re) :
    DifferentiableAt ℂ (sinTailExt n) s := by
  have hI := differentiableAt_oscExt I_ne_zero (by simp [I_re]) hs
  have hN := differentiableAt_oscExt (neg_ne_zero.mpr I_ne_zero) (by simp [I_re]) hs
  refine ((hI.sub hN).div_const (2 * I)).congr_of_eventuallyEq ?_
  filter_upwards with z
  simp only [sinTailExt, Pi.sub_apply]

/-- An order large enough that `re (s + nOf s) > 2`. Synopsis 4.5; `GAPS.md` entry 4.5. -/
@[expose] def nOf (s : ℂ) : ℕ := Nat.floor (2 - s.re) + 1

/-- The defining formula of `nOf`. -/
theorem nOf_def (s : ℂ) : nOf s = Nat.floor (2 - s.re) + 1 := rfl

/-- `re (s + nOf s) > 2`. Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem two_lt_re_add_nOf (s : ℂ) : 2 < (s + nOf s).re := by
  have hlt : 2 - s.re < (nOf s : ℝ) := by simpa [nOf] using Nat.lt_floor_add_one (2 - s.re)
  rw [add_re, natCast_re]
  linarith

/-- The entire continuation of `∫_1^∞ u^{-s} sin u du`. Synopsis 4.5; `GAPS.md` entry 4.5. -/
@[expose] def sinTailEntire (s : ℂ) : ℂ := sinTailExt (nOf s) s

/-- The defining formula of `sinTailEntire`. -/
theorem sinTailEntire_def (s : ℂ) : sinTailEntire s = sinTailExt (nOf s) s := rfl

/-- `sinTailEntire` is entire. Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem differentiable_sinTailEntire : Differentiable ℂ sinTailEntire := by
  intro s₀
  set n : ℕ := nOf s₀
  have hre0 : 2 < (s₀ + n).re := two_lt_re_add_nOf s₀
  set δ : ℝ := ((s₀ + n).re - 1) / 2
  have hδ : 0 < δ := by unfold δ; linarith
  have hAt : DifferentiableAt ℂ (sinTailExt n) s₀ :=
    differentiableAt_sinTailExt (by linarith)
  refine hAt.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs
  have hre : 1 < (s + n).re := by
    have hnorm := (abs_re_le_norm (s - s₀)).trans_lt (mem_ball_iff_norm.1 hs)
    rw [sub_re] at hnorm
    have hlow : s₀.re - δ < s.re := by linarith [neg_abs_le (s.re - s₀.re)]
    rw [add_re, natCast_re]
    unfold δ at hlow
    have hsum : (s₀ + ↑n).re = s₀.re + ↑n := by rw [add_re, natCast_re]
    rw [hsum] at hlow
    linarith
  have hmin : 1 < (s + min (nOf s) n).re := by
    have ha : 1 < (s + nOf s).re := by linarith [two_lt_re_add_nOf s]
    have hb : 1 < (s + n).re := hre
    have hminre : (s + min (nOf s) n).re = min (s + nOf s).re (s + n).re := by
      simp only [add_re, natCast_re, Nat.cast_min, min_add_add_left]
    rw [hminre]
    exact lt_min ha hb
  rw [sinTailEntire]
  exact sinTailExt_eq_of_re hmin

/-- `∫_1^∞ u^{-s} cos u du` is the average of the two exponential tails.
Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem integral_cos_mul_cpow_eq {s : ℂ} (hs : 1 < s.re) :
    ∫ u in Ioi (1 : ℝ), (Real.cos u : ℂ) * (u : ℂ) ^ (-s) =
      (oscTail I s + oscTail (-I) s) / 2 := by
  have hI := integrableOn_oscTail (c := I) (by simp [I_re]) hs
  have hN := integrableOn_oscTail (c := -I) (by simp [I_re]) hs
  have hpt : EqOn (fun u : ℝ ↦ (Real.cos u : ℂ) * (u : ℂ) ^ (-s))
      (fun u : ℝ ↦ (cexp (I * u) * (u : ℂ) ^ (-s) + cexp (-I * u) * (u : ℂ) ^ (-s)) / 2)
      (Ioi 1) := by
    intro u _
    dsimp only
    rw [ofReal_cos, Complex.cos]
    ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_div, integral_add hI hN, oscTail,
    oscTail]

/-- The Laplace integral of `e^t sin(e^t)` converges to `sinTailExt 1` for `re s > 0`.
Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem hasLaplace_expSinExp {s : ℂ} (hs : 0 < s.re) :
    HasLaplace expSinExp s (sinTailExt 1 s) := by
  refine ⟨locallyIntegrableOn_expSinExp, ?_⟩
  have hint := integrableOn_cos_mul_cpow_sub hs
  have hpow : -s - 1 = -(s + 1) := by ring
  have hcosInt : IntegrableOn (fun u : ℝ ↦ (Real.cos u : ℂ) * (u : ℂ) ^ (-(s + 1))) (Ioi 1) := by
    simpa [hpow] using hint
  have hval : (Real.cos 1 : ℂ) - 0 -
      s * ∫ u in Ioi (1 : ℝ), (Real.cos u : ℂ) * (u : ℂ) ^ (-(s + 1)) = sinTailExt 1 s := by
    rw [sub_zero, integral_cos_mul_cpow_eq (by simp only [add_re, one_re]; linarith),
      sinTailExt_one]
    ring_nf
  have hlim : Tendsto (fun R : ℝ ↦ ∫ u in (1 : ℝ)..R, (u : ℂ) ^ (-s) * (Real.sin u : ℂ))
      atTop (𝓝 (sinTailExt 1 s)) := by
    refine Tendsto.congr' ?_ (hval ▸ ((tendsto_const_nhds.sub (tendsto_cos_mul_cpow_zero hs)).sub
      ((intervalIntegral_tendsto_integral_Ioi (1 : ℝ) hcosInt tendsto_id).const_mul s)))
    filter_upwards [eventually_ge_atTop 1] with R hR
    simp only [id_eq]
    have hI := intervalIntegral_cpow_mul_sin one_pos hR s
    rw [ofReal_one, one_cpow, hpow] at hI
    rw [hI]
    ring_nf
  refine (hlim.comp Real.tendsto_exp_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  exact (intervalIntegral_expSinExp s hT).symm

/-- The Laplace integral of `e^t sin(e^t)` converges for every `re s > 0`.
Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem laplaceConvergent_expSinExp_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    LaplaceConvergent expSinExp s :=
  (hasLaplace_expSinExp hs).laplaceConvergent

/-- `R_n = 2 π (n + 1)`. Synopsis 4.5; `GAPS.md` entry 4.5. -/
@[expose] def cosOneRadius (n : ℕ) : ℝ := ↑(n + 1) * (2 * Real.pi)

/-- The defining formula of `cosOneRadius`. -/
theorem cosOneRadius_def (n : ℕ) : cosOneRadius n = ↑(n + 1) * (2 * Real.pi) := rfl

/-- `1 ≤ R_n`. Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem one_le_cosOneRadius (n : ℕ) : 1 ≤ cosOneRadius n := by
  have hn : (1 : ℝ) ≤ ↑(n + 1) := by exact_mod_cast Nat.le_add_left 1 n
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  calc (1 : ℝ) ≤ 2 * Real.pi := by nlinarith [Real.two_le_pi]
    _ = 1 * (2 * Real.pi) := by ring
    _ ≤ ↑(n + 1) * (2 * Real.pi) := mul_le_mul_of_nonneg_right hn hpi

/-- `R_n → ∞`. Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem tendsto_cosOneRadius_atTop : Tendsto cosOneRadius atTop atTop := by
  refine Tendsto.atTop_mul_const (mul_pos two_pos Real.pi_pos) ?_
  exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)

/-- On `(-1, 0)` the partial integrals of `u^{-x} sin u` diverge.
Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem not_laplaceConvergent_expSinExp_of_Ioo {x : ℝ} (hx : -1 < x) (hx0 : x < 0) :
    ¬ LaplaceConvergent expSinExp x := by
  intro hconv
  obtain ⟨Lcos, hLcos⟩ := tendsto_intervalIntegral_cos_cpow (s := (x : ℂ) + 1)
    (by simp only [add_re, one_re, ofReal_re]; linarith)
  have hpow : (-x : ℂ) - 1 = -((x : ℂ) + 1) := by ring
  have hRtop := tendsto_cosOneRadius_atTop
  have hC : Tendsto (fun n ↦ ∫ u in (1 : ℝ)..cosOneRadius n,
      (Real.cos u : ℂ) * (u : ℂ) ^ (-(x : ℂ) - 1)) atTop (𝓝 Lcos) := by
    refine (hLcos.comp hRtop).congr fun n ↦ ?_
    simp only [Function.comp_apply]
    rw [← hpow]
  set Iseq : ℕ → ℂ := fun n ↦ ∫ u in (1 : ℝ)..cosOneRadius n,
    (u : ℂ) ^ (-x : ℂ) * (Real.sin u : ℂ)
  have hId (n : ℕ) : Iseq n + (cosOneRadius n : ℂ) ^ (-x : ℂ) =
      (Real.cos 1 : ℂ) - (x : ℂ) * ∫ u in (1 : ℝ)..cosOneRadius n,
        (Real.cos u : ℂ) * (u : ℂ) ^ (-(x : ℂ) - 1) := by
    have hcos : Real.cos (cosOneRadius n) = 1 := by
      simpa [cosOneRadius] using Real.cos_nat_mul_two_pi (n + 1)
    have hI := intervalIntegral_cpow_mul_sin one_pos (one_le_cosOneRadius n) (x : ℂ)
    have hcosC : (Real.cos (cosOneRadius n) : ℂ) = 1 := by rw [hcos, ofReal_one]
    rw [ofReal_one, one_cpow, mul_one, hcosC, one_mul] at hI
    calc Iseq n + (cosOneRadius n : ℂ) ^ (-x : ℂ) =
        ((Real.cos 1 : ℂ) - (cosOneRadius n : ℂ) ^ (-x : ℂ) -
          (x : ℂ) * ∫ u in (1 : ℝ)..cosOneRadius n,
            (Real.cos u : ℂ) * (u : ℂ) ^ (-(x : ℂ) - 1)) +
          (cosOneRadius n : ℂ) ^ (-x : ℂ) := by simp only [Iseq]; rw [hI]
      _ = (Real.cos 1 : ℂ) - (x : ℂ) * ∫ u in (1 : ℝ)..cosOneRadius n,
            (Real.cos u : ℂ) * (u : ℂ) ^ (-(x : ℂ) - 1) := by ring
  have hIlim : Tendsto Iseq atTop (𝓝 (laplace expSinExp x)) := by
    have hlog := Real.tendsto_log_atTop.comp hRtop
    refine (hconv.hasLaplace.tendsto.comp hlog).congr fun n ↦ ?_
    have hT : 0 ≤ Real.log (cosOneRadius n) := Real.log_nonneg (one_le_cosOneRadius n)
    simp only [Function.comp_apply]
    rw [intervalIntegral_expSinExp (x : ℂ) hT,
      Real.exp_log (lt_of_lt_of_le one_pos (one_le_cosOneRadius n))]
  have hsum := (tendsto_const_nhds.sub (hC.const_mul (x : ℂ))).congr fun n ↦ (hId n).symm
  have hboundary := hsum.sub hIlim
  have hnorm : Tendsto (fun n ↦ ‖(cosOneRadius n : ℂ) ^ (-x : ℂ)‖) atTop atTop := by
    refine ((tendsto_rpow_atTop (neg_pos.2 hx0)).comp hRtop).congr fun n ↦ ?_
    simp only [Function.comp_apply]
    have hre : (-x : ℝ) = (-(x : ℂ)).re := by simp [neg_re, ofReal_re]
    rw [hre, ← norm_cpow_eq_rpow_re_of_pos (lt_of_lt_of_le one_pos (one_le_cosOneRadius n))]
  have hbad := hboundary.norm
  simp only [add_sub_cancel_left] at hbad
  exact not_tendsto_nhds_of_tendsto_atTop hnorm _ hbad

/-- The Laplace integral of `e^t sin(e^t)` diverges at every real `x < 0`.
Synopsis 4.5; `GAPS.md` entry 4.5. -/
theorem not_laplaceConvergent_expSinExp_of_neg {x : ℝ} (hx : x < 0) :
    ¬ LaplaceConvergent expSinExp x := by
  by_cases h : -1 < x
  · exact not_laplaceConvergent_expSinExp_of_Ioo h hx
  · intro hconv
    have hre : (x : ℂ).re < ((-1 / 2 : ℝ) : ℂ).re := by
      simp only [ofReal_re]
      linarith
    exact not_laplaceConvergent_expSinExp_of_Ioo (by norm_num) (by norm_num)
      (hconv.of_re_lt hre)

/-- **The abscissa of holomorphy can lie below `σ_c` without positivity** (ABHN, Example 1.5.2,
p. 32): `f(t) = e^t sin e^t` has `σ_c = 0`, while its Laplace transform extends to an entire
function. Synopsis 4.5. -/
theorem laplaceAbscissaOfConv_exp_mul_sin_exp :
    laplaceAbscissaOfConv (fun t : ℝ ↦ ((Real.exp t * Real.sin (Real.exp t) : ℝ) : ℂ)) = 0 := by
  apply le_antisymm
  · refine laplaceAbscissaOfConv_le_of_forall_lt (a := (0 : EReal)) fun x hx ↦ ?_
    exact laplaceConvergent_expSinExp_of_re_pos (by simpa using (EReal.coe_lt_coe_iff.mp hx))
  · rw [laplaceAbscissaOfConv_def]
    refine le_sInf fun y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := hy
    have hx0 : 0 ≤ x := by
      by_contra hlt
      exact not_laplaceConvergent_expSinExp_of_neg (lt_of_not_ge hlt) hx
    exact EReal.coe_le_coe_iff.mpr hx0

/-- The Laplace transform of `e^t sin e^t` extends from `re s > 0` to an entire function (ABHN,
Example 1.5.2, p. 32). Synopsis 4.5. -/
theorem exists_differentiable_eq_laplace_exp_mul_sin_exp :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ s : ℂ, 0 < s.re →
      G s = laplace (fun t : ℝ ↦ ((Real.exp t * Real.sin (Real.exp t) : ℝ) : ℂ)) s := by
  refine ⟨sinTailEntire, differentiable_sinTailEntire, fun s hs ↦ ?_⟩
  have hn : 1 ≤ nOf s := Nat.le_add_left 1 (Nat.floor (2 - s.re))
  have hre : 1 < (s + min (nOf s) 1).re := by
    rw [min_eq_right hn, add_re, natCast_re, Nat.cast_one]
    linarith
  rw [sinTailEntire, sinTailExt_eq_of_re hre]
  exact (hasLaplace_expSinExp hs).laplace_eq.symm

end SFIT.Laplace
