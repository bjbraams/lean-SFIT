/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Stieltjes.Convergence
public import SFIT.Stieltjes.LaplaceIntegral
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import DLMF.AlgebraicAnalytic.Transforms.MellinHilbertStieltjes
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Topology.Order.IsLocallyClosed
import TauCeti.Analysis.Complex.SlitPlane

/-!
# Holomorphy and Laplace representations of the Stieltjes transform

GAPS entries 9.1 and 9.2, Synopsis 9.1 and 9.2. For real `ρ > 0`, the derivative formula
`hasDerivAt_stieltjesTransform` on the slit plane extends to all orders in
`iteratedDeriv_stieltjesTransform`. The iterated Laplace representation
`stieltjesTransform_eq_integral_laplace` holds on the right half-plane.
Zayed, Theorem 8.3, p. 178, (8.4), pp. 180–181 and (8.10), p. 184.

For `ρ = 1` and absolutely convergent integrals the holomorphy, the derivative formula and the
iterated Laplace representation are imported from lean-DLMF
(`DLMF.AlgebraicAnalytic.differentiableOn_stieltjesTransform`,
`DLMF.AlgebraicAnalytic.iteratedDeriv_stieltjesTransform`,
`DLMF.AlgebraicAnalytic.stieltjesTransform_eq_laplace_laplace`), through the bridge
`SFIT.Stieltjes.stieltjesTransform_one_eq_dlmf`.
-/

public section

open MeasureTheory Filter Set Complex Asymptotics
open scoped Real Topology ENNReal NNReal Nat

namespace SFIT.Stieltjes
/-! ### `ρ = 1`, absolute convergence (synopsis 9.1, 9.2) -/
/-- Synopsis 9.1 for `ρ = 1` under absolute convergence: if `∫_0^∞ |f(t)|/(s₀ + t) dt < ∞` for one
`s₀ > 0`, then `S f` is holomorphic on the slit plane. GAPS entry 9.1; Zayed, Theorem 8.3,
p. 178. -/
theorem differentiableOn_stieltjesTransform_one {f : ℝ → ℂ} {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hf : IntegrableOn (fun t : ℝ => f t / (s₀ + t)) (Ioi 0)) :
    DifferentiableOn ℂ (stieltjesTransform 1 f) slitPlane :=
  (DLMF.AlgebraicAnalytic.differentiableOn_stieltjesTransform hs₀ hf).congr fun _ hz =>
    stieltjesTransform_one_eq_dlmf (integrableOn_div_add_of_mem_slitPlane hs₀ hf hz)
/-- Synopsis 9.1 for `ρ = 1` under absolute convergence: on the slit plane,
`(dᵐ/dsᵐ) S f(s) = (-1)ᵐ m! ∫_0^∞ f(t)/(s + t)^{m+1} dt`. GAPS entry 9.1; Zayed, (8.10),
p. 184. -/
theorem iteratedDeriv_stieltjesTransform_one {f : ℝ → ℂ} {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hf : IntegrableOn (fun t : ℝ => f t / (s₀ + t)) (Ioi 0)) (m : ℕ) {s : ℂ}
    (hs : s ∈ slitPlane) :
    iteratedDeriv m (stieltjesTransform 1 f) s =
      (-1) ^ m * (m ! : ℂ) * ∫ t in Ioi (0 : ℝ), f t / (s + t) ^ (m + 1) := by
  have he : stieltjesTransform 1 f =ᶠ[𝓝 s] DLMF.AlgebraicAnalytic.stieltjesTransform f :=
    Filter.eventually_of_mem (isOpen_slitPlane.mem_nhds hs) fun z hz =>
      stieltjesTransform_one_eq_dlmf (integrableOn_div_add_of_mem_slitPlane hs₀ hf hz)
  rw [he.iteratedDeriv_eq, DLMF.AlgebraicAnalytic.iteratedDeriv_stieltjesTransform hs₀ hf m hs]
/-- Synopsis 9.2 for `ρ = 1` under absolute convergence: if `f` is locally integrable on
`[0, ∞)` and `∫_0^∞ |f(t)|/(1 + t) dt < ∞`, then `S f = 𝓛(𝓛 f)` for `Re s > 0`:
`S f(s) = ∫_0^∞ e^{-sx} ∫_0^∞ e^{-xt} f(t) dt dx`. GAPS entry 9.2; Debnath–Bhatta,
(9.7.1)–(9.7.2), p. 419. -/
theorem stieltjesTransform_one_eq_laplace_laplace {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0))
    (hconv : IntegrableOn (fun t : ℝ => f t / (1 + t)) (Ioi 0)) {s : ℂ} (hs : 0 < s.re) :
    stieltjesTransform 1 f s =
      ∫ x in Ioi (0 : ℝ), cexp (-s * x) * ∫ t in Ioi (0 : ℝ), cexp (-(x : ℂ) * t) * f t := by
  have hconv' : IntegrableOn (fun t : ℝ => f t / ((1 : ℝ) + t)) (Ioi 0) := by
    simpa only [ofReal_one] using hconv
  rw [stieltjesTransform_one_eq_dlmf (integrableOn_div_add_of_mem_slitPlane one_pos hconv'
      (Or.inl hs)), DLMF.AlgebraicAnalytic.stieltjesTransform_eq_laplace_laplace hf hconv hs]
  rfl
/-- Synopsis 9.1: the Dirac mass at `0` (the function `α = 𝟙_{(0, ∞)}`) has
`S_ρ δ₀(s) = s^{-ρ}`, for every `ρ` and `s`. GAPS entry 9.1; Zayed, §8.3, p. 178. -/
theorem hasStieltjesTransformMeasure_dirac_zero (ρ s : ℂ) :
    HasStieltjesTransformMeasure ρ (Measure.dirac 0) s (s ^ (-ρ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  classical
  simp only [setIntegral_dirac, mem_Icc, le_refl, hR, and_self, ↓reduceIte, ofReal_zero,
    add_zero]

/-- GAPS entry 9.1, synopsis 9.1. Kernel ratio `ρ (s - s₀) (s₀ + t)^{ρ - 1} (s + t)^{-ρ - 1}`. -/
private noncomputable abbrev kernelRatio (ρ : ℝ) (s₀ s : ℂ) (t : ℝ) : ℂ :=
  ((ρ : ℂ) * (s - s₀)) * ((s₀ + t) ^ ((ρ : ℂ) - 1) * (s + t) ^ ((-ρ : ℂ) - 1))
/-- GAPS entry 9.1, synopsis 9.1. Partial integral `β(t) = ∫_0^t (s₀ + u)^{-ρ} f(u) du`. -/
private noncomputable abbrev partialWeighted (ρ : ℝ) (s₀ : ℂ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..t, (s₀ + u) ^ (-ρ : ℂ) * f u
/-- GAPS entry 9.1, synopsis 9.1. Derivative in `s` of `kernelRatio`. -/
private noncomputable abbrev kernelRatioDeriv (ρ : ℝ) (s₀ s : ℂ) (t : ℝ) : ℂ :=
  ((ρ : ℂ) * (s₀ + t) ^ ((ρ : ℂ) - 1)) * ((s + t) ^ ((-ρ : ℂ) - 1) +
    (s - s₀) * (((-ρ : ℂ) - 1) * (s + t) ^ (((-ρ : ℂ) - 1) - 1)))
/-- GAPS entry 9.1, synopsis 9.1. Weight `(s₀ + t)^ρ (s + t)^{-ρ - 1}` for order `ρ + 1`. -/
private noncomputable abbrev succWeight (ρ : ℝ) (s₀ s : ℂ) (t : ℝ) : ℂ :=
  (s₀ + t) ^ (ρ : ℂ) * (s + t) ^ ((-ρ : ℂ) - 1)
/-- GAPS entry 9.1, synopsis 9.1. Real derivative of `succWeight`. -/
private noncomputable abbrev succWeightDeriv (ρ : ℝ) (s₀ s : ℂ) (t : ℝ) : ℂ :=
  (ρ : ℂ) * (s₀ + t) ^ ((ρ : ℂ) - 1) * (s + t) ^ ((-ρ : ℂ) - 1) +
    (s₀ + t) ^ (ρ : ℂ) * (((-ρ : ℂ) - 1) * (s + t) ^ (((-ρ : ℂ) - 1) - 1))
/-- GAPS entry 9.1, synopsis 9.1. `(-ρ) - 1 = -(ρ + 1)` as complex numbers. -/
private theorem neg_rho_sub_one_eq (ρ : ℝ) : (-ρ : ℂ) - 1 = ((-(ρ + 1) : ℝ) : ℂ) := by
  simp only [sub_eq_add_neg, ← ofReal_one, ← ofReal_neg, ← ofReal_add]; congr 1; ring
/-- GAPS entry 9.1, synopsis 9.1. `((-ρ) - 1) - 1 = -(ρ + 2)` as complex numbers. -/
private theorem neg_rho_sub_two_eq (ρ : ℝ) : ((-ρ : ℂ) - 1) - 1 = ((-(ρ + 2) : ℝ) : ℂ) := by
  simp only [sub_eq_add_neg, ← ofReal_one, ← ofReal_neg, ← ofReal_add]; congr 1; ring
/-- GAPS entry 9.1, synopsis 9.1. `S_ρ f(s) = L - ∫ kernelRatio(s, t) β(t) dt` on the slit plane. -/
private theorem stieltjesTransform_eq_sub_integral_kernel {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) {s₀ L : ℂ} (h : HasStieltjesTransform ρ f s₀ L)
    (hs₀ : s₀ ∈ slitPlane) {s : ℂ} (hs : s ∈ slitPlane) : stieltjesTransform ρ f s =
      L - ∫ t in Ioi (0 : ℝ), kernelRatio ρ s₀ s t * partialWeighted ρ s₀ f t := by
  set β : ℝ → ℂ := partialWeighted ρ s₀ f
  have hβ : Tendsto β atTop (𝓝 L) := hasStieltjesTransform_tendsto_mul h
  have hint := integrableOn_kernel_ratio_partial hρ hf hs₀ hs hβ
  have hrest := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hboundary := (tendsto_kernel_ratio (s := s) (s₀ := s₀) ρ).mul hβ
  have hL : HasStieltjesTransform ρ f s (L -
      ∫ t in Ioi (0 : ℝ), kernelRatio ρ s₀ s t * β t) := by
    rw [hasStieltjesTransform_iff]
    refine Tendsto.congr' ?_ (by simpa [one_mul] using hboundary.sub hrest)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [intervalIntegral.integral_congr fun _ _ => smul_eq_mul _ _]
    exact (intervalIntegral_kernel_ratio hf hs hs₀ hR).symm
  exact hL.stieltjesTransform_eq
/-- GAPS entry 9.1, synopsis 9.1. Complex derivative of the kernel ratio in `s`. -/
private theorem hasDerivAt_kernelRatio {s s₀ : ℂ} (hs : s ∈ slitPlane) {ρ : ℝ} {t : ℝ}
    (ht : 0 ≤ t) : HasDerivAt (fun z => kernelRatio ρ s₀ z t) (kernelRatioDeriv ρ s₀ s t) s := by
  have hsub : HasDerivAt (fun z : ℂ => z - s₀) (1 : ℂ) s := (hasDerivAt_id' s).sub_const s₀
  have hpow : HasDerivAt (fun z : ℂ => (z + t) ^ ((-ρ : ℂ) - 1))
      (((-ρ : ℂ) - 1) * (s + t) ^ (((-ρ : ℂ) - 1) - 1)) s :=
    (((hasDerivAt_id' s).add_const (t : ℂ)).cpow_const
      (by simpa [add_comm] using TauCeti.ofReal_add_mem_slitPlane hs ht)).congr_deriv (mul_one _)
  refine (((hsub.mul hpow).const_mul ((ρ : ℂ) * (s₀ + t) ^ ((ρ : ℂ) - 1))).congr_deriv
      (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun z => by
    simp only [Pi.mul_apply]; ring)
/-- GAPS entry 9.1, synopsis 9.1. `kernelRatioDeriv = -ρ · succWeightDeriv`. -/
private theorem kernelRatioDeriv_eq_neg_mul_succWeightDeriv {ρ : ℝ} {s s₀ : ℂ}
    (hs : s ∈ slitPlane) (hs₀ : s₀ ∈ slitPlane) {t : ℝ} (ht : 0 ≤ t) :
    kernelRatioDeriv ρ s₀ s t = (-ρ : ℂ) * succWeightDeriv ρ s₀ s t := by
  set A : ℂ := s₀ + ↑t with hAe; set B : ℂ := s + ↑t with hBe
  have hA : A ≠ 0 := slitPlane_ne_zero
    (by simpa [hAe, add_comm] using TauCeti.ofReal_add_mem_slitPlane hs₀ ht)
  have hB : B ≠ 0 := slitPlane_ne_zero
    (by simpa [hBe, add_comm] using TauCeti.ofReal_add_mem_slitPlane hs ht)
  have hBA : s - s₀ = B - A := by simp only [hAe, hBe]; ring
  have hBα : B ^ (1 : ℂ) * B ^ (((-ρ : ℂ) - 1) - 1) = B ^ ((-ρ : ℂ) - 1) := by
    rw [← cpow_add (1 : ℂ) (((-ρ : ℂ) - 1) - 1) hB]; congr 1; ring
  have hAρ : A ^ ((ρ : ℂ) - 1) * A ^ (1 : ℂ) = A ^ (ρ : ℂ) := by
    rw [← cpow_add ((ρ : ℂ) - 1) (1 : ℂ) hA]; congr 1; ring
  rw [cpow_one] at hBα hAρ
  simp only [kernelRatioDeriv, succWeightDeriv, ← hAe, ← hBe, hBA, ← hBα, ← hAρ]; ring
/-- GAPS entry 9.1, synopsis 9.1. A convergent partial-integral path is bounded on `[0, ∞)`. -/
private theorem exists_norm_le_partialWeighted {ρ : ℝ} {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) {s₀ : ℂ} (hs₀ : s₀ ∈ slitPlane) {L : ℂ}
    (hL : Tendsto (partialWeighted ρ s₀ f) atTop (𝓝 L)) :
    ∃ M, 0 ≤ M ∧ ∀ t, 0 ≤ t → ‖partialWeighted ρ s₀ f t‖ ≤ M := by
  have hcont : ContinuousOn (partialWeighted ρ s₀ f) (Ici 0) := continuousOn_integral_Ici
    (hf.continuousOn_mul (continuousOn_add_ofReal_cpow (c := (-ρ : ℂ)) hs₀) isLocallyClosed_Ici)
  obtain ⟨A, hA⟩ := eventually_atTop.mp (hL.eventually
    (Metric.ball_mem_nhds L (zero_lt_one : (0 : ℝ) < 1)))
  obtain ⟨M0, hM0⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) (max A 0))).exists_bound_of_continuousOn
      (hcont.mono Icc_subset_Ici_self)
  refine ⟨max M0 (‖L‖ + 1), le_trans (by positivity) (le_max_right _ _), fun t ht => ?_⟩
  by_cases htT : t ≤ max A 0
  · exact (hM0 t ⟨ht, htT⟩).trans (le_max_left _ _)
  · have hdist : ‖partialWeighted ρ s₀ f t - L‖ < 1 := by
      rw [← dist_eq_norm]; exact hA t ((le_max_left A 0).trans (le_of_lt (not_le.mp htT)))
    have hnorm : ‖partialWeighted ρ s₀ f t‖ ≤ ‖partialWeighted ρ s₀ f t - L‖ + ‖L‖ := by
      simpa [sub_add_cancel] using norm_add_le (partialWeighted ρ s₀ f t - L) L
    exact (hnorm.trans (by linarith [hdist])).trans (le_max_right _ _)
/-- GAPS entry 9.1, synopsis 9.1. On a ball in the slit plane, `‖(z + t)^γ‖ ≤ c^γ (1 + t)^γ`. -/
private theorem norm_add_cpow_le_ball {s : ℂ} {γ : ℝ} (hγ : γ ≤ 0) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ w ∈ Metric.ball s c, ∀ x : ℝ≥0, c * (1 + (x : ℝ)) ≤ ‖w + (x : ℝ)‖) {ε : ℝ}
    (hε : ε ≤ c) {z : ℂ} (hz : z ∈ Metric.ball s ε) {t : ℝ} (ht : 0 ≤ t) :
    ‖(z + t) ^ (γ : ℂ)‖ ≤ c ^ γ * (1 + t) ^ γ := by
  have hzc : z ∈ Metric.ball s c := Metric.ball_subset_ball hε hz
  have hle : c * (1 + t) ≤ ‖z + (t : ℂ)‖ := by exact hlow z hzc ⟨t, ht⟩
  rw [norm_cpow_real]
  exact (Real.rpow_le_rpow_of_nonpos (mul_pos hc (by positivity)) hle hγ).trans_eq
    (Real.mul_rpow hc.le (by positivity))
/-- GAPS entry 9.1, synopsis 9.1. Pointwise `(1 + t)^{-2}` bound for `kernelRatioDeriv * β`. -/
private theorem norm_kernelRatioDeriv_mul_le {ρ : ℝ} (hρ : 0 < ρ) {s₀ z : ℂ} {t : ℝ}
    (ht : 0 ≤ t) {K0 K1 K2 M B : ℝ} (hK0 : 0 ≤ K0) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hB : 0 ≤ B)
    (h0 : ‖(s₀ + t) ^ ((ρ : ℂ) - 1)‖ ≤ K0 * (1 + t) ^ (ρ - 1))
    (h1 : ‖(z + t) ^ ((-ρ : ℂ) - 1)‖ ≤ K1 * (1 + t) ^ (-(ρ + 1)))
    (h2 : ‖(z + t) ^ (((-ρ : ℂ) - 1) - 1)‖ ≤ K2 * (1 + t) ^ (-(ρ + 2)))
    (hz : ‖z - s₀‖ ≤ B) {β : ℂ} (hβ : ‖β‖ ≤ M) : ‖kernelRatioDeriv ρ s₀ z t * β‖ ≤
      ρ * K0 * M * (K1 + B * (ρ + 1) * K2) * (1 + t) ^ (-2 : ℝ) := by
  have hαn : ‖(-ρ : ℂ) - 1‖ = ρ + 1 := by rw [neg_rho_sub_one_eq, Complex.norm_real,
    Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith : 0 < ρ + 1)]
  set a : ℝ := (1 + t) ^ (-(ρ + 1))
  have h2' : ‖(z + t) ^ (((-ρ : ℂ) - 1) - 1)‖ ≤ K2 * a := h2.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith [ht]) (by linarith))
      hK2)
  have hterm : ‖(z - s₀) * (((-ρ : ℂ) - 1) * (z + t) ^ (((-ρ : ℂ) - 1) - 1))‖ ≤
      B * (ρ + 1) * K2 * a := by
    rw [norm_mul, norm_mul, hαn]
    refine (mul_le_mul_of_nonneg_right hz (by positivity)).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2' (by positivity))
      (by positivity)).trans_eq (by ring)
  have hsum : ‖(z + t) ^ ((-ρ : ℂ) - 1) + (z - s₀) * (((-ρ : ℂ) - 1) *
      (z + t) ^ (((-ρ : ℂ) - 1) - 1))‖ ≤ (K1 + B * (ρ + 1) * K2) * a :=
    (norm_add_le _ _).trans ((add_le_add h1 hterm).trans_eq (by dsimp only [a]; ring))
  have hp : ‖(ρ : ℂ) * (s₀ + t) ^ ((ρ : ℂ) - 1)‖ ≤ ρ * K0 * (1 + t) ^ (ρ - 1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ.le]
    exact (mul_le_mul_of_nonneg_left h0 hρ.le).trans_eq (by ring)
  have hpow : (1 + t) ^ (ρ - 1) * a = (1 + t) ^ (-2 : ℝ) := by
    rw [← Real.rpow_add (by linarith [ht] : (0 : ℝ) < 1 + t)]; exact congrArg _ (by ring)
  rw [kernelRatioDeriv, norm_mul, norm_mul]
  calc ‖(ρ : ℂ) * (s₀ + t) ^ ((ρ : ℂ) - 1)‖ * ‖(z + t) ^ ((-ρ : ℂ) - 1) + (z - s₀) *
        (((-ρ : ℂ) - 1) * (z + t) ^ (((-ρ : ℂ) - 1) - 1))‖ * ‖β‖
      ≤ (ρ * K0 * (1 + t) ^ (ρ - 1)) * ((K1 + B * (ρ + 1) * K2) * a) * M :=
        mul_le_mul (mul_le_mul hp hsum (norm_nonneg _) (by positivity)) hβ (norm_nonneg _)
          (by positivity)
    _ = ρ * K0 * M * (K1 + B * (ρ + 1) * K2) * ((1 + t) ^ (ρ - 1) * a) := by ring
    _ = ρ * K0 * M * (K1 + B * (ρ + 1) * K2) * (1 + t) ^ (-2 : ℝ) := by rw [hpow]
/-- GAPS entry 9.1, synopsis 9.1. A local `(1 + t)^{-2}` dominant for `kernelRatioDeriv * β`. -/
private theorem exists_kernelRatioDeriv_bound {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) {s₀ L s : ℂ} (h : HasStieltjesTransform ρ f s₀ L)
    (hs₀ : s₀ ∈ slitPlane) (hs : s ∈ slitPlane) :
    ∃ ε > 0, ∃ C : ℝ, 0 ≤ C ∧ Metric.ball s ε ⊆ slitPlane ∧
      IntegrableOn (fun t : ℝ => C * (1 + t) ^ (-2 : ℝ)) (Ioi 0) ∧
      ∀ z ∈ Metric.ball s ε, ∀ t, 0 < t →
        ‖kernelRatioDeriv ρ s₀ z t * partialWeighted ρ s₀ f t‖ ≤ C * (1 + t) ^ (-2 : ℝ) := by
  obtain ⟨c, hc, hlow⟩ := TauCeti.exists_pos_forall_mem_ball_mul_one_add_le_norm_add hs
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (isOpen_slitPlane.mem_nhds hs)
  obtain ⟨K0, hK0, hle0⟩ := exists_norm_add_cpow_le_rpow hs₀ (ρ - 1)
  obtain ⟨M, hM, hβ⟩ := exists_norm_le_partialWeighted hf hs₀ (hasStieltjesTransform_tendsto_mul h)
  let ε : ℝ := min c r; let K1 : ℝ := c ^ (-(ρ + 1)); let K2 : ℝ := c ^ (-(ρ + 2))
  let B : ℝ := ε + ‖s - s₀‖; let C : ℝ := ρ * K0 * M * (K1 + B * (ρ + 1) * K2)
  have hε : 0 < ε := lt_min hc hr; have hC : 0 ≤ C := by simp only [C, K1, K2]; positivity
  have hbase : IntegrableOn (fun t : ℝ => (1 + t) ^ (-2 : ℝ)) (Ioi 0) := by
    simpa [add_comm] using integrableOn_add_rpow_Ioi_of_lt (a := -2) (m := 1) (c := 0)
      (by norm_num) (by norm_num)
  refine ⟨ε, hε, C, hC, (Metric.ball_subset_ball (min_le_right c r)).trans hsub, ?_,
      fun z hz t ht => ?_⟩
  · unfold IntegrableOn; exact hbase.integrable.const_mul C
  · have ht0 : 0 ≤ t := ht.le
    have h0 := hle0 t ht0; rw [ofReal_sub, ofReal_one] at h0
    have h1 := norm_add_cpow_le_ball (γ := -(ρ + 1)) (by linarith) hc hlow (min_le_left c r) hz ht0
    have h2 := norm_add_cpow_le_ball (γ := -(ρ + 2)) (by linarith) hc hlow (min_le_left c r) hz ht0
    rw [← neg_rho_sub_one_eq] at h1; rw [← neg_rho_sub_two_eq] at h2
    have hBz : ‖z - s₀‖ ≤ B := by
      have htri := norm_add_le (z - s) (s - s₀); rw [sub_add_sub_cancel] at htri
      exact htri.trans (add_le_add_left
        (le_of_lt (by simpa [dist_eq_norm] using Metric.mem_ball.mp hz)) _)
    exact norm_kernelRatioDeriv_mul_le hρ ht0 hK0 (Real.rpow_nonneg hc.le _)
      (Real.rpow_nonneg hc.le _) (add_nonneg hε.le (norm_nonneg _)) h0 h1 h2 hBz (hβ t ht0)
/-- GAPS entry 9.1, synopsis 9.1. Differentiate `∫ kernelRatio(z, t) β(t) dt` in the slit plane. -/
private theorem integral_kernelRatio_hasDerivAt {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) {s₀ L s : ℂ} (h : HasStieltjesTransform ρ f s₀ L)
    (hs₀ : s₀ ∈ slitPlane) (hs : s ∈ slitPlane) :
    IntegrableOn (fun t => kernelRatioDeriv ρ s₀ s t * partialWeighted ρ s₀ f t) (Ioi 0) ∧
      HasDerivAt (fun z => ∫ t in Ioi (0 : ℝ), kernelRatio ρ s₀ z t * partialWeighted ρ s₀ f t)
        (∫ t in Ioi (0 : ℝ), kernelRatioDeriv ρ s₀ s t * partialWeighted ρ s₀ f t) s := by
  obtain ⟨ε, hε, C, _, hball, hintC, hle⟩ := exists_kernelRatioDeriv_bound hρ hf h hs₀ hs
  have hβc : ContinuousOn (partialWeighted ρ s₀ f) (Ici 0) := continuousOn_integral_Ici
    (hf.continuousOn_mul (continuousOn_add_ofReal_cpow (c := (-ρ : ℂ)) hs₀) isLocallyClosed_Ici)
  have hK {z : ℂ} (hz : z ∈ slitPlane) : ContinuousOn (fun t =>
      kernelRatio ρ s₀ z t * partialWeighted ρ s₀ f t) (Ioi 0) :=
    (((continuousOn_const.mul ((continuousOn_add_ofReal_cpow (c := (ρ : ℂ) - 1) hs₀).mul
      (continuousOn_add_ofReal_cpow (c := (-ρ : ℂ) - 1) hz))).mul hβc).mono Ioi_subset_Ici_self)
  have hKd {z : ℂ} (hz : z ∈ slitPlane) : ContinuousOn (fun t =>
      kernelRatioDeriv ρ s₀ z t * partialWeighted ρ s₀ f t) (Ioi 0) :=
    ((((continuousOn_const.mul (continuousOn_add_ofReal_cpow (c := (ρ : ℂ) - 1) hs₀)).mul
      ((continuousOn_add_ofReal_cpow (c := (-ρ : ℂ) - 1) hz).add
        ((continuousOn_const.sub continuousOn_const).mul (continuousOn_const.mul
          (continuousOn_add_ofReal_cpow (c := ((-ρ : ℂ) - 1) - 1) hz))))).mul hβc).mono
      Ioi_subset_Ici_self)
  have hmeas : ∀ᶠ z in 𝓝 s, AEStronglyMeasurable (fun t => kernelRatio ρ s₀ z t *
      partialWeighted ρ s₀ f t) (volume.restrict (Ioi 0)) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hs] with z hz
    exact (hK hz).aestronglyMeasurable measurableSet_Ioi
  have hint0 : Integrable (fun t => kernelRatio ρ s₀ s t * partialWeighted ρ s₀ f t)
      (volume.restrict (Ioi 0)) := (integrableOn_kernel_ratio_partial hρ hf hs₀ hs
      (hasStieltjesTransform_tendsto_mul h)).integrable
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s hε)
    hmeas hint0 ((hKd hs).aestronglyMeasurable measurableSet_Ioi)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      intro z hz; exact hle z hz t ht)
    (by unfold IntegrableOn at hintC; exact hintC)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      intro z hz
      exact (hasDerivAt_kernelRatio (hball hz) ht.le).mul_const (partialWeighted ρ s₀ f t))
  refine ⟨?_, hmain.2⟩; unfold IntegrableOn; exact hmain.1
/-- GAPS entry 9.1, synopsis 9.1. Integration by parts for the order-`ρ + 1` kernel on `[0, R]`. -/
private theorem intervalIntegral_succWeight {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ici 0))
    {s s₀ : ℂ} (hs : s ∈ slitPlane) (hs₀ : s₀ ∈ slitPlane) {ρ : ℝ} {R : ℝ} (hR : 0 ≤ R) :
    ∫ t in (0 : ℝ)..R, (s + t) ^ ((-ρ : ℂ) - 1) * f t =
      succWeight ρ s₀ s R * partialWeighted ρ s₀ f R -
        ∫ t in (0 : ℝ)..R, succWeightDeriv ρ s₀ s t * partialWeighted ρ s₀ f t := by
  have hintφ : IntervalIntegrable (fun t => (s₀ + t) ^ (-ρ : ℂ) * f t) volume 0 R := by
    have hker : ContinuousOn (fun t : ℝ => (s₀ + t) ^ (-ρ : ℂ)) (uIcc 0 R) := by
      simpa [uIcc_of_le hR] using (continuousOn_add_ofReal_cpow (c := (-ρ : ℂ)) hs₀).mono
        (Icc_subset_Ici_self : Icc (0 : ℝ) R ⊆ Ici 0)
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hR).mpr
      (hf.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc)).continuousOn_mul hker
  have hu (x) (hx : x ∈ Icc (0 : ℝ) R) : HasDerivAt (succWeight ρ s₀ s)
      (succWeightDeriv ρ s₀ s x) x :=
    (hasDerivAt_add_ofReal_cpow (c := (ρ : ℂ))
      (by simpa [add_comm] using TauCeti.ofReal_add_mem_slitPlane hs₀ hx.1)).mul
      (hasDerivAt_add_ofReal_cpow (c := (-ρ : ℂ) - 1)
        (by simpa [add_comm] using TauCeti.ofReal_add_mem_slitPlane hs hx.1))
  have hu' : ContinuousOn (succWeightDeriv ρ s₀ s) (Icc (0 : ℝ) R) :=
    (((continuousOn_const.mul (continuousOn_add_ofReal_cpow (c := (ρ : ℂ) - 1) hs₀)).mul
      (continuousOn_add_ofReal_cpow (c := (-ρ : ℂ) - 1) hs)).add
      ((continuousOn_add_ofReal_cpow (c := (ρ : ℂ)) hs₀).mul (continuousOn_const.mul
        (continuousOn_add_ofReal_cpow (c := ((-ρ : ℂ) - 1) - 1) hs)))).mono Icc_subset_Ici_self
  have hparts := intervalIntegral_mul_primitive_complex hR hu hu' hintφ
  have hEq : EqOn (fun t => succWeight ρ s₀ s t * ((s₀ + t) ^ (-ρ : ℂ) * f t))
      (fun t => (s + t) ^ ((-ρ : ℂ) - 1) * f t) (uIcc 0 R) := by
    intro t ht; rw [uIcc_of_le hR] at ht
    have hkey := mul_cpow_neg_eq_one (z := s₀ + t) (c := (ρ : ℂ))
      (slitPlane_ne_zero (by simpa [add_comm] using TauCeti.ofReal_add_mem_slitPlane hs₀ ht.1))
    calc succWeight ρ s₀ s t * ((s₀ + t) ^ (-ρ : ℂ) * f t) =
        (s₀ + t) ^ (ρ : ℂ) * (s₀ + t) ^ (-ρ : ℂ) * ((s + t) ^ ((-ρ : ℂ) - 1) * f t) := by
          simp only [succWeight]; ring
      _ = (s + t) ^ ((-ρ : ℂ) - 1) * f t := by rw [hkey, one_mul]
  rw [intervalIntegral.integral_congr hEq] at hparts; exact hparts
/-- GAPS entry 9.1, synopsis 9.1. Convergence of `S_{ρ+1}` and the value `ρ⁻¹ ∫ ∂K β`. -/
private theorem hasStieltjesTransform_succ_eq_integral {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) {s₀ L s : ℂ} (h : HasStieltjesTransform ρ f s₀ L)
    (hs₀ : s₀ ∈ slitPlane) (hs : s ∈ slitPlane)
    (hint : IntegrableOn (fun t => kernelRatioDeriv ρ s₀ s t * partialWeighted ρ s₀ f t) (Ioi 0)) :
    HasStieltjesTransform (ρ + 1) f s ((ρ : ℂ)⁻¹ *
      ∫ t in Ioi (0 : ℝ), kernelRatioDeriv ρ s₀ s t * partialWeighted ρ s₀ f t) := by
  set β : ℝ → ℂ := partialWeighted ρ s₀ f
  have hβ : Tendsto β atTop (𝓝 L) := hasStieltjesTransform_tendsto_mul h
  have hbd : Tendsto (fun t => succWeight ρ s₀ s t * β t) atTop (𝓝 0) := by
    have hpow : (fun t => succWeight ρ s₀ s t) =O[atTop] fun t : ℝ => t ^ (-1 : ℝ) := by
      refine ((isBigO_add_cpow_rpow hs₀ hρ.le).mul ((isBigO_add_cpow_of_neg
        (by linarith : -(ρ + 1) < 0) hs).congr_left (fun t => congrArg (fun e => (s + t) ^ e)
          (neg_rho_sub_one_eq ρ).symm))).trans_eventuallyEq ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [← Real.rpow_add ht]; exact congrArg (fun e => t ^ e) (by ring)
    exact ((hpow.mul (hβ.isBigO_one ℝ)).congr_right fun _ => mul_one _).trans_tendsto
      (tendsto_rpow_neg_atTop zero_lt_one)
  have hρ0 : (-ρ : ℂ) ≠ 0 := neg_ne_zero.mpr (ofReal_ne_zero.mpr hρ.ne')
  have hEq : EqOn (fun t => succWeightDeriv ρ s₀ s t * β t)
      (fun t => (-ρ : ℂ)⁻¹ * (kernelRatioDeriv ρ s₀ s t * β t)) (Ioi 0) := by
    intro t ht; dsimp only; rw [kernelRatioDeriv_eq_neg_mul_succWeightDeriv hs hs₀ ht.le,
      ← mul_assoc, ← mul_assoc ((-ρ : ℂ)⁻¹) (-ρ : ℂ), inv_mul_cancel₀ hρ0, one_mul]
  have hintU : IntegrableOn (fun t => succWeightDeriv ρ s₀ s t * β t) (Ioi 0) :=
    IntegrableOn.congr_fun (Integrable.const_mul hint.integrable ((-ρ : ℂ)⁻¹)) hEq.symm
      measurableSet_Ioi
  have hrest := intervalIntegral_tendsto_integral_Ioi 0 hintU tendsto_id
  have hintI : ∫ t in Ioi (0 : ℝ), succWeightDeriv ρ s₀ s t * β t =
      (-ρ : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), kernelRatioDeriv ρ s₀ s t * β t := by
    rw [setIntegral_congr_fun measurableSet_Ioi hEq, integral_const_mul]
  have hval : (0 : ℂ) - ∫ t in Ioi (0 : ℝ), succWeightDeriv ρ s₀ s t * β t =
      (ρ : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), kernelRatioDeriv ρ s₀ s t * β t := by
    rw [hintI, zero_sub, inv_neg, neg_mul, neg_neg]
  have hexp : -(↑ρ + 1) = (-ρ : ℂ) - 1 := by
    rw [neg_rho_sub_one_eq, ofReal_neg, ofReal_add, ofReal_one]
  rw [hasStieltjesTransform_iff]; refine Tendsto.congr' ?_ (hval ▸ hbd.sub hrest)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  symm; rw [intervalIntegral.integral_congr fun _ _ => by rw [smul_eq_mul, hexp]]
  exact intervalIntegral_succWeight hf hs hs₀ hR
/-- GAPS entry 9.1, synopsis 9.1. On the slit plane, `deriv (S_ρ f) s = -ρ · S_{ρ+1} f(s)`. -/
theorem hasDerivAt_stieltjesTransform {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) {s₀ : ℂ} {L : ℂ}
    (h : HasStieltjesTransform ρ f s₀ L) (hs₀ : s₀ ∈ slitPlane) {s : ℂ} (hs : s ∈ slitPlane) :
    HasDerivAt (stieltjesTransform ρ f) (-(ρ : ℂ) * stieltjesTransform (ρ + 1) f s) s := by
  have hrepr : stieltjesTransform ρ f =ᶠ[𝓝 s] fun z => L -
      ∫ t in Ioi (0 : ℝ), kernelRatio ρ s₀ z t * partialWeighted ρ s₀ f t := by
    filter_upwards [isOpen_slitPlane.mem_nhds hs] with z hz
    exact stieltjesTransform_eq_sub_integral_kernel hρ hf h hs₀ hz
  obtain ⟨hint, hder⟩ := integral_kernelRatio_hasDerivAt hρ hf h hs₀ hs
  refine ((((hasDerivAt_const s L).sub hder).congr_deriv (zero_sub _)).congr_of_eventuallyEq
      hrepr).congr_deriv ?_
  rw [(hasStieltjesTransform_succ_eq_integral hρ hf h hs₀ hs hint).stieltjesTransform_eq,
    ← mul_assoc, neg_mul, mul_inv_cancel₀ (ofReal_ne_zero.mpr hρ.ne'), neg_one_mul]
/-- GAPS entry 9.1, synopsis 9.1. `S_ρ` convergent implies `HasStieltjesTransform` of `S_{ρ+1}`. -/
private theorem hasStieltjesTransform_succ {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) {s₀ L s : ℂ} (h : HasStieltjesTransform ρ f s₀ L)
    (hs₀ : s₀ ∈ slitPlane) (hs : s ∈ slitPlane) :
    HasStieltjesTransform (ρ + 1) f s (stieltjesTransform (ρ + 1) f s) :=
  hasStieltjesTransform_stieltjesTransform ⟨_, hasStieltjesTransform_succ_eq_integral hρ hf h hs₀ hs
    (integral_kernelRatio_hasDerivAt hρ hf h hs₀ hs).1⟩
set_option maxHeartbeats 1000000 in
/-- GAPS entry 9.1, synopsis 9.1. Convergence of `S_ρ` yields convergence of `S_{ρ + k}`. -/
private theorem exists_hasStieltjesTransform_add_nat {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) {s₀ L : ℂ} (h : HasStieltjesTransform ρ f s₀ L)
    (hs₀ : s₀ ∈ slitPlane) (k : ℕ) {s : ℂ} (hs : s ∈ slitPlane) :
    ∃ L', HasStieltjesTransform (↑(ρ + (k : ℝ))) f s L' := by
  induction k generalizing s with
  | zero => simpa [add_zero] using HasStieltjesTransform.exists_of_mem_slitPlane hρ hf h hs₀ hs
  | succ k ih =>
    obtain ⟨_, h0⟩ := ih (s := s₀) hs₀
    have hL := hasStieltjesTransform_succ (ρ := ρ + (k : ℝ))
      (add_pos_of_pos_of_nonneg hρ (Nat.cast_nonneg k)) hf h0 hs₀ hs
    rw [← ofReal_one, ← ofReal_add, add_assoc, ← Nat.cast_succ] at hL; exact ⟨_, hL⟩
/-- Synopsis 9.1: under the hypotheses of `HasStieltjesTransform.exists_of_mem_slitPlane`,
`S_ρ f` is holomorphic on the slit plane. GAPS entry 9.1; Zayed, Theorem 8.3, p. 178. -/
theorem differentiableOn_stieltjesTransform {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) {s₀ : ℂ} {L : ℂ}
    (h : HasStieltjesTransform ρ f s₀ L) (hs₀ : s₀ ∈ slitPlane) :
    DifferentiableOn ℂ (stieltjesTransform ρ f) slitPlane := fun s hs =>
    (hasDerivAt_stieltjesTransform (s := s) hρ hf h hs₀ hs).differentiableAt.differentiableWithinAt
set_option maxHeartbeats 1000000 in
/-- Synopsis 9.1: under the hypotheses of `HasStieltjesTransform.exists_of_mem_slitPlane`,
`(dᵏ/dsᵏ) S_ρ f = (-1)ᵏ (ρ)ₖ S_{ρ+k} f` on the slit plane. GAPS entry 9.1; Zayed, (8.10), p. 184. -/
theorem iteratedDeriv_stieltjesTransform {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) {s₀ : ℂ} {L : ℂ}
    (h : HasStieltjesTransform ρ f s₀ L) (hs₀ : s₀ ∈ slitPlane) (k : ℕ) {s : ℂ}
    (hs : s ∈ slitPlane) :
    iteratedDeriv k (stieltjesTransform ρ f) s =
      ((-1) ^ k * (ascPochhammer ℂ k).eval (ρ : ℂ)) * stieltjesTransform (ρ + k) f s := by
  induction k generalizing s with
  | zero =>
    simp [iteratedDeriv_zero, ascPochhammer_zero, Polynomial.eval_one, pow_zero, one_mul, add_zero]
  | succ k ih =>
    obtain ⟨_, hLk⟩ := exists_hasStieltjesTransform_add_nat hρ hf h hs₀ k hs₀
    have hd := hasDerivAt_stieltjesTransform (ρ := ρ + (k : ℝ)) (by positivity) hf hLk hs₀ hs
    have hcoe : ((ρ + (k : ℝ) : ℝ) : ℂ) = (ρ : ℂ) + (k : ℂ) := by rw [ofReal_add, ofReal_natCast]
    rw [hcoe] at hd
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv k (stieltjesTransform ρ f) =ᶠ[𝓝 s] fun z =>
        ((-1) ^ k * (ascPochhammer ℂ k).eval (ρ : ℂ)) * stieltjesTransform (ρ + k) f z :=
      eventually_of_mem (isOpen_slitPlane.mem_nhds hs) fun z hz => ih (s := z) hz
    rw [he.deriv_eq, (hd.const_mul ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (ρ : ℂ))).deriv]
    rw [add_assoc, ← Nat.cast_succ, ascPochhammer_succ_eval, pow_succ]; ring

/-- Synopsis 9.1: for a positive measure `μ` on `[0, ∞)` with `0` a point of increase
(`μ [0, ε] > 0` for every `ε > 0`) and convergent transform, `s = 0` is a singular point of
`S_ρ μ`: there is no holomorphic function on a disc around `0` that agrees with `S_ρ μ` on the
right half of the disc. GAPS entry 9.1; Zayed, §8.3, p. 178. -/
theorem not_exists_differentiableOn_ball_eq_stieltjesTransformMeasure {ρ : ℝ} (hρ : 0 < ρ)
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] (hμ : μ (Iio 0) = 0)
    (hinc : ∀ ε > (0 : ℝ), 0 < μ (Icc 0 ε))
    (hconv : ∀ s : ℝ, 0 < s → ∃ L, HasStieltjesTransformMeasure ρ μ s L) :
    ¬ ∃ r > (0 : ℝ), ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 0 r) ∧
      ∀ s ∈ Metric.ball (0 : ℂ) r, 0 < s.re → g s = stieltjesTransformMeasure ρ μ s := by
  sorry
/-- Synopsis 9.2 (iterated Laplace representation, corrected hypothesis): if `ρ > 0`, `f` is
locally integrable on `[0, ∞)` and `f(t) = O(t^a)` as `t → ∞` with `a < ρ - 1`, then for
`Re s > 0`, `S_ρ f(s) = Γ(ρ)⁻¹ ∫_0^∞ x^{ρ-1} e^{-sx} 𝓛f(x) dx`. (With only `a < ρ` the
statement fails: `ρ = 1`, `f = 1`.) GAPS entry 9.2; Zayed, (8.4), pp. 180–181. -/
theorem stieltjesTransform_eq_integral_laplace {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) {a : ℝ} (ha : a < ρ - 1)
    (hO : f =O[atTop] fun t => t ^ a) {s : ℂ} (hs : 0 < s.re) :
    stieltjesTransform ρ f s = (Complex.Gamma ρ)⁻¹ *
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((ρ : ℂ) - 1) * cexp (-s * x) *
        ∫ t in Ioi (0 : ℝ), cexp (-(x * t : ℂ)) * f t := by
  rw [stieltjesTransform_eq_integral (integrableOn_neg_cpow_smul_of_isBigO hρ hf ha hO hs)]
  exact integral_neg_cpow_smul_eq_iterated_laplace hρ hf ha hO hs
/-- Synopsis 9.2 (measure form): if `S_ρ μ(s)` converges for `s > 0`, then for `Re s > 0`,
`S_ρ μ(s) = ∫_0^∞ x^{ρ-1} g(x) e^{-sx} dx` with `g(x) = Γ(ρ)⁻¹ ∫ e^{-xt} dμ(t)`. GAPS entry
9.2; Zayed, Theorem 8.4, p. 181. -/
theorem stieltjesTransformMeasure_eq_integral_laplace {ρ : ℝ} (hρ : 0 < ρ) {μ : Measure ℝ}
    [IsLocallyFiniteMeasure μ] (hμ : μ (Iio 0) = 0)
    (hconv : ∀ s : ℝ, 0 < s → ∃ L, HasStieltjesTransformMeasure ρ μ s L) {s : ℂ}
    (hs : 0 < s.re) :
    stieltjesTransformMeasure ρ μ s = (Complex.Gamma ρ)⁻¹ *
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((ρ : ℂ) - 1) * cexp (-s * x) *
        ∫ t, cexp (-(x * t : ℂ)) ∂μ := by
  sorry

end SFIT.Stieltjes
