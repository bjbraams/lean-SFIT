/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import DLMF.AlgebraicAnalytic.Transforms.Basic
import TauCeti.Analysis.Complex.SlitPlane

/-!
# The generalized Stieltjes transform

For `ρ ∈ ℂ`, `f : ℝ → E` and `s ∈ ℂ`, the generalized Stieltjes transform is the improper
integral
$$S_\rho f(s) = \int_0^\infty \frac{f(t)}{(s + t)^\rho}\,dt
  = \lim_{R\to\infty}\int_0^R (s + t)^{-\rho} f(t)\,dt,$$
with Mathlib's principal power `cpow`; `S = S_1` is the Stieltjes transform (Debnath–Bhatta,
*Integral Transforms and Their Applications*, (9.7.3), p. 419, and (9.11.1), p. 429; Zayed,
*Handbook of Function and Generalized Function Transformations*, Definitions 8.1–8.2, p. 175).
The improper form matters: `sin(k√t)/(t + z)` is not Lebesgue integrable on `(0, ∞)`, but its
improper integral converges.

* `SFIT.Stieltjes.HasStieltjesTransform ρ f s L`: the improper integral converges to `L`.
* `SFIT.Stieltjes.stieltjesTransform ρ f s`: its value where it converges, `0` otherwise.

On the cut `s ∈ (-∞, 0]` the kernel is the principal power, with `0 ^ (-ρ) = 0` for `ρ ≠ 0`;
the theorems assume `s ∈ Complex.slitPlane`, where `s + t ≠ 0` for all `t ≥ 0`.

## Main results

* `hasStieltjesTransform_integral`, `stieltjesTransform_eq_integral`: under absolute
  convergence the transform is the Bochner integral over `(0, ∞)`.
* `stieltjesTransform_one_eq_dlmf`: the bridge to lean-DLMF's
  `DLMF.AlgebraicAnalytic.stieltjesTransform` (`ρ = 1`, absolute convergence).
* `integrableOn_div_add_of_mem_slitPlane`: absolute convergence at one point `s₀ > 0` implies
  absolute convergence on the whole slit plane.

GAPS section 9 (definitions); synopsis section 9.
-/

public section

noncomputable section

open MeasureTheory Filter Set Complex
open scoped Topology

namespace SFIT.Stieltjes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `HasStieltjesTransform ρ f s L`: the improper integral `∫_0^∞ (s + t)^{-ρ} f(t) dt`, i.e. the
limit as `R → ∞` of the interval integrals over `[0, R]`, converges to `L`. Synopsis 9 (the
definitions); Zayed, Definition 8.2, p. 175. GAPS 9.1. -/
@[expose]
def HasStieltjesTransform (ρ : ℂ) (f : ℝ → E) (s : ℂ) (L : E) : Prop :=
  Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, (s + t) ^ (-ρ) • f t) atTop (𝓝 L)

/-- The defining property of `HasStieltjesTransform`. GAPS and Synopsis 9.1. -/
theorem hasStieltjesTransform_iff {ρ : ℂ} {f : ℝ → E} {s : ℂ} {L : E} :
    HasStieltjesTransform ρ f s L ↔
      Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, (s + t) ^ (-ρ) • f t) atTop (𝓝 L) :=
  Iff.rfl

open Classical in
/-- The generalized Stieltjes transform `S_ρ f(s) = ∫_0^∞ (s + t)^{-ρ} f(t) dt` as an improper
integral: the limit of `∫_0^R` as `R → ∞` where it exists, and `0` where it does not. Value
statements use `HasStieltjesTransform`. Synopsis 9 (the definitions); Debnath–Bhatta, (9.7.3),
p. 419, and (9.11.1), p. 429. GAPS 9.1. -/
@[expose]
def stieltjesTransform (ρ : ℂ) (f : ℝ → E) (s : ℂ) : E :=
  if h : ∃ L, HasStieltjesTransform ρ f s L then h.choose else 0

/-- The defining formula of `stieltjesTransform`. GAPS and Synopsis 9.1. -/
theorem stieltjesTransform_def (ρ : ℂ) (f : ℝ → E) (s : ℂ)
    [Decidable (∃ L, HasStieltjesTransform ρ f s L)] :
    stieltjesTransform ρ f s = if h : ∃ L, HasStieltjesTransform ρ f s L then h.choose else 0 := by
  unfold stieltjesTransform
  congr

/-- The improper Stieltjes integral has at most one value. GAPS and Synopsis 9.1. -/
theorem HasStieltjesTransform.unique {ρ : ℂ} {f : ℝ → E} {s : ℂ} {L M : E}
    (hL : HasStieltjesTransform ρ f s L) (hM : HasStieltjesTransform ρ f s M) : L = M :=
  tendsto_nhds_unique hL hM

/-- Elimination lemma: where the improper integral converges, `stieltjesTransform` is its value.
GAPS and Synopsis 9.1. -/
theorem HasStieltjesTransform.stieltjesTransform_eq {ρ : ℂ} {f : ℝ → E} {s : ℂ} {L : E}
    (h : HasStieltjesTransform ρ f s L) : stieltjesTransform ρ f s = L := by
  have hex : ∃ L, HasStieltjesTransform ρ f s L := ⟨L, h⟩
  rw [stieltjesTransform, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.unique h

/-- Introduction lemma: if the improper integral converges, its value is
`stieltjesTransform ρ f s`. GAPS and Synopsis 9.1. -/
theorem hasStieltjesTransform_stieltjesTransform {ρ : ℂ} {f : ℝ → E} {s : ℂ}
    (h : ∃ L, HasStieltjesTransform ρ f s L) :
    HasStieltjesTransform ρ f s (stieltjesTransform ρ f s) := by
  obtain ⟨L, hL⟩ := h
  rwa [hL.stieltjesTransform_eq]

/-- The junk value: where the improper integral diverges, `stieltjesTransform ρ f s = 0`.
GAPS and Synopsis 9.1. -/
theorem stieltjesTransform_eq_zero_of_not_exists {ρ : ℂ} {f : ℝ → E} {s : ℂ}
    (h : ¬ ∃ L, HasStieltjesTransform ρ f s L) : stieltjesTransform ρ f s = 0 := by
  rw [stieltjesTransform, dite_eq_right_of_eq_false (eq_false h)]

/-- `HasStieltjesTransform ρ f s L` iff the transform converges and has value `L`.
GAPS and Synopsis 9.1. -/
theorem hasStieltjesTransform_iff_exists_and_eq {ρ : ℂ} {f : ℝ → E} {s : ℂ} {L : E} :
    HasStieltjesTransform ρ f s L ↔
      (∃ M, HasStieltjesTransform ρ f s M) ∧ stieltjesTransform ρ f s = L :=
  ⟨fun h => ⟨⟨L, h⟩, h.stieltjesTransform_eq⟩,
    fun ⟨h, he⟩ => he ▸ hasStieltjesTransform_stieltjesTransform h⟩

/-- Under absolute convergence on `(0, ∞)` the improper integral converges to the Bochner
integral. GAPS and Synopsis 9.1. -/
theorem hasStieltjesTransform_integral {ρ : ℂ} {f : ℝ → E} {s : ℂ}
    (hf : IntegrableOn (fun t : ℝ => (s + t) ^ (-ρ) • f t) (Ioi 0)) :
    HasStieltjesTransform ρ f s (∫ t in Ioi (0 : ℝ), (s + t) ^ (-ρ) • f t) :=
  intervalIntegral_tendsto_integral_Ioi 0 hf tendsto_id

/-- Under absolute convergence on `(0, ∞)`, `S_ρ f(s) = ∫_0^∞ (s + t)^{-ρ} f(t) dt` as a Bochner
integral. GAPS and Synopsis 9.1. -/
theorem stieltjesTransform_eq_integral {ρ : ℂ} {f : ℝ → E} {s : ℂ}
    (hf : IntegrableOn (fun t : ℝ => (s + t) ^ (-ρ) • f t) (Ioi 0)) :
    stieltjesTransform ρ f s = ∫ t in Ioi (0 : ℝ), (s + t) ^ (-ρ) • f t :=
  (hasStieltjesTransform_integral hf).stieltjesTransform_eq

/-! ### Linearity -/

/-- The transform of the zero function is `0`. GAPS and Synopsis 9.1. -/
theorem hasStieltjesTransform_zero (ρ s : ℂ) : HasStieltjesTransform ρ (0 : ℝ → E) s 0 := by
  simp only [HasStieltjesTransform, Pi.zero_apply, smul_zero, intervalIntegral.integral_zero]
  exact tendsto_const_nhds

/-- The transform of the zero function is `0`. GAPS and Synopsis 9.1. -/
@[simp]
theorem stieltjesTransform_zero (ρ s : ℂ) : stieltjesTransform ρ (0 : ℝ → E) s = 0 :=
  (hasStieltjesTransform_zero ρ s).stieltjesTransform_eq

/-- The transform of `-f` is the negative of that of `f`. GAPS and Synopsis 9.1. -/
theorem HasStieltjesTransform.neg {ρ : ℂ} {f : ℝ → E} {s : ℂ} {L : E}
    (h : HasStieltjesTransform ρ f s L) : HasStieltjesTransform ρ (-f) s (-L) := by
  simpa only [HasStieltjesTransform, Pi.neg_apply, smul_neg, intervalIntegral.integral_neg]
    using Tendsto.neg h

/-- The transform commutes with scalar multiplication. GAPS and Synopsis 9.1. -/
theorem HasStieltjesTransform.const_smul {ρ : ℂ} {f : ℝ → E} {s : ℂ} {L : E} (c : ℂ)
    (h : HasStieltjesTransform ρ f s L) : HasStieltjesTransform ρ (c • f) s (c • L) := by
  simpa only [HasStieltjesTransform, Pi.smul_apply, smul_comm _ c,
    intervalIntegral.integral_smul] using Tendsto.const_smul h c

/-- Additivity of the transform, when the integrands are integrable on every `[0, R]`.
GAPS and Synopsis 9.1. -/
theorem HasStieltjesTransform.add {ρ : ℂ} {f g : ℝ → E} {s : ℂ} {L M : E}
    (hf : HasStieltjesTransform ρ f s L) (hg : HasStieltjesTransform ρ g s M)
    (hfi : ∀ R, IntervalIntegrable (fun t => (s + t) ^ (-ρ) • f t) volume 0 R)
    (hgi : ∀ R, IntervalIntegrable (fun t => (s + t) ^ (-ρ) • g t) volume 0 R) :
    HasStieltjesTransform ρ (f + g) s (L + M) := by
  refine (Tendsto.add hf hg).congr fun R => ?_
  simp only [Pi.add_apply, smul_add, intervalIntegral.integral_add (hfi R) (hgi R)]

/-! ### The case `ρ = 1` and the bridge to lean-DLMF -/

/-- For `ρ = 1` the kernel is `(s + t)⁻¹`. GAPS and Synopsis 9.1. -/
theorem cpow_neg_one_smul (f : ℝ → ℂ) (s : ℂ) (t : ℝ) :
    (s + t) ^ (-1 : ℂ) • f t = f t / (s + t) := by
  rw [cpow_neg_one, smul_eq_mul, div_eq_inv_mul]

/-- Bridge to lean-DLMF: under absolute convergence, `S f(s)` is
`DLMF.AlgebraicAnalytic.stieltjesTransform f s = ∫_0^∞ f(t)/(s + t) dt` (DLMF 1.14.47).
GAPS and Synopsis 9.1. -/
theorem stieltjesTransform_one_eq_dlmf {f : ℝ → ℂ} {s : ℂ}
    (hf : IntegrableOn (fun t : ℝ => f t / (s + t)) (Ioi 0)) :
    stieltjesTransform 1 f s = DLMF.AlgebraicAnalytic.stieltjesTransform f s := by
  simp only [← cpow_neg_one_smul] at hf
  rw [stieltjesTransform_eq_integral hf, DLMF.AlgebraicAnalytic.stieltjesTransform_def]
  simp only [cpow_neg_one_smul]

/-- For `s` in the slit plane and `t ≥ 0`, `s + t ≠ 0`. GAPS and Synopsis 9.1. -/
theorem add_ofReal_ne_zero_of_mem_slitPlane {s : ℂ} (hs : s ∈ slitPlane) {t : ℝ} (ht : 0 ≤ t) :
    s + t ≠ 0 := by
  intro h
  have hs' : s = -(t : ℂ) := eq_neg_of_add_eq_zero_left h
  rw [hs', mem_slitPlane_iff] at hs
  simp only [neg_re, ofReal_re, neg_im, ofReal_im, neg_zero, ne_eq, not_true_eq_false,
    or_false] at hs
  linarith

/-- Absolute convergence of the Stieltjes integral at one point `s₀ > 0` implies absolute
convergence at every point of the slit plane. Debnath–Bhatta, Theorem 9.7.1, p. 420 (in the
absolutely convergent setting). GAPS and Synopsis 9.1. -/
theorem integrableOn_div_add_of_mem_slitPlane {f : ℝ → ℂ} {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hf : IntegrableOn (fun t : ℝ => f t / (s₀ + t)) (Ioi 0)) {z : ℂ} (hz : z ∈ slitPlane) :
    IntegrableOn (fun t : ℝ => f t / (z + t)) (Ioi 0) := by
  obtain ⟨c, hc, hb⟩ := TauCeti.exists_pos_forall_mem_ball_mul_one_add_le_norm_add hz
  set D := max s₀ 1
  have hmeas : AEStronglyMeasurable (fun t : ℝ => ((s₀ : ℂ) + t) / (z + t))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (by fun_prop : Measurable fun t : ℝ => ((s₀ : ℂ) + t) / (z + t)).aestronglyMeasurable
  have hbd : ∀ᵐ t : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖((s₀ : ℂ) + t) / (z + t)‖ ≤ D / c := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hbound : c * (1 + t) ≤ ‖z + (t : ℂ)‖ := hb z (Metric.mem_ball_self hc) ⟨t, ht.le⟩
    have hn : 0 < ‖z + (t : ℂ)‖ := lt_of_lt_of_le (by positivity) hbound
    rw [norm_div, ← ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      div_le_div_iff₀ hn hc]
    have hD : s₀ + t ≤ D * (1 + t) := by
      nlinarith [le_max_left s₀ 1, le_max_right s₀ 1]
    nlinarith [mul_le_mul_of_nonneg_left hbound (zero_le_one.trans (le_max_right s₀ 1))]
  refine IntegrableOn.congr_fun (Integrable.bdd_mul hf hmeas hbd) (fun t (ht : 0 < t) => ?_)
    measurableSet_Ioi
  have h₁ : (s₀ : ℂ) + t ≠ 0 := by rw [← ofReal_add]; exact ofReal_ne_zero.2 (by linarith)
  field_simp [add_ofReal_ne_zero_of_mem_slitPlane hz ht.le]

/-! ### The Stieltjes transform of a measure -/

/-- `HasStieltjesTransformMeasure ρ μ s L`: the improper Lebesgue–Stieltjes integral
`∫_{[0, ∞)} (s + t)^{-ρ} dμ(t) = lim_{R → ∞} ∫_{[0, R]} (s + t)^{-ρ} dμ(t)` converges to `L`.
For a nondecreasing `α` with `α(0-) = 0` take `μ = dα` (Mathlib's `StieltjesFunction.measure`),
so that an atom at `0` is included. Synopsis 9.1; Zayed, Definition 8.1, p. 175. GAPS 9.1. -/
@[expose]
def HasStieltjesTransformMeasure (ρ : ℂ) (μ : Measure ℝ) (s : ℂ) (L : ℂ) : Prop :=
  Tendsto (fun R : ℝ => ∫ t in Icc 0 R, (s + t) ^ (-ρ) ∂μ) atTop (𝓝 L)

/-- The defining property of `HasStieltjesTransformMeasure`. GAPS and Synopsis 9.1. -/
theorem hasStieltjesTransformMeasure_iff {ρ : ℂ} {μ : Measure ℝ} {s L : ℂ} :
    HasStieltjesTransformMeasure ρ μ s L ↔
      Tendsto (fun R : ℝ => ∫ t in Icc 0 R, (s + t) ^ (-ρ) ∂μ) atTop (𝓝 L) :=
  Iff.rfl

open Classical in
/-- The generalized Stieltjes transform of a measure `μ` on `[0, ∞)`,
`S_ρ μ(s) = lim_{R → ∞} ∫_{[0, R]} (s + t)^{-ρ} dμ(t)` where the limit exists, `0` otherwise.
Synopsis 9.1; Zayed, Definition 8.1, p. 175. GAPS 9.1. -/
@[expose]
def stieltjesTransformMeasure (ρ : ℂ) (μ : Measure ℝ) (s : ℂ) : ℂ :=
  if h : ∃ L, HasStieltjesTransformMeasure ρ μ s L then h.choose else 0

/-- The defining formula of `stieltjesTransformMeasure`. GAPS and Synopsis 9.1. -/
theorem stieltjesTransformMeasure_def (ρ : ℂ) (μ : Measure ℝ) (s : ℂ)
    [Decidable (∃ L, HasStieltjesTransformMeasure ρ μ s L)] :
    stieltjesTransformMeasure ρ μ s =
      if h : ∃ L, HasStieltjesTransformMeasure ρ μ s L then h.choose else 0 := by
  unfold stieltjesTransformMeasure
  congr

/-- Elimination lemma for `stieltjesTransformMeasure`. GAPS and Synopsis 9.1. -/
theorem HasStieltjesTransformMeasure.stieltjesTransformMeasure_eq {ρ : ℂ} {μ : Measure ℝ}
    {s L : ℂ} (h : HasStieltjesTransformMeasure ρ μ s L) : stieltjesTransformMeasure ρ μ s = L := by
  have hex : ∃ L, HasStieltjesTransformMeasure ρ μ s L := ⟨L, h⟩
  rw [stieltjesTransformMeasure, dite_eq_left_of_eq_true (eq_true hex)]
  exact tendsto_nhds_unique hex.choose_spec h

/-- Under absolute convergence, for a measure carried by `[0, ∞)`, the improper integral is the
integral against `μ`. GAPS and Synopsis 9.1. -/
theorem hasStieltjesTransformMeasure_integral {ρ : ℂ} {μ : Measure ℝ} {s : ℂ}
    (hμ : μ (Iio 0) = 0) (hi : Integrable (fun t : ℝ => (s + t) ^ (-ρ)) μ) :
    HasStieltjesTransformMeasure ρ μ s (∫ t, (s + t) ^ (-ρ) ∂μ) := by
  have hU : (⋃ R : ℝ, Icc (0 : ℝ) R) = Ici 0 := by
    ext t
    simp only [mem_iUnion, mem_Icc, mem_Ici]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨t, h, le_rfl⟩⟩
  have h := tendsto_setIntegral_of_monotone (μ := μ) (s := fun R : ℝ => Icc (0 : ℝ) R)
    (fun R => measurableSet_Icc) (fun R R' hRR' => Icc_subset_Icc le_rfl hRR') hi.integrableOn
  rw [hU] at h
  rwa [setIntegral_eq_integral_of_ae_compl_eq_zero] at h
  have h0 : ∀ᵐ t ∂μ, t ∉ Iio (0 : ℝ) := measure_eq_zero_iff_ae_notMem.1 hμ
  exact h0.mono fun t ht ht' => absurd (not_le.1 ht') ht

end SFIT.Stieltjes
