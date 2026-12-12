/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Laplace.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import SFIT.Laplace.Substitution
import TauCeti.Probability.Moments.VanishingMoments
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Uniqueness of the Laplace transform and functions with bounded support

Lerch's theorem: two functions whose Laplace transforms agree on an arithmetic progression of
real points are equal a.e.; a nonzero Laplace transform is not periodic; and the Paley–Wiener
type characterization of functions vanishing beyond `h`. Doetsch, *Introduction to the Theory
and Application of the Laplace Transformation*, Theorem 5.1, p. 21, Theorems 5.4–5.6, p. 24, and
Theorem 27.3, p. 181; ABHN, Proposition 1.7.2 and Theorem 1.7.3, p. 40. Synopsis 4.7 and 4.14;
`GAPS.md` entries 4.7 and 4.14.

The proof of Lerch's theorem follows Doetsch: by the primitive representation the bounded
continuous primitive `φ(t) = ∫₀^t e^{-aτ} (f - g)(τ) dτ` has vanishing moments
`∫₀^∞ e^{-(n+1)bt} φ(t) dt = 0`. The substitution `x = e^{-bt}` turns these into vanishing
polynomial moments on `(0, 1)`, which force `φ = 0` by the TauCeti theorem
`TauCeti.ae_eq_zero_of_forall_moment_eq_zero_of_exists_integrable_exp` (moment determinacy).
The Lebesgue differentiation theorem then gives `f = g` a.e.

## Main results

* `SFIT.Laplace.eqOn_zero_of_forall_integral_cexp_smul_eq_zero`: a bounded continuous function
  on `(0, ∞)` with `∫₀^∞ e^{-(n+1)bt} φ(t) dt = 0` for all `n` vanishes.
* `SFIT.Laplace.ae_eq_zero_of_forall_intervalIntegral_eq_zero`: a locally integrable function
  with vanishing primitive is a.e. zero on `(0, ∞)`.
* `SFIT.Laplace.ae_eq_of_laplace_eq_arithmetic`: Lerch's theorem.
* `SFIT.Laplace.laplace_eq_zero_of_periodic`: a periodic Laplace transform vanishes.

Admitted: `SFIT.Laplace.ae_eq_zero_Ioi_iff_exists_entire`.
-/

public noncomputable section

open MeasureTheory Filter Set Topology Complex

namespace SFIT.Laplace

section Moments

/-- The weight `e^{-bt}` on `(0, ∞)`, `b > 0`, gives a finite measure. GAPS 4.7, Synopsis 4.7. -/
private theorem isFiniteMeasure_withDensity_exp {b : ℝ} (hb : 0 < b) :
    IsFiniteMeasure ((volume.restrict (Ioi (0 : ℝ))).withDensity
      fun t ↦ ENNReal.ofReal (Real.exp (-(b * t)))) := by
  refine isFiniteMeasure_withDensity_ofReal ?_
  have := exp_neg_integrableOn_Ioi 0 hb
  simpa only [neg_mul] using this.hasFiniteIntegral

/-- For `b > 0`, `t ↦ e^{-bt}` is a measurable embedding of `ℝ` into `ℝ`. GAPS 4.7,
Synopsis 4.7. -/
private theorem measurableEmbedding_exp_neg_mul {b : ℝ} (hb : 0 < b) :
    MeasurableEmbedding fun t : ℝ ↦ Real.exp (-(b * t)) := by
  refine Continuous.measurableEmbedding (by fun_prop) fun x y hxy ↦ ?_
  have := Real.exp_injective hxy
  simp only [neg_inj, mul_right_inj' hb.ne'] at this
  exact this

/-- The image of a finite measure on `(0, ∞)` under `t ↦ e^{-bt}`, `b > 0`, has a finite
exponential moment. GAPS 4.7, Synopsis 4.7. -/
private theorem integrable_exp_abs_map_exp_neg_mul {b : ℝ} (hb : 0 < b) {μ : Measure ℝ}
    [IsFiniteMeasure μ] (hpos : ∀ᵐ t ∂μ, 0 < t) :
    Integrable (fun x : ℝ ↦ Real.exp (1 * |x|)) (μ.map fun t ↦ Real.exp (-(b * t))) := by
  refine (measurableEmbedding_exp_neg_mul hb).integrable_map_iff.2 ?_
  refine Integrable.of_bound (C := Real.exp 1) (by fun_prop) ?_
  filter_upwards [hpos] with t ht
  simp only [Function.comp, one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Real.exp_le_exp, Real.exp_le_one_iff, Left.neg_nonpos_iff]
  positivity

/-- The moments of `x ↦ ψ(-log x / b)` against the image of `e^{-bt} dt` on `(0, ∞)` under
`t ↦ e^{-bt}` are the integrals `∫₀^∞ e^{-(n+1)bt} ψ(t) dt`. GAPS 4.7, Synopsis 4.7. -/
private theorem integral_pow_mul_map_exp_neg_mul {b : ℝ} (hb : 0 < b) (ψ : ℝ → ℂ) (n : ℕ) :
    ∫ x, (algebraMap ℝ ℂ x) ^ n * ψ (-Real.log x / b) ∂(((volume.restrict (Ioi (0 : ℝ))).withDensity
      fun t ↦ ENNReal.ofReal (Real.exp (-(b * t)))).map fun t ↦ Real.exp (-(b * t))) =
      ∫ t in Ioi (0 : ℝ), cexp (-((n + 1) * b * t)) * ψ t := by
  rw [(measurableEmbedding_exp_neg_mul hb).integral_map,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)]
  · refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [Real.log_exp, neg_neg, mul_div_cancel_left₀ _ hb.ne',
      ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul, Complex.coe_algebraMap,
      Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · exact Eventually.of_forall fun t ↦ ENNReal.ofReal_lt_top

/-- **Vanishing exponential moments, scalar case**: if `b > 0` and `ψ : ℝ → ℂ` is bounded and
continuous on `(0, ∞)` with `∫₀^∞ e^{-(n+1)bt} ψ(t) dt = 0` for `n = 0, 1, 2, …`, then `ψ = 0`
on `(0, ∞)`. The substitution `x = e^{-bt}` reduces this to vanishing polynomial moments on
`(0, 1)`. GAPS 4.7, Synopsis 4.7; Doetsch, Theorem 5.1, p. 21. -/
theorem eqOn_zero_of_forall_integral_cexp_mul_eq_zero {ψ : ℝ → ℂ} {b : ℝ} (hb : 0 < b)
    (hc : ContinuousOn ψ (Ioi 0)) (hbd : ∃ C, ∀ t ∈ Ioi (0 : ℝ), ‖ψ t‖ ≤ C)
    (h : ∀ n : ℕ, ∫ t in Ioi (0 : ℝ), cexp (-((n + 1) * b * t)) * ψ t = 0) :
    EqOn ψ 0 (Ioi 0) := by
  obtain ⟨C, hC⟩ := hbd
  set d : ℝ → ENNReal := fun t ↦ ENNReal.ofReal (Real.exp (-(b * t)))
  set μ := (volume.restrict (Ioi (0 : ℝ))).withDensity d
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_exp hb
  have hμ : μ ≪ volume.restrict (Ioi 0) := withDensity_absolutelyContinuous _ _
  have hμ' : volume.restrict (Ioi (0 : ℝ)) ≪ μ := withDensity_absolutelyContinuous'
    (by fun_prop) (Eventually.of_forall fun t ↦ by simp [d, Real.exp_pos])
  have he := measurableEmbedding_exp_neg_mul hb
  have hGe : ∀ t, ψ (-Real.log (Real.exp (-(b * t))) / b) = ψ t := fun t ↦ by
    rw [Real.log_exp, neg_neg, mul_div_cancel_left₀ _ hb.ne']
  have hpos : ∀ᵐ t ∂μ, 0 < t := hμ (ae_restrict_mem measurableSet_Ioi)
  have hG2 : MemLp (fun x ↦ ψ (-Real.log x / b)) 2 (μ.map fun t ↦ Real.exp (-(b * t))) := by
    rw [he.memLp_map_measure_iff, Function.comp_def]
    simp only [hGe]
    refine MemLp.of_bound ((hc.aestronglyMeasurable measurableSet_Ioi).mono_ac hμ) C ?_
    filter_upwards [hpos] with t ht using hC t ht
  have hz := TauCeti.ae_eq_zero_of_forall_moment_eq_zero_of_exists_integrable_exp
    ⟨1, one_pos, integrable_exp_abs_map_exp_neg_mul hb hpos⟩ hG2
    fun n ↦ (integral_pow_mul_map_exp_neg_mul hb ψ n).trans (h n)
  rw [EventuallyEq, he.ae_map_iff] at hz
  have hz' : ψ =ᵐ[μ] 0 := by
    filter_upwards [hz] with t ht
    rw [← hGe t]
    exact ht
  exact Measure.eqOn_open_of_ae_eq (hμ'.ae_le hz') isOpen_Ioi hc continuousOn_const

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A function bounded and a.e. strongly measurable on `(0, ∞)` has an absolutely convergent
integral against `e^{-zt}` for `re z > 0`. GAPS 4.7, Synopsis 4.7. -/
private theorem integrableOn_cexp_smul_of_bound {φ : ℝ → E} {z : ℂ} (hz : 0 < z.re)
    (hm : AEStronglyMeasurable φ (volume.restrict (Ioi 0))) {C : ℝ}
    (hC : ∀ t ∈ Ioi (0 : ℝ), ‖φ t‖ ≤ C) :
    IntegrableOn (fun t : ℝ ↦ cexp (-(z * t)) • φ t) (Ioi 0) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hz).const_mul C)
    ((continuous_cexp_neg_mul z).aestronglyMeasurable.smul hm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_smul, norm_cexp_neg_mul, mul_comm C, neg_mul]
  exact mul_le_mul_of_nonneg_left (hC t ht) (Real.exp_pos _).le

variable [CompleteSpace E]

/-- **Vanishing exponential moments**: if `b > 0` and `φ` is bounded and continuous on `(0, ∞)`
with `∫₀^∞ e^{-(n+1)bt} φ(t) dt = 0` for `n = 0, 1, 2, …`, then `φ = 0` on `(0, ∞)`. GAPS 4.7,
Synopsis 4.7; Doetsch, Theorem 5.1, p. 21. -/
theorem eqOn_zero_of_forall_integral_cexp_smul_eq_zero {φ : ℝ → E} {b : ℝ} (hb : 0 < b)
    (hc : ContinuousOn φ (Ioi 0)) (hbd : ∃ C, ∀ t ∈ Ioi (0 : ℝ), ‖φ t‖ ≤ C)
    (h : ∀ n : ℕ, ∫ t in Ioi (0 : ℝ), cexp (-((n + 1) * b * t)) • φ t = 0) :
    EqOn φ 0 (Ioi 0) := by
  obtain ⟨C, hC⟩ := hbd
  intro t ht
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ) fun ℓ ↦ ?_
  refine eqOn_zero_of_forall_integral_cexp_mul_eq_zero (ψ := fun t ↦ ℓ (φ t)) hb
    (ℓ.continuous.comp_continuousOn hc) ⟨‖ℓ‖ * C, fun t ht ↦ ?_⟩ (fun n ↦ ?_) ht
  · exact (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg ℓ))
  · have hz : 0 < (((n : ℂ) + 1) * b).re := by
      simp only [mul_re, add_re, natCast_re, one_re, ofReal_re, add_im, natCast_im, one_im,
        add_zero, ofReal_im, mul_zero, sub_zero]
      positivity
    have hi := integrableOn_cexp_smul_of_bound hz (hc.aestronglyMeasurable measurableSet_Ioi) hC
    have hfun : (fun t : ℝ ↦ cexp (-((n + 1) * b * t)) * ℓ (φ t)) =
        fun t : ℝ ↦ ℓ (cexp (-((n + 1) * b * t)) • φ t) :=
      funext fun t ↦ by rw [ℓ.map_smul, smul_eq_mul]
    rw [hfun, ℓ.integral_comp_comm hi, h n, map_zero]

end Moments

section Primitive

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Vanishing primitive**: if `g` is locally integrable on `[0, ∞)` and `∫₀^t g = 0` for every
`t > 0`, then `g = 0` a.e. on `(0, ∞)`, by the Lebesgue differentiation theorem. GAPS 4.7,
Synopsis 4.7. -/
theorem ae_eq_zero_of_forall_intervalIntegral_eq_zero {g : ℝ → F}
    (hg : LocallyIntegrableOn g (Ici 0)) (h : ∀ t, 0 < t → ∫ τ in (0 : ℝ)..t, g τ = 0) :
    g =ᵐ[volume.restrict (Ioi 0)] 0 := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
  have hd := ae_all_iff.2 fun N : ℕ ↦
    (intervalIntegrable_of_locallyIntegrableOn hg N.cast_nonneg).ae_hasDerivAt_integral
  filter_upwards [hd] with x hx hx0
  obtain ⟨N, hN⟩ := exists_nat_gt x
  have hxN : x ∈ uIcc 0 (N : ℝ) := by
    rw [uIcc_of_le N.cast_nonneg]
    exact ⟨le_of_lt hx0, hN.le⟩
  have hev : (fun y ↦ ∫ τ in (0 : ℝ)..y, g τ) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [Ioi_mem_nhds hx0] with y hy using h y hy
  exact (hx N hxN 0 left_mem_uIcc).unique ((hasDerivAt_const x (0 : F)).congr_of_eventuallyEq hev)

end Primitive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The primitive `φ(t) = ∫₀^t e^{-aτ} (f - g)(τ) dτ` in Lerch's theorem has vanishing moments
`∫₀^∞ e^{-(n+1)bt} φ(t) dt = 0`. GAPS 4.7, Synopsis 4.7; Doetsch, Theorem 5.1, p. 21. -/
private theorem integral_cexp_smul_primitive_sub_eq_zero {f g : ℝ → E} {a b : ℝ} (hb : 0 < b)
    (hf : LaplaceConvergent f a) (hg : LaplaceConvergent g a)
    (h : ∀ n : ℕ, laplace f (a + (n + 1) * b) = laplace g (a + (n + 1) * b)) (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), cexp (-((n + 1) * b * t)) •
      (∫ τ in (0 : ℝ)..t, cexp (-(a * τ)) • (f - g) τ) = 0 := by
  have hs : (a : ℂ).re < ((a : ℂ) + (n + 1) * b).re := by
    simp only [add_re, ofReal_re, mul_re, natCast_re, one_re, add_im, natCast_im, one_im,
      add_zero, ofReal_im, mul_zero, sub_zero, lt_add_iff_pos_right]
    positivity
  have h1 := (hf.hasLaplace.sub hg.hasLaplace).laplaceConvergent.laplace_eq_smul_integral_primitive
    hs
  rw [laplace_sub (hf.of_re_lt hs) (hg.of_re_lt hs), h n, sub_self, add_sub_cancel_left] at h1
  refine (smul_eq_zero.1 h1.symm).resolve_left ?_
  exact mul_ne_zero (by exact_mod_cast n.succ_ne_zero) (by exact_mod_cast hb.ne')

/-- **Lerch's theorem**: if the Laplace integrals of `f` and `g` converge at the real point `a`,
`b > 0`, and `𝓛 f (a + nb) = 𝓛 g (a + nb)` for `n = 1, 2, …`, then `f = g` a.e. on `(0, ∞)`. This
weakens Doetsch's "`a` above both abscissae" to convergence at `a`. GAPS 4.7, Synopsis 4.7;
Doetsch, Theorem 5.1, p. 21; ABHN, Theorem 1.7.3, p. 40. -/
theorem ae_eq_of_laplace_eq_arithmetic {f g : ℝ → E} {a b : ℝ} (hb : 0 < b)
    (hf : LaplaceConvergent f a) (hg : LaplaceConvergent g a)
    (h : ∀ n : ℕ, laplace f (a + (n + 1) * b) = laplace g (a + (n + 1) * b)) :
    f =ᵐ[volume.restrict (Ioi 0)] g := by
  have hD : LaplaceConvergent (f - g) a := (hf.hasLaplace.sub hg.hasLaplace).laplaceConvergent
  have hloc := hD.locallyIntegrableOn
  have hφ : EqOn (fun t ↦ ∫ τ in (0 : ℝ)..t, cexp (-(a * τ)) • (f - g) τ) 0 (Ioi 0) := by
    refine eqOn_zero_of_forall_integral_cexp_smul_eq_zero hb
      ((continuousOn_primitive_cexp_smul hloc a).mono Ioi_subset_Ici_self) ?_
      (integral_cexp_smul_primitive_sub_eq_zero hb hf hg h)
    obtain ⟨C, hC⟩ := hD.hasLaplace.exists_bound_primitive
    exact ⟨C, fun t ht ↦ hC t (le_of_lt ht)⟩
  have hz := ae_eq_zero_of_forall_intervalIntegral_eq_zero
    (hloc.continuousOn_smul isClosed_Ici.isLocallyClosed (continuous_cexp_neg_mul a).continuousOn)
    fun t ht ↦ hφ ht
  filter_upwards [hz] with t ht
  exact sub_eq_zero.1 ((smul_eq_zero.1 ht).resolve_left (Complex.exp_ne_zero _))

/-- The set of real `t` with `e^{-pt} = 1` is countable when `p ≠ 0`. GAPS 4.7, Synopsis 4.7. -/
private theorem countable_setOf_cexp_neg_mul_eq_one {p : ℂ} (hp : p ≠ 0) :
    {t : ℝ | cexp (-(p * t)) = 1}.Countable := by
  refine (countable_range fun n : ℤ ↦ (-(n * (2 * Real.pi * I)) / p).re).mono fun t ht ↦ ?_
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 ht
  refine ⟨n, ?_⟩
  dsimp only
  rw [← hn, neg_neg, mul_div_cancel_left₀ _ hp, ofReal_re]

/-- **A Laplace transform is not periodic**: if `p ≠ 0` and `𝓛 f (s + p) = 𝓛 f (s)` whenever `s`
and `s + p` lie in the half-plane of convergence, then `𝓛 f = 0` there. GAPS 4.7, Synopsis 4.7;
Doetsch, Theorem 5.6, p. 24. -/
theorem laplace_eq_zero_of_periodic {f : ℝ → E} {p : ℂ} (hp : p ≠ 0)
    (hper : ∀ s : ℂ, abscissaOfConv f < (s.re : EReal) →
      abscissaOfConv f < ((s + p).re : EReal) → laplace f (s + p) = laplace f s) :
    ∀ s : ℂ, abscissaOfConv f < (s.re : EReal) → laplace f s = 0 := by
  intro s hs
  wlog hp0 : 0 ≤ p.re generalizing p
  · refine this (neg_ne_zero.2 hp) (fun z h1 h2 ↦ ?_) (by rw [neg_re]; linarith)
    have := hper (z + -p) h2 (by rwa [neg_add_cancel_right])
    rw [neg_add_cancel_right] at this
    exact this.symm
  have hconv : ∀ z : ℂ, s.re ≤ z.re → LaplaceConvergent f z := fun z hz ↦
    laplaceConvergent_of_abscissaOfConv_lt (hs.trans_le (EReal.coe_le_coe_iff.2 hz))
  have hf' : ∀ z : ℂ, s.re ≤ z.re → HasLaplace (fun t ↦ cexp (-(p * t)) • f t - f t) z
      (laplace f (z + p) - laplace f z) := fun z hz ↦
    (hasLaplace_cexp_smul_iff.2 (hconv _ (by rw [add_re]; linarith)).hasLaplace).sub
      (hconv z hz).hasLaplace
  have hae := ae_eq_of_laplace_eq_arithmetic (g := 0) one_pos (hf' s.re (by simp)).laplaceConvergent
    (hasLaplace_zero _).laplaceConvergent fun n ↦ ?_
  · have hnz : ∀ᵐ t, t ∉ {t : ℝ | cexp (-(p * t)) = 1} :=
      measure_eq_zero_iff_ae_notMem.1 ((countable_setOf_cexp_neg_mul_eq_one hp).measure_zero _)
    have hf0 : f =ᵐ[volume.restrict (Ioi 0)] 0 := by
      filter_upwards [hae, ae_restrict_of_ae hnz] with t ht hnt
      have h1 : (cexp (-(p * t)) - 1) • f t = 0 := by rw [sub_smul, one_smul]; exact ht
      exact (smul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hnt)
    rw [laplace_congr_ae hf0, laplace_zero]
  · have hre : s.re < ((s.re : ℂ) + (n + 1) * (1 : ℝ)).re := by
      simp only [ofReal_one, mul_one, add_re, ofReal_re, natCast_re, one_re, lt_add_iff_pos_right]
      linarith
    rw [(hf' _ hre.le).laplace_eq, laplace_zero, sub_eq_zero]
    refine hper _ (hs.trans (EReal.coe_lt_coe_iff.2 hre)) ?_
    exact hs.trans (EReal.coe_lt_coe_iff.2 (by rw [add_re]; linarith))

/-- **Functions vanishing beyond `h`**: if the Laplace integral of `f` converges somewhere and
`h ≥ 0`, then `f = 0` a.e. on `(h, ∞)` if and only if `𝓛 f` extends from `re s > σ_c` to an
entire function `G` with `‖G(x + iy)‖ ≤ C` and `‖G(-x + iy)‖ ≤ C e^{hx}` for `x ≥ 0`. GAPS 4.14,
Synopsis 4.14; Doetsch, Theorem 27.3, p. 181. -/
theorem ae_eq_zero_Ioi_iff_exists_entire {f : ℝ → E} {s₀ : ℂ} {h : ℝ} (hh : 0 ≤ h)
    (hf : LaplaceConvergent f s₀) :
    (∀ᵐ t ∂(volume.restrict (Ioi h)), f t = 0) ↔
      ∃ G : ℂ → E, Differentiable ℂ G ∧
        (∀ s : ℂ, abscissaOfConv f < (s.re : EReal) → G s = laplace f s) ∧
        ∃ C, ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ,
          ‖G (x + y * I)‖ ≤ C ∧ ‖G (-x + y * I)‖ ≤ C * Real.exp (h * x) := by
  -- BLOCKED: the Paley–Wiener characterization needs Phragmén–Lindelöf and an inversion
  -- formula, neither of which is in SFIT.
  sorry

end SFIT.Laplace
