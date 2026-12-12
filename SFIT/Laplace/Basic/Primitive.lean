/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Laplace.Basic.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# The primitive representation of a convergent Laplace integral

If the Laplace integral of `f` converges at `s₀`, the primitive
`φ(t) = ∫₀^t e^{-s₀τ} f(τ) dτ` is continuous and bounded on `[0, ∞)`, and for `re s > re s₀`
the Laplace integral converges at `s` with
`𝓛 f (s) = (s - s₀) ∫₀^∞ e^{-(s - s₀)t} φ(t) dt`, the last integral converging absolutely.
This is the fundamental theorem on the half-plane of convergence: Doetsch, *Introduction to the
Theory and Application of the Laplace Transformation*, Theorem 3.4, p. 16; ABHN, Proposition
1.4.1, p. 28. Synopsis 4.1(i); `GAPS.md` entry 4.1 and foundation F4.

## Main results

* `SFIT.Laplace.intervalIntegral_cexp_smul_eq`: integration by parts against a primitive on a
  compact interval, `∫₀^T e^{-zt} g = e^{-zT} ∫₀^T g + z ∫₀^T e^{-zt} (∫₀^t g) dt`, proved by
  Fubini on the triangle `0 < τ ≤ t ≤ T`.
* `SFIT.Laplace.continuousOn_primitive`, `SFIT.Laplace.continuousOn_primitive_cexp_smul`,
  `SFIT.Laplace.HasLaplace.exists_bound_primitive`: the primitive is continuous, and bounded
  when the Laplace integral converges.
* `SFIT.Laplace.LaplaceConvergent.laplaceIntegrable_primitive`,
  `SFIT.Laplace.LaplaceConvergent.hasLaplace_of_re_lt`,
  `SFIT.Laplace.LaplaceConvergent.laplace_eq_smul_integral_primitive`: the representation.
* `SFIT.Laplace.LaplaceConvergent.of_re_lt`: convergence persists to the right half-plane.
* `SFIT.Laplace.hasLaplace_one`, `SFIT.Laplace.hasLaplace_const`: the transform of a constant,
  `𝓛 [A] (s) = s⁻¹ • A` for `re s > 0`.
-/

public noncomputable section

open MeasureTheory Filter Set Topology Complex

namespace SFIT.Laplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

section IntegrationByParts

/-- `z ∫_τ^T e^{-zt} dt = e^{-zτ} - e^{-zT}`, including `z = 0`. GAPS 4.1, Synopsis 4.1. -/
theorem mul_intervalIntegral_cexp_neg_mul (z : ℂ) (τ T : ℝ) :
    z * ∫ t in τ..T, cexp (-(z * t)) = cexp (-(z * τ)) - cexp (-(z * T)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have h := integral_exp_mul_complex (a := τ) (b := T) (neg_ne_zero.2 hz)
  simp only [neg_mul] at h
  rw [h]
  field_simp
  ring

/-- For `0 ≤ t ≤ T`, the primitive `∫₀^t g` as an integral over `(0, T]` of an indicator.
GAPS 4.1, Synopsis 4.1. -/
theorem intervalIntegral_eq_setIntegral_indicator {g : ℝ → E} {t T : ℝ} (ht : 0 ≤ t)
    (htT : t ≤ T) :
    ∫ τ in (0 : ℝ)..t, g τ = ∫ τ in Ioc 0 T, (Iic t).indicator g τ := by
  have hs : Ioc 0 T ∩ Iic t = Ioc 0 t := by
    ext τ
    simp only [mem_Ioc, mem_inter_iff, mem_Iic]
    constructor
    · rintro ⟨⟨h0, -⟩, h1⟩
      exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩
      exact ⟨⟨h0, h1.trans htT⟩, h1⟩
  rw [intervalIntegral.integral_of_le ht, setIntegral_indicator measurableSet_Iic, hs]

/-- The triangle integrand `(t, τ) ↦ 1_{τ ≤ t} e^{-zt} g(τ)` is integrable on `(0, T]²`.
GAPS 4.1, Synopsis 4.1. -/
theorem integrable_triangle_cexp_smul {g : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hg : IntervalIntegrable g volume 0 T) (z : ℂ) :
    Integrable ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator fun p ↦ cexp (-(z * p.1)) • g p.2)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T))) := by
  have hk : Integrable (fun t : ℝ ↦ cexp (-(z * t))) (volume.restrict (Ioc 0 T)) :=
    ((continuous_cexp_neg_mul z).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hg' : Integrable g (volume.restrict (Ioc 0 T)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hg
  exact (hk.smul_prod hg').indicator (measurableSet_le measurable_snd measurable_fst)

/-- For `τ ∈ (0, T]`, the inner `t`-integral over `(0, T]` of the triangle integrand
`(t, τ) ↦ 1_{τ ≤ t} e^{-zt} g(τ)` is `(∫_τ^T e^{-zt} dt) • g(τ)`. GAPS 4.1, Synopsis 4.1. -/
theorem setIntegral_triangle_cexp_smul [CompleteSpace E] (g : ℝ → E) (z : ℂ) {τ T : ℝ}
    (hτ : τ ∈ Ioc 0 T) :
    ∫ t in Ioc 0 T,
        {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p ↦ cexp (-(z * p.1)) • g p.2) (t, τ) =
      (∫ t in τ..T, cexp (-(z * t))) • g τ := by
  have : (fun t ↦ {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p ↦ cexp (-(z * p.1)) • g p.2)
      (t, τ)) = (Ici τ).indicator fun t ↦ cexp (-(z * t)) • g τ := by
    funext t
    by_cases h : τ ≤ t <;> simp [indicator, h]
  rw [this, setIntegral_indicator measurableSet_Ici, integral_smul_const,
    intervalIntegral.integral_of_le hτ.2]
  congr 1
  refine setIntegral_congr_set ?_
  have hs : Ioc 0 T ∩ Ici τ = Icc τ T := by
    ext t
    simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨hτ.1.trans_le h1, h2⟩, h1⟩
  rw [hs]
  exact Ioc_ae_eq_Icc.symm

/-- **Integration by parts against a primitive.** For `g` integrable on `[0, T]` and any complex
`z`, `∫₀^T e^{-zt} g(t) dt = e^{-zT} ∫₀^T g + z ∫₀^T e^{-zt} (∫₀^t g(τ) dτ) dt`. The proof is
Fubini on the triangle `0 < τ ≤ t ≤ T`, so `g` need not be continuous. GAPS 4.1, Synopsis 4.1. -/
theorem intervalIntegral_cexp_smul_eq [CompleteSpace E] {g : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hg : IntervalIntegrable g volume 0 T) (z : ℂ) :
    ∫ t in (0 : ℝ)..T, cexp (-(z * t)) • g t =
      cexp (-(z * T)) • (∫ t in (0 : ℝ)..T, g t) +
        z • ∫ t in (0 : ℝ)..T, cexp (-(z * t)) • ∫ τ in (0 : ℝ)..t, g τ := by
  set G : ℝ × ℝ → E := {p : ℝ × ℝ | p.2 ≤ p.1}.indicator fun p ↦ cexp (-(z * p.1)) • g p.2
  have hG := integrable_triangle_cexp_smul hT hg z
  have hgI : IntegrableOn g (Ioc 0 T) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1 hg
  -- inner integrals in `τ`
  have h₁ : ∀ t ∈ Ioc 0 T, cexp (-(z * t)) • ∫ τ in (0 : ℝ)..t, g τ =
      ∫ τ in Ioc 0 T, G (t, τ) := by
    intro t ht
    rw [intervalIntegral_eq_setIntegral_indicator ht.1.le ht.2, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
    by_cases hτ : τ ≤ t <;> simp [G, indicator, hτ]
  -- inner integrals in `t`
  have h₂ : ∀ τ ∈ Ioc 0 T, ∫ t in Ioc 0 T, G (t, τ) =
      (∫ t in τ..T, cexp (-(z * t))) • g τ := fun τ hτ ↦ setIntegral_triangle_cexp_smul g z hτ
  have hswap := integral_integral_swap (f := fun t τ ↦ G (t, τ)) hG
  have hsub : IntegrableOn (fun τ : ℝ ↦ cexp (-(z * τ)) • g τ) (Ioc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).2
        (((intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 hg).continuousOn_smul
          (continuous_cexp_neg_mul z).continuousOn isCompact_Icc))
  have hgc : IntegrableOn (fun τ ↦ cexp (-(z * T)) • g τ) (Ioc 0 T) := hgI.smul _
  have key : z • ∫ t in (0 : ℝ)..T, cexp (-(z * t)) • ∫ τ in (0 : ℝ)..t, g τ =
      (∫ τ : ℝ in Ioc 0 T, cexp (-(z * τ)) • g τ) - cexp (-(z * T)) • ∫ τ in Ioc 0 T, g τ := by
    rw [intervalIntegral.integral_of_le hT, setIntegral_congr_fun measurableSet_Ioc h₁, hswap,
      setIntegral_congr_fun measurableSet_Ioc h₂, ← integral_smul, ← integral_smul]
    rw [← integral_sub hsub hgc]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
    simp only [smul_smul, mul_intervalIntegral_cexp_neg_mul, sub_smul]
  rw [key, intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
  exact (add_sub_cancel _ _).symm

end IntegrationByParts

section Primitive

variable {f : ℝ → E} {s₀ s : ℂ} {F : E}

/-- The primitive `t ↦ ∫₀^t f` of a function locally integrable on `[0, ∞)` is continuous on
`[0, ∞)`. GAPS 4.1, Synopsis 4.1. -/
theorem continuousOn_primitive (hf : LocallyIntegrableOn f (Ici 0)) :
    ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, f τ) (Ici 0) := by
  intro x hx
  have hx0 : (0 : ℝ) ≤ x := hx
  have hx' : (0 : ℝ) ≤ x + 1 := by linarith
  have hc : ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, f τ) (Icc 0 (x + 1)) := by
    have := intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_of_locallyIntegrableOn hf hx') left_mem_uIcc
    rwa [uIcc_of_le hx'] at this
  refine (hc x ⟨hx0, by linarith⟩).mono_of_mem_nhdsWithin ?_
  rw [← Ici_inter_Iic]
  exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))

/-- The primitive `t ↦ ∫₀^t e^{-s₀τ} f(τ) dτ` of a function locally integrable on `[0, ∞)` is
continuous on `[0, ∞)`. GAPS 4.1, Synopsis 4.1. -/
theorem continuousOn_primitive_cexp_smul (hf : LocallyIntegrableOn f (Ici 0)) (s₀ : ℂ) :
    ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, cexp (-(s₀ * τ)) • f τ) (Ici 0) :=
  continuousOn_primitive (hf.continuousOn_smul isClosed_Ici.isLocallyClosed
    (continuous_cexp_neg_mul s₀).continuousOn)

omit [NormedSpace ℂ E] in
/-- A function continuous on `[0, ∞)` with a limit at `∞` is bounded on `[0, ∞)`. GAPS 4.1,
Synopsis 4.1. -/
theorem exists_norm_le_of_continuousOn_Ici_of_tendsto {Φ : ℝ → E} (hΦ : ContinuousOn Φ (Ici 0))
    {A : E} (hA : Tendsto Φ atTop (𝓝 A)) : ∃ M, ∀ t, 0 ≤ t → ‖Φ t‖ ≤ M := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1
    (hA.norm.eventually (eventually_le_nhds (lt_add_one ‖A‖)))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hΦ.mono fun x (hx : x ∈ Icc 0 T₀) ↦ hx.1)
  refine ⟨max C (‖A‖ + 1), fun t ht ↦ ?_⟩
  rcases le_total t T₀ with h | h
  · exact (hC t ⟨ht, h⟩).trans (le_max_left _ _)
  · exact (hT₀ t h).trans (le_max_right _ _)

/-- The primitive `t ↦ ∫₀^t e^{-s₀τ} f(τ) dτ` of a convergent Laplace integral is bounded on
`[0, ∞)`. GAPS 4.1, Synopsis 4.1. -/
theorem HasLaplace.exists_bound_primitive (hf : HasLaplace f s₀ F) :
    ∃ C, ∀ t, 0 ≤ t → ‖∫ τ in (0 : ℝ)..t, cexp (-(s₀ * τ)) • f τ‖ ≤ C :=
  exists_norm_le_of_continuousOn_Ici_of_tendsto (continuousOn_primitive_cexp_smul hf.1 s₀)
    hf.tendsto

/-- The truncated kernel `e^{-zT}` tends to `0` as `T → ∞` when `re z > 0`. GAPS 4.1,
Synopsis 4.1. -/
theorem tendsto_cexp_neg_mul_atTop {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun T : ℝ ↦ cexp (-(z * T))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_cexp_neg_mul]
  exact Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hz))

/-- **Constants**: `𝓛 [1] (s) = 1 / s` for `re s > 0`. GAPS 5.11, Synopsis 5.11. -/
theorem hasLaplace_one {s : ℂ} (hs : 0 < s.re) : HasLaplace (fun _ : ℝ ↦ (1 : ℂ)) s s⁻¹ := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  refine ⟨continuousOn_const.locallyIntegrableOn measurableSet_Ici, ?_⟩
  have hlim := ((tendsto_cexp_neg_mul_atTop hs).const_sub 1).const_mul s⁻¹
  rw [sub_zero, mul_one] at hlim
  refine hlim.congr fun T ↦ ?_
  have h := mul_intervalIntegral_cexp_neg_mul s 0 T
  rw [ofReal_zero, mul_zero, neg_zero, Complex.exp_zero] at h
  simp only [smul_eq_mul, mul_one]
  rw [← h, inv_mul_cancel_left₀ hs0]

/-- **Constants**: `𝓛 [A] (s) = s⁻¹ • A` for a vector `A` and `re s > 0`. GAPS 5.11,
Synopsis 5.11. -/
theorem hasLaplace_const [CompleteSpace E] (A : E) {s : ℂ} (hs : 0 < s.re) :
    HasLaplace (fun _ : ℝ ↦ A) s (s⁻¹ • A) := by
  simpa using (hasLaplace_one hs).smul_const A

/-- **Primitive representation, absolute convergence**: if the Laplace integral of `f` converges
at `s₀` and `re s₀ < re s`, the primitive `φ(t) = ∫₀^t e^{-s₀τ} f(τ) dτ` has an absolutely
convergent Laplace integral at `s - s₀`. GAPS 4.1, Synopsis 4.1(i); Doetsch, Theorem 3.4, p. 16. -/
theorem LaplaceConvergent.laplaceIntegrable_primitive (hf : LaplaceConvergent f s₀)
    (hs : s₀.re < s.re) :
    LaplaceIntegrable (fun t ↦ ∫ τ in (0 : ℝ)..t, cexp (-(s₀ * τ)) • f τ) (s - s₀) := by
  obtain ⟨C, hC⟩ := hf.hasLaplace.exists_bound_primitive
  have hz : 0 < (s - s₀).re := by simp only [sub_re]; linarith
  rw [laplaceIntegrable_iff_integrableOn_norm]
  refine ⟨(continuousOn_primitive_cexp_smul hf.locallyIntegrableOn s₀).aestronglyMeasurable
    measurableSet_Ici |>.mono_measure (Measure.restrict_mono Ioi_subset_Ici_self le_rfl), ?_⟩
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hz).const_mul C) ?_ ?_
  · refine (Real.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul ?_
    exact ((continuousOn_primitive_cexp_smul hf.locallyIntegrableOn s₀).aestronglyMeasurable
      measurableSet_Ici |>.mono_measure (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)).norm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_norm, mul_comm C, neg_mul]
    exact mul_le_mul_of_nonneg_left (hC t (le_of_lt ht)) (Real.exp_pos _).le

/-- **Primitive representation**: if the Laplace integral of `f` converges at `s₀` and
`re s₀ < re s`, it converges at `s` and `𝓛 f (s) = (s - s₀) ∫₀^∞ e^{-(s - s₀)t} φ(t) dt` with
`φ(t) = ∫₀^t e^{-s₀τ} f(τ) dτ`. GAPS 4.1, Synopsis 4.1(i); Doetsch, Theorem 3.4, p. 16; ABHN,
Proposition 1.4.1, p. 28. -/
theorem LaplaceConvergent.hasLaplace_of_re_lt [CompleteSpace E] (hf : LaplaceConvergent f s₀)
    (hs : s₀.re < s.re) :
    HasLaplace f s ((s - s₀) •
      laplace (fun t ↦ ∫ τ in (0 : ℝ)..t, cexp (-(s₀ * τ)) • f τ) (s - s₀)) := by
  have hz : 0 < (s - s₀).re := by simp only [sub_re]; linarith
  have hφ := hf.laplaceIntegrable_primitive hs
  refine ⟨hf.locallyIntegrableOn, ?_⟩
  have hlim := ((tendsto_cexp_neg_mul_atTop hz).smul hf.tendsto).add
    (hφ.hasLaplace.tendsto.const_smul (s - s₀))
  rw [zero_smul, zero_add, ← hφ.laplace_eq_integral] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [← intervalIntegral_cexp_smul_eq hT
    (intervalIntegrable_cexp_smul hf.locallyIntegrableOn s₀ hT)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [smul_smul, ← Complex.exp_add]
  ring_nf

/-- The primitive representation as an equation: `𝓛 f (s) = (s - s₀) ∫₀^∞ e^{-(s - s₀) t} Φ(t) dt`
for `re s > re s₀`, with `Φ(t) = ∫₀^t e^{-s₀τ} f(τ) dτ`, the last integral a Bochner integral.
GAPS 4.1, Synopsis 4.1(i); Doetsch, Theorem 3.4, p. 16. -/
theorem LaplaceConvergent.laplace_eq_smul_integral_primitive [CompleteSpace E]
    (hf : LaplaceConvergent f s₀) (hs : s₀.re < s.re) :
    laplace f s = (s - s₀) • ∫ t : ℝ in Ioi 0, cexp (-((s - s₀) * t)) •
      (∫ τ in (0 : ℝ)..t, cexp (-(s₀ * τ)) • f τ) := by
  rw [(hf.hasLaplace_of_re_lt hs).laplace_eq,
    (hf.laplaceIntegrable_primitive hs).laplace_eq_integral]

/-- **Convergence persists to the right**: if the Laplace integral of `f` converges at `s₀`, it
converges at every `s` with `re s₀ < re s`. GAPS 4.1, Synopsis 4.1(i); Doetsch, Theorem 3.4,
p. 16. -/
theorem LaplaceConvergent.of_re_lt [CompleteSpace E] (hf : LaplaceConvergent f s₀)
    (hs : s₀.re < s.re) :
    LaplaceConvergent f s :=
  (hf.hasLaplace_of_re_lt hs).laplaceConvergent

end Primitive

end SFIT.Laplace
