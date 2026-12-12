/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The Laplace transform as an improper integral

The one-sided Laplace transform `𝓛 f (s) = ∫₀^∞ e^{-st} f(t) dt` of a function `f : ℝ → E` with
values in a complex normed space, at a complex point `s`, defined as the limit as `T → ∞` of the
truncated integrals `∫₀^T e^{-st} f(t) dt`. This is the notion of convergence of Doetsch,
*Introduction to the Theory and Application of the Laplace Transformation*, §3, pp. 13–17, and of
Arendt–Batty–Hieber–Neubrander, *Vector-valued Laplace Transforms and Cauchy Problems*, §1.4,
p. 27; it includes conditionally convergent integrals. Synopsis 4.1; `GAPS.md` §4, "Definitions
needed".

## Main definitions

* `SFIT.Laplace.HasLaplace f s F`: `f` is locally integrable on `[0, ∞)` and the truncated
  integrals `∫₀^T e^{-st} f(t) dt` tend to `F` as `T → ∞`.
* `SFIT.Laplace.LaplaceConvergent f s`: the improper integral converges at `s`.
* `SFIT.Laplace.laplace f s`: its value, `0` where it diverges.
* `SFIT.Laplace.LaplaceIntegrable f s`: absolute convergence, integrability of `e^{-st} f(t)`
  on `(0, ∞)`; it depends on `re s` only (`SFIT.Laplace.laplaceIntegrable_iff_re`).

## Main results

* `SFIT.Laplace.HasLaplace.laplace_eq`, `SFIT.Laplace.LaplaceConvergent.hasLaplace`: the
  defining property of `laplace`; `SFIT.Laplace.laplace_of_not_convergent`: the junk value.
* Linearity (`HasLaplace.add`, `HasLaplace.const_smul`, `laplace_const_smul`, …), the passage
  from scalar to vector pairs (`HasLaplace.smul_const`) and
  invariance under change of `f` on a null subset of `(0, ∞)` (`laplace_congr_ae`).
* `SFIT.Laplace.LaplaceIntegrable.laplace_eq_integral`: under absolute convergence the
  transform is the Bochner integral over `(0, ∞)`.
* `SFIT.Laplace.LaplaceIntegrable.of_re_le` and `LaplaceIntegrable.norm_laplace_le`: absolute
  convergence persists to the right, with the bound `‖𝓛 f (s)‖ ≤ ∫₀^∞ e^{-x₀ t} ‖f(t)‖ dt`
  (Doetsch, Theorem 3.1, p. 13).

## Implementation notes

Local integrability on `[0, ∞)` is part of `HasLaplace`: without it the interval integrals of a
function such as `t ↦ 1/t` are all the junk value `0` and would "converge". The Bochner
transform with junk value `0` differs from `laplace` exactly where the integral converges only
conditionally; there `laplace` has the correct value.
-/

public noncomputable section

open MeasureTheory Filter Set Topology Complex

namespace SFIT.Laplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

section Convergence

/-- `HasLaplace f s F`: the Laplace integral `∫₀^∞ e^{-st} f(t) dt` converges, as an improper
integral, to `F`. That is, `f` is locally integrable on `[0, ∞)` and the truncated integrals
`∫₀^T e^{-st} f(t) dt` tend to `F` as `T → ∞`. GAPS 4.1, Synopsis 4.1; Doetsch, §3, p. 13; ABHN,
§1.4, p. 27. -/
@[expose] def HasLaplace (f : ℝ → E) (s : ℂ) (F : E) : Prop :=
  LocallyIntegrableOn f (Ici 0) ∧
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, cexp (-(s * t)) • f t) atTop (𝓝 F)

/-- The defining property of `HasLaplace`. GAPS 4.1, Synopsis 4.1. -/
theorem hasLaplace_iff {f : ℝ → E} {s : ℂ} {F : E} :
    HasLaplace f s F ↔ LocallyIntegrableOn f (Ici 0) ∧
      Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, cexp (-(s * t)) • f t) atTop (𝓝 F) :=
  Iff.rfl

/-- A function with a convergent Laplace integral is locally integrable on `[0, ∞)`. GAPS 4.1,
Synopsis 4.1. -/
theorem HasLaplace.locallyIntegrableOn {f : ℝ → E} {s : ℂ} {F : E} (h : HasLaplace f s F) :
    LocallyIntegrableOn f (Ici 0) :=
  h.1

/-- The truncated Laplace integrals converge to the value. GAPS 4.1, Synopsis 4.1. -/
theorem HasLaplace.tendsto {f : ℝ → E} {s : ℂ} {F : E} (h : HasLaplace f s F) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, cexp (-(s * t)) • f t) atTop (𝓝 F) :=
  h.2

/-- The value of a convergent Laplace integral is unique. GAPS 4.1, Synopsis 4.1. -/
theorem HasLaplace.unique {f : ℝ → E} {s : ℂ} {F G : E} (hF : HasLaplace f s F)
    (hG : HasLaplace f s G) : F = G :=
  tendsto_nhds_unique hF.2 hG.2

/-- `LaplaceConvergent f s`: the Laplace integral of `f` converges (possibly conditionally) at
`s`. GAPS 4.1, Synopsis 4.1. -/
@[expose] def LaplaceConvergent (f : ℝ → E) (s : ℂ) : Prop :=
  ∃ F, HasLaplace f s F

/-- The defining property of `LaplaceConvergent`. GAPS 4.1, Synopsis 4.1. -/
theorem laplaceConvergent_iff {f : ℝ → E} {s : ℂ} :
    LaplaceConvergent f s ↔ ∃ F, HasLaplace f s F :=
  Iff.rfl

/-- A Laplace integral with a value converges. GAPS 4.1, Synopsis 4.1. -/
theorem HasLaplace.laplaceConvergent {f : ℝ → E} {s : ℂ} {F : E} (h : HasLaplace f s F) :
    LaplaceConvergent f s :=
  ⟨F, h⟩

/-- A function with a convergent Laplace integral is locally integrable on `[0, ∞)`. GAPS 4.1,
Synopsis 4.1. -/
theorem LaplaceConvergent.locallyIntegrableOn {f : ℝ → E} {s : ℂ} (h : LaplaceConvergent f s) :
    LocallyIntegrableOn f (Ici 0) :=
  h.choose_spec.1

open scoped Classical in
/-- The Laplace transform `𝓛 f (s) = ∫₀^∞ e^{-st} f(t) dt` as an improper integral, the limit of
`∫₀^T e^{-st} f(t) dt` as `T → ∞`. Junk value: `0` when the improper integral diverges or `f` is
not locally integrable on `[0, ∞)` (`laplace_of_not_convergent`); the values of `f` on `(-∞, 0)`
are irrelevant. GAPS 4.1, Synopsis 4.1. -/
@[expose] def laplace (f : ℝ → E) (s : ℂ) : E :=
  if h : LaplaceConvergent f s then h.choose else 0

open scoped Classical in
/-- The defining formula of `laplace`. GAPS 4.1, Synopsis 4.1. -/
theorem laplace_def (f : ℝ → E) (s : ℂ) :
    laplace f s = if h : LaplaceConvergent f s then h.choose else 0 :=
  rfl

/-- Where the Laplace integral converges, `laplace` is its value. GAPS 4.1, Synopsis 4.1. -/
theorem LaplaceConvergent.hasLaplace {f : ℝ → E} {s : ℂ} (h : LaplaceConvergent f s) :
    HasLaplace f s (laplace f s) := by
  simp only [laplace, h, ↓reduceDIte]
  exact h.choose_spec

/-- The value of a convergent Laplace integral is `laplace f s`. GAPS 4.1, Synopsis 4.1. -/
theorem HasLaplace.laplace_eq {f : ℝ → E} {s : ℂ} {F : E} (h : HasLaplace f s F) :
    laplace f s = F :=
  h.laplaceConvergent.hasLaplace.unique h

/-- The junk value: `laplace f s = 0` where the Laplace integral diverges. GAPS 4.1,
Synopsis 4.1. -/
theorem laplace_of_not_convergent {f : ℝ → E} {s : ℂ} (h : ¬ LaplaceConvergent f s) :
    laplace f s = 0 := by
  simp only [laplace, h, ↓reduceDIte]

/-- `f` has Laplace transform `laplace f s` at `s` exactly when its Laplace integral converges
there. GAPS 4.1, Synopsis 4.1. -/
theorem hasLaplace_laplace_iff {f : ℝ → E} {s : ℂ} :
    HasLaplace f s (laplace f s) ↔ LaplaceConvergent f s :=
  ⟨HasLaplace.laplaceConvergent, LaplaceConvergent.hasLaplace⟩

/-- The truncated Laplace integrals converge to `laplace f s` where the integral converges.
GAPS 4.1, Synopsis 4.1. -/
theorem LaplaceConvergent.tendsto {f : ℝ → E} {s : ℂ} (h : LaplaceConvergent f s) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, cexp (-(s * t)) • f t) atTop (𝓝 (laplace f s)) :=
  h.hasLaplace.tendsto

end Convergence

section Integrability

/-- The kernel `e^{-st}` is continuous in `t`. GAPS 4.1, Synopsis 4.1. -/
theorem continuous_cexp_neg_mul (s : ℂ) : Continuous fun t : ℝ ↦ cexp (-(s * t)) := by
  fun_prop

/-- The norm of the Laplace kernel: `‖e^{-st}‖ = e^{-(re s) t}` for real `t`. GAPS 4.1,
Synopsis 4.1. -/
theorem norm_cexp_neg_mul (s : ℂ) (t : ℝ) : ‖cexp (-(s * t))‖ = Real.exp (-(s.re * t)) := by
  simp [Complex.norm_exp]

/-- Multiplying by the kernel `e^{-st}` does not change almost-everywhere strong measurability.
GAPS 4.1, Synopsis 4.1. -/
theorem aestronglyMeasurable_cexp_smul_iff {f : ℝ → E} {μ : Measure ℝ} (s : ℂ) :
    AEStronglyMeasurable (fun t : ℝ ↦ cexp (-(s * t)) • f t) μ ↔ AEStronglyMeasurable f μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ (continuous_cexp_neg_mul s).aestronglyMeasurable.smul h⟩
  have := (continuous_cexp_neg_mul (-s)).aestronglyMeasurable.smul h
  refine this.congr (Eventually.of_forall fun t ↦ ?_)
  simp [smul_smul, ← Complex.exp_add]

/-- A function locally integrable on `[0, ∞)` gives interval-integrable truncated Laplace
integrands on `[0, T]`, `0 ≤ T`. GAPS 4.1, Synopsis 4.1. -/
theorem intervalIntegrable_cexp_smul {f : ℝ → E} (hf : LocallyIntegrableOn f (Ici 0)) (s : ℂ)
    {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t : ℝ ↦ cexp (-(s * t)) • f t) volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 <|
    (hf.continuousOn_smul isClosed_Ici.isLocallyClosed
      (continuous_cexp_neg_mul s).continuousOn).integrableOn_compact_subset Icc_subset_Ici_self
      isCompact_Icc

omit [NormedSpace ℂ E] in
/-- A function locally integrable on `[0, ∞)` is interval integrable on `[0, T]`, `0 ≤ T`.
GAPS 4.1, Synopsis 4.1. -/
theorem intervalIntegrable_of_locallyIntegrableOn {f : ℝ → E}
    (hf : LocallyIntegrableOn f (Ici 0)) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable f volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 <|
    hf.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc

omit [NormedSpace ℂ E] in
/-- Local integrability on `[0, ∞)` is interval integrability on every `[0, T]`. GAPS 4.1,
Synopsis 4.1. -/
theorem locallyIntegrableOn_Ici_iff {f : ℝ → E} :
    LocallyIntegrableOn f (Ici 0) ↔ ∀ T, 0 ≤ T → IntervalIntegrable f volume 0 T := by
  refine ⟨fun hf T hT ↦ intervalIntegrable_of_locallyIntegrableOn hf hT, fun hf ↦ ?_⟩
  rw [locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed]
  intro k hk hkc
  obtain ⟨T, hT⟩ := hkc.bddAbove
  have hT0 : 0 ≤ max T 0 := le_max_right _ _
  refine ((intervalIntegrable_iff_integrableOn_Icc_of_le hT0).1 (hf _ hT0)).mono_set ?_
  exact fun x hx ↦ ⟨hk hx, (hT hx).trans (le_max_left _ _)⟩

end Integrability

section Linearity

variable {f g : ℝ → E} {s : ℂ} {F G : E}

/-- The zero function has Laplace transform `0` everywhere. GAPS 4.1, Synopsis 4.1. -/
theorem hasLaplace_zero (s : ℂ) : HasLaplace (0 : ℝ → E) s 0 :=
  ⟨locallyIntegrableOn_zero, by simp⟩

/-- The Laplace transform of the zero function is `0`. GAPS 4.1, Synopsis 4.1. -/
@[simp] theorem laplace_zero (s : ℂ) : laplace (0 : ℝ → E) s = 0 :=
  (hasLaplace_zero s).laplace_eq

/-- Additivity of convergent Laplace integrals. GAPS 4.1, Synopsis 4.1. -/
theorem HasLaplace.add (hf : HasLaplace f s F) (hg : HasLaplace g s G) :
    HasLaplace (f + g) s (F + G) := by
  refine ⟨hf.1.add hg.1, (hf.2.add hg.2).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 0] with T hT
  simp only [Pi.add_apply, smul_add]
  exact (intervalIntegral.integral_add (intervalIntegrable_cexp_smul hf.1 s hT)
    (intervalIntegrable_cexp_smul hg.1 s hT)).symm

/-- Homogeneity of convergent Laplace integrals under complex scalars. GAPS 4.1, Synopsis 4.1. -/
theorem HasLaplace.const_smul (hf : HasLaplace f s F) (c : ℂ) :
    HasLaplace (c • f) s (c • F) := by
  refine ⟨?_, ?_⟩
  · simpa [Pi.smul_def] using hf.1.continuousOn_smul isClosed_Ici.isLocallyClosed
      (continuousOn_const (c := c))
  · simpa [Pi.smul_apply, smul_comm _ c, intervalIntegral.integral_smul] using hf.2.const_smul c

/-- Negation of convergent Laplace integrals. GAPS 4.1, Synopsis 4.1. -/
theorem HasLaplace.neg (hf : HasLaplace f s F) : HasLaplace (-f) s (-F) := by
  simpa using hf.const_smul (-1)

/-- Subtraction of convergent Laplace integrals. GAPS 4.1, Synopsis 4.1. -/
theorem HasLaplace.sub (hf : HasLaplace f s F) (hg : HasLaplace g s G) :
    HasLaplace (f - g) s (F - G) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Additivity of `laplace` where both integrals converge. GAPS 4.1, Synopsis 4.1. -/
theorem laplace_add (hf : LaplaceConvergent f s) (hg : LaplaceConvergent g s) :
    laplace (f + g) s = laplace f s + laplace g s :=
  (hf.hasLaplace.add hg.hasLaplace).laplace_eq

/-- Subtraction of `laplace` where both integrals converge. GAPS 4.1, Synopsis 4.1. -/
theorem laplace_sub (hf : LaplaceConvergent f s) (hg : LaplaceConvergent g s) :
    laplace (f - g) s = laplace f s - laplace g s :=
  (hf.hasLaplace.sub hg.hasLaplace).laplace_eq

/-- Finite sums of convergent Laplace integrals. GAPS 4.1, Synopsis 4.1. -/
theorem HasLaplace.sum {ι : Type*} {u : Finset ι} {f : ι → ℝ → E} {F : ι → E}
    (h : ∀ i ∈ u, HasLaplace (f i) s (F i)) :
    HasLaplace (fun t ↦ ∑ i ∈ u, f i t) s (∑ i ∈ u, F i) := by
  classical
  induction u using Finset.induction_on with
  | empty => exact hasLaplace_zero (E := E) s
  | insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i u)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- A scalar Laplace pair gives a vector-valued one: if `g : ℝ → ℂ` has Laplace transform `G` at
`s`, then `t ↦ g(t) • A` has Laplace transform `G • A`. GAPS 4.1, Synopsis 4.1. -/
theorem HasLaplace.smul_const [CompleteSpace E] {g : ℝ → ℂ} {G : ℂ} (hg : HasLaplace g s G)
    (A : E) : HasLaplace (fun t ↦ g t • A) s (G • A) := by
  refine ⟨fun x hx ↦ (hg.1 x hx).imp fun u hu ↦ ⟨hu.1, hu.2.smul_const A⟩, ?_⟩
  refine (hg.2.smul_const A).congr fun T ↦ ?_
  simp only [← intervalIntegral.integral_smul_const, smul_assoc]

/-- Convergence of the Laplace integral of `c • f`, `c ≠ 0`, is that of `f`. GAPS 4.1,
Synopsis 4.1. -/
theorem laplaceConvergent_const_smul_iff {c : ℂ} (hc : c ≠ 0) :
    LaplaceConvergent (c • f) s ↔ LaplaceConvergent f s := by
  refine ⟨fun ⟨F, hF⟩ ↦ ⟨c⁻¹ • F, ?_⟩, fun ⟨F, hF⟩ ↦ ⟨c • F, hF.const_smul c⟩⟩
  simpa [smul_smul, inv_mul_cancel₀ hc] using hF.const_smul c⁻¹

/-- `laplace` commutes with complex scalars, without any convergence hypothesis (both sides are
`0` where the integrals diverge). GAPS 4.1, Synopsis 4.1. -/
theorem laplace_const_smul (c : ℂ) (f : ℝ → E) (s : ℂ) :
    laplace (c • f) s = c • laplace f s := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  by_cases hf : LaplaceConvergent f s
  · exact (hf.hasLaplace.const_smul c).laplace_eq
  · rw [laplace_of_not_convergent hf, laplace_of_not_convergent
      ((laplaceConvergent_const_smul_iff hc).not.mpr hf), smul_zero]

/-- `laplace` commutes with negation, without any convergence hypothesis. GAPS 4.1, Synopsis 4.1. -/
theorem laplace_neg (f : ℝ → E) (s : ℂ) : laplace (-f) s = -laplace f s := by
  simpa using laplace_const_smul (-1) f s

end Linearity

section Congruence

variable {f g : ℝ → E} {s : ℂ} {F : E}

omit [NormedSpace ℂ E] in
/-- Local integrability on `[0, ∞)` depends only on the a.e. class on `(0, ∞)`. GAPS 4.1,
Synopsis 4.1. -/
theorem locallyIntegrableOn_Ici_congr_ae (hfg : f =ᵐ[volume.restrict (Ioi 0)] g)
    (hf : LocallyIntegrableOn f (Ici 0)) : LocallyIntegrableOn g (Ici 0) := by
  rw [locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed] at hf ⊢
  intro k hk hkc
  have hfg' : f =ᵐ[volume.restrict (Ici 0)] g := by
    rwa [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  exact (hf k hk hkc).congr_fun_ae (ae_restrict_of_ae_restrict_of_subset hk hfg')

/-- A convergent Laplace integral does not change under change of `f` on a null subset of
`(0, ∞)`. GAPS 4.1, Synopsis 4.1. -/
theorem HasLaplace.congr_ae (hf : HasLaplace f s F) (hfg : f =ᵐ[volume.restrict (Ioi 0)] g) :
    HasLaplace g s F := by
  refine ⟨locallyIntegrableOn_Ici_congr_ae hfg hf.1, hf.2.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 0] with T hT
  refine intervalIntegral.integral_congr_ae ?_
  have h := (ae_restrict_iff' measurableSet_Ioi).1 hfg
  filter_upwards [h] with t ht htT
  rw [uIoc_of_le hT] at htT
  rw [ht htT.1]

/-- Convergence of the Laplace integral depends only on the a.e. class on `(0, ∞)`. GAPS 4.1,
Synopsis 4.1. -/
theorem laplaceConvergent_congr_ae (hfg : f =ᵐ[volume.restrict (Ioi 0)] g) :
    LaplaceConvergent f s ↔ LaplaceConvergent g s :=
  ⟨fun ⟨F, hF⟩ ↦ ⟨F, hF.congr_ae hfg⟩, fun ⟨F, hF⟩ ↦ ⟨F, hF.congr_ae hfg.symm⟩⟩

/-- The Laplace transform depends only on the a.e. class of `f` on `(0, ∞)`. GAPS 4.1,
Synopsis 4.1. -/
theorem laplace_congr_ae (hfg : f =ᵐ[volume.restrict (Ioi 0)] g) : laplace f = laplace g := by
  funext s
  by_cases hf : LaplaceConvergent f s
  · exact ((hf.hasLaplace).congr_ae hfg).laplace_eq.symm
  · rw [laplace_of_not_convergent hf,
      laplace_of_not_convergent ((laplaceConvergent_congr_ae hfg).not.mp hf)]

end Congruence

section Absolute

variable {f g : ℝ → E} {s s₀ : ℂ}

/-- `LaplaceIntegrable f s`: the Laplace integral of `f` converges absolutely at `s`, that is
`t ↦ e^{-st} f(t)` is integrable on `(0, ∞)`. This depends on `re s` only
(`laplaceIntegrable_iff_re`). GAPS 4.1, Synopsis 4.1(iii); Doetsch, §3, p. 13. -/
@[expose] def LaplaceIntegrable (f : ℝ → E) (s : ℂ) : Prop :=
  IntegrableOn (fun t : ℝ ↦ cexp (-(s * t)) • f t) (Ioi 0)

/-- The defining property of `LaplaceIntegrable`. GAPS 4.1, Synopsis 4.1. -/
theorem laplaceIntegrable_iff :
    LaplaceIntegrable f s ↔ IntegrableOn (fun t : ℝ ↦ cexp (-(s * t)) • f t) (Ioi 0) :=
  Iff.rfl

/-- Absolute convergence in terms of the real weight: `f` is a.e. strongly measurable on `(0, ∞)`
and `e^{-(re s) t} ‖f(t)‖` is integrable there. GAPS 4.1, Synopsis 4.1. -/
theorem laplaceIntegrable_iff_integrableOn_norm :
    LaplaceIntegrable f s ↔ AEStronglyMeasurable f (volume.restrict (Ioi 0)) ∧
      IntegrableOn (fun t : ℝ ↦ Real.exp (-(s.re * t)) * ‖f t‖) (Ioi 0) := by
  rw [LaplaceIntegrable, IntegrableOn, ← aestronglyMeasurable_cexp_smul_iff s]
  constructor
  · intro h
    refine ⟨h.1, h.norm.congr (Eventually.of_forall fun t ↦ ?_)⟩
    simp [norm_smul, norm_cexp_neg_mul]
  · rintro ⟨hm, hi⟩
    refine (integrable_norm_iff hm).1 (hi.congr (Eventually.of_forall fun t ↦ ?_))
    simp [norm_smul, norm_cexp_neg_mul]

/-- Absolute convergence of the Laplace integral depends on `re s` only. GAPS 4.1, Synopsis 4.1. -/
theorem laplaceIntegrable_iff_re : LaplaceIntegrable f s ↔ LaplaceIntegrable f (s.re : ℂ) := by
  simp [laplaceIntegrable_iff_integrableOn_norm]

/-- A function with an absolutely convergent Laplace integral is locally integrable on `[0, ∞)`.
GAPS 4.1, Synopsis 4.1. -/
theorem LaplaceIntegrable.locallyIntegrableOn (h : LaplaceIntegrable f s) :
    LocallyIntegrableOn f (Ici 0) := by
  have h₁ : IntegrableOn (fun t : ℝ ↦ cexp (-(s * t)) • f t) (Ici 0) :=
    by rw [integrableOn_Ici_iff_integrableOn_Ioi]; exact h
  have h₂ := h₁.locallyIntegrableOn.continuousOn_smul isClosed_Ici.isLocallyClosed
    (continuous_cexp_neg_mul (-s)).continuousOn
  convert h₂ using 1
  funext t
  simp [smul_smul, ← Complex.exp_add]

/-- **Absolute convergence persists to the right**: if the Laplace integral converges absolutely
at `s₀`, it converges absolutely at every `s` with `re s₀ ≤ re s`. GAPS 4.1, Synopsis 4.1(iii);
Doetsch, Theorem 3.1, p. 13. -/
theorem LaplaceIntegrable.of_re_le (h : LaplaceIntegrable f s₀) (hs : s₀.re ≤ s.re) :
    LaplaceIntegrable f s := by
  rw [laplaceIntegrable_iff_integrableOn_norm] at h ⊢
  refine ⟨h.1, h.2.mono' ?_ ?_⟩
  · exact ((Real.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).mul h.1.norm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_norm]
    gcongr
    exact ht.le

/-- An absolutely convergent Laplace integral converges, to the Bochner integral over `(0, ∞)`.
GAPS 4.1, Synopsis 4.1. -/
theorem LaplaceIntegrable.hasLaplace (h : LaplaceIntegrable f s) :
    HasLaplace f s (∫ t : ℝ in Ioi 0, cexp (-(s * t)) • f t) :=
  ⟨h.locallyIntegrableOn, intervalIntegral_tendsto_integral_Ioi 0 h tendsto_id⟩

/-- An absolutely convergent Laplace integral converges. GAPS 4.1, Synopsis 4.1. -/
theorem LaplaceIntegrable.laplaceConvergent (h : LaplaceIntegrable f s) :
    LaplaceConvergent f s :=
  h.hasLaplace.laplaceConvergent

/-- Under absolute convergence the Laplace transform is the Bochner integral
`∫₀^∞ e^{-st} f(t) dt`. GAPS 4.1, Synopsis 4.1. -/
theorem LaplaceIntegrable.laplace_eq_integral (h : LaplaceIntegrable f s) :
    laplace f s = ∫ t : ℝ in Ioi 0, cexp (-(s * t)) • f t :=
  h.hasLaplace.laplace_eq

/-- The bound `‖𝓛 f (s)‖ ≤ ∫₀^∞ e^{-(re s₀) t} ‖f(t)‖ dt` for `re s₀ ≤ re s`, when the Laplace
integral converges absolutely at `s₀`. GAPS 4.1, Synopsis 4.1(iii); Doetsch, Theorem 3.1, p. 13. -/
theorem LaplaceIntegrable.norm_laplace_le (h : LaplaceIntegrable f s₀) (hs : s₀.re ≤ s.re) :
    ‖laplace f s‖ ≤ ∫ t : ℝ in Ioi 0, Real.exp (-(s₀.re * t)) * ‖f t‖ := by
  rw [(h.of_re_le hs).laplace_eq_integral]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine setIntegral_mono_on (h.of_re_le hs).norm
    (laplaceIntegrable_iff_integrableOn_norm.1 h).2 measurableSet_Ioi fun t ht ↦ ?_
  rw [norm_smul, norm_cexp_neg_mul]
  gcongr
  exact ht.le

end Absolute

end SFIT.Laplace
