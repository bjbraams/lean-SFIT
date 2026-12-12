/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.FractionalIntegral.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Riemann–Liouville integrals: `Lᵖ` bounds, half-line, right-sided semigroup, derivatives

* `eLpNorm_riemannLiouvilleIntegral_le`, `eLpNorm_riemannLiouvilleIntegralRight_le`: the `Lᵖ(a, b)`
  bound with constant `(b - a) ^ re α / (re α |Γ(α)|)` (GAPS entry 13.1(ii)), admitted; the case
  `p = 1` for `I^α_{a+}` is `integral_norm_riemannLiouvilleIntegral_le`.
* `ae_integrableOn_riemannLiouvilleIntegrand_Ioi`: on the half-line, `I^α_{0+} f (x)` converges
  absolutely for almost every `x > 0` when `f` is integrable on each `(0, X)` (GAPS entry
  13.1(vi)).
* `riemannLiouvilleIntegralRight_riemannLiouvilleIntegralRight_ae`: the semigroup law for
  `I_{b-}` (GAPS entry 13.2(i)).
* `riemannLiouvilleDeriv_riemannLiouvilleIntegral`: `D^α_{a+} I^α_{a+} f = f` almost everywhere
  (GAPS entry 13.2(ii)), with `iteratedDeriv_riemannLiouvilleIntegral_natCast_add_one`.
* `riemannLiouvilleDeriv_sub_cpow`: the power rule for `D^α_{a+}` (GAPS entry 13.2(iii)).

Synopsis 13.1 and 13.2; GAPS entries 13.1 and 13.2. Rubin, §2.1, pp. 35–37, and (2.2.1),
p. 40.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace SFIT.FractionalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The `Lᵖ(a, b)` bound for `1 ≤ p ≤ ∞` and `0 < re α`:
`‖I^α_{a+} f‖_{Lᵖ(a,b)} ≤ (b - a) ^ re α / (re α |Γ(α)|) ‖f‖_{Lᵖ(a,b)}`. Synopsis 13.1; GAPS
entry 13.1(ii); Rubin, (2.1.4), p. 36. -/
theorem eLpNorm_riemannLiouvilleIntegral_le {α : ℂ} (hα : 0 < α.re) {a b : ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) {f : ℝ → E} (hf : MemLp f p (volume.restrict (Ioo a b))) :
    eLpNorm (riemannLiouvilleIntegral α a f) p (volume.restrict (Ioo a b)) ≤
      ENNReal.ofReal ((b - a) ^ α.re / (α.re * ‖Complex.Gamma α‖)) *
        eLpNorm f p (volume.restrict (Ioo a b)) := by
  -- BLOCKED: the crude Schur bound needs an `eLpNorm` inequality for kernel operators
  -- that is not in Mathlib; the `p = 1` case is `integral_norm_riemannLiouvilleIntegral_le`.
  sorry

/-- The `Lᵖ(a, b)` bound for the right-sided integral, for `1 ≤ p ≤ ∞` and `0 < re α`:
`‖I^α_{b-} f‖_{Lᵖ(a,b)} ≤ (b - a) ^ re α / (re α |Γ(α)|) ‖f‖_{Lᵖ(a,b)}`. Synopsis 13.1; GAPS
entry 13.1(ii); Rubin, (2.1.4), p. 36. -/
theorem eLpNorm_riemannLiouvilleIntegralRight_le {α : ℂ} (hα : 0 < α.re) {a b : ℝ}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℝ → E} (hf : MemLp f p (volume.restrict (Ioo a b))) :
    eLpNorm (riemannLiouvilleIntegralRight α b f) p (volume.restrict (Ioo a b)) ≤
      ENNReal.ofReal ((b - a) ^ α.re / (α.re * ‖Complex.Gamma α‖)) *
        eLpNorm f p (volume.restrict (Ioo a b)) := by
  -- BLOCKED: same missing `eLpNorm` kernel bound as the left-sided estimate.
  sorry

omit [CompleteSpace E] in
/-- On the half-line: if `f` is integrable on `(0, X)` for every `X > 0` and `0 < re α`, then the
integral defining `I^α_{0+} f (x)` converges absolutely for almost every `x > 0`. Local
integrability on the open half-line would not suffice. Synopsis 13.1; GAPS entry 13.1(vi);
Rubin, (2.2.1), p. 40. -/
theorem ae_integrableOn_riemannLiouvilleIntegrand_Ioi {α : ℂ} (hα : 0 < α.re) {f : ℝ → E}
    (hf : ∀ X, 0 < X → IntegrableOn f (Ioo 0 X)) :
    ∀ᵐ x ∂volume.restrict (Ioi 0),
      IntegrableOn (fun y ↦ ((x - y : ℝ) : ℂ) ^ (α - 1) • f y) (Ioo 0 x) := by
  have hU : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioo 0 ((n : ℝ) + 1) := by
    ext x
    simp only [mem_Ioi, mem_iUnion, mem_Ioo]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt x
      exact ⟨n, hx, by linarith⟩
    · rintro ⟨n, hx, _⟩
      exact hx
  rw [hU, ae_restrict_iUnion_iff]
  intro n
  exact ae_integrableOn_riemannLiouvilleIntegrand hα (hf _ (by positivity))

/-- The semigroup law for the right-sided integral: for `0 < re α`, `0 < re β` and `f`
integrable on `(a, b)`, `I^α_{b-} I^β_{b-} f = I^{α+β}_{b-} f` almost everywhere on `(a, b)`.
Synopsis 13.2; GAPS entry 13.2(i); Rubin, Lemma 2.2, p. 36. -/
theorem riemannLiouvilleIntegralRight_riemannLiouvilleIntegralRight_ae {α β : ℂ}
    (hα : 0 < α.re) (hβ : 0 < β.re) {a b : ℝ} {f : ℝ → E} (hf : IntegrableOn f (Ioo a b)) :
    riemannLiouvilleIntegralRight α b (riemannLiouvilleIntegralRight β b f)
      =ᵐ[volume.restrict (Ioo a b)] riemannLiouvilleIntegralRight (α + β) b f := by
  set c := a + b
  have hc : c = a + b := rfl
  set φ : ℝ → ℝ := fun y ↦ c - y
  set Af : ℝ → E := f ∘ φ
  have hAf : IntegrableOn Af (Ioo a b) := by
    have hI :=
      ((Measure.measurePreserving_sub_left (volume : Measure ℝ) c).integrableOn_comp_preimage
        (measurableEmbedding_subLeft c) (f := f) (s := Ioo a b)).mpr hf
    have hpre : (fun t ↦ c - t) ⁻¹' Ioo a b = Ioo a b := by
      ext y
      simp only [mem_preimage, mem_Ioo, hc]
      constructor <;> intro hy <;> constructor <;> linarith
    rw [hpre] at hI
    simpa [Af, φ] using hI
  have hsem := riemannLiouvilleIntegral_riemannLiouvilleIntegral_ae hα hβ hAf
  have hmaps : MapsTo φ (Ioo a b) (Ioo a b) := by
    intro y hy
    simp only [φ, mem_Ioo, hc] at hy ⊢
    constructor <;> linarith
  have hpull :
      (fun x ↦ riemannLiouvilleIntegral α a (riemannLiouvilleIntegral β a Af) (c - x))
        =ᵐ[volume.restrict (Ioo a b)]
          fun x ↦ riemannLiouvilleIntegral (α + β) a Af (c - x) := by
    simpa [Function.comp_def, φ] using
      ((Measure.measurePreserving_sub_left (volume : Measure ℝ) c).quasiMeasurePreserving.restrict
        hmaps).ae_eq_comp hsem
  have hL : riemannLiouvilleIntegralRight α b (riemannLiouvilleIntegralRight β b f) =
      fun x ↦ riemannLiouvilleIntegral α a (riemannLiouvilleIntegral β a Af) (c - x) := by
    funext x
    rw [riemannLiouvilleIntegralRight_eq_reflect α a b _ x]
    congr 1
    funext y
    rw [riemannLiouvilleIntegralRight_eq_reflect β a b f (c - y), hc, sub_sub_cancel]
    congr 1
  have hR : riemannLiouvilleIntegralRight (α + β) b f =
      fun x ↦ riemannLiouvilleIntegral (α + β) a Af (c - x) := by
    funext x
    rw [riemannLiouvilleIntegralRight_eq_reflect (α + β) a b f x, hc]
    congr 1
  exact hL.symm ▸ hR.symm ▸ hpull

/-- For an integer order `n ≥ 1` and `f` integrable on `(a, b)`, `I^n_{a+} f` is continuous on
`(a, b)`. GAPS and Synopsis 13.2. -/
theorem continuousOn_riemannLiouvilleIntegral_natCast {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    {f : ℝ → E} (hf : IntegrableOn f (Ioo a b)) :
    ContinuousOn (riemannLiouvilleIntegral n a f) (Ioo a b) := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty (not_lt.mpr hba)]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- `I^{m+1} f` is a primitive of an integrable function on `(a, b)`.
  obtain ⟨g, hg, hgeq⟩ : ∃ g : ℝ → E, IntegrableOn g (Ioo a b) ∧
      ∀ z ∈ Ioo a b, riemannLiouvilleIntegral ((m + 1 : ℕ) : ℂ) a f z = ∫ y in a..z, g y := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨f, hf, fun z _ ↦ by simp [riemannLiouvilleIntegral_one]⟩
    · refine ⟨riemannLiouvilleIntegral m a f,
        integrableOn_riemannLiouvilleIntegral (by simpa using hm) hf, fun z hz ↦ ?_⟩
      rw [← riemannLiouvilleIntegral_natCast_add_one hm hz.1.le
        (hf.mono_set (Ioo_subset_Ioo_right hz.2.le))]
      push_cast
      rfl
  have hgI : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hg
  refine ((intervalIntegral.continuousOn_primitive_interval' hgI left_mem_uIcc).mono ?_).congr
    hgeq
  rw [uIcc_of_le hab.le]
  exact Ioo_subset_Icc_self

/-- For an integer `k ≥ 1`, `f` integrable on `(a, b)` and `y ∈ (a, b)`, the derivative of
`I^{k+1}_{a+} f` at `y` is `I^k_{a+} f (y)`. GAPS and Synopsis 13.2. -/
theorem hasDerivAt_riemannLiouvilleIntegral_natCast_add_one {k : ℕ} (hk : 1 ≤ k) {a b : ℝ}
    {f : ℝ → E} (hf : IntegrableOn f (Ioo a b)) {y : ℝ} (hy : y ∈ Ioo a b) :
    HasDerivAt (riemannLiouvilleIntegral ((k + 1 : ℕ) : ℂ) a f)
      (riemannLiouvilleIntegral k a f y) y := by
  have hc := continuousOn_riemannLiouvilleIntegral_natCast hk hf
  have hI : IntegrableOn (riemannLiouvilleIntegral k a f) (Ioo a b) :=
    integrableOn_riemannLiouvilleIntegral (by simp; omega) hf
  have hd := intervalIntegral.integral_hasDerivAt_right (a := a)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hy.1.le).2
      (hI.mono_set (Ioo_subset_Ioo_right hy.2.le)))
    (hc.stronglyMeasurableAtFilter isOpen_Ioo y hy) (hc.continuousAt (isOpen_Ioo.mem_nhds hy))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
  rw [← riemannLiouvilleIntegral_natCast_add_one hk hz.1.le
    (hf.mono_set (Ioo_subset_Ioo_right hz.2.le))]
  push_cast
  rfl

/-- For `f` integrable on `(a, b)`, `(d/dx)^j I^{j+1}_{a+} f = I^1_{a+} f` on `(a, b)`.
GAPS and Synopsis 13.2. -/
theorem iteratedDeriv_riemannLiouvilleIntegral_natCast_add_one (j : ℕ) {a b : ℝ} {f : ℝ → E}
    (hf : IntegrableOn f (Ioo a b)) {x : ℝ} (hx : x ∈ Ioo a b) :
    iteratedDeriv j (riemannLiouvilleIntegral ((j + 1 : ℕ) : ℂ) a f) x =
      riemannLiouvilleIntegral 1 a f x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ']
    have he : deriv (riemannLiouvilleIntegral ((j + 1 + 1 : ℕ) : ℂ) a f) =ᶠ[nhds x]
        riemannLiouvilleIntegral ((j + 1 : ℕ) : ℂ) a f := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
      exact (hasDerivAt_riemannLiouvilleIntegral_natCast_add_one (k := j + 1) (by omega) hf
        hz).deriv
    rw [he.iteratedDeriv_eq, ih hx]

/-- `D^α_{a+}` is a left inverse of `I^α_{a+}`: for `0 < re α` and `f` integrable on `(a, b)`,
`D^α_{a+} I^α_{a+} f = f` almost everywhere on `(a, b)`. Synopsis 13.2; GAPS entry 13.2(ii);
Rubin, Lemma 2.4, p. 37. -/
theorem riemannLiouvilleDeriv_riemannLiouvilleIntegral {α : ℂ} (hα : 0 < α.re) {a b : ℝ}
    {f : ℝ → E} (hf : IntegrableOn f (Ioo a b)) :
    riemannLiouvilleDeriv α a (riemannLiouvilleIntegral α a f)
      =ᵐ[volume.restrict (Ioo a b)] f := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty (not_lt.mpr hba), Filter.EventuallyEq]
  set m := ⌊α.re⌋₊
  have hm : α.re < m + 1 := Nat.lt_floor_add_one α.re
  have hβ : 0 < (((m + 1 : ℕ) : ℂ) - α).re := by simp; linarith
  have hEq : EqOn (riemannLiouvilleIntegral (((m + 1 : ℕ) : ℂ) - α) a
      (riemannLiouvilleIntegral α a f)) (riemannLiouvilleIntegral ((m + 1 : ℕ) : ℂ) a f)
      (Ioo a b) := by
    intro z hz
    rw [riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_one_le hβ hα (by simp) hz.1.le
      (hf.mono_set (Ioo_subset_Ioo_right hz.2.le)), sub_add_cancel]
  have hfI : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hf
  refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
  filter_upwards [hfI.ae_hasDerivAt_integral] with x hx hxI
  have hxU : x ∈ uIcc a b := by
    rw [uIcc_of_le hab.le]
    exact Ioo_subset_Icc_self hxI
  have h1 : iteratedDeriv m (riemannLiouvilleIntegral ((m + 1 : ℕ) : ℂ) a f) =ᶠ[nhds x]
      fun z ↦ ∫ y in a..z, f y := by
    filter_upwards [isOpen_Ioo.mem_nhds hxI] with z hz
    rw [iteratedDeriv_riemannLiouvilleIntegral_natCast_add_one m hf hz,
      riemannLiouvilleIntegral_one]
  have h2 : riemannLiouvilleIntegral (((m + 1 : ℕ) : ℂ) - α) a (riemannLiouvilleIntegral α a f)
      =ᶠ[nhds x] riemannLiouvilleIntegral ((m + 1 : ℕ) : ℂ) a f := by
    filter_upwards [isOpen_Ioo.mem_nhds hxI] with z hz
    exact hEq hz
  rw [riemannLiouvilleDeriv_def, h2.iteratedDeriv_eq, iteratedDeriv_succ]
  exact ((hx hxU a left_mem_uIcc).congr_of_eventuallyEq h1).deriv

/-- At `x > a`, `(y - a) ^ μ` has derivative `μ (x - a) ^ (μ - 1)`. The base is the positive
real `x - a`. Synopsis 13.2; GAPS entry 13.2. -/
private theorem hasDerivAt_sub_cpow {μ : ℂ} {a x : ℝ} (hx : a < x) :
    HasDerivAt (fun y : ℝ ↦ ((y - a : ℝ) : ℂ) ^ μ)
      (μ * ((x - a : ℝ) : ℂ) ^ (μ - 1)) x := by
  by_cases hμ : μ = 0
  · simp only [hμ, Complex.cpow_zero, zero_mul]
    exact hasDerivAt_const x (1 : ℂ)
  · exact (hasDerivAt_ofReal_cpow_const (sub_ne_zero.mpr hx.ne') hμ).comp_sub_const x a

/-- The `n`-th derivative of `(y - a) ^ μ` at `x > a` is the falling factorial
`(descPochhammer ℂ n).eval μ` times `(x - a) ^ (μ - n)`. Synopsis 13.2; GAPS entry 13.2. -/
private theorem iteratedDeriv_sub_cpow (n : ℕ) {μ : ℂ} {a x : ℝ} (hx : a < x) :
    iteratedDeriv n (fun y : ℝ ↦ ((y - a : ℝ) : ℂ) ^ μ) x =
      (descPochhammer ℂ n).eval μ * ((x - a : ℝ) : ℂ) ^ (μ - n) := by
  induction n generalizing x with
  | zero =>
    simp only [iteratedDeriv_zero, descPochhammer_zero, Polynomial.eval_one, one_mul,
      Nat.cast_zero, sub_zero]
  | succ n ih =>
    have heq : iteratedDeriv n (fun y : ℝ ↦ ((y - a : ℝ) : ℂ) ^ μ) =ᶠ[nhds x]
        fun z ↦ (descPochhammer ℂ n).eval μ * ((z - a : ℝ) : ℂ) ^ (μ - n) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with z hz
      exact ih hz
    rw [iteratedDeriv_succ, heq.deriv_eq]
    set c : ℂ := (descPochhammer ℂ n).eval μ
    have hexp : (μ - ↑n) - 1 = μ - ↑(n + 1) := by
      rw [Nat.cast_add_one]
      ring
    rw [((hasDerivAt_sub_cpow (μ := μ - ↑n) hx).const_mul c).deriv, hexp,
      descPochhammer_succ_eval]
    ring

/-- `(μ)(μ - 1)⋯(μ - n + 1) = Γ(μ + 1) / Γ(μ - n + 1)` when `μ - n + 1` is not a nonpositive
integer. Synopsis 13.2; GAPS entry 13.2. -/
private theorem descPochhammer_eval_eq_div_Gamma {n : ℕ} {μ : ℂ}
    (hμ : ∀ k : ℕ, μ - n + 1 ≠ -(k : ℂ)) :
    (descPochhammer ℂ n).eval μ =
      Complex.Gamma (μ + 1) / Complex.Gamma (μ - n + 1) := by
  have hnum : μ - ↑n + 1 + ↑n = μ + 1 := by ring
  rw [descPochhammer_eval_eq_ascPochhammer,
    ← Complex.Gamma_add_nat_div_Gamma_eq (z := μ - ↑n + 1) hμ, hnum]

/-- If `Γ(β + 1 - α) = 0` and `-1 < re β`, then `β + 1 - α = -k` for some `k ≤ ⌊re α⌋₊`, and the
falling factorial of length `⌊re α⌋₊ + 1` at that shifted power vanishes. Synopsis 13.2; GAPS
entry 13.2. -/
private theorem descPochhammer_eval_eq_zero_of_gamma_eq_zero {α β : ℂ} (hβ : -1 < β.re)
    (hG : Complex.Gamma (β + 1 - α) = 0) :
    (descPochhammer ℂ (⌊α.re⌋₊ + 1)).eval (((⌊α.re⌋₊ + 1 : ℕ) : ℂ) - α + β) = 0 := by
  obtain ⟨k, hk⟩ := (Complex.Gamma_eq_zero_iff (β + 1 - α)).1 hG
  set m : ℕ := ⌊α.re⌋₊
  have hkm : k ≤ m := Nat.le_floor <| by
    have hre : β.re + 1 - α.re = -(k : ℝ) := by
      have h := congrArg Complex.re hk
      simpa only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.neg_re,
        Complex.natCast_re] using h
    linarith
  have hμ : ((m + 1 : ℕ) : ℂ) - α + β = ↑(m - k) := by
    calc
      ((m + 1 : ℕ) : ℂ) - α + β = (m : ℂ) + (β + 1 - α) := by
        rw [Nat.cast_add_one]
        ring
      _ = (m : ℂ) - ↑k := by
        rw [hk]
        ring
      _ = ↑(m - k) := by
        rw [← Nat.cast_sub hkm]
  rw [hμ]
  exact descPochhammer_eval_natCast_of_lt (by omega)

/-- The power rule for the Riemann–Liouville derivative: for `0 < re α`, `-1 < re β` and
`a < x`, `D^α_{a+} [(y - a) ^ β] (x) = Γ(β + 1) / Γ(β + 1 - α) · (x - a) ^ (β - α)`. When
`α = β + k + 1` with `k ∈ ℕ` the right side is `0`, which Lean's `Γ(-k)⁻¹ = 0` reproduces.
Synopsis 13.2; GAPS entry 13.2(iii); Rubin, Example 2.3, p. 37. -/
theorem riemannLiouvilleDeriv_sub_cpow {α β : ℂ} (hα : 0 < α.re) (hβ : -1 < β.re) {a x : ℝ}
    (hx : a < x) :
    riemannLiouvilleDeriv α a (fun y ↦ ((y - a : ℝ) : ℂ) ^ β) x =
      Complex.Gamma (β + 1) / Complex.Gamma (β + 1 - α) * ((x - a : ℝ) : ℂ) ^ (β - α) := by
  set m : ℕ := ⌊α.re⌋₊
  set γ : ℂ := ((m + 1 : ℕ) : ℂ) - α
  have hγre : 0 < γ.re := by
    have hlt : α.re < (m : ℝ) + 1 := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one α.re
    have hpos : 0 < α.re := hα
    rw [show γ = ((m + 1 : ℕ) : ℂ) - α by rfl, Complex.sub_re, Nat.cast_add_one,
      Complex.add_re, Complex.natCast_re, Complex.one_re]
    linarith [hlt, hpos]
  set c : ℂ := Complex.Gamma (β + 1) / Complex.Gamma (γ + β + 1)
  set μ : ℂ := γ + β
  have hEq : EqOn (riemannLiouvilleIntegral γ a (fun y ↦ ((y - a : ℝ) : ℂ) ^ β))
      (fun y ↦ c * ((y - a : ℝ) : ℂ) ^ μ) (Ioi a) := by
    intro y hy
    have hβ1 : 0 < (β + 1).re := by rw [Complex.add_re, Complex.one_re]; linarith
    have h := riemannLiouvilleIntegral_sub_cpow (α := γ) (β := β + 1) hγre hβ1 hy
    rw [show (β + 1) - 1 = β by ring, show γ + (β + 1) = γ + β + 1 by ring,
      show γ + β + 1 - 1 = γ + β by ring] at h
    rw [show c = Complex.Gamma (β + 1) / Complex.Gamma (γ + β + 1) by rfl,
      show μ = γ + β by rfl]
    exact h
  rw [riemannLiouvilleDeriv_def,
    (hEq.iteratedDeriv_of_isOpen isOpen_Ioi (m + 1)) hx,
    show (fun y : ℝ ↦ c * ((y - a : ℝ) : ℂ) ^ μ) =
      (c * (fun y : ℝ ↦ ((y - a : ℝ) : ℂ) ^ μ) ·) by rfl,
    iteratedDeriv_const_mul_field, iteratedDeriv_sub_cpow (m + 1) hx]
  have hpow : μ - ↑(m + 1) = β - α := by
    rw [show μ = γ + β by rfl, show γ = ((m + 1 : ℕ) : ℂ) - α by rfl]; ring
  have hμ1 : μ + 1 = γ + β + 1 := by rw [show μ = γ + β by rfl]
  have hden : μ - ↑(m + 1) + 1 = β + 1 - α := by
    rw [show μ = γ + β by rfl, show γ = ((m + 1 : ℕ) : ℂ) - α by rfl]; ring
  rw [hpow]
  by_cases hG : Complex.Gamma (β + 1 - α) = 0
  · rw [descPochhammer_eval_eq_zero_of_gamma_eq_zero hβ hG]
    simp only [mul_zero, zero_mul, hG, div_zero]
  · have hne : Complex.Gamma (γ + β + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos <| by
      rw [Complex.add_re, Complex.add_re, Complex.one_re]; linarith [hγre, hβ]
    have hμk : ∀ k : ℕ, μ - ↑(m + 1) + 1 ≠ -(k : ℂ) := by
      intro k hkμ
      exact hG (by rw [← hden, hkμ]; exact Complex.Gamma_neg_nat_eq_zero k)
    rw [descPochhammer_eval_eq_div_Gamma hμk, hμ1, hden, ← mul_assoc,
      show c = Complex.Gamma (β + 1) / Complex.Gamma (γ + β + 1) by rfl,
      div_mul_div_cancel₀ hne]

end SFIT.FractionalIntegral
