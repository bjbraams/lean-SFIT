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

/-!
# Riemann–Liouville integrals: `Lᵖ` bounds, half-line, right-sided semigroup, derivatives

* `eLpNorm_riemannLiouvilleIntegral_le`, `eLpNorm_riemannLiouvilleIntegralRight_le`: the `Lᵖ(a, b)`
  bound with constant `(b - a) ^ re α / (re α |Γ(α)|)` (GAPS entry 13.1(ii)), admitted; the case
  `p = 1` for `I^α_{a+}` is `integral_norm_riemannLiouvilleIntegral_le`.
* `ae_integrableOn_riemannLiouvilleIntegrand_Ioi`: on the half-line, `I^α_{0+} f (x)` converges
  absolutely for almost every `x > 0` when `f` is integrable on each `(0, X)` (GAPS entry
  13.1(vi)).
* `riemannLiouvilleIntegralRight_riemannLiouvilleIntegralRight_ae`: the semigroup law for
  `I_{b-}` (GAPS entry 13.2(i)), admitted.
* `riemannLiouvilleDeriv_riemannLiouvilleIntegral`: `D^α_{a+} I^α_{a+} f = f` almost everywhere
  (GAPS entry 13.2(ii)), with `iteratedDeriv_riemannLiouvilleIntegral_natCast_add_one`.
* `riemannLiouvilleDeriv_sub_cpow`: the power rule for `D^α_{a+}` (GAPS entry 13.2(iii)),
  admitted.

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
  sorry

/-- The `Lᵖ(a, b)` bound for the right-sided integral, for `1 ≤ p ≤ ∞` and `0 < re α`:
`‖I^α_{b-} f‖_{Lᵖ(a,b)} ≤ (b - a) ^ re α / (re α |Γ(α)|) ‖f‖_{Lᵖ(a,b)}`. Synopsis 13.1; GAPS
entry 13.1(ii); Rubin, (2.1.4), p. 36. -/
theorem eLpNorm_riemannLiouvilleIntegralRight_le {α : ℂ} (hα : 0 < α.re) {a b : ℝ}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℝ → E} (hf : MemLp f p (volume.restrict (Ioo a b))) :
    eLpNorm (riemannLiouvilleIntegralRight α b f) p (volume.restrict (Ioo a b)) ≤
      ENNReal.ofReal ((b - a) ^ α.re / (α.re * ‖Complex.Gamma α‖)) *
        eLpNorm f p (volume.restrict (Ioo a b)) := by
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
  sorry

/-- For an integer order `n ≥ 1` and `f` integrable on `(a, b)`, `I^n_{a+} f` is continuous on
`(a, b)`. -/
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
`I^{k+1}_{a+} f` at `y` is `I^k_{a+} f (y)`. -/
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

/-- For `f` integrable on `(a, b)`, `(d/dx)^j I^{j+1}_{a+} f = I^1_{a+} f` on `(a, b)`. -/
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

/-- The power rule for the Riemann–Liouville derivative: for `0 < re α`, `-1 < re β` and
`a < x`, `D^α_{a+} [(y - a) ^ β] (x) = Γ(β + 1) / Γ(β + 1 - α) · (x - a) ^ (β - α)`. When
`α = β + k + 1` with `k ∈ ℕ` the right side is `0`, which Lean's `Γ(-k)⁻¹ = 0` reproduces.
Synopsis 13.2; GAPS entry 13.2(iii); Rubin, Example 2.3, p. 37. -/
theorem riemannLiouvilleDeriv_sub_cpow {α β : ℂ} (hα : 0 < α.re) (hβ : -1 < β.re) {a x : ℝ}
    (hx : a < x) :
    riemannLiouvilleDeriv α a (fun y ↦ ((y - a : ℝ) : ℂ) ^ β) x =
      Complex.Gamma (β + 1) / Complex.Gamma (β + 1 - α) * ((x - a : ℝ) : ℂ) ^ (β - α) := by
  sorry

end SFIT.FractionalIntegral
