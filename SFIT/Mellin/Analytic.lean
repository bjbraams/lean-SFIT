/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Mellin.Basic.WeightedNorm
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.MellinTransform.Basic

/-!
# Analyticity and decay of the Mellin transform in its strip

For `f ∈ X_{(a,b)}` (written `∀ σ ∈ Ioo a b, MellinConvergent f σ`) the Mellin transform is
holomorphic on the strip `a < Re s < b`, with derivatives given by the logarithm rule
`(𝓜f)^{(r)}(s) = 𝓜[(log x)^r f](s)`, and `(log x)^r f ∈ X_{(a,b)}`. On every line it tends to
`0` at `±i∞` (Riemann–Lebesgue), uniformly on closed substrips.

The holomorphy part generalizes lean-DLMF's `DLMF.AlgebraicAnalytic.differentiableOn_mellin`
(complex-valued) to values in a complete normed space, with an independent proof through the
logarithm rule; the Riemann–Lebesgue statement generalizes its `tendsto_mellin_vertical`.

GAPS.md, entry 6.3 with the logarithm rule of 6.4 (synopsis 6.3, 6.4): BBMS, Lemma 6.4 and
Theorem 6.5, pp. 126–127, and Theorem 6.11, p. 131; PK, Lemmas 3.1 and 3.2, pp. 85–86.

## Main results

* `SFIT.Mellin.mellinConvergent_log_pow_smul`: `(log x)^r f ∈ X_{(a,b)}`.
* `SFIT.Mellin.hasDerivAt_mellin`: `(𝓜f)' = 𝓜[(log x) f]` on the strip.
* `SFIT.Mellin.differentiableOn_mellin`: holomorphy on the strip.
* `SFIT.Mellin.iteratedDeriv_mellin`: `(𝓜f)^{(r)} = 𝓜[(log x)^r f]`.
* `SFIT.Mellin.tendsto_mellin_vertical`: Riemann–Lebesgue on vertical lines.
* `SFIT.Mellin.tendstoUniformlyOn_mellin_vertical`: uniformity on closed substrips.
-/

public section

open Set MeasureTheory Complex Filter Topology Asymptotics
open scoped FourierTransform Interval

namespace SFIT.Mellin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Absolute convergence of the Mellin transform depends only on `Re s`. GAPS and Synopsis 6.3. -/
theorem mellinConvergent_of_re_eq {f : ℝ → E} {s t : ℂ} (hf : MellinConvergent f s)
    (hst : t.re = s.re) : MellinConvergent f t :=
  mellinConvergent_of_re_le_of_le_re hf hf hst.ge hst.le

/-- Elementary bound on powers of the logarithm: `|log x|^r ≤ (r/δ)^r (x^δ + x^{-δ})` for
`x, δ > 0`. GAPS and Synopsis 6.3. -/
theorem abs_log_pow_le (r : ℕ) {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    |Real.log x| ^ r ≤ (r / δ) ^ r * (x ^ δ + x ^ (-δ)) := by
  have hp := Real.rpow_pos_of_pos hx δ
  have hm := Real.rpow_pos_of_pos hx (-δ)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp only [pow_zero, one_mul]
    rcases le_total 1 x with h | h
    · linarith [Real.one_le_rpow h hδ.le]
    · linarith [Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx h (by linarith : -δ ≤ 0)]
  set ε := δ / r with hεdef
  have hε : 0 < ε := by positivity
  have hεr : ε * r = δ := by rw [hεdef]; field_simp
  have key : ∀ y : ℝ, 0 < y → |Real.log y| ≤ max (y ^ ε) (y ^ (-ε)) / ε := by
    intro y hy
    have hyp := Real.rpow_pos_of_pos hy ε
    have h1 := Real.log_le_sub_one_of_pos hyp
    have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy (-ε))
    rw [Real.log_rpow hy] at h1 h2
    rw [le_div_iff₀ hε]
    rcases abs_cases (Real.log y) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
      nlinarith [le_max_left (y ^ ε) (y ^ (-ε)), le_max_right (y ^ ε) (y ^ (-ε))]
  have hmax : max (x ^ ε) (x ^ (-ε)) ^ r ≤ x ^ δ + x ^ (-δ) := by
    rcases le_total (x ^ ε) (x ^ (-ε)) with h | h
    · rw [max_eq_right h, ← Real.rpow_natCast, ← Real.rpow_mul hx.le, neg_mul, hεr]
      linarith
    · rw [max_eq_left h, ← Real.rpow_natCast, ← Real.rpow_mul hx.le, hεr]
      linarith
  calc |Real.log x| ^ r ≤ (max (x ^ ε) (x ^ (-ε)) / ε) ^ r :=
        pow_le_pow_left₀ (abs_nonneg _) (key x hx) r
    _ = (r / δ) ^ r * max (x ^ ε) (x ^ (-ε)) ^ r := by
        rw [div_pow, div_eq_mul_inv, ← inv_pow, hεdef, inv_div, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hmax (by positivity)

/-- Domination of a logarithmic weight inside a strip: for `σ₁ < σ < σ₂` and `x > 0`,
`x^{σ-1} |log x|^r ≤ 2 (r/δ)^r (x^{σ₁-1} + x^{σ₂-1})` with `δ = min (σ - σ₁) (σ₂ - σ)`.
GAPS and Synopsis 6.3. -/
theorem rpow_mul_abs_log_pow_le (r : ℕ) {σ₁ σ σ₂ x : ℝ} (hx : 0 < x) (h₁ : σ₁ < σ)
    (h₂ : σ < σ₂) :
    x ^ (σ - 1) * |Real.log x| ^ r ≤
      2 * (r / min (σ - σ₁) (σ₂ - σ)) ^ r * (x ^ (σ₁ - 1) + x ^ (σ₂ - 1)) := by
  set δ := min (σ - σ₁) (σ₂ - σ) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ₁ : δ ≤ σ - σ₁ := min_le_left _ _
  have hδ₂ : δ ≤ σ₂ - σ := min_le_right _ _
  have hC : 0 ≤ (r / δ) ^ r := by positivity
  have e1 : x ^ (σ - 1) * x ^ δ = x ^ ((σ + δ) - 1) := by
    rw [← Real.rpow_add hx]; ring_nf
  have e2 : x ^ (σ - 1) * x ^ (-δ) = x ^ ((σ - δ) - 1) := by
    rw [← Real.rpow_add hx]; ring_nf
  have b1 := rpow_sub_one_le_add hx (a := σ₁) (b := σ₂) (σ := σ + δ) (by linarith)
    (by linarith)
  have b2 := rpow_sub_one_le_add hx (a := σ₁) (b := σ₂) (σ := σ - δ) (by linarith)
    (by linarith)
  calc x ^ (σ - 1) * |Real.log x| ^ r
      ≤ x ^ (σ - 1) * ((r / δ) ^ r * (x ^ δ + x ^ (-δ))) :=
        mul_le_mul_of_nonneg_left (abs_log_pow_le r hδ hx) (by positivity)
    _ = (r / δ) ^ r * (x ^ ((σ + δ) - 1) + x ^ ((σ - δ) - 1)) := by
        rw [← e1, ← e2]; ring
    _ ≤ (r / δ) ^ r * (2 * (x ^ (σ₁ - 1) + x ^ (σ₂ - 1))) :=
        mul_le_mul_of_nonneg_left (by linarith) hC
    _ = _ := by ring

/-- The logarithm power `x ↦ (log x)^r` is measurable. GAPS and Synopsis 6.3. -/
theorem measurable_log_pow (r : ℕ) : Measurable fun x : ℝ => (Real.log x : ℂ) ^ r :=
  (Complex.measurable_ofReal.comp Real.measurable_log).pow_const r

/-- The logarithm rule, convergence part: if `f ∈ X_{(a,b)}`, then `(log x)^r f ∈ X_{(a,b)}`
for every `r ∈ ℕ` (BBMS, Theorem 6.5, p. 127). GAPS and Synopsis 6.3. -/
theorem mellinConvergent_log_pow_smul {f : ℝ → E} {a b : ℝ}
    (hf : ∀ σ ∈ Ioo a b, MellinConvergent f σ) (r : ℕ) {s : ℂ} (hs : s.re ∈ Ioo a b) :
    MellinConvergent (fun x => (Real.log x : ℂ) ^ r • f x) s := by
  obtain ⟨σ₁, ha₁, h₁⟩ := exists_between hs.1
  obtain ⟨σ₂, h₂, hb₂⟩ := exists_between hs.2
  have hf₁ := hf σ₁ ⟨ha₁, h₁.trans hs.2⟩
  have hf₂ := hf σ₂ ⟨hs.1.trans h₂, hb₂⟩
  set C := 2 * (r / min (s.re - σ₁) (σ₂ - s.re)) ^ r
  have hmeas : AEStronglyMeasurable (fun x => (Real.log x : ℂ) ^ r • f x)
      (volume.restrict (Ioi 0)) :=
    (measurable_log_pow r).aestronglyMeasurable.smul (aestronglyMeasurable_of_mellinConvergent hf₁)
  refine Integrable.mono' ((hf₁.norm.add hf₂.norm).const_mul C)
    (aestronglyMeasurable_cpow_smul hmeas s) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hb := rpow_mul_abs_log_pow_le r hx h₁ h₂
  simp only [norm_smul, norm_pow, norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re, ofReal_re,
    Complex.norm_real, Real.norm_eq_abs, Pi.add_apply]
  calc x ^ (s.re - 1) * (|Real.log x| ^ r * ‖f x‖)
      = (x ^ (s.re - 1) * |Real.log x| ^ r) * ‖f x‖ := by ring
    _ ≤ (C * (x ^ (σ₁ - 1) + x ^ (σ₂ - 1))) * ‖f x‖ :=
        mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    _ = _ := by ring

/-- The derivative of the Mellin integrand in `s`. GAPS and Synopsis 6.3. -/
theorem hasDerivAt_cpow_smul {x : ℝ} (hx : 0 < x) (y : E) (z : ℂ) :
    HasDerivAt (fun w : ℂ => (x : ℂ) ^ (w - 1) • y)
      ((x : ℂ) ^ (z - 1) • ((Real.log x : ℂ) • y)) z := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have h := ((hasDerivAt_id z).sub_const 1).const_cpow (c := (x : ℂ)) (Or.inl hx0)
  have h2 := h.smul_const y
  simp only [id, mul_one] at h2
  convert h2 using 1
  rw [ofReal_log hx.le, smul_smul]

/-- The logarithm rule, first derivative: on the strip of `f ∈ X_{(a,b)}`,
`(𝓜f)'(s) = 𝓜[(log x) f](s)` (BBMS, Theorem 6.5, p. 127). GAPS and Synopsis 6.3. -/
theorem hasDerivAt_mellin {f : ℝ → E} {a b : ℝ} (hf : ∀ σ ∈ Ioo a b, MellinConvergent f σ)
    {s : ℂ} (hs : s.re ∈ Ioo a b) :
    HasDerivAt (mellin f) (mellin (fun x => (Real.log x : ℂ) • f x) s) s := by
  set ε := min (s.re - a) (b - s.re) / 2 with hεdef
  have hε : 0 < ε := by have := hs.1; have := hs.2; positivity
  have hε₁ : ε < s.re - a := by
    have := min_le_left (s.re - a) (b - s.re); have := hs.1; linarith
  have hε₂ : ε < b - s.re := by
    have := min_le_right (s.re - a) (b - s.re); have := hs.2; linarith
  have hl₁ := mellinConvergent_log_pow_smul hf 1 (s := ((s.re - ε : ℝ) : ℂ))
    (by simp only [ofReal_re]; constructor <;> linarith)
  have hl₂ := mellinConvergent_log_pow_smul hf 1 (s := ((s.re + ε : ℝ) : ℂ))
    (by simp only [ofReal_re]; constructor <;> linarith)
  simp only [pow_one] at hl₁ hl₂
  have hmeas := aestronglyMeasurable_of_mellinConvergent (hf s.re hs)
  have hball : ∀ z ∈ Metric.ball s ε, z.re ∈ Icc (s.re - ε) (s.re + ε) := fun z hz => by
    have h := (abs_re_le_norm (z - s)).trans (mem_ball_iff_norm.mp hz).le
    rw [sub_re, abs_le] at h
    constructor <;> linarith [h.1, h.2]
  have hF0 : MellinConvergent f s := mellinConvergent_of_re_eq (hf s.re hs) (by simp)
  have hlm : AEStronglyMeasurable (fun x : ℝ => (Real.log x : ℂ) • f x)
      (volume.restrict (Ioi 0)) := by
    exact (Complex.measurable_ofReal.comp Real.measurable_log).aestronglyMeasurable.smul hmeas
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun (z : ℂ) (x : ℝ) => (x : ℂ) ^ (z - 1) • f x)
    (F' := fun (z : ℂ) (x : ℝ) => (x : ℂ) ^ (z - 1) • ((Real.log x : ℂ) • f x))
    (bound := fun x : ℝ => ‖(x : ℂ) ^ (((s.re - ε : ℝ) : ℂ) - 1) • ((Real.log x : ℂ) • f x)‖ +
      ‖(x : ℂ) ^ (((s.re + ε : ℝ) : ℂ) - 1) • ((Real.log x : ℂ) • f x)‖)
    (Metric.ball_mem_nhds s hε)
    (Eventually.of_forall fun z => aestronglyMeasurable_cpow_smul hmeas z) hF0
    (aestronglyMeasurable_cpow_smul hlm s) ?_ (hl₁.norm.add hl₂.norm) ?_
  · exact key.2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z hz
    obtain ⟨hz₁, hz₂⟩ := hball z hz
    simp only [norm_smul, norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re, ofReal_re]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (rpow_sub_one_le_add hx hz₁ hz₂) (by positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z _
    exact hasDerivAt_cpow_smul hx (f x) z

/-- Holomorphy in the strip: if `f ∈ X_{(a,b)}`, then `𝓜f` is holomorphic on `a < Re s < b`
(BBMS, Lemma 6.4, p. 126). GAPS and Synopsis 6.3. -/
theorem differentiableOn_mellin {f : ℝ → E} {a b : ℝ}
    (hf : ∀ σ ∈ Ioo a b, MellinConvergent f σ) :
    DifferentiableOn ℂ (mellin f) {s | s.re ∈ Ioo a b} := fun _ hs =>
  (hasDerivAt_mellin hf hs).differentiableAt.differentiableWithinAt

/-- The strip `a < Re s < b` is open. GAPS and Synopsis 6.3. -/
theorem isOpen_re_mem_Ioo (a b : ℝ) : IsOpen {s : ℂ | s.re ∈ Ioo a b} :=
  isOpen_Ioo.preimage continuous_re

/-- The logarithm rule (GAPS and Synopsis 6.3): for `f ∈ X_{(a,b)}` and `a < Re s < b`,
`(log x)^r f ∈ X_{Re s}` and `(𝓜f)^{(r)}(s) = 𝓜[(log x)^r f](s)` (BBMS, Theorem 6.5, p. 127;
PK, (3.1.10), p. 82). -/
theorem iteratedDeriv_mellin {f : ℝ → E} {a b : ℝ} (hf : ∀ σ ∈ Ioo a b, MellinConvergent f σ)
    (r : ℕ) {s : ℂ} (hs : s.re ∈ Ioo a b) :
    MellinConvergent (fun x => (Real.log x : ℂ) ^ r • f x) s ∧
      iteratedDeriv r (mellin f) s = mellin (fun x => (Real.log x : ℂ) ^ r • f x) s := by
  refine ⟨mellinConvergent_log_pow_smul hf r hs, ?_⟩
  induction r generalizing s with
  | zero => simp
  | succ r ih =>
    have hev : iteratedDeriv r (mellin f) =ᶠ[𝓝 s]
        mellin (fun x => (Real.log x : ℂ) ^ r • f x) :=
      Filter.eventually_of_mem ((isOpen_re_mem_Ioo a b).mem_nhds hs) fun z hz => ih hz
    have hg : ∀ σ ∈ Ioo a b, MellinConvergent (fun x => (Real.log x : ℂ) ^ r • f x) σ :=
      fun σ hσ => mellinConvergent_log_pow_smul hf r (by simpa using hσ)
    rw [iteratedDeriv_succ, hev.deriv_eq, (hasDerivAt_mellin hg hs).deriv]
    congr 1
    ext x
    rw [smul_smul, pow_succ, mul_comm]

/-- Riemann–Lebesgue on vertical lines: `𝓜f(σ + iτ) → 0` as `|τ| → ∞`, for every `σ` (for
`f ∉ X_σ` the transform is `0`). BBMS, Theorem 6.11, p. 131. Generalizes lean-DLMF's
`DLMF.AlgebraicAnalytic.tendsto_mellin_vertical` to vector values. GAPS and Synopsis 6.3. -/
theorem tendsto_mellin_vertical (f : ℝ → E) (σ : ℝ) :
    Tendsto (fun τ : ℝ => mellin f (σ + τ * I)) (cocompact ℝ) (𝓝 0) := by
  have hlin : Tendsto (fun τ : ℝ => τ / (2 * Real.pi)) (cocompact ℝ) (cocompact ℝ) := by
    have h2 : (1 / (2 * Real.pi) : ℝ) ≠ 0 := by positivity
    refine (Filter.tendsto_cocompact_mul_left₀ (K := ℝ) h2).congr fun t => ?_
    ring
  refine ((Real.zero_at_infty_fourier (fun u : ℝ => Real.exp (-σ * u) •
    f (Real.exp (-u)))).comp hlin).congr fun t => ?_
  simp [mellin_eq_fourier, Function.comp]

/-- For `α ≤ σ ≤ β`, the weight `exp(-σ u)` is at most the sum of the endpoint weights
(GAPS and Synopsis 6.3). -/
theorem exp_neg_mul_le_add {α β σ u : ℝ} (hα : α ≤ σ) (hβ : σ ≤ β) :
    Real.exp (-σ * u) ≤ Real.exp (-α * u) + Real.exp (-β * u) := by
  rcases le_total 0 u with hu | hu
  · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_nonneg _)
  · exact le_add_of_nonneg_of_le (Real.exp_nonneg _) (Real.exp_le_exp.mpr (by nlinarith))

/-- Absolute Mellin convergence at a real abscissa `σ` is integrability of
`u ↦ exp(-σ u) • f(exp(-u))` on `ℝ` (GAPS and Synopsis 6.3). -/
theorem integrable_exp_neg_mul_smul_comp_exp_neg {f : ℝ → E} {σ : ℝ}
    (hf : MellinConvergent f σ) :
    Integrable (fun u : ℝ => Real.exp (-σ * u) • f (Real.exp (-u))) := by
  have hEq : (fun u : ℝ => cexp (-(σ : ℂ) * u) • f (Real.exp (-u))) =
      fun u => Real.exp (-σ * u) • f (Real.exp (-u)) := by
    ext u
    rw [← Complex.coe_smul, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [← hEq]
  exact (TauCeti.mellinConvergent_iff_integrable_exp_smul f σ).1 hf

/-- An `L¹` approximation controls the Fourier transform (GAPS and Synopsis 6.3). -/
private theorem norm_fourier_le_integral_norm_sub_add {f g : ℝ → E} {ξ : ℝ}
    (hf : Integrable f)
    (hg : Integrable g) :
    ‖𝓕 f ξ‖ ≤ (∫ u : ℝ, ‖f u - g u‖) + ‖𝓕 g ξ‖ := by
  have hsub : Integrable (fun u => f u - g u) := hf.sub hg
  have hfg : 𝓕 f ξ = 𝓕 (fun u => f u - g u) ξ + 𝓕 g ξ := by
    simp only [Real.fourier_eq]
    rw [← integral_add ((Real.fourierIntegral_convergent_iff ξ).2 hsub)
      ((Real.fourierIntegral_convergent_iff ξ).2 hg)]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp [smul_sub, sub_add_cancel]
  rw [hfg]
  exact (norm_add_le _ _).trans
    (add_le_add_left (Real.norm_fourier_le_integral_norm (fun u => f u - g u) ξ) _)

/-- On a compact interval of abscissae, `σ ↦ exp(-σ ·) • f(exp(-·))` is uniformly continuous
into `L¹(ℝ)` (GAPS and Synopsis 6.3). -/
theorem exists_forall_integral_norm_sub_exp_neg_mul_smul_lt {f : ℝ → E} {α β : ℝ}
    (hα : MellinConvergent f α) (hβ : MellinConvergent f β) (hle : α ≤ β) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ σ ∈ Icc α β, ∀ τ ∈ Icc α β, dist σ τ < δ →
      ∫ u : ℝ, ‖Real.exp (-σ * u) • f (Real.exp (-u)) -
        Real.exp (-τ * u) • f (Real.exp (-u))‖ < ε := by
  let g : ℝ → ℝ → E := fun σ u => Real.exp (-σ * u) • f (Real.exp (-u))
  have hint : ∀ σ ∈ Icc α β, Integrable (g σ) := by
    intro σ hσ
    refine integrable_exp_neg_mul_smul_comp_exp_neg ?_
    exact mellinConvergent_of_re_le_of_le_re hα hβ (by simpa using hσ.1) (by simpa using hσ.2)
  let d : ℝ × ℝ → ℝ := fun p => ∫ u, ‖g p.1 u - g p.2 u‖
  let s := Icc α β ×ˢ Icc α β
  have hmeas : ∀ p ∈ s, AEStronglyMeasurable (fun u => ‖g p.1 u - g p.2 u‖) := fun p hp =>
    ((hint p.1 hp.1).sub (hint p.2 hp.2)).norm.aestronglyMeasurable
  have hbd : ∀ p ∈ s, ∀ᵐ u, ‖‖g p.1 u - g p.2 u‖‖ ≤ 2 * (‖g α u‖ + ‖g β u‖) := by
    intro p hp
    refine ae_of_all _ fun u => ?_
    rw [norm_norm]
    have hleN : ∀ σ ∈ Icc α β, ‖g σ u‖ ≤ ‖g α u‖ + ‖g β u‖ := by
      intro σ hσ
      simp only [g, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (exp_neg_mul_le_add hσ.1 hσ.2) (norm_nonneg _)
    calc ‖g p.1 u - g p.2 u‖ ≤ ‖g p.1 u‖ + ‖g p.2 u‖ := norm_sub_le _ _
      _ ≤ ‖g α u‖ + ‖g β u‖ + (‖g α u‖ + ‖g β u‖) :=
          add_le_add (hleN _ hp.1) (hleN _ hp.2)
      _ = 2 * (‖g α u‖ + ‖g β u‖) := by ring
  have hintB : Integrable (fun u => 2 * (‖g α u‖ + ‖g β u‖)) :=
    (((hint α (left_mem_Icc.mpr hle)).norm.add
      (hint β (right_mem_Icc.mpr hle)).norm).const_mul 2)
  have hcont : ∀ᵐ u, ContinuousOn (fun p => ‖g p.1 u - g p.2 u‖) s := by
    refine ae_of_all _ fun u => Continuous.continuousOn ?_
    refine continuous_norm.comp (Continuous.sub ?_ ?_)
    · exact (Real.continuous_exp.comp (continuous_fst.neg.mul continuous_const)).smul
        continuous_const
    · exact (Real.continuous_exp.comp (continuous_snd.neg.mul continuous_const)).smul
        continuous_const
  have hd : ContinuousOn d s :=
    continuousOn_of_dominated hmeas hbd hintB hcont
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hd
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ'⟩ := huc ε hε
  refine ⟨δ, hδ, fun σ hσ τ hτ hdist => ?_⟩
  have hclose := hδ' (σ, σ) ⟨hσ, hσ⟩ (σ, τ) ⟨hσ, hτ⟩
    (by simpa [dist_prod_same_left] using hdist)
  have hself : d (σ, σ) = 0 := by simp [d, sub_self, norm_zero, integral_zero]
  have hnn : 0 ≤ d (σ, τ) := integral_nonneg fun _ => norm_nonneg _
  rw [Real.dist_eq, hself, zero_sub, abs_neg, abs_of_nonneg hnn] at hclose
  exact hclose

/-- Fourier transforms of the logarithmic Mellin integrands tend to `0` at infinity, uniformly
for the abscissa in a compact subinterval of the strip of absolute convergence
(GAPS and Synopsis 6.3). -/
private theorem tendstoUniformlyOn_fourier_exp_neg_mul_smul_comp_exp_neg {f : ℝ → E}
    {α β : ℝ}
    (hα : MellinConvergent f α) (hβ : MellinConvergent f β) (hle : α ≤ β) :
    TendstoUniformlyOn
      (fun (ξ σ : ℝ) => 𝓕 (fun u : ℝ => Real.exp (-σ * u) • f (Real.exp (-u))) ξ)
      0 (cocompact ℝ) (Icc α β) := by
  let g : ℝ → ℝ → E := fun σ u => Real.exp (-σ * u) • f (Real.exp (-u))
  have hint : ∀ σ ∈ Icc α β, Integrable (g σ) := by
    intro σ hσ
    refine integrable_exp_neg_mul_smul_comp_exp_neg ?_
    exact mellinConvergent_of_re_le_of_le_re hα hβ (by simpa using hσ.1) (by simpa using hσ.2)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨δ, hδ, hmod⟩ :=
    exists_forall_integral_norm_sub_exp_neg_mul_smul_lt hα hβ hle hε3
  obtain ⟨t, ht_sub, ht_fin, ht_cover⟩ :=
    (isCompact_Icc : IsCompact (Icc α β)).finite_cover_balls hδ
  have hEx : ∀ σ : t, ∃ ψ : ℝ → E, HasCompactSupport ψ ∧
      (∫ u, ‖g σ.1 u - ψ u‖) ≤ ε / 3 ∧ Continuous ψ ∧ Integrable ψ :=
    fun σ => (hint σ.1 (ht_sub σ.2)).exists_hasCompactSupport_integral_sub_le hε3
  choose φ hsupp hnorm hcont hintφ using hEx
  have hsmall : ∀ᶠ ξ in cocompact ℝ, ∀ σ : t, ‖𝓕 (φ σ) ξ‖ < ε / 3 := by
    refine (@Filter.eventually_all ℝ t ht_fin (cocompact ℝ)
      (fun σ ξ => ‖𝓕 (φ σ) ξ‖ < ε / 3)).mpr fun σ => ?_
    have htend : Tendsto (fun ξ => 𝓕 (φ σ) ξ) (cocompact ℝ) (𝓝 0) :=
      (tendsto_integral_exp_inner_smul_cocompact_of_continuous_compact_support (hcont σ)
        (hsupp σ)).congr fun ξ => (Real.fourier_eq (φ σ) ξ).symm
    filter_upwards [Metric.tendsto_nhds.mp htend (ε / 3) hε3] with ξ hξ
    rw [dist_eq_norm, sub_zero] at hξ
    exact hξ
  filter_upwards [hsmall] with ξ hξ σ hσ
  obtain ⟨σ0, hσ0, hball⟩ := mem_iUnion₂.mp (ht_cover hσ)
  let σt : t := ⟨σ0, hσ0⟩
  have hnear : ∫ u, ‖g σ u - g σ0 u‖ < ε / 3 :=
    hmod σ hσ σ0 (ht_sub hσ0) (Metric.mem_ball.mp hball)
  have htri : (∫ u, ‖g σ u - φ σt u‖) ≤
      (∫ u, ‖g σ u - g σ0 u‖) + ∫ u, ‖g σ0 u - φ σt u‖ := by
    have h1 := ((hint σ hσ).sub (hint σ0 (ht_sub hσ0))).norm
    have h2 := ((hint σ0 (ht_sub hσ0)).sub (hintφ σt)).norm
    refine (MeasureTheory.integral_mono ((hint σ hσ).sub (hintφ σt)).norm (h1.add h2)
      ?_).trans_eq (MeasureTheory.integral_add' h1 h2)
    intro u
    simpa [Pi.add_apply, dist_eq_norm] using dist_triangle (g σ u) (g σ0 u) (φ σt u)
  have hleF : ‖𝓕 (g σ) ξ‖ ≤ (∫ u, ‖g σ u - g σ0 u‖) + (∫ u, ‖g σ0 u - φ σt u‖) +
      ‖𝓕 (φ σt) ξ‖ :=
    (norm_fourier_le_integral_norm_sub_add (hint σ hσ) (hintφ σt)).trans
      (add_le_add_left htri _)
  rw [Pi.zero_apply, dist_zero_left]
  refine (hleF.trans_lt (add_lt_add (add_lt_add_of_lt_of_le hnear (hnorm σt)) (hξ σt))).trans_eq ?_
  ring

/-- Uniform Riemann–Lebesgue on closed substrips (GAPS entry 6.3; synopsis 6.3): if
`f ∈ X_{(a,b)}` and `[α, β] ⊆ (a, b)`, then `𝓜f(σ + iτ) → 0` as `|τ| → ∞`, uniformly in
`σ ∈ [α, β]`. BBMS, Theorem 6.11, p. 131; PK, Lemma 3.1, p. 85. -/
theorem tendstoUniformlyOn_mellin_vertical {f : ℝ → E} {a b α β : ℝ}
    (hf : ∀ σ ∈ Ioo a b, MellinConvergent f σ) (hαβ : Icc α β ⊆ Ioo a b) :
    TendstoUniformlyOn (fun (τ σ : ℝ) => mellin f (σ + τ * I)) 0 (cocompact ℝ)
      (Icc α β) := by
  by_cases hle : α ≤ β
  · have hαm : MellinConvergent f α := hf α (hαβ (left_mem_Icc.mpr hle))
    have hβm : MellinConvergent f β := hf β (hαβ (right_mem_Icc.mpr hle))
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlin : Tendsto (fun τ : ℝ => τ / (2 * Real.pi)) (cocompact ℝ) (cocompact ℝ) := by
      have h2 : (1 / (2 * Real.pi) : ℝ) ≠ 0 := by positivity
      refine (Filter.tendsto_cocompact_mul_left₀ (K := ℝ) h2).congr fun t => ?_
      ring
    have hF := Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_fourier_exp_neg_mul_smul_comp_exp_neg hαm hβm hle) ε hε
    filter_upwards [hlin.eventually hF] with τ hτ σ hσ
    have hre : ((σ : ℂ) + τ * I).re = σ := by simp
    have him : ((σ : ℂ) + τ * I).im = τ := by simp
    rw [mellin_eq_fourier, hre, him]
    exact hτ σ hσ
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact Eventually.of_forall fun _ σ hσ => (hle (hσ.1.trans hσ.2)).elim

end SFIT.Mellin
