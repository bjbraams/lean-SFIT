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
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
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
`0` at `±i∞` (Riemann–Lebesgue), uniformly on closed substrips. If `f` extends holomorphically
to a sector, the vertical decay is exponential: the Mellin ray is rotated inside the sector,
the integrals are identified by Cauchy's theorem on rectangles in the logarithmic coordinate,
and the circular sides vanish by the sectorial big-O bounds.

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
* `SFIT.Mellin.isBigO_mellin_of_differentiableOn_sector_atTop`, `..._atBot`: sectorial decay.
-/

public section

open Set MeasureTheory Complex Filter Topology Asymptotics
open scoped FourierTransform Interval

namespace SFIT.Mellin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Absolute convergence of the Mellin transform depends only on `Re s`. -/
theorem mellinConvergent_of_re_eq {f : ℝ → E} {s t : ℂ} (hf : MellinConvergent f s)
    (hst : t.re = s.re) : MellinConvergent f t :=
  mellinConvergent_of_re_le_of_le_re hf hf hst.ge hst.le

/-- Elementary bound on powers of the logarithm: `|log x|^r ≤ (r/δ)^r (x^δ + x^{-δ})` for
`x, δ > 0`. -/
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
`x^{σ-1} |log x|^r ≤ 2 (r/δ)^r (x^{σ₁-1} + x^{σ₂-1})` with `δ = min (σ - σ₁) (σ₂ - σ)`. -/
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

/-- The logarithm power `x ↦ (log x)^r` is measurable. -/
theorem measurable_log_pow (r : ℕ) : Measurable fun x : ℝ => (Real.log x : ℂ) ^ r :=
  (Complex.measurable_ofReal.comp Real.measurable_log).pow_const r

/-- The logarithm rule, convergence part: if `f ∈ X_{(a,b)}`, then `(log x)^r f ∈ X_{(a,b)}`
for every `r ∈ ℕ` (BBMS, Theorem 6.5, p. 127). -/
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

/-- The derivative of the Mellin integrand in `s`. -/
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
`(𝓜f)'(s) = 𝓜[(log x) f](s)` (BBMS, Theorem 6.5, p. 127). -/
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
(BBMS, Lemma 6.4, p. 126). -/
theorem differentiableOn_mellin {f : ℝ → E} {a b : ℝ}
    (hf : ∀ σ ∈ Ioo a b, MellinConvergent f σ) :
    DifferentiableOn ℂ (mellin f) {s | s.re ∈ Ioo a b} := fun _ hs =>
  (hasDerivAt_mellin hf hs).differentiableAt.differentiableWithinAt

/-- The strip `a < Re s < b` is open. -/
theorem isOpen_re_mem_Ioo (a b : ℝ) : IsOpen {s : ℂ | s.re ∈ Ioo a b} :=
  isOpen_Ioo.preimage continuous_re

/-- The logarithm rule (GAPS entry 6.3): for `f ∈ X_{(a,b)}` and `a < Re s < b`,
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
`DLMF.AlgebraicAnalytic.tendsto_mellin_vertical` to vector values. -/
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
(GAPS entry 6.3). -/
theorem exp_neg_mul_le_add {α β σ u : ℝ} (hα : α ≤ σ) (hβ : σ ≤ β) :
    Real.exp (-σ * u) ≤ Real.exp (-α * u) + Real.exp (-β * u) := by
  rcases le_total 0 u with hu | hu
  · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_nonneg _)
  · exact le_add_of_nonneg_of_le (Real.exp_nonneg _) (Real.exp_le_exp.mpr (by nlinarith))

/-- Absolute Mellin convergence at a real abscissa `σ` is integrability of
`u ↦ exp(-σ u) • f(exp(-u))` on `ℝ` (GAPS entry 6.3). -/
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

/-- An `L¹` approximation controls the Fourier transform (GAPS entry 6.3). -/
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
into `L¹(ℝ)` (GAPS entry 6.3). -/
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
(GAPS entry 6.3). -/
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

/-- The punctured open sector `-α < arg z < β` is open when `α, β ≤ π`. GAPS entry 6.3. -/
theorem isOpen_argSector {α β : ℝ} (hα : α ≤ Real.pi) (hβ : β ≤ Real.pi) :
    IsOpen {z : ℂ | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β} := by
  refine isOpen_iff_eventually.2 fun z0 hz0 => ?_
  have hcut : z0.arg ≠ Real.pi ∧ -Real.pi < z0.arg :=
    ⟨(lt_of_lt_of_le hz0.2.2 hβ).ne, lt_of_le_of_lt (neg_le_neg hα) hz0.2.1⟩
  have hslit : z0 ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨hcut.1, hz0.1⟩
  filter_upwards [(continuousAt_arg hslit).eventually (eventually_gt_nhds hz0.2.1),
    (continuousAt_arg hslit).eventually (eventually_lt_nhds hz0.2.2),
    eventually_ne_nhds hz0.1] with z hlo hhi hne
  exact ⟨hne, hlo, hhi⟩

/-- `arg (exp (x + y I)) = y` for `y ∈ (-π, π]`. GAPS entry 6.3. -/
theorem arg_exp_ofReal_add_mul_I {x y : ℝ} (hy : y ∈ Ioc (-Real.pi) Real.pi) :
    arg (exp (↑x + ↑y * I)) = y := by
  rw [arg_exp]
  have him : (↑x + ↑y * I).im = y := by simp
  rw [him, toIocMod_eq_self]
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
  exact hy

/-- Modulus of `exp(-s (u - η I))`. GAPS entry 6.3. -/
theorem norm_exp_neg_mul_sub_I (s : ℂ) (u η : ℝ) :
    ‖exp (-s * (↑u - η * I))‖ = Real.exp (-s.re * u - s.im * η) := by
  rw [norm_exp]
  congr 1
  rw [← re_add_im s]
  simp only [sub_eq_add_neg, neg_mul, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, I_re, I_im, neg_re, neg_im,
    mul_zero, mul_one, add_zero, zero_add]
  ring

/-- On a closed subsector, an `O(|z| ^ p)` bound as `z → 0` holds on a punctured ball.
GAPS entry 6.3. -/
theorem exists_forall_norm_le_of_isBigO_argSector_nhds {F : ℂ → ℂ} {p α' β' : ℝ}
    (hO : F =O[𝓝[≠] 0 ⊓ 𝓟 {z : ℂ | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ p) :
    ∃ C, 0 ≤ C ∧ ∃ ε > 0, ∀ z, z ≠ 0 → ‖z‖ < ε → -α' ≤ z.arg → z.arg ≤ β' →
      ‖F z‖ ≤ C * ‖z‖ ^ p := by
  obtain ⟨C₀, hC₀⟩ := hO.bound
  rw [eventually_inf_principal, eventually_nhdsWithin_iff] at hC₀
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff_ball.mp hC₀
  refine ⟨max C₀ 0, le_max_right _ _, ε, hε, fun z hz0 hzn harg₁ harg₂ => ?_⟩
  have hzball : z ∈ Metric.ball 0 ε := by rwa [Metric.mem_ball, dist_zero_right]
  have hle := hε' z hzball hz0 ⟨harg₁, harg₂⟩
  have hr : 0 ≤ ‖z‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
  rw [Real.norm_rpow_of_nonneg (norm_nonneg z), Real.norm_of_nonneg (norm_nonneg z)] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr)

/-- On a closed subsector, an `O(|z| ^ p)` bound as `z → ∞` holds outside a ball.
GAPS entry 6.3. -/
theorem exists_forall_norm_le_of_isBigO_argSector_cobounded {F : ℂ → ℂ} {p α' β' : ℝ}
    (hO : F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z : ℂ | -α' ≤ z.arg ∧ z.arg ≤ β'}]
      fun z => ‖z‖ ^ p) :
    ∃ C, 0 ≤ C ∧ ∃ R : ℝ, ∀ z, R ≤ ‖z‖ → -α' ≤ z.arg → z.arg ≤ β' →
      ‖F z‖ ≤ C * ‖z‖ ^ p := by
  obtain ⟨C₀, hC₀⟩ := hO.bound
  rw [eventually_inf_principal] at hC₀
  obtain ⟨R, -, hR⟩ := (Filter.hasBasis_cobounded_norm (E := ℂ)).eventually_iff.mp hC₀
  refine ⟨max C₀ 0, le_max_right _ _, R, fun z hz harg₁ harg₂ => ?_⟩
  have hle := hR hz ⟨harg₁, harg₂⟩
  have hr : 0 ≤ ‖z‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
  rw [Real.norm_rpow_of_nonneg (norm_nonneg z), Real.norm_of_nonneg (norm_nonneg z)] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr)

/-- An angle strictly above `β - ε` and strictly inside `(0, β) ⊆ (0, π]`. GAPS entry 6.3. -/
theorem exists_angle_Ioo_of_pos {β ε : ℝ} (hβ : 0 < β) (hβπ : β ≤ Real.pi) (hε : 0 < ε) :
    ∃ θ : ℝ, β - ε < θ ∧ 0 < θ ∧ θ < β ∧ θ < Real.pi := by
  refine ⟨(β + max (β - ε) 0) / 2, ?_, ?_, ?_, ?_⟩
  · by_cases h : β - ε ≤ 0
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left (not_le.mp h).le]; linarith
  · have : 0 ≤ max (β - ε) 0 := le_max_right _ _; linarith
  · by_cases h : β - ε ≤ 0
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left (not_le.mp h).le]; linarith
  · have hθβ : (β + max (β - ε) 0) / 2 < β := by
      by_cases h : β - ε ≤ 0
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left (not_le.mp h).le]; linarith
    exact lt_of_lt_of_le hθβ hβπ

/-- Closed bounds on the arguments between `0` and `η`, strictly inside `(-α, β)`.
GAPS entry 6.3. -/
theorem exists_argBounds_Icc_zero {α β η : ℝ} (hα : 0 < α) (hβ : 0 < β) (hηα : -α < η)
    (hηβ : η < β) :
    ∃ α' β', α' < α ∧ β' < β ∧
      ∀ y ∈ Icc (min 0 η) (max 0 η), -α' ≤ y ∧ y ≤ β' := by
  refine ⟨(-min 0 η + α) / 2, (max 0 η + β) / 2, ?_, ?_, ?_⟩
  · have hlo : -α < min 0 η := lt_min (neg_lt_zero.mpr hα) hηα
    linarith
  · have hhi : max 0 η < β := max_lt hβ hηβ
    linarith
  · intro y hy
    have hlo : -α < min 0 η := lt_min (neg_lt_zero.mpr hα) hηα
    have hhi : max 0 η < β := max_lt hβ hηβ
    exact ⟨by linarith [hy.1, hlo], by linarith [hy.2, hhi]⟩

/-- A real strictly between `0` and `-η` has absolute value at most `|η|`. GAPS entry 6.3. -/
theorem abs_le_abs_of_mem_Ι_zero {η y : ℝ} (hy : y ∈ Ι (0 : ℝ) (-η)) : |y| ≤ |η| := by
  simp only [uIoc, mem_Ioc] at hy
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · exact (le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_le_neg (le_abs_self η))).trans hy.1.le
  · exact hy.2.trans (max_le (abs_nonneg _) (neg_le_abs η))

/-- Negating the vertical side lands in the argument interval from `0` to `η`. GAPS entry 6.3. -/
theorem neg_mem_Icc_zero_of_mem_uIcc {η y : ℝ} (hy : y ∈ [[(0 : ℝ), -η]]) :
    -y ∈ Icc (min 0 η) (max 0 η) := by
  simp only [uIcc, mem_Icc] at hy ⊢
  refine ⟨?_, ?_⟩
  · have hle : -(max 0 (-η)) ≤ -y := neg_le_neg hy.2
    have heq : -(max 0 (-η)) = min 0 η := by
      simpa [neg_zero, neg_neg] using (min_neg_neg (0 : ℝ) (-η)).symm
    linarith
  · have hle : -y ≤ -(min 0 (-η)) := neg_le_neg hy.1
    have heq : -(min 0 (-η)) = max 0 η := by
      simpa [neg_zero, neg_neg] using (max_neg_neg (0 : ℝ) (-η)).symm
    linarith

/-- `u ↦ F(exp(-u + η I))` is continuous when the ray lies in the open sector. GAPS entry 6.3. -/
theorem continuous_F_exp_argRay {F : ℂ → ℂ} {α β η : ℝ} (hαπ : α ≤ Real.pi)
    (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hηα : -α < η) (hηβ : η < β) :
    Continuous fun u : ℝ => F (exp (-↑u + η * I)) := by
  have hηπ₁ : -Real.pi < η := lt_of_le_of_lt (neg_le_neg hαπ) hηα
  have hηπ₂ : η < Real.pi := lt_of_lt_of_le hηβ hβπ
  refine hF.continuousOn.comp_continuous (by fun_prop) ?_
  intro u
  have harg : arg (exp (-↑u + η * I)) = η := by
    have hEq : exp (-↑u + η * I) = exp (↑(-u) + ↑η * I) := by simp [ofReal_neg]
    rw [hEq]
    exact arg_exp_ofReal_add_mul_I ⟨hηπ₁, hηπ₂.le⟩
  exact ⟨exp_ne_zero _, harg.symm ▸ hηα, harg.symm ▸ hηβ⟩

/-- `exp(-u) ^ p = exp(-u p)`. GAPS entry 6.3. -/
theorem exp_neg_rpow (u p : ℝ) : Real.exp (-u) ^ p = Real.exp (-u * p) := by
  rw [← Real.exp_mul]

/-- Factor `exp(A) (C exp(B))` once the exponents add. GAPS entry 6.3. -/
theorem mul_exp_linear {C A B X Y : ℝ} (h : A + B = X + Y) :
    Real.exp A * (C * Real.exp B) = C * Real.exp X * Real.exp Y := by
  calc Real.exp A * (C * Real.exp B)
      = C * Real.exp (A + B) := by rw [mul_left_comm, ← Real.exp_add]
    _ = C * Real.exp (X + Y) := by rw [h]
    _ = C * Real.exp X * Real.exp Y := by rw [Real.exp_add, ← mul_assoc]

/-- Modulus of a point on the ray of argument `η`. GAPS entry 6.3. -/
theorem norm_exp_neg_add_mul_I (u η : ℝ) : ‖exp (-↑u + η * I)‖ = Real.exp (-u) := by
  rw [norm_exp]
  congr 1
  simp [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.neg_re, I_re, I_im]

/-- Modulus of `exp(-(u + y I))`. GAPS entry 6.3. -/
theorem norm_exp_neg_ofReal_add_I (u y : ℝ) :
    ‖exp (-(↑u + y * I))‖ = Real.exp (-u) := by
  rw [norm_exp]
  congr 1
  simp

/-- `arg(exp(-(u + y I))) = -y` for `-y ∈ (-π, π]`. GAPS entry 6.3. -/
theorem arg_exp_neg_ofReal_add_I {u y : ℝ} (hy : -y ∈ Ioc (-Real.pi) Real.pi) :
    arg (exp (-(↑u + y * I))) = -y := by
  have hEq : -(↑u + y * I) = ↑(-u) + ↑(-y) * I := by
    apply Complex.ext <;> simp
  rw [hEq]
  exact arg_exp_ofReal_add_mul_I hy

/-- Modulus of `exp(-s (u + y I))`. GAPS entry 6.3. -/
theorem norm_exp_neg_mul_add_I (s : ℂ) (u y : ℝ) :
    ‖exp (-s * (↑u + y * I))‖ = Real.exp (-s.re * u + s.im * y) := by
  rw [norm_exp]
  congr 1
  rw [← re_add_im s]
  simp only [neg_mul, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, I_re, I_im, neg_re, mul_zero, mul_one, zero_add]
  ring

/-- A vertical parameter between `0` and `-η` has argument in `(-π, π]`. GAPS entry 6.3. -/
theorem mem_Ioc_neg_of_mem_Ι_zero {η y : ℝ} (hη₁ : -Real.pi < η) (hη₂ : η < Real.pi)
    (hy : y ∈ Ι (0 : ℝ) (-η)) : -y ∈ Ioc (-Real.pi) Real.pi := by
  have habs : |y| < Real.pi :=
    lt_of_le_of_lt (abs_le_abs_of_mem_Ι_zero hy) (abs_lt.mpr ⟨hη₁, hη₂⟩)
  rw [abs_lt] at habs
  exact ⟨by linarith, by linarith⟩

/-- Norm of the shifted Mellin integrand. GAPS entry 6.3. -/
theorem norm_integrand_argRay (s : ℂ) (u η : ℝ) (F : ℂ → ℂ) :
    ‖exp (-s * (↑u - η * I)) * F (exp (-(↑u - η * I)))‖ =
      Real.exp (-s.im * η) *
        (Real.exp (-s.re * u) * ‖F (exp (-↑u + η * I))‖) := by
  have hE : exp (-(↑u - η * I)) = exp (-↑u + η * I) := by
    congr 1
    apply Complex.ext <;> simp
  have hsplit : -s.re * u - s.im * η = -s.im * η + (-s.re * u) := by ring
  rw [norm_mul, norm_exp_neg_mul_sub_I, hE, hsplit, Real.exp_add, mul_assoc]

/-- The near-zero tail on a sectorial ray is integrable. GAPS entry 6.3. -/
theorem integrableOn_exp_mul_norm_argRay_Ioi {F : ℂ → ℂ} {a α β σ η δ : ℝ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hηα : -α < η) (hηβ : η < β) (hδ : 0 < δ) (hσ : a + δ < σ)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ)) :
    ∃ t : ℝ, IntegrableOn (fun u : ℝ =>
      Real.exp (-σ * u) * ‖F (exp (-↑u + η * I))‖) (Ioi t) := by
  obtain ⟨α', β', hα', hβ', hbnd⟩ := exists_argBounds_Icc_zero hα hβ hηα hηβ
  obtain ⟨hlo, hhi⟩ := hbnd η ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨C, _, ε, hε, hball⟩ :=
    exists_forall_norm_le_of_isBigO_argSector_nhds (h0 α' hα' β' hβ' δ hδ)
  have hε1 : 0 < min ε 1 := lt_min hε one_pos
  set t := -Real.log (min ε 1)
  have hcont := continuous_F_exp_argRay hαπ hβπ hF hηα hηβ
  set φ : ℝ → ℝ := fun u => Real.exp (-σ * u) * ‖F (exp (-↑u + η * I))‖
  have hφ : Continuous φ :=
    (by fun_prop : Continuous fun u : ℝ => Real.exp (-σ * u)).mul (continuous_norm.comp hcont)
  have hpt : ∀ u ∈ Ioi t, φ u ≤ C * Real.exp ((a + δ - σ) * u) := by
    intro u hu
    simp only [mem_Ioi] at hu
    set z := exp (-↑u + η * I)
    have hzn := norm_exp_neg_add_mul_I u η
    have harg : arg z = η := by
      have hηπ₁ : -Real.pi < η := lt_of_le_of_lt (neg_le_neg hαπ) hηα
      have hηπ₂ : η < Real.pi := lt_of_lt_of_le hηβ hβπ
      have hEq : z = exp (↑(-u) + ↑η * I) := by simp [z, ofReal_neg]
      rw [hEq]
      exact arg_exp_ofReal_add_mul_I ⟨hηπ₁, hηπ₂.le⟩
    have hzu : ‖z‖ < ε := by
      rw [hzn]
      refine lt_of_lt_of_le ?_ (min_le_left ε 1)
      rw [← Real.exp_log hε1, Real.exp_lt_exp]
      linarith [hu]
    have hFle := hball z (exp_ne_zero _) hzu (harg.symm ▸ hlo) (harg.symm ▸ hhi)
    rw [hzn, exp_neg_rpow, show -u * (-a - δ) = (a + δ) * u by ring] at hFle
    calc φ u = Real.exp (-σ * u) * ‖F z‖ := rfl
      _ ≤ Real.exp (-σ * u) * (C * Real.exp ((a + δ) * u)) :=
          mul_le_mul_of_nonneg_left hFle (Real.exp_nonneg _)
      _ = C * Real.exp ((a + δ - σ) * u) := by
          simpa [Real.exp_zero] using mul_exp_linear
            (by ring : -σ * u + (a + δ) * u = 0 + (a + δ - σ) * u)
  have hexp : Integrable (fun u => Real.exp ((a + δ - σ) * u))
      (volume.restrict (Ioi t)) := integrableOn_exp_mul_Ioi (by linarith) t
  refine ⟨t, (hexp.const_mul C).mono' hφ.aestronglyMeasurable.restrict ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := t))] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))]
  exact hpt u hu

/-- The large-`|z|` tail on a sectorial ray is integrable. GAPS entry 6.3. -/
theorem integrableOn_exp_mul_norm_argRay_Iic {F : ℂ → ℂ} {b α β σ η δ : ℝ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hηα : -α < η) (hηβ : η < β) (hδ : 0 < δ) (hσ : σ < b - δ)
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}]
        fun z => ‖z‖ ^ (-b + δ)) :
    ∃ t : ℝ, IntegrableOn (fun u : ℝ =>
      Real.exp (-σ * u) * ‖F (exp (-↑u + η * I))‖) (Iic t) := by
  obtain ⟨α', β', hα', hβ', hbnd⟩ := exists_argBounds_Icc_zero hα hβ hηα hηβ
  obtain ⟨hlo, hhi⟩ := hbnd η ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨C, _, R, hball⟩ :=
    exists_forall_norm_le_of_isBigO_argSector_cobounded (hinf α' hα' β' hβ' δ hδ)
  have hR1 : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set t := -Real.log (max R 1)
  have hcont := continuous_F_exp_argRay hαπ hβπ hF hηα hηβ
  set φ : ℝ → ℝ := fun u => Real.exp (-σ * u) * ‖F (exp (-↑u + η * I))‖
  have hφ : Continuous φ :=
    (by fun_prop : Continuous fun u : ℝ => Real.exp (-σ * u)).mul (continuous_norm.comp hcont)
  have hpt : ∀ u ∈ Iic t, φ u ≤ C * Real.exp ((b - δ - σ) * u) := by
    intro u hu
    simp only [mem_Iic] at hu
    set z := exp (-↑u + η * I)
    have hzn := norm_exp_neg_add_mul_I u η
    have harg : arg z = η := by
      have hηπ₁ : -Real.pi < η := lt_of_le_of_lt (neg_le_neg hαπ) hηα
      have hηπ₂ : η < Real.pi := lt_of_lt_of_le hηβ hβπ
      have hEq : z = exp (↑(-u) + ↑η * I) := by simp [z, ofReal_neg]
      rw [hEq]
      exact arg_exp_ofReal_add_mul_I ⟨hηπ₁, hηπ₂.le⟩
    have hge : max R 1 ≤ ‖z‖ := by
      rw [hzn, ← Real.exp_log hR1, Real.exp_le_exp]
      linarith [hu]
    have hFle := hball z (le_trans (le_max_left _ _) hge) (harg.symm ▸ hlo)
      (harg.symm ▸ hhi)
    rw [hzn, exp_neg_rpow, show -u * (-b + δ) = (b - δ) * u by ring] at hFle
    calc φ u = Real.exp (-σ * u) * ‖F z‖ := rfl
      _ ≤ Real.exp (-σ * u) * (C * Real.exp ((b - δ) * u)) :=
          mul_le_mul_of_nonneg_left hFle (Real.exp_nonneg _)
      _ = C * Real.exp ((b - δ - σ) * u) := by
          simpa [Real.exp_zero] using mul_exp_linear
            (by ring : -σ * u + (b - δ) * u = 0 + (b - δ - σ) * u)
  have hexp : Integrable (fun u => Real.exp ((b - δ - σ) * u))
      (volume.restrict (Iic t)) := integrableOn_exp_mul_Iic (by linarith) t
  refine ⟨t, (hexp.const_mul C).mono' hφ.aestronglyMeasurable.restrict ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_Iic (a := t))] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))]
  exact hpt u hu

/-- `u ↦ exp(-σ u) ‖F(exp(-u + η I))‖` is integrable on `ℝ`. GAPS entry 6.3. -/
theorem integrable_exp_mul_norm_argRay {F : ℂ → ℂ} {a b α β σ η δ : ℝ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hηα : -α < η) (hηβ : η < β) (hδ : 0 < δ) (hσa : a + δ < σ) (hσb : σ < b - δ)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ))
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}]
        fun z => ‖z‖ ^ (-b + δ)) :
    Integrable fun u : ℝ => Real.exp (-σ * u) * ‖F (exp (-↑u + η * I))‖ := by
  obtain ⟨tR, hR⟩ := integrableOn_exp_mul_norm_argRay_Ioi hα hαπ hβ hβπ hF hηα hηβ hδ hσa h0
  obtain ⟨tL, hL⟩ := integrableOn_exp_mul_norm_argRay_Iic hα hαπ hβ hβπ hF hηα hηβ hδ hσb hinf
  set φ : ℝ → ℝ := fun u => Real.exp (-σ * u) * ‖F (exp (-↑u + η * I))‖
  have hcont : Continuous φ :=
    (by fun_prop : Continuous fun u : ℝ => Real.exp (-σ * u)).mul
      (continuous_norm.comp (continuous_F_exp_argRay hαπ hβπ hF hηα hηβ))
  set uL := min tL tR
  set uR := max tL tR
  have hleft : IntegrableOn φ (Iic uL) :=
    hL.mono_set (Iic_subset_Iic.mpr (min_le_left _ _))
  have hright : IntegrableOn φ (Ioi uR) :=
    hR.mono_set ((Ioi_subset_Ioi_iff).mpr (le_max_right _ _))
  have hmid : IntegrableOn φ (Icc uL uR) := hcont.integrableOn_Icc
  have hIic : IntegrableOn φ (Iic uR) := by
    rw [← Iic_union_Icc_eq_Iic (min_le_max (a := tL) (b := tR))]
    exact hleft.union hmid
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := uR)]
  exact hIic.union hright

/-- The complex integrand on a sectorial ray is integrable. GAPS entry 6.3. -/
theorem integrable_mellin_argRay {F : ℂ → ℂ} {a b α β η δ : ℝ} {s : ℂ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hηα : -α < η) (hηβ : η < β) (hδ : 0 < δ) (hσa : a + δ < s.re) (hσb : s.re < b - δ)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ))
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}]
        fun z => ‖z‖ ^ (-b + δ)) :
    Integrable fun u : ℝ => exp (-s * (↑u - η * I)) * F (exp (-(↑u - η * I))) := by
  have hR := integrable_exp_mul_norm_argRay hα hαπ hβ hβπ hF hηα hηβ hδ hσa hσb h0 hinf
  have hcont : Continuous (fun u : ℝ =>
      exp (-s * (↑u - η * I)) * F (exp (-(↑u - η * I)))) := by
    have hFc : Continuous (fun u : ℝ => F (exp (-(↑u - η * I)))) := by
      refine (continuous_F_exp_argRay hαπ hβπ hF hηα hηβ).congr fun u => ?_
      have hEq : -(↑u - η * I) = -↑u + η * I := by apply Complex.ext <;> simp
      simp [hEq]
    exact (by fun_prop : Continuous fun u : ℝ => exp (-s * (↑u - η * I))).mul hFc
  refine (hR.const_mul (Real.exp (-s.im * η))).congr' hcont.aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _)
    (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))), norm_integrand_argRay]

/-- Pointwise bound on the vertical side that approaches `0`. GAPS entry 6.3. -/
theorem exists_norm_le_vertical_nearZero {F : ℂ → ℂ} {a α β η δ : ℝ} {s : ℂ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hηα : -α < η) (hηβ : η < β) (hδ : 0 < δ)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ)) :
    ∃ C, ∃ T0 : ℝ, ∀ T ≥ T0, ∀ y ∈ Ι (0 : ℝ) (-η),
      ‖exp (-s * (↑T + y * I)) * F (exp (-(↑T + y * I)))‖ ≤
        C * Real.exp (-(s.re - a - δ) * T) := by
  obtain ⟨α', β', hα', hβ', hbnd⟩ := exists_argBounds_Icc_zero hα hβ hηα hηβ
  obtain ⟨C0, _, ε, hε, hball⟩ :=
    exists_forall_norm_le_of_isBigO_argSector_nhds (h0 α' hα' β' hβ' δ hδ)
  have hε1 : 0 < min ε 1 := lt_min hε one_pos
  have hηπ₁ : -Real.pi < η := lt_of_le_of_lt (neg_le_neg hαπ) hηα
  have hηπ₂ : η < Real.pi := lt_of_lt_of_le hηβ hβπ
  refine ⟨C0 * Real.exp (|s.im| * |η|), -Real.log (min ε 1) + 1, fun T hT y hy => ?_⟩
  set z := exp (-(↑T + y * I))
  have hzn := norm_exp_neg_ofReal_add_I T y
  have harg := arg_exp_neg_ofReal_add_I (u := T)
    (mem_Ioc_neg_of_mem_Ι_zero hηπ₁ hηπ₂ hy)
  obtain ⟨hlo, hhi⟩ := hbnd (-y) (neg_mem_Icc_zero_of_mem_uIcc (uIoc_subset_uIcc hy))
  have hzu : ‖z‖ < ε := by
    rw [hzn]
    refine lt_of_lt_of_le ?_ (min_le_left ε 1)
    rw [← Real.exp_log hε1, Real.exp_lt_exp]
    linarith [hT]
  have hFle := hball z (exp_ne_zero _) hzu (harg.symm ▸ hlo) (harg.symm ▸ hhi)
  have hpow : ‖z‖ ^ (-a - δ) = Real.exp ((a + δ) * T) := by
    rw [hzn, exp_neg_rpow]; congr 1; ring
  have hExp : ‖exp (-s * (↑T + y * I))‖ ≤
      Real.exp (-s.re * T + |s.im| * |η|) := by
    rw [norm_exp_neg_mul_add_I, Real.exp_le_exp]
    have hyabs := abs_le_abs_of_mem_Ι_zero hy
    have hτ : s.im * y ≤ |s.im| * |η| :=
      calc s.im * y ≤ |s.im| * |y| := le_trans (le_abs_self _) (le_of_eq (abs_mul _ _))
        _ ≤ |s.im| * |η| := mul_le_mul_of_nonneg_left hyabs (abs_nonneg _)
    linarith
  calc ‖exp (-s * (↑T + y * I)) * F z‖
      = ‖exp (-s * (↑T + y * I))‖ * ‖F z‖ := norm_mul _ _
    _ ≤ Real.exp (-s.re * T + |s.im| * |η|) * (C0 * ‖z‖ ^ (-a - δ)) :=
        mul_le_mul hExp hFle (norm_nonneg _) (Real.exp_nonneg _)
    _ = C0 * Real.exp (|s.im| * |η|) * Real.exp (-(s.re - a - δ) * T) := by
        rw [hpow]; exact mul_exp_linear (by ring)

/-- Pointwise bound on the vertical side that approaches infinity. GAPS entry 6.3. -/
theorem exists_norm_le_vertical_far {F : ℂ → ℂ} {b α β η δ : ℝ} {s : ℂ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hηα : -α < η) (hηβ : η < β) (hδ : 0 < δ)
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}]
        fun z => ‖z‖ ^ (-b + δ)) :
    ∃ C, ∃ T0 : ℝ, ∀ T ≥ T0, ∀ y ∈ Ι (0 : ℝ) (-η),
      ‖exp (-s * (↑(-T) + y * I)) * F (exp (-(↑(-T) + y * I)))‖ ≤
        C * Real.exp (-(b - δ - s.re) * T) := by
  obtain ⟨α', β', hα', hβ', hbnd⟩ := exists_argBounds_Icc_zero hα hβ hηα hηβ
  obtain ⟨C0, _, R, hball⟩ :=
    exists_forall_norm_le_of_isBigO_argSector_cobounded (hinf α' hα' β' hβ' δ hδ)
  have hR1 : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hηπ₁ : -Real.pi < η := lt_of_le_of_lt (neg_le_neg hαπ) hηα
  have hηπ₂ : η < Real.pi := lt_of_lt_of_le hηβ hβπ
  refine ⟨C0 * Real.exp (|s.im| * |η|), Real.log (max R 1), fun T hT y hy => ?_⟩
  set z := exp (-(↑(-T) + y * I))
  have hzn := norm_exp_neg_ofReal_add_I (-T) y
  have hznT : ‖z‖ = Real.exp T := by rw [hzn]; congr 1; ring
  have harg := arg_exp_neg_ofReal_add_I (u := -T)
    (mem_Ioc_neg_of_mem_Ι_zero hηπ₁ hηπ₂ hy)
  obtain ⟨hlo, hhi⟩ := hbnd (-y) (neg_mem_Icc_zero_of_mem_uIcc (uIoc_subset_uIcc hy))
  have hge : max R 1 ≤ ‖z‖ := by
    rw [hznT, ← Real.exp_log hR1, Real.exp_le_exp]
    linarith [hT]
  have hFle := hball z (le_trans (le_max_left _ _) hge) (harg.symm ▸ hlo)
    (harg.symm ▸ hhi)
  have hpow : ‖z‖ ^ (-b + δ) = Real.exp ((-b + δ) * T) := by
    rw [hznT, ← Real.exp_mul]; congr 1; ring
  have hExp : ‖exp (-s * (↑(-T) + y * I))‖ ≤
      Real.exp (s.re * T + |s.im| * |η|) := by
    rw [norm_exp_neg_mul_add_I, Real.exp_le_exp]
    have hyabs := abs_le_abs_of_mem_Ι_zero hy
    have hτ : s.im * y ≤ |s.im| * |η| :=
      calc s.im * y ≤ |s.im| * |y| := le_trans (le_abs_self _) (le_of_eq (abs_mul _ _))
        _ ≤ |s.im| * |η| := mul_le_mul_of_nonneg_left hyabs (abs_nonneg _)
    linarith
  calc ‖exp (-s * (↑(-T) + y * I)) * F z‖
      = ‖exp (-s * (↑(-T) + y * I))‖ * ‖F z‖ := norm_mul _ _
    _ ≤ Real.exp (s.re * T + |s.im| * |η|) * (C0 * ‖z‖ ^ (-b + δ)) :=
        mul_le_mul hExp hFle (norm_nonneg _) (Real.exp_nonneg _)
    _ = C0 * Real.exp (|s.im| * |η|) * Real.exp (-(b - δ - s.re) * T) := by
        rw [hpow]; exact mul_exp_linear (by ring)

/-- The vertical side at real part `T` tends to `0` as `T → +∞`. GAPS entry 6.3. -/
theorem tendsto_vertical_nearZero {F : ℂ → ℂ} {a α β η δ : ℝ} {s : ℂ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hηα : -α < η) (hηβ : η < β) (hδ : 0 < δ) (hσ : a + δ < s.re)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ)) :
    Tendsto (fun T : ℝ => ∫ y in (0 : ℝ)..(-η),
      exp (-s * (↑T + y * I)) * F (exp (-(↑T + y * I)))) atTop (𝓝 0) := by
  obtain ⟨C, T0, hT⟩ :=
    exists_norm_le_vertical_nearZero (s := s) hα hαπ hβ hβπ hηα hηβ hδ h0
  have hc : 0 < s.re - a - δ := by linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hφ : Tendsto (fun T : ℝ => -((s.re - a - δ) * T)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp ((tendsto_const_mul_atTop_of_pos hc).mpr tendsto_id)
  have hupper : Tendsto (fun T : ℝ =>
      (|η| * C) * Real.exp (-((s.re - a - δ) * T))) atTop (𝓝 0) := by
    simpa [mul_zero, Function.comp_apply] using
      (Real.tendsto_exp_atBot.comp hφ).const_mul (|η| * C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop T0] with T hTge
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun y hy => hT T hTge y hy)
  calc ‖∫ y in (0 : ℝ)..(-η),
        exp (-s * (↑T + y * I)) * F (exp (-(↑T + y * I)))‖
      ≤ (C * Real.exp (-(s.re - a - δ) * T)) * |(-η) - 0| := hle
    _ = (|η| * C) * Real.exp (-((s.re - a - δ) * T)) := by
      rw [sub_zero, abs_neg, mul_comm, ← mul_assoc, ← neg_mul (s.re - a - δ) T]

/-- The vertical side at real part `-T` tends to `0` as `T → +∞`. GAPS entry 6.3. -/
theorem tendsto_vertical_far {F : ℂ → ℂ} {b α β η δ : ℝ} {s : ℂ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hηα : -α < η) (hηβ : η < β) (hδ : 0 < δ) (hσ : s.re < b - δ)
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}]
        fun z => ‖z‖ ^ (-b + δ)) :
    Tendsto (fun T : ℝ => ∫ y in (0 : ℝ)..(-η),
      exp (-s * (↑(-T) + y * I)) * F (exp (-(↑(-T) + y * I)))) atTop (𝓝 0) := by
  obtain ⟨C, T0, hT⟩ :=
    exists_norm_le_vertical_far (s := s) hα hαπ hβ hβπ hηα hηβ hδ hinf
  have hc : 0 < b - δ - s.re := by linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hφ : Tendsto (fun T : ℝ => -((b - δ - s.re) * T)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp ((tendsto_const_mul_atTop_of_pos hc).mpr tendsto_id)
  have hupper : Tendsto (fun T : ℝ =>
      (|η| * C) * Real.exp (-((b - δ - s.re) * T))) atTop (𝓝 0) := by
    simpa [mul_zero, Function.comp_apply] using
      (Real.tendsto_exp_atBot.comp hφ).const_mul (|η| * C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop T0] with T hTge
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun y hy => hT T hTge y hy)
  calc ‖∫ y in (0 : ℝ)..(-η),
        exp (-s * (↑(-T) + y * I)) * F (exp (-(↑(-T) + y * I)))‖
      ≤ (C * Real.exp (-(b - δ - s.re) * T)) * |(-η) - 0| := hle
    _ = (|η| * C) * Real.exp (-((b - δ - s.re) * T)) := by
      rw [sub_zero, abs_neg, mul_comm, ← mul_assoc, ← neg_mul (b - δ - s.re) T]

/-- The logarithmic Mellin integrand is holomorphic on the rectangle from the real axis to the
ray of argument `η`. GAPS entry 6.3. -/
theorem differentiableOn_mellinSector_integrand {F : ℂ → ℂ} {α β η T : ℝ} {s : ℂ}
    (hαπ : α ≤ Real.pi) (hβπ : β ≤ Real.pi) (hα : 0 < α) (hβ : 0 < β)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hηα : -α < η) (hηβ : η < β) :
    DifferentiableOn ℂ (fun w : ℂ => exp (-s * w) * F (exp (-w)))
      ([[-T, T]] ×ℂ [[0, -η]]) := by
  intro w hw
  rw [mem_reProdIm] at hw
  have hy : -w.im ∈ Icc (min 0 η) (max 0 η) := neg_mem_Icc_zero_of_mem_uIcc hw.2
  obtain ⟨α', β', hα', hβ', hbnd⟩ := exists_argBounds_Icc_zero hα hβ hηα hηβ
  obtain ⟨hlo, hhi⟩ := hbnd _ hy
  have hopen₁ : -α < -w.im := lt_of_lt_of_le (neg_lt_neg hα') hlo
  have hopen₂ : -w.im < β := lt_of_le_of_lt hhi hβ'
  have hIoc : -w.im ∈ Ioc (-Real.pi) Real.pi :=
    ⟨lt_of_le_of_lt (neg_le_neg hαπ) hopen₁, (lt_of_lt_of_le hopen₂ hβπ).le⟩
  have harg : arg (exp (-w)) = -w.im := by
    have hEq : -w = ↑(-w.re) + ↑(-w.im) * I := by apply Complex.ext <;> simp
    rw [hEq]
    exact arg_exp_ofReal_add_mul_I hIoc
  have hmem : exp (-w) ∈ {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β} :=
    ⟨exp_ne_zero _, harg.symm ▸ hopen₁, harg.symm ▸ hopen₂⟩
  have hFd := hF.differentiableAt ((isOpen_argSector hαπ hβπ).mem_nhds hmem)
  have hE : DifferentiableAt ℂ (fun w : ℂ => exp (-s * w)) w := by fun_prop
  have hN : DifferentiableAt ℂ (fun w : ℂ => exp (-w)) w := by fun_prop
  exact (hE.mul (hFd.comp w hN)).differentiableWithinAt

/-- Cauchy on the rectangle between the real axis and the ray of argument `η`. GAPS entry 6.3. -/
theorem integral_rect_mellinSector {F : ℂ → ℂ} {α β η T : ℝ} {s : ℂ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hηα : -α < η) (hηβ : η < β) :
    (∫ x in -T..T, exp (-s * ↑x) * F (exp (-↑x))) -
        (∫ x in -T..T, exp (-s * (↑x - η * I)) * F (exp (-(↑x - η * I)))) +
        I * (∫ y in (0 : ℝ)..(-η),
          exp (-s * (↑T + y * I)) * F (exp (-(↑T + y * I)))) -
        I * (∫ y in (0 : ℝ)..(-η),
          exp (-s * (↑(-T) + y * I)) * F (exp (-(↑(-T) + y * I)))) = 0 := by
  have hdiff := differentiableOn_mellinSector_integrand (T := T) (s := s) hαπ hβπ hα hβ hF
    hηα hηβ
  have H := integral_boundary_rect_eq_zero_of_differentiableOn
    (fun w => exp (-s * w) * F (exp (-w))) (-↑T) (↑T - η * I) (by simpa using hdiff)
  simpa [smul_eq_mul, sub_eq_add_neg] using H

/-- Rotating the Mellin ray inside the sector does not change the integral. GAPS entry 6.3. -/
theorem mellin_eq_integral_argRay {f : ℝ → ℂ} {F : ℂ → ℂ} {a b α β η δ : ℝ} {s : ℂ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hfF : ∀ x : ℝ, 0 < x → f x = F x)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ))
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}]
        fun z => ‖z‖ ^ (-b + δ))
    (hηα : -α < η) (hηβ : η < β) (hδ : 0 < δ) (hσa : a + δ < s.re) (hσb : s.re < b - δ) :
    mellin f s =
      ∫ (u : ℝ), exp (-s * (↑u - η * I)) * F (exp (-(↑u - η * I))) := by
  set Gre : ℝ → ℂ := fun u => exp (-s * ↑u) * F (exp (-↑u))
  set Gs : ℝ → ℂ := fun u => exp (-s * (↑u - η * I)) * F (exp (-(↑u - η * I)))
  set Gv : ℝ → ℝ → ℂ := fun T y => exp (-s * (↑T + y * I)) * F (exp (-(↑T + y * I)))
  have h0α : -α < (0 : ℝ) := neg_lt_zero.mpr hα
  have hGre : Integrable Gre := by
    simpa [Gre, sub_zero, zero_mul] using
      integrable_mellin_argRay (s := s) hα hαπ hβ hβπ hF h0α hβ hδ hσa hσb h0 hinf
  have hGs : Integrable Gs :=
    integrable_mellin_argRay hα hαπ hβ hβπ hF hηα hηβ hδ hσa hσb h0 hinf
  have hv0 := tendsto_vertical_nearZero (s := s) hα hαπ hβ hβπ hηα hηβ hδ hσa h0
  have hv1 := tendsto_vertical_far (s := s) hα hαπ hβ hβπ hηα hηβ hδ hσb hinf
  have hlimG := intervalIntegral_tendsto_integral hGre tendsto_neg_atTop_atBot tendsto_id
  have hlimS := intervalIntegral_tendsto_integral hGs tendsto_neg_atTop_atBot tendsto_id
  have hrect : ∀ T : ℝ, (∫ x in -T..T, Gre x) =
      (∫ x in -T..T, Gs x) - I * (∫ y in (0 : ℝ)..(-η), Gv T y) +
        I * (∫ y in (0 : ℝ)..(-η), Gv (-T) y) := by
    intro T
    have H := integral_rect_mellinSector (T := T) (s := s) hα hαπ hβ hβπ hF hηα hηβ
    set A : ℂ := ∫ x in -T..T, Gre x
    set B : ℂ := ∫ x in -T..T, Gs x
    set C : ℂ := ∫ y in (0 : ℝ)..(-η), Gv T y
    set D : ℂ := ∫ y in (0 : ℝ)..(-η), Gv (-T) y
    have hring : A - (B - I * C + I * D) = A - B + I * C - I * D := by ring
    rw [← sub_eq_zero, hring]
    simpa [A, B, C, D] using H
  have hnear : Tendsto (fun T : ℝ => ∫ y in (0 : ℝ)..(-η), Gv T y) atTop (𝓝 0) := by
    simpa [Gv] using hv0
  have hfar : Tendsto (fun T : ℝ => ∫ y in (0 : ℝ)..(-η), Gv (-T) y) atTop (𝓝 0) := by
    simpa [Gv] using hv1
  have hlim : Tendsto (fun T : ℝ => (∫ x in -T..T, Gs x) -
      I * (∫ y in (0 : ℝ)..(-η), Gv T y) + I * (∫ y in (0 : ℝ)..(-η), Gv (-T) y))
      atTop (𝓝 (∫ u, Gs u)) := by
    simpa [smul_eq_mul] using (hlimS.sub (hnear.const_smul I)).add (hfar.const_smul I)
  have hint : (∫ u, Gre u) = ∫ u, Gs u :=
    tendsto_nhds_unique hlimG ((tendsto_congr fun T => (hrect T).symm).mp hlim)
  rw [TauCeti.mellin_eq_integral_exp_smul]
  refine Eq.trans ?_ hint
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp [Gre, smul_eq_mul, hfF _ (Real.exp_pos _), ofReal_exp, ofReal_neg]

/-- Norm bound after rotating the Mellin ray. GAPS entry 6.3. -/
theorem norm_mellin_le_argRay {f : ℝ → ℂ} {F : ℂ → ℂ} {a b α β η : ℝ} {s : ℂ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hfF : ∀ x : ℝ, 0 < x → f x = F x)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ))
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}]
        fun z => ‖z‖ ^ (-b + δ))
    (hηα : -α < η) (hηβ : η < β) (hs : s.re ∈ Ioo a b) :
    ‖mellin f s‖ ≤ Real.exp (-s.im * η) *
      ∫ u, Real.exp (-s.re * u) * ‖F (exp (-↑u + η * I))‖ := by
  set δ := min (s.re - a) (b - s.re) / 2
  have hδ : 0 < δ := by
    have h1 := hs.1
    have h2 := hs.2
    positivity
  have hσa : a + δ < s.re := by
    have hle := min_le_left (s.re - a) (b - s.re)
    dsimp [δ]; nlinarith [hle, hs.1]
  have hσb : s.re < b - δ := by
    have hle := min_le_right (s.re - a) (b - s.re)
    dsimp [δ]; nlinarith [hle, hs.2]
  rw [mellin_eq_integral_argRay hα hαπ hβ hβπ hF hfF h0 hinf hηα hηβ hδ hσa hσb]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hInt := integrable_exp_mul_norm_argRay hα hαπ hβ hβπ hF hηα hηβ hδ hσa hσb h0 hinf
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (hInt.const_mul (Real.exp (-s.im * η))) ?_
  filter_upwards with u
  rw [norm_integrand_argRay]

/-- A uniform integrable majorant for `exp(-σ u) ‖F‖` on a compact abscissa interval.
GAPS entry 6.3. -/
theorem exists_integral_bound_argRay {F : ℂ → ℂ} {a b α β σ₁ σ₂ η : ℝ}
    (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ))
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}]
        fun z => ‖z‖ ^ (-b + δ))
    (hηα : -α < η) (hηβ : η < β) (hσ : Icc σ₁ σ₂ ⊆ Ioo a b) (hle : σ₁ ≤ σ₂) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ σ ∈ Icc σ₁ σ₂,
      Integrable (fun u : ℝ => Real.exp (-σ * u) * ‖F (exp (-↑u + η * I))‖) ∧
        (∫ u, Real.exp (-σ * u) * ‖F (exp (-↑u + η * I))‖) ≤ M := by
  set δ := min (σ₁ - a) (b - σ₂) / 2
  have hδ : 0 < δ := by
    have h1 : a < σ₁ := (hσ (left_mem_Icc.mpr hle)).1
    have h2 : σ₂ < b := (hσ (right_mem_Icc.mpr hle)).2
    positivity
  have hσa1 : a + δ < σ₁ := by
    have hmin := min_le_left (σ₁ - a) (b - σ₂)
    have h1 : a < σ₁ := (hσ (left_mem_Icc.mpr hle)).1
    dsimp [δ]; nlinarith [hmin, h1]
  have hσb2 : σ₂ < b - δ := by
    have hmin := min_le_right (σ₁ - a) (b - σ₂)
    have h2 : σ₂ < b := (hσ (right_mem_Icc.mpr hle)).2
    dsimp [δ]; nlinarith [hmin, h2]
  have hI1 := integrable_exp_mul_norm_argRay hα hαπ hβ hβπ hF hηα hηβ hδ hσa1
    (lt_of_le_of_lt hle hσb2) h0 hinf
  have hI2 := integrable_exp_mul_norm_argRay hα hαπ hβ hβπ hF hηα hηβ hδ
    (lt_of_lt_of_le hσa1 hle) hσb2 h0 hinf
  set φ1 : ℝ → ℝ := fun u => Real.exp (-σ₁ * u) * ‖F (exp (-↑u + η * I))‖
  set φ2 : ℝ → ℝ := fun u => Real.exp (-σ₂ * u) * ‖F (exp (-↑u + η * I))‖
  have hSum : Integrable (φ1 + φ2) := by simpa [φ1, φ2] using hI1.add hI2
  refine ⟨∫ u, (φ1 + φ2) u,
    integral_nonneg fun u => add_nonneg
      (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
      (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)), fun σ hσ' => ?_⟩
  have hInt := integrable_exp_mul_norm_argRay hα hαπ hβ hβπ hF hηα hηβ hδ
    (lt_of_lt_of_le hσa1 hσ'.1) (lt_of_le_of_lt hσ'.2 hσb2) h0 hinf
  refine ⟨hInt, integral_mono hInt hSum fun u => ?_⟩
  calc Real.exp (-σ * u) * ‖F (exp (-↑u + η * I))‖
      ≤ (Real.exp (-σ₁ * u) + Real.exp (-σ₂ * u)) * ‖F (exp (-↑u + η * I))‖ :=
        mul_le_mul_of_nonneg_right (exp_neg_mul_le_add hσ'.1 hσ'.2) (norm_nonneg _)
    _ = (φ1 + φ2) u := by simp [φ1, φ2, add_mul, Pi.add_apply]

/-- Sectorial decay (GAPS entry 6.3; synopsis 6.3), upper half: let `0 < α, β ≤ π`, let `F` be
holomorphic on the sector `-α < arg z < β` and equal to `f` on `(0, ∞)`, and suppose that on
every closed subsector and for every `δ > 0`, `F(z) = O(|z|^{-a-δ})` as `z → 0` and
`F(z) = O(|z|^{-b+δ})` as `z → ∞`. Then for `ε > 0` and `[σ₁, σ₂] ⊆ (a, b)`,
`𝓜f(σ + iτ) = O(e^{-(β-ε)τ})` as `τ → +∞`, uniformly in `σ ∈ [σ₁, σ₂]`. PK, Lemma 3.2 and
the examples following it, pp. 85–86. -/
theorem isBigO_mellin_of_differentiableOn_sector_atTop {f : ℝ → ℂ} {F : ℂ → ℂ}
    {a b α β σ₁ σ₂ ε : ℝ} (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hfF : ∀ x : ℝ, 0 < x → f x = F x)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ))
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-b + δ))
    (hσ : Icc σ₁ σ₂ ⊆ Ioo a b) (hε : 0 < ε) :
    (fun p : ℝ × ℝ => mellin f (p.1 + p.2 * I))
      =O[𝓟 (Icc σ₁ σ₂) ×ˢ atTop] fun p => Real.exp (-(β - ε) * p.2) := by
  by_cases hle : σ₁ ≤ σ₂
  · obtain ⟨θ, hθε, hθ0, hθβ, _⟩ := exists_angle_Ioo_of_pos hβ hβπ hε
    have hθα : -α < θ := (neg_lt_zero.mpr hα).trans hθ0
    obtain ⟨M, hM0, hM⟩ := exists_integral_bound_argRay hα hαπ hβ hβπ hF h0 hinf hθα hθβ
      hσ hle
    refine IsBigO.of_bound M ?_
    rw [eventually_prod_iff]
    refine ⟨fun σ => σ ∈ Icc σ₁ σ₂, eventually_principal.2 fun _ h => h,
      fun τ => 0 ≤ τ, eventually_ge_atTop 0, ?_⟩
    intro σ hσ' τ hτ
    obtain ⟨_, hleI⟩ := hM σ hσ'
    have hs : ((σ : ℂ) + τ * I).re ∈ Ioo a b := by simpa using hσ hσ'
    have hN := norm_mellin_le_argRay hα hαπ hβ hβπ hF hfF h0 hinf hθα hθβ hs
    have hre : ((σ : ℂ) + τ * I).re = σ := by simp
    have him : ((σ : ℂ) + τ * I).im = τ := by simp
    have hfac : Real.exp (-τ * θ) ≤ Real.exp (-(β - ε) * τ) := by
      rw [Real.exp_le_exp]; nlinarith
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc ‖mellin f (↑σ + ↑τ * I)‖
        ≤ Real.exp (-τ * θ) * ∫ u, Real.exp (-σ * u) * ‖F (exp (-↑u + θ * I))‖ := by
          simpa [hre, him] using hN
      _ ≤ Real.exp (-τ * θ) * M := mul_le_mul_of_nonneg_left hleI (Real.exp_nonneg _)
      _ ≤ M * Real.exp (-(β - ε) * τ) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hfac hM0
  · rw [Icc_eq_empty hle, principal_empty, bot_prod]
    exact isBigO_bot (fun p : ℝ × ℝ => mellin f (p.1 + p.2 * I))
      (fun p => Real.exp (-(β - ε) * p.2))

/-- Sectorial decay (GAPS entry 6.3; synopsis 6.3), lower half: under the hypotheses of
`isBigO_mellin_of_differentiableOn_sector_atTop`, `𝓜f(σ + iτ) = O(e^{(α-ε)τ})` as `τ → -∞`,
uniformly in `σ ∈ [σ₁, σ₂]`. PK, Lemma 3.2, pp. 85–86. -/
theorem isBigO_mellin_of_differentiableOn_sector_atBot {f : ℝ → ℂ} {F : ℂ → ℂ}
    {a b α β σ₁ σ₂ ε : ℝ} (hα : 0 < α) (hαπ : α ≤ Real.pi) (hβ : 0 < β) (hβπ : β ≤ Real.pi)
    (hF : DifferentiableOn ℂ F {z | z ≠ 0 ∧ -α < z.arg ∧ z.arg < β})
    (hfF : ∀ x : ℝ, 0 < x → f x = F x)
    (h0 : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[𝓝[≠] 0 ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-a - δ))
    (hinf : ∀ α' < α, ∀ β' < β, ∀ δ > 0,
      F =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | -α' ≤ z.arg ∧ z.arg ≤ β'}] fun z => ‖z‖ ^ (-b + δ))
    (hσ : Icc σ₁ σ₂ ⊆ Ioo a b) (hε : 0 < ε) :
    (fun p : ℝ × ℝ => mellin f (p.1 + p.2 * I))
      =O[𝓟 (Icc σ₁ σ₂) ×ˢ atBot] fun p => Real.exp ((α - ε) * p.2) := by
  by_cases hle : σ₁ ≤ σ₂
  · obtain ⟨θ, hθε, hθ0, hθα, _⟩ := exists_angle_Ioo_of_pos hα hαπ hε
    set η : ℝ := -θ
    have hηα : -α < η := by dsimp [η]; linarith
    have hηβ : η < β := by dsimp [η]; linarith
    obtain ⟨M, hM0, hM⟩ := exists_integral_bound_argRay hα hαπ hβ hβπ hF h0 hinf hηα hηβ
      hσ hle
    refine IsBigO.of_bound M ?_
    rw [eventually_prod_iff]
    refine ⟨fun σ => σ ∈ Icc σ₁ σ₂, eventually_principal.2 fun _ h => h,
      fun τ => τ ≤ 0, eventually_le_atBot 0, ?_⟩
    intro σ hσ' τ hτ
    obtain ⟨_, hleI⟩ := hM σ hσ'
    have hs : ((σ : ℂ) + τ * I).re ∈ Ioo a b := by simpa using hσ hσ'
    have hN := norm_mellin_le_argRay hα hαπ hβ hβπ hF hfF h0 hinf hηα hηβ hs
    have hre : ((σ : ℂ) + τ * I).re = σ := by simp
    have him : ((σ : ℂ) + τ * I).im = τ := by simp
    have hcoe : -τ * η = τ * θ := by dsimp [η]; ring
    have hfac : Real.exp (τ * θ) ≤ Real.exp ((α - ε) * τ) := by
      rw [Real.exp_le_exp]; nlinarith
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc ‖mellin f (↑σ + ↑τ * I)‖
        ≤ Real.exp (-τ * η) * ∫ u, Real.exp (-σ * u) * ‖F (exp (-↑u + η * I))‖ := by
          simpa [hre, him] using hN
      _ = Real.exp (τ * θ) * ∫ u, Real.exp (-σ * u) * ‖F (exp (-↑u + η * I))‖ := by
          rw [hcoe]
      _ ≤ Real.exp (τ * θ) * M := mul_le_mul_of_nonneg_left hleI (Real.exp_nonneg _)
      _ ≤ M * Real.exp ((α - ε) * τ) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hfac hM0
  · rw [Icc_eq_empty hle, principal_empty, bot_prod]
    exact isBigO_bot (fun p : ℝ × ℝ => mellin f (p.1 + p.2 * I))
      (fun p => Real.exp ((α - ε) * p.2))

end SFIT.Mellin
