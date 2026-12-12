/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Stieltjes.Basic
public import SFIT.Hilbert.Basic
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Relations with Hilbert and Mellin transforms and uniqueness

For a density supported in `[0, ∞)`, the Hilbert transform at a negative argument equals
`-1/π` times the Stieltjes transform at the opposite argument, under absolute convergence.
The boundary sum uses both sides of the negative axis. For complex densities the values
there need not be conjugate. Uniqueness concerns both densities and locally finite measures.

GAPS entries 9.3 and 9.4, Synopsis 9.3 and 9.4. King, *Hilbert Transforms*, Vol. 1,
(5.79)–(5.82), pp. 265–266, (5.105)–(5.106), p. 270. Zayed, §8.2.2, p. 177.
-/

public section

open MeasureTheory Filter Set Complex Asymptotics
open scoped Real Topology ENNReal NNReal Nat

namespace SFIT.Stieltjes
/-! ### Relations with the Hilbert and Mellin transforms (synopsis 9.3) -/
/-- Synopsis 9.3(a): if `f` vanishes on `(-∞, 0)`, `x > 0` and `∫_0^∞ |f(t)|/(x + t) dt < ∞`,
then the principal value `Hf(-x)` exists (the truncation is eventually inactive) and
`Hf(-x) = -π⁻¹ S f(x)`. The source assumes only convergence of `S f(x)`; with the Bochner
truncations of `SFIT.Hilbert.hilbertTruncated` absolute convergence is needed. GAPS entry 9.3;
King, *Hilbert Transforms*, Vol. 1, (5.79)–(5.82), pp. 265–266. -/
theorem hasHilbertTransformAt_neg_of_integrableOn {f : ℝ → ℂ} (h0 : ∀ t < 0, f t = 0) {x : ℝ}
    (hx : 0 < x) (hf : IntegrableOn (fun t : ℝ => f t / (x + t)) (Ioi 0)) :
    SFIT.Hilbert.HasHilbertTransformAt f (-(π : ℂ)⁻¹ * stieltjesTransform 1 f x) (-x) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hx] with ε ⟨hε, hεx⟩
  rw [SFIT.Hilbert.hilbertTruncated, stieltjesTransform_one_eq_dlmf hf,
    DLMF.AlgebraicAnalytic.stieltjesTransform_def,
    ← integral_indicator (SFIT.Hilbert.measurableSet_lt_abs_sub ε (-x))]
  have he : ∫ y, {y : ℝ | ε < |-x - y|}.indicator (fun y => (-x - y)⁻¹ • f y) y =
      -∫ t in Ioi (0 : ℝ), f t / (x + t) := by
    rw [← integral_neg, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume 0] with y hy
    rcases lt_or_gt_of_ne hy with hy | hy
    · simp [Set.indicator, h0 y hy, hy.not_gt]
    · have hS : ε < |-x - y| := by
        rw [abs_of_neg (by linarith)]; linarith
      have hxy : (x : ℂ) + y ≠ 0 := by
        rw [← ofReal_add]; exact ofReal_ne_zero.2 (by linarith)
      have hxy' : -(x : ℂ) - y ≠ 0 := by
        rw [← neg_add']; exact neg_ne_zero.2 hxy
      rw [Set.indicator_of_mem (show y ∈ {y : ℝ | ε < |-x - y|} from hS),
        Set.indicator_of_mem (show y ∈ Ioi (0 : ℝ) from hy), Complex.real_smul]
      push_cast
      field_simp
      ring
  rw [he, Complex.real_smul]
  push_cast
  ring
/-- Synopsis 9.3(b) (Plemelj on the half-line): if `f` vanishes on `(-∞, 0)`,
`∫_0^∞ |f(t)|/(1 + t) dt < ∞`, `x > 0`, `f` is continuous at `x` and `Hf(x)` exists, then
`S f(-x + iε) + S f(-x - iε) → -2π Hf(x)` as `ε → 0+`; that is,
`Hf(x) = -(2π)⁻¹ (S f(x e^{iπ}) + S f(x e^{-iπ}))`. GAPS entry 9.3; King, *Hilbert Transforms*,
Vol. 1, (5.105)–(5.106), p. 270. -/
theorem tendsto_stieltjesTransform_boundary_sum {f : ℝ → ℂ} (h0 : ∀ t < 0, f t = 0)
    (hconv : IntegrableOn (fun t : ℝ => f t / (1 + t)) (Ioi 0)) {x : ℝ} (hx : 0 < x)
    (hc : ContinuousAt f x) {L : ℂ} (hL : SFIT.Hilbert.HasHilbertTransformAt f L x) :
    Tendsto (fun ε : ℝ => stieltjesTransform 1 f (-x + ε * I) +
      stieltjesTransform 1 f (-x - ε * I)) (𝓝[>] 0) (𝓝 (-(2 * π) * L)) := by
  sorry
/-- Synopsis 9.3(c): for `0 < Re s < 1` and absolutely convergent integrals,
`𝓜[S f](s) = (π/sin πs) 𝓜f(s)`. GAPS entry 9.3; Debnath–Bhatta, Example 9.7.2, pp. 420–421. -/
theorem mellin_stieltjesTransform {f : ℝ → ℂ} {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1)
    (habs : Integrable (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (s - 1) * (f p.2 / (p.1 + p.2)))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))) :
    mellin (fun x => stieltjesTransform 1 f x) s = π / Complex.sin (π * s) * mellin f s := by
  sorry
/-- Synopsis 9.3(c): for `f` continuously differentiable with compact support in `(0, ∞)` and
`0 < Re s < 1`, `𝓜[Hf|_{(0,∞)}](s) = -cot(πs) 𝓜f(s)`. GAPS entry 9.3; King, *Hilbert
Transforms*, Vol. 1, (5.105)–(5.106), p. 270. -/
theorem mellin_hilbertTransform {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ Ioi 0) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    mellin (fun x => SFIT.Hilbert.hilbertTransform f x) s =
      -Complex.cot (π * s) * mellin f s := by
  sorry
/-! ### Uniqueness (synopsis 9.4) -/
/-- Synopsis 9.4(a): if `ρ > 0` and `(1 + t)^{-ρ} f`, `(1 + t)^{-ρ} g` are integrable on
`(0, ∞)`, and `S_ρ f = S_ρ g` on `(0, ∞)`, then `f = g` almost everywhere on `(0, ∞)`. GAPS
entry 9.4; Zayed, §8.2.2, p. 177. -/
theorem ae_eq_of_stieltjesTransform_eq {ρ : ℝ} (hρ : 0 < ρ) {f g : ℝ → ℂ}
    (hf : IntegrableOn (fun t : ℝ => (((1 + t) ^ (-ρ) : ℝ) : ℂ) * f t) (Ioi 0))
    (hg : IntegrableOn (fun t : ℝ => (((1 + t) ^ (-ρ) : ℝ) : ℂ) * g t) (Ioi 0))
    (h : ∀ x : ℝ, 0 < x → stieltjesTransform ρ f x = stieltjesTransform ρ g x) :
    f =ᵐ[volume.restrict (Ioi 0)] g := by
  sorry
/-- Synopsis 9.4(b) (Lerch-type uniqueness): for locally finite measures `μ₁, μ₂` on `[0, ∞)`
whose Stieltjes transforms converge for `s > 0` and agree on an arithmetic progression
`s₀ + n l`, `s₀, l > 0`, the measures agree. (For the normalized functions `α` of the source,
`α = μ[0, ·]` is then determined pointwise.) GAPS entry 9.4; Zayed, Theorem 8.2, p. 177. -/
theorem measure_eq_of_stieltjesTransformMeasure_eq {μ₁ μ₂ : Measure ℝ}
    [IsLocallyFiniteMeasure μ₁] [IsLocallyFiniteMeasure μ₂] (h₁ : μ₁ (Iio 0) = 0)
    (h₂ : μ₂ (Iio 0) = 0)
    (hc₁ : ∀ s : ℝ, 0 < s → ∃ L, HasStieltjesTransformMeasure 1 μ₁ s L)
    (hc₂ : ∀ s : ℝ, 0 < s → ∃ L, HasStieltjesTransformMeasure 1 μ₂ s L) {s₀ l : ℝ}
    (hs₀ : 0 < s₀) (hl : 0 < l)
    (h : ∀ n : ℕ, stieltjesTransformMeasure 1 μ₁ (s₀ + n * l) =
      stieltjesTransformMeasure 1 μ₂ (s₀ + n * l)) :
    μ₁ = μ₂ := by
  sorry
end SFIT.Stieltjes
