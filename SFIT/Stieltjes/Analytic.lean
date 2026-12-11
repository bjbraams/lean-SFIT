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
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import DLMF.AlgebraicAnalytic.Transforms.MellinHilbertStieltjes

/-!
# Convergence, analyticity and representations of the Stieltjes transform

Synopsis items 9.1–9.4: convergence and holomorphy of `S_ρ` on the slit plane, the iterated
Laplace representation, the relations with the Hilbert and Mellin transforms, and uniqueness.

For `ρ = 1` and absolutely convergent integrals the holomorphy, the derivative formula and the
iterated Laplace representation are imported from lean-DLMF
(`DLMF.AlgebraicAnalytic.differentiableOn_stieltjesTransform`,
`DLMF.AlgebraicAnalytic.iteratedDeriv_stieltjesTransform`,
`DLMF.AlgebraicAnalytic.stieltjesTransform_eq_laplace_laplace`), through the bridge
`SFIT.Stieltjes.stieltjesTransform_one_eq_dlmf`.

## Main results

* Proved: `differentiableOn_stieltjesTransform_one`, `iteratedDeriv_stieltjesTransform_one`,
  `stieltjesTransform_one_eq_laplace_laplace`, `hasStieltjesTransformMeasure_dirac_zero`,
  `hasHilbertTransformAt_neg_of_integrableOn` (9.3(a), under absolute convergence).
* Admitted: the general-`ρ` statements of 9.1 and 9.2, the Plemelj and Mellin relations of 9.3,
  and the uniqueness theorems of 9.4.

Sources: Zayed, *Handbook of Function and Generalized Function Transformations*, Theorem 8.1,
p. 177, §8.3 and Theorem 8.3, p. 178, (8.4), pp. 180–181, Theorem 8.4, p. 181, §8.2.2 and
Theorem 8.2, p. 177, (8.10), p. 184; Debnath–Bhatta, *Integral Transforms and Their
Applications*, (9.7.1)–(9.7.2), p. 419, Example 9.7.2, pp. 420–421; King, *Hilbert Transforms*,
Vol. 1, (5.79)–(5.82), pp. 265–266, (5.105)–(5.106), p. 270.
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

/-! ### General `ρ > 0`, improper convergence (synopsis 9.1, 9.2) -/

/-- Synopsis 9.1: for `ρ > 0` and `f` locally integrable on `[0, ∞)`, if the improper integral
`S_ρ f(s₀)` converges at one point `s₀` of the slit plane, it converges at every point of the
slit plane. GAPS entry 9.1; Zayed, Theorem 8.1, p. 177. -/
theorem HasStieltjesTransform.exists_of_mem_slitPlane {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) {s₀ : ℂ} {L : ℂ}
    (h : HasStieltjesTransform ρ f s₀ L) (hs₀ : s₀ ∈ slitPlane) {s : ℂ}
    (hs : s ∈ slitPlane) : ∃ L', HasStieltjesTransform ρ f s L' := by
  sorry

/-- Synopsis 9.1: under the hypotheses of `HasStieltjesTransform.exists_of_mem_slitPlane`,
`S_ρ f` is holomorphic on the slit plane. GAPS entry 9.1; Zayed, Theorem 8.3, p. 178. -/
theorem differentiableOn_stieltjesTransform {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) {s₀ : ℂ} {L : ℂ}
    (h : HasStieltjesTransform ρ f s₀ L) (hs₀ : s₀ ∈ slitPlane) :
    DifferentiableOn ℂ (stieltjesTransform ρ f) slitPlane := by
  sorry

/-- Synopsis 9.1: under the hypotheses of `HasStieltjesTransform.exists_of_mem_slitPlane`,
`(dᵏ/dsᵏ) S_ρ f = (-1)ᵏ (ρ)ₖ S_{ρ+k} f` on the slit plane. GAPS entry 9.1; Zayed, (8.10),
p. 184. -/
theorem iteratedDeriv_stieltjesTransform {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) {s₀ : ℂ} {L : ℂ}
    (h : HasStieltjesTransform ρ f s₀ L) (hs₀ : s₀ ∈ slitPlane) (k : ℕ) {s : ℂ}
    (hs : s ∈ slitPlane) :
    iteratedDeriv k (stieltjesTransform ρ f) s =
      ((-1) ^ k * (ascPochhammer ℂ k).eval (ρ : ℂ)) * stieltjesTransform (ρ + k) f s := by
  sorry

/-- Synopsis 9.1: if `S_ρ f(s₀)` converges (improperly) at some `s₀` in the slit plane, then
`∫_0^t f = o(t^ρ)` as `t → ∞`. GAPS entry 9.1; Zayed, Theorem 8.1, p. 177. -/
theorem isLittleO_integral_of_hasStieltjesTransform {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) {s₀ : ℂ} {L : ℂ}
    (h : HasStieltjesTransform ρ f s₀ L) (hs₀ : s₀ ∈ slitPlane) :
    (fun t => ∫ u in (0 : ℝ)..t, f u) =o[atTop] fun t : ℝ => t ^ ρ := by
  sorry

/-- Synopsis 9.1 (converse): if `∫_0^t f = O(t^{ρ-δ})` as `t → ∞` for some `δ > 0`, then
`S_ρ f(s)` converges at every point of the slit plane. GAPS entry 9.1; Zayed, Theorem 8.1,
p. 177. -/
theorem exists_hasStieltjesTransform_of_isBigO {ρ : ℝ} (hρ : 0 < ρ) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0)) {δ : ℝ} (hδ : 0 < δ)
    (hO : (fun t => ∫ u in (0 : ℝ)..t, f u) =O[atTop] fun t : ℝ => t ^ (ρ - δ)) {s : ℂ}
    (hs : s ∈ slitPlane) : ∃ L, HasStieltjesTransform ρ f s L := by
  sorry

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
  sorry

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
theorem tendsto_stieltjesTransform_add_conj {f : ℝ → ℂ} (h0 : ∀ t < 0, f t = 0)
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
