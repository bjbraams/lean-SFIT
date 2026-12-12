/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Stieltjes.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.EReal.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
import DLMF.AlgebraicAnalytic.Transforms.MellinHilbertStieltjes

/-!
# Inversion, Abelian and Tauberian theorems, and asymptotics of the Stieltjes transform

Synopsis items 9.5, 9.6, 9.8 and 9.9.

## Main results

* Proved: `tendsto_stieltjesTransform_jump_of_integrableOn` (the jump inversion formula of 9.5
  under absolute convergence, from lean-DLMF's
  `DLMF.AlgebraicAnalytic.tendsto_stieltjesTransform_jump`) and
  `eNorm_stieltjesTransform_sub_sum_le` (synopsis 9.9(a)).
* Admitted: the jump formula under improper convergence, Widder's real inversion formula,
  the Abelian and Tauberian theorems, and the asymptotic expansion 9.9(b).

Sources: Zayed, *Handbook of Function and Generalized Function Transformations*, §8.4,
(8.13)–(8.16), pp. 186–188, §8.5, Theorems 8.7–8.9, pp. 189–191, §8.6, (8.27)–(8.31),
pp. 192–194; Widder, *The Laplace Transform*, Chapter VIII, Theorems 7a, 21 and 23.

GAPS 9.5, 9.6, 9.8 and 9.9.
-/

public section

open MeasureTheory Filter Set Complex
open scoped ENNReal Real Topology Nat

namespace SFIT.Stieltjes

/-! ### Synopsis 9.5: inversion by the jump across the cut -/

/-- Synopsis 9.5 under absolute convergence: if `f` is locally integrable on `[0, ∞)`,
`∫_0^∞ |f(t)|/(1 + t) dt < ∞`, `x > 0` and `f(x ± 0)` exist, then
`(S f(-x - iε) - S f(-x + iε))/(2πi) → (f(x + 0) + f(x - 0))/2` as `ε → 0+`. GAPS entry 9.5;
Zayed, (8.13), p. 186. -/
theorem tendsto_stieltjesTransform_jump_of_integrableOn {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn f (Ici 0))
    (hconv : IntegrableOn (fun t : ℝ => f t / (1 + t)) (Ioi 0)) {x : ℝ} (hx : 0 < x)
    {fp fm : ℂ} (hp : Tendsto f (𝓝[>] x) (𝓝 fp)) (hm : Tendsto f (𝓝[<] x) (𝓝 fm)) :
    Tendsto (fun ε : ℝ => (stieltjesTransform 1 f (-x - ε * I) -
        stieltjesTransform 1 f (-x + ε * I)) / (2 * π * I)) (𝓝[>] 0)
      (𝓝 ((fp + fm) / 2)) := by
  have hconv' : IntegrableOn (fun t : ℝ => f t / ((1 : ℝ) + t)) (Ioi 0) := by
    simpa only [ofReal_one] using hconv
  refine (DLMF.AlgebraicAnalytic.tendsto_stieltjesTransform_jump hf hconv hx hp hm).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hm : (-x - ε * I : ℂ) ∈ slitPlane := Or.inr (by simp [hε.ne'])
  have hp : (-x + ε * I : ℂ) ∈ slitPlane := Or.inr (by simp [hε.ne'])
  rw [stieltjesTransform_one_eq_dlmf (integrableOn_div_add_of_mem_slitPlane one_pos hconv' hm),
    stieltjesTransform_one_eq_dlmf (integrableOn_div_add_of_mem_slitPlane one_pos hconv' hp)]

/-- Synopsis 9.5: if `f` is locally integrable on `[0, ∞)`, the improper integral `S f(x)`
converges for every `x > 0`, and `f(x ± 0)` exist at `x > 0`, then
`(S f(-x - iε) - S f(-x + iε))/(2πi) → (f(x + 0) + f(x - 0))/2` as `ε → 0+`. GAPS entry 9.5;
Zayed, (8.13), p. 186; Widder, Chapter VIII, Theorem 7a. -/
theorem tendsto_stieltjesTransform_jump {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ici 0))
    (hS : ∀ x : ℝ, 0 < x → ∃ L, HasStieltjesTransform 1 f x L) {x : ℝ} (hx : 0 < x)
    {fp fm : ℂ} (hp : Tendsto f (𝓝[>] x) (𝓝 fp)) (hm : Tendsto f (𝓝[<] x) (𝓝 fm)) :
    Tendsto (fun ε : ℝ => (stieltjesTransform 1 f (-x - ε * I) -
        stieltjesTransform 1 f (-x + ε * I)) / (2 * π * I)) (𝓝[>] 0)
      (𝓝 ((fp + fm) / 2)) := by
  sorry

/-! ### Synopsis 9.6: Widder's real inversion formula -/

/-- Synopsis 9.6 (Widder's operator as an integral): if `f` is locally integrable on `[0, ∞)`
and `S f(x)` converges for every `x > 0`, then for `k ≥ 2` and `t > 0`,
`(-1)^{k-1} t^{k-1}/(k!(k-2)!) (d/dt)^{2k-1}[t^k S f(t)]
  = (2k-1)! t^{k-1}/(k!(k-2)!) ∫_0^∞ u^k f(u)/(t + u)^{2k} du`. GAPS entry 9.6; Zayed, (8.16),
p. 188. -/
theorem widderOperator_eq_integral {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ici 0))
    (hS : ∀ x : ℝ, 0 < x → ∃ L, HasStieltjesTransform 1 f x L) {k : ℕ} (hk : 2 ≤ k) {t : ℝ}
    (ht : 0 < t) :
    (-1) ^ (k - 1) * (t : ℂ) ^ (k - 1) / (k ! * (k - 2)! : ℂ) *
        iteratedDeriv (2 * k - 1) (fun u : ℝ => (u : ℂ) ^ k * stieltjesTransform 1 f u) t =
      ((2 * k - 1)! : ℂ) * (t : ℂ) ^ (k - 1) / (k ! * (k - 2)! : ℂ) *
        ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ k * f u / ((t + u : ℂ) ^ (2 * k)) := by
  sorry

/-- Synopsis 9.6 (Widder's real inversion formula): under the hypotheses of
`widderOperator_eq_integral`, at every Lebesgue point `t > 0` of `f`,
`(-1)^{k-1} t^{k-1}/(k!(k-2)!) (d/dt)^{2k-1}[t^k S f(t)] → f(t)` as `k → ∞`. GAPS entry 9.6;
Zayed, (8.15), p. 187; Widder, Chapter VIII, Theorem 23. -/
theorem tendsto_widderOperator {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ici 0))
    (hS : ∀ x : ℝ, 0 < x → ∃ L, HasStieltjesTransform 1 f x L) {t : ℝ} (ht : 0 < t)
    (hleb : Tendsto (fun r => ⨍ u in Metric.ball t r, ‖f u - f t‖) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun k : ℕ => (-1) ^ (k - 1) * (t : ℂ) ^ (k - 1) / (k ! * (k - 2)! : ℂ) *
        iteratedDeriv (2 * k - 1) (fun u : ℝ => (u : ℂ) ^ k * stieltjesTransform 1 f u) t)
      atTop (𝓝 (f t)) := by
  sorry

/-! ### Synopsis 9.8: Abelian and Tauberian theorems -/

/-- The Abelian constant `c = Γ(ρ)/(Γ(γ) Γ(ρ - γ + 1))` of synopsis 9.8. GAPS 9.8. -/
@[expose]
noncomputable def abelianConstant (ρ γ : ℝ) : ℝ :=
  Real.Gamma ρ / (Real.Gamma γ * Real.Gamma (ρ - γ + 1))

/-- The defining formula of `abelianConstant`. GAPS 9.8, Synopsis 9.8. -/
theorem abelianConstant_def (ρ γ : ℝ) :
    abelianConstant ρ γ = Real.Gamma ρ / (Real.Gamma γ * Real.Gamma (ρ - γ + 1)) :=
  rfl

/-- Synopsis 9.8 (Abelian theorem at infinity): for a locally finite measure `μ` on `[0, ∞)`
(`α(t) = μ[0, t]`), `0 < γ ≤ ρ`, convergent `S_ρ μ(s)` for `s > 0`, and every `A`,
`limsup_{s→∞} |s^γ S_ρ μ(s) - A| ≤ limsup_{t→∞} |α(t)/(c t^{ρ-γ}) - A|`, `EReal`-valued (so that
unbounded right sides are `⊤`, not junk). GAPS entry 9.8; Zayed, Theorem 8.7, p. 189. -/
theorem limsup_abs_rpow_mul_stieltjes_sub_le_atTop {ρ γ : ℝ} (hγ : 0 < γ) (hγρ : γ ≤ ρ)
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] (hμ : μ (Iio 0) = 0)
    (hconv : ∀ s : ℝ, 0 < s → ∃ L, HasStieltjesTransformMeasure ρ μ s L) (A : ℝ) :
    limsup (fun s : ℝ => ((‖(s : ℂ) ^ (γ : ℂ) * stieltjesTransformMeasure ρ μ s - A‖ : ℝ) :
        EReal)) atTop ≤
      limsup (fun t : ℝ => ((|μ.real (Icc 0 t) / (abelianConstant ρ γ * t ^ (ρ - γ)) - A| : ℝ) :
        EReal)) atTop := by
  sorry

/-- Synopsis 9.8 (Abelian theorem at `0+`): as `limsup_abs_rpow_mul_stieltjes_sub_le_atTop`,
with `s → 0+` and `t → 0+`. GAPS entry 9.8; Zayed, Theorem 8.7, p. 189. -/
theorem limsup_abs_rpow_mul_stieltjes_sub_le_nhdsGT {ρ γ : ℝ} (hγ : 0 < γ) (hγρ : γ ≤ ρ)
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] (hμ : μ (Iio 0) = 0)
    (hconv : ∀ s : ℝ, 0 < s → ∃ L, HasStieltjesTransformMeasure ρ μ s L) (A : ℝ) :
    limsup (fun s : ℝ => ((‖(s : ℂ) ^ (γ : ℂ) * stieltjesTransformMeasure ρ μ s - A‖ : ℝ) :
        EReal)) (𝓝[>] 0) ≤
      limsup (fun t : ℝ => ((|μ.real (Icc 0 t) / (abelianConstant ρ γ * t ^ (ρ - γ)) - A| : ℝ) :
        EReal)) (𝓝[>] 0) := by
  sorry

/-- Synopsis 9.8 (derivatives at `0+`): under convergence of `S_ρ μ(s)` for `s > 0`,
`s^{ρ+n} (dⁿ/dsⁿ) S_ρ μ(s) → (-1)ⁿ (ρ)ₙ μ{0}` as `s → 0+` (here `α(0+) = μ{0}`, the atom at
`0`). GAPS entry 9.8; Zayed, Theorem 8.8, p. 190. -/
theorem tendsto_rpow_mul_iteratedDeriv_stieltjesTransformMeasure {ρ : ℝ} (hρ : 0 < ρ)
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] (hμ : μ (Iio 0) = 0)
    (hconv : ∀ s : ℝ, 0 < s → ∃ L, HasStieltjesTransformMeasure ρ μ s L) (n : ℕ) :
    Tendsto (fun s : ℝ => (s : ℂ) ^ ((ρ : ℂ) + n) *
        iteratedDeriv n (fun z : ℂ => stieltjesTransformMeasure ρ μ z) s) (𝓝[>] 0)
      (𝓝 ((-1) ^ n * (ascPochhammer ℂ n).eval (ρ : ℂ) * μ.real {0})) := by
  sorry

/-- Synopsis 9.8 (Tauberian theorem): if `f ∈ L¹_loc(0, ∞)` is real, `S f(s)` converges for
`s > 0`, `f(t) > -K/t` for `t > 0`, and `s S f(s) → A` as `s → ∞`, then the improper integral
`∫_0^∞ f` converges to `A`. GAPS entry 9.8; Zayed, Theorem 8.9, p. 191; Widder, Chapter VIII,
Theorem 21. -/
theorem tendsto_integral_of_stieltjes_tauberian {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Ici 0))
    (hS : ∀ s : ℝ, 0 < s → ∃ L, HasStieltjesTransform 1 (fun t => (f t : ℂ)) s L) {K : ℝ}
    (hK : ∀ t : ℝ, 0 < t → -K / t < f t) {A : ℝ}
    (hA : Tendsto (fun s : ℝ => s * (stieltjesTransform 1 (fun t => (f t : ℂ)) s).re) atTop
      (𝓝 A)) :
    Tendsto (fun R => ∫ t in (0 : ℝ)..R, f t) atTop (𝓝 A) := by
  sorry

/-! ### Synopsis 9.9: asymptotic expansions at infinity -/

open intervalIntegral

/-- GAPS 9.9, Synopsis 9.9. Geometric expansion of `1 / (x + t)`. -/
theorem one_div_add_eq_sum_range {x t : ℝ} (hx : x ≠ 0) (hxt : x + t ≠ 0) (n : ℕ) :
    1 / (x + t) =
      ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ k / x ^ (k + 1) +
        (-1) ^ n * t ^ n / (x ^ n * (x + t)) := by
  induction n with
  | zero => simp [pow_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, add_assoc]
    congr 1
    have hxn : x ^ n ≠ 0 := pow_ne_zero n hx
    have hxn1 : x ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hx
    have hden : x ^ (n + 1) * (x + t) ≠ 0 := mul_ne_zero hxn1 hxt
    have hA : (-1 : ℝ) ^ n * t ^ n / (x ^ n * (x + t)) * (x ^ (n + 1) * (x + t)) =
        (-1 : ℝ) ^ n * t ^ n * x := by
      have hD : x ^ (n + 1) * (x + t) = x ^ n * (x + t) * x := by ring
      rw [hD, ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hxn hxt)]
    have hB : (-1 : ℝ) ^ n * t ^ n / x ^ (n + 1) * (x ^ (n + 1) * (x + t)) =
        (-1 : ℝ) ^ n * t ^ n * (x + t) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hxn1]
    have hC : (-1 : ℝ) ^ (n + 1) * t ^ (n + 1) / (x ^ (n + 1) * (x + t)) *
          (x ^ (n + 1) * (x + t)) =
        (-1 : ℝ) ^ (n + 1) * t ^ (n + 1) := by
      rw [div_mul_cancel₀ _ hden]
    refine mul_right_cancel₀ hden ?_
    rw [add_mul, hA, hB, hC]
    ring

/-- GAPS entry 9.9. Complex form of the geometric expansion, with the cpow of synopsis 9.9(a). -/
theorem inv_ofReal_add_eq_sum_range {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) (n : ℕ) :
    ((x : ℂ) + t)⁻¹ =
      ∑ k ∈ Finset.range n, (-1 : ℂ) ^ k * (t : ℂ) ^ k * (x : ℂ) ^ (-(k : ℂ) - 1) +
        (-1 : ℂ) ^ n * (t : ℂ) ^ n / ((x : ℂ) ^ n * ((x : ℂ) + t)) := by
  have hxt : x + t ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg hx ht)
  have h := congrArg ofReal (one_div_add_eq_sum_range hx.ne' hxt n)
  rw [ofReal_div, ofReal_one, one_div, ofReal_add, ofReal_add, ofReal_sum] at h
  refine h.trans ?_
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hexp : (-(k : ℂ) - 1) = -((k + 1 : ℕ) : ℂ) := by
      rw [Nat.cast_add, Nat.cast_one, neg_add, sub_eq_add_neg]
    have hden : (x : ℂ) ^ (-(k : ℂ) - 1) = ((x : ℂ) ^ (k + 1))⁻¹ := by
      rw [hexp, cpow_neg, cpow_natCast]
    rw [hden]
    push_cast
    rfl
  · simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one, Complex.ofReal_add]

/-- GAPS 9.9, Synopsis 9.9. `t ↦ t^k f(t)` is interval integrable on `[0, R]` for `R ≥ 0`. -/
theorem intervalIntegrable_pow_mul {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ici 0)) (k : ℕ)
    {R : ℝ} (hR : 0 ≤ R) :
    IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ k * f t) volume 0 R := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hR eNorm_ne_top]
  refine IntegrableOn.continuousOn_mul ?_ ?_ isCompact_Icc
  · exact (Complex.continuous_ofReal.pow k).continuousOn
  · exact hf.integrableOn_compact_subset (fun _ ht => ht.1) isCompact_Icc

/-- GAPS entry 9.9. On `[0, R]`, integrating from a lower cut `s` agrees with the complement of
the upper-endpoint indicator, up to the null set `{s}`. Synopsis 9.9. -/
theorem intervalIntegral_indicator_ge {u' : ℝ → ℂ} {R s : ℝ}
    (hu' : IntervalIntegrable u' volume 0 R) (hR : 0 ≤ R) (hs : s ∈ Icc 0 R) :
    ∫ t in (0 : ℝ)..R, (if s ≤ t then u' t else 0) = ∫ t in s..R, u' t := by
  have h0s : IntervalIntegrable u' volume 0 s :=
    hu'.mono_set <| by rw [uIcc_of_le hs.1, uIcc_of_le hR]; exact Icc_subset_Icc_right hs.2
  have hsR : IntervalIntegrable u' volume s R :=
    hu'.mono_set <| by rw [uIcc_of_le hs.2, uIcc_of_le hR]; exact Icc_subset_Icc_left hs.1
  have hint : IntervalIntegrable (fun t => if t ≤ s then u' t else 0) volume 0 R := by
    have hleft : IntervalIntegrable (fun t => if t ≤ s then u' t else 0) volume 0 s := by
      refine h0s.congr ?_
      intro t ht
      rw [uIoc_of_le hs.1, mem_Ioc] at ht
      simp [ht.2]
    have hright : IntervalIntegrable (fun t => if t ≤ s then u' t else 0) volume s R := by
      refine (intervalIntegrable_const (c := (0 : ℂ))).congr ?_
      intro t ht
      rw [uIoc_of_le hs.2, mem_Ioc] at ht
      simp [not_le.mpr ht.1]
    exact hleft.trans hright
  have hne : ∀ᵐ t ∂volume, t ≠ s := by
    rw [ae_iff]
    have hsing : {t : ℝ | ¬ t ≠ s} = {s} := by
      ext t
      simp
    rw [hsing]
    exact measure_singleton s
  have heq : ∫ t in (0 : ℝ)..R, (if s ≤ t then u' t else 0) =
      ∫ t in (0 : ℝ)..R, (if t ≤ s then 0 else u' t) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hne] with t ht _
    rcases lt_trichotomy t s with hlt | heq | hgt
    · simp [not_le_of_gt hlt, le_of_lt hlt]
    · exact absurd heq ht
    · simp [not_le_of_gt hgt, le_of_lt hgt]
  have hdiff : ∫ t in (0 : ℝ)..R, (if t ≤ s then 0 else u' t) =
      ∫ t in (0 : ℝ)..R, u' t - (if t ≤ s then u' t else 0) := by
    apply integral_congr
    intro t _
    by_cases hts : t ≤ s <;> simp [hts]
  have hind : ∫ t in (0 : ℝ)..R, (if t ≤ s then u' t else 0) = ∫ t in (0 : ℝ)..s, u' t := by
    rw [← intervalIntegral.integral_indicator (f := u') hs]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp [Set.indicator]
  rw [heq, hdiff, integral_sub hu' hint, hind, ← integral_add_adjacent_intervals h0s hsR,
    add_sub_cancel_left]

/-- GAPS 9.9, Synopsis 9.9. The product kernel on the triangle `0 ≤ s ≤ t ≤ R` is integrable. -/
theorem integrableOn_triangle_mul {g u' : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hg : IntervalIntegrable g volume 0 R) (hu' : IntervalIntegrable u' volume 0 R) :
    IntegrableOn (fun p : ℝ × ℝ => if p.2 ≤ p.1 then u' p.1 * g p.2 else 0)
      (uIoc 0 R ×ˢ uIoc 0 R) := by
  rw [uIoc_of_le hR]
  have huI : IntegrableOn u' (Ioc (0 : ℝ) R) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).1 hu'
  have hgI : IntegrableOn g (Ioc (0 : ℝ) R) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).1 hg
  have hmul : IntegrableOn (fun p : ℝ × ℝ => u' p.1 * g p.2) (Ioc (0 : ℝ) R ×ˢ Ioc 0 R) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact huI.integrable.mul_prod hgI.integrable
  have hs : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    measurableSet_le measurable_snd measurable_fst
  refine Integrable.mono' hmul.integrable.norm
    ((hmul.aestronglyMeasurable.indicator hs).congr ?_) ?_
  · filter_upwards with p
    by_cases hp : p.2 ≤ p.1 <;> simp [Set.indicator, hp]
  · filter_upwards with p
    by_cases hp : p.2 ≤ p.1
    · simp [hp]
    · rw [ite_eq_right hp, norm_zero]
      exact norm_nonneg _

/-- GAPS entry 9.9. Integration by parts for an indefinite integral against a `C¹` weight, by
changing order on the triangle `0 ≤ s ≤ t ≤ R`. Synopsis 9.9. -/
theorem intervalIntegral_mul_primitive_eq {g u u' : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hg : IntervalIntegrable g volume 0 R) (hu' : IntervalIntegrable u' volume 0 R)
    (hug : IntervalIntegrable (fun s => u s * g s) volume 0 R)
    (hftc : ∀ s ∈ Icc (0 : ℝ) R, ∫ t in s..R, u' t = u R - u s) :
    ∫ t in (0 : ℝ)..R, u' t * (∫ s in (0 : ℝ)..t, g s) =
      u R * (∫ s in (0 : ℝ)..R, g s) - ∫ s in (0 : ℝ)..R, u s * g s := by
  let F : ℝ → ℝ → ℂ := fun t s => if s ≤ t then u' t * g s else 0
  have hrepr : ∫ t in (0 : ℝ)..R, u' t * (∫ s in (0 : ℝ)..t, g s) =
      ∫ t in (0 : ℝ)..R, ∫ s in (0 : ℝ)..R, F t s := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hR] at ht
    rw [← integral_indicator (f := g) ht, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    by_cases hs : s ≤ t <;> simp [F, hs, mul_zero]
  have hintF : IntegrableOn (Function.uncurry F) (uIoc 0 R ×ˢ uIoc 0 R) := by
    refine (integrableOn_triangle_mul hR hg hu').congr_fun_ae ?_
    filter_upwards with p
    simp [F, Function.uncurry]
  rw [hrepr, intervalIntegral_intervalIntegral_swap hintF]
  have hinner : ∀ s ∈ Icc (0 : ℝ) R, ∫ t in (0 : ℝ)..R, F t s = g s * u R - u s * g s := by
    intro s hs
    have hcut : ∫ t in (0 : ℝ)..R, (if s ≤ t then u' t else 0) = u R - u s := by
      rw [intervalIntegral_indicator_ge hu' hR hs, hftc s hs]
    have heq : ∫ t in (0 : ℝ)..R, F t s =
        (∫ t in (0 : ℝ)..R, (if s ≤ t then u' t else 0)) * g s := by
      rw [← intervalIntegral.integral_mul_const]
      apply integral_congr
      intro t _
      by_cases ht : s ≤ t <;> simp [F, ht]
    rw [heq, hcut]
    ring
  have hint : ∫ s in (0 : ℝ)..R, ∫ t in (0 : ℝ)..R, F t s =
      ∫ s in (0 : ℝ)..R, g s * u R - u s * g s := by
    apply integral_congr
    intro s hs
    rw [uIcc_of_le hR] at hs
    exact hinner s hs
  have hgu : IntervalIntegrable (fun s => g s * u R) volume 0 R := hg.mul_const (u R)
  rw [hint, integral_sub hgu hug, intervalIntegral.integral_mul_const]
  ring

/-- GAPS 9.9, Synopsis 9.9. Integration by parts: `∫_0^R g(t) / (x + t) dt` equals the boundary term
`F(R) / (x + R)` plus `∫_0^R F(t) / (x + t)^2 dt`, where `F` is the indefinite integral of `g`. -/
theorem intervalIntegral_div_add_eq {g : ℝ → ℂ} {x R : ℝ} (hx : 0 < x) (hR : 0 ≤ R)
    (hg : IntervalIntegrable g volume 0 R) :
    ∫ t in (0 : ℝ)..R, g t / ((x : ℂ) + t) =
      (∫ t in (0 : ℝ)..R, g t) / ((x : ℂ) + R) +
        ∫ t in (0 : ℝ)..R, (∫ s in (0 : ℝ)..t, g s) / ((x : ℂ) + t) ^ 2 := by
  let u : ℝ → ℂ := fun t => ((x : ℂ) + t)⁻¹
  let u' : ℝ → ℂ := fun t => -1 / ((x : ℂ) + t) ^ 2
  have hne : ∀ t ∈ Icc (0 : ℝ) R, ((x : ℂ) + t) ≠ 0 := by
    intro t ht
    exact_mod_cast (ne_of_gt (add_pos_of_pos_of_nonneg hx ht.1) : x + t ≠ 0)
  have hder : ∀ t ∈ uIcc (0 : ℝ) R, HasDerivAt u (u' t) t := by
    intro t ht
    rw [uIcc_of_le hR] at ht
    have hd := ((hasDerivAt_id t).ofReal_comp.const_add (x : ℂ)).inv (hne t ht)
    refine hd.congr_deriv ?_
    simp only [u', ofReal_one, id_eq]
  have huC : ContinuousOn u (uIcc 0 R) := by
    rw [uIcc_of_le hR]
    exact ((continuous_const.add Complex.continuous_ofReal).continuousOn).inv₀ (fun t ht =>
      hne t ht)
  have hu'C : ContinuousOn u' (uIcc 0 R) := by
    rw [uIcc_of_le hR]
    exact continuousOn_const.div
      (((continuous_const.add Complex.continuous_ofReal).pow 2).continuousOn)
      (fun t ht => pow_ne_zero 2 (hne t ht))
  have hu' : IntervalIntegrable u' volume 0 R := hu'C.intervalIntegrable
  have hug : IntervalIntegrable (fun s => u s * g s) volume 0 R := hg.continuousOn_mul huC
  have hftc : ∀ s ∈ Icc (0 : ℝ) R, ∫ t in s..R, u' t = u R - u s := by
    intro s hs
    have hsub : uIcc s R ⊆ uIcc 0 R := by
      rw [uIcc_of_le hs.2, uIcc_of_le hR]
      exact Icc_subset_Icc_left hs.1
    exact integral_eq_sub_of_hasDerivAt (fun t ht => hder t (hsub ht)) (hu'.mono_set hsub)
  have hparts := intervalIntegral_mul_primitive_eq hR hg hu' hug hftc
  have hL : ∫ t in (0 : ℝ)..R, u' t * (∫ s in (0 : ℝ)..t, g s) =
      -∫ t in (0 : ℝ)..R, (∫ s in (0 : ℝ)..t, g s) / ((x : ℂ) + t) ^ 2 := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp [u', div_eq_mul_inv, neg_mul, mul_comm]
  have hRgt : ∫ t in (0 : ℝ)..R, u t * g t = ∫ t in (0 : ℝ)..R, g t / ((x : ℂ) + t) := by
    apply integral_congr
    intro t _
    simp [u, div_eq_mul_inv, mul_comm]
  have hneg :
      -∫ t in (0 : ℝ)..R, (∫ s in (0 : ℝ)..t, g s) / ((x : ℂ) + t) ^ 2 =
        u R * (∫ t in (0 : ℝ)..R, g t) -
          ∫ t in (0 : ℝ)..R, g t / ((x : ℂ) + t) := by
    rw [← hL, hparts, hRgt]
  have hneg' := congrArg Neg.neg hneg
  rw [neg_neg, neg_sub, eq_sub_iff_add_eq, add_comm, mul_comm (u R), ← div_eq_mul_inv] at hneg'
  exact hneg'.symm

/-- GAPS 9.9, Synopsis 9.9. `∫_0^∞ (x + t)^{-2} dt = x^{-1}`. -/
theorem integral_Ioi_inv_sq_add {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), (x + t) ^ (-2 : ℝ) = x⁻¹ := by
  have hder : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun s : ℝ => -((x + s)⁻¹)) ((x + t) ^ (-2 : ℝ)) t := by
    intro t ht
    have hpos : 0 < x + t := add_pos_of_pos_of_nonneg hx ht
    have hinv := ((hasDerivAt_id t).const_add x).inv (ne_of_gt hpos)
    have hd := (hasDerivAt_neg' ((x + t)⁻¹)).comp t hinv
    refine hd.congr_deriv ?_
    rw [id_eq, mul_div_assoc', neg_mul_neg, one_mul, one_div, ← Real.rpow_two,
      ← Real.rpow_neg (le_of_lt hpos)]
  have hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ (x + t) ^ (-2 : ℝ) :=
    fun t ht => Real.rpow_nonneg (le_of_lt (add_pos_of_pos_of_nonneg hx (le_of_lt ht))) _
  have htend : Tendsto (fun s : ℝ => -((x + s)⁻¹)) atTop (𝓝 0) := by
    simpa [neg_zero] using
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop x tendsto_id)).neg
  simpa [add_zero, neg_neg, sub_neg_eq_add] using
    integral_Ioi_of_hasDerivAt_of_nonneg' hder hnn htend

/-- GAPS entry 9.9. The indefinite moment `t ↦ ∫_0^t s^k f(s) ds` is continuous on `(0, ∞)`.
Synopsis 9.9. -/
theorem continuousOn_momentPrimitive {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ici 0)) (k : ℕ) :
    ContinuousOn (fun t : ℝ => ∫ s in (0 : ℝ)..t, (s : ℂ) ^ k * f s) (Ioi 0) := by
  intro t ht
  have hR : (0 : ℝ) ≤ t + 1 := le_trans (le_of_lt ht) (le_add_of_nonneg_right zero_le_one)
  have hint := intervalIntegrable_pow_mul hf k hR
  have hcont := continuousOn_primitive_interval' hint (left_mem_uIcc (a := 0) (b := t + 1))
  rw [uIcc_of_le hR] at hcont
  exact (hcont.continuousAt (Icc_mem_nhds ht (lt_add_one t))).continuousWithinAt

/-- GAPS entry 9.9. If the running moment is essentially bounded, `F(t) / (x + t)^2` is Bochner
integrable on `(0, ∞)`. Synopsis 9.9. -/
theorem integrableOn_moment_div_sq {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ici 0)) {n : ℕ}
    {x : ℝ} (hx : 0 < x) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hFle : ∀ t, 0 < t → ‖∫ s in (0 : ℝ)..t, (s : ℂ) ^ n * f s‖ₑ ≤ M) :
    IntegrableOn (fun t : ℝ => (∫ s in (0 : ℝ)..t, (s : ℂ) ^ n * f s) / ((x : ℂ) + t) ^ 2)
      (Ioi 0) := by
  let F : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, (s : ℂ) ^ n * f s
  have hF : ContinuousOn F (Ioi 0) := continuousOn_momentPrimitive hf n
  have hden : ContinuousOn (fun t : ℝ => ((x : ℂ) + t) ^ 2) (Ioi 0) :=
    ((continuous_const.add Complex.continuous_ofReal).pow 2).continuousOn
  have hneq : ∀ t ∈ Ioi (0 : ℝ), ((x : ℂ) + t) ^ 2 ≠ 0 := by
    intro t ht
    exact pow_ne_zero 2 <| by
      exact_mod_cast (ne_of_gt (add_pos_of_pos_of_nonneg hx (le_of_lt ht)) : x + t ≠ 0)
  have hcont : ContinuousOn (fun t => F t / ((x : ℂ) + t) ^ 2) (Ioi 0) := hF.div hden hneq
  have hker : IntegrableOn (fun t : ℝ => (x + t) ^ (-2 : ℝ)) (Ioi 0) := by
    simpa [add_comm] using integrableOn_add_rpow_Ioi_of_lt (a := -2) (m := x) (c := 0)
      (neg_lt_neg one_lt_two) (neg_lt_zero.mpr hx)
  refine Integrable.mono' (hker.integrable.const_mul M.toReal) (hcont.aestronglyMeasurable
    measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hFt : ‖F t‖ ≤ M.toReal := by
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono hM (hFle t ht)
  have hxt : 0 ≤ x + t := le_of_lt (add_pos_of_pos_of_nonneg hx (le_of_lt ht))
  have hnorm : ‖(x : ℂ) + t‖ = x + t := by
    rw [← Complex.ofReal_add]
    exact RCLike.norm_of_nonneg hxt
  rw [norm_div, norm_pow, hnorm, div_eq_mul_inv, Real.rpow_neg hxt, Real.rpow_two]
  exact mul_le_mul_of_nonneg_right hFt (inv_nonneg.mpr (sq_nonneg _))

/-- GAPS entry 9.9. The Bochner integral of the integrated remainder is at most `sup ‖F‖ / x`.
Synopsis 9.9. -/
theorem norm_integral_moment_div_sq_le {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ici 0)) {n : ℕ}
    {x : ℝ} (hx : 0 < x) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hFle : ∀ t, 0 < t → ‖∫ s in (0 : ℝ)..t, (s : ℂ) ^ n * f s‖ₑ ≤ M) :
    ‖∫ t in Ioi (0 : ℝ), (∫ s in (0 : ℝ)..t, (s : ℂ) ^ n * f s) / ((x : ℂ) + t) ^ 2‖ ≤
      M.toReal * x⁻¹ := by
  let F : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, (s : ℂ) ^ n * f s
  have hint := integrableOn_moment_div_sq hf hx hM hFle
  have hker : IntegrableOn (fun t : ℝ => (x + t) ^ (-2 : ℝ)) (Ioi 0) := by
    simpa [add_comm] using integrableOn_add_rpow_Ioi_of_lt (a := -2) (m := x) (c := 0)
      (neg_lt_neg one_lt_two) (neg_lt_zero.mpr hx)
  have hdom : IntegrableOn (fun t : ℝ => M.toReal * (x + t) ^ (-2 : ℝ)) (Ioi 0) :=
    hker.integrable.const_mul M.toReal
  have hpoint : ∀ t ∈ Ioi (0 : ℝ), ‖F t / ((x : ℂ) + t) ^ 2‖ ≤ M.toReal * (x + t) ^ (-2 : ℝ) := by
    intro t ht
    have hFt : ‖F t‖ ≤ M.toReal := by
      rw [← toReal_eNorm]
      exact ENNReal.toReal_mono hM (hFle t ht)
    have hxt : 0 ≤ x + t := le_of_lt (add_pos_of_pos_of_nonneg hx (le_of_lt ht))
    have hnorm : ‖(x : ℂ) + t‖ = x + t := by
      rw [← Complex.ofReal_add]
      exact RCLike.norm_of_nonneg hxt
    rw [norm_div, norm_pow, hnorm, div_eq_mul_inv, Real.rpow_neg hxt, Real.rpow_two]
    exact mul_le_mul_of_nonneg_right hFt (inv_nonneg.mpr (sq_nonneg _))
  calc ‖∫ t in Ioi (0 : ℝ), F t / ((x : ℂ) + t) ^ 2‖
      ≤ ∫ t in Ioi (0 : ℝ), ‖F t / ((x : ℂ) + t) ^ 2‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0 : ℝ), M.toReal * (x + t) ^ (-2 : ℝ) :=
      setIntegral_mono_on hint.integrable.norm hdom measurableSet_Ioi hpoint
    _ = M.toReal * ∫ t in Ioi (0 : ℝ), (x + t) ^ (-2 : ℝ) :=
      MeasureTheory.integral_const_mul _ _
    _ = M.toReal * x⁻¹ := by rw [integral_Ioi_inv_sq_add hx]

/-- GAPS 9.9, Synopsis 9.9. The order-`n` remainder weight times `f` is `(-1)^n x^{-n}` times
`t^n f(t) / (x + t)`. -/
theorem rem_weight_mul_eq {n : ℕ} {x t : ℝ} (f : ℝ → ℂ) :
    (-1 : ℂ) ^ n * (t : ℂ) ^ n / ((x : ℂ) ^ n * ((x : ℂ) + t)) * f t =
      (-1 : ℂ) ^ n * ((x : ℂ) ^ n)⁻¹ *
        ((t : ℂ) ^ n * f t / ((x : ℂ) + t)) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  simp only [mul_assoc]
  rw [mul_left_comm ((t : ℂ) ^ n) (((x : ℂ) ^ n)⁻¹),
    mul_comm (((x : ℂ) + t)⁻¹) (f t)]

/-- GAPS entry 9.9. The order-`n` remainder weight times `f` is interval integrable on `[0, R]`.
Synopsis 9.9. -/
theorem intervalIntegrable_rem_mul {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ici 0)) (n : ℕ)
    {x R : ℝ} (hx : 0 < x) (hR : 0 ≤ R) :
    IntervalIntegrable (fun t =>
      (-1 : ℂ) ^ n * (t : ℂ) ^ n / ((x : ℂ) ^ n * ((x : ℂ) + t)) * f t) volume 0 R := by
  have hpow := intervalIntegrable_pow_mul hf n hR
  have hne : ∀ t ∈ Icc (0 : ℝ) R, ((x : ℂ) + t) ≠ 0 := by
    intro t ht
    exact_mod_cast (ne_of_gt (add_pos_of_pos_of_nonneg hx ht.1) : x + t ≠ 0)
  have hcont : ContinuousOn (fun t : ℝ => ((x : ℂ) + t)⁻¹) (uIcc 0 R) := by
    rw [uIcc_of_le hR]
    exact ((continuous_const.add Complex.continuous_ofReal).continuousOn).inv₀ fun t ht =>
      hne t ht
  refine ((hpow.mul_continuousOn hcont).const_mul ((-1 : ℂ) ^ n * ((x : ℂ) ^ n)⁻¹)).congr
    fun t _ => ?_
  have h := (rem_weight_mul_eq (n := n) (x := x) (t := t) f).symm
  rw [div_eq_mul_inv] at h
  exact h

/-- GAPS entry 9.9. On `[0, R]` the Stieltjes kernel splits into the moment sum and the order-`n`
remainder, integrated by parts. Synopsis 9.9. -/
theorem intervalIntegral_div_add_eq_sum_add_rem {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ici 0))
    {n : ℕ} {x R : ℝ} (hx : 0 < x) (hR : 0 ≤ R) :
    ∫ t in (0 : ℝ)..R, f t / ((x : ℂ) + t) =
      ∑ k ∈ Finset.range n, (-1 : ℂ) ^ k *
          (∫ t in (0 : ℝ)..R, (t : ℂ) ^ k * f t) * (x : ℂ) ^ (-(k : ℂ) - 1) +
        (-1 : ℂ) ^ n * ((x : ℂ) ^ n)⁻¹ *
          ((∫ t in (0 : ℝ)..R, (t : ℂ) ^ n * f t) / ((x : ℂ) + R) +
            ∫ t in (0 : ℝ)..R,
              (∫ s in (0 : ℝ)..t, (s : ℂ) ^ n * f s) / ((x : ℂ) + t) ^ 2) := by
  let a : ℕ → ℝ → ℂ := fun k t =>
    (-1 : ℂ) ^ k * (t : ℂ) ^ k * (x : ℂ) ^ (-(k : ℂ) - 1)
  let rem : ℝ → ℂ := fun t =>
    (-1 : ℂ) ^ n * (t : ℂ) ^ n / ((x : ℂ) ^ n * ((x : ℂ) + t))
  have hpt : EqOn (fun t => f t / ((x : ℂ) + t))
      (fun t => (∑ k ∈ Finset.range n, a k t * f t) + rem t * f t) (uIcc 0 R) := by
    intro t ht
    dsimp
    rw [uIcc_of_le hR] at ht
    rw [div_eq_mul_inv, mul_comm (f t), inv_ofReal_add_eq_sum_range hx ht.1 n, add_mul,
      Finset.sum_mul]
  have hterm : ∀ k, IntervalIntegrable (fun t => a k t * f t) volume 0 R := by
    intro k
    refine ((intervalIntegrable_pow_mul hf k hR).const_mul
      ((-1 : ℂ) ^ k * (x : ℂ) ^ (-(k : ℂ) - 1))).congr fun t _ => ?_
    simp only [a]
    ring
  have hsumf : IntervalIntegrable (fun t => ∑ k ∈ Finset.range n, a k t * f t) volume 0 R :=
    (IntervalIntegrable.sum (Finset.range n) (fun k _ => hterm k)).congr fun t _ =>
      Finset.sum_apply _ _ _
  have hrem : IntervalIntegrable (fun t => rem t * f t) volume 0 R := by
    simpa [rem] using intervalIntegrable_rem_mul hf n hx hR
  rw [integral_congr hpt, integral_add hsumf hrem, integral_finsetSum (fun k _ => hterm k)]
  have hsum : ∑ k ∈ Finset.range n, ∫ t in (0 : ℝ)..R, a k t * f t =
      ∑ k ∈ Finset.range n, (-1 : ℂ) ^ k * (∫ t in (0 : ℝ)..R, (t : ℂ) ^ k * f t) *
        (x : ℂ) ^ (-(k : ℂ) - 1) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc : ∫ t in (0 : ℝ)..R, a k t * f t =
        ((-1 : ℂ) ^ k * (x : ℂ) ^ (-(k : ℂ) - 1)) *
          ∫ t in (0 : ℝ)..R, (t : ℂ) ^ k * f t := by
      rw [← intervalIntegral.integral_const_mul]
      refine integral_congr fun t _ => ?_
      simp only [a]
      ring
    rw [hc]
    ring
  have htail : ∫ t in (0 : ℝ)..R, rem t * f t =
      (-1 : ℂ) ^ n * ((x : ℂ) ^ n)⁻¹ *
        ∫ t in (0 : ℝ)..R, (t : ℂ) ^ n * f t / ((x : ℂ) + t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp [rem]
    exact rem_weight_mul_eq f
  rw [hsum, htail, intervalIntegral_div_add_eq hx hR (intervalIntegrable_pow_mul hf n hR)]

/-- GAPS entry 9.9. With the running moment essentially bounded, the improper Stieltjes integral
equals the moment sum through order `n - 1` plus the integrated order-`n` remainder.
Synopsis 9.9. -/
theorem hasStieltjesTransform_eq_sum_add_rem {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ici 0))
    {n : ℕ} {m : ℕ → ℂ}
    (hmom : ∀ k ≤ n, Tendsto (fun R => ∫ t in (0 : ℝ)..R, (t : ℂ) ^ k * f t) atTop (𝓝 (m k)))
    {x : ℝ} (hx : 0 < x) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hFle : ∀ t, 0 < t → ‖∫ s in (0 : ℝ)..t, (s : ℂ) ^ n * f s‖ₑ ≤ M) :
    HasStieltjesTransform 1 f x
      (∑ k ∈ Finset.range n, (-1 : ℂ) ^ k * m k * (x : ℂ) ^ (-(k : ℂ) - 1) +
        (-1 : ℂ) ^ n * ((x : ℂ) ^ n)⁻¹ *
          ∫ t in Ioi (0 : ℝ),
            (∫ s in (0 : ℝ)..t, (s : ℂ) ^ n * f s) / ((x : ℂ) + t) ^ 2) := by
  let F : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, (s : ℂ) ^ n * f s
  let coeff : ℂ := (-1 : ℂ) ^ n * ((x : ℂ) ^ n)⁻¹
  let I : ℂ := ∫ t in Ioi (0 : ℝ), F t / ((x : ℂ) + t) ^ 2
  let S : ℂ := ∑ k ∈ Finset.range n, (-1 : ℂ) ^ k * m k * (x : ℂ) ^ (-(k : ℂ) - 1)
  have hint := integrableOn_moment_div_sq hf hx hM hFle
  have hdiv : Tendsto (fun R => ∫ t in (0 : ℝ)..R, f t / ((x : ℂ) + t)) atTop
      (𝓝 (S + coeff * I)) := by
    apply Tendsto.congr'
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      exact (intervalIntegral_div_add_eq_sum_add_rem (n := n) hf hx hR).symm
    · have hsum := tendsto_finsetSum (Finset.range n) fun k hk => by
        have hc1 : Tendsto (fun _ : ℝ => (-1 : ℂ) ^ k) atTop (𝓝 ((-1 : ℂ) ^ k)) :=
          tendsto_const_nhds
        have hc2 : Tendsto (fun _ : ℝ => (x : ℂ) ^ (-(k : ℂ) - 1)) atTop
            (𝓝 ((x : ℂ) ^ (-(k : ℂ) - 1))) := tendsto_const_nhds
        exact ((hc1.mul (hmom k (Nat.le_of_lt (Finset.mem_range.mp hk)))).mul hc2)
      have hbd : Tendsto (fun R => F R / ((x : ℂ) + R)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun R : ℝ => ((x : ℂ) + R)⁻¹) atTop (𝓝 0) := by
          have hreal :=
            tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop x tendsto_id)
          refine ((continuous_ofReal.tendsto 0).comp hreal).congr fun R => ?_
          simp only [Function.comp_apply, id_eq, Complex.ofReal_inv, Complex.ofReal_add]
        simpa [div_eq_mul_inv, mul_zero] using (hmom n le_rfl).mul hinv
      have htail := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
      simpa [zero_add, coeff, I, F] using
        Tendsto.add hsum (Tendsto.const_mul coeff (Tendsto.add hbd htail))
  have hEq : ∀ R, ∫ t in (0 : ℝ)..R, f t / ((x : ℂ) + t) =
      ∫ t in (0 : ℝ)..R, ((x : ℂ) + t) ^ (-1 : ℂ) • f t := by
    intro R
    refine integral_congr fun t _ => (add_cpow_neg_one_smul f (x : ℂ) t).symm
  rw [hasStieltjesTransform_iff]
  simpa [S, coeff, I, F] using hdiv.congr hEq

/-- GAPS 9.9, Synopsis 9.9. The prefactor `(-1)^n x^{-n}` times a value of size at most `M / x`
has extended norm at most `x^{-n-1} * M`. -/
theorem eNorm_moment_coeff_mul_le {n : ℕ} {x : ℝ} (hx : 0 < x) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    {z : ℂ} (hz : ‖z‖ ≤ M.toReal * x⁻¹) :
    ‖((-1 : ℂ) ^ n * ((x : ℂ) ^ n)⁻¹) * z‖ₑ ≤
      ENNReal.ofReal (x ^ (-(n : ℝ) - 1)) * M := by
  set coeff : ℂ := (-1 : ℂ) ^ n * ((x : ℂ) ^ n)⁻¹
  have hcoeff : ‖coeff‖ = x ^ (-(n : ℝ)) := by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_inv, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hx.le, Real.rpow_neg hx.le, ← Real.rpow_natCast]
  have hpow : x ^ (-(n : ℝ)) * x⁻¹ = x ^ (-(n : ℝ) - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hx]
    exact congrArg (fun w : ℝ => x ^ w) (sub_eq_add_neg _ _).symm
  have hreal : ‖coeff * z‖ ≤ x ^ (-(n : ℝ) - 1) * M.toReal := by
    rw [norm_mul, hcoeff]
    have hmul : x ^ (-(n : ℝ)) * ‖z‖ ≤ x ^ (-(n : ℝ)) * (M.toReal * x⁻¹) :=
      mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg hx.le _)
    have hassoc : x ^ (-(n : ℝ)) * (M.toReal * x⁻¹) =
        M.toReal * (x ^ (-(n : ℝ)) * x⁻¹) := mul_left_comm _ _ _
    have hscale : M.toReal * (x ^ (-(n : ℝ)) * x⁻¹) =
        M.toReal * x ^ (-(n : ℝ) - 1) := congrArg (fun w => M.toReal * w) hpow
    have hcomm : M.toReal * x ^ (-(n : ℝ) - 1) =
        x ^ (-(n : ℝ) - 1) * M.toReal := mul_comm _ _
    exact hmul.trans (le_of_eq (hassoc.trans (hscale.trans hcomm)))
  calc ‖coeff * z‖ₑ = ENNReal.ofReal ‖coeff * z‖ := by rw [ofReal_norm]
    _ ≤ ENNReal.ofReal (x ^ (-(n : ℝ) - 1) * M.toReal) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (x ^ (-(n : ℝ) - 1)) * M := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _), ENNReal.ofReal_toReal hM]

/-- Synopsis 9.9(a): if the moments `m_k = ∫_0^∞ t^k f(t) dt` converge (improperly) for
`0 ≤ k ≤ n`, then for `x > 0`, `|S f(x) - ∑_{k<n} (-1)^k m_k x^{-k-1}| ≤
x^{-n-1} sup_{t>0} |∫_0^t s^n f(s) ds|`; the supremum is taken in `ℝ≥0∞` to avoid junk values.
GAPS entry 9.9; Zayed, (8.27)–(8.28), p. 192. -/
theorem eNorm_stieltjesTransform_sub_sum_le {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ici 0))
    {n : ℕ} {m : ℕ → ℂ}
    (hmom : ∀ k ≤ n, Tendsto (fun R => ∫ t in (0 : ℝ)..R, (t : ℂ) ^ k * f t) atTop (𝓝 (m k)))
    {x : ℝ} (hx : 0 < x) :
    ‖stieltjesTransform 1 f x -
        ∑ k ∈ Finset.range n, (-1 : ℂ) ^ k * m k * (x : ℂ) ^ (-(k : ℂ) - 1)‖ₑ ≤
      ENNReal.ofReal (x ^ (-(n : ℝ) - 1)) *
        ⨆ t > (0 : ℝ), ‖∫ s in (0 : ℝ)..t, (s : ℂ) ^ n * f s‖ₑ := by
  set M : ℝ≥0∞ := ⨆ t > (0 : ℝ), ‖∫ s in (0 : ℝ)..t, (s : ℂ) ^ n * f s‖ₑ with hMdef
  by_cases htop : M = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hx _)).ne']
    exact le_top
  let F : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, (s : ℂ) ^ n * f s
  have hFle : ∀ t, 0 < t → ‖F t‖ₑ ≤ M := by
    intro t ht
    rw [hMdef]
    dsimp only [F]
    exact le_iSup_of_le t <|
      le_iSup (fun _ : t > 0 => ‖∫ s in (0 : ℝ)..t, (s : ℂ) ^ n * f s‖ₑ) ht
  let coeff : ℂ := (-1 : ℂ) ^ n * ((x : ℂ) ^ n)⁻¹
  let I : ℂ := ∫ t in Ioi (0 : ℝ), F t / ((x : ℂ) + t) ^ 2
  let S : ℂ := ∑ k ∈ Finset.range n, (-1 : ℂ) ^ k * m k * (x : ℂ) ^ (-(k : ℂ) - 1)
  have hS : stieltjesTransform 1 f x = S + coeff * I := by
    simpa [F, coeff, I, S] using
      (hasStieltjesTransform_eq_sum_add_rem hf hmom hx htop hFle).stieltjesTransform_eq
  rw [hS, show S + coeff * I - S = coeff * I by ring]
  have hI : ‖I‖ ≤ M.toReal * x⁻¹ := by
    simpa [I, F] using norm_integral_moment_div_sq_le hf hx htop hFle
  exact eNorm_moment_coeff_mul_le hx htop hI

/-- Synopsis 9.9(b): if `f` is integrable near `0`, `0 < α < 1`, and for every `k`,
`ψ_k(t) = f(t) - ∑_{j<k} a_j t^{-j-α} = O(t^{-k-α})` as `t → ∞`, then with
`b_k = ∫_0^∞ t^{k-1} ψ_k(t) dt`, for every `n ≥ 1`,
`S f(x) = π/sin(πα) ∑_{k<n} (-1)^k a_k x^{-k-α} - ∑_{k=1}^n (-1)^k b_k x^{-k} + O(x^{-n-α})`.
GAPS entry 9.9; Zayed, (8.29)–(8.31), pp. 193–194. -/
theorem isBigO_stieltjesTransform_sub_sum {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ici 0))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (a : ℕ → ℂ)
    (hψ : ∀ k : ℕ, (fun t : ℝ => f t - ∑ j ∈ Finset.range k, a j * (t : ℂ) ^ (-(j + α : ℂ)))
      =O[atTop] fun t : ℝ => t ^ (-(k + α))) {n : ℕ} (hn : 1 ≤ n) :
    (fun x : ℝ => stieltjesTransform 1 f x -
        (π / Real.sin (π * α) * ∑ k ∈ Finset.range n,
          (-1 : ℂ) ^ k * a k * (x : ℂ) ^ (-(k + α : ℂ)) -
        ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ k * (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (k - 1) *
          (f t - ∑ j ∈ Finset.range k, a j * (t : ℂ) ^ (-(j + α : ℂ)))) *
          (x : ℂ) ^ (-(k : ℂ))))
      =O[atTop] fun x : ℝ => x ^ (-(n + α)) := by
  sorry

end SFIT.Stieltjes
