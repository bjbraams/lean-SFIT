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
  `DLMF.AlgebraicAnalytic.tendsto_stieltjesTransform_jump`).
* Admitted: the jump formula under improper convergence, Widder's real inversion formula,
  the Abelian and Tauberian theorems, and the asymptotic expansions at infinity.

Sources: Zayed, *Handbook of Function and Generalized Function Transformations*, §8.4,
(8.13)–(8.16), pp. 186–188, §8.5, Theorems 8.7–8.9, pp. 189–191, §8.6, (8.27)–(8.31),
pp. 192–194; Widder, *The Laplace Transform*, Chapter VIII, Theorems 7a, 21 and 23.
-/

public section

open MeasureTheory Filter Set Complex
open scoped Real Topology Nat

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

/-- The Abelian constant `c = Γ(ρ)/(Γ(γ) Γ(ρ - γ + 1))` of synopsis 9.8. -/
@[expose]
noncomputable def abelianConstant (ρ γ : ℝ) : ℝ :=
  Real.Gamma ρ / (Real.Gamma γ * Real.Gamma (ρ - γ + 1))

/-- The defining formula of `abelianConstant`. -/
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

/-- Synopsis 9.9(a): if the moments `m_k = ∫_0^∞ t^k f(t) dt` converge (improperly) for
`0 ≤ k ≤ n`, then for `x > 0`, `|S f(x) - ∑_{k<n} (-1)^k m_k x^{-k-1}| ≤
x^{-n-1} sup_{t>0} |∫_0^t s^n f(s) ds|`; the supremum is taken in `ℝ≥0∞` to avoid junk values.
GAPS entry 9.9; Zayed, (8.27)–(8.28), p. 192. -/
theorem enorm_stieltjesTransform_sub_sum_le {f : ℝ → ℂ} (hf : LocallyIntegrableOn f (Ici 0))
    {n : ℕ} {m : ℕ → ℂ}
    (hmom : ∀ k ≤ n, Tendsto (fun R => ∫ t in (0 : ℝ)..R, (t : ℂ) ^ k * f t) atTop (𝓝 (m k)))
    {x : ℝ} (hx : 0 < x) :
    ‖stieltjesTransform 1 f x -
        ∑ k ∈ Finset.range n, (-1 : ℂ) ^ k * m k * (x : ℂ) ^ (-(k : ℂ) - 1)‖ₑ ≤
      ENNReal.ofReal (x ^ (-(n : ℝ) - 1)) *
        ⨆ t > (0 : ℝ), ‖∫ s in (0 : ℝ)..t, (s : ℂ) ^ n * f s‖ₑ := by
  sorry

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
