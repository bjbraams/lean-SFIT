/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Mellin.Continuation
public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.Analysis.Contour.Residue.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Upper
public import DLMFMathlib.Analysis.Asymptotics.WatsonSector
import DLMF.AsymptoticApproximations.Integrals.Watson

/-!
# Asymptotic expansions by the Mellin method

The asymptotic expansion of `f = mellinInv c F` from the poles of `F` to the right of the
line (residues of `F(s) x^{-s}`, each `x^{-λ}` times a polynomial in `log x`), the
Euler–Maclaurin-type expansion of harmonic sums `∑ f(nx)` as `x → 0⁺`, Watson's lemma for
Laplace integrals, and the Mellin–Barnes representation, convergent series and asymptotic
series of `e^z E₁(z) = e^z Γ(0, z)` (TauCeti's `Complex.upperIncompleteGamma 0 z`). Residues
are TauCeti's `TauCeti.Contour.residue`. The general expansion of Mellin-convolution integrals
(entry 7.15 (i)) is deferred: its hypotheses are those of 7.12 and 7.13 for both factors.

GAPS.md, entries 7.13–7.15 (synopsis 7.13–7.15): PK, §5.1–5.2, pp. 147–167, (5.1.10)–(5.1.17);
Flajolet–Gourdon–Dumas, Theorems 4–5; DLMF 2.3.6, 6.6.2, 6.12.1.

## Main results

* `SFIT.Mellin.isBigO_mellinInv_add_sum_residue`: expansion from poles (admitted).
* `SFIT.Mellin.residue_cpow_neg_mul_eq`: the structure of the residues (admitted).
* `SFIT.Mellin.isBigO_tsum_comp_nat_mul_sub_eulerMaclaurin`: harmonic sums (admitted).
* `SFIT.Mellin.tsum_exp_neg_mul_sq`: the theta example (admitted).
* `SFIT.Mellin.hasAsymptoticExpansion_laplace_of_watson`: Watson's lemma (proved, from
  lean-DLMF).
* `SFIT.Mellin.exp_mul_upperIncompleteGamma_zero_eq_integral`,
  `SFIT.Mellin.hasSum_exp_mul_upperIncompleteGamma_zero`,
  `SFIT.Mellin.hasAsymptoticExpansion_exp_mul_upperIncompleteGamma_zero`: `E₁` (admitted).
-/

public section

open Set Filter Complex Asymptotics MeasureTheory Topology Bornology
open scoped Nat

namespace SFIT.Mellin

/-- The asymptotic expansion from the poles of the transform (GAPS entry 7.13; synopsis 7.13):
let `F` be holomorphic on `c ≤ Re s ≤ β` except at finitely many poles `P` with
`c < Re λ < β`, `F(σ + iτ) → 0` as `|τ| → ∞` uniformly in `σ ∈ [c, β]`, `F` integrable on
`Re s = c`, and the truncated inversion integrals on `Re s = β` uniformly convergent for
`x ≥ X > 0`. Then `mellinInv c F x + ∑_{λ ∈ P} Res_{s=λ} (x^{-s} F(s)) = O(x^{-β})` as
`x → ∞`. PK, (5.1.12), p. 150. -/
theorem isBigO_mellinInv_add_sum_residue {F : ℂ → ℂ} {c β X : ℝ} (hcβ : c < β)
    (hX : 0 < X) (P : Finset ℂ) (hP : ∀ p ∈ P, c < p.re ∧ p.re < β)
    (hF : DifferentiableOn ℂ F ({s | c ≤ s.re ∧ s.re ≤ β} \ ↑P))
    (hm : ∀ p ∈ P, MeromorphicAt F p)
    (hdecay : TendstoUniformlyOn (fun (τ σ : ℝ) => F (σ + τ * I)) 0 (cocompact ℝ) (Icc c β))
    (hc : VerticalIntegrable F c)
    (hβ : ∃ L : ℝ → ℂ, TendstoUniformlyOn (fun (T x : ℝ) => ∫ τ in -T..T,
      (x : ℂ) ^ (-(β + τ * I)) * F (β + τ * I)) L atTop (Ici X)) :
    (fun x : ℝ => mellinInv c F x +
        ∑ p ∈ P, TauCeti.Contour.residue (fun s => (x : ℂ) ^ (-s) * F s) p)
      =O[atTop] fun x => x ^ (-β) := by
  sorry

/-- The structure of the residues (GAPS entry 7.13; synopsis 7.13): at a pole `λ` of order
`k` of `F`, `Res_{s=λ} (x^{-s} F(s)) = x^{-λ} Q(log x)` for `x > 0`, with a polynomial `Q` of
degree less than `k` independent of `x`. PK, (5.1.13), p. 151. -/
theorem residue_cpow_neg_mul_eq {F : ℂ → ℂ} {p : ℂ} (hF : MeromorphicAt F p) :
    ∃ Q : Polynomial ℂ, Q.natDegree < (-(meromorphicOrderAt F p).untop₀).toNat ∧
      ∀ x : ℝ, 0 < x → TauCeti.Contour.residue (fun s => (x : ℂ) ^ (-s) * F s) p =
        (x : ℂ) ^ (-p) * Q.eval (Real.log x : ℂ) := by
  sorry

/-- Harmonic sums at `0⁺` (GAPS entry 7.14; synopsis 7.14): let `f` be locally integrable on
`(0, ∞)`, `f(x) = O(x^{-b})` at `∞` with `b > 1`, and
`f(x) = f₀ + ∑_{k<N} A_k x^{α_k} + O(x^{Re α_N})` at `0⁺` for every `N`, with
`0 < Re α_0 < Re α_1 < ⋯ → ∞`. Let `G` continue `𝓜f` to `Re s < b`
(`IsMellinContinuation`) with `G(σ + iτ) = O(|τ|^{-K})` for every `K`, uniformly on vertical
strips. Then, as `x → 0⁺`, for every `N`,
`∑_{n≥1} f(nx) = 𝓜f(1)/x - f₀/2 + ∑_{k<N} A_k ζ(-α_k) x^{α_k} + O(x^{Re α_N})`. PK, (4.1.11)
and §5.2, pp. 120, 160; the decay hypothesis on `G` replaces the synopsis' unstated growth
condition (GAPS corrections file). -/
theorem isBigO_tsum_comp_nat_mul_sub_eulerMaclaurin {f : ℝ → ℂ} {A α : ℕ → ℂ}
    {f₀ : ℂ} {b : ℝ} (hb : 1 < b) (hfc : LocallyIntegrableOn f (Ioi 0))
    (hinf : f =O[atTop] fun x => x ^ (-b)) (hα₀ : ∀ k, 0 < (α k).re)
    (hα : StrictMono fun k => (α k).re) (hαinf : Tendsto (fun k => (α k).re) atTop atTop)
    (hf : ∀ N, (fun x => f x - f₀ - ∑ k ∈ Finset.range N, A k * (x : ℂ) ^ α k)
      =O[𝓝[>] 0] fun x => x ^ (α N).re)
    {G : ℂ → ℂ} (hG : IsMellinContinuation f b G)
    (hdecay : ∀ K σ₁ σ₂ : ℝ, (fun p : ℝ × ℝ => G (p.1 + p.2 * I))
        =O[𝓟 (Icc σ₁ σ₂) ×ˢ cocompact ℝ] fun p => |p.2| ^ (-K))
    (N : ℕ) :
    (fun x : ℝ => ∑' n : ℕ, f ((n + 1) * x) - (mellin f 1 / x - f₀ / 2 +
        ∑ k ∈ Finset.range N, A k * riemannZeta (-α k) * (x : ℂ) ^ α k))
      =O[𝓝[>] 0] fun x => x ^ (α N).re := by
  sorry

/-- The theta example (GAPS entry 7.14; synopsis 7.14): for `Re a > 0`,
`∑_{n≥1} e^{-a n²} = ½ √(π/a) - ½ + √(π/a) ∑_{n≥1} e^{-π² n²/a}` (principal square root).
PK, (4.1.13), p. 121. -/
theorem tsum_exp_neg_mul_sq {a : ℂ} (ha : 0 < a.re) :
    ∑' n : ℕ, cexp (-(a * ((n : ℂ) + 1) ^ 2)) =
      1 / 2 * (Real.pi / a) ^ (1 / 2 : ℂ) - 1 / 2 +
        (Real.pi / a) ^ (1 / 2 : ℂ) * ∑' n : ℕ, cexp (-(Real.pi ^ 2 * ((n : ℂ) + 1) ^ 2 / a)) := by
  sorry

/-- **Watson's lemma** (GAPS entry 7.15 (ii); synopsis 7.15): let `e^{-Ct} f(t)` be integrable
on `(0, ∞)` and `f(t) ∼ ∑ a_n t^{λ_n}` as `t → 0⁺` with `Re λ_n > -1`. Then
`∫₀^∞ e^{-zt} f(t) dt ∼ ∑ a_n Γ(λ_n + 1) z^{-λ_n-1}` as `|z| → ∞` in the sector
`δ |z| ≤ Re z` (lean-DLMF's `Asymptotics.sectorAtTop δ`, which is `|arg z| ≤ arccos δ`).
PK, (5.1.17), p. 153; DLMF 2.3.6. From lean-DLMF's
`DLMF.AsymptoticApproximations.hasAsymptoticExpansion_integral_cexp_smul_cpow_seq`. GAPS
assumes `Re λ_n` strictly increasing to `∞` and the sector `|arg z| ≤ π/2 - δ`; neither the
ordering nor the growth is needed for the statement. -/
theorem hasAsymptoticExpansion_laplace_of_watson {f : ℝ → ℂ} {a e : ℕ → ℂ} {C δ : ℝ}
    (hδ : 0 < δ) (hint : IntegrableOn (fun t => Real.exp (-C * t) • f t) (Ioi 0))
    (he : ∀ n, -1 < (e n).re)
    (hf : HasAsymptoticExpansion (𝓝[>] 0) (fun n (t : ℝ) => (t : ℂ) ^ e n) a f) :
    HasAsymptoticExpansion (sectorAtTop δ)
      (fun n (z : ℂ) => z ^ (-(e n + 1))) (fun n => Gamma (e n + 1) * a n)
      (fun z => ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) * f t) := by
  have hF : ∀ N : ℕ, (fun t => f t - ∑ n ∈ Finset.range N, ((t : ℂ) ^ (e n + 1 - 1)) • a n)
      =O[𝓝[>] 0] fun t => t ^ ((e N + 1).re - 1) := by
    intro N
    simp only [add_sub_cancel_right, add_re, one_re]
    refine (hf.isBigO N).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [one_mul, norm_cpow_eq_rpow_re_of_pos ht, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos ht _)]
  exact DLMF.AsymptoticApproximations.hasAsymptoticExpansion_integral_cexp_smul_cpow_seq
    (e := fun n => e n + 1) (fun n => by simp only [add_re, one_re]; linarith [he n]) hδ hint hF

/-- The Mellin–Barnes integral of `e^z E₁(z)` (GAPS entry 7.15 (iii); synopsis 7.15): for
`0 < c < 1` and `z` in the slit plane,
`e^z Γ(0, z) = (2π)⁻¹ ∫ Γ(c+iτ) π / sin(π(c+iτ)) z^{-(c+iτ)} dτ`. PK, (5.1.10), p. 149. -/
theorem exp_mul_upperIncompleteGamma_zero_eq_integral {c : ℝ} (hc₀ : 0 < c)
    (hc₁ : c < 1) {z : ℂ} (hz : z ∈ slitPlane) :
    cexp z * upperIncompleteGamma 0 z =
      (2 * Real.pi)⁻¹ * ∫ τ : ℝ, Gamma (c + τ * I) *
        (Real.pi / Complex.sin (Real.pi * (c + τ * I))) * z ^ (-(c + τ * I)) := by
  sorry

/-- The convergent series of `e^z E₁(z)` (GAPS entry 7.15 (iii); synopsis 7.15): for `z` in
the slit plane, `e^z E₁(z) = ∑_{k≥0} z^k/k! (ψ(k+1) - log z)`. PK, p. 149; DLMF 6.6.2 (in its
form multiplied by `e^z`). -/
theorem hasSum_exp_mul_upperIncompleteGamma_zero {z : ℂ} (hz : z ∈ slitPlane) :
    HasSum (fun k : ℕ => z ^ k / k ! * (digamma (k + 1) - Complex.log z))
      (cexp z * upperIncompleteGamma 0 z) := by
  sorry

/-- The asymptotic series of `e^z E₁(z)` (GAPS entry 7.15 (iii); synopsis 7.15): for
`0 < δ < π`, `e^z E₁(z) ∼ ∑_k (-1)^k k! z^{-k-1}` as `|z| → ∞` in `|arg z| ≤ π - δ`. PK,
p. 149; DLMF 6.12.1. GAPS states the logarithmic sector `|arg z| ≤ 3π/2 - δ`; the principal
branch covers `|arg z| ≤ π - δ`. -/
theorem hasAsymptoticExpansion_exp_mul_upperIncompleteGamma_zero {δ : ℝ} (hδ : 0 < δ)
    (hδπ : δ < Real.pi) :
    HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 {z | |z.arg| ≤ Real.pi - δ})
      (fun k (z : ℂ) => z ^ (-((k : ℂ) + 1))) (fun k => (-1) ^ k * (k ! : ℂ))
      (fun z => cexp z * upperIncompleteGamma 0 z) := by
  sorry

end SFIT.Mellin
