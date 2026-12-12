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
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Connected.PathConnected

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
* `SFIT.Mellin.tsum_exp_neg_mul_sq`: the theta example (proved, from Mathlib's
  `jacobiTheta_S_smul` and `hasSum_nat_jacobiTheta`).
* `SFIT.Mellin.hasAsymptoticExpansion_laplace_of_watson`: Watson's lemma (proved, from
  lean-DLMF).
* `SFIT.Mellin.hasSum_exp_mul_upperIncompleteGamma_zero`: the convergent series of
  `e^z E₁(z)` (proved).
* `SFIT.Mellin.exp_mul_upperIncompleteGamma_zero_eq_integral`,
  `SFIT.Mellin.hasAsymptoticExpansion_exp_mul_upperIncompleteGamma_zero`: the Mellin–Barnes
  integral and the asymptotic series of `E₁` (admitted).
-/

public section

open Set Filter Complex Asymptotics MeasureTheory Topology Bornology Metric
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

/-- `a * I / π` lies in the upper half-plane when `Re a > 0` (GAPS entry 7.14). -/
private theorem im_mul_I_div_pi_pos {a : ℂ} (ha : 0 < a.re) : 0 < (a * I / Real.pi).im := by
  rw [div_ofReal_im, mul_I_im]
  exact div_pos ha Real.pi_pos

/-- `π * I * (a * I / π) = -a` (GAPS entry 7.14). -/
private theorem pi_mul_I_mul_mul_I_div_pi_eq_neg (a : ℂ) :
    ↑Real.pi * I * (a * I / Real.pi) = -a := by
  rw [div_eq_mul_inv]
  calc
    ↑Real.pi * I * (a * I * (↑Real.pi)⁻¹)
      = (↑Real.pi * (↑Real.pi)⁻¹) * (I * I) * a := by ring
    _ = -a := by
      rw [mul_inv_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero), I_mul_I]
      ring

/-- `-I * (a * I / π) = a / π` (GAPS entry 7.14). -/
private theorem neg_I_mul_mul_I_div_pi_eq_div (a : ℂ) :
    -I * (a * I / Real.pi) = a / ↑Real.pi := by
  rw [div_eq_mul_inv]
  have h : -I * (a * I * (↑Real.pi)⁻¹) = a * (↑Real.pi)⁻¹ * (-(I * I)) := by ring
  rw [h, I_mul_I]
  refine Eq.trans ?_ (div_eq_mul_inv a ↑Real.pi).symm
  ring

/-- For `Re a > 0`, `((a / π) ^ (1 / 2))⁻¹ = (π / a) ^ (1 / 2)` on the principal branch
(GAPS entry 7.14). -/
private theorem inv_cpow_one_half_div_pi {a : ℂ} (ha : 0 < a.re) :
    ((a / ↑Real.pi) ^ (1 / 2 : ℂ))⁻¹ = (Real.pi / a) ^ (1 / 2 : ℂ) := by
  have hre : 0 < (a / ↑Real.pi).re := by
    rw [div_eq_mul_inv, ← ofReal_inv, mul_comm, re_ofReal_mul]
    exact mul_pos (inv_pos.mpr Real.pi_pos) ha
  have harg : (a / ↑Real.pi).arg ≠ Real.pi := fun h => lt_asymm hre (arg_eq_pi_iff.mp h).1
  rw [← inv_cpow _ _ harg, inv_div]

/-- `S • (a * I / π) = π * I / a` when `Re a > 0` (GAPS entry 7.14). -/
private theorem coe_S_smul_mul_I_div_pi {a : ℂ} (ha : 0 < a.re) :
    (↑(ModularGroup.S • UpperHalfPlane.mk (a * I / Real.pi) (im_mul_I_div_pi_pos ha)) : ℂ) =
      ↑Real.pi * I / a := by
  rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, UpperHalfPlane.coe_mk]
  nth_rw 1 [div_eq_mul_inv]
  calc
    (-(a * I * (↑Real.pi)⁻¹))⁻¹ = -((a * I * (↑Real.pi)⁻¹)⁻¹) := by rw [← neg_inv]
    _ = -(↑Real.pi * (a * I)⁻¹) := by rw [mul_inv_rev, inv_inv]
    _ = -(↑Real.pi * (I⁻¹ * a⁻¹)) := by rw [mul_inv_rev]
    _ = -(↑Real.pi * (-I * a⁻¹)) := by rw [inv_I]
    _ = ↑Real.pi * I * a⁻¹ := by ring
    _ = ↑Real.pi * I / a := by rw [← div_eq_mul_inv]

/-- `π * I * (π * I / a) = -(π ^ 2 / a)` (GAPS entry 7.14). -/
private theorem pi_mul_I_mul_pi_mul_I_div_eq_neg_div (a : ℂ) :
    ↑Real.pi * I * (↑Real.pi * I / a) = -((↑Real.pi) ^ 2 / a) := by
  have h : ↑Real.pi * I * (↑Real.pi * I * a⁻¹) = (↑Real.pi) ^ 2 * (I * I) * a⁻¹ := by
    rw [pow_two]
    ring
  rw [div_eq_mul_inv, h, I_mul_I]
  ring

/-- Jacobi's inversion at `τ = a * I / π`: `θ(τ) = √(π / a) θ(π I / a)` for `Re a > 0`
(GAPS entry 7.14). The square root is the principal branch, from `jacobiTheta_S_smul`. -/
private theorem jacobiTheta_mul_I_div_pi_eq_mul_cpow {a : ℂ} (ha : 0 < a.re) :
    jacobiTheta (a * I / Real.pi) =
      jacobiTheta (↑Real.pi * I / a) * (Real.pi / a) ^ (1 / 2 : ℂ) := by
  set τ : ℂ := a * I / Real.pi
  set z : UpperHalfPlane := UpperHalfPlane.mk τ (im_mul_I_div_pi_pos ha)
  have hσ : (↑(ModularGroup.S • z) : ℂ) = ↑Real.pi * I / a := coe_S_smul_mul_I_div_pi ha
  have hsqrt : (-I * τ) ^ (1 / 2 : ℂ) = (a / ↑Real.pi) ^ (1 / 2 : ℂ) := by
    rw [neg_I_mul_mul_I_div_pi_eq_div]
  have hs0 : (a / ↑Real.pi) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [ne_eq, cpow_eq_zero_iff, not_and_or]
    refine Or.inl (div_ne_zero ?_ (ofReal_ne_zero.mpr Real.pi_ne_zero))
    rintro rfl
    rw [zero_re] at ha
    exact lt_irrefl (0 : ℝ) ha
  have hmod := jacobiTheta_S_smul z
  have hmod' : jacobiTheta ↑(ModularGroup.S • z) =
      (a / ↑Real.pi) ^ (1 / 2 : ℂ) * jacobiTheta τ := by
    rw [hsqrt] at hmod
    exact hmod
  calc
    jacobiTheta τ = ((a / ↑Real.pi) ^ (1 / 2 : ℂ))⁻¹ * jacobiTheta ↑(ModularGroup.S • z) := by
      rw [hmod']
      exact (inv_mul_cancel_left₀ hs0 _).symm
    _ = jacobiTheta (↑Real.pi * I / a) * (Real.pi / a) ^ (1 / 2 : ℂ) := by
      rw [hσ, inv_cpow_one_half_div_pi ha]
      exact mul_comm _ _

/-- For `Re a > 0`, `∑_{n≥1} exp(-a n²) = (θ(a I / π) - 1) / 2` (GAPS entry 7.14). -/
private theorem tsum_cexp_neg_mul_sq_eq_sub_jacobiTheta_div_two {a : ℂ} (ha : 0 < a.re) :
    ∑' n : ℕ, cexp (-(a * ((n : ℂ) + 1) ^ 2)) =
      (jacobiTheta (a * I / Real.pi) - 1) / 2 := by
  have hπτ : ↑Real.pi * I * (a * I / Real.pi) = -a := pi_mul_I_mul_mul_I_div_pi_eq_neg a
  refine Eq.trans (tsum_congr fun n => ?_) (hasSum_nat_jacobiTheta
    (im_mul_I_div_pi_pos ha)).tsum_eq
  congr 1
  have hmul : -(a * ((n : ℂ) + 1) ^ 2) = ((n : ℂ) + 1) ^ 2 * -a := by ring
  rw [hmul, ← hπτ]
  ring

/-- For `Re a > 0`, `∑_{n≥1} exp(-π² n² / a) = (θ(π I / a) - 1) / 2` (GAPS entry 7.14). -/
private theorem tsum_cexp_neg_pi_sq_div_eq_sub_jacobiTheta_div_two {a : ℂ} (ha : 0 < a.re) :
    ∑' n : ℕ, cexp (-(Real.pi ^ 2 * ((n : ℂ) + 1) ^ 2 / a)) =
      (jacobiTheta (↑Real.pi * I / a) - 1) / 2 := by
  have hσ : (↑(ModularGroup.S • UpperHalfPlane.mk (a * I / Real.pi)
      (im_mul_I_div_pi_pos ha)) : ℂ) = ↑Real.pi * I / a := coe_S_smul_mul_I_div_pi ha
  have hπσ : ↑Real.pi * I * (↑Real.pi * I / a) = -((↑Real.pi) ^ 2 / a) :=
    pi_mul_I_mul_pi_mul_I_div_eq_neg_div a
  have hσim : 0 < (↑Real.pi * I / a).im := by
    rw [← hσ, UpperHalfPlane.coe_im]
    exact UpperHalfPlane.im_pos _
  refine Eq.trans (tsum_congr fun n => ?_) (hasSum_nat_jacobiTheta hσim).tsum_eq
  congr 1
  have hmul : ↑Real.pi * I * ((n : ℂ) + 1) ^ 2 * (↑Real.pi * I / a) =
      ((n : ℂ) + 1) ^ 2 * (↑Real.pi * I * (↑Real.pi * I / a)) := by ring
  rw [hmul, hπσ, div_eq_mul_inv]
  ring

/-- The theta example (GAPS entry 7.14; synopsis 7.14): for `Re a > 0`,
`∑_{n≥1} e^{-a n²} = ½ √(π/a) - ½ + √(π/a) ∑_{n≥1} e^{-π² n²/a}` (principal square root).
PK, (4.1.13), p. 121. From Mathlib's `hasSum_nat_jacobiTheta` (the sum form of
`jacobiTheta_eq_tsum_nat`) and `jacobiTheta_S_smul` at `τ = a * I / π`. -/
theorem tsum_exp_neg_mul_sq {a : ℂ} (ha : 0 < a.re) :
    ∑' n : ℕ, cexp (-(a * ((n : ℂ) + 1) ^ 2)) =
      1 / 2 * (Real.pi / a) ^ (1 / 2 : ℂ) - 1 / 2 +
        (Real.pi / a) ^ (1 / 2 : ℂ) * ∑' n : ℕ, cexp (-(Real.pi ^ 2 * ((n : ℂ) + 1) ^ 2 / a)) := by
  rw [tsum_cexp_neg_mul_sq_eq_sub_jacobiTheta_div_two ha, jacobiTheta_mul_I_div_pi_eq_mul_cpow ha,
    tsum_cexp_neg_pi_sq_div_eq_sub_jacobiTheta_div_two ha]
  generalize jacobiTheta (↑Real.pi * I / a) = θ
  generalize (Real.pi / a) ^ (1 / 2 : ℂ) = s
  rw [div_eq_mul_inv]
  ring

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

/-! ### The series of `e^z E₁(z)` (GAPS entry 7.15) -/

/-- `z + t ≠ 0` for `z` in the slit plane and `t ≥ 0` (GAPS entry 7.15). -/
private theorem slitPlane_add_ofReal_ne_zero {z : ℂ} (hz : z ∈ slitPlane) {t : ℝ}
    (ht : 0 ≤ t) : z + ↑t ≠ 0 := by
  intro h
  have him : z.im = 0 := by simpa [add_im, ofReal_im] using congrArg im h
  have hre : z.re + t = 0 := by simpa [add_re, ofReal_re] using congrArg re h
  rcases mem_slitPlane_iff.mp hz with hpos | hne
  · exact not_lt_of_ge (by linarith) hpos
  · exact hne him

/-- A ball in the slit plane on which `‖w + t‖` is bounded below for `t ≥ 0`
(GAPS entry 7.15). -/
private theorem exists_ray_norm_lower {z₀ : ℂ} (hz₀ : z₀ ∈ slitPlane) :
    ∃ δ > 0, ∃ s ∈ 𝓝 z₀, s ⊆ slitPlane ∧
      ∀ w ∈ s, ∀ t : ℝ, 0 ≤ t → δ ≤ ‖w + ↑t‖ := by
  by_cases him : z₀.im = 0
  · have hre : 0 < z₀.re := (mem_slitPlane_iff.mp hz₀).resolve_right (not_ne_iff.mpr him)
    refine ⟨z₀.re / 2, half_pos hre, ball z₀ (z₀.re / 2), ball_mem_nhds _ (half_pos hre), ?_, ?_⟩
    · intro w hw
      have hlt : |w.re - z₀.re| < z₀.re / 2 :=
        (abs_re_le_norm (w - z₀)).trans_lt (by simpa [dist_eq_norm, sub_re] using hw)
      have hwre : 0 < w.re := by linarith [abs_lt.mp hlt]
      exact mem_slitPlane_iff.mpr (Or.inl hwre)
    · intro w hw t ht
      have hlt : |w.re - z₀.re| < z₀.re / 2 :=
        (abs_re_le_norm (w - z₀)).trans_lt (by simpa [dist_eq_norm, sub_re] using hw)
      have hwre : z₀.re / 2 < w.re := by linarith [abs_lt.mp hlt]
      calc z₀.re / 2 ≤ w.re := hwre.le
        _ ≤ w.re + t := by linarith
        _ = (w + ↑t).re := by simp [add_re, ofReal_re]
        _ ≤ |(w + ↑t).re| := le_abs_self _
        _ ≤ ‖w + ↑t‖ := abs_re_le_norm _
  · have hδ : 0 < |z₀.im| / 2 := half_pos (abs_pos.mpr him)
    refine ⟨|z₀.im| / 2, hδ, ball z₀ (|z₀.im| / 2), ball_mem_nhds _ hδ, ?_, ?_⟩
    · intro w hw
      have hlt : |w.im - z₀.im| < |z₀.im| / 2 :=
        (abs_im_le_norm (w - z₀)).trans_lt (by simpa [dist_eq_norm, sub_im] using hw)
      have hwim : w.im ≠ 0 := by
        intro h0
        have hlt' : |z₀.im| < |z₀.im| / 2 := by simpa [h0, sub_zero, abs_neg] using hlt
        linarith [abs_pos.mpr him, hlt']
      exact mem_slitPlane_iff.mpr (Or.inr hwim)
    · intro w hw t _
      have hlt : |w.im - z₀.im| < |z₀.im| / 2 :=
        (abs_im_le_norm (w - z₀)).trans_lt (by simpa [dist_eq_norm, sub_im] using hw)
      have habs : |z₀.im| / 2 < |w.im| := by
        have hle : |z₀.im| - |w.im| ≤ |w.im - z₀.im| :=
          (le_abs_self _).trans ((abs_abs_sub_abs_le z₀.im w.im).trans (by rw [abs_sub_comm]))
        linarith [hle.trans_lt hlt]
      calc |z₀.im| / 2 ≤ |w.im| := habs.le
        _ = |(w + ↑t).im| := by simp [add_im, ofReal_im]
        _ ≤ ‖w + ↑t‖ := abs_im_le_norm _

/-- The segment from `1` to a slit-plane point stays in the slit plane (GAPS entry 7.15). -/
private theorem segment_one_slitPlane {z : ℂ} (hz : z ∈ slitPlane) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : (1 - s : ℂ) + (s : ℂ) * z ∈ slitPlane := by
  have hre : ((1 - s : ℂ) + (s : ℂ) * z).re = 1 - s + s * z.re := by
    simp [add_re, sub_re, mul_re, one_re, ofReal_re, ofReal_im]
  have himw : ((1 - s : ℂ) + (s : ℂ) * z).im = s * z.im := by
    simp [add_im, sub_im, mul_im, one_im, ofReal_im, ofReal_re]
  by_cases hzim : z.im = 0
  · have hzre : 0 < z.re := (mem_slitPlane_iff.mp hz).resolve_right (not_ne_iff.mpr hzim)
    have hwre : 0 < 1 - s + s * z.re := by
      by_cases hs : s = 0
      · simp [hs]
      · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
        linarith [mul_pos hspos hzre, sub_nonneg.mpr hs1]
    exact mem_slitPlane_iff.mpr (Or.inl (by rwa [hre]))
  · by_cases hs : s = 0
    · simp [hs, one_mem_slitPlane]
    · exact mem_slitPlane_iff.mpr (Or.inr (by
        rw [himw]; exact mul_ne_zero (lt_of_le_of_ne hs0 (Ne.symm hs)).ne' hzim))

/-- The slit plane is preconnected (GAPS entry 7.15). -/
private theorem isPreconnected_slitPlane : IsPreconnected slitPlane := by
  refine (IsPathConnected.isConnected ?_).isPreconnected
  refine ⟨1, one_mem_slitPlane, ?_⟩
  intro z hz
  refine JoinedIn.ofLine (f := fun s : ℝ => (1 - (s : ℂ)) + (s : ℂ) * z) (x := 1) (y := z)
    ((continuous_const.sub continuous_ofReal).add
      (continuous_ofReal.mul continuous_const)).continuousOn ?_ ?_ ?_
  · simp
  · simp
  · rw [Set.image_subset_iff]
    intro s hs
    exact segment_one_slitPlane hz hs.1 hs.2

/-- Partial geometric sums as binomial polynomials (GAPS entry 7.15). -/
private theorem sum_choose_pow_eq_geom (n : ℕ) (t : ℝ) :
    ∑ m ∈ Finset.range n, (Nat.choose n (m + 1) : ℝ) * (-1) ^ m * t ^ m =
      ∑ i ∈ Finset.range n, (1 - t) ^ i := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hgeom : (∑ i ∈ Finset.range n, (1 - t) ^ i) * t = 1 - (1 - t) ^ n := by
    simpa [sub_sub_cancel] using geom_sum_mul_neg (1 - t) n
  have hbin : (1 - t) ^ n = ∑ m ∈ Finset.range (n + 1),
      (-t) ^ m * (Nat.choose n m : ℝ) := by
    have hsub : 1 - t = -t + 1 := by ring
    rw [hsub, add_pow (-t) (1 : ℝ) n]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [one_pow, mul_comm]
  have hpow : (1 - t) ^ n = 1 + ∑ m ∈ Finset.range n,
      (-t) ^ (m + 1) * (Nat.choose n (m + 1) : ℝ) := by
    rw [hbin, Finset.sum_range_succ', add_comm]
    simp [pow_zero, Nat.choose_zero_right]
  have htail : 1 - (1 - t) ^ n = ∑ m ∈ Finset.range n,
      (Nat.choose n (m + 1) : ℝ) * (-1) ^ m * t ^ (m + 1) := by
    rw [hpow]
    have hneg : -(∑ m ∈ Finset.range n, (-t) ^ (m + 1) * (Nat.choose n (m + 1) : ℝ)) =
        ∑ m ∈ Finset.range n, (Nat.choose n (m + 1) : ℝ) * (-1) ^ m * t ^ (m + 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [neg_pow]
      ring
    calc 1 - (1 + ∑ m ∈ Finset.range n, (-t) ^ (m + 1) * (Nat.choose n (m + 1) : ℝ))
        = -(∑ m ∈ Finset.range n, (-t) ^ (m + 1) * (Nat.choose n (m + 1) : ℝ)) := by ring
      _ = ∑ m ∈ Finset.range n, (Nat.choose n (m + 1) : ℝ) * (-1) ^ m * t ^ (m + 1) := hneg
  have hmul : (∑ m ∈ Finset.range n, (Nat.choose n (m + 1) : ℝ) * (-1) ^ m * t ^ m) * t =
      (∑ i ∈ Finset.range n, (1 - t) ^ i) * t := by
    rw [hgeom, htail, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  by_cases ht : t = 0
  · subst ht
    have hmem : 0 ∈ Finset.range n := Finset.mem_range.mpr hn
    rw [Finset.sum_eq_single_of_mem 0 hmem fun m _ hm => by rw [zero_pow hm, mul_zero]]
    simp [Nat.choose_one_right, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · exact mul_right_cancel₀ ht hmul

/-- `∫₀¹ tⁿ = 1/(n+1)` (GAPS entry 7.15). -/
private theorem integral_pow_zero_one (n : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ n = 1 / (n + 1 : ℝ) := by
  have hn : (n + 1 : ℝ) ≠ 0 := by
    intro h
    rw [← Nat.cast_succ] at h
    exact Nat.succ_ne_zero n (Nat.cast_eq_zero.mp h)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => s ^ (n + 1) / (n + 1 : ℝ)) (t ^ n) t := by
    intro t _
    refine ((hasDerivAt_pow (n + 1) t).div_const (n + 1 : ℝ)).congr_deriv ?_
    rw [Nat.add_sub_cancel, Nat.cast_succ, mul_div_cancel_left₀ _ hn]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_id.pow n).continuousOn.intervalIntegrable),
    zero_pow (Nat.succ_ne_zero n), zero_div, sub_zero, one_pow]

/-- `∫₀¹ (1-t)ⁿ = 1/(n+1)` (GAPS entry 7.15). -/
private theorem integral_one_sub_pow_zero_one (n : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ n = 1 / (n + 1 : ℝ) := by
  rw [intervalIntegral.integral_comp_sub_left (f := fun t : ℝ => t ^ n) 1, sub_self, sub_zero]
  exact integral_pow_zero_one n

/-- `Hₙ = ∑_{m<n} (-1)^m C(n,m+1)/(m+1)` (GAPS entry 7.15). -/
private theorem harmonic_eq_sum_choose_div (n : ℕ) :
    (harmonic n : ℝ) = ∑ m ∈ Finset.range n,
      (-1 : ℝ) ^ m * (Nat.choose n (m + 1) : ℝ) / (m + 1) := by
  simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  have hintL : ∀ i ∈ Finset.range n,
      IntervalIntegrable (fun t : ℝ => (1 - t) ^ i) volume 0 1 := fun i _ =>
    ((continuous_const.sub continuous_id).pow i).continuousOn.intervalIntegrable
  have hintR : ∀ m ∈ Finset.range n, IntervalIntegrable
      (fun t : ℝ => (Nat.choose n (m + 1) : ℝ) * (-1) ^ m * t ^ m) volume 0 1 := fun m _ =>
    (continuous_const.mul (continuous_id.pow m)).continuousOn.intervalIntegrable
  have hIL := intervalIntegral.integral_finsetSum (a := (0 : ℝ)) (b := 1) hintL
  have hIR := intervalIntegral.integral_finsetSum (a := (0 : ℝ)) (b := 1) hintR
  have hintEq : ∫ t in (0 : ℝ)..1, ∑ i ∈ Finset.range n, (1 - t) ^ i =
      ∫ t in (0 : ℝ)..1, ∑ m ∈ Finset.range n,
        (Nat.choose n (m + 1) : ℝ) * (-1) ^ m * t ^ m :=
    intervalIntegral.integral_congr fun t _ => (sum_choose_pow_eq_geom n t).symm
  have hL : ∑ i ∈ Finset.range n, (1 / (i + 1 : ℝ)) =
      ∫ t in (0 : ℝ)..1, ∑ i ∈ Finset.range n, (1 - t) ^ i := by
    rw [hIL]
    refine Finset.sum_congr rfl fun i _ => (integral_one_sub_pow_zero_one i).symm
  have hR : ∑ m ∈ Finset.range n, (Nat.choose n (m + 1) : ℝ) * (-1) ^ m / (m + 1) =
      ∫ t in (0 : ℝ)..1, ∑ m ∈ Finset.range n,
        (Nat.choose n (m + 1) : ℝ) * (-1) ^ m * t ^ m := by
    rw [hIR]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_pow_zero_one]
    ring
  have hL' : ∑ i ∈ Finset.range n, (↑(i + 1))⁻¹ =
      ∫ t in (0 : ℝ)..1, ∑ i ∈ Finset.range n, (1 - t) ^ i := by
    rw [← hL]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_div, Nat.cast_succ]
  have hR' : ∑ m ∈ Finset.range n,
      (-1 : ℝ) ^ m * (Nat.choose n (m + 1) : ℝ) / (m + 1) =
      ∫ t in (0 : ℝ)..1, ∑ m ∈ Finset.range n,
        (Nat.choose n (m + 1) : ℝ) * (-1) ^ m * t ^ m := by
    rw [← hR]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [hL', hintEq, ← hR']

/-- Coefficient of the exponential integral series (GAPS entry 7.15). -/
private noncomputable def einCoeff (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n / ((n + 1 : ℂ) * ↑(n + 1)!)

/-- Term of the exponential integral series (GAPS entry 7.15). -/
private noncomputable def einTerm (n : ℕ) (z : ℂ) : ℂ := einCoeff n * z ^ (n + 1)

/-- `einTerm` with a leading zero, for the Cauchy product (GAPS entry 7.15). -/
private noncomputable def einMulTerm (z : ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => einTerm n z

/-- The exponential integral series `∑ (-1)^n z^{n+1}/((n+1)·(n+1)!)` (GAPS entry 7.15). -/
private noncomputable def einSeries (z : ℂ) : ℂ := ∑' n, einTerm n z

@[simp] private lemma einMulTerm_zero (z : ℂ) : einMulTerm z 0 = 0 := rfl

@[simp] private lemma einMulTerm_succ (z : ℂ) (n : ℕ) : einMulTerm z (n + 1) = einTerm n z := rfl

/-- Norm bound for one exponential-integral term (GAPS entry 7.15). -/
private theorem norm_einTerm_le (n : ℕ) (z : ℂ) :
    ‖einTerm n z‖ ≤ ‖z‖ ^ (n + 1) / ↑(n + 1)! := by
  have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) :=
    le_add_of_nonneg_left (a := (1 : ℝ)) (Nat.cast_nonneg n)
  have hfac : (↑(n + 1)! : ℝ) ≤ (n + 1 : ℝ) * ↑(n + 1)! :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) h1
  have hden : ‖(n + 1 : ℂ) * ↑(n + 1)!‖ = (n + 1 : ℝ) * ↑(n + 1)! := by
    rw [norm_mul, ← Nat.cast_succ, Complex.norm_natCast, Complex.norm_natCast,
      Nat.cast_succ]
  calc ‖einTerm n z‖
      = ‖(-1 : ℂ) ^ n‖ / ‖(n + 1 : ℂ) * ↑(n + 1)!‖ * ‖z ^ (n + 1)‖ := by
        rw [einTerm, einCoeff, norm_mul, norm_div]
      _ = ‖z‖ ^ (n + 1) / ((n + 1 : ℝ) * ↑(n + 1)!) := by
        rw [hden, norm_pow, norm_neg, norm_one, one_pow, norm_pow]
        ring
      _ ≤ ‖z‖ ^ (n + 1) / ↑(n + 1)! :=
        div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg z) _)
          (Nat.cast_pos.mpr (Nat.factorial_pos _)) hfac

/-- Absolute convergence of the exponential-integral series (GAPS entry 7.15). -/
private theorem summable_norm_einTerm (z : ℂ) : Summable fun n => ‖einTerm n z‖ := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => norm_einTerm_le n z) ?_
  exact (summable_nat_add_iff (f := fun n : ℕ => ‖z‖ ^ n / ↑n !) 1).mpr
    (Real.summable_pow_div_factorial ‖z‖)

/-- Convergence of the exponential-integral series (GAPS entry 7.15). -/
private theorem summable_einTerm (z : ℂ) : Summable (einTerm · z) :=
  (summable_norm_einTerm z).of_norm

/-- Absolute convergence of the shifted exponential-integral series (GAPS entry 7.15). -/
private theorem summable_norm_einMulTerm (z : ℂ) : Summable fun n => ‖einMulTerm z n‖ := by
  refine (summable_nat_add_iff (f := fun n => ‖einMulTerm z n‖) 1).mp ?_
  simpa [einMulTerm] using summable_norm_einTerm z

/-- The shifted series sums to `einSeries` (GAPS entry 7.15). -/
private theorem tsum_einMulTerm (z : ℂ) : ∑' n, einMulTerm z n = einSeries z := by
  have h := (summable_norm_einMulTerm z).of_norm.sum_add_tsum_nat_add 1
  simpa [einSeries, einMulTerm] using h.symm

/-- Cancelling the extra factor in an exponential-integral coefficient (GAPS entry 7.15). -/
private theorem einCoeff_mul_succ (n : ℕ) :
    einCoeff n * (n + 1) = (-1 : ℂ) ^ n / ↑(n + 1)! := by
  have hn : (n + 1 : ℂ) ≠ 0 := by
    intro h
    rw [← Nat.cast_succ] at h
    exact Nat.succ_ne_zero n (Nat.cast_eq_zero.mp h)
  rw [einCoeff, div_mul_eq_mul_div]
  have hnum : (-1 : ℂ) ^ n * (n + 1) = (n + 1) * (-1) ^ n := by ring
  rw [hnum, mul_div_mul_left _ _ hn]

/-- Termwise derivative of the exponential-integral series (GAPS entry 7.15). -/
private theorem hasDerivAt_einTerm (n : ℕ) (z : ℂ) :
    HasDerivAt (einTerm n) (einCoeff n * ((n + 1 : ℂ) * z ^ n)) z := by
  unfold einTerm
  simpa [Nat.add_sub_cancel, Nat.cast_succ] using
    (hasDerivAt_pow (n + 1) z).const_mul (einCoeff n)

/-- The exponential-integral series is entire (GAPS entry 7.15). -/
private theorem hasDerivAt_einSeries {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : ‖z‖ < R) :
    HasDerivAt einSeries (∑' n, einCoeff n * ((n + 1 : ℂ) * z ^ n)) z := by
  refine hasDerivAt_tsum_of_isPreconnected (u := fun n : ℕ => R ^ n / ↑n !)
    (g := fun n w => einTerm n w)
    (g' := fun n w => einCoeff n * ((n + 1 : ℂ) * w ^ n))
    (t := ball (0 : ℂ) R) (y₀ := 0) (y := z)
    (Real.summable_pow_div_factorial R) isOpen_ball (convex_ball 0 R).isPreconnected ?_ ?_
    (mem_ball_self hR) ?_ (mem_ball.mpr (by rwa [dist_zero_right]))
  · intro n y _
    exact hasDerivAt_einTerm n y
  · intro n y hy
    have hyR : ‖y‖ ≤ R := by simpa [dist_zero_right] using (mem_ball.mp hy).le
    have hpt : ‖einCoeff n * ((n + 1 : ℂ) * y ^ n)‖ ≤ ‖y‖ ^ n / ↑(n + 1)! := by
      rw [← mul_assoc, einCoeff_mul_succ, norm_mul, norm_div, norm_pow, norm_neg, norm_one,
        one_pow, Complex.norm_natCast, norm_pow, div_mul_eq_mul_div, one_mul]
    have hfac : (↑(n !) : ℝ) ≤ ↑(n + 1)! := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      refine le_mul_of_one_le_left (Nat.cast_nonneg _) ?_
      rw [← Nat.cast_one]
      exact Nat.cast_le.mpr (Nat.succ_le_succ (Nat.zero_le n))
    calc ‖einCoeff n * ((n + 1 : ℂ) * y ^ n)‖
        ≤ ‖y‖ ^ n / ↑(n + 1)! := hpt
      _ ≤ R ^ n / ↑(n + 1)! := div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg y) hyR n) (Nat.cast_nonneg _)
      _ ≤ R ^ n / ↑n ! := div_le_div_of_nonneg_left (pow_nonneg (le_of_lt hR) n)
          (Nat.cast_pos.mpr (Nat.factorial_pos n)) hfac
  · simp [einTerm, zero_pow (Nat.succ_ne_zero _)]

/-- Sum of the differentiated exponential-integral series (GAPS entry 7.15). -/
private theorem tsum_einDeriv {z : ℂ} (hz : z ≠ 0) :
    ∑' n, einCoeff n * ((n + 1 : ℂ) * z ^ n) = (1 - cexp (-z)) / z := by
  have hterm : ∀ n, einCoeff n * ((n + 1 : ℂ) * z ^ n) =
      (-1 : ℂ) ^ n * z ^ n / ↑(n + 1)! := by
    intro n
    rw [← mul_assoc, einCoeff_mul_succ, div_mul_eq_mul_div]
  have hexp := NormedSpace.expSeries_div_hasSum_exp (-z)
  rw [← Complex.exp_eq_exp_ℂ] at hexp
  have hexp' : HasSum (fun n => (-1 : ℂ) ^ n * z ^ n / ↑n !) (cexp (-z)) :=
    hexp.congr_fun fun n => by rw [neg_pow]; ring
  have hsplit := hexp'.summable.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one, hexp'.tsum_eq] at hsplit
  have h0 : (-1 : ℂ) ^ 0 * z ^ 0 / ↑(0 !) = 1 := by simp
  rw [h0] at hsplit
  have htail : ∑' n, (-1 : ℂ) ^ (n + 1) * z ^ (n + 1) / ↑(n + 1)! = cexp (-z) - 1 := by
    rw [add_comm] at hsplit
    exact eq_sub_of_add_eq hsplit
  have hsign : ∑' n, (-1 : ℂ) ^ n * z ^ (n + 1) / ↑(n + 1)! = 1 - cexp (-z) := by
    have hneg : ∀ n, (-1 : ℂ) ^ n * z ^ (n + 1) / ↑(n + 1)! =
        -((-1) ^ (n + 1) * z ^ (n + 1) / ↑(n + 1)!) := by
      intro n
      rw [pow_succ]
      ring
    rw [tsum_congr hneg, tsum_neg, htail]
    ring
  rw [tsum_congr hterm, eq_div_iff hz, ← tsum_mul_right]
  refine (tsum_congr fun n => ?_).trans hsign
  ring

/-- The exponential-integral series is complex differentiable (GAPS entry 7.15). -/
private theorem differentiable_einSeries (z : ℂ) : DifferentiableAt ℂ einSeries z :=
  (hasDerivAt_einSeries (R := ‖z‖ + 1) (by linarith [norm_nonneg z])
    (by linarith [norm_nonneg z])).differentiableAt

/-- One summand of the Cauchy product for `e^z Ein(z)` (GAPS entry 7.15). -/
private theorem cauchy_summand_eq (z : ℂ) {n k : ℕ} (hn : 0 < n) (hk : k < n) :
    z ^ k / ↑(k !) * einMulTerm z (n - k) =
      (-1 : ℂ) ^ (n - 1 - k) * ↑(Nat.choose n ((n - 1 - k) + 1)) /
        ↑((n - 1 - k) + 1) * z ^ n / ↑(n !) := by
  set j : ℕ := n - 1 - k
  have hpos : 0 < n - k := Nat.pos_of_ne_zero fun h =>
    Nat.not_le.mpr hk (Nat.sub_eq_zero_iff_le.mp h)
  have hsub : n - k - 1 = j := by simp [j, Nat.sub_sub, Nat.add_comm]
  have hj1 : j + 1 = n - k := by rw [← hsub]; exact Nat.sub_add_cancel hpos
  have hk' : n - (j + 1) = k := by rw [hj1]; exact Nat.sub_sub_self hk.le
  have hpow : k + (j + 1) = n := by rw [hj1]; exact Nat.add_sub_of_le hk.le
  have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.sub_le n k)
  rw [← hj1, hk'] at hnat
  have hcast : ↑(Nat.choose n (j + 1)) * ↑((j + 1)!) * ↑(k !) = (↑(n !) : ℂ) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, hnat]
  rw [← hj1, einMulTerm_succ, einTerm, einCoeff]
  have hzpow : z ^ k * z ^ (j + 1) = z ^ n := by rw [← pow_add, hpow]
  have hC : (↑(Nat.choose n (j + 1)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (hj1.symm ▸ Nat.sub_le n k))
  have hL : z ^ k / ↑(k !) *
      ((-1 : ℂ) ^ j / ((j + 1 : ℂ) * ↑((j + 1)!)) * z ^ (j + 1)) =
      (-1 : ℂ) ^ j * z ^ n / (((j + 1 : ℂ) * ↑((j + 1)!)) * ↑(k !)) := by
    rw [div_mul_eq_mul_div, mul_comm (z ^ k), mul_assoc, mul_comm (z ^ (j + 1)), hzpow,
      div_mul_eq_mul_div, div_div]
  have hp : (j + 1 : ℂ) ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  have hF : (↑((j + 1)!) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hK : (↑(k !) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hR : (-1 : ℂ) ^ j * ↑(Nat.choose n (j + 1)) / ↑(j + 1) * z ^ n / ↑(n !) =
      (-1 : ℂ) ^ j * z ^ n / (((j + 1 : ℂ) * ↑((j + 1)!)) * ↑(k !)) := by
    rw [Nat.cast_succ, div_mul_eq_mul_div, div_div, ← hcast]
    rw [div_eq_div_iff (mul_ne_zero hp (mul_ne_zero (mul_ne_zero hC hF) hK))
      (mul_ne_zero (mul_ne_zero hp hF) hK)]
    ac_rfl
  exact hL.trans hR.symm

/-- The Cauchy convolution is the harmonic series of `e^z Ein(z)` (GAPS entry 7.15). -/
private theorem ein_cauchy_sum (z : ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), z ^ k / ↑(k !) * einMulTerm z (n - k) =
      (harmonic n : ℂ) * z ^ n / ↑(n !) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [harmonic_zero]
  rw [Finset.sum_range_succ, Nat.sub_self, einMulTerm_zero, mul_zero, add_zero]
  have hbij := Finset.sum_nbij' (i := fun k : ℕ => n - 1 - k) (j := fun j : ℕ => n - 1 - j)
    (s := Finset.range n) (t := Finset.range n)
    (f := fun k => z ^ k / ↑(k !) * einMulTerm z (n - k))
    (g := fun j => (-1 : ℂ) ^ j * ↑(Nat.choose n (j + 1)) / ↑(j + 1) * z ^ n / ↑(n !))
    (fun k hk => by
      rw [Finset.mem_range] at hk ⊢
      exact (Nat.sub_le _ _).trans_lt (Nat.sub_lt hn one_pos))
    (fun j hj => by
      rw [Finset.mem_range] at hj ⊢
      exact (Nat.sub_le _ _).trans_lt (Nat.sub_lt hn one_pos))
    (fun k hk => Nat.sub_sub_self (Nat.le_pred_of_lt (Finset.mem_range.mp hk)))
    (fun j hj => Nat.sub_sub_self (Nat.le_pred_of_lt (Finset.mem_range.mp hj)))
    (fun k hk => cauchy_summand_eq z hn (Finset.mem_range.mp hk))
  rw [hbij]
  have hmul : ∑ j ∈ Finset.range n,
      (-1 : ℂ) ^ j * ↑(Nat.choose n (j + 1)) / ↑(j + 1) * z ^ n / ↑(n !) =
      (∑ j ∈ Finset.range n, (-1 : ℂ) ^ j * ↑(Nat.choose n (j + 1)) / ↑(j + 1)) *
        (z ^ n / ↑(n !)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hmul]
  have hcoeff : ∑ j ∈ Finset.range n,
      (-1 : ℂ) ^ j * ↑(Nat.choose n (j + 1)) / ↑(j + 1) = (harmonic n : ℂ) := by
    rw [← Complex.ofReal_ratCast, harmonic_eq_sum_choose_div, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one, Complex.ofReal_natCast, ← Nat.cast_succ, Complex.ofReal_natCast]
  rw [hcoeff, mul_div]

/-- `∑ Hₖ zᵏ/k! = e^z Ein(z)` (GAPS entry 7.15). -/
private theorem hasSum_harmonic_mul_pow_div_factorial (z : ℂ) :
    HasSum (fun n => (harmonic n : ℂ) * z ^ n / ↑n !) (cexp z * einSeries z) := by
  have hf : Summable fun k : ℕ => ‖z ^ k / ↑(k !)‖ := NormedSpace.norm_expSeries_div_summable z
  have hsum := hasSum_sum_range_mul_of_summable_norm hf (summable_norm_einMulTerm z)
  have htsum_f : ∑' k : ℕ, z ^ k / ↑(k !) = cexp z := by
    have hexp := NormedSpace.expSeries_div_hasSum_exp z
    rw [← Complex.exp_eq_exp_ℂ] at hexp
    exact hexp.tsum_eq
  rw [htsum_f, tsum_einMulTerm] at hsum
  exact hsum.congr_fun fun n => (ein_cauchy_sum z n).symm

/-- The digamma form of the harmonic series, for every complex `z` (GAPS entry 7.15). -/
private theorem hasSum_digamma_mul_pow_div_factorial (z : ℂ) :
    HasSum (fun k : ℕ => z ^ k / ↑(k !) * (digamma (k + 1) - log z))
      (cexp z * einSeries z - ((Real.eulerMascheroniConstant : ℂ) + log z) * cexp z) := by
  have hH := hasSum_harmonic_mul_pow_div_factorial z
  have hE := (NormedSpace.expSeries_div_hasSum_exp z).mul_left
    ((Real.eulerMascheroniConstant : ℂ) + log z)
  rw [← Complex.exp_eq_exp_ℂ] at hE
  refine (hH.sub hE).congr_fun fun k => ?_
  rw [digamma_nat_add_one]
  ring

/-- `e^{-c t}/t → 0` at infinity for `c > 0` (GAPS entry 7.15). -/
private theorem tendsto_exp_neg_div_id_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => Real.exp (-c * t) / t) atTop (𝓝 0) := by
  have hct : Tendsto (fun t : ℝ => c * t) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc).2 tendsto_id
  have hexp : Tendsto (fun t : ℝ => Real.exp (-c * t)) atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hct).congr fun t => by
      rw [Function.comp_apply, neg_mul]
  have hmul := hexp.mul tendsto_inv_atTop_zero
  rw [mul_zero] at hmul
  refine hmul.congr fun t => ?_
  rw [div_eq_mul_inv]

/-- `e^{-t}/t` is integrable on `(a, ∞)` for `a > 0` (GAPS entry 7.15). -/
private theorem integrableOn_exp_neg_div {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Ioi a) := by
  have hcont : ContinuousOn (fun t : ℝ => Real.exp (-t) / t) (Ici a) :=
    ((Real.continuous_exp.comp continuous_neg).continuousOn).div continuous_id.continuousOn
      fun t ht => (ha.trans_le ht).ne'
  refine integrable_of_isBigO_exp_neg one_half_pos hcont ?_
  refine IsBigO.of_bound a⁻¹ ?_
  filter_upwards [eventually_ge_atTop a] with t ht
  have ht0 : 0 < t := ha.trans_le ht
  rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) ht0), Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  rw [div_le_iff₀ ht0]
  have hexp : Real.exp (-(t / 2)) ≤ t * a⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (Real.exp_le_one_iff.mpr (by linarith : -(t / 2) ≤ 0)).trans ((one_le_div ha).2 ht)
  have hhalf : -(t / 2) = -((1 : ℝ) / 2 * t) := by ring
  calc Real.exp (-t) = Real.exp (-(t / 2)) * Real.exp (-(t / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ (t * a⁻¹) * Real.exp (-(t / 2)) :=
        mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg _)
    _ = a⁻¹ * Real.exp (-((1 : ℝ) / 2) * t) * t := by rw [hhalf]; ring

/-- `log · e^{-·}` is integrable on `(0, ∞)`, since its integral is `-γ` (GAPS entry 7.15). -/
private theorem integrableOn_log_mul_exp_neg :
    IntegrableOn (fun t : ℝ => Real.log t * Real.exp (-t)) (Ioi 0) := by
  have hγ := Real.eulerMascheroniConstant_eq_neg_integral_log
  by_contra hint
  rw [integral_undef hint, neg_zero] at hγ
  exact (one_half_pos.trans Real.one_half_lt_eulerMascheroniConstant).ne' hγ

/-- Integration by parts for `∫ log t · e^{-t}` on a compact positive interval (GAPS entry 7.15). -/
private theorem integral_log_mul_exp_neg_eq {ε A : ℝ} (hε : 0 < ε) (hA : ε < A) :
    ∫ t in ε..A, Real.log t * Real.exp (-t) =
      Real.exp (-ε) * Real.log ε - Real.exp (-A) * Real.log A +
        ∫ t in ε..A, Real.exp (-t) / t := by
  have hmin : min ε A = ε := min_eq_left hA.le
  have hu : ContinuousOn Real.log (uIcc ε A) :=
    Real.continuousOn_log.mono fun t ht => by
      rw [uIcc, hmin] at ht
      exact (hε.trans_le ht.1).ne'
  have hv : ContinuousOn (fun t => -Real.exp (-t)) (uIcc ε A) :=
    ((Real.continuous_exp.comp continuous_neg).neg).continuousOn
  have hu' : ∀ t ∈ Ioo (min ε A) (max ε A), HasDerivAt Real.log t⁻¹ t := fun t ht =>
    Real.hasDerivAt_log (by rw [hmin] at ht; exact (hε.trans ht.1).ne')
  have hv' : ∀ t ∈ Ioo (min ε A) (max ε A),
      HasDerivAt (fun s => -Real.exp (-s)) (Real.exp (-t)) t := fun t _ => by
    refine ((hasDerivAt_neg t).exp.neg).congr_deriv ?_
    ring
  have huI : IntervalIntegrable (fun t : ℝ => t⁻¹) volume ε A :=
    (continuousOn_inv₀.mono fun t ht => by
      rw [uIcc, hmin] at ht
      exact (hε.trans_le ht.1).ne').intervalIntegrable
  have hvI : IntervalIntegrable (fun t : ℝ => Real.exp (-t)) volume ε A :=
    ((Real.continuous_exp.comp continuous_neg).continuousOn).intervalIntegrable
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu hv hu' hv' huI hvI
  have hneg : ∀ t, t⁻¹ * -Real.exp (-t) = -(Real.exp (-t) / t) := fun t => by
    rw [div_eq_mul_inv]; ring
  simp_rw [hneg, intervalIntegral.integral_neg] at h
  convert h using 1
  ring

/-- `e^{-A} log A → 0` at infinity (GAPS entry 7.15). -/
private theorem tendsto_exp_neg_mul_log_atTop :
    Tendsto (fun A : ℝ => Real.exp (-A) * Real.log A) atTop (𝓝 0) := by
  have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hexp := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hmul := hlog.mul (by simpa [pow_one] using hexp)
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
  rw [id, ← mul_assoc, div_mul_cancel₀ _ hA.ne', mul_comm]

/-- The improper form of the integration by parts (GAPS entry 7.15). -/
private theorem integral_exp_neg_div_Ioi_eq {ε : ℝ} (hε : 0 < ε) :
    ∫ t in Ioi ε, Real.exp (-t) / t =
      (∫ t in Ioi ε, Real.log t * Real.exp (-t)) - Real.exp (-ε) * Real.log ε := by
  have hlog : IntegrableOn (fun t => Real.log t * Real.exp (-t)) (Ioi ε) :=
    integrableOn_log_mul_exp_neg.mono_set (Ioi_subset_Ioi hε.le)
  have hexp : IntegrableOn (fun t => Real.exp (-t) / t) (Ioi ε) := integrableOn_exp_neg_div hε
  have hF := intervalIntegral_tendsto_integral_Ioi ε hlog tendsto_id
  have hGint := intervalIntegral_tendsto_integral_Ioi ε hexp tendsto_id
  have hconst : Tendsto (fun _ : ℝ => Real.exp (-ε) * Real.log ε) atTop
      (𝓝 (Real.exp (-ε) * Real.log ε)) := tendsto_const_nhds
  have hG := (hconst.add tendsto_exp_neg_mul_log_atTop.neg).add hGint
  have hEq : ∀ᶠ A in atTop,
      Real.exp (-ε) * Real.log ε + -(Real.exp (-A) * Real.log A) +
        ∫ t in ε..A, Real.exp (-t) / t =
      ∫ t in ε..A, Real.log t * Real.exp (-t) := by
    filter_upwards [eventually_gt_atTop ε] with A hA
    rw [integral_log_mul_exp_neg_eq hε hA]
    ring
  have hlim := tendsto_nhds_unique (hG.congr' hEq) hF
  rw [← hlim, neg_zero, add_zero, add_comm (Real.exp (-ε) * Real.log ε),
    add_sub_cancel_right]

/-- `(1 - e^{-ε}) log ε → 0` as `ε → 0⁺` (GAPS entry 7.15). -/
private theorem tendsto_one_sub_exp_mul_log_nhdsGT_zero :
    Tendsto (fun ε : ℝ => (1 - Real.exp (-ε)) * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
  have hlog : Tendsto (fun ε => Real.log ε * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero one_pos
  have hd : HasDerivAt (fun ε => Real.exp (-ε)) (-1) 0 := by
    have h := (Real.hasDerivAt_exp (-(0 : ℝ))).comp 0 (hasDerivAt_neg 0)
    simp only [neg_zero, Real.exp_zero, one_mul] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [Function.comp])
  have hslope : Tendsto (fun ε => (1 - Real.exp (-ε)) / ε) (𝓝[>] 0) (𝓝 1) := by
    have hs := hd.tendsto_slope_zero_right.neg
    simp only [neg_neg] at hs
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    simp only [smul_eq_mul, zero_add, neg_zero, Real.exp_zero]
    rw [← mul_neg, neg_sub, div_eq_mul_inv, mul_comm]
  have hmul := hslope.mul hlog
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [mul_comm (Real.log ε) ε, ← mul_assoc, div_mul_cancel₀ _ hε.ne']

/-- `∫_ε^∞ e^{-t}/t dt + log ε → -γ` as `ε → 0⁺` (GAPS entry 7.15). -/
private theorem tendsto_integral_exp_neg_div_add_log :
    Tendsto (fun ε : ℝ => (∫ t in Ioi ε, Real.exp (-t) / t) + Real.log ε)
      (𝓝[>] 0) (𝓝 (-Real.eulerMascheroniConstant)) := by
  have hint := integrableOn_log_mul_exp_neg
  have hsplit : ∀ ε, 0 < ε → ∫ t in Ioi ε, Real.log t * Real.exp (-t) =
      (∫ t in Ioi 0, Real.log t * Real.exp (-t)) -
        ∫ t in Ioc 0 ε, Real.log t * Real.exp (-t) := by
    intro ε hε
    have hun := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hε.le))
    rw [Ioc_union_Ioi_eq_Ioi hε.le] at hun
    rw [eq_sub_iff_add_eq, add_comm]
    exact hun.symm
  have hμ : Tendsto (fun ε : ℝ => (volume.restrict (Ioi (0 : ℝ))) (Ioc 0 ε)) (𝓝[>] 0)
      (𝓝 0) := by
    have hvol : Tendsto (fun ε : ℝ => ENNReal.ofReal ε) (𝓝 0) (𝓝 0) := by
      simpa [ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.tendsto (0 : ℝ)
    refine hvol.mono_left nhdsWithin_le_nhds |>.congr fun ε => ?_
    rw [Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left Ioc_subset_Ioi_self, Real.volume_Ioc, sub_zero]
  have htail := (hint.tendsto_setIntegral_nhds_zero hμ).congr fun ε => by
    rw [Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]
  have hint0 : ∫ t in Ioi 0, Real.log t * Real.exp (-t) =
      -Real.eulerMascheroniConstant := by
    rw [Real.eulerMascheroniConstant_eq_neg_integral_log, neg_neg]
  have hconst : Tendsto (fun _ : ℝ => ∫ t in Ioi 0, Real.log t * Real.exp (-t))
      (𝓝[>] 0) (𝓝 (∫ t in Ioi 0, Real.log t * Real.exp (-t))) := tendsto_const_nhds
  rw [hint0] at hconst
  have hsub := hconst.sub htail
  rw [sub_zero] at hsub
  have hadd := hsub.add tendsto_one_sub_exp_mul_log_nhdsGT_zero
  rw [add_zero] at hadd
  have hpoint : ∀ᶠ ε in 𝓝[>] 0,
      (-Real.eulerMascheroniConstant -
          ∫ t in Ioc 0 ε, Real.log t * Real.exp (-t)) +
        (1 - Real.exp (-ε)) * Real.log ε =
      (∫ t in Ioi ε, Real.exp (-t) / t) + Real.log ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [integral_exp_neg_div_Ioi_eq hε, hsplit ε hε, hint0, sub_mul, one_mul]
    simp only [sub_eq_add_neg]
    ac_rfl
  exact hadd.congr' hpoint

/-- The real tail `∫_x^∞ e^{-t}/t` casts to the complex tail (GAPS entry 7.15). -/
private theorem integral_tail_eq_ofReal {x : ℝ} (hx : 0 < x) :
    Complex.ofReal (∫ t in Ioi x, Real.exp (-t) / t) =
      ∫ t in Ioi x, (t : ℂ)⁻¹ * cexp (-(t : ℂ)) := by
  have hreal : IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Ioi x) :=
    integrableOn_exp_neg_div hx
  have h := Complex.ofRealCLM.integral_comp_comm hreal
  simp only [ofRealCLM_apply] at h
  refine h.symm.trans ?_
  refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t _ => ?_))
  dsimp only
  rw [ofReal_div, ofReal_exp, ofReal_neg, div_eq_mul_inv, mul_comm]

/-- `Γ(0, x) = ∫_x^∞ t^{-1} e^{-t} dt` for `x > 0` (GAPS entry 7.15). -/
private theorem upperIncompleteGamma_zero_eq_tail {x : ℝ} (hx : 0 < x) :
    upperIncompleteGamma 0 (x : ℂ) = ∫ t in Ioi x, (t : ℂ)⁻¹ * cexp (-(t : ℂ)) := by
  rw [upperIncompleteGamma_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun _ _ => ?_
  simp only [zero_sub, cpow_neg_one]

/-- Derivative of `log` along the positive real axis (GAPS entry 7.15). -/
private theorem hasDerivAt_log_ofReal {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => log (y : ℂ)) (x : ℂ)⁻¹ x := by
  have hlog := (hasDerivAt_id x).ofReal_comp.clog_real (ofReal_mem_slitPlane.2 hx)
  simpa [div_eq_mul_inv] using hlog

/-- Derivative of the complex tail `∫_y^∞ t^{-1} e^{-t} dt` (GAPS entry 7.15). -/
private theorem hasDerivAt_tail {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => ∫ t in Ioi y, (t : ℂ)⁻¹ * cexp (-(t : ℂ)))
      (-((x : ℂ)⁻¹ * cexp (-(x : ℂ)))) x := by
  let a : ℝ := x / 2
  have ha : 0 < a := half_pos hx
  have hax : a < x := half_lt_self hx
  let b : ℝ := a / 2
  have hb : 0 < b := half_pos ha
  have hba : b < a := half_lt_self ha
  have hbx : b < x := hba.trans hax
  let f : ℝ → ℂ := fun t => (t : ℂ)⁻¹ * cexp (-(t : ℂ))
  have hint : IntegrableOn f (Ioi a) := by
    have hcomp := Complex.ofRealCLM.integrable_comp (μ := volume.restrict (Ioi a))
      (integrableOn_exp_neg_div ha)
    refine hcomp.congr ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t _ => ?_))
    dsimp only [f]
    rw [ofRealCLM_apply, ofReal_div, ofReal_exp, ofReal_neg, div_eq_mul_inv, mul_comm]
  have hcont : ContinuousOn f (Ioi b) := by
    refine ContinuousOn.mul ?_ ?_
    · exact continuous_ofReal.continuousOn.inv₀ fun t ht => ofReal_ne_zero.2 (hb.trans ht).ne'
    · exact (continuous_exp.comp continuous_ofReal.neg).continuousOn
  have hsub : uIcc a x ⊆ Ioi b := by
    rw [uIcc, min_eq_left hax.le, max_eq_right hax.le]
    exact fun t ht => hba.trans_le ht.1
  have hintI : IntervalIntegrable f volume a x := (hcont.mono hsub).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter f (𝓝 x) volume :=
    ⟨Ioi b, Ioi_mem_nhds hbx, hcont.aestronglyMeasurable measurableSet_Ioi⟩
  have hder := intervalIntegral.integral_hasDerivAt_right hintI hmeas
    (hcont.continuousAt (Ioi_mem_nhds hbx))
  have hev : (fun y => ∫ t in Ioi y, f t) =ᶠ[𝓝 x]
      fun y => (∫ t in Ioi a, f t) - ∫ t in a..y, f t := by
    filter_upwards [Ioi_mem_nhds hax] with y hy
    have hsubI := intervalIntegral.integral_Ioi_sub_Ioi hint hy.le
    rw [eq_sub_iff_add_eq, add_comm]
    exact eq_sub_iff_add_eq.mp hsubI.symm
  exact (((hasDerivAt_const x (∫ t in Ioi a, f t)).sub hder).congr_of_eventuallyEq
    hev).congr_deriv (by simp [f, zero_sub])

/-- Norm of the exponential-integral series (GAPS entry 7.15). -/
private theorem norm_einSeries_le (z : ℂ) : ‖einSeries z‖ ≤ Real.exp ‖z‖ - 1 := by
  have hexp := NormedSpace.expSeries_div_hasSum_exp ‖z‖
  have hsplit := hexp.summable.sum_add_tsum_nat_add 1
  rw [hexp.tsum_eq, ← Real.exp_eq_exp_ℝ, Finset.sum_range_one, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, add_comm] at hsplit
  have hmaj : ∑' n, ‖z‖ ^ (n + 1) / ↑(n + 1)! = Real.exp ‖z‖ - 1 := eq_sub_of_add_eq hsplit
  have hle := (summable_norm_einTerm z).tsum_le_tsum (fun n => norm_einTerm_le n z)
    ((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial ‖z‖))
  exact (norm_tsum_le_tsum_norm (summable_norm_einTerm z)).trans (hle.trans_eq hmaj)

/-- `Ein(x) → 0` as `x → 0⁺` (GAPS entry 7.15). -/
private theorem tendsto_einSeries_nhdsGT_zero :
    Tendsto (fun ε : ℝ => einSeries (ε : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun ε : ℝ => Real.exp ε - 1) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hle := norm_einSeries_le (ε : ℂ)
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε] at hle
  · have hconst : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝 (0 : ℝ)) (𝓝 1) := tendsto_const_nhds
    have h := ((Real.continuous_exp.tendsto (0 : ℝ)).sub hconst).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
    rw [Real.exp_zero, sub_self] at h
    exact h

/-- `Γ(0,x) - Ein(x) + log x + γ` on the positive reals (GAPS entry 7.15). -/
private noncomputable def e1Gap (x : ℝ) : ℂ :=
  (∫ t in Ioi x, (t : ℂ)⁻¹ * cexp (-(t : ℂ))) - einSeries (x : ℂ) + log (x : ℂ) +
    (Real.eulerMascheroniConstant : ℂ)

/-- The gap has derivative zero on `(0, ∞)` (GAPS entry 7.15). -/
private theorem hasDerivAt_e1Gap {x : ℝ} (hx : 0 < x) : HasDerivAt e1Gap 0 x := by
  have htail := hasDerivAt_tail hx
  have hnorm : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  have hein := (hasDerivAt_einSeries (R := x + 1) (by linarith)
    (by rw [hnorm]; linarith)).comp_ofReal
  have hlog := hasDerivAt_log_ofReal hx
  have hconst := hasDerivAt_const x (Real.eulerMascheroniConstant : ℂ)
  have hderiv := ((htail.sub hein).add hlog).add hconst
  refine hderiv.congr_deriv ?_
  rw [tsum_einDeriv (ofReal_ne_zero.2 hx.ne'), div_eq_mul_inv]
  ring

/-- The gap tends to zero at `0⁺` (GAPS entry 7.15). -/
private theorem tendsto_e1Gap_zero : Tendsto e1Gap (𝓝[>] 0) (𝓝 0) := by
  have hreal := Complex.continuous_ofReal.tendsto (-Real.eulerMascheroniConstant) |>.comp
    tendsto_integral_exp_neg_div_add_log
  have hpoint : ∀ᶠ ε in 𝓝[>] 0,
      (↑((∫ t in Ioi ε, Real.exp (-t) / t) + Real.log ε) : ℂ) +
        (Real.eulerMascheroniConstant : ℂ) - einSeries (ε : ℂ) = e1Gap ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [e1Gap, ← integral_tail_eq_ofReal hε, ← ofReal_log hε.le, ofReal_add,
      sub_eq_add_neg, sub_eq_add_neg]
    ac_rfl
  have hlim := ((hreal.add tendsto_const_nhds).sub tendsto_einSeries_nhdsGT_zero).congr' hpoint
  simpa [ofReal_neg, neg_add_cancel, sub_zero] using hlim

/-- The gap vanishes on `(0, ∞)` (GAPS entry 7.15). -/
private theorem e1Gap_eq_zero {x : ℝ} (hx : 0 < x) : e1Gap x = 0 := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (a := (0 : ℝ)) (b := x)
    hx (fun y hy => hasDerivAt_e1Gap hy.1) intervalIntegrable_const tendsto_e1Gap_zero
    ((hasDerivAt_e1Gap hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  simpa [intervalIntegral.integral_zero] using hftc.symm

/-- `Γ(0, x) = Ein(x) - γ - log x` for `x > 0` (GAPS entry 7.15). -/
private theorem upperIncompleteGamma_zero_pos_eq {x : ℝ} (hx : 0 < x) :
    upperIncompleteGamma 0 (x : ℂ) =
      einSeries (x : ℂ) - (Real.eulerMascheroniConstant : ℂ) - log (x : ℂ) := by
  rw [upperIncompleteGamma_zero_eq_tail hx]
  have h0 := e1Gap_eq_zero hx
  rw [e1Gap] at h0
  rw [← add_zero (einSeries (x : ℂ) - (Real.eulerMascheroniConstant : ℂ) - log (x : ℂ)), ← h0]
  ring

/-- The horizontal-ray integral `∫₀^∞ e^{-t}/(z+t) dt` (GAPS entry 7.15). -/
private noncomputable def rayIntegral (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ)) / (z + ↑t)

/-- `∫₀^∞ e^{-t}/(z+t) dt = e^z Γ(0, z)` on the slit plane (GAPS entry 7.15). -/
private theorem rayIntegral_eq_exp_mul {z : ℂ} (hz : z ∈ slitPlane) :
    rayIntegral z = cexp z * upperIncompleteGamma 0 z := by
  rw [upperIncompleteGamma_def, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul,
    rayIntegral]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [zero_sub, cpow_neg_one, div_eq_mul_inv, mul_comm]

/-- The ray integrand is continuous on `(0, ∞)` (GAPS entry 7.15). -/
private theorem continuousOn_rayIntegrand {z : ℂ} (hz : z ∈ slitPlane) :
    ContinuousOn (fun t : ℝ => cexp (-(t : ℂ)) / (z + ↑t)) (Ioi 0) :=
  (continuous_exp.comp continuous_ofReal.neg).continuousOn.div
    (continuous_const.add continuous_ofReal).continuousOn
    fun t ht => slitPlane_add_ofReal_ne_zero hz ht.le

/-- The ray integrand is integrable on `(0, ∞)` (GAPS entry 7.15). -/
private theorem integrableOn_rayIntegrand {z : ℂ} (hz : z ∈ slitPlane) :
    IntegrableOn (fun t : ℝ => cexp (-(t : ℂ)) / (z + ↑t)) (Ioi 0) := by
  refine (integrableOn_upperIncompleteGamma_integrand 0 hz).congr ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun _ _ => ?_)
  simp only [zero_sub, cpow_neg_one, div_eq_mul_inv, mul_comm]

/-- Derivative in the endpoint of one ray summand (GAPS entry 7.15). -/
private theorem hasDerivAt_rayIntegrand {z : ℂ} (hz : z ∈ slitPlane) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun w => cexp (-(t : ℂ)) / (w + ↑t))
      (-cexp (-(t : ℂ)) / (z + ↑t) ^ 2) z := by
  have hne := slitPlane_add_ofReal_ne_zero hz ht
  have hmul := ((hasDerivAt_inv hne).comp z ((hasDerivAt_id z).add_const (t : ℂ))).const_mul
    (cexp (-(t : ℂ)))
  have heq : (fun w => cexp (-(t : ℂ)) / (w + ↑t)) =ᶠ[𝓝 z]
      fun w => cexp (-(t : ℂ)) * (w + ↑t)⁻¹ := by
    filter_upwards with w
    rw [div_eq_mul_inv]
  refine (hmul.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [div_eq_mul_inv, pow_two]
  ring

/-- The ray integral is holomorphic on the slit plane (GAPS entry 7.15). -/
private theorem hasDerivAt_rayIntegral {z₀ : ℂ} (hz₀ : z₀ ∈ slitPlane) :
    HasDerivAt rayIntegral (∫ t in Ioi (0 : ℝ), -cexp (-(t : ℂ)) / (z₀ + ↑t) ^ 2) z₀ := by
  obtain ⟨δ, hδ, s, hs, hsub, hlow⟩ := exists_ray_norm_lower hz₀
  have hmeas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable
      (fun t : ℝ => cexp (-(t : ℂ)) / (z + ↑t)) (volume.restrict (Ioi 0)) := by
    filter_upwards [hs] with z hz
    exact (continuousOn_rayIntegrand (hsub hz)).aestronglyMeasurable measurableSet_Ioi
  have hmeas' : AEStronglyMeasurable (fun t : ℝ => -cexp (-(t : ℂ)) / (z₀ + ↑t) ^ 2)
      (volume.restrict (Ioi 0)) := by
    have hcont : ContinuousOn (fun t : ℝ => -cexp (-(t : ℂ)) / (z₀ + ↑t) ^ 2) (Ioi 0) :=
      ((continuous_exp.comp continuous_ofReal.neg).neg).continuousOn.div
        ((continuous_const.add continuous_ofReal).pow 2).continuousOn fun t ht =>
        pow_ne_zero 2 (slitPlane_add_ofReal_ne_zero hz₀ ht.le)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hdom : Integrable (fun t : ℝ => Real.exp (-t) / δ ^ 2) (volume.restrict (Ioi 0)) := by
    have hexp : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) := by
      simpa [neg_one_mul] using exp_neg_integrableOn_Ioi (0 : ℝ) one_pos
    simpa [div_eq_mul_inv] using hexp.mul_const (δ ^ 2)⁻¹
  have hbd :
      ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), ∀ (z : ℂ), z ∈ s →
        ‖-cexp (-(t : ℂ)) / (z + (t : ℂ)) ^ 2‖ ≤ Real.exp (-t) / δ ^ 2 := by
    refine (ae_restrict_iff' (μ := (volume : Measure ℝ)) (s := Ioi (0 : ℝ))
      (measurableSet_Ioi (a := (0 : ℝ)))).2 ?_
    refine ae_of_all _ fun t ht => ?_
    intro z hz
    have hre : (-(t : ℂ)).re = -t := by rw [neg_re, ofReal_re]
    rw [norm_div, norm_neg, norm_pow, Complex.norm_exp, hre]
    exact div_le_div_of_nonneg_left (Real.exp_nonneg _) (pow_pos hδ 2)
      (pow_le_pow_left₀ hδ.le (hlow z hz t ht.le) 2)
  have hdiff :
      ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), ∀ (z : ℂ), z ∈ s →
        HasDerivAt (fun w => cexp (-(t : ℂ)) / (w + (t : ℂ)))
          (-cexp (-(t : ℂ)) / (z + (t : ℂ)) ^ 2) z := by
    refine (ae_restrict_iff' (μ := (volume : Measure ℝ)) (s := Ioi (0 : ℝ))
      (measurableSet_Ioi (a := (0 : ℝ)))).2 ?_
    refine ae_of_all _ fun t ht => ?_
    intro z hz
    exact hasDerivAt_rayIntegrand (hsub hz) ht.le
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (x₀ := z₀) (s := s) hs hmeas (integrableOn_rayIntegrand hz₀) hmeas' hbd hdom hdiff).2

/-- The ray integral is complex differentiable on the slit plane (GAPS entry 7.15). -/
private theorem differentiableOn_rayIntegral : DifferentiableOn ℂ rayIntegral slitPlane :=
  fun z hz => (hasDerivAt_rayIntegral hz).differentiableAt.differentiableWithinAt

/-- The closed form `e^z Ein(z) - (γ + log z) e^z` is holomorphic on the slit plane
(GAPS entry 7.15). -/
private theorem differentiableOn_closedForm : DifferentiableOn ℂ
    (fun z => cexp z * einSeries z - ((Real.eulerMascheroniConstant : ℂ) + log z) * cexp z)
    slitPlane := fun z hz =>
  (((differentiableAt_exp.mul (differentiable_einSeries z)).sub
    (((differentiableAt_const _).add (differentiableAt_log hz)).mul
      differentiableAt_exp)).differentiableWithinAt)

/-- The ray integral matches the closed form on the positive reals (GAPS entry 7.15). -/
private theorem rayIntegral_eq_closedForm_of_pos {x : ℝ} (hx : 0 < x) :
    rayIntegral (x : ℂ) = cexp (x : ℂ) * einSeries (x : ℂ) -
      ((Real.eulerMascheroniConstant : ℂ) + log (x : ℂ)) * cexp (x : ℂ) := by
  rw [rayIntegral_eq_exp_mul (ofReal_mem_slitPlane.2 hx), upperIncompleteGamma_zero_pos_eq hx]
  ring

/-- The ray integral matches the closed form on the slit plane (GAPS entry 7.15). -/
private theorem rayIntegral_eq_closedForm {z : ℂ} (hz : z ∈ slitPlane) :
    rayIntegral z = cexp z * einSeries z -
      ((Real.eulerMascheroniConstant : ℂ) + log z) * cexp z := by
  let f : ℂ → ℂ := rayIntegral
  let g : ℂ → ℂ := fun w => cexp w * einSeries w -
    ((Real.eulerMascheroniConstant : ℂ) + log w) * cexp w
  have hf : AnalyticOnNhd ℂ f slitPlane :=
    differentiableOn_rayIntegral.analyticOnNhd isOpen_slitPlane
  have hg : AnalyticOnNhd ℂ g slitPlane :=
    differentiableOn_closedForm.analyticOnNhd isOpen_slitPlane
  have hclose : (1 : ℂ) ∈ closure ({w | f w = g w} \ {1}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨(1 + ε / 2 : ℝ), ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · exact rayIntegral_eq_closedForm_of_pos (by linarith : 0 < 1 + ε / 2)
      · intro h
        exact (lt_add_of_pos_right 1 (half_pos hε)).ne' (ofReal_inj.mp h)
    · rw [dist_eq_norm, norm_sub_rev, ← ofReal_one, ← ofReal_sub]
      have hsub : (1 + ε / 2 : ℝ) - 1 = ε / 2 := by ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      linarith
  exact hf.eqOn_of_preconnected_of_mem_closure hg isPreconnected_slitPlane one_mem_slitPlane
    hclose hz

/-- The Mellin–Barnes integral of `e^z E₁(z)` (GAPS entry 7.15 (iii); synopsis 7.15): for
`0 < c < 1` and `z` in the slit plane,
`e^z Γ(0, z) = (2π)⁻¹ ∫ Γ(c+iτ) π / sin(π(c+iτ)) z^{-(c+iτ)} dτ`. PK, (5.1.10), p. 149. -/
theorem exp_mul_upperIncompleteGamma_zero_eq_integral {c : ℝ} (hc₀ : 0 < c)
    (hc₁ : c < 1) {z : ℂ} (hz : z ∈ slitPlane) :
    cexp z * upperIncompleteGamma 0 z =
      (2 * Real.pi)⁻¹ * ∫ τ : ℝ, Gamma (c + τ * I) *
        (Real.pi / Complex.sin (Real.pi * (c + τ * I))) * z ^ (-(c + τ * I)) := by
  -- BLOCKED: not a corollary of the convergent series, and no proved
  -- contour-integral form is cited.
  sorry

/-- The convergent series of `e^z E₁(z)` (GAPS entry 7.15 (iii); synopsis 7.15): for `z` in
the slit plane, `e^z E₁(z) = ∑_{k≥0} z^k/k! (ψ(k+1) - log z)`. PK, p. 149; DLMF 6.6.2 (in its
form multiplied by `e^z`). -/
theorem hasSum_exp_mul_upperIncompleteGamma_zero {z : ℂ} (hz : z ∈ slitPlane) :
    HasSum (fun k : ℕ => z ^ k / k ! * (digamma (k + 1) - Complex.log z))
      (cexp z * upperIncompleteGamma 0 z) := by
  have hsum := hasSum_digamma_mul_pow_div_factorial z
  rw [← rayIntegral_eq_closedForm hz, rayIntegral_eq_exp_mul hz] at hsum
  exact hsum

/-- The asymptotic series of `e^z E₁(z)` (GAPS entry 7.15 (iii); synopsis 7.15): for
`0 < δ < π`, `e^z E₁(z) ∼ ∑_k (-1)^k k! z^{-k-1}` as `|z| → ∞` in `|arg z| ≤ π - δ`. PK,
p. 149; DLMF 6.12.1. GAPS states the logarithmic sector `|arg z| ≤ 3π/2 - δ`; the principal
branch covers `|arg z| ≤ π - δ`. -/
theorem hasAsymptoticExpansion_exp_mul_upperIncompleteGamma_zero {δ : ℝ} (hδ : 0 < δ)
    (hδπ : δ < Real.pi) :
    HasAsymptoticExpansion (cobounded ℂ ⊓ 𝓟 {z | |z.arg| ≤ Real.pi - δ})
      (fun k (z : ℂ) => z ^ (-((k : ℂ) + 1))) (fun k => (-1) ^ k * (k ! : ℂ))
      (fun z => cexp z * upperIncompleteGamma 0 z) := by
  -- BLOCKED: `|arg z| ≤ π - δ` is not the remainder of the series at `0`,
  -- and Watson's lemma in this file is the sector `δ |z| ≤ Re z`.
  sorry

end SFIT.Mellin
