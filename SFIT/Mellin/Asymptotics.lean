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
public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.Analysis.Contour.Residue.Basic
public import DLMFMathlib.Analysis.Asymptotics.WatsonSector
import DLMF.AsymptoticApproximations.Integrals.Watson
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# Asymptotic expansions by the Mellin method

The asymptotic expansion of `f = mellinInv c F` from the poles of `F` to the right of the
line (residues of `F(s) x^{-s}`, each `x^{-λ}` times a polynomial in `log x`), the
Euler–Maclaurin-type expansion of harmonic sums `∑ f(nx)` as `x → 0⁺` and Watson's lemma for
Laplace integrals. Residues are TauCeti's `TauCeti.Contour.residue`. The convolution expansion
(entry 7.15 (i)) uses the hypotheses of 7.12 and 7.13 for both factors.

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
-/

public section

open Set Filter Complex Asymptotics MeasureTheory Topology Bornology Metric
open scoped Nat

namespace SFIT.Mellin

/-- The asymptotic expansion from the poles of the transform: let `F` be holomorphic on
`c ≤ Re s ≤ β` except at finitely many poles `P` with `c < Re λ < β`, `F(σ + iτ) → 0` as
`|τ| → ∞` uniformly in `σ ∈ [c, β]`, `F` integrable on `Re s = c`, and the truncated integrals
`∫_{-T}^{T} x^{-iτ} F(β + iτ) dτ` uniformly convergent for `x ≥ X > 0`. Then
`mellinInv c F x + ∑_{λ ∈ P} Res_{s=λ} (x^{-s} F(s)) = O(x^{-β})` as `x → ∞`. The uniform
convergence hypothesis is on the integrals without the factor `x^{-β}`, as in Doetsch's
theorem; uniform convergence of the weighted integrals `∫ x^{-(β+iτ)} F(β + iτ) dτ`, assumed in
an earlier version, does not bound their limit by `x^{-β}`. GAPS 7.13, Synopsis 7.13;
Oberhettinger, Introduction, Theorem 2, pp. 8–9; PK, §5.1, pp. 179–180. -/
theorem isBigO_mellinInv_add_sum_residue {F : ℂ → ℂ} {c β X : ℝ} (hcβ : c < β)
    (hX : 0 < X) (P : Finset ℂ) (hP : ∀ p ∈ P, c < p.re ∧ p.re < β)
    (hF : DifferentiableOn ℂ F ({s | c ≤ s.re ∧ s.re ≤ β} \ ↑P))
    (hm : ∀ p ∈ P, MeromorphicAt F p)
    (hdecay : TendstoUniformlyOn (fun (τ σ : ℝ) => F (σ + τ * I)) 0 (cocompact ℝ) (Icc c β))
    (hc : VerticalIntegrable F c)
    (hβ : ∃ L : ℝ → ℂ, TendstoUniformlyOn (fun (T x : ℝ) => ∫ τ in -T..T,
      (x : ℂ) ^ (-(τ * I)) * F (β + τ * I)) L atTop (Ici X)) :
    (fun x : ℝ => mellinInv c F x +
        ∑ p ∈ P, TauCeti.Contour.residue (fun s => (x : ℂ) ^ (-s) * F s) p)
      =O[atTop] fun x => x ^ (-β) := by
  sorry

/-- The structure of the residues: at a pole `λ` of order `k` of `F`, `Res_{s=λ} (x^{-s} F(s)) =
x^{-λ} Q(log x)` for `x > 0`, with a polynomial `Q` of degree less than `k` independent of `x`.
GAPS 7.13, Synopsis 7.13; PK, (5.1.13), p. 151. -/
theorem residue_cpow_neg_mul_eq {F : ℂ → ℂ} {p : ℂ} (hF : MeromorphicAt F p)
    (hp : meromorphicOrderAt F p < 0) :
    ∃ Q : Polynomial ℂ, Q.natDegree < (-(meromorphicOrderAt F p).untop₀).toNat ∧
      ∀ x : ℝ, 0 < x → TauCeti.Contour.residue (fun s => (x : ℂ) ^ (-s) * F s) p =
        (x : ℂ) ^ (-p) * Q.eval (Real.log x : ℂ) := by
  sorry

/-- Harmonic sums at `0⁺`: let `f` be locally integrable on `(0, ∞)`, `f(x) = O(x^{-b})` at `∞` with
`b > 1`, and `f(x) = f₀ + ∑_{k<N} A_k x^{α_k} + O(x^{Re α_N})` at `0⁺` for every `N`, with
`0 < Re α_0 < Re α_1 < ⋯ → ∞`. Let `G` continue `𝓜f` to `Re s < b` (`IsMellinContinuation`) with
`G(σ + iτ) = O(|τ|^{-K})` for every `K`, uniformly on vertical strips. Then, as `x → 0⁺`, for every
`N`, `∑_{n≥1} f(nx) = 𝓜f(1)/x - f₀/2 + ∑_{k<N} A_k ζ(-α_k) x^{α_k} + O(x^{Re α_N})`. PK, (4.1.11)
and §5.2, pp. 120, 160; the decay hypothesis on `G` replaces the synopsis' unstated growth condition
(GAPS corrections file). The decay is assumed only on strips `σ₁ ≤ Re s ≤ σ₂` with `σ₂ < b`, where
`G` is the continuation; to the right of `b` it is unconstrained. GAPS 7.14, Synopsis 7.14. -/
theorem isBigO_tsum_comp_nat_mul_sub_eulerMaclaurin {f : ℝ → ℂ} {A α : ℕ → ℂ}
    {f₀ : ℂ} {b : ℝ} (hb : 1 < b) (hfc : LocallyIntegrableOn f (Ioi 0))
    (hinf : f =O[atTop] fun x => x ^ (-b)) (hα₀ : ∀ k, 0 < (α k).re)
    (hα : StrictMono fun k => (α k).re) (hαinf : Tendsto (fun k => (α k).re) atTop atTop)
    (hf : ∀ N, (fun x => f x - f₀ - ∑ k ∈ Finset.range N, A k * (x : ℂ) ^ α k)
      =O[𝓝[>] 0] fun x => x ^ (α N).re)
    {G : ℂ → ℂ} (hG : IsMellinContinuation f b G)
    (hdecay : ∀ K σ₁ σ₂ : ℝ, σ₂ < b → (fun p : ℝ × ℝ => G (p.1 + p.2 * I))
        =O[𝓟 (Icc σ₁ σ₂) ×ˢ cocompact ℝ] fun p => |p.2| ^ (-K))
    (N : ℕ) :
    (fun x : ℝ => ∑' n : ℕ, f ((n + 1) * x) - (mellin f 1 / x - f₀ / 2 +
        ∑ k ∈ Finset.range N, A k * riemannZeta (-α k) * (x : ℂ) ^ α k))
      =O[𝓝[>] 0] fun x => x ^ (α N).re := by
  sorry

/-- `a * I / π` lies in the upper half-plane when `Re a > 0`. GAPS 7.14, Synopsis 7.14. -/
private theorem im_mul_I_div_pi_pos {a : ℂ} (ha : 0 < a.re) : 0 < (a * I / Real.pi).im := by
  rw [div_ofReal_im, mul_I_im]
  exact div_pos ha Real.pi_pos

/-- `π * I * (a * I / π) = -a`. GAPS 7.14, Synopsis 7.14. -/
private theorem pi_mul_I_mul_mul_I_div_pi_eq_neg (a : ℂ) :
    ↑Real.pi * I * (a * I / Real.pi) = -a := by
  rw [div_eq_mul_inv]
  calc
    ↑Real.pi * I * (a * I * (↑Real.pi)⁻¹)
      = (↑Real.pi * (↑Real.pi)⁻¹) * (I * I) * a := by ring
    _ = -a := by
      rw [mul_inv_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero), I_mul_I]
      ring

/-- `-I * (a * I / π) = a / π`. GAPS 7.14, Synopsis 7.14. -/
private theorem neg_I_mul_mul_I_div_pi_eq_div (a : ℂ) :
    -I * (a * I / Real.pi) = a / ↑Real.pi := by
  rw [div_eq_mul_inv]
  have h : -I * (a * I * (↑Real.pi)⁻¹) = a * (↑Real.pi)⁻¹ * (-(I * I)) := by ring
  rw [h, I_mul_I]
  refine Eq.trans ?_ (div_eq_mul_inv a ↑Real.pi).symm
  ring

/-- For `Re a > 0`, `((a / π) ^ (1 / 2))⁻¹ = (π / a) ^ (1 / 2)` on the principal branch. GAPS 7.14,
Synopsis 7.14. -/
private theorem inv_cpow_one_half_div_pi {a : ℂ} (ha : 0 < a.re) :
    ((a / ↑Real.pi) ^ (1 / 2 : ℂ))⁻¹ = (Real.pi / a) ^ (1 / 2 : ℂ) := by
  have hre : 0 < (a / ↑Real.pi).re := by
    rw [div_eq_mul_inv, ← ofReal_inv, mul_comm, re_ofReal_mul]
    exact mul_pos (inv_pos.mpr Real.pi_pos) ha
  have harg : (a / ↑Real.pi).arg ≠ Real.pi := fun h => lt_asymm hre (arg_eq_pi_iff.mp h).1
  rw [← inv_cpow _ _ harg, inv_div]

/-- `S • (a * I / π) = π * I / a` when `Re a > 0`. GAPS 7.14, Synopsis 7.14. -/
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

/-- `π * I * (π * I / a) = -(π ^ 2 / a)`. GAPS 7.14, Synopsis 7.14. -/
private theorem pi_mul_I_mul_pi_mul_I_div_eq_neg_div (a : ℂ) :
    ↑Real.pi * I * (↑Real.pi * I / a) = -((↑Real.pi) ^ 2 / a) := by
  have h : ↑Real.pi * I * (↑Real.pi * I * a⁻¹) = (↑Real.pi) ^ 2 * (I * I) * a⁻¹ := by
    rw [pow_two]
    ring
  rw [div_eq_mul_inv, h, I_mul_I]
  ring

/-- Jacobi's inversion at `τ = a * I / π`: `θ(τ) = √(π / a) θ(π I / a)` for `Re a > 0`. The square
root is the principal branch, from `jacobiTheta_S_smul`. GAPS 7.14, Synopsis 7.14. -/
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

/-- For `Re a > 0`, `∑_{n≥1} exp(-a n²) = (θ(a I / π) - 1) / 2`. GAPS 7.14, Synopsis 7.14. -/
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

/-- For `Re a > 0`, `∑_{n≥1} exp(-π² n² / a) = (θ(π I / a) - 1) / 2`. GAPS 7.14, Synopsis 7.14. -/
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

/-- The theta example: for `Re a > 0`, `∑_{n≥1} e^{-a n²} = ½ √(π/a) - ½ + √(π/a) ∑_{n≥1} e^{-π²
n²/a}` (principal square root). PK, (4.1.13), p. 121. From Mathlib's `hasSum_nat_jacobiTheta` (the
sum form of `jacobiTheta_eq_tsum_nat`) and `jacobiTheta_S_smul` at `τ = a * I / π`. GAPS 7.14,
Synopsis 7.14. -/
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

/-- **Watson's lemma**: let `e^{-Ct} f(t)` be integrable on `(0, ∞)` and `f(t) ∼ ∑ a_n t^{λ_n}` as
`t → 0⁺` with `Re λ_n > -1`. Then `∫₀^∞ e^{-zt} f(t) dt ∼ ∑ a_n Γ(λ_n + 1) z^{-λ_n-1}` as `|z| → ∞`
in the sector `δ |z| ≤ Re z` (lean-DLMF's `Asymptotics.sectorAtTop δ`, which is
`|arg z| ≤ arccos δ`). PK, (5.1.17), p. 153; DLMF 2.3.6. From lean-DLMF's
`DLMF.AsymptoticApproximations.hasAsymptoticExpansion_integral_cexp_smul_cpow_seq`. GAPS assumes
`Re λ_n` strictly increasing to `∞` and the sector `|arg z| ≤ π/2 - δ`; neither the ordering nor the
growth is needed for the statement. GAPS 7.15 (ii), Synopsis 7.15. -/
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

end SFIT.Mellin
