/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Analysis.Asymptotics.Defs
import DLMF.Zeta.IntegralReps.ExponentialKernels
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Harmonic sums, the zeta function and the theta function

The Mellin transform of a harmonic sum `∑ λ_k f(μ_k x)` is `Λ(s) 𝓜f(s)` with the Dirichlet
series `Λ(s) = ∑ λ_k μ_k^{-s}`; Müntz's formula continues `ζ(s) 𝓜f(s)` into `0 < Re s < 1`;
and the classical pairs of `1/(e^x ∓ 1)` and of the theta function. The meromorphic
continuation, the functional equation of `ζ` and the theta transformation are in Mathlib
(`riemannZeta`, `riemannZeta_one_sub`, `jacobiTheta_S_smul`) and are not restated.

Junk values: `∑'` is `0` where the series diverges. Mathlib's `riemannZeta 1` is a finite junk
value, so pairs whose value has a removable singularity at `s = 1`, such as
`(1 - 2^{1-s}) Γ(s) ζ(s)`, exclude `s = 1`.

GAPS.md, entry 6.14 (synopsis 6.14): PK, §4.1.1, (4.1.1)–(4.1.6) and (4.1.11),
pp. 118–120, §4.1.2, (4.1.12)–(4.1.13), pp. 120–121; Sneddon, §4-7, (4-7-6) and (4-7-12),
pp. 284–285; Davies, §13.1, pp. 211–212; BMS, 2.2.4.1–2.2.4.2, p. 29.

## Main results

* `SFIT.Mellin.hasMellin_tsum_smul_comp_mul`: harmonic sums, proved for complete `E`.
* `SFIT.Mellin.hasMellin_tsum_comp_nat_mul`: `𝓜[∑ f(nx)] = ζ 𝓜f` on `Re s > 1` (proved).
* `SFIT.Mellin.hasMellin_tsum_neg_one_pow_comp_nat_mul`: the alternating form, proved for
  complete `E`.
* `SFIT.Mellin.riemannZeta_mul_mellin_eq_integral`: Müntz's formula (admitted).
* `SFIT.Mellin.hasMellin_one_div_exp_sub_one`: `1/(e^x - 1) ↦ Γ ζ` (proved, from lean-DLMF).
* `SFIT.Mellin.hasMellin_one_div_exp_add_one`: `1/(e^x + 1) ↦ (1 - 2^{1-s}) Γ ζ` (proved,
  from lean-DLMF).
* The continued Bose pairs and Müntz's formula (admitted).
* `SFIT.Mellin.hasMellin_tsum_exp_neg_pi_mul_sq`: the theta pair (proved).
-/

public section

open Set MeasureTheory Complex Filter Topology Asymptotics

namespace SFIT.Mellin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- GAPS entry 6.14 (synopsis 6.14). Norm of one scaled Mellin integrand on `(0, ∞)`. -/
lemma integral_norm_mellin_const_smul_comp_mul {f : ℝ → E} {s : ℂ} {a : ℝ} (ha : 0 < a)
    (c : ℂ) :
    ∫ (t : ℝ) in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • c • f (a * t)‖ =
      ‖c‖ * a ^ (-s.re) *
        ∫ (t : ℝ) in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • f t‖ := by
  let g : ℝ → ℝ := fun t => ‖(t : ℂ) ^ (s - 1) • f t‖
  have hpow_a : ‖(a : ℂ) ^ (1 - s)‖ = a ^ (1 - s.re) := by
    rw [norm_cpow_eq_rpow_re_of_pos ha, sub_re, one_re]
  have hEq : EqOn (fun t : ℝ => ‖(t : ℂ) ^ (s - 1) • c • f (a * t)‖)
      (fun t : ℝ => (‖c‖ * a ^ (1 - s.re)) * g (a * t)) (Ioi (0 : ℝ)) := by
    intro t ht
    dsimp
    have hmul : Complex.ofReal (a * t) ^ (s - 1) =
        (a : ℂ) ^ (s - 1) * (t : ℂ) ^ (s - 1) := by
      rw [Complex.ofReal_mul]
      exact mul_cpow_ofReal_nonneg ha.le ht.le (s - 1)
    have hback : (t : ℂ) ^ (s - 1) • f (a * t) =
        (a : ℂ) ^ (1 - s) • (Complex.ofReal (a * t) ^ (s - 1) • f (a * t)) := by
      rw [hmul, mul_smul, smul_smul, ← cpow_add _ _ (ofReal_ne_zero.mpr ha.ne')]
      have hexp : (1 - s) + (s - 1) = 0 := by ring
      rw [hexp, cpow_zero, one_smul]
    have hcomm : (t : ℂ) ^ (s - 1) • c • f (a * t) =
        c • ((t : ℂ) ^ (s - 1) • f (a * t)) := by
      rw [smul_smul, mul_comm, ← smul_smul]
    rw [hcomm, hback, norm_smul, norm_smul, hpow_a]
    dsimp [g]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hEq, integral_const_mul]
  have hsub := integral_comp_mul_left_Ioi g (0 : ℝ) ha
  rw [mul_zero] at hsub
  rw [hsub, smul_eq_mul]
  have hscal : a ^ (1 - s.re) * a⁻¹ = a ^ (-s.re) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ha]
    congr 1
    ring
  calc
    (‖c‖ * a ^ (1 - s.re)) * (a⁻¹ * ∫ (t : ℝ) in Ioi (0 : ℝ), g t)
        = ‖c‖ * (a ^ (1 - s.re) * a⁻¹) * ∫ (t : ℝ) in Ioi (0 : ℝ), g t := by ring
    _ = ‖c‖ * a ^ (-s.re) * ∫ (t : ℝ) in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • f t‖ := by
      rw [hscal]

/-- GAPS entry 6.14 (synopsis 6.14). One scaled Mellin integrand integrates to
`(c * a^{-s}) • 𝓜f(s)`. -/
lemma integral_mellin_const_smul_comp_mul {f : ℝ → E} {s : ℂ} {a : ℝ} (ha : 0 < a) (c : ℂ) :
    ∫ (t : ℝ) in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) • c • f (a * t) =
      (c * (a : ℂ) ^ (-s)) • mellin f s := by
  calc
    ∫ (t : ℝ) in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) • c • f (a * t)
        = mellin (fun t : ℝ => c • f (a * t)) s := rfl
    _ = c • mellin (fun t => f (a * t)) s := mellin_const_smul (fun t => f (a * t)) s c
    _ = c • ((a : ℂ) ^ (-s) • mellin f s) := by rw [mellin_comp_mul_left f s ha]
    _ = (c * (a : ℂ) ^ (-s)) • mellin f s := by rw [smul_smul]

omit [NormedSpace ℂ E] in
/-- GAPS entry 6.14 (synopsis 6.14). On a complete codomain, a countable sum of integrable
functions is integrable on `(0, ∞)` when the integrals of the norms are summable. -/
lemma integrableOn_tsum_of_summable_integral_norm [CompleteSpace E] {ι : Type*} [Countable ι]
    {F : ι → ℝ → E} (hF : ∀ k, IntegrableOn (F k) (Ioi 0))
    (hSn : Summable fun k => ∫ t in Ioi 0, ‖F k t‖) :
    IntegrableOn (fun t => ∑' k, F k t) (Ioi 0) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hcoe (k : ι) :
      ∫⁻ t, ‖F k t‖ₑ ∂μ = ENNReal.ofReal (∫ t, ‖F k t‖ ∂μ) := by
    simp_rw [← ofReal_norm]
    exact (ofReal_integral_eq_lintegral_ofReal (hF k).norm
      (Eventually.of_forall fun _ => norm_nonneg _)).symm
  refine ⟨AEStronglyMeasurable.tsum fun k => (hF k).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hmeas (k : ι) : AEMeasurable (fun t => ‖F k t‖ₑ) μ :=
    (hF k).aestronglyMeasurable.eNorm
  calc
    ∫⁻ t, ‖∑' k, F k t‖ₑ ∂μ ≤ ∫⁻ t, ∑' k, ‖F k t‖ₑ ∂μ :=
      lintegral_mono fun t => eNorm_tsum_le_tsum_eNorm (f := fun k => F k t)
    _ = ∑' k, ∫⁻ t, ‖F k t‖ₑ ∂μ := lintegral_tsum hmeas
    _ = ∑' k, ENNReal.ofReal (∫ t, ‖F k t‖ ∂μ) := by simp_rw [hcoe]
    _ = ENNReal.ofReal (∑' k, ∫ t, ‖F k t‖ ∂μ) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg fun _ => norm_nonneg _) hSn).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- GAPS entry 6.14 (synopsis 6.14). For `Re s > 1`,
`∑_{n ≥ 0} (-1)^n (n + 1)^{-s} = (1 - 2^{1-s}) ζ(s)`. -/
lemma tsum_neg_one_pow_mul_nat_add_one_cpow_neg {s : ℂ} (hs : 1 < s.re) :
    ∑' n : ℕ, (-1 : ℂ) ^ n * (Complex.ofReal ((n : ℝ) + 1) ^ (-s)) =
      (1 - 2 ^ (1 - s)) * riemannZeta s := by
  let u : ℕ → ℂ := fun n => Complex.ofReal ((n : ℝ) + 1) ^ (-s)
  have hpow : Summable fun n : ℕ => ((n : ℝ) + 1) ^ (-s.re) :=
    (Real.summable_nat_rpow.mpr (by linarith : -s.re < -1)).comp_injective
      (add_left_injective 1) |>.congr fun n => by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  have hnorm : Summable fun n : ℕ => ‖u n‖ := hpow.congr fun n => by
    dsimp [u]; rw [norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
  have huS : Summable u := hnorm.of_norm
  let v : ℕ → ℂ := fun n => (-1 : ℂ) ^ n * u n
  have hvS : Summable v := .of_norm <| hnorm.congr fun n => by
    dsimp [v]; rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hinj2 : Function.Injective fun k : ℕ => 2 * k :=
    mul_right_injective₀ (two_ne_zero' ℕ)
  have hinj21 : Function.Injective fun k : ℕ => 2 * k + 1 :=
    (add_left_injective 1).comp hinj2
  have hsplit := tsum_even_add_odd (huS.comp_injective hinj2) (huS.comp_injective hinj21)
  have hsplitA := tsum_even_add_odd (hvS.comp_injective hinj2) (hvS.comp_injective hinj21)
  have heq_even (k : ℕ) : v (2 * k) = u (2 * k) := by
    dsimp [v]; rw [(even_two_mul k).neg_one_pow, one_mul]
  have heq_odd (k : ℕ) : v (2 * k + 1) = -u (2 * k + 1) := by
    dsimp [v]; rw [(odd_two_mul_add_one k).neg_one_pow, neg_one_mul]
  have hodd (k : ℕ) : u (2 * k + 1) = (2 : ℂ) ^ (-s) * u k := by
    have hmul : ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * ((k : ℝ) + 1) := by push_cast; ring
    dsimp [u]
    rw [hmul, Complex.ofReal_mul,
      mul_cpow_ofReal_nonneg (by positivity) (by positivity) (-s), ofReal_ofNat]
  have hζ : ∑' n, u n = riemannZeta s := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]; congr 1; ext n; dsimp [u]
    rw [one_div, ← cpow_neg]; push_cast; rfl
  have h2 : (2 : ℂ) * (2 : ℂ) ^ (-s) = (2 : ℂ) ^ (1 - s) := by
    nth_rw 1 [← cpow_one (2 : ℂ)]; rw [← cpow_add 1 (-s) (two_ne_zero' ℂ)]; congr 1
  have hA : ∑' n, v n = ∑' k, u (2 * k) - ∑' k, u (2 * k + 1) := by
    rw [← hsplitA, tsum_congr heq_even, tsum_congr heq_odd, tsum_neg]; ring
  calc
    ∑' n, v n = ∑' n, u n - 2 * ∑' k, u (2 * k + 1) := by rw [hA, ← hsplit]; ring
    _ = ∑' n, u n - 2 * ((2 : ℂ) ^ (-s) * ∑' k, u k) := by
      rw [tsum_congr hodd, tsum_mul_left]
    _ = (1 - 2 * (2 : ℂ) ^ (-s)) * ∑' n, u n := by ring
    _ = (1 - 2 ^ (1 - s)) * riemannZeta s := by rw [h2, hζ]

/-- Harmonic sums (GAPS entry 6.14 (i); synopsis 6.14, and the first claim of 7.14): let
`λ_k ∈ ℂ`, `μ_k > 0` (countable index), `f ∈ X_{Re s}` and `∑ |λ_k| μ_k^{-Re s} < ∞`. Then
`g(x) = ∑ λ_k f(μ_k x)` converges absolutely for a.e. `x > 0`, `g ∈ X_{Re s}`, and
`𝓜g(s) = Λ(s) 𝓜f(s)` with `Λ(s) = ∑ λ_k μ_k^{-s}`. `E` is complete: without that, the sum of
a.e.-strongly measurable terms need not be a.e. strongly measurable. PK, (4.1.1), p. 118. -/
theorem hasMellin_tsum_smul_comp_mul [CompleteSpace E] {ι : Type*} [Countable ι]
    {lam : ι → ℂ} {μ : ι → ℝ} (hμ : ∀ k, 0 < μ k) {f : ℝ → E} {s : ℂ}
    (hf : MellinConvergent f s) (hΛ : Summable fun k => ‖lam k‖ * μ k ^ (-s.re)) :
    HasMellin (fun x => ∑' k, lam k • f (μ k * x)) s
      ((∑' k, lam k * (μ k : ℂ) ^ (-s)) • mellin f s) := by
  have hterm (k : ι) : IntegrableOn
      (fun t : ℝ => (t : ℂ) ^ (s - 1) • lam k • f (μ k * t)) (Ioi (0 : ℝ)) :=
    ((MellinConvergent.comp_mul_left (hμ k)).mpr hf).const_smul (lam k)
  have hSn : Summable fun k =>
      ∫ (t : ℝ) in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • lam k • f (μ k * t)‖ :=
    (hΛ.mul_right (∫ (t : ℝ) in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • f t‖)).congr fun k =>
      (integral_norm_mellin_const_smul_comp_mul (hμ k) (lam k)).symm
  have hint := integrableOn_tsum_of_summable_integral_norm hterm hSn
  have hcoeff : Summable fun k => lam k * (μ k : ℂ) ^ (-s) :=
    Summable.of_norm <| hΛ.congr fun k => by
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hμ k) (-s), neg_re]
  have hEq : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • ∑' k, lam k • f (μ k * t))
      (fun t : ℝ => ∑' k, (t : ℂ) ^ (s - 1) • lam k • f (μ k * t)) (Ioi (0 : ℝ)) :=
    fun t _ => (tsum_const_smul'' ((t : ℂ) ^ (s - 1))
      (f := fun k => lam k • f (μ k * t))).symm
  refine ⟨?_, ?_⟩
  · rw [MellinConvergent]
    exact (integrableOn_congr_fun hEq measurableSet_Ioi).mpr hint
  · rw [mellin, setIntegral_congr_fun measurableSet_Ioi hEq,
      ← integral_tsum_of_summable_integral_norm hterm hSn]
    simp_rw [integral_mellin_const_smul_comp_mul (hμ _) (lam _)]
    exact hcoeff.tsum_smul_const (mellin f s)

/-- The zeta harmonic sum (GAPS entry 6.14 (i); synopsis 6.14): for `Re s > 1` and
`f ∈ X_{Re s}`, `𝓜[∑_{n ≥ 1} f(nx)](s) = ζ(s) 𝓜f(s)`, with absolute convergence. PK, (4.1.2),
p. 118. -/
theorem hasMellin_tsum_comp_nat_mul [CompleteSpace E] {f : ℝ → E} {s : ℂ} (hs : 1 < s.re)
    (hf : MellinConvergent f s) :
    HasMellin (fun x => ∑' n : ℕ, f ((n + 1) * x)) s (riemannZeta s • mellin f s) := by
  have hμ : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  have hΛ : Summable fun n : ℕ => ‖(1 : ℂ)‖ * ((n : ℝ) + 1) ^ (-s.re) := by
    simp only [norm_one, one_mul]
    exact (Real.summable_nat_rpow.mpr (by linarith : -s.re < -1)).comp_injective
      (add_left_injective 1) |>.congr fun n => by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  have h := hasMellin_tsum_smul_comp_mul (lam := fun _ : ℕ => (1 : ℂ)) hμ hf hΛ
  simp only [one_smul, one_mul] at h
  convert h using 2
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  congr 1
  ext n
  rw [one_div, ← cpow_neg]
  push_cast
  rfl

/-- The alternating harmonic sum (GAPS entry 6.14 (i); synopsis 6.14): for `Re s > 1` and
`f ∈ X_{Re s}`, `𝓜[∑_{n ≥ 1} (-1)^{n-1} f(nx)](s) = (1 - 2^{1-s}) ζ(s) 𝓜f(s)`. PK, (4.1.6),
p. 119. -/
theorem hasMellin_tsum_neg_one_pow_comp_nat_mul [CompleteSpace E] {f : ℝ → E} {s : ℂ}
    (hs : 1 < s.re) (hf : MellinConvergent f s) :
    HasMellin (fun x => ∑' n : ℕ, (-1 : ℂ) ^ n • f ((n + 1) * x)) s
      (((1 - 2 ^ (1 - s)) * riemannZeta s) • mellin f s) := by
  have hμ : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  have hΛ : Summable fun n : ℕ => ‖(-1 : ℂ) ^ n‖ * ((n : ℝ) + 1) ^ (-s.re) := by
    simp only [norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact (Real.summable_nat_rpow.mpr (by linarith : -s.re < -1)).comp_injective
      (add_left_injective 1) |>.congr fun n => by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  have h := hasMellin_tsum_smul_comp_mul (lam := fun n : ℕ => (-1 : ℂ) ^ n) hμ hf hΛ
  convert h using 2
  exact (tsum_neg_one_pow_mul_nat_add_one_cpow_neg hs).symm

/-- Müntz's formula (GAPS entry 6.14 (ii); synopsis 6.14): let `f` be of bounded variation on
`(0, ∞)` with `f(x) = f(0⁺) + O(x^α)` (`α > 0`) as `x → 0⁺` and `f(x) = O(x^{-b})` (`b > 1`) as
`x → ∞`. Then for `0 < Re s < 1`,
`ζ(s) 𝓜f(s) = ∫₀^∞ x^{s-1} (∑_{n ≥ 1} f(nx) - 𝓜f(1)/x) dx`. PK, (4.1.11), p. 120 (derived
formally there; the bounded-variation hypothesis is added). -/
theorem riemannZeta_mul_mellin_eq_integral {f : ℝ → ℂ} {α b : ℝ} {f₀ : ℂ}
    (hα : 0 < α) (hb : 1 < b) (hbv : BoundedVariationOn f (Ioi 0))
    (h0 : (fun x => f x - f₀) =O[𝓝[>] 0] fun x => x ^ α)
    (hinf : f =O[atTop] fun x => x ^ (-b)) {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    riemannZeta s * mellin f s =
      ∫ x : ℝ in Ioi 0, (x : ℂ) ^ (s - 1) * (∑' n : ℕ, f ((n + 1) * x) - mellin f 1 / x) := by
  -- BLOCKED: continuation of the harmonic sum into `0 < Re s < 1` (Müntz). Not in Mathlib.
  sorry

/-- The Bose pair (GAPS entry 6.14 (iii); synopsis 6.14): for `Re s > 1`,
`𝓜[1/(e^x - 1)](s) = Γ(s) ζ(s)`, with absolute convergence. PK, (4.1.2), p. 118. From
lean-DLMF's `DLMF.Zeta.riemannZeta_eq_integral_exp_sub_one` (DLMF 25.5.1). -/
theorem hasMellin_one_div_exp_sub_one {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun x : ℝ => 1 / (cexp x - 1)) s (Gamma s * riemannZeta s) := by
  obtain ⟨hint, hval⟩ := DLMF.Zeta.riemannZeta_eq_integral_exp_sub_one hs
  have hfun : (fun x : ℝ => (x : ℂ) ^ (s - 1) • (1 / (cexp x - 1))) =
      fun x : ℝ => (x : ℂ) ^ (s - 1) / (cexp x - 1) := by
    ext x; rw [smul_eq_mul, mul_one_div]
  have hG : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
  refine ⟨by rw [MellinConvergent, hfun]; exact hint, ?_⟩
  rw [mellin, hfun, hval]
  field_simp

/-- The continued Bose pair on `0 < Re s < 1` (GAPS entry 6.14 (iii); synopsis 6.14):
`𝓜[1/(e^x - 1) - 1/x](s) = Γ(s) ζ(s)`, with absolute convergence. PK, (4.1.3), p. 118. -/
theorem hasMellin_one_div_exp_sub_one_sub_inv {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    HasMellin (fun x : ℝ => 1 / (cexp x - 1) - 1 / x) s (Gamma s * riemannZeta s) := by
  -- BLOCKED: the DLMF identity is only for `Re s > 1`; subtracting `1/x` needs a new tail estimate.
  sorry

/-- The continued Bose pair on `-1 < Re s < 0` (GAPS entry 6.14 (iii); synopsis 6.14):
`𝓜[1/(e^x - 1) - 1/x + 1/2](s) = Γ(s) ζ(s)`, with absolute convergence. PK, (4.1.3),
p. 118. -/
theorem hasMellin_one_div_exp_sub_one_sub_inv_add_half {s : ℂ} (hs₀ : -1 < s.re)
    (hs₁ : s.re < 0) :
    HasMellin (fun x : ℝ => 1 / (cexp x - 1) - 1 / x + 1 / 2) s (Gamma s * riemannZeta s) := by
  -- BLOCKED: same continuation gap as `hasMellin_one_div_exp_sub_one_sub_inv`, one order further.
  sorry

/-- The Fermi pair (GAPS entry 6.14 (iii); synopsis 6.14): for `Re s > 0`, `s ≠ 1`,
`𝓜[1/(e^x + 1)](s) = (1 - 2^{1-s}) Γ(s) ζ(s)`, with absolute convergence. The point `s = 1`
(where the value is `log 2`) is excluded because Mathlib's `riemannZeta 1` is a junk value.
PK, (4.1.6), p. 119. -/
theorem hasMellin_one_div_exp_add_one {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    HasMellin (fun x : ℝ => 1 / (cexp x + 1)) s ((1 - 2 ^ (1 - s)) * Gamma s * riemannZeta s) := by
  obtain ⟨hint, hval⟩ := DLMF.Zeta.riemannZeta_eq_integral_exp_add_one hs hs1
  have hfun : (fun x : ℝ => (x : ℂ) ^ (s - 1) • (1 / (cexp x + 1))) =
      fun x : ℝ => (x : ℂ) ^ (s - 1) / (cexp x + 1) := by
    ext x
    rw [smul_eq_mul, mul_one_div]
  refine ⟨by rw [MellinConvergent, hfun]; exact hint, ?_⟩
  rw [mellin, hfun]
  exact hval.symm

/-- GAPS and Synopsis 6.14. For `t > 0` the series `∑ exp(-π (n+1)² t)` converges. -/
lemma summable_exp_neg_pi_mul_sq {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ => Real.exp (-(Real.pi * (n + 1) ^ 2 * t)) := by
  have hc : -(Real.pi * t) < 0 := by nlinarith [Real.pi_pos, ht]
  refine (Real.summable_exp_nat_mul_of_ge (c := -(Real.pi * t)) hc
    (f := fun i : ℕ => (((i + 1) ^ 2 : ℕ) : ℝ)) ?_).congr fun n => ?_
  · intro i
    have hsq : i + 1 ≤ (i + 1) ^ 2 := by simp [Nat.pow_two]
    exact_mod_cast (Nat.le_succ i).trans hsq
  · congr 1
    push_cast
    ring_nf

/-- GAPS entry 6.14. The comparison series for the theta Mellin transform at `Re w > 1/2`.
Synopsis 6.14. -/
lemma summable_inv_pi_mul_sq_rpow {w : ℂ} (hw : 1 / 2 < w.re) :
    Summable fun n : ℕ => ‖(1 : ℂ)‖ / (Real.pi * (n + 1) ^ 2) ^ w.re := by
  simp only [norm_one, one_div]
  have hpow : Summable fun n : ℕ => ((n : ℝ) + 1) ^ (-(2 * w.re)) :=
    (Real.summable_nat_rpow.mpr (by linarith : -(2 * w.re) < -1)).comp_injective
      (add_left_injective 1) |>.congr fun n => by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  refine (hpow.mul_left (Real.pi ^ (-w.re))).congr fun n => ?_
  have hn : 0 ≤ (n : ℝ) + 1 := by positivity
  rw [← Real.rpow_neg (mul_nonneg Real.pi_pos.le (sq_nonneg ((n : ℝ) + 1)))]
  rw [Real.mul_rpow Real.pi_pos.le (sq_nonneg _)]
  rw [← Real.rpow_natCast_mul hn 2 (-w.re)]
  refine congr_arg (fun t : ℝ => Real.pi ^ (-w.re) * ((n : ℝ) + 1) ^ t) ?_
  ring_nf

/-- GAPS and Synopsis 6.14. One summand of `π^{-w} Γ(w) ζ(2w)`. -/
lemma gamma_div_pi_mul_sq_cpow {w : ℂ} (n : ℕ) :
    Gamma w * (1 : ℂ) / ((Real.pi * (n + 1) ^ 2 : ℝ) : ℂ) ^ w =
      (Real.pi : ℂ) ^ (-w) * Gamma w * (1 / (n + 1 : ℂ) ^ (2 * w)) := by
  set a : ℝ := (n : ℝ) + 1
  have ha : 0 ≤ a := by positivity
  have hsq : 0 ≤ a ^ 2 := sq_nonneg _
  have hreal : (Real.pi * (n + 1) ^ 2 : ℝ) = Real.pi * a ^ 2 := by
    simp only [a]
  rw [hreal, Complex.ofReal_mul, mul_cpow_ofReal_nonneg Real.pi_pos.le hsq]
  have hpow : ((a ^ 2 : ℝ) : ℂ) = ((n : ℂ) + 1) ^ 2 := by
    rw [Complex.ofReal_pow]
    simp only [a]
    push_cast
    ring_nf
  have harg : ((n : ℂ) + 1).arg = 0 := by
    rw [show (n : ℂ) + 1 = (a : ℂ) by simp [a]]
    exact arg_ofReal_of_nonneg ha
  rw [hpow, ← cpow_nat_mul' (x := (n : ℂ) + 1) (n := 2) (y := w)
    (by rw [harg, mul_zero]; exact neg_lt_zero.mpr Real.pi_pos)
    (by rw [harg, mul_zero]; exact Real.pi_pos.le), div_eq_mul_inv, mul_inv, ← cpow_neg]
  ring_nf

/-- The theta pair (GAPS entry 6.14 (iii); synopsis 6.14): with `ψ(x) = ∑_{n ≥ 1} e^{-πn²x}`,
`𝓜ψ(w) = π^{-w} Γ(w) ζ(2w)` for `Re w > 1/2`, i.e. `𝓜ψ(s/2) = π^{-s/2} Γ(s/2) ζ(s)` on
`Re s > 1`, with absolute convergence. PK, (4.1.12), p. 120. -/
theorem hasMellin_tsum_exp_neg_pi_mul_sq {w : ℂ} (hw : 1 / 2 < w.re) :
    HasMellin (fun x : ℝ => ∑' n : ℕ, (Real.exp (-(Real.pi * (n + 1) ^ 2 * x)) : ℂ)) w
      ((Real.pi : ℂ) ^ (-w) * Gamma w * riemannZeta (2 * w)) := by
  set F : ℝ → ℂ := fun x => ∑' n : ℕ, (Real.exp (-(Real.pi * (n + 1) ^ 2 * x)) : ℂ)
  have hs : 0 < w.re := by linarith
  have h2re : (2 * w).re = 2 * w.re := by simp [Complex.mul_re]
  have h2 : 1 < (2 * w).re := by linarith
  have hF : ∀ t ∈ Ioi (0 : ℝ), HasSum (fun n : ℕ =>
      (1 : ℂ) * Real.exp (-(Real.pi * (n + 1) ^ 2) * t)) (F t) := by
    intro t ht
    have hsumC := (Complex.hasSum_ofReal.mpr (summable_exp_neg_pi_mul_sq ht).hasSum)
    rw [Complex.ofReal_tsum] at hsumC
    refine hsumC.congr_fun fun _ => ?_
    rw [one_mul]
    apply congr_arg Complex.ofReal
    apply congr_arg Real.exp
    ring_nf
  have hhs := hasSum_mellin (a := fun _ : ℕ => (1 : ℂ))
    (p := fun n : ℕ => Real.pi * (n + 1) ^ 2) (F := F) (s := w)
    (fun _ => Or.inr (by positivity)) hs hF (summable_inv_pi_mul_sq_rpow hw)
  have hval : mellin F w =
      (Real.pi : ℂ) ^ (-w) * Gamma w * riemannZeta (2 * w) := by
    rw [← hhs.tsum_eq, zeta_eq_tsum_one_div_nat_add_one_cpow h2]
    simp_rw [gamma_div_pi_mul_sq_cpow, tsum_mul_left]
  have hne : mellin F w ≠ 0 := by
    rw [hval]
    exact mul_ne_zero (mul_ne_zero ((cpow_ne_zero_iff).mpr
      (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))) (Gamma_ne_zero_of_re_pos hs))
      (riemannZeta_ne_zero_of_one_lt_re h2)
  refine ⟨?_, hval⟩
  by_contra h
  exact hne (by simpa [mellin] using integral_undef h)

end SFIT.Mellin
