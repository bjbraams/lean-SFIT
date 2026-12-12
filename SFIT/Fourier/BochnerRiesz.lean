/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Fourier.Basic
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Field

/-!
# Bochner–Riesz profiles and radial integrals

For `n = dim V ≥ 1` and `Re a > -1`, the Bochner–Riesz function
`m_a(x) = (1 - ‖x‖²)^a` on the unit ball (`SFIT.Fourier.bochnerRiesz`, with radial profile
`SFIT.Fourier.bochnerRieszProfile`) is integrable, and its Fourier transform at frequency zero is
`π^{n/2} Γ(a+1)/Γ(n/2+a+1)`. The proof integrates in polar coordinates
(`integral_fun_norm_addHaar`), substitutes `u = r²` and evaluates Mathlib's complex beta
integral `Complex.betaIntegral`. The Bessel formula at nonzero frequency is stated.

## Main results

* `SFIT.Fourier.integrableOn_Ioi_pow_smul_profile`, `SFIT.Fourier.integral_Ioi_pow_smul_profile`:
  the radial integral `∫₀^∞ r^{n-1} m_a(r) dr = B(n/2, a+1)/2`.
* `SFIT.Fourier.integrable_bochnerRiesz`, `SFIT.Fourier.integral_bochnerRiesz`,
  `SFIT.Fourier.fourier_bochnerRiesz_zero`.
* `SFIT.Fourier.fourier_bochnerRiesz`: the Bessel formula for `ξ ≠ 0` (admitted).

Synopsis 1.12–1.13, GAPS.md entries 1.12–1.13. Grafakos, Appendix B.5, pp. 577–578.
-/

public noncomputable section

open ContinuousLinearMap MeasureTheory Module Filter Topology Set intervalIntegral
open scoped FourierTransform Real

namespace SFIT.Fourier

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-! ### The radial integral of the Bochner–Riesz profile -/

/-- `2r` times the beta integrand at `r²` is the radial weight `r^{n-1} (1 - r²)^a`.
GAPS 1.12, Synopsis 1.12. -/
private theorem two_mul_smul_one_sub_sq_cpow {n : ℕ} (hn : n ≠ 0) (a : ℂ) {r : ℝ}
    (hr0 : 0 < r) :
    ↑(2 * r) * ((1 / 2 : ℂ) * (↑(r ^ 2) ^ ((n : ℂ) / 2 - 1) * (1 - ↑(r ^ 2)) ^ a)) =
      ↑(r ^ (n - 1)) * (((1 - r ^ 2 : ℝ) : ℂ) ^ a) := by
  have hbase : 1 - ↑(r ^ 2) = ((1 - r ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  have hexp : (n : ℂ) / 2 - 1 = (((n : ℝ) / 2 - 1 : ℝ) : ℂ) := by
    push_cast
    ring
  have hcoef : ↑(2 * r) * (1 / 2) = (r : ℂ) := by
    push_cast
    ring
  have hsq : (r ^ 2) ^ ((n : ℝ) / 2 - 1) = r ^ (2 * ((n : ℝ) / 2 - 1)) := by
    rw [← Real.rpow_natCast r 2]
    exact (Real.rpow_mul hr0.le 2 _).symm
  have hmul : r ^ (1 : ℝ) * r ^ (2 * ((n : ℝ) / 2 - 1)) = r ^ ((n : ℝ) - 1) := by
    rw [← Real.rpow_add hr0]
    congr 1
    ring
  have hcast : ((n : ℝ) - 1) = (↑(n - 1) : ℝ) := by
    rw [← Nat.cast_one, ← Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn)]
  have hpow : r * (r ^ 2) ^ ((n : ℝ) / 2 - 1) = r ^ (n - 1) := by
    have hone : r * (r ^ 2) ^ ((n : ℝ) / 2 - 1) =
        r ^ (1 : ℝ) * (r ^ 2) ^ ((n : ℝ) / 2 - 1) := by
      congr 1
      exact (Real.rpow_one r).symm
    rw [hone, hsq, hmul, hcast, Real.rpow_natCast]
  rw [hbase]
  calc
    ↑(2 * r) * ((1 / 2) * (↑(r ^ 2) ^ ((n : ℂ) / 2 - 1) *
        ((1 - r ^ 2 : ℝ) : ℂ) ^ a)) =
        (↑(2 * r) * (1 / 2)) * ↑(r ^ 2) ^ ((n : ℂ) / 2 - 1) *
          ((1 - r ^ 2 : ℝ) : ℂ) ^ a := by ring
    _ = (r : ℂ) * ↑(r ^ 2) ^ ((n : ℂ) / 2 - 1) *
          ((1 - r ^ 2 : ℝ) : ℂ) ^ a := by rw [hcoef]
    _ = (r : ℂ) * ↑((r ^ 2) ^ ((n : ℝ) / 2 - 1)) *
          ((1 - r ^ 2 : ℝ) : ℂ) ^ a := by
        rw [hexp, ← Complex.ofReal_cpow (sq_nonneg r)]
    _ = ↑(r * (r ^ 2) ^ ((n : ℝ) / 2 - 1)) *
          ((1 - r ^ 2 : ℝ) : ℂ) ^ a := by rw [← Complex.ofReal_mul]
    _ = ↑(r ^ (n - 1)) * ((1 - r ^ 2 : ℝ) : ℂ) ^ a := by rw [hpow]

/-- The substitution `u = r²` on `[0, 1]`: the derivative of `r ↦ r²`. GAPS 1.12. -/
private theorem hasDerivAt_sq_of_mem_Ioo :
    ∀ r ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r :=
  fun r _ => by simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using hasDerivAt_pow 2 r

/-- The substitution `u = r²` on `[0, 1]` is monotone. GAPS 1.12. -/
private theorem two_mul_nonneg_of_mem_Ioo :
    ∀ r ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), 0 ≤ 2 * r := by
  intro r hr
  rw [min_eq_left (zero_le_one : (0 : ℝ) ≤ 1), max_eq_right zero_le_one] at hr
  exact mul_nonneg zero_le_two hr.1.le

/-- The radial weight `r^{n-1} (1 - r²)^a` is interval integrable on `[0, 1]` for `n ≥ 1` and
`Re a > -1` (Synopsis 1.12; `GAPS.md` entry 1.12). -/
theorem intervalIntegrable_pow_smul_one_sub_sq_cpow {n : ℕ} (hn : n ≠ 0) {a : ℂ}
    (ha : -1 < a.re) :
    IntervalIntegrable (fun r : ℝ => (r ^ (n - 1) : ℝ) • (((1 - r ^ 2 : ℝ) : ℂ) ^ a))
      volume 0 1 := by
  let φ : ℝ → ℝ := fun r => r ^ 2
  let g : ℝ → ℂ := fun u =>
    (1 / 2) * ((u : ℂ) ^ ((n : ℂ) / 2 - 1) * (1 - (u : ℂ)) ^ a)
  have hu : 0 < ((n : ℂ) / 2).re := by
    have hcast : (n : ℂ) / 2 = (((n : ℝ) / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.ofReal_re]
    exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) zero_lt_two
  have hv : 0 < (a + 1).re := by
    rw [Complex.add_re, Complex.one_re]
    linarith
  have hβ : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ ((n : ℂ) / 2 - 1) *
      (1 - (x : ℂ)) ^ a) volume 0 1 := by
    simpa [add_sub_cancel_right] using
      Complex.betaIntegral_convergent (u := (n : ℂ) / 2) (v := a + 1) hu hv
  have hg : IntervalIntegrable g volume 0 1 := by
    simpa [g] using hβ.const_mul ((1 : ℂ) / 2)
  have hder := hasDerivAt_sq_of_mem_Ioo
  have hnonneg := two_mul_nonneg_of_mem_Ioo
  have hsub : IntervalIntegrable (fun r => (2 * r) • (g ∘ φ) r) volume 0 1 := by
    rw [integrable_deriv_smul_comp_iff_of_deriv_nonneg (f := φ) (f' := fun r => 2 * r)
      (a := 0) (b := 1) (continuous_pow 2).continuousOn hder hnonneg]
    have hφ0 : φ 0 = 0 := by simp [φ, zero_pow two_ne_zero]
    have hφ1 : φ 1 = 1 := by simp [φ]
    rw [hφ0, hφ1]
    exact hg
  refine hsub.congr_uIoo fun r hr => ?_
  rw [uIoo, inf_of_le_left (zero_le_one : (0 : ℝ) ≤ 1),
    sup_of_le_right zero_le_one] at hr
  have hpt := two_mul_smul_one_sub_sq_cpow hn a hr.1
  dsimp [φ, g] at hpt ⊢
  exact hpt

/-- `∫_0^1 r^{n-1} (1 - r²)^a dr = (1/2) B(n/2, a + 1)` (Synopsis 1.12; `GAPS.md` entry 1.12). -/
theorem intervalIntegral_pow_smul_one_sub_sq_cpow {n : ℕ} (hn : n ≠ 0) {a : ℂ} :
    ∫ r in (0 : ℝ)..1, (r ^ (n - 1) : ℝ) • (((1 - r ^ 2 : ℝ) : ℂ) ^ a) =
      (1 / 2) * Complex.betaIntegral ((n : ℂ) / 2) (a + 1) := by
  let φ : ℝ → ℝ := fun r => r ^ 2
  let g : ℝ → ℂ := fun u =>
    (1 / 2) * ((u : ℂ) ^ ((n : ℂ) / 2 - 1) * (1 - (u : ℂ)) ^ a)
  have hder := hasDerivAt_sq_of_mem_Ioo
  have hnonneg := two_mul_nonneg_of_mem_Ioo
  have hsub := integral_deriv_smul_comp_of_deriv_nonneg (f := φ) (f' := fun r => 2 * r)
    (g := g) (a := 0) (b := 1) (continuous_pow 2).continuousOn hder hnonneg
  have hφ0 : φ 0 = 0 := by simp [φ, zero_pow two_ne_zero]
  have hφ1 : φ 1 = 1 := by simp [φ]
  rw [hφ0, hφ1] at hsub
  have hcong : ∫ r in (0 : ℝ)..1, (r ^ (n - 1) : ℝ) • (((1 - r ^ 2 : ℝ) : ℂ) ^ a) =
      ∫ r in (0 : ℝ)..1, (2 * r) • (g ∘ φ) r := by
    refine integral_congr_uIoo fun r hr => ?_
    rw [uIoo, inf_of_le_left (zero_le_one : (0 : ℝ) ≤ 1),
      sup_of_le_right zero_le_one] at hr
    have hpt := (two_mul_smul_one_sub_sq_cpow hn a hr.1).symm
    dsimp [φ, g] at hpt ⊢
    exact hpt
  rw [hcong, hsub]
  dsimp only [g]
  rw [intervalIntegral.integral_const_mul, Complex.betaIntegral, add_sub_cancel_right]

/-- The weighted profile is integrable on `(0, ∞)` (Synopsis 1.12; `GAPS.md` entry 1.12). -/
theorem integrableOn_Ioi_pow_smul_profile {n : ℕ} (hn : n ≠ 0) {a : ℂ} (ha : -1 < a.re) :
    IntegrableOn (fun y : ℝ => y ^ (n - 1) • bochnerRieszProfile a y) (Ioi 0) := by
  let f : ℝ → ℂ := fun y => y ^ (n - 1) • bochnerRieszProfile a y
  have hopen : IntegrableOn f (Ioo 0 1) := by
    have hint := intervalIntegrable_pow_smul_one_sub_sq_cpow hn ha
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hint
    refine hint.congr_fun (fun y hy => ?_) measurableSet_Ioo
    dsimp [f, bochnerRieszProfile]
    rw [ite_eq_left hy.2]
  have hclosed : IntegrableOn f (Ici 1) := by
    refine integrableOn_zero.congr_fun (fun y hy => ?_) measurableSet_Ici
    dsimp [f, bochnerRieszProfile]
    rw [ite_eq_right (not_lt.mpr hy)]
    exact (mul_zero _).symm
  have hcover : Ioo (0 : ℝ) 1 ∪ Ici 1 = Ioi 0 := by
    ext y
    constructor
    · rintro (hy | hy)
      · exact hy.1
      · exact lt_of_lt_of_le (zero_lt_one : (0 : ℝ) < 1) (mem_Ici.mp hy)
    · intro hy
      rcases lt_or_ge y 1 with h | h
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr h
  rw [← hcover]
  exact hopen.union hclosed

/-- `∫_{0}^{∞} r^{n-1} (1 - r²)_+^a dr = (1/2) B(n/2, a + 1)`
(Synopsis 1.12; `GAPS.md` entry 1.12). -/
theorem integral_Ioi_pow_smul_profile {n : ℕ} (hn : n ≠ 0) {a : ℂ} (ha : -1 < a.re) :
    ∫ y in Ioi (0 : ℝ), y ^ (n - 1) • bochnerRieszProfile a y =
      (1 / 2) * Complex.betaIntegral ((n : ℂ) / 2) (a + 1) := by
  let f : ℝ → ℂ := fun y => y ^ (n - 1) • bochnerRieszProfile a y
  have hIoi0 : IntegrableOn f (Ioi 0) := integrableOn_Ioi_pow_smul_profile hn ha
  have hIoi1 : IntegrableOn f (Ioi 1) := by
    refine integrableOn_zero.congr_fun (fun y hy => ?_) measurableSet_Ioi
    dsimp [f, bochnerRieszProfile]
    rw [ite_eq_right (not_lt.mpr hy.le)]
    exact (mul_zero _).symm
  have hzero : ∫ y in Ioi 1, f y = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy => by
      dsimp [f, bochnerRieszProfile]
      rw [ite_eq_right (not_lt.mpr hy.le)]
      exact mul_zero _
  have heq : ∫ y in (0 : ℝ)..1, f y =
      ∫ y in (0 : ℝ)..1, (y ^ (n - 1) : ℝ) • (((1 - y ^ 2 : ℝ) : ℂ) ^ a) := by
    refine integral_congr_uIoo fun y hy => ?_
    rw [uIoo, inf_of_le_left (zero_le_one : (0 : ℝ) ≤ 1),
      sup_of_le_right zero_le_one] at hy
    dsimp [f, bochnerRieszProfile]
    rw [ite_eq_left hy.2]
  rw [← integral_interval_add_Ioi hIoi0 hIoi1, hzero, add_zero, heq,
    intervalIntegral_pow_smul_one_sub_sq_cpow hn]

/-! ### Bochner–Riesz functions and the Bessel function `J₀` -/

/-- **Integrability of the Bochner–Riesz function** (Synopsis 1.12; `GAPS.md` entry 1.12): for
`Re a > -1`, `m_a = (1 - ‖x‖²)_+^a` is integrable on `V`. Grafakos, *Classical Fourier
Analysis*, Appendix B.5, p. 578. -/
theorem integrable_bochnerRiesz {a : ℂ} (ha : -1 < a.re) :
    Integrable (bochnerRiesz (V := V) a) := by
  obtain hV | hV := subsingleton_or_nontrivial V
  · exact integrable_of_subsingleton _
  · have : Nontrivial V := hV
    have hn : finrank ℝ V ≠ 0 := (Module.finrank_pos (R := ℝ) (M := V)).ne'
    rw [funext (bochnerRiesz_eq_bochnerRieszProfile a),
      integrable_fun_norm_addHaar (volume : Measure V)]
    exact integrableOn_Ioi_pow_smul_profile hn ha

/-- **Fourier transform of the Bochner–Riesz function** (Synopsis 1.12(a); `GAPS.md`
entry 1.12): for `Re a > -1` and `ξ ≠ 0`,
`𝓕 m_a(ξ) = Γ(a+1) π^{-a} J_{n/2+a}(2π‖ξ‖) ‖ξ‖^{-n/2-a}`, `n = dim V ≥ 1`. For `a = 0` this is
the transform of the indicator of the unit ball. Grafakos, *Classical Fourier Analysis*,
Appendix B.5, pp. 577–578; for `n = 1`, Oberhettinger, Table I, entry 2.8, p. 8. -/
theorem fourier_bochnerRiesz [Nontrivial V] {a : ℂ} (ha : -1 < a.re) {ξ : V} (hξ : ξ ≠ 0) :
    𝓕 (bochnerRiesz (V := V) a) ξ = Complex.Gamma (a + 1) / (π : ℂ) ^ a *
      Complex.besselJ ((finrank ℝ V : ℂ) / 2 + a) (2 * π * ‖ξ‖) /
        (‖ξ‖ : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + a) := by
  -- BLOCKED: the Hankel formula needs a Sonine identity. The imported module
  -- `DLMF.Bessel.Basic.Definitions` defines `besselJ` and does not contain this transform.
  sorry

/-- Cancelling the unit-ball volume against the beta value (Synopsis 1.12; `GAPS.md` entry 1.12). -/
theorem bochnerRiesz_gamma_factor {n : ℕ} (hn : n ≠ 0) {a : ℂ} (ha : -1 < a.re) :
    (n : ℂ) *
        (((Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1) : ℝ) : ℂ) *
          (1 / 2 * (Complex.Gamma ((n : ℂ) / 2) * Complex.Gamma (a + 1) /
            Complex.Gamma ((n : ℂ) / 2 + (a + 1))))) =
      (π : ℂ) ^ ((n : ℂ) / 2) * Complex.Gamma (a + 1) /
        Complex.Gamma ((n : ℂ) / 2 + a + 1) := by
  have hhalf : (n : ℝ) / 2 ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hn) two_ne_zero
  have hΓadd := Real.Gamma_add_one hhalf
  have hdiv := Complex.ofReal_div (Real.pi ^ ((n : ℝ) / 2))
    (Real.Gamma ((n : ℝ) / 2 + 1))
  have hmul := Complex.ofReal_mul ((n : ℝ) / 2) (Real.Gamma ((n : ℝ) / 2))
  have hΓ : Complex.Gamma ((n : ℂ) / 2) = (Real.Gamma ((n : ℝ) / 2) : ℂ) := by
    have hc : (n : ℂ) / 2 = (((n : ℝ) / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hc, Complex.Gamma_ofReal]
  have hcast : (↑((n : ℝ) / 2) : ℂ) = (n : ℂ) / 2 := by
    rw [Complex.ofReal_div]
    push_cast
    ring
  have hπ : ((Real.pi ^ ((n : ℝ) / 2) : ℝ) : ℂ) = (π : ℂ) ^ ((n : ℂ) / 2) := by
    rw [Complex.ofReal_cpow Real.pi_nonneg]
    congr 1
  have hsum : (n : ℂ) / 2 + (a + 1) = (n : ℂ) / 2 + a + 1 := by ring
  have hnpos : 0 < (n : ℝ) / 2 :=
    div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) zero_lt_two
  have hΓpos : 0 < ((n : ℂ) / 2).re := by
    rw [← hcast, Complex.ofReal_re]
    exact hnpos
  have hne1 : (n : ℂ) / 2 ≠ 0 := by
    rw [← hcast]
    exact Complex.ofReal_ne_zero.mpr hhalf
  have hneΓ : Complex.Gamma ((n : ℂ) / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hΓpos
  have hneΓR : (Real.Gamma ((n : ℝ) / 2) : ℂ) ≠ 0 := by
    rw [← hΓ]
    exact hneΓ
  have hneΓ2 : Complex.Gamma ((n : ℂ) / 2 + a + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by
      rw [Complex.add_re, Complex.add_re, ← hcast, Complex.ofReal_re, Complex.one_re]
      linarith [ha, hnpos])
  rw [hdiv, hΓadd, hmul, hΓ, hπ, hsum, hcast]
  field [hne1, hneΓR, hneΓ2]

/-- `∫ m_a = π^{n/2} Γ(a+1) / Γ(n/2 + a + 1)` (Synopsis 1.12; `GAPS.md` entry 1.12). -/
theorem integral_bochnerRiesz {a : ℂ} (ha : -1 < a.re) :
    ∫ x, bochnerRiesz (V := V) a x =
      (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) * Complex.Gamma (a + 1) /
        Complex.Gamma ((finrank ℝ V : ℂ) / 2 + a + 1) := by
  obtain hV | hV := subsingleton_or_nontrivial V
  · rw [integral_eq_apply_zero_of_subsingleton, bochnerRiesz_zero_apply,
      Module.finrank_zero_of_subsingleton (R := ℝ) (M := V),
      Nat.cast_zero, zero_div, Complex.cpow_zero, one_mul, zero_add]
    have hΓ : Complex.Gamma (a + 1) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by
        rw [Complex.add_re, Complex.one_re]
        linarith)
    exact (div_self hΓ).symm
  · have : Nontrivial V := hV
    let n := finrank ℝ V
    have hn : n ≠ 0 := (Module.finrank_pos (R := ℝ) (M := V)).ne'
    have hn_def : n = finrank ℝ V := rfl
    rw [funext (bochnerRiesz_eq_bochnerRieszProfile a),
      integral_fun_norm_addHaar (volume : Measure V), ← hn_def]
    have hIoi := integral_Ioi_pow_smul_profile hn ha
    rw [hIoi, volume_real_unitBall, ← hn_def, nsmul_eq_mul, RCLike.real_smul_eq_coe_mul,
      Complex.betaIntegral_eq_Gamma_mul_div _ _
        (by
          have hcast : (n : ℂ) / 2 = (((n : ℝ) / 2 : ℝ) : ℂ) := by
            push_cast
            ring
          rw [hcast, Complex.ofReal_re]
          exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) zero_lt_two)
        (by rw [Complex.add_re, Complex.one_re]; linarith)]
    exact bochnerRiesz_gamma_factor hn ha

/-- **The Bochner–Riesz transform at the origin** (Synopsis 1.12(a)): for `Re a > -1`,
`∫ m_a = π^{n/2} Γ(a+1)/Γ(n/2+a+1)`; for `a = 0` this is the volume `π^{n/2}/Γ(n/2+1)` of the
unit ball. Grafakos, *Classical Fourier Analysis*, Appendix B.5, p. 578. GAPS 1.12. -/
theorem fourier_bochnerRiesz_zero {a : ℂ} (ha : -1 < a.re) :
    𝓕 (bochnerRiesz (V := V) a) 0 = (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) *
      Complex.Gamma (a + 1) / Complex.Gamma ((finrank ℝ V : ℂ) / 2 + a + 1) := by
  rw [← integral_bochnerRiesz ha, Real.fourier_eq']
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp
  rw [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]

/-- **The improper Fourier transform of `J₀(2πx)`** (Synopsis 1.12(b); `GAPS.md` entry 1.12):
for `|ξ| ≠ 1`, `lim_{R→∞} ∫_{-R}^{R} J₀(2πx) e^{-2πixξ} dx` is `π⁻¹ (1 - ξ²)^{-1/2}` for
`|ξ| < 1` and `0` for `|ξ| > 1`. The integral is not absolutely convergent. Davies, *Integral
Transforms and Their Applications*, §7.1, example (iv), p. 115. -/
theorem tendsto_intervalIntegral_besselJ_zero_fourier {ξ : ℝ} (hξ : |ξ| ≠ 1) :
    Tendsto (fun R : ℝ => ∫ x in -R..R,
        Complex.exp (-(2 * π * Complex.I * x * ξ)) * Complex.besselJ 0 (2 * π * x))
      atTop (𝓝 (if |ξ| < 1 then ((π * Real.sqrt (1 - ξ ^ 2))⁻¹ : ℂ) else 0)) := by
  -- BLOCKED: the discontinuous Weber integral of `J₀` is not in Mathlib, and the imported
  -- `DLMF.Bessel.Basic.Definitions` does not contain it.
  sorry

end SFIT.Fourier
