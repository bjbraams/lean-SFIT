/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Fourier.Basic
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.Convolution
public import DLMF.Bessel.Basic.Definitions
public import Mathlib.Probability.Distributions.Beta
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Field

/-!
# Classical Fourier pairs: Bessel, Macdonald, Poisson, hyperbolic and elementary

In the normalization `𝓕 f (ξ) = ∫ e^{-2πi⟪x, ξ⟫} f(x) dx`, `n = dim V`:

* (Synopsis 1.12) the Bochner–Riesz functions `m_a = (1 - ‖x‖²)_+^a`, `Re a > -1`:
  `𝓕 m_a(ξ) = Γ(a+1) π^{-a} J_{n/2+a}(2π‖ξ‖) ‖ξ‖^{-n/2-a}` for `ξ ≠ 0`, with value
  `π^{n/2} Γ(a+1)/Γ(n/2+a+1)` at `0`; the improper transform of `J₀(2πx)` on `ℝ`;
* (Synopsis 1.14) `𝓕[(1 + x²)^{-ν-1/2}](ξ) = 2π^{ν+1/2} Γ(ν+1/2)⁻¹ |ξ|^ν K_ν(2π|ξ|)`, as a
  Lebesgue integral for `Re ν > 0` and as an improper integral for `-1/2 < Re ν ≤ 0`, with
  lean-DLMF's Macdonald function `DLMF.Bessel.besselK`;
* (Synopsis 1.13) `𝓕(e^{-2π‖x‖}) = Γ((n+1)/2) π^{-(n+1)/2} (1 + ‖ξ‖²)^{-(n+1)/2}`, and the
  Poisson kernel: `∫ P_t = 1`, `𝓕 P_t = e^{-2πt‖ξ‖}`, `P_s * P_t = P_{s+t}`;
* (Synopsis 1.15) `𝓕(sech^ν πx)(ξ) = 2^{ν-1} (π Γ(ν))⁻¹ Γ(ν/2 + iξ) Γ(ν/2 - iξ)` and
  `𝓕[sin πa / (2(cosh πx + cos πa))](ξ) = sinh 2πaξ / sinh 2πξ`;
* (Synopsis 1.16) `𝓕 1_{[-1,1]}(ξ) = 2 sinc(2πξ)` and `𝓕 (1 - |x|)_+ (ξ) = sinc(πξ)²`.

The integrability statements are proved, as are the value of the Bochner–Riesz transform at `0`
and `∫ P_t = 1`. The transforms of `1_{[-1, 1]}` and of the triangle are proved by direct
integration; the remaining transform identities are admitted.

`GAPS.md` entries 1.12 and 1.13. Grafakos, *Classical Fourier Analysis*, Appendix B.5,
pp. 577–578, Exercise 2.2.11(b), p. 118, Exercises 2.4.4 and 2.4.6, pp. 143–144;
Oberhettinger, *Tables of Fourier Transforms*, Table I, entries 2.7 and 2.8, p. 8, and 7.1, 7.5,
7.7, p. 33; Davies, *Integral Transforms and Their Applications*, §7.1, example (iv), p. 115;
Stein–Shakarchi, *Fourier Analysis*, Exercise 2, pp. 161–162, and Problem 3(c), p. 171.
-/

public noncomputable section

open ContinuousLinearMap MeasureTheory Module Filter Topology Set intervalIntegral
open scoped Convolution FourierTransform Real

namespace SFIT.Fourier

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Radial profile of the Bochner–Riesz function: `(1 - r²)^a` for `r < 1` and `0` otherwise
(Synopsis 1.12; `GAPS.md` entry 1.12). -/
def bochnerRieszProfile (a : ℂ) (r : ℝ) : ℂ :=
  if r < 1 then ((1 - r ^ 2 : ℝ) : ℂ) ^ a else 0

/-- On a subsingleton Euclidean space the Lebesgue measure of the whole space is `1`
(Synopsis 1.12; `GAPS.md` entry 1.12). -/
theorem volume_real_univ_of_subsingleton [Subsingleton V] :
    (volume : Measure V).real Set.univ = 1 := by
  haveI : IsEmpty (Fin (finrank ℝ V)) := by
    rw [Module.finrank_zero_of_subsingleton (R := ℝ) (M := V)]
    infer_instance
  let b := (stdOrthonormalBasis ℝ V).toBasis
  have hpara : parallelepiped (b : Fin (finrank ℝ V) → V) = ({0} : Set V) := by
    ext x
    simp only [mem_parallelepiped_iff, mem_singleton_iff]
    constructor
    · rintro ⟨t, _, rfl⟩
      simp [Finset.univ_eq_empty]
    · intro hx
      refine ⟨0, ?_, ?_⟩
      · simp [mem_Icc]
      · simp [hx, Finset.univ_eq_empty]
  have huniv : (Set.univ : Set V) = {0} := Set.univ_nonempty.eq_zero
  have hvol : (volume : Measure V) = b.addHaar := rfl
  rw [measureReal_def, hvol, huniv, ← hpara, Basis.addHaar_self, ENNReal.toReal_one]

/-- Real volume of the unit ball, `π^{n/2} / Γ(n/2 + 1)` (Synopsis 1.12; `GAPS.md` entry 1.12). -/
theorem volume_real_unitBall [Nontrivial V] :
    (volume : Measure V).real (Metric.ball (0 : V) 1) =
      Real.pi ^ ((finrank ℝ V : ℝ) / 2) / Real.Gamma ((finrank ℝ V : ℝ) / 2 + 1) := by
  rw [measureReal_def, InnerProductSpace.volume_ball (0 : V) 1, ENNReal.ofReal_one, one_pow,
    one_mul]
  have hΓ : 0 < Real.Gamma ((finrank ℝ V : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hnn : 0 ≤ √π ^ finrank ℝ V / Real.Gamma ((finrank ℝ V : ℝ) / 2 + 1) :=
    div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) hΓ.le
  rw [ENNReal.toReal_ofReal hnn, ← Real.rpow_natCast, Real.sqrt_eq_rpow,
    ← Real.rpow_mul Real.pi_nonneg]
  congr 1
  ring

/-- `2r` times the beta integrand at `r²` is the radial weight `r^{n-1} (1 - r²)^a`
(Synopsis 1.12; `GAPS.md` entry 1.12). -/
theorem two_mul_smul_one_sub_sq_cpow {n : ℕ} (hn : n ≠ 0) (a : ℂ) {r : ℝ} (hr0 : 0 < r)
    (_hr1 : r < 1) :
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
  have hder : ∀ r ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt φ (2 * r) r := by
    intro r _
    simpa [φ, pow_one] using hasDerivAt_pow 2 r
  have hnonneg : ∀ r ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), 0 ≤ 2 * r := by
    intro r hr
    rw [min_eq_left (zero_le_one : (0 : ℝ) ≤ 1), max_eq_right zero_le_one] at hr
    exact mul_nonneg zero_le_two hr.1.le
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
  have hpt := two_mul_smul_one_sub_sq_cpow hn a hr.1 hr.2
  dsimp [φ, g] at hpt ⊢
  exact hpt

/-- `∫_0^1 r^{n-1} (1 - r²)^a dr = (1/2) B(n/2, a + 1)` (Synopsis 1.12; `GAPS.md` entry 1.12). -/
theorem intervalIntegral_pow_smul_one_sub_sq_cpow {n : ℕ} (hn : n ≠ 0) {a : ℂ}
    (ha : -1 < a.re) :
    ∫ r in (0 : ℝ)..1, (r ^ (n - 1) : ℝ) • (((1 - r ^ 2 : ℝ) : ℂ) ^ a) =
      (1 / 2) * Complex.betaIntegral ((n : ℂ) / 2) (a + 1) := by
  let φ : ℝ → ℝ := fun r => r ^ 2
  let g : ℝ → ℂ := fun u =>
    (1 / 2) * ((u : ℂ) ^ ((n : ℂ) / 2 - 1) * (1 - (u : ℂ)) ^ a)
  have hder : ∀ r ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt φ (2 * r) r := by
    intro r _
    simpa [φ, pow_one] using hasDerivAt_pow 2 r
  have hnonneg : ∀ r ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), 0 ≤ 2 * r := by
    intro r hr
    rw [min_eq_left (zero_le_one : (0 : ℝ) ≤ 1), max_eq_right zero_le_one] at hr
    exact mul_nonneg zero_le_two hr.1.le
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
    have hpt := (two_mul_smul_one_sub_sq_cpow hn a hr.1 hr.2).symm
    dsimp [φ, g] at hpt ⊢
    exact hpt
  rw [hcong, hsub]
  dsimp only [g]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  rw [Complex.betaIntegral]
  simp only [add_sub_cancel_right]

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
      · exact lt_of_lt_of_le zero_lt_one hy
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
    intervalIntegral_pow_smul_one_sub_sq_cpow hn ha]

/-- `∫_0^1 t^{a-1} (1 - t)^{b-1} dt = B(a, b)` (Synopsis 1.13; `GAPS.md` entry 1.13). -/
theorem intervalIntegral_rpow_mul_one_sub_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) =
      ProbabilityTheory.beta a b := by
  rw [ProbabilityTheory.beta_eq_betaIntegralReal a b ha hb, Complex.betaIntegral,
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have hf : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((a : ℂ) - 1) *
      (1 - (t : ℂ)) ^ ((b : ℂ) - 1)) (Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    simpa using Complex.betaIntegral_convergent (u := a) (v := b)
      (by simpa using ha) (by simpa using hb)
  rw [← RCLike.re_eq_complex_re, ← integral_re hf]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  have ht0 : 0 < t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have hsub : (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) := by
    push_cast
    ring
  have ha1 : (a : ℂ) - 1 = ↑(a - 1) := by
    push_cast
    ring
  have hb1 : (b : ℂ) - 1 = ↑(b - 1) := by
    push_cast
    ring
  rw [ha1, hb1, hsub, ← Complex.ofReal_cpow ht0.le,
    ← Complex.ofReal_cpow (sub_nonneg.mpr ht1), ← Complex.ofReal_mul]
  exact (RCLike.ofReal_re _).symm

/-- The map `u ↦ u / (u + 1)` sends `(0, ∞)` onto `(0, 1)`
(Synopsis 1.13; `GAPS.md` entry 1.13). -/
theorem image_div_add_one_Ioi :
    (fun u : ℝ => u / (u + 1)) '' Ioi 0 = Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu0 : (0 : ℝ) < u := hu
    have hden : 0 < u + 1 := by linarith
    refine ⟨div_pos hu0 hden, ?_⟩
    rw [div_lt_one hden]
    linarith
  · intro hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    have hne : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.ne.symm
    refine ⟨x / (1 - x), div_pos hx0 (sub_pos.mpr hx1), ?_⟩
    have hden : x / (1 - x) + 1 = 1 / (1 - x) := by
      rw [div_add_one hne]
      congr 1
      ring
    dsimp
    rw [hden, div_div_div_eq, mul_one]
    exact mul_div_cancel_right₀ x hne

/-- The chart `u ↦ u/(u+1)` multiplies the beta integrand by the derivative factor
(Synopsis 1.13; `GAPS.md` entry 1.13). -/
theorem mul_div_add_one_rpow {a b u : ℝ} (hu : 0 < u) :
    (1 / (u + 1) ^ 2) * ((u / (u + 1)) ^ (a - 1) * (1 / (u + 1)) ^ (b - 1)) =
      u ^ (a - 1) * (1 + u) ^ (-(a + b)) := by
  have hden : 0 < u + 1 := by linarith
  have h2 : 1 / (u + 1) ^ 2 = (u + 1) ^ (-(2 : ℝ)) := by
    rw [one_div, ← Real.rpow_natCast (u + 1) 2, ← Real.rpow_neg hden.le]
    have htwo : (↑(2 : ℕ) : ℝ) = (2 : ℝ) := by norm_cast
    rw [htwo]
  have hneg (c : ℝ) : 1 / (u + 1) ^ c = (u + 1) ^ (-c) := by
    rw [one_div, ← Real.rpow_neg hden.le]
  have hstep : (u + 1) ^ (-(2 : ℝ)) * (u ^ (a - 1) / (u + 1) ^ (a - 1) *
        (1 / (u + 1) ^ (b - 1))) =
      (u + 1) ^ (-(2 : ℝ)) * (u ^ (a - 1) * (u + 1) ^ (-(a - 1)) *
        (u + 1) ^ (-(b - 1))) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hden.le, hneg (b - 1)]
  have hmove : (u + 1) ^ (-(2 : ℝ)) * (u ^ (a - 1) * (u + 1) ^ (-(a - 1)) *
        (u + 1) ^ (-(b - 1))) =
      u ^ (a - 1) * ((u + 1) ^ (-(2 : ℝ)) * (u + 1) ^ (-(a - 1)) *
        (u + 1) ^ (-(b - 1))) := by ring
  have hpow : (u + 1) ^ (-(2 : ℝ)) * (u + 1) ^ (-(a - 1)) * (u + 1) ^ (-(b - 1)) =
      (u + 1) ^ (-(a + b)) := by
    rw [← Real.rpow_add hden, ← Real.rpow_add hden]
    congr 1
    ring
  calc
    (1 / (u + 1) ^ 2) * ((u / (u + 1)) ^ (a - 1) * (1 / (u + 1)) ^ (b - 1)) =
        (u + 1) ^ (-(2 : ℝ)) * (u ^ (a - 1) / (u + 1) ^ (a - 1) *
          (1 / (u + 1) ^ (b - 1))) := by
        rw [h2, Real.div_rpow hu.le hden.le, Real.div_rpow zero_le_one hden.le, Real.one_rpow]
    _ = u ^ (a - 1) * ((u + 1) ^ (-(2 : ℝ)) * (u + 1) ^ (-(a - 1)) *
          (u + 1) ^ (-(b - 1))) := by rw [hstep, hmove]
    _ = u ^ (a - 1) * (u + 1) ^ (-(a + b)) := by rw [hpow]
    _ = u ^ (a - 1) * (1 + u) ^ (-(a + b)) := by rw [add_comm u 1]

/-- `∫_0^∞ u^{a-1} (1 + u)^{-(a+b)} du = B(a, b)` (Synopsis 1.13; `GAPS.md` entry 1.13). -/
theorem integral_rpow_mul_one_add_rpow_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ u in Ioi (0 : ℝ), u ^ (a - 1) * (1 + u) ^ (-(a + b)) =
      ProbabilityTheory.beta a b := by
  let f : ℝ → ℝ := fun u => u / (u + 1)
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivWithinAt f (1 / (u + 1) ^ 2) (Ioi 0) u := by
    intro u hu
    have hu0 : (0 : ℝ) < u := hu
    have hne : u + 1 ≠ 0 := by linarith
    have hd := (hasDerivAt_id u).div ((hasDerivAt_id u).add_const (1 : ℝ)) hne
    dsimp [id] at hd
    have hval : (1 * (u + 1) - u * 1) / (u + 1) ^ 2 = 1 / (u + 1) ^ 2 := by
      congr 1
      ring
    rw [hval] at hd
    exact hd.hasDerivWithinAt
  have hinj : InjOn f (Ioi 0) := by
    intro u hu v hv huv
    have hu0 : (0 : ℝ) < u := hu
    have hv0 : (0 : ℝ) < v := hv
    have hu' : u + 1 ≠ 0 := by linarith
    have hv' : v + 1 ≠ 0 := by linarith
    rw [div_eq_div_iff hu' hv'] at huv
    linarith
  have hint := integral_image_eq_integral_abs_deriv_smul (f := f)
    (f' := fun u => 1 / (u + 1) ^ 2) measurableSet_Ioi hderiv hinj
    (fun x => x ^ (a - 1) * (1 - x) ^ (b - 1))
  rw [image_div_add_one_Ioi] at hint
  have hbeta : ∫ x in Ioo (0 : ℝ) 1, x ^ (a - 1) * (1 - x) ^ (b - 1) =
      ProbabilityTheory.beta a b := by
    rw [← intervalIntegral_rpow_mul_one_sub_rpow ha hb,
      intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
  rw [← hbeta, hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu0 : (0 : ℝ) < u := hu
  have hden : 0 < u + 1 := by linarith
  rw [abs_of_pos (by positivity : 0 < 1 / (u + 1) ^ 2), smul_eq_mul]
  have hsub : 1 - f u = 1 / (u + 1) := by
    dsimp [f]
    nth_rw 1 [← div_self hden.ne']
    rw [div_sub_div_same]
    congr 1
    ring
  rw [hsub]
  dsimp [f]
  exact (mul_div_add_one_rpow hu0).symm

/-- `∫_0^∞ r^{s-1} (1 + r²)^{-p/2} dr = B(s/2, (p - s)/2) / 2`
(Synopsis 1.13; `GAPS.md` entry 1.13). -/
theorem integral_rpow_mul_one_add_sq_rpow_Ioi {s p : ℝ} (hs : 0 < s) (hp : s < p) :
    ∫ r in Ioi (0 : ℝ), r ^ (s - 1) * (1 + r ^ 2) ^ (-(p / 2)) =
      ProbabilityTheory.beta (s / 2) ((p - s) / 2) / 2 := by
  have ha : 0 < s / 2 := by positivity
  have hb : 0 < (p - s) / 2 := by positivity
  have hsecond := integral_rpow_mul_one_add_rpow_Ioi ha hb
  have hsum : s / 2 + (p - s) / 2 = p / 2 := by ring
  rw [hsum] at hsecond
  have hsub := integral_comp_rpow_Ioi_of_pos (p := (2 : ℝ))
    (g := fun u => u ^ (s / 2 - 1) * (1 + u) ^ (-(p / 2))) zero_lt_two
  have heq : ∫ r in Ioi (0 : ℝ), (2 * r ^ ((2 : ℝ) - 1)) •
      ((r ^ (2 : ℝ)) ^ (s / 2 - 1) * (1 + r ^ (2 : ℝ)) ^ (-(p / 2))) =
      ∫ r in Ioi (0 : ℝ), 2 * (r ^ (s - 1) * (1 + r ^ 2) ^ (-(p / 2))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [smul_eq_mul]
    have hr0 : 0 < r := hr
    have hone : r ^ ((2 : ℝ) - 1) = r := by
      have hsub : (2 : ℝ) - 1 = 1 := by ring
      rw [hsub, Real.rpow_one]
    have hsq : (r ^ (2 : ℝ)) ^ (s / 2 - 1) = r ^ ((2 : ℝ) * (s / 2 - 1)) :=
      (Real.rpow_mul hr0.le 2 _).symm
    have hpow : r * (r ^ (2 : ℝ)) ^ (s / 2 - 1) = r ^ (s - 1) := by
      have hjoin : r * (r ^ (2 : ℝ)) ^ (s / 2 - 1) =
          r ^ (1 : ℝ) * (r ^ (2 : ℝ)) ^ (s / 2 - 1) := by
        congr 1
        exact (Real.rpow_one r).symm
      rw [hjoin, hsq, ← Real.rpow_add hr0]
      congr 1
      ring
    calc
      2 * r ^ ((2 : ℝ) - 1) *
            ((r ^ (2 : ℝ)) ^ (s / 2 - 1) * (1 + r ^ (2 : ℝ)) ^ (-(p / 2))) =
          2 * r * ((r ^ (2 : ℝ)) ^ (s / 2 - 1) *
            (1 + r ^ (2 : ℝ)) ^ (-(p / 2))) := by rw [hone]
      _ = 2 * (r * (r ^ (2 : ℝ)) ^ (s / 2 - 1) *
            (1 + r ^ (2 : ℝ)) ^ (-(p / 2))) := by ring
      _ = 2 * (r ^ (s - 1) * (1 + r ^ 2) ^ (-(p / 2))) := by
        have htwo : r ^ (2 : ℝ) = r ^ 2 := by
          have hc : (2 : ℝ) = (↑(2 : ℕ) : ℝ) := by norm_cast
          rw [hc, Real.rpow_natCast]
        rw [hpow, htwo]
  rw [heq, MeasureTheory.integral_const_mul] at hsub
  rw [eq_div_iff two_ne_zero, mul_comm]
  exact hsub.trans hsecond

/-! ### Bochner–Riesz functions and the Bessel function `J₀` -/

/-- **Integrability of the Bochner–Riesz function** (Synopsis 1.12; `GAPS.md` entry 1.12): for
`Re a > -1`, `m_a = (1 - ‖x‖²)_+^a` is integrable on `V`. Grafakos, *Classical Fourier
Analysis*, Appendix B.5, p. 577. -/
theorem integrable_bochnerRiesz {a : ℂ} (ha : -1 < a.re) :
    Integrable (bochnerRiesz (V := V) a) := by
  obtain hV | hV := subsingleton_or_nontrivial V
  · haveI : Subsingleton V := hV
    haveI : CompactSpace V := Subsingleton.compactSpace
    haveI : IsFiniteMeasure (volume : Measure V) := CompactSpace.isFiniteMeasure
    exact Integrable.of_subsingleton
  · haveI : Nontrivial V := hV
    have hn : finrank ℝ V ≠ 0 := (Module.finrank_pos (R := ℝ) (M := V)).ne'
    have hrad : ∀ x : V, bochnerRiesz a x = bochnerRieszProfile a ‖x‖ := by
      intro x
      by_cases hx : ‖x‖ < 1
      · rw [bochnerRiesz_of_norm_lt_one a hx, bochnerRieszProfile, ite_eq_left hx]
      · rw [bochnerRiesz_of_one_le_norm a (le_of_not_gt hx), bochnerRieszProfile,
          ite_eq_right hx]
    rw [funext hrad, integrable_fun_norm_addHaar (volume : Measure V)]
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
  · haveI : Subsingleton V := hV
    haveI : CompactSpace V := Subsingleton.compactSpace
    haveI : IsFiniteMeasure (volume : Measure V) := CompactSpace.isFiniteMeasure
    haveI : Unique V := uniqueOfSubsingleton (0 : V)
    rw [integral_unique, volume_real_univ_of_subsingleton, one_smul]
    have hpt : bochnerRiesz a (default : V) = bochnerRiesz a (0 : V) :=
      congr_arg (bochnerRiesz a) (Subsingleton.elim (default : V) (0 : V))
    refine hpt.trans ?_
    rw [bochnerRiesz_zero_apply, Module.finrank_zero_of_subsingleton (R := ℝ) (M := V),
      Nat.cast_zero, zero_div, Complex.cpow_zero, one_mul, zero_add]
    have hΓ : Complex.Gamma (a + 1) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by
        rw [Complex.add_re, Complex.one_re]
        linarith)
    exact (div_self hΓ).symm
  · haveI : Nontrivial V := hV
    let n := finrank ℝ V
    have hn : n ≠ 0 := (Module.finrank_pos (R := ℝ) (M := V)).ne'
    have hn_def : n = finrank ℝ V := rfl
    have hrad : ∀ x : V, bochnerRiesz a x = bochnerRieszProfile a ‖x‖ := by
      intro x
      by_cases hx : ‖x‖ < 1
      · rw [bochnerRiesz_of_norm_lt_one a hx, bochnerRieszProfile, ite_eq_left hx]
      · rw [bochnerRiesz_of_one_le_norm a (le_of_not_gt hx), bochnerRieszProfile,
          ite_eq_right hx]
    rw [funext hrad, integral_fun_norm_addHaar (volume : Measure V), ← hn_def]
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
unit ball. Grafakos, *Classical Fourier Analysis*, Appendix B.5, p. 578. -/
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

/-! ### The Macdonald pair -/

/-- **Integrability of `(1 + x²)^{-ν-1/2}`** (Synopsis 1.14): for `Re ν > 0` the function is
integrable on `ℝ`; for `Re ν ≤ 0` it is not. Oberhettinger, *Tables of Fourier Transforms*,
Table I, entry 2.7, p. 8. -/
theorem integrable_one_add_sq_cpow {ν : ℂ} (hν : 0 < ν.re) :
    Integrable (fun x : ℝ => ((1 + x ^ 2 : ℝ) : ℂ) ^ (-ν - 1 / 2)) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume)
    (r := 2 * ν.re + 1) (by simp only [finrank_self, Nat.cast_one]; linarith)
  refine h.congr' ?_ (ae_of_all _ fun x => ?_)
  · exact (Continuous.aestronglyMeasurable (by
      refine Continuous.cpow (by fun_prop) continuous_const fun x => ?_
      exact Complex.ofReal_mem_slitPlane.2 (by positivity)))
  · rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Real.norm_eq_abs,
      abs_of_nonneg (by positivity), Real.norm_eq_abs, sq_abs]
    congr 1
    rw [Complex.sub_re, Complex.neg_re, show ((1 : ℂ) / 2).re = 1 / 2 by norm_num]
    ring

/-- **The Macdonald pair** (Synopsis 1.14; `GAPS.md` entry 1.12(c)): for `Re ν > 0` and
`ξ ≠ 0`, `𝓕[(1 + x²)^{-ν-1/2}](ξ) = 2π^{ν+1/2} Γ(ν+1/2)⁻¹ |ξ|^ν K_ν(2π|ξ|)`, with lean-DLMF's
Macdonald function `DLMF.Bessel.besselK` (DLMF 10.27.4). For `ν = 1/2` it is
`𝓕[(1 + x²)⁻¹] = π e^{-2π|ξ|}`. Oberhettinger, *Tables of Fourier Transforms*, Table I,
entry 2.7, p. 8. -/
theorem fourier_one_add_sq_cpow {ν : ℂ} (hν : 0 < ν.re) {ξ : ℝ} (hξ : ξ ≠ 0) :
    𝓕 (fun x : ℝ => ((1 + x ^ 2 : ℝ) : ℂ) ^ (-ν - 1 / 2)) ξ =
      2 * (π : ℂ) ^ (ν + 1 / 2) / Complex.Gamma (ν + 1 / 2) * ((|ξ| : ℝ) : ℂ) ^ ν *
        DLMF.Bessel.besselK ν (2 * π * ((|ξ| : ℝ) : ℂ)) := by
  -- BLOCKED: the Macdonald integral representation is not in Mathlib. The imported
  -- `DLMF.Bessel.Basic.Definitions` defines `besselK` and does not prove this identity.
  sorry

/-- **The Macdonald pair as an improper integral** (Synopsis 1.14; `GAPS.md` entry 1.12(d)): for
`-1/2 < Re ν ≤ 0` and `ξ ≠ 0`, the function `(1 + x²)^{-ν-1/2}` is not integrable, but
`lim_{R→∞} ∫_{-R}^{R} e^{-2πixξ} (1 + x²)^{-ν-1/2} dx = 2π^{ν+1/2} Γ(ν+1/2)⁻¹ |ξ|^ν K_ν(2π|ξ|)`.
Oberhettinger, *Tables of Fourier Transforms*, Table I, entry 2.7, p. 8 (stated there for
`Re ν > -1/2`). -/
theorem tendsto_intervalIntegral_one_add_sq_cpow {ν : ℂ} (hν₁ : -(1 / 2) < ν.re)
    (hν₂ : ν.re ≤ 0) {ξ : ℝ} (hξ : ξ ≠ 0) :
    Tendsto (fun R : ℝ => ∫ x in -R..R,
        Complex.exp (-(2 * π * Complex.I * x * ξ)) * ((1 + x ^ 2 : ℝ) : ℂ) ^ (-ν - 1 / 2))
      atTop (𝓝 (2 * (π : ℂ) ^ (ν + 1 / 2) / Complex.Gamma (ν + 1 / 2) * ((|ξ| : ℝ) : ℂ) ^ ν *
        DLMF.Bessel.besselK ν (2 * π * ((|ξ| : ℝ) : ℂ)))) := by
  -- BLOCKED: the same Macdonald identity as an improper integral. It is not in Mathlib, and
  -- the imported `DLMF.Bessel.Basic.Definitions` does not prove it.
  sorry

/-! ### The exponential and the Poisson kernel -/

/-- **Fourier transform of `e^{-2π‖x‖}`** (Synopsis 1.13; `GAPS.md` entry 1.13(a)):
`𝓕(e^{-2π‖x‖})(ξ) = Γ((n+1)/2) π^{-(n+1)/2} (1 + ‖ξ‖²)^{-(n+1)/2} = P_1(ξ)`, `n = dim V`.
Grafakos, *Classical Fourier Analysis*, Exercise 2.2.11(b), p. 118; Stein–Shakarchi, *Fourier
Analysis*, Lemma 2.4, p. 150, for `n = 1`. -/
theorem fourier_exp_neg_two_pi_norm (ξ : V) :
    𝓕 (fun x : V => (Real.exp (-(2 * π * ‖x‖)) : ℂ)) ξ =
      ((Real.Gamma ((finrank ℝ V + 1) / 2) * π ^ (-((finrank ℝ V + 1 : ℝ) / 2)) *
        (1 + ‖ξ‖ ^ 2) ^ (-((finrank ℝ V + 1 : ℝ) / 2)) : ℝ) : ℂ) := by
  -- BLOCKED: the polar reduction of this Fourier integral to a gamma integral was not
  -- assembled for a general Euclidean space.
  sorry

/-- `∫ (1 + ‖x‖²)^{-(n+1)/2} dx = π^{(n+1)/2} / Γ((n+1)/2)`
(Synopsis 1.13; `GAPS.md` entry 1.13). -/
theorem integral_one_add_normSq_rpow [Nontrivial V] :
    ∫ x : V, (1 + ‖x‖ ^ 2) ^ (-((finrank ℝ V + 1 : ℝ) / 2)) =
      Real.pi ^ ((finrank ℝ V + 1 : ℝ) / 2) /
        Real.Gamma ((finrank ℝ V + 1 : ℝ) / 2) := by
  let n := finrank ℝ V
  have hn : n ≠ 0 := (Module.finrank_pos (R := ℝ) (M := V)).ne'
  have hn_def : n = finrank ℝ V := rfl
  have hpolar := integral_fun_norm_addHaar (volume : Measure V)
    (fun y : ℝ => (1 + y ^ 2) ^ (-((finrank ℝ V + 1 : ℝ) / 2)))
  rw [hpolar, nsmul_eq_mul, smul_eq_mul]
  have hint : ∫ y in Ioi (0 : ℝ), y ^ (n - 1) • (1 + y ^ 2) ^ (-((n + 1 : ℝ) / 2)) =
      ProbabilityTheory.beta ((n : ℝ) / 2) (1 / 2) / 2 := by
    have hcongr : ∫ y in Ioi (0 : ℝ),
          y ^ (n - 1) • (1 + y ^ 2) ^ (-((n + 1 : ℝ) / 2)) =
        ∫ y in Ioi (0 : ℝ), y ^ ((n : ℝ) - 1) * (1 + y ^ 2) ^
          (-(((n : ℝ) + 1) / 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
      have hcexp : (↑(n - 1) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn), Nat.cast_one]
      rw [smul_eq_mul, ← Real.rpow_natCast y (n - 1), hcexp]
    rw [hcongr]
    have hs : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have htail := integral_rpow_mul_one_add_sq_rpow_Ioi hs
      (by linarith : (n : ℝ) < (n : ℝ) + 1)
    have hparam : ((n : ℝ) + 1 - (n : ℝ)) / 2 = 1 / 2 := by ring
    rw [hparam] at htail
    exact htail
  rw [hint, volume_real_unitBall, ← hn_def, ProbabilityTheory.beta, Real.Gamma_one_half_eq]
  have hhalf : (n : ℝ) / 2 ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hn) two_ne_zero
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [Real.Gamma_add_one hhalf, Real.sqrt_eq_rpow]
  have hΓ1 : Real.Gamma ((n : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      zero_lt_two)).ne'
  have hΓ2 : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  field [hhalf, hn0, hΓ1, hΓ2]
  rw [← Real.rpow_add Real.pi_pos]
  congr 1
  ring

/-- Scaling `x = t • y` in `∫ (t² + ‖x‖²)^e`, when `2e = -(n + 1)`
(Synopsis 1.13; `GAPS.md` entry 1.13). -/
theorem integral_sq_add_norm_scale {t e : ℝ} (ht : 0 < t)
    (he : (2 : ℝ) * e = -((finrank ℝ V : ℝ) + 1)) :
    ∫ x : V, (t ^ 2 + ‖x‖ ^ 2) ^ e =
      t ^ (-1 : ℝ) * ∫ x : V, (1 + ‖x‖ ^ 2) ^ e := by
  have hpow : t ^ finrank ℝ V ≠ 0 := pow_ne_zero _ ht.ne'
  have hjac := Measure.integral_comp_smul_of_nonneg (volume : Measure V)
    (fun x : V => (t ^ 2 + ‖x‖ ^ 2) ^ e) t (hR := ht.le)
  have hpt : ∀ x : V, (t ^ 2 + ‖t • x‖ ^ 2) ^ e =
      t ^ (-((finrank ℝ V : ℝ) + 1)) * (1 + ‖x‖ ^ 2) ^ e := by
    intro x
    have hnorm : ‖t • x‖ = t * ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.le]
    have hsum : t ^ 2 + (t * ‖x‖) ^ 2 = t ^ 2 * (1 + ‖x‖ ^ 2) := by ring
    rw [hnorm, hsum, Real.mul_rpow (sq_nonneg t) (by positivity)]
    have hte : (t ^ 2) ^ e = t ^ (-((finrank ℝ V : ℝ) + 1)) := by
      rw [← Real.rpow_natCast t 2]
      have htwo : (↑(2 : ℕ) : ℝ) = (2 : ℝ) := by norm_cast
      rw [htwo, (Real.rpow_mul ht.le (2 : ℝ) e).symm, he]
    rw [hte]
  have hscale : ∫ x : V, (t ^ 2 + ‖t • x‖ ^ 2) ^ e =
      t ^ (-((finrank ℝ V : ℝ) + 1)) * ∫ x : V, (1 + ‖x‖ ^ 2) ^ e := by
    rw [integral_congr_ae (ae_of_all _ hpt), MeasureTheory.integral_const_mul]
  calc
    ∫ x : V, (t ^ 2 + ‖x‖ ^ 2) ^ e =
        (t ^ finrank ℝ V) • ∫ x : V, (t ^ 2 + ‖t • x‖ ^ 2) ^ e := by
      rw [← smul_inv_smul₀ hpow (∫ x : V, (t ^ 2 + ‖x‖ ^ 2) ^ e), ← hjac]
    _ = (t ^ finrank ℝ V) •
        (t ^ (-((finrank ℝ V : ℝ) + 1)) * ∫ x : V, (1 + ‖x‖ ^ 2) ^ e) := by
      rw [hscale]
    _ = t ^ finrank ℝ V * t ^ (-((finrank ℝ V : ℝ) + 1)) *
        ∫ x : V, (1 + ‖x‖ ^ 2) ^ e := by rw [smul_eq_mul, mul_assoc]
    _ = t ^ (-1 : ℝ) * ∫ x : V, (1 + ‖x‖ ^ 2) ^ e := by
      rw [← Real.rpow_natCast t (finrank ℝ V), ← Real.rpow_add ht]
      congr 1
      ring

/-- On a one-point space, `P_t(0) = 1` (Synopsis 1.13; `GAPS.md` entry 1.13). -/
theorem poissonKernel_zero_of_subsingleton [Subsingleton V] {t : ℝ} (ht : 0 < t) :
    poissonKernel t (0 : V) = 1 := by
  rw [poissonKernel_def, Module.finrank_zero_of_subsingleton (R := ℝ) (M := V), Nat.cast_zero,
    norm_zero, zero_pow two_ne_zero, add_zero]
  repeat rw [zero_add]
  rw [Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]
  have htpow : (t ^ 2) ^ (-(1 / 2 : ℝ)) = t⁻¹ := by
    rw [← Real.rpow_natCast t 2]
    have htwo : (↑(2 : ℕ) : ℝ) = (2 : ℝ) := by norm_cast
    rw [htwo, (Real.rpow_mul ht.le (2 : ℝ) (-(1 / 2))).symm]
    have hexp : (2 : ℝ) * (-(1 / 2)) = -1 := by ring
    rw [hexp, Real.rpow_neg ht.le, Real.rpow_one]
  rw [htpow, ← Real.rpow_add Real.pi_pos]
  have hzero : (1 / 2 : ℝ) + -(1 / 2) = 0 := by ring
  rw [hzero, Real.rpow_zero, one_mul, mul_inv_cancel₀ ht.ne']

/-- **The Poisson kernel has integral one** (Synopsis 1.13(b)): `∫ P_t = 1` for `t > 0`.
Grafakos, *Classical Fourier Analysis*, Exercise 2.2.11(b), p. 118. -/
theorem integral_poissonKernel {t : ℝ} (ht : 0 < t) : ∫ x : V, poissonKernel t x = 1 := by
  obtain hV | hV := subsingleton_or_nontrivial V
  · haveI : Subsingleton V := hV
    haveI : CompactSpace V := Subsingleton.compactSpace
    haveI : IsFiniteMeasure (volume : Measure V) := CompactSpace.isFiniteMeasure
    haveI : Unique V := uniqueOfSubsingleton (0 : V)
    rw [integral_unique, volume_real_univ_of_subsingleton, one_smul]
    have hpt : poissonKernel t (default : V) = poissonKernel t (0 : V) :=
      congr_arg (poissonKernel t) (Subsingleton.elim (default : V) (0 : V))
    refine hpt.trans ?_
    exact poissonKernel_zero_of_subsingleton ht
  · haveI : Nontrivial V := hV
    let n := finrank ℝ V
    let e : ℝ := -((n + 1 : ℝ) / 2)
    have hn_def : n = finrank ℝ V := rfl
    have he : (2 : ℝ) * e = -((n : ℝ) + 1) := by
      dsimp only [e]
      ring
    have hfun : ∀ x : V, poissonKernel t x =
        (Real.Gamma ((n + 1 : ℝ) / 2) * Real.pi ^ e) * t * (t ^ 2 + ‖x‖ ^ 2) ^ e := by
      intro x
      rw [poissonKernel_def, hn_def]
    have he' : (2 : ℝ) * e = -((finrank ℝ V : ℝ) + 1) := by
      rw [hn_def] at he
      exact he
    rw [funext hfun, MeasureTheory.integral_const_mul, integral_sq_add_norm_scale ht he',
      integral_one_add_normSq_rpow, ← hn_def]
    dsimp only [e]
    have hΓ : Real.Gamma ((n + 1 : ℝ) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    field [hΓ, ht.ne']
    have hπ : Real.pi ^ (-((n + 1 : ℝ) / 2)) * Real.pi ^ ((n + 1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add Real.pi_pos]
      have hz : -((n + 1 : ℝ) / 2) + (n + 1 : ℝ) / 2 = 0 := by ring
      rw [hz, Real.rpow_zero]
    have ht1 : t * t ^ (-1 : ℝ) = 1 := by
      rw [Real.rpow_neg ht.le, Real.rpow_one, mul_inv_cancel₀ ht.ne']
    calc
      Real.pi ^ (-((n + 1 : ℝ) / 2)) * t * t ^ (-1 : ℝ) *
          Real.pi ^ ((n + 1 : ℝ) / 2) =
          (Real.pi ^ (-((n + 1 : ℝ) / 2)) * Real.pi ^ ((n + 1 : ℝ) / 2)) *
            (t * t ^ (-1 : ℝ)) := by ring
      _ = 1 := by rw [hπ, ht1, one_mul]

/-- **Fourier transform of the Poisson kernel** (Synopsis 1.13(b); `GAPS.md` entry 1.13): for
`t > 0`, `𝓕 P_t(ξ) = e^{-2πt‖ξ‖}`. Grafakos, *Classical Fourier Analysis*, Exercise 2.2.11(b),
p. 118. -/
theorem fourier_poissonKernel {t : ℝ} (ht : 0 < t) (ξ : V) :
    𝓕 (fun x : V => (poissonKernel t x : ℂ)) ξ = Real.exp (-(2 * π * t * ‖ξ‖)) := by
  -- BLOCKED: the Fourier transform of the Poisson kernel on a general Euclidean space is not
  -- in Mathlib.
  sorry

/-- **The semigroup property of the Poisson kernel** (Synopsis 1.13(b); `GAPS.md` entry 1.13):
`P_s * P_t = P_{s+t}` for `s, t > 0`. Grafakos, *Classical Fourier Analysis*, Exercise 2.4.6,
p. 144. -/
theorem convolution_poissonKernel {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    convolution (poissonKernel s) (poissonKernel t) (ContinuousLinearMap.mul ℝ ℝ) volume =
      poissonKernel (V := V) (s + t) := by
  -- BLOCKED: the semigroup law of the Poisson kernel on a general Euclidean space is not in
  -- Mathlib.
  sorry

/-! ### Hyperbolic pairs on `ℝ` -/

/-- **Fourier transform of `sech^ν πx`** (Synopsis 1.15; `GAPS.md` entry 1.13(c)): for
`Re ν > 0`, `𝓕(cosh(πx)^{-ν})(ξ) = 2^{ν-1} (π Γ(ν))⁻¹ Γ(ν/2 + iξ) Γ(ν/2 - iξ)`. For `ν = 1`
this is the self-duality `𝓕(sech πx) = sech πξ`. Oberhettinger, *Tables of Fourier
Transforms*, Table I, entry 7.5, p. 33; Grafakos, *Classical Fourier Analysis*, Exercise 2.4.4,
p. 143, for `ν = 1`. -/
theorem fourier_cosh_pi_cpow_neg {ν : ℂ} (hν : 0 < ν.re) (ξ : ℝ) :
    𝓕 (fun x : ℝ => (Real.cosh (π * x) : ℂ) ^ (-ν)) ξ =
      2 ^ (ν - 1) / (π * Complex.Gamma ν) *
        (Complex.Gamma (ν / 2 + ξ * Complex.I) * Complex.Gamma (ν / 2 - ξ * Complex.I)) := by
  -- BLOCKED: this residue evaluation of the Fourier integral is not in Mathlib.
  sorry

/-- **The ratio pair** (Synopsis 1.15; `GAPS.md` entry 1.13(c)): for `|a| < 1`,
`𝓕[sin πa / (2(cosh πx + cos πa))](ξ) = sinh(2πaξ)/sinh(2πξ)` for `ξ ≠ 0`, with value `a` at
`ξ = 0`. The synopsis assumes `0 ≤ a < 1`; both sides are odd in `a`. Oberhettinger, *Tables of
Fourier Transforms*, Table I, entry 7.7, p. 33; Stein–Shakarchi, *Fourier Analysis*,
Problem 3(c), p. 171. -/
theorem fourier_sin_div_cosh_add_cos {a : ℝ} (ha : |a| < 1) (ξ : ℝ) :
    𝓕 (fun x : ℝ => ((Real.sin (π * a) /
        (2 * (Real.cosh (π * x) + Real.cos (π * a))) : ℝ) : ℂ)) ξ =
      if ξ = 0 then (a : ℂ) else
        ((Real.sinh (2 * π * a * ξ) / Real.sinh (2 * π * ξ) : ℝ) : ℂ) := by
  -- BLOCKED: this residue evaluation of the Fourier integral is not in Mathlib.
  sorry

/-! ### The indicator and the triangle -/

/-- The indicator of a bounded interval is integrable (Synopsis 1.16; `GAPS.md` entry 1.13(d)). -/
theorem integrable_indicator_Icc_one {a b : ℝ} :
    Integrable ((Icc a b).indicator fun _ : ℝ => (1 : ℂ)) :=
  (integrableOn_const (C := (1 : ℂ)) (s := Icc a b)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
    measurableSet_Icc

/-- Length of the intersection of `[-a, a]` and `[x - a, x + a]` (Synopsis 1.16; `GAPS.md`
entry 1.13(d)). -/
theorem sub_inf_sup_symm_interval (a x : ℝ) :
    a ⊓ (x + a) - (-a ⊔ (x - a)) = 2 * a - |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, inf_eq_left.mpr (by linarith), sup_eq_right.mpr (by linarith)]
    ring
  · rw [abs_of_nonpos hx, inf_eq_right.mpr (by linarith), sup_eq_left.mpr (by linarith)]
    ring

/-- **Fourier transform of the indicator of `[-a, a]`** (Synopsis 1.16; `GAPS.md`
entry 1.13(d)). For `a > 0`, `𝓕 1_{[-a, a]}(ξ) = 2 a sinc(2 π a ξ)`. -/
theorem fourier_indicator_Icc_symm {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    𝓕 ((Icc (-a) a).indicator fun _ => (1 : ℂ)) ξ = 2 * a * Real.sinc (2 * π * a * ξ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hsmul : ∫ v : ℝ, Complex.exp (↑(-2 * π * v * ξ) * Complex.I) •
      ((Icc (-a) a).indicator (fun _ => (1 : ℂ)) v) =
      ∫ v : ℝ, Complex.exp (↑(-2 * π * v * ξ) * Complex.I) *
        ((Icc (-a) a).indicator (fun _ => (1 : ℂ)) v) :=
    integral_congr_ae (ae_of_all _ fun _ ↦ smul_eq_mul _ _)
  rw [hsmul]
  have hfun : (fun x : ℝ => Complex.exp (↑(-2 * π * x * ξ) * Complex.I) *
        (Icc (-a) a).indicator (fun _ => (1 : ℂ)) x) =
      (Icc (-a) a).indicator (fun x => Complex.exp (↑(-2 * π * x * ξ) * Complex.I)) := by
    ext x
    by_cases hx : x ∈ Icc (-a) a <;> simp [hx]
  rw [hfun, MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← integral_of_le (by linarith : -a ≤ a)]
  by_cases hξ : ξ = 0
  · rw [hξ, show (2 * π * a * 0 : ℝ) = 0 by ring, Real.sinc_zero, Complex.ofReal_one,
      mul_one]
    have hexp : ∀ x : ℝ, Complex.exp (↑(-2 * π * x * (0 : ℝ)) * Complex.I) = 1 := by
      intro x
      rw [show (-2 * π * x * 0 : ℝ) = 0 by ring, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    rw [integral_congr (fun x _ ↦ hexp x), intervalIntegral.integral_const, sub_neg_eq_add,
      two_mul, Complex.real_smul, mul_one]
    exact Complex.ofReal_add a a
  · set c : ℝ := 2 * π * ξ
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hξ
    have hint : ∫ x in -a..a, Complex.exp (↑(-2 * π * x * ξ) * Complex.I) =
        ∫ x in -a..a, Complex.exp (-(Complex.I * ↑(c * x))) := by
      refine integral_congr fun x _ ↦ ?_
      congr 1
      rw [Complex.ofReal_mul]
      dsimp only [c]
      push_cast
      ring
    rw [hint, integral_comp_mul_left (fun y : ℝ => Complex.exp (-(Complex.I * ↑y))) hc,
      mul_neg]
    have hsym : ∫ x in -(c * a)..c * a, Complex.exp (-(Complex.I * x)) =
        ∫ x in -(c * a)..c * a, Complex.exp (x * Complex.I) := by
      have harg : ∀ x : ℝ, -(Complex.I * ↑x) = Complex.I * ↑(-x) := by
        intro x; rw [Complex.ofReal_neg]; ring
      rw [integral_congr (fun x _ ↦ by rw [harg x]),
        integral_comp_neg (fun y : ℝ => Complex.exp (Complex.I * ↑y)), neg_neg]
      refine integral_congr fun x _ ↦ ?_
      rw [mul_comm]
    rw [hsym, integral_exp_mul_I_eq_sinc, Complex.real_smul]
    have hre : c⁻¹ * (2 * (c * a) * Real.sinc (c * a)) =
        2 * a * Real.sinc (2 * π * a * ξ) := by
      rw [show c * a = 2 * π * a * ξ by dsimp only [c]; ring]
      field_simp [hc]
      ring
    exact_mod_cast hre

/-- Convolution of the indicators of `[-a, a]` is the tent `(2a - |x|)_+` (Synopsis 1.16;
`GAPS.md` entry 1.13(d)). -/
theorem convolution_indicator_Icc_symm (a x : ℝ) :
    (((Icc (-a) a).indicator fun _ : ℝ => (1 : ℂ)) ⋆[mul ℂ ℂ]
        ((Icc (-a) a).indicator fun _ : ℝ => (1 : ℂ))) x =
      ((max (2 * a - |x|) 0 : ℝ) : ℂ) := by
  let f : ℝ → ℂ := (Icc (-a) a).indicator fun _ => 1
  rw [convolution_def]
  have hpt : ∀ t, f t * f (x - t) =
      (Icc (-a) a ∩ Icc (x - a) (x + a)).indicator (fun _ => (1 : ℂ)) t := by
    intro t
    by_cases h1 : t ∈ Icc (-a) a <;> by_cases h2 : x - t ∈ Icc (-a) a
    · have ht : t ∈ Icc (-a) a ∩ Icc (x - a) (x + a) := by
        refine ⟨h1, ?_⟩
        rw [mem_Icc] at h2 ⊢
        constructor <;> linarith
      simp [f, h1, h2, ht]
    · have ht : t ∉ Icc (-a) a ∩ Icc (x - a) (x + a) := by
        intro h
        have hmem : t ∈ Icc (x - a) (x + a) := h.2
        rw [mem_Icc] at h2 hmem
        exact h2 ⟨by linarith, by linarith⟩
      simp [f, h1, h2, ht]
    · have ht : t ∉ Icc (-a) a ∩ Icc (x - a) (x + a) := fun h ↦ h1 h.1
      simp [f, h1, h2, ht]
    · have ht : t ∉ Icc (-a) a ∩ Icc (x - a) (x + a) := fun h ↦ h1 h.1
      simp [f, h1, h2, ht]
  have hmul : (fun t ↦ (mul ℂ ℂ (f t)) (f (x - t))) =
      fun t ↦ (Icc (-a) a ∩ Icc (x - a) (x + a)).indicator (fun _ => (1 : ℂ)) t := by
    ext t
    rw [mul_apply', hpt t]
  rw [hmul, MeasureTheory.integral_indicator (measurableSet_Icc.inter measurableSet_Icc),
    setIntegral_const, Icc_inter_Icc, Real.volume_real_Icc, sub_inf_sup_symm_interval,
    Complex.real_smul, mul_one]

/-- **Fourier transform of the indicator of `[-1, 1]`** (Synopsis 1.16; `GAPS.md`
entry 1.13(d)): `𝓕 1_{[-1,1]}(ξ) = 2 sinc(2πξ)`, with `Real.sinc 0 = 1` giving the value `2` at
`ξ = 0`. Stein–Shakarchi, *Fourier Analysis*, Exercise 2, pp. 161–162. -/
theorem fourier_indicator_Icc (ξ : ℝ) :
    𝓕 ((Icc (-1 : ℝ) 1).indicator fun _ => (1 : ℂ)) ξ = 2 * Real.sinc (2 * π * ξ) := by
  simpa using fourier_indicator_Icc_symm (a := 1) (by norm_num) ξ

/-- **Fourier transform of the triangle** (Synopsis 1.16; `GAPS.md` entry 1.13(d)):
`𝓕 (1 - |x|)_+ (ξ) = sinc(πξ)²`, the Fejér kernel. Stein–Shakarchi, *Fourier Analysis*,
Exercise 2, pp. 161–162. -/
theorem fourier_triangle (ξ : ℝ) :
    𝓕 (fun x : ℝ => ((max (1 - |x|) 0 : ℝ) : ℂ)) ξ = Real.sinc (π * ξ) ^ 2 := by
  let f : ℝ → ℂ := (Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator fun _ => 1
  have hf : Integrable f := integrable_indicator_Icc_one
  have htent : (fun x : ℝ => ((max (1 - |x|) 0 : ℝ) : ℂ)) = f ⋆[mul ℂ ℂ] f := by
    ext x
    rw [convolution_indicator_Icc_symm]
    congr 1
    ring
  rw [htent, Real.fourier_mul_convolution_eq hf hf ξ,
    fourier_indicator_Icc_symm (by positivity)]
  have hs : (2 * (1 / 2 : ℝ) * Real.sinc (2 * π * (1 / 2) * ξ) : ℂ) =
      (Real.sinc (π * ξ) : ℂ) := by
    have harg : 2 * π * (1 / 2) * ξ = π * ξ := by ring
    rw [harg]
    norm_num
  exact (congrArg (fun z : ℂ => z * z) hs).trans (pow_two _).symm

end SFIT.Fourier
