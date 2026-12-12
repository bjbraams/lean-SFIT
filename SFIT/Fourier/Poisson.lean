/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Fourier.Basic
public import TauCeti.Algebra.Module.ZLattice.Dual
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Poisson summation over a lattice

Let `L ⊆ V` be a full lattice with dual lattice `L^∨` (Tau Ceti's `ZLattice.dual`) and
covolume `covol(L)` (Mathlib's `ZLattice.covolume`).

* (Synopsis 3.11(a)) If `f` is continuous, `|f(x)| ≤ C (1 + ‖x‖)^{-n-δ}` with `δ > 0`, and
  `∑_{m ∈ L^∨} |𝓕 f(m)| < ∞`, then for every `v`,
  `∑_{ℓ ∈ L} f(v + ℓ) = covol(L)⁻¹ ∑_{m ∈ L^∨} 𝓕 f(m) e^{2πi⟪v, m⟫}`.
* (Synopsis 3.11(b)) For `f ∈ L¹(V)`, the periodization `∑_ℓ f(x + ℓ)` has Fourier coefficients
  `𝓕 f(m)` over a fundamental domain.

For Schwartz functions, (a) is Tau Ceti's `SchwartzMap.tsum_eq_tsum_dual_fourier`. On `ℝ` with
the lattice `ℤ`, the decay form is `hasSum_poisson_int_of_decay`, reduced to Mathlib's
`Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable`. The Dirac comb of Synopsis 3.12 is not yet
defined. The periodization statements are proved from the fundamental domain of `L`. The decay
form on a general lattice remains admitted: the pointwise bound is strictly weaker than Schwartz.

`GAPS.md` entry 3.11. Grafakos, *Classical Fourier Analysis*, Theorem 3.2.8, pp. 187–188;
Stein–Shakarchi, *Fourier Analysis*, Theorem 3.1, p. 154; Debnath–Bhatta, *Integral Transforms
and Their Applications*, Theorem 2.6.1, pp. 46–47.
-/

public noncomputable section

open MeasureTheory Module
open scoped ENNReal FourierTransform Pointwise Real

namespace SFIT.Fourier

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]

/-- `exp(-2πi k) = 1` for `k ∈ ℤ`. `GAPS.md` entry 3.11. Synopsis 3.11. -/
lemma exp_neg_two_pi_I_int (k : ℤ) :
    Complex.exp (-(2 * π * Complex.I * (k : ℂ))) = 1 := by
  calc
    Complex.exp (-(2 * π * Complex.I * (k : ℂ)))
        = Complex.exp (k * -(2 * π * Complex.I)) := by
          congr 1
          ring
    _ = Complex.exp (-(2 * π * Complex.I)) ^ k := by rw [Complex.exp_int_mul]
    _ = (Complex.exp (2 * π * Complex.I))⁻¹ ^ k := by rw [Complex.exp_neg]
    _ = 1 := by rw [Complex.exp_two_pi_mul_I]; simp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [DiscreteTopology L]
    [IsZLattice ℝ L] in
/-- The character `e^{-2πi⟪x, m⟫}` is invariant under translation by `L`.
`GAPS.md` entry 3.11. Synopsis 3.11. -/
lemma exp_inner_add_lattice (m : ZLattice.dual L) (ℓ : L) (x : V) :
    Complex.exp (-(2 * π * Complex.I * inner ℝ (x + (ℓ : V)) (m : V))) =
      Complex.exp (-(2 * π * Complex.I * inner ℝ x (m : V))) := by
  obtain ⟨k, hk⟩ := (ZLattice.mem_dual.mp m.2) (ℓ : V) ℓ.2
  have hsum : inner ℝ (x + (ℓ : V)) (m : V) = inner ℝ x (m : V) + k := by
    rw [inner_add_left, real_inner_comm (m : V) (ℓ : V), hk]
  have hexp : -(2 * π * Complex.I * ((inner ℝ x (m : V) + k : ℝ) : ℂ)) =
      -(2 * π * Complex.I * inner ℝ x (m : V)) +
        -(2 * π * Complex.I * (k : ℂ)) := by
    push_cast
    ring
  rw [hsum, hexp, Complex.exp_add, exp_neg_two_pi_I_int, mul_one]

/-- A measurable fundamental domain of a full lattice. `GAPS.md` entry 3.11. Synopsis 3.11. -/
theorem exists_measurable_isAddFundamentalDomain :
    ∃ D : Set V, MeasurableSet D ∧ IsAddFundamentalDomain L D volume := by
  let b := Module.Free.chooseBasis ℤ L
  exact ⟨ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ),
    ZSpan.fundamentalDomain_measurableSet _, ZLattice.isAddFundamentalDomain b volume⟩

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [DiscreteTopology L]
    [IsZLattice ℝ L] [InnerProductSpace ℝ V] in
/-- Translating the base point by a lattice vector preserves absolute convergence of the
periodization. `GAPS.md` entry 3.11. Synopsis 3.11. -/
theorem summable_norm_vadd_lattice {f : V → ℂ} (a : L) (x : V) :
    (Summable fun ℓ : L => ‖f ((a +ᵥ x) + ℓ)‖) ↔
      (Summable fun ℓ : L => ‖f (x + ℓ)‖) := by
  rw [← (Equiv.addRight a).summable_iff (f := fun ℓ : L => ‖f (x + (ℓ : V))‖)]
  refine summable_congr fun ℓ => ?_
  refine congrArg (fun y => ‖f y‖) ?_
  rw [congrFun (Equiv.coe_addRight a) ℓ, Submodule.coe_add, Submodule.vadd_def,
    vadd_eq_add]
  calc
    ((a : V) + x) + (ℓ : V) = (a : V) + (x + (ℓ : V)) := by rw [add_assoc]
    _ = (a : V) + ((ℓ : V) + x) := by rw [add_comm x (ℓ : V)]
    _ = ((a : V) + (ℓ : V)) + x := by rw [← add_assoc]
    _ = ((ℓ : V) + (a : V)) + x := by rw [add_comm (a : V)]
    _ = x + ((ℓ : V) + (a : V)) := by rw [add_comm]
    _ = x + ((ℓ + a : L) : V) := by rw [← Submodule.coe_add]

/-- The integral over a fundamental domain of the periodized extended norm equals `∫⁻ ‖f‖ₑ`.
`GAPS.md` entry 3.11. Synopsis 3.11. -/
theorem lintegral_eNorm_periodization {f : V → ℂ} (hf : Integrable f) {D : Set V}
    (hD : IsAddFundamentalDomain L D volume) :
    ∫⁻ x in D, ∑' ℓ : L, ‖f (x + (ℓ : V))‖ₑ = ∫⁻ x, ‖f x‖ₑ := by
  have : MeasurableConstVAdd L V :=
    inferInstanceAs (MeasurableConstVAdd L.toAddSubgroup V)
  have : VAddInvariantMeasure L V volume :=
    inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup V volume)
  have hpt (ℓ : L) (x : V) : ℓ +ᵥ x = x + (ℓ : V) := by
    rw [Submodule.vadd_def, vadd_eq_add, add_comm]
  have hmeas (ℓ : L) :
      AEMeasurable (fun x => ‖f (ℓ +ᵥ x)‖ₑ) (volume.restrict D) :=
    ((hf.1.comp_quasiMeasurePreserving
        (measurePreserving_add_left volume (ℓ : V)).quasiMeasurePreserving).mono_ac
      Measure.restrict_le_self.absolutelyContinuous).eNorm
  have hfun : (fun x => ∑' ℓ : L, ‖f (x + (ℓ : V))‖ₑ) =
      fun x => ∑' ℓ : L, ‖f (ℓ +ᵥ x)‖ₑ := by
    ext x
    simp_rw [hpt]
  rw [hfun, lintegral_tsum hmeas, (hD.lintegral_eq_tsum'' fun x => ‖f x‖ₑ).symm]

/-- Multiplication by `e^{-2πi⟪x, w⟫}` preserves integrability. `GAPS.md` entry 3.11.
Synopsis 3.11. -/
theorem integrable_mul_exp_inner {f : V → ℂ} (hf : Integrable f) (w : V) :
    Integrable fun x =>
      f x * Complex.exp (-(2 * π * Complex.I * inner ℝ x w)) := by
  refine ((Real.fourierIntegral_convergent_iff (f := f) w).2 hf).congr
    (ae_of_all _ fun x => ?_)
  dsimp
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm]
  congr 1
  congr 1
  push_cast
  ring

/-- `‖e^{-2πi θ}‖ = 1`. `GAPS.md` entry 3.11. Synopsis 3.11. -/
lemma norm_exp_neg_two_pi_I_mul (θ : ℝ) :
    ‖Complex.exp (-(2 * π * Complex.I * (θ : ℂ)))‖ = 1 := by
  have hre : 2 * π * Complex.I * (θ : ℂ) = ((2 * π * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [Complex.norm_exp, Real.exp_eq_one_iff, Complex.neg_re, hre, Complex.mul_I_re,
    Complex.ofReal_im, neg_neg]

/-- The Fourier transform at `w` is the integral against `e^{-2πi⟪x, w⟫}`.
`GAPS.md` entry 3.11. Synopsis 3.11. -/
theorem integral_mul_exp_eq_fourier (f : V → ℂ) (w : V) :
    ∫ x, f x * Complex.exp (-(2 * π * Complex.I * inner ℝ x w)) = 𝓕 f w := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp
  rw [mul_comm]
  congr 1
  push_cast
  ring_nf

/-- Translation and multiplication by a character preserve a.e. strong measurability.
`GAPS.md` entry 3.11. Synopsis 3.11. -/
theorem aestronglyMeasurable_add_mul_exp {f : V → ℂ} (hf : AEStronglyMeasurable f volume)
    (w y : V) : AEStronglyMeasurable (fun x => f (x + y) *
      Complex.exp (-(2 * π * Complex.I * inner ℝ x w))) volume := by
  refine (hf.comp_quasiMeasurePreserving
      (measurePreserving_add_right volume y).quasiMeasurePreserving).mul ?_
  have hcont : Continuous fun x : V =>
      Complex.exp (-(2 * π * Complex.I * inner ℝ x w)) :=
    Complex.continuous_exp.comp (continuous_neg.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp
        (Continuous.inner continuous_id continuous_const))))
  exact hcont.aestronglyMeasurable

/-- A pointwise bound by `(1 + ‖x‖)^{-b}` is a cocompact bound by `|x|^{-b}`.
`GAPS.md` entry 3.11. Synopsis 3.11. -/
lemma isBigO_cocompact_one_add_rpow {f : ℝ → ℂ} {C b : ℝ} (hC : 0 ≤ C) (hb : 0 < b)
    (hf : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-b)) :
    Asymptotics.IsBigO (Filter.cocompact ℝ) f fun x => |x| ^ (-b) := by
  refine Asymptotics.IsBigO.of_bound C ?_
  refine Filter.eventually_of_mem
    ((isCompact_closedBall (0 : ℝ) 1).compl_mem_cocompact) fun x hx => ?_
  have hx1 : 1 < |x| := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hpow : (1 + |x|) ^ (-b) ≤ |x| ^ (-b) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr hb.le)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  calc
    ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-b) := hf x
    _ = C * (1 + |x|) ^ (-b) := by rw [Real.norm_eq_abs]
    _ ≤ C * |x| ^ (-b) := mul_le_mul_of_nonneg_left hpow hC

/-- Shifting a polynomially decaying function keeps the same decay for large `|x|`.
`GAPS.md` entry 3.11. Synopsis 3.11. -/
lemma norm_add_le_rpow_large {f : ℝ → ℂ} {C b : ℝ} (hC : 0 ≤ C) (hb : 0 < b)
    (hf : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-b)) {v x : ℝ}
    (hx : max 1 (2 * |v|) ≤ |x|) :
    ‖f (v + x)‖ ≤ C * 2 ^ b * |x| ^ (-b) := by
  have hv : |v| ≤ |x| / 2 := by
    rw [le_div_iff₀ zero_lt_two, mul_comm]
    exact le_trans (le_max_right _ _) hx
  have htri : |x| - |v| ≤ |v + x| := by
    have h := abs_add_le (x + v) (-v)
    rw [add_neg_cancel_right, abs_neg, add_comm x v] at h
    linarith
  have hx0 : 0 < |x| / 2 := by
    linarith [le_trans (le_max_left (1 : ℝ) (2 * |v|)) hx]
  have hpow : (1 + |v + x|) ^ (-b) ≤ (|x| / 2) ^ (-b) :=
    Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (neg_nonpos.mpr hb.le)
  have hdiv : (|x| / 2) ^ (-b) = 2 ^ b * |x| ^ (-b) := by
    rw [div_eq_mul_inv, Real.mul_rpow (abs_nonneg x) (inv_nonneg.2 zero_le_two),
      Real.rpow_neg (inv_nonneg.2 zero_le_two), Real.inv_rpow zero_le_two, inv_inv, mul_comm]
  calc
    ‖f (v + x)‖ ≤ C * (1 + ‖v + x‖) ^ (-b) := hf _
    _ = C * (1 + |v + x|) ^ (-b) := by rw [Real.norm_eq_abs]
    _ ≤ C * (|x| / 2) ^ (-b) := mul_le_mul_of_nonneg_left hpow hC
    _ = C * 2 ^ b * |x| ^ (-b) := by rw [hdiv, mul_assoc]

/-- **Poisson summation on `ℝ` for the lattice `ℤ`** (Synopsis 3.11(a); `GAPS.md` entry 3.11).
The bound `|f(x)| ≤ C (1 + |x|)^{-1-δ}` is the hypothesis of Mathlib's
`Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable`. -/
theorem hasSum_poisson_int_of_decay {f : ℝ → ℂ} (hc : Continuous f) {C δ : ℝ}
    (hδ : 0 < δ) (hf : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-(1 : ℝ) - δ))
    (hsum : Summable fun n : ℤ => 𝓕 f n) (v : ℝ) :
    HasSum (fun n : ℤ => f (v + n))
      (∑' n : ℤ, 𝓕 f n * Complex.exp (2 * π * Complex.I * v * n)) := by
  have hb : 1 < 1 + δ := by linarith
  have hexp : -(1 : ℝ) - δ = -(1 + δ) := by ring
  have hC : 0 ≤ C := by
    have h0 := hf 0
    rw [norm_zero, add_zero, Real.one_rpow, mul_one] at h0
    exact (norm_nonneg (f 0)).trans h0
  have hbound : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-(1 + δ)) := fun x => by
    simpa [hexp] using hf x
  have hO := isBigO_cocompact_one_add_rpow hC (by linarith : (0 : ℝ) < 1 + δ) hbound
  have hsumm : Summable fun n : ℤ => f (v + n) := by
    have hb0 : (0 : ℝ) < 1 + δ := by linarith
    have hser : Summable fun k : ℕ => (C * 2 ^ (1 + δ)) * (k : ℝ) ^ (-(1 + δ)) :=
      (Real.summable_nat_rpow.mpr (by linarith : -(1 + δ) < -1)).mul_left _
    refine Summable.of_nat_of_neg ?_ ?_
    · refine Summable.of_norm_bounded_eventually_nat hser ?_
      filter_upwards [Filter.eventually_ge_atTop ⌈max 1 (2 * |v|)⌉₊] with k hk
      have habs : |(k : ℝ)| = k := abs_of_nonneg (Nat.cast_nonneg k)
      have hk' : max 1 (2 * |v|) ≤ |(k : ℝ)| := by
        rw [habs]
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
      have hle := norm_add_le_rpow_large hC hb0 hbound hk'
      simpa [habs, Int.cast_natCast] using hle
    · refine Summable.of_norm_bounded_eventually_nat hser ?_
      filter_upwards [Filter.eventually_ge_atTop ⌈max 1 (2 * |v|)⌉₊] with k hk
      have habs : |-(k : ℝ)| = k := by
        rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
      have hk' : max 1 (2 * |v|) ≤ |-(k : ℝ)| := by
        rw [habs]
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
      have hle := norm_add_le_rpow_large hC hb0 hbound hk'
      simpa [habs, Int.cast_neg, Int.cast_natCast] using hle
  have heq := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hc hb hO hsum v
  convert hsumm.hasSum using 1
  rw [heq]
  refine tsum_congr fun n => ?_
  rw [fourier_coe_apply, Complex.ofReal_one, div_one]
  congr 1
  ring_nf

/-- **Poisson summation under decay hypotheses** (Synopsis 3.11(a); `GAPS.md` entry 3.11): if
`f` is continuous with `|f(x)| ≤ C (1 + ‖x‖)^{-n-δ}`, `δ > 0`, `n = dim V`, and the transform is
absolutely summable over the dual lattice, then for every `v`
`∑_{ℓ ∈ L} f(v + ℓ) = covol(L)⁻¹ ∑_{m ∈ L^∨} 𝓕 f(m) e^{2πi⟪v, m⟫}`, the left side converging
absolutely. Grafakos, *Classical Fourier Analysis*, Theorem 3.2.8, pp. 187–188. -/
theorem hasSum_poisson_of_decay {f : V → ℂ} (hc : Continuous f) {C δ : ℝ}
    (hδ : 0 < δ) (hf : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-(finrank ℝ V : ℝ) - δ))
    (hsum : Summable fun m : ZLattice.dual L => 𝓕 f m) (v : V) :
    HasSum (fun ℓ : L => f (v + ℓ)) ((ZLattice.covolume L : ℂ)⁻¹ *
      ∑' m : ZLattice.dual L, 𝓕 f m * Complex.exp (2 * π * Complex.I * inner ℝ v (m : V))) := by
  -- BLOCKED: the case `V = ℝ` and `L = ℤ` is `hasSum_poisson_int_of_decay`. On a general
  -- lattice, TauCeti's `SchwartzMap.tsum_eq_tsum_dual_fourier` has this phase only for Schwartz
  -- functions. The bound `|f(x)| ≤ C (1+‖x‖)^{-n-δ}` is weaker than Schwartz, and the
  -- mollification limit was not completed.
  sorry

/-- **Fourier coefficients of the periodization** (Synopsis 3.11(b); `GAPS.md` entry 3.11): for
`f ∈ L¹(V)`, a fundamental domain `D` of `L` and `m ∈ L^∨`,
`∫_D (∑_{ℓ ∈ L} f(x + ℓ)) e^{-2πi⟪x, m⟫} dx = 𝓕 f(m)`. The periodization converges absolutely
for almost every `x` (on the remaining null set the totalized sum is irrelevant). Grafakos,
*Classical Fourier Analysis*, proof of Theorem 3.2.8, pp. 187–188; Debnath–Bhatta,
Theorem 2.6.1, pp. 46–47. -/
theorem integral_periodization_mul_exp {f : V → ℂ} (hf : Integrable f) {D : Set V}
    (hD : IsAddFundamentalDomain L D volume) (m : ZLattice.dual L) :
    ∫ x in D, (∑' ℓ : L, f (x + ℓ)) * Complex.exp (-(2 * π * Complex.I * inner ℝ x (m : V)))
      = 𝓕 f m := by
  have : MeasurableConstVAdd L V :=
    inferInstanceAs (MeasurableConstVAdd L.toAddSubgroup V)
  have : VAddInvariantMeasure L V volume :=
    inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup V volume)
  let χ : V → ℂ := fun x =>
    Complex.exp (-(2 * π * Complex.I * inner ℝ x (m : V)))
  have hint : Integrable fun x => f x * χ x := integrable_mul_exp_inner hf (m : V)
  have hχℓ (ℓ : L) (x : V) : χ (x + ℓ) = χ x := exp_inner_add_lattice L m ℓ x
  have hnorm (x : V) : ‖χ x‖ = 1 := norm_exp_neg_two_pi_I_mul (inner ℝ x (m : V))
  have hne : (∑' ℓ : L, ∫⁻ x in D, ‖f (x + ℓ) * χ x‖ₑ) ≠ ∞ := by
    have h1 (ℓ : L) (x : V) : ‖f (x + ℓ) * χ x‖ₑ = ‖f (x + ℓ)‖ₑ := by
      rw [eNorm_mul, ← ofReal_norm (χ x), hnorm x, ENNReal.ofReal_one, mul_one]
    have hmeas (ℓ : L) : AEMeasurable (fun x => ‖f (x + ℓ)‖ₑ) (volume.restrict D) :=
      ((hf.1.comp_quasiMeasurePreserving
          (measurePreserving_add_right volume (ℓ : V)).quasiMeasurePreserving).mono_ac
        Measure.restrict_le_self.absolutelyContinuous).eNorm
    rw [tsum_congr fun ℓ => lintegral_congr fun x => h1 ℓ x,
      ← lintegral_tsum hmeas, lintegral_eNorm_periodization L hf hD]
    exact ne_of_lt (hasFiniteIntegral_iff_eNorm.mp hf.2)
  calc
    ∫ x in D, (∑' ℓ : L, f (x + ℓ)) * χ x
        = ∫ x in D, ∑' ℓ : L, f (x + ℓ) * χ x :=
          setIntegral_congr_fun₀ hD.nullMeasurableSet fun x _ => by
            rw [← tsum_mul_right]
    _ = ∑' ℓ : L, ∫ x in D, f (x + ℓ) * χ x :=
          integral_tsum (fun ℓ => (aestronglyMeasurable_add_mul_exp hf.1 (m : V)
            (ℓ : V)).mono_ac Measure.restrict_le_self.absolutelyContinuous) hne
    _ = ∑' ℓ : L, ∫ x in D, (fun y => f y * χ y) (ℓ +ᵥ x) := by
          congr 1
          ext ℓ
          refine setIntegral_congr_fun₀ hD.nullMeasurableSet fun x _ => ?_
          rw [Submodule.vadd_def, vadd_eq_add, add_comm (ℓ : V) x]
          dsimp
          rw [hχℓ ℓ x]
    _ = ∫ x, f x * χ x := (hD.integral_eq_tsum'' (fun x => f x * χ x) hint).symm
    _ = 𝓕 f m := integral_mul_exp_eq_fourier f (m : V)

/-- **Absolute convergence of the periodization** (Synopsis 3.11(b); `GAPS.md` entry 3.11): for
`f ∈ L¹(V)` the series `∑_{ℓ ∈ L} f(x + ℓ)` converges absolutely for almost every `x`, and
`∫_D |∑_ℓ f(x + ℓ)| dx ≤ ‖f‖₁` over a fundamental domain `D`. Grafakos, *Classical Fourier
Analysis*, proof of Theorem 3.2.8, pp. 187–188. -/
theorem ae_summable_periodization {f : V → ℂ} (hf : Integrable f) :
    ∀ᵐ x ∂volume, Summable fun ℓ : L => ‖f (x + ℓ)‖ := by
  obtain ⟨D, _, hD⟩ := exists_measurable_isAddFundamentalDomain L
  have : MeasurableConstVAdd L V :=
    inferInstanceAs (MeasurableConstVAdd L.toAddSubgroup V)
  have : VAddInvariantMeasure L V volume :=
    inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup V volume)
  have hlin := lintegral_eNorm_periodization L hf hD
  have hmeas : AEMeasurable (fun x => ∑' ℓ : L, ‖f (x + (ℓ : V))‖ₑ)
      (volume.restrict D) :=
    AEMeasurable.tsum fun ℓ =>
      ((hf.1.comp_quasiMeasurePreserving
          (measurePreserving_add_right volume (ℓ : V)).quasiMeasurePreserving).mono_ac
        Measure.restrict_le_self.absolutelyContinuous).eNorm
  let t : Set V := {x | ¬ Summable fun ℓ : L => ‖f (x + ℓ)‖}
  have hsep : {x ∈ D | ∑' ℓ : L, ‖f (x + (ℓ : V))‖ₑ = ∞} = t ∩ D := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxD, htop⟩
      exact ⟨tsum_eNorm_ne_top_iff_summable_norm.not.mp (not_ne_iff.mpr htop), hxD⟩
    · rintro ⟨hnot, hxD⟩
      exact ⟨hxD, not_ne_iff.mp (tsum_eNorm_ne_top_iff_summable_norm.not.mpr hnot)⟩
  have hzero : volume (t ∩ D) = 0 := by
    rw [← hsep]
    exact measure_eq_top_of_setLIntegral_ne_top hmeas
      (by rw [hlin]; exact ne_of_lt (hasFiniteIntegral_iff_eNorm.mp hf.2))
  have hinv (ℓ : L) : ℓ +ᵥ t = t := by
    ext x
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, Set.mem_ofPred, Set.mem_ofPred]
    exact (summable_norm_vadd_lattice L (-ℓ) x).not
  simpa [t, ae_iff] using hD.measure_zero_of_invariant t hinv hzero

/-- **`L¹` bound for the periodization** (Synopsis 3.11(b); `GAPS.md` entry 3.11). -/
theorem integral_norm_periodization_le {f : V → ℂ} (hf : Integrable f) {D : Set V}
    (hD : IsAddFundamentalDomain L D volume) :
    ∫ x in D, ‖∑' ℓ : L, f (x + ℓ)‖ ≤ ∫ x, ‖f x‖ := by
  by_cases hI : IntegrableOn (fun x => ‖∑' ℓ : L, f (x + ℓ)‖) D
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => norm_nonneg _) hI.1,
      integral_norm_eq_lintegral_eNorm hf.1,
      lintegral_congr fun x => ofReal_norm (∑' ℓ : L, f (x + ℓ))]
    refine ENNReal.toReal_mono (ne_of_lt (hasFiniteIntegral_iff_eNorm.mp hf.2)) ?_
    calc
      ∫⁻ x in D, ‖∑' ℓ : L, f (x + ℓ)‖ₑ
          ≤ ∫⁻ x in D, ∑' ℓ : L, ‖f (x + ℓ)‖ₑ :=
            lintegral_mono fun _ => eNorm_tsum_le_tsum_eNorm
      _ = ∫⁻ x, ‖f x‖ₑ := lintegral_eNorm_periodization L hf hD
  · rw [integral_undef hI]
    exact integral_nonneg fun _ => norm_nonneg _

end SFIT.Fourier
