/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Hilbert.Basic
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import SFIT.Hilbert.Pairs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Algebraic and spectral properties of the Hilbert transform

Statements of synopsis items 8.8–8.13 that are not purely pointwise: Titchmarsh's theorem
(8.8), the even and odd forms and the convolution rule (8.9, 8.10), the product identities of
Bedrosian and Tricomi (8.11), and the spectral theory of `H` on `L²` with the Riesz projections
and the eigenbasis `φₙ(x) = (1 + ix)ⁿ/(1 - ix)^{n+1}` (8.13). The pointwise symmetry and moment
rules of 8.9 and 8.10 are proved in `SFIT.Hilbert.Basic.PrincipalValue`.

The even and odd principal-value formulas are proved below, as is the eigenfunction identity for
`φₙ(x) = (1 + ix)ⁿ / (1 - ix)^{n+1}` (synopsis 8.13). The remaining statements are admitted.

Sources: King, *Hilbert Transforms*, Vol. 1, §4.6, (4.64)–(4.82), pp. 155–157, (4.157), p. 168,
§4.15, (4.257), p. 184, §4.16, (4.269)–(4.270), p. 187, §4.17, (4.328)–(4.344), pp. 195–197,
§4.22, (4.450)–(4.455), pp. 215–216.
-/

public section

open MeasureTheory Filter Set Complex
open scoped Real Topology ENNReal NNReal FourierTransform

namespace SFIT.Hilbert

/-! ### Titchmarsh's theorem (synopsis 8.8) -/

/-- Synopsis 8.8 (Titchmarsh): for `F ∈ L²(ℝ)` the following are equivalent:
(i) `Im F = H(Re F)` a.e.; (ii) `Re F = -H(Im F)` a.e.; (iii) `𝓕 F = 0` a.e. on `(-∞, 0)`;
(iv) `F` is the a.e. boundary value of a holomorphic `G` on the upper half-plane with
`sup_{y > 0} ∫ |G(x + iy)|² dx < ∞`. GAPS entry 8.8; King, *Hilbert Transforms*, Vol. 1,
§4.22, (4.450)–(4.455), pp. 215–216 (with the uniform bound in (iv), see the reference guide). -/
theorem tfae_mem_upperHardyTwo (F : Lp ℂ 2 (volume : Measure ℝ)) :
    List.TFAE
      [ (fun x => ((F x).im : ℂ)) =ᵐ[volume] hilbertTransform (fun x => ((F x).re : ℂ)),
        (fun x => ((F x).re : ℂ)) =ᵐ[volume] -hilbertTransform (fun x => ((F x).im : ℂ)),
        F ∈ upperHardyTwo,
        ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {z | 0 < z.im} ∧
          (∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ y > (0 : ℝ), ∫⁻ x : ℝ, ‖G (x + y * I)‖ₑ ^ 2 ≤ C) ∧
          ∀ᵐ x : ℝ, Tendsto (fun y : ℝ => G (x + y * I)) (𝓝[>] 0) (𝓝 (F x)) ] := by
  sorry

/-- Synopsis 8.8 (Titchmarsh, the holomorphic extension): for `F ∈ upperHardyTwo`,
`G(z) = ∫_0^∞ 𝓕F(ξ) e^{2πizξ} dξ` is holomorphic on the upper half-plane and has boundary
values `F` almost everywhere. GAPS entry 8.8; King, *Hilbert Transforms*, Vol. 1, (4.452),
p. 215. -/
theorem tendsto_integral_fourier_mul_exp_of_mem_upperHardyTwo
    {F : Lp ℂ 2 (volume : Measure ℝ)} (hF : F ∈ upperHardyTwo) :
    DifferentiableOn ℂ (fun z : ℂ => ∫ ξ in Ioi (0 : ℝ),
        Lp.fourierTransformₗᵢ ℝ ℂ F ξ * cexp (2 * π * I * z * ξ)) {z | 0 < z.im} ∧
      ∀ᵐ (x : ℝ), Tendsto (fun y : ℝ => ∫ ξ in Ioi (0 : ℝ),
        Lp.fourierTransformₗᵢ ℝ ℂ F ξ * cexp (2 * π * I * ((x : ℂ) + y * I) * ξ)) (𝓝[>] 0)
        (𝓝 (F x)) := by
  sorry

/-- Synopsis 8.8, example: for `a ∈ ℝ` and `b > 0`, `F(x) = (x + a + ib)⁻¹` lies in `L²` and in
`upperHardyTwo`. GAPS entry 8.8; King, *Hilbert Transforms*, Vol. 1, (4.455), p. 216. -/
theorem exists_memLp_inv_add_mem_upperHardyTwo (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ h : MemLp (fun x : ℝ => ((x : ℂ) + a + b * I)⁻¹) 2 volume, h.toLp _ ∈ upperHardyTwo := by
  sorry

/-! ### Even and odd functions; convolution (synopsis 8.9, 8.10) -/

/-- GAPS entry 8.9: the even combination of Hilbert kernels is `2x / (x² - y²)`. -/
theorem inv_sub_add_inv_add {x y : ℝ} (h : x ^ 2 ≠ y ^ 2) :
    (x - y)⁻¹ + (x + y)⁻¹ = 2 * x * (x ^ 2 - y ^ 2)⁻¹ := by
  have h1 : x - y ≠ 0 := by
    intro h0
    exact h (by simp [sub_eq_zero.mp h0])
  have h2 : x + y ≠ 0 := by
    intro h0
    exact h (by rw [add_eq_zero_iff_eq_neg.mp h0, neg_sq])
  field_simp [h1, h2]
  ring

/-- GAPS entry 8.9: the odd combination of Hilbert kernels is `2y / (x² - y²)`. -/
theorem inv_sub_sub_inv_add {x y : ℝ} (h : x ^ 2 ≠ y ^ 2) :
    (x - y)⁻¹ - (x + y)⁻¹ = 2 * y * (x ^ 2 - y ^ 2)⁻¹ := by
  have h1 : x - y ≠ 0 := by
    intro h0
    exact h (by simp [sub_eq_zero.mp h0])
  have h2 : x + y ≠ 0 := by
    intro h0
    exact h (by rw [add_eq_zero_iff_eq_neg.mp h0, neg_sq])
  field_simp [h1, h2]
  ring

/-- GAPS entry 8.9: division by a real is scalar multiplication by its inverse. -/
theorem div_eq_inv_smul (r : ℝ) (z : ℂ) : z / r = r⁻¹ • z := by
  rw [div_eq_mul_inv, real_smul, ofReal_inv, mul_comm]

/-- GAPS entry 8.9: pointwise even folding of the Hilbert kernel, off `y² = x²`. -/
theorem even_kernel_div {x y : ℝ} {z : ℂ} (h : x ^ 2 ≠ y ^ 2) :
    (x - y)⁻¹ • z + (x + y)⁻¹ • z = (2 * x) • (z / (x ^ 2 - y ^ 2)) := by
  rw [← add_smul, inv_sub_add_inv_add h, mul_smul, ← div_eq_inv_smul]
  congr 1
  rw [div_eq_mul_inv, div_eq_mul_inv]
  congr 1
  push_cast
  ring

/-- GAPS entry 8.9: pointwise odd folding of the Hilbert kernel, off `y² = x²`. -/
theorem odd_kernel_div {x y : ℝ} {z : ℂ} (h : x ^ 2 ≠ y ^ 2) :
    (x - y)⁻¹ • z - (x + y)⁻¹ • z = (2 : ℝ) • (y * z / (x ^ 2 - y ^ 2)) := by
  rw [← sub_smul, inv_sub_sub_inv_add h]
  have hfac : 2 * y * (x ^ 2 - y ^ 2)⁻¹ = 2 * (y * (x ^ 2 - y ^ 2)⁻¹) := by ring
  rw [hfac, mul_smul]
  congr 1
  rw [mul_smul, ← div_eq_inv_smul, real_smul, mul_div_assoc]
  congr 1
  rw [div_eq_mul_inv, div_eq_mul_inv]
  congr 1
  push_cast
  ring

/-- GAPS entry 8.9: the real prefactor `2x / π` matches scalar multiplication by `π⁻¹`. -/
theorem pi_inv_smul_two_mul (x : ℝ) (z : ℂ) :
    π⁻¹ • ((2 * x) • z) = (2 * x / π : ℂ) * z := by
  rw [smul_smul, real_smul, div_eq_mul_inv]
  push_cast
  ring

/-- GAPS entry 8.9: the real prefactor `2 / π` matches scalar multiplication by `π⁻¹`. -/
theorem pi_inv_smul_two (z : ℂ) : π⁻¹ • ((2 : ℝ) • z) = (2 / π : ℂ) * z := by
  simpa [mul_one] using pi_inv_smul_two_mul 1 z

/-- GAPS entry 8.9: `{y | ε < |x - y|}` is the union of the two outer half-lines. -/
theorem setOf_lt_abs_sub_eq (x ε : ℝ) :
    {y : ℝ | ε < |x - y|} = Iio (x - ε) ∪ Ioi (x + ε) := by
  ext y
  simp only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs, neg_sub]
  constructor <;> rintro (h | h) <;> [exact Or.inl (by linarith); exact Or.inr (by linarith);
    exact Or.inl (by linarith); exact Or.inr (by linarith)]

/-- GAPS entry 8.9: on the positive half-line the same cut is an open interval union a ray. -/
theorem setOf_pos_lt_abs_sub_eq {x ε : ℝ} (h : 0 ≤ x + ε) :
    {y : ℝ | 0 < y ∧ ε < |x - y|} = Ioo 0 (x - ε) ∪ Ioi (x + ε) := by
  ext y
  simp only [mem_ofPred_eq, mem_union, mem_Ioo, mem_Ioi, lt_abs, neg_sub]
  constructor
  · rintro ⟨hy, h | h⟩
    · exact Or.inl ⟨hy, by linarith⟩
    · exact Or.inr (by linarith)
  · rintro (⟨hy, h⟩ | h)
    · exact ⟨hy, Or.inl (by linarith)⟩
    · exact ⟨by linarith, Or.inr (by linarith)⟩

/-- GAPS entry 8.9: `(-∞, b)` splits at `a ≤ b` into `(-∞, a)` and `[a, b)`. -/
theorem Iio_eq_Iio_union_Ico {a b : ℝ} (h : a ≤ b) : Iio b = Iio a ∪ Ico a b := by
  ext y
  simp only [mem_Iio, mem_union, mem_Ico]
  constructor
  · intro hy
    rcases lt_or_ge y a with hy' | hy'
    · exact Or.inl hy'
    · exact Or.inr ⟨hy', hy⟩
  · rintro (hy | hy)
    · exact hy.trans_le h
    · exact hy.2

/-- GAPS entry 8.9: the positive principal-value set is measurable. -/
theorem measurableSet_pos_trunc (ε x : ℝ) :
    MeasurableSet {y : ℝ | 0 < y ∧ ε < |x - y|} := by
  have hEq : {y | 0 < y ∧ ε < |x - y|} = Ioi 0 ∩ {y | ε < |x - y|} := by
    ext y
    simp
  exact hEq ▸ measurableSet_Ioi.inter (measurableSet_lt_abs_sub ε x)

/-- GAPS entry 8.9: the gap `[x - ε, x + ε]` is disjoint from the positive principal-value set. -/
theorem disjoint_pos_trunc_Icc (x ε : ℝ) :
    Disjoint {y : ℝ | 0 < y ∧ ε < |x - y|} (Icc (x - ε) (x + ε)) := by
  refine disjoint_left.2 fun y hy hyM => ?_
  rw [mem_Icc] at hyM
  have hy' : 0 < y ∧ ε < |x - y| := hy
  have hle : |x - y| ≤ ε := abs_le.2 ⟨by linarith [hyM.2], by linarith [hyM.1]⟩
  linarith [hy'.2, hle]

/-- GAPS entry 8.9: for `ε < x`, `(0, ∞)` is the positive principal-value set plus the gap. -/
theorem Ioi_eq_pos_trunc_union_Icc {x ε : ℝ} (hεx : ε < x) :
    Ioi 0 = {y | 0 < y ∧ ε < |x - y|} ∪ Icc (x - ε) (x + ε) := by
  ext y
  simp only [mem_Ioi, mem_union, mem_ofPred_eq, mem_Icc]
  constructor
  · intro hy
    by_cases h : ε < |x - y|
    · exact Or.inl ⟨hy, h⟩
    · have hle : |x - y| ≤ ε := le_of_not_gt h
      rw [abs_le] at hle
      exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨hy, _⟩ | hy)
    · exact hy
    · linarith [hεx, hy.1, hy.2]

/-- GAPS entry 8.9: off the diagonal `y² ≠ x²` on the positive principal-value set. -/
theorem sq_ne_sq_of_mem_pos_trunc {x ε y : ℝ} (hx : 0 < x) (hε : 0 < ε)
    (hy : 0 < y ∧ ε < |x - y|) : x ^ 2 ≠ y ^ 2 := by
  intro hsq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hxy | hxy
  · have hlt : ε < 0 := by
      rw [hxy] at hy
      simpa [sub_self, abs_zero] using hy.2
    linarith [hε, hlt]
  · linarith [hxy, hx, hy.1]

/-- GAPS entry 8.9: for `x > 0` and `f ∈ Lᵖ`, `u ↦ f(-u) / (x + u)` is integrable on `(0, ∞)`. -/
theorem integrableOn_inv_add_smul_comp_neg {f : ℝ → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hf : MemLp f p) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u => (x + u)⁻¹ • f (-u)) (Ioi 0) := by
  have hε : 0 < x / 2 := half_pos hx
  have hS := integrableOn_inv_sub_smul_of_memLp hp hp' hf x hε
  have hsub : Iio (0 : ℝ) ⊆ {y | x / 2 < |x - y|} := by
    intro y hy
    have hy0 : y < 0 := hy
    rw [mem_ofPred_eq, abs_of_pos (sub_pos.2 (hy0.trans hx))]
    linarith [hy0, hx]
  have hIio := hS.mono_set hsub
  have hiff := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding (f := fun y => (x - y)⁻¹ • f y) (s := Iio (0 : ℝ))
  have hpre : Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi 0 := by
    ext y
    simp
  rw [hpre] at hiff
  refine (hiff.2 hIio).congr_fun ?_ measurableSet_Ioi
  intro u _
  simp [sub_neg_eq_add]

/-- GAPS entry 8.9: for `0 < ε < x`, the truncated kernel splits into the negative axis and the
positive principal-value set. -/
theorem integral_inv_sub_smul_eq_Iio_add_target {f : ℝ → ℂ} {x ε : ℝ} (hε : 0 < ε)
    (hεx : ε < x) (hf : IntegrableOn (fun y => (x - y)⁻¹ • f y) {y | ε < |x - y|}) :
    (∫ y in {y | ε < |x - y|}, (x - y)⁻¹ • f y) =
      (∫ y in Iio 0, (x - y)⁻¹ • f y) +
        (∫ y in {y | 0 < y ∧ ε < |x - y|}, (x - y)⁻¹ • f y) := by
  set φ : ℝ → ℂ := fun y => (x - y)⁻¹ • f y
  have hS : {y | ε < |x - y|} = Iio (x - ε) ∪ Ioi (x + ε) := setOf_lt_abs_sub_eq x ε
  have hI : Iio (x - ε) = Iio 0 ∪ Ico 0 (x - ε) :=
    Iio_eq_Iio_union_Ico (by linarith : (0 : ℝ) ≤ x - ε)
  have hT : {y | 0 < y ∧ ε < |x - y|} = Ioo 0 (x - ε) ∪ Ioi (x + ε) :=
    setOf_pos_lt_abs_sub_eq (by linarith : (0 : ℝ) ≤ x + ε)
  have hdisj : Disjoint (Iio (x - ε)) (Ioi (x + ε)) :=
    (Iic_disjoint_Ioi (by linarith : x - ε ≤ x + ε)).mono_left Iio_subset_Iic_self
  have hdisj0 : Disjoint (Iio (0 : ℝ)) (Ico 0 (x - ε)) :=
    (Iio_disjoint_Ici le_rfl).mono_right Ico_subset_Ici_self
  have hdisjT : Disjoint (Ioo (0 : ℝ) (x - ε)) (Ioi (x + ε)) :=
    (Iic_disjoint_Ioi (by linarith : x - ε ≤ x + ε)).mono_left
      (Ioo_subset_Iio_self.trans Iio_subset_Iic_self)
  have hfU : IntegrableOn φ (Iio (x - ε) ∪ Ioi (x + ε)) := by simpa [← hS] using hf
  have hA : IntegrableOn φ (Iio (x - ε)) := hfU.mono_set subset_union_left
  have hB : IntegrableOn φ (Ioi (x + ε)) := hfU.mono_set subset_union_right
  have h1 := setIntegral_union hdisj measurableSet_Ioi hA hB
  have hIU : IntegrableOn φ (Iio 0 ∪ Ico 0 (x - ε)) := by simpa [← hI] using hA
  have hC : IntegrableOn φ (Iio 0) := hIU.mono_set subset_union_left
  have hD : IntegrableOn φ (Ico 0 (x - ε)) := hIU.mono_set subset_union_right
  have h2 := setIntegral_union hdisj0 measurableSet_Ico hC hD
  have hco : ∫ y in Ico 0 (x - ε), φ y = ∫ y in Ioo 0 (x - ε), φ y :=
    integral_Ico_eq_integral_Ioo
  have hE : IntegrableOn φ (Ioo 0 (x - ε)) := hD.mono_set Ioo_subset_Ico_self
  have h3 := setIntegral_union hdisjT measurableSet_Ioi hE hB
  calc
    (∫ y in {y | ε < |x - y|}, φ y) =
        (∫ y in Iio (x - ε), φ y) + (∫ y in Ioi (x + ε), φ y) := by
      rw [hS, h1]
    _ = ((∫ y in Iio 0, φ y) + (∫ y in Ico 0 (x - ε), φ y)) +
          (∫ y in Ioi (x + ε), φ y) := by
      rw [hI, h2]
    _ = ((∫ y in Iio 0, φ y) + (∫ y in Ioo 0 (x - ε), φ y)) +
          (∫ y in Ioi (x + ε), φ y) := by
      rw [hco]
    _ = (∫ y in Iio 0, φ y) + (∫ y in {y | 0 < y ∧ ε < |x - y|}, φ y) := by
      rw [add_assoc, ← h3, ← hT]

/-- GAPS entry 8.9: the even combination integrates to the scaled target integrand. -/
theorem integral_even_kernel {f : ℝ → ℂ} {x : ℝ} (hx : 0 < x) {ε : ℝ} (hε : 0 < ε) :
    (∫ y in {y | 0 < y ∧ ε < |x - y|},
        (x - y)⁻¹ • f y + (x + y)⁻¹ • f y) =
      (2 * x) • (∫ y in {y | 0 < y ∧ ε < |x - y|}, f y / (x ^ 2 - y ^ 2)) := by
  rw [setIntegral_congr_fun (measurableSet_pos_trunc ε x) fun y hy =>
    even_kernel_div (sq_ne_sq_of_mem_pos_trunc hx hε hy), integral_smul]

/-- GAPS entry 8.9: the odd combination integrates to the scaled target integrand. -/
theorem integral_odd_kernel {f : ℝ → ℂ} {x : ℝ} (hx : 0 < x) {ε : ℝ} (hε : 0 < ε) :
    (∫ y in {y | 0 < y ∧ ε < |x - y|},
        (x - y)⁻¹ • f y - (x + y)⁻¹ • f y) =
      (2 : ℝ) • (∫ y in {y | 0 < y ∧ ε < |x - y|}, y * f y / (x ^ 2 - y ^ 2)) := by
  rw [setIntegral_congr_fun (measurableSet_pos_trunc ε x) fun y hy =>
    odd_kernel_div (sq_ne_sq_of_mem_pos_trunc hx hε hy), integral_smul]

/-- GAPS entry 8.9: integrals of an `L¹` function on `(0, ∞)` over `[x - ε, x + ε]` tend to `0`. -/
theorem tendsto_pi_inv_integral_Icc {g : ℝ → ℂ} {x : ℝ} (hx : 0 < x) (hg : IntegrableOn g (Ioi 0)) :
    Tendsto (fun ε : ℝ => π⁻¹ • ∫ y in Icc (x - ε) (x + ε), g y) (𝓝[>] 0) (𝓝 0) := by
  have hint : Integrable ((Ioi (0 : ℝ)).indicator g) :=
    (integrable_indicator_iff measurableSet_Ioi).2 hg
  have hvol : Tendsto (fun ε : ℝ => volume (Icc (x - ε) (x + ε))) (𝓝[>] 0) (𝓝 0) := by
    have hEq : (fun ε : ℝ => volume (Icc (x - ε) (x + ε))) =
        fun ε => ENNReal.ofReal (2 * ε) := by
      funext ε
      rw [Real.volume_Icc]
      exact congr_arg ENNReal.ofReal (by ring)
    have hmul : Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      simpa using (continuous_id.const_mul (2 : ℝ)).tendsto (0 : ℝ)
    rw [hEq]
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hmul
  have h0 : Tendsto (fun ε => π⁻¹ • ∫ y in Icc (x - ε) (x + ε),
      (Ioi (0 : ℝ)).indicator g y) (𝓝[>] 0) (𝓝 0) := by
    simpa [smul_zero] using (hint.tendsto_setIntegral_nhds_zero hvol).const_smul π⁻¹
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hx)] with ε _ hεx
  refine congr_arg (fun z : ℂ => π⁻¹ • z) ?_
  refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
  exact indicator_of_mem (lt_of_lt_of_le (sub_pos.2 hεx) hy.1) g

/-- GAPS entry 8.9: adding a null contribution does not change the limit at `0+`. -/
theorem tendsto_iff_add_tendsto_zero {a b e : ℝ → ℂ} {L : ℂ} (he : Tendsto e (𝓝[>] 0) (𝓝 0))
    (heq : a =ᶠ[𝓝[>] (0 : ℝ)] fun ε => b ε + e ε) :
    Tendsto a (𝓝[>] 0) (𝓝 L) ↔ Tendsto b (𝓝[>] 0) (𝓝 L) := by
  constructor
  · intro h
    have hsub : Tendsto (fun ε => a ε - e ε) (𝓝[>] 0) (𝓝 L) := by
      simpa using h.sub he
    exact hsub.congr' (heq.mono fun ε hε => by rw [hε, add_sub_cancel_right])
  · intro h
    have hadd : Tendsto (fun ε => b ε + e ε) (𝓝[>] 0) (𝓝 L) := by
      simpa using h.add he
    exact hadd.congr' heq.symm

/-- GAPS entry 8.9: reflection anticommutes with the principal value, in both directions. -/
theorem hasHilbertTransformAt_comp_neg_iff {f : ℝ → ℂ} {L : ℂ} {x : ℝ} :
    HasHilbertTransformAt (fun y => f (-y)) (-L) x ↔ HasHilbertTransformAt f L (-x) := by
  constructor
  · intro h
    have h0 : HasHilbertTransformAt (fun y => f (-y)) (-L) (-(-x)) := by
      simpa [neg_neg] using h
    have h' := h0.comp_neg
    have hfun : (fun y => f (- - y)) = f := by
      ext y
      simp
    simpa [hfun, neg_neg] using h'
  · intro h
    exact h.comp_neg

/-- GAPS entry 8.9: an even function has an odd Hilbert transform, at points of existence. -/
theorem hasHilbertTransformAt_even_neg_iff {f : ℝ → ℂ} (heven : ∀ y, f (-y) = f y) {L : ℂ}
    {x : ℝ} : HasHilbertTransformAt f L x ↔ HasHilbertTransformAt f (-L) (-x) := by
  have hfun : (fun y => f (-y)) = f := funext heven
  simpa [hfun, neg_neg] using hasHilbertTransformAt_comp_neg_iff (f := f) (L := -L) (x := x)

/-- GAPS entry 8.9: an odd function has an even Hilbert transform, at points of existence. -/
theorem hasHilbertTransformAt_odd_neg_iff {f : ℝ → ℂ} (hodd : ∀ y, f (-y) = -f y) {L : ℂ}
    {x : ℝ} : HasHilbertTransformAt f L x ↔ HasHilbertTransformAt f L (-x) := by
  have hfun : (fun y => f (-y)) = -f := funext hodd
  have hneg : HasHilbertTransformAt (-f) (-L) x ↔ HasHilbertTransformAt f L x := by
    constructor <;> intro h <;> simpa using h.neg
  rw [← hneg]
  simpa [hfun] using hasHilbertTransformAt_comp_neg_iff (f := f) (L := L) (x := x)

/-- GAPS entry 8.9: for `0 < ε < x` and even `f`, the truncation equals the folded integral plus
the integral of `f(y)/(x + y)` across the gap `[x - ε, x + ε]`. -/
theorem hilbertTruncated_eq_even_target_add {f : ℝ → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hf : MemLp f p) (heven : ∀ y, f (-y) = f y) {x : ℝ} (hx : 0 < x) {ε : ℝ} (hε : 0 < ε)
    (hεx : ε < x) :
    hilbertTruncated f ε x =
      (2 * x / π : ℂ) * (∫ y in {y | 0 < y ∧ ε < |x - y|}, f y / (x ^ 2 - y ^ 2)) +
        π⁻¹ • (∫ y in Icc (x - ε) (x + ε), (x + y)⁻¹ • f y) := by
  set φ : ℝ → ℂ := fun y => (x - y)⁻¹ • f y
  set ψ : ℝ → ℂ := fun y => (x + y)⁻¹ • f y
  set T : Set ℝ := {y | 0 < y ∧ ε < |x - y|}
  set M : Set ℝ := Icc (x - ε) (x + ε)
  have hSint := integrableOn_inv_sub_smul_of_memLp hp hp' hf x hε
  have hsplit := integral_inv_sub_smul_eq_Iio_add_target hε hεx hSint
  have href : (∫ y in Iio 0, φ y) = (∫ u in Ioi 0, ψ u) := by
    have hcomp : (∫ y in Iic 0, φ y) = (∫ u in Ioi 0, φ (-u)) := by
      simp [neg_zero]
    rw [← integral_Iic_eq_integral_Iio, hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp [φ, ψ, heven]
  have hψ : IntegrableOn ψ (Ioi 0) := by
    refine (integrableOn_inv_add_smul_comp_neg hp hp' hf hx).congr_fun ?_ measurableSet_Ioi
    intro u _
    simp [ψ, heven]
  have hIoi : Ioi (0 : ℝ) = T ∪ M := Ioi_eq_pos_trunc_union_Icc hεx
  have hψT : IntegrableOn ψ T := hψ.mono_set fun y hy => by rw [hIoi]; exact Or.inl hy
  have hψM : IntegrableOn ψ M := hψ.mono_set fun y hy => by rw [hIoi]; exact Or.inr hy
  have hψsplit := setIntegral_union (disjoint_pos_trunc_Icc x ε) measurableSet_Icc hψT hψM
  rw [← hIoi] at hψsplit
  have hφT : IntegrableOn φ T := hSint.mono_set fun y hy => hy.2
  have hsum := integral_even_kernel (f := f) hx hε
  rw [hilbertTruncated_def]
  calc
    π⁻¹ • (∫ y in {y | ε < |x - y|}, φ y) =
        π⁻¹ • ((∫ y in Iio 0, φ y) + (∫ y in T, φ y)) := by rw [hsplit]
    _ = π⁻¹ • ((∫ u in Ioi 0, ψ u) + (∫ y in T, φ y)) := by rw [href]
    _ = π⁻¹ • (((∫ y in T, ψ y) + (∫ y in M, ψ y)) + (∫ y in T, φ y)) := by
      rw [hψsplit]
    _ = π⁻¹ • (((∫ y in T, φ y) + (∫ y in T, ψ y)) + (∫ y in M, ψ y)) := by
      congr 1
      abel
    _ = π⁻¹ • ((∫ y in T, φ y + ψ y) + (∫ y in M, ψ y)) := by
      rw [← integral_add hφT hψT]
    _ = π⁻¹ • ((2 * x) • (∫ y in T, f y / (x ^ 2 - y ^ 2)) + (∫ y in M, ψ y)) := by
      rw [hsum]
    _ = π⁻¹ • ((2 * x) • (∫ y in T, f y / (x ^ 2 - y ^ 2))) +
          π⁻¹ • (∫ y in M, ψ y) := by
      rw [smul_add]
    _ = (2 * x / π : ℂ) * (∫ y in T, f y / (x ^ 2 - y ^ 2)) +
          π⁻¹ • (∫ y in M, ψ y) := by
      rw [pi_inv_smul_two_mul]

/-- GAPS entry 8.9: for `0 < ε < x` and odd `f`, the truncation equals the folded integral minus
the integral of `f(y)/(x + y)` across the gap `[x - ε, x + ε]`. -/
theorem hilbertTruncated_eq_odd_target_sub {f : ℝ → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hf : MemLp f p) (hodd : ∀ y, f (-y) = -f y) {x : ℝ} (hx : 0 < x) {ε : ℝ} (hε : 0 < ε)
    (hεx : ε < x) :
    hilbertTruncated f ε x =
      (2 / π : ℂ) * (∫ y in {y | 0 < y ∧ ε < |x - y|}, y * f y / (x ^ 2 - y ^ 2)) -
        π⁻¹ • (∫ y in Icc (x - ε) (x + ε), (x + y)⁻¹ • f y) := by
  set φ : ℝ → ℂ := fun y => (x - y)⁻¹ • f y
  set ψ : ℝ → ℂ := fun y => (x + y)⁻¹ • f y
  set T : Set ℝ := {y | 0 < y ∧ ε < |x - y|}
  set M : Set ℝ := Icc (x - ε) (x + ε)
  have hSint := integrableOn_inv_sub_smul_of_memLp hp hp' hf x hε
  have hsplit := integral_inv_sub_smul_eq_Iio_add_target hε hεx hSint
  have href : (∫ y in Iio 0, φ y) = - (∫ u in Ioi 0, ψ u) := by
    have hcomp : (∫ y in Iic 0, φ y) = (∫ u in Ioi 0, φ (-u)) := by
      simp [neg_zero]
    rw [← integral_Iic_eq_integral_Iio, hcomp, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp [φ, ψ, hodd]
  have hψ : IntegrableOn ψ (Ioi 0) := by
    have hneg : IntegrableOn (fun u => -ψ u) (Ioi 0) := by
      refine (integrableOn_inv_add_smul_comp_neg hp hp' hf hx).congr_fun ?_ measurableSet_Ioi
      intro u _
      simp [ψ, hodd, smul_neg]
    exact (integrableOn_fun_neg_iff).1 hneg
  have hIoi : Ioi (0 : ℝ) = T ∪ M := Ioi_eq_pos_trunc_union_Icc hεx
  have hψT : IntegrableOn ψ T := hψ.mono_set fun y hy => by rw [hIoi]; exact Or.inl hy
  have hψM : IntegrableOn ψ M := hψ.mono_set fun y hy => by rw [hIoi]; exact Or.inr hy
  have hψsplit := setIntegral_union (disjoint_pos_trunc_Icc x ε) measurableSet_Icc hψT hψM
  rw [← hIoi] at hψsplit
  have hφT : IntegrableOn φ T := hSint.mono_set fun y hy => hy.2
  have hsum := integral_odd_kernel (f := f) hx hε
  rw [hilbertTruncated_def]
  calc
    π⁻¹ • (∫ y in {y | ε < |x - y|}, φ y) =
        π⁻¹ • ((∫ y in Iio 0, φ y) + (∫ y in T, φ y)) := by rw [hsplit]
    _ = π⁻¹ • (-(∫ u in Ioi 0, ψ u) + (∫ y in T, φ y)) := by rw [href]
    _ = π⁻¹ • (-((∫ y in T, ψ y) + (∫ y in M, ψ y)) + (∫ y in T, φ y)) := by
      rw [hψsplit]
    _ = π⁻¹ • (((∫ y in T, φ y) - (∫ y in T, ψ y)) - (∫ y in M, ψ y)) := by
      congr 1
      abel
    _ = π⁻¹ • ((∫ y in T, φ y - ψ y) - (∫ y in M, ψ y)) := by
      rw [← integral_sub hφT hψT]
    _ = π⁻¹ • ((2 : ℝ) • (∫ y in T, y * f y / (x ^ 2 - y ^ 2)) -
          (∫ y in M, ψ y)) := by
      rw [hsum]
    _ = π⁻¹ • ((2 : ℝ) • (∫ y in T, y * f y / (x ^ 2 - y ^ 2))) -
          π⁻¹ • (∫ y in M, ψ y) := by
      rw [smul_sub]
    _ = (2 / π : ℂ) * (∫ y in T, y * f y / (x ^ 2 - y ^ 2)) -
          π⁻¹ • (∫ y in M, ψ y) := by
      rw [pi_inv_smul_two]

/-- GAPS entry 8.9: the even formula at `x > 0`, with the principal value taken at `y = x`. -/
theorem hasHilbertTransformAt_iff_of_even_pos {f : ℝ → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hf : MemLp f p) (heven : ∀ y, f (-y) = f y) {x : ℝ} (hx : 0 < x) {L : ℂ} :
    HasHilbertTransformAt f L x ↔
      Tendsto (fun ε => (2 * x / π : ℂ) *
        ∫ y in {y : ℝ | 0 < y ∧ ε < |(|x|) - y|}, f y / (x ^ 2 - y ^ 2)) (𝓝[>] 0) (𝓝 L) := by
  have hax : |x| = x := abs_of_pos hx
  rw [hax]
  set goal : ℝ → ℂ := fun ε =>
    (2 * x / π : ℂ) * ∫ y in {y | 0 < y ∧ ε < |x - y|}, f y / (x ^ 2 - y ^ 2)
  set err : ℝ → ℂ := fun ε => π⁻¹ • ∫ y in Icc (x - ε) (x + ε), (x + y)⁻¹ • f y
  have herr : Tendsto err (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_pi_inv_integral_Icc hx ?_
    refine (integrableOn_inv_add_smul_comp_neg hp hp' hf hx).congr_fun ?_ measurableSet_Ioi
    intro u _
    simp [heven]
  have heq : (fun ε => hilbertTruncated f ε x) =ᶠ[𝓝[>] (0 : ℝ)] fun ε => goal ε + err ε := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hx)]
      with ε hε hεx
    simpa [goal, err] using
      hilbertTruncated_eq_even_target_add hp hp' hf heven hx hε hεx
  exact tendsto_iff_add_tendsto_zero herr heq

/-- GAPS entry 8.9: the odd formula at `x > 0`, with the principal value taken at `y = x`. -/
theorem hasHilbertTransformAt_iff_of_odd_pos {f : ℝ → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hf : MemLp f p) (hodd : ∀ y, f (-y) = -f y) {x : ℝ} (hx : 0 < x) {L : ℂ} :
    HasHilbertTransformAt f L x ↔
      Tendsto (fun ε => (2 / π : ℂ) *
        ∫ y in {y : ℝ | 0 < y ∧ ε < |(|x|) - y|}, y * f y / (x ^ 2 - y ^ 2)) (𝓝[>] 0)
        (𝓝 L) := by
  have hax : |x| = x := abs_of_pos hx
  rw [hax]
  set goal : ℝ → ℂ := fun ε =>
    (2 / π : ℂ) * ∫ y in {y | 0 < y ∧ ε < |x - y|}, y * f y / (x ^ 2 - y ^ 2)
  set err : ℝ → ℂ := fun ε =>
    -(π⁻¹ • ∫ y in Icc (x - ε) (x + ε), (x + y)⁻¹ • f y)
  have hψ : IntegrableOn (fun u => (x + u)⁻¹ • f u) (Ioi 0) := by
    have hneg : IntegrableOn (fun u => -((x + u)⁻¹ • f u)) (Ioi 0) := by
      refine (integrableOn_inv_add_smul_comp_neg hp hp' hf hx).congr_fun ?_ measurableSet_Ioi
      intro u _
      simp [hodd, smul_neg]
    exact (integrableOn_fun_neg_iff).1 hneg
  have herr : Tendsto err (𝓝[>] 0) (𝓝 0) := by
    simpa [err, neg_zero] using (tendsto_pi_inv_integral_Icc hx hψ).neg
  have heq : (fun ε => hilbertTruncated f ε x) =ᶠ[𝓝[>] (0 : ℝ)] fun ε => goal ε + err ε := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hx)]
      with ε hε hεx
    simpa [goal, err, sub_eq_add_neg] using
      hilbertTruncated_eq_odd_target_sub hp hp' hf hodd hx hε hεx
  exact tendsto_iff_add_tendsto_zero herr heq

/-- GAPS entry 8.9: negating the prefactor negates the limit. -/
theorem tendsto_neg_prefactor_iff {c : ℂ} {g : ℝ → ℂ} {L : ℂ} :
    Tendsto (fun ε => (-c) * g ε) (𝓝[>] 0) (𝓝 (-L)) ↔
      Tendsto (fun ε => c * g ε) (𝓝[>] 0) (𝓝 L) := by
  constructor
  · intro h
    simpa [neg_mul, neg_neg] using h.neg
  · intro h
    simpa [neg_mul] using h.neg

/-- Synopsis 8.9: for even `f ∈ Lᵖ`, `1 ≤ p < ∞`, and `x ≠ 0`,
`Hf(x) = (2x/π) p.v.∫_0^∞ f(y)/(x² - y²) dy`, the principal value taken at `y = |x|`.
GAPS entry 8.9; King, *Hilbert Transforms*, Vol. 1, (4.82), p. 157. -/
theorem hasHilbertTransformAt_iff_of_even {f : ℝ → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hf : MemLp f p) (heven : ∀ y, f (-y) = f y) {x : ℝ} (hx : x ≠ 0) {L : ℂ} :
    HasHilbertTransformAt f L x ↔
      Tendsto (fun ε => (2 * x / π : ℂ) *
        ∫ y in {y : ℝ | 0 < y ∧ ε < |(|x|) - y|}, f y / (x ^ 2 - y ^ 2)) (𝓝[>] 0) (𝓝 L) := by
  rcases hx.lt_or_gt with hx | hx
  · rw [hasHilbertTransformAt_even_neg_iff heven]
    rw [hasHilbertTransformAt_iff_of_even_pos hp hp' hf heven (neg_pos.mpr hx)]
    refine Iff.trans ?_ tendsto_neg_prefactor_iff
    refine iff_of_eq ?_
    congr 1
    funext ε
    have hc : (2 : ℂ) * ↑(-x) / ↑π = -((2 : ℂ) * ↑x / ↑π) := by
      rw [ofReal_neg]
      ring
    rw [hc]
    congr 1
    have hset : {y : ℝ | 0 < y ∧ ε < |(|-x|) - y|} =
        {y : ℝ | 0 < y ∧ ε < |(|x|) - y|} := by
      ext y
      simp [abs_neg]
    rw [hset]
    refine setIntegral_congr_fun (measurableSet_pos_trunc ε |x|) fun y _ => ?_
    rw [ofReal_neg, neg_sq]
  · exact hasHilbertTransformAt_iff_of_even_pos hp hp' hf heven hx

/-- Synopsis 8.9: for odd `f ∈ Lᵖ`, `1 ≤ p < ∞`, and `x ≠ 0`,
`Hf(x) = (2/π) p.v.∫_0^∞ y f(y)/(x² - y²) dy`, the principal value taken at `y = |x|`.
GAPS entry 8.9; King, *Hilbert Transforms*, Vol. 1, (4.82), p. 157. -/
theorem hasHilbertTransformAt_iff_of_odd {f : ℝ → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hf : MemLp f p) (hodd : ∀ y, f (-y) = -f y) {x : ℝ} (hx : x ≠ 0) {L : ℂ} :
    HasHilbertTransformAt f L x ↔
      Tendsto (fun ε => (2 / π : ℂ) *
        ∫ y in {y : ℝ | 0 < y ∧ ε < |(|x|) - y|}, y * f y / (x ^ 2 - y ^ 2)) (𝓝[>] 0)
        (𝓝 L) := by
  rcases hx.lt_or_gt with hx | hx
  · rw [hasHilbertTransformAt_odd_neg_iff hodd]
    simpa [abs_neg, neg_sq] using
      hasHilbertTransformAt_iff_of_odd_pos hp hp' hf hodd (neg_pos.mpr hx)
  · exact hasHilbertTransformAt_iff_of_odd_pos hp hp' hf hodd hx

/-- Synopsis 8.10: for `f ∈ Lᵖ`, `1 < p < ∞`, and `h ∈ L¹`, `H(f * h) = (Hf) * h` almost
everywhere. GAPS entry 8.9; King, *Hilbert Transforms*, Vol. 1, (4.157), p. 168. -/
theorem hilbertTransform_convolution_ae {f h : ℝ → ℂ} {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞)
    (hf : MemLp f p) (hh : Integrable h) :
    hilbertTransform (fun x => ∫ t, f (x - t) * h t) =ᵐ[volume]
      fun x => ∫ t, hilbertTransform f (x - t) * h t := by
  sorry

/-! ### Bedrosian and Tricomi (synopsis 8.11) -/

/-- Synopsis 8.11 (Bedrosian): if `f, g ∈ L²`, `a > 0`, `𝓕f = 0` a.e. on `|ξ| > a` and
`𝓕g = 0` a.e. on `|ξ| < a`, then `H(fg) = f Hg` almost everywhere. GAPS entry 8.11; King,
*Hilbert Transforms*, Vol. 1, §4.15, (4.257), p. 184. -/
theorem hilbertTransform_mul_of_fourier_support {f g : ℝ → ℂ} (hf : MemLp f 2)
    (hg : MemLp g 2) {a : ℝ} (ha : 0 < a)
    (hfs : ∀ᵐ ξ, a < |ξ| → Lp.fourierTransformₗᵢ ℝ ℂ (hf.toLp f) ξ = 0)
    (hgs : ∀ᵐ ξ, |ξ| < a → Lp.fourierTransformₗᵢ ℝ ℂ (hg.toLp g) ξ = 0) :
    hilbertTransform (f * g) =ᵐ[volume] f * hilbertTransform g := by
  sorry

/-- Synopsis 8.11 (Tricomi): for `f ∈ L^{p₁}`, `g ∈ L^{p₂}`, `p₁, p₂ > 1`,
`1/p₁ + 1/p₂ < 1`: `H(f Hg + g Hf) = Hf Hg - fg` almost everywhere. GAPS entry 8.11; King,
*Hilbert Transforms*, Vol. 1, §4.16, (4.269)–(4.270), p. 187. -/
theorem hilbertTransform_tricomi {p₁ p₂ : ℝ≥0∞} (h₁ : 1 < p₁) (h₂ : 1 < p₂) (h₁' : p₁ ≠ ∞)
    (h₂' : p₂ ≠ ∞) (h : p₁⁻¹ + p₂⁻¹ < 1) {f g : ℝ → ℂ} (hf : MemLp f p₁) (hg : MemLp g p₂) :
    hilbertTransform (f * hilbertTransform g + g * hilbertTransform f) =ᵐ[volume]
      hilbertTransform f * hilbertTransform g - f * g := by
  sorry

/-- Synopsis 8.11 (Tricomi, eigenfunction case): under the hypotheses of
`hilbertTransform_tricomi`, if `Hf = αf` and `Hg = βg` almost everywhere with `α + β ≠ 0`, then
`H(fg) = ((αβ - 1)/(α + β)) fg` almost everywhere. GAPS entry 8.11; King, *Hilbert Transforms*,
Vol. 1, (4.270), p. 187. -/
theorem hilbertTransform_mul_of_eigen {p₁ p₂ : ℝ≥0∞} (h₁ : 1 < p₁) (h₂ : 1 < p₂)
    (h₁' : p₁ ≠ ∞) (h₂' : p₂ ≠ ∞) (h : p₁⁻¹ + p₂⁻¹ < 1) {f g : ℝ → ℂ} (hf : MemLp f p₁)
    (hg : MemLp g p₂) {α β : ℂ} (hα : hilbertTransform f =ᵐ[volume] α • f)
    (hβ : hilbertTransform g =ᵐ[volume] β • g) (hαβ : α + β ≠ 0) :
    hilbertTransform (f * g) =ᵐ[volume] ((α * β - 1) / (α + β)) • (f * g) := by
  sorry

/-! ### Spectrum, Riesz projections and the eigenbasis (synopsis 8.13) -/

/-- Synopsis 8.13: the spectrum of `H` on `L²(ℝ)` is `{i, -i}`. GAPS entry 8.13; King,
*Hilbert Transforms*, Vol. 1, §4.17, (4.328)–(4.334), pp. 195–196. -/
theorem spectrum_rieszTransform_real :
    spectrum ℂ (TauCeti.rieszTransform ℂ (1 : ℝ)) = {I, -I} := by
  sorry

/-- Synopsis 8.13: `P₊ = (1 + iH)/2` is an orthogonal projection on `L²(ℝ)`. GAPS entry 8.13;
King, *Hilbert Transforms*, Vol. 1, §4.18, (4.352), p. 199. -/
theorem isStarProjection_rieszProjection :
    IsStarProjection ((2⁻¹ : ℂ) • (1 + I • TauCeti.rieszTransform ℂ (1 : ℝ))) := by
  sorry

/-- Synopsis 8.13: the range of `P₊ = (1 + iH)/2` is the Hardy space `upperHardyTwo` of 8.8.
GAPS entry 8.13; King, *Hilbert Transforms*, Vol. 1, §4.18, (4.352), p. 199. -/
theorem range_rieszProjection :
    LinearMap.range (((2⁻¹ : ℂ) • (1 + I • TauCeti.rieszTransform ℂ (1 : ℝ)) :
        Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) :
        Lp ℂ 2 (volume : Measure ℝ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ)) = upperHardyTwo := by
  sorry

/-! ### Cayley eigenfunctions (synopsis 8.13) -/

/-- GAPS entry 8.13: integer powers multiply on `ℂ`, including at zero. -/
theorem mul_zpow (a b : ℂ) (n : ℤ) : (a * b) ^ n = a ^ n * b ^ n := by
  cases n with
  | ofNat n => simp [zpow_natCast, mul_pow]
  | negSucc n => rw [zpow_negSucc, zpow_negSucc, zpow_negSucc, mul_pow, mul_inv_rev, mul_comm]

/-- GAPS entry 8.13: `1 - it = -i (t + i)`. -/
theorem one_sub_I_mul (t : ℝ) : (1 : ℂ) - I * t = -I * ((t : ℂ) + I) := by
  apply Complex.ext <;> simp [mul_add]

/-- GAPS entry 8.13: `RCLike.ofReal` of `(x - y)⁻¹` is the inverse of the coerced difference. -/
theorem ofReal_inv_sub (x y : ℝ) :
    RCLike.ofReal (K := ℂ) ((x - y)⁻¹) =
      (RCLike.ofReal (K := ℂ) x - RCLike.ofReal (K := ℂ) y)⁻¹ := by
  rw [RCLike.ofReal_inv, RCLike.ofReal_sub]

/-- GAPS entry 8.13: `1 + it = i (t - i)`. -/
theorem one_add_I_mul (t : ℝ) : (1 : ℂ) + I * t = I * ((t : ℂ) - I) := by
  rw [mul_sub, ← pow_two, I_sq, sub_neg_eq_add, add_comm]

/-- GAPS entry 8.13: `|α| ≤ |t + iα|` for real `t`. -/
theorem abs_le_norm_add_mul_I (α t : ℝ) : |α| ≤ ‖(t : ℂ) + α * I‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← normSq_eq_norm_sq, normSq_add_mul_I]
  nlinarith

/-- GAPS entry 8.13: `|t| ≤ |t + iα|`. -/
theorem abs_le_norm_coe_add_mul_I (α t : ℝ) : |t| ≤ ‖(t : ℂ) + α * I‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← normSq_eq_norm_sq, normSq_add_mul_I]
  nlinarith

/-- GAPS entry 8.13: `t ↦ 1/(t² + β²)` is integrable on `ℝ` for `β ≠ 0`. -/
theorem integrable_inv_sq_add_sq {β : ℝ} (hβ : β ≠ 0) :
    Integrable fun y : ℝ => (y ^ 2 + β ^ 2)⁻¹ := by
  have hcomp : Integrable fun y : ℝ => (1 + (y / β) ^ 2)⁻¹ :=
    integrable_inv_one_add_sq.comp_div hβ
  refine Integrable.congr (hcomp.smul (β ^ 2)⁻¹) (Eventually.of_forall fun y => ?_)
  dsimp
  have hβ2 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ
  field_simp [hβ, hβ2]
  ring

/-- GAPS entry 8.13: decay of `(t + iα)^{-n}` for `n ≥ 2`. -/
theorem norm_zpow_add_mul_I_le {α : ℝ} (hα : α ≠ 0) {n : ℕ} (hn : 2 ≤ n) (y : ℝ) :
    ‖((y : ℂ) + α * I) ^ (-n : ℤ)‖ ≤ (|α| ^ (n - 2))⁻¹ * (y ^ 2 + α ^ 2)⁻¹ := by
  set z : ℂ := (y : ℂ) + α * I
  have hge : |α| ≤ ‖z‖ := abs_le_norm_add_mul_I α y
  have hpos : 0 < ‖z‖ := lt_of_lt_of_le (abs_pos.mpr hα) hge
  have hsq : ‖z‖ ^ 2 = y ^ 2 + α ^ 2 := by rw [← normSq_eq_norm_sq, normSq_add_mul_I]
  have hpow : |α| ^ (n - 2) * ‖z‖ ^ 2 ≤ ‖z‖ ^ n := by
    rw [show ‖z‖ ^ n = ‖z‖ ^ (n - 2) * ‖z‖ ^ 2 by rw [← pow_add, Nat.sub_add_cancel hn]]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg α) hge (n - 2)) (sq_nonneg _)
  have hpos' : 0 < |α| ^ (n - 2) * ‖z‖ ^ 2 :=
    mul_pos (pow_pos (abs_pos.mpr hα) _) (pow_pos hpos _)
  rw [norm_zpow, zpow_neg, zpow_natCast]
  refine (inv_anti₀ hpos' hpow).trans_eq ?_
  rw [mul_inv_rev, mul_comm, hsq]

/-- GAPS entry 8.13: `(t + iα)^{-n}` is integrable on `ℝ` for `n ≥ 2` and `α ≠ 0`. -/
theorem integrable_zpow_add_mul_I {α : ℝ} (hα : α ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    Integrable fun y : ℝ => ((y : ℂ) + α * I) ^ (-n : ℤ) := by
  refine ((integrable_inv_sq_add_sq hα).smul ((|α| ^ (n - 2))⁻¹)).mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    refine continuous_iff_continuousAt.2 fun y => ?_
    exact ((continuous_ofReal.continuousAt.add continuousAt_const).zpow₀ _
      (Or.inl (coe_add_mul_I_ne_zero hα (t := y))))
  · exact Eventually.of_forall (norm_zpow_add_mul_I_le hα hn)

/-- GAPS entry 8.13: `(t + iα)^m → 0` as `t → +∞` when `m < 0`. -/
theorem tendsto_zpow_add_mul_I_atTop {α : ℝ} (_hα : α ≠ 0) {m : ℤ} (hm : m < 0) :
    Tendsto (fun y : ℝ => ((y : ℂ) + α * I) ^ m) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_zpow]
  exact (tendsto_zpow_atTop_zero hm).comp
    (tendsto_atTop_mono (fun y => abs_le_norm_coe_add_mul_I α y) tendsto_abs_atTop_atTop)

/-- GAPS entry 8.13: `(t + iα)^m → 0` as `t → -∞` when `m < 0`. -/
theorem tendsto_zpow_add_mul_I_atBot {α : ℝ} (_hα : α ≠ 0) {m : ℤ} (hm : m < 0) :
    Tendsto (fun y : ℝ => ((y : ℂ) + α * I) ^ m) atBot (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_zpow]
  exact (tendsto_zpow_atTop_zero hm).comp
    (tendsto_atTop_mono (fun y => abs_le_norm_coe_add_mul_I α y) tendsto_abs_atBot_atTop)

/-- GAPS entry 8.13: derivative of `t ↦ (t + iα)^m` on the real line. -/
theorem hasDerivAt_zpow_add_mul_I {α : ℝ} (hα : α ≠ 0) (m : ℤ) (y : ℝ) :
    HasDerivAt (fun t : ℝ => ((t : ℂ) + α * I) ^ m)
      ((m : ℂ) * ((y : ℂ) + α * I) ^ (m - 1)) y := by
  have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) + α * I) 1 y := by
    simpa using ((hasDerivAt_id y).ofReal_comp.add_const (α * I))
  have hpow := hasDerivAt_zpow m ((y : ℂ) + α * I)
    (Or.inl (coe_add_mul_I_ne_zero hα (t := y)))
  simpa [Function.comp_def, one_smul] using hpow.scomp y hlin

/-- GAPS entry 8.13: `∫ (t + iα)^{-n} dt = 0` for `n ≥ 2` and `α ≠ 0`. -/
theorem integral_zpow_add_mul_I_eq_zero {α : ℝ} (hα : α ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    ∫ y : ℝ, ((y : ℂ) + α * I) ^ (-n : ℤ) = 0 := by
  set m : ℤ := 1 - (n : ℤ)
  set g : ℝ → ℂ := fun y => ((y : ℂ) + α * I) ^ (-n : ℤ)
  have hm : m - 1 = (-n : ℤ) := by omega
  have hm0 : m ≠ 0 := by omega
  have hmneg : m < 0 := by omega
  have hint : Integrable g := integrable_zpow_add_mul_I hα hn
  have hf' : Integrable fun y : ℝ => (m : ℂ) * ((y : ℂ) + α * I) ^ (m - 1) := by
    refine Integrable.congr (hint.smul (m : ℂ)) (Eventually.of_forall fun y => ?_)
    dsimp [g]
    rw [← hm]
  have hftc := integral_of_hasDerivAt_of_tendsto (fun y => hasDerivAt_zpow_add_mul_I hα m y)
    hf' (tendsto_zpow_add_mul_I_atBot hα hmneg) (tendsto_zpow_add_mul_I_atTop hα hmneg)
  have hcast : (m : ℂ) ≠ 0 := by exact_mod_cast hm0
  rw [sub_self] at hftc
  have hmul : ∫ y, (m : ℂ) * g y = 0 := by
    rw [← hftc]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp [g]
    rw [hm]
  rw [integral_const_mul] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left hcast

/-- GAPS entry 8.13: the complement of `[x - ε, x + ε]` is `{y | ε < |x - y|}`. -/
theorem compl_Icc_eq_lt_abs (x ε : ℝ) :
    (Icc (x - ε) (x + ε))ᶜ = {y : ℝ | ε < |x - y|} := by
  ext y
  simp only [mem_compl_iff, mem_Icc, mem_ofPred_eq, not_and_or, not_le, lt_abs]
  constructor
  · rintro (h | h)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (h | h)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

/-- GAPS entry 8.13: the integral of `(t + iα)^{-n}`, `n ≥ 2`, outside `[x - ε, x + ε]`
tends to `0` as `ε → 0+`. -/
theorem tendsto_setIntegral_zpow_add_mul_I {α : ℝ} (hα : α ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    (x : ℝ) :
    Tendsto (fun ε : ℝ => ∫ y in {y | ε < |x - y|}, ((y : ℂ) + α * I) ^ (-n : ℤ))
      (𝓝[>] 0) (𝓝 0) := by
  set g : ℝ → ℂ := fun y => ((y : ℂ) + α * I) ^ (-n : ℤ)
  have hint : Integrable g := integrable_zpow_add_mul_I hα hn
  have h0 : ∫ y, g y = 0 := integral_zpow_add_mul_I_eq_zero hα hn
  have hC : ∀ y, ‖g y‖ ≤ (|α| ^ n)⁻¹ := by
    intro y
    have hge : |α| ≤ ‖(y : ℂ) + α * I‖ := abs_le_norm_add_mul_I α y
    simp only [g]
    rw [norm_zpow, zpow_neg, zpow_natCast]
    exact inv_anti₀ (pow_pos (abs_pos.mpr hα) n)
      (pow_le_pow_left₀ (abs_nonneg α) hge n)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (f := fun ε : ℝ => ‖∫ y in {y | ε < |x - y|}, g y‖)
    (g := fun ε : ℝ => (|α| ^ n)⁻¹ * (2 * ε)) ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (_ : 0 < ε)
    exact norm_nonneg _
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hab : x - ε ≤ x + ε := by linarith
    have hfin : volume (Icc (x - ε) (x + ε)) < ∞ := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
    have hlen : volume.real (Icc (x - ε) (x + ε)) = 2 * ε := by
      rw [Real.volume_real_Icc_of_le hab]
      ring
    have hbound : ‖∫ y in Icc (x - ε) (x + ε), g y‖ ≤ (|α| ^ n)⁻¹ * (2 * ε) := by
      have hle := norm_setIntegral_le_of_norm_le_const (μ := volume)
        (s := Icc (x - ε) (x + ε)) hfin (fun y _ => hC y)
      simpa [hlen] using hle
    have hcompl : ∫ y in {y | ε < |x - y|}, g y =
        -∫ y in Icc (x - ε) (x + ε), g y := by
      rw [← compl_Icc_eq_lt_abs, setIntegral_compl measurableSet_Icc hint, h0, zero_sub]
    rw [hcompl, norm_neg]
    exact hbound
  · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    simpa [mul_assoc] using
      ((continuous_id.const_mul ((|α| ^ n)⁻¹ * 2)).tendsto (0 : ℝ))

/-- GAPS entry 8.13: kernel reduction `(x - y)⁻¹ (y + iα)^{-(k+1)} =
z⁻¹ ((x - y)⁻¹ (y + iα)^{-k} + (y + iα)^{-(k+1)})` for `y ≠ x` and `k ≥ 1`. -/
theorem inv_sub_mul_zpow_succ {α x y : ℝ} (hα : α ≠ 0) (hy : y ≠ x) (k : ℕ) :
    ((x : ℂ) - (y : ℂ))⁻¹ * ((y : ℂ) + α * I) ^ (-(k + 1 : ℕ) : ℤ) =
      ((x : ℂ) + α * I)⁻¹ *
        (((x : ℂ) - (y : ℂ))⁻¹ * ((y : ℂ) + α * I) ^ (-k : ℤ) +
          ((y : ℂ) + α * I) ^ (-(k + 1 : ℕ) : ℤ)) := by
  set w : ℂ := (y : ℂ) + α * I
  set z : ℂ := (x : ℂ) + α * I
  set a : ℂ := (x : ℂ) - (y : ℂ)
  have ha0 : a ≠ 0 := sub_ne_zero.mpr (ofReal_inj.not.mpr hy.symm)
  have hw0 : w ≠ 0 := coe_add_mul_I_ne_zero hα (t := y)
  have hz0 : z ≠ 0 := coe_add_mul_I_ne_zero hα (t := x)
  have hzw : z = w + a := by
    simp only [w, z, a]
    abel
  have hexp : (1 : ℤ) + (-(k + 1 : ℕ) : ℤ) = (-k : ℤ) := by
    rw [Nat.cast_add, Nat.cast_one]
    omega
  have hpow : w ^ (-k : ℤ) = w * w ^ (-(k + 1 : ℕ) : ℤ) := by
    rw [← hexp, zpow_add₀ hw0, zpow_one]
  set p : ℂ := w ^ (-(k + 1 : ℕ) : ℤ)
  suffices a⁻¹ * p = z⁻¹ * (a⁻¹ * (w * p) + p) by simpa [p, hpow] using this
  have hfac : z * a⁻¹ = a⁻¹ * w + 1 := by
    rw [hzw, add_mul, mul_inv_cancel₀ ha0, mul_comm w]
  calc
    a⁻¹ * p = z⁻¹ * (z * (a⁻¹ * p)) := by rw [← mul_assoc, inv_mul_cancel₀ hz0, one_mul]
    _ = z⁻¹ * ((z * a⁻¹) * p) := by rw [mul_assoc]
    _ = z⁻¹ * ((a⁻¹ * w + 1) * p) := by rw [hfac]
    _ = z⁻¹ * (a⁻¹ * w * p + p) := by rw [add_mul, one_mul]
    _ = z⁻¹ * (a⁻¹ * (w * p) + p) := by rw [mul_assoc]

/-- GAPS entry 8.13: the truncated kernel of `(t + iα)^{-k}`, `k ≥ 1`, is integrable. -/
theorem integrableOn_hilbertKernel_zpow {α x ε : ℝ} (hα : α ≠ 0) (hε : 0 < ε) {k : ℕ}
    (hk : 0 < k) :
    IntegrableOn (fun y => (x - y)⁻¹ • ((y : ℂ) + α * I) ^ (-k : ℤ))
      {y | ε < |x - y|} := by
  induction k with
  | zero => exact (Nat.not_lt_zero 0 hk).elim
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simpa [zpow_neg_one] using integrableOn_hilbertKernel_inv_add_mul_I hα hε (x := x)
    · set S : Set ℝ := {y | ε < |x - y|}
      set z : ℂ := (x : ℂ) + α * I
      have hS : MeasurableSet S := measurableSet_lt_abs_sub ε x
      have hintf := ih hk0
      have hintg : IntegrableOn
          (fun y : ℝ => ((y : ℂ) + α * I) ^ (-(k + 1 : ℕ) : ℤ)) S :=
        (integrable_zpow_add_mul_I hα (by omega : 2 ≤ k + 1)).integrableOn
      have hcomb : IntegrableOn (fun y : ℝ => z⁻¹ •
          ((x - y)⁻¹ • ((y : ℂ) + α * I) ^ (-k : ℤ) +
            ((y : ℂ) + α * I) ^ (-(k + 1 : ℕ) : ℤ))) S :=
        (hintf.add hintg).smul z⁻¹
      refine hcomb.congr_fun (fun y hy => ?_) hS
      have hy' : ε < |x - y| := by simpa [S, mem_ofPred_eq] using hy
      have hyx : y ≠ x := by
        intro h
        have : ε < 0 := by simpa [h, abs_zero] using hy'
        linarith [hε, this]
      have hbeta :
          (fun y => z⁻¹ • ((x - y)⁻¹ • ((y : ℂ) + α * I) ^ (-k : ℤ) +
              ((y : ℂ) + α * I) ^ (-(k + 1 : ℕ) : ℤ))) y =
            z⁻¹ • ((x - y)⁻¹ • ((y : ℂ) + α * I) ^ (-k : ℤ) +
              ((y : ℂ) + α * I) ^ (-(k + 1 : ℕ) : ℤ)) := rfl
      rw [hbeta]
      simp only [smul_eq_mul, RCLike.real_smul_eq_coe_mul, ofReal_inv_sub]
      exact (inv_sub_mul_zpow_succ hα hyx k).symm

/-- GAPS entry 8.13: truncation of `(t + iα)^{-(k+1)}` in terms of the previous power. -/
theorem hilbertTruncated_zpow_succ {α x : ℝ} (hα : α ≠ 0) {k : ℕ} (hk : 0 < k) {ε : ℝ}
    (hε : 0 < ε) :
    hilbertTruncated (fun t => ((t : ℂ) + α * I) ^ (-(k + 1 : ℕ) : ℤ)) ε x =
      ((x : ℂ) + α * I)⁻¹ *
          hilbertTruncated (fun t => ((t : ℂ) + α * I) ^ (-k : ℤ)) ε x +
        (π⁻¹ : ℂ) * ((x : ℂ) + α * I)⁻¹ *
          ∫ y in {y | ε < |x - y|}, ((y : ℂ) + α * I) ^ (-(k + 1 : ℕ) : ℤ) := by
  set S : Set ℝ := {y | ε < |x - y|}
  set z : ℂ := (x : ℂ) + α * I
  set f : ℝ → ℂ := fun t => ((t : ℂ) + α * I) ^ (-k : ℤ)
  set g : ℝ → ℂ := fun t => ((t : ℂ) + α * I) ^ (-(k + 1 : ℕ) : ℤ)
  have hS : MeasurableSet S := measurableSet_lt_abs_sub ε x
  have hintf : IntegrableOn (fun y => (x - y)⁻¹ • f y) S :=
    integrableOn_hilbertKernel_zpow hα hε hk (x := x)
  have hintg : IntegrableOn g S :=
    (integrable_zpow_add_mul_I hα (by omega : 2 ≤ k + 1)).integrableOn
  have hcongr : ∫ y in S, (x - y)⁻¹ • g y =
      ∫ y in S, z⁻¹ • ((x - y)⁻¹ • f y + g y) := by
    refine setIntegral_congr_fun hS fun y hy => ?_
    have hy' : ε < |x - y| := by simpa [S, mem_ofPred_eq] using hy
    have hyx : y ≠ x := by
      intro h
      have : ε < 0 := by simpa [h, abs_zero] using hy'
      linarith [hε, this]
    calc
      (x - y)⁻¹ • g y =
          (RCLike.ofReal (K := ℂ) x - RCLike.ofReal (K := ℂ) y)⁻¹ * g y := by
        rw [RCLike.real_smul_eq_coe_mul, ofReal_inv_sub]
      _ = z⁻¹ * ((RCLike.ofReal (K := ℂ) x - RCLike.ofReal (K := ℂ) y)⁻¹ * f y + g y) :=
        inv_sub_mul_zpow_succ hα hyx k
      _ = z⁻¹ • ((x - y)⁻¹ • f y + g y) := by
        rw [← ofReal_inv_sub, ← RCLike.real_smul_eq_coe_mul, ← smul_eq_mul]
  rw [hilbertTruncated_def, hilbertTruncated_def, hcongr, integral_smul,
    integral_add hintf hintg, smul_add, smul_add]
  congr 1
  · rw [smul_comm (π⁻¹) z⁻¹, smul_eq_mul]
  · rw [smul_comm (π⁻¹) z⁻¹, smul_eq_mul, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_inv]
    ac_rfl

/-- GAPS entry 8.13: `H((t + iα)^{-k}) = -i sgn(α) (x + iα)^{-k}` for every integer `k ≥ 1`. -/
theorem hasHilbertTransformAt_zpow_add_mul_I {α : ℝ} (hα : α ≠ 0) {k : ℕ} (hk : 0 < k)
    (x : ℝ) :
    HasHilbertTransformAt (fun t : ℝ => ((t : ℂ) + α * I) ^ (-k : ℤ))
      (-I * Real.sign α * ((x : ℂ) + α * I) ^ (-k : ℤ)) x := by
  induction k with
  | zero => exact (Nat.not_lt_zero 0 hk).elim
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simpa [zpow_neg_one] using hasHilbertTransformAt_inv_add_mul_I hα x
    · rw [HasHilbertTransformAt]
      set z : ℂ := (x : ℂ) + α * I
      have hz : z ≠ 0 := coe_add_mul_I_ne_zero hα (t := x)
      have hIH := ih hk0
      rw [HasHilbertTransformAt] at hIH
      have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        simpa [mem_Ioi] using hε
      have hbare := tendsto_setIntegral_zpow_add_mul_I hα (by omega : 2 ≤ k + 1) x
      have hlim := (Tendsto.const_mul z⁻¹ hIH).add
        (Tendsto.const_mul ((π⁻¹ : ℂ) * z⁻¹) hbare)
      have hlim0 : Tendsto (fun ε =>
          z⁻¹ * hilbertTruncated (fun t => ((t : ℂ) + α * I) ^ (-k : ℤ)) ε x +
            ((π⁻¹ : ℂ) * z⁻¹) *
              ∫ y in {y | ε < |x - y|}, ((y : ℂ) + α * I) ^ (-(k + 1 : ℕ) : ℤ))
          (𝓝[>] 0) (𝓝 (z⁻¹ * (-I * Real.sign α * z ^ (-k : ℤ)))) := by
        simpa only [mul_zero, add_zero] using hlim
      have hexp : (-1 : ℤ) + (-k : ℤ) = (-(k + 1 : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_one]
        omega
      have hval : z⁻¹ * (-I * Real.sign α * z ^ (-k : ℤ)) =
          -I * Real.sign α * z ^ (-(k + 1 : ℕ) : ℤ) := by
        calc
          z⁻¹ * (-I * (Real.sign α : ℂ) * z ^ (-k : ℤ)) =
              -I * (Real.sign α : ℂ) * (z⁻¹ * z ^ (-k : ℤ)) :=
            mul_left_comm _ _ _
          _ = -I * (Real.sign α : ℂ) * (z ^ (-1 : ℤ) * z ^ (-k : ℤ)) := by
            rw [zpow_neg_one]
          _ = -I * (Real.sign α : ℂ) * z ^ ((-1 : ℤ) + (-k : ℤ)) := by
            rw [← zpow_add₀ hz]
          _ = -I * (Real.sign α : ℂ) * z ^ (-(k + 1 : ℕ) : ℤ) := by rw [hexp]
      rw [← hval]
      refine hlim0.congr' ?_
      filter_upwards [hpos] with ε hε
      exact (hilbertTruncated_zpow_succ hα hk0 hε).symm

/-- GAPS entry 8.13: a finite sum of principal values, when each truncated kernel is integrable. -/
theorem hasHilbertTransformAt_finset_sum {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f : ι → ℝ → ℂ} {L : ι → ℂ} {x : ℝ}
    (hH : ∀ i ∈ s, HasHilbertTransformAt (f i) (L i) x)
    (hI : ∀ i ∈ s, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun y => (x - y)⁻¹ • f i y) {y | ε < |x - y|}) :
    HasHilbertTransformAt (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, L i) x := by
  suffices ∀ s : Finset ι,
      (∀ i ∈ s, HasHilbertTransformAt (f i) (L i) x) →
      (∀ i ∈ s, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        IntegrableOn (fun y => (x - y)⁻¹ • f i y) {y | ε < |x - y|}) →
      HasHilbertTransformAt (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, L i) x by
    exact this s hH hI
  intro s
  induction s using Finset.induction with
  | empty =>
    intro _ _
    have hfun : (fun t : ℝ => ∑ i ∈ (∅ : Finset ι), f i t) = 0 := by
      ext t
      simp
    rw [hfun, Finset.sum_empty]
    exact hasHilbertTransformAt_zero (E := ℂ) x
  | insert a s ha ih =>
    intro hH hI
    have hsum := ih (fun i hi => hH i (Finset.mem_insert_of_mem hi))
      (fun i hi => hI i (Finset.mem_insert_of_mem hi))
    have hIa := hI a (Finset.mem_insert_self a s)
    have hpieces : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i ∈ s,
        IntegrableOn (fun y => (x - y)⁻¹ • f i y) {y | ε < |x - y|} :=
      (Finset.eventually_all s).2 fun i hi => hI i (Finset.mem_insert_of_mem hi)
    have hIs : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        IntegrableOn (fun y => (x - y)⁻¹ • ∑ i ∈ s, f i y) {y | ε < |x - y|} := by
      filter_upwards [hpieces] with ε hε
      have hsumI : IntegrableOn (fun y => ∑ i ∈ s, (x - y)⁻¹ • f i y)
          {y | ε < |x - y|} := integrable_finsetSum s hε
      refine hsumI.congr_fun ?_ (measurableSet_lt_abs_sub ε x)
      intro y _
      dsimp
      rw [← Finset.mul_sum]
    have hHa := hH a (Finset.mem_insert_self a s)
    have hfun : (fun t => ∑ i ∈ insert a s, f i t) =
        f a + fun t => ∑ i ∈ s, f i t := by
      ext t
      simp [Finset.sum_insert ha]
    have hL : (∑ i ∈ insert a s, L i) = L a + ∑ i ∈ s, L i := by
      simp [Finset.sum_insert ha]
    rw [hfun, hL]
    exact hHa.add hsum hIa hIs

/-- GAPS entry 8.13: every finite linear combination of `(t + iα)^{-e}`, `e ≥ 1`, is an
eigenfunction with eigenvalue `-i sgn(α)`. -/
theorem hasHilbertTransformAt_sum_zpow {α : ℝ} (hα : α ≠ 0) (x : ℝ) {s : Finset ℕ}
    {c : ℕ → ℂ} {e : ℕ → ℕ} (he : ∀ k ∈ s, 0 < e k) :
    HasHilbertTransformAt
      (fun t : ℝ => ∑ k ∈ s, c k * ((t : ℂ) + α * I) ^ (-e k : ℤ))
      ((-I * Real.sign α) * ∑ k ∈ s, c k * ((x : ℂ) + α * I) ^ (-e k : ℤ)) x := by
  have hH : ∀ k ∈ s, HasHilbertTransformAt
      (fun t => c k * ((t : ℂ) + α * I) ^ (-e k : ℤ))
      (c k * (-I * Real.sign α * ((x : ℂ) + α * I) ^ (-e k : ℤ))) x := by
    intro k hk
    have hpow := (hasHilbertTransformAt_zpow_add_mul_I hα (he k hk) x).const_smul (c k)
    have hfun : (c k • fun t : ℝ => ((t : ℂ) + α * I) ^ (-e k : ℤ)) =
        fun t : ℝ => c k * ((t : ℂ) + α * I) ^ (-e k : ℤ) := by
      ext t
      rw [Pi.smul_apply, smul_eq_mul]
    rw [hfun, smul_eq_mul] at hpow
    exact hpow
  have hI : ∀ k ∈ s, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun y => (x - y)⁻¹ • (c k * ((y : ℂ) + α * I) ^ (-e k : ℤ)))
        {y | ε < |x - y|} := by
    intro k hk
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hker := integrableOn_hilbertKernel_zpow hα (by simpa [mem_Ioi] using hε)
      (he k hk) (x := x)
    have hker' : IntegrableOn (fun y =>
        c k • ((x - y)⁻¹ • ((y : ℂ) + α * I) ^ (-e k : ℤ)))
        {y | ε < |x - y|} := hker.smul (c k)
    refine hker'.congr_fun (fun y _ => ?_) (measurableSet_lt_abs_sub ε x)
    dsimp
    exact mul_left_comm (c k) _ _
  have hsum := hasHilbertTransformAt_finset_sum hH hI
  have hpull : (∑ k ∈ s, c k * (-I * (Real.sign α : ℂ) *
        ((x : ℂ) + α * I) ^ (-e k : ℤ))) =
      (-I * (Real.sign α : ℂ)) * ∑ k ∈ s, c k * ((x : ℂ) + α * I) ^ (-e k : ℤ) := by
    rw [Finset.sum_congr rfl (fun k _ =>
      mul_left_comm (c k) (-I * (Real.sign α : ℂ)) _)]
    rw [← Finset.mul_sum]
  rw [← hpull]
  exact hsum

/-- GAPS entry 8.13: binomial expansion of `(t + u)^m (t + v)^{-(m+1)}` in powers of `t + v`. -/
theorem shift_zpow_mul_zpow_neg_succ {u v : ℂ} (m : ℕ) (t : ℝ) (hv : (t : ℂ) + v ≠ 0) :
    ((t : ℂ) + u) ^ m * ((t : ℂ) + v) ^ (-(m + 1 : ℕ) : ℤ) =
      ∑ k ∈ Finset.range (m + 1),
        (Nat.choose m k : ℂ) * (u - v) ^ (m - k) *
          ((t : ℂ) + v) ^ (-((m - k) + 1 : ℕ) : ℤ) := by
  have hbin := add_pow ((t : ℂ) + v) (u - v) m
  have hsum : (t : ℂ) + v + (u - v) = (t : ℂ) + u := by abel
  rw [hsum] at hbin
  rw [hbin, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
  have hexp : (k : ℤ) + (-(m + 1 : ℕ) : ℤ) = (-((m - k) + 1 : ℕ) : ℤ) := by
    omega
  calc
    ((t : ℂ) + v) ^ k * (u - v) ^ (m - k) * (Nat.choose m k : ℂ) *
        ((t : ℂ) + v) ^ (-(m + 1 : ℕ) : ℤ) =
        (Nat.choose m k : ℂ) * (u - v) ^ (m - k) *
          (((t : ℂ) + v) ^ (k : ℤ) * ((t : ℂ) + v) ^ (-(m + 1 : ℕ) : ℤ)) := by
      rw [← zpow_natCast]
      ac_rfl
    _ = (Nat.choose m k : ℂ) * (u - v) ^ (m - k) *
          ((t : ℂ) + v) ^ ((k : ℤ) + (-(m + 1 : ℕ) : ℤ)) := by
      rw [zpow_add₀ hv]
    _ = (Nat.choose m k : ℂ) * (u - v) ^ (m - k) *
          ((t : ℂ) + v) ^ (-((m - k) + 1 : ℕ) : ℤ) := by rw [hexp]

/-- GAPS entry 8.13: nonnegative Cayley function as a multiple of `(t - i)^n (t + i)^{-(n+1)}`. -/
theorem cayley_nonneg_eq (n : ℕ) (t : ℝ) :
    (1 + I * t) ^ (n : ℤ) / (1 - I * t) ^ ((n : ℤ) + 1) =
      (I ^ (n : ℤ) * (-I) ^ (-((n : ℤ) + 1))) *
        ((t : ℂ) - I) ^ n * ((t : ℂ) + I) ^ (-((n : ℤ) + 1)) := by
  rw [one_add_I_mul, one_sub_I_mul, mul_zpow, mul_zpow, div_eq_mul_inv, mul_inv_rev,
    ← zpow_neg, ← zpow_neg]
  simp only [zpow_natCast]
  ac_rfl

/-- GAPS entry 8.13: for `n ≥ 0`, `φₙ` is the eigenfunction with eigenvalue `-i`. -/
theorem hasHilbertTransformAt_cayley_nonneg (n : ℕ) (x : ℝ) :
    HasHilbertTransformAt (fun t : ℝ => (1 + I * t) ^ (n : ℤ) / (1 - I * t) ^ ((n : ℤ) + 1))
      (-I * ((1 + I * x) ^ (n : ℤ) / (1 - I * x) ^ ((n : ℤ) + 1))) x := by
  let c : ℕ → ℂ := fun k =>
    I ^ (n : ℤ) * (-I) ^ (-((n : ℤ) + 1)) * (Nat.choose n k : ℂ) * (-(2 * I)) ^ (n - k)
  let e : ℕ → ℕ := fun k => (n - k) + 1
  have he : ∀ k ∈ Finset.range (n + 1), 0 < e k := fun _ _ => Nat.succ_pos _
  have hH := hasHilbertTransformAt_sum_zpow one_ne_zero x (s := Finset.range (n + 1))
    (c := c) (e := e) he
  have hsign : (-I * Real.sign (1 : ℝ)) = -I := by simp [Real.sign_one]
  have hfun : (fun t : ℝ => ∑ k ∈ Finset.range (n + 1),
      c k * ((t : ℂ) + I) ^ (-e k : ℤ)) =
      fun t : ℝ => (1 + I * t) ^ (n : ℤ) / (1 - I * t) ^ ((n : ℤ) + 1) := by
    ext t
    have hv : (t : ℂ) + I ≠ 0 := by
      simpa using coe_add_mul_I_ne_zero one_ne_zero (t := t)
    have hexp : (-((n : ℤ) + 1)) = (-(n + 1 : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [cayley_nonneg_eq, hexp, sub_eq_add_neg, mul_assoc,
      shift_zpow_mul_zpow_neg_succ (u := -I) (v := I) n t hv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdiff : (-I) - I = -(2 * I) := by
      rw [sub_eq_add_neg, ← neg_add, ← two_mul]
    simp only [c, e, hdiff]
    ac_rfl
  have hval : (-I * Real.sign (1 : ℝ)) * ∑ k ∈ Finset.range (n + 1),
      c k * ((x : ℂ) + I) ^ (-e k : ℤ) =
      -I * ((1 + I * x) ^ (n : ℤ) / (1 - I * x) ^ ((n : ℤ) + 1)) := by
    rw [hsign, ← congrFun hfun x]
  rw [← hfun, ← hval]
  simpa [c, e] using hH

/-- GAPS entry 8.13: negative Cayley function, `n = -p` with `p ≥ 1`, as powers of `t - i`. -/
theorem cayley_neg_eq (p : ℕ) (hp : 0 < p) (t : ℝ) :
    (1 + I * t) ^ (-p : ℤ) / (1 - I * t) ^ (1 - p : ℤ) =
      ((-I) ^ (p - 1) * I ^ (-p : ℤ)) *
        ((t : ℂ) + I) ^ (p - 1) * ((t : ℂ) + (-1 : ℝ) * I) ^ (-p : ℤ) := by
  have hexp : (1 - p : ℤ) = -((p - 1 : ℕ) : ℤ) := by omega
  rw [one_add_I_mul, one_sub_I_mul, hexp, mul_zpow, mul_zpow, div_eq_mul_inv, mul_inv_rev,
    ← zpow_neg, ← zpow_neg]
  have hsub : (t : ℂ) - I = (t : ℂ) + (-1 : ℝ) * I := by
    rw [sub_eq_add_neg, ← neg_one_mul]
    push_cast
    rfl
  rw [hsub]
  simp only [neg_neg, zpow_natCast]
  ac_rfl

/-- GAPS entry 8.13: `i - (-1) · i = 2i`. -/
theorem I_sub_neg_one_mul : (I : ℂ) - (-1 : ℝ) * I = 2 * I := by
  apply Complex.ext <;> simp [two_mul]

/-- GAPS entry 8.13: for `n < 0`, `φₙ` is the eigenfunction with eigenvalue `i`. -/
theorem hasHilbertTransformAt_cayley_neg {n : ℤ} (hn : n < 0) (x : ℝ) :
    HasHilbertTransformAt (fun t : ℝ => (1 + I * t) ^ n / (1 - I * t) ^ (n + 1))
      (I * ((1 + I * x) ^ n / (1 - I * x) ^ (n + 1))) x := by
  set p : ℕ := (-n).toNat
  have hpint : (p : ℤ) = -n := Int.toNat_of_nonneg (neg_nonneg.mpr hn.le)
  have hp : 0 < p := by
    have : (0 : ℤ) < (p : ℤ) := by rw [hpint]; omega
    exact_mod_cast this
  set m : ℕ := p - 1
  have hm : m + 1 = p := Nat.sub_add_cancel hp
  let c : ℕ → ℂ := fun k =>
    (-I) ^ m * I ^ (-p : ℤ) * (Nat.choose m k : ℂ) * (2 * I) ^ (m - k)
  let e : ℕ → ℕ := fun k => (m - k) + 1
  have he : ∀ k ∈ Finset.range (m + 1), 0 < e k := fun _ _ => Nat.succ_pos _
  have hH := hasHilbertTransformAt_sum_zpow (α := -1) (by norm_num : (-1 : ℝ) ≠ 0) x
    (s := Finset.range (m + 1)) (c := c) (e := e) he
  have hsign : -I * Real.sign (-1 : ℝ) = I := by
    rw [Real.sign_neg, Real.sign_one]
    push_cast
    rw [mul_neg_one, neg_neg]
  have hn0 : n = (-p : ℤ) := by omega
  have hfun : (fun t : ℝ => ∑ k ∈ Finset.range (m + 1),
      c k * ((t : ℂ) + (-1 : ℝ) * I) ^ (-e k : ℤ)) =
      fun t : ℝ => (1 + I * t) ^ n / (1 - I * t) ^ (n + 1) := by
    ext t
    rw [hn0]
    have hn1 : (-p : ℤ) + 1 = (1 - p : ℤ) := by omega
    rw [hn1, cayley_neg_eq p hp t]
    have hexp : (-p : ℤ) = (-(m + 1 : ℕ) : ℤ) := by rw [hm]
    have hv : (t : ℂ) + (-1 : ℝ) * I ≠ 0 :=
      coe_add_mul_I_ne_zero (by norm_num : (-1 : ℝ) ≠ 0) (t := t)
    have hpm : p - 1 = m := by omega
    rw [hexp, hpm, mul_assoc,
      shift_zpow_mul_zpow_neg_succ (u := I) (v := (-1 : ℝ) * I) m t hv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [c, e, I_sub_neg_one_mul, hexp]
    ac_rfl
  have hval : (-I * Real.sign (-1 : ℝ)) *
      ∑ k ∈ Finset.range (m + 1),
        c k * ((x : ℂ) + (-1 : ℝ) * I) ^ (-e k : ℤ) =
      I * ((1 + I * x) ^ n / (1 - I * x) ^ (n + 1)) := by
    rw [hsign, ← congrFun hfun x]
  rw [← hfun, ← hval]
  exact hH

/-- Synopsis 8.13: the principal value of `φₙ(t) = (1 + it)ⁿ/(1 - it)^{n+1}`, `n ∈ ℤ`, exists at
every `x` and `Hφₙ = -iφₙ` for `n ≥ 0`, `Hφₙ = iφₙ` for `n < 0`. GAPS entry 8.13; King,
*Hilbert Transforms*, Vol. 1, (4.337), p. 196 (extended to all `n`, see the reference guide). -/
theorem hasHilbertTransformAt_cayley (n : ℤ) (x : ℝ) :
    HasHilbertTransformAt (fun t : ℝ => (1 + I * t) ^ n / (1 - I * t) ^ (n + 1))
      ((if 0 ≤ n then -I else I) * ((1 + I * x) ^ n / (1 - I * x) ^ (n + 1))) x := by
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    have hif : (if 0 ≤ (n : ℤ) then (-I : ℂ) else I) = -I := by
      simp [Nat.cast_nonneg n]
    simpa [hif] using hasHilbertTransformAt_cayley_nonneg n x
  · have hn' : n < 0 := lt_of_not_ge hn
    have hif : (if 0 ≤ n then (-I : ℂ) else I) = I := by
      simp [hn]
    simpa [hif] using hasHilbertTransformAt_cayley_neg hn' x

/-- Synopsis 8.13: the functions `π^{-1/2} φₙ`, `n ∈ ℤ`, form an orthonormal basis of `L²(ℝ)`.
GAPS entry 8.13; King, *Hilbert Transforms*, Vol. 1, §4.17, (4.338)–(4.344), pp. 196–197. -/
theorem exists_orthonormal_cayley :
    ∃ v : ℤ → Lp ℂ 2 (volume : Measure ℝ),
      (∀ n, ⇑(v n) =ᵐ[volume]
        fun t : ℝ => ((√π)⁻¹ : ℂ) * ((1 + I * t) ^ n / (1 - I * t) ^ (n + 1))) ∧
      Orthonormal ℂ v ∧ (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤ := by
  sorry

end SFIT.Hilbert
