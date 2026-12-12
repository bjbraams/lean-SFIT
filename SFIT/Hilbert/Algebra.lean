/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Hilbert.Basic.Hardy
public import SFIT.Hilbert.Basic.PrincipalValue
public import TauCeti.Analysis.Fourier.RieszTransform.Basic
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Algebraic and spectral properties of the Hilbert transform

Statements of synopsis items 8.8–8.13 that are not purely pointwise: Titchmarsh's theorem
(8.8), the even and odd forms and the convolution rule (8.9, 8.10), the product identities of
Bedrosian and Tricomi (8.11), and the spectrum of the Hilbert transform on L²
(8.13). The eigenbasis is treated in `SFIT.Hilbert.Cayley`. The pointwise symmetry and
moment rules of GAPS 8.9 and 8.10 are proved in `SFIT.Hilbert.Basic.PrincipalValue`.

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

/-- GAPS and Synopsis 8.9: the even combination of Hilbert kernels is `2x / (x² - y²)`. -/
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

/-- GAPS and Synopsis 8.9: the odd combination of Hilbert kernels is `2y / (x² - y²)`. -/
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

/-- GAPS and Synopsis 8.9: division by a real is scalar multiplication by its inverse. -/
theorem div_eq_inv_smul (r : ℝ) (z : ℂ) : z / r = r⁻¹ • z := by
  rw [div_eq_mul_inv, real_smul, ofReal_inv, mul_comm]

/-- GAPS and Synopsis 8.9: pointwise even folding of the Hilbert kernel, off `y² = x²`. -/
theorem even_kernel_div {x y : ℝ} {z : ℂ} (h : x ^ 2 ≠ y ^ 2) :
    (x - y)⁻¹ • z + (x + y)⁻¹ • z = (2 * x) • (z / (x ^ 2 - y ^ 2)) := by
  rw [← add_smul, inv_sub_add_inv_add h, mul_smul, ← div_eq_inv_smul]
  congr 1
  rw [div_eq_mul_inv, div_eq_mul_inv]
  congr 1
  push_cast
  ring

/-- GAPS and Synopsis 8.9: pointwise odd folding of the Hilbert kernel, off `y² = x²`. -/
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

/-- GAPS and Synopsis 8.9: the real prefactor `2x / π` matches scalar multiplication by `π⁻¹`. -/
theorem pi_inv_smul_two_mul (x : ℝ) (z : ℂ) :
    π⁻¹ • ((2 * x) • z) = (2 * x / π : ℂ) * z := by
  rw [smul_smul, real_smul, div_eq_mul_inv]
  push_cast
  ring

/-- GAPS and Synopsis 8.9: the real prefactor `2 / π` matches scalar multiplication by `π⁻¹`. -/
theorem pi_inv_smul_two (z : ℂ) : π⁻¹ • ((2 : ℝ) • z) = (2 / π : ℂ) * z := by
  simpa [mul_one] using pi_inv_smul_two_mul 1 z

/-- GAPS and Synopsis 8.9: `{y | ε < |x - y|}` is the union of the two outer half-lines. -/
theorem setOf_lt_abs_sub_eq (x ε : ℝ) :
    {y : ℝ | ε < |x - y|} = Iio (x - ε) ∪ Ioi (x + ε) := by
  ext y
  simp only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs, neg_sub]
  constructor <;> rintro (h | h) <;> [exact Or.inl (by linarith); exact Or.inr (by linarith);
    exact Or.inl (by linarith); exact Or.inr (by linarith)]

/-- GAPS entry 8.9: on the positive half-line the same cut is an open interval union a ray.
Synopsis 8.9. -/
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

/-- GAPS and Synopsis 8.9: `(-∞, b)` splits at `a ≤ b` into `(-∞, a)` and `[a, b)`. -/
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

/-- GAPS and Synopsis 8.9: the positive principal-value set is measurable. -/
theorem measurableSet_pos_trunc (ε x : ℝ) :
    MeasurableSet {y : ℝ | 0 < y ∧ ε < |x - y|} := by
  have hEq : {y | 0 < y ∧ ε < |x - y|} = Ioi 0 ∩ {y | ε < |x - y|} := by
    ext y
    simp
  exact hEq ▸ measurableSet_Ioi.inter (measurableSet_lt_abs_sub ε x)

/-- GAPS entry 8.9: the gap `[x - ε, x + ε]` is disjoint from the positive principal-value set.
Synopsis 8.9. -/
theorem disjoint_pos_trunc_Icc (x ε : ℝ) :
    Disjoint {y : ℝ | 0 < y ∧ ε < |x - y|} (Icc (x - ε) (x + ε)) := by
  refine disjoint_left.2 fun y hy hyM => ?_
  rw [mem_Icc] at hyM
  have hy' : 0 < y ∧ ε < |x - y| := hy
  have hle : |x - y| ≤ ε := abs_le.2 ⟨by linarith [hyM.2], by linarith [hyM.1]⟩
  linarith [hy'.2, hle]

/-- GAPS entry 8.9: for `ε < x`, `(0, ∞)` is the positive principal-value set plus the gap.
Synopsis 8.9. -/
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

/-- GAPS and Synopsis 8.9: off the diagonal `y² ≠ x²` on the positive principal-value set. -/
theorem sq_ne_sq_of_mem_pos_trunc {x ε y : ℝ} (hx : 0 < x) (hε : 0 < ε)
    (hy : 0 < y ∧ ε < |x - y|) : x ^ 2 ≠ y ^ 2 := by
  intro hsq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hxy | hxy
  · have hlt : ε < 0 := by
      rw [hxy] at hy
      simpa [sub_self, abs_zero] using hy.2
    linarith [hε, hlt]
  · linarith [hxy, hx, hy.1]

/-- GAPS entry 8.9: for `x > 0` and `f ∈ Lᵖ`, `u ↦ f(-u) / (x + u)` is integrable on `(0, ∞)`.
Synopsis 8.9. -/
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
positive principal-value set. Synopsis 8.9. -/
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

/-- GAPS and Synopsis 8.9: the even combination integrates to the scaled target integrand. -/
theorem integral_even_kernel {f : ℝ → ℂ} {x : ℝ} (hx : 0 < x) {ε : ℝ} (hε : 0 < ε) :
    (∫ y in {y | 0 < y ∧ ε < |x - y|},
        (x - y)⁻¹ • f y + (x + y)⁻¹ • f y) =
      (2 * x) • (∫ y in {y | 0 < y ∧ ε < |x - y|}, f y / (x ^ 2 - y ^ 2)) := by
  rw [setIntegral_congr_fun (measurableSet_pos_trunc ε x) fun y hy =>
    even_kernel_div (sq_ne_sq_of_mem_pos_trunc hx hε hy), integral_smul]

/-- GAPS and Synopsis 8.9: the odd combination integrates to the scaled target integrand. -/
theorem integral_odd_kernel {f : ℝ → ℂ} {x : ℝ} (hx : 0 < x) {ε : ℝ} (hε : 0 < ε) :
    (∫ y in {y | 0 < y ∧ ε < |x - y|},
        (x - y)⁻¹ • f y - (x + y)⁻¹ • f y) =
      (2 : ℝ) • (∫ y in {y | 0 < y ∧ ε < |x - y|}, y * f y / (x ^ 2 - y ^ 2)) := by
  rw [setIntegral_congr_fun (measurableSet_pos_trunc ε x) fun y hy =>
    odd_kernel_div (sq_ne_sq_of_mem_pos_trunc hx hε hy), integral_smul]

/-- GAPS entry 8.9: integrals of an `L¹` function on `(0, ∞)` over `[x - ε, x + ε]` tend to `0`.
Synopsis 8.9. -/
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

/-- GAPS and Synopsis 8.9: adding a null contribution does not change the limit at `0+`. -/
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

/-- GAPS and Synopsis 8.9: reflection anticommutes with the principal value, in both directions. -/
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

/-- GAPS entry 8.9: an even function has an odd Hilbert transform, at points of existence.
Synopsis 8.9. -/
theorem hasHilbertTransformAt_even_neg_iff {f : ℝ → ℂ} (heven : ∀ y, f (-y) = f y) {L : ℂ}
    {x : ℝ} : HasHilbertTransformAt f L x ↔ HasHilbertTransformAt f (-L) (-x) := by
  have hfun : (fun y => f (-y)) = f := funext heven
  simpa [hfun, neg_neg] using hasHilbertTransformAt_comp_neg_iff (f := f) (L := -L) (x := x)

/-- GAPS entry 8.9: an odd function has an even Hilbert transform, at points of existence.
Synopsis 8.9. -/
theorem hasHilbertTransformAt_odd_neg_iff {f : ℝ → ℂ} (hodd : ∀ y, f (-y) = -f y) {L : ℂ}
    {x : ℝ} : HasHilbertTransformAt f L x ↔ HasHilbertTransformAt f L (-x) := by
  have hfun : (fun y => f (-y)) = -f := funext hodd
  have hneg : HasHilbertTransformAt (-f) (-L) x ↔ HasHilbertTransformAt f L x := by
    constructor <;> intro h <;> simpa using h.neg
  rw [← hneg]
  simpa [hfun] using hasHilbertTransformAt_comp_neg_iff (f := f) (L := L) (x := x)

/-- GAPS entry 8.9: for `0 < ε < x` and even `f`, the truncation equals the folded integral plus
the integral of `f(y)/(x + y)` across the gap `[x - ε, x + ε]`. Synopsis 8.9. -/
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
the integral of `f(y)/(x + y)` across the gap `[x - ε, x + ε]`. Synopsis 8.9. -/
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

/-- GAPS entry 8.9: the even formula at `x > 0`, with the principal value taken at `y = x`.
Synopsis 8.9. -/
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

/-- GAPS entry 8.9: the odd formula at `x > 0`, with the principal value taken at `y = x`.
Synopsis 8.9. -/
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

/-- GAPS and Synopsis 8.9: negating the prefactor negates the limit. -/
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

end SFIT.Hilbert
