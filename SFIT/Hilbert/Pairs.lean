/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Hilbert.Basic
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import TauCeti.Analysis.SpecialFunctions.Dawson
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Upper
public import DLMF.Struve.Basic.Functions
public import DLMF.Bessel.Basic.Definitions
public import DLMF.ExpIntegrals.Basic.Functions
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Hilbert transform pairs

Elementary pairs (synopsis 8.15) and special-function pairs (synopsis 8.16), all as principal
values at the stated points, except the bounded oscillatory pairs, which hold as double limits
of the doubly truncated integrals (`HasHilbertTransformAtSymm`).

The special functions are Mathlib's `Complex.besselJ`, TauCeti's `TauCeti.dawson` and
`Complex.upperIncompleteGamma` (so `E₁(z) = Γ(0, z)`), and lean-DLMF's `DLMF.Struve.struveH`,
`DLMF.Bessel.besselY` and `DLMF.Confluent.Real.expIntegralEi`, used with their DLMF
normalizations.

## Main results

* `hasHilbertTransformAt_indicator_Icc` (proved): `H 𝟙_{[a, b]} (x) = π⁻¹ log(|x - a|/|x - b|)`
  for `x ≠ a, b`, inside and outside the interval.
* The other pairs are admitted.

Sources: King, *Hilbert Transforms*, Vol. 1, (1.6)–(1.7), p. 4, (3.105)–(3.115), pp. 102–103,
(4.148), p. 166, (5.29), p. 256, (5.33), p. 257, (5.88)–(5.90), p. 267, (5.99)–(5.100), p. 269,
(5.111), p. 271, (9.78), p. 454, (9.106)–(9.108), pp. 460–461, (9.112), p. 461; Grafakos,
*Classical Fourier Analysis*, Example 5.1.3, p. 315, and Exercise 5.1.3, p. 330.
-/

public section

open MeasureTheory Filter Set Complex
open scoped Real Topology ENNReal NNReal Interval

namespace SFIT.Hilbert

/-! ### Elementary pairs (synopsis 8.15) -/

/-- `∫_u^v (x - y)⁻¹ dy = log(|x - u|/|x - v|)` for `x ∉ [u, v]`. -/
theorem integral_Ioc_inv_sub {u v x : ℝ} (huv : u ≤ v) (hx : x ∉ Icc u v) :
    ∫ y in Ioc u v, (x - y)⁻¹ = Real.log (|x - u| / |x - v|) := by
  have h0 : (0 : ℝ) ∉ [[x - v, x - u]] := by
    rw [uIcc_of_le (by linarith)]
    rintro ⟨h₁, h₂⟩
    exact hx ⟨by linarith, by linarith⟩
  rw [← intervalIntegral.integral_of_le huv,
    intervalIntegral.integral_comp_sub_left (fun t => t⁻¹) x, integral_inv h0, ← Real.log_abs,
    abs_div]

/-- `y ↦ (x - y)⁻¹` is integrable on `[u, v]` for `x ∉ [u, v]`. -/
theorem integrableOn_inv_sub_Icc {u v x : ℝ} (hx : x ∉ Icc u v) :
    IntegrableOn (fun y => (x - y)⁻¹) (Icc u v) := by
  refine ContinuousOn.integrableOn_Icc
    ((continuousOn_const.sub continuousOn_id).inv₀ fun y hy h => hx ?_)
  have h' : x = y := sub_eq_zero.1 h
  rwa [h']

/-- The truncated integral of `y ↦ (x - y)⁻¹` over `[a, b]` for `x ∉ [a, b]` and `ε` below the
distance from `x` to `[a, b]`. -/
theorem integral_inter_Icc_inv_sub_of_notMem {a b x ε : ℝ} (hab : a ≤ b) (hx : x ∉ Icc a b)
    (hεa : ε < |x - a|) (hεb : ε < |x - b|) :
    ∫ y in {y : ℝ | ε < |x - y|} ∩ Icc a b, (x - y)⁻¹ = Real.log (|x - a| / |x - b|) := by
  have hset : {y : ℝ | ε < |x - y|} ∩ Icc a b = Icc a b := by
    refine inter_eq_right.2 fun y hy => ?_
    simp only [mem_ofPred_eq]
    rcases lt_or_ge x a with hxa | hxa
    · rw [abs_of_neg (by linarith : x - a < 0)] at hεa
      rw [abs_sub_comm, abs_of_pos (by linarith [hy.1] : 0 < y - x)]
      linarith [hy.1]
    · have hxb : b < x := not_le.1 fun h => hx ⟨hxa, h⟩
      rw [abs_of_pos (by linarith : 0 < x - b)] at hεb
      rw [abs_of_pos (by linarith [hy.2] : 0 < x - y)]
      linarith [hy.2]
  rw [hset, integral_Icc_eq_integral_Ioc, integral_Ioc_inv_sub hab hx]

/-- The truncated integral of `y ↦ (x - y)⁻¹` over `[a, b]` for `a < x < b` and `ε` below the
distance from `x` to the endpoints: the singular parts cancel. -/
theorem integral_inter_Icc_inv_sub_of_mem {a b x ε : ℝ} (hxa : a < x) (hxb : x < b)
    (hε : 0 < ε) (hεa : ε < |x - a|) (hεb : ε < |x - b|) :
    ∫ y in {y : ℝ | ε < |x - y|} ∩ Icc a b, (x - y)⁻¹ = Real.log (|x - a| / |x - b|) := by
  rw [abs_of_pos (by linarith : 0 < x - a)] at hεa ⊢
  rw [abs_of_neg (by linarith : x - b < 0)] at hεb ⊢
  have hset : {y : ℝ | ε < |x - y|} ∩ Icc a b = Ico a (x - ε) ∪ Ioc (x + ε) b := by
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_union, mem_Ico, mem_Ioc, lt_abs]
    constructor
    · rintro ⟨h | h, h₁, h₂⟩
      · exact Or.inl ⟨h₁, by linarith⟩
      · exact Or.inr ⟨by linarith, h₂⟩
    · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
      · exact ⟨Or.inl (by linarith), h₁, by linarith⟩
      · exact ⟨Or.inr (by linarith), by linarith, h₂⟩
  have hdisj : Disjoint (Ico a (x - ε)) (Ioc (x + ε) b) :=
    Set.disjoint_left.2 fun y h₁ h₂ => by linarith [h₁.2, h₂.1]
  have hi₁ : IntegrableOn (fun y => (x - y)⁻¹) (Ico a (x - ε)) :=
    (integrableOn_inv_sub_Icc fun h => by linarith [h.2]).mono_set Ico_subset_Icc_self
  have hi₂ : IntegrableOn (fun y => (x - y)⁻¹) (Ioc (x + ε) b) :=
    (integrableOn_inv_sub_Icc fun h => by linarith [h.1]).mono_set Ioc_subset_Icc_self
  rw [hset, setIntegral_union hdisj measurableSet_Ioc hi₁ hi₂, integral_Ico_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, integral_Ioc_inv_sub (by linarith) (fun h => by
      linarith [h.2]), integral_Ioc_inv_sub (by linarith) (fun h => by linarith [h.1]),
    sub_sub_cancel, show x - (x + ε) = -ε by ring, abs_neg, abs_of_pos hε,
    abs_of_pos (by linarith : 0 < x - a), abs_of_neg (by linarith : x - b < 0),
    Real.log_div (by linarith : (0 : ℝ) < x - a).ne' hε.ne',
    Real.log_div hε.ne' (by linarith : (0 : ℝ) < -(x - b)).ne',
    Real.log_div (by linarith : (0 : ℝ) < x - a).ne' (by linarith : (0 : ℝ) < -(x - b)).ne']
  ring

/-- Synopsis 8.15: for `a < b` and `x ≠ a, b`, the principal value of `𝟙_{[a, b]}` exists at `x`
and `H 𝟙_{[a, b]} (x) = π⁻¹ log(|x - a|/|x - b|)`, inside the interval as well as outside.
GAPS entry 8.15; Grafakos, *Classical Fourier Analysis*, Example 5.1.3, p. 315. -/
theorem hasHilbertTransformAt_indicator_Icc {a b x : ℝ} (hab : a < b) (ha : x ≠ a)
    (hb : x ≠ b) :
    HasHilbertTransformAt ((Icc a b).indicator (1 : ℝ → ℝ))
      (π⁻¹ * Real.log (|x - a| / |x - b|)) x := by
  have hδ : 0 < min |x - a| |x - b| :=
    lt_min (abs_pos.2 (sub_ne_zero.2 ha)) (abs_pos.2 (sub_ne_zero.2 hb))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε ⟨hε, hεδ⟩
  have hεa : ε < |x - a| := hεδ.trans_le (min_le_left _ _)
  have hεb : ε < |x - b| := hεδ.trans_le (min_le_right _ _)
  rw [hilbertTruncated, smul_eq_mul]
  congr 1
  have hint : ∀ y, (x - y)⁻¹ • (Icc a b).indicator (1 : ℝ → ℝ) y =
      (Icc a b).indicator (fun y => (x - y)⁻¹) y := by
    intro y; by_cases hy : y ∈ Icc a b <;> simp [hy]
  simp only [hint]
  rw [setIntegral_indicator measurableSet_Icc]
  by_cases hx : x ∈ Icc a b
  · exact (integral_inter_Icc_inv_sub_of_mem (lt_of_le_of_ne hx.1 (Ne.symm ha))
      (lt_of_le_of_ne hx.2 hb) hε hεa hεb).symm
  · exact (integral_inter_Icc_inv_sub_of_notMem hab.le hx hεa hεb).symm


/-- Synopsis 8.15: for `b > 0`, `H(b/(b² + t²))(x) = x/(b² + x²)` at every `x`. GAPS entry 8.15;
King, *Hilbert Transforms*, Vol. 1, (1.6), p. 4. -/
theorem hasHilbertTransformAt_div_sq_add_sq {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasHilbertTransformAt (fun t : ℝ => b / (b ^ 2 + t ^ 2)) (x / (b ^ 2 + x ^ 2)) x := by
  sorry

/-- Synopsis 8.15: for `b > 0`, `H(t/(b² + t²))(x) = -b/(b² + x²)` at every `x`. GAPS entry
8.15; King, *Hilbert Transforms*, Vol. 1, (1.7), p. 4. -/
theorem hasHilbertTransformAt_id_div_sq_add_sq {b : ℝ} (hb : 0 < b) (x : ℝ) :
    HasHilbertTransformAt (fun t : ℝ => t / (b ^ 2 + t ^ 2)) (-(b / (b ^ 2 + x ^ 2))) x := by
  sorry

/-- Synopsis 8.15: `H(sin(πt)/(πt))(x) = (1 - cos(πx))/(πx)` for `x ≠ 0`, and `0` at `x = 0`.
GAPS entry 8.15; King, *Hilbert Transforms*, Vol. 1, (3.110), p. 102. -/
theorem hasHilbertTransformAt_sinc (x : ℝ) :
    HasHilbertTransformAt (fun t => Real.sinc (π * t))
      (if x = 0 then 0 else (1 - Real.cos (π * x)) / (π * x)) x := by
  sorry

/-- Synopsis 8.15: for real `α ≠ 0`, `H((t + iα)⁻¹)(x) = -i sgn(α) (x + iα)⁻¹` at every `x`.
GAPS entry 8.15; King, *Hilbert Transforms*, Vol. 1, (5.88)–(5.90), p. 267. -/
theorem hasHilbertTransformAt_inv_add_mul_I {α : ℝ} (hα : α ≠ 0) (x : ℝ) :
    HasHilbertTransformAt (fun t : ℝ => ((t : ℂ) + α * I)⁻¹)
      (-I * Real.sign α * ((x : ℂ) + α * I)⁻¹) x := by
  sorry

/-- Synopsis 8.15: for `a > 0`, `H(cos(at))(x) = sin(ax)` as a double limit of doubly truncated
integrals. GAPS entry 8.15; King, *Hilbert Transforms*, Vol. 1, (3.105), p. 102. -/
theorem hasHilbertTransformAtSymm_cos {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasHilbertTransformAtSymm (fun t => Real.cos (a * t)) (Real.sin (a * x)) x := by
  sorry

/-- Synopsis 8.15: for `a > 0`, `H(sin(at))(x) = -cos(ax)` as a double limit of doubly truncated
integrals. GAPS entry 8.15; King, *Hilbert Transforms*, Vol. 1, (3.106), p. 102. -/
theorem hasHilbertTransformAtSymm_sin {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasHilbertTransformAtSymm (fun t => Real.sin (a * t)) (-Real.cos (a * x)) x := by
  sorry

/-- Synopsis 8.15: for `a > 0`, `H(e^{iat})(x) = -i e^{iax}` as a double limit of doubly
truncated integrals. GAPS entry 8.15; King, *Hilbert Transforms*, Vol. 1, (3.107), p. 102. -/
theorem hasHilbertTransformAtSymm_exp_mul_I {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasHilbertTransformAtSymm (fun t : ℝ => cexp (a * t * I)) (-I * cexp (a * x * I)) x := by
  sorry

/-- Synopsis 8.15: `H1 = 0` as a double limit of doubly truncated integrals (the doubly truncated
integrals of a constant vanish by symmetry). GAPS entry 8.15; King, *Hilbert Transforms*,
Vol. 1, (3.108), p. 102. -/
theorem hasHilbertTransformAtSymm_one (x : ℝ) :
    HasHilbertTransformAtSymm (fun _ : ℝ => (1 : ℝ)) 0 x := by
  sorry

/-! ### Special-function pairs (synopsis 8.16) -/

/-- Synopsis 8.16: for `a > 0`, `H(e^{-at²})(x) = (2/√π) F(√a x)`, `F` Dawson's integral, at
every `x`. GAPS entry 8.16; King, *Hilbert Transforms*, Vol. 1, (4.148), p. 166, (5.29), p. 256,
and (5.33), p. 257. -/
theorem hasHilbertTransformAt_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasHilbertTransformAt (fun t : ℝ => (Real.exp (-a * t ^ 2) : ℂ))
      (2 / √π * TauCeti.dawson (√a * x)) x := by
  sorry

/-- Synopsis 8.16: for `a > 0`, `H[J₀(a ·)] = 𝐇₀(a ·)` at every `x`. GAPS entry 8.16; King,
*Hilbert Transforms*, Vol. 1, (9.78), p. 454. -/
theorem hasHilbertTransformAt_besselJ_zero {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasHilbertTransformAt (fun t : ℝ => Complex.besselJ 0 (a * t))
      (DLMF.Struve.struveH 0 (a * x)) x := by
  sorry

/-- Synopsis 8.16: for `a > 0`, `H[𝐇₀(a ·)] = -J₀(a ·)` at every `x`. GAPS entry 8.16; King,
*Hilbert Transforms*, Vol. 1, (9.78), p. 454. -/
theorem hasHilbertTransformAt_struveH_zero {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasHilbertTransformAt (fun t : ℝ => DLMF.Struve.struveH 0 (a * t))
      (-Complex.besselJ 0 (a * x)) x := by
  sorry

/-- Synopsis 8.16: for `Re ν > -1/2`, `a > 0` and `x ≠ 0`,
`H[|t|^{-ν} J_ν(a|t|)](x) = sgn(x) |x|^{-ν} 𝐇_ν(a|x|)`. GAPS entry 8.16; King, *Hilbert
Transforms*, Vol. 1, (9.106), p. 460. -/
theorem hasHilbertTransformAt_rpow_neg_besselJ {ν : ℂ} (hν : -1 / 2 < ν.re) {a : ℝ}
    (ha : 0 < a) {x : ℝ} (hx : x ≠ 0) :
    HasHilbertTransformAt (fun t : ℝ => ((|t| : ℝ) : ℂ) ^ (-ν) * Complex.besselJ ν (a * |t|))
      (Real.sign x * ((|x| : ℝ) : ℂ) ^ (-ν) * DLMF.Struve.struveH ν (a * |x|)) x := by
  sorry

/-- Synopsis 8.16: for `-1/2 < Re ν < 1/2`, `a > 0` and `x ≠ 0`,
`H[|t|^ν Y_ν(a|t|)](x) = -sgn(x) |x|^ν J_ν(a|x|)`. GAPS entry 8.16; King, *Hilbert
Transforms*, Vol. 1, (9.107), p. 460. -/
theorem hasHilbertTransformAt_rpow_besselY {ν : ℂ} (hν : -1 / 2 < ν.re) (hν' : ν.re < 1 / 2)
    {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ≠ 0) :
    HasHilbertTransformAt (fun t : ℝ => ((|t| : ℝ) : ℂ) ^ ν * DLMF.Bessel.besselY ν (a * |t|))
      (-(Real.sign x * ((|x| : ℝ) : ℂ) ^ ν * Complex.besselJ ν (a * |x|))) x := by
  sorry

/-- Synopsis 8.16: for `-1/2 < Re ν < 1/2`, `a > 0` and `x ≠ 0`,
`H[sgn(t) |t|^ν J_ν(a|t|)](x) = |x|^ν Y_ν(a|x|)`. GAPS entry 8.16; King, *Hilbert Transforms*,
Vol. 1, (9.108), p. 461. -/
theorem hasHilbertTransformAt_sign_mul_rpow_besselJ {ν : ℂ} (hν : -1 / 2 < ν.re)
    (hν' : ν.re < 1 / 2) {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ≠ 0) :
    HasHilbertTransformAt
      (fun t : ℝ => Real.sign t * ((|t| : ℝ) : ℂ) ^ ν * Complex.besselJ ν (a * |t|))
      (((|x| : ℝ) : ℂ) ^ ν * DLMF.Bessel.besselY ν (a * |x|)) x := by
  sorry

/-- Synopsis 8.16: for `a > 0` and `x > 0`, `H[e^{-at} 𝟙_{[0,∞)}](x) = π⁻¹ e^{-ax} Ei(ax)`.
GAPS entry 8.16; King, *Hilbert Transforms*, Vol. 1, (5.99), p. 269. -/
theorem hasHilbertTransformAt_indicator_exp_neg_of_pos {a : ℝ} (ha : 0 < a) {x : ℝ}
    (hx : 0 < x) :
    HasHilbertTransformAt ((Ici 0).indicator fun t => Real.exp (-a * t))
      (π⁻¹ * Real.exp (-a * x) * DLMF.Confluent.Real.expIntegralEi (a * x)) x := by
  sorry

/-- Synopsis 8.16: for `a > 0` and `x < 0`, `H[e^{-at} 𝟙_{[0,∞)}](x) = -π⁻¹ e^{a|x|} E₁(a|x|)`,
with `E₁(z) = Γ(0, z)`. GAPS entry 8.16; King, *Hilbert Transforms*, Vol. 1, (5.100), p. 269. -/
theorem hasHilbertTransformAt_indicator_exp_neg_of_neg {a : ℝ} (ha : 0 < a) {x : ℝ}
    (hx : x < 0) :
    HasHilbertTransformAt ((Ici 0).indicator fun t => Real.exp (-a * t))
      (-(π⁻¹ * Real.exp (a * |x|) * (Complex.upperIncompleteGamma 0 (a * |x|)).re)) x := by
  sorry

/-- Synopsis 8.16: for `x > 0`, `H[𝟙_{[0,∞)}(t)/(1 + t)](x) = log x/(π(1 + x))`. GAPS entry
8.16; King, *Hilbert Transforms*, Vol. 1, (5.111), p. 271. -/
theorem hasHilbertTransformAt_indicator_inv_one_add {x : ℝ} (hx : 0 < x) :
    HasHilbertTransformAt ((Ici 0).indicator fun t => (1 + t)⁻¹)
      (Real.log x / (π * (1 + x))) x := by
  sorry

end SFIT.Hilbert
