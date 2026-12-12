/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Hilbert.L2
public import DLMF.AlgebraicAnalytic.Transforms.Hilbert
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The Hilbert transform on `Lᵖ`

The M. Riesz theorem with Pichorides' constant: for `1 < p < ∞` and complex-valued
`f ∈ Lᵖ(ℝ)`, `Hf ∈ Lᵖ` and `‖Hf‖_p ≤ A_p ‖f‖_p`, where
`A_p = DLMF.AlgebraicAnalytic.pichoridesConstant p` is `tan(π/(2p))` for `1 < p ≤ 2` and
`cot(π/(2p))` for `p ≥ 2` (synopsis 8.4). The upper bound is imported from lean-DLMF
(`DLMF.AlgebraicAnalytic.hilbertTransform_lp_bound`, stated there for `p`-th powers and the
DLMF sign of the kernel) and recast in `eLpNorm` form. The file also states the remaining claims
of synopsis items 8.2, 8.4, 8.5 and 8.6: `Lᵖ` convergence of the truncations, the maximal
inequality, sharpness of `A_p`, Cotlar's identity, the weak type `(1,1)` bound, the distribution
function of `H 𝟙_E`, Davis's constant, and the endpoint results of Kober and Hille–Tamarkin.

## Main results

* `memLp_hilbertTransform`, `eLpNorm_hilbertTransform_le` (proved; GAPS entry 8.4).
* `pichoridesConstant_le_two_mul`, `pichoridesConstant_le_two_mul_div` (proved).
* Admitted: `integral_hilbertTransform_mul`, `integral_hilbertTransform_mul_hilbertTransform`,
  `hilbertTransform_hilbertTransform_ae` (8.3(b)), `tendsto_eLpNorm_hilbertTruncated_sub`,
  `exists_eLpNorm_maximalHilbertTransform_le`
  (8.2), `exists_eLpNorm_hilbertTransform_gt` (8.4, sharpness),
  `hasHilbertTransformAt_mul_hilbertTransform` (8.4, Cotlar),
  `exists_mul_volume_lt_norm_hilbertTransform_le`, `volume_lt_abs_hilbertTransform_indicator`,
  `isLeast_hilbertTransform_weakTypeConstant` (8.5),
  `integral_eq_zero_of_integrable_hilbertTransform`,
  `exists_integrable_integral_eq_zero_not_integrable_hilbertTransform`,
  `hilbertTransform_hilbertTransform_ae_of_integrable`,
  `not_memLp_top_hilbertTransform_indicator` (8.6).

Sources: Grafakos, *Classical Fourier Analysis*, Theorem 5.1.7 and (5.1.23), p. 320,
Remark 5.1.8, p. 322, Theorem 5.1.12, p. 323, Corollary 5.3.6, p. 371, Remark 5.1.9, p. 322,
Exercise 5.1.4, pp. 330–331; King, *Hilbert Transforms*, Vol. 1, §4.21, (4.428)–(4.435),
pp. 211–212.
-/

public section

open MeasureTheory Filter Set
open DLMF.AlgebraicAnalytic (pichoridesConstant pichoridesConstant_def hilbertTransform_lp_bound)
open scoped Real Topology ENNReal NNReal SchwartzMap

namespace SFIT.Hilbert

/-! ### The M. Riesz–Pichorides bound -/

/-- The Pichorides constant is nonnegative for `p > 1`. GAPS 8.4, Synopsis 8.4. -/
theorem pichoridesConstant_nonneg {p : ℝ} (hp : 1 < p) : 0 ≤ pichoridesConstant p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hx0 : 0 < π / (2 * p) := by positivity
  have hx1 : π / (2 * p) < π / 2 := by
    rw [div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) two_pos]; linarith
  rw [pichoridesConstant_def]
  split_ifs
  · exact (Real.tan_pos_of_pos_of_lt_pi_div_two hx0 hx1).le
  · rw [Real.cot_eq_cos_div_sin]
    exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, hx1.le⟩)
      (Real.sin_nonneg_of_nonneg_of_le_pi hx0.le (by linarith))

/-- For `1 < p < ∞`, `1 < p.toReal`. -/
private theorem one_lt_toReal {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) : 1 < p.toReal := by
  simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp').2 hp

/-- The M. Riesz–Pichorides bound for a real exponent `p > 1`, written with
`ENNReal.ofReal p`: `Hf ∈ Lᵖ` and `‖Hf‖_p ≤ A_p ‖f‖_p`. GAPS 8.4, Synopsis 8.4. -/
private theorem memLp_hilbertTransform_and_eLpNorm_le_ofReal {p : ℝ} (hp : 1 < p) {f : ℝ → ℂ}
    (hf : MemLp f (ENNReal.ofReal p)) :
    MemLp (hilbertTransform f) (ENNReal.ofReal p) ∧
      eLpNorm (hilbertTransform f) (ENNReal.ofReal p) ≤
        ENNReal.ofReal (pichoridesConstant p) * eLpNorm f (ENNReal.ofReal p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hP1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hP0 : ENNReal.ofReal p ≠ 0 := (zero_lt_one.trans_le hP1).ne'
  have hPt : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hreal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  obtain ⟨hD, hb⟩ := hilbertTransform_lp_bound hp hf
  have he := hilbertTransform_ae_eq_neg_dlmf hP1 hPt hf
  have hH : MemLp (hilbertTransform f) (ENNReal.ofReal p) := hD.neg.ae_eq he.symm
  refine ⟨hH, ?_⟩
  rw [eLpNorm_congr_ae he, show (fun x => -DLMF.AlgebraicAnalytic.hilbertTransform f x) =
      -DLMF.AlgebraicAnalytic.hilbertTransform f from rfl,
    eLpNorm_neg, hD.eLpNorm_eq_integral_rpow_norm hP0 hPt,
    hf.eLpNorm_eq_integral_rpow_norm hP0 hPt, hreal, ← ENNReal.ofReal_mul
      (pichoridesConstant_nonneg hp)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hA := pichoridesConstant_nonneg hp
  have hI : 0 ≤ ∫ t, ‖f t‖ ^ p := integral_nonneg fun t => by positivity
  calc (∫ x, ‖DLMF.AlgebraicAnalytic.hilbertTransform f x‖ ^ p) ^ p⁻¹
      ≤ (pichoridesConstant p ^ p * ∫ t, ‖f t‖ ^ p) ^ p⁻¹ :=
        Real.rpow_le_rpow (integral_nonneg fun t => by positivity) hb (by positivity)
    _ = pichoridesConstant p * (∫ t, ‖f t‖ ^ p) ^ p⁻¹ := by
        rw [Real.mul_rpow (by positivity) hI, ← Real.rpow_mul hA, mul_inv_cancel₀ hp0.ne',
          Real.rpow_one]

/-- Synopsis 8.4 (M. Riesz theorem): for `1 < p < ∞` and complex-valued `f ∈ Lᵖ(ℝ)`, the
principal value `Hf` lies in `Lᵖ`. GAPS 8.4, Synopsis 8.4; Grafakos, Theorem 5.1.7, p. 320. -/
theorem memLp_hilbertTransform {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) {f : ℝ → ℂ}
    (hf : MemLp f p) : MemLp (hilbertTransform f) p := by
  rw [← ENNReal.ofReal_toReal hp'] at hf ⊢
  exact (memLp_hilbertTransform_and_eLpNorm_le_ofReal (one_lt_toReal hp hp') hf).1

/-- Synopsis 8.4 (M. Riesz theorem with Pichorides' constant, upper bound): for `1 < p < ∞` and
complex-valued `f ∈ Lᵖ(ℝ)`, `‖Hf‖_p ≤ A_p ‖f‖_p` with `A_p = pichoridesConstant p`.
GAPS 8.4, Synopsis 8.4; Grafakos, Theorem 5.1.7 and (5.1.23), p. 320, and Remark 5.1.8,
p. 322. -/
theorem eLpNorm_hilbertTransform_le {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) {f : ℝ → ℂ}
    (hf : MemLp f p) :
    eLpNorm (hilbertTransform f) p ≤
      ENNReal.ofReal (pichoridesConstant p.toReal) * eLpNorm f p := by
  rw [← ENNReal.ofReal_toReal hp'] at hf ⊢
  rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  exact (memLp_hilbertTransform_and_eLpNorm_le_ofReal (one_lt_toReal hp hp') hf).2

/-- Synopsis 8.4: `A_p ≤ 2p` for `p ≥ 2`. Grafakos, Remark 5.1.8, p. 322. GAPS 8.4. -/
theorem pichoridesConstant_le_two_mul {p : ℝ} (hp : 2 ≤ p) : pichoridesConstant p ≤ 2 * p := by
  have hp0 : 0 < p := by linarith
  rw [pichoridesConstant_def]
  split_ifs with h
  · have hp2 : p = 2 := le_antisymm h hp
    subst hp2
    rw [show π / (2 * 2) = π / 4 by ring, Real.tan_pi_div_four]
    norm_num
  · have hx0 : 0 < π / (2 * p) := by positivity
    have hx1 : π / (2 * p) < π / 2 := by
      rw [div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) two_pos]; linarith
    rw [Real.cot_eq_cos_div_sin, ← inv_div, ← Real.tan_eq_sin_div_cos]
    calc (Real.tan (π / (2 * p)))⁻¹ ≤ (π / (2 * p))⁻¹ :=
          inv_anti₀ hx0 (Real.le_tan hx0.le hx1)
      _ = 2 * p / π := inv_div _ _
      _ ≤ 2 * p := div_le_self (by positivity) (by linarith [Real.one_le_pi_div_two])

/-- Synopsis 8.4: `A_p ≤ 2p/(p - 1)` for `1 < p ≤ 2`. Grafakos, Remark 5.1.8, p. 322. GAPS 8.4. -/
theorem pichoridesConstant_le_two_mul_div {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) :
    pichoridesConstant p ≤ 2 * p / (p - 1) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  simp only [pichoridesConstant_def, hp2, ↓reduceIte]
  have hy : π / 2 - π / (2 * p) = π * (p - 1) / (2 * p) := by field_simp
  have hy0 : 0 < π * (p - 1) / (2 * p) := by positivity
  have hy1 : π * (p - 1) / (2 * p) < π / 2 := by
    rw [← hy]; linarith [show 0 < π / (2 * p) by positivity]
  have ht : Real.tan (π / (2 * p)) = (Real.tan (π * (p - 1) / (2 * p)))⁻¹ := by
    rw [← hy, Real.tan_pi_div_two_sub, inv_inv]
  rw [ht]
  calc (Real.tan (π * (p - 1) / (2 * p)))⁻¹ ≤ (π * (p - 1) / (2 * p))⁻¹ :=
        inv_anti₀ hy0 (Real.le_tan hy0.le hy1)
    _ = 2 * p / (p - 1) / π := by field_simp
    _ ≤ 2 * p / (p - 1) := div_le_self (by positivity) (by linarith [Real.one_le_pi_div_two])

/-- Synopsis 8.4 (sharpness of `A_p`): for `1 < p < ∞` and every `C < A_p` there is a real-valued
`f ∈ Lᵖ` with `‖Hf‖_p > C ‖f‖_p`; so `A_p` is the norm of `H` on `Lᵖ`, for real-valued and
hence for complex-valued functions. GAPS entry 8.4; Grafakos, Remark 5.1.8, p. 322, and
Exercise 5.1.12, p. 332. -/
theorem exists_eLpNorm_hilbertTransform_gt {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) {C : ℝ}
    (hC : C < pichoridesConstant p.toReal) :
    ∃ f : ℝ → ℝ, MemLp f p ∧
      ENNReal.ofReal C * eLpNorm f p < eLpNorm (hilbertTransform f) p := by
  sorry

/-- Synopsis 8.4 (Cotlar's identity): for a real Schwartz function `f`, the principal value of
`f · Hf` exists at every `x`, and `(Hf)² = f² + 2 H(f Hf)` pointwise. GAPS entry 8.4;
Grafakos, Exercise 5.1.12, p. 332; King, *Hilbert Transforms*, Vol. 1, (4.269)–(4.270),
p. 187 (the case `f = g` of Tricomi's identity). -/
theorem hasHilbertTransformAt_mul_hilbertTransform (f : 𝓢(ℝ, ℝ)) (x : ℝ) :
    HasHilbertTransformAt (fun y => f y * hilbertTransform f y)
      ((hilbertTransform f x ^ 2 - f x ^ 2) / 2) x := by
  sorry

/-! ### Pairing identities and inversion on `Lᵖ` (synopsis 8.3(b)) -/

/-- Synopsis 8.3(b): for `1 < p, q < ∞` Hölder conjugate, `f ∈ Lᵖ`, `g ∈ L^q` complex-valued,
`∫ Hf · g = -∫ f · Hg`. GAPS entry 8.3; King, *Hilbert Transforms*, Vol. 1, (4.172)–(4.176),
p. 170. -/
theorem integral_hilbertTransform_mul {p q : ℝ≥0∞} [p.HolderConjugate q] (hp : 1 < p)
    (hq : 1 < q) {f g : ℝ → ℂ} (hf : MemLp f p) (hg : MemLp g q) :
    ∫ x, hilbertTransform f x * g x = -∫ x, f x * hilbertTransform g x := by
  sorry

/-- Synopsis 8.3(b): for `1 < p, q < ∞` Hölder conjugate, `f ∈ Lᵖ`, `g ∈ L^q` complex-valued,
`∫ Hf · Hg = ∫ f · g`. GAPS entry 8.3; King, *Hilbert Transforms*, Vol. 1, (4.172)–(4.176),
p. 170. -/
theorem integral_hilbertTransform_mul_hilbertTransform {p q : ℝ≥0∞} [p.HolderConjugate q]
    (hp : 1 < p) (hq : 1 < q) {f g : ℝ → ℂ} (hf : MemLp f p) (hg : MemLp g q) :
    ∫ x, hilbertTransform f x * hilbertTransform g x = ∫ x, f x * g x := by
  sorry

/-- Synopsis 8.3(b): for `1 < p < ∞` and complex-valued `f ∈ Lᵖ`, `H(Hf) = -f` almost
everywhere. GAPS entry 8.3; King, *Hilbert Transforms*, Vol. 1, (4.18), p. 148. -/
theorem hilbertTransform_hilbertTransform_ae {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞)
    {f : ℝ → ℂ} (hf : MemLp f p) :
    hilbertTransform (hilbertTransform f) =ᵐ[volume] -f := by
  sorry

/-! ### `Lᵖ` convergence of the truncations and the maximal operator (synopsis 8.2) -/

/-- Synopsis 8.2: for `1 < p < ∞` and complex-valued `f ∈ Lᵖ`, the truncations converge to
`Hf` in `Lᵖ`. GAPS entry 8.2; Grafakos, Theorem 5.1.12, p. 323. -/
theorem tendsto_eLpNorm_hilbertTruncated_sub {f : ℝ → ℂ} {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p ≠ ∞) (hf : MemLp f p) :
    Tendsto (fun ε => eLpNorm (fun x => hilbertTruncated f ε x - hilbertTransform f x) p)
      (𝓝[>] 0) (𝓝 0) := by
  sorry

/-- Synopsis 8.2: the maximal Hilbert transform is bounded on `Lᵖ`, `1 < p < ∞`, with norm at
most `C max(p, (p - 1)⁻²)` for an absolute constant `C`. GAPS entry 8.2; Grafakos,
Theorem 5.1.12, p. 323. -/
theorem exists_eLpNorm_maximalHilbertTransform_le :
    ∃ C : ℝ≥0, ∀ {p : ℝ≥0∞}, 1 < p → p ≠ ∞ → ∀ f : ℝ → ℂ, MemLp f p →
      eLpNorm (maximalHilbertTransform f) p ≤
        C * ENNReal.ofReal (max p.toReal ((p.toReal - 1) ^ (-2 : ℤ))) * eLpNorm f p := by
  sorry

/-! ### Weak type `(1, 1)` (synopsis 8.5) -/

/-- Synopsis 8.5 (Kolmogorov): `H` is of weak type `(1, 1)` on complex-valued integrable
functions. GAPS entry 8.5; Grafakos, Corollary 5.3.6, p. 371. -/
theorem exists_mul_volume_lt_norm_hilbertTransform_le :
    ∃ C : ℝ≥0, ∀ f : ℝ → ℂ, Integrable f → ∀ t : ℝ≥0,
      t * volume {x | (t : ℝ≥0∞) < ‖hilbertTransform f x‖ₑ} ≤ C * ∫⁻ x, ‖f x‖ₑ := by
  sorry

/-- Synopsis 8.5: the maximal Hilbert transform is of weak type `(1, 1)`. GAPS entry 8.5;
Grafakos, Corollary 5.3.6, p. 371. -/
theorem exists_mul_volume_lt_maximalHilbertTransform_le :
    ∃ C : ℝ≥0, ∀ f : ℝ → ℂ, Integrable f → ∀ t : ℝ≥0,
      t * volume {x | (t : ℝ≥0∞) < maximalHilbertTransform f x} ≤ C * ∫⁻ x, ‖f x‖ₑ := by
  sorry

/-- Synopsis 8.5 (Davis): the best constant in the weak type `(1, 1)` inequality for real-valued
functions is `(∑_{k ≥ 0} (2k + 1)⁻²) / (∑_{k ≥ 0} (-1)ᵏ (2k + 1)⁻²) = π²/(8G)`, `G` Catalan's
constant. GAPS entry 8.5; Grafakos, historical notes, p. 416. -/
theorem isLeast_hilbertTransform_weakTypeConstant :
    IsLeast {C : ℝ≥0∞ | ∀ f : ℝ → ℝ, Integrable f → ∀ t : ℝ≥0,
        t * volume {x | (t : ℝ≥0∞) < ‖hilbertTransform f x‖ₑ} ≤ C * ∫⁻ x, ‖f x‖ₑ}
      (ENNReal.ofReal ((∑' k : ℕ, ((2 * k + 1 : ℝ) ^ 2)⁻¹) /
        ∑' k : ℕ, (-1 : ℝ) ^ k / (2 * k + 1) ^ 2)) := by
  sorry

/-- Synopsis 8.5 (Stein–Weiss): for a measurable set `s` of finite measure and `α > 0`,
`|{x : |H 𝟙_s (x)| > α}| = 2 |s| / sinh(πα)`. GAPS entry 8.5; Grafakos, Exercise 5.1.4,
pp. 330–331. -/
theorem volume_lt_abs_hilbertTransform_indicator {s : Set ℝ} (hs : MeasurableSet s)
    (hs' : volume s ≠ ∞) {α : ℝ} (hα : 0 < α) :
    volume {x | α < |hilbertTransform (s.indicator (1 : ℝ → ℝ)) x|} =
      ENNReal.ofReal (2 * volume.real s / Real.sinh (π * α)) := by
  sorry

/-! ### The endpoints `p = 1` and `p = ∞` (synopsis 8.6) -/

/-- Synopsis 8.6: `H` is unbounded on `L^∞`; for `a < b`, `H 𝟙_{[a, b]}` is not essentially
bounded (it has a logarithmic singularity at `a`). GAPS entry 8.6; Grafakos, Remark 5.1.9,
p. 322. -/
theorem not_memLp_top_hilbertTransform_indicator {a b : ℝ} (hab : a < b) :
    ¬ MemLp (hilbertTransform ((Icc a b).indicator (1 : ℝ → ℝ))) ∞ := by
  sorry

/-- Synopsis 8.6 (Kober): if `f` and `Hf` are both integrable, then `∫ f = 0`. GAPS entry 8.6;
King, *Hilbert Transforms*, Vol. 1, §4.21, (4.428)–(4.431), pp. 211–212. -/
theorem integral_eq_zero_of_integrable_hilbertTransform {f : ℝ → ℂ} (hf : Integrable f)
    (hHf : Integrable (hilbertTransform f)) : ∫ x, f x = 0 := by
  sorry

/-- Synopsis 8.6: `∫ f = 0` does not imply `Hf ∈ L¹`. GAPS entry 8.6; King, *Hilbert
Transforms*, Vol. 1, (4.432)–(4.435), p. 212. -/
theorem exists_integrable_integral_eq_zero_not_integrable_hilbertTransform :
    ∃ f : ℝ → ℝ, Integrable f ∧ ∫ x, f x = 0 ∧ ¬ Integrable (hilbertTransform f) := by
  sorry

/-- Synopsis 8.6 (Hille–Tamarkin): if `f` and `Hf` are both integrable, then `H(Hf) = -f` almost
everywhere. GAPS entry 8.6; King, *Hilbert Transforms*, Vol. 1, §4.21, (4.428)–(4.431),
pp. 211–212. -/
theorem hilbertTransform_hilbertTransform_ae_of_integrable {f : ℝ → ℂ} (hf : Integrable f)
    (hHf : Integrable (hilbertTransform f)) :
    hilbertTransform (hilbertTransform f) =ᵐ[volume] -f := by
  sorry

end SFIT.Hilbert
