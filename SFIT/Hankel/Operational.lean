/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Hankel.Basic
import DLMF.Bessel.Basic.Equation

/-!
# Operational rules of the Hankel transform

GAPS family 10.5 (entries 10.5, 10.6); synopsis 10.5–10.6. Sources: Sneddon (5-2-1) and
(5-2-3), pp. 299–300, Debnath–Bhatta, Theorems 7.3.1 and 7.3.3, pp. 347–348, Sneddon (5-4-2),
p. 310, and Davies §14.2, p. 230 (10.5); Debnath–Bhatta, Theorem 7.3.4 and (7.3.10), p. 349,
Davies, p. 231, and Piessens (9.20), p. 9-3 (10.6).

The scaling rule (10.5(i)) is `SFIT.Hankel.hankelTransform_comp_mul_left` in the foundational
layer. The other rules use the recurrence `(2ν/z) J_ν(z) = J_{ν-1}(z) + J_{ν+1}(z)` and the
derivative `2 J_ν'(z) = J_{ν-1}(z) - J_{ν+1}(z)` (lean-DLMF `DLMF.Bessel.besselJ_add_sub`,
`DLMF.Bessel.two_deriv_besselJ`, DLMF 10.6.1), and Bessel's equation in self-adjoint form.
The boundary terms are stated explicitly, as in the synopsis: for `0 < |ν| < 1` the vanishing
of `r f'` and `r f` at both ends does not control the boundary term at `0`.

## Main results

* `SFIT.Hankel.hankelTransform_sub_one_add_hankelTransform_add_one`: 10.5(ii).
* `SFIT.Hankel.hankelTransform_deriv`: 10.5(iii), and `hankelTransform_one_deriv` for `ν = 1`.
* `SFIT.Hankel.hankelTransform_besselOperator`: 10.6, `𝓗_ν[Δ_ν f] = -k² 𝓗_ν f`.
-/

public section

open Complex MeasureTheory Set Filter
open scoped Real Topology

namespace SFIT.Hankel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Recurrence rule** (GAPS 10.5(ii); synopsis 10.5; Sneddon (5-2-3), p. 300): if the
transforms of orders `ν ± 1` converge absolutely at `k > 0`, then
`𝓗_{ν-1} f(k) + 𝓗_{ν+1} f(k) = (2ν/k) 𝓗_ν[r^{-1} f](k)`, also at `ν = 0`. -/
theorem hankelTransform_sub_one_add_hankelTransform_add_one (ν : ℂ) {f : ℝ → E} {k : ℝ}
    (hk : 0 < k)
    (h₁ : IntegrableOn (fun r : ℝ => ((r : ℂ) * besselJ (ν - 1) (k * r)) • f r) (Ioi 0))
    (h₂ : IntegrableOn (fun r : ℝ => ((r : ℂ) * besselJ (ν + 1) (k * r)) • f r) (Ioi 0)) :
    hankelTransform (ν - 1) f k + hankelTransform (ν + 1) f k =
      (2 * ν / k) • hankelTransform ν (fun r => (r : ℂ)⁻¹ • f r) k := by
  rw [hankelTransform_def, hankelTransform_def, hankelTransform_def, ← integral_add h₁ h₂,
    ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hr)
  have hk0 : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
  have hrec := DLMF.Bessel.besselJ_add_sub (ν := ν) (mul_ne_zero hk0 hr0)
  simp only [smul_smul, ← add_smul]
  congr 1
  rw [← mul_add, ← hrec]
  field_simp

/-- **Derivative rule** (GAPS 10.5(iii); synopsis 10.5; Sneddon (5-4-2), p. 310,
Debnath–Bhatta, Theorem 7.3.3, p. 348): let `ν ≠ 0`, `k > 0`, let `f` have derivative `f'` on
`(0, ∞)`, let the transforms of `f'` (order `ν`) and of `f` (orders `ν ± 1`) converge
absolutely, and let `r J_ν(kr) f(r) → 0` as `r → 0⁺` and as `r → ∞`. Then
`𝓗_ν[f'](k) = (k/2ν)[(ν-1) 𝓗_{ν+1} f(k) - (ν+1) 𝓗_{ν-1} f(k)]`. -/
theorem hankelTransform_deriv [CompleteSpace E] {ν : ℂ} (hν : ν ≠ 0) {f f' : ℝ → E} {k : ℝ}
    (hk : 0 < k) (hf : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt f (f' r) r)
    (h' : IntegrableOn (fun r : ℝ => ((r : ℂ) * besselJ ν (k * r)) • f' r) (Ioi 0))
    (h₁ : IntegrableOn (fun r : ℝ => ((r : ℂ) * besselJ (ν - 1) (k * r)) • f r) (Ioi 0))
    (h₂ : IntegrableOn (fun r : ℝ => ((r : ℂ) * besselJ (ν + 1) (k * r)) • f r) (Ioi 0))
    (h0 : Tendsto (fun r : ℝ => ((r : ℂ) * besselJ ν (k * r)) • f r) (𝓝[>] 0) (𝓝 0))
    (hinf : Tendsto (fun r : ℝ => ((r : ℂ) * besselJ ν (k * r)) • f r) atTop (𝓝 0)) :
    hankelTransform ν f' k =
      (k / (2 * ν)) • ((ν - 1) • hankelTransform (ν + 1) f k -
        (ν + 1) • hankelTransform (ν - 1) f k) := by
  set c : ℂ := k / (2 * ν)
  -- the derivative of `r J_ν(kr)` in terms of `J_{ν ± 1}`
  set D : ℝ → ℂ := fun r => c * ((1 + ν) * ((r : ℂ) * besselJ (ν - 1) (k * r)) +
    (1 - ν) * ((r : ℂ) * besselJ (ν + 1) (k * r)))
  have hD : ∀ r ∈ Ioi (0 : ℝ),
      HasDerivAt (fun r : ℝ => (r : ℂ) * besselJ ν (k * r)) (D r) r := by
    intro r hr
    have hJ := hasDerivAt_besselJ_mul ν hk hr
    have hid : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 r := (hasDerivAt_id (r : ℂ)).comp_ofReal
    refine (hid.mul hJ).congr_deriv ?_
    have hz := ofReal_mul_mem_slitPlane hk hr
    have h2 := DLMF.Bessel.two_deriv_besselJ (ν := ν) hz
    have hrec := DLMF.Bessel.besselJ_add_sub (ν := ν) (slitPlane_ne_zero hz)
    have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hr)
    have hk0 : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
    set Jm := besselJ (ν - 1) (k * r)
    set Jp := besselJ (ν + 1) (k * r)
    simp only [D, c]
    rw [show (k : ℂ) / (2 * ν) * ((1 + ν) * ((r : ℂ) * Jm) + (1 - ν) * ((r : ℂ) * Jp)) =
      (k * r / (2 * ν)) * ((Jm + Jp) + ν * (Jm - Jp)) by ring, ← hrec, ← h2]
    field_simp
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (fun r : ℝ => ((r : ℂ) * besselJ ν (k * r)) • f r)
      (D r • f r + ((r : ℂ) * besselJ ν (k * r)) • f' r) r :=
    fun r hr => ((hD r hr).smul (hf r hr)).congr_deriv (add_comm _ _)
  have hDf : IntegrableOn (fun r => D r • f r) (Ioi 0) := by
    refine IntegrableOn.congr_fun ((h₁.smul ((1 + ν) * c)).add (h₂.smul ((1 - ν) * c)))
      (fun r _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply, Pi.smul_apply, smul_smul, ← add_smul, D]
    congr 1
    ring
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto_nhdsGT hderiv (hDf.add h') h0 hinf
  rw [sub_zero, integral_add hDf h'] at hI
  have hDint : ∫ r in Ioi (0 : ℝ), D r • f r =
      ((1 + ν) * c) • hankelTransform (ν - 1) f k +
        ((1 - ν) * c) • hankelTransform (ν + 1) f k := by
    rw [hankelTransform_def, hankelTransform_def, ← integral_smul, ← integral_smul,
      ← integral_add]
    · refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      simp only [smul_smul, ← add_smul, D]
      congr 1
      ring
    · exact h₁.smul _
    · exact h₂.smul _
  rw [hankelTransform_def, eq_neg_of_add_eq_zero_right hI, hDint]
  module

/-- The derivative rule at order one (GAPS 10.5(iii); synopsis 10.5; Sneddon (5-4-2), p. 310):
under the hypotheses of `hankelTransform_deriv`, `𝓗_1[f'](k) = -k 𝓗_0 f(k)`. -/
theorem hankelTransform_one_deriv [CompleteSpace E] {f f' : ℝ → E} {k : ℝ} (hk : 0 < k)
    (hf : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt f (f' r) r)
    (h' : IntegrableOn (fun r : ℝ => ((r : ℂ) * besselJ 1 (k * r)) • f' r) (Ioi 0))
    (h₁ : IntegrableOn (fun r : ℝ => ((r : ℂ) * besselJ 0 (k * r)) • f r) (Ioi 0))
    (h₂ : IntegrableOn (fun r : ℝ => ((r : ℂ) * besselJ 2 (k * r)) • f r) (Ioi 0))
    (h0 : Tendsto (fun r : ℝ => ((r : ℂ) * besselJ 1 (k * r)) • f r) (𝓝[>] 0) (𝓝 0))
    (hinf : Tendsto (fun r : ℝ => ((r : ℂ) * besselJ 1 (k * r)) • f r) atTop (𝓝 0)) :
    hankelTransform 1 f' k = (-(k : ℂ)) • hankelTransform 0 f k := by
  have h₁' : IntegrableOn (fun r : ℝ => ((r : ℂ) * besselJ (1 - 1) (k * r)) • f r) (Ioi 0) := by
    simpa using h₁
  have h₂' : IntegrableOn (fun r : ℝ => ((r : ℂ) * besselJ (1 + 1) (k * r)) • f r) (Ioi 0) := by
    norm_num; exact h₂
  rw [hankelTransform_deriv one_ne_zero hk hf h' h₁' h₂' h0 hinf,
    show (1 : ℂ) - 1 = 0 by norm_num, show (1 : ℂ) + 1 = 2 by norm_num]
  module

/-- **Transform of the Bessel operator** (GAPS 10.6; synopsis 10.6; Debnath–Bhatta,
Theorem 7.3.4 and (7.3.10), p. 349; Davies, p. 231; Piessens (9.20), p. 9-3): let `k > 0`, let
`f` be twice differentiable on `(0, ∞)`, let `𝓗_ν f(k)` and `𝓗_ν[Δ_ν f](k)` converge absolutely,
with `Δ_ν f = f'' + r⁻¹ f' - ν² r⁻² f`, and let the boundary term
`r [J_ν(kr) f'(r) - k J_ν'(kr) f(r)]` tend to `0` as `r → 0⁺` and as `r → ∞`. Then
`𝓗_ν[Δ_ν f](k) = -k² 𝓗_ν f(k)`. -/
theorem hankelTransform_besselOperator [CompleteSpace E] {ν : ℂ} {f f' f'' : ℝ → E} {k : ℝ}
    (hk : 0 < k) (hf : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt f (f' r) r)
    (hf' : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt f' (f'' r) r)
    (h₁ : IntegrableOn (fun r : ℝ => ((r : ℂ) * besselJ ν (k * r)) • f r) (Ioi 0))
    (h₂ : IntegrableOn (fun r : ℝ => ((r : ℂ) * besselJ ν (k * r)) •
      (f'' r + (r : ℂ)⁻¹ • f' r - (ν ^ 2 / (r : ℂ) ^ 2) • f r)) (Ioi 0))
    (h0 : Tendsto (fun r : ℝ => (r : ℂ) • (besselJ ν (k * r) • f' r -
      ((k : ℂ) * deriv (besselJ ν) (k * r)) • f r)) (𝓝[>] 0) (𝓝 0))
    (hinf : Tendsto (fun r : ℝ => (r : ℂ) • (besselJ ν (k * r) • f' r -
      ((k : ℂ) * deriv (besselJ ν) (k * r)) • f r)) atTop (𝓝 0)) :
    hankelTransform ν (fun r => f'' r + (r : ℂ)⁻¹ • f' r - (ν ^ 2 / (r : ℂ) ^ 2) • f r) k =
      (-(k : ℂ) ^ 2) • hankelTransform ν f k := by
  set W : ℝ → E := fun r => (r : ℂ) • (besselJ ν (k * r) • f' r -
    ((k : ℂ) * deriv (besselJ ν) (k * r)) • f r)
  set I₁ : ℝ → E := fun r => ((r : ℂ) * besselJ ν (k * r)) •
    (f'' r + (r : ℂ)⁻¹ • f' r - (ν ^ 2 / (r : ℂ) ^ 2) • f r)
  set I₂ : ℝ → E := fun r => ((r : ℂ) * besselJ ν (k * r)) • f r
  have hW : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt W (I₁ r + ((k : ℂ) ^ 2) • I₂ r) r := by
    intro r hr
    have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hr)
    have hJ := hasDerivAt_besselJ_mul ν hk hr
    have hG := hasDerivAt_mul_deriv_besselJ_mul ν hk hr
    have hid : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 r := (hasDerivAt_id (r : ℂ)).comp_ofReal
    have h1 := ((hid.mul hJ).smul (hf' r hr)).sub (hG.smul (hf r hr))
    have hWeq : W = fun r : ℝ => ((r : ℂ) * besselJ ν (k * r)) • f' r -
        ((r : ℂ) * k * deriv (besselJ ν) (k * r)) • f r := by
      funext r
      simp only [W, smul_sub, smul_smul]
      congr 2
      ring
    rw [hWeq]
    refine h1.congr_deriv ?_
    have e1 : (r : ℂ) * besselJ ν (k * r) * (r : ℂ)⁻¹ = besselJ ν (k * r) := by field_simp
    have e2 : (r : ℂ) * besselJ ν (k * r) * (ν ^ 2 / (r : ℂ) ^ 2) =
        (ν ^ 2 / r - k ^ 2 * r) * besselJ ν (k * r) + k ^ 2 * (r * besselJ ν (k * r)) := by
      field_simp
      ring
    simp only [I₁, I₂, Pi.mul_apply, smul_add, smul_sub, smul_smul, one_mul]
    rw [e1, e2]
    module
  have hint : IntegrableOn (fun r => I₁ r + ((k : ℂ) ^ 2) • I₂ r) (Ioi 0) :=
    h₂.add (h₁.smul _)
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto_nhdsGT hW hint h0 hinf
  rw [sub_zero, integral_add (f := I₁) (g := fun x => ((k : ℂ) ^ 2) • I₂ x) h₂ (h₁.smul _),
    integral_smul] at hI
  rw [hankelTransform_def, hankelTransform_def, neg_smul, ← eq_neg_iff_add_eq_zero.mpr hI]

end SFIT.Hankel
