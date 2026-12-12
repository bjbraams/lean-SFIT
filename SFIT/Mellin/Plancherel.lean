/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Mellin.Basic.L2
public import Mathlib.Analysis.MellinTransform
public import Mathlib.MeasureTheory.Function.L2Space

public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.RCLike.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import SFIT.Mellin.Basic.WeightedNorm
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.MellinTransform.Basic

/-!
# The Mellin–Plancherel theorem

For `f ∈ X_c ∩ X²_c` the Mellin transform on the line `Re s = c` is square integrable and
`∫₀^∞ |f|² x^{2c-1} dx = (2π)⁻¹ ∫ |𝓜f(c+iτ)|² dτ`; the polarized form; and the unitary
extension `X²_c → L²(ℝ)` normalized by `(2π)^{-1/2}`. Here `X²_c = Lp ℂ 2 (mellinL2Measure c)`
(`SFIT.Mellin.mellinL2Measure`). The unitary is stated by existence and uniqueness; no named
operator `mellinL2` is defined yet, and the truncation limits and the convolution
statement (iv) are deferred until it is (GAPS build plan, item `mellinL2` from
`Lp.fourierTransformₗᵢ`). lean-DLMF's `DLMF.AlgebraicAnalytic.integral_sq_eq_mellin` (real `f`,
`c = 1/2`, transform assumed integrable) is a special case of (i).

GAPS.md, entry 6.10 (synopsis 6.10): BBMS, Theorems 7.3 and 7.4, pp. 204–206; PK, (3.1.12),
p. 83; Sneddon, (4-2-1)–(4-2-4), pp. 266–267.

## Main results

* `SFIT.Mellin.integral_norm_sq_mul_rpow_eq`: the Plancherel identity.
* `SFIT.Mellin.integral_mul_conj_mul_rpow_eq`: the polarized identity.
* `SFIT.Mellin.existsUnique_mellinL2`: the unitary `X²_c → L²(ℝ)` (admitted).
-/

public section

open Set MeasureTheory Complex ComplexConjugate
open scoped FourierTransform ComplexInnerProductSpace

namespace SFIT.Mellin

/-- The logarithmic pullback `u ↦ e^{-c u} f(e^{-u})` of a function on `(0, ∞)`. On the line
`Re s = c` the Mellin transform is the Fourier transform of this function (GAPS entry 6.10). -/
@[expose]
noncomputable def mellinPullback (c : ℝ) (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  Real.exp (-c * u) • f (Real.exp (-u))

theorem mellinPullback_apply (c : ℝ) (f : ℝ → ℂ) (u : ℝ) :
    mellinPullback c f u = Real.exp (-c * u) • f (Real.exp (-u)) :=
  rfl

/-- Absolute convergence of the Mellin transform at the real point `c` is integrability of the
logarithmic pullback (GAPS entry 6.10). -/
theorem integrable_mellinPullback {f : ℝ → ℂ} {c : ℝ} (hf : MellinConvergent f c) :
    Integrable (mellinPullback c f) := by
  refine ((TauCeti.mellinConvergent_iff_integrable_exp_smul f c).1 hf).congr
    (ae_of_all _ fun u ↦ ?_)
  dsimp only []
  rw [mellinPullback, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  refine congrArg (fun z : ℂ ↦ z • f (Real.exp (-u))) ?_
  have harg : ((-c * u : ℝ) : ℂ) = -↑c * ↑u := by
    push_cast
    ring
  rw [← harg, ← Complex.ofReal_exp]
  rfl

/-- Squared norm of the logarithmic pullback (GAPS entry 6.10). -/
theorem norm_sq_mellinPullback (c : ℝ) (f : ℝ → ℂ) (u : ℝ) :
    ‖mellinPullback c f u‖ ^ 2 =
      Real.exp (-(2 * c) * u) * ‖f (Real.exp (-u))‖ ^ 2 := by
  rw [mellinPullback, RCLike.real_smul_eq_coe_smul (K := ℂ), norm_smul, RCLike.norm_ofReal,
    abs_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.rpow_natCast, ← Real.exp_mul]
  ring_nf

/-- The substitution `x = e^{-u}` identifies the weighted square integral on `(0, ∞)` with the
square integral of the logarithmic pullback (GAPS entry 6.10). Both sides are `0` when the
integrand is not integrable. -/
theorem integral_norm_sq_mellinPullback (c : ℝ) (f : ℝ → ℂ) :
    ∫ u : ℝ, ‖mellinPullback c f u‖ ^ 2 =
      ∫ x in Ioi 0, ‖f x‖ ^ 2 * x ^ (2 * c - 1) := by
  calc
    ∫ u, ‖mellinPullback c f u‖ ^ 2
        = ∫ u, Real.exp (-(2 * c) * u) * |‖f (Real.exp (-u))‖ ^ 2| := by
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only []
      rw [norm_sq_mellinPullback, abs_of_nonneg (sq_nonneg _)]
    _ = ∫ x in Ioi 0, x ^ (2 * c - 1) * |‖f x‖ ^ 2| :=
      integral_exp_mul_norm_comp_exp_neg (2 * c) fun x ↦ ‖f x‖ ^ 2
    _ = ∫ x in Ioi 0, ‖f x‖ ^ 2 * x ^ (2 * c - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
      rw [abs_of_nonneg (sq_nonneg _), mul_comm]

/-- Square integrability on `X²_c` is integrability of `x ↦ ‖f x‖² x^{2c-1}` on `(0, ∞)`
(GAPS entry 6.10). -/
theorem integrableOn_norm_sq_of_memLp {f : ℝ → ℂ} {c : ℝ}
    (hf₂ : MemLp f 2 (mellinL2Measure c)) :
    IntegrableOn (fun x ↦ ‖f x‖ ^ 2 * x ^ (2 * c - 1)) (Ioi 0) := by
  have hpow := hf₂.integrable_norm_pow two_ne_zero
  rw [mellinL2Measure_def, integrable_withDensity_iff_integrable_smul'
    (measurable_mellinL2Weight c) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hpow
  rw [IntegrableOn]
  refine hpow.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [smul_eq_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hx.le _), mul_comm]

/-- The logarithmic pullback of a function in `X²_c` is square integrable when the Mellin
transform converges (GAPS entry 6.10). -/
theorem integrable_norm_sq_mellinPullback {f : ℝ → ℂ} {c : ℝ}
    (h : IntegrableOn (fun x ↦ ‖f x‖ ^ 2 * x ^ (2 * c - 1)) (Ioi 0)) :
    Integrable (fun u ↦ ‖mellinPullback c f u‖ ^ 2) := by
  let φ : ℝ → ℂ := fun x ↦ Complex.ofReal (‖f x‖ ^ 2)
  have hcoe : IntegrableOn
      (fun x ↦ Complex.ofReal (‖f x‖ ^ 2 * x ^ (2 * c - 1))) (Ioi 0) := h.ofReal
  have hmel : MellinConvergent φ (2 * c) := by
    rw [MellinConvergent]
    refine hcoe.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    dsimp
    have hexp : (2 * (c : ℂ) - 1) = ((2 * c - 1 : ℝ) : ℂ) := by
      push_cast
      ring
    dsimp only [φ]
    rw [ofReal_mul, mul_comm, ofReal_cpow hx.le, hexp]
  have hint := (TauCeti.mellinConvergent_iff_integrable_exp_smul φ (2 * c)).1 hmel
  have hint' : Integrable (fun u ↦ Complex.ofReal (‖mellinPullback c f u‖ ^ 2)) := by
    refine hint.congr (ae_of_all _ fun u ↦ ?_)
    dsimp
    rw [norm_sq_mellinPullback, ofReal_mul, ofReal_exp]
    refine congrArg (fun z : ℂ ↦ z * Complex.ofReal (‖f (Real.exp (-u))‖ ^ 2)) ?_
    refine congrArg cexp ?_
    push_cast
    ring
  refine hint'.re.congr (ae_of_all _ fun u ↦ ?_)
  dsimp only []
  exact RCLike.ofReal_re _

/-- `e^{-c u} f(e^{-u})` lies in `L²(ℝ)` when `f ∈ X_c ∩ X²_c` (GAPS entry 6.10). -/
theorem memLp_mellinPullback {f : ℝ → ℂ} {c : ℝ} (hf : MellinConvergent f c)
    (hf₂ : MemLp f 2 (mellinL2Measure c)) : MemLp (mellinPullback c f) 2 := by
  have hmeas := (integrable_mellinPullback hf).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hmeas two_ne_zero ENNReal.ofNat_ne_top]
  simpa [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
    integrable_norm_sq_mellinPullback (integrableOn_norm_sq_of_memLp hf₂)

/-- On the line `Re s = c`, `𝓜f(c + iτ)` is the Fourier integral of the logarithmic pullback
at frequency `τ / (2π)` (GAPS entry 6.10). -/
theorem mellin_eq_fourier_mellinPullback (f : ℝ → ℂ) (c τ : ℝ) :
    mellin f (c + τ * I) = 𝓕 (mellinPullback c f) (τ / (2 * Real.pi)) := by
  rw [mellin_eq_fourier]
  have hre : ((c : ℂ) + τ * I).re = c := by simp [add_re, ofReal_re, ofReal_im]
  have him : ((c : ℂ) + τ * I).im = τ := by simp [add_im, ofReal_im, ofReal_re]
  rw [hre, him]
  rfl

/-- Dilation by `2π` multiplies a Bochner integral by `2π` (GAPS entry 6.10). -/
theorem integral_comp_div_two_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℝ → E) :
    ∫ τ : ℝ, φ (τ / (2 * Real.pi)) = (2 * Real.pi) • ∫ ξ : ℝ, φ ξ := by
  have h := Measure.integral_comp_mul_left φ (2 * Real.pi)⁻¹
  rw [inv_inv, abs_of_pos (mul_pos two_pos Real.pi_pos)] at h
  simpa [div_eq_mul_inv, mul_comm] using h

/-- On `L¹ ∩ L²` the Fourier integral preserves the integral of the squared norm
(GAPS entry 6.10). -/
theorem integral_norm_sq_fourier {g : ℝ → ℂ} (hg : Integrable g) (hg₂ : MemLp g 2) :
    ∫ ξ : ℝ, ‖𝓕 g ξ‖ ^ 2 = ∫ ξ : ℝ, ‖g ξ‖ ^ 2 := by
  have hF : MemLp (𝓕 g) 2 := hg.memLp_fourier_two hg₂
  have h1 := lpNorm_eq_integral_norm_rpow_toReal (μ := (volume : Measure ℝ)) (p := 2)
    (f := 𝓕 g) two_ne_zero ENNReal.ofNat_ne_top hF.aestronglyMeasurable
  have h2 := lpNorm_eq_integral_norm_rpow_toReal (μ := (volume : Measure ℝ)) (p := 2)
    (f := g) two_ne_zero ENNReal.ofNat_ne_top hg₂.aestronglyMeasurable
  have hlp : lpNorm (𝓕 g) 2 volume = lpNorm g 2 volume := by
    simpa [toReal_eLpNorm] using congrArg ENNReal.toReal (hg.eLpNorm_fourier_two_eq hg₂)
  rw [ENNReal.toReal_ofNat] at h1 h2
  rw [h1, h2] at hlp
  have hA : 0 ≤ ∫ ξ, ‖𝓕 g ξ‖ ^ (2 : ℝ) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hB : 0 ≤ ∫ ξ, ‖g ξ‖ ^ (2 : ℝ) :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hsq := congrArg (fun t : ℝ ↦ t ^ (2 : ℝ)) hlp
  rw [← Real.rpow_mul hA, ← Real.rpow_mul hB, inv_mul_cancel₀ two_ne_zero, Real.rpow_one,
    Real.rpow_one] at hsq
  simpa [Real.rpow_ofNat] using hsq

/-- The pointwise inner product of logarithmic pullbacks (GAPS entry 6.10). -/
theorem inner_mellinPullback (c : ℝ) (f g : ℝ → ℂ) (u : ℝ) :
    ⟪mellinPullback c g u, mellinPullback c f u⟫ =
      cexp (-((2 * c : ℂ) * u)) *
        (f (Real.exp (-u)) * conj (g (Real.exp (-u)))) := by
  rw [mellinPullback, mellinPullback, RCLike.inner_apply,
    RCLike.real_smul_eq_coe_mul (K := ℂ), RCLike.real_smul_eq_coe_mul (K := ℂ), map_mul,
    RCLike.conj_ofReal, mul_mul_mul_comm, ← RCLike.ofReal_mul, ← Real.exp_add]
  refine congrArg
    (fun z : ℂ ↦ z * (f (Real.exp (-u)) * conj (g (Real.exp (-u))))) ?_
  exact (Complex.ofReal_exp (-c * u + -c * u)).trans (congrArg cexp (by
    push_cast
    ring))

/-- The weighted integral of `f conj(g)` is the inner product of the logarithmic pullbacks
(GAPS entry 6.10). -/
theorem integral_mul_conj_eq_integral_inner_mellinPullback (c : ℝ) (f g : ℝ → ℂ) :
    ∫ x in Ioi 0, f x * conj (g x) * (x ^ (2 * c - 1) : ℝ) =
      ∫ u : ℝ, ⟪mellinPullback c g u, mellinPullback c f u⟫ := by
  let ψ : ℝ → ℂ := fun x ↦ f x * conj (g x)
  have hmel := TauCeti.mellin_eq_integral_exp_smul ψ (2 * c)
  have hleft : mellin ψ (2 * c) =
      ∫ x in Ioi 0, f x * conj (g x) * (x ^ (2 * c - 1) : ℝ) := by
    rw [mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [smul_eq_mul]
    have hexp : ((2 * c : ℂ) - 1) = ((2 * c - 1 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hexp, ← ofReal_cpow hx.le, mul_comm]
  have hright : (∫ u : ℝ, cexp (-(2 * c : ℂ) * u) • ψ (Real.exp (-u))) =
      ∫ u : ℝ, ⟪mellinPullback c g u, mellinPullback c f u⟫ := by
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only []
    rw [inner_mellinPullback, smul_eq_mul]
    refine congrArg
      (fun z : ℂ ↦ z * (f (Real.exp (-u)) * conj (g (Real.exp (-u))))) ?_
    refine congrArg cexp ?_
    ring
  rw [← hleft, hmel, hright]

/-- On `L¹ ∩ L²` the Fourier integral preserves the integral of the pointwise inner product
(GAPS entry 6.10). -/
theorem integral_inner_fourier {f g : ℝ → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2)
    (hg : Integrable g) (hg₂ : MemLp g 2) :
    ∫ ξ : ℝ, ⟪𝓕 g ξ, 𝓕 f ξ⟫ = ∫ ξ : ℝ, ⟪g ξ, f ξ⟫ := by
  have hif := hf₂.coeFn_toLp
  have hig := hg₂.coeFn_toLp
  have hFf := hf.coeFn_fourier_toLp hf₂
  have hFg := hg.coeFn_fourier_toLp hg₂
  have h1 : (fun ξ ↦ ⟪(hg₂.toLp g : ℝ → ℂ) ξ, (hf₂.toLp f : ℝ → ℂ) ξ⟫) =ᵐ[volume]
      fun ξ ↦ ⟪g ξ, f ξ⟫ := by
    filter_upwards [hig, hif] with ξ hgξ hfξ
    rw [hgξ, hfξ]
  have h2 : (fun ξ ↦ ⟪(𝓕 (hg₂.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) ξ,
      (𝓕 (hf₂.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) ξ⟫) =ᵐ[volume]
      fun ξ ↦ ⟪𝓕 g ξ, 𝓕 f ξ⟫ := by
    filter_upwards [hFg, hFf] with ξ hgξ hfξ
    rw [hgξ, hfξ]
  calc
    ∫ ξ, ⟪𝓕 g ξ, 𝓕 f ξ⟫ =
        ∫ ξ, ⟪(𝓕 (hg₂.toLp g) : Lp ℂ 2 (volume : Measure ℝ)) ξ,
          (𝓕 (hf₂.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) ξ⟫ :=
      (integral_congr_ae h2).symm
    _ = ⟪𝓕 (hg₂.toLp g), 𝓕 (hf₂.toLp f)⟫ := (L2.inner_def _ _).symm
    _ = ⟪hg₂.toLp g, hf₂.toLp f⟫ := Lp.inner_fourier_eq _ _
    _ = ∫ ξ, ⟪(hg₂.toLp g : ℝ → ℂ) ξ, (hf₂.toLp f : ℝ → ℂ) ξ⟫ := L2.inner_def _ _
    _ = ∫ ξ, ⟪g ξ, f ξ⟫ := integral_congr_ae h1

/-- The Mellin–Plancherel identity (GAPS entry 6.10 (i); synopsis 6.10): if `f ∈ X_c ∩ X²_c`
then `τ ↦ 𝓜f(c+iτ)` is square integrable and
`∫₀^∞ |f(x)|² x^{2c-1} dx = (2π)⁻¹ ∫ |𝓜f(c+iτ)|² dτ`. BBMS, Theorem 7.3, p. 204. -/
theorem integral_norm_sq_mul_rpow_eq {f : ℝ → ℂ} {c : ℝ} (hf : MellinConvergent f c)
    (hf₂ : MemLp f 2 (mellinL2Measure c)) :
    MemLp (fun τ : ℝ => mellin f (c + τ * I)) 2 ∧
      ∫ x in Ioi 0, ‖f x‖ ^ 2 * x ^ (2 * c - 1) =
        (2 * Real.pi)⁻¹ * ∫ τ : ℝ, ‖mellin f (c + τ * I)‖ ^ 2 := by
  set φ := mellinPullback c f
  have hφ : Integrable φ := integrable_mellinPullback hf
  have hφ₂ : MemLp φ 2 := memLp_mellinPullback hf hf₂
  have hF : MemLp (𝓕 φ) 2 := hφ.memLp_fourier_two hφ₂
  have hcont : Continuous fun τ : ℝ ↦ 𝓕 φ (τ / (2 * Real.pi)) :=
    hφ.continuous_fourier.comp (continuous_id.div_const _)
  have hint : Integrable fun τ ↦ ‖𝓕 φ (τ / (2 * Real.pi))‖ ^ 2 := by
    have hsq := hF.integrable_norm_pow two_ne_zero
    have hne := inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    simpa [div_eq_mul_inv, mul_comm] using
      (integrable_comp_mul_left_iff (fun ξ ↦ ‖𝓕 φ ξ‖ ^ 2) hne).2 hsq
  have hm : MemLp (fun τ ↦ 𝓕 φ (τ / (2 * Real.pi))) 2 := by
    rw [← integrable_norm_rpow_iff hcont.aestronglyMeasurable two_ne_zero ENNReal.ofNat_ne_top]
    simpa [ENNReal.toReal_ofNat, Real.rpow_ofNat] using hint
  refine ⟨(memLp_congr_ae (ae_of_all _ fun τ ↦
    (mellin_eq_fourier_mellinPullback f c τ).symm)).1 hm, ?_⟩
  have hd : ∫ τ : ℝ, ‖mellin f (c + τ * I)‖ ^ 2 =
      (2 * Real.pi) * ∫ ξ : ℝ, ‖𝓕 φ ξ‖ ^ 2 := by
    have h := integral_comp_div_two_pi fun ξ : ℝ ↦ ‖𝓕 φ ξ‖ ^ 2
    rw [smul_eq_mul] at h
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
    dsimp only []
    rw [mellin_eq_fourier_mellinPullback]
  calc
    ∫ x in Ioi 0, ‖f x‖ ^ 2 * x ^ (2 * c - 1) = ∫ u, ‖φ u‖ ^ 2 :=
      (integral_norm_sq_mellinPullback c f).symm
    _ = ∫ ξ, ‖𝓕 φ ξ‖ ^ 2 := (integral_norm_sq_fourier hφ hφ₂).symm
    _ = (2 * Real.pi)⁻¹ * ((2 * Real.pi) * ∫ ξ, ‖𝓕 φ ξ‖ ^ 2) :=
      (inv_mul_cancel_left₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) _).symm
    _ = (2 * Real.pi)⁻¹ * ∫ τ : ℝ, ‖mellin f (c + τ * I)‖ ^ 2 := by rw [hd]

/-- The polarized Mellin–Plancherel identity (GAPS entry 6.10 (iii); synopsis 6.10): for
`f, g ∈ X_c ∩ X²_c`,
`∫₀^∞ f(x) conj(g(x)) x^{2c-1} dx = (2π)⁻¹ ∫ 𝓜f(c+iτ) conj(𝓜g(c+iτ)) dτ`. BBMS, Theorem 7.4,
p. 206. Compare lean-DLMF's Parseval formula `integral_mul_eq_mellin_parseval`
(DLMFMathlib), which pairs `𝓜f(s)` with `𝓜g(1-s)`. -/
theorem integral_mul_conj_mul_rpow_eq {f g : ℝ → ℂ} {c : ℝ} (hf : MellinConvergent f c)
    (hf₂ : MemLp f 2 (mellinL2Measure c)) (hg : MellinConvergent g c)
    (hg₂ : MemLp g 2 (mellinL2Measure c)) :
    ∫ x in Ioi 0, f x * conj (g x) * (x ^ (2 * c - 1) : ℝ) =
      (2 * Real.pi)⁻¹ * ∫ τ : ℝ, mellin f (c + τ * I) * conj (mellin g (c + τ * I)) := by
  set φ := mellinPullback c f
  set ψ := mellinPullback c g
  have hφ : Integrable φ := integrable_mellinPullback hf
  have hψ : Integrable ψ := integrable_mellinPullback hg
  have hφ₂ : MemLp φ 2 := memLp_mellinPullback hf hf₂
  have hψ₂ : MemLp ψ 2 := memLp_mellinPullback hg hg₂
  have hsub := integral_mul_conj_eq_integral_inner_mellinPullback c f g
  have hfour := integral_inner_fourier hφ hφ₂ hψ hψ₂
  have hd : ∫ τ : ℝ, mellin f (c + τ * I) * conj (mellin g (c + τ * I)) =
      (2 * Real.pi) • ∫ ξ : ℝ, ⟪𝓕 ψ ξ, 𝓕 φ ξ⟫ := by
    have h := integral_comp_div_two_pi fun ξ : ℝ ↦ ⟪𝓕 ψ ξ, 𝓕 φ ξ⟫
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
    dsimp only []
    rw [mellin_eq_fourier_mellinPullback, mellin_eq_fourier_mellinPullback, RCLike.inner_apply]
  rw [hsub, ← hfour, hd]
  exact (inv_smul_smul₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) _).symm

/-- The unitary Mellin transform on `X²_c` (GAPS entry 6.10 (ii); synopsis 6.10): there is a
unique linear isometric equivalence `𝓜_c : X²_c ≃ L²(ℝ)` such that for every
`f ∈ X_c ∩ X²_c`, `𝓜_c f = (2π)^{-1/2} 𝓜f(c + i·)` almost everywhere. BBMS, Theorem 7.4,
p. 206. -/
theorem existsUnique_mellinL2 (c : ℝ) :
    ∃! U : Lp ℂ 2 (mellinL2Measure c) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ),
      ∀ (f : ℝ → ℂ), MellinConvergent f c → ∀ hf₂ : MemLp f 2 (mellinL2Measure c),
        (U (hf₂.toLp f) : ℝ → ℂ) =ᵐ[volume]
          fun τ => ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) * mellin f (c + τ * I) := by
  -- BLOCKED: density of the Mellin-convergent subclass in X²_c
  sorry

end SFIT.Mellin
