/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Laplace.Basic

/-!
# Linear substitutions in the Laplace transform

For a convergent Laplace integral `𝓛 f (s) = F` the four linear substitution rules: similarity
`𝓛 [f(at)] (s) = a⁻¹ F(s/a)`, damping `𝓛 [e^{-dt} f(t)] (s) = F(s + d)`, delay
`𝓛 [f(t - b) 1_{[b, ∞)}(t)] (s) = e^{-bs} F(s)` and advance
`𝓛 [f(t + b)] (s) = e^{bs} (F(s) - ∫₀^b e^{-st} f(t) dt)`, each in the sense that the left
integral converges exactly when the right one does. Doetsch, *Introduction to the Theory and
Application of the Laplace Transformation*, Theorem 7.1, p. 31, Theorem 7.2, p. 32, Theorem 7.5,
p. 35, and Theorem 7.7, p. 36. Synopsis 4.8; `GAPS.md` entry 4.8.

## Main results

* `SFIT.Laplace.hasLaplace_comp_mul_left_iff`, `SFIT.Laplace.hasLaplace_cexp_smul_iff`,
  `SFIT.Laplace.hasLaplace_indicator_comp_sub_iff`, `SFIT.Laplace.hasLaplace_comp_add_right_iff`.

## Implementation notes

The advance rule needs `f` integrable on `[0, b]`: otherwise `t ↦ f(t + b)` can have a convergent
Laplace integral while `f` is not locally integrable on `[0, ∞)`, and the correction integral
`∫₀^b` is the junk value `0`.
-/

public noncomputable section

open MeasureTheory Filter Set Topology Complex

namespace SFIT.Laplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

section Similarity

variable {f : ℝ → E} {s : ℂ} {F : E} {a : ℝ}

omit [NormedSpace ℂ E] in
/-- Local integrability on `[0, ∞)` is invariant under `t ↦ a t`, `a > 0`.
GAPS and Synopsis 4.8. -/
theorem locallyIntegrableOn_Ici_comp_mul_left_iff (ha : 0 < a) :
    LocallyIntegrableOn (fun t ↦ f (a * t)) (Ici 0) ↔ LocallyIntegrableOn f (Ici 0) := by
  simp only [locallyIntegrableOn_Ici_iff]
  refine ⟨fun h T hT ↦ ?_, fun h T hT ↦ ?_⟩
  · have := (IntervalIntegrable.comp_mul_left_iff (f := f) (a := 0) (b := T) ha.ne').1
    simpa using this (by simpa using h (T / a) (div_nonneg hT ha.le))
  · have := (h (a * T) (mul_nonneg ha.le hT)).comp_mul_left (c := a)
    simpa [ha.ne'] using this

/-- The truncated Laplace integral of `t ↦ f(a t)`. GAPS and Synopsis 4.8. -/
theorem intervalIntegral_cexp_smul_comp_mul_left (ha : 0 < a) (s : ℂ) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, cexp (-(s * t)) • f (a * t) =
      (a⁻¹ : ℂ) • ∫ u in (0 : ℝ)..a * T, cexp (-(s / a * u)) • f u := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have h := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ cexp (-(s / a * u)) • f u) (c := a) (a := 0) (b := T) ha.ne'
  simp only [mul_zero] at h
  have hs : ∀ v : E, ((a : ℂ))⁻¹ • v = a⁻¹ • v := fun v ↦ by
    rw [← Complex.ofReal_inv, Complex.coe_smul]
  rw [hs, ← h]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [Complex.ofReal_mul]
  congr 3
  field_simp

/-- **Similarity rule** (Doetsch, Theorem 7.1, p. 31): for `a > 0`, the Laplace integral of
`t ↦ f(a t)` converges at `s` to `a⁻¹ F` exactly when that of `f` converges at `s / a` to `F`.
Synopsis 4.8. GAPS 4.8. -/
theorem hasLaplace_comp_mul_left_iff (ha : 0 < a) :
    HasLaplace (fun t ↦ f (a * t)) s ((a⁻¹ : ℂ) • F) ↔ HasLaplace f (s / a) F := by
  have ha' : (a⁻¹ : ℂ) ≠ 0 := by simpa using ha.ne'
  simp only [hasLaplace_iff, locallyIntegrableOn_Ici_comp_mul_left_iff ha,
    intervalIntegral_cexp_smul_comp_mul_left ha, tendsto_const_smul_iff₀ ha']
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ h.comp (tendsto_id.const_mul_atTop ha)⟩
  refine (h.comp (tendsto_id.atTop_div_const ha)).congr fun T ↦ ?_
  simp [mul_div_cancel₀ _ ha.ne']

end Similarity

section Damping

variable {f : ℝ → E} {s d : ℂ} {F : E}

/-- **Damping rule** (Doetsch, Theorem 7.7, p. 36): the Laplace integral of `e^{-dt} f(t)`
converges at `s` to `F` exactly when that of `f` converges at `s + d` to `F`. Synopsis 4.8.
GAPS 4.8. -/
theorem hasLaplace_cexp_smul_iff :
    HasLaplace (fun t : ℝ ↦ cexp (-(d * t)) • f t) s F ↔ HasLaplace f (s + d) F := by
  have hl : LocallyIntegrableOn (fun t : ℝ ↦ cexp (-(d * t)) • f t) (Ici 0) ↔
      LocallyIntegrableOn f (Ici 0) := by
    refine ⟨fun h ↦ ?_, fun h ↦ h.continuousOn_smul isClosed_Ici.isLocallyClosed
      (continuous_cexp_neg_mul d).continuousOn⟩
    have := h.continuousOn_smul isClosed_Ici.isLocallyClosed
      (continuous_cexp_neg_mul (-d)).continuousOn
    convert this using 1
    funext t
    simp [smul_smul, ← Complex.exp_add]
  have hk : ∀ t : ℝ, cexp (-(s * t)) • cexp (-(d * t)) • f t = cexp (-((s + d) * t)) • f t := by
    intro t
    rw [smul_smul, ← Complex.exp_add]
    ring_nf
  simp only [hasLaplace_iff, hl, hk]

end Damping

section Shift

variable {f : ℝ → E} {s : ℂ} {F : E} {b : ℝ}

omit [NormedSpace ℂ E] in
/-- Local integrability on `[0, ∞)` of `t ↦ f(t + b)`, `b ≥ 0`, is that of `f` when `f` is
integrable on `[0, b]`. GAPS and Synopsis 4.8. -/
theorem locallyIntegrableOn_Ici_comp_add_right_iff (hb : 0 ≤ b)
    (hf : IntervalIntegrable f volume 0 b) :
    LocallyIntegrableOn (fun t ↦ f (t + b)) (Ici 0) ↔ LocallyIntegrableOn f (Ici 0) := by
  simp only [locallyIntegrableOn_Ici_iff]
  refine ⟨fun h T hT ↦ ?_, fun h T hT ↦ ?_⟩
  · rcases le_total T b with hTb | hTb
    · exact hf.mono_set (by rw [uIcc_of_le hT, uIcc_of_le hb]; exact Icc_subset_Icc_right hTb)
    · have := (IntervalIntegrable.comp_add_right_iff (c := b)).1 (h (T - b) (by linarith))
      rw [zero_add, sub_add_cancel] at this
      exact hf.trans this
  · have := hf.symm.trans (h (T + b) (by linarith))
    simpa using this.comp_add_right b

/-- The truncated Laplace integral of `t ↦ f(t + b)`. GAPS and Synopsis 4.8. -/
theorem intervalIntegral_cexp_smul_comp_add_right (hf : LocallyIntegrableOn f (Ici 0))
    (hb : 0 ≤ b) (s : ℂ) {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, cexp (-(s * t)) • f (t + b) =
      cexp (b * s) • ((∫ u in (0 : ℝ)..T + b, cexp (-(s * u)) • f u) -
        ∫ u in (0 : ℝ)..b, cexp (-(s * u)) • f u) := by
  have h := intervalIntegral.integral_comp_add_right
    (fun u : ℝ ↦ cexp (b * s) • cexp (-(s * u)) • f u) (a := 0) (b := T) b
  rw [intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_cexp_smul hf s (by linarith)) (intervalIntegrable_cexp_smul hf s hb),
    ← intervalIntegral.integral_smul, zero_add] at *
  rw [← h]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [smul_smul, ← Complex.exp_add]
  push_cast
  ring_nf

/-- **Advance rule** (Doetsch, Theorem 7.5, p. 35): for `b ≥ 0` and `f` integrable on `[0, b]`,
the Laplace integral of `t ↦ f(t + b)` converges at `s` to
`e^{bs} (F - ∫₀^b e^{-st} f(t) dt)` exactly when that of `f` converges at `s` to `F`.
Synopsis 4.8. GAPS 4.8. -/
theorem hasLaplace_comp_add_right_iff (hb : 0 ≤ b) (hf : IntervalIntegrable f volume 0 b) :
    HasLaplace (fun t ↦ f (t + b)) s
        (cexp (b * s) • (F - ∫ t in (0 : ℝ)..b, cexp (-(s * t)) • f t)) ↔
      HasLaplace f s F := by
  rw [hasLaplace_iff, hasLaplace_iff, locallyIntegrableOn_Ici_comp_add_right_iff hb hf]
  refine and_congr_right fun hl ↦ ?_
  have key : (fun T ↦ ∫ t in (0 : ℝ)..T, cexp (-(s * t)) • f (t + b)) =ᶠ[atTop]
      fun T ↦ cexp (b * s) • ((∫ u in (0 : ℝ)..T + b, cexp (-(s * u)) • f u) -
        ∫ u in (0 : ℝ)..b, cexp (-(s * u)) • f u) := by
    filter_upwards [eventually_ge_atTop 0] with T hT
    exact intervalIntegral_cexp_smul_comp_add_right hl hb s hT
  rw [tendsto_congr' key, tendsto_const_smul_iff₀ (Complex.exp_ne_zero (b * s)),
    tendsto_sub_const_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (tendsto_atTop_add_const_right _ b tendsto_id)⟩
  refine (h.comp (tendsto_atTop_add_const_right _ (-b) tendsto_id)).congr fun T ↦ ?_
  simp

/-- **Delay rule** (Doetsch, Theorem 7.2, p. 32): for `b ≥ 0`, the Laplace integral of the
delayed function `t ↦ f(t - b) 1_{[b, ∞)}(t)` converges at `s` to `e^{-bs} F` exactly when that of
`f` converges at `s` to `F`. Synopsis 4.8. GAPS 4.8. -/
theorem hasLaplace_indicator_comp_sub_iff (hb : 0 ≤ b) :
    HasLaplace ((Ici b).indicator fun t ↦ f (t - b)) s (cexp (-(b * s)) • F) ↔
      HasLaplace f s F := by
  set g : ℝ → E := (Ici b).indicator fun t ↦ f (t - b)
  have hg0 : ∀ t ∈ Ioo 0 b, g t = 0 := fun t ht ↦ by simp [g, not_le.2 ht.2]
  have hgi : IntervalIntegrable g volume 0 b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb, integrableOn_Ioc_iff_integrableOn_Ioo]
    exact integrableOn_zero.congr_fun (fun t ht ↦ (hg0 t ht).symm) measurableSet_Ioo
  have hgI : ∫ t in (0 : ℝ)..b, cexp (-(s * t)) • g t = 0 := by
    rw [intervalIntegral.integral_of_le hb, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by simp [hg0 t ht]
  have hshift : (fun t ↦ g (t + b)) =ᵐ[volume.restrict (Ioi 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    simp [g, ht.le]
  rw [← hasLaplace_comp_add_right_iff hb hgi, hgI, sub_zero, smul_smul, ← Complex.exp_add,
    show (b : ℂ) * s + -(b * s) = 0 by ring, Complex.exp_zero, one_smul]
  exact ⟨fun h ↦ h.congr_ae hshift, fun h ↦ h.congr_ae hshift.symm⟩

end Shift

end SFIT.Laplace
