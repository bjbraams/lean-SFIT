/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.IndexTransforms.Basic
public import SFIT.Hankel.Basic.Calculus

/-!
# The Kontorovich–Lebedev transform of the modified Bessel operator

GAPS entry 11.11; synopsis 11.11. Source: the integration-by-parts rule used in Davies §15.5,
p. 258, stated here with its boundary condition and in the normalization
`𝓚f(τ) = ∫₀^∞ K_{iτ}(x) f(x) dx`.

For `A f = x² f'' + x f' - x² f`: if `𝓚[x⁻¹ f]` and `𝓚[x⁻¹ A f]` converge absolutely and
`x [K_{iτ}(x) f'(x) - K_{iτ}'(x) f(x)] → 0` as `x → 0⁺` and as `x → ∞`, then
`𝓚[x⁻¹ A f](τ) = -τ² 𝓚[x⁻¹ f](τ)`. The proof integrates the derivative of the boundary term,
using the modified Bessel equation `(x K_{iτ}')' = (x - τ²/x) K_{iτ}`
(`SFIT.IndexTransforms.hasDerivAt_mul_deriv_besselKIndex`), valid also at `τ = 0`.

## Main results

* `SFIT.IndexTransforms.kontorovichLebedev_modifiedBesselOperator`.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace SFIT.IndexTransforms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Transform of the modified Bessel operator** (GAPS 11.11; synopsis 11.11; Davies §15.5,
p. 258): let `f` be twice differentiable on `(0, ∞)` with derivatives `f'`, `f''`, let
`x ↦ K_{iτ}(x) x⁻¹ f(x)` and `x ↦ K_{iτ}(x) (x f''(x) + f'(x) - x f(x))` be integrable on
`(0, ∞)`, and let `x [K_{iτ}(x) f'(x) - K_{iτ}'(x) f(x)] → 0` as `x → 0⁺` and as `x → ∞`.
Then `𝓚[x f'' + f' - x f](τ) = -τ² 𝓚[x⁻¹ f](τ)`. -/
theorem kontorovichLebedev_modifiedBesselOperator {f f' f'' : ℝ → E} {τ : ℝ}
    (hf : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f' (f'' x) x)
    (h₁ : IntegrableOn (fun x => besselKIndex τ x • (x⁻¹ • f x)) (Ioi 0))
    (h₂ : IntegrableOn (fun x => besselKIndex τ x • (x • f'' x + f' x - x • f x)) (Ioi 0))
    (h0 : Tendsto (fun x => x • (besselKIndex τ x • f' x - deriv (besselKIndex τ) x • f x))
      (𝓝[>] 0) (𝓝 0))
    (hinf : Tendsto (fun x => x • (besselKIndex τ x • f' x - deriv (besselKIndex τ) x • f x))
      atTop (𝓝 0)) :
    kontorovichLebedev (fun x => x • f'' x + f' x - x • f x) τ =
      (-τ ^ 2) • kontorovichLebedev (fun x => x⁻¹ • f x) τ := by
  set I₁ : ℝ → E := fun x => besselKIndex τ x • (x • f'' x + f' x - x • f x)
  set I₂ : ℝ → E := fun x => besselKIndex τ x • (x⁻¹ • f x)
  have hW : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt
      (fun x => x • (besselKIndex τ x • f' x - deriv (besselKIndex τ) x • f x))
      (I₁ x + (τ ^ 2) • I₂ x) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    have hK : HasDerivAt (besselKIndex τ) (deriv (besselKIndex τ) x) x :=
      (hasDerivAt_besselKIndex τ hx).differentiableAt.hasDerivAt
    have hG := hasDerivAt_mul_deriv_besselKIndex τ hx
    have h1 := (((hasDerivAt_id x).mul hK).smul (hf' x hx)).sub (hG.smul (hf x hx))
    have hWeq : (fun x => x • (besselKIndex τ x • f' x - deriv (besselKIndex τ) x • f x)) =
        fun x => (id x * besselKIndex τ x) • f' x - (x * deriv (besselKIndex τ) x) • f x := by
      funext x
      simp only [id, smul_sub, smul_smul]
    rw [hWeq]
    refine h1.congr_deriv ?_
    simp only [I₁, I₂, Pi.mul_apply, id, one_mul, smul_add, smul_sub, smul_smul]
    have e1 : (x - τ ^ 2 / x) * besselKIndex τ x =
        besselKIndex τ x * x - τ ^ 2 * (besselKIndex τ x * x⁻¹) := by
      field_simp
    rw [e1, sub_smul]
    module
  have hint : IntegrableOn (fun x => I₁ x + (τ ^ 2) • I₂ x) (Ioi 0) := h₂.add (h₁.smul _)
  have hI := SFIT.Hankel.integral_Ioi_of_hasDerivAt_of_tendsto_nhdsGT hW hint h0 hinf
  rw [sub_zero, integral_add (f := I₁) (g := fun x => (τ ^ 2) • I₂ x) h₂ (h₁.smul _),
    integral_smul] at hI
  rw [kontorovichLebedev_def, kontorovichLebedev_def, neg_smul,
    ← eq_neg_iff_add_eq_zero.mpr hI]

end SFIT.IndexTransforms
