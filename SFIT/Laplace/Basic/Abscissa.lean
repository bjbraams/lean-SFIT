/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import SFIT.Laplace.Basic.Defs
import SFIT.Laplace.Basic.Primitive
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Abscissae of convergence of the Laplace integral

The abscissa of convergence `σ_c(f)` and the abscissa of absolute convergence `σ_a(f)` of the
Laplace integral, as extended reals, together with the exponential growth bound `ω(g)` of a
function on `[0, ∞)`. The Laplace integral converges on `re s > σ_c` and diverges on
`re s < σ_c`, and likewise for absolute convergence; `σ_c ≤ σ_a`, with equality for nonnegative
real `f`. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*,
Theorems 3.1–3.5, pp. 13–17; ABHN, §1.4, pp. 27–29. Synopsis 4.1, 4.2 and 4.3; `GAPS.md`
entry 4.1 and foundation F5. The order API follows TauCeti's `LSeries.abscissaOfConv`.

## Main definitions

* `SFIT.Laplace.laplaceAbscissaOfConv f`, `SFIT.Laplace.laplaceAbscissaOfAbsConv f : EReal`:
  infima over the real points of convergence, resp. absolute convergence. `⊤` means convergent
  at no real point (hence nowhere), `⊥` convergent at every real point (hence everywhere).
* `SFIT.Laplace.expGrowthBound g : EReal`: the infimum of the `ω` with
  `‖g(t)‖ ≤ C e^{ωt}` for all `t ≥ 0`; `⊤` if there is none.

## Main results

* `SFIT.Laplace.laplaceConvergent_of_abscissaOfConv_lt`,
  `SFIT.Laplace.not_laplaceConvergent_of_lt_abscissaOfConv`: the half-plane of convergence.
* `SFIT.Laplace.laplaceIntegrable_of_abscissaOfAbsConv_lt`,
  `SFIT.Laplace.not_laplaceIntegrable_of_lt_abscissaOfAbsConv`: the half-plane of absolute
  convergence.
* `SFIT.Laplace.laplaceAbscissaOfConv_le_abscissaOfAbsConv`: `σ_c ≤ σ_a`.
* `SFIT.Laplace.laplaceAbscissaOfConv_ofReal_of_nonneg`: `σ_c = σ_a` for `f ≥ 0`.
-/

public noncomputable section

open MeasureTheory Filter Set Topology Complex

namespace SFIT.Laplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

section Definitions

/-- The abscissa of convergence `σ_c(f) ∈ [-∞, ∞]` of the Laplace integral: the infimum of the
real `x` at which the Laplace integral of `f` converges. No junk value: `sInf ∅ = ⊤` means
"convergent at no real point" and `⊥` means "convergent at every real point". Doetsch, §3,
p. 16; ABHN, §1.4, p. 28, where it is written `abs(f)`. Synopsis 4.2. GAPS 4.1. -/
@[expose] def laplaceAbscissaOfConv (f : ℝ → E) : EReal :=
  sInf (Real.toEReal '' {x : ℝ | LaplaceConvergent f x})

/-- The defining formula of `laplaceAbscissaOfConv`. GAPS and Synopsis 4.1. -/
theorem laplaceAbscissaOfConv_def (f : ℝ → E) :
    laplaceAbscissaOfConv f = sInf (Real.toEReal '' {x : ℝ | LaplaceConvergent f x}) :=
  rfl

/-- The abscissa of absolute convergence `σ_a(f) ∈ [-∞, ∞]` of the Laplace integral: the
infimum of the real `x` at which `e^{-xt} f(t)` is integrable on `(0, ∞)`. No junk value, as for
`laplaceAbscissaOfConv`. Doetsch, §3, p. 13. Synopsis 4.1(iii). GAPS 4.1. -/
@[expose] def laplaceAbscissaOfAbsConv (f : ℝ → E) : EReal :=
  sInf (Real.toEReal '' {x : ℝ | LaplaceIntegrable f x})

/-- The defining formula of `laplaceAbscissaOfAbsConv`. GAPS and Synopsis 4.1. -/
theorem laplaceAbscissaOfAbsConv_def (f : ℝ → E) :
    laplaceAbscissaOfAbsConv f = sInf (Real.toEReal '' {x : ℝ | LaplaceIntegrable f x}) :=
  rfl

/-- The exponential growth bound `ω(g) ∈ [-∞, ∞]` of `g` on `[0, ∞)`: the infimum of the real
`ω` for which `‖g(t)‖ ≤ C e^{ωt}` for all `t ≥ 0` and some `C`. It is `⊤` when `g` has no
exponential bound and `⊥` when it is bounded by every exponential (for example when `g` vanishes
on `[0, ∞)`). ABHN, §1.4, p. 29. Synopsis 4.3. GAPS 4.3. -/
@[expose] def expGrowthBound {F : Type*} [Norm F] (g : ℝ → F) : EReal :=
  sInf (Real.toEReal '' {ω : ℝ | ∃ C, ∀ t, 0 ≤ t → ‖g t‖ ≤ C * Real.exp (ω * t)})

/-- The defining formula of `expGrowthBound`. GAPS and Synopsis 4.3. -/
theorem expGrowthBound_def {F : Type*} [Norm F] (g : ℝ → F) :
    expGrowthBound g =
      sInf (Real.toEReal '' {ω : ℝ | ∃ C, ∀ t, 0 ≤ t → ‖g t‖ ≤ C * Real.exp (ω * t)}) :=
  rfl

/-- An exponential bound `‖g(t)‖ ≤ C e^{ωt}` on `[0, ∞)` gives `ω(g) ≤ ω`.
GAPS and Synopsis 4.3. -/
theorem expGrowthBound_le {F : Type*} [Norm F] {g : ℝ → F} {ω C : ℝ}
    (h : ∀ t, 0 ≤ t → ‖g t‖ ≤ C * Real.exp (ω * t)) : expGrowthBound g ≤ ω :=
  sInf_le ⟨ω, ⟨C, h⟩, rfl⟩

/-- Below the exponential growth bound there is an exponential bound: if `ω(g) < α` there are
`ω < α` and `C` with `‖g(t)‖ ≤ C e^{ωt}` for `t ≥ 0`. GAPS and Synopsis 4.3. -/
theorem exists_bound_of_expGrowthBound_lt {F : Type*} [Norm F] {g : ℝ → F} {α : EReal}
    (h : expGrowthBound g < α) :
    ∃ ω : ℝ, (ω : EReal) < α ∧ ∃ C, ∀ t, 0 ≤ t → ‖g t‖ ≤ C * Real.exp (ω * t) := by
  obtain ⟨_, ⟨ω, hω, rfl⟩, hlt⟩ := sInf_lt_iff.1 h
  exact ⟨ω, hlt, hω⟩

end Definitions

section Order

variable {f : ℝ → E} {s : ℂ}

/-- Convergence at a real point `x` gives `σ_c(f) ≤ x`. GAPS and Synopsis 4.1. -/
theorem laplaceAbscissaOfConv_le_of_laplaceConvergent {x : ℝ}
    (h : LaplaceConvergent f x) : laplaceAbscissaOfConv f ≤ x :=
  sInf_le ⟨x, h, rfl⟩

/-- Absolute convergence at a real point `x` gives `σ_a(f) ≤ x`. GAPS and Synopsis 4.1. -/
theorem laplaceAbscissaOfAbsConv_le_of_laplaceIntegrable {x : ℝ}
    (h : LaplaceIntegrable f x) : laplaceAbscissaOfAbsConv f ≤ x :=
  sInf_le ⟨x, h, rfl⟩

/-- If the Laplace integral converges at every real `x > a`, then `σ_c(f) ≤ a`.
GAPS and Synopsis 4.1. -/
theorem laplaceAbscissaOfConv_le_of_forall_lt {a : EReal}
    (h : ∀ x : ℝ, a < x → LaplaceConvergent f x) : laplaceAbscissaOfConv f ≤ a :=
  EReal.le_of_forall_lt_iff_le.1 fun x hx ↦ laplaceAbscissaOfConv_le_of_laplaceConvergent (h x hx)

/-- If the Laplace integral converges absolutely at every real `x > a`, then `σ_a(f) ≤ a`.
GAPS and Synopsis 4.1. -/
theorem laplaceAbscissaOfAbsConv_le_of_forall_lt {a : EReal}
    (h : ∀ x : ℝ, a < x → LaplaceIntegrable f x) : laplaceAbscissaOfAbsConv f ≤ a :=
  EReal.le_of_forall_lt_iff_le.1 fun x hx ↦
    laplaceAbscissaOfAbsConv_le_of_laplaceIntegrable (h x hx)

/-- `σ_c ≤ σ_a`: absolute convergence implies convergence (Doetsch, §3, p. 16). Synopsis
4.1(iii). GAPS 4.1. -/
theorem laplaceAbscissaOfConv_le_abscissaOfAbsConv (f : ℝ → E) :
    laplaceAbscissaOfConv f ≤ laplaceAbscissaOfAbsConv f :=
  sInf_le_sInf (image_mono fun _ hx ↦ LaplaceIntegrable.laplaceConvergent hx)

/-- Absolute convergence at `s` gives `σ_a(f) ≤ re s`. GAPS and Synopsis 4.1. -/
theorem LaplaceIntegrable.laplaceAbscissaOfAbsConv_le (h : LaplaceIntegrable f s) :
    laplaceAbscissaOfAbsConv f ≤ s.re :=
  laplaceAbscissaOfAbsConv_le_of_laplaceIntegrable (laplaceIntegrable_iff_re.1 h)

/-- **Half-plane of absolute convergence** (Doetsch, Theorem 3.1, p. 13): the Laplace integral
converges absolutely for `re s > σ_a(f)`. Synopsis 4.1(iii). GAPS 4.1. -/
theorem laplaceIntegrable_of_abscissaOfAbsConv_lt
    (h : laplaceAbscissaOfAbsConv f < (s.re : EReal)) : LaplaceIntegrable f s := by
  obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := sInf_lt_iff.1 h
  exact LaplaceIntegrable.of_re_le hx (by simpa using (EReal.coe_lt_coe_iff.1 hlt).le)

/-- The Laplace integral does not converge absolutely for `re s < σ_a(f)`. Synopsis 4.1(iii).
GAPS 4.1. -/
theorem not_laplaceIntegrable_of_lt_abscissaOfAbsConv
    (h : (s.re : EReal) < laplaceAbscissaOfAbsConv f) : ¬ LaplaceIntegrable f s :=
  fun hs ↦ (hs.laplaceAbscissaOfAbsConv_le.trans_lt h).false

variable [CompleteSpace E]

/-- Convergence at `s` gives `σ_c(f) ≤ re s` (by persistence of convergence to the right).
GAPS and Synopsis 4.1. -/
theorem LaplaceConvergent.laplaceAbscissaOfConv_le (h : LaplaceConvergent f s) :
    laplaceAbscissaOfConv f ≤ s.re :=
  laplaceAbscissaOfConv_le_of_forall_lt fun x hx ↦
    h.of_re_lt (by simpa using EReal.coe_lt_coe_iff.1 hx)

/-- **Half-plane of convergence** (Doetsch, Theorem 3.4, p. 16): the Laplace integral converges
for `re s > σ_c(f)`. Synopsis 4.1(ii). GAPS 4.1. -/
theorem laplaceConvergent_of_abscissaOfConv_lt
    (h : laplaceAbscissaOfConv f < (s.re : EReal)) : LaplaceConvergent f s := by
  obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := sInf_lt_iff.1 h
  exact LaplaceConvergent.of_re_lt hx (by simpa using EReal.coe_lt_coe_iff.1 hlt)

/-- The Laplace integral diverges for `re s < σ_c(f)` (Doetsch, Theorem 3.4, p. 16). Synopsis
4.1(ii). GAPS 4.1. -/
theorem not_laplaceConvergent_of_lt_abscissaOfConv
    (h : (s.re : EReal) < laplaceAbscissaOfConv f) : ¬ LaplaceConvergent f s :=
  fun hs ↦ (hs.laplaceAbscissaOfConv_le.trans_lt h).false

/-- The junk value of `laplace` to the left of the abscissa of convergence is `0`.
GAPS and Synopsis 4.1. -/
theorem laplace_of_lt_abscissaOfConv (h : (s.re : EReal) < laplaceAbscissaOfConv f) :
    laplace f s = 0 :=
  laplace_of_not_convergent (not_laplaceConvergent_of_lt_abscissaOfConv h)

end Order

section Nonnegative

/-- For a real function `f ≥ 0` a.e. on `(0, ∞)`, convergence of the Laplace integral at a real
point is absolute convergence there. Synopsis 4.1(iii). GAPS 4.1. -/
theorem LaplaceConvergent.laplaceIntegrable_ofReal_of_nonneg {f : ℝ → ℝ}
    (hf : 0 ≤ᵐ[volume.restrict (Ioi 0)] f) {x : ℝ}
    (h : LaplaceConvergent (fun t ↦ (f t : ℂ)) x) :
    LaplaceIntegrable (fun t ↦ (f t : ℂ)) x := by
  have hk : ∀ t : ℝ,
      cexp (-((x : ℂ) * t)) • (f t : ℂ) = ((Real.exp (-(x * t)) * f t : ℝ) : ℂ) := by
    intro t
    push_cast
    rfl
  have hli := h.locallyIntegrableOn
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (‖laplace (fun t ↦ (f t : ℂ)) x‖ + 1)
    0 (fun T ↦ ?_) tendsto_id ?_
  · rcases le_total T 0 with hT | hT
    · simp [Ioc_eq_empty_of_le hT]
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1
        (intervalIntegrable_cexp_smul hli _ hT)
  filter_upwards [eventually_ge_atTop 0,
    h.tendsto.norm.eventually (eventually_le_nhds (lt_add_one _))] with T hT hle
  calc ∫ t in (0 : ℝ)..id T, ‖cexp (-((x : ℂ) * t)) • (f t : ℂ)‖
      = ∫ t in (0 : ℝ)..T, Real.exp (-(x * t)) * f t := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioi).1 hf] with t ht htT
        rw [id, uIoc_of_le hT] at htT
        rw [hk, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (ht htT.1))]
    _ ≤ |∫ t in (0 : ℝ)..T, Real.exp (-(x * t)) * f t| := le_abs_self _
    _ = ‖∫ t in (0 : ℝ)..T, cexp (-((x : ℂ) * t)) • (f t : ℂ)‖ := by
        simp_rw [hk, intervalIntegral.integral_ofReal, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ _ := hle

/-- **`σ_c = σ_a` for nonnegative functions**: for a real function `f ≥ 0` a.e. on `(0, ∞)`,
the abscissae of convergence and of absolute convergence of its Laplace integral coincide.
Synopsis 4.1(iii) (immediate from the definitions, as noted in the reference guide). GAPS 4.1. -/
theorem laplaceAbscissaOfConv_ofReal_of_nonneg {f : ℝ → ℝ}
    (hf : 0 ≤ᵐ[volume.restrict (Ioi 0)] f) :
    laplaceAbscissaOfConv (fun t ↦ (f t : ℂ)) =
      laplaceAbscissaOfAbsConv (fun t ↦ (f t : ℂ)) :=
  le_antisymm (laplaceAbscissaOfConv_le_abscissaOfAbsConv _)
    (sInf_le_sInf (image_mono fun _ hx ↦
      LaplaceConvergent.laplaceIntegrable_ofReal_of_nonneg hf hx))

end Nonnegative

end SFIT.Laplace
