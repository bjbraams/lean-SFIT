/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import DLMF.AlgebraicAnalytic.Summability.Basic

/-!
# Riemann–Liouville and Weyl fractional integrals

For a complex order `α`, a lower limit `a` and a function `f : ℝ → E` with values in a complex
normed space, the left-sided Riemann–Liouville fractional integral is
`I^α_{a+} f (x) = Γ(α)⁻¹ • ∫ y in a..x, (x - y) ^ (α - 1) • f y`, the right-sided integral is
`I^α_{b-} f (x) = Γ(α)⁻¹ • ∫ y in x..b, (y - x) ^ (α - 1) • f y`, and the Weyl integral is
`I^α_- f (x) = Γ(α)⁻¹ • ∫ t in Ioi 0, t ^ (α - 1) • f (x + t)`. All powers are the principal
complex powers of a real base. The Riemann–Liouville derivative is
`D^α_{a+} = (d/dx)^{m+1} I^{m+1-α}_{a+}` with `m = ⌊re α⌋₊`.

Synopsis 13.1, 13.2 and 13.4; GAPS entries 13.1, 13.2 and 13.4. Rubin, §2.1, (2.1.1)–(2.1.2),
pp. 35–36, definitions (2.1.5)–(2.1.10), p. 37, and (2.2.1)–(2.2.2), p. 40.

## Main definitions

* `SFIT.FractionalIntegral.riemannLiouvilleIntegral`: `I^α_{a+}`.
* `SFIT.FractionalIntegral.riemannLiouvilleIntegralRight`: `I^α_{b-}`.
* `SFIT.FractionalIntegral.weylIntegral`: `I^α_-`.
* `SFIT.FractionalIntegral.riemannLiouvilleDeriv`: `D^α_{a+}`.

## Main results

* `riemannLiouvilleIntegral_eq_reflect`: `I^α_{a+} = A I^α_{b-} A` with `A f (x) = f (a + b - x)`
  (GAPS entry 13.1(iii)).
* `riemannLiouvilleIntegral_one`: order `1` is ordinary integration.
* `riemannLiouvilleIntegral_congr_ae`: the value at `x ∈ [a, b]` depends only on the class of
  `f` on `(a, b)`.
* `riemannLiouvilleDeriv_congr_ae`: the same for `D^α_{a+}` at `x ∈ (a, b)`.
* `riemannLiouvilleIntegral_smul`: linearity in scalar multiples.
* `riemannLiouvilleKernel`, `abelSolution`: the kernel `1_{y < x} (x - y) ^ (α - 1)` and the
  explicit solution of the Abel equation (GAPS entry 13.6).
* `setIntegral_Ioi_comp_add`, `setLIntegral_Ioi_comp_add`, `weylIntegral_eq_integral_Ioi`: the
  translation `t ↦ x + t` of `(0, ∞)` onto `(x, ∞)` and the Weyl integral as an integral over
  `(x, ∞)`.
* Bridges to lean-DLMF for `E = ℂ`: `riemannLiouvilleIntegral_eq_dlmf`,
  `riemannLiouvilleIntegralRight_eq_dlmf`, `weylIntegral_eq_dlmf`,
  `riemannLiouvilleDeriv_zero_eq_dlmf` (to `DLMF.AlgebraicAnalytic.riemannLiouvilleIntegralFrom`,
  `riemannLiouvilleIntegralUpper`, `weylFractionalIntegral` and `fractionalDerivative`).

## Junk values

The integrals are Bochner integrals, hence `0` off integrability. For `x < a` the interval
integral in `I^α_{a+}` has reversed orientation and the powers have negative bases; theorems
restrict to `a ≤ x`. At `α ∈ {0, -1, -2, …}`, `Complex.Gamma α = 0`, so `Γ(α)⁻¹ = 0` and the
operators vanish; theorems assume `0 < re α`. The derivative uses the global `iteratedDeriv`,
which is `0` where the function is not differentiable.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace SFIT.FractionalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The left-sided Riemann–Liouville fractional integral
`I^α_{a+} f (x) = Γ(α)⁻¹ • ∫ y in a..x, (x - y) ^ (α - 1) • f y`, with the principal power of the
real `x - y`. It is meant for `0 < re α` and `a ≤ x`; for `x < a` it is a reversed-orientation
junk value, and for `α ∈ {0, -1, …}` it is `0` because `Γ(α)⁻¹ = 0`. Synopsis 13.1; Rubin,
(2.1.1), p. 35. GAPS 13.1. -/
@[expose]
def riemannLiouvilleIntegral (α : ℂ) (a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  (Complex.Gamma α)⁻¹ • ∫ y in a..x, ((x - y : ℝ) : ℂ) ^ (α - 1) • f y

/-- The defining formula of `riemannLiouvilleIntegral`. GAPS and Synopsis 13.1. -/
theorem riemannLiouvilleIntegral_def (α : ℂ) (a : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegral α a f x =
      (Complex.Gamma α)⁻¹ • ∫ y in a..x, ((x - y : ℝ) : ℂ) ^ (α - 1) • f y := rfl

/-- The right-sided Riemann–Liouville fractional integral
`I^α_{b-} f (x) = Γ(α)⁻¹ • ∫ y in x..b, (y - x) ^ (α - 1) • f y`, meant for `0 < re α` and
`x ≤ b`, with the same junk conventions as `riemannLiouvilleIntegral`. Synopsis 13.1; Rubin,
(2.1.2), p. 35. GAPS 13.1. -/
@[expose]
def riemannLiouvilleIntegralRight (α : ℂ) (b : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  (Complex.Gamma α)⁻¹ • ∫ y in x..b, ((y - x : ℝ) : ℂ) ^ (α - 1) • f y

/-- The defining formula of `riemannLiouvilleIntegralRight`. GAPS and Synopsis 13.1. -/
theorem riemannLiouvilleIntegralRight_def (α : ℂ) (b : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegralRight α b f x =
      (Complex.Gamma α)⁻¹ • ∫ y in x..b, ((y - x : ℝ) : ℂ) ^ (α - 1) • f y := rfl

/-- The Weyl (Liouville) fractional integral
`I^α_- f (x) = Γ(α)⁻¹ • ∫ t in Ioi 0, t ^ (α - 1) • f (x + t)`, a set integral over `(0, ∞)`. It
is `0` where the integrand is not integrable, so finiteness statements are phrased with
`IntegrableOn` or `∫⁻`. Synopsis 13.4; Rubin, (2.2.2), p. 40. GAPS 13.4. -/
@[expose]
def weylIntegral (α : ℂ) (f : ℝ → E) (x : ℝ) : E :=
  (Complex.Gamma α)⁻¹ • ∫ t in Ioi (0 : ℝ), ((t : ℝ) : ℂ) ^ (α - 1) • f (x + t)

/-- The defining formula of `weylIntegral`. GAPS and Synopsis 13.4. -/
theorem weylIntegral_def (α : ℂ) (f : ℝ → E) (x : ℝ) :
    weylIntegral α f x =
      (Complex.Gamma α)⁻¹ • ∫ t in Ioi (0 : ℝ), ((t : ℝ) : ℂ) ^ (α - 1) • f (x + t) := rfl

/-- The Riemann–Liouville fractional derivative
`D^α_{a+} f = (d/dx)^{m+1} I^{m+1-α}_{a+} f` with `m = ⌊re α⌋₊`, for `0 < re α`. It uses the
global `iteratedDeriv`, so it is `0` where the iterated derivative does not exist; theorems
about it are almost-everywhere or pointwise statements on `(a, ∞)`. Synopsis 13.2; Rubin,
(2.1.5)–(2.1.10), p. 37. GAPS 13.2. -/
@[expose]
def riemannLiouvilleDeriv (α : ℂ) (a : ℝ) (f : ℝ → E) : ℝ → E :=
  iteratedDeriv (⌊α.re⌋₊ + 1) (riemannLiouvilleIntegral ((⌊α.re⌋₊ + 1 : ℕ) - α) a f)

/-- The defining formula of `riemannLiouvilleDeriv`. GAPS and Synopsis 13.2. -/
theorem riemannLiouvilleDeriv_def (α : ℂ) (a : ℝ) (f : ℝ → E) :
    riemannLiouvilleDeriv α a f =
      iteratedDeriv (⌊α.re⌋₊ + 1) (riemannLiouvilleIntegral ((⌊α.re⌋₊ + 1 : ℕ) - α) a f) :=
  rfl

/-- The explicit solution of the Abel equation `I^α_{a+} f = φ`,
`abelSolution α a φ x = Γ(1-α)⁻¹ ((x - a)^{-α} φ(a) + ∫_a^x (x - y)^{-α} φ'(y) dy)`, meant for
`0 < re α < 1`, `a < x` and `φ` absolutely continuous; `φ'` is the global `deriv`, so the value is
a junk value where these conditions fail. GAPS 13.6(iv), Synopsis 13.6; Rubin, Theorem 2.7,
p. 39. -/
@[expose]
def abelSolution (α : ℂ) (a : ℝ) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  (Complex.Gamma (1 - α))⁻¹ *
    (((x - a : ℝ) : ℂ) ^ (-α) * φ a + ∫ y in a..x, ((x - y : ℝ) : ℂ) ^ (-α) * deriv φ y)

/-- The defining formula of `abelSolution`. GAPS 13.6, Synopsis 13.6. -/
theorem abelSolution_def (α : ℂ) (a : ℝ) (φ : ℝ → ℂ) (x : ℝ) :
    abelSolution α a φ x = (Complex.Gamma (1 - α))⁻¹ *
      (((x - a : ℝ) : ℂ) ^ (-α) * φ a + ∫ y in a..x, ((x - y : ℝ) : ℂ) ^ (-α) * deriv φ y) :=
  rfl

/-- The fractional integral vanishes at its lower limit. GAPS and Synopsis 13.1. -/
@[simp]
theorem riemannLiouvilleIntegral_self (α : ℂ) (a : ℝ) (f : ℝ → E) :
    riemannLiouvilleIntegral α a f a = 0 := by
  simp [riemannLiouvilleIntegral_def]

/-- The right-sided fractional integral vanishes at its upper limit. GAPS and Synopsis 13.1. -/
@[simp]
theorem riemannLiouvilleIntegralRight_self (α : ℂ) (b : ℝ) (f : ℝ → E) :
    riemannLiouvilleIntegralRight α b f b = 0 := by
  simp [riemannLiouvilleIntegralRight_def]

/-- The fractional integral of the zero function is zero. GAPS and Synopsis 13.1. -/
@[simp]
theorem riemannLiouvilleIntegral_zero (α : ℂ) (a x : ℝ) :
    riemannLiouvilleIntegral α a (0 : ℝ → E) x = 0 := by
  simp [riemannLiouvilleIntegral_def]

/-- Order `1` is ordinary integration: `I^1_{a+} f (x) = ∫ y in a..x, f y`, for every `x`.
Synopsis 13.1; Rubin, p. 36. GAPS 13.1. -/
theorem riemannLiouvilleIntegral_one (a : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegral 1 a f x = ∫ y in a..x, f y := by
  simp [riemannLiouvilleIntegral_def]

/-- Order `1` of the right-sided integral: `I^1_{b-} f (x) = ∫ y in x..b, f y`.
GAPS and Synopsis 13.1. -/
theorem riemannLiouvilleIntegralRight_one (b : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegralRight 1 b f x = ∫ y in x..b, f y := by
  simp [riemannLiouvilleIntegralRight_def]

/-- At a nonpositive integer order, `Γ(α)⁻¹ = 0` and the fractional integral is the junk `0`.
GAPS and Synopsis 13.1. -/
theorem riemannLiouvilleIntegral_neg_natCast (n : ℕ) (a : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegral (-(n : ℂ)) a f x = 0 := by
  simp [riemannLiouvilleIntegral_def, Complex.Gamma_neg_nat_eq_zero]

/-- Reflection: `I^α_{a+} f (x) = (I^α_{b-} (A f)) (a + b - x)` with `A f (y) = f (a + b - y)`,
for every `x`. Synopsis 13.1; GAPS entry 13.1(iii); Rubin, p. 36. -/
theorem riemannLiouvilleIntegral_eq_reflect (α : ℂ) (a b : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegral α a f x =
      riemannLiouvilleIntegralRight α b (fun y ↦ f (a + b - y)) (a + b - x) := by
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegralRight_def]
  congr 1
  have h := intervalIntegral.integral_comp_sub_left
    (fun z : ℝ ↦ ((x - z : ℝ) : ℂ) ^ (α - 1) • f z) (a := a + b - x) (b := b) (a + b)
  simp only [add_sub_cancel_right, sub_sub_cancel] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  congr 3
  ring

/-- Reflection in the other direction: `I^α_{b-} f (x) = (I^α_{a+} (A f)) (a + b - x)`.
GAPS and Synopsis 13.1. -/
theorem riemannLiouvilleIntegralRight_eq_reflect (α : ℂ) (a b : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegralRight α b f x =
      riemannLiouvilleIntegral α a (fun y ↦ f (a + b - y)) (a + b - x) := by
  rw [riemannLiouvilleIntegral_eq_reflect α a b]
  simp only [sub_sub_cancel]

/-- The value of `I^α_{a+} f` at `x ∈ [a, b]` depends only on the class of `f` on `(a, b)`.
GAPS and Synopsis 13.1. -/
theorem riemannLiouvilleIntegral_congr_ae {α : ℂ} {a b x : ℝ} {f g : ℝ → E}
    (h : f =ᵐ[volume.restrict (Ioo a b)] g) (hx : x ∈ Icc a b) :
    riemannLiouvilleIntegral α a f x = riemannLiouvilleIntegral α a g x := by
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le hx.1]
  have h' : f =ᵐ[volume.restrict (Ioc a x)] g := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hx.2) h
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp h'] with y hy hyI
  rw [hy hyI]

/-- The value of `D^α_{a+} f` at `x ∈ (a, b)` depends only on the class of `f` on `(a, b)`.
GAPS 13.2, Synopsis 13.2. -/
theorem riemannLiouvilleDeriv_congr_ae {α : ℂ} {a b x : ℝ} {f g : ℝ → E}
    (h : f =ᵐ[volume.restrict (Ioo a b)] g) (hx : x ∈ Ioo a b) :
    riemannLiouvilleDeriv α a f x = riemannLiouvilleDeriv α a g x := by
  rw [riemannLiouvilleDeriv_def, riemannLiouvilleDeriv_def]
  refine Filter.EventuallyEq.iteratedDeriv_eq _ ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
  exact riemannLiouvilleIntegral_congr_ae h ⟨hz.1.le, hz.2.le⟩

/-- The fractional derivative of the zero function is zero. GAPS 13.2, Synopsis 13.2. -/
@[simp]
theorem riemannLiouvilleDeriv_zero_right (α : ℂ) (a : ℝ) :
    riemannLiouvilleDeriv α a (0 : ℝ → E) = 0 := by
  have h : riemannLiouvilleIntegral ((⌊α.re⌋₊ + 1 : ℕ) - α) a (0 : ℝ → E) = 0 :=
    funext fun x ↦ riemannLiouvilleIntegral_zero _ a x
  rw [riemannLiouvilleDeriv_def, h]
  funext x
  simp [Pi.zero_def]

/-- `I^α_{a+} (c • f) = c • I^α_{a+} f` everywhere. GAPS 13.6, Synopsis 13.6. -/
theorem riemannLiouvilleIntegral_smul (α c : ℂ) (a : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegral α a (c • f) x = c • riemannLiouvilleIntegral α a f x := by
  simp only [riemannLiouvilleIntegral_def, Pi.smul_apply, smul_comm _ c,
    intervalIntegral.integral_smul]

/-- The Riemann–Liouville kernel `1_{y < x} (x - y) ^ (α - 1)` on `ℝ × ℝ`, as a function of
`p = (x, y)`. GAPS 13.1, Synopsis 13.1. -/
@[expose]
def riemannLiouvilleKernel (α : ℂ) (p : ℝ × ℝ) : ℂ :=
  if p.2 < p.1 then ((p.1 - p.2 : ℝ) : ℂ) ^ (α - 1) else 0

/-- The defining formula of `riemannLiouvilleKernel`. GAPS 13.1, Synopsis 13.1. -/
theorem riemannLiouvilleKernel_def (α : ℂ) (p : ℝ × ℝ) :
    riemannLiouvilleKernel α p = if p.2 < p.1 then ((p.1 - p.2 : ℝ) : ℂ) ^ (α - 1) else 0 :=
  rfl

/-- The one-sided power kernel is jointly measurable for every complex order.
GAPS 13.1(i), Synopsis 13.1. -/
theorem measurable_riemannLiouvilleKernel (α : ℂ) : Measurable (riemannLiouvilleKernel α) := by
  unfold riemannLiouvilleKernel
  apply Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ measurable_const
  fun_prop

/-- Translation `t ↦ x + t` sends integrals over `(0, ∞)` to integrals over `(x, ∞)`.
GAPS 13.4, Synopsis 13.4. -/
theorem setIntegral_Ioi_comp_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (x : ℝ)
    (g : ℝ → F) : ∫ t in Ioi 0, g (x + t) = ∫ y in Ioi x, g y := by
  have h := (measurePreserving_add_left (volume : Measure ℝ) x).setIntegral_preimage_emb
    (measurableEmbedding_addLeft x) g (Ioi x)
  have hpre : (fun t ↦ x + t) ⁻¹' Ioi x = Ioi 0 := by ext t; simp
  rwa [hpre] at h

/-- Translation `t ↦ x + t` sends lower integrals over `(0, ∞)` to lower integrals over
`(x, ∞)`. GAPS 13.4, Synopsis 13.4. -/
theorem setLIntegral_Ioi_comp_add (x : ℝ) (g : ℝ → ENNReal) :
    ∫⁻ t in Ioi 0, g (x + t) = ∫⁻ y in Ioi x, g y := by
  have h := (measurePreserving_add_left (volume : Measure ℝ) x).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addLeft x) g (Ioi x)
  have hpre : (fun t ↦ x + t) ⁻¹' Ioi x = Ioi 0 := by ext t; simp
  rwa [hpre] at h

/-- The Weyl integral as an integral over `(x, ∞)`:
`I^α_- f (x) = Γ(α)⁻¹ • ∫ y in Ioi x, (y - x) ^ (α - 1) • f y`. GAPS 13.4, Synopsis 13.4. -/
theorem weylIntegral_eq_integral_Ioi (α : ℂ) (f : ℝ → E) (x : ℝ) :
    weylIntegral α f x =
      (Complex.Gamma α)⁻¹ • ∫ y in Ioi x, ((y - x : ℝ) : ℂ) ^ (α - 1) • f y := by
  rw [weylIntegral_def, ← setIntegral_Ioi_comp_add x]
  simp only [add_sub_cancel_left]

/-- Bridge to lean-DLMF: for `E = ℂ`, `I^α_{a+}` is
`DLMF.AlgebraicAnalytic.riemannLiouvilleIntegralFrom a α`. GAPS and Synopsis 13.1. -/
theorem riemannLiouvilleIntegral_eq_dlmf (α : ℂ) (a : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    riemannLiouvilleIntegral α a f x =
      DLMF.AlgebraicAnalytic.riemannLiouvilleIntegralFrom a α f x := by
  simp [riemannLiouvilleIntegral_def, DLMF.AlgebraicAnalytic.riemannLiouvilleIntegralFrom_def]

/-- Bridge to lean-DLMF: for `E = ℂ`, `I^α_{b-}` is
`DLMF.AlgebraicAnalytic.riemannLiouvilleIntegralUpper b α`. GAPS and Synopsis 13.1. -/
theorem riemannLiouvilleIntegralRight_eq_dlmf (α : ℂ) (b : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    riemannLiouvilleIntegralRight α b f x =
      DLMF.AlgebraicAnalytic.riemannLiouvilleIntegralUpper b α f x := by
  simp [riemannLiouvilleIntegralRight_def,
    DLMF.AlgebraicAnalytic.riemannLiouvilleIntegralUpper_def]

/-- At lower limit `0` and `E = ℂ`, `I^α_{0+}` is lean-DLMF's
`DLMF.AlgebraicAnalytic.fractionalIntegral α`. GAPS and Synopsis 13.1. -/
theorem riemannLiouvilleIntegral_zero_eq_dlmf (α : ℂ) (f : ℝ → ℂ) :
    riemannLiouvilleIntegral α 0 f = DLMF.AlgebraicAnalytic.fractionalIntegral α f := by
  funext x
  simp [riemannLiouvilleIntegral_def, DLMF.AlgebraicAnalytic.fractionalIntegral_def]

/-- Bridge to lean-DLMF: at lower limit `0` and `E = ℂ`, `D^α_{0+}` is
`DLMF.AlgebraicAnalytic.fractionalDerivative α`. GAPS and Synopsis 13.2. -/
theorem riemannLiouvilleDeriv_zero_eq_dlmf (α : ℂ) (f : ℝ → ℂ) :
    riemannLiouvilleDeriv α 0 f = DLMF.AlgebraicAnalytic.fractionalDerivative α f := by
  funext x
  rw [riemannLiouvilleDeriv_def, DLMF.AlgebraicAnalytic.fractionalDerivative_def,
    DLMF.AlgebraicAnalytic.fractionalDerivativeOrder_def, riemannLiouvilleIntegral_zero_eq_dlmf]

/-- Bridge to lean-DLMF: for `E = ℂ`, the Weyl integral `I^α_-` is
`DLMF.AlgebraicAnalytic.weylFractionalIntegral α`, which integrates over `(x, ∞)`.
GAPS and Synopsis 13.4. -/
theorem weylIntegral_eq_dlmf (α : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    weylIntegral α f x = DLMF.AlgebraicAnalytic.weylFractionalIntegral α f x := by
  rw [weylIntegral_eq_integral_Ioi, DLMF.AlgebraicAnalytic.weylFractionalIntegral_def,
    smul_eq_mul]
  simp only [smul_eq_mul]

end SFIT.FractionalIntegral
